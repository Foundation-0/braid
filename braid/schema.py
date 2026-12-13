"""Typed, domain-stripped OperatorCard schema and strict public-corpus privacy guard.

Stdlib-only, exact rational arithmetic via `fractions.Fraction`, zero bare asserts,
and deterministic parity across `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import hashlib
import json
import re
from typing import Any, Mapping, Sequence


VALID_STATUSES: frozenset[str] = frozenset({"VERIFIED", "PARTIAL", "FALSIFIED", "GAP"})

VALID_PROVENANCE_KINDS: frozenset[str] = frozenset({
    "curated_fixture",
    "live_workspace_digest",
    "git_commit",
})

_HEX_DIGEST_RE = re.compile(r"^[0-9a-f]{16,64}$")
_GIT_COMMIT_RE = re.compile(r"^[0-9a-f]{40}$")

VALID_CARRIERS: frozenset[str] = frozenset({
    "signed_vector",
    "integer_lattice",
    "simplex",
    "spectral_manifold",
    "formal_kernel",
    "memory_hierarchy",
    "physical_field",
    "rate_channel",
})

# Generic public-hygiene exclusion patterns (credentials, local host paths, private markers).
# Callers running against private local workspaces can pass additional patterns via
# `extra_patterns` or `BRAID_EXCLUDE_PATTERNS` (comma-separated regexes).
DEFAULT_PRIVACY_PATTERNS: tuple[str, ...] = (
    r"(?<![A-Za-z0-9_])\.env(?![A-Za-z0-9_])",
    r"/home/[A-Za-z0-9_.-]+/",
    r"/Users/[A-Za-z0-9_.-]+/",
    r"\b(?:ghp|gho|github_pat)_[A-Za-z0-9_]{10,}\b",
    r"\bprivate[-_]repo\b",
    r"\bsecret[-_]vault\b",
)

PRIVATE_LEAK_RE = re.compile("|".join(DEFAULT_PRIVACY_PATTERNS), re.IGNORECASE)


def compile_privacy_regex(extra_patterns: Sequence[str] = ()) -> re.Pattern[str]:
    """Compile combined default + caller-supplied privacy exclusion regex."""
    pats = list(DEFAULT_PRIVACY_PATTERNS) + [p for p in extra_patterns if p]
    return re.compile("|".join(pats), re.IGNORECASE)


def find_private_leaks(text: str, extra_patterns: Sequence[str] = ()) -> list[str]:
    """Return all matched privacy/credential or host-path substrings in `text`."""
    pat = PRIVATE_LEAK_RE if not extra_patterns else compile_privacy_regex(extra_patterns)
    return [m.group(0) for m in pat.finditer(text)]


def is_public_clean(text: str, extra_patterns: Sequence[str] = ()) -> bool:
    """Return True iff `text` contains zero privacy/credential/path leaks."""
    pat = PRIVATE_LEAK_RE if not extra_patterns else compile_privacy_regex(extra_patterns)
    return pat.search(text) is None


def require_public_clean(
    text: str,
    context: str = "payload",
    extra_patterns: Sequence[str] = (),
) -> None:
    """Fail-closed privacy guard raising ValueError on any privacy or host-path leak."""
    hits = find_private_leaks(text, extra_patterns=extra_patterns)
    if hits:
        raise ValueError(f"Privacy violation in {context}: matched {hits[:5]!r}")


def parse_fraction(val: Any) -> Fraction:
    """Parse an exact rational from Fraction, int, or 'p/q' string (rejecting floats)."""
    if isinstance(val, bool):
        raise TypeError("Boolean is not a valid exact rational")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        if "." in s or "e" in s.lower():
            raise ValueError(f"Float-like string rejected for exact rational: {val!r}")
        return Fraction(s)
    raise TypeError(f"Unsupported exact rational value: {type(val).__name__}")


def format_fraction(f: Fraction) -> str:
    """Canonical exact rational representation 'num/den'."""
    return f"{f.numerator}/{f.denominator}"


@dataclass(frozen=True)
class OperatorCard:
    """Domain-stripped typed scientific/engineering operator card."""

    id: str
    repo: str
    org: str
    pillar: str
    title: str
    timestamp_order: int
    bare_primitives: tuple[str, ...]
    invariants: tuple[str, ...]
    scaling_law: str
    obstructions: dict[str, Fraction] = field(default_factory=dict)
    cancellations: dict[str, Fraction] = field(default_factory=dict)
    channel_types: dict[str, str] = field(default_factory=dict)
    provenance_kind: str = "curated_fixture"
    provenance_sha: str = ""
    fixture_tag: str = ""
    status: str = "VERIFIED"
    citations: tuple[str, ...] = field(default_factory=tuple)
    lexical_terms: tuple[str, ...] = field(default_factory=tuple)

    def __post_init__(self) -> None:
        if not self.id or not self.repo:
            raise ValueError("OperatorCard requires non-empty id and repo")
        if self.status not in VALID_STATUSES:
            raise ValueError(f"Invalid card status {self.status!r}; expected one of {sorted(VALID_STATUSES)}")
        if self.provenance_kind not in VALID_PROVENANCE_KINDS:
            raise ValueError(
                f"Invalid provenance_kind {self.provenance_kind!r}; expected one of {sorted(VALID_PROVENANCE_KINDS)}"
            )
        if self.provenance_kind == "curated_fixture":
            if self.provenance_sha:
                raise ValueError(
                    "curated_fixture cards must leave provenance_sha empty; "
                    "use fixture_tag for non-resolvable fixture labels"
                )
        elif self.provenance_kind == "live_workspace_digest":
            if not _HEX_DIGEST_RE.match(self.provenance_sha):
                raise ValueError(
                    f"live_workspace_digest requires a lowercase hex digest (16-64 chars), got {self.provenance_sha!r}"
                )
        elif self.provenance_kind == "git_commit":
            if not _GIT_COMMIT_RE.match(self.provenance_sha):
                raise ValueError(
                    f"git_commit requires a 40-char lowercase hex commit SHA, got {self.provenance_sha!r}"
                )
        if isinstance(self.timestamp_order, bool) or not isinstance(self.timestamp_order, int):
            raise TypeError("timestamp_order must be an int")
        for ch, val in self.obstructions.items():
            if not isinstance(val, Fraction):
                raise TypeError(f"obstructions[{ch!r}] must be Fraction, got {type(val).__name__}")
        for ch, val in self.cancellations.items():
            if not isinstance(val, Fraction):
                raise TypeError(f"cancellations[{ch!r}] must be Fraction, got {type(val).__name__}")
        for ch, ctype in self.channel_types.items():
            if ctype not in VALID_CARRIERS:
                raise ValueError(f"Invalid carrier {ctype!r} for channel {ch!r}")
        # Fail-closed public hygiene check across all textual fields
        blob = " ".join([
            self.id,
            self.repo,
            self.org,
            self.pillar,
            self.title,
            self.scaling_law,
            self.provenance_kind,
            self.provenance_sha,
            self.fixture_tag,
            *self.bare_primitives,
            *self.invariants,
            *self.citations,
            *self.lexical_terms,
            *self.obstructions.keys(),
            *self.cancellations.keys(),
        ])
        require_public_clean(blob, context=f"OperatorCard({self.id})")

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "repo": self.repo,
            "org": self.org,
            "pillar": self.pillar,
            "title": self.title,
            "timestamp_order": self.timestamp_order,
            "bare_primitives": list(self.bare_primitives),
            "invariants": list(self.invariants),
            "scaling_law": self.scaling_law,
            "obstructions": {k: format_fraction(v) for k, v in sorted(self.obstructions.items())},
            "cancellations": {k: format_fraction(v) for k, v in sorted(self.cancellations.items())},
            "channel_types": dict(sorted(self.channel_types.items())),
            "provenance_kind": self.provenance_kind,
            "provenance_sha": self.provenance_sha,
            "fixture_tag": self.fixture_tag,
            "status": self.status,
            "citations": list(self.citations),
            "lexical_terms": list(self.lexical_terms),
        }

    def content_sha256(self) -> str:
        payload = json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":")).encode("utf-8")
        return hashlib.sha256(payload).hexdigest()

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "OperatorCard":
        return cls(
            id=str(data["id"]),
            repo=str(data["repo"]),
            org=str(data.get("org", str(data["repo"]).split("/")[0])),
            pillar=str(data["pillar"]),
            title=str(data["title"]),
            timestamp_order=int(data["timestamp_order"]),
            bare_primitives=tuple(str(x) for x in data.get("bare_primitives", ())),
            invariants=tuple(str(x) for x in data.get("invariants", ())),
            scaling_law=str(data.get("scaling_law", "")),
            obstructions={str(k): parse_fraction(v) for k, v in dict(data.get("obstructions", {})).items()},
            cancellations={str(k): parse_fraction(v) for k, v in dict(data.get("cancellations", {})).items()},
            channel_types={str(k): str(v) for k, v in dict(data.get("channel_types", {})).items()},
            provenance_kind=str(data.get("provenance_kind", "curated_fixture")),
            provenance_sha=str(data.get("provenance_sha", "")),
            fixture_tag=str(data.get("fixture_tag", "")),
            status=str(data.get("status", "VERIFIED")),
            citations=tuple(str(x) for x in data.get("citations", ())),
            lexical_terms=tuple(str(x) for x in data.get("lexical_terms", ())),
        )


def cards_payload_sha256(cards: Sequence[OperatorCard]) -> str:
    """Deterministic SHA-256 digest of an ordered sequence of OperatorCards."""
    encoded = json.dumps(
        [c.to_dict() for c in sorted(cards, key=lambda x: (x.timestamp_order, x.id))],
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()
