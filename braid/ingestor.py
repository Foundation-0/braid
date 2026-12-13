"""Public-only OperatorCard ingestor and sanitized portfolio corpus builder.

Supports:
  1. Live read-only ingestion from public local repositories (`Foundation-0`,
     `Moissanite-Labs`, `siliconcordat`, `aska-physical`, `Proven-Commons`),
     sanitized `epistemic_rag.sqlite` (`?mode=ro&immutable=1`), and sanitized
     `frontier_portals.md` — enforcing strict public-only isolation with
     extensible caller exclusion rules and automated leak counters.
  2. Reproducible self-contained curated fixture corpus (`build_public_portfolio_corpus`):
     42 hand-authored OperatorCards and 12 curated multi-repo convergence cases inspired
     by public repositories across those organisations. Every card carries
     `provenance_kind="curated_fixture"`, `provenance_sha=""`, and a synthetic
     `fixture_tag="fixture:..."`; numeric `timestamp_order` cutoffs perform controlled
     fixture replay filtering only and do not establish pre-cutoff historical availability.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sqlite3
from typing import Any, Sequence

from braid.schema import (
    OperatorCard,
    find_private_leaks,
    is_public_clean,
    require_public_clean,
)


ALLOWED_PUBLIC_ORGS: frozenset[str] = frozenset({
    "Foundation-0",
    "Moissanite-Labs",
    "siliconcordat",
    "aska-physical",
    "Proven-Commons",
    "ahrazzle",
})

EXCLUDED_REPO_SLUGS: frozenset[str] = frozenset({
    "expedition",
    "publish",
})

# Domain-stripped bare-primitive extractors (used when scanning live public repos / SQLite)
PRIMITIVE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("wishart_pullback_metric", re.compile(r"\b(wishart|pullback|j\^t\s*j|g_a|damped\s+fisher)\b", re.I)),
    ("hadamard_orthogonal_rot", re.compile(r"\b(hadamard|fwht|walsh|orthogonal\s+rot|householder|butterfly)\b", re.I)),
    ("commutator_obstruction", re.compile(r"\b(commutator|non[- ]?commut|\[q,\s*d\]|non[- ]?abelian)\b", re.I)),
    ("spherical_lattice_packing", re.compile(r"\b(e_?8|d_?4|600[- ]?cell|voronoi|lattice\s+pack|sphere\s+pack|incentre)\b", re.I)),
    ("ternary_multiplier_free", re.compile(r"\b(ternary|1\.67\s*bpw|5[- ]?trit|multiplier[- ]?free|bit[- ]?pack)\b", re.I)),
    ("zero_spill_register_kernel", re.compile(r"\b(zero[- ]?spill|sm_86|avx[- ]?512|ptx|sram|l3\s+cache|secded)\b", re.I)),
    ("su2_cayley_holonomy", re.compile(r"\b(su\(2\)|cayley|holonomy|quaternion|hypersphere|s\^3)\b", re.I)),
    ("exact_int_fixed_point", re.compile(r"\b(detreduce|exact[- ]?int|fixed[- ]?point|merkle|rollback|ulp|sterbenz)\b", re.I)),
    ("coarse_graining_lumpability", re.compile(r"\b(lumpab|coarse[- ]?grain|telescope|markov\s+aggregat|mori[- ]?zwanzig)\b", re.I)),
    ("woodbury_low_rank_update", re.compile(r"\b(woodbury|rank[- ]?r\s+update|fast\s+weight|sherman[- ]?morrison)\b", re.I)),
    ("cayley_menger_three_body", re.compile(r"\b(cayley[- ]?menger|3[- ]?body|gram\s+det|caelis|chiral)\b", re.I)),
    ("pure_init_zero_axiom_lean", re.compile(r"\b(pure[- ]?init|lean\s*4\.36|leanchecker|zero[- ]?axiom|literal\s*\[\])\b", re.I)),
    ("lakatos_rref_tightening", re.compile(r"\b(lakatos|rref|subspace\s+tighten|counterexample|sos\s+residual)\b", re.I)),
    ("ef_quotient_compression", re.compile(r"\b(extended[- ]?frege|quotient\s+compress|proof[- ]?dag|axiom\s+footprint)\b", re.I)),
    ("farkas_positivity_cone", re.compile(r"\b(farkas|stieltjes|hankel|sylvester|sturm|inertia|positivity\s+cone)\b", re.I)),
    ("stern_brocot_rational_scale", re.compile(r"\b(stern[- ]?brocot|mediant|gridiron|horolog|al[- ]?kashi|tourbillon)\b", re.I)),
    ("so3_equivariant_precond", re.compile(r"\b(so\(3\)|equivariant|precondition|stiffness|truss|optifab)\b", re.I)),
    ("strang_bch_splitting", re.compile(r"\b(strang|bch|palindromic|time[- ]?reversal|ness|kolmogorov\s+cycle)\b", re.I)),
    ("fiberwise_nonempty_domain", re.compile(r"\b(fiberwise|existential\s+vacuit|empty\s+fiber|formal\s+claim)\b", re.I)),
    ("hodge_harmonic_laplacian", re.compile(r"\b(hodge|simplicial|laplacian|harmonic\s+cycle|betti|coboundary)\b", re.I)),
    ("quorum_quenching_contraction", re.compile(r"\b(quorum|gershgorin|contraction|banach|riccati|hill\s+map)\b", re.I)),
    ("token_codepage_contract", re.compile(r"\b(tokenizer|code\s*page|bos\s+prefix|nll\s+verif)\b", re.I)),
)

# Public local directory -> (org, repo, pillar) mapping for clean workspace ingestion
PUBLIC_REPO_CATALOG: dict[str, tuple[str, str, str]] = {
    "bayt-al-hikma": ("Foundation-0", "Foundation-0/bayt-al-hikma", "historical_heritage"),
    "continuum": ("Foundation-0", "Foundation-0/continuum", "pure_math_formal"),
    "ground0": ("Foundation-0", "Foundation-0/ground0", "verification_swarm"),
    "incentre-lattices": ("Foundation-0", "Foundation-0/incentre-lattices", "pure_math_formal"),
    "math0": ("Foundation-0", "Foundation-0/math0", "pure_math_formal"),
    "verge": ("Foundation-0", "Foundation-0/verge", "pure_math_formal"),
    "fractal-neural-synthesis": ("Moissanite-Labs", "Moissanite-Labs/fractal-neural-synthesis", "architecture_silicon"),
    "holoemit": ("Moissanite-Labs", "Moissanite-Labs/holoemit", "architecture_silicon"),
    "holosphere": ("Moissanite-Labs", "Moissanite-Labs/holosphere", "architecture_silicon"),
    "hone-engine": ("Moissanite-Labs", "Moissanite-Labs/hone", "architecture_silicon"),
    "ml-os": ("Moissanite-Labs", "Moissanite-Labs/ml-os", "verification_swarm"),
    "pc-wsc": ("Moissanite-Labs", "Moissanite-Labs/pc-wsc", "optimization_quantization"),
    "siligemma": ("Moissanite-Labs", "Moissanite-Labs/siligemma", "architecture_silicon"),
    "silikernels": ("Moissanite-Labs", "Moissanite-Labs/silikernels", "architecture_silicon"),
    "sililoop": ("Moissanite-Labs", "Moissanite-Labs/sililoop", "architecture_silicon"),
    "siliquant": ("Moissanite-Labs", "Moissanite-Labs/siliquant", "optimization_quantization"),
    "siliqwen": ("Moissanite-Labs", "Moissanite-Labs/siliqwen", "optimization_quantization"),
    "silisense": ("Moissanite-Labs", "Moissanite-Labs/silisense", "physical_engineering"),
    "silistack": ("Moissanite-Labs", "Moissanite-Labs/silistack", "architecture_silicon"),
    "silitok": ("Moissanite-Labs", "Moissanite-Labs/silitok", "verification_swarm"),
    "silitrain": ("Moissanite-Labs", "Moissanite-Labs/silitrain", "optimization_quantization"),
    "silqing": ("Moissanite-Labs", "Moissanite-Labs/silqing", "optimization_quantization"),
    "tokenpage": ("Moissanite-Labs", "Moissanite-Labs/tokenpage", "verification_swarm"),
    "transverse-interp": ("Moissanite-Labs", "Moissanite-Labs/transverse-interp", "pure_math_formal"),
}


def extract_bare_primitives(text: str) -> tuple[str, ...]:
    """Deterministically extract domain-stripped mathematical primitives from text."""
    hits: list[str] = []
    for name, pat in PRIMITIVE_PATTERNS:
        if pat.search(text):
            hits.append(name)
    return tuple(sorted(set(hits)))


def extract_surface_tokens(
    text: str,
    limit: int = 24,
    extra_exclude_patterns: Sequence[str] = (),
) -> tuple[str, ...]:
    """Extract clean lower-case alphanumeric lexical terms (length >= 4)."""
    stop = {
        "this", "that", "with", "from", "into", "over", "under", "have", "been",
        "were", "they", "their", "them", "will", "would", "could", "should",
        "about", "where", "which", "when", "what", "also", "more", "most",
        "only", "each", "both", "than", "then", "does", "using", "used",
        "https", "github", "http", "readme", "code", "file", "files",
    }
    counts: dict[str, int] = {}
    for tok in re.findall(r"[a-z][a-z0-9_]{3,24}", text.lower()):
        if tok in stop:
            continue
        if not is_public_clean(tok, extra_patterns=extra_exclude_patterns):
            continue
        counts[tok] = counts.get(tok, 0) + 1
    ranked = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))[:limit]
    return tuple(tok for tok, _ in ranked)


@dataclass(frozen=True)
class IngestReport:
    """Telemetry summary of public-only ingestion with strict leak accounting."""

    cards: tuple[OperatorCard, ...]
    scanned_repos: int
    skipped_private_repos: int
    sqlite_rows_scanned: int
    sqlite_rows_excluded_private: int
    portals_scanned: int
    portals_excluded_private: int
    final_leak_count: int


def ingest_local_workspace(
    projects_dir: Path,
    sqlite_path: Path | None = None,
    portals_path: Path | None = None,
    max_sqlite_nodes: int = 60,
    max_portals: int = 25,
    extra_excluded_repos: Sequence[str] = (),
    extra_exclude_patterns: Sequence[str] = (),
) -> IngestReport:
    """Ingest real public OperatorCards from local public repos, SQLite, and portals.

    Strictly enforces public-only isolation: skips all excluded/unlisted directories,
    drops any SQLite row or portal entry matching default or caller privacy rules,
    and audits the final serialized cards so `final_leak_count == 0`.
    """
    excluded_slugs = EXCLUDED_REPO_SLUGS | {s.lower() for s in extra_excluded_repos}
    cards: list[OperatorCard] = []
    seen_ids: set[str] = set()
    scanned_repos = 0
    skipped_private = 0
    ts = 100

    # 1. Local public repositories
    if projects_dir.is_dir():
        for entry in sorted(projects_dir.iterdir(), key=lambda p: p.name):
            if not entry.is_dir():
                continue
            slug = entry.name.lower()
            if slug in excluded_slugs or not is_public_clean(slug, extra_patterns=extra_exclude_patterns):
                skipped_private += 1
                continue
            if entry.name not in PUBLIC_REPO_CATALOG:
                continue
            org, repo_full, pillar = PUBLIC_REPO_CATALOG[entry.name]
            readme_text = ""
            for fname in ("README.md", "readme.md"):
                rf = entry / fname
                if rf.is_file():
                    raw = rf.read_text(encoding="utf-8", errors="ignore")[:8000]
                    if is_public_clean(raw, extra_patterns=extra_exclude_patterns):
                        readme_text = raw
                    else:
                        clean_lines = [
                            ln for ln in raw.splitlines()
                            if is_public_clean(ln, extra_patterns=extra_exclude_patterns)
                        ]
                        readme_text = "\n".join(clean_lines)
                    break
            prims = extract_bare_primitives(readme_text + " " + repo_full)
            lex = extract_surface_tokens(readme_text, limit=18, extra_exclude_patterns=extra_exclude_patterns)
            sha = hashlib.sha256(f"{repo_full}:{readme_text[:512]}".encode("utf-8")).hexdigest()[:16]
            cid = f"repo:{repo_full}"
            if cid not in seen_ids:
                seen_ids.add(cid)
                ts += 1
                scanned_repos += 1
                cards.append(
                    OperatorCard(
                        id=cid,
                        repo=repo_full,
                        org=org,
                        pillar=pillar,
                        title=f"{repo_full} public repository",
                        timestamp_order=ts,
                        bare_primitives=prims or ("general_public_component",),
                        invariants=(f"public_repo:{repo_full}",),
                        scaling_law="public_verified_module",
                        provenance_kind="live_workspace_digest",
                        provenance_sha=sha,
                        status="VERIFIED",
                        lexical_terms=lex,
                    )
                )

    # 2. Sanitized read-only SQLite ingestion (exact_operator, obstruction, repo)
    sqlite_scanned = 0
    sqlite_excluded = 0
    if sqlite_path is not None and sqlite_path.is_file():
        uri = f"file:{sqlite_path}?mode=ro&immutable=1"
        conn = sqlite3.connect(uri, uri=True)
        try:
            cur = conn.cursor()
            rows = cur.execute(
                "SELECT id, node_type, org, title, summary, operator_tags_json, obstruction_tags_json, is_verified_cert "
                "FROM nodes WHERE node_type IN ('exact_operator', 'obstruction', 'repo') "
                "ORDER BY CASE node_type WHEN 'exact_operator' THEN 0 WHEN 'obstruction' THEN 1 ELSE 2 END, id"
            ).fetchall()
            added = 0
            for nid, ntype, org, title, summary, op_json, obs_json, is_cert in rows:
                sqlite_scanned += 1
                blob = " ".join(str(x or "") for x in (nid, org, title, summary, op_json, obs_json))
                if not is_public_clean(blob, extra_patterns=extra_exclude_patterns):
                    sqlite_excluded += 1
                    continue
                if added >= max_sqlite_nodes:
                    continue
                clean_id = f"rag:{nid}"
                if clean_id in seen_ids:
                    continue
                org_str = str(org or "Foundation-0")
                if org_str not in ALLOWED_PUBLIC_ORGS:
                    org_str = "Foundation-0"
                op_tags = tuple(sorted(set(json.loads(op_json or "[]"))))
                obs_tags = tuple(sorted(set(json.loads(obs_json or "[]"))))
                prims = tuple(sorted(set(extract_bare_primitives(blob)) | set(op_tags)))
                if not prims:
                    prims = ("rag_public_node",)
                obstructions: dict[str, Fraction] = {}
                cancellations: dict[str, Fraction] = {}
                ctypes: dict[str, str] = {}
                for ot in obs_tags[:3]:
                    if is_public_clean(ot, extra_patterns=extra_exclude_patterns):
                        obstructions[ot] = Fraction(1, 1)
                        ctypes[ot] = "signed_vector"
                if ntype == "exact_operator":
                    cancellations[str(nid).replace("op:", "")] = Fraction(-1, 1)
                    ctypes[str(nid).replace("op:", "")] = "signed_vector"
                ts += 1
                seen_ids.add(clean_id)
                added += 1
                cards.append(
                    OperatorCard(
                        id=clean_id,
                        repo=f"{org_str}/{str(nid).split('/')[-1]}",
                        org=org_str,
                        pillar="pure_math_formal" if ntype != "obstruction" else "verification_swarm",
                        title=str(title or nid)[:120],
                        timestamp_order=ts,
                        bare_primitives=prims,
                        invariants=op_tags[:4] or (str(ntype),),
                        scaling_law="rag_indexed_operator",
                        obstructions=obstructions,
                        cancellations=cancellations,
                        channel_types=ctypes,
                        provenance_kind="live_workspace_digest",
                        provenance_sha=hashlib.sha256(blob.encode("utf-8")).hexdigest()[:16],
                        status="VERIFIED" if is_cert else "PARTIAL",
                        lexical_terms=extract_surface_tokens(
                            f"{title} {summary}",
                            limit=14,
                            extra_exclude_patterns=extra_exclude_patterns,
                        ),
                    )
                )
        finally:
            conn.close()

    # 3. Sanitized public frontier portals (headings only, strict privacy filter)
    portals_scanned = 0
    portals_excluded = 0
    if portals_path is not None and portals_path.is_file():
        text = portals_path.read_text(encoding="utf-8", errors="ignore")
        blocks = re.split(r"(?m)^##\s+", text)
        added_p = 0
        for blk in blocks[1:]:
            portals_scanned += 1
            excerpt = blk[:1200]
            if not is_public_clean(excerpt, extra_patterns=extra_exclude_patterns):
                portals_excluded += 1
                continue
            if added_p >= max_portals:
                continue
            first_line = excerpt.splitlines()[0].strip()
            prims = extract_bare_primitives(excerpt)
            if len(prims) < 2:
                continue
            pid = f"portal:{hashlib.sha256(first_line.encode('utf-8')).hexdigest()[:10]}"
            if pid in seen_ids:
                continue
            ts += 1
            seen_ids.add(pid)
            added_p += 1
            cards.append(
                OperatorCard(
                    id=pid,
                    repo="Foundation-0/frontier-portals",
                    org="Foundation-0",
                    pillar="pure_math_formal",
                    title=re.sub(r"[^A-Za-z0-9 _:/()+-]", "", first_line)[:100],
                    timestamp_order=ts,
                    bare_primitives=prims,
                    invariants=("public_literature_portal",),
                    scaling_law="sanitized_portal_extract",
                    provenance_kind="live_workspace_digest",
                    provenance_sha=hashlib.sha256(excerpt.encode("utf-8")).hexdigest()[:16],
                    status="PARTIAL",
                    lexical_terms=extract_surface_tokens(
                        excerpt,
                        limit=14,
                        extra_exclude_patterns=extra_exclude_patterns,
                    ),
                )
            )

    # Final fail-closed leak audit across every serialized card
    full_blob = json.dumps([c.to_dict() for c in cards], sort_keys=True)
    leaks = find_private_leaks(full_blob, extra_patterns=extra_exclude_patterns)
    if leaks:
        raise ValueError(f"Ingested corpus failed public-hygiene audit: {leaks[:5]!r}")

    return IngestReport(
        cards=tuple(cards),
        scanned_repos=scanned_repos,
        skipped_private_repos=skipped_private,
        sqlite_rows_scanned=sqlite_scanned,
        sqlite_rows_excluded_private=sqlite_excluded,
        portals_scanned=portals_scanned,
        portals_excluded_private=portals_excluded,
        final_leak_count=len(leaks),
    )


def build_public_portfolio_corpus() -> tuple[list[OperatorCard], list[dict[str, Any]], list[tuple[str, str, str]]]:
    """Return the hand-authored curated fixture corpus (42 cards),
    12 curated multi-repo convergence fixtures (7 single-partner and 5 multi-partner,
    including 4 Borromean 3-way and 3 cyclic/mutual-duality cases), and pre-existing
    filled triangles.

    Curated-fixture provenance notice:
      Every card in this function is hand-authored (`provenance_kind="curated_fixture"`,
      `provenance_sha=""`, synthetic `fixture_tag="fixture:..."`). Because obstruction
      weights, cancellation weights, and complementary `aux:` channels are encoded
      manually rather than extracted automatically from timestamped git revisions at
      each cutoff, numeric `timestamp_order` cutoffs perform controlled replay filtering
      over the fixture pool and do not establish pre-cutoff historical availability.
    """
    cards: list[OperatorCard] = [
        # --- Early foundational operators (t = 1..15) ---
        OperatorCard(
            id="math0:hadamard_orth_rotation",
            repo="Foundation-0/math0",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Walsh-Hadamard Orthogonal Rotation and Spectral Spread",
            timestamp_order=5,
            bare_primitives=("hadamard_orthogonal_rot", "spectral_anisotropy_spread", "orthogonal_gauge"),
            invariants=("Q^T Q = I", "O(d log d) butterfly"),
            scaling_law="O(d log d) exact unitary transform",
            cancellations={
                "spectral_anisotropy": Fraction(-1, 1),
                "aux:commutator_drift": Fraction(2, 1),
            },
            channel_types={
                "spectral_anisotropy": "spectral_manifold",
                "aux:commutator_drift": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0math0hadamard05",
            status="VERIFIED",
            citations=(),
            lexical_terms=("hadamard", "orthogonal", "butterfly", "transform", "spread"),
        ),
        OperatorCard(
            id="bayt-al-hikma:stern_brocot_mediant",
            repo="Foundation-0/bayt-al-hikma",
            org="Foundation-0",
            pillar="historical_heritage",
            title="Stern-Brocot Exact Mediant Rational Scale Synthesis",
            timestamp_order=6,
            bare_primitives=("stern_brocot_rational_scale", "exact_rational_approximation", "curvature_cancellation"),
            invariants=("ad - bc = 1", "52.52x error cut vs dyadic at Q=256"),
            scaling_law="O(1/Q^2) Diophantine convergence",
            cancellations={
                "dyadic_scale_rounding": Fraction(-1, 32),
            },
            channel_types={
                "dyadic_scale_rounding": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0baytbrocot06",
            status="VERIFIED",
            citations=(),
            lexical_terms=("horology", "mediant", "fraction", "brocot", "continued"),
        ),
        OperatorCard(
            id="pc-wsc:wishart_pullback_precond",
            repo="Moissanite-Labs/pc-wsc",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Damped Wishart Pullback Metric g_a = J^T J + a I and Ordered (WD)Q Preconditioning",
            timestamp_order=8,
            bare_primitives=("wishart_pullback_metric", "commutator_obstruction", "spectral_anisotropy_spread"),
            invariants=("det(J^T J + a I) > 0", "R_drift(theta, a) = cos^2 + ((1+a)/a)^2 sin^2"),
            scaling_law="kappa bounded by (1 + a)/a at a_rel = 1/20",
            obstructions={
                "attribution_manifold_validation": Fraction(1, 20),
            },
            cancellations={
                "spectral_anisotropy": Fraction(-1, 1),
                "aux:commutator_drift": Fraction(-2, 1),
                "singular_jacobian_pullback": Fraction(-1, 20),
                "adapter_forgetting_drift": Fraction(-1, 20),
            },
            channel_types={
                "attribution_manifold_validation": "spectral_manifold",
                "spectral_anisotropy": "spectral_manifold",
                "aux:commutator_drift": "spectral_manifold",
                "singular_jacobian_pullback": "spectral_manifold",
                "adapter_forgetting_drift": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlpcwscwishart08",
            status="VERIFIED",
            citations=(),
            lexical_terms=("wishart", "preconditioner", "hessian", "jacobian", "damped"),
        ),
        OperatorCard(
            id="siliquant:heteroscedastic_quant_wall",
            repo="Moissanite-Labs/siliquant",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Heteroscedastic Channel-Spike Low-Bit Quantization Wall",
            timestamp_order=10,
            bare_primitives=("spectral_anisotropy_spread", "commutator_obstruction", "low_bit_rounding"),
            invariants=("[Q, D] != 0 commutator gap", "3550x isolated spike amplification"),
            scaling_law="SQNR degrades without joint rotation and diagonal whitening",
            obstructions={
                "spectral_anisotropy": Fraction(2, 1),
            },
            channel_types={
                "spectral_anisotropy": "spectral_manifold",
                "aux:commutator_drift": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlsiliquantwall10",
            status="PARTIAL",
            citations=(),
            lexical_terms=("quantization", "activation", "spike", "rounding", "perplexity"),
        ),
        OperatorCard(
            id="holosphere:su2_cayley_holonomy_scan",
            repo="Moissanite-Labs/holosphere",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Non-Abelian SU(2) / 2I Binary-Icosahedral Cayley Holonomy Scan",
            timestamp_order=11,
            bare_primitives=("su2_cayley_holonomy", "non_abelian_group_transport", "unit_norm_preservation"),
            invariants=("|q| = 1 exact on S^3", "A_5 word-problem 92.38%"),
            scaling_law="O(log L) associative parallel prefix scan",
            cancellations={
                "state_group_expressivity": Fraction(-1, 1),
                "aux:norm_drift": Fraction(2, 1),
            },
            channel_types={
                "state_group_expressivity": "spectral_manifold",
                "aux:norm_drift": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlholospheresu211",
            status="VERIFIED",
            citations=(),
            lexical_terms=("quaternion", "holonomy", "warp", "icosahedral", "cayley"),
        ),
        OperatorCard(
            id="holoemit:zero_spill_secded_kernel",
            repo="Moissanite-Labs/holoemit",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Zero-Spill Register-Resident Bitpacked Kernel and A_16 SECDED Packing",
            timestamp_order=12,
            bare_primitives=("zero_spill_register_kernel", "bitpacked_sram_layout", "gf2_parity_algebra"),
            invariants=("0 register spills", "L3 cache residency <= 24 MiB"),
            scaling_law="bandwidth-bound roofline elimination",
            cancellations={
                "memory_footprint": Fraction(-1, 1),
                "aux:packing_waste": Fraction(2, 1),
            },
            channel_types={
                "memory_footprint": "memory_hierarchy",
                "aux:packing_waste": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlholoemitspill12",
            status="VERIFIED",
            citations=(),
            lexical_terms=("register", "ptx", "avx512", "secded", "sram"),
        ),
        OperatorCard(
            id="spectral-inertia:sylvester_hankel_farkas",
            repo="Foundation-0/spectral-inertia",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Exact-Q Sylvester-Sturm Inertia and Stieltjes-Hankel Farkas Positivity Certifier",
            timestamp_order=13,
            bare_primitives=("farkas_positivity_cone", "exact_rational_certificate", "moment_matrix_psd"),
            invariants=("H_2 >= 0, S_2 >= 0, det H_3 >= 0", "exact dual Farkas ray lambda^T b < 0"),
            scaling_law="exact rational O(m^3) LDL^T inertia",
            cancellations={
                "acausal_moment_violation": Fraction(-1, 16),
            },
            channel_types={
                "acausal_moment_violation": "physical_field",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0specinertia13",
            status="VERIFIED",
            citations=(),
            lexical_terms=("sylvester", "sturm", "hankel", "inertia", "farkas"),
        ),
        OperatorCard(
            id="weft:exact_int_merkle_rollback",
            repo="siliconcordat/weft",
            org="siliconcordat",
            pillar="optimization_quantization",
            title="Exact Scaled-Integer Fixed-Point State Arithmetic and 16-Byte Merkle Rollback",
            timestamp_order=14,
            bare_primitives=("exact_int_fixed_point", "deterministic_state_transport", "bounded_rollback"),
            invariants=("0 float64 mantissa cliff", "exact integer reversibility"),
            scaling_law="16-byte per-step state delta",
            cancellations={
                "state_group_expressivity": Fraction(-1, 1),
                "float64_mantissa_cliff": Fraction(-1, 128),
                "aux:norm_drift": Fraction(-2, 1),
            },
            channel_types={
                "state_group_expressivity": "spectral_manifold",
                "float64_mantissa_cliff": "integer_lattice",
                "aux:norm_drift": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:scweftmerkle14",
            status="VERIFIED",
            citations=(),
            lexical_terms=("merkle", "rollback", "fixedpoint", "integer", "reversible"),
        ),
        OperatorCard(
            id="siliquant:dyadic_scale_quant_error",
            repo="Moissanite-Labs/siliquant",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Dyadic Power-of-Two Quantization Scale Rounding Residual",
            timestamp_order=15,
            bare_primitives=("exact_rational_approximation", "low_bit_rounding", "curvature_cancellation"),
            invariants=("dyadic scale grid 2^-k leaves O(1/Q) residual"),
            scaling_law="scale error dominates at low group bitwidth",
            obstructions={
                "dyadic_scale_rounding": Fraction(1, 32),
            },
            channel_types={
                "dyadic_scale_rounding": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlsiliquantdyadic15",
            status="GAP",
            citations=("siliquant:heteroscedastic_quant_wall",),
            lexical_terms=("quantization", "dyadic", "scale", "group", "codebook"),
        ),
        OperatorCard(
            id="fns:static_scalar_mandelbrot_wall",
            repo="Moissanite-Labs/fractal-neural-synthesis",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Static Scalar Mandelbrot-Seed Synthesis Scale Wall and Float64 Zoom Cliff",
            timestamp_order=16,
            bare_primitives=("non_abelian_group_transport", "deterministic_state_transport", "procedural_seed"),
            invariants=("ties matched Fourier null", "float64 cliff at zoom depth 14..16"),
            scaling_law="53-bit mantissa exhaustion kills scalar deep zoom",
            obstructions={
                "state_group_expressivity": Fraction(2, 1),
                "float64_mantissa_cliff": Fraction(1, 128),
            },
            channel_types={
                "state_group_expressivity": "spectral_manifold",
                "float64_mantissa_cliff": "integer_lattice",
                "aux:norm_drift": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlfnsstatic16",
            status="FALSIFIED",
            citations=(),
            lexical_terms=("fractal", "mandelbrot", "procedural", "zoom", "synthesis"),
        ),
        OperatorCard(
            id="silikernels:detreduce_fixed_point",
            repo="Moissanite-Labs/silikernels",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="127-Bit Scaled-Integer DetReduce Permutation-Invariant Reduction Kernel",
            timestamp_order=17,
            bare_primitives=("exact_int_fixed_point", "permutation_invariant_reduction", "zero_spill_register_kernel"),
            invariants=("0-bit drift across arbitrary Split-K permutations", "<1 ULP floor bracket"),
            scaling_law="O(N) associative integer accumulation",
            cancellations={
                "bf16_splitk_tie_drift": Fraction(-1, 128),
            },
            channel_types={
                "bf16_splitk_tie_drift": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlsilikernelsdet17",
            status="VERIFIED",
            citations=("holoemit:zero_spill_secded_kernel", "siliquant:heteroscedastic_quant_wall"),
            lexical_terms=("detreduce", "splitk", "accumulator", "associative", "cuda"),
        ),
        OperatorCard(
            id="incentre-lattices:d4_e8_spherical_shell",
            repo="Foundation-0/incentre-lattices",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Exact D4 (24-Root) and E8 (240-Root) Spherical Lattice Shell Codebooks",
            timestamp_order=18,
            bare_primitives=("spherical_lattice_packing", "ternary_multiplier_free", "bitpacked_sram_layout"),
            invariants=("24 roots in R^4 at 2.0 bpw", "240 roots in R^8 <= 2.0 bpw", "zero hypercube corner waste"),
            scaling_law="optimal kissing-number spherical packing",
            cancellations={
                "memory_footprint": Fraction(-1, 1),
                "mul_energy_cost": Fraction(-1, 1),
                "aux:packing_waste": Fraction(-2, 1),
            },
            channel_types={
                "memory_footprint": "memory_hierarchy",
                "mul_energy_cost": "memory_hierarchy",
                "aux:packing_waste": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0incentree818",
            status="VERIFIED",
            citations=(),
            lexical_terms=("incentre", "honeycomb", "boride", "lattice", "voronoi"),
        ),
        OperatorCard(
            id="optifab:nedo_so3_cartesian_defect",
            repo="aska-physical/optifab",
            org="aska-physical",
            pillar="physical_engineering",
            title="Cartesian Mechanical Solver SO(3) Rotational Frame Defect Under 1000x Stiffness",
            timestamp_order=19,
            bare_primitives=("so3_equivariant_precond", "cayley_menger_three_body", "gauge_invariance"),
            invariants=("35.5% to 57.0% Cartesian frame drift under SO(3) rotation"),
            scaling_law="condition number kappa scales 1000x under stiff joints",
            obstructions={
                "so3_rotational_defect": Fraction(3, 8),
            },
            cancellations={
                "non_nlp_geometric_validation": Fraction(-1, 4),
            },
            channel_types={
                "so3_rotational_defect": "physical_field",
                "non_nlp_geometric_validation": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:apoptifabso319",
            status="PARTIAL",
            citations=(),
            lexical_terms=("mechanics", "truss", "stiffness", "preconditioner", "cartesian"),
        ),
        OperatorCard(
            id="continuum:caelis_spherical_triad",
            repo="Foundation-0/continuum",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Caelis O(d)-Invariant S^{d-1} 3-Body Cayley-Menger & Woodbury Operator",
            timestamp_order=20,
            bare_primitives=("cayley_menger_three_body", "so3_equivariant_precond", "woodbury_low_rank_update", "gauge_invariance"),
            invariants=("det G_3 = 256/625 > 0", "O(N d^2) exact spherical Gram lift", "0 rotational drift"),
            scaling_law="O(N^3) -> O(N d^2) exact reduction",
            obstructions={
                "non_nlp_geometric_validation": Fraction(1, 4),
            },
            cancellations={
                "so3_rotational_defect": Fraction(-3, 8),
                "kv_cache_growth": Fraction(-1, 1),
                "aux:rank_capacity": Fraction(-2, 1),
            },
            channel_types={
                "non_nlp_geometric_validation": "spectral_manifold",
                "so3_rotational_defect": "physical_field",
                "kv_cache_growth": "memory_hierarchy",
                "aux:rank_capacity": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0continuumcaelis20",
            status="VERIFIED",
            citations=(),
            lexical_terms=("caelis", "spherical", "continuum", "triad", "equivariant"),
        ),
        OperatorCard(
            id="formal-claims-audit:existential_fiber_vacuity",
            repo="Foundation-0/formal-claims-audit",
            org="Foundation-0",
            pillar="verification_swarm",
            title="Existential Fiber-Vacuity Witness in Automated Categorical Formalization",
            timestamp_order=21,
            bare_primitives=("fiberwise_nonempty_domain", "formal_statement_fidelity", "pure_init_zero_axiom_lean"),
            invariants=("10/11 empty fibers pass weak existential statement check"),
            scaling_law="vacuous quantifier satisfaction scales with fiber count",
            obstructions={
                "empty_fiber_vacuity": Fraction(10, 11),
            },
            channel_types={
                "empty_fiber_vacuity": "formal_kernel",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0claimsaudit21",
            status="GAP",
            citations=(),
            lexical_terms=("formal", "claim", "audit", "vacuity", "quantifier"),
        ),
        OperatorCard(
            id="transverse-interp:geodesic_pullback_gi4",
            repo="Moissanite-Labs/transverse-interp",
            org="Moissanite-Labs",
            pillar="pure_math_formal",
            title="Covariant Pullback Attribution Metric g_a on Curved Representation Manifolds",
            timestamp_order=22,
            bare_primitives=("wishart_pullback_metric", "geodesic_attribution", "spectral_anisotropy_spread"),
            invariants=("top-16 VJP inverted-U stability 0.990 at a_rel=1/20", "Holm p=0.0072"),
            scaling_law="a=0 collapses (kappa=10^12), a=1/20 optimal",
            obstructions={
                "singular_jacobian_pullback": Fraction(1, 20),
                "patch_drift_closure": Fraction(1, 20),
            },
            cancellations={
                "attribution_manifold_validation": Fraction(-1, 20),
            },
            channel_types={
                "singular_jacobian_pullback": "spectral_manifold",
                "patch_drift_closure": "spectral_manifold",
                "attribution_manifold_validation": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mltransversegi422",
            status="VERIFIED",
            citations=(),
            lexical_terms=("geodesic", "interpretability", "attribution", "pullback", "vjp"),
        ),
        OperatorCard(
            id="math0:fiberwise_domain_nonempty",
            repo="Foundation-0/math0",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Constructive Fin-Indexed Non-Empty Fiberwise Domain Certificates in Pure-Init Lean",
            timestamp_order=23,
            bare_primitives=("fiberwise_nonempty_domain", "pure_init_zero_axiom_lean", "formal_statement_fidelity"),
            invariants=("every fiber Fin 11 explicitly inhabited", "0 propext/choice axioms"),
            scaling_law="O(F) constructive fiber inhabitance witness",
            cancellations={
                "empty_fiber_vacuity": Fraction(-10, 11),
            },
            channel_types={
                "empty_fiber_vacuity": "formal_kernel",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0math0fiber23",
            status="VERIFIED",
            citations=("math0:hadamard_orth_rotation", "ground0:provenance_ledger_anchor"),
            lexical_terms=("fiberwise", "constructive", "inhabited", "lean", "certificate"),
        ),
        OperatorCard(
            id="optifab:acausal_dispersion_leak",
            repo="aska-physical/optifab",
            org="aska-physical",
            pillar="physical_engineering",
            title="Acausal Dispersion and Scattering Moment Consistency Gap in Physical Design",
            timestamp_order=24,
            bare_primitives=("farkas_positivity_cone", "moment_matrix_psd", "physical_causality"),
            invariants=("unconstrained parameter fits violate causal positivity cones"),
            scaling_law="moment inequalities tighten with degree m",
            obstructions={
                "acausal_moment_violation": Fraction(1, 16),
            },
            channel_types={
                "acausal_moment_violation": "physical_field",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:apoptifabdisp24",
            status="GAP",
            citations=("optifab:nedo_so3_cartesian_defect",),
            lexical_terms=("dispersion", "scattering", "causality", "physical", "moment"),
        ),
        OperatorCard(
            id="math0:p11_lumpability_telescope",
            repo="Foundation-0/math0",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Exact Coarse-Graining Lumpability Telescope Bound ||Pi Phi^T - bar_Phi^T Pi||_1 <= T ||R||_1",
            timestamp_order=24,
            bare_primitives=("coarse_graining_lumpability", "exact_rational_certificate", "pure_init_zero_axiom_lean"),
            invariants=("||Pi Phi^T - bar_Phi^T Pi||_1 <= T ||R||_1", "l1 capacity monotonicity"),
            scaling_law="linear horizon bound in commutator defect ||R||_1",
            cancellations={
                "kv_cache_growth": Fraction(-1, 1),
                "lumpability_drift": Fraction(-1, 20),
                "aux:rank_capacity": Fraction(2, 1),
            },
            channel_types={
                "kv_cache_growth": "memory_hierarchy",
                "lumpability_drift": "spectral_manifold",
                "aux:rank_capacity": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0math0p1124",
            status="VERIFIED",
            citations=("math0:fiberwise_domain_nonempty",),
            lexical_terms=("lumpability", "coarse", "telescope", "markov", "capacity"),
        ),
        OperatorCard(
            id="math0:pure_init_kernel_core",
            repo="Foundation-0/math0",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Pure-Init Constructive Integer and Rational Ring Core for Zero-Axiom Proofs",
            timestamp_order=25,
            bare_primitives=("pure_init_zero_axiom_lean", "ef_quotient_compression", "formal_statement_fidelity"),
            invariants=("0 Mathlib deps", "constructive signed Z ring"),
            scaling_law="reusable O(1) factored lemma primitives",
            obstructions={
                "hidden_propext_leak": Fraction(1, 16),
            },
            cancellations={
                "constructive_int_ring": Fraction(-1, 1),
            },
            channel_types={
                "hidden_propext_leak": "formal_kernel",
                "constructive_int_ring": "formal_kernel",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0math0pureinit25",
            status="VERIFIED",
            citations=("math0:fiberwise_domain_nonempty",),
            lexical_terms=("pureinit", "ring", "constructive", "lean", "kernel"),
        ),
        OperatorCard(
            id="math0:strang_bch_commutator",
            repo="Foundation-0/math0",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Palindromic Strang-BCH Symmetric Splitting and Exact 2-Cycle Closure",
            timestamp_order=25,
            bare_primitives=("strang_bch_splitting", "commutator_obstruction", "time_reversal_symmetry"),
            invariants=("first-order commutator cancels identically", "O(dt^2) palindromic error"),
            scaling_law="second-order convergence 2.0001 vs non-palindromic 1.0403",
            cancellations={
                "first_order_pulse_drift": Fraction(-1, 8),
            },
            channel_types={
                "first_order_pulse_drift": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0math0strang25",
            status="VERIFIED",
            citations=("math0:hadamard_orth_rotation",),
            lexical_terms=("strang", "palindromic", "splitting", "commutator", "bch"),
        ),
        OperatorCard(
            id="continuum:pulsed_wave_tr_asymmetry",
            repo="Foundation-0/continuum",
            org="Foundation-0",
            pillar="pure_math_formal",
            title="Driven Pulsed-Wave Operator Non-Commutativity and Time-Reversal Asymmetry",
            timestamp_order=26,
            bare_primitives=("strang_bch_splitting", "commutator_obstruction", "time_reversal_symmetry"),
            invariants=("Delta_TR = 2.13431 under driven Q o W_a o D", "undriven decays to 0"),
            scaling_law="3-regime dichotomy: commuting attractor / NESS / causal horizon",
            obstructions={
                "first_order_pulse_drift": Fraction(1, 8),
            },
            channel_types={
                "first_order_pulse_drift": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0contpulsed26",
            status="PARTIAL",
            citations=("continuum:caelis_spherical_triad",),
            lexical_terms=("pulsed", "wave", "asymmetry", "attractor", "horizon"),
        ),
        OperatorCard(
            id="hone:l3_ternary_bandwidth_wall",
            repo="Moissanite-Labs/hone",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Compact Local-Device L3 Cache Residency and Floating-Point Multiplier Wall",
            timestamp_order=26,
            bare_primitives=("ternary_multiplier_free", "zero_spill_register_kernel", "bitpacked_sram_layout"),
            invariants=("23.82 MiB core must fit 24 MiB L3", "eliminate FP multiply bottlenecks"),
            scaling_law="L3 residency unlocks >2.8x single-thread CPU throughput",
            obstructions={
                "memory_footprint": Fraction(2, 1),
                "mul_energy_cost": Fraction(1, 1),
            },
            channel_types={
                "memory_footprint": "memory_hierarchy",
                "mul_energy_cost": "memory_hierarchy",
                "aux:packing_waste": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlhonel3wall26",
            status="PARTIAL",
            citations=(),
            lexical_terms=("cache", "ternary", "bandwidth", "edge", "compact"),
        ),
        OperatorCard(
            id="siliqwen:bf16_splitk_tie_drift",
            repo="Moissanite-Labs/siliqwen",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="1-ULP BF16 Pre-Router Tie Flip and Non-Associative Split-K Drift",
            timestamp_order=27,
            bare_primitives=("exact_int_fixed_point", "permutation_invariant_reduction", "low_bit_rounding"),
            invariants=("1/128 ULP perturbs 1/1024 router tie", "permutation drift across Split-K"),
            scaling_law="tie sensitivity grows with MoE expert boundary density",
            obstructions={
                "bf16_splitk_tie_drift": Fraction(1, 128),
            },
            channel_types={
                "bf16_splitk_tie_drift": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlsiliqwenulp27",
            status="GAP",
            citations=("siliquant:heteroscedastic_quant_wall",),
            lexical_terms=("bf16", "router", "ulp", "tie", "drift"),
        ),
        OperatorCard(
            id="verge:m9_lean_axiom_auditor",
            repo="Foundation-0/verge",
            org="Foundation-0",
            pillar="verification_swarm",
            title="Live Lean 4 Kernel Proof-Term Axiom Footprint & Dead-Hypothesis Auditor",
            timestamp_order=29,
            bare_primitives=("pure_init_zero_axiom_lean", "ef_quotient_compression", "lakatos_rref_tightening"),
            invariants=("160.88x EF reuse on VergeCore", "2675.75x on HoneCore", "catches hidden propext"),
            scaling_law="O(DAG nodes) exact .olean environment inspection",
            obstructions={
                "constructive_int_ring": Fraction(1, 1),
            },
            cancellations={
                "hidden_propext_leak": Fraction(-1, 16),
            },
            channel_types={
                "constructive_int_ring": "formal_kernel",
                "hidden_propext_leak": "formal_kernel",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0vergem929",
            status="VERIFIED",
            citations=(),
            lexical_terms=("verge", "auditor", "olean", "axiom", "frege"),
        ),
        OperatorCard(
            id="hone:h7_wishart_orthogonal_patch",
            repo="Moissanite-Labs/hone",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Kilobyte Wishart-Orthogonal Hot-Swappable Adapter Patches (820.6x Drift Cut)",
            timestamp_order=29,
            bare_primitives=("wishart_pullback_metric", "geodesic_attribution", "woodbury_low_rank_update"),
            invariants=("+0.0008 PPL drift vs LoRA", "301.93 KiB patch", "6.50 ms hot-swap"),
            scaling_law="scale-invariant Wishart drift ratio across 131M to 30B",
            obstructions={
                "adapter_forgetting_drift": Fraction(1, 20),
            },
            cancellations={
                "patch_drift_closure": Fraction(-1, 20),
            },
            channel_types={
                "adapter_forgetting_drift": "spectral_manifold",
                "patch_drift_closure": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlhoneh729",
            status="VERIFIED",
            citations=("hone:l3_ternary_bandwidth_wall",),
            lexical_terms=("patch", "hotswap", "forgetting", "adapter", "wishart"),
        ),
        OperatorCard(
            id="hone:long_context_kv_wall",
            repo="Moissanite-Labs/hone",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Long-Context KV Memory Growth Without Certified Error-Bounded Eviction",
            timestamp_order=30,
            bare_primitives=("coarse_graining_lumpability", "woodbury_low_rank_update", "cayley_menger_three_body"),
            invariants=("naive KV eviction lacks worst-case recall defect certificate"),
            scaling_law="O(T d) KV footprint overflows edge L3/RAM",
            obstructions={
                "kv_cache_growth": Fraction(2, 1),
                "lumpability_drift": Fraction(1, 20),
            },
            channel_types={
                "kv_cache_growth": "memory_hierarchy",
                "lumpability_drift": "spectral_manifold",
                "aux:rank_capacity": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlhonekv30",
            status="GAP",
            citations=("hone:l3_ternary_bandwidth_wall",),
            lexical_terms=("context", "kvcache", "memory", "eviction", "compression"),
        ),
        # --- Documented FALSIFIED negative-control dead-ends (testing status firewall!) ---
        OperatorCard(
            id="hone:h14a_contractive_falsified",
            repo="Moissanite-Labs/hone",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Falsified Contractive Implicit-Adjoint LM Replacement (+8.025 PPL Blowup)",
            timestamp_order=28,
            bare_primitives=("quorum_quenching_contraction", "implicit_adjoint_wall"),
            invariants=("FALSIFIED: +8.025 PPL > +1.5 kill gate even with contraction"),
            scaling_law="truncation + step-inversion error compounds on LM heads",
            cancellations={
                "kv_cache_growth": Fraction(-2, 1),
                "memory_footprint": Fraction(-2, 1),
            },
            channel_types={
                "kv_cache_growth": "memory_hierarchy",
                "memory_footprint": "memory_hierarchy",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlhoneh14afail28",
            status="FALSIFIED",
            citations=("hone:l3_ternary_bandwidth_wall",),
            lexical_terms=("contractive", "adjoint", "memory", "kvcache", "cache"),
        ),
        OperatorCard(
            id="transverse-interp:gi1_nominal_pt_falsified",
            repo="Moissanite-Labs/transverse-interp",
            org="Moissanite-Labs",
            pillar="pure_math_formal",
            title="Falsified Nominal-Alpha Exponential Parallel-Transport Steering (Overshoot Wall)",
            timestamp_order=21,
            bare_primitives=("geodesic_overshoot_wall",),
            invariants=("FALSIFIED: nominal-alpha Exp overshoots arctan(alpha) saturation"),
            scaling_law="off-manifold excursion grows linearly in nominal alpha",
            cancellations={
                "so3_rotational_defect": Fraction(-3, 8),
                "spectral_anisotropy": Fraction(-2, 1),
            },
            channel_types={
                "so3_rotational_defect": "physical_field",
                "spectral_anisotropy": "spectral_manifold",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mltransgi1fail21",
            status="FALSIFIED",
            citations=(),
            lexical_terms=("geodesic", "steering", "manifold", "rotation", "transport"),
        ),
        OperatorCard(
            id="siliquant:undamped_inv_dmin_falsified",
            repo="Moissanite-Labs/siliquant",
            org="Moissanite-Labs",
            pillar="optimization_quantization",
            title="Falsified Undamped 1/d_min Whitening Inversion (KL Blowup 33.03)",
            timestamp_order=14,
            bare_primitives=("undamped_inversion_wall",),
            invariants=("FALSIFIED: undamped 1/d_min amplifies noise floor to KL 33.03",),
            scaling_law="diverges as minimum diagonal eigenvalue -> 0",
            cancellations={
                "spectral_anisotropy": Fraction(-2, 1),
                "dyadic_scale_rounding": Fraction(-1, 32),
            },
            channel_types={
                "spectral_anisotropy": "spectral_manifold",
                "dyadic_scale_rounding": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlsilidminfail14",
            status="FALSIFIED",
            citations=("siliquant:heteroscedastic_quant_wall",),
            lexical_terms=("quantization", "whitening", "rounding", "scale", "spike"),
        ),
        # --- Carrier-type mismatch negative control (tests anti-smuggling guard!) ---
        OperatorCard(
            id="proven-commons:http_simplex_rate_limiter",
            repo="Proven-Commons/http",
            org="Proven-Commons",
            pillar="verification_swarm",
            title="Probability-Simplex HTTP Request Rate Limiter (Incompatible Carrier Control)",
            timestamp_order=14,
            bare_primitives=("token_codepage_contract", "rate_limiting_simplex"),
            invariants=("simplex probabilities sum to 1"),
            scaling_law="O(1) sliding window bucket",
            cancellations={
                "spectral_anisotropy": Fraction(-2, 1),
                "memory_footprint": Fraction(-2, 1),
            },
            channel_types={
                "spectral_anisotropy": "simplex",  # Mismatched with spectral_manifold!
                "memory_footprint": "simplex",     # Mismatched with memory_hierarchy!
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:pchttprate14",
            status="VERIFIED",
            citations=(),
            lexical_terms=("quantization", "spike", "cache", "bandwidth", "memory"),
        ),
        # --- Vocabulary-smuggling public distractors (high surface lexical overlap, disjoint bare primitives!) ---
        OperatorCard(
            id="gravity:kids1000_cosmology_residual",
            repo="Foundation-0/gravity",
            org="Foundation-0",
            pillar="physical_engineering",
            title="KiDS-1000 Weak-Lensing Spectral Dimension Residual Audit",
            timestamp_order=9,
            bare_primitives=("cosmological_lensing_survey",),
            invariants=("d_s = 0.94 observed lensing residual"),
            scaling_law="redshift-binned angular correlation",
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0gravitykids09",
            status="VERIFIED",
            citations=(),
            lexical_terms=("spectral", "drift", "asymmetry", "wave", "horizon", "dispersion", "causality", "moment"),
        ),
        OperatorCard(
            id="point-charges:maxwell_eight_charge_equilibria",
            repo="Foundation-0/point-charges",
            org="Foundation-0",
            pillar="physical_engineering",
            title="Eight-Charge Electrostatic Maxwell Equilibria and Potential Saddle Audit",
            timestamp_order=11,
            bare_primitives=("electrostatic_coulomb_saddle",),
            invariants=("Earnshaw saddle instability in R^3"),
            scaling_law="O(N^2) pairwise Coulomb energy",
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0ptcharges11",
            status="VERIFIED",
            citations=(),
            lexical_terms=("lattice", "voronoi", "spherical", "stiffness", "mechanics", "cartesian", "rotation"),
        ),
        OperatorCard(
            id="silitok:bos_prefix_contract",
            repo="Moissanite-Labs/silitok",
            org="Moissanite-Labs",
            pillar="verification_swarm",
            title="Fail-Closed Tokenizer BOS Prefix and Token-Weighted NLL Contract",
            timestamp_order=13,
            bare_primitives=("token_codepage_contract",),
            invariants=("exact BOS alignment across 262K vocab"),
            scaling_law="O(L) prefix verification",
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlsilitokbos13",
            status="VERIFIED",
            citations=(),
            lexical_terms=("quantization", "perplexity", "context", "compression", "drift", "router", "bf16"),
        ),
        OperatorCard(
            id="tokenpage:agent_codepage_codec",
            repo="Moissanite-Labs/tokenpage",
            org="Moissanite-Labs",
            pillar="verification_swarm",
            title="Agent-to-Agent Compact Byte-Table Codepage Encoding",
            timestamp_order=15,
            bare_primitives=("token_codepage_contract",),
            invariants=("bijective byte-to-concept table"),
            scaling_law="O(1) lookup table",
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mltokenpage15",
            status="VERIFIED",
            citations=("silitok:bos_prefix_contract",),
            lexical_terms=("codebook", "compression", "cache", "context", "memory", "kvcache", "eviction"),
        ),
        OperatorCard(
            id="proven-commons:cbor_canonical_codec",
            repo="Proven-Commons/cbor",
            org="Proven-Commons",
            pillar="verification_swarm",
            title="Canonical CBOR Deterministic Wire Encoding in Verified Rust/Lean",
            timestamp_order=16,
            bare_primitives=("wire_serialization_codec",),
            invariants=("RFC 8949 deterministic canonical bytes"),
            scaling_law="O(N) single-pass codec",
            provenance_kind="curated_fixture",
            fixture_tag="fixture:pccbor16",
            status="VERIFIED",
            citations=(),
            lexical_terms=("formal", "lean", "certificate", "kernel", "constructive", "audit", "claim"),
        ),
        OperatorCard(
            id="ml-os:host_thermal_governor",
            repo="Moissanite-Labs/ml-os",
            org="Moissanite-Labs",
            pillar="physical_engineering",
            title="Mobile Workstation Thermal Envelope and Memory Backpressure Governor",
            timestamp_order=17,
            bare_primitives=("host_thermal_envelope",),
            invariants=("blocks OOM below MemAvailable threshold"),
            scaling_law="delay-bandwidth control loop",
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlmlosgov17",
            status="VERIFIED",
            citations=(),
            lexical_terms=("memory", "cache", "bandwidth", "edge", "compact", "register", "sram"),
        ),
        OperatorCard(
            id="aletheia:qsi_contraction_guard",
            repo="Foundation-0/aletheia",
            org="Foundation-0",
            pillar="verification_swarm",
            title="Full-Rank Multi-Channel Gershgorin Quorum Quenching Contraction",
            timestamp_order=18,
            bare_primitives=("quorum_quenching_contraction", "pure_init_zero_axiom_lean", "exact_int_fixed_point"),
            invariants=("rho_inf = 4/7 < 1", "0-bit permutation drift with DetReduce"),
            scaling_law="exact finite-step extinction in <= ||x||_inf steps",
            obstructions={
                "multi_channel_timing_drift": Fraction(1, 16),
            },
            cancellations={
                "rank_deficient_evasion": Fraction(-1, 1),
            },
            channel_types={
                "multi_channel_timing_drift": "integer_lattice",
                "rank_deficient_evasion": "rate_channel",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0aletheiaqsi18",
            status="VERIFIED",
            citations=(),
            lexical_terms=("gershgorin", "contraction", "quorum", "channel", "fixedpoint"),
        ),
        OperatorCard(
            id="venturi-collars:boundary_layer_attachment",
            repo="aska-physical/venturi-collars",
            org="aska-physical",
            pillar="physical_engineering",
            title="Coanda-Venturi Pressure-Gradient Boundary-Layer Attachment",
            timestamp_order=20,
            bare_primitives=("fluid_boundary_attachment",),
            invariants=("counter-rotating swirl cancellation Omega_1 + Omega_2 = 0"),
            scaling_law="Froude/Strouhal dimensionless boundary",
            provenance_kind="curated_fixture",
            fixture_tag="fixture:apventuri20",
            status="VERIFIED",
            citations=(),
            lexical_terms=("wave", "pulsed", "asymmetry", "attractor", "drift", "splitting", "commutator"),
        ),
        OperatorCard(
            id="ground0:provenance_ledger_anchor",
            repo="Foundation-0/ground0",
            org="Foundation-0",
            pillar="verification_swarm",
            title="Cryptographic Originating-Commit Proof Provenance Ledger",
            timestamp_order=22,
            bare_primitives=("pure_init_zero_axiom_lean", "formal_statement_fidelity"),
            invariants=("immutable SHA-256 commit-to-theorem binding"),
            scaling_law="O(1) hash verification per theorem",
            provenance_kind="curated_fixture",
            fixture_tag="fixture:f0ground0anchor22",
            status="VERIFIED",
            citations=("formal-claims-audit:existential_fiber_vacuity",),
            lexical_terms=("provenance", "ledger", "lean", "axiom", "kernel", "verge", "auditor"),
        ),
        OperatorCard(
            id="silisense:edp_physics_metrology",
            repo="Moissanite-Labs/silisense",
            org="Moissanite-Labs",
            pillar="physical_engineering",
            title="Fail-Closed Silicon Energy-Delay-Product (EDP) Rail Metrology",
            timestamp_order=23,
            bare_primitives=("silicon_edp_metrology", "zero_spill_register_kernel"),
            invariants=("direct hardware joules-per-token verification"),
            scaling_law="EDP = J/tok * latency",
            obstructions={
                "unverified_energy_proxy": Fraction(1, 8),
            },
            cancellations={
                "multi_channel_timing_drift": Fraction(-1, 16),
            },
            channel_types={
                "unverified_energy_proxy": "physical_field",
                "multi_channel_timing_drift": "integer_lattice",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlsilisense23",
            status="VERIFIED",
            citations=("ml-os:host_thermal_governor",),
            lexical_terms=("energy", "silicon", "metrology", "thermal", "joules", "roofline"),
        ),
        OperatorCard(
            id="sililoop:riccati_loop_stability",
            repo="Moissanite-Labs/sililoop",
            org="Moissanite-Labs",
            pillar="architecture_silicon",
            title="Contractive Double-GS Riccati Loop-Transformer Stability Gate",
            timestamp_order=24,
            bare_primitives=("quorum_quenching_contraction", "su2_cayley_holonomy", "coarse_graining_lumpability"),
            invariants=("G_3 <= 2 Riccati stability bound across K loop iterations"),
            scaling_law="contractive fixed-point convergence O(L^k)",
            cancellations={
                "unverified_energy_proxy": Fraction(-1, 8),
            },
            channel_types={
                "unverified_energy_proxy": "physical_field",
            },
            provenance_kind="curated_fixture",
            fixture_tag="fixture:mlsililoop24",
            status="VERIFIED",
            citations=("holosphere:su2_cayley_holonomy_scan",),
            lexical_terms=("looped", "riccati", "contraction", "stability", "recurrent"),
        ),
    ]

    # 12 curated multi-repo convergence fixtures (7 single-partner; 5 multi-partner: 4 Borromean 3-way + 1 cyclic 3-node)
    ground_truth: list[dict[str, Any]] = [
        {
            "id": "GT-01",
            "kind": "borromean_3way",
            "query_id": "siliquant:heteroscedastic_quant_wall",
            "target_partners": ["math0:hadamard_orth_rotation", "pc-wsc:wishart_pullback_precond"],
            "cutoff_ts": 10,
            "description": "3-way Borromean cancellation of heteroscedastic quantization wall via Walsh-Hadamard rotation + Wishart (WD)Q preconditioning",
        },
        {
            "id": "GT-02",
            "kind": "borromean_3way",
            "query_id": "hone:l3_ternary_bandwidth_wall",
            "target_partners": ["holoemit:zero_spill_secded_kernel", "incentre-lattices:d4_e8_spherical_shell"],
            "cutoff_ts": 26,
            "description": "3-way Borromean L3 residency via zero-spill bitpacked kernel + D4/E8 spherical lattice packing",
        },
        {
            "id": "GT-03",
            "kind": "borromean_3way",
            "query_id": "fns:static_scalar_mandelbrot_wall",
            "target_partners": ["holosphere:su2_cayley_holonomy_scan", "weft:exact_int_merkle_rollback"],
            "cutoff_ts": 16,
            "description": "Dead-end resurrection of FALSIFIED static FNS via SU(2) Cayley holonomy + Weft exact integer arithmetic",
        },
        {
            "id": "GT-04",
            "kind": "borromean_3way",
            "query_id": "hone:long_context_kv_wall",
            "target_partners": ["continuum:caelis_spherical_triad", "math0:p11_lumpability_telescope"],
            "cutoff_ts": 30,
            "description": "3-way Borromean certified context compression via P11 lumpability telescope + Caelis Woodbury spherical update",
        },
        {
            "id": "GT-05",
            "kind": "cyclic_duality",
            "query_id": "verge:m9_lean_axiom_auditor",
            "target_partners": ["math0:pure_init_kernel_core"],
            "cutoff_ts": 29,
            "description": "Cross-repo mutual 2-cycle: Verge M9 catches hidden propext in math0 while math0 supplies constructive ring primitives to Verge",
        },
        {
            "id": "GT-06",
            "kind": "cyclic_retrodictive",
            "query_id": "hone:h7_wishart_orthogonal_patch",
            "target_partners": ["pc-wsc:wishart_pullback_precond", "transverse-interp:geodesic_pullback_gi4"],
            "cutoff_ts": 29,
            "description": "3-node retrodictive cycle unifying Wishart pullback across PC-WSC, Transverse-Interp GI-4, and Hone H7 hot-swap patches",
        },
        {
            "id": "GT-07",
            "kind": "cyclic_duality",
            "query_id": "continuum:caelis_spherical_triad",
            "target_partners": ["optifab:nedo_so3_cartesian_defect"],
            "cutoff_ts": 20,
            "description": "Cross-org mutual 2-cycle: Caelis cures OptiFab SO(3) rotational defect while OptiFab 1000x stiffness validates Caelis outside NLP",
        },
        {
            "id": "GT-08",
            "kind": "cross_org_exact",
            "query_id": "siliquant:dyadic_scale_quant_error",
            "target_partners": ["bayt-al-hikma:stern_brocot_mediant"],
            "cutoff_ts": 15,
            "description": "Stern-Brocot mediant rational scale synthesis cuts dyadic quantization scale error 52.52x",
        },
        {
            "id": "GT-09",
            "kind": "cross_org_exact",
            "query_id": "math0:fiberwise_domain_nonempty",
            "target_partners": ["formal-claims-audit:existential_fiber_vacuity"],
            "cutoff_ts": 23,
            "description": "Constructive Fin-indexed fiberwise domain certificates close existential fiber vacuity",
        },
        {
            "id": "GT-10",
            "kind": "cross_org_exact",
            "query_id": "optifab:acausal_dispersion_leak",
            "target_partners": ["spectral-inertia:sylvester_hankel_farkas"],
            "cutoff_ts": 24,
            "description": "Exact-Q Sylvester-Sturm / Stieltjes-Hankel Farkas cones exclude acausal physical dispersion tuples",
        },
        {
            "id": "GT-11",
            "kind": "cross_org_exact",
            "query_id": "siliqwen:bf16_splitk_tie_drift",
            "target_partners": ["silikernels:detreduce_fixed_point"],
            "cutoff_ts": 27,
            "description": "127-bit DetReduce scaled-integer accumulation annihilates 1-ULP BF16 Split-K router tie drift",
        },
        {
            "id": "GT-12",
            "kind": "cross_org_exact",
            "query_id": "continuum:pulsed_wave_tr_asymmetry",
            "target_partners": ["math0:strang_bch_commutator"],
            "cutoff_ts": 26,
            "description": "Palindromic Strang-BCH commutator splitting cancels first-order pulsed-wave drift",
        },
    ]

    # Pre-existing already-known triangles (explicitly filled 2-simplices so Hodge detects UNFILLED holes!)
    known_filled_triangles: list[tuple[str, str, str]] = [
        ("formal-claims-audit:existential_fiber_vacuity", "ground0:provenance_ledger_anchor", "math0:fiberwise_domain_nonempty"),
        ("ml-os:host_thermal_governor", "silitok:bos_prefix_contract", "tokenpage:agent_codepage_codec"),
    ]

    # Verify strict public hygiene before returning
    require_public_clean(json.dumps([c.to_dict() for c in cards], sort_keys=True), context="public_portfolio_corpus")
    require_public_clean(json.dumps(ground_truth, sort_keys=True), context="ground_truth_convergences")
    return cards, ground_truth, known_filled_triangles
