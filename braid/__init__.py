"""Braid: Cyclic & Multi-Way Scientific Convergence Engine.

Replaces flat DAG and pairwise-similarity discovery with:
  - Cyclic k-ary hypergraph (supports mutual dualities & retrodictive loops)
  - Exact-Q 1-key and 2-key Borromean Lock x Key obstruction solver
  - Simplicial Hodge 1-Laplacian (L_1 = B_1^T B_1 + B_2 B_2^T) harmonic hole detector
  - Cayley-Menger 3-body spherical Gram resonance operator
  - Strict public-only corpus hygiene (zero private/competition contamination)
"""
from __future__ import annotations

from braid.hypergraph import (
    BraidEngine,
    CayleyMengerResonance,
    CayleyTriad,
    CyclicHypergraph,
    HodgeHole,
    HodgeHoleDetector,
    Hyperedge,
    LockKeyResult,
    LockKeySolver,
    exact_rref_nullspace,
)
from braid.schema import (
    OperatorCard,
    VALID_CARRIERS,
    VALID_PROVENANCE_KINDS,
    VALID_STATUSES,
    cards_payload_sha256,
    find_private_leaks,
    format_fraction,
    is_public_clean,
    parse_fraction,
    require_public_clean,
)

__version__ = "0.3.0"

__all__ = [
    "__version__",
    "OperatorCard",
    "VALID_CARRIERS",
    "VALID_PROVENANCE_KINDS",
    "VALID_STATUSES",
    "cards_payload_sha256",
    "find_private_leaks",
    "format_fraction",
    "is_public_clean",
    "parse_fraction",
    "require_public_clean",
    "Hyperedge",
    "LockKeyResult",
    "HodgeHole",
    "CayleyTriad",
    "CyclicHypergraph",
    "LockKeySolver",
    "HodgeHoleDetector",
    "CayleyMengerResonance",
    "BraidEngine",
    "exact_rref_nullspace",
]
