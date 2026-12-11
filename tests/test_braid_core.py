#!/usr/bin/env python3
"""Independent R4 test suite for Braid (exact-Q algebra, Hodge holes, Borromean
braids, anti-smuggling carrier firewall, strict public-hygiene leak guard, and AST
zero-bare-assert verification).

Safe under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
Zero bare `assert` statements anywhere in this file.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from braid.hypergraph import (  # noqa: E402
    BraidEngine,
    CayleyMengerResonance,
    CyclicHypergraph,
    HodgeHoleDetector,
    LockKeySolver,
    exact_rref_nullspace,
)
from braid.ingestor import build_public_portfolio_corpus  # noqa: E402
from braid.schema import (  # noqa: E402
    OperatorCard,
    find_private_leaks,
    format_fraction,
    is_public_clean,
    require_public_clean,
)


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def test_dag_vs_cyclic_hypergraph() -> dict[str, Any]:
    """Verify CyclicHypergraph natively captures 2-cycles & 3-cycles forbidden in DAGs."""
    c0 = OperatorCard(
        id="n0", repo="Foundation-0/r0", org="Foundation-0", pillar="pure_math_formal",
        title="Hypothesis node", timestamp_order=1, bare_primitives=("p0",), invariants=("i0",),
        scaling_law="s0",
    )
    c1 = OperatorCard(
        id="n1", repo="Foundation-0/r1", org="Foundation-0", pillar="pure_math_formal",
        title="Refutation node", timestamp_order=2, bare_primitives=("p1",), invariants=("i1",),
        scaling_law="s1",
    )
    c2 = OperatorCard(
        id="n2", repo="Foundation-0/r2", org="Foundation-0", pillar="pure_math_formal",
        title="Tightening node", timestamp_order=3, bare_primitives=("p2",), invariants=("i2",),
        scaling_law="s2",
    )
    hg = CyclicHypergraph([c0, c1, c2])
    hg.add_directed_edge("n0", "n1")
    hg.add_directed_edge("n1", "n2")
    hg.add_directed_edge("n2", "n0")
    cycles = hg.find_directed_cycles(max_len=3)
    sccs = hg.strongly_connected_components()
    _check(("n0", "n1", "n2") in cycles, f"Expected 3-cycle in {cycles}")
    _check(["n0", "n1", "n2"] in sccs, f"Expected 3-node SCC in {sccs}")
    return {"three_cycles": len(cycles), "scc_size": len(sccs[0])}


def test_borromean_strict_pairwise_stall() -> dict[str, Any]:
    """Verify exact-Q Borromean 3-way cancellation matching BraidCore Lean witness:
    w=(2,0,0), g1=(-1,2,0), g2=(-1,-2,0) => ||w||^2=4, ||w+g1||^2=5, ||w+g2||^2=5, ||w+g1+g2||^2=0.
    """
    lock = OperatorCard(
        id="lock:borr", repo="Foundation-0/a", org="Foundation-0", pillar="pure_math_formal",
        title="Borromean Lock", timestamp_order=1, bare_primitives=("p",), invariants=("i",),
        scaling_law="s",
        obstructions={"primary": Fraction(2, 1)},
        channel_types={"primary": "signed_vector", "aux:transverse": "signed_vector"},
    )
    k1 = OperatorCard(
        id="key:b1", repo="Moissanite-Labs/b", org="Moissanite-Labs", pillar="architecture_silicon",
        title="Borromean Key 1", timestamp_order=1, bare_primitives=("p",), invariants=("i",),
        scaling_law="s",
        cancellations={"primary": Fraction(-1, 1), "aux:transverse": Fraction(2, 1)},
        channel_types={"primary": "signed_vector", "aux:transverse": "signed_vector"},
    )
    k2 = OperatorCard(
        id="key:b2", repo="siliconcordat/c", org="siliconcordat", pillar="optimization_quantization",
        title="Borromean Key 2", timestamp_order=1, bare_primitives=("p",), invariants=("i",),
        scaling_law="s",
        cancellations={"primary": Fraction(-1, 1), "aux:transverse": Fraction(-2, 1)},
        channel_types={"primary": "signed_vector", "aux:transverse": "signed_vector"},
    )
    solver = LockKeySolver(normalize_channels=False, enforce_carrier_types=True, status_firewall=True)
    r1 = solver.evaluate_single_key(lock, k1)
    r2 = solver.evaluate_single_key(lock, k2)
    r12 = solver.evaluate_borromean_pair(lock, k1, k2)
    _check(r1.initial_norm_sq == Fraction(4, 1) and r1.residual_norm_sq == Fraction(5, 1), f"Bad r1: {r1}")
    _check(r2.initial_norm_sq == Fraction(4, 1) and r2.residual_norm_sq == Fraction(5, 1), f"Bad r2: {r2}")
    _check((not r1.strict_reduction) and (not r2.strict_reduction), "Single keys must stall/worsen")
    _check(r12.exact_annihilation and r12.is_borromean and r12.residual_norm_sq == Fraction(0, 1), f"Bad r12: {r12}")
    _check(r12.reduction_ratio == Fraction(1, 1), f"Expected exact 1/1 ratio, got {r12.reduction_ratio}")
    return {
        "init_norm_sq": format_fraction(r1.initial_norm_sq),
        "single_norm_sq": [format_fraction(r1.residual_norm_sq), format_fraction(r2.residual_norm_sq)],
        "joint_norm_sq": format_fraction(r12.residual_norm_sq),
        "is_borromean": r12.is_borromean,
    }


def test_anti_smuggling_and_status_firewall() -> dict[str, Any]:
    """Verify carrier-type anti-smuggling guard AND asymmetric FALSIFIED firewall."""
    lock_ok = OperatorCard(
        id="lock:vec", repo="Foundation-0/a", org="Foundation-0", pillar="pure_math_formal",
        title="Signed Vector Lock", timestamp_order=1, bare_primitives=("p",), invariants=("i",),
        scaling_law="s",
        obstructions={"ch": Fraction(2, 1)},
        channel_types={"ch": "signed_vector"},
        status="PARTIAL",
    )
    bad_carrier = OperatorCard(
        id="key:simplex", repo="Proven-Commons/x", org="Proven-Commons", pillar="verification_swarm",
        title="Simplex Mismatch Key", timestamp_order=1, bare_primitives=("p",), invariants=("i",),
        scaling_law="s",
        cancellations={"ch": Fraction(-2, 1)},
        channel_types={"ch": "simplex"},
        status="VERIFIED",
    )
    falsified_key = OperatorCard(
        id="key:dead", repo="Moissanite-Labs/x", org="Moissanite-Labs", pillar="architecture_silicon",
        title="Falsified Dead-End Key", timestamp_order=1, bare_primitives=("p",), invariants=("i",),
        scaling_law="s",
        cancellations={"ch": Fraction(-2, 1)},
        channel_types={"ch": "signed_vector"},
        status="FALSIFIED",
    )
    falsified_lock = OperatorCard(
        id="lock:dead", repo="Moissanite-Labs/y", org="Moissanite-Labs", pillar="architecture_silicon",
        title="Falsified Dead-End Lock", timestamp_order=1, bare_primitives=("p",), invariants=("i",),
        scaling_law="s",
        obstructions={"ch": Fraction(2, 1)},
        channel_types={"ch": "signed_vector"},
        status="FALSIFIED",
    )
    verified_key = OperatorCard(
        id="key:good", repo="Foundation-0/b", org="Foundation-0", pillar="pure_math_formal",
        title="Verified Key", timestamp_order=1, bare_primitives=("p",), invariants=("i",),
        scaling_law="s",
        cancellations={"ch": Fraction(-2, 1)},
        channel_types={"ch": "signed_vector"},
        status="VERIFIED",
    )

    solver_v2 = LockKeySolver(normalize_channels=True, enforce_carrier_types=True, status_firewall=True)
    res_mismatch = solver_v2.evaluate_single_key(lock_ok, bad_carrier)
    _check((not res_mismatch.type_compatible) and (not res_mismatch.strict_reduction), "Carrier mismatch not blocked")

    res_dead_key = solver_v2.evaluate_single_key(lock_ok, falsified_key)
    _check(res_dead_key.rejected_reason == "falsified_key_blocked", "FALSIFIED key not blocked in v0.2")

    res_resurrect = solver_v2.evaluate_single_key(falsified_lock, verified_key)
    _check(res_resurrect.exact_annihilation and res_resurrect.strict_reduction, "Dead-end resurrection must succeed")
    return {
        "carrier_mismatch_rejected": res_mismatch.rejected_reason,
        "falsified_key_rejected": res_dead_key.rejected_reason,
        "dead_end_resurrection_exact": res_resurrect.exact_annihilation,
    }


def test_hodge_simplicial_exactness() -> dict[str, Any]:
    """Verify exact Hodge 1-Laplacian witness matching BraidCore.HodgeSimplicial:
    4 vertices, 5 edges, 1 filled triangle (v0,v1,v2) => Betti_1 = 1, zHole = (1,1,2,3,-3);
    filling (v0,v2,v3) => Betti_1 = 0!
    """
    cards = {
        f"v{i}": OperatorCard(
            id=f"v{i}", repo=f"Foundation-0/r{i}", org="Foundation-0",
            pillar="pure_math_formal" if i % 2 == 0 else "architecture_silicon",
            title=f"Node {i}", timestamp_order=i, bare_primitives=(f"p{i}",),
            invariants=("i",), scaling_law="s",
        )
        for i in range(4)
    }
    edges = [("v0", "v1"), ("v1", "v2"), ("v0", "v2"), ("v2", "v3"), ("v0", "v3")]
    det = HodgeHoleDetector(version="v0.2")

    out_partial = det.detect_holes(cards, edges, filled_triangles=[("v0", "v1", "v2")])
    _check(out_partial["boundary_squared_zero"] is True, "B1*B2 != 0")
    _check(out_partial["betti_1"] == 1, f"Expected betti_1=1, got {out_partial['betti_1']}")
    _check(len(out_partial["holes"]) == 1, f"Expected 1 unfilled triangle hole, got {len(out_partial['holes'])}")
    hole = out_partial["holes"][0]
    _check(hole.cycle_nodes == ("v0", "v2", "v3"), f"Expected hole (v0,v2,v3), got {hole.cycle_nodes}")
    _check(hole.quadform_energy == Fraction(0, 1), f"Non-zero harmonic energy: {hole.quadform_energy}")

    out_filled = det.detect_holes(cards, edges, filled_triangles=[("v0", "v1", "v2"), ("v0", "v2", "v3")])
    _check(out_filled["betti_1"] == 0, f"Expected betti_1=0 after filling hole, got {out_filled['betti_1']}")
    _check(len(out_filled["holes"]) == 0, "Expected 0 holes after filling")
    return {
        "partial_betti_1": out_partial["betti_1"],
        "detected_hole": list(hole.cycle_nodes),
        "filled_betti_1": out_filled["betti_1"],
    }


def test_cayley_menger_separation() -> dict[str, Any]:
    """Verify Cayley-Menger 3-body Gram determinant separates synergistic triads from collinear clones."""
    cm = CayleyMengerResonance(version="v0.2")
    a = OperatorCard(
        id="a", repo="Foundation-0/a", org="Foundation-0", pillar="pure_math_formal",
        title="A", timestamp_order=1, bare_primitives=("p1", "p2", "p3", "p4"),
        invariants=("i",), scaling_law="s",
    )
    b = OperatorCard(
        id="b", repo="Moissanite-Labs/b", org="Moissanite-Labs", pillar="architecture_silicon",
        title="B", timestamp_order=2, bare_primitives=("p1", "p2", "p5", "p6"),
        invariants=("i",), scaling_law="s",
    )
    c = OperatorCard(
        id="c", repo="aska-physical/c", org="aska-physical", pillar="physical_engineering",
        title="C", timestamp_order=3, bare_primitives=("p1", "p3", "p5", "p7"),
        invariants=("i",), scaling_law="s",
    )
    a_clone = OperatorCard(
        id="a_clone", repo="Foundation-0/a2", org="Foundation-0", pillar="pure_math_formal",
        title="A clone", timestamp_order=4, bare_primitives=("p1", "p2", "p3", "p4"),
        invariants=("i",), scaling_law="s",
    )
    idf = {f"p{i}": Fraction(1, 1) for i in range(1, 8)}
    syn = cm.score_triad(a, b, c, idf, idf)
    col = cm.score_triad(a, a_clone, b, idf, idf)
    _check(syn.gram_det > 0, f"Expected positive det G_3 for synergistic triad, got {syn.gram_det}")
    _check(col.gram_det == 0, f"Expected exact 0 det G_3 for collinear clone, got {col.gram_det}")
    return {
        "synergistic_gram_det": format_fraction(syn.gram_det),
        "collinear_gram_det": format_fraction(col.gram_det),
    }


def test_public_hygiene_leak_guard() -> dict[str, Any]:
    """Fail-closed test verifying zero leaks in corpus AND rejection of default + custom private patterns."""
    cards, gt, tris = build_public_portfolio_corpus()
    blob = json.dumps({
        "cards": [c.to_dict() for c in cards],
        "ground_truth": gt,
        "filled_triangles": tris,
    }, sort_keys=True)
    leaks = find_private_leaks(blob)
    _check(len(leaks) == 0, f"Public corpus leaked private patterns: {leaks}")

    default_poison_samples = [
        "org/private-repo",
        "path/to/.env",
        "/" + "home/" + "alice/secret",
        "/" + "Users/" + "bob/project",
        "secret-vault/key",
        "ghp" + "_0123456789abcdef",
    ]
    blocked = 0
    for sample in default_poison_samples:
        _check(not is_public_clean(sample), f"Privacy filter failed to catch {sample!r}")
        raised = False
        try:
            require_public_clean(sample, context="poison_test")
        except ValueError:
            raised = True
        _check(raised, f"require_public_clean did not raise on {sample!r}")
        blocked += 1

    # Verify extensible caller-provided exclusion rules
    custom_pat = (r"\bembargoed[-_]track\b",)
    _check(not is_public_clean("ref: embargoed-track data", extra_patterns=custom_pat), "Custom pattern missed")
    blocked += 1
    return {"corpus_cards": len(cards), "corpus_leaks": 0, "poison_samples_blocked": blocked}


def test_zero_bare_asserts_ast() -> dict[str, Any]:
    """Verify 0 bare `assert` AST nodes across `braid/`, `tests/`, and `verifications/`."""
    checked_files = 0
    for folder in ("braid", "tests", "verifications"):
        d = REPO_ROOT / folder
        if not d.is_dir():
            continue
        for py in sorted(d.rglob("*.py")):
            tree = ast.parse(py.read_text(encoding="utf-8"), filename=str(py))
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    raise AssertionError(f"Bare assert found in {py.name}:{node.lineno}")
            checked_files += 1
    _check(checked_files >= 4, f"Too few Python files checked: {checked_files}")
    return {"ast_checked_files": checked_files, "bare_asserts": 0}


def main() -> int:
    report = {
        "schema": "braid.selftest.v1",
        "dag_vs_cyclic": test_dag_vs_cyclic_hypergraph(),
        "borromean_stall": test_borromean_strict_pairwise_stall(),
        "anti_smuggling_firewall": test_anti_smuggling_and_status_firewall(),
        "hodge_simplicial": test_hodge_simplicial_exactness(),
        "cayley_menger": test_cayley_menger_separation(),
        "privacy_guard": test_public_hygiene_leak_guard(),
        "r4_ast_audit": test_zero_bare_asserts_ast(),
        "all_passed": True,
    }
    canon = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    report["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
