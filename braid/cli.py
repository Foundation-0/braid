"""Command-line interface for Braid (`discover`, `bench`, `ingest`).

Stdlib-only, zero bare asserts, R4 3-mode clean.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any, Sequence

from braid.bench import run_temporal_benchmark
from braid.hypergraph import BraidEngine
from braid.ingestor import build_public_portfolio_corpus, ingest_local_workspace
from braid.schema import format_fraction


def run_discover(
    version: str = "v0.2",
    top_k: int = 15,
    projects_dir: Path | None = None,
    sqlite_path: Path | None = None,
    portals_path: Path | None = None,
    extra_excluded_repos: Sequence[str] = (),
    extra_exclude_patterns: Sequence[str] = (),
) -> dict[str, Any]:
    """Run cyclic/Borromean/Hodge/Cayley discovery across the public portfolio."""
    cards, ground_truth, filled_tris = build_public_portfolio_corpus()
    ingest_stats: dict[str, Any] = {"source": "canonical_public_snapshot", "privacy_leaks": 0}
    if projects_dir is not None or sqlite_path is not None:
        rep = ingest_local_workspace(
            projects_dir=projects_dir or Path("/nonexistent"),
            sqlite_path=sqlite_path,
            portals_path=portals_path,
            extra_excluded_repos=extra_excluded_repos,
            extra_exclude_patterns=extra_exclude_patterns,
        )
        # Merge non-colliding live workspace cards with canonical typed cards
        existing_ids = {c.id for c in cards}
        extra = [c for c in rep.cards if c.id not in existing_ids]
        cards = list(cards) + extra
        ingest_stats = {
            "source": "canonical_plus_live_public_workspace",
            "scanned_repos": rep.scanned_repos,
            "skipped_private_repos": rep.skipped_private_repos,
            "sqlite_rows_scanned": rep.sqlite_rows_scanned,
            "sqlite_rows_excluded_private": rep.sqlite_rows_excluded_private,
            "portals_scanned": rep.portals_scanned,
            "portals_excluded_private": rep.portals_excluded_private,
            "privacy_leaks": rep.final_leak_count,
        }

    engine = BraidEngine(version=version)
    analysis = engine.build_hypergraph(
        cards,
        known_filled_triangles=filled_tris,
        top_k_hyperedges=top_k,
    )
    card_map = {c.id: c for c in cards}

    # Filter out already-known ground-truth sets to spotlight genuinely MISSED / novel bridges
    known_gt_sets = {
        tuple(sorted([str(g["query_id"])] + [str(x) for x in g["target_partners"]]))
        for g in ground_truth
    }
    missed_candidates: list[dict[str, Any]] = []
    for he in analysis["ranked_hyperedges"]:
        m = tuple(sorted(he.members))
        if m in known_gt_sets:
            continue
        repos = sorted({card_map[cid].repo for cid in m})
        orgs = sorted({card_map[cid].org for cid in m})
        pillars = sorted({card_map[cid].pillar for cid in m})
        if len(repos) < 2:
            continue
        missed_candidates.append({
            "id": he.id,
            "members": list(m),
            "repos": repos,
            "orgs": orgs,
            "pillars": pillars,
            "kind": he.kind,
            "score": format_fraction(he.score),
            "score_float": round(float(he.score), 4),
            "is_cyclic": he.is_cyclic,
            "is_borromean": he.is_borromean,
        })

    return {
        "schema": "braid.discover.v1",
        "version": version,
        "ingest_stats": ingest_stats,
        "card_count": len(cards),
        "betti_1": analysis["hodge"]["betti_1"],
        "boundary_squared_zero": analysis["hodge"]["boundary_squared_zero"],
        "num_single_key_matches": len(analysis["single_key_matches"]),
        "num_borromean_matches": len(analysis["borromean_matches"]),
        "num_mutual_dualities": len(analysis["mutual_dualities"]),
        "num_directed_cycles": len(analysis["directed_cycles"]),
        "num_hodge_holes": len(analysis["hodge"]["holes"]),
        "top_hyperedges": [
            {
                "id": he.id,
                "members": list(he.members),
                "kind": he.kind,
                "score": format_fraction(he.score),
                "score_float": round(float(he.score), 4),
                "is_cyclic": he.is_cyclic,
                "is_borromean": he.is_borromean,
            }
            for he in analysis["ranked_hyperedges"][:top_k]
        ],
        "top_missed_cross_repo_convergences": missed_candidates[:top_k],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Braid: Cyclic & Multi-Way Scientific Convergence Engine")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_disc = sub.add_parser("discover", help="Discover cyclic, Borromean, and Hodge-hole convergences")
    p_disc.add_argument("--version", choices=("v0.1", "v0.2"), default="v0.2")
    p_disc.add_argument("--top-k", type=int, default=15)
    p_disc.add_argument("--projects-dir", type=Path, default=None)
    p_disc.add_argument("--sqlite", type=Path, default=None)
    p_disc.add_argument("--portals", type=Path, default=None)

    p_bench = sub.add_parser("bench", help="Run adversarial temporal leave-future-out benchmark")
    p_bench.add_argument("--arms", nargs="+", default=["DAG-Citation", "Pairwise-Lexical-RAG", "Braid-v0.1", "Braid-v0.2"])
    p_bench.add_argument("--null-b", type=int, default=200)
    p_bench.add_argument("--seed", type=int, default=20261211)
    p_bench.add_argument("--reference-arm", default="Braid-v0.2")
    p_bench.add_argument("--out", type=Path, default=None)

    args = parser.parse_args(argv)
    if args.cmd == "discover":
        res = run_discover(
            version=args.version,
            top_k=args.top_k,
            projects_dir=args.projects_dir,
            sqlite_path=args.sqlite,
            portals_path=args.portals,
        )
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0
    if args.cmd == "bench":
        res = run_temporal_benchmark(
            arms=tuple(args.arms),
            null_permutations=args.null_b,
            null_seed=args.seed,
            reference_arm=args.reference_arm,
        )
        if args.out is not None:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_text(json.dumps(res, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
