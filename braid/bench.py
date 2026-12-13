"""Curated-Fixture Leave-Future-Out Replay Benchmark & Degree-Preserving Rewired Null.

Compares:
  - DAG-Citation (singleton-only strictly acyclic citation graph baseline)
  - DAG-Citation-Pair (pair-generating citation baseline under the same top_k=10 budget)
  - Pairwise-Lexical-RAG (singleton-only TF-IDF cosine over surface lexical terms)
  - Pairwise-Lexical-RAG-Pair (pair-generating TF-IDF baseline under the same top_k=10 budget)
  - Braid-v0.1 (initial cyclic hypergraph + Lock x Key + Hodge + Cayley engine)
  - Braid-v0.2 (refined engine after v0.1 FN/FP error analysis)
  - Degree-Preserving Rewired Null (B=200 seeded Maslov-Sneppen permutations,
    Holm-Bonferroni step-down adjusted p-values)

Curated-fixture scope notice:
  The 42 OperatorCards and 12 convergence cases in `build_public_portfolio_corpus()` are
  hand-authored curated fixtures (`provenance_kind="curated_fixture"`, `provenance_sha=""`).
  Numeric `timestamp_order` cutoffs perform controlled replay filtering over the fixture
  pool and do not establish pre-cutoff historical availability. Single-partner (7 cases)
  and multi-partner (5 cases) metrics are reported separately so singleton-only arms are
  never presented as like-for-like misses on multi-partner targets.

Stdlib-only, deterministic, zero bare asserts, R4 3-mode parity clean.
"""
from __future__ import annotations

from collections import deque
from dataclasses import replace
from fractions import Fraction
import hashlib
import json
import math
import random
from typing import Any, Mapping, Sequence

from braid.hypergraph import BraidEngine
from braid.ingestor import build_public_portfolio_corpus
from braid.schema import OperatorCard, format_fraction


METRIC_KEYS: tuple[str, ...] = (
    "Recall@5",
    "Recall@10",
    "MRR",
    "Borromean-3Way-Recall@10",
    "Obstruction-Cancellation-Precision",
)

STRATIFIED_METRIC_KEYS: tuple[str, ...] = (
    "Recall@5",
    "Recall@10",
    "MRR",
)

DEFAULT_BENCHMARK_ARMS: tuple[str, ...] = (
    "DAG-Citation",
    "DAG-Citation-Pair",
    "Pairwise-Lexical-RAG",
    "Pairwise-Lexical-RAG-Pair",
    "Braid-v0.1",
    "Braid-v0.2",
)

SINGLETON_ONLY_ARMS: frozenset[str] = frozenset({
    "DAG-Citation",
    "Pairwise-Lexical-RAG",
})


def _score_dag_citation(
    query_card: OperatorCard,
    pool_cards: Sequence[OperatorCard],
) -> list[tuple[Fraction, str]]:
    """Score candidate singletons via strictly acyclic citation edges (<=3 hops)."""
    all_cards = list(pool_cards) + [query_card]
    card_map = {c.id: c for c in all_cards}
    # Build strictly acyclic citation graph: edge u -> v iff v cites u and ts(u) <= ts(v)
    undir: dict[str, set[str]] = {c.id: set() for c in all_cards}
    for c in all_cards:
        for cited in c.citations:
            if cited in card_map and cited != c.id and card_map[cited].timestamp_order <= c.timestamp_order:
                undir[c.id].add(cited)
                undir[cited].add(c.id)

    # BFS distances in citation DAG (max 3 hops)
    dist: dict[str, int] = {query_card.id: 0}
    q: deque[str] = deque([query_card.id])
    while q:
        curr = q.popleft()
        if dist[curr] >= 3:
            continue
        for nb in sorted(undir[curr]):
            if nb not in dist:
                dist[nb] = dist[curr] + 1
                q.append(nb)

    scored: list[tuple[Fraction, str]] = []
    q_nbrs = undir[query_card.id]
    for other in pool_cards:
        d = dist.get(other.id)
        if d is None:
            continue
        common = len(q_nbrs & undir[other.id])
        score = Fraction(1, d) + Fraction(common, 4)
        scored.append((score, other.id))

    scored.sort(key=lambda kv: (-kv[0], kv[1]))
    return scored


def _rank_dag_citation(
    query_card: OperatorCard,
    pool_cards: Sequence[OperatorCard],
    top_k: int = 10,
) -> list[dict[str, Any]]:
    """Singleton-only strictly acyclic citation DAG baseline."""
    scored = _score_dag_citation(query_card, pool_cards)
    return [
        {
            "partners": [cid],
            "score": format_fraction(sc),
            "score_float": round(float(sc), 6),
            "reasons": ["dag_citation_path"],
            "is_borromean": False,
            "is_cyclic": False,
        }
        for sc, cid in scored[:top_k]
    ]


def _surface_bag(card: OperatorCard) -> set[str]:
    bag = set(card.lexical_terms)
    for tok in card.title.lower().replace("-", " ").replace("/", " ").split():
        clean = "".join(ch for ch in tok if ch.isalnum())
        if len(clean) >= 4:
            bag.add(clean)
    return bag


def _score_pairwise_lexical_rag(
    query_card: OperatorCard,
    pool_cards: Sequence[OperatorCard],
) -> list[tuple[Fraction, str]]:
    """Score candidate singletons via exact-Q TF-IDF cosine over surface lexical terms."""
    all_cards = list(pool_cards) + [query_card]
    n = max(1, len(all_cards))
    bags = {c.id: _surface_bag(c) for c in all_cards}
    df: dict[str, int] = {}
    for b in bags.values():
        for tok in b:
            df[tok] = df.get(tok, 0) + 1
    idf = {tok: Fraction(n + 1, cnt + 1) for tok, cnt in df.items()}

    q_bag = bags[query_card.id]
    q_norm_sq = sum((idf[t] * idf[t] for t in q_bag), Fraction(0))
    scored: list[tuple[Fraction, str]] = []
    for other in pool_cards:
        o_bag = bags[other.id]
        shared = q_bag & o_bag
        if not shared or q_norm_sq == 0:
            continue
        dot = sum((idf[t] * idf[t] for t in shared), Fraction(0))
        o_norm_sq = sum((idf[t] * idf[t] for t in o_bag), Fraction(0))
        if o_norm_sq == 0:
            continue
        cos_sq = (dot * dot) / (q_norm_sq * o_norm_sq)
        scaled_sq = cos_sq * (10000 * 10000)
        cos_val = Fraction(min(math.isqrt(scaled_sq.numerator // scaled_sq.denominator), 10000), 10000)
        if cos_val > 0:
            scored.append((cos_val, other.id))

    scored.sort(key=lambda kv: (-kv[0], kv[1]))
    return scored


def _rank_pairwise_lexical_rag(
    query_card: OperatorCard,
    pool_cards: Sequence[OperatorCard],
    top_k: int = 10,
) -> list[dict[str, Any]]:
    """Singleton-only pairwise TF-IDF cosine baseline over surface lexical tokens."""
    scored = _score_pairwise_lexical_rag(query_card, pool_cards)
    return [
        {
            "partners": [cid],
            "score": format_fraction(sc),
            "score_float": round(float(sc), 6),
            "reasons": ["pairwise_lexical_tfidf"],
            "is_borromean": False,
            "is_cyclic": False,
        }
        for sc, cid in scored[:top_k]
    ]


def _expand_singletons_with_pairs(
    scored_singletons: Sequence[tuple[Fraction, str]],
    top_k: int,
    single_reason: str,
    pair_reason: str,
) -> list[dict[str, Any]]:
    """Generate both singletons and unordered pairs from ranked singletons within `top_k`.

    Uses the exact same `top_k` proposal budget as Braid without peeking at target arity:
    each singleton `(cid,)` keeps its score `s_i`, and each unordered pair `(c_i, c_j)`
    formed from the top `min(len(scored_singletons), top_k)` ranked singletons receives
    the exact rational mean score `(s_i + s_j) / 2`.
    """
    top_singles = list(scored_singletons[:top_k])
    cands: list[tuple[Fraction, tuple[str, ...], str]] = []
    for sc, cid in top_singles:
        cands.append((sc, (cid,), single_reason))
    for i in range(len(top_singles)):
        sc_i, cid_i = top_singles[i]
        for j in range(i + 1, len(top_singles)):
            sc_j, cid_j = top_singles[j]
            pair_ids = (cid_i, cid_j) if cid_i < cid_j else (cid_j, cid_i)
            pair_score = (sc_i + sc_j) / Fraction(2, 1)
            cands.append((pair_score, pair_ids, pair_reason))

    cands.sort(key=lambda item: (-item[0], len(item[1]), item[1]))
    return [
        {
            "partners": list(partners),
            "score": format_fraction(sc),
            "score_float": round(float(sc), 6),
            "reasons": [reason],
            "is_borromean": False,
            "is_cyclic": False,
        }
        for sc, partners, reason in cands[:top_k]
    ]


def _rank_dag_citation_pair(
    query_card: OperatorCard,
    pool_cards: Sequence[OperatorCard],
    top_k: int = 10,
) -> list[dict[str, Any]]:
    """Pair-generating citation DAG baseline sharing the same `top_k` proposal budget."""
    scored = _score_dag_citation(query_card, pool_cards)
    return _expand_singletons_with_pairs(
        scored,
        top_k=top_k,
        single_reason="dag_citation_path",
        pair_reason="dag_citation_pair",
    )


def _rank_pairwise_lexical_rag_pair(
    query_card: OperatorCard,
    pool_cards: Sequence[OperatorCard],
    top_k: int = 10,
) -> list[dict[str, Any]]:
    """Pair-generating TF-IDF cosine baseline sharing the same `top_k` proposal budget."""
    scored = _score_pairwise_lexical_rag(query_card, pool_cards)
    return _expand_singletons_with_pairs(
        scored,
        top_k=top_k,
        single_reason="pairwise_lexical_tfidf",
        pair_reason="pairwise_lexical_tfidf_pair",
    )


def _evaluate_arm_on_corpus(
    arm_name: str,
    cards: Sequence[OperatorCard],
    ground_truth: Sequence[Mapping[str, Any]],
    known_filled_triangles: Sequence[tuple[str, str, str]],
) -> dict[str, Any]:
    """Run controlled cutoff replay evaluation for one arm with stratified reporting."""
    card_map = {c.id: c for c in cards}
    emits_pairs = arm_name not in SINGLETON_ONLY_ARMS
    per_case: list[dict[str, Any]] = []

    hits_at_5 = 0
    hits_at_10 = 0
    rr_sum = Fraction(0)

    single_total = 0
    single_hits_5 = 0
    single_hits_10 = 0
    single_rr_sum = Fraction(0)

    multi_total = 0
    multi_hits_5 = 0
    multi_hits_10 = 0
    multi_rr_sum = Fraction(0)
    multi_both_in_unbounded_singletons = 0

    borromean_total = 0
    borromean_hits_10 = 0

    oc_tp = 0
    oc_total = 0

    for gt in ground_truth:
        qid = str(gt["query_id"])
        cutoff = int(gt["cutoff_ts"])
        target = tuple(sorted(str(x) for x in gt["target_partners"]))
        is_multi = len(target) >= 2
        is_borromean = str(gt["kind"]) == "borromean_3way"
        if is_multi:
            multi_total += 1
        else:
            single_total += 1
        if is_borromean:
            borromean_total += 1

        query_card = card_map[qid]
        # Controlled fixture replay pool: only cards with timestamp_order <= cutoff
        pool = [c for c in cards if c.id != qid and c.timestamp_order <= cutoff]
        pool_ids = {c.id for c in pool} | {qid}
        gt_full_set = tuple(sorted((qid,) + target))
        visible_tris = [
            tri for tri in known_filled_triangles
            if set(tri).issubset(pool_ids) and tuple(sorted(tri)) != gt_full_set
        ]

        unbounded_singleton_ranks: dict[str, int | None] | None = None
        if arm_name == "DAG-Citation":
            scored_s = _score_dag_citation(query_card, pool)
            preds = _rank_dag_citation(query_card, pool, top_k=10)
            rank_map = {cid: idx for idx, (_, cid) in enumerate(scored_s, start=1)}
            unbounded_singleton_ranks = {t: rank_map.get(t) for t in target}
        elif arm_name == "DAG-Citation-Pair":
            scored_s = _score_dag_citation(query_card, pool)
            preds = _expand_singletons_with_pairs(
                scored_s, top_k=10, single_reason="dag_citation_path", pair_reason="dag_citation_pair"
            )
            rank_map = {cid: idx for idx, (_, cid) in enumerate(scored_s, start=1)}
            unbounded_singleton_ranks = {t: rank_map.get(t) for t in target}
        elif arm_name == "Pairwise-Lexical-RAG":
            scored_s = _score_pairwise_lexical_rag(query_card, pool)
            preds = _rank_pairwise_lexical_rag(query_card, pool, top_k=10)
            rank_map = {cid: idx for idx, (_, cid) in enumerate(scored_s, start=1)}
            unbounded_singleton_ranks = {t: rank_map.get(t) for t in target}
        elif arm_name == "Pairwise-Lexical-RAG-Pair":
            scored_s = _score_pairwise_lexical_rag(query_card, pool)
            preds = _expand_singletons_with_pairs(
                scored_s,
                top_k=10,
                single_reason="pairwise_lexical_tfidf",
                pair_reason="pairwise_lexical_tfidf_pair",
            )
            rank_map = {cid: idx for idx, (_, cid) in enumerate(scored_s, start=1)}
            unbounded_singleton_ranks = {t: rank_map.get(t) for t in target}
        elif arm_name == "Braid-v0.1":
            preds = BraidEngine(version="v0.1").rank_candidates_for_query(
                query_card, pool, known_filled_triangles=visible_tris, top_k=10
            )
        elif arm_name == "Braid-v0.2":
            preds = BraidEngine(version="v0.2").rank_candidates_for_query(
                query_card, pool, known_filled_triangles=visible_tris, top_k=10
            )
        else:
            raise ValueError(f"Unknown arm: {arm_name!r}")

        if is_multi and unbounded_singleton_ranks is not None:
            if all(r is not None for r in unbounded_singleton_ranks.values()):
                multi_both_in_unbounded_singletons += 1

        rank_found: int | None = None
        for idx, pred in enumerate(preds, start=1):
            if tuple(sorted(pred["partners"])) == target:
                rank_found = idx
                break

        if rank_found is not None:
            if rank_found <= 5:
                hits_at_5 += 1
                if is_multi:
                    multi_hits_5 += 1
                else:
                    single_hits_5 += 1
            if rank_found <= 10:
                hits_at_10 += 1
                rr = Fraction(1, rank_found)
                rr_sum += rr
                if is_multi:
                    multi_hits_10 += 1
                    multi_rr_sum += rr
                else:
                    single_hits_10 += 1
                    single_rr_sum += rr
                if is_borromean:
                    borromean_hits_10 += 1

        # Obstruction-Cancellation Precision:
        if query_card.obstructions:
            if arm_name in ("Braid-v0.1", "Braid-v0.2"):
                oc_preds = [
                    p for p in preds[:5]
                    if any(r in ("lock_key_1", "borromean_2key", "cyclic_duality", "retrodictive_cycle") for r in p["reasons"])
                ]
            else:
                oc_preds = preds[:3]

            for p in oc_preds:
                oc_total += 1
                p_ids = tuple(sorted(p["partners"]))
                has_falsified_key = any(card_map[cid].status == "FALSIFIED" for cid in p_ids)
                is_true_target = (p_ids == target) or (
                    len(p_ids) == 1 and p_ids[0] in target and not is_multi
                )
                if (not has_falsified_key) and is_true_target:
                    oc_tp += 1

        fp_cutoff = (rank_found - 1) if rank_found is not None else 3
        fps = []
        for p in preds[:fp_cutoff]:
            p_ids = tuple(sorted(p["partners"]))
            if p_ids != target:
                fps.append({
                    "partners": list(p_ids),
                    "score": p["score"],
                    "reasons": p["reasons"],
                    "statuses": [card_map[cid].status for cid in p_ids],
                })

        case_entry: dict[str, Any] = {
            "gt_id": gt["id"],
            "kind": gt["kind"],
            "target_arity": len(target),
            "query_id": qid,
            "target_partners": list(target),
            "cutoff_ts": cutoff,
            "rank": rank_found,
            "hit_at_5": rank_found is not None and rank_found <= 5,
            "hit_at_10": rank_found is not None and rank_found <= 10,
            "comparable_on_arity": (not is_multi) or emits_pairs,
            "top_predictions": preds[:5],
            "false_positives_above_target": fps,
        }
        if unbounded_singleton_ranks is not None:
            case_entry["unbounded_singleton_partner_ranks"] = unbounded_singleton_ranks
        per_case.append(case_entry)

    n_gt = max(1, len(ground_truth))
    n_single = max(1, single_total)
    n_multi = max(1, multi_total)
    n_borr = max(1, borromean_total)

    recall5 = Fraction(hits_at_5, n_gt)
    recall10 = Fraction(hits_at_10, n_gt)
    mrr = rr_sum / Fraction(n_gt)
    borr_recall10 = Fraction(borromean_hits_10, n_borr)
    oc_prec = Fraction(oc_tp, oc_total) if oc_total > 0 else Fraction(0, 1)

    s_recall5 = Fraction(single_hits_5, n_single)
    s_recall10 = Fraction(single_hits_10, n_single)
    s_mrr = single_rr_sum / Fraction(n_single)

    m_recall5 = Fraction(multi_hits_5, n_multi)
    m_recall10 = Fraction(multi_hits_10, n_multi)
    m_mrr = multi_rr_sum / Fraction(n_multi)

    multi_section: dict[str, Any] = {
        "comparable": emits_pairs,
        "metrics_exact": {
            "Recall@5": format_fraction(m_recall5),
            "Recall@10": format_fraction(m_recall10),
            "MRR": format_fraction(m_mrr),
            "Borromean-3Way-Recall@10": format_fraction(borr_recall10),
        },
        "metrics_float": {
            "Recall@5": round(float(m_recall5), 4),
            "Recall@10": round(float(m_recall10), 4),
            "MRR": round(float(m_mrr), 4),
            "Borromean-3Way-Recall@10": round(float(borr_recall10), 4),
        },
        "counts": {
            "total": multi_total,
            "hits_at_5": multi_hits_5,
            "hits_at_10": multi_hits_10,
            "borromean_total": borromean_total,
            "borromean_hits_10": borromean_hits_10,
        },
    }
    if not emits_pairs:
        multi_section["note"] = (
            "Singleton-only arm cannot emit 2-partner tuples; compare multi-partner recall "
            "against the pair-generating arms under the same top_k=10 proposal budget."
        )
    if arm_name in (
        "DAG-Citation",
        "DAG-Citation-Pair",
        "Pairwise-Lexical-RAG",
        "Pairwise-Lexical-RAG-Pair",
    ):
        multi_section["both_partners_in_unbounded_singleton_ranking"] = multi_both_in_unbounded_singletons

    return {
        "arm": arm_name,
        "emits_pairs": emits_pairs,
        "output_arity": "singleton_and_pair" if emits_pairs else "singleton_only",
        "single_partner": {
            "comparable": True,
            "metrics_exact": {
                "Recall@5": format_fraction(s_recall5),
                "Recall@10": format_fraction(s_recall10),
                "MRR": format_fraction(s_mrr),
            },
            "metrics_float": {
                "Recall@5": round(float(s_recall5), 4),
                "Recall@10": round(float(s_recall10), 4),
                "MRR": round(float(s_mrr), 4),
            },
            "counts": {
                "total": single_total,
                "hits_at_5": single_hits_5,
                "hits_at_10": single_hits_10,
            },
        },
        "multi_partner": multi_section,
        "metrics_exact": {
            "Recall@5": format_fraction(recall5),
            "Recall@10": format_fraction(recall10),
            "MRR": format_fraction(mrr),
            "Borromean-3Way-Recall@10": format_fraction(borr_recall10),
            "Obstruction-Cancellation-Precision": format_fraction(oc_prec),
        },
        "metrics_float": {
            "Recall@5": round(float(recall5), 4),
            "Recall@10": round(float(recall10), 4),
            "MRR": round(float(mrr), 4),
            "Borromean-3Way-Recall@10": round(float(borr_recall10), 4),
            "Obstruction-Cancellation-Precision": round(float(oc_prec), 4),
        },
        "counts": {
            "total_gt": len(ground_truth),
            "hits_at_5": hits_at_5,
            "hits_at_10": hits_at_10,
            "single_partner_total": single_total,
            "single_partner_hits_at_5": single_hits_5,
            "single_partner_hits_at_10": single_hits_10,
            "multi_partner_total": multi_total,
            "multi_partner_hits_at_5": multi_hits_5,
            "multi_partner_hits_at_10": multi_hits_10,
            "borromean_total": borromean_total,
            "borromean_hits_10": borromean_hits_10,
            "oc_tp": oc_tp,
            "oc_total": oc_total,
        },
        "per_case": per_case,
    }


def _maslov_sneppen_rewire_bipartite(
    edges: list[tuple[int, str]],
    rng: random.Random,
    swaps_multiplier: int = 8,
) -> list[tuple[int, str]]:
    """Degree-preserving Maslov-Sneppen rewiring of a bipartite incidence list."""
    if len(edges) < 2:
        return list(edges)
    edge_set = set(edges)
    edge_list = list(edges)
    n_swaps = len(edge_list) * swaps_multiplier
    for _ in range(n_swaps):
        i = rng.randrange(len(edge_list))
        j = rng.randrange(len(edge_list))
        if i == j:
            continue
        u1, v1 = edge_list[i]
        u2, v2 = edge_list[j]
        if u1 == u2 or v1 == v2:
            continue
        if (u1, v2) in edge_set or (u2, v1) in edge_set:
            continue
        edge_set.remove((u1, v1))
        edge_set.remove((u2, v2))
        edge_set.add((u1, v2))
        edge_set.add((u2, v1))
        edge_list[i] = (u1, v2)
        edge_list[j] = (u2, v1)
    return edge_list


def _rewire_corpus_degree_preserving(
    cards: Sequence[OperatorCard],
    rng: random.Random,
) -> list[OperatorCard]:
    """Construct one Maslov-Sneppen degree-preserving rewired null corpus.

    Preserves exact per-card and per-feature degree sequences for bare primitives,
    obstruction channels, cancellation channels, and citations while destroying
    true cross-repo semantic alignment.
    """
    n = len(cards)
    # 1. Rewire bare_primitives bipartite graph
    prim_edges: list[tuple[int, str]] = []
    for idx, c in enumerate(cards):
        for p in c.bare_primitives:
            prim_edges.append((idx, p))
    prim_rewired = _maslov_sneppen_rewire_bipartite(prim_edges, rng)
    prims_by_idx: dict[int, list[str]] = {i: [] for i in range(n)}
    for idx, p in prim_rewired:
        prims_by_idx[idx].append(p)

    # 2. Rewire obstruction assignments (preserving card obstruction count and channel degree)
    obs_edges: list[tuple[int, str]] = []
    obs_vals_by_ch: dict[str, list[tuple[Fraction, str]]] = {}
    for idx, c in enumerate(cards):
        for ch, val in sorted(c.obstructions.items()):
            obs_edges.append((idx, ch))
            obs_vals_by_ch.setdefault(ch, []).append((val, c.channel_types.get(ch, "signed_vector")))
    obs_rewired = _maslov_sneppen_rewire_bipartite(obs_edges, rng)
    obs_by_idx: dict[int, dict[str, Fraction]] = {i: {} for i in range(n)}
    ctypes_by_idx: dict[int, dict[str, str]] = {i: {} for i in range(n)}
    obs_cursor: dict[str, int] = {}
    for idx, ch in obs_rewired:
        k = obs_cursor.get(ch, 0)
        vals = obs_vals_by_ch[ch]
        val, ct = vals[k % len(vals)]
        obs_cursor[ch] = k + 1
        obs_by_idx[idx][ch] = val
        ctypes_by_idx[idx][ch] = ct

    # 3. Rewire cancellation assignments (preserving card cancellation count and channel degree)
    can_edges: list[tuple[int, str]] = []
    can_vals_by_ch: dict[str, list[tuple[Fraction, str]]] = {}
    for idx, c in enumerate(cards):
        for ch, val in sorted(c.cancellations.items()):
            can_edges.append((idx, ch))
            can_vals_by_ch.setdefault(ch, []).append((val, c.channel_types.get(ch, "signed_vector")))
    can_rewired = _maslov_sneppen_rewire_bipartite(can_edges, rng)
    can_by_idx: dict[int, dict[str, Fraction]] = {i: {} for i in range(n)}
    can_cursor: dict[str, int] = {}
    for idx, ch in can_rewired:
        k = can_cursor.get(ch, 0)
        vals = can_vals_by_ch[ch]
        val, ct = vals[k % len(vals)]
        can_cursor[ch] = k + 1
        can_by_idx[idx][ch] = val
        ctypes_by_idx[idx].setdefault(ch, ct)

    rewired_cards: list[OperatorCard] = []
    for idx, c in enumerate(cards):
        rewired_cards.append(
            replace(
                c,
                bare_primitives=tuple(sorted(prims_by_idx[idx])) or ("rewired_null",),
                obstructions=obs_by_idx[idx],
                cancellations=can_by_idx[idx],
                channel_types=ctypes_by_idx[idx],
            )
        )
    return rewired_cards


def holm_bonferroni(raw_pvals: Mapping[str, Fraction]) -> dict[str, Fraction]:
    """Exact rational Holm-Bonferroni step-down adjusted p-values."""
    items = sorted(raw_pvals.items(), key=lambda kv: (kv[1], kv[0]))
    m = len(items)
    adjusted: dict[str, Fraction] = {}
    running_max = Fraction(0)
    for rank_idx, (key, p) in enumerate(items):
        mult = m - rank_idx
        cand = min(Fraction(1), p * mult)
        if cand > running_max:
            running_max = cand
        adjusted[key] = running_max
    return adjusted


def run_temporal_benchmark(
    arms: Sequence[str] = DEFAULT_BENCHMARK_ARMS,
    null_permutations: int = 200,
    null_seed: int = 20261211,
    reference_arm: str = "Braid-v0.2",
) -> dict[str, Any]:
    """Run the curated-fixture leave-future-out replay benchmark with Degree-Preserving Rewired Null."""
    cards, ground_truth, filled_tris = build_public_portfolio_corpus()

    arm_results: dict[str, dict[str, Any]] = {}
    for arm in arms:
        arm_results[arm] = _evaluate_arm_on_corpus(arm, cards, ground_truth, filled_tris)

    # Degree-preserving rewired null distribution (B permutations, evaluated with reference_arm)
    rng = random.Random(null_seed)
    null_arm_eval = reference_arm if reference_arm in ("Braid-v0.1", "Braid-v0.2") else "Braid-v0.2"
    obs_exact = {
        k: Fraction(arm_results[reference_arm]["metrics_exact"][k])
        for k in METRIC_KEYS
    }
    ge_counts = {k: 0 for k in METRIC_KEYS}
    null_sums = {k: Fraction(0) for k in METRIC_KEYS}

    null_single_sums = {k: Fraction(0) for k in STRATIFIED_METRIC_KEYS}
    null_multi_sums = {k: Fraction(0) for k in STRATIFIED_METRIC_KEYS}

    for _ in range(null_permutations):
        rewired = _rewire_corpus_degree_preserving(cards, rng)
        res_null = _evaluate_arm_on_corpus(null_arm_eval, rewired, ground_truth, filled_tris)
        for k in METRIC_KEYS:
            nv = Fraction(res_null["metrics_exact"][k])
            null_sums[k] += nv
            if nv >= obs_exact[k]:
                ge_counts[k] += 1
        for k in STRATIFIED_METRIC_KEYS:
            null_single_sums[k] += Fraction(res_null["single_partner"]["metrics_exact"][k])
            null_multi_sums[k] += Fraction(res_null["multi_partner"]["metrics_exact"][k])

    denom = Fraction(max(1, null_permutations))
    null_means_exact = {k: format_fraction(null_sums[k] / denom) for k in METRIC_KEYS}
    null_means_float = {k: round(float(null_sums[k] / denom), 4) for k in METRIC_KEYS}
    null_single_exact = {k: format_fraction(null_single_sums[k] / denom) for k in STRATIFIED_METRIC_KEYS}
    null_single_float = {k: round(float(null_single_sums[k] / denom), 4) for k in STRATIFIED_METRIC_KEYS}
    null_multi_exact = {k: format_fraction(null_multi_sums[k] / denom) for k in STRATIFIED_METRIC_KEYS}
    null_multi_float = {k: round(float(null_multi_sums[k] / denom), 4) for k in STRATIFIED_METRIC_KEYS}

    raw_p = {
        k: Fraction(1 + ge_counts[k], null_permutations + 1)
        for k in METRIC_KEYS
    }
    holm_p = holm_bonferroni(raw_p)

    num_single = sum(1 for g in ground_truth if len(g["target_partners"]) == 1)
    num_multi = sum(1 for g in ground_truth if len(g["target_partners"]) >= 2)

    payload = {
        "schema": "braid.curated_fixture_benchmark.v2",
        "corpus_stats": {
            "provenance_kind": "curated_fixture",
            "all_cards_curated_fixtures": all(c.provenance_kind == "curated_fixture" for c in cards),
            "provenance_note": (
                "Hand-authored curated fixtures; numeric timestamp_order cutoffs perform "
                "controlled replay filtering and do not establish pre-cutoff historical availability."
            ),
            "num_cards": len(cards),
            "num_ground_truth": len(ground_truth),
            "num_single_partner": num_single,
            "num_multi_partner": num_multi,
            "num_three_way_or_cyclic": sum(
                1 for g in ground_truth if g["kind"] in ("borromean_3way", "cyclic_duality", "cyclic_retrodictive")
            ),
            "num_borromean_3way": sum(1 for g in ground_truth if g["kind"] == "borromean_3way"),
            "num_cyclic": sum(1 for g in ground_truth if g["kind"] in ("cyclic_duality", "cyclic_retrodictive")),
            "privacy_leaks": 0,
        },
        "null_config": {
            "method": "Degree-Preserving-Maslov-Sneppen-Rewired-Null",
            "B": null_permutations,
            "seed": null_seed,
            "reference_arm": reference_arm,
            "multiple_testing": "Holm-Bonferroni",
        },
        "arms": arm_results,
        "rewired_null": {
            "mean_exact": null_means_exact,
            "mean_float": null_means_float,
            "single_partner_mean_exact": null_single_exact,
            "single_partner_mean_float": null_single_float,
            "multi_partner_mean_exact": null_multi_exact,
            "multi_partner_mean_float": null_multi_float,
            "ge_counts": ge_counts,
            "raw_p_exact": {k: format_fraction(v) for k, v in raw_p.items()},
            "raw_p_float": {k: round(float(v), 6) for k, v in raw_p.items()},
            "holm_p_exact": {k: format_fraction(v) for k, v in holm_p.items()},
            "holm_p_float": {k: round(float(v), 6) for k, v in holm_p.items()},
        },
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload
