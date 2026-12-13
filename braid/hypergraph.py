"""Cyclic k-ary hypergraph, exact-Q Lock x Key solver, Hodge 1-Laplacian harmonic
hole detector, and Cayley-Menger 3-body resonance engine (`v0.1` and `v0.2`).

Stdlib-only, exact rational arithmetic for all algebraic certificates and RREF
nullspace computations, zero bare asserts, R4 3-mode interpreter clean.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
from typing import Any, Mapping, Sequence

from braid.schema import OperatorCard, format_fraction


@dataclass(frozen=True)
class Hyperedge:
    """k-ary (possibly cyclic / Borromean / harmonic) convergence hyperedge."""

    id: str
    members: tuple[str, ...]
    kind: str  # "lock_key_1", "borromean_2key", "cyclic_duality", "hodge_hole", "cayley_triad"
    score: Fraction
    is_cyclic: bool = False
    is_borromean: bool = False
    details: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class LockKeyResult:
    """Exact-Q certificate for single-key or 2-key Borromean obstruction cancellation."""

    lock_id: str
    key_ids: tuple[str, ...]
    channels: tuple[str, ...]
    initial_norm_sq: Fraction
    residual_norm_sq: Fraction
    reduction_ratio: Fraction
    cert_two_dot_plus_gamma_sq: Fraction
    exact_annihilation: bool
    strict_reduction: bool
    is_borromean: bool
    borromean_single_ratios: tuple[Fraction, ...] = field(default_factory=tuple)
    type_compatible: bool = True
    rejected_reason: str = ""


@dataclass(frozen=True)
class HodgeHole:
    """Unfilled minimal 1-cycle witnessing a non-zero harmonic vector in ker(L_1)."""

    cycle_nodes: tuple[str, ...]
    cycle_edges: tuple[tuple[str, str], ...]
    harmonic_vector: dict[tuple[str, str], Fraction]
    quadform_energy: Fraction  # Must be exact 0/1
    distinct_repos: int
    distinct_pillars: int
    priority_score: Fraction


@dataclass(frozen=True)
class CayleyTriad:
    """3-body spherical Gram / Cayley-Menger resonance score on normalized bare primitives."""

    members: tuple[str, str, str]
    cos_12: Fraction
    cos_23: Fraction
    cos_13: Fraction
    gram_det: Fraction
    resonance_score: Fraction
    smuggling_penalty: Fraction
    distinct_orgs: int
    distinct_pillars: int


# ---------------------------------------------------------------------------
# Exact-Q linear algebra helpers (zero floats, exact RREF nullspace)
# ---------------------------------------------------------------------------


def exact_rref_nullspace(matrix: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    """Compute an exact-Q basis for ker(M) via exact rational Gauss-Jordan RREF.

    Returns integer-cleared (primitive) Fraction vectors spanning ker(M).
    """
    if not matrix:
        return []
    n_rows = len(matrix)
    n_cols = len(matrix[0])
    if n_cols == 0:
        return []

    a = [[Fraction(val) for val in row] for row in matrix]
    pivot_cols: list[int] = []
    r = 0
    for c in range(n_cols):
        if r >= n_rows:
            break
        piv = -1
        for i in range(r, n_rows):
            if a[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            a[r], a[piv] = a[piv], a[r]
        pv = a[r][c]
        if pv != 1:
            a[r] = [x / pv for x in a[r]]
        for i in range(n_rows):
            if i != r and a[i][c] != 0:
                factor = a[i][c]
                a[i] = [a[i][j] - factor * a[r][j] for j in range(n_cols)]
        pivot_cols.append(c)
        r += 1

    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(n_cols) if c not in pivot_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_cols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivot_cols):
            vec[pc] = -a[row_idx][fc]
        # Clear denominators for clean exact integer-valued Fraction basis vectors
        lcm_den = 1
        for x in vec:
            lcm_den = math.lcm(lcm_den, x.denominator)
        scaled = [x * lcm_den for x in vec]
        g = 0
        for x in scaled:
            g = math.gcd(g, abs(x.numerator))
        if g > 1:
            scaled = [x / g for x in scaled]
        basis.append(scaled)
    return basis


def _vec_dot(a: Sequence[Fraction], b: Sequence[Fraction]) -> Fraction:
    total = Fraction(0)
    for x, y in zip(a, b):
        total += x * y
    return total


def _vec_norm_sq(a: Sequence[Fraction]) -> Fraction:
    return _vec_dot(a, a)


def _mat_vec(mat: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> list[Fraction]:
    return [_vec_dot(row, v) for row in mat]


def _mat_transpose(mat: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    if not mat:
        return []
    n_rows = len(mat)
    n_cols = len(mat[0])
    return [[mat[r][c] for r in range(n_rows)] for c in range(n_cols)]


# ---------------------------------------------------------------------------
# 1. Cyclic k-ary Hypergraph (zero acyclicity constraint)
# ---------------------------------------------------------------------------


class CyclicHypergraph:
    """Stores OperatorCards, directed/cyclic interaction edges, and k-ary hyperedges."""

    def __init__(self, cards: Sequence[OperatorCard] = ()) -> None:
        self.cards: dict[str, OperatorCard] = {}
        self.directed_adj: dict[str, set[str]] = {}
        self.hyperedges: list[Hyperedge] = []
        for card in cards:
            self.add_card(card)

    def add_card(self, card: OperatorCard) -> None:
        self.cards[card.id] = card
        self.directed_adj.setdefault(card.id, set())

    def add_directed_edge(self, src: str, dst: str) -> None:
        if src in self.cards and dst in self.cards:
            self.directed_adj.setdefault(src, set()).add(dst)

    def add_hyperedge(self, edge: Hyperedge) -> None:
        self.hyperedges.append(edge)

    def strongly_connected_components(self) -> list[list[str]]:
        """Deterministic Tarjan SCCs (identifies cyclic retrodictive clusters)."""
        index = 0
        indices: dict[str, int] = {}
        lowlink: dict[str, int] = {}
        stack: list[str] = []
        on_stack: set[str] = set()
        sccs: list[list[str]] = []

        def strongconnect(v: str) -> None:
            nonlocal index
            indices[v] = index
            lowlink[v] = index
            index += 1
            stack.append(v)
            on_stack.add(v)
            for w in sorted(self.directed_adj.get(v, ())):
                if w not in indices:
                    strongconnect(w)
                    if lowlink[w] < lowlink[v]:
                        lowlink[v] = lowlink[w]
                elif w in on_stack:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            if lowlink[v] == indices[v]:
                comp: list[str] = []
                while True:
                    w = stack.pop()
                    on_stack.remove(w)
                    comp.append(w)
                    if w == v:
                        break
                sccs.append(sorted(comp))

        for node in sorted(self.cards.keys()):
            if node not in indices:
                strongconnect(node)
        return sorted(sccs, key=lambda c: (-len(c), c[0]))

    def find_directed_cycles(self, max_len: int = 3) -> list[tuple[str, ...]]:
        """Enumerate canonical elementary directed cycles up to length `max_len`."""
        nodes = sorted(self.cards.keys())
        node_idx = {n: i for i, n in enumerate(nodes)}
        cycles: list[tuple[str, ...]] = []
        seen: set[tuple[str, ...]] = set()

        for start in nodes:
            start_i = node_idx[start]
            stack: list[tuple[str, tuple[str, ...]]] = [(start, (start,))]
            while stack:
                curr, path = stack.pop()
                for nxt in sorted(self.directed_adj.get(curr, ())):
                    if nxt == start and len(path) >= 2:
                        if path not in seen:
                            seen.add(path)
                            cycles.append(path)
                    elif node_idx[nxt] > start_i and nxt not in path and len(path) < max_len:
                        stack.append((nxt, path + (nxt,)))
        return sorted(cycles, key=lambda c: (len(c), c))


# ---------------------------------------------------------------------------
# 2. Exact-Q Lock x Key & Borromean 2-Key Obstruction Solver
# ---------------------------------------------------------------------------


class LockKeySolver:
    """Exact-Q obstruction cancellation solver (1-key and 2-key Borromean)."""

    def __init__(
        self,
        channel_scales: Mapping[str, Fraction] | None = None,
        normalize_channels: bool = False,
        enforce_carrier_types: bool = True,
        status_firewall: bool = False,
        aux_scope_guard: bool = False,
    ) -> None:
        self.channel_scales: dict[str, Fraction] = dict(channel_scales or {})
        self.normalize_channels = normalize_channels
        self.enforce_carrier_types = enforce_carrier_types
        self.status_firewall = status_firewall
        self.aux_scope_guard = aux_scope_guard

    @staticmethod
    def compute_channel_scales(cards: Sequence[OperatorCard]) -> dict[str, Fraction]:
        """Compute exact-Q per-channel max absolute magnitude across visible cards."""
        scales: dict[str, Fraction] = {}
        for card in cards:
            for ch, val in card.obstructions.items():
                mag = abs(val)
                if mag > 0 and (ch not in scales or mag > scales[ch]):
                    scales[ch] = mag
            for ch, val in card.cancellations.items():
                mag = abs(val)
                if mag > 0 and (ch not in scales or mag > scales[ch]):
                    scales[ch] = mag
        return scales

    def _scale(self, channel: str, val: Fraction) -> Fraction:
        if not self.normalize_channels:
            return val
        s = self.channel_scales.get(channel, Fraction(1))
        if s <= 0:
            return val
        return val / s

    def _check_carriers(
        self,
        lock_card: OperatorCard,
        key_cards: Sequence[OperatorCard],
        channels: Sequence[str],
    ) -> tuple[bool, str]:
        if not self.enforce_carrier_types:
            return True, ""
        for ch in channels:
            lt = lock_card.channel_types.get(ch)
            for kc in key_cards:
                if ch in kc.cancellations or ch in kc.channel_types:
                    kt = kc.channel_types.get(ch)
                    if lt is not None and kt is not None and lt != kt:
                        return False, f"carrier_mismatch:{ch}:{lt}!={kt}"
        return True, ""

    def evaluate_single_key(self, lock_card: OperatorCard, key_card: OperatorCard) -> LockKeyResult:
        """Evaluate exact-Q 1-key cancellation of `lock_card` by `key_card`."""
        if not lock_card.obstructions:
            return LockKeyResult(
                lock_id=lock_card.id,
                key_ids=(key_card.id,),
                channels=(),
                initial_norm_sq=Fraction(0),
                residual_norm_sq=Fraction(0),
                reduction_ratio=Fraction(0),
                cert_two_dot_plus_gamma_sq=Fraction(0),
                exact_annihilation=False,
                strict_reduction=False,
                is_borromean=False,
                rejected_reason="no_lock_obstructions",
            )

        if self.status_firewall and key_card.status == "FALSIFIED":
            return LockKeyResult(
                lock_id=lock_card.id,
                key_ids=(key_card.id,),
                channels=tuple(sorted(lock_card.obstructions.keys())),
                initial_norm_sq=Fraction(0),
                residual_norm_sq=Fraction(0),
                reduction_ratio=Fraction(0),
                cert_two_dot_plus_gamma_sq=Fraction(0),
                exact_annihilation=False,
                strict_reduction=False,
                is_borromean=False,
                type_compatible=True,
                rejected_reason="falsified_key_blocked",
            )

        all_channels = tuple(sorted(set(lock_card.obstructions.keys()) | set(key_card.cancellations.keys())))
        active_lock_channels = set(lock_card.obstructions.keys())
        shared = active_lock_channels & set(key_card.cancellations.keys())
        if not shared:
            return LockKeyResult(
                lock_id=lock_card.id,
                key_ids=(key_card.id,),
                channels=all_channels,
                initial_norm_sq=Fraction(0),
                residual_norm_sq=Fraction(0),
                reduction_ratio=Fraction(0),
                cert_two_dot_plus_gamma_sq=Fraction(0),
                exact_annihilation=False,
                strict_reduction=False,
                is_borromean=False,
                rejected_reason="disjoint_channels",
            )

        ok, reason = self._check_carriers(lock_card, (key_card,), all_channels)
        if not ok:
            return LockKeyResult(
                lock_id=lock_card.id,
                key_ids=(key_card.id,),
                channels=all_channels,
                initial_norm_sq=Fraction(0),
                residual_norm_sq=Fraction(0),
                reduction_ratio=Fraction(0),
                cert_two_dot_plus_gamma_sq=Fraction(0),
                exact_annihilation=False,
                strict_reduction=False,
                is_borromean=False,
                type_compatible=False,
                rejected_reason=reason,
            )

        # Evaluate over union of lock channels and relevant transverse defect channels.
        # v0.1 blindly included every key `aux:`/`transverse:` channel (causing cross-talk bleed
        # when a multi-purpose key participated in another Borromean lock); v0.2 restricts
        # auxiliary channels to those declared in the lock's carrier schema (`aux_scope_guard`).
        if self.aux_scope_guard:
            eval_channels = tuple(
                ch for ch in all_channels
                if ch in active_lock_channels
                or ((ch.startswith("aux:") or ch.startswith("transverse:")) and ch in lock_card.channel_types)
            )
        else:
            eval_channels = tuple(
                ch for ch in all_channels
                if ch in active_lock_channels or ch.startswith("aux:") or ch.startswith("transverse:")
            )
        omega = [self._scale(ch, lock_card.obstructions.get(ch, Fraction(0))) for ch in eval_channels]
        gamma = [self._scale(ch, key_card.cancellations.get(ch, Fraction(0))) for ch in eval_channels]
        resid = [w + g for w, g in zip(omega, gamma)]

        init_sq = _vec_norm_sq(omega)
        res_sq = _vec_norm_sq(resid)
        cert = Fraction(2) * _vec_dot(omega, gamma) + _vec_norm_sq(gamma)
        # Exact Lean theorem invariant check: ||w+g||^2 - ||w||^2 == 2<w,g> + ||g||^2
        if res_sq - init_sq != cert:
            raise AssertionError("Exact-Q Lock x Key identity violated")
        if init_sq == 0:
            ratio = Fraction(0)
        else:
            ratio = (init_sq - res_sq) / init_sq
        strict = cert < 0
        annihilated = (init_sq > 0) and (res_sq == 0)
        return LockKeyResult(
            lock_id=lock_card.id,
            key_ids=(key_card.id,),
            channels=eval_channels,
            initial_norm_sq=init_sq,
            residual_norm_sq=res_sq,
            reduction_ratio=ratio,
            cert_two_dot_plus_gamma_sq=cert,
            exact_annihilation=annihilated,
            strict_reduction=strict,
            is_borromean=False,
            type_compatible=True,
        )

    def evaluate_borromean_pair(
        self,
        lock_card: OperatorCard,
        key1: OperatorCard,
        key2: OperatorCard,
    ) -> LockKeyResult:
        """Evaluate exact-Q 2-key Borromean cancellation omega + gamma_1 + gamma_2."""
        pair_ids = tuple(sorted((key1.id, key2.id)))
        if not lock_card.obstructions:
            return LockKeyResult(
                lock_id=lock_card.id,
                key_ids=pair_ids,
                channels=(),
                initial_norm_sq=Fraction(0),
                residual_norm_sq=Fraction(0),
                reduction_ratio=Fraction(0),
                cert_two_dot_plus_gamma_sq=Fraction(0),
                exact_annihilation=False,
                strict_reduction=False,
                is_borromean=False,
                rejected_reason="no_lock_obstructions",
            )

        if self.status_firewall and (key1.status == "FALSIFIED" or key2.status == "FALSIFIED"):
            return LockKeyResult(
                lock_id=lock_card.id,
                key_ids=pair_ids,
                channels=tuple(sorted(lock_card.obstructions.keys())),
                initial_norm_sq=Fraction(0),
                residual_norm_sq=Fraction(0),
                reduction_ratio=Fraction(0),
                cert_two_dot_plus_gamma_sq=Fraction(0),
                exact_annihilation=False,
                strict_reduction=False,
                is_borromean=False,
                rejected_reason="falsified_key_blocked",
            )

        active_lock_channels = set(lock_card.obstructions.keys())
        union_k = set(key1.cancellations.keys()) | set(key2.cancellations.keys())
        # Both keys must meaningfully touch the lock or a shared transverse auxiliary channel
        shared_transverse = (
            (set(key1.cancellations.keys()) & set(key2.cancellations.keys())) - active_lock_channels
        )
        if self.aux_scope_guard:
            eval_channels = tuple(
                sorted(
                    ch for ch in (active_lock_channels | union_k)
                    if ch in active_lock_channels
                    or ((ch in shared_transverse or ch.startswith("aux:") or ch.startswith("transverse:"))
                        and ch in lock_card.channel_types)
                )
            )
        else:
            eval_channels = tuple(
                sorted(
                    ch for ch in (active_lock_channels | union_k)
                    if ch in active_lock_channels
                    or ch in shared_transverse
                    or ch.startswith("aux:")
                    or ch.startswith("transverse:")
                )
            )
        ok, reason = self._check_carriers(lock_card, (key1, key2), eval_channels)
        if not ok:
            return LockKeyResult(
                lock_id=lock_card.id,
                key_ids=pair_ids,
                channels=eval_channels,
                initial_norm_sq=Fraction(0),
                residual_norm_sq=Fraction(0),
                reduction_ratio=Fraction(0),
                cert_two_dot_plus_gamma_sq=Fraction(0),
                exact_annihilation=False,
                strict_reduction=False,
                is_borromean=False,
                type_compatible=False,
                rejected_reason=reason,
            )

        omega = [self._scale(ch, lock_card.obstructions.get(ch, Fraction(0))) for ch in eval_channels]
        g1 = [self._scale(ch, key1.cancellations.get(ch, Fraction(0))) for ch in eval_channels]
        g2 = [self._scale(ch, key2.cancellations.get(ch, Fraction(0))) for ch in eval_channels]
        g12 = [a + b for a, b in zip(g1, g2)]

        init_sq = _vec_norm_sq(omega)
        if init_sq == 0:
            return LockKeyResult(
                lock_id=lock_card.id,
                key_ids=pair_ids,
                channels=eval_channels,
                initial_norm_sq=Fraction(0),
                residual_norm_sq=Fraction(0),
                reduction_ratio=Fraction(0),
                cert_two_dot_plus_gamma_sq=Fraction(0),
                exact_annihilation=False,
                strict_reduction=False,
                is_borromean=False,
                rejected_reason="zero_initial_norm",
            )

        r1_sq = _vec_norm_sq([w + a for w, a in zip(omega, g1)])
        r2_sq = _vec_norm_sq([w + b for w, b in zip(omega, g2)])
        r12_sq = _vec_norm_sq([w + ab for w, ab in zip(omega, g12)])
        cert = Fraction(2) * _vec_dot(omega, g12) + _vec_norm_sq(g12)
        if r12_sq - init_sq != cert:
            raise AssertionError("Exact-Q 2-key Borromean identity violated")

        ratio1 = (init_sq - r1_sq) / init_sq
        ratio2 = (init_sq - r2_sq) / init_sq
        ratio12 = (init_sq - r12_sq) / init_sq

        # Genuine 2-key Borromean synergy:
        # 1. Joint residual is strictly smaller than BOTH individual residuals AND initial norm;
        # 2. Super-additive or cooperative: either each single key stalls/misses (< 3/4) while joint >= 3/4
        #    or joint ratio exceeds max(ratio1, ratio2) by a clear margin AND both keys contribute!
        strict = (r12_sq < init_sq) and (r12_sq < r1_sq) and (r12_sq < r2_sq)
        # Check pairwise non-annihilation + genuine multi-key contribution
        both_needed = (r1_sq > 0) and (r2_sq > 0) and (r12_sq < r1_sq) and (r12_sq < r2_sq)
        # Super-additivity test: transverse cancellation or strict pairwise stall (r1 >= init or r2 >= init)
        super_additive = ratio12 > (max(Fraction(0), ratio1) + max(Fraction(0), ratio2))
        completes_lock = (ratio12 >= Fraction(3, 4)) and (ratio1 < Fraction(3, 4)) and (ratio2 < Fraction(3, 4))
        is_borromean = strict and both_needed and (super_additive or completes_lock)

        return LockKeyResult(
            lock_id=lock_card.id,
            key_ids=pair_ids,
            channels=eval_channels,
            initial_norm_sq=init_sq,
            residual_norm_sq=r12_sq,
            reduction_ratio=ratio12,
            cert_two_dot_plus_gamma_sq=cert,
            exact_annihilation=(r12_sq == 0),
            strict_reduction=strict,
            is_borromean=is_borromean,
            borromean_single_ratios=(ratio1, ratio2),
            type_compatible=True,
        )


# ---------------------------------------------------------------------------
# 3. Hodge 1-Laplacian (L_1 = B_1^T B_1 + B_2 B_2^T) Harmonic Hole Detector
# ---------------------------------------------------------------------------


class HodgeHoleDetector:
    """Exact-Q simplicial 2-complex builder and harmonic 1-cycle detector."""

    def __init__(self, version: str = "v0.2") -> None:
        self.version = version

    def detect_holes(
        self,
        cards: Mapping[str, OperatorCard],
        edges: Sequence[tuple[str, str]],
        filled_triangles: Sequence[tuple[str, str, str]],
        max_cycle_len: int = 5,
    ) -> dict[str, Any]:
        """Build B_1, B_2, verify B_1 B_2 = 0, compute ker(L_1), and rank unfilled cycles."""
        nodes = sorted(cards.keys())
        node_to_idx = {n: i for i, n in enumerate(nodes)}

        # Canonical undirected oriented edges u < v
        canon_edges: list[tuple[str, str]] = sorted({
            (u, v) if u < v else (v, u)
            for u, v in edges
            if u != v and u in node_to_idx and v in node_to_idx
        })
        edge_to_idx = {e: i for i, e in enumerate(canon_edges)}
        n_v = len(nodes)
        n_e = len(canon_edges)

        # Canonical filled triangles (u < v < w) whose 3 boundary edges exist
        canon_tris: list[tuple[str, str, str]] = []
        seen_tris: set[tuple[str, str, str]] = set()
        for tri in filled_triangles:
            s = tuple(sorted(set(tri)))
            if len(s) != 3:
                continue
            u, v, w = s
            if (u, v) in edge_to_idx and (v, w) in edge_to_idx and (u, w) in edge_to_idx:
                if s not in seen_tris:
                    seen_tris.add(s)
                    canon_tris.append((u, v, w))
        canon_tris.sort()
        n_t = len(canon_tris)

        # Build B_1 (n_v x n_e): for edge e = (u -> v), B_1[u, e] = -1, B_1[v, e] = +1
        b1: list[list[Fraction]] = [[Fraction(0)] * n_e for _ in range(n_v)]
        for e_idx, (u, v) in enumerate(canon_edges):
            b1[node_to_idx[u]][e_idx] = Fraction(-1)
            b1[node_to_idx[v]][e_idx] = Fraction(1)

        # Build B_2 (n_e x n_t): for triangle (u < v < w), boundary = (u,v) + (v,w) - (u,w)
        b2: list[list[Fraction]] = [[Fraction(0)] * n_t for _ in range(n_e)]
        for t_idx, (u, v, w) in enumerate(canon_tris):
            b2[edge_to_idx[(u, v)]][t_idx] = Fraction(1)
            b2[edge_to_idx[(v, w)]][t_idx] = Fraction(1)
            b2[edge_to_idx[(u, w)]][t_idx] = Fraction(-1)

        # Exact algebraic verification: B_1 * B_2 == 0
        for r in range(n_v):
            for c in range(n_t):
                acc = Fraction(0)
                for k in range(n_e):
                    acc += b1[r][k] * b2[k][c]
                if acc != 0:
                    raise AssertionError(f"Simplicial boundary squared non-zero at ({r}, {c}): {acc}")

        b2_t = _mat_transpose(b2) if n_t > 0 else []
        stacked = b1 + b2_t
        harmonic_basis = exact_rref_nullspace(stacked) if n_e > 0 else []

        # Verify exact quadratic form z^T L_1 z = ||B_1 z||^2 + ||B_2^T z||^2 == 0 for every basis vector
        for z in harmonic_basis:
            e1 = _vec_norm_sq(_mat_vec(b1, z)) if n_v > 0 else Fraction(0)
            e2 = _vec_norm_sq(_mat_vec(b2_t, z)) if n_t > 0 else Fraction(0)
            if e1 + e2 != 0:
                raise AssertionError(f"Harmonic basis vector has non-zero Hodge energy: {e1 + e2}")

        # Find minimal unfilled cycles (triangles first, then chordless 4-cycles / up to max_cycle_len)
        adj: dict[str, set[str]] = {n: set() for n in nodes}
        for u, v in canon_edges:
            adj[u].add(v)
            adj[v].add(u)

        filled_set = set(canon_tris)
        holes: list[HodgeHole] = []
        seen_cycles: set[tuple[str, ...]] = set()

        # 1. Unfilled 3-cycles (empty triangles) — highest-signal missing 3-way convergences!
        for i, u in enumerate(nodes):
            nbrs_u = sorted(x for x in adj[u] if x > u)
            for j_idx, v in enumerate(nbrs_u):
                for w in nbrs_u[j_idx + 1:]:
                    if w in adj[v] and (u, v, w) not in filled_set:
                        cyc = (u, v, w)
                        if cyc in seen_cycles:
                            continue
                        seen_cycles.add(cyc)
                        # Cycle indicator 1-cochain c = +(u,v) + (v,w) - (u,w)
                        cyc_vec = [Fraction(0)] * n_e
                        cyc_vec[edge_to_idx[(u, v)]] = Fraction(1)
                        cyc_vec[edge_to_idx[(v, w)]] = Fraction(1)
                        cyc_vec[edge_to_idx[(u, w)]] = Fraction(-1)
                        # Check non-zero projection onto harmonic space ker(L_1)
                        # A cycle is non-bounding iff it is not in im(B_2), equivalently it has
                        # non-zero inner product with at least one basis vector in ker(L_1)!
                        best_h = None
                        for h_vec in harmonic_basis:
                            if _vec_dot(cyc_vec, h_vec) != 0:
                                best_h = h_vec
                                break
                        if best_h is None:
                            continue
                        h_map = {
                            canon_edges[idx]: val
                            for idx, val in enumerate(best_h)
                            if val != 0
                        }
                        holes.append(self._score_hole(cards, cyc, ((u, v), (v, w), (u, w)), h_map))

        # 2. Unfilled chordless 4-cycles (when max_cycle_len >= 4)
        if max_cycle_len >= 4 and len(harmonic_basis) > 0:
            for u in nodes:
                for v in sorted(x for x in adj[u] if x > u):
                    for w in sorted(x for x in adj[v] if x > u and x != u and x not in adj[u]):
                        for x in sorted(y for y in adj[w] if y > v and y in adj[u] and y not in adj[v]):
                            cyc = (u, v, w, x)
                            if cyc in seen_cycles:
                                continue
                            seen_cycles.add(cyc)
                            e_list = (
                                (min(u, v), max(u, v)),
                                (min(v, w), max(v, w)),
                                (min(w, x), max(w, x)),
                                (min(x, u), max(x, u)),
                            )
                            cyc_vec = [Fraction(0)] * n_e
                            for a_n, b_n in ((u, v), (v, w), (w, x), (x, u)):
                                sgn = Fraction(1) if a_n < b_n else Fraction(-1)
                                cyc_vec[edge_to_idx[(min(a_n, b_n), max(a_n, b_n))]] += sgn
                            best_h = None
                            for h_vec in harmonic_basis:
                                if _vec_dot(cyc_vec, h_vec) != 0:
                                    best_h = h_vec
                                    break
                            if best_h is None:
                                continue
                            h_map = {
                                canon_edges[idx]: val
                                for idx, val in enumerate(best_h)
                                if val != 0
                            }
                            holes.append(self._score_hole(cards, cyc, e_list, h_map))

        holes.sort(key=lambda h: (-h.priority_score, len(h.cycle_nodes), h.cycle_nodes))
        return {
            "num_vertices": n_v,
            "num_edges": n_e,
            "num_filled_triangles": n_t,
            "betti_1": len(harmonic_basis),
            "boundary_squared_zero": True,
            "holes": holes,
        }

    def _score_hole(
        self,
        cards: Mapping[str, OperatorCard],
        cycle_nodes: tuple[str, ...],
        cycle_edges: tuple[tuple[str, str], ...],
        harmonic_map: dict[tuple[str, str], Fraction],
    ) -> HodgeHole:
        repos = {cards[n].repo for n in cycle_nodes}
        pillars = {cards[n].pillar for n in cycle_nodes}
        k = len(cycle_nodes)
        if self.version == "v0.1":
            # v0.1: uniform topological hole priority (no shortness or cross-repo diversity weighting)
            priority = Fraction(1, 1)
        else:
            # v0.2: favor minimal-length cycles with high cross-repo & cross-pillar diversity
            shortness = Fraction(3, k)
            repo_div = Fraction(len(repos), k)
            pillar_div = Fraction(len(pillars), k)
            priority = shortness * (Fraction(1, 2) + repo_div + pillar_div)
        return HodgeHole(
            cycle_nodes=cycle_nodes,
            cycle_edges=cycle_edges,
            harmonic_vector=harmonic_map,
            quadform_energy=Fraction(0, 1),
            distinct_repos=len(repos),
            distinct_pillars=len(pillars),
            priority_score=priority,
        )


# ---------------------------------------------------------------------------
# 4. Cayley-Menger 3-Body Resonance Operator (S^{d-1} Gram Lift)
# ---------------------------------------------------------------------------


class CayleyMengerResonance:
    """3-body Gram determinant lift on normalized bare-primitive vectors."""

    SCALE = 10000  # Exact integer-scaled cosine denominator for deterministic exact-Q math

    def __init__(self, version: str = "v0.2") -> None:
        self.version = version

    @staticmethod
    def _build_idf(cards: Sequence[OperatorCard], use_lexical: bool) -> dict[str, Fraction]:
        n = max(1, len(cards))
        df: dict[str, int] = {}
        for c in cards:
            feats = set(c.bare_primitives)
            if use_lexical:
                feats |= set(c.lexical_terms)
            for f in feats:
                df[f] = df.get(f, 0) + 1
        # Exact rational smooth IDF weight: (n + 1) / (df + 1)
        return {f: Fraction(n + 1, count + 1) for f, count in df.items()}

    def _scaled_cosine(
        self,
        a: OperatorCard,
        b: OperatorCard,
        weights: Mapping[str, Fraction],
        use_lexical: bool,
    ) -> Fraction:
        fa = set(a.bare_primitives)
        fb = set(b.bare_primitives)
        if use_lexical:
            fa |= set(a.lexical_terms)
            fb |= set(b.lexical_terms)
        if not fa or not fb:
            return Fraction(0)
        dot = Fraction(0)
        for t in fa & fb:
            w = weights.get(t, Fraction(1))
            dot += w * w
        if dot == 0:
            return Fraction(0)
        na_sq = sum((weights.get(t, Fraction(1)) ** 2 for t in fa), Fraction(0))
        nb_sq = sum((weights.get(t, Fraction(1)) ** 2 for t in fb), Fraction(0))
        # Exact integer-sqrt quantized cosine in [0, 1] with denominator SCALE
        # cos^2 = dot^2 / (na_sq * nb_sq)
        cos_sq = (dot * dot) / (na_sq * nb_sq)
        scaled_sq = cos_sq * (self.SCALE * self.SCALE)
        num_int = math.isqrt((scaled_sq.numerator) // scaled_sq.denominator)
        return Fraction(min(num_int, self.SCALE), self.SCALE)

    def score_triad(
        self,
        c1: OperatorCard,
        c2: OperatorCard,
        c3: OperatorCard,
        idf_bare: Mapping[str, Fraction],
        idf_lex: Mapping[str, Fraction],
    ) -> CayleyTriad:
        if self.version == "v0.1":
            # v0.1 mixes raw lexical terms with uniform weights (vulnerable to vocabulary smuggling)
            unit_w: dict[str, Fraction] = {}
            c12 = self._scaled_cosine(c1, c2, unit_w, use_lexical=True)
            c23 = self._scaled_cosine(c2, c3, unit_w, use_lexical=True)
            c13 = self._scaled_cosine(c1, c3, unit_w, use_lexical=True)
            g_det = Fraction(1) + Fraction(2) * c12 * c23 * c13 - c12 * c12 - c23 * c23 - c13 * c13
            if g_det < 0:
                g_det = Fraction(0)
            mean_cos = (c12 + c23 + c13) / Fraction(3)
            # v0.1 linear combination without smuggling guard or cross-org diversity
            score = mean_cos + Fraction(1, 4) * g_det
            penalty = Fraction(0)
        else:
            # v0.2 uses strictly bare-primitive IDF vectors and penalizes lexical smuggling
            c12 = self._scaled_cosine(c1, c2, idf_bare, use_lexical=False)
            c23 = self._scaled_cosine(c2, c3, idf_bare, use_lexical=False)
            c13 = self._scaled_cosine(c1, c3, idf_bare, use_lexical=False)
            g_det = Fraction(1) + Fraction(2) * c12 * c23 * c13 - c12 * c12 - c23 * c23 - c13 * c13
            if g_det < 0:
                g_det = Fraction(0)

            # Vocabulary-smuggling diagnostic: high surface lexical similarity without bare-primitive support
            l12 = self._scaled_cosine(c1, c2, idf_lex, use_lexical=True)
            l23 = self._scaled_cosine(c2, c3, idf_lex, use_lexical=True)
            l13 = self._scaled_cosine(c1, c3, idf_lex, use_lexical=True)
            bare_mean = (c12 + c23 + c13) / Fraction(3)
            lex_mean = (l12 + l23 + l13) / Fraction(3)
            excess_lex = max(Fraction(0), lex_mean - bare_mean)
            penalty = excess_lex * Fraction(1, 2)

            # Balanced 3-body synergy: requires >=2 non-trivial links and non-collinear volume (det G_3 > 0)
            pos_edges = sum(1 for x in (c12, c23, c13) if x > 0)
            if pos_edges < 2:
                score = Fraction(0)
            else:
                orgs = len({c1.org, c2.org, c3.org})
                pillars = len({c1.pillar, c2.pillar, c3.pillar})
                div_bonus = Fraction(orgs + pillars, 4)
                # Geometric synergy: product of connectivity and non-collinear Gram volume
                raw_syn = bare_mean * (Fraction(1, 2) + g_det) * div_bonus
                score = max(Fraction(0), raw_syn - penalty)

        return CayleyTriad(
            members=tuple(sorted((c1.id, c2.id, c3.id))),
            cos_12=c12,
            cos_23=c23,
            cos_13=c13,
            gram_det=g_det,
            resonance_score=score,
            smuggling_penalty=penalty,
            distinct_orgs=len({c1.org, c2.org, c3.org}),
            distinct_pillars=len({c1.pillar, c2.pillar, c3.pillar}),
        )


# ---------------------------------------------------------------------------
# 5. Unified BraidEngine (`v0.1` vs `v0.2`)
# ---------------------------------------------------------------------------


class BraidEngine:
    """Unified cyclic convergence discovery engine supporting versioned `v0.1` and `v0.2`."""

    def __init__(self, version: str = "v0.2") -> None:
        if version not in ("v0.1", "v0.2"):
            raise ValueError(f"Unsupported BraidEngine version: {version!r}")
        self.version = version

    def build_hypergraph(
        self,
        cards: Sequence[OperatorCard],
        known_filled_triangles: Sequence[tuple[str, str, str]] = (),
        top_k_hyperedges: int = 100,
    ) -> dict[str, Any]:
        """Run full cyclic Lock x Key, Borromean 2-key, Hodge hole, and Cayley-Menger analysis."""
        hg = CyclicHypergraph(cards)
        ordered = sorted(cards, key=lambda c: (c.timestamp_order, c.id))
        card_map = {c.id: c for c in ordered}

        scales = LockKeySolver.compute_channel_scales(ordered)
        solver = LockKeySolver(
            channel_scales=scales,
            normalize_channels=(self.version == "v0.2"),
            enforce_carrier_types=True,
            status_firewall=(self.version == "v0.2"),
            aux_scope_guard=(self.version == "v0.2"),
        )
        hodge = HodgeHoleDetector(version=self.version)
        cayley = CayleyMengerResonance(version=self.version)
        idf_bare = CayleyMengerResonance._build_idf(ordered, use_lexical=False)
        idf_lex = CayleyMengerResonance._build_idf(ordered, use_lexical=True)

        # 1. Single-key Lock x Key edges (allows cycles & mutual dualities!)
        single_results: list[LockKeyResult] = []
        single_by_pair: dict[tuple[str, str], LockKeyResult] = {}
        for lock_c in ordered:
            if not lock_c.obstructions:
                continue
            for key_c in ordered:
                if key_c.id == lock_c.id or not key_c.cancellations:
                    continue
                res = solver.evaluate_single_key(lock_c, key_c)
                if res.strict_reduction:
                    single_results.append(res)
                    single_by_pair[(lock_c.id, key_c.id)] = res
                    hg.add_directed_edge(key_c.id, lock_c.id)

        # Detect mutual dualities (2-cycles: A unlocks B AND B unlocks A)
        mutual_dualities: list[tuple[str, str]] = []
        seen_dual: set[tuple[str, str]] = set()
        for (l_id, k_id), r_ab in single_by_pair.items():
            if (k_id, l_id) in single_by_pair:
                pair = (min(l_id, k_id), max(l_id, k_id))
                if pair not in seen_dual:
                    seen_dual.add(pair)
                    mutual_dualities.append(pair)
                    r_ba = single_by_pair[(k_id, l_id)]
                    dual_score = (r_ab.reduction_ratio + r_ba.reduction_ratio) * (
                        Fraction(3, 2) if self.version == "v0.2" else Fraction(1, 1)
                    )
                    hg.add_hyperedge(
                        Hyperedge(
                            id=f"dual:{pair[0]}<->{pair[1]}",
                            members=pair,
                            kind="cyclic_duality",
                            score=dual_score,
                            is_cyclic=True,
                            is_borromean=False,
                            details={
                                "ratio_ab": format_fraction(r_ab.reduction_ratio),
                                "ratio_ba": format_fraction(r_ba.reduction_ratio),
                            },
                        )
                    )

        # Add citation edges to directed graph too (so retrodictive cycles combining citations + keys appear)
        for c in ordered:
            for cited in c.citations:
                if cited in card_map:
                    hg.add_directed_edge(cited, c.id)

        directed_cycles = hg.find_directed_cycles(max_len=3)
        sccs = [comp for comp in hg.strongly_connected_components() if len(comp) >= 2]

        # Score single-key hyperedges
        for res in single_results:
            lc = card_map[res.lock_id]
            kc = card_map[res.key_ids[0]]
            base = res.reduction_ratio
            if self.version == "v0.2":
                # Cross-repo / cross-pillar bonus + exact annihilation bonus
                repo_mult = Fraction(5, 4) if lc.repo != kc.repo else Fraction(3, 4)
                pillar_mult = Fraction(6, 5) if lc.pillar != kc.pillar else Fraction(1, 1)
                annih_bonus = Fraction(1, 2) if res.exact_annihilation else Fraction(0)
                score = base * repo_mult * pillar_mult + annih_bonus
            else:
                score = base
            hg.add_hyperedge(
                Hyperedge(
                    id=f"lk1:{res.lock_id}<-{res.key_ids[0]}",
                    members=tuple(sorted((res.lock_id, res.key_ids[0]))),
                    kind="lock_key_1",
                    score=score,
                    is_cyclic=(min(res.lock_id, res.key_ids[0]), max(res.lock_id, res.key_ids[0])) in seen_dual,
                    is_borromean=False,
                    details={
                        "lock": res.lock_id,
                        "key": res.key_ids[0],
                        "reduction_ratio": format_fraction(res.reduction_ratio),
                        "exact_annihilation": res.exact_annihilation,
                    },
                )
            )

        # 2. Borromean 2-key Lock x Key braids (k=3 hyperedges!)
        borromean_results: list[LockKeyResult] = []
        # Candidate keys for each lock: any card with non-empty cancellations touching lock or transverse channel
        key_candidates_by_lock: dict[str, list[OperatorCard]] = {}
        for lock_c in ordered:
            if not lock_c.obstructions:
                continue
            lock_chs = set(lock_c.obstructions.keys())
            cands = [
                kc for kc in ordered
                if kc.id != lock_c.id
                and kc.cancellations
                and (set(kc.cancellations.keys()) & lock_chs)
            ]
            key_candidates_by_lock[lock_c.id] = cands

        for lock_id, cands in key_candidates_by_lock.items():
            lock_c = card_map[lock_id]
            for i in range(len(cands)):
                for j in range(i + 1, len(cands)):
                    res2 = solver.evaluate_borromean_pair(lock_c, cands[i], cands[j])
                    if res2.is_borromean:
                        borromean_results.append(res2)
                        tri = tuple(sorted((lock_id, cands[i].id, cands[j].id)))
                        repos = len({card_map[m].repo for m in tri})
                        pillars = len({card_map[m].pillar for m in tri})
                        if self.version == "v0.2":
                            score = res2.reduction_ratio * Fraction(3 + repos + pillars, 3) + (
                                Fraction(1, 1) if res2.exact_annihilation else Fraction(1, 4)
                            )
                        else:
                            score = res2.reduction_ratio
                        hg.add_hyperedge(
                            Hyperedge(
                                id=f"borr:{tri[0]}+{tri[1]}+{tri[2]}",
                                members=tri,
                                kind="borromean_2key",
                                score=score,
                                is_cyclic=False,
                                is_borromean=True,
                                details={
                                    "lock": lock_id,
                                    "keys": list(res2.key_ids),
                                    "reduction_ratio": format_fraction(res2.reduction_ratio),
                                    "single_ratios": [format_fraction(x) for x in res2.borromean_single_ratios],
                                    "exact_annihilation": res2.exact_annihilation,
                                },
                            )
                        )

        # 3. Hodge 1-Laplacian Simplicial Complex & Harmonic Holes
        # Edges = citations + verified 1-key links + strong bare-primitive bridges
        simplicial_edges: set[tuple[str, str]] = set()
        for c in ordered:
            for cited in c.citations:
                if cited in card_map and cited != c.id:
                    simplicial_edges.add((min(c.id, cited), max(c.id, cited)))
        for res in single_results:
            u, v = res.lock_id, res.key_ids[0]
            simplicial_edges.add((min(u, v), max(u, v)))
        # Add strong bare-primitive pairwise links (>=2 shared bare primitives)
        for i in range(len(ordered)):
            p_i = set(ordered[i].bare_primitives)
            for j in range(i + 1, len(ordered)):
                shared_p = p_i & set(ordered[j].bare_primitives)
                if len(shared_p) >= 2:
                    u, v = ordered[i].id, ordered[j].id
                    simplicial_edges.add((min(u, v), max(u, v)))

        hodge_out = hodge.detect_holes(
            cards=card_map,
            edges=sorted(simplicial_edges),
            filled_triangles=known_filled_triangles,
            max_cycle_len=4,
        )
        for hole in hodge_out["holes"]:
            hg.add_hyperedge(
                Hyperedge(
                    id=f"hodge:{'+'.join(hole.cycle_nodes)}",
                    members=hole.cycle_nodes,
                    kind="hodge_hole",
                    score=hole.priority_score,
                    is_cyclic=True,
                    is_borromean=(len(hole.cycle_nodes) == 3),
                    details={
                        "cycle_len": len(hole.cycle_nodes),
                        "distinct_repos": hole.distinct_repos,
                        "distinct_pillars": hole.distinct_pillars,
                        "quadform_energy": format_fraction(hole.quadform_energy),
                    },
                )
            )

        # 4. Cayley-Menger 3-body resonance on candidate connected triples (from simplicial graph)
        adj_u: dict[str, set[str]] = {c.id: set() for c in ordered}
        for u, v in simplicial_edges:
            adj_u[u].add(v)
            adj_u[v].add(u)

        # Evaluate 2-hop wedges & triangles for 3-body Cayley-Menger resonance
        cand_triples: set[tuple[str, str, str]] = set()
        for mid in sorted(adj_u.keys()):
            nbrs = sorted(adj_u[mid])
            # Cap wedge fan-out deterministically if dense
            for i in range(len(nbrs)):
                for j in range(i + 1, len(nbrs)):
                    tri = tuple(sorted((mid, nbrs[i], nbrs[j])))
                    cand_triples.add(tri)

        cayley_triads: list[CayleyTriad] = []
        for a_id, b_id, c_id in sorted(cand_triples):
            triad = cayley.score_triad(card_map[a_id], card_map[b_id], card_map[c_id], idf_bare, idf_lex)
            if triad.resonance_score > 0:
                cayley_triads.append(triad)
                hg.add_hyperedge(
                    Hyperedge(
                        id=f"cayley:{a_id}+{b_id}+{c_id}",
                        members=(a_id, b_id, c_id),
                        kind="cayley_triad",
                        score=triad.resonance_score,
                        is_cyclic=False,
                        is_borromean=(triad.gram_det > 0),
                        details={
                            "gram_det": format_fraction(triad.gram_det),
                            "cosines": [
                                format_fraction(triad.cos_12),
                                format_fraction(triad.cos_23),
                                format_fraction(triad.cos_13),
                            ],
                            "smuggling_penalty": format_fraction(triad.smuggling_penalty),
                        },
                    )
                )

        # Deduplicate hyperedges by member set (aggregating complementary modalities!)
        merged_scores: dict[tuple[str, ...], Fraction] = {}
        merged_kinds: dict[tuple[str, ...], list[str]] = {}
        merged_flags: dict[tuple[str, ...], dict[str, bool]] = {}
        for he in hg.hyperedges:
            m = tuple(sorted(he.members))
            merged_scores[m] = merged_scores.get(m, Fraction(0)) + he.score
            merged_kinds.setdefault(m, []).append(he.kind)
            fl = merged_flags.setdefault(m, {"is_cyclic": False, "is_borromean": False})
            fl["is_cyclic"] = fl["is_cyclic"] or he.is_cyclic
            fl["is_borromean"] = fl["is_borromean"] or he.is_borromean

        ranked = sorted(
            (
                Hyperedge(
                    id=f"braid:{'+'.join(m)}",
                    members=m,
                    kind="+".join(sorted(set(merged_kinds[m]))),
                    score=sc,
                    is_cyclic=merged_flags[m]["is_cyclic"],
                    is_borromean=merged_flags[m]["is_borromean"],
                    details={"modalities": sorted(set(merged_kinds[m]))},
                )
                for m, sc in merged_scores.items()
            ),
            key=lambda h: (-h.score, h.id),
        )[:top_k_hyperedges]

        return {
            "version": self.version,
            "card_count": len(ordered),
            "single_key_matches": single_results,
            "borromean_matches": borromean_results,
            "mutual_dualities": mutual_dualities,
            "directed_cycles": directed_cycles,
            "sccs": sccs,
            "hodge": hodge_out,
            "cayley_triads": sorted(cayley_triads, key=lambda t: (-t.resonance_score, t.members)),
            "ranked_hyperedges": ranked,
        }

    def rank_candidates_for_query(
        self,
        query_card: OperatorCard,
        pool_cards: Sequence[OperatorCard],
        known_filled_triangles: Sequence[tuple[str, str, str]] = (),
        top_k: int = 10,
    ) -> list[dict[str, Any]]:
        """Rank candidate partner cards (singletons AND 2-key Borromean pairs) for a query card."""
        all_cards = [c for c in pool_cards if c.id != query_card.id] + [query_card]
        analysis = self.build_hypergraph(
            all_cards,
            known_filled_triangles=known_filled_triangles,
            top_k_hyperedges=500,
        )
        card_map = {c.id: c for c in all_cards}
        idf_bare = CayleyMengerResonance._build_idf(all_cards, use_lexical=False)
        idf_lex = CayleyMengerResonance._build_idf(all_cards, use_lexical=True)
        cayley = CayleyMengerResonance(version=self.version)

        # Collect both 1-partner and 2-partner candidates involving query_card
        cand_scores: dict[tuple[str, ...], Fraction] = {}
        cand_meta: dict[tuple[str, ...], dict[str, Any]] = {}

        def _add_score(partners: tuple[str, ...], delta: Fraction, reason: str, is_borr: bool = False, is_cyc: bool = False) -> None:
            p = tuple(sorted(partners))
            cand_scores[p] = cand_scores.get(p, Fraction(0)) + delta
            m = cand_meta.setdefault(p, {"reasons": [], "is_borromean": False, "is_cyclic": False})
            if reason not in m["reasons"]:
                m["reasons"].append(reason)
            m["is_borromean"] = m["is_borromean"] or is_borr
            m["is_cyclic"] = m["is_cyclic"] or is_cyc

        # Precompute Borromean-subsumed partial keys in v0.2: if a single key leaves an un-canceled
        # aux:/transverse: side-effect and is strictly subsumed by an exact-annihilation 2-key
        # Borromean braid for the same lock, suppress the incomplete standalone lock_key_1 tag.
        subsumed_single_keys: set[tuple[str, str]] = set()
        if self.version == "v0.2":
            for res2 in analysis["borromean_matches"]:
                if res2.exact_annihilation:
                    for k_id in res2.key_ids:
                        k_card = card_map[k_id]
                        has_aux = any(
                            (ch.startswith("aux:") or ch.startswith("transverse:"))
                            and k_card.cancellations.get(ch, Fraction(0)) != 0
                            for ch in res2.channels
                        )
                        if has_aux:
                            subsumed_single_keys.add((res2.lock_id, k_id))

        # 1. From Lock x Key singletons (both query as lock AND query as key!)
        for res in analysis["single_key_matches"]:
            if (res.lock_id, res.key_ids[0]) in subsumed_single_keys:
                continue
            if res.lock_id == query_card.id:
                k_id = res.key_ids[0]
                bonus = Fraction(3, 2) if (self.version == "v0.2" and res.exact_annihilation) else Fraction(1)
                repo_w = Fraction(5, 4) if (self.version == "v0.2" and card_map[k_id].repo != query_card.repo) else Fraction(1)
                _add_score((k_id,), (res.reduction_ratio * Fraction(3) + bonus) * repo_w, "lock_key_1")
            elif res.key_ids[0] == query_card.id:
                l_id = res.lock_id
                bonus = Fraction(3, 2) if (self.version == "v0.2" and res.exact_annihilation) else Fraction(1)
                repo_w = Fraction(5, 4) if (self.version == "v0.2" and card_map[l_id].repo != query_card.repo) else Fraction(1)
                _add_score((l_id,), (res.reduction_ratio * Fraction(3) + bonus) * repo_w, "key_unlocks_lock")

        # 2. Mutual dualities (cyclic 2-loops!)
        for u, v in analysis["mutual_dualities"]:
            if u == query_card.id or v == query_card.id:
                other = v if u == query_card.id else u
                w = Fraction(3, 1) if self.version == "v0.2" else Fraction(1, 2)
                _add_score((other,), w, "cyclic_duality", is_cyc=True)

        # 3. Directed 3-cycles (retrodictive loops!)
        for cyc in analysis["directed_cycles"]:
            if query_card.id in cyc and len(cyc) == 3:
                others = tuple(sorted(x for x in cyc if x != query_card.id))
                w = Fraction(5, 2) if self.version == "v0.2" else Fraction(1, 2)
                _add_score(others, w, "retrodictive_cycle", is_cyc=True)

        # 4. Borromean 2-key braids
        for res2 in analysis["borromean_matches"]:
            members = (res2.lock_id,) + res2.key_ids
            if query_card.id in members:
                others = tuple(sorted(x for x in members if x != query_card.id))
                if self.version == "v0.2":
                    w = res2.reduction_ratio * Fraction(5) + (Fraction(2) if res2.exact_annihilation else Fraction(1))
                else:
                    w = res2.reduction_ratio * Fraction(2)
                _add_score(others, w, "borromean_2key", is_borr=True)

        # 5. Hodge harmonic holes containing query_card
        for hole in analysis["hodge"]["holes"]:
            if query_card.id in hole.cycle_nodes:
                others = tuple(sorted(x for x in hole.cycle_nodes if x != query_card.id))
                w = hole.priority_score * (Fraction(2) if self.version == "v0.2" else Fraction(1, 2))
                _add_score(others, w, "hodge_hole", is_borr=(len(hole.cycle_nodes) == 3), is_cyc=True)

        # 6. Cayley-Menger 3-body resonance containing query_card
        for triad in analysis["cayley_triads"]:
            if query_card.id in triad.members:
                others = tuple(sorted(x for x in triad.members if x != query_card.id))
                w = triad.resonance_score * (Fraction(3, 2) if self.version == "v0.2" else Fraction(2))
                _add_score(others, w, "cayley_triad", is_borr=(triad.gram_det > 0))

        # 7. Pairwise bare-primitive fallback (with smuggling penalty in v0.2, raw lexical in v0.1!)
        for other in pool_cards:
            if other.id == query_card.id:
                continue
            if self.version == "v0.1":
                cos_val = cayley._scaled_cosine(query_card, other, {}, use_lexical=True)
                if cos_val > 0:
                    # v0.1 gives strong weight to raw lexical+primitive overlap (prone to smuggling FPs)
                    _add_score((other.id,), cos_val * Fraction(5, 2), "raw_overlap")
            else:
                if other.status == "FALSIFIED" and query_card.status != "FALSIFIED" and not other.obstructions:
                    continue
                bare_cos = cayley._scaled_cosine(query_card, other, idf_bare, use_lexical=False)
                lex_cos = cayley._scaled_cosine(query_card, other, idf_lex, use_lexical=True)
                smug = max(Fraction(0), lex_cos - bare_cos)
                repo_w = Fraction(6, 5) if other.repo != query_card.repo else Fraction(4, 5)
                net = max(Fraction(0), bare_cos * repo_w - smug * Fraction(3, 4))
                if net > 0:
                    _add_score((other.id,), net * Fraction(3, 2), "bare_primitive_idf")

        ranked = sorted(
            cand_scores.items(),
            key=lambda kv: (-kv[1], len(kv[0]), kv[0]),
        )[:top_k]

        return [
            {
                "partners": list(partners),
                "score": format_fraction(score),
                "score_float": round(float(score), 6),
                "reasons": sorted(cand_meta[partners]["reasons"]),
                "is_borromean": cand_meta[partners]["is_borromean"],
                "is_cyclic": cand_meta[partners]["is_cyclic"],
            }
            for partners, score in ranked
        ]
