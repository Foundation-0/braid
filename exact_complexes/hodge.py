"""Unweighted simplicial chains over Q. A simplex is a nonempty vertex bitset."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def closure(facets):
    """All nonempty faces of a family of maximal simplices, in mask order."""
    result = set()
    for top in facets:
        if type(top) is not int or top <= 0:
            raise ValueError("invalid simplex mask")
        s = top
        while s:
            result.add(s)
            s = (s - 1) & top
    return tuple(sorted(result))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))


def orthogonal(rows):
    """Rational Gram-Schmidt without square roots. Return (vector, norm²) pairs."""
    basis = []
    for row in rows:
        v = list(row)
        for u, norm in basis:
            scale = dot(u, v) / norm
            if scale:
                v = [x - scale * y for x, y in zip(v, u)]
        if any(v):
            basis.append((v, dot(v, v)))
    return basis


def outer_sum(basis, m):
    return [[sum((v[i] * v[j] / norm for v, norm in basis), Q(0))
             for j in range(m)] for i in range(m)]


@dataclass
class Decomposition:
    simplices: tuple
    laplacian: list
    gradient: list
    curl: list
    harmonic: list
    betti: int

    def split(self, chain):
        if len(chain) != len(self.simplices) or any(type(x) not in (int, Q) for x in chain):
            raise ValueError("expected one rational per simplex")
        return tuple([dot(row, chain) for row in matrix]
                     for matrix in (self.gradient, self.curl, self.harmonic))


class Complex:
    def __init__(self, faces):
        self.faces = tuple(faces)
        seen = {0}
        for s in self.faces:
            if type(s) is not int or s <= 0 or s in seen or any(s ^ b not in seen for b in bits(s)):
                raise ValueError("faces must be positive, unique and downward closed")
            seen.add(s)
        if self.faces != tuple(sorted(self.faces)):
            raise ValueError("faces must be in mask order")

    def level(self, k):
        return tuple(s for s in self.faces if s.bit_count() == k + 1)

    def boundary(self, k):
        """Rows of B_k, with the empty boundary at degree zero."""
        if type(k) is not int or k < 0:
            raise ValueError("invalid degree")
        columns = self.level(k)
        rows = {s: [0] * len(columns) for s in self.level(k - 1)}
        for j, s in enumerate(columns):
            for i, bit in enumerate(bits(s)):
                if k:
                    rows[s ^ bit][j] = (-1) ** i
        return list(rows.values())

    def generators(self, k):
        return self.boundary(k), list(zip(*self.boundary(k + 1)))

    def betti(self, k):
        return len(self.level(k)) - sum(len(orthogonal(rows)) for rows in self.generators(k))

    def hodge(self, k):
        down, up = self.generators(k)
        m = len(self.level(k))
        if any(dot(u, v) for u in down for v in up):
            raise ArithmeticError("successive boundaries must compose to zero")
        g, c = orthogonal(down), orthogonal(up)
        grad, curl = outer_sum(g, m), outer_sum(c, m)
        harm = [[int(i == j) - grad[i][j] - curl[i][j] for j in range(m)] for i in range(m)]
        lap = outer_sum([(v, Q(1)) for v in down + up], m)
        return Decomposition(self.level(k), lap, grad, curl, harm, m - len(g) - len(c))


def primitive(v):
    scale = lcm(*(x.denominator for x in v))
    ints = [int(x * scale) for x in v]
    divisor = gcd(*ints)
    if next(x for x in ints if x) < 0:
        divisor = -divisor
    return [x // divisor for x in ints]


def minimum_cycle(space):
    """First minimum-support primitive harmonic vector in degree one.

    A minimum support cuts out a line. Intersect the harmonic space with
    coordinate hyperplanes in increasing index order until one line remains.
    Each intersection uses only exact integer operations after clearing scales.
    """
    m = len(space.simplices)
    if not space.betti:
        return [0] * m
    basis = [primitive(v) for v, _ in orthogonal(space.harmonic)]

    def lines(rows, start):
        if len(rows) == 1:
            yield rows[0]
            return
        for j in range(start, m - len(rows) + 2):
            pivot = next((v for v in rows if v[j]), None)
            if pivot is None:
                continue
            reduced = [primitive([pivot[j] * a - v[j] * b for a, b in zip(v, pivot)])
                       if v[j] else v for v in rows if v is not pivot]
            yield from lines(reduced, j + 1)

    def order(v):
        support = tuple(i for i, x in enumerate(v) if x)
        return len(support), support

    return min(lines(basis, 0), key=order)


def incidence_duality(complex_):
    """Return Q_0, unsigned rank, vertex gauge and fundamental cycle parity."""
    vertices, edges = complex_.level(0), complex_.level(1)
    incidence = [[abs(x) for x in row] for row in complex_.boundary(1)]
    signless = [[dot(row, col) for col in incidence] for row in incidence]
    rank = len(orthogonal(incidence))

    forest = {v: [] for v in vertices}
    groups = {v: v for v in vertices}
    for e in edges:
        u, v = bits(e)
        if groups[u] != groups[v]:
            forest[u].append(v)
            forest[v].append(u)
            groups = {i: groups[u] if g == groups[v] else g for i, g in groups.items()}
    gauge = {}
    for root in vertices:
        if root in gauge:
            continue
        gauge[root] = 1
        stack = [root]
        while stack:
            u = stack.pop()
            for v in forest[u]:
                if v not in gauge:
                    gauge[v] = -gauge[u]
                    stack.append(v)
    parity = [int(gauge[u] == gauge[v]) for u, v in map(bits, edges)]
    odd = {groups[e & -e] for e, flag in zip(edges, parity) if flag}
    if len(vertices) - rank != len(set(groups.values()) - odd):
        raise ArithmeticError("unsigned rank and holonomy disagree")
    return signless, rank, [gauge[v] for v in vertices], parity


def shear_nullity(complex_):
    """Nullity of the unsigned energy on the trace-free axial subspace."""
    n = len(complex_.level(0))
    constraints = [[abs(x) for x in edge] for edge in zip(*complex_.boundary(1))]
    return n - len(orthogonal(constraints + [[1] * n]))


def hodge_claims(faces, colors, chains=None):
    n = len(colors)
    x = Complex(faces)
    if x.level(0) != tuple(1 << i for i in range(n)) or any(
            type(c) is not int or not 0 <= c <= 2 for c in colors):
        raise ValueError("invalid vertex colouring")
    space = x.hodge(1)
    _, rank, _, parity = incidence_duality(x)
    pairs = []
    for color in range(3):
        removed = sum(1 << i for i, c in enumerate(colors) if c == color)
        pairs.append(Complex(s for s in faces if not s & removed).betti(1))
    triple = int(len(set(colors)) == 3 and not any(pairs) and space.betti > 0)
    claims = [x.betti(0), space.betti, x.betti(2), rank, *pairs, triple,
              *parity, *minimum_cycle(space)]
    for projector in (space.gradient, space.curl, space.harmonic):
        for row in projector:
            claims.extend(row)
    claims.append(shear_nullity(x))
    if chains is not None:
        m = len(space.simplices)
        if len(chains) != 3 * m:
            raise ValueError("expected one lock and two keys")
        w, a, b = chains[:m], chains[m:2*m], chains[2*m:]
        projections = [space.split(v)[2] for v in (w, a, b)]
        for projected in projections:
            claims.extend(projected)

        def energy(*vectors):
            return sum((sum(xs) ** 2 for xs in zip(*vectors)), Q(0))

        initial = energy(w)
        joint = energy(w, a, b)
        deltas = [2 * dot(w, v) + dot(v, v) for v in (a, b)]
        strict = (triple and list(w) == projections[0] and initial > 0
                  and min(deltas) > 0 and joint == 0)
        claims.extend([initial, initial + deltas[0], initial + deltas[1],
                       energy(a, b), joint, int(strict)])
    return claims
