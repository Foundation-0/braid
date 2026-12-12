"""Rational tests for real realizations of signed squared separations.

Distances use lexicographic pair order, starting at vertex zero. Coincident
points are allowed. No square roots or floating point comparisons are needed.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product


def _rational(x):
    if type(x) not in (int, Fraction):
        raise ValueError("squared separations must be integers or fractions")
    return Fraction(x)


def _distances(n, bars):
    if len(bars) != n * (n - 1) // 2:
        raise ValueError("wrong distance count")
    matrix = [[Fraction(0)] * n for _ in range(n)]
    for (i, j), value in zip(combinations(range(n), 2), bars):
        matrix[i][j] = matrix[j][i] = _rational(value)
    return matrix


def _gram(matrix, vertices):
    origin, *rest = vertices
    return [[(matrix[origin][i] + matrix[origin][j] - matrix[i][j]) / 2
             for j in rest] for i in rest]


def _reduce(gram, k):
    """Determinant and inertia of the leading k-block, with partial elimination.

    Pivots are restricted to the base. When its diagonal vanishes,
    a nonzero off-diagonal entry gives (e_i+e_j)^2 = 2 a_ij.
    All changes of basis have determinant ±1. On a singular base the
    residual starts with the zero block of its radical.
    """
    a = [row[:] for row in gram]
    det, pos, neg = Fraction(1), 0, 0
    for size in range(k, 0, -1):
        pivot = next((i for i in range(size) if a[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i, j in combinations(range(size), 2)
                         if a[i][j]), None)
            if pair is None:
                return Fraction(0), (pos, neg, size), a
            pivot, j = pair
            a[pivot] = [x + y for x, y in zip(a[pivot], a[j])]
            for row in a:
                row[pivot] += row[j]
        a[0], a[pivot] = a[pivot], a[0]
        for row in a:
            row[0], row[pivot] = row[pivot], row[0]
        p = a[0][0]
        det *= p
        pos += p > 0
        neg += p < 0
        a = [[x - row[0] * y / p for x, y in zip(row[1:], a[0][1:])]
             for row in a[1:]]
    return det, (pos, neg, 0), a


@dataclass(frozen=True)
class Quadratic:
    """Real D satisfying a D² + b D + c >= 0, including linear and constant cases."""

    a: Fraction
    b: Fraction
    c: Fraction

    def contains(self, trial):
        x = _rational(trial)
        return (self.a * x + self.b) * x + self.c >= 0

    def coefficients(self):
        """Canonical positive rescaling. Constant inequalities encode all or none."""
        lead = self.a or self.b
        if not lead:
            return [0, 0, -int(self.c < 0)]
        return [Fraction(x) / abs(lead) for x in (self.a, self.b, self.c)]

    def nonempty(self):
        if self.a == 0:
            return self.b != 0 or self.c >= 0
        return self.a > 0 or self.b ** 2 >= 4 * self.a * self.c


_EMPTY = Quadratic(0, 0, -1)
_LINE = Quadratic(0, 0, 0)


@dataclass(frozen=True)
class Completion:
    """Two exact sets of real completions of K5 minus edge 34."""

    d: Fraction
    hu: Fraction
    hv: Fraction
    m: Fraction
    euclidean: Quadratic
    lorentzian: Quadratic

    def polynomial(self, trial):
        """Pinned determinant polynomial F, identically zero on a singular base."""
        return (self.d * _rational(trial) - self.m) ** 2 - 4 * self.hu * self.hv


def _regions(pos, neg, residual):
    # The final two coordinates are apices. Their off-diagonal at trial D
    # is s-D/2. Any preceding rows are base radical vectors.
    u, s = residual[-2][-2:]
    v = residual[-1][-1]
    coupling = [row[-2:] for row in residual[:-2] if any(row[-2:])]
    if coupling:
        # Each independent coupling uses one positive and one negative
        # direction. For rank one, test only the uncoupled apex combination.
        x, y = coupling[0]
        if neg or any(x * b != y * a for a, b in coupling):
            return _EMPTY, _EMPTY
        # (y,-x) spans the kernel of the coupling.
        return _EMPTY, Quadratic(0, x * y, u * y**2 - 2 * s * x * y + v * x**2)

    # Only a two-by-two residual R remains. Its determinant is a concave
    # quadratic. A normal plane with one time and one space direction
    # requires det R <= 0. Extra space only rules out a negative definite R.
    inside = Quadratic(Fraction(-1, 4), s, u * v - s**2)
    outside = Quadratic(Fraction(1, 4), -s, s**2 - u * v)
    psd = inside if min(u, v) >= 0 else _EMPTY
    euclidean = psd if neg == 0 else _EMPTY
    if neg:
        lorentzian = psd if neg == 1 else _EMPTY
    else:
        lorentzian = outside if pos == 2 or max(u, v) < 0 else _LINE
    return euclidean, lorentzian


def completions(bars):
    """Classify all real completions from nine bars, even on a null base."""
    # Trial D=0. The mixed Gram entry for any other trial shifts by -D/2.
    g = _gram(_distances(5, [*bars, 0]), range(5))
    d, (pos, neg, _), residual = _reduce(g, 2)

    def adj(i, j):
        # p_i transposed times the base adjugate times p_j
        a, b = g[i][:2]
        x, y = g[j][:2]
        return a * x * g[1][1] + b * y * g[0][0] - (a * y + b * x) * g[0][1]

    hu = d * g[2][2] - adj(2, 2)
    hv = d * g[3][3] - adj(3, 3)
    m = 2 * (d * g[2][3] - adj(2, 3))
    return Completion(d, hu, hv, m, *_regions(pos, neg, residual))


def _five(bars, pinned):
    matrix = _distances(5, bars)
    claims = []
    faces_ok = True
    for mask in range(1, 32):
        vertices = [i for i in range(5) if mask >> i & 1]
        k = len(vertices) - 1
        if not k:
            continue
        det, (pos, neg, zero), _ = _reduce(_gram(matrix, vertices), k)
        # Subtract the anchor row/column in the bordered determinant.
        claims.append(-((-2) ** k) * det)
        if k == 3 and neg:
            faces_ok = False
    # The last mask is the entire simplex.
    euclidean, lorentzian = neg == 0, pos <= 3 and neg <= 1
    claims.extend([pos, neg, zero, int(euclidean), int(lorentzian),
                   int(faces_ok), int(faces_ok and not euclidean)])
    if pinned:
        c = completions(bars[:-1])
        f = c.polynomial(bars[-1])
        if (f != -4 * c.d * det or c.euclidean.contains(bars[-1]) != euclidean
                or c.lorentzian.contains(bars[-1]) != lorentzian):
            raise ArithmeticError("inconsistent Schur and full Gram tests")
        claims.extend([c.d, c.hu, c.hv, c.m, f, int(f == 0),
                       int(c.euclidean.nonempty()), int(c.lorentzian.nonempty()),
                       *c.euclidean.coefficients(), *c.lorentzian.coefficients()])
    return claims


def _apices(b, bars):
    g = _gram(_distances(b + 3, bars), range(b + 3))
    d, (pos, neg, _), r = _reduce(g, b - 1)
    if not d:
        raise ValueError("singular three-apex base")
    heights = [r[i][i] for i in range(3)]
    pairs = list(combinations(range(3), 2))
    mixed = [r[i][j] for i, j in pairs]
    matches = [int(r[i][j] ** 2 == heights[i] * heights[j]) for i, j in pairs]
    left = mixed[0] * mixed[1] * mixed[2]
    right = heights[0] * heights[1] * heights[2]
    # Rank at most one is equivalent to the three pair tests plus closure.
    _, (rp, rn, _), _ = _reduce(r, 3)
    if (rp + rn <= 1) != (all(matches) and left == right):
        raise ArithmeticError("inconsistent three-apex rank test")
    return [d, pos, neg, *heights, *mixed, *matches, left, right, int(left == right),
            int(neg + rn == 0 and pos + rp <= b),
            int(neg + rn <= 1 and pos + rp <= b - 1)]


def geometry_claims(tag, data):
    """Compute a G (five-point), K (pinned trial) or A (three-apex) transcript.

    G and K take ten bars. A takes the base vertex count b followed by all
    bars on b+3 vertices. Only A requires a nonsingular base Gram.
    """
    if tag in ("G", "K"):
        return _five(data, tag == "K")
    if tag == "A" and data and _rational(data[0]) in (2, 3, 4):
        return _apices(int(data[0]), data[1:])
    raise ValueError("unknown geometry tag or invalid base size")


def diameter_counts(m):
    """Exhaust all positive integer lengths through m, including flat faces."""
    if type(m) is not int or not 1 <= m <= 4:
        raise ValueError("diameter limit must be in 1..4")

    def inertia(n, lengths):
        g = _gram(_distances(n, [x*x for x in lengths]), range(n))
        return _reduce(g, n-1)[1]

    lengths = range(1, m + 1)
    # Filter whole assignments by the 4-point table before full elimination.
    tetrahedra = {}
    for face in product(lengths, repeat=6):
        pos, neg, _ = inertia(4, face)
        if neg == 0:
            tetrahedra[face] = pos == 3
    edges = list(combinations(range(5), 2))
    masks = [[edges.index(e) for e in combinations(face, 2)]
             for face in combinations(range(5), 4)]
    local = strict = failures = strict_failures = 0
    for bars in product(lengths, repeat=10):
        regular = True
        for mask in masks:
            face = tuple(bars[i] for i in mask)
            if face not in tetrahedra:
                break
            regular &= tetrahedra[face]
        else:
            local += 1
            strict += regular
            if inertia(5, bars)[1]:
                failures += 1
                strict_failures += regular
    return [m**10, local, strict, failures, strict_failures]
