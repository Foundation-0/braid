"""Exact regressions and whole-record mutations for both verification paths."""

import ast
import hashlib
import subprocess
import sys
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from certify import encode, make, verify
from geometry import geometry_claims, completions
from hodge import Complex, closure, dot, incidence_duality, minimum_cycle, shear_nullity


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def topology(facets, colors, chains=None):
    faces = closure(facets)
    return encode("H" if chains is None else "L",
                  [len(colors), len(faces), *faces, *colors, *(chains or ())])


def join(a, b, c):
    return [a*a] + [c*c]*6 + [b*b]*3


def from_gram(g):
    diag = [row[i] for i, row in enumerate(g)]
    return diag + [diag[i] + diag[j] - 2*g[i][j] for i, j in combinations(range(len(g)), 2)]


def apices(b, heights, signs, base_sign=1):
    """Diagonal base and unit-magnitude signed off-diagonals for the residual."""
    g = [[0]*(b+2) for _ in range(b+2)]
    for i, value in enumerate([base_sign] + [1]*(b-2) + list(heights)):
        g[i][i] = value
    for (i, j), s in zip(combinations(range(b-1, b+2), 2), signs):
        g[i][j] = g[j][i] = s
    return [b, *from_gram(g)]


TRIANGLE = [3, 5, 6]
COLORS = [0, 1, 2]
LOCK = [Q(i, 5) for i in (2, -2, 2, -4, -2, -1, 2, 4, -1)]
STRICT = join(4, 4, 3)
COUPLED = join(6, 8, 5)
NULL_BASE = [0, 1, 1, 1, 1, -1, -1, 2, 2]
NO_COMPLETION = [0, 0, 1, 1, 0, -1, 1, 1, -1]


def cases():
    yield "isolates", topology([1, 2, 4], COLORS)
    yield "path", topology([3, 6], COLORS)
    yield "two_paths", topology([3, 6, 24, 48], COLORS*2)
    yield "triangle", topology(TRIANGLE, COLORS)
    yield "lock", topology(TRIANGLE, COLORS, LOCK)
    yield "stall", topology(TRIANGLE, COLORS, [2,-2,2, -1,1,-1, -1,1,-1])
    yield "unclosed", topology(TRIANGLE, COLORS, LOCK[:-1] + [Q(1,5)])
    yield "weak", topology(TRIANGLE, COLORS, [0]*9)
    yield "mixed", topology(TRIANGLE, COLORS, [1, 0, 0, -1, 2, 0, 0, -2, 0])
    yield "filled", topology([7], COLORS, LOCK)
    yield "partial", topology([7, 9, 12], [0, 0, 1, 2])
    yield "disk", topology([7, 13], [0, 0, 1, 2])
    yield "square", topology([3, 6, 12, 9], [0, 1, 2, 0])
    yield "odd_and_edge", topology([*TRIANGLE, 24, 32], COLORS+[0, 1, 2])
    yield "ties", topology([*TRIANGLE, 24, 40, 48], COLORS*2)
    yield "longer", topology([*TRIANGLE, 12, 24, 17], COLORS+[1, 2])
    yield "shell", topology([7, 11, 13, 14], [0, 1, 2, 0])
    yield "solid", topology([15], [0, 1, 2, 0])
    yield "simplex", topology([63], COLORS*2)
    yield "dense", topology([e for e in range(64) if e.bit_count() == 2], COLORS*2)
    for diameter in range(1, 5):
        yield f"diameter{diameter}", encode("D", [diameter])
    yield "strict", encode("G", STRICT)
    yield "joint", encode("G", COUPLED)
    yield "repaired", encode("G", join(6, 8, 6))
    yield "euclidean", encode("G", [1]*4+[2]*6)
    yield "spacetime", encode("G", [-1, 1, 1, 1, 0, 0, 0, 2, 2, 2])
    yield "two_times", encode("G", [-1, -1, 1, 1, -2, 0, 0, 0, 0, 2])
    yield "null_pivots", encode("G", [0]*4+[-2, 0, 0, 0, 0, -2])
    yield "large", encode("G", [Q(9999, 10000)]*10)
    yield "interval", encode("K", [1]*9+[Q(25, 9)])
    for i, trial in enumerate((-1, 0, 1, Q(8, 3), 3)):
        yield f"trial{i}", encode("K", [1]*9+[trial])
    yield "null", encode("K", NULL_BASE+[-1])
    yield "halfline", encode("K", NULL_BASE+[1])
    yield "impossible", encode("K", NO_COMPLETION+[0])
    yield "null_negative", encode("K", [0, 1, 1, -1, 1, -1, -1, 2, 0, 0])
    yield "timelike_pair", encode("K", [0, 0, -1, -1, 0, -1, -1, -1, -1, -5])
    yield "mixed_normals", encode("K", [1, 1, -1, 1, 2, 0, 2, 0, 2, 0])
    yield "coincident", encode("K", [0]*10)
    yield "time_base", encode("K", [-1, 1, 1, 1, 0, 0, 0, 2, 2, 2])
    yield "zero_height", encode("K", COUPLED)
    yield "closure", encode("A", [2, *COUPLED])
    yield "flat", encode("A", [2, *join(6, 0, 5)])
    yield "zero", encode("A", apices(4, (0, 1, 1), (0, 0, 1)))
    yield "product_only", encode("A", apices(3, (0, 1, 1), (0, 0, 0)))
    yield "time_height", encode("A", apices(4, (-1,)*3, (-1,)*3))
    yield "time_face", encode("A", apices(4, (1,)*3, (1,)*3, -1))
    for b, signs in product(range(2, 5), product((-1, 1), repeat=3)):
        yield f"signs{b}{signs}", encode("A", apices(b, (1,)*3, signs))


def topology_checks():
    for path in sorted(HERE.glob("*.py")):
        tree = ast.parse(path.read_bytes())
        require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), path.name)
    for n in range(2, 7):
        graph = Complex(closure(e for e in range(1 << n) if e.bit_count() == 2))
        signless, rank, gauge, odd = incidence_duality(graph)
        lap = graph.hodge(0).laplacian
        require(rank == n - int(n == 2) and any(odd) == (n > 2), "complete graph rank")
        for i, j in product(range(n), repeat=2):
            require(signless[i][j] == 1 + (n-2)*(i == j), "axial operator")
            require(lap[i][j] + signless[i][j] == 2*(n-1)*(i == j), "duality")
        strain = [1, -1] + [0]*(n-2)
        require([dot(row, strain) for row in signless] == [(n-2)*x for x in strain],
                "tetragonal strain")
    square = Complex(closure([3, 6, 12, 9]))
    signless, _, gauge, odd = incidence_duality(square)
    lap = square.hodge(0).laplacian
    require(not any(odd) and all(signless[i][j] == gauge[i]*gauge[j]*lap[i][j]
                                for i, j in product(range(4), repeat=2)), "switching")
    require(shear_nullity(square) == 1 and shear_nullity(Complex(closure([3, 6]))) == 0
            and shear_nullity(Complex(closure([3, 6, 24, 48]))) == 1, "trace constraint")
    for k in range(1, 5):
        top = (1 << (k + 2)) - 1
        shell = Complex(range(1, top))
        require(shell.hodge(k).betti == 1 and Complex(range(1, top+1)).betti(k) == 0,
                f"boundary of simplex in degree {k}")
    partial = Complex(closure([7, 9, 12])).hodge(1)
    z = minimum_cycle(partial)
    filled = Complex(closure([7, 13])).hodge(1)
    require(z == [1, 2, 1, -3, 3] and dot(z, z) == 24, "five-edge cycle")
    require(dot(z, [dot(r, z) for r in filled.laplacian]) == 64, "fill energy")
    x = [Q(1, 7), 2, 3, -1, 1]
    parts = partial.split(x)
    require([sum(c) for c in zip(*parts)] == x and all(any(v) for v in parts)
            and not any(dot(u, v) for u, v in combinations(parts, 2)), "orthogonal split")


def geometry_checks():
    require(geometry_claims("G", STRICT)[25:] == [16384, 3, 1, 0, 0, 1, 1, 1],
            "strict metric obstruction")
    require(geometry_claims("A", [2, *COUPLED])[3:] ==
            [16, 16, 16, -16, -16, -16, 1, 1, 1, -4096, 4096, 0, 0, 0],
            "negative holonomy")
    for a, b, c in product(range(1, 6), repeat=3):
        result = geometry_claims("G", join(a, b, c))
        t = 3*(4*c*c-a*a) - 4*b*b
        local = 4*c*c >= a*a + b*b and 3*c*c >= b*b
        require(result[25] == -a*a*b**4*t and result[29:] ==
                [t >= 0, t <= 0, local, local and t < 0], "join thresholds")
    for b, signs in product(range(2, 5), product((-1, 1), repeat=3)):
        claims = geometry_claims("A", apices(b, (1,)*3, signs))
        require(claims[-2] == (signs[0]*signs[1]*signs[2] == 1), "sign parity")
    pairs = list(combinations(range(5), 2))
    table = dict(zip(pairs, STRICT))
    for perm in permutations(range(5)):
        bars = [table[tuple(sorted((perm[i], perm[j])))] for i, j in pairs]
        claims = geometry_claims("G", [Q(x, 4) for x in bars])
        require(claims[25:] == [64, 3, 1, 0, 0, 1, 1, 1], "scale and relabelling")
    sets = completions([1]*9)
    for d in (-1, 0, 1, Q(8, 3), Q(25, 9)):
        require(sets.euclidean.contains(d) == (0 <= d <= Q(8, 3)) and
                sets.lorentzian.contains(d) == (d <= 0 or d >= Q(8, 3)), "nine bars")
    null = completions(NULL_BASE)
    require(null.polynomial(-1) == 0 and not null.lorentzian.contains(-1)
            and null.lorentzian.contains(1), "radical coupling")
    require(not completions(NO_COMPLETION).lorentzian.nonempty(), "two hyperbolic planes")


def mutants(records, requests):
    # Change individual mathematical claims, keeping each request byte-identical.
    def claims(name):
        return [Q(x) for x in records[name].decode().split()[len(requests[name].split()):]]

    def forge(name, index, replacement):
        c = claims(name)
        c[index:index+len(replacement)] = replacement
        return requests[name][:-1] + encode("", c)

    for name in ("partial", "lock", "strict", "interval", "closure", "time_height", "diameter3", "diameter4"):
        for i, x in enumerate(claims(name)):
            yield f"{name} field {i}", forge(name, i, [1 - x if x in (0, 1) else -x])

    # These satisfy many of the constraints, including some complete subproofs.
    yield "later minimal line", forge("ties", 14, [0, 0, 0, 1, -1, 1])
    yield "longer harmonic line", forge("longer", 14, [0, 1, 0, 1, -1, 1])
    yield "opposite orientation", forge("triangle", 11, [-1, 1, -1])
    yield "nonprimitive", forge("triangle", 11, [2, -2, 2])
    yield "unbalanced path", forge("path", len(claims("path")) - 1, [1])
    yield "cancelling traces", forge("two_paths", len(claims("two_paths")) - 1, [0])
    yield "hidden cavity", forge("shell", 2, [0])
    yield "ignored interior", forge("solid", 2, [1])
    yield "pure lock required", forge("mixed", len(claims("mixed")) - 1, [1])
    yield "joint alone", forge("stall", len(claims("stall")) - 1, [1])
    yield "nonzero residual", forge("unclosed", len(claims("unclosed")) - 1, [1])
    yield "null radical obstruction", forge("null", 30, [1])
    yield "reversed half-line", forge("null", 45, [-1])
    yield "lost endpoint", forge("null", 46, [-1])
    yield "two null pairs", forge("impossible", 40, [1])
    yield "product needs squares", forge("product_only", 15, [1])
    yield "even cycle frustration", forge("square", 11, [1])
    # Replace two complementary projections by coordinate projections.
    fake_g = [1, 0, 0, 0, 1, 0, 0, 0, 0]
    fake_h = [0, 0, 0, 0, 0, 0, 0, 0, 1]
    yield "wrong subspace", forge("triangle", 14, fake_g + [0]*9 + fake_h)
    huge = 10**35
    yield "checked product overflow", forge("triangle", 14,
                                            [1, huge, 0, huge, 1, 0, 0, 0, 0])
    for name in ("triangle", "partial", "interval", "closure", "lock"):
        raw = records[name]
        yield f"{name} missing tail", raw.rsplit(b" ", 1)[0] + b"\n"
        yield f"{name} surplus", raw[:-1] + b" 0\n"

    tri = records["triangle"]
    for old, new in ((b"1 2 3 4", b"1 2 3 3"), (b"4 5 6", b"4 6 5"),
                     (b"4 5 6", b"4 5 7"), (b"4 5 6", b"4 5 8"),
                     (b"0 1 2", b"0 1 3"), (b"0 1 2", b"0 1 1"),
                     (b"H 3 6", b"H 3 7"), (b"H 3 6", b"H 7 6")):
        yield f"structure {new!r}", tri.replace(old, new, 1)
    yield "missing face count", b"H 3\n"
    yield "null record", b"D 0 0 0 0 0 0\n"
    yield "incomplete lock", requests["lock"].rsplit(b" ", 1)[0] + b"\n"
    yield "singular three-apex base", records["closure"].replace(b"A 2 36 ", b"A 2 0 ", 1)
    for label, tag, data in (
            ("denominator limit", "K", [Q(1, 10001)]*10),
            ("joint denominator", "G", [Q(1, 101), Q(1, 103)]+[1]*8),
            ("scaled grid", "A", [2, Q(36, 7), *COUPLED[1:]]),
            ("numerator limit", "K", [10001]*10)):
        yield label, encode(tag, data + geometry_claims(tag, data))
    yield "false pairing", records["closure"].replace(b"64 64 64", b"64 64 0", 1)
    yield "stale metric", records["strict"].replace(b"G 16", b"G 17", 1)
    for x in (b"00", b"-0", b"+0", b"0/1", b"0/3", b"0/0", b"0.0", b"0\0",
              b"false", b"0\t", b"\xff", b"1"*38):
        yield f"zero spelling {x!r}", tri.replace(b" 0 ", b" "+x+b" ", 1)
    for i, raw in enumerate((b"", b"\n", b"H\n", tri.rstrip(), tri+b"\n", tri+tri,
                             tri[:-1]+b"\r\n", b" "+tri, tri.replace(b" ", b"  ", 1),
                             b"X"+tri[1:], b"1"*65536+b"\n",
                             tri.replace(b"2/3", b"4/6", 1),
                             tri.replace(b"2/3", b"2/-3", 1),
                             tri.replace(b"2/3", b"2/03", 1))):
        yield f"framing {i}", raw


def exercise(binary):
    topology_checks()
    geometry_checks()
    requests = dict(cases())
    records = {name: make(raw) for name, raw in requests.items()}
    require(len(set(records.values())) == len(records), "duplicate positive")
    require(records["lock"].endswith(b" 12/25 21/25 21/25 12/25 0 1\n"), "strict keys")
    for name in ("lock", "strict", "closure", "shell", "interval", "null", "diameter3", "diameter4"):
        require((HERE / "examples" / (name + ".cert")).read_bytes() == records[name], name)
    digest = hashlib.sha256()
    seen = set()

    def check(label, raw, good):
        require(raw not in seen, f"duplicate or unchanged mutant {label}")
        seen.add(raw)
        require(verify(raw) is good, f"Python verdict on {label}")
        result = subprocess.run([binary], input=raw, capture_output=True, timeout=10)
        expected = (0, b"ACCEPT\n", b"") if good else (1, b"REJECT\n", b"")
        require((result.returncode, result.stdout, result.stderr) == expected,
                f"C verdict on {label} ({result.returncode}) {result.stderr!r}")
        digest.update(len(raw).to_bytes(4, "big") + raw + result.stdout)

    for name, raw in records.items():
        check(name, raw, True)
    for label, raw in mutants(records, requests):
        check(label, raw, False)
    count = len(seen) - len(records)
    require(count >= 80, "insufficient negative controls")
    print("Harmonic lock 12/25 -> 21/25, 21/25 -> 0 | pair Betti 0 0 0 | triple Betti 1")
    print("Strict tetrahedral faces | CM 16384 | inertia (3,1,0) | apex products -4096 vs 4096")
    for m in (3, 4):
        total, local, _, bad, strict = records[f"diameter{m}"].decode().split()[2:]
        print(f"Integer lengths 1..{m} | {total} assignments | {local} locally Euclidean"
              f" | {bad} obstructions | {strict} strict")
    print(f"Python and C each accepted {len(records)} valid and rejected {count}/{count} mutants")
    print("Record and verdict SHA256", digest.hexdigest())


if __name__ == "__main__":
    exercise(sys.argv[1])
