# Exact certificates for harmonic cycles and distance completion

An unfilled triangle and a filled triangle agree on all two-colour restrictions.
Only the first carries a harmonic circulation. A related failure occurs for five
points split into groups of two and three. Give each within-group edge length 4
and each cross edge length 3. Every four-point face is a strict Euclidean
tetrahedron, yet the five-point Gram matrix has one negative direction.

[Proofs and scope](THEOREMS.md) derive both tests, the incidence switching
criterion, the shear transfer and the precise three-apex sign obstruction.
[Controls](controls.md) lists the initial predictions. These are finite exact
checks and mathematical arguments. No priority or formal kernel claim is made.

## Run

Use Python 3.10 or newer with its standard library and a C11 compiler supporting
signed 128-bit integers and checked arithmetic builtins. From this directory run

```sh
sha256sum -c SHA256SUMS
./check.sh
```

The script builds in a temporary directory, checks every valid record and every
mutant in both languages, compares stdout across isolated interpreter modes
and repeats the suite under address and undefined-behaviour sanitizers.
A crash, diagnostic, timeout or unexpected exit code fails the run.
The C checker is a single translation unit with three local includes and no
Python dependency. To check a stored certificate or create one from scratch use

```sh
gcc -std=c11 -O3 -Wall -Wextra -Werror verify.c -o /tmp/verify-complex
/tmp/verify-complex < examples/lock.cert
python3 -I -B certify.py < examples/strict.cert
printf '%s\n' 'H 3 6 1 2 3 4 5 6 0 1 2' | python3 -I -B certify.py --make | /tmp/verify-complex
printf '%s\n' 'K 1 1 1 1 1 1 1 1 1 25/9' | python3 -I -B certify.py --make
```

`ACCEPT` (exit 0) means the mathematical claims match the enclosed instance.
A correctly certified obstruction is a valid record. `REJECT` (exit 1) covers
malformed input and false claims. The verifier does not authenticate the origin
of an instance. Compare the request prefix with the intended input.

For direct computation from the repository root use

```python
from fractions import Fraction
from exact_complexes.hodge import Complex, closure, minimum_cycle
from exact_complexes.geometry import completions

x = Complex(closure([7, 9, 12]))
space = x.hodge(1)
print(space.betti, minimum_cycle(space))        # 1 [1, 2, 1, -3, 3]
print(space.split([Fraction(1, 7), 2, 3, -1, 1]))
print(completions([1]*9).euclidean.contains(Fraction(8, 3)))  # True
```

## Record format

One uppercase tag, one ASCII space between fields and exactly one final LF.
Use reduced integers or fractions with positive denominator greater than one,
no leading zeros, plus signs or negative zero. Each numerator magnitude and
denominator has at most 37 digits. The whole record is at most 65536 bytes.
Append the listed claims to the request in order. Booleans use 0 and 1.

### Chains

* **H** takes vertex count n (1 through 6), face count f, all f nonempty simplex
  masks in strictly increasing order and n colours in {0,1,2}. Bit i denotes
  vertex i. Include every singleton and every nonempty subface. At each degree
  use mask order and orient each simplex by increasing vertex index.
* **L** uses the H request followed by three m-vectors in the oriented edge basis
  (m edges), the lock w and two keys a and b.
* Both return Betti numbers in degrees 0, 1, 2, unsigned incidence rank, three
  degree-one Betti numbers upon deleting colours 0, 1, 2 respectively, and the
  triple flag. Next come m parity bits, m primitive minimum-cycle entries
  (all zero for a trivial kernel), and three row-major m by m projectors onto
  gradients, boundaries and harmonics. The final H field is trace-free shear nullity.
* L appends the three harmonic projections, then the squared norms of
  w, w+a, w+b, a+b, w+a+b and the strict cancellation flag.

### Distances

**G**, **K** and **A** take signed **squared** distances in lexicographic
order of pairs i < j starting at zero. Coincidences are allowed. Embeddability
means real coordinates in the stated signature, decided with rational arithmetic.

* **G** takes ten entries for five points. Claims are the 26 bordered
  Cayley–Menger determinants in increasing vertex mask order (at least two bits),
  then the anchored Gram inertia (positive, negative, zero) and four flags for
  Euclidean four-space, signature (−+++), all tetrahedra Euclidean, and all
  tetrahedra Euclidean with a global Euclidean obstruction.
* **K** takes the nine known entries of the complete graph minus edge 34, then
  a trial squared separation D for 34. After the G claims come d, Hᵤ, Hᵥ, M, F,
  the flag F = 0, two existence flags for some real D, and two coefficient
  triples (a,b,c), Euclidean first. Each region is aD²+bD+c ≥ 0. Divide by
  the magnitude of the first nonzero coefficient, encoding constant truth
  by (0,0,0) and constant falsehood by (0,0,−1). Retain the determinant
  quadratic when the relevant inequality happens to hold everywhere.
* **A** starts with b in {2,3,4}, then all bars on b+3 vertices. The first b
  form a nonsingular base. Claims are its Gram determinant and positive and
  negative indices, three normal squares, three mixed products in apex order
  12, 13, 23, three pair equality flags, the mixed and diagonal triple products,
  their equality flag, and feasibility in b dimensions with zero or one negative
  direction respectively.
* **D** takes a cap m in {1,2,3,4} on positive integer **lengths**. Return the
  counts of labelled assignments, those with all tetrahedra Euclidean, those
  with all tetrahedra strict Euclidean, then the obstructed subsets of the latter
  two counts in that order.

The common denominator of a request's rational data and the absolute numerators
after lifting to it must each be at most 100 for A and 10000 for G, K and L.
These bounds apply to the portable certificates. The Python chain and geometry
APIs also accept larger exact inputs. Dense matrices and the exponential minimum
support search target small complexes.
