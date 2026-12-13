# From local tests to global obstructions

All chain groups have their oriented simplex bases orthonormal. All record
computations are over the rationals. Real coordinates, where needed in the
proofs, may involve square roots. “Borromean” here specifies a vanishing test
on proper restrictions plus a nonvanishing test on the whole object. It makes
no claim about link isotopy or Massey products.

## 1. Which information disappears on restriction?

**Layer 1.** On vertices of three different colours, take the three edges
01, 02, 12 with no face. Adding the face 012 leaves the entire induced complex
on every colour pair unchanged. Thus even a function of all three labelled
two-colour complexes must give the same answer on these two inputs.

**Layer 2.** Every pair is a tree. On the boundary the edge column
$h=(1,-1,1)^T$ has zero divergence. A potential around a closed circuit
telescopes to zero, whereas $h$ has period $h^Th=3$ around that circuit.
On each tree any edge values integrate to a potential. The local potentials
cannot agree globally. Filling 012 imposes precisely the missing zero-period
equation $h^Tx=0$. The harmonic projector changes from $hh^T/3$ to zero.

**Bedrock.** For any complex let $B_k$ delete the $i$-th vertex with sign
$(-1)^i$, counting from zero, and put $B_0=0$. Deleting two vertices in
opposite orders cancels, so $B_k B_{k+1}=0$. Hence

$$
x^TL_kx=\|B_kx\|^2+\|B_{k+1}^Tx\|^2,\qquad
L_k=B_k^TB_k+B_{k+1}B_{k+1}^T .
$$

The two images below are perpendicular. Their common orthogonal complement
is the zero-energy space, giving the rational orthogonal decomposition

$$
C_k=\operatorname{im}B_k^T\oplus\operatorname{im}B_{k+1}\oplus\ker L_k,
\qquad
\beta_k=\dim C_k-\operatorname{rank}B_k-\operatorname{rank}B_{k+1}.
$$

Removing the boundary part of a cycle gives its unique harmonic representative.
Dually, removing the gradient part of a cocycle identifies $H^k$ with the same
kernel. The triple flag asks for three nonempty colours, all two-colour
$\beta_1=0$, and global $\beta_1>0$. Then the whole nonzero $H^1$ maps to
zero on restriction. Every nonzero harmonic vector uses all three colours,
since a vector supported on a pair would also be harmonic on that pair.
The restriction of a cochain itself may be nonzero.

For a rational orthogonal basis $u_i$ the image projector is
$\sum_i u_i u_i^T/(u_i^T u_i)$. Subtract both image projectors from the
identity to obtain the harmonic one. The C checker instead verifies symmetry,
idempotence, fixed generators and trace equal to independently computed rank.
These four conditions force the image and hence the entire projection.
The tetrahedral shell has $(\beta_0,\beta_1,\beta_2)=(1,0,1)$.
Adding its 3-simplex raises the rank of $B_3$ by one and kills the two-class.

**Minimum means fewest nonzero edges.** Break ties by the lexicographically
first increasing list of edge indices. On a minimal support the harmonic space
is a line, since two independent vectors could cancel a coordinate. A line in
a kernel of dimension $r$ cut out by coordinate zeros is obtained by imposing
$r-1$ independent such equations. Python tries these intersections, clears
denominators, divides by the gcd and makes the first nonzero entry positive.
C independently checks the stacked equations and proves column independence
on every smaller or earlier support of the vertical stack of $B_1$ and $B_2^T$.
The method also handles cycles that require unequal edge coefficients.

For example, on edges 01, 02, 12, 03, 23 with 012 filled, the minimum is
$(1,2,1,-3,3)$ of norm squared 24. Filling 023 raises its energy from 0 to
64. This recovers the [five-edge example](https://github.com/Foundation-0/braid/blob/e9faace9ee3df0d044178f8d14d22449331598f7/lean/BraidCore/HodgeSimplicial.lean)
in mask order. Here the additional data are the three exact projectors, the
support proof, the colour restrictions and the higher-degree boundaries.

### A lock with two individually adverse keys

On the unfilled triangle set $t=(-1,-1,0)^T=B_1^Te_0$ and take
$w=2h/5$, $a=(-h+3t)/5$, $b=(-h-3t)/5$. Orthogonality and
$\|t\|^2=2$ give

$$
\|w\|^2=12/25,\quad
\|w+a\|^2=\|w+b\|^2=21/25,\quad
\|a+b\|^2=12/25,\quad w+a+b=0 .
$$

These are full edge energies. Projecting first would discard the adverse
transverse components. The strict flag requires the triple flag, a nonzero
purely harmonic lock, both individual energies strictly worse and exact joint
annihilation. Python uses $2w^Tg+\|g\|^2$ for each energy change. C sums
the squared residuals directly. The [lock certificate](examples/lock.cert)
also fixes all three harmonic projections.

## 2. When does the signless energy have a zero mode?

**Layer 1.** Write $M=|B_1|$ entrywise, $A$ for adjacency and $D_g$ for
degree. Multiplying the two incidence matrices by their respective transposes
gives $L_0=D_g-A$ and $Q_0=D_g+A$. On each edge $uv$ their energies
are $(x_u-x_v)^2$ and $(x_u+x_v)^2$.

**Layer 2.** Propagate vertex signs $s_v=-s_u$ along a spanning forest built
greedily in edge order. A remaining edge joining equal signs closes an odd
cycle. The certificate gives this bit for every edge, zero on the forest.
If every bit vanishes, set $S=\operatorname{diag}(s_v)$ and on each oriented
edge $u\to v$ set $T_{ee}=s_v$. Then $M=SB_1T$ and $Q_0=SL_0S$.
Conversely any such diagonal sign switch forces opposite signs on each edge.

**Bedrock.** The product of transports around a cycle of length $\ell$ is
$(-1)^\ell$, unchanged by switching. Negative holonomy forces $x=-x$ and
thus $x=0$ on that component over the rationals. Each bipartite component
contributes exactly one alternating kernel vector, including singleton
components. If there are $b$ such components with part-size differences
$\delta_i$, then

$$
\dim\ker Q_0=b,\qquad
\dim(\ker Q_0\cap\mathbf 1^\perp)=b-\mathbf 1_{\exists i:\delta_i\ne0}.
$$

Indeed the trace constraint is the single equation $\sum_i\delta_i c_i=0$
on their amplitudes. A three-vertex path has a flex but no trace-free flex.
Two disjoint such paths have one trace-free flex. On a positive-degree regular
bipartite component both parts must have equal size by counting edges.

The parity character acts on integral graph cycles reduced modulo two.
It counts the signed edge multiplicities modulo two and has no nonzero
additive extension to rational chains. It descends through simplicial
boundaries exactly when every attached boundary has even parity.
A filled triangle still frustrates sign switching while its harmonic class
vanishes. A square has a harmonic circulation and permits switching.
Thus neither obstruction implies the other.

### Transfer to axial shear

For the relaxed axial block in the [bridged cross-polytope contact study](https://github.com/Foundation-0/incentre-lattices/tree/edf5e77e95e4bbe9806fa50650a70da0257edf2f/studies/all-n-elastic-invariants),
the incidence convention there is transposed. Up to the cell normalization,
the energy in breathing variables $y$ and axial strain $e$ is
$k_1 y^T Q_0 y+2k_2\|y-e\|^2$ for positive stiffnesses. Minimizing has zero
cost exactly when $y=e\in\ker Q_0$. On $K_n$, counting shared endpoints gives
$Q_0=(n-2)I+\mathbf1\mathbf1^T$. For trace-free $e$ the minimizer is
$2k_2 e/((n-2)k_1+2k_2)$. Substitution gives the study's tetragonal modulus

$$
C'=2^{1-n}\frac{(n-2)k_1 k_2}{(n-2)k_1+2k_2}.
$$

This vanishes at two axes and is positive from three axes on. The conclusion
concerns the specified harmonic axial block. Coordinate-plane shear $C_{44}$
has a separate rotation mechanism.

## 3. How can five points fail after every local test succeeds?

**Layer 1.** Take a pair at distance $a>0$ and an equilateral triple of side
$b>0$. Give all six cross edges length $c>0$. A tetrahedron containing both
members of the pair exists exactly when $c^2\ge(a^2+b^2)/4$, by resolving
the two apex vectors perpendicular to the pair. One containing the equilateral
triple exists exactly when $c^2\ge b^2/3$, by its circumradius.

**Layer 2.** About the midpoint of the pair, the three normal vectors must
have Gram diagonal $q=c^2-a^2/4$ and off-diagonal $r=q-b^2/2$. On the
sum-zero plane the eigenvalue is $b^2/2$. On the all-ones line it is
$3q-b^2$. Consequently the exact local and global thresholds are

$$
c^2_{\rm local}=\max((a^2+b^2)/4,b^2/3),\qquad
c^2_{\rm global}=a^2/4+b^2/3.
$$

Between the thresholds, including the lower but excluding the upper, the
five-point inertia is $(3,1,0)$ and the full bordered determinant equals
$-4a^2b^4(3q-b^2)>0$. At equality with the upper threshold the rank drops
to three. A routine that receives all labelled pair distances can compute
this global test. The impossibility concerns inference from the conjunction
of local feasibility verdicts alone.

* **Strict integer witness.** At $(a,b,c)=(4,4,3)$ every tetrahedron is
  positive definite. The two tetrahedral determinant values are 2048 and 5632.
  The [full determinant](examples/strict.cert) is 16384. All proper nonempty
  subsets embed in three-space. Removing any one distance also permits
  Euclidean completion in four-space, by aligning the two remaining
  tetrahedra along their congruent common triangular face.
* **Sharp diameter.** With positive integer lengths through 3, exactly
  [1675 of 59049](examples/diameter3.cert) labelled assignments have all
  tetrahedra Euclidean. All embed globally. Through 4 the [corresponding
  counts](examples/diameter4.cert) are 22953 of 1048576, with 2020 failures,
  including 760 with every tetrahedron strict. This proves the minimum
  integer diameter is 4. Python exhausts the tenfold Cartesian product using
  a four-point inertia table. C enumerates base-m digits and tests triangle
  inequalities and doubled Gram determinants, allowing equality. Once all
  proper minors are nonnegative, the full determinant decides positivity
  in the semidefinite sense. There is no scale-independent lower length bound
  for arbitrary rational distances.

**Bedrock.** For any signed squared bars $D_{ij}$, place vertex 0 at the
origin. Polarization forces $G_{ij}=(D_{0i}+D_{0j}-D_{ij})/2$. If its
positive and negative indices are $p,n$, a real realization in a host with
$P$ positive and $N$ negative directions exists iff $p\le P$ and $n\le N$.
Necessity follows by pulling back the host form to either definite subspace.
For sufficiency diagonalize by congruence, place each nonzero diagonal entry
on its own axis of matching sign and map the radical to zero. This is the
signature obstruction in Sylvester's law of inertia, including degenerate
data. Nonzero null displacements are allowed but never required by a zero
Gram row.

For each subset of $k+1$ vertices, adjoin a border of ones and zero corner
to its squared distance matrix. Subtracting the anchor row and column
from the other point rows and columns and expanding along the border gives

$$
\mathrm{CM}_{k+1}=-(-2)^k\det G.
$$

Python eliminates by symmetric congruence, replacing a basis vector by the
sum of two if only an off-diagonal pivot is available. C expands bordered
minors directly. It gets inertia from the elementary symmetric coefficients
of the Gram characteristic polynomial by summing principal minors. Sign
variations for $\det(tI-G)$ and $\det(tI+G)$ bound the two counts above.
After dropping zero roots, their sum cannot exceed the degree, since a gap
of length $j$ contributes at most $j$ across the two variation counts.
All roots are real, so both bounds are exact. A full determinant sign by
itself could miss two negative eigenvalues.

### A missing edge and its entire completion set

Use base 012 with anchored two-vector Gram $B$, apices $U,V=3,4$ and
pairings $p_i$ against the base. Write $s_i=D_{0i}$, $d=\det B$ and
$J=\operatorname{adj} B$. In the notation of SimplexCompletion define

$$
H_i=ds_i-p_i^TJp_i,\qquad M=d(s_U+s_V)-2p_U^TJp_V.
$$

With unknown $D=D_{34}$ the complementary two-vector Gram, when $d\ne0$, is

$$
R=\frac1d\begin{pmatrix}H_U&(M-dD)/2\\(M-dD)/2&H_V\end{pmatrix},
\qquad
F=(dD-M)^2-4H_UH_V=-4d\det G=\frac d4\mathrm{CM}_5.
$$

The determinant identity extends to singular bases by polynomial identity.
With one normal direction the completion equation is $F=0$ together with
the required sign of the form. With **two** positive normal directions
both diagonal entries must be nonnegative and $F\le0$. With a split normal
plane $F\ge0$ suffices. A base exceeding the host signature precludes any
completion. Nine unit lengths give $d=3/4$, $H_U=H_V=1/2$, $M=1$.
The Euclidean interval is $[0,8/3]$ and the Lorentzian regions are the two
closed outside rays. The [trial $D=25/9$](examples/interval.cert) gives
$F=25/144$ and $\mathrm{CM}_5=25/27$.

**Singular bases.** Here $F$ vanishes identically. Eliminate a maximal
nonsingular base block first. The remainder has block form

$$
\begin{pmatrix}0&T\\T^T&R(D)\end{pmatrix}
$$

where only the apex off-diagonal depends on $D$, with slope $-1/2$.
Let $t=\operatorname{rank}T$. Use row and column bases to make its
nonzero block $I_t$. The paired directions split off $t$ hyperbolic
planes by adding multiples of the radical basis to the apex vectors,
leaving $R(D)$ restricted to $\ker T$ and unused zero rows.

* For $t=2$ neither host has enough negative directions.
* For $t=1$ only a base with no negative index can fit the Lorentzian host.
  The remaining scalar on $(y,-x)$ for any nonzero coupling row $(x,y)$ must
  be nonnegative, a linear or constant test. The [null example](examples/null.cert)
  accepts exactly $D\ge0$ in this signature, even though $F(-1)=0$.
* For $t=0$ use the remaining signature directly. If at least two positive
  directions and one negative remain, exclude only a negative definite
  residual. With no negative directions left require a positive semidefinite
  residual. This includes the case of an indefinite base.

### Three apices and the same parity test

Take a nonsingular base on $b$ vertices in dimension $b$. Its orthogonal
complement is a line. Let the residual Gram have diagonal $q_i$ and mixed
entries $r_{ij}$. Besides the signature test the exact rank-at-most-one
criterion is

$$
r_{ij}^2=q_iq_j\quad(i<j),\qquad
r_{12}r_{13}r_{23}=q_1q_2q_3.
$$

Necessity follows from scalar coordinates on the line. For sufficiency,
a zero diagonal forces its entire row to vanish. Otherwise use row 1 as
pivot. The product equality and the two squares imply
$r_{23}=r_{12}r_{13}/q_1$, so the remaining Schur block vanishes.
For nonzero heights let $\epsilon$ be their common sign. The three edge
transports $\operatorname{sgn}(\epsilon r_{ij})$ multiply to $+1$ exactly
when the vertex signs can be chosen. If the product is negative they switch
to three minus signs. The residual determinant is then $-4q_1q_2q_3$.
This is precisely the frustrated triangle of section 2.

At $(a,b,c)=(6,8,5)$ in the pair-plus-triple family, take the pair as base.
All three pair equations hold with $q_i=16$ and $r_{ij}=-16$. The
[products](examples/closure.cert) are $-4096$ and $4096$. The three
two-colour graphs have no harmonic class, the triangle boundary has one,
the sign transport frustrates switching, and the five-point bordered
determinant is 9437184. The failed gluing of the three scalar normals is
visible even in the four-dimensional test because their forced Gram has
a negative direction. These are distinct conclusions on one common input.

## Verification bounds

The C verifier uses signed 128-bit checked sums and products, gcd cancellation
and a common denominator for additions. It rejects out-of-range arithmetic.
For grid limit $L$ a polarized Gram has integral numerators bounded by $3L$
on twice the grid. Minors of order $j$ have numerator bound $j!(3L)^j$.
For three apices the common residual denominator divides twice the grid
times the absolute scaled base determinant, and the largest determinant sum
is bounded by $6(24\cdot300^4)^3<5\cdot10^{34}$. For five vertices, products
in the pinned identity are below $3\cdot10^{29}$. The interval discriminant
uses at most the square of a mixed border over the squared pivot denominator.
The linear case divides a scaled determinant by two mixed minors. All are
within the 37-digit field limit.

Incidence ranks use fraction-free elimination. Column norms in the stacked
constraints are at most $\sqrt6$ and nonzero minors have order at most 15,
so their absolute values are below 700000. The primitive cycle uses minors
of order at most 14. For either image projector choose independent generator
columns. Its denominator divides their Gram determinant, bounded by $5^5$
for gradients and $3^{10}$ for boundaries by Hadamard. Projection entries
have magnitude at most one. These bounds cover the smaller fixed-width
loops, the rational projector identities and the lock projections. The integer
diameter search uses entries of magnitude at most 32 in a doubled Gram and
absolute determinant sums at most $24\cdot32^4$.
