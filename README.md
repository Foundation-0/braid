# Braid

Flat DAGs and pairwise retrieval systems are built to index what already cites what, which means they systematically miss the two structures where real cross-domain discoveries actually happen: cyclic retrodictive loops and multi-way convergences where no single pair looks promising on its own. Braid formalises why those blind spots are structural, then replaces flat citation graphs with a cyclic $k$-ary hypergraph, an exact-$\mathbb{Q}$ 1-key and 2-key Borromean Lock$\times$Key obstruction solver, a simplicial Hodge 1-Laplacian harmonic hole detector, and a Cayley–Menger 3-body spherical resonance operator.

```mermaid
flowchart LR
    C["Typed OperatorCards (Public Portfolio)"] --> HG["Cyclic k-ary Hypergraph"]
    HG --> LK["Exact-Q Lock x Key & Borromean 2-Key Solver"]
    HG --> H["Hodge 1-Laplacian (L1 = B1^T B1 + B2 B2^T)"]
    HG --> CM["Cayley-Menger 3-Body Gram Lift (S^{d-1})"]
    LK -->|"0-smuggling carrier & status firewall"| R["Ranked Cross-Org Convergences"]
    H -->|"ker(L1): unfilled loops (Betti_1 > 0)"| R
    CM -->|"det G3 > 0 synergy vs lexical echo"| R
    R --> O["Bare-Form Exact-Q Verification Oracles"]
    O -->|"VERIFIED / PARTIAL / FALSIFIED"| C
```

## Formal Core (`lean/BraidCore/`, Pure-`Init` Lean `4.36.0`)

Every structural claim behind the engine is proved constructively in Pure-`Init` Lean `4.36.0` with zero Mathlib dependencies, `-DwarningAsError=true`, **`75/75`** public theorems verified to depend on literally **`[]`** axioms (`PrintAxioms.lean`), and independent kernel validation via `leanchecker --fresh BraidCore` (`exit 0`):

| Module | Key Proved Theorems | Exact Mathematical Statement |
| :--- | :--- | :--- |
| **`BraidCore.DagBlindness`** | `dag_no_nontrivial_cycle`, `dag_no_mutual_duality`, `cyclic_retrodiction_not_dag` | Any relation admitting a strict topological ranking $\tau: V \to \mathbb{N}$ ($\forall u\,v,\ R(u,v) \to \tau(u) < \tau(v)$) admits zero directed cycles of length $k \ge 1$; an explicit 3-stage retrodictive loop admits no strict ranking. |
| **`BraidCore.BorromeanHypergraph`** | `borromean_three_way_cancellation`, `borromean_strict_pairwise_stall`, `borromean_three_way_cancellation_q` | Concrete exact-$\mathbb{Z}^3$ and exact-$\mathbb{Q}^3$ triples ($\omega = (2,0,0), \gamma_1 = (-1,2,0), \gamma_2 = (-1,-2,0)$) where every pairwise residual is non-zero and **both** single keys strictly worsen squared norm (`4 -> 5`), defeating greedy pairwise search, yet the 3-way hyperedge coboundary vanishes identically (`4 -> 0`). |
| **`BraidCore.LockKeyExact`** | `lock_key_strict_reduction`, `lock_key_exact_annihilation`, `lock_key_strict_reduction_q`, `anti_smuggling_carrier_guard` | Exact $\mathbb{Z}^3$ and $\mathbb{Q}^3$ squared-norm reduction certificate $\|\omega + \gamma\|^2 < \|\omega\|^2 \iff 2\langle\omega, \gamma\rangle + \|\gamma\|^2 < 0$, multi-key annihilation, and carrier-space mismatch rejection. |
| **`BraidCore.HodgeSimplicial`** | `boundary_squared_zero`, `hodge_laplacian_quadform_eq`, `hodge_laplacian_psd_quadform`, `harmonic_cycle_iff`, `hodge_hole_witness_and_fill`, `hodge_filled_kernel_trivial` | Proves $\partial_1 \circ \partial_2 = 0$, $z^\top L_1 z = \|B_1 z\|^2 + \|B_2^\top z\|^2 \ge 0$, harmonic cycle equivalence $z \in \ker L_1 \iff B_1 z = 0 \land B_2^\top z = 0$, non-zero unfilled hole witness $z_{\mathrm{hole}} = (1, 1, 2, 3, -3)$ ($\|z\|^2 = 24 > 0$, energy `0`), and Betti-number drop $\beta_1: 1 \to 0$ once the missing 2-simplex is filled (`energy -> 64`, $\ker L_1^{\mathrm{filled}} = \{0\}$). |
| **`BraidCore.CayleyMenger`** | `gram3_collinear_zero`, `gram3_orthogonal_eq_cube`, `gram3_synergistic_witness`, `gram3_det_sq_nonneg` | Exact 3-body spherical Gram determinant vanishes identically on pairwise-redundant collinear triples and strictly separates balanced synergistic triangles (`det = 1/2 > 0`). |

## Curated-Fixture Replay Benchmark (`v0.1 -> v0.2`)

To test the exact-$\mathbb{Q}$ solver and inspect ranking failure modes without external workspace dependencies, `braid/ingestor.py` defines a **hand-authored curated fixture corpus** of `42` `OperatorCard`s and `12` convergence fixtures (`7` single-partner cases: `GT-05`, `GT-07..GT-12`; `5` multi-partner cases: `GT-01..GT-04` Borromean 3-way and `GT-06` 3-node cyclic retrodictive; plus documented `FALSIFIED` dead-end and vocabulary-smuggling controls). Every fixture card sets `provenance_kind="curated_fixture"`, `provenance_sha=""`, and a synthetic `fixture_tag="fixture:..."`. Because obstruction weights, cancellation weights, and complementary `aux:` channels are encoded manually rather than extracted from timestamped historical commits at each cutoff, numeric `timestamp_order` cutoffs perform controlled replay filtering over the fixture pool and **do not establish pre-cutoff historical availability**.

Because `5` of the `12` fixtures require two partners while `DAG-Citation` and `Pairwise-Lexical-RAG` emit singletons only, single-partner (`7` cases) and multi-partner (`5` cases) retrieval are reported separately below. For multi-partner recall under the exact same `top_k = 10` proposal budget, `DAG-Citation-Pair` and `Pairwise-Lexical-RAG-Pair` generate unordered pairs from their ranked singletons via exact rational mean scores `(s_i + s_j) / 2` alongside singletons (`B = 200` Maslov–Sneppen **Degree-Preserving Rewired Null** replicates, `seed = 20261211`, exact rational **Holm–Bonferroni** p-values).

### Single-Partner Fixtures (`7` Cases: `GT-05`, `GT-07..GT-12`)

| Arm | Output Arity (`top_k=10`) | `Recall@5` | `Recall@10` | `MRR` |
| :--- | :--- | :---: | :---: | :---: |
| **`DAG-Citation`** | Singleton only | `0.2857` (`2/7`) | `0.2857` (`2/7`) | `0.1190` (`5/42`) |
| **`DAG-Citation-Pair`** | Singletons + pairs | `0.1429` (`1/7`) | `0.2857` (`2/7`) | `0.0524` (`11/210`) |
| **`Pairwise-Lexical-RAG`** | Singleton only | `0.4286` (`3/7`) | `0.4286` (`3/7`) | `0.1714` (`6/35`) |
| **`Pairwise-Lexical-RAG-Pair`** | Singletons + pairs | `0.1429` (`1/7`) | `0.2857` (`2/7`) | `0.0490` (`12/245`) |
| **`Rewired Null` (`B=200`, `v0.2` ref)** | Singletons + pairs | `0.1643` | `0.2093` | `0.0932` |
| **`Braid-v0.1`** | Singletons + pairs | `1.0000` (`7/7`) | `1.0000` (`7/7`) | `0.9286` (`13/14`) |
| **`Braid-v0.2`** | Singletons + pairs | **`1.0000`** (`7/7`) | **`1.0000`** (`7/7`) | **`1.0000`** (`1/1`) |

### Multi-Partner Fixtures (`5` Cases: `GT-01..GT-04` Borromean + `GT-06` 3-Cycle)

| Arm | Output Arity (`top_k=10`) | `Recall@5` | `Recall@10` | `MRR` | `Borromean-3Way-Recall@10` (`4` cases) |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **`DAG-Citation`** | Singleton only | *N/A (singleton-only)* | *N/A (singleton-only)* | *N/A (singleton-only)* | *N/A (singleton-only)* |
| **`Pairwise-Lexical-RAG`** | Singleton only | *N/A (singleton-only)* | *N/A (singleton-only)* | *N/A (singleton-only)* | *N/A (singleton-only)* |
| **`DAG-Citation-Pair`** | Singletons + pairs | `0.0000` (`0/5`) | `0.0000` (`0/5`) | `0.0000` (`0/1`) | `0.0000` (`0/4`) |
| **`Pairwise-Lexical-RAG-Pair`** | Singletons + pairs | `0.0000` (`0/5`) | `0.0000` (`0/5`) | `0.0000` (`0/1`) | `0.0000` (`0/4`) |
| **`Rewired Null` (`B=200`, `v0.2` ref)** | Singletons + pairs | `0.0130` | `0.0150` | `0.0091` | `0.0150` (`3/200`) |
| **`Braid-v0.1`** | Singletons + pairs | `1.0000` (`5/5`) | `1.0000` (`5/5`) | `0.8000` (`4/5`) | `1.0000` (`4/4`) |
| **`Braid-v0.2`** | Singletons + pairs | **`1.0000`** (`5/5`) | **`1.0000`** (`5/5`) | **`1.0000`** (`1/1`) | **`1.0000`** (`4/4`) |

On the `5` multi-partner fixtures, neither citation paths nor surface lexical TF-IDF ranks both target partners anywhere in its unbounded singleton ranking (`0/5` cases for both; lexical TF-IDF retrieves one of two partners on `GT-06` only), so no pair-generation rule built solely from those singleton rankings recovers those fixtures. Combined across all `12` fixtures (pair-capable arms only), `Braid-v0.2` reaches `Recall@5 = 1/1`, `Recall@10 = 1/1`, `MRR = 1/1`, `Borromean-3Way-Recall@10 = 1/1`, and `Obstruction-Cancellation-Precision = 11/12` (`0.9167`), with Holm–Bonferroni `p = 5/201` (`0.0249`) on all five metrics against the degree-preserving rewired null. Read honestly, this fixture comparison demonstrates a **representational limitation** of citation graphs and surface lexical similarity when cross-repo links live in typed obstruction/cancellation structure — not a validated historical forecast or a like-for-like free-text retrieval gain.

Full per-case diagnostics are recorded in [benchmarks/v01_error_analysis.md](benchmarks/v01_error_analysis.md) (`benchmarks/results_v01.json` and `benchmarks/results_v02.json`). Inspecting every `v0.1` failure caught four concrete defects cured in `v0.2`:
1. `FALSIFIED` dead-end keys hijacking rank `#1` on two cases (`2 -> 0` via an asymmetric status firewall that blocks `FALSIFIED` cards as keys while still resurrecting `FALSIFIED` lock-bearing dead-ends via verified keys).
2. Unscoped `aux:` transverse-channel cross-talk breaking a 3-node Wishart retrodictive cycle (`rank #2 -> #1` once auxiliary channels project strictly onto the lock's declared carrier schema).
3. Surface vocabulary-smuggling distractors infiltrating top-3 predictions on `7/12` cases (`7/12 -> 0/12` via IDF bare-primitive invariance and explicit lexical-excess penalties).
4. Per-channel exact-$\mathbb{Q}$ normalization paired with Borromean transverse-residual subsumption (`Obstruction-Cancellation-Precision: 5/6 -> 11/12`, overall `MRR: 7/8 -> 1/1`; single-partner `MRR: 13/14 -> 1/1`; multi-partner `MRR: 4/5 -> 1/1`; `Recall@5`, `Recall@10`, and `Borromean-3Way-Recall@10` were already `1/1` in `v0.1` and remained unchanged).

## Live Harvest of Missed Cross-Org Convergences (`v0.3`)

Running `braid discover` across our sanitized public portfolio surfaced five high-priority unfilled Hodge holes and 3-body Cayley triads ([docs/MISSED_CONVERGENCES_V03.md](docs/MISSED_CONVERGENCES_V03.md)). Standalone exact-$\mathbb{Q}$ bare-form checks in [verifications/live_harvest_checks.py](verifications/live_harvest_checks.py) (`benchmarks/live_harvest_results_v03.json`) yielded one `VERIFIED`, one `PARTIAL`, and one `FALSIFIED` outcome:

- **`MC-01` (`silikernels × siliquant × siliqwen`) — `VERIFIED`:** On a heteroscedastic `64x`-spike MoE router dot-product with `1/1024` true margin across `16` Split-K permutations, whitening alone fails `16/16` ties under BF16 1-ULP rounding (`1/1048576` sq err), deterministic integer accumulation alone fails `16/16` ties under 4-bit spike collapse (`8392705/1048576` sq err), and the full 3-way braid yields `0/16` failures and `0/1` squared error.
- **`MC-03` (`aletheia × sililoop × silisense`) — `PARTIAL`:** Gershgorin contraction ($\rho = 4/7$) halts deterministically at `5/8` steps and cuts hardware energy-delay product `2.32x` (`64/1 -> 441/16`) when halting overhead satisfies $g < 3/5$, but worsens EDP to `625/9` (`+8.51%`) above that exact wall (e.g. unfused host sync $g = 2/3$).
- **`MC-05` (`continuum × hone × optifab`) — `FALSIFIED`:** Direct transfer of symmetric positive-definite $SO(3)$ stiffness preconditioning to non-symmetric attention $Q K^\top$ leaves the `3/5` skew-symmetric energy fraction identically invariant; crossing this boundary requires asymmetric two-sided (SVD/Wishart) preconditioning.

## Repository Layout

- `lean/BraidCore/` — Modular Pure-`Init` Lean `4.36.0` proofs (`ExactArith.lean`, `DagBlindness.lean`, `LockKeyExact.lean`, `BorromeanHypergraph.lean`, `HodgeSimplicial.lean`, `CayleyMenger.lean`), umbrella `BraidCore.lean`, and `PrintAxioms.lean`.
- `braid/` — Zero-dependency stdlib Python package (`schema.py`, `hypergraph.py`, `ingestor.py`, `bench.py`, `cli.py`).
- `tests/test_braid_core.py` — Independent exact-$\mathbb{Q}$, Hodge, Borromean, anti-smuggling, privacy-isolation, and zero-bare-`assert` AST test suite.
- `verifications/live_harvest_checks.py` — Standalone exact-$\mathbb{Q}$ bare-form oracles for harvested `v0.3` convergences.
- `benchmarks/` — Versioned benchmark JSON receipts (`results_v01.json`, `results_v02.json`, `live_harvest_results_v03.json`) and `v01_error_analysis.md`.
- `docs/MISSED_CONVERGENCES_V03.md` — Top 5 live harvested convergences and verified oracle verdicts.

## Reproducing Every Result

```bash
# 1. Build BraidCore sequentially, check 75/75 literal [] axioms, and run fresh kernel verification
cd lean
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean PrintAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh BraidCore
cd ..

# 2. Run independent unit, privacy-guard, and AST tests under 3x interpreter parity
python3 -I -B tests/test_braid_core.py
python3 -I -O -B tests/test_braid_core.py
python3 -I -B -W error tests/test_braid_core.py

# 3. Run live-harvest exact-Q verification oracles under 3x interpreter parity
python3 -I -B verifications/live_harvest_checks.py
python3 -I -O -B verifications/live_harvest_checks.py
python3 -I -B -W error verifications/live_harvest_checks.py

# 4. Run curated-fixture replay benchmark (B=200 degree-preserving rewired null)
python3 -B -m braid.cli bench --null-b 200 --seed 20261211

# 5. Run cyclic / Borromean / Hodge convergence discovery
python3 -B -m braid.cli discover --version v0.2 --top-k 15
```

## Honest Boundaries

Exact-$\mathbb{Q}$ RREF nullspace extraction for the Hodge 1-Laplacian is exact and free of floating-point rank drift on portfolio-scale graphs (tens to a few hundred cards), but dense exact rational elimination scales cubically with edge count and would require sparse Smith/modular linear algebra for million-node citation graphs. Likewise, the `42`-card / `12`-case benchmark in `braid/ingestor.py` is a **hand-authored curated fixture suite** (`provenance_kind="curated_fixture"`, `provenance_sha=""`), not a timestamped historical git-revision study: it exercises the exact-$\mathbb{Q}$ solver and isolates structural representational differences on pre-encoded `OperatorCard`s, while automated extraction of signed obstruction vectors from timestamped commits or uncurated prose remains an open downstream layer rather than a solved primitive here.

## Licence

Apache-2.0. See [LICENSE](LICENSE).
