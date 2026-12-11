# Iteration v0.3: Live Harvest of Missed Cross-Org Convergences

Running `braid discover` (`v0.2` engine) across our full sanitized public portfolio (`151` public cards across `24` public repositories in `Foundation-0`, `Moissanite-Labs`, `siliconcordat`, `aska-physical`, and `Proven-Commons`, plus sanitized public indexed operators and portals; `9` private/staging directories skipped, `39` private portal blocks excluded, `0` privacy leaks; simplicial exactness `B_1 B_2 = 0`, `betti_1 = 223` across the live graph and `betti_1 = 6` in the typed canonical snapshot) surfaced recurring cross-repo loops and unfilled simplicial triangles that flat citation DAGs and pairwise lexical search missed.

---

## Top 5 Missed Cross-Org / Cross-Repo Convergences

| Rank | ID | Repositories Involved | Modality | Score (`v0.2`) | Why DAGs & Pairwise RAG Missed It | Live Oracle Verdict |
| :---: | :---: | :--- | :--- | :---: | :--- | :---: |
| **1** | **`MC-01`** | `Moissanite-Labs/silikernels` × `Moissanite-Labs/siliquant` × `Moissanite-Labs/siliqwen` | Hodge Hole + Cayley Triad (`cyclic`, `borromean`) | `2.3913` | `siliquant` fixes channel-spike quantization while `siliqwen` suffers 1-ULP BF16 Split-K router ties and `silikernels` provides exact scaled-integer accumulation; pairwise links leave an unfilled 3-way triangle where either tool alone still fails `16/16` tight router margins. | **`VERIFIED`** (`verifications/live_harvest_checks.py`) |
| **2** | **`MC-02`** | `Foundation-0/math0` × `Foundation-0/verge` × `Moissanite-Labs/holoemit` | Cross-Org Hodge Hole + Cayley Triad (`cyclic`, `borromean`) | `3.1253` | `math0` provides constructive Pure-`Init` rings, `verge` audits compiled `.olean` axiom footprints and dead hypotheses, and `holoemit` compiles Lean-verified zero-spill PTX/AVX-512 kernels — three separate repos across two orgs with no direct citation closure. | *Candidate (staged for live `.olean` cross-repo audit)* |
| **3** | **`MC-03`** | `Foundation-0/aletheia` × `Moissanite-Labs/sililoop` × `Moissanite-Labs/silisense` | Cross-Org Hodge Hole + Cayley Triad (`cyclic`, `borromean`) | `3.1026` *(live)* / `2.0000` *(typed)* | Couples Gershgorin finite-step contraction (`aletheia`, $\rho = 4/7$) with adaptive Riccati loop halting (`sililoop`) and hardware energy-delay-product rail metrology (`silisense`) across three distinct pillars. | **`PARTIAL`** (`verifications/live_harvest_checks.py`, exact overhead wall $g^* = 3/5$) |
| **4** | **`MC-04`** | `Foundation-0/formal-claims-audit` × `Foundation-0/ground0` × `Foundation-0/math0` | Cross-Org Hodge Hole + Cayley Triad (`cyclic`, `borromean`) | `2.5181` | `ground0` anchors commit provenance and `math0` checks zero-axiom proofs, but neither closed the 3-way loop with `formal-claims-audit` existential fiber-vacuity certificates. | *Candidate (staged for vacuity-hash ledger extension)* |
| **5** | **`MC-05`** | `Foundation-0/continuum` × `Moissanite-Labs/hone` × `aska-physical/optifab` | 3-Org Cayley 3-Body Triad (`borromean`) | `0.5055` | Connects `optifab` $SO(3)$-equivariant mechanical preconditioning with `continuum` spherical geometry and `hone` long-context KV compression across three organizations — a prime candidate to falsify against structural domain-transfer walls. | **`FALSIFIED`** (`verifications/live_harvest_checks.py`, skew-symmetry obstruction) |

---

## Standalone Bare-Form Oracle Outcomes (`verifications/live_harvest_checks.py`)

All three executed checks pass bit-exact `3x` interpreter parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) using exact `fractions.Fraction` arithmetic with zero floats and zero bare `assert`s (canonical output receipt: `benchmarks/live_harvest_results_v03.json`, `payload_sha256: 6d132db58ff848a71fb741821d80eeae83986160144d2cf684638ca0fe0e6fc0`).

### 1. `MC-01` (`silikernels × siliquant × siliqwen`) — **`VERIFIED`**
- **Test setup:** Exact-$\mathbb{Q}$ 4-channel MoE router dot-product with a `64x` heteroscedastic channel spike (`x = [64, 1, 1, 1]`) and tight true expert margin `1/1024`, evaluated across `16` Split-K reduction permutations under `4` ablation arms:
  - **Arm 0 (Raw 4-bit + BF16 Split-K):** `16/16` router tie failures, mean logit squared error `8392705/1048576`.
  - **Arm 1 (`siliquant` whitened Hadamard 4-bit only + BF16 Split-K):** Quantization error drops dramatically (`1/1048576`), yet exact BF16 1-ULP rounding (`1/128`) wipes out the `1/1024` margin on **`16/16`** permutations.
  - **Arm 2 (`silikernels` `DetReduce` exact integer accumulator only, unwhitened 4-bit):** Eliminates Split-K permutation drift, yet 4-bit spike quantization collapses channels `1..3`, causing **`16/16`** tie failures (`8392705/1048576` squared error).
  - **Arm 3 (Full 3-Way Braid: Whitened Hadamard 4-bit + `DetReduce` exact integer accumulation):** **`0/16`** tie failures, **`1`** unique exact margin (`+1/1024`) across all `16` permutations, **`0/1`** mean logit squared error.
- **Conclusion:** Confirms strict 3-way Borromean necessity — neither quantization whitening nor deterministic accumulation alone preserves tight MoE routing decisions.

### 2. `MC-03` (`aletheia × sililoop × silisense`) — **`PARTIAL`**
- **Test setup:** Exact-$\mathbb{Q}$ Gershgorin contraction rate $\rho = 4/7$ over fixed depth $K_{\max} = 8$ with halting tolerance $\tau = 1/10$.
- **Verified positive regime:** Deterministic halting triggers at $k^* = 5$ since $(4/7)^4 = 256/2401 > 1/10$ and $(4/7)^5 = 1024/16807 \le 1/10$. With fused register halting overhead $g = 1/20$ (`5%`), exact energy-delay product drops from `64/1` to `441/16` (`27.5625`, a **`2.32x`** cut, ratio `441/1024`).
- **Sharp failure wall:** Exact break-even overhead boundary is $g^* = (K_{\max} - k^*)/k^* = 3/5$ (`EDP = 64/1` identically). Above $g^*$ (e.g., unfused host-synchronised halting check at $g = 2/3$), adaptive halting **worsens** EDP to `625/9` (`69.4444`, `+8.51%`).
- **Conclusion:** Honest `PARTIAL` verdict — contractive halting only wins hardware EDP when the halting gate stays strictly fused below $g^* = (K_{\max} - k^*)/k^*$.

### 3. `MC-05` (`continuum × hone × optifab`) — **`FALSIFIED`**
- **Test setup:** Tests whether `optifab`'s symmetric positive-definite $SO(3)$ stiffness preconditioner transfers directly to non-symmetric bilinear attention operators $A = Q K^\top$ on an exact `3x3` witness `A = [[2, 3, 0], [-3, 2, 0], [0, 0, 2]]`.
- **Obstruction witness:** Exact Pythagorean decomposition $\|A\|_F^2 = \|\operatorname{sym}(A)\|_F^2 + \|\operatorname{skew}(A)\|_F^2 = 12 + 18 = 30$. Under symmetric SPD congruence preconditioning from $\operatorname{sym}(A) = 2I$, the skew-symmetric energy fraction `18/30 = 3/5` remains identically invariant and the singular-to-symmetric squared ratio `13/4` is untouched.
- **Conclusion:** Honest `FALSIFIED` verdict on direct symmetric congruence transfer — lifting across this seam requires asymmetric two-sided (SVD/Wishart) preconditioning rather than symmetric mechanical stiffness congruence.
