# Braid v0.1 Error Analysis & Targeted v0.2 Refinement

This report inspects every false positive, ranking inversion, and structural defect observed in **`Braid-v0.1`** on the **hand-authored curated fixture replay suite** (`benchmarks/results_v01.json`: `12` curated multi-repo convergence fixtures across `42` `OperatorCard`s carrying `provenance_kind="curated_fixture"` and `provenance_sha=""`, split into `7` single-partner and `5` multi-partner cases; `B = 200` Maslov–Sneppen degree-preserving rewired null replicates, `seed = 20261211`, Holm–Bonferroni corrected), and records the exact structural fixes implemented in **`Braid-v0.2`** (`benchmarks/results_v02.json`). Numeric `timestamp_order` cutoffs perform controlled replay filtering on the fixture pool and do not establish pre-cutoff historical availability.

---

## 1. Complete Inventory of `Braid-v0.1` Failures (Every FP & Rank Inversion)

Although `Braid-v0.1` already separated from both singleton-only and pair-generating baselines on the curated fixtures (`Single-Partner MRR = 13/14 = 0.9286` vs `DAG-Citation` `5/42 = 0.1190` and `Pairwise-Lexical-RAG` `6/35 = 0.1714`; `Multi-Partner Recall@10 = 5/5` vs `0/5` for `DAG-Citation-Pair` and `Pairwise-Lexical-RAG-Pair`), inspecting all `12` per-case outputs revealed **four distinct structural failure classes**:

### Failure Class 1 — Unfiltered `FALSIFIED` Dead-End Keys Hijacking Rank #1 (`2/12` Cases)
- **`GT-04` (`hone:long_context_kv_wall`, Borromean 3-way, `cutoff_ts = 30`):**
  - `v0.1` ranked **`hone:h14a_contractive_falsified`** (`status = FALSIFIED`, score `4.6661`) at **rank #1** above the true 2-key Borromean convergence `[continuum:caelis_spherical_triad, math0:p11_lumpability_telescope]` (rank `#2`, score `2.0000`).
  - **Root cause (two-fold):** (a) `v0.1` treated `FALSIFIED` cards identically to `VERIFIED` cards as candidate keys; (b) `v0.1` evaluated raw unnormalized squared norms where `kv_cache_growth = 2` (`2^2 = 4`) drowned out `lumpability_drift = 1/20` (`(1/20)^2 = 1/400`), awarding the falsified dead-end a raw reduction ratio of `1600/1601` despite leaving `lumpability_drift` completely untouched.
- **`GT-08` (`siliquant:dyadic_scale_quant_error`, Cross-Org Exact, `cutoff_ts = 15`):**
  - `v0.1` ranked **`siliquant:undamped_inv_dmin_falsified`** (`status = FALSIFIED`, score `4.7215`) at **rank #1** above the true verified key `bayt-al-hikma:stern_brocot_mediant` (rank `#2`, score `4.6250`).
  - **Root cause:** Missing status firewall plus same-repo lexical overlap (`"quantization"`, `"rounding"`, `"scale"`) breaking the tie in favour of the falsified local card over the cross-org historical-heritage solution.

### Failure Class 2 — Transverse `aux:` Cross-Talk Bleed Breaking a 3-Node Retrodictive Cycle (`1/12` Cases)
- **`GT-06` (`hone:h7_wishart_orthogonal_patch`, Cyclic Retrodictive 3-Cycle, `cutoff_ts = 29`):**
  - `v0.1` placed the true 3-node Wishart cycle `[pc-wsc:wishart_pullback_precond, transverse-interp:geodesic_pullback_gi4]` at **rank #2** (`0.9219`, `cayley_triad` only) behind the single edge `[transverse-interp:geodesic_pullback_gi4]` (`3.1250`).
  - **Root cause:** `LockKeySolver` in `v0.1` unconditionally pulled **every** `aux:*` channel declared on a key card into every lock evaluation. Because `pc-wsc:wishart_pullback_precond` carries `aux:commutator_drift = -2` for its `GT-01` Borromean pairing with Walsh–Hadamard rotation, evaluating `pc-wsc` against `hone:h7`'s `adapter_forgetting_drift = 1/20` injected a spurious `(-2)^2 = 4` penalty against a `1/400` lock, killing the `pc-wsc -> hone:h7` directed edge and breaking the 3-node cycle `pc-wsc -> hone:h7 -> transverse-interp -> pc-wsc` AND its corresponding Hodge harmonic triangle!

### Failure Class 3 — Surface Vocabulary Smuggling Polluting Top-3 Candidates (`7/12` Cases)
- Because `v0.1` computed unweighted cosine overlap over combined `bare_primitives | lexical_terms`, pure lexical-smuggling distractors with **zero** shared bare primitives infiltrated top-3 predictions on `7/12` cases:
  - `GT-02`: `ml-os:host_thermal_governor` (rank `#2`, `1.2500`, `raw_overlap`)
  - `GT-04`: `tokenpage:agent_codepage_codec` (rank `#3`, `1.5625`, `raw_overlap`)
  - `GT-07`: `point-charges:maxwell_eight_charge_equilibria` (rank `#2`, `0.2945`, `raw_overlap`)
  - `GT-09`: `proven-commons:cbor_canonical_codec` (rank `#3`, `0.9375`, `raw_overlap`)
  - `GT-10`: `gravity:kids1000_cosmology_residual` (rank `#2`, `0.8838`, `raw_overlap`)
  - `GT-11`: `silitok:bos_prefix_contract` (rank `#2`, `0.9375`, `raw_overlap`)
  - `GT-12`: `venturi-collars:boundary_layer_attachment` (rank `#2`, `1.2500`) and `gravity:kids1000_cosmology_residual` (rank `#3`, `0.8838`)

### Failure Class 4 — Uniform Hodge Hole Priority & Incomplete Single-Key Subsumption
- `v0.1` assigned flat priority `1/1` to all Hodge harmonic cycles regardless of cycle length or cross-repo diversity.
- During initial `v0.2` channel normalization, an intermediate diagnostic revealed a subtle interaction: once exact-$\mathbb{Q}$ channel normalization balanced small-scale channels (`1/20`, `1/128`) against integer channels, single constituents of a Borromean pair (`incentre-lattices` in `GT-02`, `weft` in `GT-03`, `p11` in `GT-04`) yielded partial positive norm reductions while leaving an un-canceled `aux:*` transverse defect, temporarily lowering `Obstruction-Cancellation-Precision` from `10/12` (`0.8333`) to `11/15` (`0.7333`). Suppressing standalone `lock_key_1` emission for partial keys that leave a non-zero `aux:*` transverse residual when strictly subsumed by an exact-annihilation Borromean pair eliminated those `3` incomplete partial emissions.

---

## 2. Targeted `Braid-v0.2` Structural Fixes

1. **Asymmetric Dead-End Status Firewall (`status_firewall=True`):** Blocks `FALSIFIED` cards from acting as candidate *keys* (`GT-04`, `GT-08` hijacks eliminated: `2 -> 0`) while preserving dead-end *resurrection* when a `FALSIFIED` card is the *lock-bearing target* (`GT-03` static FNS still resurrected at rank `#1`!).
2. **Exact-$\mathbb{Q}$ Per-Channel Unit Normalization + Scoped `aux:` Carrier Projection (`normalize_channels=True`, `aux_scope_guard=True`):** Scales each channel by its visible corpus magnitude in exact `Fraction` arithmetic and projects auxiliary `aux:*`/`transverse:*` channels strictly onto the lock card's declared carrier schema. Immediately restores the `pc-wsc -> hone:h7 -> transverse-interp -> pc-wsc` 3-cycle and Hodge hole in `GT-06` (rank `#2 -> #1`, `score = 15.1564`, all 4 modalities firing: `borromean_2key`, `cayley_triad`, `hodge_hole`, `retrodictive_cycle`).
3. **IDF Bare-Primitive Invariance + Vocabulary-Smuggling Penalty:** Replaces raw lexical overlap with IDF-weighted bare-primitive cosines and penalizes excess surface lexical similarity (`max(0, lex_cos - bare_cos)`), cutting top-3 vocabulary-smuggling distractors from **`7/12 -> 0/12`**.
4. **Short-Cycle Cross-Repo Hodge Diversity Weighting + Borromean Transverse-Residual Subsumption:** Weights harmonic holes by `(3/k) * (1/2 + distinct_repos/k + distinct_pillars/k)` and suppresses incomplete standalone `lock_key_1` emissions when a key leaves an un-canceled `aux:*` defect already annihilated by a 2-key Borromean pair.

---

## 3. Stratified Curated-Fixture Comparison (`v0.1` vs `v0.2` vs Baselines vs Rewired Null)

Evaluated on the same `12` hand-authored curated fixtures (`7` single-partner + `5` multi-partner; `B = 200`, `seed = 20261211`, Holm–Bonferroni corrected across all `5` overall metrics). Single-partner and multi-partner recall are reported separately so singleton-only baselines (`DAG-Citation`, `Pairwise-Lexical-RAG`) are never scored as like-for-like misses on `2`-partner targets; multi-partner recall compares only pair-capable arms under the same `top_k = 10` proposal budget.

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

### Overall Pair-Capable Summary (`12` Curated Fixtures, `Braid-v0.1` -> `Braid-v0.2`)

| Arm | `Recall@5` | `Recall@10` | `MRR` | `Borromean-3Way-Recall@10` | `Obstruction-Cancellation-Precision` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`DAG-Citation-Pair`** | `0.0833` (`1/12`) | `0.1667` (`1/6`) | `0.0306` (`11/360`) | `0.0000` (`0/1`) | `0.0000` (`0/1`) |
| **`Pairwise-Lexical-RAG-Pair`** | `0.0833` (`1/12`) | `0.1667` (`1/6`) | `0.0286` (`1/35`) | `0.0000` (`0/1`) | `0.0000` (`0/1`) |
| **`Rewired Null` (`B=200`, `v0.2` ref)** | `0.1013` | `0.1283` | `0.0582` | `0.0150` | `0.0156` |
| **`Braid-v0.1`** | `1.0000` (`1/1`) | `1.0000` (`1/1`) | `0.8750` (`7/8`) | `1.0000` (`1/1`) | `0.8333` (`5/6`) |
| **`Braid-v0.2`** | **`1.0000`** (`1/1`) | **`1.0000`** (`1/1`) | **`1.0000`** (`1/1`) | **`1.0000`** (`1/1`) | **`0.9167`** (`11/12`) |
| **Delta (`v0.2 - v0.1`)** | **`+0.0000`** *(flat)* | **`+0.0000`** *(flat)* | **`+0.1250`** | **`+0.0000`** *(flat)* | **`+0.0833`** |
| **Holm–Bonferroni $p$ (`v0.2` vs Null)** | **`0.0249`** (`5/201`) | **`0.0249`** (`5/201`) | **`0.0249`** (`5/201`) | **`0.0249`** (`5/201`) | **`0.0249`** (`5/201`) |

### Honest Disclosure of Non-Moving Metrics, Fixture Scope & Residual Gap
- **Curated-fixture scope:** All `42` cards are hand-authored fixtures (`provenance_kind="curated_fixture"`, `provenance_sha=""`), and both baseline singleton rankers place both target partners in their unbounded singleton ranking on `0/5` multi-partner fixtures. These numbers isolate a representational contrast on pre-encoded operator cards, not validated historical forecasting or like-for-like free-text retrieval gain.
- **`Recall@5`, `Recall@10`, and `Borromean-3Way-Recall@10` did not move (`1.0000 -> 1.0000`)** because `v0.1` already retrieved all `12/12` curated fixture targets inside the top `2` ranks (`9` at rank `#1`, `3` at rank `#2`).
- **`Obstruction-Cancellation-Precision` reached `11/12 = 0.9167` rather than `1.0000`** because on `GT-06` (a 3-node retrodictive cycle), the legitimate constituent single-key edge `pc-wsc -> hone:h7` (which has no un-canceled `aux:` residual) is still emitted at rank `#2` below the rank-`#1` 3-cycle `[pc-wsc, transverse-interp]` and is scored strictly against the exact 2-partner target set.
- **Secondary diagnostic gains not captured by recall alone:** `FALSIFIED` dead-end rank-`#1` hijacks fell **`2 -> 0`**, top-3 lexical-smuggling distractors fell **`7/12 -> 0/12`**, and the broken `GT-06` 3-cycle + Hodge hole was fully restored (`rank #2 -> #1`).
