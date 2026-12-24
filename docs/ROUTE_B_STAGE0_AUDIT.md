# Route B Stage 0 Audit: `singletaps/collatz-inverse-tree-growth` & Numerical Probes

> **Date**: 2026-12-24
> **Upstream Repo**: `https://github.com/singletaps/collatz-inverse-tree-growth` (read-only clone at `/tmp/singletaps_cprime`)
> **Pinned Commit**: `abebb367e66a9bc160b644778bf053689e194212` (`177` files in `cprime/`)
> **Boundary Note**: All results concern pruned inverse-tree branch counts on `ℤ` and finite-group collision energies. Unconditional odd and full-`ℕ` stopping-time density increments for standard `3x+1` are **`0`**. `/home/canary/Documents/Codex/` was not modified.

---

## 1. File-by-File Constructive vs Non-Constructive Dependency Audit

Exact audit of `cprime/` (`sInf`/`sSup`/`csInf`/`csSup`/`by_contra`/`atTop`/`Eventually`/`Classical.choose`):

| File | Key Declarations | Constructive? | Non-Constructive Sites & Role |
| :--- | :--- | :--- | :--- |
| `cprime/CPrimeStatement.lean` | `pruning_equivalent`, `countStar_pruned`, `finite_pruned_and_attained`, `conjecture_C_prime_expanded` | Wrapper | Uses `sInf (A k)`, `sSup (A k)` for attained finite-set extrema; inherits `∃ c C` from `CPrime.conjecture_C_prime_full`. |
| `cprime/CPrime.lean` | `countStar_bounds`, `conjecture_C_prime`, `conjecture_C_prime_full` | **No** (inherited) | Pulls `⟨d, k, hd⟩ := settings_exist` (explicit: `d = 2^60, k = 48`), then `signed_input hd` → `counts_of_visible` → shrinks `c/2`, enlarges `2*C`. |
| `cprime/GroupRecovery.lean` | `combined_bound`, `combined_offer`, `recovery`, `signed_input` | **No** (inherited) | Uses `choose_k`, `menu_exists`, `pad_exists`, and `visible_of_recovery` (all existential, no numeric formula for `H₀`, `σ`, `M`, `K`). |
| `cprime/RawSettings.lean` | `reserve`, `threshold`, `Settings`, `settings_exist` | **Constructive** | Explicitly instantiates `d = 2^60`, `k = 48`, `reserve = 1/262144` (`threshold 48 = 2^(64·2^48)`). |
| `cprime/RawWords.lean` | `code` (in `RawInteger.lean`), `group`, `group_card`, `pay_eq` | **Constructive** | Exact numerator convention: `code [] = 0`, `code (false::w) = code w`, `code (true::w) = 2^|w| + 3*code w`, giving `code (u++v) = 2^|v|*code u + 3^(ones u)*code v` and `code (u++[b]) = 2*code u + 3^(ones u)*bit b`. |
| `cprime/RawDom.lean` | `Dom`, `Dom.append`, `Dom.unit`, `Dom.single`, `Dom.bound` | **Constructive** | Propagates any explicit collision constant `C` via `exp C * M`. |
| `cprime/RawStrips.lean` | `tile_bound`, `strip_bound` | **No** (`collision_bound`) | Line 102 calls `obtain ⟨C, hc, h⟩ := collision_bound B hε` and returns `exp C * 2` (`ε = 1/(1+B)`). |
| `cprime/RawBound.lean` | `cost`, `Bound`, `Bound.transport`, `Bound.unit`, `Bound.shifted` | Mostly constructive | Uses `choose!` only to pick witness charges in `Bound.transport` (purely `Prop`-level, no asymptotic constant loss). |
| `cprime/RawVisible.lean` | `visible_of_recovery`, `allowance`, `inputs_of_recovery` | Existential | `allowance = 1/640000`; extracts `H₀, σ` from `Recovery` and `phase_gap`. |
| `cprime/OneInput.lean` | `data_of_visible`, `counts_of_visible`, `conjecture_prime_of_visible` | Existential | Calls `high_sections_threshold` (`∃ M`) and `counts_of_segments`. |
| `cprime/CollisionWord.lean` | `Block`, `digits`, `digits_recover`, `join`, `blank` | **Constructive** | `digits p q (a, b) = 2^q.t * a + 3^p.r * b`, injective mod `2^(p.t + q.t)`. |
| `cprime/CollisionMass.lean` | `freq`, `pairs`, `moment`, `energy`, `energy_le_full` | **Constructive** | Exact finite probability laws on `Ring3 m := ZMod (3^m)`. |
| `cprime/CollisionOffset.lean` | `shiftInt`, `shift`, `noise`, `digits_diagonal`, `shift_injective` | **Constructive** | Exact difference-quotient carry shift `2^q.t * ((a - b) / 3^p.r)`. |
| `cprime/CollisionJoin.lean` | `translated`, `pairs_join`, `joint_moment`, `energy_gain`, `energy_join_le` | **Constructive** | Exact two-segment inner-product factorization `moment2 (join p q) = moment2 p * ∑ x, law q x * convolve (law q) (noise p q) x`. |
| `cprime/CollisionFibres.lean` | `energy_nonneg`, `fibre_bound`, `atom_cap`, `moment_cap`, `noise_cap` | **Constructive** | Explicit atom bounds from integer upper bound `M` and mod-`3^r` congruence. |
| `cprime/CollisionRows.lean` | `SmallRow`, `LongRow`, `Row`, `Good`, `shortfall`, `weight`, `target`, `ceiling` | **Constructive** | Defines the exact `B2` gating predicates (see Section 3 below). |
| `cprime/CollisionHeights.lean` | `Row.energy_le`, `Good.energy_le`, `Good.noise_le`, `Good.thin`, `strong` | **Constructive** | Proves `energy p ≤ ceiling B := B*log 3 + (B+1)*log 2` for both `SmallRow` and `LongRow`. |
| `cprime/CollisionPackets.lean` | `Chunk`, `Packet`, `first_crossing`, `packet_take`, `Covers.chunk` | **Constructive** | Explicit chunk/packet decomposition by ternary length `R`. |
| `cprime/CollisionChain.lean` | `single`, `perPacket`, `Covers.packet`, `Covers.four`, `Covers.chain`, `Covers.total_cut` | **Constructive** | Only line 74 has a trivial `by_contra!` (`u.length > 0`). |
| `cprime/CollisionUniform.lean` | `Pace`, `regime`, `long_window`, `width_control`, `common_price`, `uniform_noise` | **Quantitatively derivable** | Uses `exists_nat_gt` to pick `l`, `K`, and calls `uniform_rigid` (whose finite-Gibbs/rigidity constant `T` is explicit up to making `Pace` explicit). |
| `cprime/CollisionTruncated.lean` | `wRate`, `cRate`, `large_linear`, `log_large`, `LimitCase.weight_bound`, `LimitCase.truncated` | **Uses `atTop`** | Explicit rates `wRate = (ceiling B + 1)/τ`, `cRate = 2*single B * wRate + 2`, wrapped in `∀ᶠ n in atTop`. |
| `cprime/CollisionIncrement.lean` | `averageCap`, `Control.large_length`, `choose_truncation`, `LimitCase.truncated_gain` | **Uses `atTop`** | Explicit `averageCap = 8*(wRate + cRate)` and `κ/8` gain, wrapped in `∀ᶠ n in atTop`. |
| `cprime/CollisionNoRate.lean` | `LimitCase.increments`, `unbounded`, `no_rate` | **Non-constructive** | Derives `False` from `LimitCase` via `exists_nat_gt (cRate B τ / c)` and `atTop` intersection. |
| `cprime/CollisionTheorem.lean` | `Rates`, `rates_nonempty`, `pace_inf`, `strict_rate`, `near_inf`, `rates_small`, `collision_bound` | **Main non-constructive bottleneck** | `strict_rate` itself **is constructive** (`C := ceiling B * n + 1`), but `pace_inf`, `near_inf`, and `rates_small` take `sInf (Rates B τ)` and invoke `by_contra!` → `no_rate` instead of computing an explicit finite witness `n`. |

---

## 2. Exact Map of Non-Constructive Sites Blocking Explicit `(c₀, C₀)` (Subgoal B1)

1. **Primary site**: `CollisionTheorem.lean` (`pace_inf` → `near_inf` → `rates_small` → `collision_bound`):
   - `strict_rate` is **already constructive**: any finite-length slack witness `∀ s, Good B s → s.length = n → F s + 1 ≤ sumR (target τ δ) s` yields `δ - 1/n ∈ Rates B τ` with explicit constant **`C = ceiling B * n + 1`**.
   - What is missing is replacing `sInf (Rates B τ)` / `by_contra! → no_rate` with a quantitative version of `LimitCase.increments` + `unbounded` that computes an explicit upper bound on `n` for which a slack witness must exist (turning the contradiction in `no_rate` into a finite explicit bound on `C(B, ε)`).
2. **Downstream sites**:
   - `RawStrips.lean:102` (`strip_bound`): depends directly on `collision_bound B (1/(1+B))` (`K = exp C * 2`).
   - `RawSettings.lean`: already uses concrete `d = 2^60`, `k = 48` (though `threshold 48 = 2^(64·2^48)` is astronomically large — any realistic explicit `(c₀, C₀)` theorem will also need to track how `H₀`, `σ`, `M`, `K` in `GroupRecovery.lean` / `RawVisible.lean` depend on `d, k`).
   - `OneInput.lean`: `high_sections_threshold` (`∃ M`) and `counts_of_segments` need auditing for explicit constants once `collision_bound` is made explicit.
   - `CPrime.lean`: combines `countStar_bounds` across all `k ≥ 0` with `c/2, 2*C`.

---

## 3. Upstream Gating Conditions Relevant to Subgoal B2

From `CollisionRows.lean` lines 9-20 and `RawDom.lean` / `ProofGuide.md`:
- `SmallRow B p`: `p.t ≤ B ∧ ∀ x ∈ p.alphabet, x ≤ 2 ^ (2 * B)`.
- `LongRow B p`: **`p.t ≤ 8 * p.r`** (`r / t ≥ 1/8`), **`2 * p.r ≤ p.t`** (`r / t ≤ 1/2`), **`2 ^ p.t ≤ 2 ^ B * p.alphabet.card`**, and `∀ x ∈ p.alphabet, x ≤ 2 ^ p.t`.
- `Row B p`: `0 < p.t ∧ p.r ≤ p.t ∧ (SmallRow B p ∨ LongRow B p)`.
- **Why low-ratio segments (`6/188`, `6/156`) fail the gate**:
  - `6/188 ≈ 0.0319 < 1/8 = 0.125`, and `6/156 ≈ 0.0385 < 1/8`.
  - Moreover, `ProofGuide.md` §5 uses `3^29 < 4^23` for the free-segment entropy margin (`50 * r ≥ 13 * t`), which also fails on `6/188` and `6/156`.

---

## 4. Numerical Experiment 1 (B1): Exact Pruned Inverse Tree Extremals (`k = 0..17`)

- **Script**: [`scripts/route_b_cprime_exact.cpp`](../scripts/route_b_cprime_exact.cpp) (`scripts/bin/route_b_cprime_exact`)
- **Output**: [`scripts/route_b_cprime_exact_results.json`](../scripts/route_b_cprime_exact_results.json)
- **Scale & Runtime**: `387,420,488` cumulative unit classes (`k = 0..17`, `258,280,326` at `k = 17`), `0.354 s` on 24 threads, `overflow_count = 0`, `verified = true`.
- **Self-check Anchor (`k = 10`)**: `units = 118,098`, `N_min = 9` (`a = 34`), `N_max = 32` (`a = 14762`), `sum = 2,097,152 = 2 · 4^10` (`k10_anchor_ok = true`).
- **Global bounds over `k = 0..17`**:
  - `min c_k = 0.421875` (`= 27/64`, achieved at `k = 3, N_min = 1, a = 7`); stabilizes near `0.481085` for `k = 14..17` (`N_min = 27, 36, 48, 64`).
  - `max C_k = 1.898438` (`= 6/(4/3)^4 = 8/(4/3)^5`, achieved at `k = 4, 5`); for `k = 13..17`, `C_k ∈ [1.758038, 1.790704]`.
  - Strict separation `N_min < N_max` verified for every `k = 1..17`.

| `k` | Unit Classes | `N_min` (`a`) | `N_max` (`a`) | `c_k = N_min / (4/3)^k` | `C_k = N_max / (4/3)^k` | `sum == 2·4^k` |
| ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| 0 | 2 | 1 (1) | 1 (1) | 1.000000 | 1.000000 | true |
| 3 | 54 | 1 (7) | 4 (2) | **0.421875** | 1.687500 | true |
| 4 | 162 | 2 (4) | 6 (20) | 0.632812 | **1.898438** | true |
| 5 | 486 | 2 (7) | 8 (20) | 0.474609 | **1.898438** | true |
| 10 | 118,098 | **9** (34) | **32** (14762) | 0.506822 | 1.802032 | true |
| 14 | 9,565,938 | 27 (700) | 100 (247040) | 0.481085 | 1.781795 | true |
| 15 | 28,697,814 | 36 (727) | 134 (71624) | 0.481085 | 1.790704 | true |
| 16 | 86,093,442 | 48 (2023) | 178 (7281890) | 0.481085 | 1.784022 | true |
| 17 | 258,280,326 | 64 (1780) | 237 (13613255) | 0.481085 | 1.781516 | true |

---

## 5. Numerical Experiment 2 (B2): Two-Segment Inner-Product & Excess Audit

- **Script**: [`scripts/route_b_collision_probe.cpp`](../scripts/route_b_collision_probe.cpp) (`scripts/bin/route_b_collision_probe`)
- **Output**: [`scripts/route_b_collision_probe_results.json`](../scripts/route_b_collision_probe_results.json)
- **Scale & Runtime**: `10^8` odd integers (Test 3) + exact DP over all `C(t, r)` words (Test 1, up to `5.657×10^10` words at `(188, 6)`) + adversarial sparse sub-alphabets (Test 2), `18.457 s`, `overflow_count = 0`, `verified = true`.
- **Exact inner-product identity check**: `max_dp_err = 5.13×10^-13`, `max_sparse_err = 2.61×10^-12` (machine-precision agreement with `moment2 (join p p) = moment2 p * <law p, convolve (law p) (shiftNoise p p)>`).

### Test 1: Exact Full Binomial Blocks

| `(t, r)` | `LongRow` ratio? | `\|A\| = C(t,r)` | `E_p` | `E_{pp}` | `E_{pp} - E_p` | `shortfall` | `delta_2 = (E_{pp} - 2sf)/2` | `id_err` |
| :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| (12, 4) | Y | 495 | 0.559474 | 0.581684 | +0.022210 | 0 | +0.290842 | `9.94e-16` |
| (16, 4) | Y | 1,820 | 0.481611 | 0.484820 | +0.003209 | 0 | +0.242410 | `1.10e-15` |
| (18, 6) | Y | 18,564 | 0.575317 | 0.580600 | +0.005283 | 0 | +0.290300 | `6.31e-14` |
| (24, 6) | Y | 134,596 | 0.484336 | 0.484673 | +0.000337 | 0 | +0.242337 | `1.28e-14` |
| (29, 6) | Y | 475,020 | 0.455548 | 0.455605 | +0.000057 | 0 | +0.227803 | `3.50e-14` |
| (36, 6) | Y | 1,947,792 | 0.436060 | 0.436067 | +0.000007 | 0 | +0.218034 | `4.22e-15` |
| (48, 6) | Y | 12,271,512 | 0.421757 | 0.421758 | +0.000001 | 0 | +0.210879 | `2.54e-14` |
| (156, 6) | **N** | 1.816×10^10 | 0.406869 | 0.406869 | +0.000000 | 0 | +0.203434 | `5.13e-13` |
| (188, 6) | **N** | 5.657×10^10 | 0.406426 | 0.406426 | +0.000000 | 0 | +0.203213 | `9.10e-14` |

> **Key Structural Observation**: For any block with `r ≥ 1`, `code(w) ≢ 0 (mod 3)` forces a one-time floor `log(3/2) ≈ 0.405465` on `E_p` (not repeated per block in full binomial joins: `E_{pp} - E_p ≈ 0` for `(188, 6)` and `(156, 6)`).

### Test 2: Adversarial Sparse / Structured Low-Ratio Blocks (`r/t < 1/8`)

| Label | `(t, r, \|A\|)` | `E_p` | `E_{pp}` | `E_{pp} - E_p` | `shortfall` | `delta_2` | `id_err` |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `stride18_188_6` | (188, 6, 462) | 3.982469 | 4.931838 | +0.949369 | 0.456109 | **+2.009810** | `1.7e-14` |
| `stride6_188_6_5000` | (188, 6, 5000) | 5.010500 | 5.103044 | +0.092544 | 0 | **+2.551522** | `2.1e-15` |
| `stride18_156_6` | (156, 6, 84) | 4.516757 | 6.707868 | +2.191111 | 2.160857 | **+1.193077** | `9.9e-15` |
| `stride6_156_6_5000` | (156, 6, 5000) | 4.443236 | 4.516632 | +0.073396 | 0 | **+2.258316** | `5.0e-15` |
| `rand_188_6_N200` | (188, 6, 200) | 1.629829 | 3.006377 | +1.376548 | 1.293356 | **+0.209832** | `1.6e-13` |
| `rand_188_6_N729` | (188, 6, 729) | 0.913268 | 1.378595 | +0.465327 | 0 | **+0.689297** | `2.5e-12` |
| `rand_188_6_N5000` | (188, 6, 5000) | 0.496625 | 0.549715 | +0.053090 | 0 | **+0.274858** | `3.9e-13` |
| `rand_156_6_N729` | (156, 6, 729) | 0.903313 | 1.361751 | +0.458438 | 0 | **+0.680875** | `2.6e-12` |
| `stride30_188_6` | (188, 6, 7) | 5.264803 | 9.910566 | +4.645763 | 4.645764 | **+0.309520** | `3.7e-16` |
| `tail8_188_6` | (188, 6, 28) | 3.616144 | 6.875613 | +3.259469 | 3.259469 | **+0.178337** | `2.1e-15` |

### Test 3: `10^8` Real Odd-Integer Collatz Trajectory Slices

| `(t, r)` | Hits (out of `10^8` odd) | `E_p` | `E_{pp}` | `shortfall` | `delta_2` |
| :---: | ---: | ---: | ---: | ---: | ---: |
| (16, 4) | 1,388,554 | 1.547765 | 1.589793 | 0 | **+0.794896** |
| (24, 6) | 401,164 | 1.559661 | 1.564778 | 0 | **+0.782389** |
| (48, 6) | 0 | — | — | — | — |
| (156, 6) | 0 | — | — | — | — |
| (188, 6) | 0 | — | — | — | — |

---

## 6. Stage 2 Go/No-Go Verdict: **Pivot to Subgoal B1 (Explicit `C'` Constants)**

Per `ROUTE_B_INVERSE_TREE_COLLISION_HANDOFF.md` §3 Stage 2 and §4 stop-loss rule:
- **B2 (`6/188`, `6/156` direct transfer) is empirically BLOCKED as a drop-in**:
  - Sparse/structured low-ratio blocks (`stride6`, `stride18`, `rand_N729`) exhibit large **strictly positive** marginal excess `E_{pp} - E_p - sf` (up to `+0.49` on `stride18_188_6` and `+0.47` on `rand_188_6_N729`, with `delta_2` up to **`+2.55`**), and real `10^8` odd trajectories yield `0` hits on `(48, 6)`, `(156, 6)`, `(188, 6)`.
  - Even for full binomial blocks, `code(w) ≢ 0 (mod 3)` creates a permanent `log(3/2) ≈ 0.4055` baseline on `E_p`, so `delta_2 > 0` at finite length (`+0.203`..`+0.291`).
- **B1 (Explicit `C'` constants) is a GO**:
  - `CollisionTheorem.lean`'s `strict_rate` is already constructive; the Stage 1 module [`CollatzLab/InverseTreeCollision.lean`](../CollatzLab/InverseTreeCollision.lean) now provides the clean, zero-`sInf` foundation (`moment2_joinBlock_eq_inner_product`, `explicit_strict_rate`, `prunedLeaves_periodic`, `prunedLeaves_unit_period_sum`).
  - Experiment 1 gives exact anchors through `k = 17` (`c_k ≥ 0.421875`, `C_k ≤ 1.898438`, `k = 10` exact match).
  - Recommended Stage 2 target: constructivize `CollisionTheorem.lean` (`no_rate` → explicit finite `n` bound → explicit `C(B, ε)`), then quantify the remaining bridge constant `RawStrips` → `GroupRecovery` → `OneInput`.

---

## 7. Stage 2 Constructivization Closure (Round 46, `ROUTE-B2`)

Both **topological compactness bottlenecks** in `singletaps`'s `C'` proof have been eliminated with **100% explicit closed-form Lean 4 theorems** (verified on **`100,350,764`** numerical samples, `0` violations, `0` overflows):

1. **`CollisionRigid.lean` / `CollisionScore.lean` (`IsCompact.exists_isMinOn`) → [`CollatzLab/ExplicitRigid.lean`](../CollatzLab/ExplicitRigid.lean)**
   - Proves Pinsker's inequality (`pinsker_l1_sq_le_two_kl`), max-atom entropy bound (`shannonEnt_le_of_atom`), sharp Fannes–Audenaert continuity (`shannonEnt_sub_le_fannes`), `explicit_rigid`, and `explicit_uniform_rigid`.
   - Closed-form constants:
     - `rigidConst D k α = (4 · 3^D · (3 + D log 3)^2 · (3 + k log 3)^2 / α^2)^2`
     - `uniformRigidConst K α = (4 · 3^K · (3 + K log 3)^4 / α^2)^2`
   - Note: `rigidConst` uses `3^D` (`= 3^(D-k) · 3^k`, fiber-averaged so no extra `3^(D-k)` loss) so the bound holds unconditionally for all `k ≤ D`.
2. **`RawPhaseGap.lean` (`IsCompact.exists_isMaxOn`) → [`CollatzLab/ExplicitPhaseGap.lean`](../CollatzLab/ExplicitPhaseGap.lean)**
   - Proves exact `RawInteger.lean` swap identity (`wordCode_swap`), explicit `2^(j-1)` and `3^(j-1)` witness pairs (`exists_swap_pow2`, `exists_swap_pow3`), bounded-coefficient Bézout (`bezout_pow2_pow3_bounded`), pair cancellation (`norm_phaseWave_add_le`), and **`explicit_phase_gap`**:
     `letterModulus d j x ≤ exp(-1 / (4 · 162^d))` for all `0 < j < d` and `1/(2·3^d) ≤ |x| ≤ 1/2`.
3. **Numerical Verification ([`scripts/route_b2_explicit_const_verify.cpp`](../scripts/route_b2_explicit_const_verify.cpp) / [JSON](../scripts/route_b2_explicit_const_verify_results.json))**:
   - `50,000,000` info-theory trials: `pinsker_viol=0` (`max_ratio=0.999993`), `fannes_viol=0` (`max_ratio=0.667600`), `atom_viol=0` (`max_ratio=0.608815`).
   - `50,000,000` couplings (`6,204,233` triggered): `rigid_viol=0`.
   - `330,283` phase-gap evals + `20,481` swap checks: `swap_viol=0`, `pg_viol=0` (`max_mod_over_exp=0.9999938919`).
4. **Exact Remaining Non-Constructive Gap in `singletaps`**:
   - **Single remaining structural step**: `CollisionTheorem.lean`'s `sInf (Rates B τ)` open-induction rate descent (`pace_inf → near_inf → rates_small → collision_bound`), which relies on a sequence of `Pace`-constant witnesses rather than a single closed-form `n(B, ε)`.
   - **Downstream bookkeeping**: wiring explicit constants through `CollisionUniform` → `RawStrips` → `GroupRecovery` (`menu_exists`, `pad_exists`) → `OneInput` (`high_sections_threshold`, `counts_of_segments`) → `CPrime.lean`.

---

## 8. Stage 3 Closure (Round 47, `ROUTE-B3`): Quantitative `no_rate` & Proof-Mining Barrier

All `Filter.atTop` / `Eventually` / non-explicit `exists_nat_gt` steps across `CollisionPackets → CollisionChain → CollisionTruncated → CollisionChoice → CollisionClean → CollisionExpense → CollisionIncrement → CollisionNoRate → CollisionTheorem` have now been replaced by **explicit closed-form functions** in [`CollatzLab/ExplicitNoRate.lean`](../CollatzLab/ExplicitNoRate.lean) (`1,271` lines, `max_len=100`, **`82/82`** public theorems pure):

1. **Explicit Threshold Chain (Zero `Filter.atTop`)**:
   - `ceilPos x := Nat.ceil (max x 0) + 1`
   - `truncR`, `truncThreshold` → `explicit_weight_bound`, `explicit_truncated_bound`
   - `bigJNat`, `stepL`, `nextTruncM`, `stepThreshold` → `explicit_truncated_gain`
   - `jIters`, `noRateState`, `noRateThreshold` → `no_near_maximizer_of_ge_noRateThreshold`
   - **Constructive Rate-Drop**: `explicit_rate_drop_of_pace_modulus` plugs `noRateThreshold` directly into `explicit_strict_rate` to yield `ExplicitCollisionBound (AdmissibleRow B) τ (δ - 1/N) (blockCeiling B * N + 1)` (zero `sInf`, zero `atTop`, zero compactness).
2. **Single-`sInf` Isolation**:
   - `collision_bound_via_single_sInf` isolates the entire remaining non-constructivity of `CollisionTheorem.lean` to **one** `sInf Rates` open-induction step.
3. **Formal Proof-Mining Barrier (`open_induction_rate_barrier`)**:
   - Exhibits `barrierF δ := if δ ≤ 1/2 then ⊤ else 2 / (δ - 1/2)` with `barrierF 1 = 4`, `barrierF 0 = ⊤`, antitone, satisfying every one-step descent rule `barrierF (δ + Φ C) ≤ C → barrierF δ ≤ 2 * C + 1` for ANY `Φ C ≤ 1 / (C + 2)`. Proves that extracting a closed-form constant `C(B, ε)` from the abstract `no_rate` descent skeleton alone is impossible without quantitative bounds on `D_fn` / `K_mod`.
4. **Numerical Verification ([`scripts/route_b3_norate_verify.cpp`](../scripts/route_b3_norate_verify.cpp) / [JSON](../scripts/route_b3_norate_verify_results.json))**:
   - `100,000,000` samples (`1.447 s`, 24 threads, `overflow=0`, `verified=true`):
     - Part A (`5×10^7` admissible row lists): `struct_viol=0` (`prefix_checked=5,533,309`, `packet_checked=6,250,000`, `gtotal_checked=6,250,000`).
     - Part B (`5×10^7` barrier & parameter-algebra trials): `barrier_trig=21,085,378`, `barrier_viol=0`, `norate_ineq_viol=0`, `endpoints_ok=true`.
   - Cumulative Route B numerical verification total across all 4 suites: **`~5.88 × 10^8`** samples/classes/words (`overflow=0`, `verified=true`).
5. **Final Route B v1 Lean 4 Totals**:
   - `4` modules (`InverseTreeCollision`, `ExplicitRigid`, `ExplicitPhaseGap`, `ExplicitNoRate`), **`4,076` lines**, **`204/204`** public theorems (`3` zero-axiom, `0` non-standard axioms, `0` `sorry`, `0` `native_decide`, `0` lines > 100 chars, `lake build` `8294 jobs` 0 errors / 0 warnings).
   - Unconditional forward Collatz odd and full-`ℕ` stopping-time density increments: **`0`**.

---

## 9. Round B4 Review Closure (`ROUTE-B4`): Wiring `ExplicitUniform.lean` & Fixing All P0/P1/P2 Review Items

Per `REVIEW_ROUTE_B_FOR_AGENT.md`, all 4 peer-review findings (1 P0, 2 P1, 1 P2) have been completely resolved:

1. **[P0] Standalone `verify_route_b_axioms.lean` & `lake-manifest.json`**:
   - Consolidated all 5 `import` statements at lines `1–5` of `lean/verify_route_b_axioms.lean` and verified live: `lake env lean verify_route_b_axioms.lean` exits **`0`** with **`343/343`** parsed (`3` zero-axiom, `0` non-standard axioms).
   - Added `lean/lake-manifest.json` pinning exact Mathlib `v4.36.0` commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and transitive deps.
2. **[P1] End-to-End Wiring `ExplicitRigid → ExplicitUniform → ExplicitNoRate`**:
   - Added [`CollatzLab/ExplicitUniform.lean`](../CollatzLab/ExplicitUniform.lean) (`2,164` lines, `max_len=99`, **`166/166`** public theorems pure: `155` bare + `11` attributed), replacing every `exists_nat_gt` in `CollisionUniform.lean` with closed-form `ceilPos` formulas (`longWindowLen`, `widthCutoff`, `uniformGamma`, `uniformWindowLen`, `uniformWidthK`, `uniformNoiseConst`) and directly invoking **`ExplicitRigid.explicit_uniform_rigid`** via `rigidProp_of_explicit_uniform_rigid`.
   - Moved shared row/noise definitions into `ExplicitUniform.lean` (strictly linear DAG: `InverseTreeCollision → ExplicitRigid → ExplicitUniform → ExplicitNoRate`; `ExplicitNoRate` no longer imports `ExplicitRigid` directly).
   - Added **`explicit_rate_drop_from_pace`** (zero external `D_fn`/`hreg`) and removed the external `hnoise` assumption from **`collision_bound_via_single_sInf`** (`hnoise` refs = `0`, `sInf` refs = `1`).
   - Numerical verification ([`scripts/route_b4_uniform_verify.cpp`](../scripts/route_b4_uniform_verify.cpp) / [JSON](../scripts/route_b4_uniform_verify_results.json)): `100,000,000` samples (`8.102 s`, 16 threads, `overflows=0`, `verified=true`):
     - `suite1(long_window/width/excess)`: `n=40,000,000`, `width_checked=126,325`, `viol=0`.
     - `suite2(gibbs2/score2)`: `n=20,000,000`, `viol=0`, `max_gibbs_err=5.557e-18`.
     - `suite3(mix/noise_cap/drop2)`: `n=20,000,000`, `mix_viol=0`, `cap_viol=0`, `drop_viol=0`, `max_drop_excess=1.301e-18`.
     - `suite4(slide_bill)`: `n=20,000,000`, `viol=0`.
3. **[P1] Tightened Scope of `open_induction_rate_barrier`**:
   - Explicitly narrowed docstrings and claims: `barrierF δ := if δ ≤ 1/2 then ⊤ else 2/(δ-1/2)` strictly refutes **naive single-point one-step iteration** (`f(δ + Φ(C)) ≤ C → f(δ) ≤ 2C + 1` with `Φ(C) ≤ 1/(C+2)`).
   - It does **NOT** satisfy the **full-modulus rule** actually used in `collision_bound_via_single_sInf` (`∀ η > 0, f(δ + η) ≤ K_mod η → f(δ - 1/N(K_mod)) ≤ M(K_mod)`), since at `δ = 1/2`, `K_mod η = 2/η` immediately contradicts `barrierF (1/2) = ⊤`. Extracting an explicit constant from the full-modulus `sInf` open induction requires higher-order bar recursion / Tao-style finitary metastability (or a `K_mod`-independent rate drop).
4. **[P2] Theorem-Count Breakdown & Explicit Constant Scale Disclosure**:
   - All theorem counts now distinguish **bare** `^(theorem|lemma)` vs **attributed** (e.g., `@[simp] theorem`), and `#print axioms` parsing handles Lean 4.36 line wrapping and trailing `'` identifiers (`343/343` parsed).
   - **Computable vs. tight numerical constants**: while `explicitPhaseGapConst d = 1 / (4 · 162^d)` and `uniformRigidConst K α` are 100% explicit and primitive-recursively computable, substituting upstream `RawSettings.lean` (`d = 2^60, k = 48`) yields numerically astronomical/tiny values — these theorems establish **theoretical constructivity / explicit computability**, NOT human-readable tight bounds like `c₀ ≈ 0.42, C₀ ≈ 1.90`.
5. **Updated Route B v2 Totals**:
   - `5` modules (`InverseTreeCollision`, `ExplicitRigid`, `ExplicitPhaseGap`, `ExplicitUniform`, `ExplicitNoRate`), **`6,078` lines**, **`343/343`** public theorems (`313` bare + `30` attributed; `3` zero-axiom, `0` non-standard axioms, `0` `sorry`/`native_decide`/warnings, `0` lines > 100 chars, workspace `lake build` **`8296 jobs`**).
   - Cumulative Route B numerical verification total across all 5 suites: **`~6.88 × 10^8`** samples/classes/words (`overflow=0`, `verified=true`).
   - Unconditional forward Collatz odd and full-`ℕ` stopping-time density increments: **`0`**.

---

## 10. Round B5 Closure (`ROUTE-B5`): Tao-Style Finitary Metastability, Downstream Audit, Paper & `v1.0.0` Release Repo

1. **Zero-`sInf` Tao-Style Finitary Metastability (`CollatzLab/ExplicitNoRate.lean`, Section 7)**:
   - Added `metastableStep`, `le_metastableStep_succ`, `apply_le_metastableStep_succ`, `metastableStep_mono`, `noRateThreshold_pos`.
   - **`explicit_finitary_metastability_of_antitone`**: for any `F : ℕ → ℕ`, `ε > 0`, and nonnegative antitone `δ : ℕ → ℝ` with `δ 0 ≤ M0`, proves `∃ k < ceilPos (M0 / ε), ∀ m ∈ [n_k, F n_k], δ n_k - δ m < ε` (ZERO `sInf`, ZERO compactness, ZERO `Filter.atTop`).
   - **`explicit_metastable_collision_dichotomy`** & **`explicit_metastable_rateStep_stabilization`**: directly iterate `explicit_rate_drop_from_pace` (via `rateStep`, `iterRate`, `iterConst`) to produce a verified collision bound at `n = metastableStep F k` (`k < ceilPos (blockCeiling B / ε)`) that either reaches `δ_n ≤ ε` or stabilizes within `ε` across `[n, F n]` (forcing `noRateThreshold > 1/ε` whenever `n + 1 ≤ F n` and `iterRate (n + 1) > 0`).
   - Numerical verification ([`scripts/route_b5_metastability_verify.cpp`](../scripts/route_b5_metastability_verify.cpp) / [JSON](../scripts/route_b5_metastability_verify_results.json)): `100,000,000` samples (`4.253 s`, 16 threads, `overflows=0`, `verified=true`): `suite1(4×10^7, max_k=141, viol=0)`, `suite2(3×10^7, low=209897, plateau=29790103, viol=0)`, `suite3(3×10^7, plateau_hits=30000000, viol=0)`.
2. **Full Downstream Audit (`RawStrips → GroupRecovery → OneInput → CPrime`)**:
   - Confirmed **zero** second compactness or `sInf`-induction step downstream of `CollisionTheorem.lean`:
     - `RawStrips.lean:102`: exports explicit `K = 2 * exp C` from `collision_bound`.
     - `GroupPick.lean:19` (`menu_exists`): uses `exists_nat_ge (100/ν)` + `choose!` over explicitly priced finite options.
     - `GroupReady.lean:40` (`pad_exists`): already explicit closed-form `max 0 (max (fixed L / ν) (entryCost d (η/4) / (η/4)))`.
     - `HighSections.lean:53` (`high_sections_threshold`) / `OneInput.lean:16`: explicit binomial Chernoff exponent `-k/40000 = -c₀ k`.
     - `BridgeCounts.lean` / `CPrime.lean` / `CPrimeStatement.lean`: `sInf`/`sSup` used purely for finite nonempty `totals k` extrema (`IsLeast`/`IsGreatest`).
3. **LaTeX Paper & Standalone `v1.0.0` Public Repo Layout**:
   - Compiled [`paper/route_b_cprime_explicit.pdf`](../paper/route_b_cprime_explicit.pdf) (`9` pages, `tectonic 0.15.0`) + [`paper/ARXIV_CHECKLIST.md`](../paper/ARXIV_CHECKLIST.md).
   - Staged complete standalone repo layout at [`review_bundles/collatz-cprime-explicit-lean/`](../review_bundles/collatz-cprime-explicit-lean/) (with GitHub Actions CI, `CITATION.cff`, `LICENSE`, `UPSTREAM_ISSUE_DRAFT.md`, `lake-manifest.json`, `verify_route_b_axioms.lean`) and packaged `route_b_v1_0_release_bundle_2026-12-24.{zip,tar.gz}`.
4. **Final Route B `v1.1.0` Totals**:
   - `5` modules, **`6,298` lines**, **`355/355`** public theorems (`324` bare + `31` attributed; **`4`** zero-axiom, `0` non-standard axioms, `0` `sorry`/`native_decide`/warnings, `0` lines > 100 chars, workspace `lake build` **`8296 jobs`**, `verify_route_b_axioms.lean` exit `0`).
   - Cumulative Route B numerical audit: **`~7.88 × 10^8`** classes/samples/words across `6` C++17 suites (`overflow=0`, `verified=true`).
   - Unconditional forward Collatz odd and full-`ℕ` stopping-time density increments: **`0`**.




