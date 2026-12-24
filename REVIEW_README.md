# Route B Review Bundle v2: Constructivizing `singletaps` Pruned Inverse Tree Collision Bounds

> **Bundle Date**: 2026-12-24 (v2 — Round B4 Review Closure)
> **Scope**: Rounds 45–48 (`ROUTE-B0/B1`, `ROUTE-B2`, `ROUTE-B3`, `ROUTE-B4`)
> **Upstream Reference**: `singletaps/collatz-inverse-tree-growth` (pinned commit `abebb367e66a9bc160b644778bf053689e194212`)
> **Lean Toolchain**: `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`, pinned in `lean/lake-manifest.json` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

---

## 1. Response to Peer Review (`docs/REVIEW_ROUTE_B_FOR_AGENT.md`)

All 4 review findings (1 P0, 2 P1, 1 P2) have been completely resolved in Round B4:

| Priority | Finding | Resolution in v2 |
| :--- | :--- | :--- |
| **P0** | `lean/verify_route_b_axioms.lean` had mid-file `import`s & `lean/lake-manifest.json` was missing | All 5 `import` statements moved to lines `1–5` (live verified: `lake env lean verify_route_b_axioms.lean` exits **`0`**, `343/343` parsed); `lean/lake-manifest.json` included verbatim from workspace |
| **P1** | `ExplicitRigid` and `ExplicitNoRate` were not actually wired (`hnoise` passed externally) | Added `CollatzLab/ExplicitUniform.lean` (`2,164` lines, `166/166` theorems), directly invoking `ExplicitRigid.explicit_uniform_rigid` via closed-form `uniformNoiseConst`; `ExplicitNoRate.lean` adds `explicit_rate_drop_from_pace` and removes `hnoise` completely from `collision_bound_via_single_sInf` (`hnoise` refs = `0`, `sInf` refs = `1`, no direct `ExplicitRigid` import) |
| **P1** | `open_induction_rate_barrier` wording needed tightening | Docstrings, audit doc, and README now state precisely that `barrierF` refutes **naive single-point one-step iteration**, NOT the **full-modulus rule** actually used in `collision_bound_via_single_sInf` (at `δ = 1/2`, `K_mod η = 2/η` contradicts `barrierF (1/2) = ⊤`); extracting an explicit bound from full-modulus `sInf` requires higher-order bar recursion / Tao-style finitary metastability |
| **P2** | Bare vs. attributed theorem counts & constant-scale reality disclosure | All tables report both `bare` and `attr` (e.g., `@[simp] theorem`) counts (`343 = 313 bare + 30 attr`); `#print axioms` parser handles Lean 4.36 line wrapping and trailing `'` identifiers; explicitly discloses that `explicitPhaseGapConst d = 1/(4·162^d)` at upstream `d = 2^60` is **primitive-recursively computable**, NOT a tight human-readable numerical bound like `c₀ ≈ 0.42, C₀ ≈ 1.90` |

---

## 2. Executive Summary & Explicit Academic Boundaries

- **Subgoal B2 (Transfer to low-ratio `6/188`, `6/156` segments)**: **Empirically falsified and stopped per stop-loss rule.** Sparse low-ratio subsets exhibit `delta_2 ∈ [+0.18, +2.55]`, `code(w) ≢ 0 (mod 3)` creates a `log(3/2) ≈ 0.4055` baseline on `E_p`, and `10^8` real odd trajectories yield `0` hits on `(48,6)`, `(156,6)`, `(188,6)`.
- **Subgoal B1 (Explicit constructive constants for `C'`)**: **5 zero-`sorry`, zero-warning Lean 4 modules (`6,078` lines, `343/343` pure theorems)** forming a strictly linear DAG:
  `InverseTreeCollision → ExplicitRigid → ExplicitUniform → ExplicitNoRate` (plus standalone `ExplicitPhaseGap`).
  - Eliminates both topological compactness bottlenecks (`IsCompact.exists_isMinOn` → `ExplicitRigid`, `IsCompact.exists_isMaxOn` → `ExplicitPhaseGap`).
  - Eliminates all `Filter.atTop`, `Eventually`, and non-explicit `exists_nat_gt` steps across `CollisionUniform` and `CollisionPackets → … → CollisionTheorem`.
  - Truly wires `ExplicitRigid.explicit_uniform_rigid` into `ExplicitNoRate.collision_bound_via_single_sInf`, isolating the **single** remaining non-constructive step in the entire `CollisionTheorem` pipeline to **one** `sInf Rates` call (`sInf` refs = `1`, `hnoise` refs = `0`).

### Hard Academic Boundaries
1. **No unconditional forward Collatz density claim**: unconditional odd and full-`ℕ` stopping-time density increments are **`0`**.
2. **No claim of fully explicit `(c₀, C₀)` for `C'` yet**: one `sInf Rates` open-induction step remains in `collision_bound_via_single_sInf`, plus downstream `RawStrips → GroupRecovery → OneInput → CPrime` wiring.
3. **Computable vs. tight numerical constants**: `explicitPhaseGapConst d = 1/(4·162^d)` and `uniformRigidConst K α` are 100% explicit / primitive-recursively computable, but at upstream `RawSettings.lean` (`d = 2^60, k = 48`) they are numerically astronomical/tiny.
4. **Zero trust-boundary escapes**: `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`. All `343/343` theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`3` zero-axiom).
5. **Source-only bundle**: `0` compiled ELF binaries, `0` `.lake/` caches.

---

## 3. Lean 4 Module Catalog (`lean/CollatzLab/`)

| File | Lines | Max Len | Public Theorems (`bare` + `attr`) | Key Role |
| :--- | ---: | ---: | ---: | :--- |
| `InverseTreeCollision.lean` | 1,158 | 99 | `66` (`56` + `10`) | `Ring3 m` laws, `CollisionBlock`, `moment2_joinBlock_eq_inner_product`, `explicit_strict_rate`, `prunedLeaves_unit_period_sum` |
| `ExplicitRigid.lean` | 1,158 | 100 | `32` (`32` + `0`) | Pinsker, atom entropy bound, Fannes–Audenaert, `explicit_rigid`, `explicit_uniform_rigid` |
| `ExplicitPhaseGap.lean` | 489 | 99 | `24` (`17` + `7`; `3` zero-ax) | `wordCode_swap`, bounded Bézout, `explicit_phase_gap` (`exp(-1/(4·162^d))`) |
| `ExplicitUniform.lean` | 2,164 | 99 | `166` (`155` + `11`) | `q=2` Gibbs/score/conditioning/sliding/projection bridge; invokes `explicit_uniform_rigid` to construct closed-form `uniformNoiseConst` & `explicit_uniform_noise` |
| `ExplicitNoRate.lean` | 1,109 | 100 | `55` (`53` + `2`) | Explicit threshold chain, `explicit_rate_drop_from_pace`, `collision_bound_via_single_sInf` (zero `hnoise`, single `sInf`), tightened `open_induction_rate_barrier` |
| **Total** | **6,078** | **100** | **`343/343` (`313` + `30`)** | **0 errors, 0 warnings, 0 `sorry`, 0 non-standard axioms** |

---

## 4. Numerical Verification Suites (`scripts/`, `~6.88 × 10^8` total)

| Script & JSON | Scale | Runtime | Key Verification Metrics |
| :--- | :--- | ---: | :--- |
| `route_b_cprime_exact.cpp` + `.json` | `387,420,488` unit classes (`k=0..17`) | `0.354 s` | `k=10` anchor exact (`9, 32, 2·4^10`); `min c_k = 0.421875`, `max C_k = 1.898438`; `verified=true` |
| `route_b_collision_probe.cpp` + `.json` | `10^8` odd + exact DP (to `5.657×10^10` words) + sparse | `18.457 s` | `max_dp_err=5.13e-13`, `max_sparse_err=2.61e-12`, `overflow=0`, `verified=true`; falsified B2 |
| `route_b2_explicit_const_verify.cpp` + `.json` | `100,350,764` samples | `10.331 s` | `pinsker/fannes/atom/rigid/pg/swap_viol=0`; `verified=true` |
| `route_b3_norate_verify.cpp` + `.json` | `100,000,000` samples | `1.447 s` | `struct/barrier/norate_ineq_viol=0`, `endpoints_ok=true`, `verified=true` |
| `route_b4_uniform_verify.cpp` + `.json` | `100,000,000` samples | `8.102 s` | `suite1(4×10^7)`: `viol=0`; `suite2(2×10^7)`: `max_gibbs_err=5.557e-18, viol=0`; `suite3(2×10^7)`: `mix/cap/drop_viol=0, max_drop_excess=1.301e-18`; `suite4(2×10^7)`: `viol=0`; `overflows=0, verified=true` |

---

## 5. Standalone Verification Instructions

```bash
# 1. Verify SHA-256 checksums
sha256sum -c SHA256SUMS.txt

# 2. Build all 5 standalone Lean 4 modules (Lean v4.36.0 + Mathlib v4.36.0 locked by lake-manifest.json)
cd lean
lake build
lake env lean verify_route_b_axioms.lean
```

See `receipts/{build_summary,hygiene_audit,wiring_audit,axioms_audit}.txt` for live receipts captured on 2026-12-24.
