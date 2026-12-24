# Quantitative Constructivization of Pruned Inverse-Tree Collision Bounds, Proof-Mining Barriers, and Finitary Metastability in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25604082.svg)](https://doi.org/10.5281/zenodo.25604082)

Lean 4.36.0 formalization (**5 modules, 6,298 lines, 355 public theorems/lemmas: 324 bare + 31 attr, 4 zero-axiom, zero `sorry`, zero `native_decide`, zero custom axioms**), 9-page self-contained paper PDF, and six multi-threaded C++17 audits (`~7.88 × 10^8` total samples/classes/words, `0` overflows, `0` violations) constructivizing the finite-group collision-bound core of [`singletaps/collatz-inverse-tree-growth`](https://github.com/singletaps/collatz-inverse-tree-growth) (commit `abebb367e66a9bc160b644778bf053689e194212`).

- **Paper PDF (9 pages, Tectonic 0 warnings / 0 boxes):** [paper/route_b_cprime_explicit.pdf](paper/route_b_cprime_explicit.pdf)
- **Self-contained LaTeX source & arXiv checklist:** [paper/route_b_cprime_explicit.tex](paper/route_b_cprime_explicit.tex) · [paper/ARXIV_CHECKLIST.md](paper/ARXIV_CHECKLIST.md)
- **Upstream note draft:** [docs/UPSTREAM_ISSUE_DRAFT.md](docs/UPSTREAM_ISSUE_DRAFT.md)
- **Review & Stage 0 audit docs:** [REVIEW_README.md](REVIEW_README.md) · [docs/ROUTE_B_STAGE0_AUDIT.md](docs/ROUTE_B_STAGE0_AUDIT.md)
- **Release `v1.1.0` & Zenodo DOI:** [`releases/tag/v1.1.0`](https://github.com/aaddbda/collatz-cprime-explicit-lean/releases/tag/v1.1.0) · Concept DOI [`10.5281/zenodo.25604082`](https://doi.org/10.5281/zenodo.25604082) · `v1.1.0` Version DOI [`10.5281/zenodo.25604083`](https://doi.org/10.5281/zenodo.25604083)
- **Prior Release `v1.0.0`:** [`releases/tag/v1.0.0`](https://github.com/aaddbda/collatz-cprime-explicit-lean/releases/tag/v1.0.0)
- **Author:** Wangchaohong Ke (East China University of Science and Technology, `kewangchaohong@gmail.com`)

## Four-Part Constructive Contribution (`v1.1.0`)

1. **Double De-Compactification**: Replaces both upstream topological compactness bottlenecks with closed-form primitive-recursive bounds — `ExplicitRigid.lean` (Pinsker + max-atom + sharp Fannes–Audenaert continuity) and `ExplicitPhaseGap.lean` (`exp(-1 / (4 · 162^d))` via swap identities and bounded-coefficient Bézout witnesses).
2. **End-to-End Quantitative Wiring & Single-`sInf` Isolation**: Wires `ExplicitRigid.explicit_uniform_rigid` directly through `ExplicitUniform.lean` into `ExplicitNoRate.lean`, removing every `Filter.atTop`, `Eventually`, `exists_nat_gt`, and external `hnoise` assumption and isolating the unique remaining non-constructive step (with zero second compactness/open-induction step downstream in `RawStrips → GroupRecovery → OneInput → CPrime`) to a single `sInf Rates` call.
3. **Single-Point Iteration Barrier** (`open_induction_rate_barrier`): Formally exhibits an antitone model `barrierF` diverging at `δ = 1/2` that refutes naive single-point one-step iteration (carefully distinguished from the stronger full-modulus rule used in `collision_bound_via_single_sInf`).
4. **Zero-`sInf` Tao-Style Finitary Metastability** (`explicit_metastable_rateStep_stabilization`): Directly iterates `explicit_rate_drop_from_pace` with **zero `sInf`**, **zero compactness**, and **zero `Filter.atTop`**, producing an explicit finite stability interval `[n_k, F n_k]` for any growth function `F : ℕ → ℕ` within `k < ceilPos (blockCeiling B / ε)` (or achieving `δ_n ≤ ε` directly).

## Academic Boundary Statement

1. **Zero forward Collatz density claim.** All theorems concern pruned inverse-tree branch counts on $\mathbb{Z}$, finite-group collision energies, quantitative information theory, proof-mining barriers, and finitary metastability. Unconditional odd and full-$\mathbb{N}$ stopping-time density increments for standard $3x+1$ are **`0`**.
2. **Computable vs. tight numerical constants.** `uniformRigidConst K α` and `explicitPhaseGapConst d = 1 / (4 · 162^d)` are primitive-recursively computable; at upstream `RawSettings.lean` parameters ($d = 2^{60}, k = 48$) they are numerically tiny/astronomical, distinct from the tight empirical ratios $c_k \in [0.421875, 0.507]$ and $C_k \in [1.742, 1.898]$ observed for $k \le 17$.
3. **Pure standard axioms.** All **355/355 public declarations** (`324` bare + `31` attribute-prefixed; `4` zero-axiom) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.

## Lean 4 Module Catalog (`lean/CollatzLab/`, Lean v4.36.0 / Mathlib v4.36.0)

| Module | Lines | Max len | Theorems (`bare` + `attr`) | Highlights |
|---|---:|---:|---:|---|
| [InverseTreeCollision.lean](lean/CollatzLab/InverseTreeCollision.lean) | 1,158 | 99 | 66 (`56` + `10`) | `Ring3 m`, `CollisionBlock`, `moment2_joinBlock_eq_inner_product`, `explicit_strict_rate`, `prunedLeaves_unit_period_sum` (`= 2·4^k`) |
| [ExplicitRigid.lean](lean/CollatzLab/ExplicitRigid.lean) | 1,158 | 100 | 32 (`32` + `0`) | Pinsker, max-atom bound, Fannes–Audenaert, `explicit_rigid`, `explicit_uniform_rigid` |
| [ExplicitPhaseGap.lean](lean/CollatzLab/ExplicitPhaseGap.lean) | 489 | 99 | 24 (`17` + `7`; `3` zero-ax) | `wordCode_swap`, bounded Bézout, `explicit_phase_gap` (`exp(-1/(4·162^d))`) |
| [ExplicitUniform.lean](lean/CollatzLab/ExplicitUniform.lean) | 2,164 | 99 | 166 (`155` + `11`) | $q=2$ Gibbs/score/projection bridge; invokes `explicit_uniform_rigid` → closed-form `uniformNoiseConst` |
| [ExplicitNoRate.lean](lean/CollatzLab/ExplicitNoRate.lean) | 1,329 | 100 | 67 (`64` + `3`; `1` zero-ax) | `Filter.atTop`-free `noRateThreshold`, `explicit_rate_drop_from_pace`, `collision_bound_via_single_sInf`, `open_induction_rate_barrier`, `explicit_metastable_rateStep_stabilization` |
| **Total** | **6,298** | **100** | **355 (`324` + `31`)** | 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide` |

## C++17 Numerical Audits (`scripts/`, `~7.88 × 10^8` total)

| Suite | Scale | Time (s) | Key verified metrics |
|---|---|---:|---|
| [route_b_cprime_exact.cpp](scripts/route_b_cprime_exact.cpp) | `387,420,488` unit classes (`k=0..17`) | `0.354` | `k=10` anchor exact (`9, 32, 2·4^10`); `min c_k = 0.421875`, `max C_k = 1.898438` |
| [route_b_collision_probe.cpp](scripts/route_b_collision_probe.cpp) | `10^8` odd + exact DP (to `5.66×10^10` words) | `18.457` | `max_dp_err = 5.13e-13`, `max_sparse_err = 2.61e-12`; falsified low-ratio B2 drop-in |
| [route_b2_explicit_const_verify.cpp](scripts/route_b2_explicit_const_verify.cpp) | `100,350,764` samples | `10.331` | `pinsker/fannes/atom/rigid/pg/swap_viol = 0` |
| [route_b3_norate_verify.cpp](scripts/route_b3_norate_verify.cpp) | `100,000,000` samples | `1.447` | `struct/barrier/norate_ineq_viol = 0`, `endpoints_ok = true` |
| [route_b4_uniform_verify.cpp](scripts/route_b4_uniform_verify.cpp) | `100,000,000` samples | `8.102` | `max_gibbs_err = 5.557e-18`, `max_drop_excess = 1.301e-18`, `viol = 0` |
| [route_b5_metastability_verify.cpp](scripts/route_b5_metastability_verify.cpp) | `100,000,000` samples | `4.194` | `max_k = 141`, `plateau_hits = 30,000,000`, `viol = 0`, `ovf = 0` |

## Reproduce

```bash
# 1. Verify archived bundle checksums
sha256sum -c SHA256SUMS.txt

# 2. Build all 5 Lean 4 modules & run unmodified 355-theorem axiom audit
cd lean
lake exe cache get   # optional prebuilt Mathlib oleans (locked by lake-manifest.json)
lake build
lake env lean verify_route_b_axioms.lean

# 3. Recompile paper PDF
cd ../paper
tectonic route_b_cprime_explicit.tex
```

## License & Provenance

Licensed under the [Apache License 2.0](LICENSE) (code) and CC BY 4.0 (paper). Please see [CITATION.cff](CITATION.cff) for citation metadata.
