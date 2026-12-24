# Quantitative Constructivization of Pruned Inverse-Tree Collision Bounds and Barriers in Lean 4

Lean 4.36.0 formalization (**5 modules, 6,078 lines, 343 public theorems/lemmas, zero `sorry`, zero `native_decide`, zero custom axioms**), 7-page self-contained paper PDF, and five multi-threaded C++17 audits (`~6.88 × 10^8` total samples/classes/words, `0` overflows, `0` violations) constructivizing the finite-group collision-bound core of [`singletaps/collatz-inverse-tree-growth`](https://github.com/singletaps/collatz-inverse-tree-growth) (commit `abebb367e66a9bc160b644778bf053689e194212`).

- **Paper PDF (7 pages, Tectonic 0 warnings):** [paper/route_b_cprime_explicit.pdf](paper/route_b_cprime_explicit.pdf)
- **Self-contained LaTeX source & arXiv checklist:** [paper/route_b_cprime_explicit.tex](paper/route_b_cprime_explicit.tex) · [paper/ARXIV_CHECKLIST.md](paper/ARXIV_CHECKLIST.md)
- **Release `v1.0.0` (review bundle zip + PDF + checksums):** [`releases/tag/v1.0.0`](https://github.com/aaddbda/collatz-cprime-explicit-lean/releases/tag/v1.0.0)
- **Review & Stage 0 audit docs:** [REVIEW_README.md](REVIEW_README.md) · [docs/ROUTE_B_STAGE0_AUDIT.md](docs/ROUTE_B_STAGE0_AUDIT.md)
- **Author:** Wangchaohong Ke (East China University of Science and Technology, `kewangchaohong@gmail.com`)

## Academic Boundary Statement

1. **Zero forward Collatz density claim.** All theorems concern pruned inverse-tree branch counts on $\mathbb{Z}$, finite-group collision energies, quantitative information theory, and proof-mining barriers. Unconditional odd and full-$\mathbb{N}$ stopping-time density increments for standard $3x+1$ are **`0`**.
2. **Exact remaining non-constructive locus.** The entire collision-bound pipeline forms a strictly acyclic linear DAG (`InverseTreeCollision → ExplicitRigid → ExplicitUniform → ExplicitNoRate`, plus standalone `ExplicitPhaseGap`) with **zero `IsCompact`**, **zero `Filter.atTop`**, and **zero external `hnoise` assumptions**. Exactly **one** `sInf Rates` open-induction step remains (`collision_bound_via_single_sInf`), plus downstream `RawStrips → GroupRecovery → OneInput → CPrime` wiring.
3. **Computable vs. tight numerical constants.** `uniformRigidConst K α` and `explicitPhaseGapConst d = 1 / (4 · 162^d)` are primitive-recursively computable; at upstream `RawSettings.lean` parameters ($d = 2^{60}, k = 48$) they are numerically tiny/astronomical, distinct from the tight empirical ratios $c_k \in [0.421875, 0.507]$ and $C_k \in [1.742, 1.898]$ observed for $k \le 17$.
4. **Barrier scope.** `open_induction_rate_barrier` refutes **naive single-point one-step iteration**; it does *not* satisfy the stronger full-modulus rule used in `collision_bound_via_single_sInf` (extracting explicit witnesses there requires higher-order bar recursion or Tao-style finitary metastability).
5. **Pure standard axioms.** All **343/343 public declarations** (`313` bare + `30` attribute-prefixed; `3` zero-axiom) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.

## Lean 4 Module Catalog (`lean/CollatzLab/`, Lean v4.36.0 / Mathlib v4.36.0)

| Module | Lines | Max len | Theorems (`bare` + `attr`) | Highlights |
|---|---:|---:|---:|---|
| [InverseTreeCollision.lean](lean/CollatzLab/InverseTreeCollision.lean) | 1,158 | 99 | 66 (`56` + `10`) | `Ring3 m`, `CollisionBlock`, `moment2_joinBlock_eq_inner_product`, `explicit_strict_rate`, `prunedLeaves_unit_period_sum` (`= 2·4^k`) |
| [ExplicitRigid.lean](lean/CollatzLab/ExplicitRigid.lean) | 1,158 | 100 | 32 (`32` + `0`) | Pinsker, max-atom bound, Fannes–Audenaert, `explicit_rigid`, `explicit_uniform_rigid` |
| [ExplicitPhaseGap.lean](lean/CollatzLab/ExplicitPhaseGap.lean) | 489 | 99 | 24 (`17` + `7`; `3` zero-ax) | `wordCode_swap`, bounded Bézout, `explicit_phase_gap` (`exp(-1/(4·162^d))`) |
| [ExplicitUniform.lean](lean/CollatzLab/ExplicitUniform.lean) | 2,164 | 99 | 166 (`155` + `11`) | $q=2$ Gibbs/score/projection bridge; invokes `explicit_uniform_rigid` → closed-form `uniformNoiseConst` |
| [ExplicitNoRate.lean](lean/CollatzLab/ExplicitNoRate.lean) | 1,109 | 100 | 55 (`53` + `2`) | `Filter.atTop`-free `noRateThreshold`, `explicit_rate_drop_from_pace`, `collision_bound_via_single_sInf`, `open_induction_rate_barrier` |
| **Total** | **6,078** | **100** | **343 (`313` + `30`)** | 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide` |

## C++17 Numerical Audits (`scripts/`, `~6.88 × 10^8` total)

| Suite | Scale | Time (s) | Key verified metrics |
|---|---|---:|---|
| [route_b_cprime_exact.cpp](scripts/route_b_cprime_exact.cpp) | `387,420,488` unit classes (`k=0..17`) | `0.354` | `k=10` anchor exact (`9, 32, 2·4^10`); `min c_k = 0.421875`, `max C_k = 1.898438` |
| [route_b_collision_probe.cpp](scripts/route_b_collision_probe.cpp) | `10^8` odd + exact DP (to `5.66×10^10` words) | `18.457` | `max_dp_err = 5.13e-13`, `max_sparse_err = 2.61e-12`; falsified low-ratio B2 drop-in |
| [route_b2_explicit_const_verify.cpp](scripts/route_b2_explicit_const_verify.cpp) | `100,350,764` samples | `10.331` | `pinsker/fannes/atom/rigid/pg/swap_viol = 0` |
| [route_b3_norate_verify.cpp](scripts/route_b3_norate_verify.cpp) | `100,000,000` samples | `1.447` | `struct/barrier/norate_ineq_viol = 0`, `endpoints_ok = true` |
| [route_b4_uniform_verify.cpp](scripts/route_b4_uniform_verify.cpp) | `100,000,000` samples | `8.102` | `max_gibbs_err = 5.557e-18`, `max_drop_excess = 1.301e-18`, `viol = 0` |

## Reproduce

```bash
# 1. Verify archived bundle checksums (26/26)
sha256sum -c SHA256SUMS.txt

# 2. Build all 5 Lean 4 modules & run unmodified 343-theorem axiom audit
cd lean
lake exe cache get   # optional prebuilt Mathlib oleans (locked by lake-manifest.json)
lake build
lake env lean verify_route_b_axioms.lean

# 3. Recompile paper PDF
cd ../paper
tectonic route_b_cprime_explicit.tex
```

## License & Provenance

Licensed under the [Apache License 2.0](LICENSE). Please see [CITATION.cff](CITATION.cff) for citation metadata.
