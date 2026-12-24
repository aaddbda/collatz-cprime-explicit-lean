# Draft Issue / Note for `singletaps/collatz-inverse-tree-growth`

**Title**: Explicit closed-form replacements for `IsCompact.exists_isMinOn` (`CollisionRigid`) and `IsCompact.exists_isMaxOn` (`RawPhaseGap`)

Hi! Thank you for open-sourcing `collatz-inverse-tree-growth` — it is a very clean formalization of Applegate–Lagarias `C'` on `ℤ`.

While auditing commit `abebb367e66a9bc160b644778bf053689e194212` for constructivity in Lean 4.36, we built a small self-contained companion library ([`aaddbda/collatz-cprime-explicit-lean`](https://github.com/aaddbda/collatz-cprime-explicit-lean), `v1.1.0`, 355 theorems, Apache 2.0, zero `sorry` / zero non-standard axioms) that may be useful as a reference if you ever decide to replace the two compactness steps:

1. **`lean/CollatzLab/ExplicitRigid.lean`** (replaces `CollisionRigid.lean:94` / `CollisionScore.lean:16`): explicit Pinsker + max-atom entropy + Fannes–Audenaert continuity + fiber-averaged shift argument yielding closed-form
   `uniformRigidConst K α = (4 · 3^K · (3 + K log 3)^4 / α^2)^2`.
2. **`lean/CollatzLab/ExplicitPhaseGap.lean`** (replaces `RawPhaseGap.lean:19`): exact swap identities + bounded-coefficient Bézout witnesses yielding `letterModulus d j x ≤ exp(-1 / (4 · 162^d))` for all `0 < j < d` and `1/(2·3^d) ≤ |x| ≤ 1/2`.
3. **`lean/CollatzLab/ExplicitUniform.lean` + `lean/CollatzLab/ExplicitNoRate.lean`**: replaces `exists_nat_gt` / `Filter.atTop` across `CollisionUniform`..`CollisionNoRate`, isolates the unique remaining `sInf Rates` step in `CollisionTheorem.lean`, proves a single-point iteration barrier, and derives a zero-`sInf` Tao-style finitary metastability theorem.

All constants are theoretically primitive-recursive/computable (not numerically tight at `d = 2^60`). Happy to share links or collaborate if helpful!
