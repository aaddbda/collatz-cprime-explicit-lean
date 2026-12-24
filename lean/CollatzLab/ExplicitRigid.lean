/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.InverseTreeCollision
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Explicit Quantitative Rigidity Without Compactness (Route B Stage 2)

Replaces the non-constructive `IsCompact.exists_isMinOn` argument in `singletaps`'s
`CollisionRigid.lean` / `CollisionScore.lean` with a **fully explicit closed-form constant**:

- `pinsker_l1_sq_le_two_kl`: `‖p - q‖₁² ≤ 2 * D_KL(p ‖ q)` via elementary derivative-based
  `binary_pinsker` and `log_sum_ineq`.
- `shannonEnt_le_of_atom`: `H(p) ≤ (3 + log |α|) * √(1 - p r)`.
- `shannonEnt_sub_le_fannes`: `H(q) - H(p) ≤ d * log |α| + 3 * √d` (`d = ‖p - q‖₁ / 2`) via
  convex decomposition (zero derivatives).
- `explicit_rigid` and `explicit_uniform_rigid`: explicit closed-form `rigidConst D k α` and
  `uniformRigidConst K α` eliminating all compactness arguments.

Boundary note: Unconditional forward Collatz odd and full-`ℕ` density increments are `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace CollatzLab.ExplicitRigid

open Finset Real CollatzLab.InverseTreeCollision

/-! ## Section 1: Shannon Entropy, KL Divergence & Log-Sum Inequality -/

/-- Shannon entropy `H(μ) = ∑ x, -(μ x * log (μ x))` (in nats; `0 * log 0 = 0`). -/
noncomputable def shannonEnt {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ x, -(μ x * Real.log (μ x))

theorem shannonEnt_nonneg {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsProbLaw μ) :
    0 ≤ shannonEnt μ := by
  apply sum_nonneg
  intro x _
  by_cases hx : μ x = 0
  · simp [hx]
  · have hpos : 0 < μ x := lt_of_le_of_ne (hμ.nonneg x) (Ne.symm hx)
    have hlog : Real.log (μ x) ≤ 0 := Real.log_nonpos hpos.le (hμ.le_one x)
    nlinarith only [hpos, hlog]

/-- Absolute continuity / domination: `q x = 0 → p x = 0`. -/
def Dominated {α : Type*} (p q : α → ℝ) : Prop :=
  ∀ x, q x = 0 → p x = 0

/-- Kullback–Leibler divergence `D_KL(p ‖ q) = ∑ x, p x * log (p x / q x)`. -/
noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

/-- Gibbs' inequality: `D_KL(p ‖ q) ≥ 0` for probability laws with `Dominated p q`. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbLaw p) (hq : IsProbLaw q) (hdom : Dominated p q) :
    0 ≤ klDiv p q := by
  have hterm : ∀ x : α, p x - q x ≤ p x * Real.log (p x / q x) := by
    intro x
    by_cases hpx : p x = 0
    · simp [hpx, hq.nonneg x]
    · have hppos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
      have hqx : q x ≠ 0 := fun hz => hpx (hdom x hz)
      have hqpos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm hqx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hppos)
      rw [Real.log_div hqpos.ne' hppos.ne', ← neg_sub (Real.log (p x)) (Real.log (q x))] at hlog
      have hneg : 1 - q x / p x ≤ Real.log (p x / q x) := by
        rw [Real.log_div hppos.ne' hqpos.ne']
        linarith only [hlog]
      have hmul := mul_le_mul_of_nonneg_left hneg hppos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hppos.ne'] at hmul
      exact hmul
  calc (0 : ℝ) = ∑ x, (p x - q x) := by
        rw [sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
    _ ≤ ∑ x, p x * Real.log (p x / q x) := sum_le_sum fun x _ => hterm x

theorem shannonEnt_le_log_card {α : Type*} [Fintype α] [Nonempty α] {μ : α → ℝ}
    (hμ : IsProbLaw μ) : shannonEnt μ ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹
  have hu : IsProbLaw u := ⟨fun _ => by positivity, by simp [u, hcard.ne']⟩
  have hdom : Dominated μ u := fun x hx => by
    exfalso; exact (inv_ne_zero hcard.ne') hx
  have hkl := klDiv_nonneg hμ hu hdom
  have hrel : klDiv μ u = Real.log (Fintype.card α : ℝ) - shannonEnt μ := by
    unfold klDiv shannonEnt
    have hsum : ∑ x, μ x * Real.log (μ x / u x) =
        ∑ x, (μ x * Real.log (μ x) + μ x * Real.log (Fintype.card α : ℝ)) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : μ x = 0
      · simp [hx]
      · simp only [u, div_inv_eq_mul]
        rw [Real.log_mul hx hcard.ne']
        ring
    rw [hsum, sum_add_distrib, ← sum_mul, hμ.sum_eq_one, one_mul]
    rw [show ∑ x, -(μ x * Real.log (μ x)) = -∑ x, μ x * Real.log (μ x) from sum_neg_distrib _]
    ring
  linarith only [hkl, hrel]

/-- Log-sum inequality on an arbitrary finite index set `S`. -/
theorem log_sum_ineq {α : Type*} (S : Finset α) {a b : α → ℝ}
    (ha : ∀ x ∈ S, 0 ≤ a x) (hb : ∀ x ∈ S, 0 ≤ b x)
    (hdom : ∀ x ∈ S, b x = 0 → a x = 0) :
    (∑ x ∈ S, a x) * Real.log ((∑ x ∈ S, a x) / (∑ x ∈ S, b x)) ≤
      ∑ x ∈ S, a x * Real.log (a x / b x) := by
  set A := ∑ x ∈ S, a x
  set B := ∑ x ∈ S, b x
  have hA_nn : 0 ≤ A := sum_nonneg ha
  have hB_nn : 0 ≤ B := sum_nonneg hb
  by_cases hA0 : A = 0
  · have hall : ∀ x ∈ S, a x = 0 := (sum_eq_zero_iff_of_nonneg ha).mp hA0
    rw [hA0, zero_mul]
    have hrhs : ∑ x ∈ S, a x * Real.log (a x / b x) = 0 :=
      sum_eq_zero fun x hx => by simp [hall x hx]
    rw [hrhs]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hB_pos : 0 < B := by
      refine lt_of_le_of_ne hB_nn (Ne.symm fun hB0 => hA0 ?_)
      have hbz := (sum_eq_zero_iff_of_nonneg hb).mp hB0
      exact sum_eq_zero fun x hx => hdom x hx (hbz x hx)
    have hpt : ∀ x ∈ S,
        a x * Real.log (A / B) + (a x - b x * (A / B)) ≤ a x * Real.log (a x / b x) := by
      intro x hx
      by_cases hax : a x = 0
      · simp only [hax, zero_mul, zero_sub]
        have : 0 ≤ b x * (A / B) := mul_nonneg (hb x hx) (div_pos hA_pos hB_pos).le
        linarith only [this]
      · have hapos : 0 < a x := lt_of_le_of_ne (ha x hx) (Ne.symm hax)
        have hbx : b x ≠ 0 := fun hz => hax (hdom x hx hz)
        have hbpos : 0 < b x := lt_of_le_of_ne (hb x hx) (Ne.symm hbx)
        have hlog := Real.log_le_sub_one_of_pos
          (div_pos (mul_pos hbpos hA_pos) (mul_pos hapos hB_pos))
        have heq : Real.log (b x * A / (a x * B)) =
            Real.log (A / B) - Real.log (a x / b x) := by
          rw [Real.log_div (mul_pos hbpos hA_pos).ne' (mul_pos hapos hB_pos).ne',
            Real.log_mul hbpos.ne' hA_pos.ne', Real.log_mul hapos.ne' hB_pos.ne',
            Real.log_div hA_pos.ne' hB_pos.ne', Real.log_div hapos.ne' hbpos.ne']
          ring
        rw [heq] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
        have hsimp : a x * (b x * A / (a x * B) - 1) = b x * (A / B) - a x := by
          field_simp
        rw [hsimp] at hmul
        linarith only [hmul]
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← sum_mul] at hsum
    have hcancel : A - B * (A / B) = 0 := by
      rw [mul_div_cancel₀ _ hB_pos.ne', sub_self]
    linarith only [hsum, hcancel]

/-! ## Section 2: Explicit Pinsker's Inequality -/

/-- `L¹` distance `∑ x, |p x - q x|` (twice total variation distance). -/
noncomputable def l1Dist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x, |p x - q x|

theorem l1Dist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ l1Dist p q :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem l1Dist_comm {α : Type*} [Fintype α] (p q : α → ℝ) : l1Dist p q = l1Dist q p :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem l1Dist_le_two {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbLaw p) (hq : IsProbLaw q) : l1Dist p q ≤ 2 := by
  calc l1Dist p q = ∑ x, |p x - q x| := rfl
    _ ≤ ∑ x, (p x + q x) := sum_le_sum fun x _ => by
        rw [abs_le]; constructor <;> linarith only [hp.nonneg x, hq.nonneg x]
    _ = (∑ x, p x) + ∑ x, q x := sum_add_distrib
    _ = 2 := by rw [hp.sum_eq_one, hq.sum_eq_one]; norm_num

/-- Binary Pinsker inequality: `2(a - b)² ≤ d_KL(Bern(a) ‖ Bern(b))` for `b ≤ a`. -/
theorem binary_pinsker {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (_hb1 : b ≤ 1) (hba : b ≤ a)
    (hb0' : b = 0 → a = 0) (hb1' : b = 1 → a = 1) :
    2 * (a - b) ^ 2 ≤ a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) := by
  by_cases heq : b = a
  · subst heq; simp
  have hlt : b < a := lt_of_le_of_ne hba heq
  have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm fun hz => by
    have ha0' : a = 0 := hb0' hz
    linarith only [ha0', hz, hlt])
  have ha_pos : 0 < a := hb_pos.trans hlt
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have h1b_pos : 0 < 1 - b := by linarith only [hlt, h1a_nn]
  by_cases ha_one : a = 1
  · subst ha_one
    simp only [sub_self, zero_mul, add_zero, one_mul, one_div, Real.log_inv]
    let f : ℝ → ℝ := fun t => -Real.log t - 2 * (1 - t) ^ 2
    have hderiv : ∀ t ∈ Set.Icc b 1, HasDerivAt f (-(1 / t) + 4 * (1 - t)) t := by
      intro t ht
      have ht0 : t ≠ 0 := (hb_pos.trans_le ht.1).ne'
      have h1 : HasDerivAt (fun s => -Real.log s) (-(1 / t)) t := by
        exact ((Real.hasDerivAt_log ht0).neg).congr_deriv (by simp [one_div])
      have h2 : HasDerivAt (fun s => 2 * (1 - s) ^ 2) (-4 * (1 - t)) t := by
        have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        simpa [pow_one] using (hlin.pow 2).const_mul (2 : ℝ) |>.congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hanti : AntitoneOn f (Set.Icc b 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc b 1)
      · exact (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      · exact (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      · intro t ht
        have hmem := interior_subset ht
        have htpos : 0 < t := hb_pos.trans_le hmem.1
        rw [(hderiv t hmem).deriv]
        have hsq : 4 * t * (1 - t) ≤ 1 := by nlinarith only [sq_nonneg (2 * t - 1)]
        have : 4 * (1 - t) ≤ 1 / t := (le_div_iff₀ htpos).mpr (by linarith only [hsq])
        linarith only [this]
    have hle := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    simp only [f, Real.log_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, neg_zero] at hle
    linarith only [hle]
  · have h1a_pos : 0 < 1 - a := lt_of_le_of_ne h1a_nn (Ne.symm fun hz => ha_one (by linarith))
    let g : ℝ → ℝ := fun t =>
      a * (Real.log a - Real.log t) + (1 - a) * (Real.log (1 - a) - Real.log (1 - t)) -
        2 * (a - t) ^ 2
    have hderiv : ∀ t ∈ Set.Icc b a,
        HasDerivAt g (-(a / t) + (1 - a) / (1 - t) + 4 * (a - t)) t := by
      intro t ht
      have htpos : 0 < t := hb_pos.trans_le ht.1
      have h1tpos : 0 < 1 - t := by linarith only [ht.2, h1a_pos]
      have h1 : HasDerivAt (fun s => a * (Real.log a - Real.log s)) (-(a / t)) t := by
        have hd := ((Real.hasDerivAt_log htpos.ne').const_sub (Real.log a)).const_mul a
        exact hd.congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => (1 - a) * (Real.log (1 - a) - Real.log (1 - s)))
          ((1 - a) / (1 - t)) t := by
        have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        have hlog := (Real.hasDerivAt_log h1tpos.ne').comp t hlin
        have hd := (hlog.const_sub (Real.log (1 - a))).const_mul (1 - a)
        exact hd.congr_deriv (by field_simp)
      have h3 : HasDerivAt (fun s => 2 * (a - s) ^ 2) (-4 * (a - t)) t := by
        have hlin : HasDerivAt (fun s : ℝ => a - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub a
        exact ((hlin.pow 2).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact ((h1.add h2).sub h3).congr_deriv (by ring)
    have hanti : AntitoneOn g (Set.Icc b a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc b a)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem := interior_subset ht
        have htpos : 0 < t := hb_pos.trans_le hmem.1
        have h1tpos : 0 < 1 - t := by linarith only [hmem.2, h1a_pos]
        rw [(hderiv t hmem).deriv]
        have hfrac : -(a / t) + (1 - a) / (1 - t) = -((a - t) / (t * (1 - t))) := by
          field_simp; ring
        have hsq : 4 * (t * (1 - t)) ≤ 1 := by nlinarith only [sq_nonneg (2 * t - 1)]
        have hrat : 4 ≤ 1 / (t * (1 - t)) :=
          (le_div_iff₀ (mul_pos htpos h1tpos)).mpr (by linarith only [hsq])
        have hmult := mul_le_mul_of_nonneg_left hrat (sub_nonneg.mpr hmem.2)
        rw [hfrac]
        rw [mul_one_div] at hmult
        linarith only [hmult]
    have hle := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    have hga : g a = 0 := by simp [g]
    rw [hga] at hle
    have hgb : g b = a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b)) -
        2 * (a - b) ^ 2 := by
      simp only [g]
      rw [Real.log_div ha_pos.ne' hb_pos.ne', Real.log_div h1a_pos.ne' h1b_pos.ne']
    rw [hgb] at hle
    linarith only [hle]

/-- **Explicit Pinsker's Inequality**: `‖p - q‖₁² ≤ 2 * D_KL(p ‖ q)`. -/
theorem pinsker_l1_sq_le_two_kl {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbLaw p) (hq : IsProbLaw q) (hdom : Dominated p q) :
    (l1Dist p q) ^ 2 ≤ 2 * klDiv p q := by
  classical
  let A : Finset α := univ.filter fun x => q x ≤ p x
  let B : Finset α := Aᶜ
  set a := ∑ x ∈ A, p x
  set b := ∑ x ∈ A, q x
  have hAc_p : ∑ x ∈ B, p x = 1 - a := by
    have := sum_add_sum_compl A p; rw [hp.sum_eq_one] at this; linarith only [this]
  have hAc_q : ∑ x ∈ B, q x = 1 - b := by
    have := sum_add_sum_compl A q; rw [hq.sum_eq_one] at this; linarith only [this]
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => hp.nonneg x
  have hb0 : 0 ≤ b := sum_nonneg fun x _ => hq.nonneg x
  have ha1 : a ≤ 1 := by linarith only [sum_nonneg (s := B) fun x _ => hp.nonneg x, hAc_p]
  have hb1 : b ≤ 1 := by linarith only [sum_nonneg (s := B) fun x _ => hq.nonneg x, hAc_q]
  have hba : b ≤ a := sum_le_sum fun x hx => (mem_filter.mp hx).2
  have hb0' : b = 0 → a = 0 := fun hz => by
    have hqz := (sum_eq_zero_iff_of_nonneg (fun x _ => hq.nonneg x)).mp hz
    exact sum_eq_zero fun x hx => hdom x (hqz x hx)
  have hb1' : b = 1 → a = 1 := fun hz => by
    have hB0 : ∑ x ∈ B, q x = 0 := by linarith only [hAc_q, hz]
    have hqz := (sum_eq_zero_iff_of_nonneg (fun x _ => hq.nonneg x)).mp hB0
    have hp0 : ∑ x ∈ B, p x = 0 := sum_eq_zero fun x hx => hdom x (hqz x hx)
    linarith only [hAc_p, hp0]
  have hl1 : l1Dist p q = 2 * (a - b) := by
    have hsplit : l1Dist p q = (∑ x ∈ A, |p x - q x|) + ∑ x ∈ B, |p x - q x| := by
      unfold l1Dist; exact (sum_add_sum_compl A _).symm
    have h1 : ∑ x ∈ A, |p x - q x| = a - b := by
      calc ∑ x ∈ A, |p x - q x| = ∑ x ∈ A, (p x - q x) :=
            sum_congr rfl fun x hx => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp hx).2)
        _ = a - b := sum_sub_distrib ..
    have h2 : ∑ x ∈ B, |p x - q x| = (1 - b) - (1 - a) := by
      calc ∑ x ∈ B, |p x - q x| = ∑ x ∈ B, (q x - p x) :=
            sum_congr rfl fun x hx => by
              have hlt : p x < q x := by
                have := (mem_compl.mp hx)
                simp only [A, mem_filter, mem_univ, true_and, not_le] at this
                exact this
              rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
        _ = (∑ x ∈ B, q x) - ∑ x ∈ B, p x := sum_sub_distrib ..
        _ = (1 - b) - (1 - a) := by rw [hAc_q, hAc_p]
    rw [hsplit, h1, h2]; ring
  have hlsA := log_sum_ineq A (fun x _ => hp.nonneg x) (fun x _ => hq.nonneg x)
    (fun x _ => hdom x)
  have hlsB := log_sum_ineq B (fun x _ => hp.nonneg x) (fun x _ => hq.nonneg x)
    (fun x _ => hdom x)
  rw [hAc_p, hAc_q] at hlsB
  have hkl_split : klDiv p q =
      (∑ x ∈ A, p x * Real.log (p x / q x)) + ∑ x ∈ B, p x * Real.log (p x / q x) := by
    unfold klDiv; exact (sum_add_sum_compl A _).symm
  have hbp := binary_pinsker ha0 ha1 hb0 hb1 hba hb0' hb1'
  rw [hl1, hkl_split]
  nlinarith only [hlsA, hlsB, hbp]

/-! ## Section 3: Max-Atom Bound & Sharp Fannes–Audenaert Continuity -/

theorem binaryEnt_le_three_sqrt {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    -(d * Real.log d) - (1 - d) * Real.log (1 - d) ≤ 3 * Real.sqrt d := by
  have h1 : -(d * Real.log d) ≤ 2 * Real.sqrt d := by
    by_cases hdz : d = 0
    · simp [hdz]
    · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdz)
      have hspos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
      have hsle : Real.sqrt d ≤ 1 := by
        simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hd1
      have hlog : Real.log (1 / Real.sqrt d) ≤ 1 / Real.sqrt d - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos hspos)
      have hsq : d = (Real.sqrt d) ^ 2 := (Real.sq_sqrt hd0).symm
      have hrew : -(d * Real.log d) = 2 * d * Real.log (1 / Real.sqrt d) := by
        rw [one_div, Real.log_inv]
        have hlg : Real.log d = 2 * Real.log (Real.sqrt d) := by
          conv_lhs => rw [hsq]
          rw [Real.log_pow]; push_cast; ring
        rw [hlg]; ring
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * d)
      have hsimp : 2 * d * (1 / Real.sqrt d - 1) = 2 * Real.sqrt d * (1 - Real.sqrt d) := by
        have hsd : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd0).symm
        calc 2 * d * (1 / Real.sqrt d - 1)
            = 2 * (Real.sqrt d * Real.sqrt d) * (1 / Real.sqrt d - 1) := by rw [← hsd]
          _ = 2 * Real.sqrt d * (1 - Real.sqrt d) := by field_simp
      rw [hrew]
      have hsq' : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd0).symm
      rw [hsimp] at hmul
      nlinarith only [hmul, hsq', hspos, hsle, Real.sqrt_nonneg d]
  have h2 : -((1 - d) * Real.log (1 - d)) ≤ Real.sqrt d := by
    by_cases hd_one : d = 1
    · simp [hd_one]
    · have h1d_pos : 0 < 1 - d := lt_of_le_of_ne (sub_nonneg.mpr hd1)
        (Ne.symm fun hz => hd_one (by linarith))
      have hlog := Real.log_le_sub_one_of_pos (div_pos one_pos h1d_pos)
      rw [one_div, Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h1d_pos.le
      rw [mul_sub, mul_inv_cancel₀ h1d_pos.ne', mul_one] at hmul
      have hds : d ≤ Real.sqrt d := by
        have hsle : Real.sqrt d ≤ 1 := by
          simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hd1
        have hsd : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd0).symm
        nlinarith only [hsd, hsle, Real.sqrt_nonneg d]
      linarith only [hmul, hds]
  linarith only [h1, h2]

/-- **Max-Atom Entropy Bound**: if atom `r` carries mass `1 - η`, then
`H(p) ≤ (3 + log |α|) * √η`. -/
theorem shannonEnt_le_of_atom {α : Type*} [Fintype α] [Nonempty α]
    {p : α → ℝ} (hp : IsProbLaw p) (r : α) :
    shannonEnt p ≤ (3 + Real.log (Fintype.card α : ℝ)) * Real.sqrt (1 - p r) := by
  classical
  set d := 1 - p r
  have hd0 : 0 ≤ d := sub_nonneg.mpr (hp.le_one r)
  have hd1 : d ≤ 1 := by linarith only [hp.nonneg r]
  by_cases hdz : d = 0
  · have hpr : p r = 1 := by linarith only [hdz]
    have hrest : ∀ x ≠ r, p x = 0 := by
      intro x hx
      have hsum : p r + ∑ y ∈ univ.erase r, p y = 1 := by
        rw [add_sum_erase _ _ (mem_univ r)]; exact hp.sum_eq_one
      have h0 : ∑ y ∈ univ.erase r, p y = 0 := by linarith only [hsum, hpr]
      exact (sum_eq_zero_iff_of_nonneg (fun y _ => hp.nonneg y)).mp h0 x
        (mem_erase.mpr ⟨hx, mem_univ x⟩)
    have hH0 : shannonEnt p = 0 := by
      unfold shannonEnt
      rw [← add_sum_erase _ _ (mem_univ r), hpr, Real.log_one, mul_zero, neg_zero, zero_add]
      exact sum_eq_zero fun x hx => by simp [hrest x (mem_erase.mp hx).1]
    rw [hH0, hdz, Real.sqrt_zero, mul_zero]
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdz)
    let u : α → ℝ := fun x => if x = r then 0 else p x / d
    have hu_sum : ∑ x, u x = 1 := by
      have : ∑ x ∈ univ.erase r, p x = d := by
        have h := add_sum_erase univ p (mem_univ r)
        rw [hp.sum_eq_one] at h; linarith only [h]
      rw [← add_sum_erase univ u (mem_univ r)]
      simp only [u, ite_true, zero_add]
      calc ∑ x ∈ univ.erase r, (if x = r then 0 else p x / d)
          = ∑ x ∈ univ.erase r, p x / d :=
            sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
        _ = (∑ x ∈ univ.erase r, p x) / d := (sum_div ..).symm
        _ = 1 := by rw [this, div_self hdpos.ne']
    have hu : IsProbLaw u := ⟨fun x => by
      dsimp only [u]; split_ifs
      · exact le_rfl
      · exact div_nonneg (hp.nonneg x) hdpos.le, hu_sum⟩
    have hdecomp : shannonEnt p =
        (-(d * Real.log d) - (1 - d) * Real.log (1 - d)) + d * shannonEnt u := by
      unfold shannonEnt
      rw [← add_sum_erase univ _ (mem_univ r), ← add_sum_erase univ _ (mem_univ r)]
      have hpr_eq : p r = 1 - d := by dsimp only [d]; ring
      rw [hpr_eq]
      have hterm : ∑ x ∈ univ.erase r, -(p x * Real.log (p x)) =
          -(d * Real.log d) +
            d * ∑ x ∈ univ.erase r, -((p x / d) * Real.log (p x / d)) := by
        have hsum_er : ∑ x ∈ univ.erase r, p x = d := by
          have h := add_sum_erase univ p (mem_univ r)
          rw [hp.sum_eq_one] at h; linarith only [h]
        have hsplit : ∑ x ∈ univ.erase r, -(p x * Real.log (p x)) =
            ∑ x ∈ univ.erase r, (-(p x * Real.log d) + d * -((p x / d) * Real.log (p x / d))) := by
          apply sum_congr rfl
          intro x _
          by_cases hx : p x = 0
          · simp [hx]
          · have hxpos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hx)
            rw [Real.log_div hxpos.ne' hdpos.ne']
            field_simp; ring
        rw [hsplit, sum_add_distrib, sum_neg_distrib, ← sum_mul, hsum_er, ← mul_sum]
      have huer : ∑ x ∈ univ.erase r, -(u x * Real.log (u x)) =
          ∑ x ∈ univ.erase r, -((p x / d) * Real.log (p x / d)) :=
        sum_congr rfl fun x hx => by simp [u, (mem_erase.mp hx).1]
      rw [hterm, huer]; simp [u]; ring
    have hbin := binaryEnt_le_three_sqrt hd0 hd1
    have hu_le := shannonEnt_le_log_card hu
    have hds : d ≤ Real.sqrt d := by
      have hsle : Real.sqrt d ≤ 1 := by
        simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hd1
      have hsd : d = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd0).symm
      nlinarith only [hsd, hsle, Real.sqrt_nonneg d]
    have hlog_nn : 0 ≤ Real.log (Fintype.card α : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := α)))
    rw [hdecomp]
    nlinarith only [hbin, hu_le, hds, hdpos, hlog_nn]

/-- **Sharp Fannes–Audenaert Entropy Continuity** (pure convex decomposition, zero derivatives):
for `d = ‖p - q‖₁ / 2`, `H(q) - H(p) ≤ d * log |α| + 3 * √d`. -/
theorem shannonEnt_sub_le_fannes {α : Type*} [Fintype α] [Nonempty α] {p q : α → ℝ}
    (hp : IsProbLaw p) (hq : IsProbLaw q) :
    shannonEnt q - shannonEnt p ≤
      (l1Dist p q / 2) * Real.log (Fintype.card α : ℝ) + 3 * Real.sqrt (l1Dist p q / 2) := by
  set d := l1Dist p q / 2
  have hd0 : 0 ≤ d := div_nonneg (l1Dist_nonneg p q) (by norm_num)
  have hd1 : d ≤ 1 := by
    have h2 : l1Dist p q ≤ 2 := l1Dist_le_two hp hq
    dsimp only [d]; linarith only [h2]
  by_cases hdz : d = 0
  · have hl10 : l1Dist p q = 0 := by dsimp only [d] at hdz; linarith only [hdz]
    have hpeq : ∀ x, p x = q x := fun x => by
      have := (sum_eq_zero_iff_of_nonneg (fun y _ => abs_nonneg (p y - q y))).mp hl10 x (mem_univ x)
      exact sub_eq_zero.mp (abs_eq_zero.mp this)
    have : shannonEnt q = shannonEnt p := sum_congr rfl fun x _ => by rw [hpeq x]
    rw [this, sub_self, hdz]; simp
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdz)
    let m : α → ℝ := fun x => min (p x) (q x)
    have hm_nn : ∀ x, 0 ≤ m x := fun x => le_min (hp.nonneg x) (hq.nonneg x)
    have hm_sum : ∑ x, m x = 1 - d := by
      have hpt : ∀ x : α, p x + q x - |p x - q x| = 2 * min (p x) (q x) := fun x => by
        rcases le_total (p x) (q x) with h | h
        · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      have hsum : ∑ x, (p x + q x - |p x - q x|) = 2 * ∑ x, m x := by
        calc ∑ x, (p x + q x - |p x - q x|) = ∑ x, 2 * m x := sum_congr rfl fun x _ => hpt x
          _ = 2 * ∑ x, m x := (mul_sum ..).symm
      rw [sum_sub_distrib, sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one] at hsum
      change 1 + 1 - l1Dist p q = 2 * ∑ x, m x at hsum
      dsimp only [d]; linarith only [hsum]
    let rq : α → ℝ := fun x => (q x - m x) / d
    have hrq_sum : ∑ x, rq x = 1 := by
      simp only [rq, ← sum_div, sum_sub_distrib, hq.sum_eq_one, hm_sum]
      field_simp; ring
    have hrq : IsProbLaw rq :=
      ⟨fun x => div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hdpos.le, hrq_sum⟩
    have hq_up : shannonEnt q ≤
        (∑ x, -(m x * Real.log (m x))) + d * shannonEnt rq - d * Real.log d := by
      have hterm : ∀ x : α,
          -(q x * Real.log (q x)) ≤
            -(m x * Real.log (m x)) + d * -(rq x * Real.log (rq x)) - d * rq x * Real.log d := by
        intro x
        have hqx_eq : q x = m x + d * rq x := by simp only [rq]; field_simp; ring
        have hsub1 : m x * Real.log (m x) ≤ m x * Real.log (q x) := by
          by_cases hm0 : m x = 0
          · simp [hm0]
          · have hmpos : 0 < m x := lt_of_le_of_ne (hm_nn x) (Ne.symm hm0)
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log hmpos (min_le_right _ _)) hmpos.le
        have hsub2 : d * rq x * Real.log (d * rq x) ≤ d * rq x * Real.log (q x) := by
          by_cases hr0 : rq x = 0
          · simp [hr0]
          · have hrpos : 0 < rq x := lt_of_le_of_ne (hrq.nonneg x) (Ne.symm hr0)
            have hle : d * rq x ≤ q x := by linarith only [hqx_eq, hm_nn x]
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (mul_pos hdpos hrpos) hle) (mul_pos hdpos hrpos).le
        have hlog_dr : d * rq x * Real.log (d * rq x) =
            d * rq x * Real.log d + d * (rq x * Real.log (rq x)) := by
          by_cases hr0 : rq x = 0
          · simp [hr0]
          · rw [Real.log_mul hdpos.ne' hr0]; ring
        have hqlog : q x * Real.log (q x) =
            m x * Real.log (q x) + d * rq x * Real.log (q x) := by rw [hqx_eq]; ring
        linarith only [hsub1, hsub2, hlog_dr, hqlog]
      have hsum := sum_le_sum (s := univ) fun x _ => hterm x
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hrq.sum_eq_one,
        mul_one] at hsum
      unfold shannonEnt
      linarith only [hsum]
    have hp_lo : ∑ x, -(m x * Real.log (m x)) + (1 - d) * Real.log (1 - d) ≤ shannonEnt p := by
      by_cases hd_one : d = 1
      · have hm0 : ∀ x, m x = 0 := fun x =>
          (sum_eq_zero_iff_of_nonneg (fun y _ => hm_nn y)).mp
            (by linarith only [hm_sum, hd_one]) x (mem_univ x)
        have : ∑ x, -(m x * Real.log (m x)) = 0 := sum_eq_zero fun x _ => by simp [hm0 x]
        rw [this, hd_one]; simp [shannonEnt_nonneg hp]
      · have h1d_pos : 0 < 1 - d := lt_of_le_of_ne (sub_nonneg.mpr hd1)
          (Ne.symm fun hz => hd_one (by linarith))
        let mt : α → ℝ := fun x => m x / (1 - d)
        have hmt : IsProbLaw mt :=
          ⟨fun x => div_nonneg (hm_nn x) h1d_pos.le,
           by simp only [mt, ← sum_div, hm_sum, div_self h1d_pos.ne']⟩
        have hdom_m : Dominated mt p := fun x hpx => by
          simp only [mt, m]
          rw [min_eq_left (by linarith only [hpx, hq.nonneg x] : p x ≤ q x), hpx, zero_div]
        have hkl_m := klDiv_nonneg hmt hp hdom_m
        have hkl_rew : klDiv mt p =
            (∑ x, mt x * Real.log (mt x)) + ∑ x, mt x * (-Real.log (p x)) := by
          unfold klDiv
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro x _
          by_cases hx : mt x = 0
          · simp [hx]
          · have hpx : p x ≠ 0 := fun hz => hx (hdom_m x hz)
            rw [Real.log_div hx hpx]; ring
        have hmt_le_p : ∑ x, mt x * (-Real.log (p x)) ≤ shannonEnt p / (1 - d) := by
          rw [le_div_iff₀ h1d_pos, sum_mul]
          unfold shannonEnt
          apply sum_le_sum
          intro x _
          have hlog_nn : 0 ≤ -Real.log (p x) := by
            by_cases hpx : p x = 0
            · simp [hpx]
            · linarith only [Real.log_nonpos (hp.nonneg x) (hp.le_one x)]
          have hmul_le : mt x * (1 - d) ≤ p x := by
            simp only [mt, div_mul_cancel₀ _ h1d_pos.ne']; exact min_le_left _ _
          nlinarith only [hmul_le, hlog_nn]
        have hHmt : (1 - d) * shannonEnt mt =
            (∑ x, -(m x * Real.log (m x))) + (1 - d) * Real.log (1 - d) := by
          unfold shannonEnt
          rw [mul_sum]
          have hpt : ∀ x : α, (1 - d) * -(mt x * Real.log (mt x)) =
              -(m x * Real.log (m x)) + m x * Real.log (1 - d) := by
            intro x
            by_cases hmx : m x = 0
            · simp [mt, hmx]
            · have hmpos : 0 < m x := lt_of_le_of_ne (hm_nn x) (Ne.symm hmx)
              simp only [mt]
              rw [Real.log_div hmpos.ne' h1d_pos.ne']
              field_simp; ring
          simp_rw [hpt, sum_add_distrib, ← sum_mul, hm_sum]
        have hsh_mt : shannonEnt mt ≤ shannonEnt p / (1 - d) := by
          have hneg : shannonEnt mt = -∑ x, mt x * Real.log (mt x) := by
            unfold shannonEnt; exact sum_neg_distrib _
          linarith only [hkl_m, hkl_rew, hmt_le_p, hneg]
        have := (le_div_iff₀ h1d_pos).mp hsh_mt
        linarith only [this, hHmt]
    have hbin := binaryEnt_le_three_sqrt hd0 hd1
    have hrq_le := shannonEnt_le_log_card hrq
    have hd_mul := mul_le_mul_of_nonneg_left hrq_le hdpos.le
    linarith only [hq_up, hp_lo, hbin, hd_mul]

theorem shannonEnt_sub_le_sqrt_tv {α : Type*} [Fintype α] [Nonempty α] {p q : α → ℝ}
    (hp : IsProbLaw p) (hq : IsProbLaw q) :
    shannonEnt q - shannonEnt p ≤
      (3 + Real.log (Fintype.card α : ℝ)) * Real.sqrt (l1Dist p q / 2) := by
  have hd0 : 0 ≤ l1Dist p q / 2 := div_nonneg (l1Dist_nonneg p q) (by norm_num)
  have hd1 : l1Dist p q / 2 ≤ 1 := by linarith only [l1Dist_le_two hp hq]
  have hds : l1Dist p q / 2 ≤ Real.sqrt (l1Dist p q / 2) := by
    have hsle : Real.sqrt (l1Dist p q / 2) ≤ 1 := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hd1
    have hsd := Real.mul_self_sqrt hd0
    nlinarith only [hsd, hsle, Real.sqrt_nonneg (l1Dist p q / 2)]
  have hlog : 0 ≤ Real.log (Fintype.card α : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := α)))
  nlinarith only [shannonEnt_sub_le_fannes hp hq, hds, hlog]

/-! ## Section 4: Couplings, Shear, Mutual Information & Explicit Rigidity -/

/-- Joint probability coupling on `Ring3 D × Ring3 D`. -/
abbrev Coupling (D : ℕ) := Ring3 D × Ring3 D → ℝ

/-- Left marginal of a coupling. -/
noncomputable def leftMarg {D : ℕ} (J : Coupling D) (x : Ring3 D) : ℝ :=
  ∑ y, J (x, y)

/-- Right marginal of a coupling. -/
noncomputable def rightMarg {D : ℕ} (J : Coupling D) (y : Ring3 D) : ℝ :=
  ∑ x, J (x, y)

/-- Product distribution `μ ⊗ ν`. -/
def prodLaw {α β : Type*} (μ : α → ℝ) (ν : β → ℝ) (z : α × β) : ℝ :=
  μ z.1 * ν z.2

/-- Shear transformation matching `singletaps` `Ternary/Gibbs.lean:81`. -/
def shearCoupling {D : ℕ} (J : Coupling D) (z : Ring3 D × Ring3 D) : ℝ :=
  J (z.1 - z.2, z.2)

/-- Low `k`-digit projection matching `singletaps` `Ternary/ModBlock.lean:23`. -/
def lowProj {D : ℕ} (k : ℕ) (x : Ring3 D) : Ring3 k :=
  (x.val : Ring3 k)

/-- Pushforward probability law along a map `f : α → β`. -/
noncomputable def pushLaw {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (μ : α → ℝ) (y : β) : ℝ :=
  ∑ x, if f x = y then μ x else 0

/-- Mutual information `I(X; Y) = D_KL(J ‖ J_L ⊗ J_R)`. -/
noncomputable def mutualInfo {D : ℕ} (J : Coupling D) : ℝ :=
  klDiv J (prodLaw (leftMarg J) (rightMarg J))

theorem leftMarg_isProbLaw {D : ℕ} {J : Coupling D} (hJ : IsProbLaw J) :
    IsProbLaw (leftMarg J) :=
  ⟨fun _ => sum_nonneg fun _ _ => hJ.nonneg _,
   by
     change ∑ x, ∑ y, J (x, y) = 1
     rw [← Fintype.sum_prod_type']; exact hJ.sum_eq_one⟩

theorem rightMarg_isProbLaw {D : ℕ} {J : Coupling D} (hJ : IsProbLaw J) :
    IsProbLaw (rightMarg J) :=
  ⟨fun _ => sum_nonneg fun _ _ => hJ.nonneg _,
   by
     change ∑ y, ∑ x, J (x, y) = 1
     rw [sum_comm, ← Fintype.sum_prod_type']; exact hJ.sum_eq_one⟩

theorem prodLaw_isProbLaw {α β : Type*} [Fintype α] [Fintype β]
    {μ : α → ℝ} {ν : β → ℝ} (hμ : IsProbLaw μ) (hν : IsProbLaw ν) :
    IsProbLaw (prodLaw μ ν) :=
  ⟨fun _ => mul_nonneg (hμ.nonneg _) (hν.nonneg _),
   by
     rw [Fintype.sum_prod_type]
     simp only [prodLaw, ← mul_sum, hν.sum_eq_one, mul_one, hμ.sum_eq_one]⟩

theorem shearCoupling_isProbLaw {D : ℕ} {J : Coupling D} (hJ : IsProbLaw J) :
    IsProbLaw (shearCoupling J) :=
  ⟨fun _ => hJ.nonneg _, by
    let e : Ring3 D × Ring3 D ≃ Ring3 D × Ring3 D :=
      ⟨fun z => (z.1 - z.2, z.2), fun z => (z.1 + z.2, z.2),
       fun ⟨x, y⟩ => by simp, fun ⟨x, y⟩ => by simp⟩
    exact (Fintype.sum_equiv e (shearCoupling J) J (fun _ => rfl)).trans hJ.sum_eq_one⟩

theorem rightMarg_shearCoupling {D : ℕ} (J : Coupling D) :
    rightMarg (shearCoupling J) = rightMarg J := by
  funext y
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)

theorem pushLaw_isProbLaw {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {μ : α → ℝ} (hμ : IsProbLaw μ) : IsProbLaw (pushLaw f μ) :=
  ⟨fun _ => sum_nonneg fun _ _ => by split_ifs <;> [exact hμ.nonneg _; exact le_rfl],
   by simp only [pushLaw]; rw [sum_comm]; simp [hμ.sum_eq_one]⟩

theorem dominated_prodLaw_marg {D : ℕ} {J : Coupling D} (hJ : IsProbLaw J) :
    Dominated J (prodLaw (leftMarg J) (rightMarg J)) := by
  rintro ⟨x, y⟩ hprod
  simp only [prodLaw, mul_eq_zero] at hprod
  rcases hprod with hx | hy
  · exact (sum_eq_zero_iff_of_nonneg fun y' _ => hJ.nonneg (x, y')).mp hx y (mem_univ y)
  · exact (sum_eq_zero_iff_of_nonneg fun x' _ => hJ.nonneg (x', y)).mp hy x (mem_univ x)

theorem mutualInfo_nonneg {D : ℕ} {J : Coupling D} (hJ : IsProbLaw J) :
    0 ≤ mutualInfo J :=
  klDiv_nonneg hJ (prodLaw_isProbLaw (leftMarg_isProbLaw hJ) (rightMarg_isProbLaw hJ))
    (dominated_prodLaw_marg hJ)

theorem l1Dist_left_shear_le {D : ℕ} {J : Coupling D} (hJ : IsProbLaw J) :
    ∑ y, rightMarg J y * (∑ x, |leftMarg J x - leftMarg (shearCoupling J) (x + y)|) ≤
      l1Dist J (prodLaw (leftMarg J) (rightMarg J)) +
      l1Dist (shearCoupling J)
        (prodLaw (leftMarg (shearCoupling J)) (rightMarg (shearCoupling J))) := by
  calc ∑ y, rightMarg J y * (∑ x, |leftMarg J x - leftMarg (shearCoupling J) (x + y)|)
      = ∑ y, ∑ x, |leftMarg J x * rightMarg J y -
          leftMarg (shearCoupling J) (x + y) * rightMarg J y| := by
        apply sum_congr rfl; intro y _; rw [mul_sum]
        apply sum_congr rfl; intro x _
        rw [← sub_mul, abs_mul, abs_of_nonneg ((rightMarg_isProbLaw hJ).nonneg y), mul_comm]
    _ ≤ ∑ y, ∑ x, (|J (x, y) - leftMarg J x * rightMarg J y| +
          |shearCoupling J (x + y, y) -
            leftMarg (shearCoupling J) (x + y) * rightMarg J y|) := by
        apply sum_le_sum; intro y _; apply sum_le_sum; intro x _
        have hs : shearCoupling J (x + y, y) = J (x, y) := by simp [shearCoupling]
        rw [hs]
        have htri := abs_sub_le (leftMarg J x * rightMarg J y) (J (x, y))
          (leftMarg (shearCoupling J) (x + y) * rightMarg J y)
        rwa [abs_sub_comm (leftMarg J x * rightMarg J y) (J (x, y))] at htri
    _ = (∑ y, ∑ x, |J (x, y) - leftMarg J x * rightMarg J y|) +
        (∑ y, ∑ x, |shearCoupling J (x + y, y) -
          leftMarg (shearCoupling J) (x + y) * rightMarg J y|) := by
        simp_rw [sum_add_distrib]
    _ = l1Dist J (prodLaw (leftMarg J) (rightMarg J)) +
        l1Dist (shearCoupling J)
          (prodLaw (leftMarg (shearCoupling J)) (rightMarg (shearCoupling J))) := by
        congr 1
        · unfold l1Dist prodLaw; rw [Fintype.sum_prod_type, sum_comm]
        · unfold l1Dist prodLaw; rw [rightMarg_shearCoupling, Fintype.sum_prod_type]
          calc ∑ y, ∑ x, |shearCoupling J (x + y, y) -
                  leftMarg (shearCoupling J) (x + y) * rightMarg J y|
              = ∑ y, ∑ x, |shearCoupling J (x, y) -
                  leftMarg (shearCoupling J) x * rightMarg J y| :=
                sum_congr rfl fun y _ =>
                  Fintype.sum_equiv (Equiv.addRight y)
                    (fun x => |shearCoupling J (x + y, y) -
                      leftMarg (shearCoupling J) (x + y) * rightMarg J y|)
                    (fun x => |shearCoupling J (x, y) -
                      leftMarg (shearCoupling J) x * rightMarg J y|)
                    (fun _ => rfl)
            _ = ∑ x, ∑ y, |shearCoupling J (x, y) -
                  leftMarg (shearCoupling J) x * rightMarg J y| := sum_comm

theorem l1Dist_le_two_sqrt_mi_sum {D : ℕ} {J : Coupling D} (hJ : IsProbLaw J) :
    l1Dist J (prodLaw (leftMarg J) (rightMarg J)) +
      l1Dist (shearCoupling J)
        (prodLaw (leftMarg (shearCoupling J)) (rightMarg (shearCoupling J))) ≤
      2 * Real.sqrt (mutualInfo J + mutualInfo (shearCoupling J)) := by
  have hS := shearCoupling_isProbLaw hJ
  have hp1 := pinsker_l1_sq_le_two_kl hJ
    (prodLaw_isProbLaw (leftMarg_isProbLaw hJ) (rightMarg_isProbLaw hJ))
    (dominated_prodLaw_marg hJ)
  have hp2 := pinsker_l1_sq_le_two_kl hS
    (prodLaw_isProbLaw (leftMarg_isProbLaw hS) (rightMarg_isProbLaw hS))
    (dominated_prodLaw_marg hS)
  set a := l1Dist J (prodLaw (leftMarg J) (rightMarg J))
  set b := l1Dist (shearCoupling J)
      (prodLaw (leftMarg (shearCoupling J)) (rightMarg (shearCoupling J)))
  have ha0 : 0 ≤ a := l1Dist_nonneg _ _
  have hb0 : 0 ≤ b := l1Dist_nonneg _ _
  have hsq : (a + b) ^ 2 ≤ 4 * (mutualInfo J + mutualInfo (shearCoupling J)) := by
    have : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
    change a ^ 2 ≤ 2 * mutualInfo J at hp1
    change b ^ 2 ≤ 2 * mutualInfo (shearCoupling J) at hp2
    linarith only [this, hp1, hp2]
  have hnn : 0 ≤ mutualInfo J + mutualInfo (shearCoupling J) :=
    add_nonneg (mutualInfo_nonneg hJ) (mutualInfo_nonneg hS)
  have hrsq : (2 * Real.sqrt (mutualInfo J + mutualInfo (shearCoupling J))) ^ 2 =
      4 * (mutualInfo J + mutualInfo (shearCoupling J)) := by
    rw [mul_pow, Real.sq_sqrt hnn]; norm_num
  nlinarith only [hsq, hrsq, ha0, hb0,
    Real.sqrt_nonneg (mutualInfo J + mutualInfo (shearCoupling J))]

private theorem lowProj_eq_castHom {D k : ℕ} (hk : k ≤ D) (x : Ring3 D) :
    lowProj k x = ZMod.castHom (pow_dvd_pow 3 hk) (Ring3 k) x := by
  unfold lowProj
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem exists_almost_invariant_shift {D k : ℕ} (hk : k ≤ D) {α : ℝ} (hα : 0 < α)
    {J : Coupling D} (hJ : IsProbLaw J)
    (hH : α ≤ shannonEnt (pushLaw (lowProj k) (rightMarg J))) :
    ∃ w : Ring3 D, ¬ 3 ^ k ∣ w.val ∧
      l1Dist (leftMarg J) (fun x => leftMarg J (x - w)) ≤
        4 * (3 : ℝ) ^ k * (3 + (k : ℝ) * Real.log 3) ^ 2 / α ^ 2 *
          Real.sqrt (mutualInfo J + mutualInfo (shearCoupling J)) := by
  set ν := pushLaw (lowProj k) (rightMarg J)
  have hν : IsProbLaw ν := pushLaw_isProbLaw _ (rightMarg_isProbLaw hJ)
  set C := 3 + (k : ℝ) * Real.log 3
  have hC_pos : 0 < C := by
    have : 0 ≤ (k : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))
    linarith only [this]
  set δ := (α / C) ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hcomp : ∀ r : Ring3 k, δ ≤ 1 - ν r := by
    intro r
    have ha := shannonEnt_le_of_atom hν r
    have hcard : Real.log (Fintype.card (Ring3 k) : ℝ) = (k : ℝ) * Real.log 3 := by
      simp [ZMod.card, Real.log_pow]
    rw [hcard] at ha
    have hle : α / C ≤ Real.sqrt (1 - ν r) := (div_le_iff₀ hC_pos).mpr (by linarith only [hH, ha])
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rwa [Real.sq_sqrt (sub_nonneg.mpr (hν.le_one r))] at hsq
  obtain ⟨r1, _, hr1_max⟩ := exists_max_image univ ν univ_nonempty
  have hrest_sum : δ ≤ ∑ r ∈ univ.erase r1, ν r := by
    have h := add_sum_erase univ ν (mem_univ r1)
    rw [hν.sum_eq_one] at h; linarith only [h, hcomp r1]
  have hrest_ne : (univ.erase r1).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sum_empty] at hrest_sum
    linarith only [hδ_pos, hrest_sum]
  obtain ⟨r2, hr2_mem, hr2_max⟩ := exists_max_image (univ.erase r1) ν hrest_ne
  have hne_r : r1 ≠ r2 := (mem_erase.mp hr2_mem).1.symm
  have hcard_k : (univ.erase r1).card ≤ 3 ^ k :=
    (card_le_card (erase_subset r1 (univ : Finset (Ring3 k)))).trans (by simp [ZMod.card])
  have hνr2 : δ / (3 : ℝ) ^ k ≤ ν r2 := by
    have hsum_le : ∑ r ∈ univ.erase r1, ν r ≤ ((univ.erase r1).card : ℝ) * ν r2 := by
      calc ∑ r ∈ univ.erase r1, ν r ≤ ∑ _r ∈ univ.erase r1, ν r2 :=
            sum_le_sum fun r hr => hr2_max r hr
        _ = ((univ.erase r1).card : ℝ) * ν r2 := by rw [sum_const, nsmul_eq_mul]
    have hle_pow : ((univ.erase r1).card : ℝ) * ν r2 ≤ (3 : ℝ) ^ k * ν r2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_k) (hν.nonneg r2)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hrest_sum, hsum_le, hle_pow]
  have hνr1 : δ / (3 : ℝ) ^ k ≤ ν r1 := hνr2.trans (hr1_max r2 (mem_univ r2))
  set E := 2 * Real.sqrt (mutualInfo J + mutualInfo (shearCoupling J))
  set f : Ring3 D → ℝ := fun y => ∑ x, |leftMarg J x - leftMarg (shearCoupling J) (x + y)|
  have hf_nn : ∀ y, 0 ≤ f y := fun y => sum_nonneg fun _ _ => abs_nonneg _
  have havg_f : ∑ y, rightMarg J y * f y ≤ E :=
    (l1Dist_left_shear_le hJ).trans (l1Dist_le_two_sqrt_mi_sum hJ)
  have hpick : ∀ r : Ring3 k, δ / (3 : ℝ) ^ k ≤ ν r →
      ∃ y : Ring3 D, lowProj k y = r ∧ f y ≤ E / (δ / (3 : ℝ) ^ k) := by
    intro r hr_lb
    let F : Finset (Ring3 D) := univ.filter fun y => lowProj k y = r
    have hF_sum : ∑ y ∈ F, rightMarg J y = ν r := by
      simp only [ν, pushLaw, F, sum_filter]
    have hF_ne : F.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, sum_empty] at hF_sum
      have : 0 < δ / (3 : ℝ) ^ k := by positivity
      linarith only [hr_lb, hF_sum, this]
    obtain ⟨y, hyF, hy_min⟩ := exists_min_image F f hF_ne
    have h1 : ν r * f y ≤ ∑ z ∈ F, rightMarg J z * f z := by
      rw [← hF_sum, sum_mul]
      exact sum_le_sum fun z hz =>
        mul_le_mul_of_nonneg_left (hy_min z hz) ((rightMarg_isProbLaw hJ).nonneg z)
    have h2 : ∑ z ∈ F, rightMarg J z * f z ≤ E :=
      (sum_le_univ_sum_of_nonneg fun z =>
        mul_nonneg ((rightMarg_isProbLaw hJ).nonneg z) (hf_nn z)).trans havg_f
    refine ⟨y, (mem_filter.mp hyF).2, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hr_lb (hf_nn y)
    linarith only [this, h1, h2]
  obtain ⟨u, hu_proj, hfu⟩ := hpick r1 hνr1
  obtain ⟨v, hv_proj, hfv⟩ := hpick r2 hνr2
  refine ⟨v - u, ?_, ?_⟩
  · intro hdvd
    have h0 : lowProj k (v - u) = 0 := by
      unfold lowProj; exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hsub : lowProj k (v - u) = lowProj k v - lowProj k u := by
      simp only [lowProj_eq_castHom hk, map_sub]
    rw [hsub, hu_proj, hv_proj] at h0
    exact hne_r (sub_eq_zero.mp h0).symm
  · have htri : l1Dist (leftMarg J) (fun x => leftMarg J (x - (v - u))) ≤ f u + f v := by
      have hshift : l1Dist (leftMarg J) (fun x => leftMarg J (x - (v - u))) =
          ∑ x, |leftMarg J x - leftMarg J (x + u - v)| := by
        unfold l1Dist; apply sum_congr rfl; intro x _
        dsimp only
        rw [show x - (v - u) = x + u - v by abel]
      have hfv_eq : f v = ∑ x, |leftMarg J (x + u - v) - leftMarg (shearCoupling J) (x + u)| := by
        dsimp only [f]
        refine (Fintype.sum_equiv (Equiv.addRight (u - v))
          (fun x => |leftMarg J (x + u - v) - leftMarg (shearCoupling J) (x + u)|)
          (fun y => |leftMarg J y - leftMarg (shearCoupling J) (y + v)|)
          (fun x => ?_)).symm
        change |leftMarg J (x + u - v) - leftMarg (shearCoupling J) (x + u)| =
          |leftMarg J (x + (u - v)) - leftMarg (shearCoupling J) (x + (u - v) + v)|
        rw [show x + (u - v) = x + u - v by abel, show x + u - v + v = x + u by abel]
      rw [hshift, hfv_eq]
      change ∑ x, |leftMarg J x - leftMarg J (x + u - v)| ≤
        (∑ x, |leftMarg J x - leftMarg (shearCoupling J) (x + u)|) +
        (∑ x, |leftMarg J (x + u - v) - leftMarg (shearCoupling J) (x + u)|)
      rw [← sum_add_distrib]
      apply sum_le_sum; intro x _
      have h := abs_sub_le (leftMarg J x) (leftMarg (shearCoupling J) (x + u))
        (leftMarg J (x + u - v))
      rwa [abs_sub_comm (leftMarg (shearCoupling J) (x + u)) (leftMarg J (x + u - v))] at h
    have hcalc : E / (δ / (3 : ℝ) ^ k) + E / (δ / (3 : ℝ) ^ k) =
        4 * (3 : ℝ) ^ k * C ^ 2 / α ^ 2 *
          Real.sqrt (mutualInfo J + mutualInfo (shearCoupling J)) := by
      dsimp only [E, δ]; field_simp; ring
    linarith only [htri, hfu, hfv, hcalc]

private theorem prime3_transfer {k n u a : ℕ} (hu : ¬ 3 ^ k ∣ u) (hd : 3 ^ (n + k) ∣ a * u) :
    3 ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have ha : 3 ∣ a := by
      by_contra hng
      have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr hng).pow_left k
      exact hu (hcop.dvd_of_dvd_mul_left
        (dvd_trans (pow_dvd_pow 3 (show k ≤ n + 1 + k by omega)) hd))
    obtain ⟨a', rfl⟩ := ha
    rw [show n + 1 + k = n + k + 1 by omega, pow_succ', mul_assoc] at hd
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left (by decide) hd))

theorem many_translates_ring3 {D k : ℕ} (hk : k ≤ D) {w : Ring3 D} (hd : ¬ 3 ^ k ∣ w.val)
    (x : Ring3 D) : Set.InjOn (fun j : ℕ => x - j • w) ↑(range (3 ^ (D - k))) := by
  have hl : ∀ {i j : ℕ}, i ∈ range (3 ^ (D - k)) → i • w = j • w → i ≤ j := by
    intro i j hi he
    by_contra! hlt
    have h1 : (i - j) • w = 0 := by
      apply add_right_cancel (b := j • w)
      rw [← add_nsmul, Nat.sub_add_cancel hlt.le, he, zero_add]
    have h2 : 3 ^ (D - k + k) ∣ (i - j) * w.val := by
      rw [Nat.sub_add_cancel hk, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul,
        ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact h1
    have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (prime3_transfer hd h2)
    have := mem_range.mp hi; omega
  intro i hi j hj he
  have h := sub_right_inj.mp he
  exact le_antisymm (hl hi h) (hl hj h.symm)

/-- Orbit-average distribution over `range L` translates by `w`. -/
noncomputable def orbitAvg {D : ℕ} (μ : Ring3 D → ℝ) (w : Ring3 D) (L : ℕ) (x : Ring3 D) : ℝ :=
  (∑ j ∈ range L, μ (x - j • w)) / (L : ℝ)

theorem orbitAvg_isProbLaw {D : ℕ} {μ : Ring3 D → ℝ} (hμ : IsProbLaw μ)
    (w : Ring3 D) {L : ℕ} (hL : 0 < L) : IsProbLaw (orbitAvg μ w L) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine ⟨fun _ => div_nonneg (sum_nonneg fun _ _ => hμ.nonneg _) hLpos.le, ?_⟩
  unfold orbitAvg
  rw [← sum_div, sum_comm]
  have hsh : ∀ j : ℕ, ∑ x : Ring3 D, μ (x - j • w) = 1 := fun j =>
    (Fintype.sum_equiv (Equiv.subRight (j • w)) _ _ (fun _ => rfl)).trans hμ.sum_eq_one
  calc (∑ j ∈ range L, ∑ x : Ring3 D, μ (x - j • w)) / (L : ℝ)
      = (∑ _j ∈ range L, (1 : ℝ)) / (L : ℝ) := by rw [sum_congr rfl fun j _ => hsh j]
    _ = 1 := by simp [hLpos.ne']

theorem orbitAvg_shannonEnt_ge {D k : ℕ} (hk : k ≤ D) {μ : Ring3 D → ℝ} (hμ : IsProbLaw μ)
    {w : Ring3 D} (hd : ¬ 3 ^ k ∣ w.val) :
    ((D - k : ℕ) : ℝ) * Real.log 3 ≤ shannonEnt (orbitAvg μ w (3 ^ (D - k))) := by
  set L : ℕ := 3 ^ (D - k)
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hpt : ∀ x : Ring3 D, orbitAvg μ w L x ≤ (L : ℝ)⁻¹ := by
    intro x
    unfold orbitAvg
    rw [div_le_iff₀ hLpos, inv_mul_cancel₀ hLpos.ne']
    have hinj := many_translates_ring3 hk hd x
    calc ∑ j ∈ range L, μ (x - j • w)
        = ∑ y ∈ (range L).image (fun j : ℕ => x - j • w), μ y := (sum_image hinj).symm
      _ ≤ ∑ y : Ring3 D, μ y := sum_le_univ_sum_of_nonneg hμ.nonneg
      _ = 1 := hμ.sum_eq_one
  have hL_log : ((D - k : ℕ) : ℝ) * Real.log 3 = Real.log (L : ℝ) := by
    dsimp only [L]; push_cast; rw [Real.log_pow]
  rw [hL_log]
  have hlaw := orbitAvg_isProbLaw hμ w (by positivity : 0 < L)
  have hsum : ∑ x, orbitAvg μ w L x * Real.log (L : ℝ) ≤
      ∑ x, -(orbitAvg μ w L x * Real.log (orbitAvg μ w L x)) := by
    apply sum_le_sum; intro x _
    by_cases hx : orbitAvg μ w L x = 0
    · simp [hx]
    · have hpos : 0 < orbitAvg μ w L x := lt_of_le_of_ne (hlaw.nonneg x) (Ne.symm hx)
      have hlog : Real.log (orbitAvg μ w L x) ≤ -Real.log (L : ℝ) := by
        calc Real.log (orbitAvg μ w L x) ≤ Real.log ((L : ℝ)⁻¹) := Real.log_le_log hpos (hpt x)
          _ = -Real.log (L : ℝ) := Real.log_inv _
      nlinarith only [hpos, hlog]
  rw [← sum_mul, hlaw.sum_eq_one, one_mul] at hsum
  exact hsum

theorem l1Dist_orbitAvg_le {D : ℕ} {μ : Ring3 D → ℝ} (_hμ : IsProbLaw μ)
    (w : Ring3 D) {L : ℕ} (hL : 0 < L) :
    l1Dist μ (orbitAvg μ w L) ≤ (L : ℝ) * l1Dist μ (fun x => μ (x - w)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hstep : ∀ j : ℕ,
      l1Dist μ (fun x => μ (x - j • w)) ≤ (j : ℝ) * l1Dist μ (fun x => μ (x - w)) := by
    intro j
    induction j with
    | zero => simp [l1Dist]
    | succ j ih =>
      have htri : l1Dist μ (fun x => μ (x - (j + 1) • w)) ≤
          l1Dist μ (fun x => μ (x - j • w)) +
          l1Dist (fun x => μ (x - j • w)) (fun x => μ (x - (j + 1) • w)) := by
        unfold l1Dist; rw [← sum_add_distrib]
        exact sum_le_sum fun x _ => abs_sub_le _ _ _
      have hshift : l1Dist (fun x => μ (x - j • w)) (fun x => μ (x - (j + 1) • w)) =
          l1Dist μ (fun x => μ (x - w)) := by
        unfold l1Dist
        refine Fintype.sum_equiv (Equiv.subRight (j • w)) _ _ (fun x => ?_)
        change |μ (x - j • w) - μ (x - (j + 1) • w)| = |μ (x - j • w) - μ (x - j • w - w)|
        rw [show x - (j + 1) • w = x - j • w - w by rw [add_nsmul, one_nsmul]; abel]
      rw [Nat.cast_succ]; linarith only [htri, hshift, ih]
  calc l1Dist μ (orbitAvg μ w L)
      = ∑ x, |(∑ j ∈ range L, (μ x - μ (x - j • w))) / (L : ℝ)| := by
        unfold l1Dist orbitAvg
        apply sum_congr rfl; intro x _
        congr 1; rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; field_simp
    _ ≤ ∑ x, (∑ j ∈ range L, |μ x - μ (x - j • w)|) / (L : ℝ) := by
        apply sum_le_sum; intro x _
        rw [abs_div, abs_of_pos hLpos]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hLpos.le
    _ = (∑ j ∈ range L, l1Dist μ (fun x => μ (x - j • w))) / (L : ℝ) := by
        rw [← sum_div, sum_comm]; rfl
    _ ≤ (∑ j ∈ range L, (j : ℝ) * l1Dist μ (fun x => μ (x - w))) / (L : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun j _ => hstep j) hLpos.le
    _ ≤ (∑ _j ∈ range L, (L : ℝ) * l1Dist μ (fun x => μ (x - w))) / (L : ℝ) := by
        apply div_le_div_of_nonneg_right _ hLpos.le
        apply sum_le_sum; intro j hj
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le)
          (l1Dist_nonneg _ _)
    _ = (L : ℝ) * l1Dist μ (fun x => μ (x - w)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp

/-- Closed-form explicit rigidity constant (eliminates `IsCompact.exists_isMinOn`). -/
noncomputable def rigidConst (D k : ℕ) (α : ℝ) : ℝ :=
  (4 * (3 : ℝ) ^ D * (3 + (D : ℝ) * Real.log 3) ^ 2 * (3 + (k : ℝ) * Real.log 3) ^ 2 / α ^ 2) ^ 2

/-- Uniform closed-form rigidity constant for all `k ≤ D ≤ K`. -/
noncomputable def uniformRigidConst (K : ℕ) (α : ℝ) : ℝ :=
  (4 * (3 : ℝ) ^ K * (3 + (K : ℝ) * Real.log 3) ^ 4 / α ^ 2) ^ 2

theorem rigidConst_pos (D k : ℕ) {α : ℝ} (hα : 0 < α) : 0 < rigidConst D k α := by
  unfold rigidConst
  have h1 : 0 < 3 + (D : ℝ) * Real.log 3 := by
    have : 0 ≤ (D : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg D) (Real.log_nonneg (by norm_num))
    linarith only [this]
  have h2 : 0 < 3 + (k : ℝ) * Real.log 3 := by
    have : 0 ≤ (k : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))
    linarith only [this]
  positivity

theorem uniformRigidConst_pos (K : ℕ) {α : ℝ} (hα : 0 < α) : 0 < uniformRigidConst K α := by
  unfold uniformRigidConst
  have h1 : 0 < 3 + (K : ℝ) * Real.log 3 := by
    have : 0 ≤ (K : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg K) (Real.log_nonneg (by norm_num))
    linarith only [this]
  positivity

/-- **Explicit Quantitative Rigidity Theorem**:
replaces `compact_rigid` (`CollisionRigid.lean:86`) with closed-form `rigidConst D k α`. -/
theorem explicit_rigid {D k : ℕ} (hk : k ≤ D) {α : ℝ} (hα : 0 < α)
    {J : Coupling D} (hJ : IsProbLaw J)
    (hH : α ≤ shannonEnt (pushLaw (lowProj k) (rightMarg J)))
    (hI : rigidConst D k α * (mutualInfo J + mutualInfo (shearCoupling J)) ≤ 1) :
    (D : ℝ) * Real.log 3 - (k : ℝ) * Real.log 3 - 1 ≤ shannonEnt (leftMarg J) := by
  obtain ⟨w, hw_ndvd, hw_l1⟩ := exists_almost_invariant_shift hk hα hJ hH
  set L : ℕ := 3 ^ (D - k)
  have hL_pos : 0 < L := by positivity
  set μ := leftMarg J
  have hμ : IsProbLaw μ := leftMarg_isProbLaw hJ
  have havg_H := orbitAvg_shannonEnt_ge hk hμ hw_ndvd
  have hcont := shannonEnt_sub_le_sqrt_tv hμ (orbitAvg_isProbLaw hμ w hL_pos)
  have hcardD : Real.log (Fintype.card (Ring3 D) : ℝ) = (D : ℝ) * Real.log 3 := by
    simp [ZMod.card, Real.log_pow]
  rw [hcardD] at hcont
  set CD : ℝ := 3 + (D : ℝ) * Real.log 3
  set Ck : ℝ := 3 + (k : ℝ) * Real.log 3
  set I : ℝ := mutualInfo J + mutualInfo (shearCoupling J)
  have hCD_pos : 0 < CD := by
    have : 0 ≤ (D : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg D) (Real.log_nonneg (by norm_num))
    linarith only [this]
  have hCk_pos : 0 < Ck := by
    have : 0 ≤ (k : ℝ) * Real.log 3 :=
      mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))
    linarith only [this]
  have hI_nn : 0 ≤ I := add_nonneg (mutualInfo_nonneg hJ)
    (mutualInfo_nonneg (shearCoupling_isProbLaw hJ))
  have hl1_avg : l1Dist μ (orbitAvg μ w L) / 2 ≤
      2 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2 * Real.sqrt I := by
    have h1 := l1Dist_orbitAvg_le hμ w hL_pos
    have hpow : (L : ℝ) * (3 : ℝ) ^ k = (3 : ℝ) ^ D := by
      dsimp only [L]; push_cast; rw [← pow_add, Nat.sub_add_cancel hk]
    have h2 : (L : ℝ) * (4 * (3 : ℝ) ^ k * Ck ^ 2 / α ^ 2 * Real.sqrt I) =
        4 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2 * Real.sqrt I := by
      calc (L : ℝ) * (4 * (3 : ℝ) ^ k * Ck ^ 2 / α ^ 2 * Real.sqrt I)
          = 4 * ((L : ℝ) * (3 : ℝ) ^ k) * Ck ^ 2 / α ^ 2 * Real.sqrt I := by ring
        _ = 4 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2 * Real.sqrt I := by rw [hpow]
    have h3 : (L : ℝ) * l1Dist μ (fun x => μ (x - w)) ≤
        4 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2 * Real.sqrt I :=
      (mul_le_mul_of_nonneg_left hw_l1 (Nat.cast_nonneg L)).trans_eq h2
    have h4 : l1Dist μ (orbitAvg μ w L) ≤ 4 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2 * Real.sqrt I :=
      h1.trans h3
    calc l1Dist μ (orbitAvg μ w L) / 2
        ≤ (4 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2 * Real.sqrt I) / 2 :=
          div_le_div_of_nonneg_right h4 (by norm_num)
      _ = 2 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2 * Real.sqrt I := by ring
  have herr_le_one : CD * Real.sqrt (l1Dist μ (orbitAvg μ w L) / 2) ≤ 1 := by
    have hsq_I : Real.sqrt I ≤ α ^ 2 / (4 * (3 : ℝ) ^ D * CD ^ 2 * Ck ^ 2) := by
      set B : ℝ := 4 * (3 : ℝ) ^ D * CD ^ 2 * Ck ^ 2 / α ^ 2
      have hB_pos : 0 < B := by positivity
      have hBI : B ^ 2 * I ≤ 1 := hI
      have hsq1 : (B * Real.sqrt I) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hI_nn, one_pow]; exact hBI
      have hble : B * Real.sqrt I ≤ 1 := by nlinarith only [hsq1, hB_pos, Real.sqrt_nonneg I]
      have : Real.sqrt I ≤ 1 / B := (le_div_iff₀ hB_pos).mpr (by linarith only [hble])
      have heq : 1 / B = α ^ 2 / (4 * (3 : ℝ) ^ D * CD ^ 2 * Ck ^ 2) := by
        dsimp only [B]; field_simp
      linarith only [this, heq]
    have hprod_le : CD ^ 2 * (l1Dist μ (orbitAvg μ w L) / 2) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hl1_avg (sq_nonneg CD)
      have h2 := mul_le_mul_of_nonneg_left hsq_I
        (by positivity : 0 ≤ CD ^ 2 * (2 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2))
      have hcancel : CD ^ 2 * (2 * (3 : ℝ) ^ D * Ck ^ 2 / α ^ 2) *
          (α ^ 2 / (4 * (3 : ℝ) ^ D * CD ^ 2 * Ck ^ 2)) = 1 / 2 := by field_simp; norm_num
      linarith only [hmul, h2, hcancel]
    have hsq_lhs : (CD * Real.sqrt (l1Dist μ (orbitAvg μ w L) / 2)) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (l1Dist_nonneg _ _) (by norm_num))]
      exact hprod_le
    nlinarith only [hsq_lhs, hCD_pos, Real.sqrt_nonneg (l1Dist μ (orbitAvg μ w L) / 2)]
  have hsub_cast :
      ((D - k : ℕ) : ℝ) * Real.log 3 = (D : ℝ) * Real.log 3 - (k : ℝ) * Real.log 3 := by
    rw [Nat.cast_sub hk]; ring
  rw [hsub_cast] at havg_H
  linarith only [havg_H, hcont, herr_le_one]

/-- **Explicit Uniform Rigidity Theorem**:
replaces `uniform_rigid` (`CollisionScore.lean:16`) with closed-form `uniformRigidConst K α`. -/
theorem explicit_uniform_rigid (K : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < uniformRigidConst K α ∧
      ∀ D ≤ K, ∀ k ≤ D, ∀ J : Coupling D, IsProbLaw J →
        α ≤ shannonEnt (pushLaw (lowProj k) (rightMarg J)) →
        uniformRigidConst K α * (mutualInfo J + mutualInfo (shearCoupling J)) ≤ 1 →
        (D : ℝ) * Real.log 3 - (k : ℝ) * Real.log 3 - 1 ≤ shannonEnt (leftMarg J) := by
  refine ⟨uniformRigidConst_pos K hα, ?_⟩
  intro D hD k hk J hJ hH hI
  have hmono : rigidConst D k α ≤ uniformRigidConst K α := by
    unfold rigidConst uniformRigidConst
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (sq_nonneg α)
    have h3 : (3 : ℝ) ^ D ≤ (3 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hD
    have hlog_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hCD : 3 + (D : ℝ) * Real.log 3 ≤ 3 + (K : ℝ) * Real.log 3 := by
      have : (D : ℝ) ≤ (K : ℝ) := by exact_mod_cast hD
      nlinarith only [this, hlog_nn]
    have hCk : 3 + (k : ℝ) * Real.log 3 ≤ 3 + (K : ℝ) * Real.log 3 := by
      have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hk.trans hD)
      nlinarith only [this, hlog_nn]
    have hCD_nn : 0 ≤ 3 + (D : ℝ) * Real.log 3 := by
      linarith only [mul_nonneg (Nat.cast_nonneg D) hlog_nn]
    have hCk_nn : 0 ≤ 3 + (k : ℝ) * Real.log 3 := by
      linarith only [mul_nonneg (Nat.cast_nonneg k) hlog_nn]
    have hsqD : (3 + (D : ℝ) * Real.log 3) ^ 2 ≤ (3 + (K : ℝ) * Real.log 3) ^ 2 :=
      pow_le_pow_left₀ hCD_nn hCD 2
    have hsqk : (3 + (k : ℝ) * Real.log 3) ^ 2 ≤ (3 + (K : ℝ) * Real.log 3) ^ 2 :=
      pow_le_pow_left₀ hCk_nn hCk 2
    have h4 : (3 + (K : ℝ) * Real.log 3) ^ 4 =
        (3 + (K : ℝ) * Real.log 3) ^ 2 * (3 + (K : ℝ) * Real.log 3) ^ 2 := by ring
    rw [h4]
    have hp := mul_le_mul hsqD hsqk (sq_nonneg _) (sq_nonneg _)
    have := mul_le_mul h3 hp (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    linarith only [this]
  have hI_nn : 0 ≤ mutualInfo J + mutualInfo (shearCoupling J) :=
    add_nonneg (mutualInfo_nonneg hJ) (mutualInfo_nonneg (shearCoupling_isProbLaw hJ))
  exact explicit_rigid hk hα hJ hH ((mul_le_mul_of_nonneg_right hmono hI_nn).trans hI)

end CollatzLab.ExplicitRigid
