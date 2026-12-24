/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Explicit Phase Gap Without Compactness (Route B Stage 2)

Replaces the non-constructive `IsCompact.exists_isMaxOn` argument in `singletaps`'s
`RawPhaseGap.lean` with a **fully explicit closed-form exponential gap**:

- Exact `RawInteger.lean` bit-word numerator `wordCode` and adjacent-swap identity `wordCode_swap`.
- Explicit witness pairs in `fixedWords d j` (`0 < j < d`) with differences `2 ^ (j - 1)` and
  `3 ^ (j - 1)`.
- Bounded-coefficient Bézout identity `bezout_pow2_pow3_bounded`.
- Flagship theorem `explicit_phase_gap`:
  for all `0 < j < d` and `1 / (2 * 3 ^ d) ≤ |x| ≤ 1 / 2`,
  `letterModulus d j x ≤ Real.exp (-explicitPhaseGapConst d)` where
  `explicitPhaseGapConst d := 1 / (4 * 162 ^ d)`.

Boundary note: Unconditional forward Collatz odd and full-`ℕ` density increments are `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace CollatzLab.ExplicitPhaseGap

open Finset Real

/-! ## Section 1: Bit Words, `wordCode` & Adjacent Swap Witnesses -/

/-- Number of `true` bits in a binary word. -/
def wordOnes : List Bool → ℕ
  | [] => 0
  | false :: w => wordOnes w
  | true :: w => wordOnes w + 1

@[simp] theorem wordOnes_nil : wordOnes [] = 0 := rfl
@[simp] theorem wordOnes_false (w : List Bool) : wordOnes (false :: w) = wordOnes w := rfl
@[simp] theorem wordOnes_true (w : List Bool) : wordOnes (true :: w) = wordOnes w + 1 := rfl

@[simp] theorem wordOnes_append (u v : List Bool) :
    wordOnes (u ++ v) = wordOnes u + wordOnes v := by
  induction u with
  | nil => simp
  | cons b u ih => cases b <;> simp [ih, Nat.add_right_comm]

theorem wordOnes_replicate_false (n : ℕ) : wordOnes (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem wordOnes_replicate_true (n : ℕ) : wordOnes (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Exact integer numerator matching `singletaps` `RawInteger.lean:11-14`. -/
def wordCode : List Bool → ℕ
  | [] => 0
  | false :: w => wordCode w
  | true :: w => 2 ^ w.length + 3 * wordCode w

@[simp] theorem wordCode_nil : wordCode [] = 0 := rfl
@[simp] theorem wordCode_false (w : List Bool) : wordCode (false :: w) = wordCode w := rfl
@[simp] theorem wordCode_true (w : List Bool) :
    wordCode (true :: w) = 2 ^ w.length + 3 * wordCode w := rfl

theorem wordCode_append (u v : List Bool) :
    wordCode (u ++ v) = 2 ^ v.length * wordCode u + 3 ^ wordOnes u * wordCode v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases b <;> simp only [List.cons_append, wordCode, wordOnes, ih, List.length_append,
      pow_add, pow_succ]
    ring

/-- Adjacent `10 ↔ 01` swap yields exact numerator difference `2 ^ |v| * 3 ^ (ones u)`. -/
theorem wordCode_swap (u v : List Bool) :
    wordCode (u ++ (true :: false :: v)) =
      wordCode (u ++ (false :: true :: v)) + 2 ^ v.length * 3 ^ wordOnes u := by
  simp only [wordCode_append, wordCode, List.length_cons, pow_succ]
  ring

/-- All binary words of exact length `d`. -/
def allWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | d + 1 =>
      (allWords d).image (false :: ·) ∪ (allWords d).image (true :: ·)

theorem mem_allWords_iff {d : ℕ} {w : List Bool} :
    w ∈ allWords d ↔ w.length = d := by
  induction d generalizing w with
  | zero => simp [allWords]
  | succ d ih =>
    simp only [allWords, mem_union, mem_image]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [ih.mp hv]
    · intro hl
      cases w with
      | nil => simp at hl
      | cons b v =>
        cases b
        · left; exact ⟨v, ih.mpr (by simp at hl; omega), rfl⟩
        · right; exact ⟨v, ih.mpr (by simp at hl; omega), rfl⟩

theorem card_allWords (d : ℕ) : (allWords d).card ≤ 2 ^ d := by
  induction d with
  | zero => simp [allWords]
  | succ d ih =>
    calc ((allWords d).image (false :: ·) ∪ (allWords d).image (true :: ·)).card
        ≤ ((allWords d).image (false :: ·)).card + ((allWords d).image (true :: ·)).card :=
          card_union_le _ _
      _ ≤ (allWords d).card + (allWords d).card :=
          Nat.add_le_add card_image_le card_image_le
      _ ≤ 2 ^ d + 2 ^ d := Nat.add_le_add ih ih
      _ = 2 ^ (d + 1) := by ring

/-- All binary words of length `d` with exactly `j` ones. -/
def fixedWords (d j : ℕ) : Finset (List Bool) :=
  (allWords d).filter fun w => wordOnes w = j

theorem mem_fixedWords_iff {d j : ℕ} {w : List Bool} :
    w ∈ fixedWords d j ↔ w.length = d ∧ wordOnes w = j := by
  rw [fixedWords, mem_filter, mem_allWords_iff]

theorem card_fixedWords_le_two_pow (d j : ℕ) : (fixedWords d j).card ≤ 2 ^ d :=
  (card_filter_le _ _).trans (card_allWords d)

theorem exists_swap_pow2 {d j : ℕ} (hj : 0 < j) (hd : j < d) :
    ∃ w₁ w₂ : List Bool, w₁ ∈ fixedWords d j ∧ w₂ ∈ fixedWords d j ∧
      w₁ ≠ w₂ ∧ wordCode w₁ = wordCode w₂ + 2 ^ (j - 1) := by
  let u := List.replicate (d - j - 1) false
  let v := List.replicate (j - 1) true
  let w₁ := u ++ (true :: false :: v)
  let w₂ := u ++ (false :: true :: v)
  have hu_l : u.length = d - j - 1 := List.length_replicate
  have hv_l : v.length = j - 1 := List.length_replicate
  have hu_o : wordOnes u = 0 := wordOnes_replicate_false _
  have hv_o : wordOnes v = j - 1 := wordOnes_replicate_true _
  refine ⟨w₁, w₂, ?_, ?_, ?_, ?_⟩
  · exact mem_fixedWords_iff.mpr
      ⟨by simp [w₁, hu_l, hv_l]; omega, by simp [w₁, hu_o, hv_o]; omega⟩
  · exact mem_fixedWords_iff.mpr
      ⟨by simp [w₂, hu_l, hv_l]; omega, by simp [w₂, hu_o, hv_o]; omega⟩
  · intro heq
    have := List.append_cancel_left heq
    simp at this
  · simpa [w₁, w₂, hv_l, hu_o] using wordCode_swap u v

theorem exists_swap_pow3 {d j : ℕ} (hj : 0 < j) (hd : j < d) :
    ∃ w₁ w₂ : List Bool, w₁ ∈ fixedWords d j ∧ w₂ ∈ fixedWords d j ∧
      w₁ ≠ w₂ ∧ wordCode w₁ = wordCode w₂ + 3 ^ (j - 1) := by
  let u := List.replicate (j - 1) true ++ List.replicate (d - j - 1) false
  let w₁ := u ++ (true :: false :: [])
  let w₂ := u ++ (false :: true :: [])
  have hu_l : u.length = d - 2 := by simp [u]; omega
  have hu_o : wordOnes u = j - 1 := by
    simp [u, wordOnes_replicate_true, wordOnes_replicate_false]
  refine ⟨w₁, w₂, ?_, ?_, ?_, ?_⟩
  · exact mem_fixedWords_iff.mpr
      ⟨by simp [w₁, hu_l]; omega, by simp [w₁, hu_o]; omega⟩
  · exact mem_fixedWords_iff.mpr
      ⟨by simp [w₂, hu_l]; omega, by simp [w₂, hu_o]; omega⟩
  · intro heq
    have := List.append_cancel_left heq
    simp at this
  · simpa [w₁, w₂, hu_o] using wordCode_swap u []

theorem fixedWords_nonempty {d j : ℕ} (hj : 0 < j) (hd : j < d) :
    (fixedWords d j).Nonempty := by
  obtain ⟨w₁, _, h1, _⟩ := exists_swap_pow2 hj hd
  exact ⟨w₁, h1⟩

/-! ## Section 2: Bounded Bézout & Trigonometric Pair Cancellation -/

/-- Bounded-coefficient Bézout identity for `2^m` and `3^m`. -/
theorem bezout_pow2_pow3_bounded (m : ℕ) :
    ∃ s t : ℤ, s * (2 : ℤ) ^ m + t * (3 : ℤ) ^ m = 1 ∧
      |s| ≤ (3 : ℤ) ^ m ∧ |t| ≤ (2 : ℤ) ^ m := by
  set a : ℤ := (2 : ℤ) ^ m
  set b : ℤ := (3 : ℤ) ^ m
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hcop : IsCoprime a b := (by decide : IsCoprime (2 : ℤ) 3).pow
  obtain ⟨s0, t0, hst0⟩ := hcop
  let q : ℤ := s0 / b
  let s : ℤ := s0 % b
  have hs_lo : 0 ≤ s := Int.emod_nonneg s0 hb_pos.ne'
  have hs_hi : s < b := Int.emod_lt_of_pos s0 hb_pos
  let t : ℤ := t0 + q * a
  have heq : s * a + t * b = 1 := by
    have hdiv : s0 = s + b * q := (Int.emod_add_mul_ediv s0 b).symm
    dsimp only [t]
    linear_combination hst0 - a * hdiv
  have hs_abs : |s| ≤ b := by rw [abs_of_nonneg hs_lo]; exact hs_hi.le
  have ht_abs : |t| ≤ a := by
    have htb : t * b = 1 - s * a := by linarith only [heq]
    have h1 : t * b ≤ b := by
      have : 0 ≤ s * a := mul_nonneg hs_lo ha_pos.le
      linarith only [htb, this, hb_pos]
    have h2 : -(a * b) ≤ t * b := by
      have : s * a ≤ b * a := mul_le_mul_of_nonneg_right hs_hi.le ha_pos.le
      linarith only [htb, this]
    rw [abs_le]
    constructor
    · nlinarith only [h2, hb_pos]
    · nlinarith only [h1, hb_pos, ha_pos]
  exact ⟨s, t, heq, hs_abs, ht_abs⟩

/-- Complex phase wave `exp(2πi x n)`. -/
noncomputable def phaseWave (x : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x * (n : ℝ) : ℝ) : ℂ))

theorem norm_phaseWave (x : ℝ) (n : ℕ) : ‖phaseWave x n‖ = 1 := by
  unfold phaseWave
  rw [show 2 * ↑Real.pi * Complex.I * ↑(x * ↑n) = ↑(2 * Real.pi * (x * ↑n)) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Normalized modulus of the character sum over `fixedWords d j`. -/
noncomputable def letterModulus (d j : ℕ) (x : ℝ) : ℝ :=
  ‖∑ w ∈ fixedWords d j, phaseWave x (wordCode w)‖ / ((fixedWords d j).card : ℝ)

/-- Elementary trigonometric lower bound `2 * |t| ≤ |sin (π * t)|` for `|t| ≤ 1 / 2`. -/
private theorem two_abs_le_abs_sin_pi {t : ℝ} (ht : |t| ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have h0 : 0 ≤ |t| := abs_nonneg t
  have hpi : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le h0
  have hhi : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith only [ht, Real.pi_pos]
  have hsin := Real.mul_le_sin hpi hhi
  have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  rw [hsimp] at hsin
  have habs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le h) (by nlinarith only [abs_of_nonneg h, hhi, Real.pi_pos]))
    · rw [abs_of_neg h, show Real.pi * -t = -(Real.pi * t) by ring, Real.sin_neg]
      have hpos : 0 ≤ -Real.sin (Real.pi * t) := by
        rw [← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi
          (by nlinarith only [h, Real.pi_pos])
          (by nlinarith only [abs_of_neg h, hhi, Real.pi_pos])
      exact abs_of_nonpos (by linarith only [hpos])
  rw [habs]
  exact hsin

/-- Pair cancellation bound: `‖e^{2πixa} + e^{2πixb}‖ ≤ 2 - 4 * (x(a-b) - u)²`
when `|x(a-b) - u| ≤ 1/2`. -/
theorem norm_phaseWave_add_le (x : ℝ) (a b : ℕ) (u : ℤ)
    (ht : |x * ((a : ℝ) - (b : ℝ)) - (u : ℝ)| ≤ 1 / 2) :
    ‖phaseWave x a + phaseWave x b‖ ≤ 2 - 4 * (x * ((a : ℝ) - (b : ℝ)) - (u : ℝ)) ^ 2 := by
  set t : ℝ := x * ((a : ℝ) - (b : ℝ)) - (u : ℝ)
  set θ : ℝ := 2 * Real.pi * (x * ((a : ℝ) - (b : ℝ)))
  have hfact : phaseWave x a + phaseWave x b =
      phaseWave x b * (Complex.exp ((θ : ℂ) * Complex.I) + 1) := by
    unfold phaseWave
    rw [mul_add, mul_one, ← Complex.exp_add]
    congr 1; congr 1
    dsimp only [θ]; push_cast; ring
  rw [hfact, norm_mul, norm_phaseWave, one_mul]
  have hsq_norm : ‖Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 =
      4 * (Real.cos (Real.pi * t)) ^ 2 := by
    rw [Complex.exp_mul_I]
    have hre : ((Complex.cos θ + Complex.sin θ * Complex.I) + 1).re = Real.cos θ + 1 := by
      simp [Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.mul_re]
    have him : ((Complex.cos θ + Complex.sin θ * Complex.I) + 1).im = Real.sin θ := by
      simp [Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.mul_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos θ + 1) * (Real.cos θ + 1) + Real.sin θ * Real.sin θ =
        2 + 2 * Real.cos θ := by
      nlinarith only [Real.sin_sq_add_cos_sq θ]
    rw [htrig]
    have hθ_eq : θ = 2 * (Real.pi * t) + (u : ℝ) * (2 * Real.pi) := by
      dsimp only [θ, t]; ring
    rw [hθ_eq, Real.cos_add_int_mul_two_pi, Real.cos_two_mul]
    ring
  have hnorm_eq : ‖Complex.exp ((θ : ℂ) * Complex.I) + 1‖ = 2 * |Real.cos (Real.pi * t)| := by
    have hnn : 0 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) + 1‖ := norm_nonneg _
    have hrhs_nn : 0 ≤ 2 * |Real.cos (Real.pi * t)| := by positivity
    have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 =
        (2 * |Real.cos (Real.pi * t)|) ^ 2 := by
      rw [hsq_norm, mul_pow, sq_abs]; norm_num
    nlinarith only [hsq, hnn, hrhs_nn]
  rw [hnorm_eq]
  have hsin_sq : (Real.sin (Real.pi * t)) ^ 2 = 1 - (Real.cos (Real.pi * t)) ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq (Real.pi * t)]
  have hcos_le1 : |Real.cos (Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  have hcos_gap : (Real.sin (Real.pi * t)) ^ 2 ≤ 2 * (1 - |Real.cos (Real.pi * t)|) := by
    rw [hsin_sq]
    nlinarith only [hcos_le1, sq_abs (Real.cos (Real.pi * t)), abs_nonneg (Real.cos (Real.pi * t))]
  have h2t := two_abs_le_abs_sin_pi ht
  have h4t : 4 * t ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h2t 2
    rw [mul_pow, sq_abs, sq_abs] at this
    linarith only [this]
  linarith only [hcos_gap, h4t]

/-- Pull out one pair `(w₁, w₂)` from the character sum to upper-bound `letterModulus`. -/
theorem letterModulus_le_sub_of_pair {d j : ℕ} {x : ℝ}
    {w₁ w₂ : List Bool} (h1 : w₁ ∈ fixedWords d j) (h2 : w₂ ∈ fixedWords d j)
    (hne : w₁ ≠ w₂) (u : ℤ)
    (ht : |x * ((wordCode w₁ : ℝ) - (wordCode w₂ : ℝ)) - (u : ℝ)| ≤ 1 / 2) :
    letterModulus d j x ≤
      1 - 4 * (x * ((wordCode w₁ : ℝ) - (wordCode w₂ : ℝ)) - (u : ℝ)) ^ 2 /
        ((fixedWords d j).card : ℝ) := by
  set S := fixedWords d j
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨w₁, h1⟩)
  set R := (S.erase w₁).erase w₂
  have hw2_er : w₂ ∈ S.erase w₁ := mem_erase.mpr ⟨hne.symm, h2⟩
  have hsum_split : ∑ w ∈ S, phaseWave x (wordCode w) =
      (phaseWave x (wordCode w₁) + phaseWave x (wordCode w₂)) +
      ∑ w ∈ R, phaseWave x (wordCode w) := by
    rw [← add_sum_erase S _ h1, ← add_sum_erase (S.erase w₁) _ hw2_er]
    ring
  have hR_card : (R.card : ℝ) = (S.card : ℝ) - 2 := by
    have h1c : (S.erase w₁).card = S.card - 1 := card_erase_of_mem h1
    have h2c : R.card = (S.erase w₁).card - 1 := card_erase_of_mem hw2_er
    have hge2 : 2 ≤ S.card := by
      have : ({w₁, w₂} : Finset (List Bool)) ⊆ S := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have := card_le_card this
      rwa [card_pair hne] at this
    have : R.card + 2 = S.card := by omega
    have hcast : (R.card : ℝ) + 2 = (S.card : ℝ) := by exact_mod_cast this
    linarith only [hcast]
  have hR_norm : ‖∑ w ∈ R, phaseWave x (wordCode w)‖ ≤ (R.card : ℝ) := by
    calc ‖∑ w ∈ R, phaseWave x (wordCode w)‖
        ≤ ∑ w ∈ R, ‖phaseWave x (wordCode w)‖ := norm_sum_le _ _
      _ = ∑ _w ∈ R, (1 : ℝ) := sum_congr rfl fun w _ => norm_phaseWave _ _
      _ = (R.card : ℝ) := by simp
  have hpair := norm_phaseWave_add_le x (wordCode w₁) (wordCode w₂) u ht
  have htot : ‖∑ w ∈ S, phaseWave x (wordCode w)‖ ≤
      (S.card : ℝ) - 4 * (x * ((wordCode w₁ : ℝ) - (wordCode w₂ : ℝ)) - (u : ℝ)) ^ 2 := by
    rw [hsum_split]
    calc ‖(phaseWave x (wordCode w₁) + phaseWave x (wordCode w₂)) +
            ∑ w ∈ R, phaseWave x (wordCode w)‖
        ≤ ‖phaseWave x (wordCode w₁) + phaseWave x (wordCode w₂)‖ +
          ‖∑ w ∈ R, phaseWave x (wordCode w)‖ := norm_add_le _ _
      _ ≤ (2 - 4 * (x * ((wordCode w₁ : ℝ) - (wordCode w₂ : ℝ)) - (u : ℝ)) ^ 2) +
          ((S.card : ℝ) - 2) := by linarith only [hpair, hR_norm, hR_card]
      _ = (S.card : ℝ) - 4 * (x * ((wordCode w₁ : ℝ) - (wordCode w₂ : ℝ)) - (u : ℝ)) ^ 2 := by
          ring
  unfold letterModulus
  calc ‖∑ w ∈ S, phaseWave x (wordCode w)‖ / (S.card : ℝ)
      ≤ ((S.card : ℝ) - 4 * (x * ((wordCode w₁ : ℝ) - (wordCode w₂ : ℝ)) - (u : ℝ)) ^ 2) /
          (S.card : ℝ) := div_le_div_of_nonneg_right htot hcard_pos.le
    _ = 1 - 4 * (x * ((wordCode w₁ : ℝ) - (wordCode w₂ : ℝ)) - (u : ℝ)) ^ 2 / (S.card : ℝ) := by
        rw [sub_div, div_self hcard_pos.ne']

/-! ## Section 3: Flagship Explicit Phase Gap Theorem -/

/-- Closed-form exponential phase gap constant `1 / (4 * 162 ^ d)`. -/
noncomputable def explicitPhaseGapConst (d : ℕ) : ℝ :=
  1 / (4 * (162 : ℝ) ^ d)

theorem explicitPhaseGapConst_pos (d : ℕ) : 0 < explicitPhaseGapConst d := by
  unfold explicitPhaseGapConst; positivity

/-- **Explicit Phase Gap Theorem** (eliminates `IsCompact.exists_isMaxOn` from `RawPhaseGap.lean`):
for all `0 < j < d` and `1 / (2 * 3 ^ d) ≤ |x| ≤ 1 / 2`,
`letterModulus d j x ≤ Real.exp (-1 / (4 * 162 ^ d))`. -/
theorem explicit_phase_gap {d j : ℕ} (hj : 0 < j) (hd : j < d) {x : ℝ}
    (hx_lo : 1 / (2 * (3 : ℝ) ^ d) ≤ |x|) (hx_hi : |x| ≤ 1 / 2) :
    letterModulus d j x ≤ Real.exp (-explicitPhaseGapConst d) := by
  obtain ⟨w1, w2, h1, h2, hne2, hdiff2⟩ := exists_swap_pow2 hj hd
  obtain ⟨w3, w4, h3, h4, hne3, hdiff3⟩ := exists_swap_pow3 hj hd
  set m : ℕ := j - 1
  set d2 : ℝ := x * ((wordCode w1 : ℝ) - (wordCode w2 : ℝ))
  set d3 : ℝ := x * ((wordCode w3 : ℝ) - (wordCode w4 : ℝ))
  have hd2_eq : d2 = x * (2 : ℝ) ^ m := by
    dsimp only [d2]; rw [hdiff2]; push_cast; ring
  have hd3_eq : d3 = x * (3 : ℝ) ^ m := by
    dsimp only [d3]; rw [hdiff3]; push_cast; ring
  set u2 : ℤ := round d2
  set u3 : ℤ := round d3
  set e2 : ℝ := d2 - (u2 : ℝ)
  set e3 : ℝ := d3 - (u3 : ℝ)
  have he2_le : |e2| ≤ 1 / 2 := abs_sub_round d2
  have he3_le : |e3| ≤ 1 / 2 := abs_sub_round d3
  -- Prove `max |e2| |e3| ≥ 1 / (2 * 9 ^ d)` via bounded Bézout!
  obtain ⟨s, t, hbez, hs_abs, ht_abs⟩ := bezout_pow2_pow3_bounded m
  have hmax_lb : 1 / (2 * (9 : ℝ) ^ d) ≤ max |e2| |e3| := by
    set n : ℤ := s * u2 + t * u3
    have hident : x - (n : ℝ) = (s : ℝ) * e2 + (t : ℝ) * e3 := by
      have hbezR : (s : ℝ) * (2 : ℝ) ^ m + (t : ℝ) * (3 : ℝ) ^ m = 1 := by exact_mod_cast hbez
      dsimp only [n, e2, e3]
      rw [hd2_eq, hd3_eq]
      push_cast
      linear_combination -x * hbezR
    have hxn_lb : 1 / (2 * (3 : ℝ) ^ d) ≤ |x - (n : ℝ)| := by
      by_cases hn0 : n = 0
      · rw [hn0]; simpa using hx_lo
      · have hn_abs : (1 : ℝ) ≤ |(n : ℝ)| := by
          exact_mod_cast (show (1 : ℤ) ≤ |n| by have := abs_pos.mpr hn0; omega)
        have htri : |(n : ℝ)| - |x| ≤ |x - (n : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (n : ℝ) x
          rwa [abs_sub_comm] at this
        have hhalf : 1 / 2 ≤ |x - (n : ℝ)| := by linarith only [hn_abs, hx_hi, htri]
        have hle1 : 1 / (2 * (3 : ℝ) ^ d) ≤ 1 / 2 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          have : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          linarith only [this]
        exact hle1.trans hhalf
    have hst_ub : |x - (n : ℝ)| ≤ (|(s : ℝ)| + |(t : ℝ)|) * max |e2| |e3| := by
      rw [hident]
      calc |(s : ℝ) * e2 + (t : ℝ) * e3|
          ≤ |(s : ℝ) * e2| + |(t : ℝ) * e3| := abs_add_le _ _
        _ = |(s : ℝ)| * |e2| + |(t : ℝ)| * |e3| := by rw [abs_mul, abs_mul]
        _ ≤ |(s : ℝ)| * max |e2| |e3| + |(t : ℝ)| * max |e2| |e3| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
        _ = (|(s : ℝ)| + |(t : ℝ)|) * max |e2| |e3| := (add_mul ..).symm
    have hcoeff_ub : |(s : ℝ)| + |(t : ℝ)| ≤ (3 : ℝ) ^ d := by
      have hsR : |(s : ℝ)| ≤ (3 : ℝ) ^ m := by exact_mod_cast hs_abs
      have htR : |(t : ℝ)| ≤ (2 : ℝ) ^ m := by exact_mod_cast ht_abs
      have h23 : (2 : ℝ) ^ m ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      have hmd : (3 : ℝ) ^ m * 3 ≤ (3 : ℝ) ^ d := by
        calc (3 : ℝ) ^ m * 3 = (3 : ℝ) ^ (m + 1) := (pow_succ 3 m).symm
          _ ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hsR, htR, h23, hmd, (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ m)]
    have h9 : (2 : ℝ) * (3 : ℝ) ^ d * (3 : ℝ) ^ d = 2 * (9 : ℝ) ^ d := by
      have : (3 : ℝ) ^ d * (3 : ℝ) ^ d = (9 : ℝ) ^ d := by
        rw [← mul_pow]; norm_num
      linarith only [this]
    have hprod_le : 1 / (2 * (3 : ℝ) ^ d) ≤ (3 : ℝ) ^ d * max |e2| |e3| :=
      hxn_lb.trans (hst_ub.trans
        (mul_le_mul_of_nonneg_right hcoeff_ub (le_max_of_le_left (abs_nonneg _))))
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ d)
    have hlhs : 2 * (3 : ℝ) ^ d * (1 / (2 * (3 : ℝ) ^ d)) = 1 := by field_simp
    rw [hlhs] at hmul
    calc (1 : ℝ) ≤ 2 * (3 : ℝ) ^ d * ((3 : ℝ) ^ d * max |e2| |e3|) := hmul
      _ = (2 * (3 : ℝ) ^ d * (3 : ℝ) ^ d) * max |e2| |e3| := by ring
      _ = (2 * (9 : ℝ) ^ d) * max |e2| |e3| := by rw [h9]
      _ = max |e2| |e3| * (2 * (9 : ℝ) ^ d) := by ring
  -- Pick whichever swap achieves `max |e2| |e3|` and apply `1 - y ≤ exp (-y)`!
  have hcard_pos : (0 : ℝ) < ((fixedWords d j).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨w1, h1⟩)
  have hcard_le : ((fixedWords d j).card : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast card_fixedWords_le_two_pow d j
  have hgap_bound : explicitPhaseGapConst d ≤
      4 * (max |e2| |e3|) ^ 2 / ((fixedWords d j).card : ℝ) := by
    have hsq : 1 / (4 * (81 : ℝ) ^ d) ≤ (max |e2| |e3|) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hmax_lb 2
      have heq : (1 / (2 * (9 : ℝ) ^ d)) ^ 2 = 1 / (4 * (81 : ℝ) ^ d) := by
        rw [div_pow, one_pow, mul_pow, ← pow_mul, mul_comm d 2, pow_mul]; norm_num
      rwa [heq] at this
    have h162 : (4 * (81 : ℝ) ^ d) * (2 : ℝ) ^ d = 4 * (162 : ℝ) ^ d := by
      have : (81 : ℝ) ^ d * (2 : ℝ) ^ d = (162 : ℝ) ^ d := by
        rw [← mul_pow]; norm_num
      linarith only [this]
    unfold explicitPhaseGapConst
    calc 1 / (4 * (162 : ℝ) ^ d)
        = (1 / (4 * (81 : ℝ) ^ d)) / (2 : ℝ) ^ d := by rw [div_div, h162]
      _ ≤ (1 / (4 * (81 : ℝ) ^ d)) / ((fixedWords d j).card : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hcard_pos hcard_le
      _ ≤ (max |e2| |e3|) ^ 2 / ((fixedWords d j).card : ℝ) :=
          div_le_div_of_nonneg_right hsq hcard_pos.le
      _ ≤ 4 * (max |e2| |e3|) ^ 2 / ((fixedWords d j).card : ℝ) := by
          apply div_le_div_of_nonneg_right _ hcard_pos.le
          nlinarith only [sq_nonneg (max |e2| |e3|)]
  have hmod_le : letterModulus d j x ≤ 1 - explicitPhaseGapConst d := by
    rcases le_total |e2| |e3| with h | h
    · have hp := letterModulus_le_sub_of_pair h3 h4 hne3 u3 he3_le
      rw [max_eq_right h, sq_abs] at hgap_bound
      linarith only [hp, hgap_bound]
    · have hp := letterModulus_le_sub_of_pair h1 h2 hne2 u2 he2_le
      rw [max_eq_left h, sq_abs] at hgap_bound
      linarith only [hp, hgap_bound]
  have hexp : 1 - explicitPhaseGapConst d ≤ Real.exp (-explicitPhaseGapConst d) := by
    linarith only [Real.add_one_le_exp (-explicitPhaseGapConst d)]
  exact hmod_le.trans hexp

end CollatzLab.ExplicitPhaseGap
