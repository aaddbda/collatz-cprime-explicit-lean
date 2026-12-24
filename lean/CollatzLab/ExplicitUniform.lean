/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.InverseTreeCollision
public import CollatzLab.ExplicitRigid
import Mathlib.Tactic

/-!
# Explicit Uniform Noise Regime (Route B Round B4)

Bridges `CollatzLab.ExplicitRigid` (`explicit_uniform_rigid` with closed-form
`uniformRigidConst K α`) to `CollatzLab.ExplicitNoRate` (`NoiseRegime`), eliminating the
abstract `hnoise` assumption from `collision_bound_via_single_sInf` and replacing every
non-explicit `exists_nat_gt` in `CollisionUniform.lean` with closed-form `ceilPos` formulas.

Specialized directly to `q = 2` and `Ring3 m = ZMod (3 ^ m)` (no `Real.rpow` needed).

Boundary note: Unconditional forward Collatz odd and full-`ℕ` density increments are `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace CollatzLab.ExplicitUniform

open Finset Real CollatzLab.InverseTreeCollision CollatzLab.ExplicitRigid

/-! ## Section 1: Explicit Ceilings & Shared Row / Noise Definitions -/

/-- Explicit strictly positive natural strictly greater than `x`. -/
noncomputable def ceilPos (x : ℝ) : ℕ := Nat.ceil (max x 0) + 1

theorem ceilPos_pos (x : ℝ) : 0 < ceilPos x := Nat.succ_pos _

theorem lt_ceilPos (x : ℝ) : x < (ceilPos x : ℝ) := by
  unfold ceilPos
  push_cast
  have h1 : x ≤ max x 0 := le_max_left x 0
  have h2 : max x 0 ≤ (Nat.ceil (max x 0) : ℝ) := Nat.le_ceil _
  linarith only [h1, h2]

theorem logThree_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Ordered list of `CollisionBlock`s. -/
abbrev Rows := List CollisionBlock

/-- Every block in `s` is admissible of width parameter `B`. -/
def GoodRows (B : ℕ) (s : Rows) : Prop := ∀ p ∈ s, AdmissibleRow B p

@[simp] theorem GoodRows.nil (B : ℕ) : GoodRows B [] := by simp [GoodRows]

theorem GoodRows.cons_iff {B : ℕ} {p : CollisionBlock} {s : Rows} :
    GoodRows B (p :: s) ↔ AdmissibleRow B p ∧ GoodRows B s := by
  simp [GoodRows]

theorem GoodRows.append_iff {B : ℕ} {s t : Rows} :
    GoodRows B (s ++ t) ↔ GoodRows B s ∧ GoodRows B t := by
  simp only [GoodRows, List.mem_append]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨hs, ht⟩ p hp; rcases hp with hp | hp
    · exact hs p hp
    · exact ht p hp

/-- Accumulated ternary length `∑ r_i`. -/
def rowsR (s : Rows) : ℕ := (packBlocks s).r

/-- Accumulated binary duration `∑ t_i`. -/
def rowsT (s : Rows) : ℕ := (packBlocks s).t

@[simp] theorem rowsR_nil : rowsR [] = 0 := rfl
@[simp] theorem rowsT_nil : rowsT [] = 0 := rfl
@[simp] theorem rowsR_cons (p : CollisionBlock) (s : Rows) : rowsR (p :: s) = p.r + rowsR s := rfl
@[simp] theorem rowsT_cons (p : CollisionBlock) (s : Rows) : rowsT (p :: s) = p.t + rowsT s := rfl
@[simp] theorem rowsR_append (s t : Rows) : rowsR (s ++ t) = rowsR s + rowsR t := by
  simp [rowsR, packBlocks_append]
@[simp] theorem rowsT_append (s t : Rows) : rowsT (s ++ t) = rowsT s + rowsT t := by
  simp [rowsT, packBlocks_append]

/-- Full ternary entropy `k * log 3`. -/
noncomputable def fullR (k : ℕ) : ℝ := (k : ℝ) * Real.log 3

theorem fullR_nonneg (k : ℕ) : 0 ≤ fullR k :=
  mul_nonneg (Nat.cast_nonneg k) logThree_pos.le

theorem fullR_mono : Monotone fullR :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) logThree_pos.le

@[simp] theorem fullR_zero : fullR 0 = 0 := by simp [fullR]
@[simp] theorem fullR_add (a b : ℕ) : fullR (a + b) = fullR a + fullR b := by
  simp [fullR, add_mul]

/-- Truncated ternary length `min m p.r * log 3`. -/
noncomputable def cutBlock (m : ℕ) (p : CollisionBlock) : ℝ := fullR (min m p.r)

theorem cutBlock_nonneg (m : ℕ) (p : CollisionBlock) : 0 ≤ cutBlock m p := fullR_nonneg _

theorem blockWeight_one (p : CollisionBlock) : 1 ≤ blockWeight p :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem sumBlocks_le_of_le {f g : CollisionBlock → ℝ} (s : Rows) (h : ∀ p, f p ≤ g p) :
    sumBlocks f s ≤ sumBlocks g s := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih => exact add_le_add (h p) ih

theorem weight_ge_len (s : Rows) : (s.length : ℝ) ≤ sumBlocks blockWeight s := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [sumBlocks_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, blockWeight_one p]

theorem row_scale {B : ℕ} {p : CollisionBlock} (hp : AdmissibleRow B p) :
    2 * p.r ≤ p.t + 2 * B ∧ p.t ≤ 8 * p.r + B ∧ 2 ^ p.t ≤ 2 ^ B * p.alphabet.card := by
  have hr := hp.2.1
  rcases hp.2.2 with hs | hl
  · have ht := hs.1
    refine ⟨by omega, by omega, ?_⟩
    exact (pow_le_pow_right₀ (by decide) ht).trans
      (Nat.le_mul_of_pos_right _ (card_pos.mpr p.nonempty))
  · exact ⟨hl.2.1.trans (Nat.le_add_right ..), hl.1.trans (Nat.le_add_right ..), hl.2.2.1⟩

theorem GoodRows.scale {B : ℕ} {s : Rows} (hs : GoodRows B s) :
    2 * rowsR s ≤ rowsT s + 2 * B * s.length ∧
    rowsT s ≤ 8 * rowsR s + B * s.length ∧
    2 ^ rowsT s ≤ 2 ^ (B * s.length) * (packBlocks s).alphabet.card := by
  induction s with
  | nil => simp [rowsR, rowsT, packBlocks, blankBlock]
  | cons p s ih =>
    obtain ⟨hp, hrest⟩ := GoodRows.cons_iff.mp hs
    obtain ⟨h1, h2, h3⟩ := ih hrest
    obtain ⟨a1, a2, a3⟩ := row_scale hp
    simp only [rowsR_cons, rowsT_cons, packBlocks_cons, joinBlock_card, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    refine ⟨by omega, by omega, ?_⟩
    rw [pow_add, pow_add]
    exact (Nat.mul_le_mul a3 h3).trans_eq (by ring)

theorem GoodRows.r_le {B : ℕ} {s : Rows} (hs : GoodRows B s) : rowsR s ≤ rowsT s := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih =>
    obtain ⟨hp, hrest⟩ := GoodRows.cons_iff.mp hs
    exact Nat.add_le_add hp.2.1 (ih hrest)

theorem log_time_le_weight (s : Rows) :
    Real.log (1 + (rowsT s : ℝ)) ≤ sumBlocks blockWeight s := by
  induction s with
  | nil => simp [rowsT, packBlocks, blankBlock]
  | cons p s ih =>
    rw [rowsT_cons, Nat.cast_add, sumBlocks_cons, blockWeight]
    have hmul : 1 + ((p.t : ℝ) + (rowsT s : ℝ)) ≤ (1 + (p.t : ℝ)) * (1 + (rowsT s : ℝ)) := by
      have : 0 ≤ (p.t : ℝ) * (rowsT s : ℝ) := by positivity
      linarith only [this]
    have hlog := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    linarith only [hlog, ih]

theorem GoodRows.energy_le {B : ℕ} {s : Rows} (hs : GoodRows B s) :
    collisionEnergy (packBlocks s) ≤ blockCeiling B * (s.length : ℝ) := by
  induction s with
  | nil => simp [collisionEnergy_blank]
  | cons p s ih =>
    obtain ⟨hp, hrest⟩ := GoodRows.cons_iff.mp hs
    rw [packBlocks_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    linarith only [collisionEnergy_join_le p (packBlocks s),
      collisionEnergy_le_blockCeiling_of_admissible hp, ih hrest]

theorem blockShortfall_pack_bound (s : Rows) :
    fullR (rowsR s) - Real.log ((packBlocks s).alphabet.card : ℝ) ≤
      sumBlocks blockShortfall s := by
  induction s with
  | nil => simp [rowsR, packBlocks, blankBlock]
  | cons p s ih =>
    rw [rowsR_cons, fullR_add, packBlocks_cons, joinBlock_card, Nat.cast_mul,
      Real.log_mul (blockCard_pos p).ne' (blockCard_pos (packBlocks s)).ne', sumBlocks_cons]
    have hs : fullR p.r - Real.log (p.alphabet.card : ℝ) ≤ blockShortfall p := le_max_left _ _
    linarith only [ih, hs]

/-- Height exponent `rowsT s + (2B + 1) * |s|`. -/
def towerHeight (B : ℕ) (s : Rows) : ℕ := rowsT s + (2 * B + 1) * s.length

/-- Per-row net entropy loss rate `(3B + 1) * log 2`. -/
noncomputable def netRate (B : ℕ) : ℝ := (3 * (B : ℝ) + 1) * Real.log 2

theorem netRate_nonneg (B : ℕ) : 0 ≤ netRate B :=
  mul_nonneg (by positivity) logTwo_pos.le

/-- Carry-noise strength matching `CollisionHeights.strength`. -/
noncomputable def strength (B : ℕ) (s : Rows) (q : CollisionBlock) : ℝ :=
  collisionEnergy (packBlocks s) + Real.log ((packBlocks s).alphabet.card : ℝ) -
    fullR (rowsR s) -
    Real.log (1 + (2 : ℝ) ^ towerHeight B s / (3 : ℝ) ^ (rowsR s + q.r))

/-- Interval defect `sumBlocks a s + η * |s| + K - collisionEnergy (packBlocks s)`. -/
noncomputable def slack (a : CollisionBlock → ℝ) (η K : ℝ) (s : Rows) : ℝ :=
  sumBlocks a s + η * (s.length : ℝ) + K - collisionEnergy (packBlocks s)

/-- Uniform nonnegativity of `slack` across all admissible lists. -/
def Covers (B : ℕ) (a : CollisionBlock → ℝ) (η K : ℝ) : Prop :=
  ∀ s, GoodRows B s → 0 ≤ slack a η K s

/-- Sliding noise-regime inequality matching `CollisionUniform.regime`. -/
def NoiseRegime (B m : ℕ) (a : CollisionBlock → ℝ) (α D : ℝ) : Prop :=
  ∀ s t, GoodRows B s → GoodRows B t →
    sumBlocks (cutBlock m) t ≤ fullR (rowsR t) - strength B s (packBlocks t) +
      α * ((t.length : ℝ) + sumBlocks blockWeight t) +
      D * (1 + 2 * (collisionEnergy (packBlocks s) + collisionEnergy (packBlocks t) -
        collisionEnergy (packBlocks (s ++ t))) +
        max (sumBlocks a t - collisionEnergy (packBlocks t)) 0)

/-! ## Section 2: Finite Conditioning & Information Chain Rule -/

section InfoTheory

set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

variable {Ω α β γ α' β' τ : Type*}
  [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype α'] [Fintype β'] [Fintype τ]

/-- First marginal of a joint distribution on `α × β`. -/
noncomputable def fstMarg (Q : α × β → ℝ) (x : α) : ℝ := ∑ y, Q (x, y)

/-- Second marginal of a joint distribution on `α × β`. -/
noncomputable def sndMarg (Q : α × β → ℝ) (y : β) : ℝ := ∑ x, Q (x, y)

/-- Mutual information `I(X; Y) = D_KL(Q ‖ fstMarg Q ⊗ sndMarg Q)`. -/
noncomputable def miGen (Q : α × β → ℝ) : ℝ :=
  klDiv Q (prodLaw (fstMarg Q) (sndMarg Q))

/-- Shear map `(X, Y) ↦ (X + Y, Y)` on any finite additive group. -/
def shearGen {G : Type*} (Q : G × G → ℝ) [Sub G] (z : G × G) : ℝ := Q (z.1 - z.2, z.2)

/-- Pair of two statistics. -/
def pairFn (X : Ω → α) (Y : Ω → β) (v : Ω) : α × β := (X v, Y v)

/-- Two statistics determine each other pointwise. -/
def SameInfo (A : Ω → α) (B : Ω → β) : Prop := ∀ u v, A u = A v ↔ B u = B v

/-- Entropy of a statistic `X` under `Q`. -/
noncomputable def entOf [DecidableEq α] (Q : Ω → ℝ) (X : Ω → α) : ℝ :=
  shannonEnt (pushLaw X Q)

/-- Conditional law of `X` given `P = p` (returns `0` on null strata). -/
noncomputable def condLaw [DecidableEq α] [DecidableEq β]
    (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (p : α) (x : β) : ℝ :=
  pushLaw (pairFn P X) Q (p, x) / pushLaw P Q p

/-- Conditional entropy `H(X | P)`. -/
noncomputable def condEnt [DecidableEq α] [DecidableEq β]
    (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) : ℝ :=
  ∑ p, pushLaw P Q p * shannonEnt (condLaw Q P X p)

private theorem dom_iff_pos_imp {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    Dominated p q ↔ ∀ x, 0 < p x → 0 < q x := by
  constructor
  · intro h x hpx
    exact lt_of_le_of_ne (hq x) fun hqz => hpx.ne' (h x hqz.symm)
  · intro h x hqx
    rcases (hp x).eq_or_lt with hz | hpos
    · exact hz.symm
    · exfalso; linarith only [h x hpos, hqx]

private theorem law_exists_pos {a : α → ℝ} (ha : IsProbLaw a) : ∃ i, 0 < a i := by
  have hne : ∑ i, a i ≠ 0 := by rw [ha.sum_eq_one]; exact one_ne_zero
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact ⟨i, lt_of_le_of_ne (ha.nonneg i) (Ne.symm hi)⟩

theorem fstMarg_isProbLaw {Q : α × β → ℝ} (hQ : IsProbLaw Q) : IsProbLaw (fstMarg Q) where
  nonneg x := sum_nonneg fun y _ => hQ.nonneg (x, y)
  sum_eq_one := (Fintype.sum_prod_type Q).symm.trans hQ.sum_eq_one

theorem sndMarg_isProbLaw {Q : α × β → ℝ} (hQ : IsProbLaw Q) : IsProbLaw (sndMarg Q) where
  nonneg y := sum_nonneg fun x _ => hQ.nonneg (x, y)
  sum_eq_one := by
    change ∑ y, ∑ x, Q (x, y) = 1
    rw [sum_comm]
    exact (Fintype.sum_prod_type Q).symm.trans hQ.sum_eq_one

theorem prodLaw_isProbLaw' {a : α → ℝ} {b : β → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) :
    IsProbLaw (prodLaw a b) where
  nonneg z := mul_nonneg (ha.nonneg z.1) (hb.nonneg z.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [prodLaw, ← mul_sum, hb.sum_eq_one, mul_one, ha.sum_eq_one]

theorem fstMarg_pos {Q : α × β → ℝ} (hQ : IsProbLaw Q) {x : α} {y : β} (h : 0 < Q (x, y)) :
    0 < fstMarg Q x :=
  h.trans_le (single_le_sum (f := fun j => Q (x, j)) (fun _ _ => hQ.nonneg _) (mem_univ y))

theorem sndMarg_pos {Q : α × β → ℝ} (hQ : IsProbLaw Q) {x : α} {y : β} (h : 0 < Q (x, y)) :
    0 < sndMarg Q y :=
  h.trans_le (single_le_sum (f := fun i => Q (i, y)) (fun _ _ => hQ.nonneg _) (mem_univ x))

theorem joint_dom_prod {Q : α × β → ℝ} (hQ : IsProbLaw Q) :
    Dominated Q (prodLaw (fstMarg Q) (sndMarg Q)) := by
  rintro ⟨x, y⟩ hz
  rcases (hQ.nonneg (x, y)).eq_or_lt with h0 | hp
  · exact h0.symm
  · exfalso
    have hpos : 0 < prodLaw (fstMarg Q) (sndMarg Q) (x, y) :=
      mul_pos (fstMarg_pos hQ hp) (sndMarg_pos hQ hp)
    linarith only [hpos, hz]

theorem sum_fstMarg (Q : α × β → ℝ) (g : α → ℝ) :
    ∑ z, Q z * g z.1 = ∑ x, fstMarg Q x * g x := by
  rw [Fintype.sum_prod_type]; simp only [fstMarg, sum_mul]

theorem sum_sndMarg (Q : α × β → ℝ) (g : β → ℝ) :
    ∑ z, Q z * g z.2 = ∑ y, sndMarg Q y * g y := by
  rw [Fintype.sum_prod_type, sum_comm]; simp only [sndMarg, sum_mul]

theorem miGen_nonneg {Q : α × β → ℝ} (hQ : IsProbLaw Q) : 0 ≤ miGen Q :=
  klDiv_nonneg hQ (prodLaw_isProbLaw' (fstMarg_isProbLaw hQ) (sndMarg_isProbLaw hQ))
    (joint_dom_prod hQ)

theorem miGen_ent {Q : α × β → ℝ} (hQ : IsProbLaw Q) :
    miGen Q = shannonEnt (fstMarg Q) + shannonEnt (sndMarg Q) - shannonEnt Q := by
  have hdec : miGen Q = ∑ z, (Q z * Real.log (Q z) - Q z * Real.log (fstMarg Q z.1) -
      Q z * Real.log (sndMarg Q z.2)) := by
    apply sum_congr rfl
    rintro ⟨x, y⟩ _
    rcases (hQ.nonneg (x, y)).eq_or_lt with h0 | hp
    · simp [← h0]
    · have hl := fstMarg_pos hQ hp
      have hr := sndMarg_pos hQ hp
      simp only [prodLaw]
      rw [Real.log_div hp.ne' (mul_pos hl hr).ne', Real.log_mul hl.ne' hr.ne']
      ring
  rw [hdec, sum_sub_distrib, sum_sub_distrib,
    sum_fstMarg Q (fun x => Real.log (fstMarg Q x)),
    sum_sndMarg Q (fun y => Real.log (sndMarg Q y))]
  simp only [shannonEnt, sum_neg_distrib]
  ring

theorem pushLaw_sum [DecidableEq α] (X : Ω → α) (Q : Ω → ℝ) (g : α → ℝ) :
    ∑ x, pushLaw X Q x * g x = ∑ v, Q v * g (X v) := by
  simp only [pushLaw, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype α] in
theorem pushLaw_pos [DecidableEq α] {Q : Ω → ℝ} (hQ : IsProbLaw Q) (X : Ω → α)
    {v : Ω} (hv : 0 < Q v) : 0 < pushLaw X Q (X v) := by
  apply sum_pos'
  · intro i _; split_ifs
    · exact hQ.nonneg _
    · exact le_rfl
  · exact ⟨v, mem_univ _, by simp [hv]⟩

omit [Fintype α] in
theorem pushLaw_pos_iff [DecidableEq α] {Q : Ω → ℝ} (hQ : IsProbLaw Q) (X : Ω → α) (x : α) :
    0 < pushLaw X Q x ↔ ∃ v, X v = x ∧ 0 < Q v := by
  constructor
  · intro h
    obtain ⟨v, _, hv⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    by_cases he : X v = x
    · simp only [he, ite_true] at hv
      exact ⟨v, he, lt_of_le_of_ne (hQ.nonneg _) hv.symm⟩
    · simp [he] at hv
  · rintro ⟨v, rfl, hv⟩; exact pushLaw_pos hQ X hv

theorem pushLaw_id [DecidableEq Ω] (Q : Ω → ℝ) : pushLaw id Q = Q := by
  funext v; simp [pushLaw]

omit [Fintype α] in
theorem pushLaw_subsingleton [DecidableEq α] [Subsingleton α] {Q : Ω → ℝ} (hQ : IsProbLaw Q)
    (P : Ω → α) (x : α) : pushLaw P Q x = 1 := by
  simp [pushLaw, Subsingleton.elim (P _) x, hQ.sum_eq_one]

theorem entOf_subsingleton [DecidableEq α] [Subsingleton α] {Q : Ω → ℝ} (hQ : IsProbLaw Q)
    (P : Ω → α) : entOf Q P = 0 := by
  unfold entOf shannonEnt
  apply sum_eq_zero
  intro x _
  rw [pushLaw_subsingleton hQ P x, Real.log_one, mul_zero, neg_zero]

theorem entOf_eq [DecidableEq α] (X : Ω → α) (Q : Ω → ℝ) :
    entOf Q X = -(∑ v, Q v * Real.log (pushLaw X Q (X v))) := by
  rw [entOf, shannonEnt, sum_neg_distrib, pushLaw_sum X Q (fun x => Real.log (pushLaw X Q x))]

omit [Fintype α] [Fintype β] in
theorem SameInfo.mass [DecidableEq α] [DecidableEq β] {X : Ω → α} {Y : Ω → β}
    (h : SameInfo X Y) (Q : Ω → ℝ) (v : Ω) :
    pushLaw X Q (X v) = pushLaw Y Q (Y v) := by
  apply sum_congr rfl; intro w _; simp only [h w v]

theorem SameInfo.entOf_eq [DecidableEq α] [DecidableEq β] {X : Ω → α} {Y : Ω → β}
    (h : SameInfo X Y) (Q : Ω → ℝ) : entOf Q X = entOf Q Y := by
  rw [ExplicitUniform.entOf_eq, ExplicitUniform.entOf_eq]
  simp only [h.mass Q]

omit [Fintype α] in
theorem fstMarg_pushLaw_pair [DecidableEq α] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) (Q : Ω → ℝ) :
    fstMarg (pushLaw (pairFn X Y) Q) = pushLaw X Q := by
  funext x; unfold fstMarg pushLaw; rw [sum_comm]
  apply sum_congr rfl; intro v _
  by_cases h : X v = x <;> simp [pairFn, h]

omit [Fintype β] in
theorem sndMarg_pushLaw_pair [DecidableEq α] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) (Q : Ω → ℝ) :
    sndMarg (pushLaw (pairFn X Y) Q) = pushLaw Y Q := by
  funext y; unfold sndMarg pushLaw; rw [sum_comm]
  apply sum_congr rfl; intro v _
  by_cases h : Y v = y <;> simp [pairFn, h]

theorem miGen_pushLaw [DecidableEq α] [DecidableEq β]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (X : Ω → α) (Y : Ω → β) :
    miGen (pushLaw (pairFn X Y) Q) = entOf Q X + entOf Q Y - entOf Q (pairFn X Y) := by
  rw [miGen_ent (pushLaw_isProbLaw (pairFn X Y) hQ), fstMarg_pushLaw_pair, sndMarg_pushLaw_pair]
  rfl

theorem condLaw_isProbLaw [DecidableEq α] [DecidableEq β]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) {p : α}
    (hp : 0 < pushLaw P Q p) : IsProbLaw (condLaw Q P X p) where
  nonneg x := div_nonneg ((pushLaw_isProbLaw (pairFn P X) hQ).nonneg _) hp.le
  sum_eq_one := by
    simp only [condLaw, div_eq_mul_inv, ← sum_mul]
    change fstMarg (pushLaw (pairFn P X) Q) p * _ = _
    rw [fstMarg_pushLaw_pair, mul_inv_cancel₀ hp.ne']

omit [Fintype α] [Fintype β] in
theorem condLaw_pos [DecidableEq α] [DecidableEq β]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) {v : Ω} (hv : 0 < Q v) :
    0 < condLaw Q P X (P v) (X v) :=
  div_pos (pushLaw_pos hQ (pairFn P X) hv) (pushLaw_pos hQ P hv)

omit [Fintype β] in
theorem condLaw_pos_iff [DecidableEq α] [DecidableEq β]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) (s : α) (x : β) :
    0 < condLaw Q P X s x ↔ ∃ v, P v = s ∧ X v = x ∧ 0 < Q v := by
  constructor
  · intro h
    have hx : 0 < pushLaw (pairFn P X) Q (s, x) := by
      by_contra! hn
      exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn ((pushLaw_isProbLaw P hQ).nonneg _)) h
    obtain ⟨v, hv, hv'⟩ := (pushLaw_pos_iff hQ _ _).mp hx
    exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv, hv'⟩
  · rintro ⟨v, rfl, rfl, hv⟩; exact condLaw_pos hQ P X hv

theorem condLaw_mul [DecidableEq α] [DecidableEq β]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) (p : α) (x : β) :
    pushLaw P Q p * condLaw Q P X p x = pushLaw (pairFn P X) Q (p, x) := by
  rcases ((pushLaw_isProbLaw P hQ).nonneg p).eq_or_lt with h | h
  · have hz : pushLaw (pairFn P X) Q (p, x) = 0 := by
      apply le_antisymm _ ((pushLaw_isProbLaw (pairFn P X) hQ).nonneg _)
      by_contra! ht
      have hl := fstMarg_pos (pushLaw_isProbLaw (pairFn P X) hQ) ht
      rw [fstMarg_pushLaw_pair] at hl
      exact hl.ne h
    rw [← h, zero_mul, hz]
  · exact mul_div_cancel₀ _ h.ne'

theorem condLaw_sum [DecidableEq α] [DecidableEq β]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) (g : α → β → ℝ) :
    (∑ p, pushLaw P Q p * ∑ x, condLaw Q P X p x * g p x) = ∑ v, Q v * g (P v) (X v) := by
  have he := pushLaw_sum (pairFn P X) Q (fun z => g z.1 z.2)
  rw [Fintype.sum_prod_type] at he
  simp only [mul_sum, ← mul_assoc, condLaw_mul hQ]
  exact he

theorem condEnt_eq [DecidableEq α] [DecidableEq β]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) :
    condEnt Q P X = entOf Q (pairFn P X) - entOf Q P := by
  have he : condEnt Q P X = -(∑ v, Q v * Real.log (condLaw Q P X (P v) (X v))) := by
    simp only [condEnt, shannonEnt, sum_neg_distrib, mul_neg,
      condLaw_sum hQ P X (fun p x => Real.log (condLaw Q P X p x))]
  rw [he, entOf_eq, entOf_eq, neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
  congr 1; apply sum_congr rfl; intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  change Q v * Real.log (pushLaw (pairFn P X) Q (pairFn P X v) / pushLaw P Q (P v)) = _
  rw [Real.log_div (pushLaw_pos hQ (pairFn P X) hv).ne' (pushLaw_pos hQ P hv).ne', mul_sub]

theorem condEnt_le_log_card [DecidableEq α] [DecidableEq β] [Nonempty β]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) :
    condEnt Q P X ≤ Real.log (Fintype.card β : ℝ) := by
  have he : condEnt Q P X ≤ ∑ s, pushLaw P Q s * Real.log (Fintype.card β : ℝ) := by
    apply sum_le_sum; intro s _
    rcases ((pushLaw_isProbLaw P hQ).nonneg s).eq_or_lt with hs | hs
    · simp [← hs]
    exact mul_le_mul_of_nonneg_left (shannonEnt_le_log_card (condLaw_isProbLaw hQ P X hs)) hs.le
  rwa [← sum_mul, (pushLaw_isProbLaw P hQ).sum_eq_one, one_mul] at he

omit [Fintype α] [Fintype β] in
theorem fstMarg_condLaw [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) (p : α) :
    fstMarg (condLaw Q P (pairFn X Y) p) = condLaw Q P X p := by
  funext x
  simp only [fstMarg, condLaw, div_eq_mul_inv, ← sum_mul]
  congr 1; unfold pushLaw; rw [sum_comm]
  apply sum_congr rfl; intro v _
  by_cases hp : P v = p <;> by_cases hx : X v = x <;> simp [pairFn, hp, hx]

omit [Fintype α] [Fintype γ] in
theorem sndMarg_condLaw [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Q : Ω → ℝ) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) (p : α) :
    sndMarg (condLaw Q P (pairFn X Y) p) = condLaw Q P Y p := by
  funext y
  simp only [sndMarg, condLaw, div_eq_mul_inv, ← sum_mul]
  congr 1; unfold pushLaw; rw [sum_comm]
  apply sum_congr rfl; intro v _
  by_cases hp : P v = p <;> by_cases hy : Y v = y <;> simp [pairFn, hp, hy]

omit [Fintype α] [Fintype γ] in
theorem pushLaw_condLaw [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → α) (X : Ω → β) (f : β → γ) (s : α) (Q : Ω → ℝ) :
    pushLaw f (condLaw Q P X s) = condLaw Q P (f ∘ X) s := by
  funext y
  have hi : ∀ (Pr : Prop) [Decidable Pr] (x z : ℝ),
      (if Pr then x * z else 0) = (if Pr then x else 0) * z := by
    intro Pr _ x z; split_ifs <;> simp
  simp only [pushLaw, condLaw, div_eq_mul_inv, hi, ← sum_mul]
  congr 1
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  rw [sum_eq_single (X v)]
  · by_cases h : P v = s <;> simp [pairFn, h]
  · intro x _ hx; simp [pairFn, Ne.symm hx]
  · simp

theorem cond_miGen_eq [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    ∑ p, pushLaw P Q p * miGen (condLaw Q P (pairFn X Y) p) =
      condEnt Q P X + condEnt Q P Y - condEnt Q P (pairFn X Y) := by
  simp only [condEnt, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro p _
  rcases ((pushLaw_isProbLaw P hQ).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  rw [miGen_ent (condLaw_isProbLaw hQ P _ hp), fstMarg_condLaw, sndMarg_condLaw, mul_sub, mul_add]

theorem condEnt_subadditive [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (P : Ω → α) (X : Ω → β) (Y : Ω → γ) :
    condEnt Q P (pairFn X Y) ≤ condEnt Q P X + condEnt Q P Y := by
  rw [← sub_nonneg, ← cond_miGen_eq hQ]
  apply sum_nonneg; intro p _
  rcases ((pushLaw_isProbLaw P hQ).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  exact mul_nonneg hp.le (miGen_nonneg (condLaw_isProbLaw hQ P _ hp))

theorem condEnt_mono [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) {P : Ω → α} {A : Ω → β} (X : Ω → γ)
    (h : ∀ u v, P u = P v → A u = A v) : condEnt Q P X ≤ condEnt Q A X := by
  have h1 : SameInfo (pairFn A P) P := by
    intro u v; simp only [pairFn, Prod.mk.injEq]
    exact ⟨fun hs => hs.2, fun hp => ⟨h u v hp, hp⟩⟩
  have h2 : SameInfo (pairFn A (pairFn P X)) (pairFn P X) := by
    intro u v; simp only [pairFn, Prod.mk.injEq]
    exact ⟨fun hs => hs.2, fun hp => ⟨h u v hp.1, hp⟩⟩
  have he := condEnt_subadditive hQ A P X
  rw [condEnt_eq hQ A (pairFn P X), condEnt_eq hQ A P, h1.entOf_eq, h2.entOf_eq] at he
  rw [condEnt_eq hQ P X]
  linarith only [he]

theorem mi_step [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq τ]
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) {P : Ω → γ} {A : Ω → α} {B : Ω → β}
    {A' : Ω → α'} {B' : Ω → β'} {U X Y : Ω → τ}
    (hp : SameInfo P (pairFn A B))
    (ha : SameInfo A' (pairFn A U)) (hb : SameInfo B' (pairFn B Y))
    (hu : SameInfo (pairFn P U) (pairFn P X)) :
    ∑ p, pushLaw P Q p * miGen (condLaw Q P (pairFn X Y) p) ≤
      miGen (pushLaw (pairFn A' B') Q) - miGen (pushLaw (pairFn A B) Q) := by
  have h1 := condEnt_mono hQ U (P := P) (A := A)
    (fun u v h => congrArg Prod.fst ((hp u v).mp h))
  have h2 := condEnt_mono hQ Y (P := P) (A := B)
    (fun u v h => congrArg Prod.snd ((hp u v).mp h))
  have he : SameInfo (pairFn A' B') (pairFn P (pairFn X Y)) := by
    intro u v
    have hp' := hp u v; have ha' := ha u v; have hb' := hb u v; have hu' := hu u v
    simp only [pairFn, Prod.mk.injEq] at hp' ha' hb' hu' ⊢
    rw [ha', hb']
    constructor
    · rintro ⟨⟨hA, hU⟩, ⟨hB, hY⟩⟩
      have h := hp'.mpr ⟨hA, hB⟩
      exact ⟨h, (hu'.mp ⟨h, hU⟩).2, hY⟩
    · rintro ⟨h, hX, hY⟩
      exact ⟨⟨(hp'.mp h).1, (hu'.mpr ⟨h, hX⟩).2⟩, (hp'.mp h).2, hY⟩
  rw [condEnt_eq hQ, condEnt_eq hQ, hu.entOf_eq, ← ha.entOf_eq] at h1
  rw [condEnt_eq hQ, condEnt_eq hQ, ← hb.entOf_eq] at h2
  rw [cond_miGen_eq hQ, condEnt_eq hQ, condEnt_eq hQ, condEnt_eq hQ,
    miGen_pushLaw hQ, miGen_pushLaw hQ, he.entOf_eq, ← hp.entOf_eq]
  linarith only [h1, h2]

omit [Fintype γ] in
theorem condLaw_shearGen {G : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq γ]
    (P : Ω → γ) (X Y : Ω → G) (Q : Ω → ℝ) (p : γ) :
    shearGen (condLaw Q P (pairFn X Y) p) =
      condLaw Q P (pairFn (fun v => X v + Y v) Y) p := by
  funext z; obtain ⟨x, y⟩ := z
  simp only [shearGen, condLaw]; congr 1
  apply sum_congr rfl; intro v _
  by_cases h : Y v = y <;> simp [pairFn, h, eq_sub_iff_add_eq]

omit [Fintype γ] [Fintype Ω] in
theorem SameInfo.translate {G : Type*} [AddCommGroup G] (P : Ω → γ) (X : Ω → G) (c : γ → G) :
    SameInfo (pairFn P (fun v => X v + c (P v))) (pairFn P X) := by
  intro u v; by_cases h : P u = P v <;> simp [pairFn, h]

end InfoTheory

/-! ## Section 3: `Ring3` Block Coordinates & Prefix Potentials -/

section Ring3Prefix

/-- Block of `D` base-3 digits immediately above the first `k` digits. -/
def blockProj {m : ℕ} (k D : ℕ) (x : Ring3 m) : Ring3 D :=
  ((x.val / 3 ^ k : ℕ) : Ring3 D)

/-- Base-3 carry from the first `k` digits into the next block. -/
def carry3 {k : ℕ} (D : ℕ) (s : Ring3 k × Ring3 k) : Ring3 D :=
  if 3 ^ k ≤ s.1.val + s.2.val then 1 else 0

theorem lowProj_self {m : ℕ} (x : Ring3 m) : lowProj m x = x := ZMod.natCast_zmod_val x

theorem lowProj_add {m k : ℕ} (hk : k ≤ m) (x y : Ring3 m) :
    lowProj k (x + y) = lowProj k x + lowProj k y := by
  unfold lowProj
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hk)

theorem blockProj_add {m k D : ℕ} (h : k + D ≤ m) (x y : Ring3 m) :
    blockProj k D (x + y) = blockProj k D x + blockProj k D y +
      carry3 D (lowProj k x, lowProj k y) := by
  have hk : 0 < 3 ^ k := pow_pos (by decide) _
  have hmod : ∀ a : ℕ, a % 3 ^ m / 3 ^ k % 3 ^ D = a / 3 ^ k % 3 ^ D := fun a => by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self a, ← pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 h)]
  have he : blockProj k D (x + y) = (((x.val + y.val) / 3 ^ k : ℕ) : Ring3 D) := by
    unfold blockProj
    rw [ZMod.natCast_eq_natCast_iff, ZMod.val_add]
    exact hmod _
  rw [he, Nat.add_div hk]
  simp only [blockProj, carry3, lowProj, ZMod.val_natCast, Nat.cast_add]
  split_ifs <;> simp

theorem lowProj_split {m : ℕ} (k D : ℕ) (x y : Ring3 m) :
    lowProj (k + D) x = lowProj (k + D) y ↔
      lowProj k x = lowProj k y ∧ blockProj k D x = blockProj k D y := by
  simp only [lowProj, blockProj, ZMod.natCast_eq_natCast_iff, Nat.ModEq, pow_add]
  constructor
  · intro h
    have h1 := congrArg (fun a : ℕ => a % 3 ^ k) h
    have h2 := congrArg (fun a : ℕ => a / 3 ^ k) h
    simp only [Nat.mod_mul_right_mod] at h1
    simp only [Nat.mod_mul_right_div_self] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [Nat.mod_mul, Nat.mod_mul (x := y.val), h1, h2]

variable {Ω : Type*} {m : ℕ}

theorem lowProj_decompose (X : Ω → Ring3 m) {k l : ℕ} (hk : k ≤ l) :
    SameInfo (lowProj l ∘ X) (pairFn (lowProj k ∘ X) (blockProj k (l - k) ∘ X)) := by
  intro u v
  simp only [Function.comp_apply, pairFn, Prod.mk.injEq]
  have hh := lowProj_split k (l - k) (X u) (X v)
  rw [Nat.add_sub_of_le hk] at hh
  exact hh

theorem lowProj_joint (X Y : Ω → Ring3 m) {k : ℕ} (hk : k ≤ m) :
    SameInfo (pairFn (lowProj k ∘ X) (lowProj k ∘ Y))
      (pairFn (lowProj k ∘ (fun v => X v + Y v)) (lowProj k ∘ Y)) := by
  intro u v
  simp only [pairFn, Prod.mk.injEq, Function.comp_apply, lowProj_add hk]
  by_cases h : lowProj k (Y u) = lowProj k (Y v) <;> simp [h]

/-- Joint past of `(X, Y)` up to digit `k`. -/
def pastProj (k : ℕ) (X Y : Ω → Ring3 m) : Ω → Ring3 k × Ring3 k :=
  pairFn (lowProj k ∘ X) (lowProj k ∘ Y)

/-- Current `(X, Y)` block of length `D` starting at digit `k`. -/
def currentProj (k D : ℕ) (X Y : Ω → Ring3 m) : Ω → Ring3 D × Ring3 D :=
  pairFn (blockProj k D ∘ X) (blockProj k D ∘ Y)

variable [Fintype Ω] {Q : Ω → ℝ} {a : Ring3 m → ℝ}

theorem first_step (hQ : IsProbLaw Q) (X Y : Ω → Ring3 m) {k l : ℕ} (hk : k ≤ l) :
    ∑ s, pushLaw (pastProj k X Y) Q s *
        miGen (condLaw Q (pastProj k X Y) (currentProj k (l - k) X Y) s) ≤
      miGen (pushLaw (pastProj l X Y) Q) - miGen (pushLaw (pastProj k X Y) Q) :=
  mi_step hQ (fun _ _ => Iff.rfl) (lowProj_decompose X hk)
    (lowProj_decompose Y hk) (fun _ _ => Iff.rfl)

theorem sum_step (hQ : IsProbLaw Q) (X Y : Ω → Ring3 m) {k l : ℕ}
    (hk : k ≤ l) (hl : l ≤ m) :
    ∑ s, pushLaw (pastProj k X Y) Q s *
        miGen (shearGen (condLaw Q (pastProj k X Y) (currentProj k (l - k) X Y) s)) ≤
      miGen (pushLaw (pastProj l (fun v => X v + Y v) Y) Q) -
        miGen (pushLaw (pastProj k (fun v => X v + Y v) Y) Q) := by
  let Z := fun v => X v + Y v
  let Xb := blockProj k (l - k) ∘ X
  let Yb := blockProj k (l - k) ∘ Y
  have he : blockProj k (l - k) ∘ Z =
      fun v => Xb v + Yb v + carry3 (l - k) (pastProj k X Y v) := by
    funext v; exact blockProj_add (by omega) _ _
  have hu : SameInfo (pairFn (pastProj k X Y) (blockProj k (l - k) ∘ Z))
      (pairFn (pastProj k X Y) (fun v => Xb v + Yb v)) := by
    rw [he]; exact SameInfo.translate (pastProj k X Y) _ (carry3 _)
  simp only [currentProj, condLaw_shearGen]
  exact mi_step hQ (lowProj_joint X Y (hk.trans hl)) (lowProj_decompose Z hk)
    (lowProj_decompose Y hk) hu

/-- Conditional prefix entropy `H(X_past | Y_past)`. -/
noncomputable def prefixH (X Y : Ω → Ring3 m) (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  entOf Q (pastProj k X Y) - entOf Q (lowProj k ∘ Y)

theorem prefixH_step (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) (k D : ℕ) :
    prefixH X Y Q (k + D) - prefixH X Y Q k ≤
      condEnt Q (pastProj k X Y) (blockProj k D ∘ X) := by
  let P := pastProj k X Y
  let A := blockProj k D ∘ X
  let B := blockProj k D ∘ Y
  have h1 : SameInfo (pastProj (k + D) X Y) (pairFn P (pairFn A B)) := by
    intro u v
    simp only [P, A, B, pastProj, pairFn, Prod.mk.injEq, Function.comp_apply, lowProj_split]
    exact and_and_and_comm
  have h2 : SameInfo (lowProj (k + D) ∘ Y) (pairFn (lowProj k ∘ Y) B) := fun u v => by
    simp only [pairFn, Function.comp_apply, Prod.mk.injEq, lowProj_split, B]
  have he := condEnt_mono hQ B (P := P) (A := lowProj k ∘ Y) (fun _ _ h => congrArg Prod.snd h)
  rw [condEnt_eq hQ (lowProj k ∘ Y) B, ← h2.entOf_eq] at he
  have ht := condEnt_subadditive hQ P A B
  rw [condEnt_eq hQ P (pairFn A B), ← h1.entOf_eq] at ht
  unfold prefixH
  change entOf Q (pastProj (k + D) X Y) - entOf Q (lowProj (k + D) ∘ Y) -
    (entOf Q P - entOf Q (lowProj k ∘ Y)) ≤ condEnt Q P A
  linarith only [he, ht]

theorem prefixH_step_rev (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) (k D : ℕ) :
    prefixH Y X Q (k + D) - prefixH Y X Q k ≤
      condEnt Q (pastProj k X Y) (blockProj k D ∘ Y) := by
  refine (prefixH_step Y X hQ k D).trans (condEnt_mono hQ _ ?_)
  intro u v h; simp only [pastProj, pairFn, Prod.mk.injEq] at h ⊢; exact h.symm

/-- Mean log-likelihood of the observed `X`-prefix under reference law `a`. -/
noncomputable def logMass (X : Ω → Ring3 m) (Q : Ω → ℝ) (a : Ring3 m → ℝ) (k : ℕ) : ℝ :=
  ∑ v, Q v * Real.log (pushLaw (lowProj k) a (lowProj k (X v)))

theorem logMass_step (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) (ha : IsProbLaw a)
    (hs : Dominated (pushLaw X Q) a) (k D : ℕ) :
    (∑ s, pushLaw (pastProj k X Y) Q s *
        ∑ x, condLaw Q (pastProj k X Y) (blockProj k D ∘ X) s x *
          Real.log (condLaw a (lowProj k) (blockProj k D) s.1 x)) =
      logMass X Q a (k + D) - logMass X Q a k := by
  rw [condLaw_sum hQ (pastProj k X Y) (blockProj k D ∘ X)
      (fun s x => Real.log (condLaw a (lowProj k) (blockProj k D) s.1 x)),
    logMass, logMass, ← sum_sub_distrib]
  apply sum_congr rfl; intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  have hdom' := (dom_iff_pos_imp (pushLaw_isProbLaw X hQ).nonneg ha.nonneg).mp hs
  have hx := hdom' _ (pushLaw_pos hQ X hv)
  have he : SameInfo (lowProj (k + D) : Ring3 m → _) (pairFn (lowProj k) (blockProj k D)) :=
    fun _ _ => by simp only [pairFn, Prod.mk.injEq, lowProj_split]
  change Q v * Real.log (pushLaw (pairFn (lowProj k) (blockProj k D)) a
      (pairFn (lowProj k) (blockProj k D) (X v)) / pushLaw (lowProj k) a (lowProj k (X v))) = _
  rw [Real.log_div (pushLaw_pos ha _ hx).ne' (pushLaw_pos ha _ hx).ne', mul_sub, he.mass]

theorem reference_support (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) (ha : IsProbLaw a)
    (hs : Dominated (pushLaw X Q) a) (k D : ℕ) {s : Ring3 k × Ring3 k}
    (h : 0 < pushLaw (pastProj k X Y) Q s) :
    0 < pushLaw (lowProj k) a s.1 ∧
      Dominated (condLaw Q (pastProj k X Y) (blockProj k D ∘ X) s)
        (condLaw a (lowProj k) (blockProj k D) s.1) := by
  have hdom' := (dom_iff_pos_imp (pushLaw_isProbLaw X hQ).nonneg ha.nonneg).mp hs
  have hfst : 0 < pushLaw (lowProj k) a s.1 := by
    obtain ⟨v, rfl, hv⟩ := (pushLaw_pos_iff hQ _ _).mp h
    exact pushLaw_pos ha _ (hdom' _ (pushLaw_pos hQ X hv))
  refine ⟨hfst, (dom_iff_pos_imp
    (condLaw_isProbLaw hQ (pastProj k X Y) (blockProj k D ∘ X) h).nonneg
    (condLaw_isProbLaw ha (lowProj k) (blockProj k D) hfst).nonneg).mpr ?_⟩
  intro x hx
  obtain ⟨v, rfl, rfl, hv⟩ := (condLaw_pos_iff hQ _ _ _ _).mp hx
  exact condLaw_pos ha _ _ (hdom' _ (pushLaw_pos hQ X hv))

/-- Prefix potential at `q = 2`. -/
noncomputable def potential2 (X Y : Ω → Ring3 m) (Q : Ω → ℝ) (a : Ring3 m → ℝ) (k : ℕ) : ℝ :=
  prefixH X Y Q k + 2 * logMass X Q a k

/-- Conditional block score at `q = 2`. -/
noncomputable def score2 (X Y : Ω → Ring3 m) (Q : Ω → ℝ) (a : Ring3 m → ℝ)
    (k D : ℕ) (s : Ring3 k × Ring3 k) : ℝ :=
  let b := condLaw Q (pastProj k X Y) (blockProj k D ∘ X) s
  shannonEnt b + 2 * ∑ x, b x * Real.log (condLaw a (lowProj k) (blockProj k D) s.1 x)

theorem potential2_step (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) (ha : IsProbLaw a)
    (hs : Dominated (pushLaw X Q) a) (k D : ℕ) :
    potential2 X Y Q a (k + D) - potential2 X Y Q a k ≤
      ∑ s, pushLaw (pastProj k X Y) Q s * score2 X Y Q a k D s := by
  have h1 := prefixH_step X Y hQ k D
  have h2 := logMass_step X Y hQ ha hs k D
  unfold condEnt at h1
  simp only [potential2, score2, mul_add, sum_add_distrib]
  have hr : ∀ u v : ℝ, u * (2 * v) = 2 * (u * v) := fun u v => mul_left_comm u 2 v
  simp only [hr, ← mul_sum]
  linarith only [h1, congrArg (fun r : ℝ => 2 * r) h2]

/-- Two prefix mutual informations. -/
noncomputable def info2 (X Y : Ω → Ring3 m) (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  miGen (pushLaw (pastProj k X Y) Q) + miGen (pushLaw (pastProj k (fun v => X v + Y v) Y) Q)

/-- Two mutual informations in one conditional block law. -/
noncomputable def blockInfo (X Y : Ω → Ring3 m) (Q : Ω → ℝ) (k D : ℕ)
    (s : Ring3 k × Ring3 k) : ℝ :=
  let J := condLaw Q (pastProj k X Y) (currentProj k D X Y) s
  miGen J + miGen (shearGen J)

theorem info2_step (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) {k D : ℕ} (h : k + D ≤ m) :
    (∑ s, pushLaw (pastProj k X Y) Q s * blockInfo X Y Q k D s) ≤
      info2 X Y Q (k + D) - info2 X Y Q k := by
  have h1 := first_step hQ X Y (Nat.le_add_right k D)
  have h2 := sum_step hQ X Y (Nat.le_add_right k D) h
  rw [Nat.add_sub_cancel_left] at h1 h2
  simp only [blockInfo, mul_add, sum_add_distrib, info2]
  linarith only [h1, h2]

theorem info2_nonneg (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) (k : ℕ) : 0 ≤ info2 X Y Q k :=
  add_nonneg (miGen_nonneg (pushLaw_isProbLaw _ hQ)) (miGen_nonneg (pushLaw_isProbLaw _ hQ))

theorem info2_le (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ m) :
    info2 X Y Q k ≤ info2 X Y Q l := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← sub_nonneg]
  refine le_trans (sum_nonneg ?_) (info2_step X Y hQ hl)
  intro s _
  rcases ((pushLaw_isProbLaw (pastProj k X Y) hQ).nonneg s).eq_or_lt with hp | hp
  · simp [← hp]
  have hj := condLaw_isProbLaw hQ _ (currentProj k D X Y) hp
  have hsh : IsProbLaw (shearGen (condLaw Q (pastProj k X Y) (currentProj k D X Y) s)) := by
    refine ⟨fun z => hj.nonneg _, ?_⟩
    let e : Ring3 D × Ring3 D ≃ Ring3 D × Ring3 D :=
      ⟨fun p => (p.1 - p.2, p.2), fun p => (p.1 + p.2, p.2), by intro p; simp, by intro p; simp⟩
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hj.sum_eq_one
  exact mul_nonneg hp.le (add_nonneg (miGen_nonneg hj) (miGen_nonneg hsh))

theorem prefixH_zero (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) : prefixH X Y Q 0 = 0 := by
  have : Subsingleton (Ring3 0) := by
    change Subsingleton (ZMod (3 ^ 0)); rw [pow_zero]; infer_instance
  rw [prefixH, entOf_subsingleton hQ, entOf_subsingleton hQ, sub_zero]

theorem potential2_zero (X Y : Ω → Ring3 m) (hQ : IsProbLaw Q) (ha : IsProbLaw a) :
    potential2 X Y Q a 0 = 0 := by
  have : Subsingleton (Ring3 0) := by
    change Subsingleton (ZMod (3 ^ 0)); rw [pow_zero]; infer_instance
  have he : logMass X Q a 0 = 0 := by
    apply sum_eq_zero; intro v _
    rw [pushLaw_subsingleton ha, Real.log_one, mul_zero]
  rw [potential2, prefixH_zero X Y hQ, he, mul_zero, zero_add]

theorem prefixH_end (X Y : Ω → Ring3 m) (Q : Ω → ℝ) :
    prefixH X Y Q m = entOf Q (pairFn X Y) - entOf Q Y := by
  have he : (lowProj m : Ring3 m → Ring3 m) = id := funext lowProj_self
  simp only [prefixH, pastProj, he, Function.id_comp]

theorem info2_end (X Y : Ω → Ring3 m) (Q : Ω → ℝ) :
    info2 X Y Q m = miGen (pushLaw (pairFn X Y) Q) +
      miGen (pushLaw (pairFn (fun v => X v + Y v) Y) Q) := by
  have he : (lowProj m : Ring3 m → Ring3 m) = id := funext lowProj_self
  simp only [info2, pastProj, he, Function.id_comp]

end Ring3Prefix

/-! ## Section 4: `q = 2` Gibbs Coupling & Permutation Mixtures -/

section GibbsTwo

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α]

/-- Quadratic tilted probability vector `a(i)^2 / moment2 a`. -/
noncomputable def tilt2 (a : α → ℝ) (i : α) : ℝ := a i ^ 2 / moment2 a

theorem tilt2_isProbLaw [Nonempty α] {a : α → ℝ} (ha : IsProbLaw a) : IsProbLaw (tilt2 a) where
  nonneg i := div_nonneg (sq_nonneg _) (moment2_pos ha).le
  sum_eq_one := by
    simp only [tilt2, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (moment2_pos ha).ne'

theorem tilt2_pos [Nonempty α] {a : α → ℝ} (ha : IsProbLaw a) {i : α} (hi : 0 < a i) :
    0 < tilt2 a i := div_pos (sq_pos_of_pos hi) (moment2_pos ha)

theorem log_tilt2 [Nonempty α] {a : α → ℝ} (ha : IsProbLaw a) {i : α} (hi : 0 < a i) :
    Real.log (tilt2 a i) = 2 * Real.log (a i) - Real.log (moment2 a) := by
  rw [tilt2, Real.log_div (sq_pos_of_pos hi).ne' (moment2_pos ha).ne', Real.log_pow]
  push_cast; rfl

theorem score2_identity [Nonempty α] {a b : α → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b)
    (hs : Dominated b a) :
    shannonEnt b + 2 * (∑ i, b i * Real.log (a i)) =
      Real.log (moment2 a) - klDiv b (tilt2 a) := by
  have hdom' := (dom_iff_pos_imp hb.nonneg ha.nonneg).mp hs
  have key : klDiv b (tilt2 a) = ∑ i, (b i * Real.log (b i) - 2 * (b i * Real.log (a i)) +
      b i * Real.log (moment2 a)) := by
    apply sum_congr rfl; intro i _
    rcases (hb.nonneg i).eq_or_lt with h | h
    · simp [← h]
    have hai := hdom' i h
    rw [Real.log_div h.ne' (tilt2_pos ha hai).ne', log_tilt2 ha hai]; ring
  rw [key, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hb.sum_eq_one, one_mul]
  simp only [shannonEnt, sum_neg_distrib]; ring

theorem score2_le [Nonempty α] {a b : α → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b)
    (hs : Dominated b a) :
    shannonEnt b + 2 * (∑ i, b i * Real.log (a i)) ≤ Real.log (moment2 a) := by
  rw [score2_identity ha hb hs]
  have hd : Dominated b (tilt2 a) := (dom_iff_pos_imp hb.nonneg (tilt2_isProbLaw ha).nonneg).mpr
    fun i hi => tilt2_pos ha ((dom_iff_pos_imp hb.nonneg ha.nonneg).mp hs i hi)
  exact sub_le_self _ (klDiv_nonneg hb (tilt2_isProbLaw ha) hd)

theorem score2_le_ent {a b : α → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) (hs : Dominated b a) :
    shannonEnt b + 2 * (∑ i, b i * Real.log (a i)) ≤ -shannonEnt b := by
  have hh := klDiv_nonneg hb ha hs
  have hdom' := (dom_iff_pos_imp hb.nonneg ha.nonneg).mp hs
  have hex : klDiv b a = ∑ i, (b i * Real.log (b i) - b i * Real.log (a i)) := by
    apply sum_congr rfl; intro i _
    rcases (hb.nonneg i).eq_or_lt with h | h
    · simp [← h]
    rw [Real.log_div h.ne' (hdom' i h).ne']; ring
  rw [hex, sum_sub_distrib] at hh
  simp only [shannonEnt, sum_neg_distrib]
  linarith only [hh]

theorem cross_ent_lower {a b : α → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) (hs : Dominated a b)
    {t : ℝ} (hcap : ∀ i, b i ≤ Real.exp (-t)) : t ≤ shannonEnt a + klDiv a b := by
  have hdom' := (dom_iff_pos_imp ha.nonneg hb.nonneg).mp hs
  have hsum : ∑ i, a i * Real.log (b i) ≤ ∑ i, a i * (-t) := by
    apply sum_le_sum; intro i _
    rcases (ha.nonneg i).eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hdom' i h)).mpr (hcap i)) h.le
  rw [← sum_mul, ha.sum_eq_one, one_mul] at hsum
  have hkl : shannonEnt a + klDiv a b = -(∑ i, a i * Real.log (b i)) := by
    unfold shannonEnt klDiv
    rw [← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl; intro i _
    rcases (ha.nonneg i).eq_or_lt with h | h
    · simp [← h]
    rw [Real.log_div h.ne' (hdom' i h).ne']; ring
  linarith only [hsum, hkl]

theorem potential2_end {Ω : Type*} [Fintype Ω] {m : ℕ} (X Y : Ω → Ring3 m)
    {Q : Ω → ℝ} {a : Ring3 m → ℝ} (hQ : IsProbLaw Q) (ha : IsProbLaw a)
    (hs : Dominated (pushLaw X Q) a) :
    potential2 X Y Q a m = Real.log (moment2 a) - klDiv (pushLaw X Q) (tilt2 a) -
      miGen (pushLaw (pairFn X Y) Q) := by
  have he : (lowProj m : Ring3 m → Ring3 m) = id := funext lowProj_self
  rw [potential2, prefixH_end, miGen_pushLaw hQ, ← score2_identity ha (pushLaw_isProbLaw X hQ) hs,
    logMass, he, pushLaw_id, pushLaw_sum X Q (fun x => Real.log (a x))]
  simp only [id_eq, entOf]; ring

variable {G : Type*} [Fintype G] [AddCommGroup G] [Nonempty G]

theorem shearGen_sum (Q : G × G → ℝ) (f : G × G → ℝ) :
    ∑ z, shearGen Q z * f z = ∑ z : G × G, Q z * f (z.1 + z.2, z.2) := by
  let e : G × G ≃ G × G :=
    ⟨fun p => (p.1 - p.2, p.2), fun p => (p.1 + p.2, p.2), by intro p; simp, by intro p; simp⟩
  exact Fintype.sum_equiv e _ _ (by intro p; simp [e, shearGen])

theorem shearGen_snd (Q : G × G → ℝ) : sndMarg (shearGen Q) = sndMarg Q := by
  funext y
  simpa [sndMarg, shearGen, sub_eq_add_neg] using
    (Equiv.sum_comp (Equiv.addRight (-y)) (fun x => Q (x, y)))

theorem shearGen_total (Q : G × G → ℝ) : ∑ z, shearGen Q z = ∑ z, Q z := by
  simpa using shearGen_sum Q (fun _ => 1)

theorem shearGen_isProbLaw {Q : G × G → ℝ} (hQ : IsProbLaw Q) : IsProbLaw (shearGen Q) :=
  ⟨fun _ => hQ.nonneg _, (shearGen_total Q).trans hQ.sum_eq_one⟩

/-- Quadratic Gibbs coupling `a(x) b(y) (a*b)(x+y) / moment2 (a*b)`. -/
noncomputable def gibbs2 (a b : G → ℝ) (v : G × G) : ℝ :=
  a v.1 * b v.2 * convolve a b (v.1 + v.2) / moment2 (convolve a b)

theorem gibbs2_sum {a b : G → ℝ} (_ha : IsProbLaw a) (_hb : IsProbLaw b) :
    fstMarg (shearGen (gibbs2 a b)) = tilt2 (convolve a b) := by
  funext z
  have hsum : ∑ y : G, a (z - y) * b y = convolve a b z := rfl
  simp only [fstMarg, shearGen, gibbs2, tilt2, sub_add_cancel, div_eq_mul_inv, ← sum_mul, hsum,
    pow_two]

theorem gibbs2_isProbLaw {a b : G → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) :
    IsProbLaw (gibbs2 a b) where
  nonneg v := div_nonneg
    (mul_nonneg (mul_nonneg (ha.nonneg _) (hb.nonneg _))
      ((isProbLaw_convolve ha hb).nonneg _)) (moment2_pos (isProbLaw_convolve ha hb)).le
  sum_eq_one := by
    rw [← shearGen_total, Fintype.sum_prod_type]
    change ∑ z, fstMarg (shearGen (gibbs2 a b)) z = 1
    rw [gibbs2_sum ha hb]
    exact (tilt2_isProbLaw (isProbLaw_convolve ha hb)).sum_eq_one

private theorem gibbs2_inputs {a b : G → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b)
    (x y : G) (h : 0 < gibbs2 a b (x, y)) :
    0 < a x ∧ 0 < b y ∧ 0 < convolve a b (x + y) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases (ha.nonneg x).eq_or_lt with z | z
    · simp [gibbs2, ← z] at h
    · exact z
  · rcases (hb.nonneg y).eq_or_lt with z | z
    · simp [gibbs2, ← z] at h
    · exact z
  · rcases ((isProbLaw_convolve ha hb).nonneg (x + y)).eq_or_lt with z | z
    · simp [gibbs2, ← z] at h
    · exact z

theorem gibbs2_support {a b : G → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) :
    Dominated (fstMarg (gibbs2 a b)) (tilt2 a) ∧ Dominated (sndMarg (gibbs2 a b)) b := by
  have hQ := gibbs2_isProbLaw ha hb
  constructor
  · refine (dom_iff_pos_imp (fstMarg_isProbLaw hQ).nonneg (tilt2_isProbLaw ha).nonneg).mpr ?_
    intro x hx
    apply tilt2_pos ha
    rcases (ha.nonneg x).eq_or_lt with ha' | ha'
    · exfalso; have : fstMarg (gibbs2 a b) x = 0 := by
        simp [fstMarg, gibbs2, ← ha']
      linarith only [hx, this]
    · exact ha'
  · refine (dom_iff_pos_imp (sndMarg_isProbLaw hQ).nonneg hb.nonneg).mpr ?_
    intro y hy
    rcases (hb.nonneg y).eq_or_lt with hb' | hb'
    · exfalso; have : sndMarg (gibbs2 a b) y = 0 := by
        simp [sndMarg, gibbs2, ← hb']
      linarith only [hy, this]
    · exact hb'

private theorem gibbs2_log_point {a b : G → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b)
    (x y : G) (h : 0 < gibbs2 a b (x, y)) :
    Real.log (moment2 a / moment2 (convolve a b)) =
      (Real.log (fstMarg (gibbs2 a b) x) - Real.log (tilt2 a x)) +
      2 * (Real.log (sndMarg (gibbs2 a b) y) - Real.log (b y)) +
      (Real.log (gibbs2 a b (x, y)) -
        Real.log (prodLaw (fstMarg (gibbs2 a b)) (sndMarg (gibbs2 a b)) (x, y))) +
      (Real.log (shearGen (gibbs2 a b) (x + y, y)) -
        Real.log (prodLaw (fstMarg (shearGen (gibbs2 a b)))
          (sndMarg (shearGen (gibbs2 a b))) (x + y, y))) := by
  obtain ⟨hx, hy, hc⟩ := gibbs2_inputs ha hb x y h
  have hQ := gibbs2_isProbLaw ha hb
  have hL := fstMarg_pos hQ h
  have hR := sndMarg_pos hQ h
  have hS := tilt2_pos (isProbLaw_convolve ha hb) hc
  have hW : Real.log (gibbs2 a b (x, y)) =
      Real.log (a x) + Real.log (b y) + Real.log (convolve a b (x + y)) -
      Real.log (moment2 (convolve a b)) := by
    change Real.log (a x * b y * convolve a b (x + y) / moment2 (convolve a b)) = _
    rw [Real.log_div (mul_pos (mul_pos hx hy) hc).ne'
        (moment2_pos (isProbLaw_convolve ha hb)).ne',
      Real.log_mul (mul_pos hx hy).ne' hc.ne', Real.log_mul hx.ne' hy.ne']
  rw [gibbs2_sum ha hb, shearGen_snd]
  simp only [prodLaw, Real.log_mul hL.ne' hR.ne', Real.log_mul hS.ne' hR.ne',
    Real.log_div (moment2_pos ha).ne' (moment2_pos (isProbLaw_convolve ha hb)).ne',
    log_tilt2 ha hx, log_tilt2 (isProbLaw_convolve ha hb) hc, shearGen, add_sub_cancel_right, hW]
  ring

theorem gibbs2_identity {a b : G → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) :
    Real.log (moment2 a / moment2 (convolve a b)) =
      klDiv (fstMarg (gibbs2 a b)) (tilt2 a) +
      2 * klDiv (sndMarg (gibbs2 a b)) b +
      miGen (gibbs2 a b) + miGen (shearGen (gibbs2 a b)) := by
  let J := gibbs2 a b
  let L : G → ℝ := fun x => Real.log (fstMarg J x) - Real.log (tilt2 a x)
  let R : G → ℝ := fun y => Real.log (sndMarg J y) - Real.log (b y)
  let I : (G × G → ℝ) → G × G → ℝ := fun P z =>
    Real.log (P z) - Real.log (prodLaw (fstMarg P) (sndMarg P) z)
  let c := Real.log (moment2 a / moment2 (convolve a b))
  have hJ := gibbs2_isProbLaw ha hb
  have hpt : ∀ z : G × G, J z * c = J z * L z.1 + 2 * (J z * R z.2) + J z * I J z +
      J z * I (shearGen J) (z.1 + z.2, z.2) := by
    intro z
    rcases (hJ.nonneg z).eq_or_lt with hz | hz
    · change 0 = J z at hz; rw [← hz]; ring
    obtain ⟨x, y⟩ := z
    have hh := gibbs2_log_point ha hb x y hz
    change J (x, y) * c = J (x, y) * L x + 2 * (J (x, y) * R y) + J (x, y) * I J (x, y) +
      J (x, y) * I (shearGen J) (x + y, y)
    change c = L x + 2 * R y + I J (x, y) + I (shearGen J) (x + y, y) at hh
    rw [hh]; ring
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun z _ => hpt z)
  rw [← sum_mul, hJ.sum_eq_one, one_mul, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, sum_fstMarg J L, sum_sndMarg J R, ← shearGen_sum J (I (shearGen J))] at hsum
  have hklL : ∑ x, fstMarg J x * L x = klDiv (fstMarg J) (tilt2 a) := by
    apply sum_congr rfl; intro x _
    rcases ((fstMarg_isProbLaw hJ).nonneg x).eq_or_lt with hx | hx
    · rw [← hx, zero_mul, zero_mul]
    have ht := (dom_iff_pos_imp (fstMarg_isProbLaw hJ).nonneg (tilt2_isProbLaw ha).nonneg).mp
      (gibbs2_support ha hb).1 x hx
    simp only [L]; rw [Real.log_div hx.ne' ht.ne']
  have hklR : ∑ y, sndMarg J y * R y = klDiv (sndMarg J) b := by
    apply sum_congr rfl; intro y _
    rcases ((sndMarg_isProbLaw hJ).nonneg y).eq_or_lt with hy | hy
    · rw [← hy, zero_mul, zero_mul]
    have hby := (dom_iff_pos_imp (sndMarg_isProbLaw hJ).nonneg hb.nonneg).mp
      (gibbs2_support ha hb).2 y hy
    simp only [R]; rw [Real.log_div hy.ne' hby.ne']
  have hmi1 : ∑ z, J z * I J z = miGen J := by
    apply sum_congr rfl; intro z _
    rcases (hJ.nonneg z).eq_or_lt with hz | hz
    · change 0 = J z at hz; rw [← hz, zero_mul, zero_mul]
    have hp := (dom_iff_pos_imp hJ.nonneg
      (prodLaw_isProbLaw' (fstMarg_isProbLaw hJ) (sndMarg_isProbLaw hJ)).nonneg).mp
      (joint_dom_prod hJ) z hz
    simp only [I]; rw [Real.log_div hz.ne' hp.ne']
  have hmi2 : ∑ z, shearGen J z * I (shearGen J) z = miGen (shearGen J) := by
    have hsJ := shearGen_isProbLaw hJ
    apply sum_congr rfl; intro z _
    rcases (hsJ.nonneg z).eq_or_lt with hz | hz
    · change 0 = shearGen J z at hz; rw [← hz, zero_mul, zero_mul]
    have hp := (dom_iff_pos_imp hsJ.nonneg
      (prodLaw_isProbLaw' (fstMarg_isProbLaw hsJ) (sndMarg_isProbLaw hsJ)).nonneg).mp
      (joint_dom_prod hsJ) z hz
    simp only [I]; rw [Real.log_div hz.ne' hp.ne']
  rw [hklL, hklR, hmi1, hmi2] at hsum
  exact hsum

theorem gibbs2_nonneg {a b : G → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) :
    0 ≤ Real.log (moment2 a / moment2 (convolve a b)) := by
  have hJ := gibbs2_isProbLaw ha hb
  obtain ⟨hl, hr⟩ := gibbs2_support ha hb
  rw [gibbs2_identity ha hb]
  exact add_nonneg (add_nonneg (add_nonneg (klDiv_nonneg (fstMarg_isProbLaw hJ)
      (tilt2_isProbLaw ha) hl)
    (mul_nonneg (by norm_num) (klDiv_nonneg (sndMarg_isProbLaw hJ) hb hr)))
    (miGen_nonneg hJ)) (miGen_nonneg (shearGen_isProbLaw hJ))

theorem gibbs2_support_and_loss {a b : G → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) :
    Dominated (fstMarg (gibbs2 a b)) a ∧
      Real.log (moment2 (convolve a b)) ≤
        Real.log (moment2 a) - klDiv (fstMarg (gibbs2 a b)) (tilt2 a) - miGen (gibbs2 a b) := by
  have hJ := gibbs2_isProbLaw ha hb
  obtain ⟨hl, hr⟩ := gibbs2_support ha hb
  constructor
  · refine (dom_iff_pos_imp (fstMarg_isProbLaw hJ).nonneg ha.nonneg).mpr ?_
    intro x hx
    have ht := (dom_iff_pos_imp (fstMarg_isProbLaw hJ).nonneg (tilt2_isProbLaw ha).nonneg).mp
      hl x hx
    rcases (ha.nonneg x).eq_or_lt with h0 | hp
    · simp [tilt2, ← h0] at ht
    · exact hp
  · have he := gibbs2_identity ha hb
    rw [Real.log_div (moment2_pos ha).ne' (moment2_pos (isProbLaw_convolve ha hb)).ne'] at he
    have h1 := klDiv_nonneg (sndMarg_isProbLaw hJ) hb hr
    have h2 := miGen_nonneg (shearGen_isProbLaw hJ)
    linarith only [he, h1, h2]

theorem gibbs2_estimates {a b : G → ℝ} (ha : IsProbLaw a) (hb : IsProbLaw b) {t : ℝ}
    (ht : ∀ y, b y ≤ Real.exp (-t)) :
    let Q := gibbs2 a b
    let L := Real.log (moment2 a / moment2 (convolve a b))
    miGen Q + miGen (shearGen Q) ≤ 2 * L ∧
      t - L ≤ shannonEnt Q - shannonEnt (fstMarg Q) := by
  have hQ := gibbs2_isProbLaw ha hb
  obtain ⟨hl, hr⟩ := gibbs2_support ha hb
  have hx := klDiv_nonneg (fstMarg_isProbLaw hQ) (tilt2_isProbLaw ha) hl
  have hy := klDiv_nonneg (sndMarg_isProbLaw hQ) hb hr
  have he := gibbs2_identity ha hb
  have hm := miGen_nonneg hQ
  have hms := miGen_nonneg (shearGen_isProbLaw hQ)
  refine ⟨by linarith only [he, hx, hy, hm, hms], ?_⟩
  linarith only [he, hx, hy, hms, miGen_ent hQ,
    cross_ent_lower (sndMarg_isProbLaw hQ) hb hr ht]

theorem pushLaw_pair_fst_snd [DecidableEq G] (Q : G × G → ℝ) :
    pushLaw (pairFn Prod.fst Prod.snd) Q = Q := pushLaw_id Q

theorem pushLaw_shear_pair [DecidableEq G] (Q : G × G → ℝ) :
    pushLaw (pairFn (fun z : G × G => z.1 + z.2) Prod.snd) Q = shearGen Q := by
  funext z; obtain ⟨x, y⟩ := z
  unfold pushLaw
  rw [sum_eq_single (x - y, y)]
  · simp [pairFn, shearGen]
  · rintro ⟨u, v⟩ _ hn
    by_cases h : v = y
    · subst v
      simp [pairFn, show u + y ≠ x from mt eq_sub_iff_add_eq.mpr
        (fun h' => hn (Prod.ext h' rfl))]
    · simp [pairFn, h]
  · simp

theorem pushLaw_fst [DecidableEq G] (Q : G × G → ℝ) : pushLaw Prod.fst Q = fstMarg Q := by
  rw [← fstMarg_pushLaw_pair (Y := Prod.snd), pushLaw_pair_fst_snd]

theorem pushLaw_snd [DecidableEq G] (Q : G × G → ℝ) : pushLaw Prod.snd Q = sndMarg Q := by
  rw [← sndMarg_pushLaw_pair (X := Prod.fst), pushLaw_pair_fst_snd]

/-- Jensen bound: a finite mixture of permutations never increases `moment2`. -/
theorem mixture_of_permutations_sq {ι β : Type*} [Fintype ι] [Fintype β]
    {a : β → ℝ} (_ha : IsProbLaw a) {w : ι → ℝ} (hw : IsProbLaw w) (e : ι → Equiv.Perm β) :
    moment2 (fun x => ∑ i, w i * a (e i x)) ≤ moment2 a := by
  have hpt : ∀ x : β, (∑ i, w i * a (e i x)) ^ 2 ≤ ∑ i, w i * a (e i x) ^ 2 := fun x => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * a (e i x))
    have hL : ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * a (e i x)) = ∑ i, w i * a (e i x) :=
      sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw.nonneg i)]
    have hR1 : ∑ i, Real.sqrt (w i) ^ 2 = 1 := by
      calc ∑ i, Real.sqrt (w i) ^ 2 = ∑ i, w i :=
            sum_congr rfl fun i _ => Real.sq_sqrt (hw.nonneg i)
        _ = 1 := hw.sum_eq_one
    have hR2 : ∑ i, (Real.sqrt (w i) * a (e i x)) ^ 2 = ∑ i, w i * a (e i x) ^ 2 :=
      sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hw.nonneg i)]
    rw [hL, hR1, hR2, one_mul] at hcs
    exact hcs
  refine (sum_le_sum fun x _ => hpt x).trans_eq ?_
  rw [sum_comm]
  have he : ∀ i : ι, ∑ x, w i * a (e i x) ^ 2 = w i * moment2 a := fun i => by
    rw [← mul_sum]
    exact congrArg (w i * ·) (Equiv.sum_comp (e i) (fun x => a x ^ 2))
  simp only [he, ← sum_mul, hw.sum_eq_one, one_mul]

end GibbsTwo

/-! ## Section 5: Local Rigidity Pricing, Sliding Window & Profile -/

section SlidingProfile

/-- Uniform rigidity predicate matching `ExplicitRigid.explicit_uniform_rigid`. -/
def RigidProp (K : ℕ) (α T : ℝ) : Prop :=
  ∀ D ≤ K, ∀ k ≤ D, ∀ J : Coupling D, IsProbLaw J →
    α ≤ shannonEnt (pushLaw (lowProj k) (rightMarg J)) →
    T * (mutualInfo J + mutualInfo (shearCoupling J)) ≤ 1 →
    (D : ℝ) * Real.log 3 - (k : ℝ) * Real.log 3 - 1 ≤ shannonEnt (leftMarg J)

/-- Direct wiring from `ExplicitRigid.explicit_uniform_rigid`! -/
theorem rigidProp_of_explicit_uniform_rigid (K : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < uniformRigidConst K α ∧ RigidProp K α (uniformRigidConst K α) :=
  explicit_uniform_rigid K hα

theorem score_point {D k K : ℕ} {α T M γ P : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hM : 0 < M) (hγ : 0 ≤ γ)
    (hr : RigidProp K α T) (hD : D ≤ K) (hk : k ≤ D) (hm : (k : ℝ) * Real.log 3 + 1 ≤ M)
    (hP : M + γ * M ≤ P) {J : Coupling D} (hJ : IsProbLaw J) {a : Ring3 D → ℝ}
    (ha : IsProbLaw a) (hs : Dominated (leftMarg J) a)
    (hc : (D : ℝ) * Real.log 3 + Real.log (moment2 a) ≤ P) :
    (D : ℝ) * Real.log 3 + (shannonEnt (leftMarg J) + 2 * (∑ x, leftMarg J x * Real.log (a x))) ≤
      P + γ * α - γ * shannonEnt (pushLaw (lowProj k) (rightMarg J)) +
        γ * M * T * (mutualInfo J + mutualInfo (shearCoupling J)) := by
  let H := shannonEnt (pushLaw (lowProj k) (rightMarg J))
  let I := mutualInfo J + mutualInfo (shearCoupling J)
  have h1 := score2_le ha (leftMarg_isProbLaw hJ) hs
  have h2 := score2_le_ent ha (leftMarg_isProbLaw hJ) hs
  have hh : H ≤ M := by
    have hv := shannonEnt_le_log_card (pushLaw_isProbLaw (lowProj k) (rightMarg_isProbLaw hJ))
    change H ≤ Real.log (Fintype.card (ZMod (3 ^ k)) : ℝ) at hv
    rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hv
    exact hv.trans (by linarith only [hm])
  have hi : 0 ≤ I := add_nonneg (mutualInfo_nonneg hJ)
    (mutualInfo_nonneg (shearCoupling_isProbLaw hJ))
  have ht := mul_nonneg hT.le hi
  have hpen := mul_nonneg (mul_nonneg hγ hM.le) ht
  by_cases he : H ≤ α
  · linarith only [h1, hc, hpen, mul_le_mul_of_nonneg_left he hγ]
  have hu := mul_le_mul_of_nonneg_left hh hγ
  by_cases hf : T * I ≤ 1
  · have h3 := hr D hD k hk J hJ (le_of_not_ge he) hf
    linarith only [h2, h3, hpen, hu, hP, hm, mul_nonneg hγ hα.le]
  · have h3 := mul_le_mul_of_nonneg_left (le_of_not_ge hf) (mul_nonneg hγ hM.le)
    linarith only [h1, hc, h3, hu, mul_nonneg hγ hα.le]

/-- Exposed head entropy of the next `k` noise digits. -/
noncomputable def headH {Ω : Type*} [Fintype Ω] {m : ℕ} (X Y : Ω → Ring3 m)
    (Q : Ω → ℝ) (j D k : ℕ) (s : Ring3 j × Ring3 j) : ℝ :=
  shannonEnt (pushLaw (lowProj k) (condLaw Q (pastProj j X Y) (blockProj j D ∘ Y) s))

theorem head_step {Ω : Type*} [Fintype Ω] {m j D k : ℕ} (X Y : Ω → Ring3 m)
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) (hk : k ≤ D) :
    prefixH Y X Q (j + k) - prefixH Y X Q j ≤
      ∑ s, pushLaw (pastProj j X Y) Q s * headH X Y Q j D k s := by
  refine (prefixH_step_rev X Y hQ j k).trans_eq ?_
  have he : lowProj k ∘ blockProj j D ∘ Y = blockProj j k ∘ Y := by
    funext v
    simp only [Function.comp_apply, lowProj, blockProj, ZMod.val_natCast,
      ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hk)
  simp only [headH, pushLaw_condLaw, he]
  rfl

/-- Conditional second-moment cap at position `j` and block length `D`. -/
def AtCost {m : ℕ} (a : Ring3 m → ℝ) (j D : ℕ) (P : ℝ) : Prop :=
  ∀ s : Ring3 j, 0 < pushLaw (lowProj j) a s →
    (D : ℝ) * Real.log 3 + Real.log (moment2 (condLaw a (lowProj j) (blockProj j D) s)) ≤ P

/-- Forward difference `f (j + t) - f j`. -/
def stepDiff (f : ℕ → ℝ) (j t : ℕ) : ℝ := f (j + t) - f j

theorem stepDiff_sum (f : ℕ → ℝ) (j t u : ℕ) :
    stepDiff f j (t + u) = stepDiff f j t + stepDiff f (j + t) u := by
  simp only [stepDiff, add_assoc]; ring

/-- Running profit `fullR k + potential2`. -/
noncomputable def profit {Ω : Type*} [Fintype Ω] {m : ℕ} (X Y : Ω → Ring3 m)
    (Q : Ω → ℝ) (a : Ring3 m → ℝ) (k : ℕ) : ℝ :=
  fullR k + potential2 X Y Q a k

/-- Running noise entropy deficit `fullR k - prefixH Y X`. -/
noncomputable def deficit {Ω : Type*} [Fintype Ω] {m : ℕ} (X Y : Ω → Ring3 m)
    (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  fullR k - prefixH Y X Q k

theorem profit_diff {Ω : Type*} [Fintype Ω] {m : ℕ} (X Y : Ω → Ring3 m)
    (Q : Ω → ℝ) (a : Ring3 m → ℝ) (j D : ℕ) :
    stepDiff (profit X Y Q a) j D = fullR D + stepDiff (potential2 X Y Q a) j D := by
  simp only [stepDiff, profit, fullR_add]; ring

theorem deficit_diff {Ω : Type*} [Fintype Ω] {m : ℕ} (X Y : Ω → Ring3 m)
    (Q : Ω → ℝ) (j D : ℕ) :
    stepDiff (deficit X Y Q) j D = fullR D - stepDiff (prefixH Y X Q) j D := by
  simp only [stepDiff, deficit, fullR_add]; ring

theorem deficit_mono {Ω : Type*} [Fintype Ω] {m : ℕ} (X Y : Ω → Ring3 m)
    {Q : Ω → ℝ} (hQ : IsProbLaw Q) : Monotone (deficit X Y Q) := by
  intro j l hj
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hj
  have he := (prefixH_step_rev X Y hQ j D).trans
    (condEnt_le_log_card hQ (pastProj j X Y) (blockProj j D ∘ Y))
  change _ ≤ Real.log (Fintype.card (ZMod (3 ^ D)) : ℝ) at he
  rw [ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at he
  apply sub_nonneg.mp
  change 0 ≤ stepDiff (deficit X Y Q) j D
  rw [deficit_diff]
  exact sub_nonneg.mpr he

theorem basic_step {Ω : Type*} [Fintype Ω] {m j D : ℕ} (X Y : Ω → Ring3 m)
    {Q : Ω → ℝ} {a : Ring3 m → ℝ} {P : ℝ}
    (hQ : IsProbLaw Q) (ha : IsProbLaw a) (hs : Dominated (pushLaw X Q) a)
    (hc : AtCost a j D P) : stepDiff (profit X Y Q a) j D ≤ P := by
  rw [profit_diff, add_comm, ← le_sub_iff_add_le]
  apply (potential2_step X Y hQ ha hs j D).trans
  let w := pushLaw (pastProj j X Y) Q
  have hw := pushLaw_isProbLaw (pastProj j X Y) hQ
  refine le_trans (sum_le_sum (g := fun s => w s * (P - fullR D)) ?_) ?_
  · intro s _
    rcases (hw.nonneg s).eq_or_lt with h | h
    · simp [w, ← h]
    obtain ⟨hp, hb⟩ := reference_support X Y hQ ha hs j D h
    apply mul_le_mul_of_nonneg_left _ h.le
    have he := score2_le (condLaw_isProbLaw ha _ _ hp)
      (condLaw_isProbLaw hQ (pastProj j X Y) (blockProj j D ∘ X) h) hb
    exact he.trans (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hc _ hp))
  · rw [← sum_mul]; exact le_of_eq (by unfold w; rw [hw.sum_eq_one, one_mul])

theorem priced_step {Ω : Type*} [Fintype Ω] {m j D k K : ℕ} (X Y : Ω → Ring3 m)
    {Q : Ω → ℝ} {a : Ring3 m → ℝ} {P α T M γ : ℝ}
    (hQ : IsProbLaw Q) (ha : IsProbLaw a) (hs : Dominated (pushLaw X Q) a)
    (hc : AtCost a j D P) (hj : j + D ≤ m)
    (hα : 0 < α) (hT : 0 < T) (hM : 0 < M) (hγ : 0 ≤ γ) (hr : RigidProp K α T)
    (hD : D ≤ K) (hk : k ≤ D) (hm : fullR k + 1 ≤ M) (hP : M + γ * M ≤ P) :
    stepDiff (profit X Y Q a) j D + γ * (fullR k - stepDiff (deficit X Y Q) j k) ≤
      P + γ * α + γ * M * T * stepDiff (info2 X Y Q) j D := by
  let w := pushLaw (pastProj j X Y) Q
  let S := score2 X Y Q a j D
  let U := blockInfo X Y Q j D
  let H := headH X Y Q j D k
  have hw := pushLaw_isProbLaw (pastProj j X Y) hQ
  have hpt : ∀ s : Ring3 j × Ring3 j, 0 < w s →
      S s + γ * H s ≤ P + γ * α - fullR D + γ * M * T * U s := by
    intro s hp
    obtain ⟨hz, hb⟩ := reference_support X Y hQ ha hs j D hp
    have hJ : IsProbLaw (condLaw Q (pastProj j X Y) (currentProj j D X Y) s) :=
      condLaw_isProbLaw hQ (pastProj j X Y) (currentProj j D X Y) hp
    have hA := condLaw_isProbLaw ha (lowProj j) (blockProj j D) hz
    have hdom : Dominated (leftMarg (condLaw Q (pastProj j X Y) (currentProj j D X Y) s))
        (condLaw a (lowProj j) (blockProj j D) s.1) := by
      change Dominated (fstMarg (condLaw Q (pastProj j X Y)
        (pairFn (blockProj j D ∘ X) (blockProj j D ∘ Y)) s)) _
      rw [fstMarg_condLaw]; exact hb
    have he := score_point hα hT hM hγ hr hD hk hm hP hJ hA hdom (hc _ hz)
    have hL : leftMarg (condLaw Q (pastProj j X Y) (currentProj j D X Y) s) =
        condLaw Q (pastProj j X Y) (blockProj j D ∘ X) s :=
      fstMarg_condLaw Q (pastProj j X Y) (blockProj j D ∘ X) (blockProj j D ∘ Y) s
    have hR : rightMarg (condLaw Q (pastProj j X Y) (currentProj j D X Y) s) =
        condLaw Q (pastProj j X Y) (blockProj j D ∘ Y) s :=
      sndMarg_condLaw Q (pastProj j X Y) (blockProj j D ∘ X) (blockProj j D ∘ Y) s
    rw [hL, hR] at he
    change S s + γ * H s ≤ P + γ * α - fullR D + γ * M * T * U s
    have hS : S s = shannonEnt (condLaw Q (pastProj j X Y) (blockProj j D ∘ X) s) +
        2 * ∑ x, condLaw Q (pastProj j X Y) (blockProj j D ∘ X) s x *
          Real.log (condLaw a (lowProj j) (blockProj j D) s.1 x) := rfl
    have hH : H s = shannonEnt (pushLaw (lowProj k)
        (condLaw Q (pastProj j X Y) (blockProj j D ∘ Y) s)) := rfl
    have hU : U s = mutualInfo (condLaw Q (pastProj j X Y) (currentProj j D X Y) s) +
        mutualInfo (shearCoupling (condLaw Q (pastProj j X Y) (currentProj j D X Y) s)) := rfl
    have hFD : fullR D = (D : ℝ) * Real.log 3 := rfl
    rw [hS, hH, hU, hFD]
    linarith only [he]
  have hsum : (∑ s, w s * S s) + γ * ∑ s, w s * H s ≤
      (∑ s, w s) * (P + γ * α - fullR D) + γ * M * T * ∑ s, w s * U s := by
    rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum; intro s _
    rcases (hw.nonneg s).eq_or_lt with hp | hp
    · change 0 = w s at hp; rw [← hp]; norm_num
    linarith only [mul_le_mul_of_nonneg_left (hpt s hp) hp.le]
  rw [hw.sum_eq_one, one_mul] at hsum
  rw [profit_diff, deficit_diff, sub_sub_cancel]
  have hs0 := potential2_step X Y hQ ha hs j D
  have hh := head_step (j := j) X Y hQ hk
  have hu := info2_step X Y hQ hj
  change stepDiff (potential2 X Y Q a) j D ≤ ∑ s, w s * S s at hs0
  change stepDiff (prefixH Y X Q) j k ≤ ∑ s, w s * H s at hh
  change ∑ s, w s * U s ≤ stepDiff (info2 X Y Q) j D at hu
  linarith only [hs0, hsum, mul_le_mul_of_nonneg_left hh hγ,
    mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg hγ hM.le) hT.le)]

theorem sliding_sum (f : ℕ → ℝ) (n D : ℕ) :
    ∑ i ∈ range n, (f (i + D) - f i) = ∑ i ∈ range D, (f (n + i) - f i) := by
  have ha := sum_range_add f n D
  have hb := sum_range_add f D n
  rw [Nat.add_comm D n] at hb
  rw [sum_sub_distrib, sum_sub_distrib]
  have he : ∑ i ∈ range n, f (i + D) = ∑ i ∈ range n, f (D + i) :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm]
  linarith only [ha, hb, he]

theorem sliding_upper (f : ℕ → ℝ) (n D : ℕ)
    (h : ∀ k ≤ n + D, 0 ≤ f k ∧ f k ≤ f (n + D)) :
    ∑ i ∈ range n, (f (i + D) - f i) ≤ (D : ℝ) * f (n + D) := by
  rw [sliding_sum]
  have hh : ∑ i ∈ range D, (f (n + i) - f i) ≤ ∑ _i ∈ range D, f (n + D) := by
    apply sum_le_sum; intro i hi
    have hi' := mem_range.mp hi
    exact (sub_le_self _ (h i (by omega)).1).trans (h (n + i) (by omega)).2
  simpa only [sum_const, card_range, nsmul_eq_mul] using hh

theorem slide_lower (f : ℕ → ℝ) {n l : ℕ} {B : ℝ} (hf : f 0 = 0)
    (hb : ∀ j t, j + t ≤ n + l → stepDiff f j t ≤ B * (t : ℝ)) :
    (l : ℝ) * (f (n + l) - B * (l : ℝ)) ≤ ∑ i ∈ range n, stepDiff f i l := by
  simp only [stepDiff]
  rw [sliding_sum]
  have he : ∑ _i ∈ range l, (f (n + l) - B * (l : ℝ)) = (l : ℝ) * (f (n + l) - B * (l : ℝ)) := by
    simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← he]
  apply sum_le_sum; intro i hi
  have hi' := mem_range.mp hi
  have h1 := hb 0 i (by omega)
  have h2 := hb (n + i) (l - i) (by omega)
  rw [stepDiff, zero_add, hf] at h1
  rw [stepDiff, show n + i + (l - i) = n + l by omega, Nat.cast_sub hi'.le] at h2
  linarith only [h1, h2]

structure Scores (n : ℕ) (f g a w u e : ℕ → ℝ) (B M : ℝ) : Prop where
  fzero : f 0 = 0
  gzero : g 0 = 0
  ezero : e 0 = 0
  gmono : ∀ j ≤ n, 0 ≤ g j ∧ g j ≤ g n
  amono : ∀ j ≤ n, 0 ≤ a j ∧ a j ≤ a n
  wmono : ∀ j ≤ n, 0 ≤ w j ∧ w j ≤ w n
  umono : ∀ j ≤ n, 0 ≤ u j ∧ u j ≤ u n
  fcap : ∀ j t, j + t ≤ n → stepDiff f j t ≤ B * (t : ℝ)
  ecap : ∀ j t, j + t ≤ n → stepDiff e j t ≤ M * (t : ℝ)

def Bills (n l : ℕ) (f g a w u e : ℕ → ℝ) (α γ T : ℝ) : Prop :=
  ∀ i, i + l ≤ n →
    stepDiff f i l + γ * (l : ℝ) * (stepDiff e i 1 - stepDiff g i 1) ≤
      stepDiff a i l + γ * (l : ℝ) * α + γ * α * stepDiff w i l +
        γ * (l : ℝ) * T * stepDiff u i l

noncomputable def slideFee (B M γ : ℝ) (l : ℕ) : ℝ := (M + B / γ) * (l : ℝ)

theorem slide_sum {n l : ℕ} {M B γ α T : ℝ} {f g a w u e : ℕ → ℝ}
    (hs : Scores (n + l) f g a w u e B M)
    (h : Bills (n + l) l f g a w u e α γ T)
    (hg : 0 < γ) (ha : 0 < α) (ht : 0 < T) :
    (l : ℝ) * (f (n + l) - B * (l : ℝ)) + γ * (l : ℝ) * (e (n + l) - M * (l : ℝ) - g (n + l)) ≤
      (l : ℝ) * a (n + l) + (n : ℝ) * (γ * (l : ℝ) * α) +
        γ * α * ((l : ℝ) * w (n + l)) + γ * (l : ℝ) * T * ((l : ℝ) * u (n + l)) := by
  have hb := sum_le_sum (s := range n) fun i hi =>
    h i (Nat.add_le_add_right (mem_range.mp hi).le l)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum] at hb
  have he : ∀ F : ℕ → ℝ, ∑ i ∈ range n, stepDiff F i 1 = F n - F 0 := fun F => sum_range_sub F n
  rw [he, he, hs.ezero, hs.gzero, sub_zero, sub_zero] at hb
  refine le_trans ?_ (hb.trans ?_)
  · have h1 := hs.ecap n l le_rfl
    have h2 := (hs.gmono n (by omega)).2
    rw [stepDiff] at h1
    exact add_le_add (slide_lower f hs.fzero hs.fcap)
      (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity))
  · exact add_le_add
      (add_le_add (add_le_add (sliding_upper a n l hs.amono) le_rfl)
        (mul_le_mul_of_nonneg_left (sliding_upper w n l hs.wmono) (by positivity)))
      (mul_le_mul_of_nonneg_left (sliding_upper u n l hs.umono) (by positivity))

theorem slide_bill {n l : ℕ} {M B γ α T : ℝ} {f g a w u e : ℕ → ℝ}
    (hs : Scores n f g a w u e B M) (h : Bills n l f g a w u e α γ T)
    (hl : 0 < l) (hg : 0 < γ) (ha : 0 < α) (ht : 0 < T) (hm : 0 ≤ M) (hb : 0 ≤ B) :
    e n ≤ g n + α * ((n : ℝ) + w n) + slideFee B M γ l +
      max (a n - f n) 0 / γ + T * (l : ℝ) * u n := by
  have hu := (hs.umono n le_rfl).1
  have hw := (hs.wmono n le_rfl).1
  have hd := (hs.gmono n le_rfl).1
  have hx := le_max_right (a n - f n) 0
  by_cases hn : l ≤ n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hh := slide_sum hs h hg ha ht
    have hy := le_max_left (a (j + l) - f (j + l)) 0
    have hz : (0 : ℝ) ≤ (l : ℝ) * (γ * (l : ℝ) * α) := by positivity
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (l : ℝ) * γ)
    rw [slideFee, Nat.cast_add]
    have h1 := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg l)
    have h2 := congrArg (fun x : ℝ => (l : ℝ) * x) (mul_div_cancel₀
      (max (a (j + l) - f (j + l)) 0) hg.ne')
    have h3 := congrArg (fun x : ℝ => (l : ℝ) * (l : ℝ) * x) (mul_div_cancel₀ B hg.ne')
    linarith only [hh, h1, h2, h3, hz]
  · have he := hs.ecap 0 n (by omega)
    rw [stepDiff, zero_add, hs.ezero, sub_zero] at he
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hn)) hm
    unfold slideFee
    linarith only [he, hh, hd, show 0 ≤ α * ((n : ℝ) + w n) by positivity,
      show 0 ≤ B / γ * (l : ℝ) by positivity, div_nonneg hx hg.le,
      show 0 ≤ T * (l : ℝ) * u n by positivity]

def spanFn (r : ℕ → ℕ) (i j : ℕ) : ℕ := r (i + j) - r i

structure Profile {m : ℕ} (a : Ring3 m → ℝ) (n : ℕ) (r k : ℕ → ℕ)
    (A w e : ℕ → ℝ) (B M : ℝ) : Prop where
  law : IsProbLaw a
  mono : Monotone r
  start : r 0 = 0
  finish : r n = m
  azero : A 0 = 0
  amono : Monotone A
  wzero : w 0 = 0
  wmono : Monotone w
  ezero : e 0 = 0
  head : ∀ i < n, k i ≤ spanFn r i 1 ∧ stepDiff e i 1 = fullR (k i) ∧ fullR (k i) + 1 ≤ M
  cap : ∀ i t, i + t ≤ n → AtCost a (r i) (spanFn r i t) (B * (t : ℝ))

structure Pricing {m : ℕ} (a : Ring3 m → ℝ) (n l K : ℕ) (r : ℕ → ℕ)
    (A w : ℕ → ℝ) (M α γ : ℝ) : Prop where
  pos : 0 < l
  margin : ∀ i, i + l ≤ n → M + γ * (l : ℝ) * M ≤ stepDiff A i l
  cost : ∀ i, i + l ≤ n → AtCost a (r i) (spanFn r i l) (stepDiff A i l + γ * (l : ℝ) * (α / 2))
  wide : ∀ i, i + l ≤ n → K < spanFn r i l → (l : ℝ) * M ≤ α * stepDiff w i l

theorem diff_comp {r : ℕ → ℕ} (hr : Monotone r) (f : ℕ → ℝ) (i t : ℕ) :
    stepDiff (f ∘ r) i t = stepDiff f (r i) (spanFn r i t) := by
  simp only [stepDiff, spanFn, Function.comp_apply, Nat.add_sub_of_le (hr (Nat.le_add_right i t))]

theorem Profile.terminal {m n : ℕ} {a : Ring3 m → ℝ} {r k : ℕ → ℕ} {A w e : ℕ → ℝ} {B M : ℝ}
    (h : Profile a n r k A w e B M) {i t : ℕ} (hi : i + t ≤ n) :
    r i + spanFn r i t ≤ m := by
  rw [spanFn, Nat.add_sub_of_le (h.mono (Nat.le_add_right ..))]
  exact (h.mono hi).trans_eq h.finish

theorem Profile.head_le {m n : ℕ} {a : Ring3 m → ℝ} {r k : ℕ → ℕ} {A w e : ℕ → ℝ} {B M : ℝ}
    (h : Profile a n r k A w e B M) {i t : ℕ} (hi : i + t ≤ n) :
    stepDiff e i t ≤ M * (t : ℝ) := by
  induction t with
  | zero => simp [stepDiff]
  | succ t ih =>
    rw [stepDiff_sum, Nat.cast_succ]
    obtain ⟨_, hh, hm⟩ := h.head (i + t) (by omega)
    rw [hh]; linarith only [hm, ih (by omega)]

theorem Profile.scores {Ω : Type*} [Fintype Ω] {m n : ℕ} {a : Ring3 m → ℝ} {r k : ℕ → ℕ}
    {A w e : ℕ → ℝ} {B M : ℝ} {Q : Ω → ℝ} (X Y : Ω → Ring3 m)
    (h : Profile a n r k A w e B M) (hQ : IsProbLaw Q) (hs : Dominated (pushLaw X Q) a) :
    Scores n (profit X Y Q a ∘ r) (deficit X Y Q ∘ r) A w (info2 X Y Q ∘ r) e B M := by
  refine ⟨?_, ?_, h.ezero, ?_, ?_, ?_, ?_, ?_, fun _ _ hi => h.head_le hi⟩
  · simp only [Function.comp_apply, h.start, profit, fullR_zero,
      potential2_zero X Y hQ h.law, add_zero]
  · simp only [Function.comp_apply, h.start, deficit, fullR_zero,
      prefixH_zero Y X hQ, sub_zero]
  · intro j hj
    have hg := (deficit_mono X Y hQ).comp h.mono
    have h0 : (deficit X Y Q ∘ r) 0 = 0 := by
      simp only [Function.comp_apply, h.start, deficit, fullR_zero, prefixH_zero Y X hQ, sub_zero]
    exact ⟨h0.symm.le.trans (hg (Nat.zero_le _)), hg hj⟩
  · exact fun _ hj => ⟨h.azero.symm.le.trans (h.amono (Nat.zero_le _)), h.amono hj⟩
  · exact fun _ hj => ⟨h.wzero.symm.le.trans (h.wmono (Nat.zero_le _)), h.wmono hj⟩
  · exact fun _ hj => ⟨info2_nonneg X Y hQ _, info2_le X Y hQ (h.mono hj) h.finish.le⟩
  · intro i t hi
    rw [diff_comp h.mono]
    exact basic_step X Y hQ h.law hs (h.cap i t hi)

theorem Profile.bills {Ω : Type*} [Fintype Ω] {m n l K : ℕ} {a : Ring3 m → ℝ} {r k : ℕ → ℕ}
    {A w e : ℕ → ℝ} {B M α γ T : ℝ} {Q : Ω → ℝ} (X Y : Ω → Ring3 m)
    (h : Profile a n r k A w e B M) (hQ : IsProbLaw Q) (hs : Dominated (pushLaw X Q) a)
    (hp : Pricing a n l K r A w M α γ)
    (hα : 0 < α) (hγ : 0 < γ) (hT : 0 < T) (hm : 0 < M) (hr : RigidProp K (α / 2) T) :
    Bills n l (profit X Y Q a ∘ r) (deficit X Y Q ∘ r) A w (info2 X Y Q ∘ r) e
      α γ (M * T) := by
  intro i hi
  have hl := hp.pos
  obtain ⟨hk, he, hk'⟩ := h.head i (by omega)
  have hk1 : k i ≤ spanFn r i l := hk.trans (Nat.sub_le_sub_right (h.mono (by omega)) _)
  have hh : 0 ≤ stepDiff w i l := sub_nonneg.mpr (h.wmono (Nat.le_add_right ..))
  have hg : 0 ≤ stepDiff (deficit X Y Q ∘ r) i 1 :=
    sub_nonneg.mpr (((deficit_mono X Y hQ).comp h.mono) (Nat.le_add_right ..))
  have hu : 0 ≤ stepDiff (info2 X Y Q ∘ r) i l :=
    sub_nonneg.mpr (info2_le X Y hQ (h.mono (Nat.le_add_right ..))
      ((h.mono hi).trans h.finish.le))
  rw [diff_comp h.mono, he]
  by_cases hD : spanFn r i l ≤ K
  · have ht : stepDiff (deficit X Y Q) (r i) (k i) ≤ stepDiff (deficit X Y Q ∘ r) i 1 := by
      rw [diff_comp h.mono]
      exact sub_le_sub ((deficit_mono X Y hQ) (Nat.add_le_add_left hk _)) le_rfl
    have h0 : 0 ≤ γ * (l : ℝ) * (α / 2) := by positivity
    have h1 := priced_step X Y hQ h.law hs (hp.cost i hi) (h.terminal hi)
      (half_pos hα) hT hm (by positivity : 0 ≤ γ * (l : ℝ)) hr hD hk1 hk'
      ((hp.margin i hi).trans (le_add_of_nonneg_right h0))
    rw [diff_comp h.mono (info2 X Y Q)]
    linarith only [h1, mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ γ * (l : ℝ)),
      mul_nonneg (mul_pos hγ hα).le hh]
  · have h1 := basic_step X Y hQ h.law hs (hp.cost i hi)
    have h2 := hp.wide i hi (lt_of_not_ge hD)
    have h3 : fullR (k i) - stepDiff (deficit X Y Q ∘ r) i 1 ≤ M := by linarith only [hg, hk']
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hγ.le,
      mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ γ * (l : ℝ)),
      mul_nonneg (by positivity : 0 ≤ γ * (l : ℝ) * (M * T)) hu,
      show 0 ≤ γ * (l : ℝ) * α by positivity]

noncomputable def logPair {m : ℕ} (a : Ring3 m → ℝ) : ℝ := fullR m + Real.log (moment2 a)

noncomputable def drop2 {m : ℕ} (a b : Ring3 m → ℝ) : ℝ :=
  Real.log (moment2 a / moment2 (convolve a b))

noncomputable def excessRate (B M γ T : ℝ) (l : ℕ) : ℝ :=
  slideFee B M γ l + γ⁻¹ + 2 * M * T * (l : ℝ) + 1

theorem excessRate_pos {B M γ T : ℝ} (hB : 0 ≤ B) (hM : 0 < M) (hγ : 0 < γ) (hT : 0 < T)
    (l : ℕ) : 0 < excessRate B M γ T l := by
  unfold excessRate slideFee; positivity

theorem Profile.noise {m n l K : ℕ} {a b : Ring3 m → ℝ} {r k : ℕ → ℕ}
    {A w e : ℕ → ℝ} {B M α γ T q : ℝ}
    (h : Profile a n r k A w e B M) (hp : Pricing a n l K r A w M α γ)
    (hα : 0 < α) (hγ : 0 < γ) (hT : 0 < T) (hM : 0 < M) (hB : 0 ≤ B)
    (hr : RigidProp K (α / 2) T) (hb : IsProbLaw b) (hq : ∀ y, b y ≤ Real.exp (-q)) :
    e n ≤ fullR m - q + α * ((n : ℝ) + w n) +
      excessRate B M γ T l * (1 + drop2 a b + max (A n - logPair a) 0) := by
  let Q := gibbs2 a b
  let X : Ring3 m × Ring3 m → Ring3 m := Prod.fst
  let Y : Ring3 m × Ring3 m → Ring3 m := Prod.snd
  have hl := gibbs2_isProbLaw h.law hb
  obtain ⟨hdomL, hloss⟩ := gibbs2_support_and_loss h.law hb
  have hdomX : Dominated (pushLaw X Q) a := by
    rw [show X = Prod.fst by rfl, pushLaw_fst]; exact hdomL
  obtain ⟨hmi, hdef⟩ := gibbs2_estimates h.law hb hq
  have hi : info2 X Y Q m ≤ 2 * drop2 a b := by
    rw [info2_end, pushLaw_pair_fst_snd, pushLaw_shear_pair]; exact hmi
  have hd : deficit X Y Q m ≤ fullR m - q + drop2 a b := by
    have hpair : SameInfo (pairFn Y X) (pairFn X Y) := fun _ _ => by
      simp only [pairFn, Prod.mk.injEq, and_comm]
    rw [deficit, prefixH_end, hpair.entOf_eq]
    unfold entOf
    rw [pushLaw_pair_fst_snd, pushLaw_fst]
    unfold Q drop2; linarith only [hdef]
  have hf : logPair a - drop2 a b ≤ profit X Y Q a m := by
    rw [profit, potential2_end X Y hl h.law hdomX, pushLaw_pair_fst_snd, pushLaw_fst]
    unfold logPair drop2
    rw [Real.log_div (moment2_pos h.law).ne' (moment2_pos (isProbLaw_convolve h.law hb)).ne']
    linarith only [hloss]
  have hw := slide_bill (h.scores X Y hl hdomX)
    (h.bills X Y hl hdomX hp hα hγ hT hM hr) hp.pos hγ hα (by positivity) hM.le hB
  simp only [Function.comp_apply, h.finish] at hw
  let D := max (A n - logPair a) 0
  have hD : 0 ≤ D := le_max_right _ _
  have hL : 0 ≤ drop2 a b := gibbs2_nonneg h.law hb
  have hmax : max (A n - profit X Y Q a m) 0 ≤ D + drop2 a b := by
    refine max_le ?_ (add_nonneg hD hL)
    linarith only [hf, show A n - logPair a ≤ D from le_max_left _ _]
  have hfee : 0 ≤ slideFee B M γ l := by unfold slideFee; positivity
  have h1 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ M * T * (l : ℝ))
  have h2 := mul_le_mul_of_nonneg_right hmax (by positivity : (0 : ℝ) ≤ γ⁻¹)
  change e n ≤ _ + excessRate B M γ T l * (1 + drop2 a b + D)
  unfold excessRate
  rw [div_eq_mul_inv] at hw
  linarith only [hw, hd, h1, h2, hD, hfee, inv_pos.mpr hγ,
    mul_nonneg hfee hL, mul_nonneg hfee hD, show 0 ≤ M * T * (l : ℝ) by positivity,
    show 0 ≤ M * T * (l : ℝ) * D by positivity]

end SlidingProfile

/-! ## Section 6: Block Projections, Noise Cap & `explicit_uniform_noise` -/

section BlockProjection

/-- Empirical law of `f` on a finite set `S`. -/
noncomputable def freqLaw {ι α : Type*} [DecidableEq α] (S : Finset ι) (f : ι → α) (x : α) : ℝ :=
  (∑ i ∈ S, if f i = x then (1 : ℝ) else 0) / (S.card : ℝ)

theorem freqLaw_isProbLaw {ι α : Type*} [Fintype α] [DecidableEq α] {S : Finset ι}
    (h : S.Nonempty) (f : ι → α) : IsProbLaw (freqLaw S f) where
  nonneg _ := div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
  sum_eq_one := by
    simp only [freqLaw, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    have hc : (S.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr h)).ne'
    simp [hc]

theorem freqLaw_eval {ι α : Type*} [Fintype α] [DecidableEq α] (S : Finset ι) (f : ι → α)
    (g : α → ℝ) : (∑ x, freqLaw S f x * g x) = (∑ i ∈ S, g (f i)) / (S.card : ℝ) := by
  simp only [freqLaw, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  simp [mul_comm]

theorem freqLaw_pushLaw {ι α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (S : Finset ι) (f : ι → α) (g : α → β) :
    pushLaw g (freqLaw S f) = freqLaw S (g ∘ f) := by
  funext y
  have he := freqLaw_eval S f (fun x => if g x = y then (1 : ℝ) else 0)
  simpa only [pushLaw, freqLaw, Function.comp_apply, mul_ite, mul_one, mul_zero] using he

theorem blockLaw_eq_freqLaw (p : CollisionBlock) :
    blockLaw p = freqLaw p.alphabet (fun x : ℕ => (x : Ring3 p.r)) := rfl

private theorem fibre_card_le' {S : Finset ℕ} {M L : ℕ}
    (hM : ∀ x ∈ S, x ≤ M) (hmod : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD L]) :
    (S.card : ℝ) ≤ 1 + (M : ℝ) / (L : ℝ) := by
  have hcard : S.card ≤ M / L + 1 := by
    rw [← card_range (M / L + 1)]
    apply card_le_card_of_injOn (fun x : ℕ => x / L)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hM x hx)))
    · intro x hx y hy hxy
      change x / L = y / L at hxy
      have hm : x % L = y % L := hmod x hx y hy
      have hy' := Nat.mod_add_div y L
      rw [← hm, ← hxy, Nat.mod_add_div] at hy'
      exact hy'
  have hc : (S.card : ℝ) ≤ ((M / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hdiv : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := Nat.cast_div_le
  linarith only [hc, hdiv]

private theorem shiftInt_mul {p : CollisionBlock} (q : CollisionBlock) {a b : ℕ}
    (he : (a : Ring3 p.r) = (b : Ring3 p.r)) :
    (3 : ℤ) ^ p.r * diffQuotShiftInt p q a b = 2 ^ q.t * ((a : ℤ) - (b : ℤ)) := by
  have hdvd : (3 : ℤ) ^ p.r ∣ (a : ℤ) - (b : ℤ) := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd] at he
    exact_mod_cast he
  rw [diffQuotShiftInt, mul_left_comm, Int.mul_ediv_cancel' hdvd]

theorem shift_injective {p q : CollisionBlock} {a b c : ℕ}
    (ha : (a : Ring3 p.r) = (b : Ring3 p.r)) (hc : (c : Ring3 p.r) = (b : Ring3 p.r))
    (he : diffQuotShift p q (a, b) = diffQuotShift p q (c, b)) :
    a ≡ c [MOD 3 ^ (p.r + q.r)] := by
  have hf : (3 : ℤ) ^ q.r ∣ diffQuotShiftInt p q a b - diffQuotShiftInt p q c b := by
    rw [diffQuotShift, diffQuotShift, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub] at he
    exact_mod_cast he
  have hg := mul_dvd_mul_left ((3 : ℤ) ^ p.r) hf
  rw [← pow_add, mul_sub, shiftInt_mul q ha, shiftInt_mul q hc,
    ← mul_sub, sub_sub_sub_cancel_right] at hg
  have hh : 2 ^ q.t * c ≡ 2 ^ q.t * a [MOD 3 ^ (p.r + q.r)] := by
    rw [Nat.modEq_iff_dvd]; push_cast; rw [← mul_sub]; exact hg
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)) hh.symm

def selectedShift (p q : CollisionBlock) (y : Ring3 q.r) (a b : ℕ) : Prop :=
  (a : Ring3 p.r) = (b : Ring3 p.r) ∧ diffQuotShift p q (a, b) = y

open scoped Classical in
theorem selectedShift_count {M : ℕ} {p q : CollisionBlock} (h : ∀ x ∈ p.alphabet, x ≤ M)
    (y : Ring3 q.r) (b : ℕ) :
    (∑ a ∈ p.alphabet, if selectedShift p q y a b then (1 : ℝ) else 0) ≤
      1 + (M : ℝ) / (3 : ℝ) ^ (p.r + q.r) := by
  rw [sum_boole]
  let F := p.alphabet.filter fun a => selectedShift p q y a b
  have hh : ∀ i ∈ F, i ≤ M := fun _ hi => h _ (mem_filter.mp hi).1
  have hg : ∀ i ∈ F, ∀ j ∈ F, i ≡ j [MOD 3 ^ (p.r + q.r)] := by
    intro i hi j hj
    have h1 : selectedShift p q y i b := (mem_filter.mp hi).2
    have h2 : selectedShift p q y j b := (mem_filter.mp hj).2
    exact shift_injective h1.1 h2.1 (h1.2.trans h2.2.symm)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using fibre_card_le' hh hg

theorem shiftNoise_cap {M : ℕ} {p q : CollisionBlock} (h : ∀ x ∈ p.alphabet, x ≤ M)
    (y : Ring3 q.r) :
    shiftNoise p q y ≤ (p.alphabet.card : ℝ) * (1 + (M : ℝ) / (3 : ℝ) ^ (p.r + q.r)) /
      (blockPairs p : ℝ) := by
  classical
  rw [shiftNoise]
  apply div_le_div_of_nonneg_right _ (blockPairs_pos p).le
  rw [blockCollPairs, sum_filter, sum_product, sum_comm]
  have he : ∀ a b : ℕ,
      (if (a : Ring3 p.r) = (b : Ring3 p.r) then
        if diffQuotShift p q (a, b) = y then (1 : ℝ) else 0 else 0) =
      if selectedShift p q y a b then (1 : ℝ) else 0 := fun a b => by
    by_cases hh : (a : Ring3 p.r) = (b : Ring3 p.r) <;> simp [selectedShift, hh]
  simp_rw [he]
  refine le_trans (sum_le_sum fun b _ => selectedShift_count h y b) ?_
  rw [sum_const, nsmul_eq_mul]

theorem row_height {B : ℕ} {p : CollisionBlock} (hp : AdmissibleRow B p) :
    ∀ x ∈ p.alphabet, x ≤ 2 ^ (p.t + 2 * B) := by
  intro x hx
  rcases hp.2.2 with hs | hl
  · exact (hs.2 x hx).trans (pow_le_pow_right₀ (by decide) (by omega))
  · exact (hl.2.2.2 x hx).trans (pow_le_pow_right₀ (by decide) (by omega))

theorem GoodRows.height {B : ℕ} {s : Rows} (hs : GoodRows B s) :
    ∀ x ∈ (packBlocks s).alphabet, x ≤ 2 ^ towerHeight B s := by
  induction s with
  | nil => simp [towerHeight, packBlocks, blankBlock]
  | cons p s ih =>
    obtain ⟨hp, hrest⟩ := GoodRows.cons_iff.mp hs
    intro x hx
    rw [packBlocks_cons, joinBlock_mem] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have h1 := Nat.mul_le_mul_left (2 ^ (packBlocks s).t) (row_height hp _ ha)
    have h32 : 3 ^ p.r ≤ 2 ^ (p.t + 2 * B) := by
      refine le_trans ?_ (pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (row_scale hp).1)
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have h2 := Nat.mul_le_mul h32 (ih hrest _ hb)
    let N := p.t + (packBlocks s).t + (2 * B + 1) * s.length + 2 * B
    have he : towerHeight B (p :: s) = N + 1 := by
      simp only [towerHeight, rowsT, packBlocks_cons, joinBlock_t, List.length_cons, N]; ring
    rw [he, pow_succ, mul_two]
    refine Nat.add_le_add (h1.trans ?_) (h2.trans ?_)
    · rw [← pow_add]; apply pow_le_pow_right₀ (by decide); dsimp only [N]; omega
    · rw [← pow_add]
      exact le_of_eq (congrArg ((2 : ℕ) ^ ·) (by simp only [towerHeight, rowsT, N]; ring))

theorem logPair_blockLaw_eq (p : CollisionBlock) :
    logPair (blockLaw p) = collisionEnergy p := by
  unfold logPair collisionEnergy fullR
  rw [Real.log_mul (by positivity) (moment2_pos (blockLaw_isProbLaw p)).ne', Real.log_pow]

theorem GoodRows.noise_le {B : ℕ} {s : Rows} (hs : GoodRows B s)
    (q : CollisionBlock) (y : Ring3 q.r) :
    shiftNoise (packBlocks s) q y ≤ Real.exp (-strength B s q) := by
  have hc := shiftNoise_cap (hs.height) y
  push_cast at hc
  refine hc.trans ?_
  have hsz := blockCard_pos (packBlocks s)
  have hpr := blockPairs_pos (packBlocks s)
  have heq : collisionEnergy (packBlocks s) =
      fullR (rowsR s) + Real.log (blockPairs (packBlocks s) : ℝ) -
        2 * Real.log ((packBlocks s).alphabet.card : ℝ) := by
    rw [collisionEnergy, Real.log_mul (by positivity) (moment2_pos (blockLaw_isProbLaw _)).ne',
      Real.log_pow, moment2_blockLaw_eq, Real.log_div hpr.ne' (pow_pos hsz 2).ne', Real.log_pow]
    unfold fullR rowsR; push_cast; ring
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) hpr.ne',
    Real.log_mul hsz.ne' (by positivity), strength, heq]
  have hr : (packBlocks s).r = rowsR s := rfl
  rw [hr]
  exact le_of_eq (by ring)

def frontResidue (p l : CollisionBlock) (a : ℕ) : Ring3 p.r := ((2 ^ l.t * a : ℕ) : Ring3 p.r)

def turnPerm (p q w : CollisionBlock) (a : ℕ) : Equiv.Perm (Ring3 q.r) :=
  let u : (Ring3 q.r)ˣ := ZMod.unitOfCoprime (2 ^ w.t) (Nat.Coprime.pow _ _ (by decide))
  (Units.mulLeft u).trans (Equiv.addLeft ((2 ^ (joinBlock q w).t * a / 3 ^ p.r : ℕ) : Ring3 q.r))

theorem front_digit (p l : CollisionBlock) (a b : ℕ) :
    lowProj p.r ((blockDigits p l (a, b) : ℕ) : Ring3 (joinBlock p l).r) = frontResidue p l a := by
  rw [lowProj, ZMod.val_natCast, frontResidue, ZMod.natCast_eq_natCast_iff]
  simp only [joinBlock_r, pow_add, Nat.ModEq, Nat.mod_mul_right_mod, blockDigits,
    Nat.add_mul_mod_self_left]

theorem middle_digit (p q w : CollisionBlock) (a b c : ℕ) :
    blockProj p.r q.r (blockDigits p (joinBlock q w) (a, blockDigits q w (b, c)) :
      Ring3 (joinBlock p (joinBlock q w)).r) = turnPerm p q w a (b : Ring3 q.r) := by
  unfold turnPerm
  simp only [Equiv.trans_apply,
    show ∀ x y : Ring3 q.r, Equiv.addLeft x y = x + y from fun _ _ => rfl,
    Units.mulLeft_apply, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ← Nat.cast_add]
  rw [blockProj, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  simp only [joinBlock_r, pow_add (3 : ℕ), Nat.ModEq, Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_mod]
  simp only [blockDigits, Nat.add_mul_div_left _ _ (by positivity : 0 < (3 : ℕ) ^ p.r)]
  rw [← add_assoc, Nat.add_mul_mod_self_left]

def priorSet (p l : CollisionBlock) (s : Ring3 p.r) : Finset ℕ :=
  p.alphabet.filter fun a => frontResidue p l a = s

theorem low_mass (p l : CollisionBlock) (s : Ring3 p.r) :
    pushLaw (lowProj p.r) (blockLaw (joinBlock p l)) s =
      ((priorSet p l s).card : ℝ) / (p.alphabet.card : ℝ) := by
  rw [blockLaw_eq_freqLaw, freqLaw_pushLaw, freqLaw, joinBlock_sum]
  simp only [Function.comp_apply, front_digit, sum_const, nsmul_eq_mul, ← mul_sum, sum_boole,
    joinBlock_card, Nat.cast_mul]
  unfold priorSet
  have hp := blockCard_pos p
  have hl := blockCard_pos l
  field_simp

theorem joint_mass (p q w : CollisionBlock) (s : Ring3 p.r) (x : Ring3 q.r) :
    pushLaw (pairFn (lowProj p.r) (blockProj p.r q.r))
      (blockLaw (joinBlock p (joinBlock q w))) (s, x) =
      (∑ a ∈ priorSet p (joinBlock q w) s, blockLaw q ((turnPerm p q w a).symm x)) /
        (p.alphabet.card : ℝ) := by
  rw [blockLaw_eq_freqLaw, freqLaw_pushLaw, freqLaw, joinBlock_sum]
  have he : ∀ a : ℕ,
      (∑ u ∈ (joinBlock q w).alphabet,
        if (pairFn (lowProj p.r) (blockProj p.r q.r) ∘
          (fun z : ℕ => (z : Ring3 (joinBlock p (joinBlock q w)).r)))
          (blockDigits p (joinBlock q w) (a, u)) = (s, x) then (1 : ℝ) else 0) =
      (if frontResidue p (joinBlock q w) a = s then blockLaw q ((turnPerm p q w a).symm x) else 0)
        * ((q.alphabet.card : ℝ) * (w.alphabet.card : ℝ)) := by
    intro a
    rw [joinBlock_sum]
    simp only [Function.comp_apply, pairFn, front_digit, middle_digit, Prod.mk.injEq,
      ← Equiv.eq_symm_apply]
    by_cases hh : frontResidue p (joinBlock q w) a = s
    · simp only [hh, true_and, ite_true, sum_const, nsmul_eq_mul, ← mul_sum]
      rw [blockLaw_eq_freqLaw, freqLaw]
      have hq := blockCard_pos q
      field_simp
    · simp [hh]
  simp_rw [he]
  rw [← sum_mul, ← sum_filter]
  simp only [joinBlock_card, Nat.cast_mul]
  unfold priorSet
  have hp := blockCard_pos p
  have hq := blockCard_pos q
  have hw := blockCard_pos w
  field_simp

theorem conditional_formula (p q w : CollisionBlock) (s : Ring3 p.r) (x : Ring3 q.r) :
    condLaw (blockLaw (joinBlock p (joinBlock q w))) (lowProj p.r) (blockProj p.r q.r) s x =
      (∑ a ∈ priorSet p (joinBlock q w) s, blockLaw q ((turnPerm p q w a).symm x)) /
        ((priorSet p (joinBlock q w) s).card : ℝ) := by
  rw [condLaw, joint_mass, low_mass, div_div_div_cancel_right₀ (blockCard_pos p).ne']

theorem conditional_atCost (p q w : CollisionBlock) {C : ℝ} (hc : collisionEnergy q ≤ C) :
    AtCost (blockLaw (joinBlock p (joinBlock q w))) p.r q.r C := by
  intro s hs
  have hp : (priorSet p (joinBlock q w) s).Nonempty := by
    rw [low_mass] at hs
    exact card_pos.mp (Nat.cast_pos.mp ((div_pos_iff_of_pos_right (blockCard_pos p)).mp hs))
  let E := fun a => (turnPerm p q w a).symm
  have he : condLaw (blockLaw (joinBlock p (joinBlock q w))) (lowProj p.r) (blockProj p.r q.r) s =
      fun x => ∑ e, freqLaw (priorSet p (joinBlock q w) s) E e * blockLaw q (e x) := by
    funext x
    rw [conditional_formula, freqLaw_eval _ E (fun e => blockLaw q (e x))]
  have ht := mixture_of_permutations_sq (blockLaw_isProbLaw q) (freqLaw_isProbLaw hp E) id
  rw [he]
  refine le_trans ?_ hc
  rw [← logPair_blockLaw_eq q]
  unfold logPair fullR
  have hl := condLaw_isProbLaw (blockLaw_isProbLaw _) (lowProj p.r) (blockProj p.r q.r) hs
  rw [he] at hl
  exact add_le_add le_rfl (Real.log_le_log (moment2_pos hl) ht)

def rowSlice (s : Rows) (i l : ℕ) : Rows := (s.drop i).take l
def rowSteps (f : CollisionBlock → ℝ) (s : Rows) (i : ℕ) : ℝ := sumBlocks f (s.take i)
def rowClock (s : Rows) (i : ℕ) : ℕ := (packBlocks (s.take i)).r
def rowExposed (m : ℕ) (s : Rows) (i : ℕ) : ℕ := min m (spanFn (rowClock s) i 1)
noncomputable def blockHeight (m : ℕ) : ℝ := fullR m + 1

theorem blockHeight_pos (m : ℕ) : 0 < blockHeight m :=
  add_pos_of_nonneg_of_pos (fullR_nonneg _) one_pos

theorem slice_len {s : Rows} {i l : ℕ} (h : i + l ≤ s.length) : (rowSlice s i l).length = l := by
  rw [rowSlice, List.length_take, List.length_drop, min_eq_left (by omega)]

theorem slice_decomp (s : Rows) (i l : ℕ) :
    s.take i ++ (rowSlice s i l ++ s.drop (i + l)) = s := by
  rw [← List.append_assoc, rowSlice, ← List.take_add, List.take_append_drop]

theorem GoodRows.slice {B : ℕ} {s : Rows} (h : GoodRows B s) (i l : ℕ) :
    GoodRows B (rowSlice s i l) := by
  have he := h
  rw [← slice_decomp s i l, GoodRows.append_iff, GoodRows.append_iff] at he
  exact he.2.1

theorem row_step_diff (f : CollisionBlock → ℝ) (s : Rows) (i l : ℕ) :
    stepDiff (rowSteps f s) i l = sumBlocks f (rowSlice s i l) := by
  simp only [stepDiff, rowSteps, List.take_add, sumBlocks_append, rowSlice, add_sub_cancel_left]

@[simp] theorem rowSteps_zero (f : CollisionBlock → ℝ) (s : Rows) : rowSteps f s 0 = 0 := by
  simp [rowSteps]

@[simp] theorem rowSteps_end (f : CollisionBlock → ℝ) (s : Rows) :
    rowSteps f s s.length = sumBlocks f s := by simp [rowSteps]

theorem rowSteps_mono {f : CollisionBlock → ℝ} (hf : ∀ a, 0 ≤ f a) (s : Rows) :
    Monotone (rowSteps f s) := by
  intro i j hij
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact sub_nonneg.mp ((sumBlocks_nonneg hf _).trans_eq (row_step_diff f s i l).symm)

theorem rowClock_mono (s : Rows) : Monotone (rowClock s) := by
  intro i j hij
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [rowClock, List.take_add, packBlocks_append, joinBlock_r]
  exact Nat.le_add_right ..

theorem row_span_eq (s : Rows) (i l : ℕ) :
    spanFn (rowClock s) i l = (packBlocks (rowSlice s i l)).r := by
  simp only [spanFn, rowClock, List.take_add, rowSlice, packBlocks_append, joinBlock_r,
    Nat.add_sub_cancel_left]

theorem step_cost (s : Rows) (i l : ℕ) {C : ℝ}
    (hc : collisionEnergy (packBlocks (rowSlice s i l)) ≤ C) :
    AtCost (blockLaw (packBlocks s)) (rowClock s i) (spanFn (rowClock s) i l) C := by
  have he : packBlocks s = joinBlock (packBlocks (s.take i))
      (joinBlock (packBlocks (rowSlice s i l)) (packBlocks (s.drop (i + l)))) := by
    rw [← packBlocks_append, ← packBlocks_append, slice_decomp]
  rw [he, rowClock, row_span_eq]
  exact conditional_atCost _ _ _ hc

theorem GoodRows.profile {B : ℕ} {s : Rows} (h : GoodRows B s) (m : ℕ)
    {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    Profile (blockLaw (packBlocks s)) s.length (rowClock s) (rowExposed m s)
      (rowSteps (blockTarget τ δ) s) (rowSteps blockWeight s) (rowSteps (cutBlock m) s)
      (blockCeiling B) (blockHeight m) := by
  refine ⟨blockLaw_isProbLaw _, rowClock_mono _, rfl, by simp [rowClock],
    rowSteps_zero .., rowSteps_mono (blockTarget_nonneg hτ hδ) _,
    rowSteps_zero .., rowSteps_mono blockWeight_nonneg _,
    rowSteps_zero .., ?_, ?_⟩
  · intro i hi
    have hh : rowSlice s i 1 = [s[i]] := by
      rw [rowSlice, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
    refine ⟨min_le_right .., ?_, add_le_add (fullR_mono (min_le_left ..)) le_rfl⟩
    rw [rowExposed, row_span_eq, row_step_diff, hh, packBlocks_cons, packBlocks_nil,
      joinBlock_blank, sumBlocks_cons, sumBlocks_nil, add_zero, cutBlock]
  · intro i t ht
    apply step_cost
    simpa only [slice_len ht] using (h.slice i t).energy_le

theorem drop2_le_energy_gain (p q : CollisionBlock) :
    drop2 (blockLaw q) (shiftNoise p q) ≤
      2 * (collisionEnergy p + collisionEnergy q - collisionEnergy (joinBlock p q)) :=
  collisionEnergy_drop2_le p q

/-! ### Closed-form Explicit Constants (Zero `exists_nat_gt`, Zero `Classical.choose`) -/

/-- Explicit window length for `long_window`. -/
noncomputable def longWindowLen (M C γ α δ : ℝ) : ℕ :=
  ceilPos (max (M / (δ - γ * M)) (C / (γ * (α / 4))))

/-- Explicit width cutoff for `width_control`. -/
noncomputable def widthCutoff (M : ℝ) (l : ℕ) (α : ℝ) : ℕ :=
  ceilPos (Real.exp ((l : ℝ) * M / α))

/-- Explicit penalty slope `γ = δ / 2 / blockHeight m`. -/
noncomputable def uniformGamma (δ : ℝ) (m : ℕ) : ℝ := δ / 2 / blockHeight m

/-- Explicit window length for `uniform_noise`. -/
noncomputable def uniformWindowLen (δ : ℝ) (K_mod : ℝ → ℝ) (m : ℕ) (α : ℝ) : ℕ :=
  let γ := uniformGamma δ m
  let M := blockHeight m
  longWindowLen M (K_mod (γ * (α / 4))) γ α δ

/-- Explicit width cutoff for `uniform_noise`. -/
noncomputable def uniformWidthK (δ : ℝ) (K_mod : ℝ → ℝ) (m : ℕ) (α : ℝ) : ℕ :=
  widthCutoff (blockHeight m) (uniformWindowLen δ K_mod m α) α

/-- **Closed-form explicit `NoiseRegime` coefficient** — directly calls
`ExplicitRigid.uniformRigidConst` (eliminating upstream `uniform_rigid` compactness). -/
noncomputable def uniformNoiseConst (B : ℕ) (δ : ℝ) (K_mod : ℝ → ℝ) (m : ℕ) (α : ℝ) : ℝ :=
  let l := uniformWindowLen δ K_mod m α
  let K := uniformWidthK δ K_mod m α
  let γ := uniformGamma δ m
  let M := blockHeight m
  excessRate (blockCeiling B) M γ (uniformRigidConst K (α / 2)) l

theorem explicit_long_window (M C γ α δ : ℝ) (hγ : 0 < γ) (hα : 0 < α) (hδ : γ * M < δ) :
    let l := longWindowLen M C γ α δ
    0 < l ∧ M + γ * (l : ℝ) * M ≤ δ * (l : ℝ) ∧ C ≤ γ * (l : ℝ) * (α / 4) := by
  set l := longWindowLen M C γ α δ
  have hlt := lt_ceilPos (max (M / (δ - γ * M)) (C / (γ * (α / 4))))
  have h1 : M / (δ - γ * M) ≤ (l : ℝ) := (le_max_left _ _).trans hlt.le
  have h2 : C / (γ * (α / 4)) ≤ (l : ℝ) := (le_max_right _ _).trans hlt.le
  refine ⟨ceilPos_pos _, ?_, ?_⟩
  · have := (div_le_iff₀ (by linarith only [hδ])).mp h1; linarith only [this]
  · have := (div_le_iff₀ (by positivity : 0 < γ * (α / 4))).mp h2; linarith only [this]

theorem explicit_width_control {B : ℕ} (M : ℝ) (l : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ s : Rows, GoodRows B s → widthCutoff M l α < (packBlocks s).r →
      (l : ℝ) * M ≤ α * sumBlocks blockWeight s := by
  intro s hs hr
  have hlt : Real.exp ((l : ℝ) * M / α) < (widthCutoff M l α : ℝ) := lt_ceilPos _
  have he : Real.exp ((l : ℝ) * M / α) ≤ 1 + (rowsT s : ℝ) := by
    have ht : (widthCutoff M l α : ℝ) ≤ ((packBlocks s).r : ℝ) := by exact_mod_cast hr.le
    have hrt : ((packBlocks s).r : ℝ) ≤ (rowsT s : ℝ) := by
      exact_mod_cast hs.r_le
    linarith only [hlt, ht, hrt]
  rw [mul_comm α, ← div_le_iff₀ hα]
  exact ((Real.le_log_iff_exp_le (by positivity)).mpr he).trans (log_time_le_weight s)

theorem uniformNoiseConst_pos (B : ℕ) {δ : ℝ} (hδ : 0 < δ) (K_mod : ℝ → ℝ) (m : ℕ)
    {α : ℝ} (hα : 0 < α) : 0 < uniformNoiseConst B δ K_mod m α := by
  unfold uniformNoiseConst
  have hM := blockHeight_pos m
  have hγ : 0 < uniformGamma δ m := by unfold uniformGamma; positivity
  exact excessRate_pos (blockCeiling_nonneg B) hM hγ (uniformRigidConst_pos _ (half_pos hα)) _

theorem explicit_common_price {B : ℕ} {τ δ α : ℝ} (hτ : 0 ≤ τ) (hδ : 0 < δ) (hα : 0 < α)
    (K_mod : ℝ → ℝ) (hcov : ∀ η, 0 < η → Covers B (blockTarget τ δ) η (K_mod η)) (m : ℕ) :
    let γ := uniformGamma δ m
    let l := uniformWindowLen δ K_mod m α
    let K := uniformWidthK δ K_mod m α
    0 < γ ∧ ∀ s, GoodRows B s →
      Pricing (blockLaw (packBlocks s)) s.length l K (rowClock s)
        (rowSteps (blockTarget τ δ) s) (rowSteps blockWeight s) (blockHeight m) α γ := by
  set γ := uniformGamma δ m
  set M := blockHeight m
  set l := uniformWindowLen δ K_mod m α
  set K := uniformWidthK δ K_mod m α
  have hM : 0 < M := blockHeight_pos m
  have hγ : 0 < γ := by dsimp only [γ, uniformGamma]; positivity
  have hgm : γ * M < δ := by
    dsimp only [γ, uniformGamma]
    rw [div_mul_cancel₀ _ hM.ne']
    exact half_lt_self hδ
  have hc := hcov (γ * (α / 4)) (by positivity)
  obtain ⟨hl, hm, hc'⟩ := explicit_long_window M (K_mod (γ * (α / 4))) γ α δ hγ hα hgm
  refine ⟨hγ, fun s hs => ⟨hl, ?_, ?_, ?_⟩⟩
  · intro i hi
    rw [row_step_diff, sumBlocks_target_eq, slice_len hi]
    exact hm.trans (le_add_of_nonneg_left
      (add_nonneg (sumBlocks_nonneg blockShortfall_nonneg _)
        (mul_nonneg hτ (sumBlocks_nonneg blockWeight_nonneg _))))
  · intro i hi
    apply step_cost
    have hh := hc _ (hs.slice i l)
    unfold slack at hh
    rw [slice_len hi] at hh
    rw [row_step_diff]
    have hcomm : γ * (α / 4) * (l : ℝ) = γ * (l : ℝ) * (α / 4) := by ring
    rw [hcomm] at hh
    have hc'' : K_mod (γ * (α / 4)) ≤ γ * (l : ℝ) * (α / 4) := hc'
    have hsum_q : γ * (l : ℝ) * (α / 4) + γ * (l : ℝ) * (α / 4) =
        γ * (l : ℝ) * (α / 2) := by ring
    linarith only [hh, hc'', hsum_q]
  · intro i hi hu
    rw [row_span_eq] at hu
    rw [row_step_diff]
    exact explicit_width_control M l hα _ (hs.slice i l) hu

/-- **Explicit Uniform Noise Regime Theorem**:
directly invokes `ExplicitRigid.explicit_uniform_rigid` to produce a closed-form
`NoiseRegime B m (blockTarget τ δ) α (uniformNoiseConst B δ K_mod m α)` from any
`Covers` modulus `K_mod`, with ZERO compactness and ZERO `exists_nat_gt`. -/
theorem explicit_uniform_noise {B : ℕ} {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (K_mod : ℝ → ℝ) (hcov : ∀ η, 0 < η → Covers B (blockTarget τ δ) η (K_mod η))
    (m : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < uniformNoiseConst B δ K_mod m α ∧
      NoiseRegime B m (blockTarget τ δ) α (uniformNoiseConst B δ K_mod m α) := by
  obtain ⟨hγ, hprice⟩ := explicit_common_price hτ hδ hα K_mod hcov m
  set l := uniformWindowLen δ K_mod m α
  set K := uniformWidthK δ K_mod m α
  obtain ⟨hT, hr⟩ := rigidProp_of_explicit_uniform_rigid K (half_pos hα)
  have hM := blockHeight_pos m
  have hB := blockCeiling_nonneg B
  have hpos := uniformNoiseConst_pos B hδ K_mod m hα
  refine ⟨hpos, fun s t hs ht => ?_⟩
  have hh := (ht.profile m hτ hδ.le).noise (hprice t ht) hα hγ hT hM hB hr
    (shiftNoise_isProbLaw (packBlocks s) (packBlocks t)) (hs.noise_le (packBlocks t))
  simp only [rowSteps_end] at hh
  apply hh.trans
  apply add_le_add le_rfl
  change excessRate _ _ _ _ _ * _ ≤ uniformNoiseConst B δ K_mod m α * _
  apply mul_le_mul_of_nonneg_left _ hpos.le
  have hl := drop2_le_energy_gain (packBlocks s) (packBlocks t)
  rw [← packBlocks_append] at hl
  rw [logPair_blockLaw_eq]
  exact add_le_add (add_le_add le_rfl hl) le_rfl

end BlockProjection

end CollatzLab.ExplicitUniform
