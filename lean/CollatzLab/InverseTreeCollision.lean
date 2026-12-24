/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Inverse Tree Collision Framework (Route B Stage 1)

Self-contained, constructive formalization of the core finite-group random-translation
inner-product collision machinery (distilled from `singletaps/collatz-inverse-tree-growth`,
commit `abebb367e66a9bc160b644778bf053689e194212`), together with:

1. Finite probability laws, additive convolution on `Ring3 m := ZMod (3 ^ m)`, and second-moment
   contraction inequalities (`dot_convolve_le_moment2`, `moment2_convolve_le`).
2. Ordered `CollisionBlock` alphabets (injective mod `2 ^ t`), concatenation `joinBlock`,
   difference-quotient carry shift `diffQuotShift`, and the exact two-segment factorization
   `moment2_joinBlock_eq_inner_product`.
3. Collision energy nonnegativity, subadditivity, quantitative drop bound
   `collisionEnergy_drop2_le`, and row ceilings (`collisionEnergy_le_blockCeiling_of_admissible`).
4. **Constructive** explicit `explicit_strict_rate` and `explicit_strict_rate_best_of_list`
   (zero `sInf`, zero compactness).
5. Exact pruned inverse tree recurrence `prunedLeaves`, `3 ^ (k + 1)`-periodicity, and period
   total `prunedLeaves_unit_period_sum` (`= 2 * 4 ^ k`).

Note: This module concerns pruned inverse-tree branch counts on `ℤ` and finite-group collision
energies. It makes **no** claim regarding forward Collatz stopping-time natural density
(unconditional odd and full-`ℕ` density increments from this module are `0`).
-/

set_option autoImplicit false

@[expose] public section

namespace CollatzLab.InverseTreeCollision

open Finset Real

/-! ## Section 1: Finite Probability Laws & Convolution on `Ring3 m` -/

/-- Additive cyclic group `ℤ / 3^m ℤ`. -/
abbrev Ring3 (m : ℕ) := ZMod (3 ^ m)

instance instNeZeroPow3 (m : ℕ) : NeZero (3 ^ m) := ⟨by positivity⟩

/-- Finite probability law on a `Fintype`. -/
structure IsProbLaw {α : Type*} [Fintype α] (μ : α → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_eq_one : ∑ x, μ x = 1

/-- Second moment (collision probability) `∑ x, (μ x)^2`. -/
noncomputable def moment2 {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ x, (μ x) ^ 2

theorem moment2_nonneg {α : Type*} [Fintype α] (μ : α → ℝ) : 0 ≤ moment2 μ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem IsProbLaw.le_one {α : Type*} [Fintype α] {μ : α → ℝ}
    (h : IsProbLaw μ) (x : α) : μ x ≤ 1 := by
  calc μ x ≤ ∑ y, μ y := single_le_sum (fun y _ => h.nonneg y) (mem_univ x)
    _ = 1 := h.sum_eq_one

theorem moment2_le_one {α : Type*} [Fintype α] {μ : α → ℝ} (h : IsProbLaw μ) :
    moment2 μ ≤ 1 := by
  calc moment2 μ = ∑ x, μ x * μ x := sum_congr rfl fun _ _ => sq _
    _ ≤ ∑ x, μ x * 1 := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (h.le_one x) (h.nonneg x)
    _ = ∑ x, μ x := sum_congr rfl fun _ _ => mul_one _
    _ = 1 := h.sum_eq_one

theorem one_le_card_mul_moment2 {α : Type*} [Fintype α] {μ : α → ℝ} (h : IsProbLaw μ) :
    1 ≤ (Fintype.card α : ℝ) * moment2 μ := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ μ (fun _ => (1 : ℝ))
  simp only [mul_one, h.sum_eq_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at hcs
  rw [moment2]
  linarith only [hcs]

theorem moment2_pos {α : Type*} [Fintype α] [Nonempty α] {μ : α → ℝ} (h : IsProbLaw μ) :
    0 < moment2 μ := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := one_le_card_mul_moment2 h
  nlinarith only [hcard, h1]

/-- Additive convolution `(μ * ν)(x) = ∑ y, μ(x - y) * ν(y)` on a finite abelian group. -/
noncomputable def convolve {G : Type*} [Fintype G] [AddCommGroup G]
    (μ ν : G → ℝ) (x : G) : ℝ :=
  ∑ y, μ (x - y) * ν y

theorem isProbLaw_convolve {G : Type*} [Fintype G] [AddCommGroup G]
    {μ ν : G → ℝ} (hμ : IsProbLaw μ) (hν : IsProbLaw ν) :
    IsProbLaw (convolve μ ν) where
  nonneg x := sum_nonneg fun y _ => mul_nonneg (hμ.nonneg _) (hν.nonneg _)
  sum_eq_one := by
    simp only [convolve]
    rw [sum_comm]
    have hshift : ∀ y : G, ∑ x : G, μ (x - y) * ν y = ν y := by
      intro y
      rw [← sum_mul]
      have hbi : ∑ x : G, μ (x - y) = ∑ x : G, μ x :=
        Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
      rw [hbi, hμ.sum_eq_one, one_mul]
    simp_rw [hshift]
    exact hν.sum_eq_one

theorem dot_convolve_eq_sum_translate {G : Type*} [Fintype G] [AddCommGroup G]
    (μ ν : G → ℝ) :
    (∑ x, μ x * convolve μ ν x) = ∑ y, ν y * ∑ x, μ x * μ (x - y) := by
  simp only [convolve, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem dot_convolve_sq_le {G : Type*} [Fintype G] [AddCommGroup G] (μ ν : G → ℝ) :
    (∑ x, μ x * convolve μ ν x) ^ 2 ≤ moment2 μ * moment2 (convolve μ ν) := by
  exact sum_mul_sq_le_sq_mul_sq univ μ (convolve μ ν)

theorem moment2_convolve_le {G : Type*} [Fintype G] [AddCommGroup G]
    {μ ν : G → ℝ} (hν : IsProbLaw ν) :
    moment2 (convolve μ ν) ≤ moment2 μ := by
  have hpt : ∀ x : G, (convolve μ ν x) ^ 2 ≤ ∑ y, ν y * (μ (x - y)) ^ 2 := by
    intro x
    have hcs := sum_mul_sq_le_sq_mul_sq univ
      (fun y => Real.sqrt (ν y) * μ (x - y)) (fun y => Real.sqrt (ν y))
    have hL : ∑ y, Real.sqrt (ν y) * μ (x - y) * Real.sqrt (ν y) = convolve μ ν x := by
      apply sum_congr rfl
      intro y _
      calc Real.sqrt (ν y) * μ (x - y) * Real.sqrt (ν y)
          = μ (x - y) * (Real.sqrt (ν y) * Real.sqrt (ν y)) := by ring
        _ = μ (x - y) * ν y := by rw [Real.mul_self_sqrt (hν.nonneg y)]
    have hR1 : ∑ y, (Real.sqrt (ν y) * μ (x - y)) ^ 2 = ∑ y, ν y * (μ (x - y)) ^ 2 := by
      apply sum_congr rfl
      intro y _
      rw [mul_pow, Real.sq_sqrt (hν.nonneg y)]
    have hR2 : ∑ y, (Real.sqrt (ν y)) ^ 2 = 1 := by
      calc ∑ y, (Real.sqrt (ν y)) ^ 2 = ∑ y, ν y :=
            sum_congr rfl fun y _ => Real.sq_sqrt (hν.nonneg y)
        _ = 1 := hν.sum_eq_one
    rw [hL, hR1, hR2, mul_one] at hcs
    exact hcs
  calc moment2 (convolve μ ν)
      = ∑ x, (convolve μ ν x) ^ 2 := rfl
    _ ≤ ∑ x, ∑ y, ν y * (μ (x - y)) ^ 2 := sum_le_sum fun x _ => hpt x
    _ = ∑ y, ∑ x, ν y * (μ (x - y)) ^ 2 := sum_comm
    _ = ∑ y, ν y * moment2 μ := by
        apply sum_congr rfl
        intro y _
        rw [← mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
    _ = (∑ y, ν y) * moment2 μ := (sum_mul ..).symm
    _ = moment2 μ := by rw [hν.sum_eq_one, one_mul]

theorem dot_convolve_le_moment2 {G : Type*} [Fintype G] [AddCommGroup G]
    {μ ν : G → ℝ} (hμ : IsProbLaw μ) (hν : IsProbLaw ν) :
    (∑ x, μ x * convolve μ ν x) ≤ moment2 μ := by
  have hsq : (∑ x, μ x * convolve μ ν x) ^ 2 ≤ (moment2 μ) ^ 2 := by
    calc (∑ x, μ x * convolve μ ν x) ^ 2
        ≤ moment2 μ * moment2 (convolve μ ν) := dot_convolve_sq_le μ ν
      _ ≤ moment2 μ * moment2 μ :=
          mul_le_mul_of_nonneg_left (moment2_convolve_le hν) (moment2_nonneg μ)
      _ = (moment2 μ) ^ 2 := (sq _).symm
  have hnn : 0 ≤ ∑ x, μ x * convolve μ ν x :=
    sum_nonneg fun x _ => mul_nonneg (hμ.nonneg x) ((isProbLaw_convolve hμ hν).nonneg x)
  nlinarith only [hsq, hnn, moment2_nonneg μ]

/-! ## Section 2: Ordered `CollisionBlock`, Concatenation & Exact Inner-Product Factorization -/

/-- Ordered deterministic integer alphabet injective modulo `2 ^ t`. -/
structure CollisionBlock where
  t : ℕ
  r : ℕ
  alphabet : Finset ℕ
  nonempty : alphabet.Nonempty
  injMod : ∀ a ∈ alphabet, ∀ b ∈ alphabet, a ≡ b [MOD 2 ^ t] → a = b

theorem CollisionBlock.ext_eq {p q : CollisionBlock}
    (ht : p.t = q.t) (hr : p.r = q.r) (ha : p.alphabet = q.alphabet) : p = q := by
  cases p; cases q; congr

/-- Digit concatenation map matching `singletaps` `RawInteger.lean` / `CollisionWord.lean`. -/
def blockDigits (p q : CollisionBlock) (z : ℕ × ℕ) : ℕ :=
  2 ^ q.t * z.1 + 3 ^ p.r * z.2

theorem blockDigits_recover (p q : CollisionBlock) {a b c d : ℕ}
    (hb : b ∈ q.alphabet) (hd : d ∈ q.alphabet)
    (he : blockDigits p q (a, b) ≡ blockDigits p q (c, d) [MOD 2 ^ (p.t + q.t)]) :
    a ≡ c [MOD 2 ^ p.t] ∧ b = d := by
  change 2 ^ q.t * a + 3 ^ p.r * b ≡ 2 ^ q.t * c + 3 ^ p.r * d [MOD 2 ^ (p.t + q.t)] at he
  rw [add_comm p.t, pow_add] at he
  have hc := he.of_dvd (dvd_mul_right (2 ^ q.t) (2 ^ p.t))
  have hz : ∀ n : ℕ, 2 ^ q.t * n ≡ 0 [MOD 2 ^ q.t] :=
    fun n => Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ n)
  have hbd := ((hz a).trans (hz c).symm).add_iff_left.mp hc
  have hcop : Nat.Coprime (2 ^ q.t) (3 ^ p.r) := Nat.Coprime.pow _ _ (by decide)
  have hbq : b = d := q.injMod b hb d hd (Nat.ModEq.cancel_left_of_coprime hcop hbd)
  subst hbq
  exact ⟨Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_right_cancel' _ he), rfl⟩

theorem blockDigits_injOn (p q : CollisionBlock) :
    Set.InjOn (blockDigits p q) ↑(p.alphabet ×ˢ q.alphabet) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  obtain ⟨hc, hd⟩ := mem_product.mp hcd
  obtain ⟨h1, h2⟩ := blockDigits_recover p q hb hd (by rw [he])
  exact Prod.ext (p.injMod a ha c hc h1) h2

/-- Concatenation of two ordered `CollisionBlock`s. -/
def joinBlock (p q : CollisionBlock) : CollisionBlock where
  t := p.t + q.t
  r := p.r + q.r
  alphabet := (p.alphabet ×ˢ q.alphabet).image (blockDigits p q)
  nonempty := (p.nonempty.product q.nonempty).image _
  injMod := by
    intro x hx y hy he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := mem_image.mp hy
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hc, hd⟩ := mem_product.mp hcd
    obtain ⟨h1, h2⟩ := blockDigits_recover p q hb hd he
    exact congrArg _ (Prod.ext (p.injMod a ha c hc h1) h2)

/-- Empty unit block (`t = 0, r = 0, alphabet = {0}`). -/
def blankBlock : CollisionBlock where
  t := 0
  r := 0
  alphabet := {0}
  nonempty := singleton_nonempty 0
  injMod := by simp

@[simp] theorem joinBlock_t (p q : CollisionBlock) : (joinBlock p q).t = p.t + q.t := rfl
@[simp] theorem joinBlock_r (p q : CollisionBlock) : (joinBlock p q).r = p.r + q.r := rfl

theorem joinBlock_mem {p q : CollisionBlock} {x : ℕ} :
    x ∈ (joinBlock p q).alphabet ↔
      ∃ a ∈ p.alphabet, ∃ b ∈ q.alphabet, 2 ^ q.t * a + 3 ^ p.r * b = x := by
  simp only [joinBlock, mem_image, Prod.exists, mem_product, blockDigits]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

@[simp] theorem joinBlock_card (p q : CollisionBlock) :
    (joinBlock p q).alphabet.card = p.alphabet.card * q.alphabet.card := by
  rw [joinBlock, card_image_of_injOn (blockDigits_injOn p q), card_product]

@[simp] theorem blankBlock_join (p : CollisionBlock) : joinBlock blankBlock p = p := by
  apply CollisionBlock.ext_eq (by simp [blankBlock]) (by simp [blankBlock])
  ext x; simp [joinBlock_mem, blankBlock]

@[simp] theorem joinBlock_blank (p : CollisionBlock) : joinBlock p blankBlock = p := by
  apply CollisionBlock.ext_eq (by simp [blankBlock]) (by simp [blankBlock])
  ext x; simp [joinBlock_mem, blankBlock]

theorem joinBlock_assoc (p q s : CollisionBlock) :
    joinBlock (joinBlock p q) s = joinBlock p (joinBlock q s) := by
  apply CollisionBlock.ext_eq
  · simp [Nat.add_assoc]
  · simp [Nat.add_assoc]
  · ext x
    simp only [joinBlock_mem, joinBlock_t, joinBlock_r]
    constructor
    · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      refine ⟨a, ha, 2 ^ s.t * b + 3 ^ q.r * c, ⟨b, hb, c, hc, rfl⟩, ?_⟩
      simp only [pow_add]; ring
    · rintro ⟨a, ha, y, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      refine ⟨2 ^ q.t * a + 3 ^ p.r * b, ⟨a, ha, b, hb, rfl⟩, c, hc, ?_⟩
      simp only [pow_add]; ring

theorem joinBlock_sum {α : Type*} [AddCommMonoid α] (p q : CollisionBlock) (f : ℕ → α) :
    ∑ x ∈ (joinBlock p q).alphabet, f x =
      ∑ a ∈ p.alphabet, ∑ b ∈ q.alphabet, f (blockDigits p q (a, b)) := by
  rw [joinBlock, sum_image (blockDigits_injOn p q), sum_product]

/-- Empirical residue distribution of a `CollisionBlock` on `Ring3 p.r`. -/
noncomputable def blockLaw (p : CollisionBlock) (x : Ring3 p.r) : ℝ :=
  (∑ a ∈ p.alphabet, if (a : Ring3 p.r) = x then (1 : ℝ) else 0) / (p.alphabet.card : ℝ)

theorem blockCard_pos (p : CollisionBlock) : (0 : ℝ) < (p.alphabet.card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr p.nonempty)

theorem blockLaw_isProbLaw (p : CollisionBlock) : IsProbLaw (blockLaw p) where
  nonneg x := div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (blockCard_pos p).le
  sum_eq_one := by
    simp only [blockLaw, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    have hne : (p.alphabet.card : ℝ) ≠ 0 := (blockCard_pos p).ne'
    simp [hne]

theorem blockLaw_eval (p : CollisionBlock) (g : Ring3 p.r → ℝ) :
    ∑ x, blockLaw p x * g x = (∑ a ∈ p.alphabet, g (a : Ring3 p.r)) / (p.alphabet.card : ℝ) := by
  simp only [blockLaw, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  simp [mul_comm]

/-- Collision pairs `(a, b) ∈ A × A` congruent modulo `3 ^ p.r`. -/
def blockCollPairs (p : CollisionBlock) : Finset (ℕ × ℕ) :=
  (p.alphabet ×ˢ p.alphabet).filter fun z => (z.1 : Ring3 p.r) = (z.2 : Ring3 p.r)

/-- Number of collision pairs modulo `3 ^ p.r`. -/
def blockPairs (p : CollisionBlock) : ℕ := (blockCollPairs p).card

theorem blockCollPairs_nonempty (p : CollisionBlock) : (blockCollPairs p).Nonempty := by
  obtain ⟨a, ha⟩ := p.nonempty
  exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩⟩

theorem blockPairs_pos (p : CollisionBlock) : (0 : ℝ) < (blockPairs p : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (blockCollPairs_nonempty p))

theorem blockPairs_eq_sum (p : CollisionBlock) :
    (blockPairs p : ℝ) =
      ∑ a ∈ p.alphabet, ∑ b ∈ p.alphabet, if (a : Ring3 p.r) = (b : Ring3 p.r) then 1 else 0 := by
  unfold blockPairs blockCollPairs
  rw [← sum_boole, sum_product]

theorem moment2_blockLaw_eq (p : CollisionBlock) :
    moment2 (blockLaw p) = (blockPairs p : ℝ) / (p.alphabet.card : ℝ) ^ 2 := by
  have hL : moment2 (blockLaw p) = ∑ x, blockLaw p x * blockLaw p x :=
    sum_congr rfl fun _ _ => sq _
  rw [hL, blockLaw_eval]
  have hterm : ∀ a : ℕ,
      blockLaw p (a : Ring3 p.r) =
        (∑ b ∈ p.alphabet, if (a : Ring3 p.r) = (b : Ring3 p.r) then (1 : ℝ) else 0) /
          (p.alphabet.card : ℝ) := by
    intro a
    simp only [blockLaw, eq_comm]
  simp_rw [hterm, div_eq_mul_inv, ← sum_mul]
  rw [← blockPairs_eq_sum]
  ring

private theorem natCast_ring3_eq_iff_dvd {m a b : ℕ} :
    (a : Ring3 m) = (b : Ring3 m) ↔ (3 : ℤ) ^ m ∣ (a : ℤ) - (b : ℤ) := by
  rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd]
  push_cast
  rfl

/-- Integer difference-quotient carry shift arising from `(a, b)` congruent mod `3 ^ p.r`. -/
def diffQuotShiftInt (p q : CollisionBlock) (a b : ℕ) : ℤ :=
  2 ^ q.t * (((a : ℤ) - (b : ℤ)) / (3 : ℤ) ^ p.r)

/-- Carry shift projected to `Ring3 q.r`. -/
def diffQuotShift (p q : CollisionBlock) (z : ℕ × ℕ) : Ring3 q.r :=
  (diffQuotShiftInt p q z.1 z.2 : Ring3 q.r)

/-- Empirical law of the carry shift `diffQuotShift p q` on `blockCollPairs p`. -/
noncomputable def shiftNoise (p q : CollisionBlock) (y : Ring3 q.r) : ℝ :=
  (∑ z ∈ blockCollPairs p, if diffQuotShift p q z = y then (1 : ℝ) else 0) / (blockPairs p : ℝ)

theorem shiftNoise_isProbLaw (p q : CollisionBlock) : IsProbLaw (shiftNoise p q) where
  nonneg y := div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (blockPairs_pos p).le
  sum_eq_one := by
    simp only [shiftNoise, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    have hne : ((blockCollPairs p).card : ℝ) ≠ 0 := by
      simpa only [blockPairs] using (blockPairs_pos p).ne'
    simp [blockPairs, hne]

theorem shiftNoise_eval (p q : CollisionBlock) (f : Ring3 q.r → ℝ) :
    ∑ y, shiftNoise p q y * f y =
      (∑ z ∈ blockCollPairs p, f (diffQuotShift p q z)) / (blockPairs p : ℝ) := by
  simp only [shiftNoise, div_eq_mul_inv, sum_mul]
  rw [sum_comm]
  simp [mul_comm]

private theorem shiftInt_mul_cancel {p : CollisionBlock} (q : CollisionBlock) {a b : ℕ}
    (he : (a : Ring3 p.r) = (b : Ring3 p.r)) :
    (3 : ℤ) ^ p.r * diffQuotShiftInt p q a b = 2 ^ q.t * ((a : ℤ) - (b : ℤ)) := by
  rw [diffQuotShiftInt, mul_left_comm, Int.mul_ediv_cancel' (natCast_ring3_eq_iff_dvd.mp he)]

private theorem first_mod_three_pow {m t a b u v : ℕ}
    (he : 2 ^ t * a + 3 ^ m * u ≡ 2 ^ t * b + 3 ^ m * v [MOD 3 ^ m]) :
    a ≡ b [MOD 3 ^ m] := by
  have hz : ∀ w : ℕ, 3 ^ m * w ≡ 0 [MOD 3 ^ m] :=
    fun w => Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ w)
  have hcop : Nat.Coprime (3 ^ m) (2 ^ t) := Nat.Coprime.pow _ _ (by decide)
  exact Nat.ModEq.cancel_left_of_coprime hcop
    (Nat.ModEq.add_right_cancel ((hz u).trans (hz v).symm) he)

theorem blockDigits_coll_iff (p q : CollisionBlock) (a b u v : ℕ) :
    (blockDigits p q (a, u) : Ring3 (joinBlock p q).r) =
      (blockDigits p q (b, v) : Ring3 (joinBlock p q).r) ↔
      (a : Ring3 p.r) = (b : Ring3 p.r) ∧
        (v : Ring3 q.r) - diffQuotShift p q (a, b) = (u : Ring3 q.r) := by
  constructor
  · intro he
    have ha : (a : Ring3 p.r) = (b : Ring3 p.r) := by
      rw [ZMod.natCast_eq_natCast_iff] at he ⊢
      exact first_mod_three_pow (he.of_dvd (pow_dvd_pow 3 (Nat.le_add_right p.r q.r)))
    refine ⟨ha, ?_⟩
    have hf : (blockDigits p q (a, u) : ℤ) - (blockDigits p q (b, v) : ℤ) =
        (3 : ℤ) ^ p.r * ((u : ℤ) + diffQuotShiftInt p q a b - (v : ℤ)) := by
      simp only [blockDigits, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_sub, mul_add ((3 : ℤ) ^ p.r) (u : ℤ), shiftInt_mul_cancel q ha]
      ring
    rw [natCast_ring3_eq_iff_dvd, hf, joinBlock_r, pow_add,
      Int.mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ p.r ≠ 0)] at he
    have hz : (((u : ℤ) + diffQuotShiftInt p q a b - (v : ℤ) : ℤ) : Ring3 q.r) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast he)
    push_cast at hz
    have hdiff : (u : Ring3 q.r) + diffQuotShift p q (a, b) = (v : Ring3 q.r) := by
      unfold diffQuotShift
      exact sub_eq_zero.mp hz
    exact eq_of_sub_eq_zero (by rw [← hdiff]; ring)
  · rintro ⟨ha, hsub⟩
    have hdiff : (u : Ring3 q.r) + diffQuotShift p q (a, b) = (v : Ring3 q.r) := by
      have := congrArg (· + diffQuotShift p q (a, b)) hsub
      simpa [sub_add_cancel, add_comm] using this.symm
    have hz : (((u : ℤ) + diffQuotShiftInt p q a b - (v : ℤ) : ℤ) : Ring3 q.r) = 0 := by
      push_cast
      unfold diffQuotShift at hdiff
      exact sub_eq_zero.mpr hdiff
    have hdvd : (3 : ℤ) ^ q.r ∣ (u : ℤ) + diffQuotShiftInt p q a b - (v : ℤ) := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      exact_mod_cast h0
    have hf : (blockDigits p q (a, u) : ℤ) - (blockDigits p q (b, v) : ℤ) =
        (3 : ℤ) ^ p.r * ((u : ℤ) + diffQuotShiftInt p q a b - (v : ℤ)) := by
      simp only [blockDigits, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_sub, mul_add ((3 : ℤ) ^ p.r) (u : ℤ), shiftInt_mul_cancel q ha]
      ring
    rw [natCast_ring3_eq_iff_dvd, hf, joinBlock_r, pow_add,
      Int.mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ p.r ≠ 0)]
    exact hdvd

private theorem translated_sub_eq (q : CollisionBlock) (y : Ring3 q.r) :
    (∑ x, blockLaw q x * blockLaw q (x - y)) * (q.alphabet.card : ℝ) ^ 2 =
      ∑ v ∈ q.alphabet, ∑ u ∈ q.alphabet,
        if (v : Ring3 q.r) - y = (u : Ring3 q.r) then 1 else 0 := by
  have he : ∀ v : ℕ,
      blockLaw q ((v : Ring3 q.r) - y) =
        (∑ u ∈ q.alphabet, if (v : Ring3 q.r) - y = (u : Ring3 q.r) then (1 : ℝ) else 0) /
          (q.alphabet.card : ℝ) := by
    intro v; simp only [blockLaw, eq_comm]
  rw [blockLaw_eval]
  simp_rw [he, div_eq_mul_inv, ← sum_mul]
  have hne : (q.alphabet.card : ℝ) ≠ 0 := (blockCard_pos q).ne'
  field_simp

/-- Exact pair-count factorization for two concatenated blocks. -/
theorem blockPairs_joinBlock (p q : CollisionBlock) :
    (blockPairs (joinBlock p q) : ℝ) =
      (∑ x, blockLaw q x * convolve (blockLaw q) (shiftNoise p q) x) *
        (blockPairs p : ℝ) * (q.alphabet.card : ℝ) ^ 2 := by
  rw [blockPairs_eq_sum, joinBlock_sum]
  have hinner : ∀ x : ℕ,
      (∑ y ∈ (joinBlock p q).alphabet,
        if (x : Ring3 (joinBlock p q).r) = (y : Ring3 (joinBlock p q).r) then (1 : ℝ) else 0) =
      ∑ b ∈ p.alphabet, ∑ v ∈ q.alphabet,
        if (x : Ring3 (joinBlock p q).r) = (blockDigits p q (b, v) : Ring3 (joinBlock p q).r)
        then 1 else 0 := fun x => joinBlock_sum p q _
  simp_rw [hinner]
  have hrhs :
      (∑ x, blockLaw q x * convolve (blockLaw q) (shiftNoise p q) x) *
          (blockPairs p : ℝ) * (q.alphabet.card : ℝ) ^ 2 =
        ∑ a ∈ p.alphabet, ∑ b ∈ p.alphabet,
          if (a : Ring3 p.r) = (b : Ring3 p.r)
          then ∑ v ∈ q.alphabet, ∑ u ∈ q.alphabet,
            if (v : Ring3 q.r) - diffQuotShift p q (a, b) = (u : Ring3 q.r) then 1 else 0
          else 0 := by
    rw [dot_convolve_eq_sum_translate]
    rw [show (∑ y, shiftNoise p q y * ∑ x, blockLaw q x * blockLaw q (x - y)) *
        (blockPairs p : ℝ) =
        ∑ z ∈ blockCollPairs p,
          ∑ x, blockLaw q x * blockLaw q (x - diffQuotShift p q z) from by
        rw [shiftNoise_eval, div_mul_cancel₀ _ (blockPairs_pos p).ne']]
    rw [sum_mul]
    simp_rw [translated_sub_eq]
    rw [blockCollPairs, sum_filter, sum_product]
  rw [hrhs]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases ha : (a : Ring3 p.r) = (b : Ring3 p.r)
  · simp only [ha, ite_true, blockDigits_coll_iff, true_and]
    exact sum_comm
  · simp only [ha, ite_false, blockDigits_coll_iff, false_and, sum_const_zero]

/-- **Flagship Two-Segment Inner-Product Theorem**:
the second moment of `joinBlock p q` equals `moment2 (blockLaw p)` times the inner product
of `blockLaw q` with its random-translation convolution by `shiftNoise p q`. -/
theorem moment2_joinBlock_eq_inner_product (p q : CollisionBlock) :
    moment2 (blockLaw (joinBlock p q)) =
      moment2 (blockLaw p) *
        ∑ x, blockLaw q x * convolve (blockLaw q) (shiftNoise p q) x := by
  rw [moment2_blockLaw_eq, moment2_blockLaw_eq, blockPairs_joinBlock, joinBlock_card]
  push_cast
  have hp : (p.alphabet.card : ℝ) ≠ 0 := (blockCard_pos p).ne'
  have hq : (q.alphabet.card : ℝ) ≠ 0 := (blockCard_pos q).ne'
  field_simp

/-- Collision energy `log(3^r * moment2 (blockLaw p))`. -/
noncomputable def collisionEnergy (p : CollisionBlock) : ℝ :=
  Real.log ((3 : ℝ) ^ p.r * moment2 (blockLaw p))

theorem collisionEnergy_nonneg (p : CollisionBlock) : 0 ≤ collisionEnergy p := by
  unfold collisionEnergy
  apply Real.log_nonneg
  have h1 := one_le_card_mul_moment2 (blockLaw_isProbLaw p)
  simp only [ZMod.card, Nat.cast_pow, Nat.cast_ofNat] at h1
  exact h1

theorem collisionEnergy_le_r_log_three (p : CollisionBlock) :
    collisionEnergy p ≤ (p.r : ℝ) * Real.log 3 := by
  unfold collisionEnergy
  have hm_pos : 0 < moment2 (blockLaw p) := moment2_pos (blockLaw_isProbLaw p)
  have hle : (3 : ℝ) ^ p.r * moment2 (blockLaw p) ≤ (3 : ℝ) ^ p.r :=
    mul_le_of_le_one_right (by positivity) (moment2_le_one (blockLaw_isProbLaw p))
  calc Real.log ((3 : ℝ) ^ p.r * moment2 (blockLaw p))
      ≤ Real.log ((3 : ℝ) ^ p.r) := Real.log_le_log (by positivity) hle
    _ = (p.r : ℝ) * Real.log 3 := Real.log_pow 3 p.r

theorem collisionEnergy_blank : collisionEnergy blankBlock = 0 := by
  unfold collisionEnergy
  have h3 : (3 : ℝ) ^ blankBlock.r = 1 := by simp [blankBlock]
  have hm : moment2 (blockLaw blankBlock) = 1 := by
    rw [moment2_blockLaw_eq]
    have hp : blockPairs blankBlock = 1 := by decide
    have hc : blankBlock.alphabet.card = 1 := by decide
    rw [hp, hc]; norm_num
  rw [h3, hm, one_mul, Real.log_one]

/-- Quantitative second-moment drop bound (from Cauchy-Schwarz on the inner product). -/
theorem collisionEnergy_drop2_le (p q : CollisionBlock) :
    Real.log (moment2 (blockLaw q) / moment2 (convolve (blockLaw q) (shiftNoise p q))) ≤
      2 * (collisionEnergy p + collisionEnergy q - collisionEnergy (joinBlock p q)) := by
  set a := blockLaw q
  set b := shiftNoise p q
  set c := convolve a b
  set D := ∑ x, a x * c x
  have hprod : moment2 (blockLaw (joinBlock p q)) = moment2 (blockLaw p) * D :=
    moment2_joinBlock_eq_inner_product p q
  have hpos_j : 0 < moment2 (blockLaw (joinBlock p q)) :=
    moment2_pos (blockLaw_isProbLaw (joinBlock p q))
  have hpos_p : 0 < moment2 (blockLaw p) := moment2_pos (blockLaw_isProbLaw p)
  have hpos_q : 0 < moment2 a := moment2_pos (blockLaw_isProbLaw q)
  have hpos_c : 0 < moment2 c :=
    moment2_pos (isProbLaw_convolve (blockLaw_isProbLaw q) (shiftNoise_isProbLaw p q))
  have hD_pos : 0 < D := by
    rw [hprod] at hpos_j
    exact pos_of_mul_pos_right hpos_j hpos_p.le
  have hcs : D ^ 2 ≤ moment2 a * moment2 c := dot_convolve_sq_le a b
  have hlog_cs : Real.log (D ^ 2) ≤ Real.log (moment2 a * moment2 c) :=
    Real.log_le_log (pow_pos hD_pos 2) hcs
  rw [Real.log_pow, Real.log_mul hpos_q.ne' hpos_c.ne'] at hlog_cs
  have h3r : (3 : ℝ) ^ (joinBlock p q).r = (3 : ℝ) ^ p.r * (3 : ℝ) ^ q.r := by
    rw [joinBlock_r, pow_add]
  unfold collisionEnergy
  rw [h3r, hprod,
    Real.log_mul (by positivity) hpos_p.ne',
    Real.log_mul (by positivity) hpos_q.ne',
    show ((3 : ℝ) ^ p.r * (3 : ℝ) ^ q.r) * (moment2 (blockLaw p) * D) =
      ((3 : ℝ) ^ p.r * moment2 (blockLaw p)) * ((3 : ℝ) ^ q.r * D) by ring,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hpos_p.ne',
    Real.log_mul (by positivity) hD_pos.ne',
    Real.log_div hpos_q.ne' hpos_c.ne']
  push_cast at hlog_cs
  linarith only [hlog_cs]

/-- Subadditivity of collision energy under block concatenation. -/
theorem collisionEnergy_join_le (p q : CollisionBlock) :
    collisionEnergy (joinBlock p q) ≤ collisionEnergy p + collisionEnergy q := by
  have hpos_q : 0 < moment2 (blockLaw q) := moment2_pos (blockLaw_isProbLaw q)
  have hpos_c : 0 < moment2 (convolve (blockLaw q) (shiftNoise p q)) :=
    moment2_pos (isProbLaw_convolve (blockLaw_isProbLaw q) (shiftNoise_isProbLaw p q))
  have hratio : 1 ≤ moment2 (blockLaw q) / moment2 (convolve (blockLaw q) (shiftNoise p q)) :=
    (one_le_div hpos_c).mpr (moment2_convolve_le (shiftNoise_isProbLaw p q))
  have hlog_nn : 0 ≤ Real.log (moment2 (blockLaw q) /
      moment2 (convolve (blockLaw q) (shiftNoise p q))) := Real.log_nonneg hratio
  linarith only [hlog_nn, collisionEnergy_drop2_le p q]

/-! ## Section 3: Row Ceilings & Constructive Explicit `strict_rate` (Zero `sInf`) -/

/-- Concatenate a list of ordered `CollisionBlock`s in sequence. -/
def packBlocks (s : List CollisionBlock) : CollisionBlock :=
  s.foldr joinBlock blankBlock

@[simp] theorem packBlocks_nil : packBlocks [] = blankBlock := rfl
@[simp] theorem packBlocks_cons (p : CollisionBlock) (s : List CollisionBlock) :
    packBlocks (p :: s) = joinBlock p (packBlocks s) := rfl

theorem packBlocks_append (s u : List CollisionBlock) :
    packBlocks (s ++ u) = joinBlock (packBlocks s) (packBlocks u) := by
  induction s with
  | nil => simp
  | cons p s ih => simp [ih, joinBlock_assoc]

theorem collisionEnergy_pack_append (s u : List CollisionBlock) :
    collisionEnergy (packBlocks (s ++ u)) ≤
      collisionEnergy (packBlocks s) + collisionEnergy (packBlocks u) := by
  rw [packBlocks_append]
  exact collisionEnergy_join_le _ _

/-- Per-row entropy shortfall `(r * log 3 - log |A|)_+`. -/
noncomputable def blockShortfall (p : CollisionBlock) : ℝ :=
  max ((p.r : ℝ) * Real.log 3 - Real.log (p.alphabet.card : ℝ)) 0

/-- Per-row logarithmic duration weight `1 + log(1 + t)`. -/
noncomputable def blockWeight (p : CollisionBlock) : ℝ :=
  1 + Real.log (1 + (p.t : ℝ))

/-- Per-row target cost `shortfall + τ * weight + δ`. -/
noncomputable def blockTarget (τ δ : ℝ) (p : CollisionBlock) : ℝ :=
  blockShortfall p + τ * blockWeight p + δ

/-- Uniform per-row energy ceiling for width-`B` admissible rows. -/
noncomputable def blockCeiling (B : ℕ) : ℝ :=
  (B : ℝ) * Real.log 3 + ((B : ℝ) + 1) * Real.log 2

/-- List sum of a per-block real cost function. -/
def sumBlocks (f : CollisionBlock → ℝ) (s : List CollisionBlock) : ℝ :=
  (s.map f).sum

@[simp] theorem sumBlocks_nil (f : CollisionBlock → ℝ) : sumBlocks f [] = 0 := rfl
@[simp] theorem sumBlocks_cons (f : CollisionBlock → ℝ) (p : CollisionBlock)
    (s : List CollisionBlock) : sumBlocks f (p :: s) = f p + sumBlocks f s := rfl
@[simp] theorem sumBlocks_append (f : CollisionBlock → ℝ) (s u : List CollisionBlock) :
    sumBlocks f (s ++ u) = sumBlocks f s + sumBlocks f u := by simp [sumBlocks]

theorem sumBlocks_nonneg {f : CollisionBlock → ℝ} (hf : ∀ p, 0 ≤ f p)
    (s : List CollisionBlock) : 0 ≤ sumBlocks f s := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih => exact add_nonneg (hf p) ih

theorem blockShortfall_nonneg (p : CollisionBlock) : 0 ≤ blockShortfall p := le_max_right _ _

theorem blockWeight_nonneg (p : CollisionBlock) : 0 ≤ blockWeight p :=
  add_nonneg zero_le_one (Real.log_nonneg (by simp))

theorem blockTarget_nonneg {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (p : CollisionBlock) :
    0 ≤ blockTarget τ δ p :=
  add_nonneg (add_nonneg (blockShortfall_nonneg p) (mul_nonneg hτ (blockWeight_nonneg p))) hδ

theorem blockCeiling_nonneg (B : ℕ) : 0 ≤ blockCeiling B :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg B) (Real.log_nonneg (by norm_num)))
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))

theorem sumBlocks_target_eq (τ δ : ℝ) (s : List CollisionBlock) :
    sumBlocks (blockTarget τ δ) s =
      sumBlocks blockShortfall s + τ * sumBlocks blockWeight s + δ * (s.length : ℝ) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [sumBlocks_cons, sumBlocks_cons, sumBlocks_cons, ih,
      List.length_cons, Nat.cast_add, Nat.cast_one, blockTarget]
    ring

theorem sumBlocks_target_shift (τ δ u : ℝ) (s : List CollisionBlock) :
    sumBlocks (blockTarget τ (δ - u)) s =
      sumBlocks (blockTarget τ δ) s - u * (s.length : ℝ) := by
  rw [sumBlocks_target_eq, sumBlocks_target_eq]
  ring

/-- Small row condition (`t ≤ B`, bounded numerators `≤ 2^(2B)`). -/
def SmallRow (B : ℕ) (p : CollisionBlock) : Prop :=
  p.t ≤ B ∧ ∀ x ∈ p.alphabet, x ≤ 2 ^ (2 * B)

/-- Long regular row condition (`1/8 ≤ r/t ≤ 1/2`, density `2^t ≤ 2^B |A|`, `x ≤ 2^t`). -/
def LongRow (B : ℕ) (p : CollisionBlock) : Prop :=
  p.t ≤ 8 * p.r ∧ 2 * p.r ≤ p.t ∧ 2 ^ p.t ≤ 2 ^ B * p.alphabet.card ∧
    ∀ x ∈ p.alphabet, x ≤ 2 ^ p.t

/-- Admissible row of width parameter `B`. -/
def AdmissibleRow (B : ℕ) (p : CollisionBlock) : Prop :=
  0 < p.t ∧ p.r ≤ p.t ∧ (SmallRow B p ∨ LongRow B p)

private theorem fibre_card_le {S : Finset ℕ} {M L : ℕ}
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

theorem moment2_blockLaw_cap {p : CollisionBlock} {M : ℕ} (hM : ∀ x ∈ p.alphabet, x ≤ M) :
    moment2 (blockLaw p) ≤ (1 + (M : ℝ) / (3 : ℝ) ^ p.r) / (p.alphabet.card : ℝ) := by
  have hatom : ∀ x : Ring3 p.r,
      blockLaw p x ≤ (1 + (M : ℝ) / (3 : ℝ) ^ p.r) / (p.alphabet.card : ℝ) := by
    intro x
    rw [blockLaw, sum_boole]
    apply div_le_div_of_nonneg_right _ (blockCard_pos p).le
    let F : Finset ℕ := p.alphabet.filter fun a : ℕ => (a : Ring3 p.r) = x
    have hf := fibre_card_le (S := F) (M := M) (L := 3 ^ p.r)
      (fun a ha => hM a (mem_filter.mp ha).1)
      (fun a ha b hb => (ZMod.natCast_eq_natCast_iff a b (3 ^ p.r)).mp
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
    simpa only [F, Nat.cast_pow, Nat.cast_ofNat] using hf
  calc moment2 (blockLaw p)
      = ∑ x, blockLaw p x * blockLaw p x := sum_congr rfl fun _ _ => sq _
    _ ≤ ∑ x, blockLaw p x * ((1 + (M : ℝ) / (3 : ℝ) ^ p.r) / (p.alphabet.card : ℝ)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hatom x) ((blockLaw_isProbLaw p).nonneg x)
    _ = (∑ x, blockLaw p x) * ((1 + (M : ℝ) / (3 : ℝ) ^ p.r) / (p.alphabet.card : ℝ)) :=
        (sum_mul ..).symm
    _ = (1 + (M : ℝ) / (3 : ℝ) ^ p.r) / (p.alphabet.card : ℝ) := by
        rw [(blockLaw_isProbLaw p).sum_eq_one, one_mul]

theorem collisionEnergy_le_blockCeiling_of_smallRow {B : ℕ} {p : CollisionBlock}
    (hr : p.r ≤ p.t) (hs : SmallRow B p) : collisionEnergy p ≤ blockCeiling B := by
  have h1 := collisionEnergy_le_r_log_three p
  have h2 : (p.r : ℝ) * Real.log 3 ≤ (B : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr.trans hs.1) (Real.log_nonneg (by norm_num))
  have h3 : 0 ≤ ((B : ℝ) + 1) * Real.log 2 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  unfold blockCeiling
  linarith only [h1, h2, h3]

theorem collisionEnergy_le_blockCeiling_of_longRow {B : ℕ} {p : CollisionBlock}
    (hl : LongRow B p) : collisionEnergy p ≤ blockCeiling B := by
  have hcap := moment2_blockLaw_cap hl.2.2.2
  push_cast at hcap
  have h32 : (3 : ℝ) ^ p.r ≤ (2 : ℝ) ^ p.t := by
    calc (3 : ℝ) ^ p.r ≤ (4 : ℝ) ^ p.r := pow_le_pow_left₀ (by norm_num) (by norm_num) p.r
      _ = ((2 : ℝ) ^ 2) ^ p.r := by norm_num
      _ = (2 : ℝ) ^ (2 * p.r) := (pow_mul 2 2 p.r).symm
      _ ≤ (2 : ℝ) ^ p.t := pow_le_pow_right₀ (by norm_num) hl.2.1
  have hdens : (2 : ℝ) ^ p.t ≤ (2 : ℝ) ^ B * (p.alphabet.card : ℝ) := by
    exact_mod_cast hl.2.2.1
  have hpos_card := blockCard_pos p
  have hbound : (3 : ℝ) ^ p.r * moment2 (blockLaw p) ≤ (2 : ℝ) ^ (B + 1) := by
    refine (mul_le_mul_of_nonneg_left hcap (by positivity)).trans ?_
    rw [pow_succ, ← mul_div_assoc, div_le_iff₀ hpos_card, mul_add, mul_one,
      mul_div_cancel₀ _ (by positivity : (3 : ℝ) ^ p.r ≠ 0)]
    linarith only [h32, hdens]
  have hm_pos := moment2_pos (blockLaw_isProbLaw p)
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hBnn : 0 ≤ (B : ℝ) * Real.log 3 :=
    mul_nonneg (Nat.cast_nonneg B) (Real.log_nonneg (by norm_num))
  unfold collisionEnergy blockCeiling
  linarith only [hlog, hBnn]

theorem collisionEnergy_le_blockCeiling_of_admissible {B : ℕ} {p : CollisionBlock}
    (hp : AdmissibleRow B p) : collisionEnergy p ≤ blockCeiling B := by
  rcases hp.2.2 with hs | hl
  · exact collisionEnergy_le_blockCeiling_of_smallRow hp.2.1 hs
  · exact collisionEnergy_le_blockCeiling_of_longRow hl

/-- Explicit, fully constructive collision energy bound (no `sInf` or existential quantifier). -/
def ExplicitCollisionBound (P : CollisionBlock → Prop) (τ δ C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ s, (∀ p ∈ s, P p) → collisionEnergy (packBlocks s) ≤ sumBlocks (blockTarget τ δ) s + C

/-- Base explicit bound from any uniform per-block energy ceiling `M`. -/
theorem explicit_collisionBound_init {P : CollisionBlock → Prop} {τ M : ℝ}
    (hτ : 0 ≤ τ) (_hM_nn : 0 ≤ M) (hM : ∀ p, P p → collisionEnergy p ≤ M) :
    ExplicitCollisionBound P τ M 0 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  induction s with
  | nil => simp [collisionEnergy_blank]
  | cons p s ih =>
    have hp : P p := hs p (by simp)
    have hrest : ∀ q ∈ s, P q := fun q hq => hs q (by simp [hq])
    have hj := collisionEnergy_join_le p (packBlocks s)
    have ht : M ≤ blockTarget τ M p :=
      le_add_of_nonneg_left
        (add_nonneg (blockShortfall_nonneg p) (mul_nonneg hτ (blockWeight_nonneg p)))
    rw [packBlocks_cons, sumBlocks_cons, add_zero]
    linarith only [hj, hM p hp, ih hrest, ht]

/-- **Constructive Explicit `strict_rate`**:
if every length-`n` admissible list has energy slack `≥ α` below `blockTarget τ δ`,
then the per-row rate drops explicitly from `δ` to `δ - α / n` with explicit constant
`C = M * n + α`. Zero `sInf`, zero compactness. -/
theorem explicit_strict_rate {P : CollisionBlock → Prop} {M τ δ α : ℝ} {n : ℕ}
    (hM_nn : 0 ≤ M) (hM : ∀ p, P p → collisionEnergy p ≤ M)
    (hn : 0 < n) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hslack : ∀ s, (∀ p ∈ s, P p) → s.length = n →
      collisionEnergy (packBlocks s) + α ≤ sumBlocks (blockTarget τ δ) s) :
    ExplicitCollisionBound P τ (δ - α / (n : ℝ)) (M * (n : ℝ) + α) := by
  have hC : 0 ≤ M * (n : ℝ) + α := by positivity
  refine ⟨hC, ?_⟩
  have hceil : ∀ s, (∀ p ∈ s, P p) → collisionEnergy (packBlocks s) ≤ M * (s.length : ℝ) := by
    intro s hs
    induction s with
    | nil => simp [collisionEnergy_blank]
    | cons p s ih =>
      have hp : P p := hs p (by simp)
      have hrest : ∀ q ∈ s, P q := fun q hq => hs q (by simp [hq])
      rw [packBlocks_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [collisionEnergy_join_le p (packBlocks s), hM p hp, ih hrest]
  intro s
  induction s using (measure (List.length (α := CollisionBlock))).wf.induction with
  | _ s ih =>
    intro hs
    by_cases hlen : n ≤ s.length
    · let p := s.take n
      let u := s.drop n
      have hpu : p ++ u = s := List.take_append_drop n s
      have hp_mem : ∀ q ∈ p, P q :=
        fun q hq => hs q (by rw [← hpu]; exact List.mem_append_left u hq)
      have hu_mem : ∀ q ∈ u, P q :=
        fun q hq => hs q (by rw [← hpu]; exact List.mem_append_right p hq)
      have hp_len : p.length = n := by rw [List.length_take, min_eq_left hlen]
      have hu_lt : u.length < s.length := by
        change (s.drop n).length < s.length
        rw [List.length_drop]; omega
      have hstep := hslack p hp_mem hp_len
      have hshift := sumBlocks_target_shift τ δ (α / (n : ℝ)) p
      rw [hp_len, div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] at hshift
      have hiu := ih u hu_lt hu_mem
      have hsub := collisionEnergy_pack_append p u
      rw [← hpu, sumBlocks_append]
      linarith only [hstep, hshift, hiu, hsub]
    · have hlt : (s.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_not_ge hlen
      have h1 : collisionEnergy (packBlocks s) ≤ M * (n : ℝ) :=
        (hceil s hs).trans (mul_le_mul_of_nonneg_left hlt hM_nn)
      have h2 : α / (n : ℝ) * (s.length : ℝ) ≤ α := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]
        exact mul_le_mul_of_nonneg_left hlt hα
      have h3 := sumBlocks_nonneg (blockTarget_nonneg hτ hδ) s
      rw [sumBlocks_target_shift]
      linarith only [h1, h2, h3]

/-- Monotonicity of `ExplicitCollisionBound` in the per-row slack rate `δ`. -/
theorem explicit_collisionBound_weaken {P : CollisionBlock → Prop} {τ δ₁ δ₂ C : ℝ}
    (h : ExplicitCollisionBound P τ δ₁ C) (hδ : δ₁ ≤ δ₂) :
    ExplicitCollisionBound P τ δ₂ C := by
  refine ⟨h.1, fun s hs => ?_⟩
  have hshift := sumBlocks_target_shift τ δ₂ (δ₂ - δ₁) s
  rw [show δ₂ - (δ₂ - δ₁) = δ₁ by ring] at hshift
  have hnn : 0 ≤ (δ₂ - δ₁) * (s.length : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hδ) (Nat.cast_nonneg _)
  linarith only [h.2 s hs, hshift, hnn]

/-- Choose the tighter of two explicit collision bounds. -/
theorem explicit_collisionBound_choose_min {P : CollisionBlock → Prop} {τ δ₁ δ₂ C₁ C₂ : ℝ}
    (h₁ : ExplicitCollisionBound P τ δ₁ C₁) (h₂ : ExplicitCollisionBound P τ δ₂ C₂) :
    ExplicitCollisionBound P τ (min δ₁ δ₂) (if δ₁ ≤ δ₂ then C₁ else C₂) := by
  split_ifs with hle
  · rw [min_eq_left hle]; exact h₁
  · rw [min_eq_right (le_of_not_ge hle)]; exact h₂

/-- Compose a finite sequence of explicit slack witnesses (each reducing rate `δ` by `α/n`)
to obtain an explicit bound at the best rate achieved by any witness in the list. -/
theorem explicit_strict_rate_best_of_list {P : CollisionBlock → Prop} {M τ δ : ℝ}
    (hM_nn : 0 ≤ M) (hM : ∀ p, P p → collisionEnergy p ≤ M)
    (hτ : 0 ≤ τ) (hδ_nn : 0 ≤ δ)
    (steps : List (ℕ × ℝ))
    (hpos : ∀ st ∈ steps, 0 < st.1 ∧ 0 ≤ st.2)
    (hwit : ∀ st ∈ steps, ∀ s, (∀ p ∈ s, P p) → s.length = st.1 →
      collisionEnergy (packBlocks s) + st.2 ≤ sumBlocks (blockTarget τ δ) s) :
    ∃ δ' C : ℝ,
      (∀ st ∈ steps, δ' ≤ δ - st.2 / (st.1 : ℝ)) ∧
      ExplicitCollisionBound P τ δ' C := by
  induction steps with
  | nil =>
    have hinit := explicit_collisionBound_init hτ hM_nn hM
    exact ⟨max δ M, 0, by simp, explicit_collisionBound_weaken hinit (le_max_right δ M)⟩
  | cons st rest ih =>
    have hst_pos := hpos st (by simp)
    have hst_wit := hwit st (by simp)
    have h1 := explicit_strict_rate hM_nn hM hst_pos.1 hτ hδ_nn hst_pos.2 hst_wit
    obtain ⟨δ_r, C_r, hle_r, hb_r⟩ := ih
      (fun x hx => hpos x (by simp [hx]))
      (fun x hx => hwit x (by simp [hx]))
    refine ⟨min (δ - st.2 / (st.1 : ℝ)) δ_r,
      if δ - st.2 / (st.1 : ℝ) ≤ δ_r then M * (st.1 : ℝ) + st.2 else C_r, ?_,
      explicit_collisionBound_choose_min h1 hb_r⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxr
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle_r x hxr)

/-! ## Section 4: Pruned Inverse Tree Recurrence & Exact Period Total (B1 Bridge) -/

/-- Accelerated shortcut Collatz map on `ℤ`. -/
def shortcutT (x : ℤ) : ℤ :=
  if Even x then x / 2 else (3 * x + 1) / 2

/-- Exact Applegate–Lagarias pruned inverse tree leaf count recurrence on `ℤ`. -/
def prunedLeaves : ℕ → ℤ → ℕ
  | 0, _ => 1
  | k + 1, a =>
      prunedLeaves k (2 * a) +
        if a % 9 = 2 ∨ a % 9 = 8 then prunedLeaves k ((2 * a - 1) / 3) else 0

theorem prunedLeaves_pos (k : ℕ) (a : ℤ) : 0 < prunedLeaves k a := by
  induction k generalizing a with
  | zero => simp [prunedLeaves]
  | succ k ih =>
    unfold prunedLeaves
    exact Nat.add_pos_left (ih (2 * a)) _

/-- Exact `3 ^ (k + 1)`-periodicity of `prunedLeaves k`. -/
theorem prunedLeaves_periodic (k : ℕ) (a : ℤ) :
    prunedLeaves k (a + (3 : ℤ) ^ (k + 1)) = prunedLeaves k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have hpow : (3 : ℤ) ^ (k + 2) = 3 * (3 : ℤ) ^ (k + 1) := by ring
    have h9 : (9 : ℤ) ∣ (3 : ℤ) ^ (k + 2) := by
      have : (3 : ℤ) ^ (k + 2) = 9 * (3 : ℤ) ^ k := by ring
      rw [this]; exact dvd_mul_right 9 _
    have hmod : (a + (3 : ℤ) ^ (k + 2)) % 9 = a % 9 := by
      obtain ⟨q, hq⟩ := h9
      rw [hq]; omega
    have hmul : ∀ b : ℤ, ∀ m : ℕ,
        prunedLeaves k (b + (m : ℤ) * (3 : ℤ) ^ (k + 1)) = prunedLeaves k b := by
      intro b m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ih, ihm]
    unfold prunedLeaves
    have h1 : prunedLeaves k (2 * (a + (3 : ℤ) ^ (k + 2))) = prunedLeaves k (2 * a) := by
      have : 2 * (a + (3 : ℤ) ^ (k + 2)) = 2 * a + (6 : ℕ) * (3 : ℤ) ^ (k + 1) := by
        rw [hpow]; ring
      rw [this]; exact hmul (2 * a) 6
    have h2 : prunedLeaves k ((2 * (a + (3 : ℤ) ^ (k + 2)) - 1) / 3) =
        prunedLeaves k ((2 * a - 1) / 3) := by
      have : (2 * (a + (3 : ℤ) ^ (k + 2)) - 1) / 3 =
          (2 * a - 1) / 3 + (2 : ℕ) * (3 : ℤ) ^ (k + 1) := by
        have hnum : 2 * (a + (3 : ℤ) ^ (k + 2)) - 1 =
            (2 * a - 1) + 3 * (2 * (3 : ℤ) ^ (k + 1)) := by
          rw [hpow]; ring
        rw [hnum, Int.add_mul_ediv_left _ _ (by norm_num : (3 : ℤ) ≠ 0)]
        push_cast; rfl
      rw [this]; exact hmul _ 2
    rw [h1, hmod]
    split_ifs
    · rw [h2]
    · rfl

theorem prunedLeaves_add_mul_period (k : ℕ) (a : ℤ) (m : ℤ) :
    prunedLeaves k (a + m * (3 : ℤ) ^ (k + 1)) = prunedLeaves k a := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_mul, one_mul, ← add_assoc, prunedLeaves_periodic, ih]
  | pred n ih =>
    have hstep : a + (-(n : ℤ) - 1) * (3 : ℤ) ^ (k + 1) + (3 : ℤ) ^ (k + 1) =
        a + -(n : ℤ) * (3 : ℤ) ^ (k + 1) := by ring
    rw [← prunedLeaves_periodic k (a + (-(n : ℤ) - 1) * (3 : ℤ) ^ (k + 1)), hstep, ih]

theorem prunedLeaves_emod_eq (k : ℕ) (a : ℤ) :
    prunedLeaves k (a % (3 : ℤ) ^ (k + 1)) = prunedLeaves k a := by
  have hdiv : a = a % (3 : ℤ) ^ (k + 1) + (a / (3 : ℤ) ^ (k + 1)) * (3 : ℤ) ^ (k + 1) := by
    have := Int.emod_add_mul_ediv a ((3 : ℤ) ^ (k + 1))
    linarith only [this]
  conv_rhs => rw [hdiv]
  exact (prunedLeaves_add_mul_period k _ _).symm

/-- Exact period total over all unit classes mod `3 ^ (k + 1)`: equals `2 * 4 ^ k`. -/
theorem prunedLeaves_unit_period_sum (k : ℕ) :
    (∑ a ∈ (Finset.range (3 ^ (k + 1))).filter (fun n => ¬ 3 ∣ n),
      prunedLeaves k (a : ℤ)) = 2 * 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    let P : ℕ := 3 ^ (k + 1)
    let U : Finset ℕ := (Finset.range P).filter (fun n => ¬ 3 ∣ n)
    let U' : Finset ℕ := (Finset.range (3 ^ (k + 2))).filter (fun n => ¬ 3 ∣ n)
    have hP_pos : 0 < P := by positivity
    have hP3 : 3 ^ (k + 2) = 3 * P := by change 3 ^ (k + 2) = 3 * 3 ^ (k + 1); ring
    have hstep : ∀ a ∈ U',
        prunedLeaves (k + 1) (a : ℤ) =
          prunedLeaves k (((2 * a) % P : ℕ) : ℤ) +
          if a % 9 = 2 ∨ a % 9 = 8
          then prunedLeaves k ((((2 * a - 1) / 3) % P : ℕ) : ℤ) else 0 := by
      intro a _
      rw [prunedLeaves]
      have h1 : prunedLeaves k (2 * (a : ℤ)) = prunedLeaves k (((2 * a) % P : ℕ) : ℤ) := by
        rw [← prunedLeaves_emod_eq k (2 * (a : ℤ))]
        congr 1
      have hmod9 : ((a : ℤ) % 9 = 2 ∨ (a : ℤ) % 9 = 8) ↔ (a % 9 = 2 ∨ a % 9 = 8) := by
        constructor <;> (intro h; omega)
      rw [h1]
      by_cases h9 : a % 9 = 2 ∨ a % 9 = 8
      · have h9z : (a : ℤ) % 9 = 2 ∨ (a : ℤ) % 9 = 8 := hmod9.mpr h9
        simp only [h9, h9z, ite_true]
        congr 1
        rw [← prunedLeaves_emod_eq k ((2 * (a : ℤ) - 1) / 3)]
        congr 1
        have hcast : ((2 * a - 1) / 3 : ℕ) = ((2 * (a : ℤ) - 1) / 3) := by omega
        push_cast [← hcast]
        simp [P]
      · have h9z : ¬ ((a : ℤ) % 9 = 2 ∨ (a : ℤ) % 9 = 8) := fun h => h9 (hmod9.mp h)
        simp only [h9, h9z, ite_false]
    have hsplit : ∑ a ∈ U', prunedLeaves (k + 1) (a : ℤ) =
        (∑ a ∈ U', prunedLeaves k (((2 * a) % P : ℕ) : ℤ)) +
        ∑ a ∈ U'.filter (fun n => n % 9 = 2 ∨ n % 9 = 8),
          prunedLeaves k ((((2 * a - 1) / 3) % P : ℕ) : ℤ) := by
      rw [sum_congr rfl hstep, sum_add_distrib, ← sum_filter]
    -- Part 1: the even-preimage map `a ↦ (2 * a) % P` is 3-to-1 from `U'` onto `U`.
    have hpart1 : ∑ a ∈ U', prunedLeaves k (((2 * a) % P : ℕ) : ℤ) =
        3 * ∑ b ∈ U, prunedLeaves k (b : ℤ) := by
      have hfib : ∀ b ∈ U,
          (U'.filter fun a => (2 * a) % P = b).card = 3 := by
        intro b hb
        obtain ⟨hblt, hb3⟩ := mem_filter.mp hb
        have hbP : b < P := mem_range.mp hblt
        let a0 : ℕ := if b % 2 = 0 then b / 2 else (b + P) / 2
        have ha0_lt : a0 < P := by
          unfold a0; split_ifs with he
          · omega
          · have hPodd : P % 2 = 1 :=
              Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow (n := k + 1))
            omega
        have ha0_eq : (2 * a0) % P = b := by
          unfold a0; split_ifs with he
          · have : 2 * (b / 2) = b := by omega
            rw [this, Nat.mod_eq_of_lt hbP]
          · have hPodd : P % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℕ)))
            have : 2 * ((b + P) / 2) = b + P := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hbP]
        have hset : U'.filter (fun a => (2 * a) % P = b) = {a0, a0 + P, a0 + 2 * P} := by
          ext a
          simp only [mem_filter, U', mem_range, mem_insert, mem_singleton]
          constructor
          · rintro ⟨⟨halt, _⟩, h2a⟩
            have hmodP : a % P = a0 := by
              have hcop : Nat.Coprime P 2 := Nat.Coprime.pow_left _ (by decide)
              have hme : 2 * a ≡ 2 * a0 [MOD P] := by
                change (2 * a) % P = (2 * a0) % P; rw [h2a, ha0_eq]
              have := Nat.ModEq.cancel_left_of_coprime hcop hme
              change a % P = a0 % P at this
              rwa [Nat.mod_eq_of_lt ha0_lt] at this
            have hq : a / P < 3 := by
              have : a < 3 * P := by linarith only [halt, hP3]
              exact Nat.div_lt_of_lt_mul (by linarith only [this])
            have ha_decomp : a = a0 + P * (a / P) := by
              have := Nat.mod_add_div a P; rw [hmodP] at this; exact this.symm
            match hqv : a / P with
            | 0 => left; rw [ha_decomp, hqv]; omega
            | 1 => right; left; rw [ha_decomp, hqv]; omega
            | 2 => right; right; rw [ha_decomp, hqv]; omega
            | n + 3 => omega
          · intro hmem
            have hd3 : 3 ∣ P := ⟨3 ^ k, by change 3 ^ (k + 1) = 3 * 3 ^ k; ring⟩
            have ha0_ndvd : ¬ 3 ∣ a0 := by
              intro h3a0
              have : 3 ∣ (2 * a0) % P := by
                exact Nat.dvd_mod_iff hd3 |>.mpr (dvd_mul_of_dvd_right h3a0 2)
              rw [ha0_eq] at this; exact hb3 this
            rcases hmem with rfl | rfl | rfl
            · exact ⟨⟨by omega, ha0_ndvd⟩, ha0_eq⟩
            · exact ⟨⟨by omega, fun h => ha0_ndvd ((Nat.dvd_add_left hd3).mp h)⟩,
                by rw [mul_add, Nat.add_mul_mod_self_right, ha0_eq]⟩
            · have h2d : 3 ∣ 2 * P := dvd_mul_of_dvd_right hd3 2
              exact ⟨⟨by omega, fun h => ha0_ndvd ((Nat.dvd_add_left h2d).mp h)⟩,
                by rw [mul_add, show 2 * (2 * P) = 4 * P by ring,
                  Nat.add_mul_mod_self_right, ha0_eq]⟩
        rw [hset]
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega)]
        rw [card_insert_of_notMem (by simp only [mem_singleton]; omega), card_singleton]
      have hmaps : ∀ a ∈ U', (2 * a) % P ∈ U := by
        intro a ha
        obtain ⟨_, ha3⟩ := mem_filter.mp ha
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP_pos), ?_⟩
        intro h3
        have hd3 : 3 ∣ P := ⟨3 ^ k, by change 3 ^ (k + 1) = 3 * 3 ^ k; ring⟩
        have h2a : 3 ∣ 2 * a := (Nat.dvd_mod_iff hd3).mp h3
        exact ha3 ((by decide : Nat.Prime 3).dvd_mul.mp h2a |>.resolve_left (by decide))
      rw [← sum_fiberwise_of_maps_to hmaps]
      calc ∑ b ∈ U, ∑ a ∈ U'.filter (fun a => (2 * a) % P = b),
            prunedLeaves k (((2 * a) % P : ℕ) : ℤ)
          = ∑ b ∈ U, ∑ _a ∈ U'.filter (fun a => (2 * a) % P = b),
            prunedLeaves k (b : ℤ) :=
            sum_congr rfl fun b _ => sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
        _ = ∑ b ∈ U, 3 * prunedLeaves k (b : ℤ) :=
            sum_congr rfl fun b hb => by rw [sum_const, hfib b hb, nsmul_eq_mul]; norm_cast
        _ = 3 * ∑ b ∈ U, prunedLeaves k (b : ℤ) := (mul_sum ..).symm
    -- Part 2: the odd-preimage map `a ↦ ((2 * a - 1) / 3) % P` is a bijection from
    -- `{a ∈ U' : a % 9 ∈ {2, 8}}` onto `U`.
    have hpart2 : ∑ a ∈ U'.filter (fun n => n % 9 = 2 ∨ n % 9 = 8),
        prunedLeaves k ((((2 * a - 1) / 3) % P : ℕ) : ℤ) =
        ∑ b ∈ U, prunedLeaves k (b : ℤ) := by
      let S := U'.filter (fun n => n % 9 = 2 ∨ n % 9 = 8)
      let f : ℕ → ℕ := fun a => ((2 * a - 1) / 3) % P
      refine sum_bij (fun a _ => f a) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        obtain ⟨haU, ha9⟩ := mem_filter.mp ha
        have h3a : ¬ 3 ∣ f a := by
          intro hd
          have hd3 : 3 ∣ P := ⟨3 ^ k, by change 3 ^ (k + 1) = 3 * 3 ^ k; ring⟩
          have hdq : 3 ∣ (2 * a - 1) / 3 := (Nat.dvd_mod_iff hd3).mp hd
          omega
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP_pos), h3a⟩
      · intro a1 ha1 a2 ha2 hfeq
        obtain ⟨ha1U, ha19⟩ := mem_filter.mp ha1
        obtain ⟨ha2U, ha29⟩ := mem_filter.mp ha2
        have h1lt : a1 < 3 * P := by
          have := mem_range.mp (mem_filter.mp ha1U).1; linarith only [this, hP3]
        have h2lt : a2 < 3 * P := by
          have := mem_range.mp (mem_filter.mp ha2U).1; linarith only [this, hP3]
        have hdiv_eq : (2 * a1 - 1) / 3 ≡ (2 * a2 - 1) / 3 [MOD P] := hfeq
        have hmul_eq : 3 * ((2 * a1 - 1) / 3) ≡ 3 * ((2 * a2 - 1) / 3) [MOD 3 * P] :=
          Nat.ModEq.mul_left' 3 hdiv_eq
        have he1 : 3 * ((2 * a1 - 1) / 3) = 2 * a1 - 1 := by omega
        have he2 : 3 * ((2 * a2 - 1) / 3) = 2 * a2 - 1 := by omega
        rw [he1, he2] at hmul_eq
        have h2eq : 2 * a1 ≡ 2 * a2 [MOD 3 * P] := by
          have := hmul_eq.add_right 1
          have h1p : 2 * a1 - 1 + 1 = 2 * a1 := by omega
          have h2p : 2 * a2 - 1 + 1 = 2 * a2 := by omega
          rwa [h1p, h2p] at this
        have hcop : Nat.Coprime (3 * P) 2 := by
          change Nat.Coprime (3 * 3 ^ (k + 1)) 2
          rw [show 3 * 3 ^ (k + 1) = 3 ^ (k + 2) by ring]
          exact Nat.Coprime.pow_left _ (by decide)
        have haeq := Nat.ModEq.cancel_left_of_coprime hcop h2eq
        change a1 % (3 * P) = a2 % (3 * P) at haeq
        rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at haeq
      · intro b hb
        obtain ⟨hblt, hb3⟩ := mem_filter.mp hb
        have hbP : b < P := mem_range.mp hblt
        have hPodd : P % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℕ)))
        let a : ℕ := if b % 2 = 1 then (3 * b + 1) / 2 else (3 * (b + P) + 1) / 2
        have ha_lt : a < 3 * P := by unfold a; split_ifs <;> omega
        have ha_div : (2 * a - 1) / 3 = if b % 2 = 1 then b else b + P := by
          unfold a; split_ifs <;> omega
        have ha_f : f a = b := by
          unfold f; rw [ha_div]; split_ifs
          · exact Nat.mod_eq_of_lt hbP
          · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hbP]
        have hd3P : 3 ∣ P := ⟨3 ^ k, by change 3 ^ (k + 1) = 3 * 3 ^ k; ring⟩
        have h2a_eq : 2 * a = if b % 2 = 1 then 3 * b + 1 else 3 * (b + P) + 1 := by
          unfold a; split_ifs <;> omega
        have hb3m : b % 3 = 1 ∨ b % 3 = 2 := by omega
        have ha9 : a % 9 = 2 ∨ a % 9 = 8 := by
          have h2a9 : (2 * a) % 9 = 4 ∨ (2 * a) % 9 = 7 := by
            rw [h2a_eq]
            split_ifs
            · rcases hb3m with h | h <;> omega
            · obtain ⟨q, hq⟩ := hd3P
              rw [hq]; rcases hb3m with h | h <;> omega
          omega
        have ha_ndvd : ¬ 3 ∣ a := by omega
        exact ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ha_ndvd⟩, ha9⟩, ha_f⟩
    rw [hsplit, hpart1, hpart2]
    change 3 * ∑ b ∈ U, prunedLeaves k (b : ℤ) + ∑ b ∈ U, prunedLeaves k (b : ℤ) = 2 * 4 ^ (k + 1)
    rw [show 3 * ∑ b ∈ U, prunedLeaves k (b : ℤ) + ∑ b ∈ U, prunedLeaves k (b : ℤ) =
        4 * ∑ b ∈ U, prunedLeaves k (b : ℤ) by ring, ih]
    ring

end CollatzLab.InverseTreeCollision
