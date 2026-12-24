/-
Copyright (c) 2026 CollatzLab. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzLab
-/
module

public import CollatzLab.InverseTreeCollision
public import CollatzLab.ExplicitUniform
import Mathlib.Tactic

/-!
# Quantitative `no_rate` & Proof-Mining Barrier (Route B Stage 3 + Round B4 Wiring)

Quantitatively constructivizes the entire `CollisionPackets → CollisionChain → CollisionTruncated →
CollisionChoice → CollisionClean → CollisionExpense → CollisionIncrement → CollisionNoRate →
CollisionTheorem` chain from `singletaps/collatz-inverse-tree-growth` (commit `abebb367`),
now **directly wired** to `CollatzLab.ExplicitUniform` (and hence `ExplicitRigid`).

1. **Zero `Filter.atTop` / `Eventually` / non-explicit `exists_nat_gt`**: every threshold
   (`truncR`, `truncThreshold`, `bigJNat`, `stepL`, `nextTruncM`, `stepThreshold`, `jIters`,
   `noRateThreshold`) is given by an explicit formula via `ceilPos`.
2. **Explicit rate-drop theorem (`explicit_rate_drop_from_pace`)**: given ONLY an explicit
   `Pace` modulus `K_mod`, internally constructs `D_fn := uniformNoiseConst B δ K_mod` via
   `ExplicitUniform.explicit_uniform_noise` (which invokes `ExplicitRigid.explicit_uniform_rigid`)
   and derives `ExplicitCollisionBound (AdmissibleRow B) τ (δ - 1 / N) (blockCeiling B * N + 1)`.
3. **Unconditional single-`sInf` isolation (`collision_bound_via_single_sInf`)**: recovers
   `∀ ε > 0, ∃ C ≥ 0, ExplicitCollisionBound (AdmissibleRow B) (ε/2) (ε/2) C` with NO external
   `hnoise` assumption — the entire `CollisionTheorem` pipeline now has exactly ONE `sInf Rates`.
4. **Proof-mining negative control (`open_induction_rate_barrier`)**: formally exhibits an
   antitone model `barrierF : ℝ → WithTop ℝ` with `barrierF 1 = 4`, `barrierF 0 = ⊤`, satisfying
   every single-point step rule `barrierF (δ + Φ C) ≤ C → barrierF δ ≤ 2 * C + 1` for
   `Φ C ≤ 1 / (C + 2)`. Note carefully: `barrierF` refutes **naive single-point one-step
   iteration**, NOT the full-modulus rule `∀ η > 0, f (δ + η) ≤ K_mod η → f (δ - 1/N(K_mod)) ≤ M`
   used in `collision_bound_via_single_sInf`; extracting an explicit bound from the full-modulus
   `sInf` open induction requires higher-order bar recursion / Tao-style finitary metastability
   (or a `K_mod`-independent rate drop).
5. **Constructive Tao-style finitary metastability (Section 7, ZERO `sInf`)**: proves
   `explicit_finitary_metastability_of_antitone`, `explicit_metastable_collision_dichotomy`,
   and `explicit_metastable_rateStep_stabilization`, extracting an explicit finite stability
   interval `[n_k, F n_k]` for ANY growth function `F : ℕ → ℕ` within `k < ceilPos (M0 / ε)`.

Boundary note: Unconditional forward Collatz odd and full-`ℕ` density increments are `0`.
-/

set_option autoImplicit false

@[expose] public section

namespace CollatzLab.ExplicitNoRate

open Finset Real CollatzLab.InverseTreeCollision CollatzLab.ExplicitUniform

/-! ## Section 1: Truncation Increments & Tails -/

/-- Increment between truncations `m` and `M`. -/
noncomputable def deltaCut (m M : ℕ) (s : Rows) : ℝ :=
  sumBlocks (cutBlock M) s - sumBlocks (cutBlock m) s

/-- Omitted ternary tail `fullR (rowsR s) - sumBlocks (cutBlock m) s`. -/
noncomputable def tailCut (m : ℕ) (s : Rows) : ℝ :=
  fullR (rowsR s) - sumBlocks (cutBlock m) s

@[simp] theorem deltaCut_append (m M : ℕ) (s t : Rows) :
    deltaCut m M (s ++ t) = deltaCut m M s + deltaCut m M t := by
  simp only [deltaCut, sumBlocks_append]; ring

@[simp] theorem tailCut_append (m : ℕ) (s t : Rows) :
    tailCut m (s ++ t) = tailCut m s + tailCut m t := by
  simp only [tailCut, rowsR_append, fullR_add, sumBlocks_append]; ring

theorem cut_le_fullR (m : ℕ) (s : Rows) : sumBlocks (cutBlock m) s ≤ fullR (rowsR s) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [sumBlocks_cons, rowsR_cons, fullR_add]
    exact add_le_add (fullR_mono (min_le_right m p.r)) ih

theorem tailCut_nonneg (m : ℕ) (s : Rows) : 0 ≤ tailCut m s := sub_nonneg.mpr (cut_le_fullR m s)

theorem cut_mono {m M : ℕ} (hm : m ≤ M) (s : Rows) :
    sumBlocks (cutBlock m) s ≤ sumBlocks (cutBlock M) s :=
  sumBlocks_le_of_le s fun _ => fullR_mono (min_le_min hm le_rfl)

theorem cut_complete {M : ℕ} {s : Rows} (h : sumBlocks (cutBlock M) s < fullR M) :
    sumBlocks (cutBlock M) s = fullR (rowsR s) := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [sumBlocks_cons, cutBlock] at h
    have hu : 0 ≤ sumBlocks (cutBlock M) s := sumBlocks_nonneg (cutBlock_nonneg M) s
    have hk : p.r < M := by
      by_contra! hge
      rw [min_eq_left hge] at h
      linarith only [h, hu]
    rw [sumBlocks_cons, rowsR_cons, fullR_add, cutBlock, min_eq_right hk.le,
      ih (by linarith only [h, fullR_nonneg (min M p.r)])]

/-! ## Section 2: Thin/Strong Bounds & Slack Calculus -/

private theorem three_four_ineq {r k : ℕ} (h : 4 * k ≤ r) : (3 : ℝ) ^ (r + k) ≤ (2 : ℝ) ^ (2 * r) :=
  by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 4 * k + j + k = 5 * k + j by omega, show 2 * (4 * k + j) = 8 * k + 2 * j by omega,
    pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

theorem GoodRows.thin {B : ℕ} {s : Rows} (hs : GoodRows B s) (q : CollisionBlock)
    (hr : 4 * q.r ≤ rowsR s) :
    fullR q.r - strength B s q ≤ netRate B * (s.length : ℝ) + Real.log 2 := by
  set r := rowsR s
  set L : ℝ := (3 : ℝ) ^ (r + q.r)
  set M : ℝ := (2 : ℝ) ^ towerHeight B s
  have hlog_sz : (rowsT s : ℝ) * Real.log 2 ≤
      (B : ℝ) * (s.length : ℝ) * Real.log 2 + Real.log ((packBlocks s).alphabet.card : ℝ) := by
    have hg : (2 : ℝ) ^ rowsT s ≤ (2 : ℝ) ^ (B * s.length) * ((packBlocks s).alphabet.card : ℝ) :=
      by exact_mod_cast hs.scale.2.2
    have hlog := Real.log_le_log (by positivity) hg
    rw [Real.log_pow, Real.log_mul (by positivity) (blockCard_pos _).ne',
      Real.log_pow, Nat.cast_mul] at hlog
    exact hlog
  have h2r : 2 * r ≤ towerHeight B s := by
    unfold towerHeight
    exact hs.scale.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have he : L ≤ M := (three_four_ineq hr).trans (pow_le_pow_right₀ (by norm_num) h2r)
  have hL_pos : 0 < L := by positivity
  have hM_pos : 0 < M := by positivity
  have hx : Real.log (1 + M / L) ≤
      Real.log 2 + (towerHeight B s : ℝ) * Real.log 2 - fullR r - fullR q.r := by
    have h1 : 1 ≤ M / L := (one_le_div hL_pos).mpr he
    have h2 := Real.log_le_log (by positivity : 0 < 1 + M / L)
      (show 1 + M / L ≤ 2 * (M / L) by linarith only [h1])
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div hM_pos.ne' hL_pos.ne'] at h2
    dsimp only [M, L] at h2 ⊢
    rw [Real.log_pow, Real.log_pow, Nat.cast_add] at h2
    unfold fullR
    linarith only [h2]
  have ht_cast : (towerHeight B s : ℝ) = (rowsT s : ℝ) + (2 * (B : ℝ) + 1) * (s.length : ℝ) := by
    unfold towerHeight; push_cast; ring
  have he_nn := collisionEnergy_nonneg (packBlocks s)
  unfold strength netRate
  unfold fullR at hx ⊢
  rw [ht_cast] at hx
  linarith only [hx, hlog_sz, he_nn]

theorem strong_bound (B : ℕ) (s : Rows) (q : CollisionBlock)
    (hr : (towerHeight B s : ℝ) * Real.log 2 ≤ fullR q.r) :
    collisionEnergy (packBlocks s) - sumBlocks blockShortfall s - Real.log 2 ≤
      strength B s q := by
  have h1 : (2 : ℝ) ^ towerHeight B s ≤ (3 : ℝ) ^ q.r := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hr
  have h2 : (2 : ℝ) ^ towerHeight B s / (3 : ℝ) ^ (rowsR s + q.r) ≤ 1 :=
    (div_le_one (by positivity)).mpr
      (h1.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..)))
  have h3 := Real.log_le_log
    (by positivity : 0 < 1 + (2 : ℝ) ^ towerHeight B s / (3 : ℝ) ^ (rowsR s + q.r))
    (show 1 + (2 : ℝ) ^ towerHeight B s / (3 : ℝ) ^ (rowsR s + q.r) ≤ 2 by linarith only [h2])
  unfold strength
  linarith only [h3, blockShortfall_pack_bound s]

theorem slack_add (a : CollisionBlock → ℝ) (η K : ℝ) (s t : Rows) :
    slack a η K s + slack a η K t +
      (collisionEnergy (packBlocks s) + collisionEnergy (packBlocks t) -
        collisionEnergy (packBlocks (s ++ t))) = slack a η K (s ++ t) + K := by
  simp only [slack, sumBlocks_append, List.length_append, Nat.cast_add]; ring

theorem slack_le (a : CollisionBlock → ℝ) (η K : ℝ) (s t : Rows) :
    slack a η K s + slack a η K t ≤ slack a η K (s ++ t) + K := by
  linarith only [slack_add a η K s t, collisionEnergy_pack_append s t]

theorem Covers.front {B : ℕ} {a : CollisionBlock → ℝ} {η K : ℝ}
    (h : Covers B a η K) {t : Rows} (ht : GoodRows B t) (s : Rows) :
    slack a η K s ≤ slack a η K (s ++ t) + K := by
  linarith only [h t ht, slack_le a η K s t]

theorem Covers.back {B : ℕ} {a : CollisionBlock → ℝ} {η K : ℝ}
    (h : Covers B a η K) {s : Rows} (hs : GoodRows B s) (t : Rows) :
    slack a η K t ≤ slack a η K (s ++ t) + K := by
  linarith only [h s hs, slack_le a η K s t]

theorem Covers.join_loss {B : ℕ} {a : CollisionBlock → ℝ} {η K : ℝ}
    (h : Covers B a η K) {s t : Rows} (hs : GoodRows B s) (ht : GoodRows B t) :
    collisionEnergy (packBlocks s) + collisionEnergy (packBlocks t) -
      collisionEnergy (packBlocks (s ++ t)) ≤ slack a η K (s ++ t) + K := by
  linarith only [h s hs, h t ht, slack_add a η K s t]

theorem departure {a : CollisionBlock → ℝ} {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K) (s : Rows) :
    sumBlocks a s - collisionEnergy (packBlocks s) ≤ slack a η K s := by
  unfold slack
  linarith only [hK, mul_nonneg hη (Nat.cast_nonneg s.length)]

theorem Covers.estimate {B m : ℕ} {a : CollisionBlock → ℝ} {η K α D : ℝ}
    (h : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : NoiseRegime B m a α D) (hD : 0 ≤ D) {s t : Rows}
    (hs : GoodRows B s) (ht : GoodRows B t) :
    sumBlocks (cutBlock m) t ≤ fullR (rowsR t) - strength B s (packBlocks t) +
      α * ((t.length : ℝ) + sumBlocks blockWeight t) +
      D * (1 + 3 * (slack a η K (s ++ t) + K)) := by
  refine (hr s t hs ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hD))
  have hx := (max_le (departure hη hK t) (h t ht)).trans (Covers.back h hs t)
  linarith only [Covers.join_loss h hs ht, hx]

/-! ## Section 3: Constructive Packets, Chains & Explicit Truncated Bound -/

/-- A single chunk with accumulated ternary length `< R` before its final row. -/
inductive Chunk (R : ℕ) : Rows → Prop where
  | short {s : Rows} : rowsR s < R → Chunk R s
  | last {s : Rows} (b : CollisionBlock) : rowsR s < R → Chunk R (s ++ [b])

/-- Exact sequence of `k` consecutive `Chunk R` segments. -/
inductive Packet (R : ℕ) : ℕ → Rows → Prop where
  | nil : Packet R 0 []
  | cons {k : ℕ} {s t : Rows} : Chunk R s → Packet R k t → Packet R (k + 1) (s ++ t)

theorem first_crossing (s : Rows) {R : ℕ} (hR : 0 < R) (h : R ≤ rowsR s) :
    ∃ t b u, s = t ++ [b] ++ u ∧ rowsR t < R ∧ R ≤ rowsR (t ++ [b]) := by
  induction s generalizing R with
  | nil => simp at h; omega
  | cons a s ih =>
    by_cases ha : R ≤ a.r
    · exact ⟨[], a, s, rfl, hR, by simpa using ha⟩
    rw [rowsR_cons] at h
    obtain ⟨t, b, u, rfl, ht, hb⟩ := ih (R := R - a.r) (by omega) (by omega)
    exact ⟨a :: t, b, u, rfl, by rw [rowsR_cons]; omega,
      by rw [List.cons_append, rowsR_cons]; omega⟩

theorem packet_take {R : ℕ} (hR : 0 < R) (k : ℕ) (s : Rows) :
    ∃ t u, s = t ++ u ∧ Packet R k t ∧ (u = [] ∨ k * R ≤ rowsR t) := by
  induction k generalizing s with
  | zero => exact ⟨[], s, rfl, .nil, Or.inr (by simp)⟩
  | succ k ih =>
    by_cases h : R ≤ rowsR s
    · obtain ⟨t, b, u, rfl, ht, hb⟩ := first_crossing s hR h
      obtain ⟨v, z, rfl, hv, hz⟩ := ih u
      refine ⟨t ++ [b] ++ v, z, (List.append_assoc ..).symm,
        .cons (.last b ht) hv, hz.imp_right ?_⟩
      intro hz; rw [rowsR_append, Nat.succ_mul]; omega
    · obtain ⟨t, u, he, ht, _⟩ := ih []
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
      exact ⟨s ++ [], [], by simp, .cons (.short (lt_of_not_ge h)) ht, Or.inl rfl⟩

theorem Chunk.bound {R : ℕ} {s : Rows} (h : Chunk R s) (m : ℕ) :
    sumBlocks (cutBlock m) s ≤ fullR R + fullR m := by
  cases h with
  | short hs =>
    exact (cut_le_fullR m _).trans
      ((fullR_mono hs.le).trans (le_add_of_nonneg_right (fullR_nonneg m)))
  | @last t b hs =>
    rw [sumBlocks_append, sumBlocks_cons, sumBlocks_nil, add_zero]
    exact add_le_add ((cut_le_fullR m t).trans (fullR_mono hs.le)) (fullR_mono (min_le_left m b.r))

theorem Packet.bound {R k : ℕ} {s : Rows} (h : Packet R k s) (m : ℕ) :
    sumBlocks (cutBlock m) s ≤ (k : ℝ) * (fullR R + fullR m) := by
  induction h with
  | nil => simp
  | cons hc _ ih =>
    rw [sumBlocks_append, Nat.cast_succ, add_mul, one_mul, add_comm ((_ : ℝ) * _)]
    exact add_le_add (hc.bound m) ih

noncomputable def rowRate (B : ℕ) : ℝ := netRate B + 2
noncomputable def singleRate (B : ℕ) : ℝ := 4 * rowRate B + 1
noncomputable def fixedConst (m : ℕ) (D K : ℝ) : ℝ :=
  Real.log 2 + fullR m + D * (1 + 6 * K)
noncomputable def perPacketConst (m : ℕ) (D K : ℝ) : ℝ :=
  4 * fixedConst m D K + 24 * D * K

theorem rowRate_pos (B : ℕ) : 0 < rowRate B := by
  unfold rowRate; linarith only [netRate_nonneg B]

theorem singleRate_pos (B : ℕ) : 0 < singleRate B := by
  unfold singleRate; linarith only [rowRate_pos B]

theorem fixedConst_nonneg (m : ℕ) {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) :
    0 ≤ fixedConst m D K :=
  add_nonneg (add_nonneg logTwo_pos.le (fullR_nonneg m)) (mul_nonneg hD (by positivity))

theorem perPacketConst_nonneg (m : ℕ) {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) :
    0 ≤ perPacketConst m D K := by
  have := fixedConst_nonneg m hD hK; unfold perPacketConst; positivity

theorem Covers.chunk {B m R : ℕ} {a : CollisionBlock → ℝ} {η K D : ℝ}
    (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : NoiseRegime B m a 1 D) (hD : 0 ≤ D) {s t : Rows}
    (hs : GoodRows B s) (ht : GoodRows B t) (hR : 4 * R ≤ rowsR s) (h : Chunk R t) :
    sumBlocks (cutBlock m) t ≤ rowRate B * sumBlocks blockWeight (s ++ t) +
      3 * D * slack a η K (s ++ t) + fixedConst m D K := by
  have H : ∀ u v : Rows, rowsR u < R → GoodRows B (u ++ v) →
      sumBlocks (cutBlock m) v ≤ fullR m →
      sumBlocks (cutBlock m) (u ++ v) ≤ rowRate B * sumBlocks blockWeight (s ++ (u ++ v)) +
        3 * D * slack a η K (s ++ (u ++ v)) + fixedConst m D K := by
    intro u v hu hg hv
    obtain ⟨hu', hv'⟩ := GoodRows.append_iff.mp hg
    have he := Covers.estimate hc hη hK hr hD hs hu'
    have hh := GoodRows.thin hs (packBlocks u) (show 4 * rowsR u ≤ rowsR s by omega)
    have h1 := mul_le_mul_of_nonneg_left (weight_ge_len s) (netRate_nonneg B)
    have h2 := mul_le_mul_of_nonneg_left (Covers.front hc hv' (s ++ u)) hD
    rw [List.append_assoc] at h2
    rw [sumBlocks_append, sumBlocks_append, sumBlocks_append]
    unfold rowRate fixedConst
    have hnv := sumBlocks_nonneg blockWeight_nonneg v
    have hnu := sumBlocks_nonneg blockWeight_nonneg u
    have hns := sumBlocks_nonneg blockWeight_nonneg s
    have hnr_u : fullR (rowsR u) = fullR (packBlocks u).r := rfl
    linarith only [he, hh, h1, h2, hv, hnr_u, weight_ge_len u, hnv, hnu, hns,
      mul_nonneg (netRate_nonneg B) hnv, mul_nonneg (netRate_nonneg B) hnu]
  cases h with
  | short hu => simpa using H _ [] hu (by simpa using ht) (by simpa using fullR_nonneg m)
  | last b hu =>
    exact H _ [b] hu ht
      (by rw [sumBlocks_cons, sumBlocks_nil, add_zero]; exact fullR_mono (min_le_left m b.r))

theorem Covers.packet {B m R k : ℕ} {a : CollisionBlock → ℝ} {η K D : ℝ}
    (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : NoiseRegime B m a 1 D) (hD : 0 ≤ D) {s t : Rows}
    (hs : GoodRows B s) (ht : GoodRows B t) (hR : 4 * R ≤ rowsR s) (h : Packet R k t) :
    sumBlocks (cutBlock m) t ≤ (k : ℝ) * (rowRate B * sumBlocks blockWeight (s ++ t) +
      3 * D * slack a η K (s ++ t) + fixedConst m D K + 3 * D * K) := by
  induction h generalizing s with
  | nil => simp
  | @cons k t u h _ ih =>
    obtain ⟨ht', hu'⟩ := GoodRows.append_iff.mp ht
    have he := ih (s := s ++ t) (GoodRows.append_iff.mpr ⟨hs, ht'⟩) hu'
      (by rw [rowsR_append]; omega)
    have hh := Covers.chunk hc hη hK hr hD hs ht' hR h
    rw [List.append_assoc] at he
    rw [sumBlocks_append, Nat.cast_succ, add_mul, one_mul, add_comm ((_ : ℝ) * _)]
    refine add_le_add (hh.trans ?_) he
    rw [← List.append_assoc, sumBlocks_append blockWeight (s ++ t)]
    linarith only [mul_nonneg (rowRate_pos B).le (sumBlocks_nonneg blockWeight_nonneg u),
      mul_le_mul_of_nonneg_left (Covers.front hc hu' (s ++ t)) hD]

theorem Covers.chain {B m R : ℕ} {a : CollisionBlock → ℝ} {η K D : ℝ}
    (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : NoiseRegime B m a 1 D) (hD : 0 ≤ D)
    (hR : 0 < R) (hpay : perPacketConst m D K ≤ Real.log (1 + (R : ℝ)))
    {s t : Rows} (hs : GoodRows B s) (ht : GoodRows B t) (hx : 4 * R ≤ rowsR s) :
    sumBlocks (cutBlock m) t ≤ singleRate B * (sumBlocks blockWeight s +
      2 * sumBlocks blockWeight t) +
      12 * D * (slack a η K (s ++ t) + slack a η K t) + perPacketConst m D K := by
  obtain ⟨u, v, rfl, hp, hv⟩ := packet_take hR 4 t
  obtain ⟨hu', hv'⟩ := GoodRows.append_iff.mp ht
  have hh := Covers.packet hc hη hK hr hD hs hu' hx hp
  rw [sumBlocks_append] at hh
  push_cast at hh
  have hsw := sumBlocks_nonneg blockWeight_nonneg s
  have huw := sumBlocks_nonneg blockWeight_nonneg u
  rcases hv with rfl | hv
  · rw [List.append_nil]
    unfold singleRate perPacketConst
    linarith only [hh, hsw, huw, mul_nonneg hD (hc u hu'), mul_nonneg hD hK,
      mul_nonneg (rowRate_pos B).le huw]
  have hu0 : 0 < u.length := by
    by_contra! he
    have he' : u = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he', rowsR_nil] at hv; omega
  have hi := Covers.chain hc hη hK hr hD hR hpay hu' hv' hv
  have hw : perPacketConst m D K ≤ sumBlocks blockWeight u := by
    refine hpay.trans (le_trans (Real.log_le_log (by positivity) ?_) (log_time_le_weight u))
    exact add_le_add le_rfl (Nat.cast_le.mpr ((show R ≤ rowsR u by omega).trans hu'.r_le))
  have hl := mul_le_mul_of_nonneg_left (slack_le a η K (s ++ u) v) hD
  rw [List.append_assoc] at hl
  rw [sumBlocks_append, sumBlocks_append]
  unfold singleRate perPacketConst at hi hw ⊢
  linarith only [hi, hw, hl, hh, hsw, huw]
termination_by t.length
decreasing_by
  subst_vars
  rw [List.length_append]
  omega

theorem Covers.total_cut {B m R : ℕ} {a : CollisionBlock → ℝ} {η K D : ℝ}
    (hc : Covers B a η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : NoiseRegime B m a 1 D) (hD : 0 ≤ D)
    (hR : 0 < R) (hpay : perPacketConst m D K ≤ Real.log (1 + (R : ℝ)))
    {s : Rows} (hs : GoodRows B s) :
    sumBlocks (cutBlock m) s ≤ 2 * singleRate B * sumBlocks blockWeight s +
      24 * D * slack a η K s +
      (perPacketConst m D K + 12 * D * K + 4 * (fullR R + fullR m)) := by
  obtain ⟨u, v, rfl, hp, hv⟩ := packet_take hR 4 s
  obtain ⟨hu', hv'⟩ := GoodRows.append_iff.mp hs
  have hh := hp.bound m
  push_cast at hh
  have hw := mul_nonneg (singleRate_pos B).le (sumBlocks_nonneg blockWeight_nonneg u)
  rcases hv with rfl | hv
  · rw [List.append_nil]
    linarith only [hh, hw, mul_nonneg hD (hc u hu'), mul_nonneg hD hK,
      perPacketConst_nonneg m hD hK]
  have hi := Covers.chain hc hη hK hr hD hR hpay hu' hv' hv
  rw [sumBlocks_append, sumBlocks_append]
  linarith only [hh, hw, hi, mul_le_mul_of_nonneg_left (Covers.back hc hu' v) hD]

/-- Explicit weight rate `(blockCeiling B + 1) / τ`. -/
noncomputable def wRate (B : ℕ) (τ : ℝ) : ℝ := (blockCeiling B + 1) / τ

/-- Explicit truncated ternary length rate `2 * singleRate B * wRate B τ + 2`. -/
noncomputable def cRate (B : ℕ) (τ : ℝ) : ℝ := 2 * singleRate B * wRate B τ + 2

theorem wRate_pos (B : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < wRate B τ :=
  div_pos (add_pos_of_nonneg_of_pos (blockCeiling_nonneg B) one_pos) hτ

theorem cRate_pos (B : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < cRate B τ := by
  have := singleRate_pos B; have := wRate_pos B hτ; unfold cRate; positivity

/-- Explicit packet cutoff `R(m, D, K)`. -/
noncomputable def truncR (m : ℕ) (D K : ℝ) : ℕ :=
  ceilPos (Real.exp (perPacketConst m D K))

/-- Explicit finite length threshold replacing `Filter.atTop` in `LimitCase.truncated`. -/
noncomputable def truncThreshold (m : ℕ) (D K : ℝ) : ℕ :=
  ceilPos (24 * D * (1 + K) +
    (perPacketConst m D K + 12 * D * K + 4 * (fullR (truncR m D K) + fullR m)))

/-- **Explicit Weight Bound** (zero `Filter.atTop`). -/
theorem explicit_weight_bound {B : ℕ} {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) {s : Rows}
    (hs : GoodRows B s) (hn : 1 ≤ s.length)
    (hl : sumBlocks (blockTarget τ δ) s ≤ collisionEnergy (packBlocks s) + 1) :
    sumBlocks blockWeight s ≤ wRate B τ * (s.length : ℝ) := by
  have hu := hs.energy_le
  rw [sumBlocks_target_eq] at hl
  rw [wRate, div_mul_eq_mul_div, le_div_iff₀ hτ]
  have hn' : (1 : ℝ) ≤ (s.length : ℝ) := by exact_mod_cast hn
  linarith only [hn', hu, hl, sumBlocks_nonneg blockShortfall_nonneg s,
    mul_nonneg hδ (Nat.cast_nonneg s.length)]

/-- **Explicit Truncated Bound** (zero `Filter.atTop`, replaces `LimitCase.truncated`). -/
theorem explicit_truncated_bound {B m : ℕ} {τ δ D K : ℝ}
    (hτ : 0 < τ) (hδ : 0 ≤ δ) (hD : 0 < D) (hK : 0 ≤ K)
    (hc : Covers B (blockTarget τ δ) (1 / (24 * D)) K)
    (hr : NoiseRegime B m (blockTarget τ δ) 1 D)
    {s : Rows} (hs : GoodRows B s) (hn : truncThreshold m D K ≤ s.length)
    (hl : sumBlocks (blockTarget τ δ) s ≤ collisionEnergy (packBlocks s) + 1) :
    sumBlocks (cutBlock m) s ≤ cRate B τ * (s.length : ℝ) := by
  set η : ℝ := 1 / (24 * D)
  have hη : 0 < η := by positivity
  have hR_pos : 0 < truncR m D K := ceilPos_pos _
  have hpay : perPacketConst m D K ≤ Real.log (1 + (truncR m D K : ℝ)) := by
    have hlt := lt_ceilPos (Real.exp (perPacketConst m D K))
    change Real.exp (perPacketConst m D K) < (truncR m D K : ℝ) at hlt
    have he : Real.exp (perPacketConst m D K) ≤ 1 + (truncR m D K : ℝ) := by linarith only [hlt]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hpos_th : 1 ≤ s.length := by
    have hlt := lt_ceilPos (24 * D * (1 + K) +
      (perPacketConst m D K + 12 * D * K + 4 * (fullR (truncR m D K) + fullR m)))
    have hnn : 0 ≤ 24 * D * (1 + K) +
        (perPacketConst m D K + 12 * D * K + 4 * (fullR (truncR m D K) + fullR m)) := by
      have := perPacketConst_nonneg m hD.le hK
      have := fullR_nonneg (truncR m D K)
      have := fullR_nonneg m
      positivity
    have h1 : 1 ≤ truncThreshold m D K := ceilPos_pos _
    omega
  have hw := explicit_weight_bound hτ hδ hs hpos_th hl
  have htc := Covers.total_cut hc hη.le hK hr hD.le hR_pos hpay hs
  have hsl : slack (blockTarget τ δ) η K s ≤ 1 + η * (s.length : ℝ) + K := by
    unfold slack; linarith only [hl]
  have hg := mul_le_mul_of_nonneg_left hsl (by positivity : 0 ≤ 24 * D)
  have hsw := mul_le_mul_of_nonneg_left hw
    (by have := singleRate_pos B; positivity : 0 ≤ 2 * singleRate B)
  have he : 24 * D * η * (s.length : ℝ) = (s.length : ℝ) := by
    dsimp only [η]; field_simp
  have hth_le : 24 * D * (1 + K) +
      (perPacketConst m D K + 12 * D * K + 4 * (fullR (truncR m D K) + fullR m)) ≤
      (s.length : ℝ) :=
    (lt_ceilPos _).le.trans (by exact_mod_cast hn)
  unfold cRate
  linarith only [htc, hg, hsw, he, hth_le]

/-! ## Section 4: Prefix Selection, Expense & Explicit Truncated Gain -/

theorem find_time {J L : ℕ} (hj : 0 < J) (s : Rows) (hl : J * L ≤ s.length)
    (U : ℝ) (hu : (rowsT s : ℝ) ≤ (J : ℝ) * U) :
    ∃ a p t : Rows, s = a ++ p ++ t ∧ p.length = L ∧ (rowsT p : ℝ) ≤ U ∧
      s.length ≤ J * L + t.length := by
  induction J generalizing s with
  | zero => omega
  | succ J ih =>
    rw [Nat.succ_mul] at hl
    let p := s.take L
    let u := s.drop L
    have he : s = p ++ u := (List.take_append_drop L s).symm
    have hp : p.length = L := by dsimp only [p]; rw [List.length_take, min_eq_left (by omega)]
    have hs : s.length = L + u.length := by rw [he, List.length_append, hp]
    rw [he, rowsT_append, Nat.cast_add, Nat.cast_succ] at hu
    by_cases h : (rowsT p : ℝ) ≤ U
    · exact ⟨[], p, u, he, hp, h, by rw [Nat.succ_mul]; omega⟩
    have hv : 0 < J := by
      by_contra! hz
      have he' : J = 0 := Nat.eq_zero_of_le_zero hz
      rw [he', Nat.cast_zero] at hu
      linarith only [h, hu, Nat.cast_nonneg (α := ℝ) (rowsT u)]
    obtain ⟨a, q, t, hu', hq, ht, hr⟩ := ih hv u (by omega) (by linarith only [hu, h])
    exact ⟨p ++ a, q, t, by rw [he, hu']; simp, hq, ht, by rw [Nat.succ_mul]; omega⟩

noncomputable def timeRate (B : ℕ) (A : ℝ) : ℝ := 8 * (A / Real.log 3) + (B : ℝ)

noncomputable def bigJNat (B : ℕ) (A δ : ℝ) : ℕ :=
  ceilPos (((2 * timeRate B A + (2 * (B : ℝ) + 1)) * Real.log 2 + δ) / δ)

theorem bigJNat_pos (B : ℕ) (A δ : ℝ) : 0 < bigJNat B A δ := ceilPos_pos _

theorem bigJNat_spec (B : ℕ) (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (2 * timeRate B A + (2 * (B : ℝ) + 1)) * Real.log 2 ≤ δ * (bigJNat B A δ : ℝ) - δ := by
  have hlt := lt_ceilPos (((2 * timeRate B A + (2 * (B : ℝ) + 1)) * Real.log 2 + δ) / δ)
  change ((2 * timeRate B A + (2 * (B : ℝ) + 1)) * Real.log 2 + δ) / δ <
    (bigJNat B A δ : ℝ) at hlt
  have := (div_le_iff₀ hδ).mp hlt.le
  linarith only [this]

theorem small_prefix {B J L : ℕ} {A δ : ℝ} {s : Rows}
    (hj : 0 < J)
    (hb : (2 * timeRate B A + (2 * (B : ℝ) + 1)) * Real.log 2 ≤ δ * (J : ℝ) - δ)
    (hs : GoodRows B s) (hl : s.length = 2 * J * L)
    (hc : fullR (rowsR s) ≤ A * (s.length : ℝ)) :
    ∃ a p t : Rows, s = a ++ p ++ t ∧ p.length = L ∧ J * L ≤ t.length ∧
      (towerHeight B p : ℝ) * Real.log 2 ≤ δ * (J : ℝ) * (L : ℝ) - δ * (L : ℝ) := by
  have ht_rate : (rowsT s : ℝ) ≤ timeRate B A * (s.length : ℝ) := by
    have hr : (rowsT s : ℝ) ≤ 8 * (rowsR s : ℝ) + (B : ℝ) * (s.length : ℝ) := by
      exact_mod_cast hs.scale.2.1
    have hrl : (rowsR s : ℝ) ≤ A / Real.log 3 * (s.length : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ logThree_pos]; exact hc
    unfold timeRate; linarith only [hr, hrl]
  rw [hl] at ht_rate; push_cast at ht_rate
  have hJL : J * L ≤ s.length := by
    rw [hl, mul_assoc]; exact Nat.le_mul_of_pos_left (J * L) (by decide)
  obtain ⟨a, p, t, hs', hp, ht, hi⟩ :=
    find_time hj s hJL (2 * timeRate B A * (L : ℝ)) (by linarith only [ht_rate])
  refine ⟨a, p, t, hs', hp, by rw [hl] at hi; nlinarith, ?_⟩
  unfold towerHeight; rw [hp]; push_cast
  have h1 := mul_le_mul_of_nonneg_right ht logTwo_pos.le
  have h2 := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg L)
  linarith only [h1, h2]

/-- Control parameter bundle matching `CollisionClean.Control`. -/
structure Control (J : ℕ) (A δ α D κ d : ℝ) : Prop where
  jpos : 0 < J
  gain : 0 < δ
  price : 0 < α
  coeff : 0 < D
  tail : 0 < κ
  error : 0 < d
  ratio : 32 * κ * (J : ℝ) = δ
  pay : 2 * α * A = κ
  tiny : 16 * d * (D + 1) = κ

theorem Control.error_pay {J : ℕ} {A δ α D κ d : ℝ} (h : Control J A δ α D κ d) :
    d ≤ κ ∧ 10 * D * d ≤ κ := by
  constructor <;> linarith only [h.tiny, h.error, mul_pos h.error h.coeff]

theorem local_lower {τ η K δ : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hK : 0 ≤ K) (s : Rows) :
    sumBlocks blockShortfall s + δ * (s.length : ℝ) - slack (blockTarget τ δ) η K s ≤
      collisionEnergy (packBlocks s) := by
  have htg : sumBlocks blockShortfall s + δ * (s.length : ℝ) ≤ sumBlocks (blockTarget τ δ) s := by
    rw [sumBlocks_target_eq]
    exact add_le_add
      (le_add_of_nonneg_right (mul_nonneg hτ (sumBlocks_nonneg blockWeight_nonneg s))) le_rfl
  linarith only [htg, departure hη hK s (a := blockTarget τ δ)]

theorem Control.no_clean {B J L m : ℕ} {A τ δ α D K η κ d : ℝ}
    (h : Control J A δ α D κ d) (hL : 0 < L)
    (hb : (2 * timeRate B A + (2 * (B : ℝ) + 1)) * Real.log 2 ≤ δ * (J : ℝ) - δ)
    (hτ : 0 ≤ τ) (hc : Covers B (blockTarget τ δ) η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : NoiseRegime B m (blockTarget τ δ) α D)
    (hfix : 1 + K + Real.log 2 ≤ d * (2 * (J : ℝ) * (L : ℝ)))
    {s : Rows} (hs : GoodRows B s) (hl : s.length = 2 * J * L)
    (hu : fullR (rowsR s) ≤ A * (s.length : ℝ))
    (hw : sumBlocks blockWeight s ≤ A * (s.length : ℝ))
    (hsl : slack (blockTarget τ δ) η K s ≤ d * (s.length : ℝ))
    (hta : tailCut m s ≤ κ * (s.length : ℝ)) : False := by
  set Z : ℝ := (s.length : ℝ)
  set a := blockTarget τ δ
  have hZ : 0 < Z := by dsimp only [Z]; rw [hl]; have := h.jpos; positivity
  have hdZ : 0 < d * Z := mul_pos h.error hZ
  have hkZ : 0 < κ * Z := mul_pos h.tail hZ
  have hrel : δ * (L : ℝ) = 16 * (κ * Z) := by
    have hZ_eq : Z = 2 * (J : ℝ) * (L : ℝ) := by dsimp only [Z]; rw [hl]; push_cast; rfl
    have hrat := congrArg (fun v : ℝ => v * (L : ℝ)) h.ratio
    rw [hZ_eq]; linarith only [hrat]
  have hbudget : 1 + K + Real.log 2 ≤ d * Z := by
    dsimp only [Z]; rw [hl]; push_cast; exact hfix
  have hbK : K ≤ d * Z := by linarith only [hbudget, logTwo_pos]
  have hdt : d * Z ≤ κ * Z := mul_le_mul_of_nonneg_right h.error_pay.1 hZ.le
  obtain ⟨u, p, t, he, hp, ht, hgrid⟩ := small_prefix h.jpos hb hs hl hu
  have he' : u ++ (p ++ t) = s := by rw [← List.append_assoc, ← he]
  have hh : GoodRows B (u ++ (p ++ t)) := by rwa [he']
  obtain ⟨hu', hpt⟩ := GoodRows.append_iff.mp hh
  obtain ⟨hp', ht'⟩ := GoodRows.append_iff.mp hpt
  have hsp : slack a η K (p ++ t) ≤ 2 * (d * Z) := by
    have h0 := Covers.back hc hu' (p ++ t); rw [he'] at h0; linarith only [h0, hsl, hbK]
  have hsp1 : slack a η K p ≤ 3 * (d * Z) := by linarith only [Covers.front hc ht' p, hsp, hbK]
  have hsp2 : slack a η K t ≤ 3 * (d * Z) := by linarith only [Covers.back hc hp' t, hsp, hbK]
  have hlower : δ * (J : ℝ) * (L : ℝ) - δ * (L : ℝ) ≤ fullR (rowsR t) := by
    have ht0 : (J : ℝ) * (L : ℝ) ≤ (t.length : ℝ) := by exact_mod_cast ht
    have h1 := mul_le_mul_of_nonneg_left ht0 h.gain.le
    have h2 := local_lower (δ := δ) hτ hη hK t
    have h3 : collisionEnergy (packBlocks t) ≤ fullR (rowsR t) :=
      collisionEnergy_le_r_log_three (packBlocks t)
    linarith only [h1, h2, h3, hsp2, hdt, hrel, hkZ, sumBlocks_nonneg blockShortfall_nonneg t]
  have hprec := strong_bound B p (packBlocks t) (hgrid.trans hlower)
  have hsignal : 10 * (κ * Z) ≤ strength B p (packBlocks t) := by
    have hn := local_lower (δ := δ) hτ hη hK p
    rw [hp] at hn
    linarith only [hn, hprec, hbudget, hdt, hrel, hsp1, hkZ, hK]
  have htail : fullR (rowsR t) - sumBlocks (cutBlock m) t ≤ κ * Z := by
    rw [← he', tailCut_append, tailCut_append] at hta
    change tailCut m t ≤ _
    linarith only [hta, tailCut_nonneg m u, tailCut_nonneg m p]
  have hsmall : α * ((t.length : ℝ) + sumBlocks blockWeight t) ≤ κ * Z := by
    have hw' : sumBlocks blockWeight t ≤ A * Z := by
      rw [← he', sumBlocks_append, sumBlocks_append] at hw
      linarith only [hw, sumBlocks_nonneg blockWeight_nonneg u,
        sumBlocks_nonneg blockWeight_nonneg p]
    have hw1 := mul_le_mul_of_nonneg_left
      (add_le_add ((weight_ge_len t).trans hw') hw') h.price.le
    have hpay := congrArg (fun v : ℝ => v * Z) h.pay
    linarith only [hw1, hpay]
  have hcost : D * (1 + 3 * (slack a η K (p ++ t) + K)) ≤ κ * Z := by
    have hh1 : 1 + 3 * (slack a η K (p ++ t) + K) ≤ 10 * d * Z := by
      linarith only [hsp, hbK, hbudget, hK, logTwo_pos]
    linarith only [mul_le_mul_of_nonneg_left hh1 h.coeff.le,
      mul_le_mul_of_nonneg_right h.error_pay.2 hZ.le]
  have hsum := Covers.estimate hc hη hK hr h.coeff.le hp' ht'
  linarith only [hsum, hcost, hsmall, htail, hsignal, hkZ]

/-- Combined group expense matching `CollisionExpense.expense`. -/
noncomputable def expense (m M : ℕ) (A κ d : ℝ) (a : CollisionBlock → ℝ) (η K : ℝ) (s : Rows) : ℝ :=
  (sumBlocks blockWeight s + sumBlocks (cutBlock M) s) / A +
    deltaCut m M s / κ + slack a η K s / d

theorem expense_nonneg {B m M : ℕ} {A κ d η K : ℝ} {a : CollisionBlock → ℝ}
    (h : Covers B a η K) (hm : m ≤ M) (hA : 0 < A) (hk : 0 < κ) (hd : 0 < d)
    {s : Rows} (hs : GoodRows B s) : 0 ≤ expense m M A κ d a η K s :=
  add_nonneg (add_nonneg
    (div_nonneg (add_nonneg (sumBlocks_nonneg blockWeight_nonneg s)
      (sumBlocks_nonneg (cutBlock_nonneg M) s)) hA.le)
    (div_nonneg (sub_nonneg.mpr (cut_mono hm s)) hk.le))
    (div_nonneg (h s hs) hd.le)

theorem expense_add (m M : ℕ) (A κ d : ℝ) (a : CollisionBlock → ℝ) (η K : ℝ)
    (hd : 0 < d) (s t : Rows) :
    expense m M A κ d a η K s + expense m M A κ d a η K t ≤
      expense m M A κ d a η K (s ++ t) + K / d := by
  simp only [expense, sumBlocks_append, deltaCut_append, add_div]
  have hsl := div_le_div_of_nonneg_right (slack_le a η K s t) hd.le
  rw [add_div, add_div] at hsl
  linarith only [hsl]

theorem Control.expensive {B J L m M : ℕ} {A τ δ α D K η κ d : ℝ}
    (h : Control J A δ α D κ d) (hA : 0 < A) (hL : 0 < L)
    (hb : (2 * timeRate B A + (2 * (B : ℝ) + 1)) * Real.log 2 ≤ δ * (J : ℝ) - δ)
    (hτ : 0 ≤ τ) (hc : Covers B (blockTarget τ δ) η K) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hr : NoiseRegime B m (blockTarget τ δ) α D)
    (hfix : 1 + K + Real.log 2 ≤ d * (2 * (J : ℝ) * (L : ℝ)))
    {s : Rows} (hs : GoodRows B s) (hl : s.length = 2 * J * L)
    (hm : m ≤ M) (hM : A * (2 * (J : ℝ) * (L : ℝ)) < fullR M) :
    (s.length : ℝ) ≤ expense m M A κ d (blockTarget τ δ) η K s := by
  by_contra! hh
  unfold expense at hh
  have h1 := div_nonneg (add_nonneg (sumBlocks_nonneg blockWeight_nonneg s)
    (sumBlocks_nonneg (cutBlock_nonneg M) s)) hA.le
  have h2 : 0 ≤ deltaCut m M s / κ := div_nonneg (sub_nonneg.mpr (cut_mono hm s)) h.tail.le
  have h3 := div_nonneg (hc s hs) h.error.le
  have h4 : sumBlocks blockWeight s + sumBlocks (cutBlock M) s ≤ A * (s.length : ℝ) := by
    rw [mul_comm A, ← div_le_iff₀ hA]; linarith only [hh, h2, h3]
  have hw : sumBlocks blockWeight s ≤ A * (s.length : ℝ) := by
    linarith only [h4, sumBlocks_nonneg (cutBlock_nonneg M) s]
  have hu : sumBlocks (cutBlock M) s ≤ A * (s.length : ℝ) := by
    linarith only [h4, sumBlocks_nonneg blockWeight_nonneg s]
  have he : sumBlocks (cutBlock M) s = fullR (rowsR s) := by
    refine cut_complete (hu.trans_lt ?_)
    rw [hl]; push_cast; exact hM
  have hsl : slack (blockTarget τ δ) η K s ≤ d * (s.length : ℝ) := by
    rw [mul_comm d, ← div_le_iff₀ h.error]; linarith only [hh, h1, h2]
  have hta : tailCut m s ≤ κ * (s.length : ℝ) := by
    rw [mul_comm κ, ← div_le_iff₀ h.tail]
    have htc_eq : tailCut m s = deltaCut m M s := by
      unfold tailCut deltaCut; rw [he]
    rw [htc_eq]; linarith only [hh, h1, h3]
  rw [he] at hu
  exact h.no_clean hL hb hτ hc hη hK hr hfix hs hl hu hw hsl hta

theorem group_total {B Z : ℕ} {f : Rows → ℝ} (hZ : 0 < Z)
    (hn : ∀ s, GoodRows B s → 0 ≤ f s)
    (hm : ∀ s t, f s + f t ≤ f (s ++ t) + (Z : ℝ) / 2)
    (he : ∀ s, GoodRows B s → s.length = Z → (Z : ℝ) ≤ f s)
    (s : Rows) (hs : GoodRows B s) : (s.length : ℝ) / 2 ≤ f s + (Z : ℝ) / 2 := by
  by_cases ht : Z ≤ s.length
  · have hv : s.take Z ++ s.drop Z = s := List.take_append_drop Z s
    obtain ⟨hu, hw⟩ := GoodRows.append_iff.mp (show GoodRows B (s.take Z ++ s.drop Z) by rwa [hv])
    have hj := he _ hu (by rw [List.length_take, min_eq_left ht])
    have hi := group_total hZ hn hm he (s.drop Z) hw
    have hq := hm (s.take Z) (s.drop Z)
    rw [hv] at hq
    rw [List.length_drop, Nat.cast_sub ht] at hi
    linarith only [hi, hj, hq]
  · linarith only [hn s hs, show (s.length : ℝ) ≤ (Z : ℝ) from Nat.cast_le.mpr (le_of_not_ge ht)]
termination_by s.length
decreasing_by rw [List.length_drop]; omega

/-- Explicit average cap `8 * (wRate B τ + cRate B τ)`. -/
noncomputable def averageCap (B : ℕ) (τ : ℝ) : ℝ := 8 * (wRate B τ + cRate B τ)
noncomputable def stepKappa (B : ℕ) (τ δ : ℝ) : ℝ :=
  δ / (32 * (bigJNat B (averageCap B τ) δ : ℝ))
noncomputable def stepAlpha (B : ℕ) (τ δ : ℝ) : ℝ :=
  stepKappa B τ δ / (2 * averageCap B τ)
noncomputable def stepD (B : ℕ) (τ δ D : ℝ) : ℝ :=
  stepKappa B τ δ / (16 * (D + 1))

theorem averageCap_pos (B : ℕ) {τ : ℝ} (hτ : 0 < τ) : 0 < averageCap B τ := by
  have := wRate_pos B hτ; have := cRate_pos B hτ; unfold averageCap; positivity

theorem stepKappa_pos (B : ℕ) {τ δ : ℝ} (_hτ : 0 < τ) (hδ : 0 < δ) :
    0 < stepKappa B τ δ := by
  have := bigJNat_pos B (averageCap B τ) δ; unfold stepKappa; positivity

theorem stepAlpha_pos (B : ℕ) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    0 < stepAlpha B τ δ := by
  have := stepKappa_pos B hτ hδ; have := averageCap_pos B hτ; unfold stepAlpha; positivity

theorem stepD_pos (B : ℕ) {τ δ D : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hD : 0 < D) :
    0 < stepD B τ δ D := by
  have := stepKappa_pos B hτ hδ; unfold stepD; positivity

noncomputable def stepL (B : ℕ) (τ δ D K : ℝ) : ℕ :=
  let J : ℝ := (bigJNat B (averageCap B τ) δ : ℝ)
  let d : ℝ := stepD B τ δ D
  ceilPos (max ((1 + K + Real.log 2) / (d * (2 * J))) (K / (d * J)))

noncomputable def nextTruncM (B m : ℕ) (τ δ D K : ℝ) : ℕ :=
  let J : ℝ := (bigJNat B (averageCap B τ) δ : ℝ)
  let L : ℝ := (stepL B τ δ D K : ℝ)
  max m (ceilPos (averageCap B τ * (2 * J * L) / Real.log 3))

noncomputable def stepThreshold (B m : ℕ) (τ δ D K D_next K_next : ℝ) : ℕ :=
  let J : ℝ := (bigJNat B (averageCap B τ) δ : ℝ)
  let L : ℝ := (stepL B τ δ D K : ℝ)
  let d : ℝ := stepD B τ δ D
  let M : ℕ := nextTruncM B m τ δ D K
  max (truncThreshold M D_next K_next)
    (max (ceilPos (16 * (1 + K) / d)) (ceilPos (8 * (J * L))))

/-- **Explicit Truncated Gain** (zero `Filter.atTop`, replaces `LimitCase.truncated_gain`). -/
theorem explicit_truncated_gain {B m : ℕ} {τ δ D K D_M K_M : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) (hD : 0 < D) (hK : 0 ≤ K) (hDM : 0 < D_M) (hKM : 0 ≤ K_M)
    (hc : Covers B (blockTarget τ δ) (stepD B τ δ D / 16) K)
    (hr : NoiseRegime B m (blockTarget τ δ) (stepAlpha B τ δ) D)
    (hcM : Covers B (blockTarget τ δ) (1 / (24 * D_M)) K_M)
    (hrM : NoiseRegime B (nextTruncM B m τ δ D K) (blockTarget τ δ) 1 D_M)
    {s : Rows} (hs : GoodRows B s)
    (hn : stepThreshold B m τ δ D K D_M K_M ≤ s.length)
    (hl : sumBlocks (blockTarget τ δ) s ≤ collisionEnergy (packBlocks s) + 1) :
    (stepKappa B τ δ / 8) * (s.length : ℝ) ≤
      deltaCut m (nextTruncM B m τ δ D K) s := by
  set A := averageCap B τ
  set J := bigJNat B A δ
  set κ := stepKappa B τ δ
  set α := stepAlpha B τ δ
  set d := stepD B τ δ D
  set L := stepL B τ δ D K
  set M := nextTruncM B m τ δ D K
  have hA := averageCap_pos B hτ
  have hJ : 0 < J := bigJNat_pos B A δ
  have hκ := stepKappa_pos B hτ hδ
  have hα := stepAlpha_pos B hτ hδ
  have hd := stepD_pos B hτ hδ hD
  have hL : 0 < L := ceilPos_pos _
  have hctrl : Control J A δ α D κ d := by
    refine ⟨hJ, hδ, hα, hD, hκ, hd, ?_, ?_, ?_⟩
    · dsimp only [κ, stepKappa, J, A]
      have hJ_ne : (bigJNat B (averageCap B τ) δ : ℝ) ≠ 0 := by positivity
      field_simp [hJ_ne]
    · dsimp only [α, stepAlpha, A, κ]; field_simp
    · dsimp only [d, stepD, κ]; field_simp
  have hL_ge : max ((1 + K + Real.log 2) / (d * (2 * (J : ℝ)))) (K / (d * (J : ℝ))) < (L : ℝ) :=
    lt_ceilPos _
  have hfix : 1 + K + Real.log 2 ≤ d * (2 * (J : ℝ) * (L : ℝ)) := by
    have h1 := (le_max_left _ _).trans hL_ge.le
    have := (div_le_iff₀ (by positivity : 0 < d * (2 * (J : ℝ)))).mp h1
    linarith only [this]
  have hKd : K / d ≤ (2 * (J : ℝ) * (L : ℝ)) / 2 := by
    have h2 := (le_max_right _ _).trans hL_ge.le
    have := (div_le_iff₀ (by positivity : 0 < d * (J : ℝ))).mp h2
    have hdiv : K / d ≤ (J : ℝ) * (L : ℝ) := (div_le_iff₀ hd).mpr (by linarith only [this])
    linarith only [hdiv]
  have hM_ge : m ≤ M := le_max_left _ _
  have hM_lt : A * (2 * (J : ℝ) * (L : ℝ)) < fullR M := by
    have h1 : A * (2 * (J : ℝ) * (L : ℝ)) / Real.log 3 <
        (ceilPos (A * (2 * (J : ℝ) * (L : ℝ)) / Real.log 3) : ℝ) := lt_ceilPos _
    have h2 : (ceilPos (A * (2 * (J : ℝ) * (L : ℝ)) / Real.log 3) : ℝ) ≤ (M : ℝ) := by
      have hle : ceilPos (A * (2 * (J : ℝ) * (L : ℝ)) / Real.log 3) ≤ M := by
        dsimp only [M, nextTruncM]; exact le_max_right _ _
      exact_mod_cast hle
    have := (div_lt_iff₀ logThree_pos).mp (h1.trans_le h2)
    unfold fullR; linarith only [this]
  have hZ_pos : 0 < 2 * J * L := by positivity
  have htot := group_total hZ_pos
    (fun x hx => expense_nonneg hc hM_ge hA hκ hd hx)
    (fun x y => (expense_add m M A κ d (blockTarget τ δ) (d / 16) K hd x y).trans
      (add_le_add le_rfl (by push_cast; exact hKd)))
    (fun x hx hxlen => hxlen ▸ hctrl.expensive hA hL (bigJNat_spec B A hδ) hτ.le hc
      (by positivity) hK hr hfix hx hxlen hM_ge hM_lt) s hs
  push_cast at htot
  have hn_M : truncThreshold M D_M K_M ≤ s.length := (le_max_left _ _).trans hn
  have hn_sl : ceilPos (16 * (1 + K) / d) ≤ s.length :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn_z : ceilPos (8 * ((J : ℝ) * (L : ℝ))) ≤ s.length :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hpos_len : 1 ≤ s.length := (ceilPos_pos _).trans_le hn_z
  have hw := explicit_weight_bound hτ hδ.le hs hpos_len hl
  have htM := explicit_truncated_bound hτ hδ.le hDM hKM hcM hrM hs hn_M hl
  have havg : (sumBlocks blockWeight s + sumBlocks (cutBlock M) s) / A ≤ (s.length : ℝ) / 8 := by
    rw [div_le_iff₀ hA]; dsimp only [A, averageCap]; linarith only [hw, htM]
  have hsl : slack (blockTarget τ δ) (d / 16) K s / d ≤ (s.length : ℝ) / 8 := by
    have h1 : 16 * (1 + K) / d ≤ (s.length : ℝ) := (lt_ceilPos _).le.trans (by exact_mod_cast hn_sl)
    have h2 : 1 + K ≤ d / 16 * (s.length : ℝ) := by
      have := (div_le_iff₀ hd).mp h1; linarith only [this]
    have h3 : slack (blockTarget τ δ) (d / 16) K s ≤ 1 + (d / 16) * (s.length : ℝ) + K := by
      unfold slack; linarith only [hl]
    rw [div_le_iff₀ hd]; linarith only [h2, h3]
  have hz : (2 * (J : ℝ) * (L : ℝ)) / 2 ≤ (s.length : ℝ) / 8 := by
    have h1 : 8 * ((J : ℝ) * (L : ℝ)) ≤ (s.length : ℝ) :=
      (lt_ceilPos _).le.trans (by exact_mod_cast hn_z)
    linarith only [h1]
  unfold expense at htot
  have hdelta : (s.length : ℝ) / 8 ≤ deltaCut m M s / κ := by linarith only [htot, havg, hsl, hz]
  have := (le_div_iff₀ hκ).mp hdelta
  linarith only [this]

/-! ## Section 5: Explicit `no_rate`, Constructive Rate-Drop & Proof-Mining Barrier -/

/-- Explicit iteration count `⌈cRate B τ / (stepKappa B τ δ / 8)⌉ + 1`. -/
noncomputable def jIters (B : ℕ) (τ δ : ℝ) : ℕ :=
  ceilPos (cRate B τ / (stepKappa B τ δ / 8))

/-- State `(truncLevel, threshold)` iterated finitely many times. -/
noncomputable def noRateState (B : ℕ) (τ δ : ℝ) (K_mod : ℝ → ℝ) (D_fn : ℕ → ℝ → ℝ) :
    ℕ → ℕ × ℕ
  | 0 => (0, truncThreshold 0 (D_fn 0 1) (K_mod (1 / (24 * D_fn 0 1))))
  | j + 1 =>
      let prev := noRateState B τ δ K_mod D_fn j
      let m := prev.1
      let D := D_fn m (stepAlpha B τ δ)
      let K := K_mod (stepD B τ δ D / 16)
      let M := nextTruncM B m τ δ D K
      let DM := D_fn M 1
      let KM := K_mod (1 / (24 * DM))
      (M, max prev.2 (max (stepThreshold B m τ δ D K DM KM)
        (truncThreshold M DM KM)))

/-- Explicit finite witness length `noRateThreshold` (zero `Filter.atTop`, zero `sInf`). -/
noncomputable def noRateThreshold (B : ℕ) (τ δ : ℝ) (K_mod : ℝ → ℝ) (D_fn : ℕ → ℝ → ℝ) : ℕ :=
  (noRateState B τ δ K_mod D_fn (jIters B τ δ)).2

/-- **Explicit `no_rate` Witness Theorem**:
given explicit `Pace` modulus `K_mod` and noise-regime coefficient `D_fn`, no admissible list of
length `N ≥ noRateThreshold B τ δ K_mod D_fn` can come within `1` of `blockTarget τ δ`. -/
theorem no_near_maximizer_of_ge_noRateThreshold {B : ℕ} {τ δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ)
    (K_mod : ℝ → ℝ) (hK_nn : ∀ η, 0 < η → 0 ≤ K_mod η)
    (hcov : ∀ η, 0 < η → Covers B (blockTarget τ δ) η (K_mod η))
    (D_fn : ℕ → ℝ → ℝ) (hD_pos : ∀ m α, 0 < α → 0 < D_fn m α)
    (hreg : ∀ m α, 0 < α → NoiseRegime B m (blockTarget τ δ) α (D_fn m α))
    {s : Rows} (hs : GoodRows B s) (hn : noRateThreshold B τ δ K_mod D_fn ≤ s.length) :
    collisionEnergy (packBlocks s) + 1 < sumBlocks (blockTarget τ δ) s := by
  by_contra! hl
  have hiter : ∀ j : ℕ, (noRateState B τ δ K_mod D_fn j).2 ≤ s.length →
      (j : ℝ) * (stepKappa B τ δ / 8) * (s.length : ℝ) ≤
        sumBlocks (cutBlock (noRateState B τ δ K_mod D_fn j).1) s := by
    intro j
    induction j with
    | zero => intro _; simpa [noRateState] using sumBlocks_nonneg (cutBlock_nonneg 0) s
    | succ j ih =>
      intro hlen
      set prev := noRateState B τ δ K_mod D_fn j
      set m := prev.1
      set D := D_fn m (stepAlpha B τ δ)
      set K := K_mod (stepD B τ δ D / 16)
      set M := nextTruncM B m τ δ D K
      set DM := D_fn M 1
      set KM := K_mod (1 / (24 * DM))
      have hlen_eq : max prev.2 (max (stepThreshold B m τ δ D K DM KM)
          (truncThreshold M DM KM)) ≤ s.length := hlen
      have hprev_le : prev.2 ≤ s.length := (le_max_left _ _).trans hlen_eq
      have hstep_le : stepThreshold B m τ δ D K DM KM ≤ s.length :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hlen_eq)
      have hα := stepAlpha_pos B hτ hδ
      have hD' := hD_pos m (stepAlpha B τ δ) hα
      have hd := stepD_pos B hτ hδ hD'
      have hK' := hK_nn (stepD B τ δ D / 16) (by positivity)
      have hDM' := hD_pos M 1 one_pos
      have hKM' := hK_nn (1 / (24 * DM)) (by positivity)
      have hgain := explicit_truncated_gain hτ hδ hD' hK' hDM' hKM'
        (hcov _ (by positivity)) (hreg m _ hα)
        (hcov _ (by positivity)) (hreg M 1 one_pos) hs hstep_le hl
      have hih := ih hprev_le
      change ((j + 1 : ℕ) : ℝ) * (stepKappa B τ δ / 8) * (s.length : ℝ) ≤
        sumBlocks (cutBlock M) s
      rw [Nat.cast_succ]
      unfold deltaCut at hgain
      linarith only [hih, hgain]
  set J := jIters B τ δ
  set st := noRateState B τ δ K_mod D_fn J
  have hlow := hiter J hn
  have hM_trunc : truncThreshold st.1 (D_fn st.1 1) (K_mod (1 / (24 * D_fn st.1 1))) ≤ s.length :=
    by
    cases hJ : J with
    | zero =>
      have hth : (noRateState B τ δ K_mod D_fn J).2 ≤ s.length := hn
      rw [hJ] at hth
      have hst_eq : st = noRateState B τ δ K_mod D_fn 0 := by dsimp only [st]; rw [hJ]
      rw [hst_eq]; exact hth
    | succ j =>
      have hth := hn
      dsimp only [noRateThreshold] at hth
      change (noRateState B τ δ K_mod D_fn J).2 ≤ s.length at hth
      rw [hJ] at hth
      dsimp only [noRateState] at hth
      have hst_eq : st = noRateState B τ δ K_mod D_fn (j + 1) := by dsimp only [st]; rw [hJ]
      rw [hst_eq]
      dsimp only [noRateState]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hth)
  have hDM := hD_pos st.1 1 one_pos
  have hKM := hK_nn (1 / (24 * D_fn st.1 1)) (by positivity)
  have hup := explicit_truncated_bound hτ hδ.le hDM hKM
    (hcov _ (by positivity)) (hreg st.1 1 one_pos) hs hM_trunc hl
  have hκ := stepKappa_pos B hτ hδ
  have hJ_gt : cRate B τ / (stepKappa B τ δ / 8) < (J : ℝ) := lt_ceilPos _
  have hprod : cRate B τ < (J : ℝ) * (stepKappa B τ δ / 8) :=
    (div_lt_iff₀ (by positivity : 0 < stepKappa B τ δ / 8)).mp hJ_gt
  have hpos_len : (0 : ℝ) < (s.length : ℝ) := by
    have h1 : 0 < truncThreshold st.1 (D_fn st.1 1) (K_mod (1 / (24 * D_fn st.1 1))) :=
      ceilPos_pos _
    exact Nat.cast_pos.mpr (h1.trans_le hM_trunc)
  have hcontra := mul_lt_mul_of_pos_right hprod hpos_len
  linarith only [hlow, hup, hcontra]

/-- **Constructive Explicit Rate-Drop Theorem** (ZERO `sInf`, ZERO `Filter.atTop`, ZERO
compactness): plugs `noRateThreshold` directly into `explicit_strict_rate`. -/
theorem explicit_rate_drop_of_pace_modulus {B : ℕ} {τ δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ)
    (K_mod : ℝ → ℝ) (hK_nn : ∀ η, 0 < η → 0 ≤ K_mod η)
    (hcov : ∀ η, 0 < η → Covers B (blockTarget τ δ) η (K_mod η))
    (D_fn : ℕ → ℝ → ℝ) (hD_pos : ∀ m α, 0 < α → 0 < D_fn m α)
    (hreg : ∀ m α, 0 < α → NoiseRegime B m (blockTarget τ δ) α (D_fn m α)) :
    let N := noRateThreshold B τ δ K_mod D_fn
    ExplicitCollisionBound (AdmissibleRow B) τ (δ - 1 / (N : ℝ))
      (blockCeiling B * (N : ℝ) + 1) := by
  dsimp only
  set N := noRateThreshold B τ δ K_mod D_fn
  have hN_pos : 0 < N := by
    cases hJ : jIters B τ δ with
    | zero =>
      dsimp only [N, noRateThreshold]; rw [hJ]; exact ceilPos_pos _
    | succ j =>
      dsimp only [N, noRateThreshold]; rw [hJ]
      exact (ceilPos_pos _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine explicit_strict_rate (blockCeiling_nonneg B)
    (fun _ hp => collisionEnergy_le_blockCeiling_of_admissible hp)
    hN_pos hτ.le hδ.le zero_le_one ?_
  intro s hs hl
  have hlt := no_near_maximizer_of_ge_noRateThreshold hτ hδ K_mod hK_nn hcov D_fn hD_pos hreg
    hs (by rw [hl])
  exact hlt.le

/-- **Constructive Explicit Rate-Drop Theorem from `Pace` Modulus Alone**:
instantiates `D_fn := uniformNoiseConst B δ K_mod` via `ExplicitUniform.explicit_uniform_noise`
(which directly invokes `ExplicitRigid.explicit_uniform_rigid`). ZERO `sInf`, ZERO `Filter.atTop`,
ZERO compactness, and ZERO external `NoiseRegime` assumption! -/
theorem explicit_rate_drop_from_pace {B : ℕ} {τ δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ)
    (K_mod : ℝ → ℝ) (hK_nn : ∀ η, 0 < η → 0 ≤ K_mod η)
    (hcov : ∀ η, 0 < η → Covers B (blockTarget τ δ) η (K_mod η)) :
    let N := noRateThreshold B τ δ K_mod (uniformNoiseConst B δ K_mod)
    ExplicitCollisionBound (AdmissibleRow B) τ (δ - 1 / (N : ℝ))
      (blockCeiling B * (N : ℝ) + 1) :=
  explicit_rate_drop_of_pace_modulus hτ hδ K_mod hK_nn hcov
    (uniformNoiseConst B δ K_mod)
    (fun m _α hα => (explicit_uniform_noise hτ.le hδ K_mod hcov m hα).1)
    (fun m _α hα => (explicit_uniform_noise hτ.le hδ K_mod hcov m hα).2)

/-- **Single-`sInf` Isolation Theorem** (wired end-to-end through `ExplicitUniform` and
`ExplicitRigid.explicit_uniform_rigid`): recovers `collision_bound` with NO external `hnoise`
assumption — the entire pipeline now depends on exactly ONE `sInf Rates` open-induction step. -/
theorem collision_bound_via_single_sInf {B : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ExplicitCollisionBound (AdmissibleRow B) (ε / 2) (ε / 2) C := by
  set τ : ℝ := ε / 2
  have hτ : 0 < τ := half_pos hε
  let Rates : Set ℝ := {δ | ∃ C : ℝ, ExplicitCollisionBound (AdmissibleRow B) τ δ C}
  have hne : Rates.Nonempty :=
    ⟨blockCeiling B, 0, explicit_collisionBound_init hτ.le (blockCeiling_nonneg B)
      (fun _ hp => collisionEnergy_le_blockCeiling_of_admissible hp)⟩
  by_contra! hf
  have hlb : τ ∈ lowerBounds Rates := by
    intro x hx
    by_contra! hlt
    obtain ⟨C, hC⟩ := hx
    exact (not_le_of_gt hlt) (by
      exfalso; exact hf C hC.1 (explicit_collisionBound_weaken hC hlt.le))
  have hbdd : BddBelow Rates := ⟨τ, hlb⟩
  set δ0 : ℝ := sInf Rates
  have hδ0 : 0 < δ0 := hτ.trans_le (le_csInf hne hlb)
  have hcov_ex : ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 ≤ K ∧ Covers B (blockTarget τ δ0) η K := by
    intro η hη
    obtain ⟨x, ⟨C, hC⟩, hxl⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right δ0 hη)
    refine ⟨C, hC.1, fun s hs => ?_⟩
    have hbd := hC.2 s hs
    have hshift := sumBlocks_target_shift τ x (x - δ0) s
    rw [show x - (x - δ0) = δ0 by ring] at hshift
    have hmul : (x - δ0) * (s.length : ℝ) ≤ η * (s.length : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hxl]) (Nat.cast_nonneg _)
    unfold slack; linarith only [hbd, hshift, hmul]
  choose K_mod hK_nn hcov using hcov_ex
  let Kf : ℝ → ℝ := fun η => if h : 0 < η then K_mod η h else 0
  have hKf_nn : ∀ η, 0 < η → 0 ≤ Kf η := fun η hη => by
    simp only [Kf, dite_eq_left hη]; exact hK_nn η hη
  have hKf_cov : ∀ η, 0 < η → Covers B (blockTarget τ δ0) η (Kf η) := fun η hη => by
    simp only [Kf, dite_eq_left hη]; exact hcov η hη
  have hdrop := explicit_rate_drop_from_pace (B := B) hτ hδ0 Kf hKf_nn hKf_cov
  set N := noRateThreshold B τ δ0 Kf (uniformNoiseConst B δ0 Kf)
  have hN_pos : 0 < N := by
    cases hJ : jIters B τ δ0 with
    | zero => dsimp only [N, noRateThreshold]; rw [hJ]; exact ceilPos_pos _
    | succ j =>
      dsimp only [N, noRateThreshold]; rw [hJ]
      exact (ceilPos_pos _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hmem : δ0 - 1 / (N : ℝ) ∈ Rates := ⟨blockCeiling B * (N : ℝ) + 1, hdrop⟩
  have hle : δ0 ≤ δ0 - 1 / (N : ℝ) := csInf_le hbdd hmem
  have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  linarith only [hle, this]

/-! ## Section 6: Proof-Mining Barrier Against Naive One-Step Extraction -/

/-- Abstract cost model `f(δ) = +∞` for `δ ≤ 1/2`, `2 / (δ - 1/2)` for `δ > 1/2`. -/
noncomputable def barrierF (δ : ℝ) : WithTop ℝ :=
  if δ ≤ 1 / 2 then ⊤ else ((2 / (δ - 1 / 2) : ℝ) : WithTop ℝ)

theorem barrierF_one : barrierF 1 = ((4 : ℝ) : WithTop ℝ) := by
  unfold barrierF
  rw [ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
  congr 1; norm_num

theorem barrierF_eq_top_of_le_half {δ : ℝ} (hδ : δ ≤ 1 / 2) : barrierF δ = ⊤ := by
  unfold barrierF; exact ite_eq_left hδ

theorem barrierF_antitone : Antitone barrierF := by
  intro x y hxy
  unfold barrierF
  by_cases hy : y ≤ 1 / 2
  · rw [ite_eq_left (hxy.trans hy), ite_eq_left hy]
  · rw [ite_eq_right hy]
    by_cases hx : x ≤ 1 / 2
    · rw [ite_eq_left hx]; exact le_top
    · rw [ite_eq_right hx, WithTop.coe_le_coe]
      have hx' : 0 < x - 1 / 2 := by linarith only [lt_of_not_ge hx]
      exact div_le_div_of_nonneg_left (by norm_num) hx' (by linarith only [hxy])

/-- **Formal Proof-Mining Barrier Against Naive Single-Point Iteration**:
any abstract one-step modulus `Φ(C) ≤ 1 / (C + 2)` yields a valid single-point descent rule
`barrierF (δ + Φ C) ≤ C → barrierF δ ≤ 2 * C + 1`, even though `barrierF` diverges at `1/2`!

Scope note (tightened per Round B4 review): `barrierF` refutes **naive single-point one-step
iteration** from `δ = 1` (treating `explicit_rate_drop_from_pace` as a constant modulus `K_mod`),
and does **NOT** satisfy the **full-modulus rule** actually used in
`collision_bound_via_single_sInf`
(`∀ η > 0, f (δ + η) ≤ K_mod η → f (δ - 1 / N(K_mod)) ≤ M(K_mod)`), since at `δ = 1/2` taking
`K_mod η = 2 / η` immediately contradicts `barrierF (1/2) = ⊤`. Extracting an explicit constant
from the full-modulus `sInf` open induction instead requires higher-order bar recursion /
Tao-style finitary metastability (or a `K_mod`-independent rate drop). -/
theorem open_induction_rate_barrier (Φ : ℝ → ℝ) (hΦ : ∀ C : ℝ, 0 ≤ C → Φ C ≤ 1 / (C + 2)) :
    barrierF 1 = ((4 : ℝ) : WithTop ℝ) ∧
    barrierF 0 = ⊤ ∧
    ∀ δ C : ℝ, 0 ≤ C → barrierF (δ + Φ C) ≤ (C : WithTop ℝ) →
      barrierF δ ≤ ((2 * C + 1 : ℝ) : WithTop ℝ) := by
  refine ⟨barrierF_one, barrierF_eq_top_of_le_half (by norm_num), ?_⟩
  intro δ C hC hle
  unfold barrierF at hle ⊢
  by_cases hdp : δ + Φ C ≤ 1 / 2
  · rw [ite_eq_left hdp] at hle
    exact (WithTop.coe_ne_top (top_le_iff.mp hle)).elim
  · rw [ite_eq_right hdp, WithTop.coe_le_coe] at hle
    have hpos : 0 < δ + Φ C - 1 / 2 := by linarith only [lt_of_not_ge hdp]
    have hgap : 2 ≤ C * (δ + Φ C - 1 / 2) := by
      have := (div_le_iff₀ hpos).mp hle
      linarith only [this]
    have hCpos : 0 < C := by
      by_contra! hz
      have h0 : C = 0 := le_antisymm hz hC
      rw [h0, zero_mul] at hgap; norm_num at hgap
    have hΦ_le : Φ C ≤ 1 / (C + 2) := hΦ C hC
    have hlb : 2 / C - 1 / (C + 2) ≤ δ - 1 / 2 := by
      have h1 : 2 / C ≤ δ + Φ C - 1 / 2 := (div_le_iff₀ hCpos).mpr (by linarith only [hgap])
      linarith only [h1, hΦ_le]
    have hd_lb : 2 / (2 * C + 1) ≤ δ - 1 / 2 := by
      have hfrac : 2 / (2 * C + 1) ≤ 2 / C - 1 / (C + 2) := by
        have h1 : 0 < 2 * C + 1 := by positivity
        have h2 : 0 < C + 2 := by positivity
        rw [div_sub_div _ _ hCpos.ne' h2.ne', le_div_iff₀ (mul_pos hCpos h2)]
        have : 2 * (C + 2) - C * 1 = C + 4 := by ring
        rw [this]
        have hmul : 2 * (C * (C + 2)) ≤ (C + 4) * (2 * C + 1) := by
          nlinarith only [hCpos]
        rw [div_mul_eq_mul_div, div_le_iff₀ h1]
        linarith only [hmul]
      exact hfrac.trans hlb
    have hd_pos : 0 < δ - 1 / 2 := lt_of_lt_of_le (by positivity) hd_lb
    rw [ite_eq_right (by linarith only [hd_pos] : ¬ δ ≤ 1 / 2), WithTop.coe_le_coe]
    rw [div_le_iff₀ hd_pos]
    have := (div_le_iff₀ (by positivity : 0 < 2 * C + 1)).mp hd_lb
    linarith only [this]

/-! ## Section 7: Tao-Style Finitary Metastability (Zero `sInf`, Zero Compactness) -/

/-- Recursive metastable horizon `n_0 = 0`, `n_{k+1} = max (n_k) (F n_k)`. -/
def metastableStep (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (metastableStep F k) (F (metastableStep F k))

@[simp] theorem metastableStep_zero (F : ℕ → ℕ) : metastableStep F 0 = 0 := rfl

theorem le_metastableStep_succ (F : ℕ → ℕ) (k : ℕ) :
    metastableStep F k ≤ metastableStep F (k + 1) := le_max_left _ _

theorem apply_le_metastableStep_succ (F : ℕ → ℕ) (k : ℕ) :
    F (metastableStep F k) ≤ metastableStep F (k + 1) := le_max_right _ _

theorem metastableStep_mono (F : ℕ → ℕ) : Monotone (metastableStep F) :=
  monotone_nat_of_le_succ (le_metastableStep_succ F)

/-- Helper: `noRateThreshold` is always strictly positive. -/
theorem noRateThreshold_pos (B : ℕ) (τ δ : ℝ) (K_mod : ℝ → ℝ) (D_fn : ℕ → ℝ → ℝ) :
    0 < noRateThreshold B τ δ K_mod D_fn := by
  cases hJ : jIters B τ δ with
  | zero => dsimp only [noRateThreshold]; rw [hJ]; exact ceilPos_pos _
  | succ j =>
    dsimp only [noRateThreshold]; rw [hJ]
    exact (ceilPos_pos _).trans_le ((le_max_right _ _).trans (le_max_right _ _))

/-- **Explicit Tao-Style Finitary Metastability for Antitone Sequences**:
for ANY growth function `F : ℕ → ℕ` and any nonnegative antitone sequence `δ : ℕ → ℝ` with
`δ 0 ≤ M0`, there exists `k < ceilPos (M0 / ε)` such that `δ` drops by `< ε` on the entire
finite interval `[metastableStep F k, F (metastableStep F k)]`. ZERO `sInf`, ZERO compactness,
ZERO `Filter.atTop`! -/
theorem explicit_finitary_metastability_of_antitone {M0 ε : ℝ} (_hM0 : 0 ≤ M0) (hε : 0 < ε)
    (F : ℕ → ℕ) {δ : ℕ → ℝ} (hanti : Antitone δ) (hnn : ∀ n, 0 ≤ δ n) (h0 : δ 0 ≤ M0) :
    ∃ k < ceilPos (M0 / ε),
      ∀ m, metastableStep F k ≤ m → m ≤ F (metastableStep F k) →
        δ (metastableStep F k) - δ m < ε := by
  set K := ceilPos (M0 / ε)
  by_contra! h
  have hstep : ∀ k ∈ range K,
      ε ≤ δ (metastableStep F k) - δ (metastableStep F (k + 1)) := by
    intro k hk
    obtain ⟨m, hm1, hm2, hdrop⟩ := h k (mem_range.mp hk)
    have hle : δ (metastableStep F (k + 1)) ≤ δ m :=
      hanti (hm2.trans (apply_le_metastableStep_succ F k))
    linarith only [hdrop, hle]
  have hsum := sum_le_sum hstep
  rw [sum_const, card_range, nsmul_eq_mul,
    sum_range_sub' (fun k => δ (metastableStep F k)) K] at hsum
  simp only [metastableStep_zero] at hsum
  have hlt : M0 / ε < (K : ℝ) := lt_ceilPos _
  have hprod : M0 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
  linarith only [hsum, h0, hnn (metastableStep F K), hprod]

/-- **Explicit Metastable Collision Dichotomy** (ZERO `sInf`, invokes `explicit_rate_drop_from_pace`
directly): for any antitone sequence of valid collision-bound rates `δ n` starting at
`δ 0 ≤ blockCeiling B` and any `F : ℕ → ℕ`, within `k < ceilPos (blockCeiling B / ε)` either
`δ n_k ≤ ε` (yielding an `ε`-rate bound directly) or `δ` stabilizes within `ε` across
`[n_k, F n_k]` while any `Pace` modulus yields an explicit `explicit_rate_drop_from_pace` step. -/
theorem explicit_metastable_collision_dichotomy {B : ℕ} {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (F : ℕ → ℕ) {δ C : ℕ → ℝ} (hanti : Antitone δ) (hnn : ∀ n, 0 ≤ δ n)
    (h0 : δ 0 ≤ blockCeiling B)
    (hbd : ∀ n, ExplicitCollisionBound (AdmissibleRow B) τ (δ n) (C n)) :
    ∃ k < ceilPos (blockCeiling B / ε),
      let n := metastableStep F k
      (δ n ≤ ε ∧ ExplicitCollisionBound (AdmissibleRow B) τ ε (C n)) ∨
        (ε < δ n ∧
          (∀ m, n ≤ m → m ≤ F n → δ n - δ m < ε) ∧
          ∀ K_mod : ℝ → ℝ, (∀ η, 0 < η → 0 ≤ K_mod η) →
            (∀ η, 0 < η → Covers B (blockTarget τ (δ n)) η (K_mod η)) →
            let N := noRateThreshold B τ (δ n) K_mod (uniformNoiseConst B (δ n) K_mod)
            ExplicitCollisionBound (AdmissibleRow B) τ (δ n - 1 / (N : ℝ))
              (blockCeiling B * (N : ℝ) + 1)) := by
  obtain ⟨k, hk, hmeta⟩ := explicit_finitary_metastability_of_antitone
    (blockCeiling_nonneg B) hε F hanti hnn h0
  refine ⟨k, hk, ?_⟩
  set n := metastableStep F k
  by_cases hle : δ n ≤ ε
  · exact Or.inl ⟨hle, explicit_collisionBound_weaken (hbd n) hle⟩
  · have hpos : 0 < δ n := hε.trans (lt_of_not_ge hle)
    refine Or.inr ⟨lt_of_not_ge hle, hmeta, ?_⟩
    intro K_mod hK_nn hcov
    exact explicit_rate_drop_from_pace hτ hpos K_mod hK_nn hcov

/-- One constructive rate-drop step induced by `explicit_rate_drop_from_pace`. -/
noncomputable def rateStep (B : ℕ) (τ : ℝ) (K_mod : ℝ → ℝ → ℝ) (δ : ℝ) : ℝ :=
  if 0 < δ then
    max 0 (δ - 1 / (noRateThreshold B τ δ (K_mod δ) (uniformNoiseConst B δ (K_mod δ)) : ℝ))
  else 0

/-- Iterated rate sequence starting at `blockCeiling B` (ZERO `sInf`). -/
noncomputable def iterRate (B : ℕ) (τ : ℝ) (K_mod : ℝ → ℝ → ℝ) : ℕ → ℝ
  | 0 => blockCeiling B
  | k + 1 => rateStep B τ K_mod (iterRate B τ K_mod k)

/-- Companion explicit constant sequence matching `iterRate`. -/
noncomputable def iterConst (B : ℕ) (τ : ℝ) (K_mod : ℝ → ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let δ := iterRate B τ K_mod k
    if 0 < δ then
      blockCeiling B *
        (noRateThreshold B τ δ (K_mod δ) (uniformNoiseConst B δ (K_mod δ)) : ℝ) + 1
    else iterConst B τ K_mod k

theorem iterRate_nonneg (B : ℕ) (τ : ℝ) (K_mod : ℝ → ℝ → ℝ) (k : ℕ) :
    0 ≤ iterRate B τ K_mod k := by
  cases k with
  | zero => exact blockCeiling_nonneg B
  | succ k =>
    unfold iterRate rateStep
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem iterRate_succ_le (B : ℕ) (τ : ℝ) (K_mod : ℝ → ℝ → ℝ) (k : ℕ) :
    iterRate B τ K_mod (k + 1) ≤ iterRate B τ K_mod k := by
  change rateStep B τ K_mod (iterRate B τ K_mod k) ≤ iterRate B τ K_mod k
  unfold rateStep
  split_ifs with hpos
  · refine max_le hpos.le ?_
    have hinv : (0 : ℝ) ≤ 1 / (noRateThreshold B τ (iterRate B τ K_mod k)
        (K_mod (iterRate B τ K_mod k))
        (uniformNoiseConst B (iterRate B τ K_mod k) (K_mod (iterRate B τ K_mod k))) : ℝ) := by
      positivity
    linarith only [hinv]
  · exact le_of_eq (le_antisymm (iterRate_nonneg B τ K_mod k) (le_of_not_gt hpos))

theorem iterRate_antitone (B : ℕ) (τ : ℝ) (K_mod : ℝ → ℝ → ℝ) :
    Antitone (iterRate B τ K_mod) :=
  antitone_nat_of_succ_le (iterRate_succ_le B τ K_mod)

theorem iterRate_collisionBound {B : ℕ} {τ : ℝ} (hτ : 0 < τ) (K_mod : ℝ → ℝ → ℝ)
    (hK_nn : ∀ k η, 0 < iterRate B τ K_mod k → 0 < η → 0 ≤ K_mod (iterRate B τ K_mod k) η)
    (hcov : ∀ k η, 0 < iterRate B τ K_mod k → 0 < η →
      Covers B (blockTarget τ (iterRate B τ K_mod k)) η (K_mod (iterRate B τ K_mod k) η))
    (k : ℕ) :
    ExplicitCollisionBound (AdmissibleRow B) τ (iterRate B τ K_mod k)
      (iterConst B τ K_mod k) := by
  induction k with
  | zero =>
    exact explicit_collisionBound_init hτ.le (blockCeiling_nonneg B)
      (fun _ hp => collisionEnergy_le_blockCeiling_of_admissible hp)
  | succ k ih =>
    set δ := iterRate B τ K_mod k
    by_cases hpos : 0 < δ
    · have hdrop := explicit_rate_drop_from_pace hτ hpos (K_mod δ)
        (fun η hη => hK_nn k η hpos hη) (fun η hη => hcov k η hpos hη)
      set N := noRateThreshold B τ δ (K_mod δ) (uniformNoiseConst B δ (K_mod δ))
      have heq_r : iterRate B τ K_mod (k + 1) = max 0 (δ - 1 / (N : ℝ)) := by
        change rateStep B τ K_mod δ = _; unfold rateStep; rw [ite_eq_left hpos]
      have heq_c : iterConst B τ K_mod (k + 1) = blockCeiling B * (N : ℝ) + 1 := by
        unfold iterConst; rw [ite_eq_left hpos]
      rw [heq_r, heq_c]
      exact explicit_collisionBound_weaken hdrop (le_max_right _ _)
    · have h0 : δ = 0 := le_antisymm (le_of_not_gt hpos) (iterRate_nonneg B τ K_mod k)
      have heq_r : iterRate B τ K_mod (k + 1) = 0 := by
        change rateStep B τ K_mod δ = _; unfold rateStep; rw [ite_eq_right hpos]
      have heq_c : iterConst B τ K_mod (k + 1) = iterConst B τ K_mod k := by
        change (if 0 < δ then _ else iterConst B τ K_mod k) = iterConst B τ K_mod k
        rw [ite_eq_right hpos]
      rw [heq_r, heq_c, ← h0]; exact ih

/-- **Crown-Jewel Zero-`sInf` Tao Finitary Metastability Theorem**:
directly iterates `explicit_rate_drop_from_pace` (wired through `ExplicitUniform` and
`ExplicitRigid.explicit_uniform_rigid`) with ZERO `sInf`, ZERO compactness, and ZERO
`Filter.atTop`. For any `F : ℕ → ℕ` and `ε > 0`, within `k < ceilPos (blockCeiling B / ε)`
the metastable index `n = metastableStep F k` achieves a verified collision bound at rate `δn`
and either reaches `δn ≤ ε` or stabilizes within `ε` across `[n, F n]` (forcing
`noRateThreshold > 1 / ε` whenever `n + 1 ≤ F n` and `iterRate (n + 1) > 0`). -/
theorem explicit_metastable_rateStep_stabilization {B : ℕ} {τ ε : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (F : ℕ → ℕ) (K_mod : ℝ → ℝ → ℝ)
    (hK_nn : ∀ k η, 0 < iterRate B τ K_mod k → 0 < η → 0 ≤ K_mod (iterRate B τ K_mod k) η)
    (hcov : ∀ k η, 0 < iterRate B τ K_mod k → 0 < η →
      Covers B (blockTarget τ (iterRate B τ K_mod k)) η (K_mod (iterRate B τ K_mod k) η)) :
    ∃ k < ceilPos (blockCeiling B / ε),
      let n := metastableStep F k
      let δn := iterRate B τ K_mod n
      ExplicitCollisionBound (AdmissibleRow B) τ δn (iterConst B τ K_mod n) ∧
        (δn ≤ ε ∧ ExplicitCollisionBound (AdmissibleRow B) τ ε (iterConst B τ K_mod n) ∨
          ε < δn ∧
            (∀ m, n ≤ m → m ≤ F n → δn - iterRate B τ K_mod m < ε) ∧
            (n + 1 ≤ F n → 0 < iterRate B τ K_mod (n + 1) →
              1 / ε < (noRateThreshold B τ δn (K_mod δn)
                (uniformNoiseConst B δn (K_mod δn)) : ℝ))) := by
  have hanti := iterRate_antitone B τ K_mod
  have hnn := iterRate_nonneg B τ K_mod
  obtain ⟨k, hk, hmeta⟩ := explicit_finitary_metastability_of_antitone
    (blockCeiling_nonneg B) hε F hanti hnn le_rfl
  set n := metastableStep F k
  set δn := iterRate B τ K_mod n
  have hbd := iterRate_collisionBound hτ K_mod hK_nn hcov n
  refine ⟨k, hk, hbd, ?_⟩
  by_cases hle : δn ≤ ε
  · exact Or.inl ⟨hle, explicit_collisionBound_weaken hbd hle⟩
  · have hgt : ε < δn := lt_of_not_ge hle
    have hpos : 0 < δn := hε.trans hgt
    refine Or.inr ⟨hgt, hmeta, ?_⟩
    intro hF hnext
    have hdrop := hmeta (n + 1) (Nat.le_succ n) hF
    set N := noRateThreshold B τ δn (K_mod δn) (uniformNoiseConst B δn (K_mod δn))
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (noRateThreshold_pos ..)
    have hstep_eq : iterRate B τ K_mod (n + 1) = max 0 (δn - 1 / (N : ℝ)) := by
      change rateStep B τ K_mod δn = _; unfold rateStep; rw [ite_eq_left hpos]
    have hsub_pos : 0 < δn - 1 / (N : ℝ) := by
      rw [hstep_eq] at hnext
      exact lt_of_le_of_ne (by
        by_contra! hneg
        rw [max_eq_left hneg.le] at hnext; exact hnext.false) fun h0 => by
        rw [← h0, max_self] at hnext; exact hnext.false
    have hinv_lt : 1 / (N : ℝ) < ε := by
      rw [hstep_eq, max_eq_right hsub_pos.le] at hdrop
      linarith only [hdrop]
    have hmul := (div_lt_iff₀ hN_pos).mp hinv_lt
    exact (div_lt_iff₀ hε).mpr (by linarith only [hmul])

end CollatzLab.ExplicitNoRate
