/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-!
# Euler, E510: the height at which a column gives way under its own weight (§§ 30 and 37, p. 191)

Leonhard Euler, « De altitudine columnarum sub proprio pondere corruentium », Acta academiae
scientiarum imperialis Petropolitanae 1778: I (1780), pp. 163–193.

**What the page states.** The number `t`, on which the greatest height depends, is a root of
`P + PQ′ − QP′ = 0`, where `P`, `P′`, `Q`, `Q′` are four series in `t`. Trials lead to `t = 200`
nearly.

**What this file proves.** The equation has a root between `18` and `19` (`page_191`). The height
goes with the cube root of `t`, and the column gives way at the least root.

The least root lies between `18,56` and `18,58` (`least_root`): Euler's `200` is more than ten
times too great, and there is nothing below.

**Already known.** Y. G. Panovko and I. I. Gubanova, *Stability and Oscillations of Elastic
Systems*, 1965, ch. I, § 1, « Euler's Error »; the right value was found by A. N. Dinnik (both as
cited in the transcription).
-/

open Real

namespace Euler.E510

/-- A series whose first term is `c`, each other term being the one before it times `−t·r k`. -/
noncomputable def S (c : ℝ) (r : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, c * (-t) ^ k * ∏ i ∈ Finset.range k, r i

theorem prod_le {r : ℕ → ℝ} (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, 1 ≤ i → r i ≤ 1 / 38) (k : ℕ) :
    ∏ i ∈ Finset.range (k + 6), r i ≤ (∏ i ∈ Finset.range 6, r i) * (1 / 38) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 6 = k + 6 + 1 by ring, Finset.prod_range_succ, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (h1 _ (by omega)) (h0 _)
      (mul_nonneg (Finset.prod_nonneg fun i _ ↦ h0 i) (by positivity))

theorem term_le {c : ℝ} {r : ℕ → ℝ} (hc : 0 ≤ c) (h0 : ∀ i, 0 ≤ r i)
    (h1 : ∀ i, 1 ≤ i → r i ≤ 1 / 38) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19) :
    ‖c * (-t) ^ (k + 6) * ∏ i ∈ Finset.range (k + 6), r i‖ ≤
      c * 19 ^ 6 * (∏ i ∈ Finset.range 6, r i) * (1 / 2) ^ k := by
  have p : 0 ≤ ∏ i ∈ Finset.range (k + 6), r i := Finset.prod_nonneg fun i _ ↦ h0 i
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_of_nonneg hc, norm_of_nonneg p,
    norm_of_nonneg ht.1]
  calc c * t ^ (k + 6) * ∏ i ∈ Finset.range (k + 6), r i
      ≤ c * 19 ^ (k + 6) * ((∏ i ∈ Finset.range 6, r i) * (1 / 38) ^ k) := by
        refine mul_le_mul ?_ (prod_le h0 h1 k) p (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) hc
    _ = c * 19 ^ 6 * (∏ i ∈ Finset.range 6, r i) * (19 * (1 / 38)) ^ k := by
        rw [mul_pow, pow_add]; ring
    _ = _ := by norm_num

theorem S_eq {c : ℝ} {r : ℕ → ℝ} (hc : 0 ≤ c) (h0 : ∀ i, 0 ≤ r i)
    (h1 : ∀ i, 1 ≤ i → r i ≤ 1 / 38) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19) :
    S c r t = (∑ k ∈ Finset.range 6, c * (-t) ^ k * ∏ i ∈ Finset.range k, r i) +
      ∑' k : ℕ, c * (-t) ^ (k + 6) * ∏ i ∈ Finset.range (k + 6), r i := by
  have s : Summable fun k : ℕ ↦ c * (-t) ^ (k + 6) * ∏ i ∈ Finset.range (k + 6), r i :=
    .of_norm_bounded (summable_geometric_two.mul_left _) fun k ↦ term_le hc h0 h1 k ht
  exact (Summable.sum_add_tsum_nat_add 6
    ((summable_nat_add_iff (f := fun k ↦ c * (-t) ^ k * ∏ i ∈ Finset.range k, r i) 6).1 s)).symm

/-- What is left out after six terms. -/
theorem S_near {c : ℝ} {r : ℕ → ℝ} (hc : 0 ≤ c) (h0 : ∀ i, 0 ≤ r i)
    (h1 : ∀ i, 1 ≤ i → r i ≤ 1 / 38) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19) :
    |S c r t - ∑ k ∈ Finset.range 6, c * (-t) ^ k * ∏ i ∈ Finset.range k, r i| ≤
      c * 19 ^ 6 * (∏ i ∈ Finset.range 6, r i) * 2 := by
  rw [S_eq hc h0 h1 ht, add_sub_cancel_left]
  exact tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) fun k ↦ term_le hc h0 h1 k ht

theorem lo {c x : ℝ} {r : ℕ → ℝ} (hc : 0 ≤ c) (h0 : ∀ i, 0 ≤ r i)
    (h1 : ∀ i, 1 ≤ i → r i ≤ 1 / 38) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19)
    (h : x ≤ (∑ k ∈ Finset.range 6, c * (-t) ^ k * ∏ i ∈ Finset.range k, r i) -
      c * 19 ^ 6 * (∏ i ∈ Finset.range 6, r i) * 2) : x ≤ S c r t := by
  linarith [(abs_le.1 (S_near hc h0 h1 ht)).1]

theorem hi {c x : ℝ} {r : ℕ → ℝ} (hc : 0 ≤ c) (h0 : ∀ i, 0 ≤ r i)
    (h1 : ∀ i, 1 ≤ i → r i ≤ 1 / 38) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19)
    (h : (∑ k ∈ Finset.range 6, c * (-t) ^ k * ∏ i ∈ Finset.range k, r i) +
      c * 19 ^ 6 * (∏ i ∈ Finset.range 6, r i) * 2 ≤ x) : S c r t ≤ x := by
  linarith [(abs_le.1 (S_near hc h0 h1 ht)).2]

theorem S_cont {c : ℝ} {r : ℕ → ℝ} (hc : 0 ≤ c) (h0 : ∀ i, 0 ≤ r i)
    (h1 : ∀ i, 1 ≤ i → r i ≤ 1 / 38) : ContinuousOn (S c r) (Set.Icc 0 19) := by
  refine ContinuousOn.congr ?_ fun t ht ↦ S_eq hc h0 h1 ht
  refine ContinuousOn.add (by fun_prop) ?_
  exact continuousOn_tsum (fun k ↦ by fun_prop) (summable_geometric_two.mul_left _)
    fun k t ht ↦ term_le hc h0 h1 k ht

/-- `P = 1 − t/(2·3·4) + 1·4·t²/(2⋯7) − …` -/
noncomputable def P : ℝ → ℝ := S 1 fun k ↦ (3 * k + 1) / ((3 * k + 2) * (3 * k + 3) * (3 * k + 4))

/-- `P′ = 1/2 − t/(2⋯5) + 1·4·t²/(2⋯8) − …` -/
noncomputable def P' : ℝ → ℝ :=
  S (1 / 2) fun k ↦ (3 * k + 1) / ((3 * k + 3) * (3 * k + 4) * (3 * k + 5))

/-- `Q = t/(2·3) − 1·3·t²/(2⋯6) + 1·3·6·t³/(2⋯9) − …` -/
noncomputable def Q (t : ℝ) : ℝ :=
  t * S (1 / 6) (fun k ↦ (3 * k + 3) / ((3 * k + 4) * (3 * k + 5) * (3 * k + 6))) t

/-- `Q′ = t/(2·3·4) − 1·3·t²/(2⋯7) + 1·3·6·t³/(2⋯10) − …` -/
noncomputable def Q' (t : ℝ) : ℝ :=
  t * S (1 / 24) (fun k ↦ (3 * k + 3) / ((3 * k + 5) * (3 * k + 6) * (3 * k + 7))) t

theorem ratio {p q r s : ℕ} (hq : p + 1 ≤ q) (hr : 3 ≤ r) (hs : 4 ≤ s) (k : ℕ)
    (hk : 1 ≤ k) : ((3 * k + p : ℝ)) / ((3 * k + q) * (3 * k + r) * (3 * k + s)) ≤ 1 / 38 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have q1 : (p : ℝ) + 1 ≤ q := by exact_mod_cast hq
  have r1 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have s1 : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have h : (3 * k + p : ℝ) * 6 * 7 ≤ (3 * k + q) * (3 * k + r) * (3 * k + s) := by
    gcongr <;> linarith
  have : (0 : ℝ) ≤ p := p.cast_nonneg
  linarith

/-- **§§ 30 and 37, p. 191**: a root far below `200`. -/
@[euler "E510, 191"]
theorem page_191 : ∃ t ∈ Set.Ioo (18 : ℝ) 19, P t + P t * Q' t - Q t * P' t = 0 := by
  have pP := fun k hk ↦ ratio (p := 1) (q := 2) (r := 3) (s := 4) (by norm_num)
    (by norm_num) (by norm_num) k hk
  have pP' := fun k hk ↦ ratio (p := 1) (q := 3) (r := 4) (s := 5) (by norm_num)
    (by norm_num) (by norm_num) k hk
  have pQ := fun k hk ↦ ratio (p := 3) (q := 4) (r := 5) (s := 6) (by norm_num)
    (by norm_num) (by norm_num) k hk
  have pQ' := fun k hk ↦ ratio (p := 3) (q := 5) (r := 6) (s := 7) (by norm_num)
    (by norm_num) (by norm_num) k hk
  push_cast at pP pP' pQ pQ'
  have cP := S_cont (c := 1) zero_le_one (fun k ↦ by positivity) pP
  have cP' := S_cont (c := 1 / 2) (by norm_num) (fun k ↦ by positivity) pP'
  have cQ := continuousOn_id.mul (S_cont (c := 1 / 6) (by norm_num) (fun k ↦ by positivity) pQ)
  have cQ' := continuousOn_id.mul (S_cont (c := 1 / 24) (by norm_num) (fun k ↦ by positivity) pQ')
  have c : ContinuousOn (fun t ↦ P t + P t * Q' t - Q t * P' t) (Set.Icc 18 19) :=
    ((cP.add (cP.mul cQ')).sub (cQ.mul cP')).mono (Set.Icc_subset_Icc_left (by norm_num))
  have m18 : (18 : ℝ) ∈ Set.Icc (0 : ℝ) 19 := by constructor <;> norm_num
  have m19 : (19 : ℝ) ∈ Set.Icc (0 : ℝ) 19 := by constructor <;> norm_num
  have a1 : 0.4664 ≤ S (1)
      (fun k ↦ (3 * k + 1) / ((3 * k + 2) * (3 * k + 3) * (3 * k + 4))) 18 :=
    lo (by norm_num) (fun k ↦ by positivity) pP m18
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have a2 : S (1 / 2)
      (fun k ↦ (3 * k + 1) / ((3 * k + 3) * (3 * k + 4) * (3 * k + 5))) 18 ≤ 0.37838 :=
    hi (by norm_num) (fun k ↦ by positivity) pP' m18
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have a3 : S (1 / 6)
      (fun k ↦ (3 * k + 3) / ((3 * k + 4) * (3 * k + 5) * (3 * k + 6))) 18 ≤ 0.10592 :=
    hi (by norm_num) (fun k ↦ by positivity) pQ m18
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have a4 : 0.03241 ≤ S (1 / 24)
      (fun k ↦ (3 * k + 3) / ((3 * k + 5) * (3 * k + 6) * (3 * k + 7))) 18 :=
    lo (by norm_num) (fun k ↦ by positivity) pQ' m18
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have p18 : 0.3 ≤ S (1 / 2)
      (fun k ↦ (3 * k + 1) / ((3 * k + 3) * (3 * k + 4) * (3 * k + 5))) 18 :=
    lo (by norm_num) (fun k ↦ by positivity) pP' m18
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have q19 : 0.02 ≤ S (1 / 24)
      (fun k ↦ (3 * k + 3) / ((3 * k + 5) * (3 * k + 6) * (3 * k + 7))) 19 :=
    lo (by norm_num) (fun k ↦ by positivity) pQ' m19
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have b1 : S (1)
      (fun k ↦ (3 * k + 1) / ((3 * k + 2) * (3 * k + 3) * (3 * k + 4))) 19 ≤ 0.4475 :=
    hi (by norm_num) (fun k ↦ by positivity) pP m19
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have b2 : 0.37305 ≤ S (1 / 2)
      (fun k ↦ (3 * k + 1) / ((3 * k + 3) * (3 * k + 4) * (3 * k + 5))) 19 :=
    lo (by norm_num) (fun k ↦ by positivity) pP' m19
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have b3 : 0.10326 ≤ S (1 / 6)
      (fun k ↦ (3 * k + 3) / ((3 * k + 4) * (3 * k + 5) * (3 * k + 6))) 19 :=
    lo (by norm_num) (fun k ↦ by positivity) pQ m19
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have b4 : S (1 / 24)
      (fun k ↦ (3 * k + 3) / ((3 * k + 5) * (3 * k + 6) * (3 * k + 7))) 19 ≤ 0.03199 :=
    hi (by norm_num) (fun k ↦ by positivity) pQ' m19
      (by norm_num [Finset.sum_range_succ, Finset.prod_range_succ])
  have z18 : 0 < P 18 + P 18 * Q' 18 - Q 18 * P' 18 := by
    unfold P P' Q Q'
    have e1 := mul_le_mul a1 a4 (by norm_num) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left a2 (show (0 : ℝ) ≤ 0.10592 by norm_num)
    have e3 := mul_le_mul_of_nonneg_right a3 (le_trans (by norm_num) p18)
    linarith
  have z19 : P 19 + P 19 * Q' 19 - Q 19 * P' 19 < 0 := by
    unfold P P' Q Q'
    have e1 := mul_le_mul_of_nonneg_left b4 (show (0 : ℝ) ≤ 0.4475 by norm_num)
    have e3 := mul_le_mul_of_nonneg_right b1 (le_trans (by norm_num) q19)
    have e2 := mul_le_mul b3 b2 (by norm_num) (by linarith)
    linarith
  obtain ⟨t, ht, e⟩ := intermediate_value_Ioo' (by norm_num : (18 : ℝ) ≤ 19) c ⟨z19, z18⟩
  exact ⟨t, ht, e⟩

/-- The left side of the equation of § 30. -/
noncomputable def F (t : ℝ) : ℝ := P t + P t * Q' t - Q t * P' t

theorem near_P {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19) :
    |S 1 (fun k ↦
      (3 * k + 1) / ((3 * k + 2) * (3 * k + 3) * (3 * k + 4))) t -
      (1 - 1 / 24 * t + 1 / 1260 * t ^ 2 -
        1 / 129600 * t ^ 3 + 1 / 22239360 * t ^ 4 - 1 / 5748019200 * t ^ 5)| ≤ 46 / 1000000 := by
  have h := fun k hk ↦ ratio (p := 1) (q := 2) (r := 3) (s := 4) (by norm_num) (by norm_num)
    (by norm_num) k hk
  push_cast at h
  have := S_near (c := 1) (by norm_num) (fun k ↦ by positivity) h ht
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ] at this ⊢
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem near_P1 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19) :
    |S (1 / 2) (fun k ↦
      (3 * k + 1) / ((3 * k + 3) * (3 * k + 4) * (3 * k + 5))) t -
      (1 / 2 - 1 / 120 * t + 1 / 10080 * t ^ 2 -
        1 / 1425600 * t ^ 3 + 1 / 311351040 * t ^ 4 -
        1 / 97716326400 * t ^ 5)| ≤ 23 / 10000000 := by
  have h := fun k hk ↦ ratio (p := 1) (q := 3) (r := 4) (s := 5) (by norm_num) (by norm_num)
    (by norm_num) k hk
  push_cast at h
  have := S_near (c := 1 / 2) (by norm_num) (fun k ↦ by positivity) h ht
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ] at this ⊢
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem near_Q {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19) :
    |S (1 / 6) (fun k ↦
      (3 * k + 3) / ((3 * k + 4) * (3 * k + 5) * (3 * k + 6))) t -
      (1 / 6 - 1 / 240 * t + 1 / 20160 * t ^ 2 -
        1 / 2956800 * t ^ 3 + 1 / 672672000 * t ^ 4 - 1 / 219560140800 * t ^ 5)| ≤ 1 / 1000000 := by
  have h := fun k hk ↦ ratio (p := 3) (q := 4) (r := 5) (s := 6) (by norm_num) (by norm_num)
    (by norm_num) k hk
  push_cast at h
  have := S_near (c := 1 / 6) (by norm_num) (fun k ↦ by positivity) h ht
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ] at this ⊢
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem near_Q1 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 19) :
    |S (1 / 24) (fun k ↦
      (3 * k + 3) / ((3 * k + 5) * (3 * k + 6) * (3 * k + 7))) t -
      (1 / 24 - 1 / 1680 * t + 1 / 201600 * t ^ 2 -
        1 / 38438400 * t ^ 3 + 1 / 10762752000 * t ^ 4 -
        1 / 4171642675200 * t ^ 5)| ≤ 1 / 10000000 := by
  have h := fun k hk ↦ ratio (p := 3) (q := 5) (r := 6) (s := 7) (by norm_num) (by norm_num)
    (by norm_num) k hk
  push_cast at h
  have := S_near (c := 1 / 24) (by norm_num) (fun k ↦ by positivity) h ht
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ] at this ⊢
  rw [abs_le] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem F_cont : ContinuousOn F (Set.Icc 0 19) := by
  have pP := fun k hk ↦ ratio (p := 1) (q := 2) (r := 3) (s := 4) (by norm_num)
    (by norm_num) (by norm_num) k hk
  have pP' := fun k hk ↦ ratio (p := 1) (q := 3) (r := 4) (s := 5) (by norm_num)
    (by norm_num) (by norm_num) k hk
  have pQ := fun k hk ↦ ratio (p := 3) (q := 4) (r := 5) (s := 6) (by norm_num)
    (by norm_num) (by norm_num) k hk
  have pQ' := fun k hk ↦ ratio (p := 3) (q := 5) (r := 6) (s := 7) (by norm_num)
    (by norm_num) (by norm_num) k hk
  push_cast at pP pP' pQ pQ'
  have cP := S_cont (c := 1) zero_le_one (fun k ↦ by positivity) pP
  have cP' := S_cont (c := 1 / 2) (by norm_num) (fun k ↦ by positivity) pP'
  have cQ := continuousOn_id.mul (S_cont (c := 1 / 6) (by norm_num) (fun k ↦ by positivity) pQ)
  have cQ' := continuousOn_id.mul (S_cont (c := 1 / 24) (by norm_num) (fun k ↦ by positivity) pQ')
  exact (cP.add (cP.mul cQ')).sub (cQ.mul cP')

theorem F_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 18.56) : 0 < F t := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 19 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨pl, pu⟩ := abs_le.1 (near_P ht')
  obtain ⟨p1l, p1u⟩ := abs_le.1 (near_P1 ht')
  obtain ⟨ql, qu⟩ := abs_le.1 (near_Q ht')
  obtain ⟨q1l, q1u⟩ := abs_le.1 (near_Q1 ht')
  unfold F P P' Q Q'
  generalize S 1 (fun k ↦
    (3 * k + 1) / ((3 * k + 2) * (3 * k + 3) * (3 * k + 4))) t = p at *
  generalize S (1 / 2) (fun k ↦
    (3 * k + 1) / ((3 * k + 3) * (3 * k + 4) * (3 * k + 5))) t = p1 at *
  generalize S (1 / 6) (fun k ↦
    (3 * k + 3) / ((3 * k + 4) * (3 * k + 5) * (3 * k + 6))) t = q at *
  generalize S (1 / 24) (fun k ↦
    (3 * k + 3) / ((3 * k + 5) * (3 * k + 6) * (3 * k + 7))) t = q1 at *
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ t = 18.56 - s := ⟨18.56 - t, by linarith [ht.2], by ring⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 1 - 1 / 24 * (18.56 - s) + 1 / 1260 * (18.56 - s) ^ 2 -
      1 / 129600 * (18.56 - s) ^ 3 + 1 / 22239360 * (18.56 - s) ^ 4 -
      1 / 5748019200 * (18.56 - s) ^ 5 - 46 / 1000000 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 1 / 24 - 1 / 1680 * (18.56 - s) + 1 / 201600 * (18.56 - s) ^ 2 -
      1 / 38438400 * (18.56 - s) ^ 3 + 1 / 10762752000 * (18.56 - s) ^ 4 -
      1 / 4171642675200 * (18.56 - s) ^ 5 - 1 / 10000000 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 / 6 - 1 / 240 * (18.56 - s) + 1 / 20160 * (18.56 - s) ^ 2 -
      1 / 2956800 * (18.56 - s) ^ 3 + 1 / 672672000 * (18.56 - s) ^ 4 -
      1 / 219560140800 * (18.56 - s) ^ 5 + 1 / 1000000 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 1 / 2 - 1 / 120 * (18.56 - s) + 1 / 10080 * (18.56 - s) ^ 2 -
      1 / 1425600 * (18.56 - s) ^ 3 + 1 / 311351040 * (18.56 - s) ^ 4 -
      1 / 97716326400 * (18.56 - s) ^ 5 + 23 / 10000000 := ⟨_, rfl⟩
  have a0 : 0 < A := by
    rw [hA]
    ring_nf
    positivity
  have b0 : 0 < B := by
    rw [hB]
    ring_nf
    positivity
  have c0 : 0 < C := by
    rw [hC]
    ring_nf
    positivity
  have d0 : 0 < D - 2 * (23 / 10000000) := by
    rw [hD]
    ring_nf
    positivity
  have key : 0 < A + A * ((18.56 - s) * B) - (18.56 - s) * C * D := by
    rw [hA, hB, hC, hD]
    ring_nf
    positivity
  have h1 : A * B ≤ p * q1 := mul_le_mul (by linarith) (by linarith) b0.le (by linarith)
  have h2 : q * p1 ≤ C * D := mul_le_mul (by linarith) (by linarith) (by linarith) c0.le
  have h3 := mul_le_mul_of_nonneg_left h1 ht.1
  have h4 := mul_le_mul_of_nonneg_left h2 ht.1
  linarith

theorem F_neg : F 18.58 < 0 := by
  have ht' : (18.58 : ℝ) ∈ Set.Icc (0 : ℝ) 19 := by constructor <;> norm_num
  obtain ⟨pl, pu⟩ := abs_le.1 (near_P ht')
  obtain ⟨p1l, p1u⟩ := abs_le.1 (near_P1 ht')
  obtain ⟨ql, qu⟩ := abs_le.1 (near_Q ht')
  obtain ⟨q1l, q1u⟩ := abs_le.1 (near_Q1 ht')
  unfold F P P' Q Q'
  generalize S 1 (fun k ↦
    (3 * k + 1) / ((3 * k + 2) * (3 * k + 3) * (3 * k + 4))) 18.58 = p at *
  generalize S (1 / 2) (fun k ↦
    (3 * k + 1) / ((3 * k + 3) * (3 * k + 4) * (3 * k + 5))) 18.58 = p1 at *
  generalize S (1 / 6) (fun k ↦
    (3 * k + 3) / ((3 * k + 4) * (3 * k + 5) * (3 * k + 6))) 18.58 = q at *
  generalize S (1 / 24) (fun k ↦
    (3 * k + 3) / ((3 * k + 5) * (3 * k + 6) * (3 * k + 7))) 18.58 = q1 at *
  norm_num at pl pu p1l p1u ql qu q1l q1u ⊢
  have h1 : p * q1 ≤ 0.45535 * 0.0321635 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  have h2 : 0.10437 * 0.37527 ≤ q * p1 :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

/-- **§§ 30 and 37, p. 191**, put right: the least root of the equation. -/
@[euler "E510, 191"]
theorem least_root : ∃ t ∈ Set.Ioo (18.56 : ℝ) 18.58, IsLeast {t : ℝ | 0 ≤ t ∧ F t = 0} t := by
  have pos : ∀ t ∈ Set.Icc (0 : ℝ) 18.56, 0 < F t := fun t ht ↦ F_pos ht
  have c : ContinuousOn F (Set.Icc 18.56 18.58) := F_cont.mono fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc' (by norm_num : (18.56 : ℝ) ≤ 18.58) c
    ⟨F_neg.le, (pos 18.56 ⟨by norm_num, le_rfl⟩).le⟩
  have hc : IsCompact (Set.Icc (18.56 : ℝ) 18.58 ∩ F ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset (c.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) Set.inter_subset_left
  obtain ⟨t, ⟨ht, h0⟩, hl⟩ := hc.exists_isLeast ⟨u, hu, e⟩
  have h0' : F t = 0 := h0
  refine ⟨t, ⟨ht.1.lt_of_ne fun h ↦ ?_, ht.2.lt_of_ne fun h ↦ ?_⟩, ⟨by linarith [ht.1], h0'⟩, ?_⟩
  · exact (pos t ⟨by linarith [ht.1], h.ge⟩).ne' h0'
  · rw [h] at h0'
    exact F_neg.ne h0'
  · rintro s ⟨hs, hs0⟩
    by_contra hlt
    rcases le_or_gt s 18.56 with h | h
    · exact (pos s ⟨hs, h⟩).ne' hs0
    · exact hlt (hl ⟨⟨h.le, by linarith [ht.2]⟩, hs0⟩)

end Euler.E510
