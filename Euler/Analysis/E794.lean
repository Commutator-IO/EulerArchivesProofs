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
# Euler, E794: the sums of powers divided by the products of differences (pp. 152–155)

Leonhard Euler, « Theorema arithmeticum ejusque demonstratio », Commentationes arithmeticae 2
(1849), pp. 588–592; Opera postuma 1 (1862), pp. 152–156, the pages cited here.

**What the pages state.** For `m` unequal numbers, let each `n`-th power be divided by the product
of the differences of its root from all the others. P. 153: the sum of these fractions is `0` if
`n < m − 1`. P. 155: it is `1` if `n = m − 1`, and the sum of the numbers if `n = m`.

**What this file proves.** The three statements, for numbers of any field (`page_153`,
`page_155_one`, `page_155_sum`), and the examples with `3, 8, 12, 15, 17, 18` (`example_153`,
`example_155`).

For `n ≥ m`, Euler's law: with `P, Q, R, …` the sums of the numbers, of their products by two, by
three, …, the sums for the exponents `m − 1, m, m + 1, …` are `1, 𝔄, 𝔅, …` with `𝔄 = P`,
`𝔅 = 𝔄P − Q`, `ℭ = 𝔅P − 𝔄Q + R`, … (`page_155_law`), and the first rows of his table
(`page_155_table`).

**Limits.** The second form of the law, by the sums of the powers (pp. 155–156), is not proved
here.
-/

namespace Euler.E794

open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F] (s : Finset F)

/-- **p. 153**: the more general theorem. -/
@[euler "E794, 153"]
theorem page_153 {n : ℕ} (hn : n + 1 < #s) : ∑ a ∈ s, a ^ n / ∏ b ∈ s.erase a, (a - b) = 0 := by
  have h := Lagrange.coeff_eq_sum (s := s) (v := id) Function.injective_id.injOn
    (P := (X ^ n : F[X])) (by rw [degree_X_pow]; exact_mod_cast (by omega : n < #s))
  simp only [eval_pow, eval_X, id, coeff_X_pow] at h
  rw [← h, ite_eq_right (by omega)]

/-- **p. 155**: the exponent less by one than the number of the numbers. -/
@[euler "E794, 155"]
theorem page_155_one {n : ℕ} (hn : n + 1 = #s) :
    ∑ a ∈ s, a ^ n / ∏ b ∈ s.erase a, (a - b) = 1 := by
  have h := Lagrange.coeff_eq_sum (s := s) (v := id) Function.injective_id.injOn
    (P := (X ^ n : F[X])) (by rw [degree_X_pow]; exact_mod_cast (by omega : n < #s))
  simp only [eval_pow, eval_X, id, coeff_X_pow] at h
  rw [← h, ite_eq_left (by omega)]

/-- **p. 155**: the exponent equal to the number of the numbers. -/
@[euler "E794, 155"]
theorem page_155_sum (hs : s.Nonempty) :
    ∑ a ∈ s, a ^ #s / ∏ b ∈ s.erase a, (a - b) = ∑ a ∈ s, a := by
  have hm : (∏ a ∈ s, (X - C a)).Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  have hd : (∏ a ∈ s, (X - C a)).natDegree = #s := by
    rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]; simp
  have hlt : (X ^ #s - ∏ a ∈ s, (X - C a)).degree < (#s : WithBot ℕ) := by
    have := degree_sub_lt_left (p := (X ^ #s : F[X])) (q := ∏ a ∈ s, (X - C a))
      (by rw [degree_X_pow, degree_eq_natDegree hm.ne_zero, hd]) (pow_ne_zero _ X_ne_zero)
      (by rw [hm.leadingCoeff, (monic_X_pow _).leadingCoeff])
    rwa [degree_X_pow] at this
  have h := Lagrange.coeff_eq_sum (s := s) (v := id) Function.injective_id.injOn hlt
  have hc : 0 < #s := card_pos.2 hs
  have hp := prod_X_sub_C_coeff_card_pred s id hc
  simp only [id] at hp
  rw [coeff_sub, coeff_X_pow, ite_eq_right (by omega), hp] at h
  simp only [zero_sub, neg_neg, id] at h
  rw [h]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [eval_sub, eval_pow, eval_X, eval_prod, prod_eq_zero ha (by simp), sub_zero]

/-- **pp. 152–154**: the example `3, 8, 12, 15, 17, 18`, for the exponents `0` to `4`. -/
@[euler "E794, 153"]
theorem example_153 : ∀ n < 5, (3 ^ n / 113400 - 8 ^ n / 12600 + 12 ^ n / 3240 - 15 ^ n / 1512 +
    17 ^ n / 1260 - 18 ^ n / 2700 : ℚ) = 0 := by
  decide +kernel

/-- **p. 155**: the same numbers with the exponents `5` and `6`. -/
@[euler "E794, 155"]
theorem example_155 : (18 ^ 5 / 2700 - 17 ^ 5 / 1260 + 15 ^ 5 / 1512 - 12 ^ 5 / 3240 +
      8 ^ 5 / 12600 - 3 ^ 5 / 113400 : ℚ) = 1 ∧
    (18 ^ 6 / 2700 - 17 ^ 6 / 1260 + 15 ^ 6 / 1512 - 12 ^ 6 / 3240 + 8 ^ 6 / 12600 -
      3 ^ 6 / 113400 : ℚ) = 73 := by norm_num

/-- The sum of the fractions for the exponent `n`. -/
def H (n : ℕ) : F := ∑ a ∈ s, a ^ n / ∏ b ∈ s.erase a, (a - b)

omit [DecidableEq F] in
/-- The elementary symmetric functions vanish at each number: `∏ (a − b) = 0`, expanded. -/
theorem vieta_zero {a : F} (ha : a ∈ s) :
    ∑ j ∈ range (#s + 1), (-1) ^ j * s.val.esymm j * a ^ (#s - j) = 0 := by
  have h := congrArg (eval a) (Multiset.prod_X_sub_X_eq_sum_esymm s.val)
  rw [eval_multiset_prod, Multiset.map_map] at h
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, Finset.prod_map_val, eval_finsetSum,
    eval_mul, eval_pow, eval_neg, eval_one, Finset.card_val] at h
  rw [prod_eq_zero ha (sub_self a)] at h
  rw [h]
  exact sum_congr rfl fun j _ ↦ by ring

theorem key (hs : s.Nonempty) (k : ℕ) :
    ∑ j ∈ range (#s + 1), (-1) ^ j * s.val.esymm j * H s (#s - 1 + (k + 1) - j) = 0 := by
  have hm : 1 ≤ #s := card_pos.2 hs
  simp only [H, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a ha ↦ ?_
  calc ∑ j ∈ range (#s + 1), (-1) ^ j * s.val.esymm j *
        (a ^ (#s - 1 + (k + 1) - j) / ∏ b ∈ s.erase a, (a - b))
      = (a ^ k / ∏ b ∈ s.erase a, (a - b)) *
          ∑ j ∈ range (#s + 1), (-1) ^ j * s.val.esymm j * a ^ (#s - j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [mem_range] at hj
        rw [show #s - 1 + (k + 1) - j = k + (#s - j) by omega, pow_add]
        ring
    _ = 0 := by rw [vieta_zero s ha, mul_zero]

/-- **p. 155**: Euler's law for the exponents above `m − 1`, `m` the number of the numbers:
with `P, Q, R, …` the sums of the numbers, of their products by two, by three, …, the sums
`1, 𝔄, 𝔅, ℭ, …` for the exponents `m − 1, m, m + 1, …` follow each other by
`𝔄 = P`, `𝔅 = 𝔄P − Q`, `ℭ = 𝔅P − 𝔄Q + R`, and so on. -/
@[euler "E794, 155"]
theorem page_155_law (hs : s.Nonempty) (k : ℕ) :
    H s (#s - 1 + (k + 1)) =
      ∑ j ∈ range (k + 1), (-1) ^ j * s.val.esymm (j + 1) * H s (#s - 1 + k - j) := by
  have hm : 1 ≤ #s := card_pos.2 hs
  have h := key s hs k
  rw [sum_range_succ'] at h
  simp only [pow_zero, Multiset.esymm_zero, one_mul, Nat.sub_zero] at h
  set T : ℕ → F := fun j ↦ (-1) ^ j * s.val.esymm (j + 1) * H s (#s - 1 + k - j)
  have h1 : H s (#s - 1 + (k + 1)) = ∑ j ∈ range #s, T j := by
    have e : H s (#s - 1 + (k + 1)) = -∑ j ∈ range #s, (-1) ^ (j + 1) * s.val.esymm (j + 1) *
        H s (#s - 1 + (k + 1) - (j + 1)) := by linear_combination h
    rw [e, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    simp only [T]
    rw [show #s - 1 + (k + 1) - (j + 1) = #s - 1 + k - j by omega, pow_succ]
    ring
  have hz (j : ℕ) (hj : j ∉ range #s ∨ j ∉ range (k + 1)) : T j = 0 := by
    simp only [mem_range, not_lt] at hj
    by_cases hjs : #s ≤ j
    · simp [T, Multiset.esymm_of_card_lt (show s.val.card < j + 1 by
        rw [Finset.card_val]; omega)]
    · have hkj : k + 1 ≤ j := by omega
      simp only [T]
      rw [H, page_153 s (n := #s - 1 + k - j) (by omega), mul_zero]
  rw [h1]
  exact (sum_subset (range_subset_range.2 (by omega : #s ≤ #s + k + 1))
      fun j _ hj ↦ hz j (Or.inl hj)).trans
    (sum_subset (range_subset_range.2 (by omega : k + 1 ≤ #s + k + 1))
      fun j _ hj ↦ hz j (Or.inr hj)).symm

/-- **p. 155**: the first rows of Euler's table, `n = m`, `m + 1`, `m + 2`: `P`, `PP − Q`,
`P³ − 2PQ + R`. -/
@[euler "E794, 155"]
theorem page_155_table (hs : s.Nonempty) :
    H s #s = s.val.esymm 1 ∧ H s (#s + 1) = s.val.esymm 1 ^ 2 - s.val.esymm 2 ∧
      H s (#s + 2) = s.val.esymm 1 ^ 3 - 2 * s.val.esymm 1 * s.val.esymm 2 + s.val.esymm 3 := by
  have hm : 1 ≤ #s := card_pos.2 hs
  have h0 : H s (#s - 1) = 1 := page_155_one s (by omega)
  have l0 := page_155_law s hs 0
  have l1 := page_155_law s hs 1
  have l2 := page_155_law s hs 2
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, one_mul, neg_mul,
    Nat.sub_zero, add_zero] at l0 l1 l2
  have a1 : #s - 1 + 1 = #s := by omega
  have a2 : #s - 1 + (1 + 1) = #s + 1 := by omega
  have a4 : #s - 1 + (2 + 1) = #s + 2 := by omega
  have a5 : #s - 1 + 2 = #s + 1 := by omega
  simp only [a1, h0, mul_one] at l0
  simp only [a1, a2, h0, l0, mul_one] at l1
  simp only [a4, a5, l1] at l2
  refine ⟨l0, ?_, ?_⟩
  · rw [l1]; norm_num; ring
  · rw [l2]; norm_num [l0, h0]; ring

end Euler.E794
