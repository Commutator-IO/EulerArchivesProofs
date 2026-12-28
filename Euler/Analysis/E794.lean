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

**Limits.** The sums for `n > m` (p. 155) are not proved here.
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

end Euler.E794
