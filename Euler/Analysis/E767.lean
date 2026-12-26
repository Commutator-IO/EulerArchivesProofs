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
# Euler, E767: the number whose product with its logarithm is 1 (p. 49)

Leonhard Euler, « De curvis quarum radii osculi tenent rationem duplicatam distantiae a puncto fixo,
earumque mirabilibus proprietatibus », Mémoires de l'Académie des sciences de St.-Pétersbourg 9
(1824), pp. 47–56.

**What the page states.** The number `ζ` for which `ζ` times its hyperbolic logarithm is `1` is
found to be so near the square root of `π` that Euler suspects the two are equal.

**What this file proves.** They are not: `1.76 < ζ < 1.77 < √π` (`page_49`).
-/

open Real

namespace Euler.E767

set_option exponentiation.threshold 600 in
/-- **p. 49**: the root of `ζ log ζ = 1` is less than the square root of `π`. -/
@[euler "E767, 49"]
theorem page_49 {z : ℝ} (hz : 0 < z) (h : z * log z = 1) : 1.76 < z ∧ z < 1.77 ∧ 1.77 < √π := by
  have hlog : 0 < log z := by
    by_contra hn
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    have h1 : log 1.76 < 0.566 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      refine lt_of_pow_lt_pow_left₀ 500 (Real.exp_pos _).le ?_
      rw [← Real.exp_natCast_mul, show ((500 : ℕ) * 0.566 : ℝ) = (283 : ℕ) * 1 by norm_num,
        Real.exp_natCast_mul]
      refine lt_trans ?_ (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
      norm_num
    have h2 := Real.log_le_log hz hn
    nlinarith
  · by_contra hn
    push Not at hn
    have h1 : 0.565 < log 1.77 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      refine lt_of_pow_lt_pow_left₀ 200 (by norm_num) ?_
      rw [← Real.exp_natCast_mul, show ((200 : ℕ) * 0.565 : ℝ) = (113 : ℕ) * 1 by norm_num,
        Real.exp_natCast_mul]
      refine lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)) ?_
      norm_num
    have h2 := Real.log_le_log (by norm_num) hn
    nlinarith
  · refine Real.lt_sqrt_of_sq_lt ?_
    have := Real.pi_gt_d2
    norm_num at *
    linarith

end Euler.E767
