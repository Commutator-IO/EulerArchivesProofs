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
# Euler, E853: from common to natural logarithms (p. 800)

Leonhard Euler, « Meditatio in experimenta explosione tormentorum nuper instituta », Opera postuma 2
(1862), pp. 800–804.

**What the page states.** To use the tables of Vlacq, a logarithm has to be multiplied by
`2.7182817`, the number `e`.

**What this file proves.** The factor is the natural logarithm of `10` (`factor`), which is less
than `2.304`, and `e` is greater than `2.718` (`page_800`).
-/

namespace Euler.E853

/-- **p. 800**: the natural logarithm is the common one times that of `10`. -/
@[euler "E853, 800"]
theorem factor (x : ℝ) : Real.log x = Real.logb 10 x * Real.log 10 := by
  have : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.logb, div_mul_cancel₀ _ this]

set_option exponentiation.threshold 400 in
/-- **p. 800**: the factor is not `e`. -/
@[euler "E853, 800"]
theorem page_800 : Real.log 10 < 2.304 ∧ 2.718 < Real.exp 1 := by
  constructor
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_pow_lt_pow_left₀ 125 (Real.exp_pos _).le ?_
    rw [← Real.exp_natCast_mul, show ((125 : ℕ) * 2.304 : ℝ) = (288 : ℕ) * 1 by norm_num,
      Real.exp_natCast_mul]
    refine lt_trans ?_ (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
    norm_num
  · refine lt_trans ?_ Real.exp_one_gt_d9
    norm_num

end Euler.E853
