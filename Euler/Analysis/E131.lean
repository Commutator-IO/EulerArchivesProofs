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
# Euler, E131: a difference of two logarithms (§ 99, p. 217)

Leonhard Euler, « Emendatio tabularum astronomicarum per loca planetarum geocentrica », Commentarii
academiae scientiarum Petropolitanae 12 (1750), pp. 109–221.

**What the page states.** For the geocentric latitude of Mercury on the noon before the conjunction
of 1740 the logarithm `8,2580776` is to be subtracted from `15,7625437`; there remains `7,4044661`,
and the latitude is `8′ 44″`.

**What this file proves.** There remains `7,5044661` (`page_217`). The sine is thereby greater in
the ratio `10^(1/10)`, or `1,2589`, and the small angle nearly so: `8′ 44″`, or `524″`, becomes
`659″` or `660″`, that is `10′ 59″` (`latitude`).
-/

namespace Euler.E131

/-- **§ 99, p. 217**: the subtraction. -/
@[euler "E131, 217"]
theorem page_217 : (15.7625437 - 8.2580776 : ℚ) = 7.5044661 ∧
    (7.5044661 - 7.4044661 : ℚ) = 1 / 10 := by
  norm_num

/-- **§ 99, p. 217**: the angle, in seconds. -/
@[euler "E131, 217"]
theorem latitude : 659 < 524 * (10 : ℝ) ^ (1 / 10 : ℝ) ∧ 524 * (10 : ℝ) ^ (1 / 10 : ℝ) < 660 := by
  have h : ((10 : ℝ) ^ (1 / 10 : ℝ)) ^ 10 = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have l : 1.2585 < (10 : ℝ) ^ (1 / 10 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 10 (by positivity) ?_
    rw [h]; norm_num
  have u : (10 : ℝ) ^ (1 / 10 : ℝ) < 1.2593 := by
    refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
    rw [h]; norm_num
  constructor <;> linarith

end Euler.E131
