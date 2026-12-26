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
# Euler, E475: a sum of two arcs (Theorem 3, p. 64)

Leonhard Euler, « Speculationes analyticae », Novi Commentarii academiae scientiarum Petropolitanae
20 (1776), pp. 59–79.

**What the page states.** `½ arctan (p + q) + ½ arctan (p − q) = ½ arctan (2p/(1 − pp + qq))`, which
is the value of an integral.

**What this file proves.** This is right when `pp − qq < 1` (`right`). When `pp − qq > 1` and
`p > 0`, half a semicircle has to be added (`corrected`), as for `p = 2`, `q = 1`
(`example_two_one`).

**Limits.** The integral itself is not treated.
-/

open Real

namespace Euler.E475

/-- **p. 64**: the case `pp − qq < 1`. -/
@[euler "E475, 64"]
theorem right {p q : ℝ} (h : p ^ 2 - q ^ 2 < 1) :
    arctan (p + q) / 2 + arctan (p - q) / 2 = arctan (2 * p / (1 - p ^ 2 + q ^ 2)) / 2 := by
  rw [← add_div, arctan_add (by linarith [show (p + q) * (p - q) = p ^ 2 - q ^ 2 by ring])]
  congr 3 <;> ring

/-- **p. 64**: the case `pp − qq > 1`, `p > 0`. -/
@[euler "E475, 64"]
theorem corrected {p q : ℝ} (h : 1 < p ^ 2 - q ^ 2) (hp : 0 < p) :
    arctan (p + q) / 2 + arctan (p - q) / 2 =
      arctan (2 * p / (1 - p ^ 2 + q ^ 2)) / 2 + π / 2 := by
  have h1 : 1 < (p + q) * (p - q) := by linarith [show (p + q) * (p - q) = p ^ 2 - q ^ 2 by ring]
  have h0 : 0 < p + q := by
    by_contra hn
    push Not at hn
    nlinarith
  rw [← add_div, arctan_add_eq_add_pi h1 h0, add_div]
  congr 3
  ring

/-- **p. 64**: `p = 2`, `q = 1`. The rule gives a negative number, and the sum is positive. -/
@[euler "E475, 64"]
theorem example_two_one : arctan (2 * 2 / (1 - 2 ^ 2 + 1 ^ 2)) / 2 < 0 ∧
    0 < arctan (2 + 1) / 2 + arctan (2 - 1) / 2 := by
  have h1 : arctan (2 * 2 / (1 - 2 ^ 2 + 1 ^ 2)) < 0 := arctan_lt_zero.2 (by norm_num)
  have h2 : 0 < arctan (2 + 1) := arctan_pos.2 (by norm_num)
  have h3 : 0 < arctan (2 - 1) := arctan_pos.2 (by norm_num)
  exact ⟨div_neg_of_neg_of_pos h1 two_pos, add_pos (half_pos h2) (half_pos h3)⟩

end Euler.E475
