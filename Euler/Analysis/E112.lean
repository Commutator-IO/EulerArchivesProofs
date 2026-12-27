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
# Euler, E112: the constant of the motion of a planet (p. 111)

Leonhard Euler, « Recherches sur le mouvement des corps célestes en général », Mémoires de
l'académie des sciences de Berlin 3 (1749), pp. 93–143.

**What the page states.** For the distance `r` of a planet the calculation gives a square root of
`γrr + 2αar − ββaa`. For the motion to be real this must be positive, and Euler concludes from it
that `γ` must be negative.

**What this file proves.** When `γ` is zero or positive the condition is satisfied at every distance
beyond `ββa/2α` (`page_111`). When `γ` is negative it bounds the distance (`bounded`), as is the
case for the planets; this is what Euler needs, and it does not follow from the condition alone.
-/

namespace Euler.E112

/-- **p. 111**: for `γ ≥ 0` the motion is real at all distances above a certain one. -/
@[euler "E112, 111"]
theorem page_111 {a α β γ r : ℝ} (ha : 0 < a) (hα : 0 < α) (hγ : 0 ≤ γ)
    (hr : β ^ 2 * a / (2 * α) < r) : 0 < γ * r ^ 2 + 2 * α * a * r - β ^ 2 * a ^ 2 := by
  rw [div_lt_iff₀ (by positivity)] at hr
  have : 0 < a * (r * (2 * α) - β ^ 2 * a) := mul_pos ha (by linarith)
  nlinarith [mul_nonneg hγ (sq_nonneg r)]

/-- **p. 111**: for `γ < 0` the distance has a bound. -/
@[euler "E112, 111"]
theorem bounded {a α β γ r : ℝ} (hγ : γ < 0) (hr : 0 < r)
    (h : 0 < γ * r ^ 2 + 2 * α * a * r - β ^ 2 * a ^ 2) : r < 2 * α * a / -γ := by
  rw [lt_div_iff₀ (by linarith)]
  have : 0 < r * (2 * α * a - r * -γ) := by nlinarith [sq_nonneg (β * a)]
  linarith [(pos_iff_pos_of_mul_pos this).1 hr]

end Euler.E112
