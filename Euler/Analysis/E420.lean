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
# Euler, E420: the integral of (2xy − yy)dx (§ 48, p. 65)

Leonhard Euler, « Methodus nova et facilis calculum variationum tractandi », Novi Commentarii
academiae scientiarum Petropolitanae 16 (1772), pp. 35–70.

**What the page states.** The line that makes `∫(2xy − yy)dx` greatest or least is `y = x`. The
value is then `x³/3`, which is less than for any other line.

**What this file proves.** The value is right, and is the greatest, not the least (`greatest`). For
`y = 0` the integral is `0` (`example_zero`).

**Limits.** The lines `y` are continuous functions of `x`, taken from `0` to `b`.
-/

namespace Euler.E420

/-- **p. 65**, corrected: `y = x` gives the greatest value. -/
@[euler "E420, 65"]
theorem greatest {b : ℝ} (hb : 0 ≤ b) {y : ℝ → ℝ} (hy : Continuous y) :
    ∫ x in (0 : ℝ)..b, (2 * x * x - x ^ 2) = b ^ 3 / 3 ∧
    ∫ x in (0 : ℝ)..b, (2 * x * y x - y x ^ 2) ≤ b ^ 3 / 3 := by
  have h : ∫ x in (0 : ℝ)..b, (2 * x * x - x ^ 2) = b ^ 3 / 3 := by
    have : ∀ x : ℝ, 2 * x * x - x ^ 2 = x ^ 2 := fun x ↦ by ring
    simp only [this, integral_pow]
    norm_num
  refine ⟨h, ?_⟩
  rw [← h]
  refine intervalIntegral.integral_mono_on hb (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ ?_
  nlinarith [sq_nonneg (x - y x)]

/-- **p. 65**: `y = 0` gives less than `y = x`. -/
@[euler "E420, 65"]
theorem example_zero : ∫ x in (0 : ℝ)..1, (2 * x * 0 - 0 ^ 2) < (1 : ℝ) ^ 3 / 3 := by
  norm_num

end Euler.E420
