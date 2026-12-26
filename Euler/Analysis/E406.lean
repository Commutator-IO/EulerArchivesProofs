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
# Euler, E406: a cubic by a series (§ 25, p. 74)

Leonhard Euler, « Observationes circa radices aequationum », Novi Commentarii academiae scientiarum
Petropolitanae 15 (1771), pp. 51–74.

**What the page states.** The root is the sum of two parts, each the cube root of a bracket, and the
product of the two brackets is `1/4`. The cubic for the root is then given with the coefficient
`3/4`.

**What this file proves.** If `z = Ap + Bq` with `p³q³ = 1/4`, the coefficient of `z` in the cubic
is `3AB/∛4` (`page_74`), which is not `3AB/4` (`printed`).
-/

namespace Euler.E406

/-- **§ 25, p. 74**: the cubic, with `r` for the cube root of `4`. -/
@[euler "E406, 74"]
theorem page_74 {A B p q r z : ℝ} (hr : 0 < r) (hr3 : r ^ 3 = 4) (hz : z = A * p + B * q)
    (h : p ^ 3 * q ^ 3 = 1 / 4) : z ^ 3 = 3 / r * A * B * z + A ^ 3 * p ^ 3 + B ^ 3 * q ^ 3 := by
  have h1 : (r * (p * q)) ^ 3 = 1 := by
    rw [mul_pow, mul_pow, hr3, h]; norm_num
  have h2 : r * (p * q) = 1 := by
    have : ((r * (p * q)) - 1) * ((r * (p * q)) ^ 2 + r * (p * q) + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 this with h3 | h3
    · linarith
    · nlinarith [sq_nonneg (r * (p * q) + 1 / 2)]
  have h4 : p * q = 1 / r := by field_simp; linarith
  rw [hz]
  linear_combination 3 * A * B * (A * p + B * q) * h4

/-- **§ 25, p. 74**: the two coefficients differ. -/
@[euler "E406, 74"]
theorem printed {r : ℝ} (hr3 : r ^ 3 = 4) : 3 / r ≠ 3 / 4 := by
  intro h
  have h0 : r ≠ 0 := by rintro rfl; norm_num at hr3
  field_simp at h
  have : r = 4 := by linarith
  rw [this] at hr3
  norm_num at hr3

end Euler.E406
