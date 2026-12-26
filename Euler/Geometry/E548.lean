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
# Euler, E548: a moon that turns evenly (§§ 9–11, pp. 259–260)

Leonhard Euler, « De variis motuum generibus, qui in satellitibus planetarum locum habere possunt »,
Acta academiae scientiarum Petropolitanae 1780: I (1783), pp. 255–279.

**What the page states.** The moon turns in a circle of radius `a` around a planet of mass `m`,
itself moving in a circle of radius `1` around the Sun; `n` is the angular speed of the moon, `η`
its angle with the Sun, `u` its distance from the Sun. The equations are
`−ann(1 + m) = −m/aa + cos η/u³ − a/u³ − cos η` and `0 = −sin η/u³ + sin η`. The second needs
`sin η = 0` or `u = 1`. The latter is dismissed, since `η` would have to be constant, `cos η = a/2`.

**What this file proves.** With `n = 1` the angle `η` is constant, and the case is possible for one
`a` only: `a = 1`, so that `η` is `60°` and the three bodies are at the corners of an equilateral
triangle, whatever `m` is (`page_260`).

**Already known.** This is the triangular solution of the problem of three bodies, which Lagrange
gave in 1772.

**Limits.** The equations are taken as the page has them, with `m > 0`.
-/

namespace Euler.E548

/-- **p. 260**: `u = 1` and `n = 1`. The equations hold exactly when `a = 1` and `cos η = 1/2`. -/
@[euler "E548, 260"]
theorem page_260 {m a η : ℝ} (hm : 0 < m) (ha : 0 < a) :
    (√(1 - 2 * a * Real.cos η + a ^ 2) = 1 ∧
      -(a * 1 ^ 2 * (1 + m)) = -(m / a ^ 2) + Real.cos η / 1 ^ 3 - a / 1 ^ 3 - Real.cos η ∧
      0 = -(Real.sin η / 1 ^ 3) + Real.sin η) ↔ a = 1 ∧ Real.cos η = 1 / 2 := by
  constructor
  · rintro ⟨h1, h2, -⟩
    have h3 : 1 - 2 * a * Real.cos η + a ^ 2 = 1 := by
      have := Real.sqrt_eq_one.1 h1
      exact this
    have h4 : a * m = m / a ^ 2 := by linarith
    rw [eq_div_iff (by positivity)] at h4
    have h5 : a ^ 3 = 1 := mul_left_cancel₀ hm.ne' (by linear_combination h4)
    have h6 : a = 1 := (pow_eq_one_iff_of_nonneg ha.le (by norm_num)).1 h5
    subst h6
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, h⟩
    rw [h]
    refine ⟨by norm_num, by ring, by ring⟩

/-- The angle of `60°` is such. -/
@[euler "E548, 260"]
theorem sixty_degrees : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three

end Euler.E548
