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
# Euler, E648: the circle that touches three circles, and the sign of its radius (§§ 6–7, p. 99)

Leonhard Euler, « Solutio facilis problematis, quo quaeritur circulus, qui datos tres circulos
tangat », Nova acta academiae scientiarum imperialis Petropolitanae 6 (1790), pp. 95–101.

**What the pages state.** For three circles of centres `A`, `B`, `C` and radii `α`, `β`, `γ`, the
distance `z = OC` from the centre sought is a root of `Lzz − 2Mz + N = 0`, with `CA = a`, `CB = b`,
`f = α − γ`, `g = β − γ`, `2F = aa − ff`, `2G = bb − gg`. A positive root belongs to the case
proposed, a negative one to the case where the three radii change their signs.

**What this file proves.** Take a right angle at `C`, `a = b = 5`, `α = β = 1`, `γ = 10`. The
equation is `3425zz − 25200z + 39200 = 0` (`coefficients`); it has two roots and both are positive
(`roots`, `root_pos`). Yet no circle touches the three from without (`no_circle`): both roots
belong to the case of the changed signs, to circles that touch the great circle from within and
contain the small ones (`reversed`). It is the sign of the radius `z − γ` that separates the cases.

**Limits.** One example. That there are at most eight solutions is not affected. -/

namespace Euler.E648

open Real

/-- `L`, `M` and `N` of § 4 in the example, where `sin C = 1` and `cos C = 0`. -/
@[euler "E648, 97"]
theorem coefficients :
    let a : ℝ := 5; let b : ℝ := 5; let f : ℝ := 1 - 10; let g : ℝ := 1 - 10
    let F := (a ^ 2 - f ^ 2) / 2; let G := (b ^ 2 - g ^ 2) / 2
    b ^ 2 * f ^ 2 + a ^ 2 * g ^ 2 - a ^ 2 * b ^ 2 * 1 ^ 2 - 2 * a * b * f * g * 0 = 3425 ∧
      2 * (b ^ 2 * F * f + a ^ 2 * G * g - a * b * 0 * (G * f + F * g)) = 25200 ∧
      b ^ 2 * F ^ 2 + a ^ 2 * G ^ 2 - 2 * a * b * F * G * 0 = 39200 := by
  norm_num

theorem sqrt_eq {q r : ℝ} (hr : 0 < r) : √q = r ↔ q = r ^ 2 := by
  constructor
  · rintro rfl
    exact (sq_sqrt (sqrt_pos.1 hr).le).symm
  · rintro rfl
    exact sqrt_sq hr.le

/-- The two roots. -/
@[euler "E648, 99"]
theorem roots (z : ℝ) : 3425 * z ^ 2 - 25200 * z + 39200 = 0 ↔
    z = (504 + 140 * √2) / 137 ∨ z = (504 - 140 * √2) / 137 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : 3425 * z ^ 2 - 25200 * z + 39200 =
      3425 * ((z - (504 + 140 * √2) / 137) * (z - (504 - 140 * √2) / 137)) := by
    linear_combination (490000 / 137 : ℝ) * h2
  rw [e, mul_eq_zero, or_iff_right (by norm_num), mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Both are positive. -/
@[euler "E648, 99"]
theorem root_pos {z : ℝ} (h : 3425 * z ^ 2 - 25200 * z + 39200 = 0) : 0 < z := by
  nlinarith [sq_nonneg z]

/-- With `C = (0, 0)`, `A = (5, 0)`, `B = (0, 5)` no circle, of centre `(s, t)` and radius `r`,
touches the three from without. -/
@[euler "E648, 99"]
theorem no_circle : ¬ ∃ s t r : ℝ, 0 ≤ r ∧ √(s ^ 2 + t ^ 2) = r + 10 ∧
    √((s - 5) ^ 2 + t ^ 2) = r + 1 ∧ √(s ^ 2 + (t - 5) ^ 2) = r + 1 := by
  rintro ⟨s, t, r, hr, h1, h2, h3⟩
  rw [sqrt_eq (by linarith)] at h1 h2 h3
  have hs : s = (18 * r + 124) / 10 := by linarith
  have ht : t = (18 * r + 124) / 10 := by linarith
  subst hs ht
  nlinarith [sq_nonneg r]

/-- Each root is the distance `OC` for a circle of radius `r = 10 − z > 0` that touches the great
circle from within and the two others from without them, containing them. -/
@[euler "E648, 99"]
theorem reversed {z : ℝ} (h : 3425 * z ^ 2 - 25200 * z + 39200 = 0) :
    ∃ s t r : ℝ, 1 < r ∧ r = 10 - z ∧ √(s ^ 2 + t ^ 2) = 10 - r ∧
      √((s - 5) ^ 2 + t ^ 2) = r - 1 ∧ √(s ^ 2 + (t - 5) ^ 2) = r - 1 := by
  have hz := root_pos h
  have hz9 : z < 9 := by nlinarith
  refine ⟨(9 * z - 28) / 5, (9 * z - 28) / 5, 10 - z, by linarith, rfl, ?_, ?_, ?_⟩
  all_goals
    rw [sqrt_eq (by linarith)]
    linear_combination h / 625

end Euler.E648
