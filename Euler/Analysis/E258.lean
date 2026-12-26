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
# Euler, E258: the condition that udx + vdy + wdz be complete (§§ 47, 60 and 75–77)

Leonhard Euler, « Principia motus fluidorum », Novi Commentarii academiae scientiarum Petropolitanae
6 (1761), pp. 271–311.

**What the pages state.** For the pressure to exist the velocities `u, v, w` of a fluid must satisfy
three equations; Euler concludes that `u dx + v dy + w dz` must be a complete differential, and from
this that a fluid cannot move as a solid body does, except when all its points have the same
velocity.

**What this file proves.** Both conclusions are false. The fluid with `u = −y`, `v = x`, `w = 0`
satisfies the continuity and Euler's equations with the pressure `p = C − z + xx + yy`
(`equations`); it turns as a solid body, the distance of any two of its particles being constant
(`solid`); and `u dx + v dy + w dz` is not complete (`not_complete`).

**Already known.** Euler himself withdrew the condition in E226, §§ 29–32.
-/

namespace Euler.E258

open Real

/-- The pressure `p = C − z + xx + yy`. -/
@[euler "E258, 306"]
def p (C x y z : ℝ) : ℝ := C - z + x ^ 2 + y ^ 2

/-- The continuity, and the equations `dp/dx = −2(u du/dx + v du/dy + w du/dz)`, and so on, with the
gravity in the third, for `u = −y`, `v = x`, `w = 0`. -/
@[euler "E258, 297, 306"]
theorem equations (C x y z : ℝ) :
    deriv (fun _ : ℝ ↦ -y) x + deriv (fun _ : ℝ ↦ x) y + deriv (fun _ : ℝ ↦ (0 : ℝ)) z = 0 ∧
    HasDerivAt (fun x ↦ p C x y z) (-2 * (-y * deriv (fun _ : ℝ ↦ -y) x +
      x * deriv (fun y : ℝ ↦ -y) y + 0 * deriv (fun _ : ℝ ↦ -y) z)) x ∧
    HasDerivAt (fun y ↦ p C x y z) (-2 * (-y * deriv (fun x : ℝ ↦ x) x +
      x * deriv (fun _ : ℝ ↦ x) y + 0 * deriv (fun _ : ℝ ↦ x) z)) y ∧
    HasDerivAt (fun z ↦ p C x y z) (-1 - 2 * (-y * deriv (fun _ : ℝ ↦ (0 : ℝ)) x +
      x * deriv (fun _ : ℝ ↦ (0 : ℝ)) y + 0 * deriv (fun _ : ℝ ↦ (0 : ℝ)) z)) z := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · refine (((hasDerivAt_pow 2 x).const_add (C - z)).add_const (y ^ 2)).congr_deriv ?_
    simp
  · refine ((hasDerivAt_pow 2 y).const_add (C - z + x ^ 2)).congr_deriv ?_
    simp
  · refine ((((hasDerivAt_id z).const_sub C).add_const (x ^ 2)).add_const (y ^ 2)).congr_deriv ?_
    simp

/-- The place at the time `t` of the particle that is at `(x, y)` at the time `0`. -/
noncomputable def place (x y t : ℝ) : ℝ × ℝ := (x * cos t - y * sin t, x * sin t + y * cos t)

/-- **§§ 75–77**: this fluid does move as a solid body: the particles have the velocities `−y`, `x`,
and any two remain at the same distance. -/
@[euler "E258, 304, 305, 306"]
theorem solid (x y x' y' t : ℝ) :
    HasDerivAt (fun t ↦ (place x y t).1) (-(place x y t).2) t ∧
    HasDerivAt (fun t ↦ (place x y t).2) (place x y t).1 t ∧
    ((place x y t).1 - (place x' y' t).1) ^ 2 + ((place x y t).2 - (place x' y' t).2) ^ 2 =
      (x - x') ^ 2 + (y - y') ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (((hasDerivAt_cos t).const_mul x).sub ((hasDerivAt_sin t).const_mul y)).congr_deriv ?_
    simp only [place]
    ring
  · refine (((hasDerivAt_sin t).const_mul x).add ((hasDerivAt_cos t).const_mul y)).congr_deriv ?_
    simp only [place]
    ring
  · simp only [place]
    linear_combination ((x - x') ^ 2 + (y - y') ^ 2) * sin_sq_add_cos_sq t

/-- **§§ 47 and 60** are false: `u dx + v dy + w dz` is not the differential of any function. -/
@[euler "E258, 291, 297"]
theorem not_complete : ¬ ∃ S : ℝ → ℝ → ℝ → ℝ, ∀ x y z, HasDerivAt (fun x ↦ S x y z) (-y) x ∧
    HasDerivAt (fun y ↦ S x y z) x y ∧ HasDerivAt (fun z ↦ S x y z) 0 z := by
  rintro ⟨S, h⟩
  have h1 (y a b : ℝ) : S a y 0 + y * a = S b y 0 + y * b :=
    is_const_of_deriv_eq_zero (f := fun x ↦ S x y 0 + y * x)
      (fun x ↦ ((h x y 0).1.add ((hasDerivAt_id x).const_mul y)).differentiableAt)
      (fun x ↦ ((h x y 0).1.add ((hasDerivAt_id x).const_mul y)).deriv.trans (by ring)) a b
  have h2 (x a b : ℝ) : S x a 0 - x * a = S x b 0 - x * b :=
    is_const_of_deriv_eq_zero (f := fun y ↦ S x y 0 - x * y)
      (fun y ↦ ((h x y 0).2.1.sub ((hasDerivAt_id y).const_mul x)).differentiableAt)
      (fun y ↦ ((h x y 0).2.1.sub ((hasDerivAt_id y).const_mul x)).deriv.trans (by ring)) a b
  linarith [h1 0 0 1, h1 1 0 1, h2 0 0 1, h2 1 0 1]

end Euler.E258
