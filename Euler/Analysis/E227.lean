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
# Euler, E227: the pressure in a tube that turns (§ XL, p. 338)

Leonhard Euler, « Continuation des recherches sur la théorie du mouvement des fluides », Mémoires de
l'académie des sciences de Berlin 11 (1757), pp. 316–361.

**What the page states.** For a tube that turns about an axis with the speed `v` at the distance `e`
the pressure `p/g` contains the term `−(vv/2ee)(xx + yy)`.

**What this file proves.** Let the turning be uniform and the fluid at rest in the tube. A particle
has the acceleration `−(vv/ee)(x, y)` (`acceleration`), and the pressure along a ray is
`+(vv/2ee)rr` and a constant, so that it grows with the distance (`page_338`).

**Limits.** Gravity and the flow along the tube are left out.
-/

open Real

namespace Euler.E227

/-- **§ XL, p. 338**: one coordinate of a point that turns with the angular speed `w`, and its
second differential. -/
@[euler "E227, 338"]
theorem acceleration (r w c t : ℝ) :
    HasDerivAt (fun t ↦ r * cos (w * t + c)) (-(r * w) * sin (w * t + c)) t ∧
    HasDerivAt (fun t ↦ -(r * w) * sin (w * t + c)) (-w ^ 2 * (r * cos (w * t + c))) t := by
  have h : HasDerivAt (fun t : ℝ ↦ w * t + c) w t := by
    simpa using ((hasDerivAt_id t).const_mul w).add_const c
  exact ⟨(h.cos.const_mul r).congr_deriv (by ring), (h.sin.const_mul _).congr_deriv (by ring)⟩

/-- **§ XL, p. 338**: `p` is the pressure divided by the density. By Euler's equation its
differential along the ray is the acceleration with the sign changed, `(vv/ee)r dr`. -/
@[euler "E227, 338"]
theorem page_338 {p : ℝ → ℝ} {v e : ℝ} (hv : v ≠ 0) (he : e ≠ 0)
    (h : ∀ r, HasDerivAt p (-(-(v / e) ^ 2 * r)) r) :
    (∀ r, p r = p 0 + v ^ 2 / (2 * e ^ 2) * r ^ 2) ∧ StrictMonoOn p (Set.Ici 0) := by
  have f : ∀ r, p r = p 0 + v ^ 2 / (2 * e ^ 2) * r ^ 2 := by
    intro r
    have d : ∀ x, HasDerivAt (fun r ↦ p r - v ^ 2 / (2 * e ^ 2) * r ^ 2) 0 x := fun x ↦ by
      refine ((h x).fun_sub ((hasDerivAt_pow 2 x).const_mul _)).congr_deriv ?_
      push_cast
      field_simp
      ring
    have := is_const_of_deriv_eq_zero (fun x ↦ (d x).differentiableAt) (fun x ↦ (d x).deriv) r 0
    linarith
  refine ⟨f, fun a ha b hb hab ↦ ?_⟩
  rw [f a, f b]
  have h1 : 0 < v ^ 2 / (2 * e ^ 2) := by positivity
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  linarith [mul_lt_mul_of_pos_left h2 h1]

end Euler.E227
