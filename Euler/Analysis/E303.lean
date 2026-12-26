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
# Euler, E303: the curvature of a ring bent a little (§§ 6–7, p. 266)

Leonhard Euler, « Tentamen de sono campanarum », Novi Commentarii academiae scientiarum
Petropolitanae 10 (1766), pp. 261–281.

**What the page states.** When the points of a circle of the radius `a` are moved outwards by the
very small distance `y`, the curvature `1/a` becomes `1/a − ddy/ds²`.

**What this file proves.** There is also a term `−y/aa` (`page_266`): in particular a ring which
grows evenly by `y` has the curvature `1/(a + y)`. Here `s = aφ`, and `Y''` is the second derivative
for the angle `φ`, so that `ddy/ds² = Y''/aa`.

**Limits.** The tones of the ring, which rest on this formula, are not treated.
-/

open Real

namespace Euler.E303

/-- The curvature of the curve whose distance from the centre is `ρ`, with the derivatives `ρ₁` and
`ρ₂` for the angle. -/
noncomputable def curvature (ρ ρ₁ ρ₂ : ℝ) : ℝ :=
  (ρ ^ 2 + 2 * ρ₁ ^ 2 - ρ * ρ₂) / √(ρ ^ 2 + ρ₁ ^ 2) ^ 3

/-- **§§ 6–7, p. 266**: the first variation of the curvature for `ρ = a + εY`. -/
@[euler "E303, 266"]
theorem page_266 {a : ℝ} (ha : 0 < a) (Y Y₁ Y₂ : ℝ) :
    curvature a 0 0 = 1 / a ∧
    HasDerivAt (fun ε ↦ curvature (a + ε * Y) (ε * Y₁) (ε * Y₂)) (-Y₂ / a ^ 2 - Y / a ^ 2) 0 := by
  have s0 : √(a ^ 2) = a := sqrt_sq ha.le
  constructor
  · unfold curvature
    norm_num [s0]
    field_simp
  · have l : ∀ k : ℝ, HasDerivAt (fun ε : ℝ ↦ ε * k) k 0 := fun k ↦ by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const k
    have h1 := (l Y).const_add a
    have h2 := l Y₁
    have h3 := l Y₂
    have n := (((h1.pow 2).add ((h2.pow 2).const_mul 2)).sub (h1.mul h3))
    have d := (((h1.pow 2).add (h2.pow 2)).sqrt (by simp [ha.ne'])).pow 3
    have q := n.div d (by simp [s0, ha.ne'])
    refine (q.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      norm_num [s0]
      field_simp
      ring
    · simp only [curvature, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply]

end Euler.E303
