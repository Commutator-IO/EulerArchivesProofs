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
# Euler, E174: a jointed rod whose angle does not change (p. 108)

Leonhard Euler, « De motu corporum flexibilium », Opuscula varii argumenti 3 (Berlin 1751),
pp. 88–165.

**What the page states.** Two rods joined by a hinge move without forces. The angle `u` between them
and the angle `v` of the first satisfy `n ddv + m ddu − 2 ddu cos u + (dv² + du²) sin u = 0`. Euler
considers a motion in which `u` keeps its value while `v` changes.

**What this file proves.** In such a motion, `v` changing evenly, `sin u = 0`: the rods are in a
straight line (`page_108`).


**Two laws or one (§ 30, p. 124).** The law of the moment of rotation is said to be contained in
that of the living forces. For three bodies the second quantity may be the same with unlike values
of the first (`page_124`), and so the second law does not give the first.

**Limits.** Only this equation is used, as the note of the transcription has it; the equations of
the motion are not derived.
-/

namespace Euler.E174

/-- **p. 108**: `u` does not change, and `v` has the constant speed `w ≠ 0`. -/
@[euler "E174, 108"]
theorem page_108 {n m w u₀ : ℝ} (hw : w ≠ 0) {u v : ℝ → ℝ} (hu : ∀ t, u t = u₀)
    (hv : ∀ t, deriv v t = w)
    (h : ∀ t, n * deriv (deriv v) t + m * deriv (deriv u) t -
      2 * deriv (deriv u) t * Real.cos (u t) +
      (deriv v t ^ 2 + deriv u t ^ 2) * Real.sin (u t) = 0) : Real.sin u₀ = 0 := by
  have h0 := h 0
  have e1 : u = fun _ ↦ u₀ := funext hu
  have e2 : deriv v = fun _ ↦ w := funext hv
  rw [e2, e1] at h0
  simp only [deriv_const', mul_zero, zero_mul, sub_zero, zero_add, add_zero] at h0
  norm_num at h0
  exact h0.resolve_left hw

/-- Three equal bodies on a straight rod-chain at the places `−1, 0, 1`, the first at rest and the
two others with the speeds `u`, `v` across it: twice the living force about the centre of gravity.
-/ def living (u v : ℚ) : ℚ := u ^ 2 + v ^ 2 - (u + v) ^ 2 / 3

/-- The moment of the motion about the centre of gravity, of the same three bodies. -/
def turning (_u v : ℚ) : ℚ := -1 * 0 + 0 * _u + 1 * v

/-- **§ 30, p. 124**: the same living force with unlike moments of rotation. -/
@[euler "E174, 124"]
theorem page_124 : living 1 2 = living 2 1 ∧ turning 1 2 ≠ turning 2 1 := by
  norm_num [living, turning]

end Euler.E174
