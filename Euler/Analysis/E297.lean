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
# Euler, E297: the swiftest curve to a vertical line (§ 29, p. 112)

Leonhard Euler, « Analytica explicatio methodi maximorum et minimorum », Novi Commentarii academiae
scientiarum Petropolitanae 10 (1766), pp. 94–134.

**What the page states.** From `dx = y dy/√(by − yy)` follows `x = b·arc sin(2√(by − yy)/b) − …`,
and, for a vertical line at the distance `a`, the diameter `b` of the rolling circle is `a/π`.

**What this file proves.** A cycloid is `x = b(φ − sin φ)/2`, `y = b(1 − cos φ)/2`, and satisfies
the equation (`cycloid`); the arc `φ`, whose sine is `2√(by − yy)/b`, has the coefficient `b/2`. The
curve meets the vertical line at a right angle where `φ = π`, and so `b = 2a/π` (`page_112`).
-/

open Real

namespace Euler.E297

/-- The cycloid satisfies `dx·√(by − yy) = y dy`, and `sin φ = 2√(by − yy)/b`. -/
@[euler "E297, 112"]
theorem cycloid {b φ : ℝ} (hb : 0 < b) (h0 : 0 < φ) (h1 : φ < π) :
    HasDerivAt (fun φ ↦ b * (φ - sin φ) / 2) (b * (1 - cos φ) / 2) φ ∧
    HasDerivAt (fun φ ↦ b * (1 - cos φ) / 2) (b * sin φ / 2) φ ∧
    2 * √(b * (b * (1 - cos φ) / 2) - (b * (1 - cos φ) / 2) ^ 2) / b = sin φ ∧
    b * (1 - cos φ) / 2 * √(b * (b * (1 - cos φ) / 2) - (b * (1 - cos φ) / 2) ^ 2) =
      b * (1 - cos φ) / 2 * (b * sin φ / 2) := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 h1
  have e : √(b * (b * (1 - cos φ) / 2) - (b * (1 - cos φ) / 2) ^ 2) = b * sin φ / 2 := by
    rw [show b * (b * (1 - cos φ) / 2) - (b * (1 - cos φ) / 2) ^ 2 = (b * sin φ / 2) ^ 2 by
      linear_combination -(b ^ 2 / 4) * sin_sq_add_cos_sq φ]
    exact sqrt_sq (by positivity)
  refine ⟨?_, ?_, ?_, by rw [e]⟩
  · exact ((((hasDerivAt_id φ).sub (hasDerivAt_sin φ)).const_mul b).div_const 2)
  · exact (((hasDerivAt_cos φ).const_sub 1).const_mul b |>.div_const 2).congr_deriv (by ring)
  · rw [e]; field_simp

/-- **§ 29, p. 112**: the ordinate is greatest, `y = b`, only at `φ = π`, where `x = πb/2`. -/
@[euler "E297, 112"]
theorem page_112 {a b φ : ℝ} (hb : 0 < b) (h0 : 0 ≤ φ) (h1 : φ ≤ π)
    (hy : b * (1 - cos φ) / 2 = b) (hx : b * (φ - sin φ) / 2 = a) : φ = π ∧ b = 2 * a / π := by
  have hc : cos φ = cos π := by
    rw [cos_pi]
    have : b * (1 - cos φ) = b * 2 := by linarith
    linarith [mul_left_cancel₀ hb.ne' this]
  have hφ := injOn_cos ⟨h0, h1⟩ ⟨pi_pos.le, le_rfl⟩ hc
  refine ⟨hφ, ?_⟩
  rw [hφ, sin_pi, sub_zero] at hx
  rw [eq_div_iff pi_ne_zero]
  linarith

end Euler.E297
