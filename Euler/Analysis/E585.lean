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
# Euler, E585: a globe with friction (§ 12, p. 146; § 55, p. 175)

Leonhard Euler, « De effectu frictionis in motu volutorio », Acta academiae scientiarum imperialis
Petropolitanae 1781: II (1785), pp. 131–175.

**What the pages state.** A globe of the radius `a = 1` inch, with `kk = 2/5`, is spun five times in
a second, `ζ = 10π`, and `g` is `192` inches. The friction ends at `t = 5π/224` seconds, after
`8,97` inches, and leaves the speed `17,952` (§ 12). On a slope a globe that is spun loses all its
motion in the time in which it would have lost it without friction (§ 55).

**What this file proves.** The speed is `ζakk/(aa + kk) = 20π/7`, which is `8,976`, and the space,
half of the speed by the time, is `0,315` of an inch (`page_146`). Without friction the spin is
never lost, and the globe goes down at once (`page_175`).

**Limits.** The formulas for the time and for the speed are Euler's own.
-/

open Real

namespace Euler.E585

/-- **§ 12, p. 146**: the speed and the space. -/
@[euler "E585, 146"]
theorem page_146 : 10 * π * 1 * (2 / 5) / (1 + 2 / 5) = 20 * π / 7 ∧
    |20 * π / 7 - 8.976| < 0.0005 ∧
    |1 / 2 * (20 * π / 7) * (5 * π / 224) - 0.315| < 0.0005 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  refine ⟨by ring, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> nlinarith

/-- **§ 55, p. 175**: without friction nothing changes the spin `z`, and the globe, at rest at first
on a slope of the angle `α`, has at the time `t` the speed `2g sin α·t` downwards. -/
@[euler "E585, 175"]
theorem page_175 {z u : ℝ → ℝ} {g α : ℝ} (hg : 0 < g) (h0 : 0 < α) (h1 : α < π)
    (hz : ∀ t, HasDerivAt z 0 t) (hu : ∀ t, HasDerivAt u (2 * g * sin α) t) (u0 : u 0 = 0)
    {t : ℝ} (ht : 0 < t) : z t = z 0 ∧ 0 < u t := by
  refine ⟨is_const_of_deriv_eq_zero (fun x ↦ (hz x).differentiableAt) (fun x ↦ (hz x).deriv) t 0,
    ?_⟩
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have h : ∀ x, HasDerivAt (fun x ↦ u x - x * (2 * g * sin α)) 0 x := fun x ↦
    ((hu x).sub ((hasDerivAt_id' x).mul_const _)).congr_deriv (by ring)
  have e := is_const_of_deriv_eq_zero (fun x ↦ (h x).differentiableAt) (fun x ↦ (h x).deriv) t 0
  simp only [u0, zero_mul, sub_zero] at e
  have : u t = t * (2 * g * sin α) := by linarith
  rw [this]
  positivity

end Euler.E585
