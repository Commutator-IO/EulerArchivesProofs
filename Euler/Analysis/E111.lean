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
# Euler, E111: the sail of a ship (§ 824, pp. 443–444)

Leonhard Euler, « Scientia navalis », second part, St. Petersburg 1749.

**What the page states.** A sail is `80` feet wide and as high, so that its surface is `gg = 1600`
square feet. With `f = 10` the speed of the ship is to that of the wind as `g` to `g + 28f`, that is
`1/8`.

**What this file proves.** The surface is `6400` square feet, `g` is `80`, and the ratio is `2/9`
(`page_443`).


**A place on p. 22.** A ship with elliptical water sections and parabolic keel has, it is said, all
its cross sections similar. When the half breadths are as the ordinates of an ellipse and the depths
as those of a parabola, no section but the middle one is similar to it (`page_22`).


**Rocking that settles (§ 377, p. 198).** An irregular rocking is said to pass at last into one
regular oscillation. In Euler's equations nothing hinders the motion, and each of the two regular
ones of which it is made goes on for ever (`page_198`).

**Limits.** Euler adds that sails grow narrower upwards, which may lessen the surface.
-/

namespace Euler.E111

/-- **p. 443**: the surface and the ratio of the speeds. -/
@[euler "E111, 443"]
theorem page_443 : 80 * 80 = 6400 ∧ 40 ^ 2 = 1600 ∧ (40 / (40 + 280) : ℚ) = 1 / 8 ∧
    (80 / (80 + 280) : ℚ) = 2 / 9 := by
  norm_num

/-- **p. 22**: a hull whose half breadth at the distance `x` from the middle is `b√(1 − xx/aa)` and
whose depth is `c(1 − xx/aa)`. The sections are similar to the middle one only there. -/
@[euler "E111, 22"]
theorem page_22 {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : x ^ 2 < a ^ 2) :
    c * (1 - x ^ 2 / a ^ 2) / (b * √(1 - x ^ 2 / a ^ 2)) = c / b ↔ x = 0 := by
  have h : 0 < 1 - x ^ 2 / a ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hx
  have hs := Real.sqrt_pos.2 h
  have e : c * (1 - x ^ 2 / a ^ 2) / (b * √(1 - x ^ 2 / a ^ 2)) =
      c / b * √(1 - x ^ 2 / a ^ 2) := by
    rw [div_eq_iff (by positivity)]
    have := Real.sq_sqrt h.le
    generalize √(1 - x ^ 2 / a ^ 2) = r at this ⊢
    rw [← this]
    field_simp
  rw [e, mul_eq_left₀ (by positivity), Real.sqrt_eq_one]
  constructor
  · intro h1
    have : x ^ 2 / a ^ 2 = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h2 | h2
    · exact pow_eq_zero_iff two_ne_zero |>.1 h2
    · exact absurd h2 (by positivity)
  · rintro rfl
    simp

/-- A motion that repeats itself and dies away is no motion. -/
theorem periodic_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (h : ∀ t, f (t + T) = f t)
    (h0 : Filter.Tendsto f Filter.atTop (nhds 0)) : ∀ t, f t = 0 := fun t ↦ by
  have e : ∀ n : ℕ, f (t + n * T) = f t := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih, ← h (t + n * T)]; congr 1; push_cast; ring
  have l : Filter.Tendsto (fun n : ℕ ↦ t + n * T) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const hT)
  have := h0.comp l
  simp only [Function.comp_def, e] at this
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- **§ 377, p. 198**: each of the two regular motions of the ship, `a cos(ωt) + b sin(ωt)`, if it
is there at all, never dies away, and so the motion made of the two does not come down to one. -/
@[euler "E111, 198"]
theorem page_198 {a b ω : ℝ} (hω : 0 < ω) (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ Filter.Tendsto (fun t ↦ a * Real.cos (ω * t) + b * Real.sin (ω * t)) Filter.atTop
      (nhds 0) := by
  intro h
  have z := periodic_zero (T := 2 * Real.pi / ω) (by positivity) (fun t ↦ by
    rw [show ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi by field_simp, Real.cos_add_two_pi,
      Real.sin_add_two_pi]) h
  have z0 := z 0
  have z1 := z (Real.pi / 2 / ω)
  rw [show ω * (Real.pi / 2 / ω) = Real.pi / 2 by field_simp, Real.cos_pi_div_two,
    Real.sin_pi_div_two] at z1
  simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero] at z0
  simp only [mul_zero, zero_add, mul_one] at z1
  exact hab.elim (fun h ↦ h z0) fun h ↦ h z1

end Euler.E111
