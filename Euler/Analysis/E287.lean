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
# Euler, E287: the sounds of a string of two parts (§§ 61–63, pp. 287–288)

Leonhard Euler, « De motu vibratorio cordarum inaequaliter crassarum », Novi Commentarii academiae
scientiarum Petropolitanae 9 (1764), pp. 246–304.

**What the pages state.** A string has two parts of equal length, one four times as heavy as the
other, so that the speeds of the waves are as `2` to `1`. The solutions in which the joint is at
rest are rejected, and are not in the list of the sounds.

**What this file proves.** There is such a motion. With the length `1` for each part, the first
moves as `sin(πx) cos(πt)·2` with the wave speed `1`, and the second as `sin(2πx) cos(πt)` with the
wave speed `1/2`; both ends and the joint are at rest, and at the joint the two parts have a common
tangent at all times (`page_288`).
-/

open Real

namespace Euler.E287

/-- The part from `−1` to `0`. -/
noncomputable def y (x t : ℝ) : ℝ := 2 * sin (π * x) * cos (π * t)

/-- The part from `0` to `1`, four times as heavy. -/
noncomputable def z (x t : ℝ) : ℝ := sin (2 * π * x) * cos (π * t)

theorem deriv_sin_mul (c k x : ℝ) :
    HasDerivAt (fun x ↦ c * sin (k * x)) (c * (k * cos (k * x))) x := by
  have : HasDerivAt (fun x : ℝ ↦ k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  exact (this.sin.const_mul c).congr_deriv (by ring)

theorem deriv_cos_mul (c k x : ℝ) :
    HasDerivAt (fun x ↦ c * cos (k * x)) (-(c * (k * sin (k * x)))) x := by
  have : HasDerivAt (fun x : ℝ ↦ k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  exact (this.cos.const_mul c).congr_deriv (by ring)

theorem second_sin (c k x : ℝ) :
    deriv (deriv fun x ↦ c * sin (k * x)) x = -(k ^ 2 * (c * sin (k * x))) := by
  have : (deriv fun x ↦ c * sin (k * x)) = fun x ↦ c * k * cos (k * x) :=
    funext fun x ↦ by rw [(deriv_sin_mul c k x).deriv]; ring
  rw [this, (deriv_cos_mul (c * k) k x).deriv]
  ring

theorem second_cos (c k x : ℝ) :
    deriv (deriv fun x ↦ c * cos (k * x)) x = -(k ^ 2 * (c * cos (k * x))) := by
  have : (deriv fun x ↦ c * cos (k * x)) = fun x ↦ -(c * k) * sin (k * x) :=
    funext fun x ↦ by rw [(deriv_cos_mul c k x).deriv]; ring
  rw [this, (deriv_sin_mul (-(c * k)) k x).deriv]
  ring

/-- **§§ 61–63, p. 288**: a motion of the string with the joint at rest. -/
@[euler "E287, 288"]
theorem page_288 :
    (∀ x t, deriv (deriv fun t ↦ y x t) t = deriv (deriv fun x ↦ y x t) x) ∧
    (∀ x t, 4 * deriv (deriv fun t ↦ z x t) t = deriv (deriv fun x ↦ z x t) x) ∧
    (∀ t, y (-1) t = 0 ∧ y 0 t = 0 ∧ z 0 t = 0 ∧ z 1 t = 0) ∧
    (∀ t, deriv (fun x ↦ y x t) 0 = deriv (fun x ↦ z x t) 0) ∧ y (-1 / 2) 0 ≠ 0 := by
  have ey : ∀ t, (fun x ↦ y x t) = fun x ↦ 2 * cos (π * t) * sin (π * x) := fun t ↦
    funext fun x ↦ by unfold y; ring
  have ez : ∀ t, (fun x ↦ z x t) = fun x ↦ cos (π * t) * sin (2 * π * x) := fun t ↦
    funext fun x ↦ by unfold z; ring
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, fun t ↦ ⟨?_, ?_, ?_, ?_⟩, fun t ↦ ?_, ?_⟩
  · rw [ey, second_sin]
    unfold y
    rw [second_cos]
    ring
  · rw [ez, second_sin]
    unfold z
    rw [second_cos]
    ring
  · simp [y]
  · simp [y]
  · simp [z]
  · simp [z, sin_two_pi]
  · rw [ey, ez, (deriv_sin_mul _ _ _).deriv, (deriv_sin_mul _ _ _).deriv]
    simp only [mul_zero, cos_zero]
    ring
  · unfold y
    rw [show π * (-1 / 2) = -(π / 2) by ring, sin_neg, sin_pi_div_two, mul_zero, cos_zero]
    norm_num

end Euler.E287
