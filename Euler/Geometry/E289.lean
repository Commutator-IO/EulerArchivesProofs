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
# Euler, E289: two places of the Theory of the motion of solid bodies

Leonhard Euler, « Theoria motus corporum solidorum seu rigidorum », Rostock and Greifswald 1765.

**What the pages state.** A body at rest is struck so that its centre of inertia does not move. It
begins to turn about the axis for which the living force received is the least (§ 637, p. 249). A
pendulum let go at `5°` makes `2050` swings before the friction stops it (§ 1028, p. 481).

**What this file proves.** Let `m` be the moment of the blow and `J` the inertia of the body. About
a fixed axis `n` the body would take the living force `⟪m, n⟫²/⟪n, Jn⟫`. The axis about which it
turns when free, for which `Jn = m`, makes this the greatest (`page_249`); an axis at right angles
to `m` gives `0` (`least`). The number of swings is `205` (`page_481`).
-/

namespace Euler.E289

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open scoped InnerProductSpace

/-- **§ 637, p. 249**: `J` is symmetric and positive, and `J w = m`. -/
@[euler "E289, 249"]
theorem page_249 {J : V →ₗ[ℝ] V} (hs : ∀ a b, ⟪J a, b⟫_ℝ = ⟪a, J b⟫_ℝ)
    (hp : ∀ a, a ≠ 0 → 0 < ⟪a, J a⟫_ℝ) {m w n : V} (hw : J w = m) (h0 : w ≠ 0) (hn : n ≠ 0) :
    ⟪m, n⟫_ℝ ^ 2 / ⟪n, J n⟫_ℝ ≤ ⟪m, w⟫_ℝ ^ 2 / ⟪w, J w⟫_ℝ := by
  have p1 := hp n hn
  have p2 := hp w h0
  have e1 : ⟪m, w⟫_ℝ = ⟪w, J w⟫_ℝ := by rw [hw, real_inner_comm]
  have e2 : ⟪m, n⟫_ℝ = ⟪w, J n⟫_ℝ := by rw [← hw, hs]
  have e3 : ⟪n, J w⟫_ℝ = ⟪w, J n⟫_ℝ := by rw [← hs, real_inner_comm]
  rw [e1, e2, sq ⟪w, J w⟫_ℝ, mul_div_assoc, div_self p2.ne', mul_one, div_le_iff₀ p1]
  by_cases h : ⟪w, J n⟫_ℝ • n - ⟪n, J n⟫_ℝ • w = 0
  · have := congrArg (fun a ↦ ⟪a, J w⟫_ℝ) h
    simp only [inner_sub_left, inner_smul_left, inner_zero_left, e3, RCLike.conj_to_real] at this
    nlinarith
  · have h1 := hp _ h
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, e3] at h1
    have h2 : 0 < ⟪n, J n⟫_ℝ * (⟪w, J w⟫_ℝ * ⟪n, J n⟫_ℝ - ⟪w, J n⟫_ℝ ^ 2) := by linarith
    linarith [(pos_iff_pos_of_mul_pos h2).1 p1]

/-- **§ 637, p. 249**: about an axis at right angles to `m` no living force at all. -/
@[euler "E289, 249"]
theorem least {J : V →ₗ[ℝ] V} {m n : V} (h : ⟪m, n⟫_ℝ = 0) :
    ⟪m, n⟫_ℝ ^ 2 / ⟪n, J n⟫_ℝ = 0 := by
  rw [h]; simp

/-- **§ 1028, p. 481**: for `n` swings the first angle must exceed `(2n − 1)/4698`, or `43,905"`
(printed `4,3905"`) times `2n − 1`. An angle of `5°` is enough for `205` swings and not for `206`.
-/
@[euler "E289, 481"]
theorem page_481 : |(206265 / 4698 : ℚ) - 43.905| < 0.001 ∧
    (2 * 205 - 1) * (206265 / 4698 : ℚ) < 5 * 3600 ∧
    (5 * 3600 : ℚ) < (2 * 206 - 1) * (206265 / 4698) := by
  norm_num [abs_lt]

end Euler.E289
