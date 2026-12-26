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
# Euler, E396: a motion of a fluid that cannot be (Problem 31, § 71, p. 332)

Leonhard Euler, « Sectio secunda de principiis motus fluidorum », Novi Commentarii academiae
scientiarum Petropolitanae 14: I (1770), pp. 270–386.

**What the page states.** Let the velocities be `u = αω + Γ:t`, `v = βω + Δ:t`, `w = γω + Σ:t`,
where `ω` is any function of `x/α − y/β` and `x/α − z/γ`. The accelerations are then said to be
`Γ':t`, `Δ':t`, `Σ':t`, and the motion to be possible under forces with the potential `S`, with a
pressure that is given.

**What this file proves.** Take `α = β = γ = 1`, `ω = (x − y)²`, `Γ = 1`, `Δ = Σ = 0`. The fluid
keeps its volume (`volume`), but the three accelerations are `2(x − y)` and not `0`
(`accelerations`), and no function has them for its three partial derivatives (`impossible`): the
motion exists under no pressure and no forces with a potential.

**A slip.** P. 307: two of the conditions for an exact differential do not give the third
(`page_307`).

**Limits.** One example. When `Γ`, `Δ`, `Σ` are as `α`, `β`, `γ`, as in the problem before, the
solution holds; that is not proved here. -/

namespace Euler.E396

open intervalIntegral

/-- The function `ω` of the example. -/
def om (x y _z : ℝ) : ℝ := (x - y) ^ 2

/-- The velocities `u`, `v`, `w` of the example. -/
def u (x y z : ℝ) : ℝ := 1 * om x y z + 1

/-- The velocity `v`, which is also `w`. -/
def v (x y z : ℝ) : ℝ := 1 * om x y z + 0

/-- The acceleration of a particle in a steady motion: `u ∂f/∂x + v ∂f/∂y + w ∂f/∂z`. -/
noncomputable def acc (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  u x y z * deriv (fun s ↦ f s y z) x + v x y z * deriv (fun s ↦ f x s z) y +
    v x y z * deriv (fun s ↦ f x y s) z

theorem deriv_x (c x y : ℝ) : HasDerivAt (fun s ↦ 1 * (s - y) ^ 2 + c) (2 * (x - y)) x := by
  refine ((((hasDerivAt_id' x).sub_const y).pow 2).const_mul 1 |>.add_const c).congr_deriv ?_
  push_cast
  ring

theorem deriv_y (c x y : ℝ) : HasDerivAt (fun s ↦ 1 * (x - s) ^ 2 + c) (-(2 * (x - y))) y := by
  refine ((((hasDerivAt_id' y).const_sub x).pow 2).const_mul 1 |>.add_const c).congr_deriv ?_
  push_cast
  ring

/-- The equation of continuity holds. -/
@[euler "E396, 332"]
theorem volume (x y z : ℝ) : deriv (fun s ↦ u s y z) x + deriv (fun s ↦ v x s z) y +
    deriv (fun s ↦ v x y s) z = 0 := by
  simp only [u, v, om]
  rw [(deriv_x 1 x y).deriv, (deriv_y 0 x y).deriv, deriv_const]
  ring

/-- The accelerations are `2(x − y)`; Euler has `0`, since `Γ`, `Δ`, `Σ` are constant. -/
@[euler "E396, 332"]
theorem accelerations (x y z : ℝ) : acc u x y z = 2 * (x - y) ∧ acc v x y z = 2 * (x - y) := by
  constructor
  · simp only [acc, u, v, om]
    rw [(deriv_x 1 x y).deriv, (deriv_y 1 x y).deriv, deriv_const]
    ring
  · simp only [acc, u, v, om]
    rw [(deriv_x 0 x y).deriv, (deriv_y 0 x y).deriv, deriv_const]
    ring

/-- No function `H` (the potential of the forces less the pressure) has the accelerations for its
partial derivatives in `x` and `y`. -/
@[euler "E396, 332"]
theorem impossible : ¬ ∃ H : ℝ → ℝ → ℝ → ℝ, ∀ x y z,
    HasDerivAt (fun s ↦ H s y z) (acc u x y z) x ∧
      HasDerivAt (fun s ↦ H x s z) (acc v x y z) y := by
  rintro ⟨H, h⟩
  have hx : ∀ y, H 1 y 0 - H 0 y 0 = 1 - 2 * y := by
    intro y
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun s ↦ H s y 0)
      (f' := fun s ↦ 2 * (s - y))
      (fun s _ ↦ ((h s y 0).1).congr_deriv (accelerations s y 0).1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [← this, integral_const_mul, integral_sub (by simp) (by simp)]
    simp only [integral_id, integral_const, smul_eq_mul]
    ring
  have hy : ∀ x, H x 1 0 - H x 0 0 = 2 * x - 1 := by
    intro x
    have := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun s ↦ H x s 0)
      (f' := fun s ↦ 2 * (x - s))
      (fun s _ ↦ ((h x s 0).2).congr_deriv (accelerations x s 0).2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [← this, integral_const_mul, integral_sub (by simp) (by simp)]
    simp only [integral_id, integral_const, smul_eq_mul]
    ring
  linarith [hx 0, hx 1, hy 0, hy 1]

/-- **p. 307, § 43**: of the three conditions `∂U/∂y = ∂V/∂x`, `∂U/∂z = ∂W/∂x`, `∂V/∂z = ∂W/∂y` the
first two are said to imply the third. They do not, for `U = 0`, `V = z`, `W = 0`. -/
@[euler "E396, 307"]
theorem page_307 : ∃ U V W : ℝ → ℝ → ℝ → ℝ,
    (∀ x y z, deriv (fun s ↦ U x s z) y = deriv (fun s ↦ V s y z) x) ∧
    (∀ x y z, deriv (fun s ↦ U x y s) z = deriv (fun s ↦ W s y z) x) ∧
    ∀ x y z, deriv (fun s ↦ V x y s) z ≠ deriv (fun s ↦ W x s z) y :=
  ⟨fun _ _ _ ↦ 0, fun _ _ z ↦ z, fun _ _ _ ↦ 0, by simp, by simp, by simp⟩

end Euler.E396
