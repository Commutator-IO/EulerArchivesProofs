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
# Euler, E396: a fluid that turns like a solid (§ 128, p. 385), and two slips (pp. 307, 332)

Leonhard Euler, « Sectio secunda de principiis motus fluidorum », Novi Commentarii academiae
scientiarum Petropolitanae 14:1 (1770), pp. 270–386.

**What the page states.** The fluid turns like a solid body by an angle `θ` about a vertical axis.
For the pressure it is found that
`2g dp/b = −2g dZ + (Y dX + X dY)ddθ/dt² + (X dX + Y dY)dθ²/dt²`, which can be integrated, so that
`θ` may change in any way.

**What this file proves.** The term with `ddθ` is `(Y dX − X dY)ddθ/dt²`, as the accelerations given
just before show (`page_385`). With it there is a pressure only when `ddθ = 0` (`uniform`).

**Two more slips.** P. 307: two of the three conditions for `U dx + V dy + W dz` to be integrable
are said to imply the third, and they do not (`page_307`). P. 332: Problem 31 admits a motion that
no pressure can give (`page_332`).
-/

namespace Euler.E396

/-- **§ 128, p. 385**: with the accelerations `ddx` and `ddy` of the page, `T` for `ddθ/dt²` and `W`
for `dθ²/dt²`: what stands with `dX` and with `dY` in `−(ddx dx + ddy dy)` when `θ` is constant in
space. -/
@[euler "E396, 385"]
theorem page_385 (X Y T W s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    -((-(X * s + Y * c) * T + (Y * s - X * c) * W) * c +
      (-(Y * s - X * c) * T - (X * s + Y * c) * W) * s) = Y * T + X * W ∧
    -((-(X * s + Y * c) * T + (Y * s - X * c) * W) * -s +
      (-(Y * s - X * c) * T - (X * s + Y * c) * W) * c) = -X * T + Y * W := by
  constructor
  · linear_combination (Y * T + X * W) * h
  · linear_combination (-X * T + Y * W) * h

theorem const_of_deriv {f : ℝ → ℝ} (h : ∀ x, HasDerivAt f 0 x) : f 1 = f 0 :=
  is_const_of_deriv_eq_zero (fun x ↦ (h x).differentiableAt) (fun x ↦ (h x).deriv) 1 0

/-- **§ 128, p. 385**: a pressure exists only if `T = ddθ/dt²` is zero. -/
@[euler "E396, 385"]
theorem uniform {p : ℝ → ℝ → ℝ} {T W : ℝ}
    (hX : ∀ X Y, HasDerivAt (fun X ↦ p X Y) (Y * T + X * W) X)
    (hY : ∀ X Y, HasDerivAt (fun Y ↦ p X Y) (-X * T + Y * W) Y) : T = 0 := by
  have sq : ∀ X : ℝ, HasDerivAt (fun X ↦ X ^ 2 / 2 * W) (X * W) X := fun X ↦
    (((hasDerivAt_pow 2 X).div_const 2).mul_const W).congr_deriv (by norm_num)
  have li : ∀ k X : ℝ, HasDerivAt (fun X ↦ X * k) k X := fun k X ↦ by
    simpa using (hasDerivAt_id X).mul_const k
  have a := const_of_deriv (f := fun X ↦ p X 0 - X ^ 2 / 2 * W) fun X ↦
    ((hX X 0).sub (sq X)).congr_deriv (by ring)
  have b := const_of_deriv (f := fun X ↦ p X 1 - X * T - X ^ 2 / 2 * W) fun X ↦
    (((hX X 1).sub (li T X)).sub (sq X)).congr_deriv (by ring)
  have c := const_of_deriv (f := fun Y ↦ p 0 Y - Y ^ 2 / 2 * W) fun Y ↦
    ((hY 0 Y).sub (sq Y)).congr_deriv (by ring)
  have d := const_of_deriv (f := fun Y ↦ p 1 Y + Y * T - Y ^ 2 / 2 * W) fun Y ↦
    (((hY 1 Y).add (li T Y)).sub (sq Y)).congr_deriv (by ring)
  norm_num at a b c d
  linarith

/-- What a function gains from `0` to `1`, if its derivative is `ax + b`. -/
theorem gain {f : ℝ → ℝ} {a b : ℝ} (h : ∀ x, HasDerivAt f (a * x + b) x) :
    f 1 - f 0 = a / 2 + b := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  norm_num
  ring

/-- **p. 307, § 43**: with `U = 0`, `V = z`, `W = 0` the first two conditions `∂U/∂y = ∂V/∂x` and
`∂U/∂z = ∂W/∂x` hold, and the third, `∂V/∂z = ∂W/∂y`, does not: `U dx + V dy + W dz` is not
integrable. -/
@[euler "E396, 307"]
theorem page_307 : let U : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let V : ℝ → ℝ → ℝ → ℝ := fun _ _ z ↦ z
    let W : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    (∀ x y z, deriv (fun y ↦ U x y z) y = deriv (fun x ↦ V x y z) x) ∧
    (∀ x y z, deriv (fun z ↦ U x y z) z = deriv (fun x ↦ W x y z) x) ∧
    (∀ x y z, deriv (fun z ↦ V x y z) z ≠ deriv (fun y ↦ W x y z) y) ∧
    ¬ ∃ S : ℝ → ℝ → ℝ → ℝ, ∀ x y z, HasDerivAt (fun x ↦ S x y z) (U x y z) x ∧
      HasDerivAt (fun y ↦ S x y z) (V x y z) y ∧ HasDerivAt (fun z ↦ S x y z) (W x y z) z := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  rintro ⟨S, h⟩
  have h1 := gain (f := fun y ↦ S 0 y 1) (a := 0) (b := 1) fun y ↦ by simpa using (h 0 y 1).2.1
  have h2 := gain (f := fun y ↦ S 0 y 0) (a := 0) (b := 0) fun y ↦ by simpa using (h 0 y 0).2.1
  have h3 := gain (f := fun z ↦ S 0 0 z) (a := 0) (b := 0) fun z ↦ by simpa using (h 0 0 z).2.2
  have h4 := gain (f := fun z ↦ S 0 1 z) (a := 0) (b := 0) fun z ↦ by simpa using (h 0 1 z).2.2
  linarith

/-- The velocities of Problem 31 with `α = β = γ = 1`, `Γ:t = 1`, `Δ:t = Σ:t = 0` and the function
`(x − y)²` of the two quantities. -/
def u₁ (x y : ℝ) : ℝ := (x - y) ^ 2 + 1

/-- The second and the third velocity. -/
def v₁ (x y : ℝ) : ℝ := (x - y) ^ 2

/-- **p. 332, § 71**: the accelerations of this motion are all three `2(x − y)`, and not zero, as
the solution has it, and no pressure and no force with a potential can give them. -/
@[euler "E396, 332"]
theorem page_332 :
    (∀ x y, deriv (fun x ↦ u₁ x y) x + deriv (fun y ↦ v₁ x y) y = 0) ∧
    (∀ x y, u₁ x y * deriv (fun x ↦ u₁ x y) x + v₁ x y * deriv (fun y ↦ u₁ x y) y =
      2 * (x - y)) ∧
    (∀ x y, u₁ x y * deriv (fun x ↦ v₁ x y) x + v₁ x y * deriv (fun y ↦ v₁ x y) y =
      2 * (x - y)) ∧
    ¬ ∃ S : ℝ → ℝ → ℝ → ℝ, ∀ x y z, HasDerivAt (fun x ↦ S x y z) (2 * (x - y)) x ∧
      HasDerivAt (fun y ↦ S x y z) (2 * (x - y)) y ∧
      HasDerivAt (fun z ↦ S x y z) (2 * (x - y)) z := by
  have dx (x y : ℝ) : HasDerivAt (fun x ↦ (x - y) ^ 2) (2 * (x - y)) x := by
    refine (((hasDerivAt_id x).sub_const y).fun_pow 2).congr_deriv ?_
    simp
  have dy (x y : ℝ) : HasDerivAt (fun y ↦ (x - y) ^ 2) (-(2 * (x - y))) y := by
    refine (((hasDerivAt_id y).const_sub x).fun_pow 2).congr_deriv ?_
    simp
  have e1 (x y : ℝ) : deriv (fun x ↦ u₁ x y) x = 2 * (x - y) := ((dx x y).add_const 1).deriv
  have e2 (x y : ℝ) : deriv (fun y ↦ u₁ x y) y = -(2 * (x - y)) := ((dy x y).add_const 1).deriv
  have e3 (x y : ℝ) : deriv (fun x ↦ v₁ x y) x = 2 * (x - y) := (dx x y).deriv
  have e4 (x y : ℝ) : deriv (fun y ↦ v₁ x y) y = -(2 * (x - y)) := (dy x y).deriv
  refine ⟨fun x y ↦ by rw [e1, e4]; ring, fun x y ↦ by rw [e1, e2, u₁, v₁]; ring,
    fun x y ↦ by rw [e3, e4, u₁, v₁]; ring, ?_⟩
  rintro ⟨S, h⟩
  have h1 := gain (f := fun x ↦ S x 0 0) (a := 2) (b := 0) fun x ↦
    (h x 0 0).1.congr_deriv (by ring)
  have h2 := gain (f := fun y ↦ S 1 y 0) (a := -2) (b := 2) fun y ↦
    (h 1 y 0).2.1.congr_deriv (by ring)
  have h3 := gain (f := fun y ↦ S 0 y 0) (a := -2) (b := 0) fun y ↦
    (h 0 y 0).2.1.congr_deriv (by ring)
  have h4 := gain (f := fun x ↦ S x 1 0) (a := 2) (b := -2) fun x ↦
    (h x 1 0).1.congr_deriv (by ring)
  linarith

end Euler.E396
