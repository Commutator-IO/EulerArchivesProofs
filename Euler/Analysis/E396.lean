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
# Euler, E396: a fluid that turns like a solid (§ 128, p. 385)

Leonhard Euler, « Sectio secunda de principiis motus fluidorum », Novi Commentarii academiae
scientiarum Petropolitanae 14:1 (1770), pp. 270–386.

**What the page states.** The fluid turns like a solid body by an angle `θ` about a vertical axis.
For the pressure it is found that
`2g dp/b = −2g dZ + (Y dX + X dY)ddθ/dt² + (X dX + Y dY)dθ²/dt²`, which can be integrated, so that
`θ` may change in any way.

**What this file proves.** The term with `ddθ` is `(Y dX − X dY)ddθ/dt²`, as the accelerations given
just before show (`page_385`). With it there is a pressure only when `ddθ = 0` (`uniform`).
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

end Euler.E396
