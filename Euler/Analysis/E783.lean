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
# Euler, E783: an algebraic curve whose arcs are arcs of a circle (E590, Theorem II, p. 82)

Leonhard Euler, « De curvis algebraicis, quarum omnes arcus per arcus circulares metiri liceat »,
Mémoires de l'Académie Impériale des Sciences de St. Pétersbourg 11 (1830), pp. 114–124, presented
in 1781.

**What the pages state.** In E590 (p. 82) Euler had given as a theorem without proof that no
algebraic curve but the circle has all its arcs equal to arcs of a circle. In E783 he withdraws it
« solenniter »: the curve with the distance `z = b + cos ω` from a fixed point, and the angle `φ`
with `dφ = cos ω dω / (b + cos ω)`, has the arc `ω`, and it is algebraic whenever
`b / √(bb − 1)` is rational.

**What this file proves.** Euler is right to withdraw it (`theorem_two_false`). The curve is the
one of §§ 4–6 with `b / √(bb − 1) = 2`, that is `b = 2/√3`. With `r = b + cos ω` its coordinates are
`x = (r² + 2 − 2√3/(9r))/3` and `y = sin ω (cos² ω + 2√3 cos ω + 2)/(3r)` (`x_mul`), or
`x + iy = (1 + cw)³ / (2c(w + c))` with `w = e^(iω)`, `c = 1/√3`. Its arc from `s` to `t` is `t − s`
(`arc_eq`), its equation is `27 (xx + yy)(xx + yy + 2 − 3x)² = 4` (`equation`), and it is not a
circle (`not_circle`).

**Limits.** One curve is given here, not Euler's infinite family.
-/

namespace Euler.E783

open Real MvPolynomial

/-- Euler's distance `z = b + cos ω`, for `b = 2/√3 = 2√3/3`. -/
noncomputable def r (ω : ℝ) : ℝ := 2 * √3 / 3 + cos ω

/-- The abscissa. -/
noncomputable def x (ω : ℝ) : ℝ :=
  (cos ω ^ 3 + 2 * √3 * cos ω ^ 2 + 6 * cos ω + 2 * √3) / (3 * r ω)

/-- The applicate. -/
noncomputable def y (ω : ℝ) : ℝ :=
  sin ω * (cos ω ^ 2 + 2 * √3 * cos ω + 2) / (3 * r ω)

theorem sqrt_three_sq : √3 ^ 2 = 3 := sq_sqrt (by norm_num)

theorem r_pos (ω : ℝ) : 0 < r ω := by
  have h : 3 / 2 < √3 := by rw [lt_sqrt] <;> norm_num
  unfold r
  linarith [neg_one_le_cos ω]

/-- `3xr = r³ + 2r − 2√3/9`. -/
theorem x_mul (ω : ℝ) : 3 * x ω * r ω = r ω ^ 3 + 2 * r ω - 2 * √3 / 9 := by
  have h := (r_pos ω).ne'
  have h3 := sqrt_three_sq
  rw [x, mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (by positivity), r]
  linear_combination (-(3 * (2 * √3 / 3 + cos ω)) * (4 / 3 * cos ω + 8 / 27 * √3)) * h3

/-- **E783, § 4**: `r` is the distance from the fixed point. -/
theorem sq_add_sq (ω : ℝ) : x ω ^ 2 + y ω ^ 2 = r ω ^ 2 := by
  have h := (r_pos ω).ne'
  have h3 := sqrt_three_sq
  have hs := sin_sq_add_cos_sq ω
  rw [x, y, div_pow, div_pow, ← add_div, div_eq_iff (by positivity), mul_pow, sin_sq, r]
  linear_combination (-12*cos ω^2 - 32*cos ω*√3/3 - 16*√3^2/9 - 4/3) * h3

theorem hasDerivAt_r (ω : ℝ) : HasDerivAt r (-sin ω) ω := (hasDerivAt_cos ω).const_add _

theorem hasDerivAt_x (ω : ℝ) : HasDerivAt x (sin ω * (cos ω ^ 3 + 2 * √3 * cos ω ^ 2 + 6 * cos ω
    + 2 * √3 - (3 * cos ω ^ 2 + 4 * √3 * cos ω + 6) * r ω) / (3 * r ω ^ 2)) ω := by
  have hc := hasDerivAt_cos ω
  have h := (r_pos ω).ne'
  refine ((((hc.pow 3).add ((hc.pow 2).const_mul (2 * √3))).add (hc.const_mul 6)).add_const
    (2 * √3)).div ((hasDerivAt_r ω).const_mul 3) (by positivity) |>.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

theorem hasDerivAt_y (ω : ℝ) : HasDerivAt y (((cos ω * (cos ω ^ 2 + 2 * √3 * cos ω + 2)
    - sin ω ^ 2 * (2 * cos ω + 2 * √3)) * r ω + sin ω ^ 2 * (cos ω ^ 2 + 2 * √3 * cos ω + 2))
    / (3 * r ω ^ 2)) ω := by
  have hc := hasDerivAt_cos ω
  have h := (r_pos ω).ne'
  refine ((hasDerivAt_sin ω).mul (((hc.pow 2).add (hc.const_mul (2 * √3))).add_const 2)).div
    ((hasDerivAt_r ω).const_mul 3) (by positivity) |>.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
  field_simp
  push_cast
  ring

/-- The element of the arc is `dω`. -/
theorem speed (ω : ℝ) : √(deriv x ω ^ 2 + deriv y ω ^ 2) = 1 := by
  have h := (r_pos ω).ne'
  have h3 := sqrt_three_sq
  rw [sqrt_eq_one, (hasDerivAt_x ω).deriv, (hasDerivAt_y ω).deriv, div_pow, div_pow, ← add_div,
    div_eq_iff (by positivity), one_mul, mul_pow, sin_sq, r]
  linear_combination (4 / 3 * cos ω ^ 2 - 4 / 3) * h3

/-- **E783, § 6**: the arc of the curve from `s` to `t` is `t − s`, the arc of a circle of
radius `1`. -/
@[euler "E783, 115–116"]
theorem arc_eq (s t : ℝ) : ∫ ω in s..t, √(deriv x ω ^ 2 + deriv y ω ^ 2) = t - s := by
  simp [speed]

/-- The equation of the curve. -/
theorem equation (ω : ℝ) :
    27 * (x ω ^ 2 + y ω ^ 2) * (x ω ^ 2 + y ω ^ 2 + 2 - 3 * x ω) ^ 2 = 4 := by
  rw [sq_add_sq]
  have h := x_mul ω
  have h3 := sqrt_three_sq
  have e : r ω * (r ω ^ 2 + 2 - 3 * x ω) = 2 * √3 / 9 := by linear_combination -h
  calc 27 * r ω ^ 2 * (r ω ^ 2 + 2 - 3 * x ω) ^ 2
      = 27 * (r ω * (r ω ^ 2 + 2 - 3 * x ω)) ^ 2 := by ring
    _ = 4 := by rw [e]; linear_combination 4 / 3 * h3

/-- The curve is not contained in a circle: it passes through `(1 ± 2/√3, 0)` and
`(1, ± 1/√3)`. -/
theorem not_circle : ¬ ∃ a b k : ℝ, ∀ ω, (x ω - a) ^ 2 + (y ω - b) ^ 2 = k := by
  rintro ⟨a, b, k, h⟩
  have h3 := sqrt_three_sq
  have hs : 0 < √3 := by positivity
  have hn : 2 * √3 - 3 ≠ 0 := by
    have : 3 / 2 < √3 := by rw [lt_sqrt] <;> norm_num
    linarith
  have x0 : x 0 = 1 + 2 * √3 / 3 := by
    rw [x, r, cos_zero, div_eq_iff (by positivity)]; linear_combination -4 / 3 * h3
  have xp : x π = 1 - 2 * √3 / 3 := by
    rw [x, r, cos_pi, div_eq_iff (fun h' ↦ hn (by linarith))]; linear_combination 4 / 3 * h3
  have xq : x (π / 2) = 1 := by
    rw [x, r, cos_pi_div_two, div_eq_iff (by positivity)]; ring
  have xm : x (-(π / 2)) = 1 := by
    rw [x, r, cos_neg, cos_pi_div_two, div_eq_iff (by positivity)]; ring
  have y0 : y 0 = 0 := by simp [y]
  have yp : y π = 0 := by simp [y]
  have yq : y (π / 2) = √3 / 3 := by
    rw [y, r, cos_pi_div_two, sin_pi_div_two, div_eq_iff (by positivity)]
    linear_combination -2 / 3 * h3
  have ym : y (-(π / 2)) = -(√3 / 3) := by
    rw [y, r, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, div_eq_iff (by positivity)]
    linear_combination 2 / 3 * h3
  have e0 := h 0
  have e1 := h π
  have e2 := h (π / 2)
  have e3 := h (-(π / 2))
  rw [x0, y0] at e0
  rw [xp, yp] at e1
  rw [xq, yq] at e2
  rw [xm, ym] at e3
  nlinarith

/-- **E590, Theorem II (p. 82) is false**, as Euler says in E783: there is an algebraic curve,
not a circle, whose arc from the parameter `s` to the parameter `t` is always `t − s`. -/
@[euler "E783, 114–116", euler "E590, 82"]
theorem theorem_two_false : ∃ x y : ℝ → ℝ, Differentiable ℝ x ∧ Differentiable ℝ y ∧
    (∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ ω, eval ![x ω, y ω] P = 0) ∧
    (∀ s t, ∫ ω in s..t, √(deriv x ω ^ 2 + deriv y ω ^ 2) = t - s) ∧
    ¬ ∃ a b k : ℝ, ∀ ω, (x ω - a) ^ 2 + (y ω - b) ^ 2 = k := by
  refine ⟨x, y, fun ω ↦ (hasDerivAt_x ω).differentiableAt,
    fun ω ↦ (hasDerivAt_y ω).differentiableAt,
    ⟨27 * (X 0 ^ 2 + X 1 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 + 2 - 3 * X 0) ^ 2 - 4, fun h ↦ ?_,
      fun ω ↦ ?_⟩, arc_eq, not_circle⟩
  · have := congrArg (eval ![(0 : ℝ), 0]) h
    norm_num at this
  · simpa [sub_eq_zero] using equation ω

end Euler.E783
