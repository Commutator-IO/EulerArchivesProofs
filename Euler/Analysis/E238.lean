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
# Euler, E238: the own weight of a column (§§ XXXVII–XLII, p. 280)

Leonhard Euler, « Sur la force des colonnes », Mémoires de l'académie des sciences de Berlin 13
(1759), pp. 252–282.

**What the page states.** The weight `P` that begins to bend a column of the weight `Q` is less than
for a column without weight by `(ππ − 8)Q/(2ππ)`, about a tenth of `Q`.

**What this file proves.** To hold the top on the vertical a horizontal force `H` is wanted, which
Euler leaves out. For the height and the stiffness `1` the equation is `y‴ + (P + Qx)y′ + H = 0`,
with `y` and `y″` equal to `0` at both ends. From it follows `∫y″y″ dx = P∫y′y′ dx + Q∫xy′y′ dx`,
without `H` (`identity`). For the figure `y = sin πx` of the column without weight this gives
`P = ππ − ½Q` (`page_280`): the load is less by half of the own weight.

**Limits.** That `sin πx` is enough for a small `Q` is the usual first approximation and is not
proved.
-/

open Real

namespace Euler.E238

/-- **§ XLII, p. 280**: the equation multiplied by `y′` and integrated. -/
@[euler "E238, 280"]
theorem identity {y y₁ y₂ : ℝ → ℝ} {P Q H : ℝ} (h1 : ∀ x, HasDerivAt y (y₁ x) x)
    (h2 : ∀ x, HasDerivAt y₁ (y₂ x) x)
    (h3 : ∀ x, HasDerivAt y₂ (-((P + Q * x) * y₁ x + H)) x)
    (a : y 0 = 0) (b : y 1 = 0) (c : y₂ 0 = 0) (d : y₂ 1 = 0) :
    ∫ x in (0 : ℝ)..1, y₂ x ^ 2 = P * (∫ x in (0 : ℝ)..1, y₁ x ^ 2) +
      Q * ∫ x in (0 : ℝ)..1, x * y₁ x ^ 2 := by
  have c1 : Continuous y₁ := continuous_iff_continuousAt.2 fun x ↦ (h2 x).continuousAt
  have c2 : Continuous y₂ := continuous_iff_continuousAt.2 fun x ↦ (h3 x).continuousAt
  have i {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hf.intervalIntegrable 0 1
  have e1 : ∫ x in (0 : ℝ)..1, y₁ x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h1 x) (i c1), a, b, sub_zero]
  have e2 : ∫ x in (0 : ℝ)..1,
      (y₂ x ^ 2 - (P * y₁ x ^ 2 + Q * (x * y₁ x ^ 2)) - H * y₁ x) = 0 := by
    have g : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ y₂ x * y₁ x)
        (y₂ x ^ 2 - (P * y₁ x ^ 2 + Q * (x * y₁ x ^ 2)) - H * y₁ x) x := fun x _ ↦
      ((h3 x).fun_mul (h2 x)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt g (i (by fun_prop)), c, d]
    ring
  rw [intervalIntegral.integral_sub (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_sub (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_add (i (by fun_prop)) (i (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, e1] at e2
  linarith

/-- **§ XLII, p. 280**: the condition for `y = sin πx`. -/
@[euler "E238, 280"]
theorem page_280 {P Q : ℝ} (h : ∫ x in (0 : ℝ)..1, (-π ^ 2 * sin (π * x)) ^ 2 =
      P * (∫ x in (0 : ℝ)..1, (π * cos (π * x)) ^ 2) +
      Q * ∫ x in (0 : ℝ)..1, x * (π * cos (π * x)) ^ 2) : P = π ^ 2 - Q / 2 := by
  have hp := pi_pos
  have l : ∀ x : ℝ, HasDerivAt (fun x ↦ 2 * π * x) (2 * π) x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul (2 * π)
  have ds : ∀ x : ℝ, cos (2 * π * x) = 2 * cos (π * x) ^ 2 - 1 := fun x ↦ by
    rw [← cos_two_mul]; congr 1; ring
  have e1 : ∫ x in (0 : ℝ)..1, (-π ^ 2 * sin (π * x)) ^ 2 = π ^ 4 / 2 := by
    have g : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun x ↦ π ^ 4 * (x / 2 - sin (2 * π * x) / (4 * π))) ((-π ^ 2 * sin (π * x)) ^ 2) x := by
      intro x _
      refine ((((hasDerivAt_id' x).div_const 2).fun_sub
        ((l x).sin.div_const (4 * π))).const_mul (π ^ 4)).congr_deriv ?_
      have := sin_sq_add_cos_sq (π * x)
      rw [ds, mul_pow, show sin (π * x) ^ 2 = 1 - cos (π * x) ^ 2 by linarith]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt g
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
    ring
  have e2 : ∫ x in (0 : ℝ)..1, (π * cos (π * x)) ^ 2 = π ^ 2 / 2 := by
    have g : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun x ↦ π ^ 2 * (x / 2 + sin (2 * π * x) / (4 * π))) ((π * cos (π * x)) ^ 2) x := by
      intro x _
      refine ((((hasDerivAt_id' x).div_const 2).fun_add
        ((l x).sin.div_const (4 * π))).const_mul (π ^ 2)).congr_deriv ?_
      rw [ds]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt g
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
    ring
  have e3 : ∫ x in (0 : ℝ)..1, x * (π * cos (π * x)) ^ 2 = π ^ 2 / 4 := by
    have g : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
        (fun x ↦ π ^ 2 * (x ^ 2 / 4 + x * sin (2 * π * x) / (4 * π) +
          cos (2 * π * x) / (8 * π ^ 2))) (x * (π * cos (π * x)) ^ 2) x := by
      intro x _
      refine (((((hasDerivAt_pow 2 x).div_const 4).fun_add
        (((hasDerivAt_id' x).fun_mul (l x).sin).div_const (4 * π))).fun_add
        ((l x).cos.div_const (8 * π ^ 2))).const_mul (π ^ 2)).congr_deriv ?_
      rw [ds]
      field_simp
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt g
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
    field_simp
    ring
  rw [e1, e2, e3] at h
  have : π ^ 2 * (P - (π ^ 2 - Q / 2)) = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]

end Euler.E238
