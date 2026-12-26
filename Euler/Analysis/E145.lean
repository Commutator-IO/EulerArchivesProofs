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
# Euler, E145: an elastic thread of unequal thickness (§ XXXIX, p. 186)

Leonhard Euler, « Recherches sur les plus grands et plus petits qui se trouvent dans les actions des
forces », Mémoires de l'académie des sciences de Berlin 4 (1750), pp. 149–188.

**What the page states.** The figure of an elastic thread makes `∫ds(∫X dx + A/(2rr))` a minimum. If
the mass of the element is `S ds`, one has only to write `S ds` for `ds`, provided that the
elasticity `A` is the same everywhere.

**What this file proves.** Take no forces, `A = 1`, a thread that is little bent, whose figure is
`y` with `1/r = y″`, held at both ends in place and in direction. The figure `y = x³/3`, for which
the moment `A/r = 2x` is as statics requires, makes `∫yy″ dx` a minimum (`right`). It does not make
`∫S y″y″ dx` one for `S = 1 + x` (`page_186`). So `ds` must stay in the term of the elasticity.
-/

namespace Euler.E145

/-- **§ XXXIX, p. 186**: `v` is the second differential of a displacement that keeps the ends in
place and in direction, that is `∫v dx = 0` and `∫xv dx = 0`. -/
@[euler "E145, 186"]
theorem right {v : ℝ → ℝ} (hv : Continuous v) (h1 : ∫ x in (0 : ℝ)..1, x * v x = 0) :
    ∫ x in (0 : ℝ)..1, (2 * x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, (2 * x + v x) ^ 2 := by
  have i1 : IntervalIntegrable (fun x : ℝ ↦ (2 * x) ^ 2) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun x : ℝ ↦ 4 * (x * v x)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have i3 : IntervalIntegrable (fun x : ℝ ↦ v x ^ 2) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have e : ∫ x in (0 : ℝ)..1, (2 * x + v x) ^ 2 = (∫ x in (0 : ℝ)..1, (2 * x) ^ 2) +
      (∫ x in (0 : ℝ)..1, 4 * (x * v x)) + ∫ x in (0 : ℝ)..1, v x ^ 2 := by
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have p : 0 ≤ ∫ x in (0 : ℝ)..1, v x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  rw [e, intervalIntegral.integral_const_mul, h1]
  linarith

/-- The second differential of the displacement `xx(1 − x)²`. -/
def bend (x : ℝ) : ℝ := 2 - 12 * x + 12 * x ^ 2

/-- **§ XXXIX, p. 186**: with `S = 1 + x` in the term of the elasticity the displacement
`−xx(1 − x)²/10` gives a smaller value than the figure of the thread. -/
@[euler "E145, 186"]
theorem page_186 : (∀ x, HasDerivAt (fun x ↦ x ^ 2 * (1 - x) ^ 2)
      (2 * x - 6 * x ^ 2 + 4 * x ^ 3) x ∧
      HasDerivAt (fun x ↦ 2 * x - 6 * x ^ 2 + 4 * x ^ 3) (bend x) x) ∧
    ∫ x in (0 : ℝ)..1, (1 + x) * (2 * x - 1 / 10 * bend x) ^ 2 <
      ∫ x in (0 : ℝ)..1, (1 + x) * (2 * x) ^ 2 := by
  have p : ∀ (n : ℕ) (c x : ℝ), HasDerivAt (fun x ↦ c * x ^ n) (c * (n * x ^ (n - 1))) x :=
    fun n c x ↦ (hasDerivAt_pow n x).const_mul c
  refine ⟨fun x ↦ ⟨?_, ?_⟩, ?_⟩
  · refine ((hasDerivAt_pow 2 x).fun_mul
      (((hasDerivAt_id' x).const_sub 1).fun_pow 2)).congr_deriv ?_
    norm_num
    ring
  · refine (((p 1 2 x).fun_sub (p 2 6 x)).fun_add (p 3 4 x)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by ring)
    unfold bend
    norm_num
    ring
  · unfold bend
    have e1 : ∫ x in (0 : ℝ)..1, (1 + x) * (2 * x) ^ 2 = 7 / 3 := by
      have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ 4 / 3 * x ^ 3 + 1 * x ^ 4) ((1 + x) * (2 * x) ^ 2) x :=
        fun x _ ↦ ((p 3 (4 / 3) x).fun_add (p 4 1 x)).congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
        (by apply Continuous.intervalIntegrable; fun_prop)]
      norm_num
    have e2 : ∫ x in (0 : ℝ)..1, (1 + x) * (2 * x - 1 / 10 * (2 - 12 * x + 12 * x ^ 2)) ^ 2 =
        1739 / 750 := by
      have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ 6 / 25 * x ^ 6 -
          156 / 125 * x ^ 5 + 19 / 25 * x ^ 4 + 236 / 75 * x ^ 3 - 31 / 50 * x ^ 2 + 1 / 25 * x ^ 1)
          ((1 + x) * (2 * x - 1 / 10 * (2 - 12 * x + 12 * x ^ 2)) ^ 2) x :=
        fun x _ ↦ (((((p 6 _ x).fun_sub (p 5 _ x)).fun_add (p 4 _ x)).fun_add (p 3 _ x)).fun_sub
          (p 2 _ x)).fun_add (p 1 _ x) |>.congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
        (by apply Continuous.intervalIntegrable; fun_prop)]
      norm_num
    rw [e1, e2]
    norm_num

end Euler.E145
