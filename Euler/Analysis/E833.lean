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
# Euler, E833: the « greatest paradox » of Segner's wheel (§§ 15, 42–44, pp. 157, 171–173)

Leonhard Euler, « Détermination de l'effet d'une machine hydraulique inventée par Mr. Segner »,
written 1752, Opera postuma 2 (1862), pp. 146–173.

**What the pages state.** Water runs through tubes turning about the axis `O`; at the arc `s` the
distance is `y`, the angle `AMO` has the sine `y dx/(a ds)`. The pressure in the tube « se détruit
elle-même » and gives no moment (p. 157). Bending the tubes then adds to the moment the term
`Mu/aa`, `M = ∫ yy zz sin 2AMO ds` (p. 159). By this term the machine of § 44 lifts three times the
water it spends, « ce qui est le plus grand paradoxe, dont il s'agirait de trouver la solution ».

**What this file proves.** In a tube of constant width `ff` the pressure is `p = −(bb − yy)u/aa`
(p. 164). On an element of radius of curvature `r` it gives the moment `ff p y dy/r`, and
`y dy/r = d(yy dx/(a ds))` (p. 157). The moment of the pressure on the whole tube is then
`−Mu/aa` (`wall_moment`), and takes away exactly the term found (`no_gain`). In the example the
weight is more than three times the water spent with that term (`paradox`), and less than it
without (`paradox_solved`). Without the term this is so whatever the data (`never_more`).

**Limits.** The state of uniform motion; `dx/ds = 0` at `A`, where the tube leaves along the radius,
and no pressure at the mouth, as in the text. The example keeps the printed discharge, which is half
the right one: weight and water are both proportional to it. -/

namespace Euler.E833

open Real intervalIntegral

/-- The setting: `y` the distance to the axis, `w = dφ/ds` with `x = aφ`, both functions of the arc
`s` of a tube of length `l`. `M = ∫ yy ff sin 2AMO ds`, for `sin AMO = yw` and `cos AMO = dy/ds`. -/
noncomputable def M (ff l : ℝ) (y w : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..l, y s ^ 2 * ff * (2 * (y s * w s) * deriv y s)

/-- The pressure of p. 164, for a tube of constant width. -/
noncomputable def pressure (a b u : ℝ) (y : ℝ → ℝ) (s : ℝ) : ℝ := -((b ^ 2 - y s ^ 2) * u / a ^ 2)

/-- The moment of the pressure on the walls, `∫ ff p d(yy dx/(a ds))`, is `−Mu/aa`. -/
@[euler "E833, 171"]
theorem wall_moment (a b u ff l : ℝ) {y w : ℝ → ℝ} (hy : ContDiff ℝ 1 y) (hw : ContDiff ℝ 1 w)
    (h0 : w 0 = 0) (h1 : y l = b) :
    ∫ s in (0 : ℝ)..l, ff * pressure a b u y s * deriv (fun s ↦ y s ^ 2 * w s) s =
      -(M ff l y w * u / a ^ 2) := by
  have dy : ∀ s, HasDerivAt y (deriv y s) s := fun s ↦ (hy.differentiable one_ne_zero s).hasDerivAt
  have hv : ContDiff ℝ 1 fun s ↦ y s ^ 2 * w s := (hy.pow 2).mul hw
  have dv : ∀ s, HasDerivAt (fun s ↦ y s ^ 2 * w s) (deriv (fun s ↦ y s ^ 2 * w s) s) s :=
    fun s ↦ (hv.differentiable one_ne_zero s).hasDerivAt
  have dp : ∀ s, HasDerivAt (fun s ↦ ff * pressure a b u y s)
      (ff * (2 * y s * deriv y s * u / a ^ 2)) s := by
    intro s
    refine ((((((dy s).pow 2).const_sub (b ^ 2)).mul_const u).div_const
      (a ^ 2)).neg.const_mul ff).congr_deriv ?_
    push_cast
    ring
  have cy := hy.continuous
  have cy' := hy.continuous_deriv le_rfl
  have c1 : Continuous fun s ↦ ff * (2 * y s * deriv y s * u / a ^ 2) := by fun_prop
  rw [integral_mul_deriv_eq_deriv_mul (fun s _ ↦ dp s) (fun s _ ↦ dv s)
    (c1.intervalIntegrable _ _) ((hv.continuous_deriv le_rfl).intervalIntegrable _ _)]
  have e1 : pressure a b u y l = 0 := by simp [pressure, h1]
  rw [e1, h0, M, ← integral_mul_const, ← integral_div]
  simp only [mul_zero, zero_mul, sub_self, zero_sub]
  congr 1
  refine integral_congr fun s _ ↦ ?_
  ring

/-- With the pressure counted, the bend of the tubes adds nothing to the moment. -/
@[euler "E833, 159"]
theorem no_gain (a b u ff l : ℝ) {y w : ℝ → ℝ} (hy : ContDiff ℝ 1 y) (hw : ContDiff ℝ 1 w)
    (h0 : w 0 = 0) (h1 : y l = b) :
    M ff l y w * u / a ^ 2 +
      ∫ s in (0 : ℝ)..l, ff * pressure a b u y s * deriv (fun s ↦ y s ^ 2 * w s) s = 0 := by
  rw [wall_moment a b u ff l hy hw h0 h1, add_neg_cancel]

theorem roots_eq : √30 * √30 = 30 ∧ √30 * √6 = √180 := by
  constructor
  · exact mul_self_sqrt (by norm_num)
  · rw [← sqrt_mul (by norm_num)]
    norm_num

/-- The example of § 44: the weight is more than three times the water spent, `√180/8`. -/
@[euler "E833, 173"]
theorem paradox :
    3 * (1 / 8 * √180) < √30 / 48 * (24 * √30 + 140 / 9 * √(14 / 3) - 48 * √6) := by
  obtain ⟨h1, h2⟩ := roots_eq
  have a1 : (5.477 : ℝ) < √30 := lt_sqrt_of_sq_lt (by norm_num)
  have a2 : (2.16 : ℝ) < √(14 / 3) := lt_sqrt_of_sq_lt (by norm_num)
  have a3 : √180 < 13.417 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have a4 : 5.477 * 2.16 < √30 * √(14 / 3) := by nlinarith
  nlinarith

/-- Without the term that comes from the bend it is less than the water spent. -/
@[euler "E833, 173"]
theorem paradox_solved : √30 / 48 * (24 * √30 - 48 * √6) < 1 / 8 * √180 := by
  obtain ⟨h1, h2⟩ := roots_eq
  have a3 : 13.4 < √180 := lt_sqrt_of_sq_lt (by norm_num)
  nlinarith

/-- In general, without that term the weight `G` of § 42, lifted to the height `e` with the speed
`√i`, is never more than the water `De/√i` spent in the same time. -/
@[euler "E833, 172"]
theorem never_more {D b c e i : ℝ} (hD : 0 ≤ D) (hc : 0 < c) (he : 0 ≤ e)
    (hi : 0 < i) :
    2 * D * b * √(c ^ 2 * e + b ^ 2 * i) / c ^ 2 - 2 * b ^ 2 * D * √i / c ^ 2 ≤ D * e / √i := by
  have hj := sqrt_pos.2 hi
  have h1 : √i ^ 2 = i := sq_sqrt hi.le
  have h2 : √(c ^ 2 * e + b ^ 2 * i) ^ 2 = c ^ 2 * e + b ^ 2 * i := sq_sqrt (by positivity)
  generalize √(c ^ 2 * e + b ^ 2 * i) = R at *
  generalize √i = j at *
  rw [← sub_div, div_le_div_iff₀ (by positivity) hj]
  have h3 : D * e * c ^ 2 - (2 * D * b * R - 2 * b ^ 2 * D * j) * j = D * (R - b * j) ^ 2 := by
    linear_combination (-D) * h2 + D * b ^ 2 * h1
  nlinarith [mul_nonneg hD (sq_nonneg (R - b * j))]

end Euler.E833
