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
# Euler, E110: is a floating body stable about every axis? (§§ 287, 304–307, pp. 121, 130–131)

Leonhard Euler, « Scientia navalis », pars prior, Petropoli 1749.

**What the pages state.** The stability of a floating body about a horizontal axis is
`M (GO + I/V)` (§ 290): `M` is its weight, `V` the volume under water, `GO` the height of the
centre of that volume above the centre of gravity, `I` the moment of the section of the water
about the parallel axis through its centre. § 287 says that a body stable about two horizontal
axes at right angles is stable about all the others. § 307 adds that the two axes have to be the
principal ones, of the greatest and the least stability.

**What this file proves.** For a rectangular section `A × B`, the moment about an axis of
direction `(c, s)` is `(A³B s² + AB³ c²)/12` (`moment_eq`). Hence § 305, stability about the axes
parallel to the sides gives stability about all (`stable_of_sides`), and Euler's formula for the
diagonal in § 307 (`diagonal`). § 287 as it is stated is false (`not_stable`): a homogeneous beam
`4 × 1 × 1`, half as heavy as water, is stable about the two horizontal axes at 45° to its length
and unstable about its length.


**The resistance of a curve (p. 242).** The integral of p. 239 is reduced with wrong coefficients.
The right reduction is `resistance` (`page_242`); the printed one would give the whole curve a
smaller resistance than its chord has, and in truth it has a greater (`whole_curve`).

**Limits.** The formula of § 290 is taken from the page. Euler supplies the missing condition
himself in § 307. I have not seen the notes of the Opera Omnia (II.18) on this work.
-/

namespace Euler.E110

/-- The moment of a rectangle with sides `A` along `x` and `B` along `y`, about the line through
its centre with the direction `(c, s)`. -/
noncomputable def moment (A B c s : ℝ) : ℝ :=
  ∫ x in (-(A / 2))..(A / 2), ∫ y in (-(B / 2))..(B / 2), (x * s - y * c) ^ 2

/-- The stability `M (GO + I/V)` of § 290, for a rectangular section of the water. -/
noncomputable def stability (M GO V A B c s : ℝ) : ℝ := M * (GO + moment A B c s / V)

theorem moment_eq (A B c s : ℝ) :
    moment A B c s = (A ^ 3 * B * s ^ 2 + A * B ^ 3 * c ^ 2) / 12 := by
  have h1 : ∀ x : ℝ, ∫ y in (-(B / 2))..(B / 2), (x * s - y * c) ^ 2 =
      B * s ^ 2 * x ^ 2 + B ^ 3 * c ^ 2 / 12 := by
    intro x
    have h : ∀ y ∈ Set.uIcc (-(B / 2)) (B / 2),
        HasDerivAt (fun y => x ^ 2 * s ^ 2 * y - x * s * c * y ^ 2 + c ^ 2 * y ^ 3 / 3)
          ((x * s - y * c) ^ 2) y := by
      intro y _
      have := (((hasDerivAt_id y).const_mul (x ^ 2 * s ^ 2)).sub
        ((hasDerivAt_pow 2 y).const_mul (x * s * c))).add
          (((hasDerivAt_pow 3 y).const_mul (c ^ 2)).div_const 3)
      exact this.congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have h : ∀ x ∈ Set.uIcc (-(A / 2)) (A / 2),
      HasDerivAt (fun x => B * s ^ 2 * (x ^ 3 / 3) + B ^ 3 * c ^ 2 / 12 * x)
        (B * s ^ 2 * x ^ 2 + B ^ 3 * c ^ 2 / 12) x := by
    intro x _
    have := (((hasDerivAt_pow 3 x).div_const 3).const_mul (B * s ^ 2)).add
      ((hasDerivAt_id x).const_mul (B ^ 3 * c ^ 2 / 12))
    exact this.congr_deriv (by push_cast; ring)
  rw [moment]
  simp only [h1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The stability about any axis is a mean of the two about the axes parallel to the sides. -/
theorem stability_eq {M GO V A B c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    stability M GO V A B c s =
      c ^ 2 * stability M GO V A B 1 0 + s ^ 2 * stability M GO V A B 0 1 := by
  simp only [stability, moment_eq]
  linear_combination -(M * GO) * h

/-- **§ 305**: a body stable about the axes parallel to the sides is stable about all axes. -/
@[euler "E110, 130"]
theorem stable_of_sides {M GO V A B : ℝ} (h1 : 0 < stability M GO V A B 1 0)
    (h2 : 0 < stability M GO V A B 0 1) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    0 < stability M GO V A B c s := by
  rw [stability_eq h]
  rcases eq_or_ne c 0 with rfl | hc
  · have : s ^ 2 = 1 := by linarith
    rw [this]; linarith
  · have := mul_pos (pow_pos (abs_pos.2 hc) 2) h1
    rw [sq_abs] at this
    exact add_pos_of_pos_of_nonneg this (mul_nonneg (sq_nonneg s) h2.le)

/-- **§ 307**: the stability about the diagonal of the rectangle. -/
@[euler "E110, 131"]
theorem diagonal {M GO V A B : ℝ} (hA : 0 < A) :
    stability M GO V A B (A / √(A ^ 2 + B ^ 2)) (B / √(A ^ 2 + B ^ 2)) =
      M * (GO + A ^ 3 * B ^ 3 / (6 * V * (A ^ 2 + B ^ 2))) := by
  have h : 0 < A ^ 2 + B ^ 2 := by positivity
  rw [stability, moment_eq, div_pow, div_pow, Real.sq_sqrt h.le]
  congr 2
  rcases eq_or_ne V 0 with rfl | hV
  · simp
  · field_simp
    ring

/-- **§ 287 is false as stated**: a beam of length 4, breadth 1 and height 1, half as heavy as
water (`V = 2`, `GO = -1/4`), is stable about the two horizontal axes at 45° to its length, which
are at right angles, but unstable about its length. -/
@[euler "E110, 121"]
theorem not_stable {M : ℝ} (hM : 0 < M) :
    0 < stability M (-1 / 4) 2 4 1 (1 / √2) (1 / √2) ∧
      0 < stability M (-1 / 4) 2 4 1 (-(1 / √2)) (1 / √2) ∧
      stability M (-1 / 4) 2 4 1 1 0 < 0 := by
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [stability, moment_eq, neg_sq, div_pow, h]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> linarith

/-- **§ 537, p. 242**: the integral `2p⁵/(1 + pp)³ − 4∫p⁴dp/(1 + pp)⁴` of p. 239, reduced. -/
noncomputable def resistance (p : ℝ) : ℝ :=
  (1 / 4 * p + 2 / 3 * p ^ 3 + 7 / 4 * p ^ 5) / (1 + p ^ 2) ^ 3 - 1 / 4 * Real.arctan p

/-- The reduction that is printed. -/
noncomputable def printed (p : ℝ) : ℝ :=
  (1 / 2 * p + 7 / 6 * p ^ 3 + 2 * p ^ 5) / (1 + p ^ 2) ^ 3 - 1 / 2 * Real.arctan p

/-- **p. 242**: `resistance` has the differential of the form of p. 239, and is `0` for `p = 0`. -/
@[euler "E110, 239, 242"]
theorem page_242 (p : ℝ) : resistance 0 = 0 ∧ HasDerivAt resistance
    ((10 * p ^ 4 * (1 + p ^ 2) - 12 * p ^ 6) / (1 + p ^ 2) ^ 4 - 4 * (p ^ 4 / (1 + p ^ 2) ^ 4)) p ∧
    HasDerivAt (fun p : ℝ ↦ 2 * p ^ 5 / (1 + p ^ 2) ^ 3)
      ((10 * p ^ 4 * (1 + p ^ 2) - 12 * p ^ 6) / (1 + p ^ 2) ^ 4) p := by
  have h0 : 1 + p ^ 2 ≠ 0 := by positivity
  have d2 : HasDerivAt (fun p : ℝ ↦ 1 + p ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).const_add 1
  have dd := d2.fun_pow 3
  refine ⟨by norm_num [resistance], ?_, ?_⟩
  · have n : HasDerivAt (fun p : ℝ ↦ 1 / 4 * p + 2 / 3 * p ^ 3 + 7 / 4 * p ^ 5)
        (1 / 4 + 2 * p ^ 2 + 35 / 4 * p ^ 4) p := by
      refine ((((hasDerivAt_id' p).const_mul (1 / 4)).fun_add
        ((hasDerivAt_pow 3 p).const_mul (2 / 3))).fun_add
        ((hasDerivAt_pow 5 p).const_mul (7 / 4))).congr_deriv ?_
      norm_num
      ring
    refine ((n.fun_div dd (pow_ne_zero 3 h0)).fun_sub
      ((Real.hasDerivAt_arctan p).const_mul (1 / 4))).congr_deriv ?_
    norm_num
    field_simp
    ring
  · have n : HasDerivAt (fun p : ℝ ↦ 2 * p ^ 5) (10 * p ^ 4) p :=
      ((hasDerivAt_pow 5 p).const_mul 2).congr_deriv (by norm_num; ring)
    refine (n.fun_div dd (pow_ne_zero 3 h0)).congr_deriv ?_
    norm_num
    field_simp
    ring

/-- **p. 242**: for the whole curve, `p = √3`. The chord has the resistance `3√3/32`; the curve
would have less than this by the printed value, and has more by the right one. -/
@[euler "E110, 242"]
theorem whole_curve : resistance √3 = 9 * √3 / 32 - Real.pi / 12 ∧
    printed √3 = 11 * √3 / 32 - Real.pi / 6 ∧
    printed √3 < 3 * √3 / 32 ∧ 3 * √3 / 32 < resistance √3 := by
  have h2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : √(3 : ℝ) ^ 3 = 3 * √3 := by rw [pow_succ, h2]
  have h5 : √(3 : ℝ) ^ 5 = 9 * √3 := by
    rw [show √(3 : ℝ) ^ 5 = (√3 ^ 2) ^ 2 * √3 by ring, h2]; norm_num
  have a : resistance √3 = 9 * √3 / 32 - Real.pi / 12 := by
    unfold resistance; rw [h2, h3, h5, Real.arctan_sqrt_three]; ring
  have b : printed √3 = 11 * √3 / 32 - Real.pi / 6 := by
    unfold printed; rw [h2, h3, h5, Real.arctan_sqrt_three]; ring
  have l : 1.732 < √(3 : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : √(3 : ℝ) < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  refine ⟨a, b, ?_, ?_⟩
  · rw [b]; linarith
  · rw [a]; linarith

end Euler.E110
