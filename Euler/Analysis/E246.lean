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
# Euler, E246: sums of sines and cosines by complex numbers (§§ 49–51, pp. 200–202)

Leonhard Euler, « Subsidium calculi sinuum », Novi Commentarii academiae scientiarum Petropolitanae
5 (1754/55, printed 1760), pp. 164–204.

**What the pages state.** From the geometric series, by putting `cos φ ± √−1 sin φ` for the
variable:
`cos φ + a cos 2φ + aa cos 3φ + ⋯ = (cos φ − a)/(1 − 2a cos φ + aa)`, and the same with sines,
where the numerator is `sin φ`. Euler then puts `a = 1` and `a = −1`.

**What this file proves.** The two sums for `|a| < 1` (`hasSum_cos`, `hasSum_sin`), and that for
`a = 1` the right side of the first is `−1/2`, whatever `φ` is (`cos_at_one`).

**Limits.** For `a = ±1` the series do not converge; Euler's values are the limits.
-/

namespace Euler.E246

open Complex

theorem denominator (a φ : ℝ) : (1 - a * exp (φ * I)) * (1 - a * exp (-φ * I)) =
    ((1 - 2 * a * Real.cos φ + a ^ 2 : ℝ) : ℂ) := by
  have h : exp (φ * I) * exp (-φ * I) = 1 := by rw [← exp_add]; simp
  have h2 : exp (φ * I) + exp (-φ * I) = 2 * Real.cos φ := by
    rw [ofReal_cos, Complex.cos]; ring
  push_cast at h2 ⊢
  linear_combination a ^ 2 * h - a * h2

theorem denominator_pos {a : ℝ} (ha : |a| < 1) (φ : ℝ) : 0 < 1 - 2 * a * Real.cos φ + a ^ 2 := by
  have h := abs_lt.mp ha
  nlinarith [sq_nonneg (a - Real.cos φ), Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.sin φ),
    sq_nonneg (a * Real.cos φ - 1), Real.cos_sq_le_one φ, mul_pos (by linarith : 0 < 1 - a)
      (by linarith : 0 < 1 + a)]

/-- The geometric series for `e^(iφ)`. -/
theorem hasSum_exp {a : ℝ} (ha : |a| < 1) (φ : ℝ) :
    HasSum (fun k : ℕ ↦ (a : ℂ) ^ k * exp ((k + 1) * φ * I))
      (((Real.cos φ - a) / (1 - 2 * a * Real.cos φ + a ^ 2) : ℝ) +
        ((Real.sin φ / (1 - 2 * a * Real.cos φ + a ^ 2) : ℝ) : ℂ) * I) := by
  have hn : ‖(a : ℂ) * exp (φ * I)‖ < 1 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]; exact ha
  have h := (hasSum_geometric_of_norm_lt_one hn).mul_left (exp (φ * I))
  have hD := (denominator_pos ha φ).ne'
  have hD' : ((1 - 2 * a * Real.cos φ + a ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
  convert h using 1
  · funext k
    rw [mul_pow, ← exp_natCast_mul, mul_left_comm, ← exp_add]
    ring_nf
  · have hd := denominator a φ
    have h1 : 1 - (a : ℂ) * exp (φ * I) ≠ 0 := fun h0 ↦ hD' (by rw [← hd, h0, zero_mul])
    rw [← div_eq_mul_inv, eq_div_iff h1, ofReal_div, ofReal_div]
    have he : exp (φ * I) = Real.cos φ + Real.sin φ * I := by
      rw [exp_mul_I, ofReal_cos, ofReal_sin]
    have hsc : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq φ
    rw [div_mul_eq_mul_div, ← add_div, div_mul_eq_mul_div, div_eq_iff hD', he]
    push_cast at hsc ⊢
    linear_combination (-(a : ℂ) * Complex.sin φ ^ 2) * I_sq + (a : ℂ) * hsc

/-- **p. 201, § 50**: the sum of the cosines. -/
@[euler "E246, 200–201"]
theorem hasSum_cos {a : ℝ} (ha : |a| < 1) (φ : ℝ) :
    HasSum (fun k : ℕ ↦ a ^ k * Real.cos ((k + 1) * φ))
      ((Real.cos φ - a) / (1 - 2 * a * Real.cos φ + a ^ 2)) := by
  have h := hasSum_re (hasSum_exp ha φ)
  convert h using 1
  · funext k
    rw [← ofReal_pow, re_ofReal_mul,
      show ((k : ℂ) + 1) * φ * I = (((k + 1) * φ : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_re]
  · simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- **p. 201, § 50**: the sum of the sines. -/
@[euler "E246, 200–201"]
theorem hasSum_sin {a : ℝ} (ha : |a| < 1) (φ : ℝ) :
    HasSum (fun k : ℕ ↦ a ^ k * Real.sin ((k + 1) * φ))
      (Real.sin φ / (1 - 2 * a * Real.cos φ + a ^ 2)) := by
  have h := hasSum_im (hasSum_exp ha φ)
  convert h using 1
  · funext k
    rw [← ofReal_pow, im_ofReal_mul,
      show ((k : ℂ) + 1) * φ * I = (((k + 1) * φ : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_im]
  · simp only [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

/-- **p. 202, § 51**: for `a = 1` the right side is `−1/2`, except when `cos φ = 1`. -/
@[euler "E246, 202"]
theorem cos_at_one {φ : ℝ} (h : Real.cos φ ≠ 1) :
    (Real.cos φ - 1) / (1 - 2 * 1 * Real.cos φ + 1 ^ 2) = -1 / 2 := by
  have : 1 - 2 * 1 * Real.cos φ + 1 ^ 2 ≠ 0 := fun h0 ↦ h (by linarith)
  rw [div_eq_div_iff this two_ne_zero]
  ring

end Euler.E246
