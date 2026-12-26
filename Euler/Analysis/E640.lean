/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E421
import Euler.Attr

@[expose] public section

/-!
# Euler, E640: two numerical slips on the integrals `(p, q)` (§ 35, p. 107; § 46, p. 117)

Leonhard Euler, « Comparatio valorum formulae integralis `∫ x^(p−1) dx/ⁿ√(1 − xⁿ)^(n−q)` a termino
`x = 0` vsque ad `x = 1` extensae », Nova Acta academiae scientiarum imperialis Petropolitanae 5
(1789), pp. 86–117.

**What the pages state.** `(p, q)` is the integral of the title. For `n = 6` the ratio of `(1, 1)`
to `(1, 3)`, and that of `3(4, 5)` to `(2, 5)`, is `2`, and that of `(1, 4)` to `(1, 3)` is `2/√3`
(p. 107). For `n = 3` the value of `(1, 1)` is `2,22582` (p. 117).

**What this file proves.** The first two ratios are `∛4` and the third is `2/(√3·∛2)` (`page_107`).
For `n = 3` the product `(1, 1)(2, 2)` is `2π/(3√3)`, as Euler has it, and `(1, 1)` is less than `2`
(`page_117`).

**Limits.** The integrals are written with the function `Γ` by E421.
-/

open Real MeasureTheory

namespace Euler.E640

/-- Euler's `(p, q)` for the exponent `n`. -/
noncomputable def I (n p q : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x ^ n) ^ (q / n - 1)

theorem I_eq {n p q : ℝ} (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) :
    I n p q = Gamma (p / n) * Gamma (q / n) / Gamma (p / n + q / n) / n :=
  E421.beta hp (by positivity) hn

/-- The doubling formula for `Γ(1/6)`, `Γ(1/3)`, `Γ(2/3)` and for `Γ(1/3)`, `Γ(2/3)`, `Γ(5/6)`. -/
theorem double (s : ℝ) : Gamma s * Gamma (s + 1 / 2) = Gamma (2 * s) * 2 ^ (1 - 2 * s) * √π :=
  Gamma_mul_Gamma_add_half s

/-- **§ 35, p. 107**: `(1, 1) = ∛4·(1, 3)` for `n = 6`. -/
@[euler "E640, 107"]
theorem page_107 : I 6 1 1 = 2 ^ (2 / 3 : ℝ) * I 6 1 3 := by
  rw [I_eq (by norm_num) (by norm_num) (by norm_num), I_eq (by norm_num) (by norm_num)
    (by norm_num)]
  have h := double (1 / 6)
  rw [show (1 / 6 + 1 / 2 : ℝ) = 2 / 3 by norm_num, show (2 * (1 / 6) : ℝ) = 1 / 3 by norm_num,
    show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] at h
  rw [show (1 / 6 + 1 / 6 : ℝ) = 1 / 3 by norm_num, show (3 / 6 : ℝ) = 1 / 2 by norm_num,
    show (1 / 6 + 1 / 2 : ℝ) = 2 / 3 by norm_num, Gamma_one_half_eq]
  have g1 := (Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)).ne'
  have g2 := (Gamma_pos_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)).ne'
  field_simp
  linear_combination h

/-- **§ 35, p. 107**: `3(4, 5) = ∛4·(2, 5)` for `n = 6`. -/
@[euler "E640, 107"]
theorem second : 3 * I 6 4 5 = 2 ^ (2 / 3 : ℝ) * I 6 2 5 := by
  rw [I_eq (by norm_num) (by norm_num) (by norm_num), I_eq (by norm_num) (by norm_num)
    (by norm_num)]
  have h := double (1 / 6)
  rw [show (1 / 6 + 1 / 2 : ℝ) = 2 / 3 by norm_num, show (2 * (1 / 6) : ℝ) = 1 / 3 by norm_num,
    show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] at h
  have g4 := Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  have g5 := Gamma_add_one (show (1 / 6 : ℝ) ≠ 0 by norm_num)
  rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, Gamma_one_half_eq] at g4
  rw [show (1 / 6 + 1 : ℝ) = 7 / 6 by norm_num] at g5
  rw [show (4 / 6 + 5 / 6 : ℝ) = 3 / 2 by norm_num, show (2 / 6 + 5 / 6 : ℝ) = 7 / 6 by norm_num,
    show (4 / 6 : ℝ) = 2 / 3 by norm_num, show (2 / 6 : ℝ) = 1 / 3 by norm_num, g4, g5]
  have g1 := (Gamma_pos_of_pos (show (0 : ℝ) < 1 / 6 by norm_num)).ne'
  have g2 := (Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)).ne'
  have g3 := (sqrt_pos.2 pi_pos).ne'
  field_simp
  linear_combination 6 * h

/-- **§ 35, p. 107**: `(1, 4)` is less than `(1, 3)`, and not greater. -/
@[euler "E640, 107"]
theorem third : √3 * 2 ^ (1 / 3 : ℝ) * I 6 1 4 = 2 * I 6 1 3 := by
  rw [I_eq (by norm_num) (by norm_num) (by norm_num), I_eq (by norm_num) (by norm_num)
    (by norm_num)]
  have h := double (1 / 3)
  have r := Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 / 3 + 1 / 2 : ℝ) = 5 / 6 by norm_num, show (2 * (1 / 3) : ℝ) = 2 / 3 by norm_num,
    show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num] at h
  rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    sin_pi_div_three] at r
  rw [show (1 / 6 + 4 / 6 : ℝ) = 5 / 6 by norm_num, show (1 / 6 + 3 / 6 : ℝ) = 2 / 3 by norm_num,
    show (4 / 6 : ℝ) = 2 / 3 by norm_num, show (3 / 6 : ℝ) = 1 / 2 by norm_num, Gamma_one_half_eq]
  have g1 := (Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)).ne'
  have g2 := (Gamma_pos_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)).ne'
  have g5 := (Gamma_pos_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)).ne'
  have s3 : √(3 : ℝ) ≠ 0 := by positivity
  have sp := (sqrt_pos.2 pi_pos).ne'
  have s2 := mul_self_sqrt pi_pos.le
  rw [eq_div_iff (by positivity)] at r
  have key : √3 * 2 ^ (1 / 3 : ℝ) * Gamma (2 / 3) ^ 2 = 2 * √π * Gamma (5 / 6) := by
    have : Gamma (1 / 3) * √π * (√3 * 2 ^ (1 / 3 : ℝ) * Gamma (2 / 3) ^ 2 -
        2 * √π * Gamma (5 / 6)) = 0 := by
      linear_combination 2 * 2 ^ (1 / 3 : ℝ) * Gamma (2 / 3) * √π * r - 2 * √π * √π * h -
        2 * 2 ^ (1 / 3 : ℝ) * Gamma (2 / 3) * √π * s2
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  field_simp
  linear_combination key

/-- **p. 116**: `(1, 1)(2, 2)` for `n = 3`. -/
@[euler "E640, 116, 117"]
theorem product : I 3 1 1 * I 3 2 2 = 2 * π / (3 * √3) := by
  rw [I_eq (by norm_num) (by norm_num) (by norm_num), I_eq (by norm_num) (by norm_num)
    (by norm_num)]
  have r := Gamma_mul_Gamma_one_sub (1 / 3)
  have g4 := Gamma_add_one (show (1 / 3 : ℝ) ≠ 0 by norm_num)
  rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    sin_pi_div_three] at r
  rw [show (1 / 3 + 1 : ℝ) = 4 / 3 by norm_num] at g4
  rw [show (1 / 3 + 1 / 3 : ℝ) = 2 / 3 by norm_num, show (2 / 3 + 2 / 3 : ℝ) = 4 / 3 by norm_num,
    g4]
  have g1 := (Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)).ne'
  have g2 := (Gamma_pos_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)).ne'
  have s3 : √(3 : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)] at r
  field_simp
  linear_combination 2 * r

/-- The first terms of `1/∛(1 − t)`. -/
theorem lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    1 + t / 3 + 2 * t ^ 2 / 9 + 14 * t ^ 3 / 81 ≤ (1 - t) ^ ((2 / 3 : ℝ) - 1) := by
  have hp : 0 < 1 - t := by linarith
  set P := 1 + t / 3 + 2 * t ^ 2 / 9 + 14 * t ^ 3 / 81 with hP
  have hP0 : 0 ≤ P := by positivity
  have h : P ^ 3 * (1 - t) ≤ 1 := by
    have h2 : 531441 * (1 - P ^ 3 * (1 - t)) = t ^ 4 * (2744 * t ^ 6 + 7840 * t ^ 5 +
        18900 * t ^ 4 + 64800 * t ^ 3 + 85050 * t ^ 2 + 122472 * t + 229635) := by
      rw [hP]; ring
    have h3 : 0 ≤ t ^ 4 * (2744 * t ^ 6 + 7840 * t ^ 5 + 18900 * t ^ 4 + 64800 * t ^ 3 +
        85050 * t ^ 2 + 122472 * t + 229635) := by positivity
    linarith
  have e : (1 - t) ^ ((2 / 3 : ℝ) - 1) = (1 / (1 - t)) ^ (1 / 3 : ℝ) := by
    rw [one_div, inv_rpow hp.le, ← rpow_neg hp.le]; norm_num
  rw [e]
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  rw [← rpow_natCast ((1 / (1 - t)) ^ (1 / 3 : ℝ)) 3, ← rpow_mul (by positivity)]
  norm_num
  rw [← one_div, le_div_iff₀ hp]
  exact h

/-- **p. 117**: `(2, 2)` is greater than `0,61`, so that `(1, 1)` is less than `2`. -/
@[euler "E640, 117"]
theorem page_117 : I 3 1 1 < 2 := by
  have pI : ∀ p, 0 < p → 0 < I 3 p p := fun p hp ↦ by
    rw [I_eq (by norm_num) hp hp]
    have := Gamma_pos_of_pos (show 0 < p / 3 by positivity)
    have := Gamma_pos_of_pos (show 0 < p / 3 + p / 3 by positivity)
    positivity
  have p2 := pI 2 (by norm_num)
  have hi : IntervalIntegrable
      (fun x : ℝ ↦ x ^ ((2 : ℝ) - 1) * (1 - x ^ (3 : ℝ)) ^ ((2 / 3 : ℝ) - 1)) volume 0 1 := by
    by_contra h
    rw [I, intervalIntegral.integral_undef h] at p2
    exact lt_irrefl _ p2
  have low : 10873 / 17820 ≤ I 3 2 2 := by
    have e : ∫ x in (0 : ℝ)..1, x * (1 + x ^ 3 / 3 + 2 * (x ^ 3) ^ 2 / 9 + 14 * (x ^ 3) ^ 3 / 81) =
        10873 / 17820 := by
      have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
          (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 5 / 15 + x ^ 8 / 36 + 14 * x ^ 11 / 891)
          (x * (1 + x ^ 3 / 3 + 2 * (x ^ 3) ^ 2 / 9 + 14 * (x ^ 3) ^ 3 / 81)) x := fun x _ ↦ by
        refine ((((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_pow 5 x).div_const 15)).add
          ((hasDerivAt_pow 8 x).div_const 36)).add
          (((hasDerivAt_pow 11 x).const_mul 14).div_const 891) |>.congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
        (by apply Continuous.intervalIntegrable; fun_prop)]
      norm_num
    rw [← e, I]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop) hi fun x hx ↦ ?_
    have h3 : x ^ (3 : ℝ) = x ^ 3 := by exact_mod_cast rpow_natCast x 3
    rw [h3, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
    exact mul_le_mul_of_nonneg_left
      (lower (by have := hx.1; positivity) (pow_lt_one₀ hx.1.le hx.2 three_ne_zero)) hx.1.le
  have hp := product
  have c : 2 * π / (3 * √3) < 1.21 := by
    have h3 : 1.732 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by positivity)]
    linarith [pi_lt_d4]
  by_contra h
  have h1 := not_lt.1 h
  nlinarith

end Euler.E640
