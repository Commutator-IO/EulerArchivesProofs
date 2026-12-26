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
# Euler, E736: `π²/6` as a product of two logarithms (§ 8, p. 30)

Leonhard Euler, « De summatione serierum in hac forma contentarum `a/1 + a²/4 + a³/9 + …` »,
Mémoires de l'Académie impériale des sciences de St. Pétersbourg 3 (1811), pp. 26–42.

**What the page states.** For `a = (1 + √−3)/2` the general formula gives
`ππ/6 = l((1 + √−3)/2)·l(−1)`.

**What this file proves.** The product is never `ππ/6`, whatever values are taken of the two
logarithms (`page_30`). With the least values, `πi/3` and `πi`, it is `−ππ/3`, and
`ππ/6 = −½ l((1 + √−3)/2)·l(−1)` (`principal`).
-/

open Real

namespace Euler.E736

/-- The two numbers as powers of `e`. -/
theorem values : Complex.exp ((π / 3 : ℝ) * Complex.I) = (1 + √3 * Complex.I) / 2 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_div_three,
    sin_pi_div_three]
  push_cast
  ring

/-- **§ 8, p. 30**: `u` is any logarithm of `(1 + √−3)/2` and `v` any logarithm of `−1`. -/
@[euler "E736, 30"]
theorem page_30 {u v : ℂ} (hu : Complex.exp u = (1 + √3 * Complex.I) / 2)
    (hv : Complex.exp v = -1) : u * v ≠ (π ^ 2 / 6 : ℝ) := by
  rw [← values, Complex.exp_eq_exp_iff_exists_int] at hu
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at hv
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨m, rfl⟩ := hv
  intro h
  have e : ((π / 3 : ℝ) * Complex.I + k * (2 * π * Complex.I)) *
      (π * Complex.I + m * (2 * π * Complex.I)) =
      ((-(π ^ 2 * ((1 + 6 * k) * (1 + 2 * m)) / 3) : ℝ) : ℂ) := by
    push_cast
    linear_combination (π : ℂ) ^ 2 * (1 / 3 + 2 * k) * (1 + 2 * m) * Complex.I_sq
  rw [e] at h
  have h1 := Complex.ofReal_injective h
  have hp : (0 : ℝ) < π ^ 2 := by positivity
  have h2 : π ^ 2 * (2 * ((1 + 6 * k) * (1 + 2 * m)) + 1) = 0 := by linarith
  have h3 := (mul_eq_zero.1 h2).resolve_left hp.ne'
  have h4 : 2 * ((1 + 6 * k) * (1 + 2 * m)) + 1 = 0 := by exact_mod_cast h3
  omega

/-- **§ 8, p. 30**: the formula with the factor that is lost. -/
@[euler "E736, 30"]
theorem principal : -(1 / 2) * (((π / 3 : ℝ) * Complex.I) * (π * Complex.I)) =
    (π ^ 2 / 6 : ℝ) := by
  push_cast
  linear_combination -(1 / 6) * (π : ℂ) ^ 2 * Complex.I_sq

end Euler.E736
