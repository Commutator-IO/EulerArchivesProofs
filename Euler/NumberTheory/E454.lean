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
# Euler, E454: the least value of 8xx − 15yy (§ 7, p. 224)

Leonhard Euler, « De resolutione irrationalium per fractiones continuas, ubi simul nova quaedam et
singularis species minimi exponitur », Novi Commentarii academiae scientiarum Petropolitanae 18
(1774), pp. 218–244.

**What the page states.** The square root of `n/m` is made into a continued fraction. The fractions
under the greatest quotient certainly give the least value of `mxx − nyy`, and those under equal
quotients the same value.

**What this file proves.** For `8xx − 15yy` the quotients are `1`, and then `2, 1, 2, 2` again and
again (`quotients`). The fraction before the first `2` is `1/1`, which gives `−7`; that before the
third is `11/8`, which gives `+8` (`page_224`).

So the statement about the greatest quotient is right in one of the two cases only: `7` is the least
value there is (`least_value`), and `8`, under a quotient just as great, is not.
-/

namespace Euler.E454

/-- The root of `15/8`: after `1` the quotients `2, 1, 2, 2` come back. Here `t` is all that follows
the first `1`. -/
@[euler "E454, 224"]
theorem quotients : ∃ t : ℝ, 2 < t ∧ √(15 / 8) = 1 + 1 / t ∧
    t = 2 + 1 / (1 + 1 / (2 + 1 / (2 + 1 / t))) := by
  have h : √(15 / 8 : ℝ) ^ 2 = 15 / 8 := Real.sq_sqrt (by norm_num)
  have h1 : 1.36 < √(15 / 8 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √(15 / 8 : ℝ) < 1.37 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  generalize √(15 / 8 : ℝ) = s at *
  have hs : 0 < s - 1 := by linarith
  refine ⟨1 / (s - 1), ?_, by field_simp; ring, ?_⟩
  · rw [lt_div_iff₀ hs]
    linarith
  · rw [one_div_one_div]
    have e1 : 2 + (s - 1) = s + 1 := by ring
    have hp : 0 < s := by linarith
    rw [e1]
    field_simp
    nlinarith

/-- **p. 224, § 7**: the fractions `1` and `1 + 1/(2 + 1/(1 + 1/2)) = 11/8`, both followed by the
quotient `2`. -/
@[euler "E454, 224"]
theorem page_224 : (1 + 1 / (2 + 1 / (1 + 1 / 2)) : ℚ) = 11 / 8 ∧
    (8 * 1 ^ 2 - 15 * 1 ^ 2 : ℤ) = -7 ∧ (8 * 11 ^ 2 - 15 * 8 ^ 2 : ℤ) = 8 := by
  norm_num

/-- **p. 224, § 7**: `8xx − 15yy` has no value but `0` nearer to `0` than `−7`. -/
@[euler "E454, 224"]
theorem least_value {x y : ℤ} (h : 8 * x ^ 2 - 15 * y ^ 2 ≠ 0) : 7 ≤ |8 * x ^ 2 - 15 * y ^ 2| := by
  by_contra hlt
  obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hlt)
  have a8 : (8 * x ^ 2 - 15 * y ^ 2) % 8 = y ^ 2 % 8 := by omega
  have a5 : (8 * x ^ 2 - 15 * y ^ 2) % 5 = 3 * x ^ 2 % 5 := by omega
  have b8 : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
    have : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨ y % 8 = 4 ∨ y % 8 = 5 ∨ y % 8 = 6 ∨
      y % 8 = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  have b5 : 3 * x ^ 2 % 5 = 0 ∨ 3 * x ^ 2 % 5 = 2 ∨ 3 * x ^ 2 % 5 = 3 := by
    have : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rcases this with h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]
  omega

end Euler.E454
