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

**Limits.** That `7` is the least value is not proved.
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

end Euler.E454
