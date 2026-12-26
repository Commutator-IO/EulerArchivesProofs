/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.NumberTheory.E098
import Euler.Attr

@[expose] public section

/-!
# Euler, E388: statements of the Algebra that fail (pp. 138, 162, 168, 409–415, 431, 477)

Leonhard Euler, « Vollständige Anleitung zur Algebra », second part, St. Petersburg 1770.

**What the pages state.** P. 138: an equation has as many positive roots as its signs change; p. 168
draws from this that the four roots of `y⁴ − 3y³ + 12yy − 162y + 72 = 0` are positive. P. 162: the
root of `x³ = 6x + 4` cannot be expressed but by Cardano's rule. P. 409: when `axx + cyy` has no
rational factors, it is a cube only if its root is `app + cqq`; p. 412: `6ppq + 5q³ = ±1` is not
possible in whole numbers, nor even in fractions; p. 415: when `xx + cyy` is a fourth power, its
two factors `x ± y√−c` are fourth powers of the same kind. P. 431: `2x⁴ + 2y⁴` is never a square.
P. 477: when `xy + a` is a square, `x` and `y` are always of the form `rr − ass`.

**What this file proves.** Each fails. `x³ − xx + x − 1` has three changes of sign and the one real
root `1` (`three_changes`), and the equation of p. 168 does not have four real roots
(`not_four_real`). The equation of p. 162 has the root `−2`, with `1 ± √3` (`cardano`).
`4² + 11·1² = 3³` though `pp + 11qq = 3` has no solution (`cube`), and `1² + 15·1² = 2⁴` though
`pp + 15qq = 2` has none (`fourth_power`). The fractions `52/423` and `27/47` solve the equation
of p. 412 (`in_fractions`). `2x⁴ + 2y⁴` is a square when `y = x`, and otherwise never
(`double_fourths`). `2·3 + 3 = 3²`, and neither `2` nor `3` is `rr − 3ss` (`not_form`).

**One more slip.** P. 199: the third approximation to the cube root of `2` (`page_199`).

**Limits.** The rule of signs is right when all the roots are real, which the page does not say. The
statements `cube`, `fourth_power` and `not_form` are for whole numbers.
-/

namespace Euler.E388

/-- **p. 138**: three changes of sign, and one real root, which is simple. -/
@[euler "E388, 138"]
theorem three_changes (x : ℝ) : (x ^ 3 - x ^ 2 + x - 1 = 0 ↔ x = 1) ∧
    x ^ 3 - x ^ 2 + x - 1 = (x - 1) * (x ^ 2 + 1) := by
  have e : x ^ 3 - x ^ 2 + x - 1 = (x - 1) * (x ^ 2 + 1) := by ring
  refine ⟨?_, e⟩
  rw [e, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (by positivity)

/-- **p. 168**: the equation of the example does not have four real roots, positive or not. -/
@[euler "E388, 168"]
theorem not_four_real : ¬ ∃ a b c d : ℝ, ∀ y : ℝ,
    y ^ 4 - 3 * y ^ 3 + 12 * y ^ 2 - 162 * y + 72 = (y - a) * (y - b) * (y - c) * (y - d) := by
  rintro ⟨a, b, c, d, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have s : a + b + c + d = 3 := by linarith
  have t : a * b + a * c + a * d + b * c + b * d + c * d = 12 := by linarith
  have q : (a + b + c + d) ^ 2 = 9 := by rw [s]; norm_num
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- **p. 162**: `x³ = 6x + 4` has the roots `−2`, `1 + √3` and `1 − √3`, and no other. -/
@[euler "E388, 162"]
theorem cardano (x : ℝ) : x ^ 3 = 6 * x + 4 ↔ x = -2 ∨ x = 1 + √3 ∨ x = 1 - √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : x ^ 3 - (6 * x + 4) = (x + 2) * ((x - (1 + √3)) * (x - (1 - √3))) := by
    linear_combination (x + 2) * h3
  rw [← sub_eq_zero, e, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- **p. 409**: `4² + 11·1²` is a cube, whose root `3` is not `pp + 11qq`. -/
@[euler "E388, 409"]
theorem cube : (4 : ℤ) ^ 2 + 11 * 1 ^ 2 = 3 ^ 3 ∧ IsCoprime (4 : ℤ) 1 ∧
    ∀ p q : ℤ, p ^ 2 + 11 * q ^ 2 ≠ 3 := by
  refine ⟨by norm_num, isCoprime_one_right, fun p q h => ?_⟩
  obtain rfl : q = 0 := by
    by_contra hq
    nlinarith [sq_nonneg p, Int.one_le_abs hq, sq_abs q]
  have h1 : p < 2 := by nlinarith
  have h2 : -2 < p := by nlinarith
  interval_cases p <;> norm_num at h

/-- **p. 412**: `6ppq + 5q³ = 1` is solved in fractions. -/
@[euler "E388, 412"]
theorem in_fractions :
    6 * (52 / 423 : ℚ) ^ 2 * (27 / 47) + 5 * (27 / 47) ^ 3 = 1 := by
  norm_num

/-- **p. 415**: `1² + 15·1²` is a fourth power, whose root `2` is not `pp + 15qq`. -/
@[euler "E388, 415"]
theorem fourth_power : (1 : ℤ) ^ 2 + 15 * 1 ^ 2 = 2 ^ 4 ∧ ∀ p q : ℤ, p ^ 2 + 15 * q ^ 2 ≠ 2 := by
  refine ⟨by norm_num, fun p q h => ?_⟩
  obtain rfl : q = 0 := by
    by_contra hq
    nlinarith [sq_nonneg p, Int.one_le_abs hq, sq_abs q]
  have h1 : p < 2 := by nlinarith
  have h2 : -2 < p := by nlinarith
  interval_cases p <;> norm_num at h

/-- **p. 431**, with the case left out: `2x⁴ + 2y⁴` is a square only if `y = ±x`, and then it is the
square of `2xx`. -/
@[euler "E388, 431"]
theorem double_fourths {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsSquare (2 * x ^ 4 + 2 * y ^ 4) ↔ x ^ 2 = y ^ 2 := by
  constructor
  · rintro ⟨w, hw⟩
    by_contra hne
    have hw0 : w ≠ 0 := by
      rintro rfl
      have : 0 < x ^ 4 := by positivity
      have : 0 < y ^ 4 := by positivity
      omega
    have hd : 2 * (x ^ 4 - y ^ 4) ≠ 0 := by
      have h1 : x ^ 2 - y ^ 2 ≠ 0 := sub_ne_zero.2 hne
      have h2 : x ^ 2 + y ^ 2 ≠ 0 := by positivity
      rw [show 2 * (x ^ 4 - y ^ 4) = 2 * ((x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2)) by ring]
      exact mul_ne_zero two_ne_zero (mul_ne_zero h1 h2)
    refine E098.four_never _ (2 * w * x * y) hd (by positivity) ⟨w ^ 4 + 16 * (x * y) ^ 4, ?_⟩
    have e : w ^ 4 = (2 * x ^ 4 + 2 * y ^ 4) ^ 2 := by rw [hw]; ring
    have e8 : w ^ 8 = (2 * x ^ 4 + 2 * y ^ 4) ^ 4 := by rw [hw]; ring
    linear_combination -e8 + 32 * (x * y) ^ 4 * e
  · intro h
    refine ⟨2 * x ^ 2, ?_⟩
    linear_combination (-2 * (x ^ 2 + y ^ 2)) * h

/-- **p. 477**: with `a = 3`, `2·3 + 3` is a square, and neither `2` nor `3` is `rr − 3ss`. -/
@[euler "E388, 477"]
theorem not_form : (2 : ℤ) * 3 + 3 = 3 ^ 2 ∧ ∀ r s : ℤ, r ^ 2 - 3 * s ^ 2 ≠ 2 ∧
    r ^ 2 - 3 * s ^ 2 ≠ 3 := by
  refine ⟨by norm_num, fun r s => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' : (r : ZMod 9) ^ 2 - 3 * (s : ZMod 9) ^ 2 = 2 := by exact_mod_cast congrArg _ h
    revert h'
    generalize (r : ZMod 9) = a
    generalize (s : ZMod 9) = b
    decide +revert
  · have h' : (r : ZMod 9) ^ 2 - 3 * (s : ZMod 9) ^ 2 = 3 := by exact_mod_cast congrArg _ h
    revert h'
    generalize (r : ZMod 9) = a
    generalize (s : ZMod 9) = b
    decide +revert

/-- **p. 199, no. 227**: the approximations `x = (2n³ + 2)/3nn` to the cube root of `2`. From
`91/72` comes `1126819/894348`, whose cube is `2` to less than `1/15000`; the page has another
fraction. -/
@[euler "E388, 199"]
theorem page_199 : (2 * 1 ^ 3 + 2) / (3 * 1 ^ 2) = (4 / 3 : ℚ) ∧
    (2 * (4 / 3) ^ 3 + 2) / (3 * (4 / 3) ^ 2) = (91 / 72 : ℚ) ∧
    (2 * (91 / 72) ^ 3 + 2) / (3 * (91 / 72) ^ 2) = (1126819 / 894348 : ℚ) ∧
    (1126819 / 894348 : ℚ) ≠ 162130896 / 128634294 ∧
    |(1126819 / 894348 : ℚ) ^ 3 - 2| < 1 / 15000 ∧
    1 / 500 < |(162130896 / 128634294 : ℚ) ^ 3 - 2| := by
  norm_num [abs_of_pos]

end Euler.E388
