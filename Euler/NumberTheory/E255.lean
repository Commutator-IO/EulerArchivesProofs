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
# Euler, E255: two cubes whose sum is a square (§ 34, p. 184)

Leonhard Euler, « Solutio generalis quorundam problematum Diophantaeorum quae vulgo nonnisi
solutiones speciales admittere videntur », Novi Commentarii academiae scientiarum Petropolitanae 6
(1761), pp. 155–184.

**What the pages state.** With `x = 3m⁴ + 6mmnn − n⁴` and `y = −3m⁴ + 6mmnn + n⁴` the sum of the
cubes is a square. One of the two is negative, Euler says, if `nn/mm` is greater than `3(1 + √2)` or
less than `3(√2 − 1)`.

**What this file proves.** The sum is the square of `6mn(3m⁴ + n⁴)` (`square`). The limits are
`3 + 2√3` and `2√3 − 3` (`limits`), and the printed ones are wrong both ways: `m = n = 1` gives the
positive `8` and `4`, and `m = 5`, `n = 13` a negative `x` (`printed`).
-/

namespace Euler.E255

/-- **§ 33**: the sum of the two cubes is a square. -/
@[euler "E255, 183, 184"]
theorem square (m n : ℤ) : (3 * m ^ 4 + 6 * m ^ 2 * n ^ 2 - n ^ 4) ^ 3 +
    (-3 * m ^ 4 + 6 * m ^ 2 * n ^ 2 + n ^ 4) ^ 3 = (6 * m * n * (3 * m ^ 4 + n ^ 4)) ^ 2 := by
  ring

/-- **§ 34, put right**: `x` is negative if and only if `nn/mm > 3 + 2√3`, and `y` if and only if
`nn/mm < 2√3 − 3`. -/
@[euler "E255, 184"]
theorem limits {m : ℝ} (hm : m ≠ 0) (n : ℝ) :
    (3 * m ^ 4 + 6 * m ^ 2 * n ^ 2 - n ^ 4 < 0 ↔ 3 + 2 * √3 < n ^ 2 / m ^ 2) ∧
      (-3 * m ^ 4 + 6 * m ^ 2 * n ^ 2 + n ^ 4 < 0 ↔ n ^ 2 / m ^ 2 < 2 * √3 - 3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h2 : 3 / 2 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hm4 : 0 < m ^ 4 := by positivity
  have ht : 0 ≤ n ^ 2 / m ^ 2 := by positivity
  have e1 : 3 * m ^ 4 + 6 * m ^ 2 * n ^ 2 - n ^ 4 =
      m ^ 4 * ((3 + 2 * √3 - n ^ 2 / m ^ 2) * (n ^ 2 / m ^ 2 + (2 * √3 - 3))) := by
    field_simp
    linear_combination -4 * m ^ 4 * h3
  have e2 : -3 * m ^ 4 + 6 * m ^ 2 * n ^ 2 + n ^ 4 =
      m ^ 4 * ((n ^ 2 / m ^ 2 - (2 * √3 - 3)) * (n ^ 2 / m ^ 2 + (3 + 2 * √3))) := by
    field_simp
    linear_combination 4 * m ^ 4 * h3
  have key {u v : ℝ} (hv : 0 < v) : m ^ 4 * (u * v) < 0 ↔ u < 0 :=
    ⟨fun h ↦ by by_contra! hu; exact absurd h (not_lt.2 (by positivity)),
      fun hu ↦ mul_neg_of_pos_of_neg hm4 (mul_neg_of_neg_of_pos hu hv)⟩
  rw [e1, e2, key (by linarith), key (by linarith), sub_neg, sub_neg]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **§ 34**: the printed limits are wrong. For `m = n = 1` the ratio `1` is less than `3(√2 − 1)`,
but both numbers are positive, and `8³ + 4³ = 24²`; for `m = 5`, `n = 13` the ratio is less than
`3(1 + √2)`, but the first is negative. -/
@[euler "E255, 184"]
theorem printed : (1 : ℝ) ^ 2 / 1 ^ 2 < 3 * (√2 - 1) ∧
    (3 * 1 ^ 4 + 6 * 1 ^ 2 * 1 ^ 2 - 1 ^ 4 : ℤ) = 8 ∧
    (-3 * 1 ^ 4 + 6 * 1 ^ 2 * 1 ^ 2 + 1 ^ 4 : ℤ) = 4 ∧ (8 : ℤ) ^ 3 + 4 ^ 3 = 24 ^ 2 ∧
    3 * (√2 - 1) < (13 : ℝ) ^ 2 / 5 ^ 2 ∧ (13 : ℝ) ^ 2 / 5 ^ 2 < 3 * (1 + √2) ∧
    (3 * 5 ^ 4 + 6 * 5 ^ 2 * 13 ^ 2 - 13 ^ 4 : ℤ) = -1336 := by
  have h1 : 1.41 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨by linarith, by norm_num, by norm_num, by norm_num, by linarith, ?_, by norm_num⟩
  norm_num at h1 ⊢
  linarith

end Euler.E255
