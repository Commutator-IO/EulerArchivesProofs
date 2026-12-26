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
# Euler, E388: values of `x` that make `2x⁴ − 1` a square (nos. 139–140, pp. 356–357)

Leonhard Euler, « Vollständige Anleitung zur Algebra », second part, St. Petersburg 1770.

**What the pages state.** If `a + e h⁴ = k²`, then `x = h (k⁴ − 8akk + 4aa)/(3k⁴ − 4aa)` makes
`a + e x⁴` a square again. For `2x⁴ − 1`, the case `x = 1` gives `x = 13`, with
`2·13⁴ − 1 = 239²`, and `x = 13` gives `x = 10607469769/2447192159`.

**What this file proves.** The rule (`rule`), and the value `13` (`thirteen`). The last value is
wrong: it does not make `2x⁴ − 1` a square (`printed_value`). In it `kk` was taken as `13⁴` instead
of `239²` (`slip`); the rule gives `42422452969/9788425919`, which is right (`correct_value`).
-/

namespace Euler.E388

/-- The value of `x` that the rule draws from `a + e h⁴ = k²`, as a function of `K = kk`. -/
def next (a h K : ℚ) : ℚ := (K ^ 2 - 8 * a * K + 4 * a ^ 2) / (3 * K ^ 2 - 4 * a ^ 2) * h

/-- **p. 356, no. 139**: the rule. If `a + e h⁴ = k²`, the new `x` makes `a + e x⁴` a square. -/
@[euler "E388, 356"]
theorem rule {a e h k : ℚ} (hk : a + e * h ^ 4 = k ^ 2) (h0 : 3 * (k ^ 2) ^ 2 - 4 * a ^ 2 ≠ 0) :
    IsSquare (a + e * next a h (k ^ 2) ^ 4) := by
  refine ⟨k * (k ^ 8 + 24 * a * k ^ 6 - 72 * a ^ 2 * k ^ 4 + 96 * a ^ 3 * k ^ 2 - 48 * a ^ 4) /
    (3 * (k ^ 2) ^ 2 - 4 * a ^ 2) ^ 2, ?_⟩
  have he : e * h ^ 4 = k ^ 2 - a := by linear_combination hk
  have e1 : e * next a h (k ^ 2) ^ 4 = (k ^ 2 - a) *
      (((k ^ 2) ^ 2 - 8 * a * k ^ 2 + 4 * a ^ 2) / (3 * (k ^ 2) ^ 2 - 4 * a ^ 2)) ^ 4 := by
    rw [next, mul_pow, ← he]; ring
  rw [e1]
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * (k ^ 2) ^ 2 - 4 * a ^ 2 := ⟨_, rfl⟩
  rw [← hD] at h0 ⊢
  field_simp
  rw [hD]
  ring

/-- **p. 356, no. 140**: from `x = 1` comes `−13`, and `2·13⁴ − 1 = 57121 = 239²`. -/
@[euler "E388, 356"]
theorem thirteen : next (-1) 1 (1 ^ 2) = -13 ∧ (2 * 13 ^ 4 - 1 : ℚ) = 57121 ∧
    (57121 : ℚ) = 239 ^ 2 := by
  norm_num [next]

/-- **p. 357, no. 140**: the value printed, `x = 10607469769/2447192159`, does not make `2x⁴ − 1` a
square. -/
@[euler "E388, 357"]
theorem printed_value : ¬ IsSquare (2 * (10607469769 / 2447192159 : ℚ) ^ 4 - 1) := by
  intro h
  have h2 : IsSquare (2 * 10607469769 ^ 4 - 2447192159 ^ 4 : ℤ) := by
    have : IsSquare ((2 * 10607469769 ^ 4 - 2447192159 ^ 4 : ℤ) : ℚ) := by
      obtain ⟨r, hr⟩ := h
      refine ⟨r * 2447192159 ^ 2, ?_⟩
      push_cast
      linear_combination (2447192159 ^ 4 : ℚ) * hr
    exact Rat.isSquare_intCast_iff.1 this
  revert h2
  norm_num

/-- **p. 357, no. 140**: the slip. The value printed is what the rule gives with `13⁴` for `kk`. -/
@[euler "E388, 357"]
theorem slip : next (-1) 13 (13 ^ 4) = 10607469769 / 2447192159 := by
  norm_num [next]

/-- **p. 357, no. 140, corrected**: with `kk = 239²` the rule gives `42422452969/9788425919`, and
this value makes `2x⁴ − 1` a square. -/
@[euler "E388, 357"]
theorem correct_value : next (-1) 13 (239 ^ 2) = 42422452969 / 9788425919 ∧
    IsSquare (2 * (42422452969 / 9788425919 : ℚ) ^ 4 - 1) := by
  have e : next (-1) 13 (239 ^ 2) = 42422452969 / 9788425919 := by norm_num [next]
  refine ⟨e, ?_⟩
  have := rule (a := -1) (e := 2) (h := 13) (k := 239) (by norm_num) (by norm_num)
  rw [e] at this
  convert this using 1
  ring

end Euler.E388
