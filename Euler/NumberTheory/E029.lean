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
# Euler, E29: three statements on making axx + bx + c a square (§§ 5, 13, 22)

Leonhard Euler, « De solutione problematum diophanteorum per numeros integros », Commentarii
academiae scientiarum Petropolitanae 6 (1732/33, printed 1738), pp. 175–188.

**What the pages state.** If `axx + bx + c` is the square of `m` for `x = n`, and `app + 1 = qq`,
it is a square again for `x = qn + (bq − b)/2a + pm`, with the root `apn + bp/2 + qm`. P. 178: when
`bp` is even the root is a whole number, and so `x` is a whole number too. P. 182: the
least `p` gives all the numbers `x` that satisfy. P. 188: when `2l − 4` is `16`, `36` or `64`, no
polygonal number of `l` sides is a square, except `0` and `1`.

**What this file proves.** The rule is right (`rule`). For `3xx + 2x`, with `n = m = 0`, `p = 1`,
`q = 2`, the root is `1` but `x = 1/3` (`not_whole`). For `2xx + 49`, the series that begins with
`x = 0` has multiples of `7` only, and misses `4` and `6` (`misses`). For `2l − 4 = 64`, that is
`l = 34`, the fourth polygonal number is `196 = 14²` (`thirty_four`).

**Limits.** For `16` and `36` the statement of p. 188 is not examined here.
-/

namespace Euler.E029

/-- **p. 177, § 5**: the rule. -/
@[euler "E29, 177"]
theorem rule {a b c n m p q : ℚ} (ha : a ≠ 0) (h : a * n ^ 2 + b * n + c = m ^ 2)
    (hp : a * p ^ 2 + 1 = q ^ 2) :
    a * (q * n + (b * q - b) / (2 * a) + p * m) ^ 2 + b * (q * n + (b * q - b) / (2 * a) + p * m)
      + c = (a * p * n + b * p / 2 + q * m) ^ 2 := by
  obtain rfl : c = m ^ 2 - a * n ^ 2 - b * n := by linarith
  field_simp
  linear_combination (4 * a * m ^ 2 - 4 * a ^ 2 * n ^ 2 - 4 * a * b * n - b ^ 2) * hp

/-- **p. 178**: `bp = 2` is even and the root is `1`, but `x = 1/3`. -/
@[euler "E29, 178"]
theorem not_whole : (3 : ℚ) * 1 ^ 2 + 1 = 2 ^ 2 ∧
    (2 * 0 + (2 * 2 - 2) / (2 * 3) + 1 * 0 : ℚ) = 1 / 3 ∧
    3 * (1 / 3 : ℚ) ^ 2 + 2 * (1 / 3) = 1 ^ 2 ∧ ¬ ∃ x : ℤ, (x : ℚ) = 1 / 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun ⟨x, h⟩ => ?_⟩
  have h' : 3 * x = 1 := by
    have : (3 * x : ℚ) = 1 := by rw [h]; norm_num
    exact_mod_cast this
  omega

/-- The series for `2xx + 49` with `p = 2`, `q = 3`: the numbers `x` and their roots. -/
def series (n m : ℤ) : ℕ → ℤ × ℤ
  | 0 => (n, m)
  | k + 1 => (3 * (series n m k).1 + 2 * (series n m k).2,
      4 * (series n m k).1 + 3 * (series n m k).2)

/-- **p. 182**: beginning with `x = 0` and the root `7` or `−7`, the series has multiples of `7`
only; but `4` and `6` make `2xx + 49` a square. -/
@[euler "E29, 182"]
theorem misses : (∀ m : ℤ, m = 7 ∨ m = -7 → ∀ k, (series 0 m k).1 ≠ 4 ∧ (series 0 m k).1 ≠ 6) ∧
    (2 * 4 ^ 2 + 49 : ℤ) = 9 ^ 2 ∧ (2 * 6 ^ 2 + 49 : ℤ) = 11 ^ 2 := by
  refine ⟨fun m hm k => ?_, by norm_num, by norm_num⟩
  have h : (7 : ℤ) ∣ (series 0 m k).1 ∧ (7 : ℤ) ∣ (series 0 m k).2 := by
    induction k with
    | zero => simp only [series]; omega
    | succ k ih => simp only [series]; omega
  omega

/-- **p. 188**: the polygonal numbers of `34` sides are `16xx − 15x`, and the fourth is `14²`. -/
@[euler "E29, 188"]
theorem thirty_four : 2 * 34 - 4 = 64 ∧ ((34 - 2) * 4 ^ 2 - (34 - 4) * 4) / 2 = 14 ^ 2 ∧
    16 * 4 ^ 2 - 15 * 4 = 14 ^ 2 := by
  norm_num

end Euler.E029
