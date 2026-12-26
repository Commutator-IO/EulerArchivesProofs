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
# Euler, E98: when 2ab(aa + bb) and 2ma⁴ + 2m³b⁴ are squares (pp. 134 and 139)

Leonhard Euler, « Theorematum quorundam arithmeticorum demonstrationes », Commentarii academiae
scientiarum Petropolitanae 10 (1738, printed 1747), pp. 125–146.

**What the pages state.** P. 134, Corollary 5: `2ab(aa + bb)` can never be a square. P. 139,
Theorem 6: neither `ma⁴ + m³b⁴` nor `2ma⁴ + 2m³b⁴` can be a square.

**What this file proves.** For `a` and `b` other than `0`, `2ab(aa + bb)` is a square exactly when
`a = b` (`two_mul_isSquare_iff`), and `2ma⁴ + 2m³b⁴` exactly when `aa = mbb`
(`theorem_six_iff`), as for `m = a = b = 1`, where it is `4`. So both statements are right but for
one case, which Euler excepts in Theorem 3 and forgets here.

**Limits.** The first half of Theorem 6 is not treated.
-/

namespace Euler.E098

/-- A difference of two fourth powers, neither of them `0`, is not a square other than `0`. -/
theorem sub_ne_sq {z t w : ℤ} (hz : z ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) : z ^ 4 - t ^ 4 ≠ w ^ 2 := by
  intro h
  refine E098.four_never w (z * t) hw (mul_ne_zero hz ht) ⟨z ^ 4 + t ^ 4, ?_⟩
  linear_combination (-(w ^ 2) - z ^ 4 + t ^ 4) * h

/-- **p. 134**, corrected: `2ab(aa + bb)` is a square exactly when `a = b`. -/
@[euler "E98, 134"]
theorem two_mul_isSquare_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (2 * a * b * (a ^ 2 + b ^ 2)) ↔ a = b := by
  constructor
  · rintro ⟨w, hw⟩
    by_contra hne
    have hs : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) hs (by simpa using hw)
    have h1 : a + b ≠ 0 := by
      intro h
      obtain rfl : a = -b := by omega
      have : 0 < b ^ 4 := by positivity
      nlinarith [mul_self_nonneg w]
    refine sub_ne_sq h1 (sub_ne_zero.2 hne) (mul_ne_zero two_ne_zero hw0) ?_
    linear_combination 4 * hw
  · rintro rfl
    exact ⟨2 * a ^ 2, by ring⟩

/-- **p. 139**, corrected: `2ma⁴ + 2m³b⁴` is a square exactly when `aa = mbb`. -/
@[euler "E98, 139"]
theorem theorem_six_iff {m a b : ℤ} (hm : m ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (2 * m * a ^ 4 + 2 * m ^ 3 * b ^ 4) ↔ a ^ 2 = m * b ^ 2 := by
  constructor
  · rintro ⟨w, hw⟩
    refine (two_mul_isSquare_iff (pow_ne_zero 2 ha) (mul_ne_zero hm (pow_ne_zero 2 hb))).1
      ⟨a * b * w, ?_⟩
    linear_combination (a * b) ^ 2 * hw
  · intro h
    refine ⟨2 * m * a * b, ?_⟩
    linear_combination (2 * m * (a ^ 2 - m * b ^ 2)) * h

/-- **p. 139**: the least example, `m = a = b = 1`. -/
@[euler "E98, 139"]
theorem four : (2 * 1 * 1 ^ 4 + 2 * 1 ^ 3 * 1 ^ 4 : ℤ) = 2 ^ 2 := by norm_num

end Euler.E098
