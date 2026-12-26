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
# Euler, E164: numbers that are never squares (p. 167)

Leonhard Euler, « Theoremata circa divisores numerorum in hac forma `paa ± qbb` contentorum »,
Commentarii academiae scientiarum Petropolitanae 14 (1751), pp. 151–181.

**What the page states.** No number of the form `4abc − b − c` can be a square. Euler draws this
from his rules on the divisors of `aa + Nbb`, which he states without proof. The notebooks (E806,
p. 220) call it a « theorema numericum profundissimae indaginis ».

**What this file proves.** The theorem, for `a` and `b` positive (`never_square`). If
`4abc − b − c = yy`, then `(4ab − 1)(4ac − 1) = 4ayy + 1`, so that `−a` is the residue of a square
modulo `M = 4ab − 1`; but the Jacobi symbol of `−a` modulo `M` is `−1` (`jacobi_neg`).

**A slip.** P. 179: the forms of the first column also need `m` and `n` prime to the coefficient of
`m + n` (`first_column`).

**Limits.** Euler's own rules are not proved here; the proof rests on the law of quadratic
reciprocity, first proved by Gauss, in the form Mathlib gives it for Jacobi's symbol.
-/

namespace Euler.E164

open NumberTheorySymbols

/-- For positive `a` and `b`, the Jacobi symbol of `−a` modulo `4ab − 1` is `−1`. -/
theorem jacobi_neg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : J(-(a : ℤ) | 4 * a * b - 1) = -1 := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hM : 4 * a * b - 1 = 4 * (a * b) - 1 := by rw [mul_assoc]
  have hodd : Odd (4 * a * b - 1) := by rw [hM, Nat.odd_iff]; omega
  have h3 : (4 * a * b - 1) % 4 = 3 := by omega
  rw [jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four h3, jacobiSym.mod_right _ hodd]
  have hr : (4 * a * b - 1) % (4 * a) = 4 * a - 1 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : 4 * a * (c + 1) - 1 = (4 * a - 1) + 4 * a * c := by
      rw [mul_add]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [Int.natAbs_natCast, hr]
  have hodd' : Odd (4 * a - 1) := by rw [Nat.odd_iff]; omega
  have h4 : J((4 : ℤ) | 4 * a - 1) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    refine jacobiSym.sq_one' ?_
    rw [← Int.isCoprime_iff_gcd_eq_one, show ((4 * a - 1 : ℕ) : ℤ) = 4 * a - 1 by omega]
    exact ⟨2 * a, -1, by ring⟩
  have h1 : J((a : ℤ) | 4 * a - 1) = J((4 * a : ℤ) | 4 * a - 1) := by
    rw [jacobiSym.mul_left, h4, one_mul]
  have h2 : J((4 * a : ℤ) | 4 * a - 1) = 1 := by
    rw [jacobiSym.mod_left, show ((4 * a - 1 : ℕ) : ℤ) = 4 * a - 1 by omega,
      show (4 * a : ℤ) % (4 * a - 1) = 1 % (4 * a - 1) from
        Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩,
      show (4 * a - 1 : ℤ) = ((4 * a - 1 : ℕ) : ℤ) by omega, ← jacobiSym.mod_left,
      jacobiSym.one_left]
  rw [h1, h2, mul_one]

/-- **p. 167**: for `a` and `b` positive, the number `4abc − b − c` is never a square. -/
@[euler "E164, 167", euler "E806, 220"]
theorem never_square {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℕ) (y : ℤ) :
    (4 * a * b * c - b - c : ℤ) ≠ y ^ 2 := by
  intro h
  have hj := jacobi_neg ha hb
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hM : ((4 * a * b - 1 : ℕ) : ℤ) = 4 * a * b - 1 := by
    have : 1 ≤ 4 * a * b := by rw [mul_assoc]; omega
    push_cast [Nat.cast_sub this]
    ring
  have key : (4 * a * b - 1 : ℤ) * (4 * a * c - 1) = 4 * a * y ^ 2 + 1 := by
    linear_combination 4 * (a : ℤ) * h
  -- `−a · (2y)² ≡ 1` modulo `M`
  have hmod : (-(a : ℤ) * (2 * y) ^ 2) % ((4 * a * b - 1 : ℕ) : ℤ) =
      1 % ((4 * a * b - 1 : ℕ) : ℤ) := by
    refine Int.modEq_iff_dvd.mpr ⟨4 * a * c - 1, ?_⟩
    rw [hM]
    linear_combination -key
  have h1 : J(-(a : ℤ) * (2 * y) ^ 2 | 4 * a * b - 1) = 1 := by
    rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, jacobiSym.one_left]
  have hcop : (2 * y).gcd ((4 * a * b - 1 : ℕ) : ℤ) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one, hM]
    exact ⟨-(a : ℤ) * (2 * y), 4 * a * c - 1, by linear_combination key⟩
  rw [jacobiSym.mul_left, jacobiSym.sq_one' hcop, mul_one, hj] at h1
  norm_num at h1

/-- **p. 179**: the forms of the first column, too, need `m` and `n` prime to the coefficient of
`m + n`, which Euler requires for the second column only. -/
@[euler "E164, 179"]
theorem first_column : 28 * 6 * 6 - 9 * (6 + 6) = 30 ^ 2 ∧ 28 * 3 * 9 - 15 * (3 + 9) = 24 ^ 2 ∧
    28 * 5 * 15 - 25 * (5 + 15) = 40 ^ 2 := by
  norm_num

end Euler.E164
