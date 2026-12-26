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
# Euler, E262: the residue of a high power by squaring (§§ 9–11, pp. 52–53)

Leonhard Euler, « Theoremata circa residua ex divisione potestatum relicta », Novi Commentarii
academiae scientiarum Petropolitanae 7 (1761), pp. 49–82.

**What the pages state.** If `a^μ` leaves `r` when divided by `p`, then `a^(2μ)` leaves the residue
of `rr`. In this way Euler finds in eight steps that `7^160` leaves `−1` when divided by `641`: he
squares seven times, and `160 = 128 + 32`. So `7^(160n)` leaves `1` or `−1` as `n` is even or odd.

**What this file proves.** The rule (`double`), every line of the table (`table`), the last step
(`last`), and the statement for all `n` (`powers`).

**A slip.** § 56, p. 73: for `q` prime, a prime divisor of `a^q − 1` is said to be of the form
`nq + 1`, unless it is `a − 1`. Any prime divisor of `a − 1` has to be excepted (`divisor`): `2` and
`3` divide `7⁵ − 1` (`seven_fifth`).

**Limits.** None for these sections; the theorems of the memoir on the order of the residues are in
Mathlib. -/

namespace Euler.E262

/-- § 9. From the residue of a power to that of its square. -/
@[euler "E262, 52"]
theorem double {a r p : ℤ} {m : ℕ} (h : a ^ m ≡ r [ZMOD p]) : a ^ (2 * m) ≡ r * r [ZMOD p] := by
  rw [two_mul, pow_add]
  exact h.mul h

/-- § 11. The table: each residue from the one before. -/
@[euler "E262, 53"]
theorem table : (7 : ℤ) ^ 2 ≡ 49 [ZMOD 641] ∧ (7 : ℤ) ^ 4 ≡ -163 [ZMOD 641] ∧
    (7 : ℤ) ^ 8 ≡ 288 [ZMOD 641] ∧ (7 : ℤ) ^ 16 ≡ 255 [ZMOD 641] ∧
    (7 : ℤ) ^ 32 ≡ 284 [ZMOD 641] ∧ (7 : ℤ) ^ 64 ≡ -110 [ZMOD 641] ∧
    (7 : ℤ) ^ 128 ≡ -79 [ZMOD 641] := by
  have h2 : (7 : ℤ) ^ 2 ≡ 49 [ZMOD 641] := by decide
  have h4 : (7 : ℤ) ^ 4 ≡ -163 [ZMOD 641] := (double h2).trans (by decide)
  have h8 : (7 : ℤ) ^ 8 ≡ 288 [ZMOD 641] := (double h4).trans (by decide)
  have h16 : (7 : ℤ) ^ 16 ≡ 255 [ZMOD 641] := (double h8).trans (by decide)
  have h32 : (7 : ℤ) ^ 32 ≡ 284 [ZMOD 641] := (double h16).trans (by decide)
  have h64 : (7 : ℤ) ^ 64 ≡ -110 [ZMOD 641] := (double h32).trans (by decide)
  exact ⟨h2, h4, h8, h16, h32, h64, (double h64).trans (by decide)⟩

/-- § 11. The residue of `7^160 = 7^128 · 7^32` is `−1`. -/
@[euler "E262, 53"]
theorem last : (7 : ℤ) ^ 160 ≡ -1 [ZMOD 641] := by
  obtain ⟨-, -, -, -, h32, -, h128⟩ := table
  rw [show 160 = 128 + 32 by norm_num, pow_add]
  exact (h128.mul h32).trans (by decide)

/-- §§ 10 and 11. The residue of `7^(160n)` is `1` or `−1`, as `n` is even or odd. -/
@[euler "E262, 53"]
theorem powers (n : ℕ) : (7 : ℤ) ^ (160 * n) ≡ (-1) ^ n [ZMOD 641] := by
  rw [pow_mul]
  exact last.pow n

/-- § 56, corrected. A prime divisor of `a^q − 1`, `q` prime, divides `a − 1` or is `nq + 1`. -/
@[euler "E262, 73"]
theorem divisor {a : ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : (p : ℤ) ∣ a ^ q - 1) :
    (p : ℤ) ∣ a - 1 ∨ ∃ n, p = n * q + 1 := by
  have := Fact.mk hp
  have h1 : (a : ZMod p) ^ q = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast at this
    exact sub_eq_zero.1 this
  rcases (Nat.dvd_prime hq).1 (orderOf_dvd_of_pow_eq_one h1) with h2 | h2
  · left
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [orderOf_eq_one_iff.1 h2, sub_self]
  · right
    have h0 : (a : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hq.ne_zero] at h1
      exact zero_ne_one h1
    obtain ⟨n, hn⟩ := h2 ▸ ZMod.orderOf_dvd_card_sub_one h0
    exact ⟨n, by have := hp.one_lt; rw [mul_comm]; omega⟩

/-- § 56. The primes `2` and `3` divide `7⁵ − 1`; they are not `5n + 1`, nor `7 − 1`. -/
@[euler "E262, 73"]
theorem seven_fifth : 2 ∣ 7 ^ 5 - 1 ∧ 3 ∣ 7 ^ 5 - 1 ∧ (∀ n, 2 ≠ n * 5 + 1 ∧ 3 ≠ n * 5 + 1) := by
  refine ⟨by norm_num, by norm_num, fun n => ⟨by omega, by omega⟩⟩

end Euler.E262
