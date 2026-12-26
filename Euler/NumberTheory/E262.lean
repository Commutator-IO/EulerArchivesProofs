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

end Euler.E262
