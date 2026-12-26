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
# Euler, E498: numbers contained once only in xx + yy (p. 337)

Leonhard Euler, « Extrait d'une lettre de M. Euler à M. Beguelin, en Mai 1778 », Nouveaux Mémoires
de l'Académie royale des sciences et belles-lettres de Berlin 1776 (1779), pp. 337–339.

**What the page states.** All the numbers contained only once in the formula `xx + yy`, with `x` and
`y` prime to each other, are primes or doubles of primes. The formulas `nxx + yy` have the same
property for the suitable values of `n`, such as `2` and `3`.

**What this file proves.** With the condition taken as printed the statement is false:
`25 = 9 + 16` and `125 = 4 + 121` are each contained once only (`twenty_five`,
`one_twenty_five`), and for `n = 2` and `n = 3` so are `9 = 2·4 + 1` and `49 = 3·16 + 1`
(`nine`, `forty_nine`). None is a prime or the double of a prime.

**Limits.** Once `0` is allowed for `x`, and pairs with a common factor are counted too, these
numbers have a second representation, `25 = 0 + 25` and `125 = 25 + 100`. That the statement is
then right is not proved here.
-/

namespace Euler.E498

/-- `N` is contained once only in `n·xx + yy`, with `x` and `y` positive and prime to each
other; for `n = 1` the pairs `x, y` and `y, x` count as one, by `x ≤ y`. -/
def OnceOnly (n N : ℕ) : Prop :=
  ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧ (n = 1 → p.1 ≤ p.2) ∧
    n * p.1 ^ 2 + p.2 ^ 2 = N

/-- A search through the numbers up to `B` settles whether `N ≤ B²` is contained once only. -/
theorem onceOnly_of {n N x y : ℕ} (B : ℕ) (hn : 0 < n) (hB : N < B ^ 2)
    (h : 0 < x ∧ 0 < y ∧ x.Coprime y ∧ (n = 1 → x ≤ y) ∧ n * x ^ 2 + y ^ 2 = N)
    (h1 : ∀ a < B, ∀ b < B, (0 < a ∧ 0 < b ∧ Nat.gcd a b = 1 ∧ (n = 1 → a ≤ b) ∧
      n * a ^ 2 + b ^ 2 = N) → a = x ∧ b = y) : OnceOnly n N := by
  refine ⟨(x, y), h, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hab, hle, e⟩
  dsimp only at ha hb hab hle e
  have ha' : a < B := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
  have hb' : b < B := lt_of_pow_lt_pow_left₀ 2 (by omega) (by nlinarith)
  obtain ⟨rfl, rfl⟩ := h1 a ha' b hb' ⟨ha, hb, hab, hle, e⟩
  rfl

/-- **p. 337**: `25 = 9 + 16` in this way only, and it is neither a prime nor the double of
one. -/
@[euler "E498, 337"]
theorem twenty_five : OnceOnly 1 25 ∧ ¬ (25 : ℕ).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ 25 = 2 * p :=
  ⟨onceOnly_of (x := 3) (y := 4) 6 (by decide) (by decide) (by decide) (by decide),
    by norm_num, fun ⟨p, _, h⟩ => by omega⟩

/-- **p. 337**: `125 = 4 + 121` in this way only. -/
@[euler "E498, 337"]
theorem one_twenty_five :
    OnceOnly 1 125 ∧ ¬ (125 : ℕ).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ 125 = 2 * p :=
  ⟨onceOnly_of (x := 2) (y := 11) 12 (by decide) (by decide) (by decide) (by decide +kernel),
    by norm_num, fun ⟨p, _, h⟩ => by omega⟩

/-- **p. 337**: for `2xx + yy`, `9 = 2·4 + 1` in this way only. -/
@[euler "E498, 337"]
theorem nine : OnceOnly 2 9 ∧ ¬ (9 : ℕ).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ 9 = 2 * p :=
  ⟨onceOnly_of (x := 2) (y := 1) 4 (by decide) (by decide) (by decide) (by decide),
    by norm_num, fun ⟨p, _, h⟩ => by omega⟩

/-- **p. 337**: for `3xx + yy`, `49 = 3·16 + 1` in this way only. -/
@[euler "E498, 337"]
theorem forty_nine : OnceOnly 3 49 ∧ ¬ (49 : ℕ).Prime ∧ ¬ ∃ p : ℕ, p.Prime ∧ 49 = 2 * p :=
  ⟨onceOnly_of (x := 4) (y := 1) 8 (by decide) (by decide) (by decide) (by decide +kernel),
    by norm_num, fun ⟨p, _, h⟩ => by omega⟩

end Euler.E498
