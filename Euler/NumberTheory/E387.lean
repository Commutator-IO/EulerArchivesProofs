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
# Euler, E387: two rules of the Algebra that fail (nos. 148 and 276, pp. 87–88 and 168)

Leonhard Euler, « Vollständige Anleitung zur Algebra », first part, St. Petersburg 1770.

**What the pages state.** P. 88: `√−1` multiplied by `√−4` gives `√4`, that is `2`. P. 168: the
difference of two square numbers is always a product, and so is never a prime.

**What this file proves.** With `√−4 = 2√−1`, which is the rule of no. 147 just before, the
product is `−2` (`product`). Every odd prime is a difference of two squares, those of two
consecutive numbers (`odd_prime`), such as `5 = 9 − 4` and `7 = 16 − 9`; and this is the only way
for a prime (`only_consecutive`).

**Two slips.** P. 346: a sum at interest (`page_346`). P. 356: a payment too many (`page_356`).

**Limits.** Euler says in no. 150 that every root has a double sign; if it is left open in no. 148,
`2` is one of the two values.
-/

namespace Euler.E387

/-- **pp. 87–88, no. 148**: `√−1 · 2√−1 = −2`, and the square of `2√−1` is `−4`. -/
@[euler "E387, 87"]
theorem product : (2 * Complex.I) ^ 2 = -4 ∧ Complex.I * (2 * Complex.I) = -2 := by
  constructor
  · linear_combination 4 * Complex.I_sq
  · linear_combination 2 * Complex.I_sq

/-- **p. 168, no. 276**: every odd prime is a difference of two squares. -/
@[euler "E387, 168"]
theorem odd_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ∃ a : ℕ, p + a ^ 2 = (a + 1) ^ 2 := by
  obtain ⟨a, rfl⟩ := hp.odd_of_ne_two h2
  exact ⟨a, by ring⟩

/-- **p. 168, no. 276**, corrected: the difference of two squares is not a prime, unless the roots
differ by one. -/
@[euler "E387, 168"]
theorem only_consecutive {p a b : ℕ} (hp : p.Prime) (h : p + b ^ 2 = a ^ 2) : a = b + 1 := by
  have hab : b < a := lt_of_pow_lt_pow_left₀ 2 (by omega) (by have := hp.pos; omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have e : p = (d + 1) * (2 * b + d + 1) := by nlinarith
  rcases (Nat.prime_mul_iff.1 (e ▸ hp)) with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega

/-- **p. 346, no. 548**: `3452` thalers at `6` in the hundred after `64` years. The page has
`114198`. -/
@[euler "E387, 346"]
theorem page_346 : (143762 : ℚ) < 3452 * (53 / 50) ^ 64 ∧ (3452 * (53 / 50) ^ 64 : ℚ) < 143763 := by
  norm_num

/-- **p. 356, no. 562**: the present value of a rent `a` that begins now and lasts `n` years. The
page goes on to the power `n`, which makes `n + 1` payments. -/
@[euler "E387, 356"]
theorem page_356 (a : ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (20 / 21) ^ k * a = 21 * a - 21 * (20 / 21) ^ n * a ∧
    ∑ k ∈ Finset.range (n + 1), (20 / 21) ^ k * a = 21 * a - 21 * (20 / 21) ^ (n + 1) * a := by
  have h : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (20 / 21) ^ k * a = 21 * a - 21 * (20 / 21) ^ n * a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  exact ⟨h n, h (n + 1)⟩

end Euler.E387
