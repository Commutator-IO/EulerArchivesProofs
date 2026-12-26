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
# Euler, E699: 1000009 is not a prime number (pp. 63–73)

Leonhard Euler, « Utrum hic numerus: 1000009, sit primus, nec ne, inquiritur », Nova Acta Academiae
Scientiarum Imperialis Petropolitanae 10 (presented 1778, printed 1797), pp. 63–73.

**What the pages state.** `1000009 = 1000² + 3²` is also `235² + 972²`, so that it is not a prime;
it is `293 · 3413`. Euler had given it as a prime in his table of primes above a million (E467).
And `1000081 = 1000² + 9²`, which has no other such decomposition, is a prime.

**What this file proves.** The two decompositions and the factors (`second_way`); the general way
from two decompositions to a divisor (`composite_of_two`); that `1000081` is a sum of two squares
in one way only, and a prime (`one_way`).
-/

namespace Euler.E699

/-- **pp. 68–69**: the second decomposition of `1000009`, and its prime factors. -/
@[euler "E699, 63–69"]
theorem second_way : 1000009 = 1000 ^ 2 + 3 ^ 2 ∧ 1000009 = 235 ^ 2 + 972 ^ 2 ∧
    1000009 = 293 * 3413 ∧ Nat.Prime 293 ∧ Nat.Prime 3413 := by
  norm_num

/-- **pp. 63–64**: a number that is a sum of two squares in two ways is not a prime. -/
@[euler "E699, 63–64"]
theorem composite_of_two {n a b c d : ℕ} (h1 : n = a ^ 2 + b ^ 2) (h2 : n = c ^ 2 + d ^ 2)
    (hac : a ≠ c) (had : a ≠ d) : ¬ n.Prime := by
  intro hp
  have e1 : (n : ℤ) = a ^ 2 + b ^ 2 := by exact_mod_cast h1
  have e2 : (n : ℤ) = c ^ 2 + d ^ 2 := by exact_mod_cast h2
  have hn : (0 : ℤ) < n := by exact_mod_cast hp.pos
  have hprod : (n : ℤ) ∣ (a * d - b * c) * (a * d + b * c) :=
    ⟨a ^ 2 - c ^ 2, by linear_combination (c : ℤ) ^ 2 * e1 - (a : ℤ) ^ 2 * e2⟩
  have hi : (n : ℤ) ^ 2 = (a * d - b * c) ^ 2 + (a * c + b * d) ^ 2 := by
    linear_combination (n : ℤ) * e1 + ((a : ℤ) ^ 2 + b ^ 2) * e2
  have hi' : (n : ℤ) ^ 2 = (a * d + b * c) ^ 2 + (a * c - b * d) ^ 2 := by
    linear_combination (n : ℤ) * e1 + ((a : ℤ) ^ 2 + b ^ 2) * e2
  -- a multiple of `n` whose square is at most `nn` is `0` or `± n`
  have aux : ∀ u v : ℤ, (n : ℤ) ∣ u → (n : ℤ) ^ 2 = u ^ 2 + v ^ 2 → u = 0 ∨ v = 0 := by
    rintro u v ⟨k, rfl⟩ h
    rcases eq_or_ne k 0 with rfl | hk
    · left; ring
    · right
      have hk1 : 1 ≤ k ^ 2 := by have := sq_nonneg k; have := pow_ne_zero 2 hk; omega
      have : v ^ 2 ≤ 0 := by nlinarith [sq_nonneg (n : ℤ)]
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg v))
  have hsq : ∀ x y : ℕ, (x : ℤ) ^ 2 = y ^ 2 → x = y := fun x y h ↦ by
    have : x ^ 2 = y ^ 2 := by exact_mod_cast h
    exact Nat.pow_left_injective two_ne_zero this
  have nz : ∀ x y z w : ℤ, (n : ℤ) = x ^ 2 + y ^ 2 → (n : ℤ) = z ^ 2 + w ^ 2 →
      x * w = y * z → x ^ 2 = z ^ 2 := fun x y z w h h' h'' ↦ by
    have : (n : ℤ) * (x ^ 2 - z ^ 2) = 0 := by
      linear_combination x ^ 2 * h' - z ^ 2 * h + (x * w + y * z) * h''
    rcases mul_eq_zero.mp this with h0 | h0
    · omega
    · linarith
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with h | h
  · rcases aux _ _ h hi with h0 | h0
    · exact hac (hsq a c (nz a b c d e1 e2 (by linear_combination h0)))
    · have := nz a b d (-c) e1 (by linear_combination e2) (by linear_combination -h0)
      exact had (hsq a d this)
  · rcases aux _ _ h hi' with h0 | h0
    · exact hac (hsq a c (by
        have := nz a b c (-d) e1 (by linear_combination e2) (by linear_combination -h0)
        exact this))
    · exact had (hsq a d (nz a b d c e1 (by linear_combination e2) (by linear_combination h0)))

/-- The search for `1000081 = xx + yy`, `x ≤ y`. -/
theorem search : ∀ x ≤ 707, Nat.sqrt (1000081 - x ^ 2) ^ 2 = 1000081 - x ^ 2 → x = 9 := by
  decide +kernel

/-- **pp. 70–73**: `1000081` is a sum of two squares in one way only, and it is a prime. -/
@[euler "E699, 70–73"]
theorem one_way : 1000081 = 1000 ^ 2 + 9 ^ 2 ∧
    (∀ x y : ℕ, 1000081 = x ^ 2 + y ^ 2 → x ≤ y → x = 9 ∧ y = 1000) ∧ Nat.Prime 1000081 := by
  refine ⟨by norm_num, fun x y h hxy ↦ ?_, by norm_num⟩
  have hx : x ≤ 707 := by
    by_contra hc
    have h1 : 708 ≤ x := by omega
    nlinarith
  have hy : 1000081 - x ^ 2 = y ^ 2 := by omega
  have h9 := search x hx (by rw [hy, Nat.sqrt_eq'])
  subst h9
  exact ⟨rfl, Nat.pow_left_injective two_ne_zero (by simp only; omega)⟩

end Euler.E699
