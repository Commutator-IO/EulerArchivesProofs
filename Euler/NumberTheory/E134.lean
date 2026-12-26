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
# Euler, E134: the prime divisors of a^(2^m) + b^(2^m) (§§ 29–32, pp. 32–33)

Leonhard Euler, « Theoremata circa divisores numerorum », Novi Commentarii academiae scientiarum
Petropolitanae 1 (1747/48, printed 1750), pp. 20–48.

**What the pages state.** For `a` and `b` prime to each other, the numbers `a^(2^m) + b^(2^m)` have
no prime divisors but `2` and those of the form `2^(m+1) n + 1`. For `2³² + 1` only the primes
`64n + 1` have to be tried, `193`, `257`, `449`, `577`, `641`, and the fifth divides it.

**What this file proves.** The theorem (`prime_divisor`), by the order of `a/b` modulo the prime;
that these five are the first primes `64n + 1`, and that `641` is the first of them that divides
`2³² + 1` (`fermat_five`).
-/

namespace Euler.E134

/-- **p. 32, § 29**: an odd prime divisor of `a^(2^m) + b^(2^m)`, for `a` and `b` prime to each
other, is of the form `2^(m+1) n + 1`. -/
@[euler "E134, 32"]
theorem prime_divisor {a b m p : ℕ} (hab : a.Coprime b) (hp : p.Prime) (h2 : p ≠ 2)
    (h : p ∣ a ^ 2 ^ m + b ^ 2 ^ m) : ∃ n, p = 2 ^ (m + 1) * n + 1 := by
  have := Fact.mk hp
  have := Fact.mk (show 2 < p by have := hp.two_le; omega)
  have h0 : (a : ZMod p) ^ 2 ^ m + (b : ZMod p) ^ 2 ^ m = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr h
  have hb : (b : ZMod p) ≠ 0 := fun hb ↦ by
    have ha : (a : ZMod p) = 0 := by
      rw [hb, zero_pow (by positivity), add_zero] at h0
      exact pow_eq_zero_iff (by positivity) |>.mp h0
    exact hp.one_lt.ne' (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd
      ((ZMod.natCast_eq_zero_iff _ p).mp ha) ((ZMod.natCast_eq_zero_iff _ p).mp hb)))
  have hx : ((a : ZMod p) / b) ^ 2 ^ m = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hb)]
    linear_combination h0
  have ho : orderOf ((a : ZMod p) / b) = 2 ^ (m + 1) := by
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [hx]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hx]; norm_num
  have hne : (a : ZMod p) / b ≠ 0 := fun h' ↦ by
    rw [h', zero_pow (by positivity)] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  obtain ⟨n, hn⟩ := ho ▸ ZMod.orderOf_dvd_card_sub_one hne
  exact ⟨n, by have := hp.one_lt; omega⟩

/-- **p. 33, § 32**: the primes `64n + 1` up to `641` are Euler's five, and the last alone divides
`2³² + 1`. -/
@[euler "E134, 33"]
theorem fermat_five :
    (Finset.range 642).filter (fun p ↦ p.Prime ∧ p % 64 = 1) = {193, 257, 449, 577, 641} ∧
      ∀ p ∈ ({193, 257, 449, 577, 641} : Finset ℕ), p ∣ 2 ^ 32 + 1 ↔ p = 641 := by
  constructor <;> decide +kernel

end Euler.E134
