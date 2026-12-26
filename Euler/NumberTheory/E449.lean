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
# Euler, E449: the divisors of pp + 3qq (no. 76, pp. 122–123)

Leonhard Euler, « Demonstrationes circa residua ex divisione potestatum per numeros primos
resultantia », Novi Commentarii academiae scientiarum Petropolitanae 18 (1774), pp. 85–135.

**What the pages state.** No prime `3n − 1` divides a number `pp + 3qq`, and Euler adds that the
same holds of all numbers `3n − 1`, since one that is not prime has at least a prime factor of
this form.

**What this file proves.** This is true of the odd numbers `3n − 1`, for `p` and `q` prime to each
other (`odd`). It is false of the even ones: the prime factor may be `2`. So `14` divides
`5² + 3·1²` and `26` divides `7² + 3·1²` (`even`).
-/

namespace Euler.E449

open NumberTheorySymbols

/-- **No. 76** for the odd numbers `3n − 1`. -/
@[euler "E449, 123"]
theorem odd {d : ℕ} (hd : Odd d) (h3 : d % 3 = 2) {p q : ℤ} (hpq : IsCoprime p q) :
    ¬ (d : ℤ) ∣ p ^ 2 + 3 * q ^ 2 := by
  intro h
  -- `p` and `d` are prime to each other
  have hp : IsCoprime p d := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hr' := Nat.prime_iff_prime_int.1 hr
    have h1 : (r : ℤ) ∣ p := (Int.natCast_dvd_natCast.2 hrd).trans (Int.gcd_dvd_left ..)
    have h2 : (r : ℤ) ∣ d := (Int.natCast_dvd_natCast.2 hrd).trans (Int.gcd_dvd_right ..)
    have h5 : (r : ℤ) ∣ 3 * q ^ 2 := by
      have := dvd_sub (h2.trans h) (dvd_pow h1 two_ne_zero)
      rwa [add_sub_cancel_left] at this
    rcases hr'.dvd_mul.1 h5 with h6 | h6
    · have h7 : r ∣ 3 := by exact_mod_cast h6
      have h8 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h7
      have h9 : r ∣ d := by exact_mod_cast h2
      rw [h8] at h9
      omega
    · exact hr'.not_isUnit (hpq.isUnit_of_dvd' h1 (hr'.dvd_of_dvd_pow h6))
  have e : J(p ^ 2 | d) = J(-3 * q ^ 2 | d) := by
    refine jacobiSym.mod_left' (Int.emod_emod_of_dvd _ dvd_rfl ▸ ?_)
    rw [Int.emod_emod_of_dvd _ dvd_rfl]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by
      rwa [show p ^ 2 - -3 * q ^ 2 = p ^ 2 + 3 * q ^ 2 by ring]))
  have h1 : J(p ^ 2 | d) = 1 := jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.1 hp)
  have h2 : J(-3 | d) = -1 := by
    rw [jacobiSym.mod_right _ hd]
    have : d % (4 * (-3 : ℤ).natAbs) = 5 ∨ d % (4 * (-3 : ℤ).natAbs) = 11 := by
      have := Nat.odd_iff.1 hd
      norm_num
      omega
    rcases this with h | h <;> rw [h] <;> norm_num
  rw [h1, jacobiSym.mul_left, h2, jacobiSym.pow_left] at e
  nlinarith [sq_nonneg J(q | d)]

/-- **No. 76** is false for even numbers: `14 = 3·5 − 1` and `26 = 3·9 − 1`. -/
@[euler "E449, 123"]
theorem even : (14 : ℤ) ∣ 5 ^ 2 + 3 * 1 ^ 2 ∧ (26 : ℤ) ∣ 7 ^ 2 + 3 * 1 ^ 2 ∧
    IsCoprime (5 : ℤ) 1 ∧ IsCoprime (7 : ℤ) 1 :=
  ⟨by norm_num, by norm_num, isCoprime_one_right, isCoprime_one_right⟩

end Euler.E449
