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
# Euler, E26: observations on a theorem of Fermat and on prime numbers (pp. 103–107)

Leonhard Euler, « Observationes de theoremate quodam Fermatiano aliisque ad numeros primos
spectantibus », Commentarii academiae scientiarum Petropolitanae 6 (1738), pp. 103–107.

**What the pages state.** Page 103: `a ^ (2m+1) + 1` is divisible by `a + 1`, and
`a ^ (p(2m+1)) + 1` by `a ^ p + 1`; `a² + 1` is divisible by `5` when `a = 5b ± 3`, `30² + 1` by
`17`, `50² + 1` by `41`, `10⁴ + 1` by `73`, `6⁸ + 1` by `17`, `6¹²⁸ + 1` by `257`. Pages 104–105:
Fermat's numbers `2 ^ (2 ^ m) + 1` are prime for `m = 1, …, 4`, but `2 ^ 32 + 1` is divisible by
`641`. Page 105: `2047 = 2¹¹ − 1` has the divisors `23` and `89`, `2²³ − 1` the divisor `47`,
`511 = 2⁹ − 1` the divisor `7`; if `n = 4m − 1` and `8m − 1` is prime, then `8m − 1` divides
`2 ^ n − 1` (so the exponents `11, 23, 83, 131, 179, 191, 239` give composite numbers); `223`
divides `2³⁷ − 1`, `431` divides `2⁴³ − 1`, and (p. 106) `1103` divides `2²⁹ − 1`, `439` divides
`2⁷³ − 1`. Page 106: the exponents `1, 2, 3, 5, 7, 13, 17, 19, 31, 41, 47` give perfect numbers
`2 ^ (n−1) (2 ^ n − 1)`; and the theorem: if `n + 1` is prime and divides neither `a` nor `b`, it
divides `a ^ n − b ^ n`; hence `2m + 1`, when prime, divides `2 ^ m + 1` if `m = 4p + 1` or
`4p + 2`, and `2 ^ m − 1` if `m = 4p` or `4p − 1`. Page 107: Theorems I–VI.

**What this file proves.** Every divisibility above, by computation; the theorem of p. 105 and the
refinement of p. 106 from Euler's criterion and the value of the Legendre symbol `(2/p)`; the
theorem of p. 106 from Fermat's little theorem in `ZMod p`; Theorems I–III from Euler's totient
theorem; Theorems IV–VI from Euler's criterion, `(2/p)`, quadratic reciprocity for `(3/p)`, and
`(6/p) = (2/p)(3/p)`. Every direction Euler states holds.

**Where they differ.**
* p. 106: the exponents `41` and `47` are wrong: `13367` divides `2⁴¹ − 1` and `2351` divides
  `2⁴⁷ − 1` (`not_prime_two_pow_forty_one_sub_one`, `not_prime_two_pow_forty_seven_sub_one`), so
  `2⁴⁰ (2⁴¹ − 1)` is not perfect (`not_perfect_two_pow_forty_mul`). The exponent `1` gives `1`,
  which is not perfect either; that is not formalised.
* Theorem III is true only with its closing clause « nisi `a` diuidi possit per aliquem horum
  numerorum »: for `a` prime to every one of the primes the remainder is `1`
  (`theorem_III`), and it is `0` when `a` is divisible by all of them (`theorem_III_mod`); when
  `a` is divisible by some but not all, the remainder can be anything
  (`theorem_III_needs_clause`: `2² mod 6 = 4`).
* The theorems of pp. 106–107 are stated here for a prime `2n + 1` (Euler's « Denotante `2n + 1`
  numerum primum », understood for Theorems V and VI as well) and with the divisibility in `ℤ`.
-/

namespace Euler.E026

/-! ### Page 103: divisors of `a ^ n + 1` -/

/-- `a ^ (2m+1) + 1` is divisible by `a + 1`. -/
@[euler "E26, 103"]
theorem add_one_dvd_pow_add_one (a : ℤ) (m : ℕ) : a + 1 ∣ a ^ (2 * m + 1) + 1 := by
  simpa using Odd.add_dvd_pow_add_pow a 1 (odd_two_mul_add_one m)

/-- `a ^ (p(2m+1)) + 1` is divisible by `a ^ p + 1`. -/
@[euler "E26, 103"]
theorem pow_add_one_dvd_pow_add_one (a : ℤ) (p m : ℕ) :
    a ^ p + 1 ∣ a ^ (p * (2 * m + 1)) + 1 := by
  rw [pow_mul]
  exact add_one_dvd_pow_add_one (a ^ p) m

/-- `a² + 1` is divisible by `5` exactly when `a = 5b ± 3` (the sign is printed as a `+` with a
bar under it). -/
@[euler "E26, 103"]
theorem five_dvd_sq_add_one_iff (a : ℤ) :
    5 ∣ a ^ 2 + 1 ↔ ∃ b, a = 5 * b + 3 ∨ a = 5 * b - 3 := by
  obtain ⟨q, r, hr0, hr5, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 5 ∧ a = 5 * q + r :=
    ⟨a / 5, a % 5, Int.emod_nonneg a (by norm_num), Int.emod_lt_of_pos a (by norm_num),
      (Int.ediv_add_emod a 5).symm⟩
  have key : (5 : ℤ) ∣ (5 * q + r) ^ 2 + 1 ↔ (5 : ℤ) ∣ r ^ 2 + 1 := by
    rw [show (5 * q + r) ^ 2 + 1 = 5 * (5 * q ^ 2 + 2 * q * r) + (r ^ 2 + 1) by ring,
      dvd_add_right (dvd_mul_right _ _)]
  rw [key]
  constructor
  · intro h
    interval_cases r
    · norm_num at h
    · norm_num at h
    · exact ⟨q + 1, Or.inr (by ring)⟩
    · exact ⟨q, Or.inl (by ring)⟩
    · norm_num at h
  · rintro ⟨b, hb | hb⟩
    · have : r = 3 := by omega
      subst this; norm_num
    · have : r = 2 := by omega
      subst this; norm_num

/-- The other divisibilities of p. 103: `17 ∣ 30² + 1`, `41 ∣ 50² + 1`, `73 ∣ 10⁴ + 1`,
`17 ∣ 6⁸ + 1` and `257 ∣ 6¹²⁸ + 1`. -/
@[euler "E26, 103"]
theorem dvd_examples :
    17 ∣ 30 ^ 2 + 1 ∧ 41 ∣ 50 ^ 2 + 1 ∧ 73 ∣ 10 ^ 4 + 1 ∧ 17 ∣ 6 ^ 8 + 1 ∧
      257 ∣ 6 ^ 128 + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Pages 104–105: Fermat's numbers -/

/-- Fermat's numbers `2 ^ (2 ^ m) + 1` are prime for `m = 1, 2, 3, 4`: `5, 17, 257, 65537`. -/
@[euler "E26, 104"]
theorem fermat_prime_one_to_four :
    (2 ^ 2 ^ 1 + 1).Prime ∧ (2 ^ 2 ^ 2 + 1).Prime ∧ (2 ^ 2 ^ 3 + 1).Prime ∧
      (2 ^ 2 ^ 4 + 1).Prime := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- `641` divides `2 ^ 32 + 1 = 4294967297`. -/
@[euler "E26, 105"]
theorem six_hundred_forty_one_dvd : 641 ∣ 2 ^ 32 + 1 := by
  norm_num

/-- `2 ^ (2 ^ 5) + 1` is not prime: Fermat's assertion fails. -/
@[euler "E26, 104–105"]
theorem not_prime_fermat_five : ¬ (2 ^ 2 ^ 5 + 1).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 641) (by norm_num) (by norm_num) (by norm_num)

/-! ### Pages 105–106: divisors of `2 ^ n − 1` -/

/-- The divisors Euler gives of `2 ^ n − 1` for `n` prime (and `7 ∣ 2⁹ − 1`): `23` and `89`
divide `2¹¹ − 1 = 2047`, `47` divides `2²³ − 1`, `223` divides `2³⁷ − 1`, `431` divides
`2⁴³ − 1`, `1103` divides `2²⁹ − 1` and `439` divides `2⁷³ − 1`. -/
@[euler "E26, 105–106"]
theorem mersenne_divisors :
    7 ∣ 2 ^ 9 - 1 ∧ 23 ∣ 2 ^ 11 - 1 ∧ 89 ∣ 2 ^ 11 - 1 ∧ 47 ∣ 2 ^ 23 - 1 ∧
      223 ∣ 2 ^ 37 - 1 ∧ 431 ∣ 2 ^ 43 - 1 ∧ 1103 ∣ 2 ^ 29 - 1 ∧ 439 ∣ 2 ^ 73 - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Euler's criterion for `p = 2n + 1` -/

section Legendre

variable {n : ℕ}

/-- Euler's criterion: for `p = 2n + 1` prime, `p ∣ a ^ n − (a / p)`. -/
theorem dvd_pow_sub_legendreSym (hp : (2 * n + 1).Prime) (a : ℤ) :
    (2 * n + 1 : ℤ) ∣ a ^ n - legendreSym (2 * n + 1) a := by
  haveI := Fact.mk hp
  have h := legendreSym.eq_pow (2 * n + 1) a
  rw [show (2 * n + 1) / 2 = n by omega] at h
  have e : ((2 * n + 1 : ℕ) : ℤ) = 2 * n + 1 := by push_cast; ring
  rw [← e, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, h, sub_self]

theorem dvd_pow_sub_one_of_legendreSym (hp : (2 * n + 1).Prime) {a : ℤ}
    (h : legendreSym (2 * n + 1) a = 1) : (2 * n + 1 : ℤ) ∣ a ^ n - 1 := by
  have := dvd_pow_sub_legendreSym hp a
  rwa [h] at this

theorem dvd_pow_add_one_of_legendreSym (hp : (2 * n + 1).Prime) {a : ℤ}
    (h : legendreSym (2 * n + 1) a = -1) : (2 * n + 1 : ℤ) ∣ a ^ n + 1 := by
  have := dvd_pow_sub_legendreSym hp a
  rwa [h, sub_neg_eq_add] at this

theorem dvd_pow_add_pow_of_legendreSym (hp : (2 * n + 1).Prime) {a b : ℤ}
    (h : legendreSym (2 * n + 1) a + legendreSym (2 * n + 1) b = 0) :
    (2 * n + 1 : ℤ) ∣ a ^ n + b ^ n := by
  have h1 := dvd_pow_sub_legendreSym hp a
  have h2 := dvd_pow_sub_legendreSym hp b
  have e : a ^ n + b ^ n = (a ^ n - legendreSym (2 * n + 1) a) +
      (b ^ n - legendreSym (2 * n + 1) b) +
      (legendreSym (2 * n + 1) a + legendreSym (2 * n + 1) b) := by ring
  rw [e, h, add_zero]
  exact dvd_add h1 h2

theorem dvd_pow_sub_pow_of_legendreSym (hp : (2 * n + 1).Prime) {a b : ℤ}
    (h : legendreSym (2 * n + 1) a - legendreSym (2 * n + 1) b = 0) :
    (2 * n + 1 : ℤ) ∣ a ^ n - b ^ n := by
  have h1 := dvd_pow_sub_legendreSym hp a
  have h2 := dvd_pow_sub_legendreSym hp b
  have e : a ^ n - b ^ n = (a ^ n - legendreSym (2 * n + 1) a) -
      (b ^ n - legendreSym (2 * n + 1) b) +
      (legendreSym (2 * n + 1) a - legendreSym (2 * n + 1) b) := by ring
  rw [e, h, add_zero]
  exact dvd_sub h1 h2

/-- `(2/p) = 1` for `p = 2n + 1` prime with `n ≡ 0, 3 mod 4`, i.e. `p ≡ 1, 7 mod 8`. -/
theorem legendreSym_two_eq_one (hp : (2 * n + 1).Prime) (h : n % 4 = 0 ∨ n % 4 = 3) :
    legendreSym (2 * n + 1) 2 = 1 := by
  haveI := Fact.mk hp
  rw [legendreSym.at_two (p := 2 * n + 1) (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (by omega), if_pos (by omega)]

/-- `(2/p) = −1` for `p = 2n + 1` prime with `n ≡ 1, 2 mod 4`, i.e. `p ≡ 3, 5 mod 8`. -/
theorem legendreSym_two_eq_neg_one (hp : (2 * n + 1).Prime) (h : n % 4 = 1 ∨ n % 4 = 2) :
    legendreSym (2 * n + 1) 2 = -1 := by
  haveI := Fact.mk hp
  rw [legendreSym.at_two (p := 2 * n + 1) (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
    if_neg (by omega), if_neg (by omega)]

/-- Quadratic reciprocity for `3`: `(3/p) = (−1) ^ n (p/3)` for `p = 2n + 1` prime. -/
theorem legendreSym_three (hp : (2 * n + 1).Prime) :
    legendreSym (2 * n + 1) 3 = (-1) ^ n * legendreSym 3 ((2 * n + 1 : ℕ) : ℤ) := by
  haveI := Fact.mk hp
  haveI := Nat.fact_prime_three
  have h := legendreSym.quadratic_reciprocity' (p := 3) (q := 2 * n + 1) (by decide)
    (by omega)
  have e : 3 / 2 * ((2 * n + 1) / 2) = n := by
    rw [show (3 : ℕ) / 2 = 1 from rfl, one_mul]; omega
  rw [e, Nat.cast_ofNat] at h
  exact h

theorem legendreSym_three_of_emod_one {x : ℤ} (h : x % 3 = 1) : legendreSym 3 x = 1 := by
  haveI := Nat.fact_prime_three
  have h' : x % ((3 : ℕ) : ℤ) = 1 := by exact_mod_cast h
  rw [legendreSym.mod 3 x, h', legendreSym.at_one]

theorem legendreSym_three_of_emod_two {x : ℤ} (h : x % 3 = 2) : legendreSym 3 x = -1 := by
  haveI := Nat.fact_prime_three
  have h' : x % ((3 : ℕ) : ℤ) = 2 := by exact_mod_cast h
  rw [legendreSym.mod 3 x, h', legendreSym.at_two (p := 3) (by decide),
    ZMod.χ₈_nat_eq_if_mod_eight]
  first | decide | norm_num

/-- `(3/p) = 1` for `p = 2n + 1` prime with `n ≡ 0, 5 mod 6`, i.e. `p ≡ ±1 mod 12`. -/
theorem legendreSym_three_eq_one (hp : (2 * n + 1).Prime) (h : n % 6 = 0 ∨ n % 6 = 5) :
    legendreSym (2 * n + 1) 3 = 1 := by
  rw [legendreSym_three hp]
  rcases h with h | h
  · have he : Even n := ⟨n / 2, by omega⟩
    have h3 : ((2 * n + 1 : ℕ) : ℤ) % 3 = 1 := by push_cast; omega
    rw [he.neg_one_pow, legendreSym_three_of_emod_one h3, one_mul]
  · have ho : Odd n := ⟨n / 2, by omega⟩
    have h3 : ((2 * n + 1 : ℕ) : ℤ) % 3 = 2 := by push_cast; omega
    rw [ho.neg_one_pow, legendreSym_three_of_emod_two h3]
    norm_num

/-- `(3/p) = −1` for `p = 2n + 1` prime with `n ≡ 2, 3 mod 6`, i.e. `p ≡ ±5 mod 12`. -/
theorem legendreSym_three_eq_neg_one (hp : (2 * n + 1).Prime) (h : n % 6 = 2 ∨ n % 6 = 3) :
    legendreSym (2 * n + 1) 3 = -1 := by
  rw [legendreSym_three hp]
  rcases h with h | h
  · have he : Even n := ⟨n / 2, by omega⟩
    have h3 : ((2 * n + 1 : ℕ) : ℤ) % 3 = 2 := by push_cast; omega
    rw [he.neg_one_pow, legendreSym_three_of_emod_two h3, one_mul]
  · have ho : Odd n := ⟨n / 2, by omega⟩
    have h3 : ((2 * n + 1 : ℕ) : ℤ) % 3 = 1 := by push_cast; omega
    rw [ho.neg_one_pow, legendreSym_three_of_emod_one h3, mul_one]

theorem legendreSym_six (hp : (2 * n + 1).Prime) :
    legendreSym (2 * n + 1) 6 = legendreSym (2 * n + 1) 2 * legendreSym (2 * n + 1) 3 := by
  haveI := Fact.mk hp
  rw [show (6 : ℤ) = 2 * 3 by norm_num, legendreSym.mul]

end Legendre

/-! ### Page 106: `2m + 1` divides `2 ^ m ± 1` -/

/-- `2m + 1`, when prime, divides `2 ^ m + 1` if `m = 4p + 1` or `m = 4p + 2`. -/
@[euler "E26, 106"]
theorem dvd_two_pow_add_one {m : ℕ} (hp : (2 * m + 1).Prime) (h : m % 4 = 1 ∨ m % 4 = 2) :
    (2 * m + 1 : ℤ) ∣ 2 ^ m + 1 :=
  dvd_pow_add_one_of_legendreSym hp (legendreSym_two_eq_neg_one hp h)

/-- `2m + 1`, when prime, divides `2 ^ m − 1` if `m = 4p` or `m = 4p − 1`. -/
@[euler "E26, 106"]
theorem dvd_two_pow_sub_one {m : ℕ} (hp : (2 * m + 1).Prime) (h : m % 4 = 0 ∨ m % 4 = 3) :
    (2 * m + 1 : ℤ) ∣ 2 ^ m - 1 :=
  dvd_pow_sub_one_of_legendreSym hp (legendreSym_two_eq_one hp h)

/-! ### Page 105: the theorem on `n = 4m − 1` -/

/-- If `n = 4m − 1` and `8m − 1` is prime, then `8m − 1` divides `2 ^ n − 1`. -/
@[euler "E26, 105"]
theorem dvd_two_pow_four_mul_sub_one {m : ℕ} (hm : 1 ≤ m) (hp : (8 * m - 1).Prime) :
    ((8 * m - 1 : ℕ) : ℤ) ∣ 2 ^ (4 * m - 1) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e1 : 8 * (k + 1) - 1 = 2 * (4 * k + 3) + 1 := by omega
  have e2 : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  rw [e1] at hp ⊢
  rw [e2]
  have := dvd_two_pow_sub_one hp (by omega)
  push_cast at this ⊢
  exact this

/-- The exponents `11, 23, 83, 131, 179, 191, 239` that the theorem of p. 105 excludes: `2n + 1`
is prime and divides `2 ^ n − 1`. -/
@[euler "E26, 105"]
theorem excluded_exponents :
    23 ∣ 2 ^ 11 - 1 ∧ 47 ∣ 2 ^ 23 - 1 ∧ 167 ∣ 2 ^ 83 - 1 ∧ 263 ∣ 2 ^ 131 - 1 ∧
      359 ∣ 2 ^ 179 - 1 ∧ 383 ∣ 2 ^ 191 - 1 ∧ 479 ∣ 2 ^ 239 - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Page 106: Euler's error on the perfect numbers -/

/-- `13367` divides `2⁴¹ − 1`: the exponent `41`, which Euler lists, gives no prime. -/
@[euler "E26, 106"]
theorem not_prime_two_pow_forty_one_sub_one : ¬ (2 ^ 41 - 1).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 13367) (by norm_num) (by norm_num) (by norm_num)

/-- `2351` divides `2⁴⁷ − 1`: the exponent `47`, which Euler lists, gives no prime. -/
@[euler "E26, 106"]
theorem not_prime_two_pow_forty_seven_sub_one : ¬ (2 ^ 47 - 1).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 2351) (by norm_num) (by norm_num) (by norm_num)

/-- `2⁴⁰ (2⁴¹ − 1)` is not perfect, against the list of p. 106: the sum of its divisors is
`(2⁴¹ − 1) σ(2⁴¹ − 1)`, which would force the proper divisors of `2⁴¹ − 1` to sum to `1`, that is
`2⁴¹ − 1` to be prime. -/
@[euler "E26, 106"]
theorem not_perfect_two_pow_forty_mul : ¬ (2 ^ 40 * (2 ^ 41 - 1)).Perfect := by
  intro h
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num),
    Nat.Coprime.sum_divisors_mul (by norm_num)] at h
  have h2 : ∑ d ∈ (2 ^ 40).divisors, d = 2 ^ 41 - 1 := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl] <;>
      norm_num
  rw [h2, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ (2 ^ 41 - 1).properDivisors, i := ⟨_, rfl⟩
  rw [← hS] at h
  have h1 : S = 1 := by norm_num at h; omega
  rw [hS] at h1
  exact not_prime_two_pow_forty_one_sub_one (Nat.sum_properDivisors_eq_one_iff_prime.mp h1)

/-! ### Page 106: the theorem on `a ^ n − b ^ n` -/

/-- If `p` is prime and divides neither `a` nor `b`, it divides `a ^ (p−1) − b ^ (p−1)` (Euler
writes `n + 1` for `p`). -/
@[euler "E26, 106"]
theorem dvd_pow_sub_pow {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : (p : ℤ) ∣ a ^ (p - 1) - b ^ (p - 1) := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb ⊢
  rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, ZMod.pow_card_sub_one_eq_one ha,
    ZMod.pow_card_sub_one_eq_one hb, sub_self]

/-- Hence `2m + 1`, when prime, divides `2 ^ (2m) − 1`. -/
@[euler "E26, 106"]
theorem dvd_two_pow_two_mul_sub_one {m : ℕ} (hp : (2 * m + 1).Prime) :
    (2 * m + 1 : ℤ) ∣ 2 ^ (2 * m) - 1 := by
  have := hp.two_le
  have := dvd_pow_sub_pow hp (a := 2) (b := 1)
    (fun h ↦ by have := Int.le_of_dvd (by norm_num) h; push_cast at this; omega)
    (fun h ↦ by have := Int.le_of_dvd (by norm_num) h; push_cast at this; omega)
  rw [Nat.add_sub_cancel, one_pow] at this
  push_cast at this
  exact this

/-- Hence `2m + 1`, when prime, divides `2 ^ m + 1` or `2 ^ m − 1`. -/
@[euler "E26, 106"]
theorem dvd_two_pow_add_one_or_sub_one {m : ℕ} (hp : (2 * m + 1).Prime) :
    (2 * m + 1 : ℤ) ∣ 2 ^ m + 1 ∨ (2 * m + 1 : ℤ) ∣ 2 ^ m - 1 := by
  have hpz : Prime (2 * m + 1 : ℤ) := by
    have := Nat.prime_iff_prime_int.mp hp
    push_cast at this
    exact this
  apply hpz.dvd_or_dvd
  rw [show ((2 : ℤ) ^ m + 1) * (2 ^ m - 1) = 2 ^ (2 * m) - 1 by ring]
  exact dvd_two_pow_two_mul_sub_one hp

/-! ### Page 107: Theorems I–VI -/

/-- **Theorem II.** For `n` prime, every power of exponent `n ^ (m−1) (n − 1)` leaves `0` or `1`
when divided by `n ^ m`. -/
@[euler "E26, 107"]
theorem theorem_II {n : ℕ} (hn : n.Prime) (a m : ℕ) :
    a ^ (n ^ (m - 1) * (n - 1)) % n ^ m = 0 ∨ a ^ (n ^ (m - 1) * (n - 1)) % n ^ m = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · left; simp
  by_cases ha : n ∣ a
  · left
    apply Nat.mod_eq_zero_of_dvd
    obtain ⟨c, rfl⟩ := ha
    rw [mul_pow]
    apply Dvd.dvd.mul_right
    apply pow_dvd_pow
    have : m - 1 < n ^ (m - 1) := Nat.lt_pow_self hn.one_lt
    have h2 : 1 ≤ n - 1 := by have := hn.two_le; omega
    calc m ≤ n ^ (m - 1) * 1 := by omega
      _ ≤ n ^ (m - 1) * (n - 1) := Nat.mul_le_mul le_rfl h2
  · right
    have hcop : a.Coprime (n ^ m) :=
      Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hn).mpr ha).symm
    have h : a ^ (n ^ m).totient % n ^ m = 1 % n ^ m := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime_pow hn hm] at h
    rw [h]
    exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) hn.one_lt)

/-- **Theorem I** (Fermat). For `n` prime, every power of exponent `n − 1` leaves `0` or `1` when
divided by `n`. -/
@[euler "E26, 107"]
theorem theorem_I {n : ℕ} (hn : n.Prime) (a : ℕ) :
    a ^ (n - 1) % n = 0 ∨ a ^ (n - 1) % n = 1 := by
  have := theorem_II hn a 1
  rwa [Nat.sub_self, pow_zero, one_mul, pow_one] at this

/-- **Theorem III.** For distinct primes `m, n, p, q, …` (a finite set `S`), and `A` the least
common multiple of `m − 1, n − 1, p − 1, q − 1, …`, every `a` divisible by none of them satisfies
`a ^ A ≡ 1` modulo `m n p q ⋯`. -/
@[euler "E26, 107"]
theorem theorem_III {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {a : ℕ} (ha : ∀ p ∈ S, ¬ p ∣ a) :
    Nat.ModEq (∏ p ∈ S, p) (a ^ S.lcm (fun p ↦ p - 1)) 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp [Nat.ModEq]
    · exact absurd (dvd_zero p) (ha p hp)
  have h1 : 1 ≤ a ^ S.lcm (fun p ↦ p - 1) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ha0.ne')
  refine ((Nat.modEq_iff_dvd' h1).mpr ?_).symm
  apply Finset.prod_primes_dvd
  · exact fun p hp ↦ (hS p hp).prime
  · intro p hp
    have hp' := hS p hp
    have hd : p - 1 ∣ S.lcm (fun p ↦ p - 1) := Finset.dvd_lcm hp
    obtain ⟨k, hk⟩ := hd
    have hcop : a.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp').mpr (ha p hp)).symm
    have hf : Nat.ModEq p (a ^ (p - 1)) 1 := Nat.ModEq.pow_card_sub_one_eq_one hp' hcop
    have hA : Nat.ModEq p (a ^ S.lcm (fun p ↦ p - 1)) 1 := by
      have := hf.pow k
      rwa [one_pow, ← pow_mul, ← hk] at this
    exact (Nat.modEq_iff_dvd' h1).mp hA.symm

/-- **Theorem III**, as Euler states it: the remainder of `a ^ A` divided by `m n p q ⋯` is `0` or
`1`, `a` being either prime to every one of the primes or (the case of the remainder `0`)
divisible by all of them. -/
@[euler "E26, 107"]
theorem theorem_III_mod {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℕ)
    (h : (∀ p ∈ S, ¬ p ∣ a) ∨ ∀ p ∈ S, p ∣ a) :
    a ^ S.lcm (fun p ↦ p - 1) % ∏ p ∈ S, p = 0 ∨ a ^ S.lcm (fun p ↦ p - 1) % ∏ p ∈ S, p = 1 := by
  rcases h with h | h
  · have e : a ^ S.lcm (fun p ↦ p - 1) % ∏ p ∈ S, p = 1 % ∏ p ∈ S, p := theorem_III hS h
    by_cases hN : ∏ p ∈ S, p = 1
    · left; rw [hN, Nat.mod_one]
    · right; rw [e]; exact Nat.one_mod_eq_one.mpr hN
  · left
    apply Nat.mod_eq_zero_of_dvd
    have hNa : ∏ p ∈ S, p ∣ a := Finset.prod_primes_dvd a (fun p hp ↦ (hS p hp).prime) h
    have hA : S.lcm (fun p ↦ p - 1) ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨p, hp, hp0⟩
      have hp1 : p - 1 = 0 := hp0
      have := (hS p hp).two_le
      omega
    exact hNa.trans (dvd_pow_self a hA)

/-- Theorem III needs its clause « unless `a` is divisible by one of these numbers »: for the
primes `2, 3`, `A = lcm(1, 2) = 2`, and `2 ^ 2 = 4` leaves `4` when divided by `6`. -/
@[euler "E26, 107"]
theorem theorem_III_needs_clause : 2 ^ Nat.lcm (2 - 1) (3 - 1) % (2 * 3) = 4 := by
  decide

/-- **Theorem IV**, first part. For `2n + 1` prime, `2n + 1` divides `3 ^ n + 1` if `n = 6p + 2`
or `n = 6p + 3`. -/
@[euler "E26, 107"]
theorem theorem_IV_add {n : ℕ} (hp : (2 * n + 1).Prime) (h : n % 6 = 2 ∨ n % 6 = 3) :
    (2 * n + 1 : ℤ) ∣ 3 ^ n + 1 :=
  dvd_pow_add_one_of_legendreSym hp (legendreSym_three_eq_neg_one hp h)

/-- **Theorem IV**, second part. For `2n + 1` prime, `2n + 1` divides `3 ^ n − 1` if `n = 6p` or
`n = 6p − 1`. -/
@[euler "E26, 107"]
theorem theorem_IV_sub {n : ℕ} (hp : (2 * n + 1).Prime) (h : n % 6 = 0 ∨ n % 6 = 5) :
    (2 * n + 1 : ℤ) ∣ 3 ^ n - 1 :=
  dvd_pow_sub_one_of_legendreSym hp (legendreSym_three_eq_one hp h)

/-- `(6/p) = −1` and `(3/p) = −(2/p)` for `p = 2n + 1` prime and `n ≡ 3, 5, 6, 8 mod 12`. -/
theorem legendreSym_of_mod_twelve_add {n : ℕ} (hp : (2 * n + 1).Prime)
    (h : n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 8) :
    legendreSym (2 * n + 1) 3 + legendreSym (2 * n + 1) 2 = 0 ∧
      legendreSym (2 * n + 1) 6 = -1 := by
  rw [legendreSym_six hp]
  rcases h with h | h | h | h
  · rw [legendreSym_three_eq_neg_one hp (by omega), legendreSym_two_eq_one hp (by omega)]
    norm_num
  · rw [legendreSym_three_eq_one hp (by omega), legendreSym_two_eq_neg_one hp (by omega)]
    norm_num
  · rw [legendreSym_three_eq_one hp (by omega), legendreSym_two_eq_neg_one hp (by omega)]
    norm_num
  · rw [legendreSym_three_eq_neg_one hp (by omega), legendreSym_two_eq_one hp (by omega)]
    norm_num

/-- `(6/p) = 1` and `(3/p) = (2/p)` for `p = 2n + 1` prime and `n ≡ 0, 2, 9, 11 mod 12`. -/
theorem legendreSym_of_mod_twelve_sub {n : ℕ} (hp : (2 * n + 1).Prime)
    (h : n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 9 ∨ n % 12 = 11) :
    legendreSym (2 * n + 1) 3 - legendreSym (2 * n + 1) 2 = 0 ∧
      legendreSym (2 * n + 1) 6 = 1 := by
  rw [legendreSym_six hp]
  rcases h with h | h | h | h
  · rw [legendreSym_three_eq_one hp (by omega), legendreSym_two_eq_one hp (by omega)]
    norm_num
  · rw [legendreSym_three_eq_neg_one hp (by omega), legendreSym_two_eq_neg_one hp (by omega)]
    norm_num
  · rw [legendreSym_three_eq_neg_one hp (by omega), legendreSym_two_eq_neg_one hp (by omega)]
    norm_num
  · rw [legendreSym_three_eq_one hp (by omega), legendreSym_two_eq_one hp (by omega)]
    norm_num

/-- **Theorem V**, first part. For `2n + 1` prime, `2n + 1` divides `3 ^ n + 2 ^ n` if
`n = 12p + 3, 12p + 5, 12p + 6` or `12p + 8`. -/
@[euler "E26, 107"]
theorem theorem_V_add {n : ℕ} (hp : (2 * n + 1).Prime)
    (h : n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 8) :
    (2 * n + 1 : ℤ) ∣ 3 ^ n + 2 ^ n :=
  dvd_pow_add_pow_of_legendreSym hp (legendreSym_of_mod_twelve_add hp h).1

/-- **Theorem V**, second part. For `2n + 1` prime, `2n + 1` divides `3 ^ n − 2 ^ n` if
`n = 12p, 12p + 2, 12p + 9` or `12p + 11`. -/
@[euler "E26, 107"]
theorem theorem_V_sub {n : ℕ} (hp : (2 * n + 1).Prime)
    (h : n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 9 ∨ n % 12 = 11) :
    (2 * n + 1 : ℤ) ∣ 3 ^ n - 2 ^ n :=
  dvd_pow_sub_pow_of_legendreSym hp (legendreSym_of_mod_twelve_sub hp h).1

/-- **Theorem VI**, first part: `6 ^ n + 1` under the conditions of `3 ^ n + 2 ^ n`. -/
@[euler "E26, 107"]
theorem theorem_VI_add {n : ℕ} (hp : (2 * n + 1).Prime)
    (h : n % 12 = 3 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 8) :
    (2 * n + 1 : ℤ) ∣ 6 ^ n + 1 :=
  dvd_pow_add_one_of_legendreSym hp (legendreSym_of_mod_twelve_add hp h).2

/-- **Theorem VI**, second part: `6 ^ n − 1` under the conditions of `3 ^ n − 2 ^ n`. -/
@[euler "E26, 107"]
theorem theorem_VI_sub {n : ℕ} (hp : (2 * n + 1).Prime)
    (h : n % 12 = 0 ∨ n % 12 = 2 ∨ n % 12 = 9 ∨ n % 12 = 11) :
    (2 * n + 1 : ℤ) ∣ 6 ^ n - 1 :=
  dvd_pow_sub_one_of_legendreSym hp (legendreSym_of_mod_twelve_sub hp h).2

end Euler.E026
