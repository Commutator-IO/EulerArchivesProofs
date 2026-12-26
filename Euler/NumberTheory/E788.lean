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
# Euler, E788: statements on primes in the letters to and from Goldbach

Leonhard Euler and Christian Goldbach, letters, in P. H. Fuss (ed.), « Correspondance mathématique
et physique de quelques célèbres géomètres du XVIIIème siècle » 1 (1843), pp. 264, 450, 467, 472,
594–597, 605, 664.

**What the pages state.** P. 594, Goldbach: every odd number is `2aa + p` with `p` prime. P. 596,
Euler: he found it true for all odd numbers below `1000`, and believes it without swearing to it.
P. 597, Euler: `959` is the number at which he first met with an exception to the like statement for
`2ᵃ + p`. P. 264, Euler: if `aa + 4n` is a prime `p` and `d` divides `n`, then `p` is of the form
`dxx + yy`; p. 605, he sees that this fails in integers for `89` and `d = 11`, but not in fractions.
P. 450, Euler: it seems to him that `8n + 7 = (8m + 3)(2q + 1)² + 4(2p + 1)²` with `8m + 3` prime.
P. 467, Goldbach: every `8n + 2` is a sum of two squares, or becomes one when a power of `4` is
taken away; p. 472, Euler can find no case against it.
P. 664, Euler: the primes that are at the same time of the forms `aa + bb`, `cc + 2dd`, `ee + 3ff`
and `gg + 5hh` are only those of the form `120x + 1`.

**What this file proves.** Goldbach's statement is true below `1000` (`below_thousand`) and false
for `5777` and `5993` (`not_double_square_add_prime`). `959` is an exception to the other one, and
so is `905`, which comes before it (`not_two_pow_add_prime`). The theorem of p. 264 is false, and
Euler's fractions for `89` are right (`eighty_nine`). The guess of p. 450 fails for `191`
(`one_ninety_one`), and Goldbach's formula for `658` (`six_fifty_eight`). The statement of p. 664
is false: `409` is a prime of the four forms (`four_forms`).

**Already known.** M. Stern and his students found `5777` and `5993` in 1856, after L. Hodges
(1993).
-/

namespace Euler.E788

/-- `m` has a divisor below `80`, not the unit nor `m`. -/
def HasDivisor (m : ℕ) : Prop := ∃ d < 80, 2 ≤ d ∧ d < m ∧ m % d = 0

instance : DecidablePred HasDivisor := fun m ↦ by unfold HasDivisor; infer_instance

/-- `m` has no divisor below `32`, but for the unit and `m`. -/
def Trial (m : ℕ) : Prop := 2 ≤ m ∧ ∀ d < 32, 2 ≤ d → d < m → m % d ≠ 0

instance : DecidablePred Trial := fun m ↦ by unfold Trial; infer_instance

theorem not_prime_of_divisor {m : ℕ} (h : HasDivisor m) : ¬ m.Prime := by
  obtain ⟨d, -, h2, hm, h0⟩ := h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h0) h2 hm

theorem prime_of_trial {m : ℕ} (hm : m < 1024) (h' : Trial m) : m.Prime := by
  obtain ⟨h2, h⟩ := h'
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun d hd hs hdvd ↦ ?_⟩
  have h1 : d * d ≤ m := Nat.le_sqrt.mp hs
  exact h d (by nlinarith) hd (by nlinarith) (Nat.mod_eq_zero_of_dvd hdvd)

/-- **p. 596**: every odd number from `3` to `999` is `2aa + p`. -/
@[euler "E788, 594–596"]
theorem below_thousand : ∀ n < 500, 1 ≤ n → ∃ a < 23, 2 * a ^ 2 ≤ 2 * n + 1 ∧
    (2 * n + 1 - 2 * a ^ 2).Prime := by
  have key : ∀ n < 500, 1 ≤ n → ∃ a < 23, 2 * a ^ 2 ≤ 2 * n + 1 ∧
      Trial (2 * n + 1 - 2 * a ^ 2) := by
    decide +kernel
  intro n hn h1
  obtain ⟨a, ha, hle, h⟩ := key n hn h1
  exact ⟨a, ha, hle, prime_of_trial (by omega) h⟩

/-- **p. 594**: `5777` and `5993` are not of the form `2aa + p`. -/
@[euler "E788, 594"]
theorem not_double_square_add_prime {n : ℕ} (hn : n = 5777 ∨ n = 5993) (a p : ℕ)
    (hp : p.Prime) : n ≠ 2 * a ^ 2 + p := by
  intro h
  have ha : a < 55 := by
    by_contra hc
    have : 55 ≤ a := by omega
    rcases hn with rfl | rfl <;> nlinarith
  have key : ∀ m ∈ [5777, 5993], ∀ a < 55, 2 * a ^ 2 < m → HasDivisor (m - 2 * a ^ 2) := by
    decide +kernel
  have hm : n ∈ [5777, 5993] := by simpa using hn
  exact not_prime_of_divisor (key n hm a ha (by have := hp.pos; omega))
    (by rwa [h, Nat.add_sub_cancel_left])

/-- **p. 597**: neither `905` nor `959` is a power of `2` and a prime. -/
@[euler "E788, 597"]
theorem not_two_pow_add_prime {n : ℕ} (hn : n = 905 ∨ n = 959) (k p : ℕ) (hp : p.Prime) :
    n ≠ 2 ^ k + p := by
  intro h
  have hk : k < 10 := by
    by_contra hc
    have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have key : ∀ m ∈ [905, 959], ∀ k < 10, HasDivisor (m - 2 ^ k) := by decide +kernel
  have hm : n ∈ [905, 959] := by simpa using hn
  exact not_prime_of_divisor (key n hm k hk) (by rwa [h, Nat.add_sub_cancel_left])

/-- **pp. 264, 605**: `89 = 1 + 4·22` is a prime and `11` divides `22`, but `89` is not of the form
`11xx + yy` in integers; it is in fractions. -/
@[euler "E788, 264", euler "E788, 605"]
theorem eighty_nine : (89 : ℕ).Prime ∧ 89 = 1 ^ 2 + 4 * 22 ∧ 11 ∣ 22 ∧
    (∀ x y : ℤ, 11 * x ^ 2 + y ^ 2 ≠ 89) ∧ 11 * (5 / 2 : ℚ) ^ 2 + (9 / 2) ^ 2 = 89 ∧
      11 * (4 / 3 : ℚ) ^ 2 + (25 / 3) ^ 2 = 89 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x y h ↦ ?_, by norm_num, by norm_num⟩
  have h1 : x ≤ 2 := by nlinarith [sq_nonneg y]
  have h2 : -2 ≤ x := by nlinarith [sq_nonneg y]
  have h3 : y ≤ 9 := by nlinarith [sq_nonneg x]
  have h4 : -9 ≤ y := by nlinarith [sq_nonneg x]
  interval_cases x <;> interval_cases y <;> omega

/-- **p. 450**: `191 = 8·23 + 7` is not `rss + 4tt` with `r` a prime `8m + 3`, `s` and `t` odd. -/
@[euler "E788, 450"]
theorem one_ninety_one (r s t : ℕ) (hr : r.Prime) (h8 : r % 8 = 3) (hs : s % 2 = 1)
    (ht : t % 2 = 1) : 191 ≠ r * s ^ 2 + 4 * t ^ 2 := by
  intro h
  have hs1 : 1 ≤ s ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h1 : t < 7 := by nlinarith
  have h2 : r < 192 := by nlinarith
  have h3 : s < 14 := by nlinarith [hr.two_le]
  have h4 : r ∣ 191 - 4 * t ^ 2 := ⟨s ^ 2, by omega⟩
  have key : ∀ t < 7, ∀ s < 14, t % 2 = 1 ∧ (191 - 4 * t ^ 2) % s ^ 2 = 0 ∧
      (191 - 4 * t ^ 2) / s ^ 2 % 8 = 3 → HasDivisor ((191 - 4 * t ^ 2) / s ^ 2) := by
    decide +kernel
  have h5 : 191 - 4 * t ^ 2 = r * s ^ 2 := by omega
  have h6 : (191 - 4 * t ^ 2) / s ^ 2 = r := by rw [h5, Nat.mul_div_cancel _ hs1]
  exact not_prime_of_divisor (key t h1 s h3
    ⟨ht, by rw [h5, Nat.mul_mod_left], by rw [h6, h8]⟩) (by rwa [h6])

/-- **pp. 467, 472**: `658 = 8·82 + 2` is not a sum of two squares, nor of two squares and a power
of `4`. -/
@[euler "E788, 467", euler "E788, 472"]
theorem six_fifty_eight (x y : ℕ) : 658 ≠ x ^ 2 + y ^ 2 ∧
    ∀ e : ℕ, 658 ≠ 4 ^ (e + 1) + x ^ 2 + y ^ 2 := by
  have key : ∀ c ∈ [0, 4, 16, 64, 256], ∀ x < 26, ∀ y < 26, 658 ≠ c + x ^ 2 + y ^ 2 := by
    decide +kernel
  have main : ∀ c ∈ [0, 4, 16, 64, 256], 658 ≠ c + x ^ 2 + y ^ 2 := fun c hc h ↦
    key c hc x (by nlinarith) y (by nlinarith) h
  refine ⟨by simpa using main 0 (by simp), fun e h ↦ ?_⟩
  have he : e < 4 := by
    by_contra hc
    have : 4 ^ 5 ≤ 4 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact main (4 ^ (e + 1)) (by interval_cases e <;> simp) h

/-- **p. 664**: `409` is a prime of the four forms `aa + bb`, `cc + 2dd`, `ee + 3ff`, `gg + 5hh`,
and it is not of the form `120x + 1`. -/
@[euler "E788, 664"]
theorem four_forms : (409 : ℕ).Prime ∧ 409 = 20 ^ 2 + 3 ^ 2 ∧ 409 = 11 ^ 2 + 2 * 12 ^ 2 ∧
    409 = 19 ^ 2 + 3 * 4 ^ 2 ∧ 409 = 2 ^ 2 + 5 * 9 ^ 2 ∧ 409 % 120 = 49 := by
  norm_num

end Euler.E788
