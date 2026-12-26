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
# Euler, E467: the primes next above a million (pp. 182–183)

Leonhard Euler, « De tabula numerorum primorum usque ad millionem et ultra continuanda », Novi
Commentarii academiae scientiarum Petropolitanae 19 (1775), pp. 132–183.

**What the pages state.** Euler shows how to find the least divisor of every number up to a million
and beyond, and works out the numbers from `999000` to `1002000` as an example. He counts `228`
primes among them, and lists the `161` that are above a million.

**What this file proves.** The list is decided (`list_right`). Ten of the `161` numbers are not
prime (`composite`), and one prime, `1001081`, is missing. So there are `152` primes between
`1000000` and `1002000`, and `217` between `999000` and `1002000` (`counts`).

**Limits.** Euler's method and his tables of least divisors are not treated; two of the causes of
the faults, wrong numbers in those tables, are told in the transcription.
-/

namespace Euler.E467

/-- The primes below `1002`. -/
def small : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
   809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
   937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

theorem mem_small {p : ℕ} (hp : p.Prime) (h : p < 1002) : p ∈ small := by
  have key : ∀ p < 1002, p < 2 ∨ p ∈ small ∨ ∃ d < 32, 2 ≤ d ∧ d ∣ p ∧ d ≠ p := by decide +kernel
  rcases key p h with h1 | h1 | ⟨d, -, h1, h2, h3⟩
  · exact absurd hp.two_le (by omega)
  · exact h1
  · exact absurd ((hp.eq_one_or_self_of_dvd d h2).resolve_left (by omega)) h3

/-- No prime below `1002` divides `n`. -/
def free (n : ℕ) : Bool := small.all fun p ↦ n % p != 0

theorem prime_iff {n : ℕ} (h : 1002 ≤ n) (h' : n < 1002 ^ 2) : n.Prime ↔ free n = true := by
  have h2 : ∀ p ∈ small, 2 ≤ p ∧ p < 1002 := by decide +kernel
  simp only [free, List.all_eq_true, bne_iff_ne]
  constructor
  · intro hn p hp h0
    have := (hn.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0))
    have := h2 p hp
    omega
  · intro hf
    by_contra hn
    have h3 := Nat.minFac_sq_le_self (by omega) hn
    have h4 := Nat.minFac_prime (show n ≠ 1 by omega)
    exact hf _ (mem_small h4 (lt_of_pow_lt_pow_left₀ 2 (by omega) (h3.trans_lt h')))
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- **pp. 182–183**: Euler's list, as printed: « Numeri primi vno millione maiores ». -/
@[euler "E467, 182"]
def printed : List ℕ :=
  [1000003, 1000009, 1000033, 1000037, 1000039, 1000081, 1000099, 1000117, 1000121, 1000133,
   1000151, 1000159, 1000169, 1000171, 1000183, 1000187, 1000193, 1000199, 1000211, 1000213,
   1000231, 1000249, 1000253, 1000261, 1000273, 1000289, 1000291, 1000303, 1000313, 1000333,
   1000357, 1000367, 1000379, 1000381, 1000393, 1000397, 1000403, 1000409, 1000423, 1000427,
   1000429, 1000453, 1000457, 1000507, 1000537, 1000541, 1000547, 1000577, 1000579, 1000589,
   1000609, 1000619, 1000621, 1000633, 1000639, 1000651, 1000667, 1000669, 1000679, 1000691,
   1000697, 1000721, 1000723, 1000763, 1000777, 1000793, 1000801, 1000829, 1000847, 1000849,
   1000859, 1000861, 1000889, 1000907, 1000919, 1000921, 1000931, 1000969, 1000973, 1000981,
   1000999, 1001003, 1001017, 1001023, 1001027, 1001041, 1001069, 1001087, 1001089, 1001093,
   1001107, 1001123, 1001141, 1001153, 1001159, 1001173, 1001177, 1001191, 1001197, 1001219,
   1001237, 1001267, 1001279, 1001291, 1001303, 1001311, 1001321, 1001323, 1001327, 1001347,
   1001353, 1001369, 1001381, 1001387, 1001389, 1001401, 1001411, 1001431, 1001447, 1001459,
   1001467, 1001491, 1001501, 1001519, 1001527, 1001531, 1001549, 1001551, 1001563, 1001569,
   1001587, 1001591, 1001593, 1001621, 1001629, 1001639, 1001659, 1001669, 1001683, 1001687,
   1001713, 1001723, 1001743, 1001783, 1001797, 1001801, 1001807, 1001809, 1001821, 1001831,
   1001839, 1001909, 1001911, 1001933, 1001941, 1001947, 1001953, 1001977, 1001981, 1001983,
   1001989]

/-- The ten numbers of the list that are not prime. -/
def wrong : List ℕ :=
  [1000009, 1000169, 1000261, 1000379, 1000633, 1000801, 1001141, 1001519, 1001591, 1001909]

/-- **pp. 182–183**: the ten composite numbers of the list, with their factors. -/
@[euler "E467, 182, 183"]
theorem composite : 1000009 = 293 * 3413 ∧ 1000169 = 197 * 5077 ∧ 1000261 = 271 * 3691 ∧
    1000379 = 127 * 7877 ∧ 1000633 = 127 * 7879 ∧ 1000801 = 277 * 3613 ∧
    1001141 = 127 * 7883 ∧ 1001519 = 113 * 8863 ∧ 1001591 = 823 * 1217 ∧
    1001909 = 277 * 3617 := by decide

/-- **pp. 182–183**: between `1000000` and `1002000` the primes are the numbers of the list but for
those ten, and `1001081`, which is missing. -/
@[euler "E467, 182"]
theorem list_right {n : ℕ} (h : 1000000 < n) (h' : n < 1002000) :
    n.Prime ↔ (n ∈ printed ∧ n ∉ wrong) ∨ n = 1001081 := by
  have key : ∀ k < 2000, free (1000000 + k) = true ↔
      (1000000 + k ∈ printed ∧ 1000000 + k ∉ wrong) ∨ 1000000 + k = 1001081 := by decide +kernel
  have := key (n - 1000000) (by omega)
  rw [show 1000000 + (n - 1000000) = n by omega] at this
  rw [prime_iff (by omega) (by omega), this]

/-- **p. 182**: `217` primes between `999000` and `1002000`, where Euler counts `228`, and `152`
above a million, where he lists `161`. -/
@[euler "E467, 182"]
theorem counts : ((Finset.Ioo 999000 1002000).filter Nat.Prime).card = 217 ∧
    ((Finset.Ioo 1000000 1002000).filter Nat.Prime).card = 152 ∧ printed.length = 161 := by
  have h : ∀ a b : ℕ, 1002 ≤ a → b < 1002 ^ 2 → (Finset.Ioo a b).filter Nat.Prime =
      (Finset.Ioo a b).filter fun n ↦ free n = true := fun a b ha hb ↦
    Finset.filter_congr fun n hn ↦ by
      rw [Finset.mem_Ioo] at hn
      exact prime_iff (by omega) (by omega)
  rw [h _ _ (by norm_num) (by norm_num), h _ _ (by norm_num) (by norm_num)]
  decide +kernel

end Euler.E467
