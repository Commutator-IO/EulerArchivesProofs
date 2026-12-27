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
# Euler, E718: primes of the form 232aa + 1 (§ 18, p. 10)

Leonhard Euler, « Facillima methodus plurimos numeros primos praemagnos inveniendi », Nova Acta
Academiae Scientiarum Imperialis Petropolitanae 14 (presented 1778, printed 1805), pp. 3–10.

**What the page states.** A list of values of `a` below `300`, for which `232aa + 1` is said to be a
prime number.

**What this file proves.** Eleven values of the list give composite numbers (`composites`, with a
divisor of each). Without them, and with `119` for the first `219`, a misprint, `124` values are
left, and they are exactly those from `1` to `299` that give primes (`prime_iff`).

**Limits.** Euler's method, which rests on `232` being an idoneal number, is not used: the primes
are checked one by one. The figure of `196`, one of the eleven, is doubtful on the page.
-/

namespace Euler.E718

/-- The eleven values of Euler's list that must be struck out. -/
def wrong : List ℕ := [29, 57, 117, 165, 181, 192, 196, 215, 273, 279, 297]

/-- Euler's list, corrected. -/
def right : List ℕ :=
  [
    1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 15, 16, 17, 18, 20, 22, 24, 26, 27, 28, 31, 35, 36, 37, 38,
    44, 45, 46, 48, 49, 50, 52, 53, 62, 67, 71, 72, 73, 74, 76, 79, 81, 82, 86, 87, 94, 95, 99,
    100, 104, 106, 107, 112, 113, 115, 118, 119, 121, 124, 126, 127, 136, 138, 142, 144, 149,
    150, 151, 152, 153, 155, 157, 158, 159, 167, 170, 172, 173, 175, 176, 177, 180, 182, 188,
    189, 197, 200, 201, 204, 205, 210, 213, 219, 226, 227, 228, 229, 230, 238, 248, 249, 250,
    251, 254, 255, 258, 259, 261, 262, 264, 267, 269, 270, 275, 277, 280, 281, 283, 285, 288,
    289, 291, 294, 299]

/-- **Eleven of Euler's « primes » are composite.** -/
@[euler "E718, 10"]
theorem composites : ∀ a ∈ wrong, ∃ d, 1 < d ∧ d < 232 * a ^ 2 + 1 ∧ d ∣ 232 * a ^ 2 + 1 := by
  intro a ha
  refine ⟨(232 * a ^ 2 + 1).minFac, ?_⟩
  simp only [wrong, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

@[euler "E718, 10"]
theorem length_right : right.length = 124 := by decide

/-- The product of the `2^k` numbers from `s` on. -/
def prod : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => prod k s * prod k (s + 2 ^ k)

theorem dvd_prod {k s i : ℕ} (h1 : s ≤ i) (h2 : i < s + 2 ^ k) : i ∣ prod k s := by
  induction k generalizing s with
  | zero => rw [show i = s by simp at h2; lia]; rfl
  | succ k ih =>
    rw [pow_succ] at h2
    rcases lt_or_ge i (s + 2 ^ k) with h | h
    · exact (ih h1 h).mul_right _
    · exact (ih h (by lia)).mul_left _

theorem lt_of_dvd_prod {k s p : ℕ} (hp : p.Prime) (hs : 0 < s) (h : p ∣ prod k s) :
    p < s + 2 ^ k := by
  induction k generalizing s with
  | zero => exact Nat.lt_succ_of_le (Nat.le_of_dvd hs h)
  | succ k ih =>
    rw [pow_succ]
    rcases hp.dvd_mul.1 h with h | h
    · have := ih hs h
      lia
    · have := ih (by positivity) h
      lia

/-- A number between `8194` and `8194²` is prime when it has no factor in common with the numbers
from `2` to `8193`. -/
theorem prime_iff_coprime {n : ℕ} (h1 : 8194 ≤ n) (h2 : n < 8194 ^ 2) :
    n.Prime ↔ Nat.gcd n (prod 13 2) = 1 := by
  constructor
  · intro hp
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun h ↦ ?_
    have := lt_of_dvd_prod hp two_pos h
    lia
  · intro h
    by_contra hn
    have hp := Nat.minFac_prime (n := n) (by lia)
    have hsq := Nat.minFac_sq_le_self (by lia) hn
    have hlt : n.minFac < 8194 := lt_of_pow_lt_pow_left₀ 2 (by lia) (hsq.trans_lt h2)
    have hd := Nat.dvd_gcd n.minFac_dvd (dvd_prod (k := 13) hp.two_le (by lia))
    rw [h] at hd
    exact hp.one_lt.ne' (Nat.dvd_one.1 hd)

/-- **The corrected list is complete**: from `1` to `299`, `232aa + 1` is prime exactly for its
`124` values. -/
@[euler "E718, 10"]
theorem prime_iff : ∀ a ∈ Finset.Icc 1 299, (232 * a ^ 2 + 1).Prime ↔ a ∈ right := by
  have key : ∀ a ∈ Finset.Icc 6 299,
      Nat.gcd (232 * a ^ 2 + 1) (prod 13 2) = 1 ↔ a ∈ right := by
    decide +kernel
  intro a ha
  rw [Finset.mem_Icc] at ha
  rcases lt_or_ge a 6 with h | h
  · obtain ⟨h1, -⟩ := ha
    interval_cases a <;> norm_num [right]
  · rw [prime_iff_coprime (by nlinarith) (by nlinarith)]
    exact key a (Finset.mem_Icc.2 ⟨h, ha.2⟩)

end Euler.E718
