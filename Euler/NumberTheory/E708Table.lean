/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Euler.NumberTheory.E715
import Euler.Attr

@[expose] public section

/-!
# Euler, E708 and E715: the table of the 65 suitable numbers (E708, § 18; E715, § 53)

Leonhard Euler, « De formulis speciei mxx + nyy ad numeros primos explorandos idoneis », Nova Acta
Academiae Scientiarum Imperialis Petropolitanae 12 (1801), pp. 22–46, and « De variis modis numeros
praegrandes examinandi », the same 13 (1802), pp. 14–44.

**What the pages state.** The catalogue of the « numeri idonei » has 65 numbers, from `1` to `1848`.
Continuing the trial to `10000`, Euler met no other.

**What this file proves.** The numbers up to `10000` that pass Euler's trial (`E715.Passes`) are
exactly the 65 of his catalogue (`catalogue`). For each of the others a number `n + yy` below `4n`,
with `y` prime to `n`, is found that is not of the kinds allowed.

**Limits.** The trial is Euler's definition by the numbers `n + yy`; that it says the same as the
representation by `xx + nyy` is not treated. Nothing is proved above `10000`.
-/

namespace Euler.E708Table

open E715

/-- The catalogue of p. 31. -/
def table : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30,
  33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165,
  168, 177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840,
  1320, 1365, 1848]

/-- The primes below `100`. -/
def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97]

/-- Trial division by the primes below `100`. -/
def isPrime (N : ℕ) : Bool := 2 ≤ N && N < 10000 && primes.all fun q ↦ N % q != 0 || N == q

theorem prime_of_isPrime {N : ℕ} (h : isPrime N) : N.Prime := by
  simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨h2, hN⟩, h⟩ := h
  by_contra hp
  have hf : N.minFac.Prime := Nat.minFac_prime (by lia)
  have hs : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by lia) hp
  have hlt : N.minFac < 100 := by nlinarith
  have hmem : ∀ q < 100, q.Prime → q ∈ primes := by decide +kernel
  rcases h _ (hmem _ hlt hf) with h | h
  · exact h (Nat.mod_eq_zero_of_dvd N.minFac_dvd)
  · exact hp (h ▸ hf)

/-- A test for the kinds of numbers allowed. -/
def allowed (N : ℕ) : Bool := isPrime N || (N % 2 == 0 && isPrime (N / 2)) ||
  (primes.any fun q ↦ q ^ 2 == N) || (List.range 13).any fun k ↦ N == 2 ^ k

theorem allowed_sound {N : ℕ} (h : allowed N) : Allowed N := by
  simp only [allowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with ((h | ⟨h, h'⟩) | ⟨q, hq, h⟩) | ⟨k, -, h⟩
  · exact .inl (prime_of_isPrime h)
  · exact .inr (.inl ⟨N / 2, prime_of_isPrime h', by lia⟩)
  · exact .inr (.inr (.inl ⟨q, (by decide +kernel : ∀ q ∈ primes, q.Prime) q hq, h.symm⟩))
  · exact .inr (.inr (.inr ⟨k, h⟩))

/-- The numbers of the catalogue pass the trial. -/
theorem passes_of_mem {n : ℕ} (h : n ∈ table) : Passes n := by
  have key : ∀ n ∈ table, ∀ y < 75, Nat.gcd y n = 1 → n + y ^ 2 < 4 * n →
      allowed (n + y ^ 2) = true := by decide +kernel
  have hn : ∀ n ∈ table, n ≤ 1848 := by decide +kernel
  intro y hy hlt
  have := hn n h
  exact allowed_sound (key n h y (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by lia)) hy hlt)

/-- An odd number `n + yy < 4n`, with `y ≤ 52` prime to `n`, that a prime below `100` divides
without being its square root or more. -/
def refuted (n : ℕ) : Bool := (List.range 53).any fun y ↦
  Nat.gcd y n == 1 && Nat.blt (n + y * y) (4 * n) && (n + y * y) % 2 == 1 &&
    primes.any fun a ↦ (n + y * y) % a == 0 && Nat.blt (a * a) (n + y * y)

theorem not_passes_of_refuted {n : ℕ} (h : refuted n) : ¬ Passes n := by
  simp only [refuted, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  obtain ⟨y, -, ⟨⟨hy, hlt⟩, hodd⟩, a, ha, hdvd, hsq⟩ := h
  intro hP
  have h1 : 1 < a := (by decide +kernel : ∀ a ∈ primes, 1 < a) a ha
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hdvd
  have hab : a < b := lt_of_mul_lt_mul_left (hb ▸ hsq) (Nat.zero_le a)
  have := hP y hy (by rwa [pow_two])
  rw [pow_two, hb] at this
  exact not_allowed h1 hab (by lia) this

/-- A multiple of `4` with an odd divisor greater than `1` is not allowed. -/
theorem not_allowed_four {N r : ℕ} (h4 : 4 ∣ N) (hr : r ∣ N) (h1 : 1 < r) (ho : r % 2 = 1) :
    ¬ Allowed N := by
  have hr4 : ¬ r ∣ 4 := fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases r <;> revert h ho <;> decide
  rintro (h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, rfl⟩)
  · obtain ⟨m, rfl⟩ := h4
    exact Nat.not_prime_mul (by norm_num : (2 : ℕ) ≠ 1) (by lia : 2 * m ≠ 1)
      (by rwa [← mul_assoc])
  · have : 2 ∣ p := by lia
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
    exact hr4 hr
  · have : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num) h4)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
    exact hr4 hr
  · obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hr
    rcases j with _ | j
    · simp at h1
    · rw [pow_succ] at ho; lia

/-- The numbers up to `10000`, sorted. -/
def sorted (n : ℕ) : Bool :=
  n == 0 || table.contains n || refuted n || n == 63 || n == 67 || n == 163

theorem all_sorted : (List.range 10001).all sorted = true := by decide +kernel

/-- **E708, § 18, and E715, § 53**: up to `10000` the numbers that pass the trial are the 65 of the
catalogue. -/
@[euler "E708, 31", euler "E715, 44"]
theorem catalogue {n : ℕ} (h0 : 0 < n) (hn : n ≤ 10000) : Passes n ↔ n ∈ table := by
  refine ⟨fun hP ↦ ?_, passes_of_mem⟩
  have h := List.all_eq_true.1 all_sorted n (List.mem_range.2 (by lia))
  simp only [sorted, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with ((((h | h) | h) | rfl) | rfl) | rfl
  · lia
  · exact h
  · exact (not_passes_of_refuted h hP).elim
  · exact (not_allowed_four (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hP 5 (by decide) (by norm_num))).elim
  · exact (not_allowed_four (r := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hP 1 (by decide) (by norm_num))).elim
  · exact (not_allowed_four (r := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hP 1 (by decide) (by norm_num))).elim

/-- The catalogue has 65 numbers. -/
@[euler "E708, 31", euler "E715, 44"]
theorem length_table : table.length = 65 ∧ table.Nodup := by decide +kernel

end Euler.E708Table
