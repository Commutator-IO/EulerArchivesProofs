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

**The definition of § 10.** The definition of § 10 is stated as `Congrua`: every number prime to `n`
that `nxx + yy` contains in one way only, with `x` prime to `y`, is of the kinds allowed in the
trial. A number below `4n` is contained in `nxx + yy` in one way only unless it is a square
(`propositio_prima`, § 20). So a formula « congrua » passes the trial in every number `n + yy` that
is not a square (`passes_of_congrua`), and up to `10000` the numbers whose formula is « congrua »
are among the 65 of the catalogue: for each of the others a number `n + yy` below `4n`, with `y`
prime to `n`, is found that is not a square, is contained in `nxx + yy` in one way only, and is not
of the kinds allowed (`mem_table_of_congrua`).

**Limits.** Of the link between the trial and the definition of § 10 only one half is proved: a
formula « congrua » passes the trial (up to `10000`; for any `n`, in the numbers `n + yy` that are
not squares). The other half, Euler's Propositio tertia (§ 20), that the 65 numbers of the catalogue
make the formula « congrua », rests on Propositio secunda, which Euler does not prove here, and is
not treated; it is the statement that each genus of forms of determinant `−n` has one class. In
`Congrua` the ways are the pairs `(x, y)`, so that for `n = 1` the definition says nothing. Nothing
is proved above `10000`.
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

/-- **E708, § 10, p. 27**: the formula `nxx + yy` is « congrua » when every number `N` that it
contains in one way only, with `x` and `y` prime to each other, is a prime or a number allowed in
its place. Here `N` is taken prime to `n` (so that the « `δp` », `δ` a divisor of `n`, do not
arise), and the kinds allowed are those of the trial (`Allowed`), squares of primes included:
this makes the definition weaker than Euler's, and the theorems below stronger. The ways are
the pairs `(x, y)` of whole numbers, so that for `n = 1` the pairs `(x, y)` and `(y, x)` are two
ways. -/
@[euler "E708, 27"]
def Congrua (n : ℕ) : Prop := ∀ x y : ℕ, (n * x ^ 2 + y ^ 2).Coprime n → x.Coprime y →
  (∀ a b : ℕ, n * a ^ 2 + b ^ 2 = n * x ^ 2 + y ^ 2 → a = x ∧ b = y) →
    Allowed (n * x ^ 2 + y ^ 2)

/-- **E708, § 20, Propositio prima, p. 32**: a number below `4n` is contained in the formula
`nxx + yy` in one way only, unless it is a square. -/
@[euler "E708, 32"]
theorem propositio_prima {n N a b c d : ℕ} (hN : N < 4 * n) (h1 : n * a ^ 2 + b ^ 2 = N)
    (h2 : n * c ^ 2 + d ^ 2 = N) : (a = c ∧ b = d) ∨ ∃ z, N = z ^ 2 := by
  have ha : a < 2 := by
    by_contra h
    have : 4 ≤ a ^ 2 := by nlinarith
    nlinarith
  have hc : c < 2 := by
    by_contra h
    have : 4 ≤ c ^ 2 := by nlinarith
    nlinarith
  interval_cases a
  · exact .inr ⟨b, by simpa using h1.symm⟩
  interval_cases c
  · exact .inr ⟨d, by simpa using h2.symm⟩
  refine .inl ⟨rfl, ?_⟩
  have : b ^ 2 = d ^ 2 := by lia
  exact Nat.pow_left_injective two_ne_zero this

/-- A number `n + yy` of the trial, with `y` prime to `n`, that is not a square, is prime to `n`
and contained in `nxx + yy` in one way only, `x = 1`, with `x` prime to `y`. -/
theorem unique_of_trial {n y : ℕ} (hy : y.Coprime n) (hlt : n + y ^ 2 < 4 * n)
    (hsq : ¬ ∃ z, n + y ^ 2 = z ^ 2) : (n * 1 ^ 2 + y ^ 2).Coprime n ∧ (1 : ℕ).Coprime y ∧
      ∀ a b : ℕ, n * a ^ 2 + b ^ 2 = n * 1 ^ 2 + y ^ 2 → a = 1 ∧ b = y := by
  refine ⟨?_, Nat.coprime_one_left y, fun a b h ↦ ?_⟩
  · rw [one_pow, mul_one, Nat.coprime_self_add_left]
    exact hy.pow_left 2
  · rw [one_pow, mul_one] at h
    rcases propositio_prima (c := 1) (d := y) hlt h (by ring) with h' | h'
    · exact h'
    · exact (hsq h').elim

/-- **E708, §§ 20–21, pp. 32–33**: if `nxx + yy` is « congrua », then every number `n + yy` of the
trial that is not a square passes it. So a number that fails the trial in a number that is not a
square is not suitable in the sense of the definition of § 10. -/
@[euler "E708, 32, 33"]
theorem passes_of_congrua {n y : ℕ} (h : Congrua n) (hy : y.Coprime n) (hlt : n + y ^ 2 < 4 * n)
    (hsq : ¬ ∃ z, n + y ^ 2 = z ^ 2) : Allowed (n + y ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := unique_of_trial hy hlt hsq
  simpa using h 1 y h1 h2 h3

/-- As `refuted`, with a prime `a` that divides `n + yy` only once, so that `n + yy` is not a
square. -/
def refutedOnce (n : ℕ) : Bool := (List.range 53).any fun y ↦
  Nat.gcd y n == 1 && Nat.blt (n + y * y) (4 * n) && (n + y * y) % 2 == 1 &&
    primes.any fun a ↦ (n + y * y) % a == 0 && Nat.blt (a * a) (n + y * y) &&
      (n + y * y) / a % a != 0

theorem not_congrua_of_refutedOnce {n : ℕ} (h : refutedOnce n) : ¬ Congrua n := by
  simp only [refutedOnce, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq,
    bne_iff_ne] at h
  obtain ⟨y, -, ⟨⟨hy, hlt⟩, hodd⟩, a, ha, ⟨hdvd, hsq⟩, hnd⟩ := h
  intro hC
  have hap : a.Prime := (by decide +kernel : ∀ a ∈ primes, a.Prime) a ha
  obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hdvd
  have hab : a < b := lt_of_mul_lt_mul_left (hb ▸ hsq) (Nat.zero_le a)
  rw [hb, Nat.mul_div_cancel_left b hap.pos] at hnd
  have hns : ¬ ∃ z, n + y ^ 2 = z ^ 2 := by
    rintro ⟨z, hz⟩
    rw [pow_two y, hb] at hz
    obtain ⟨c, rfl⟩ := hap.dvd_of_dvd_pow (Dvd.intro b hz)
    have : b = a * c ^ 2 := Nat.eq_of_mul_eq_mul_left hap.pos (by rw [hz]; ring)
    exact hnd (by rw [this, Nat.mul_mod_right])
  have := passes_of_congrua hC hy (by rwa [pow_two]) hns
  rw [pow_two, hb] at this
  exact not_allowed hap.one_lt hab (by lia) this

/-- The numbers up to `10000`, sorted for the definition of § 10. -/
def sortedOnce (n : ℕ) : Bool :=
  n == 0 || table.contains n || refutedOnce n || n == 63 || n == 67 || n == 163

theorem all_sortedOnce : (List.range 10001).all sortedOnce = true := by decide +kernel

/-- `N` is not a square, if it lies between two consecutive squares. -/
theorem not_square {N k : ℕ} (h1 : k ^ 2 < N) (h2 : N < (k + 1) ^ 2) : ¬ ∃ z, N = z ^ 2 := by
  rintro ⟨z, rfl⟩
  have := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  lia

/-- **E708, §§ 10, 18 and 20**: up to `10000`, a number `n` for which the formula `nxx + yy` is
« congrua » in the sense of the definition of § 10 is in the catalogue, and so passes the trial.
For each of the other numbers the trial gives a number `n + yy`, not a square, prime to `n` and
contained in `nxx + yy` in one way only, that is not of the kinds allowed. -/
@[euler "E708, 27, 31, 32"]
theorem mem_table_of_congrua {n : ℕ} (h0 : 0 < n) (hn : n ≤ 10000) (h : Congrua n) :
    n ∈ table ∧ Passes n := by
  suffices n ∈ table from ⟨this, passes_of_mem this⟩
  have hs := List.all_eq_true.1 all_sortedOnce n (List.mem_range.2 (by lia))
  simp only [sortedOnce, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hs
  rcases hs with ((((hs | hs) | hs) | rfl) | rfl) | rfl
  · lia
  · exact hs
  · exact (not_congrua_of_refutedOnce hs h).elim
  · exact (not_allowed_four (r := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (passes_of_congrua h (y := 5) (by decide) (by norm_num)
        (not_square (k := 9) (by norm_num) (by norm_num)))).elim
  · exact (not_allowed_four (r := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (passes_of_congrua h (y := 1) (by decide) (by norm_num)
        (not_square (k := 8) (by norm_num) (by norm_num)))).elim
  · exact (not_allowed_four (r := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (passes_of_congrua h (y := 1) (by decide) (by norm_num)
        (not_square (k := 12) (by norm_num) (by norm_num)))).elim

end Euler.E708Table
