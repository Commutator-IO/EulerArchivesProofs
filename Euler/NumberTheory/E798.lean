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
# Euler, E798: on amicable numbers (pp. 85–100)

Leonhard Euler, « De numeris amicabilibus » (written 1747), L. Euleri Opera postuma mathematica et
physica 1 (Petropoli, 1862), Arithmetica, no. III, pp. 85–100; Opera Omnia I.5, pp. 353–365.

**What the pages state.** Page 86: Stifel's amicable numbers `220` and `284`. Pages 86–87 (§ 4):
`A` denotes the sum of the divisors of `a` (`σ₁`), so `a = 10` gives `A = 18`, `b = 50` gives
`B = 93`, and the sum of the aliquot parts of `a` is `A − a`. Page 87 (§ 5): for `a` prime,
`A = a + 1`; for `a = pⁿ`, `A = 1 + p + ⋯ + pⁿ = (pⁿ⁺¹ − 1)/(p − 1) = (pa − 1)/(p − 1)`, so
`2a − 1`, `(3a − 1)/2`, `(5a − 1)/4` for the powers of `2`, `3`, `5`; (§ 6) `A = (1 + p)(1 + q)`
for `a = pq`, `p`, `q` distinct primes, and `(1 + p)(1 + q)(1 + r)` for three, and `A = PQ`
whenever `p` and `q` are prime to each other; (§ 7) the sum of the divisors of `pᵐ qⁿ rᵏ ⋯` is the
product of the sums for `pᵐ`, `qⁿ`, `rᵏ`, … Page 88: `7560 = 2³·3³·5·7` has the sum
`3·5 · 2³·5 · 2·3 · 2³ = 2⁷·3²·5² = 28800`; (§ 8) `a` is perfect when `A = 2a`, the even perfect
numbers are exactly the `2ⁿ(2ⁿ⁺¹ − 1)` with `2ⁿ⁺¹ − 1` prime (Euclid's rule), and an odd perfect
number, if any, has the form `(4m + 1)⁴ⁿ⁺¹ x²`; (§ 9) Schooten's pairs `220, 284`,
`17296, 18416`, `9363584, 9437056`. Page 89: Euler's pairs `4·5·131, 4·17·43`;
`4·5·251, 4·13·107`; `16·17·5119, 16·239·383`; `4·11·17·263, 4·11·43·107`;
`32·37·12671, 32·227·2111`; `4·23·827, 4·23·5·137`; and the odd pairs
`3²·7·13·5·17, 3²·7·13·107` and `3²·7²·13·5·41, 3²·7²·13·251`; (§ 10) if `a`, `b` are amicable,
`A = B = a + b`; for `a = px`, `b = qy`, `x`, `y` prime, `P(x + 1) = Q(y + 1) = px + qy` and
`x + 1 = Q(p + q)/(Qp + Pq − PQ)`, `y + 1 = P(p + q)/(Qp + Pq − PQ)`. Page 90 (§ 11): with
`a = 1`, `b` prime, `n` a power of two, the formulae of Descartes and Schooten; `n = 92`,
`N = 168`, `b = 5` give `x = 827`, `y = 137` and the pair `92·827`, `92·5·137`. Page 91 (§ 12):
`a`, `b` prime, `n = 4`, `b = 5`: `a = 13` gives `x = 107`, `y = 251`, and `a = 17` gives `x = 43`,
`y = 131`; `n = 44`, `N = 84`, `b = 17`, `a = 43` give primes; (§ 13) `a = cp`, `b = dq` with
`c = 5`, `d = 11`. Page 92: `n = 2` (with « `14q` ») and `p = 7`, `q = 61`, `y = 15`;
`n = 14`, `N = 24`, `p = 23`; (§ 14) if `v` and `u` have the same sum `V` of divisors, `av` and
`au` are amicable when `a` is prime to both and `A/a = (v + u)/V`; (§ 15) `v = 71`, `u = 55`,
`V = 72`, `A/a = 7/4`, `a = 4`, the pair `284, 220`; `a = 8b` is impossible, `B/b = 14/15`, since
no number exceeds the sum of its divisors. Page 93: `655, 731` and `1255, 1391` give
`2620, 2924` and `5020, 5564`; (§ 16) `827, 5·137` (`a = 4·23`) give `76084, 63020`;
`17·263, 43·107` (`a = 44`) give `196724, 202444`; `85, 107`: `A/a = 16/9`, `a = 9b`,
`B/b = 16/13`, `b = 13c`, `C/c = 8/7`, `c = 7` (p. 94), the pair `69615, 87633`; `a = 3³·5`
fails, `5` being common with `v`. Page 94 (§ 17): `205, 251`, `A/a = 38/21`; `a = 3b` gives the
impossible `B/b = 19/14`; `a = 9b`, `b = 7c` the impossible `C/c = 57/52`, « ob `3·19 <` summa
divisorum ipsius `4·19` »; `b = 7²c`, `C/c = 14/13`, `c = 13`, the pair `1175265, 1438983`.
Pages 95–100: the table of `σ(pᵏ)`, factored, for the primes `p < 1000` (to `2³⁶`, …, the cube
from `29` on), 577 entries.

**What this file proves.** Every statement above but the form of odd perfect numbers, in page
order. `σ` is Mathlib's `ArithmeticFunction.sigma 1`: its multiplicativity
(`isMultiplicative_sigma`) and its value on prime powers (`sigma_one_apply_prime_pow`) are cited,
not reproved; the product formula of § 7 is proved for a factorisation given as a list
(`sigma_factorValue`), the form in which the worked examples are checked. `Amicable` is Euler's
definition by aliquot parts (`Nat.properDivisors`), and § 10 is `amicable_iff`. Every pair of the
paper is checked from its factorisation (`amicable_220_284`, …, `amicable_1175265_1438983`), and
the pairs of §§ 15–17 are also derived by the method of § 14 (`amicable_mul_of_sigma_eq`), with
Euler's ratios and his uniqueness steps (`eq_of_sigma_ratio`: `B/b = 7/4` forces `b = 4`, etc.)
and impossibilities (`sigma_ratio_ne`: a ratio below `σ(n)/n` for its reduced denominator `n`).
Euclid's rule and its converse for even numbers (`perfect_two_pow_mul`,
`eq_two_pow_mul_of_even_perfect`) follow Euler's argument of § 8. The formulae of §§ 10–13 are
proved as identities. The table: all 577 entries, each prime `p` (by a trial division the kernel
runs) and each printed factorisation compared with `1 + p + ⋯ + pᵏ`, by `decide +kernel`, page by
page; the 564 entries printed correctly are `table_page95`, …, `table_page100`, the 13 others
`table_misprints`.

**Where they differ.**
* p. 92: the denominator « `3pq − 8p − 14q − 18` » for `n = 2` should be `3pq − 8p − 7q − 18`
  (the `14q` of the line above was not halved; `sec13_n_two`, `sec13_misprint`). Euler's
  `3p > 14` and his example `p = 7`, `(35 + 11q)/(7q − 74)`, `q = 61`, `y = 15` follow from the
  slip: with the right denominator `14q − 74`, `q = 61` gives `706/780`, no integer. The case
  `n = 14` (`sec13_n_fourteen`) is right.
* p. 94: « `4·19` » should be `4·13`: the impossibility of `C/c = 57/52` comes from `c` being a
  multiple of `52 = 4·13`, whose sum of divisors `98` exceeds `57` (`sec17_c_impossible`). The
  printed claim `57 < σ(76) = 140` is true but is not the reason.
* Table, pp. 95–100: 14 misprints in 13 entries (`5⁵`, `149³`, `173²`, `283³`, `461³`, `523³`,
  `571³`, `661`, `673`, `769³`, `811`, `827`, `883`): the printed product is not `σ(pᵏ)`, and the
  corrected one is (`table_misprints`). The entry `827` (`2²·3³·23`) disagrees with p. 93, where
  `V = 2²·3²·23` is right. The reading of `263³` (`2⁴·3·5·11·6917`, damaged) is the one the
  arithmetic confirms. Four entries are printed unfactored though composite (`7¹⁰`, `37³`, `613²`,
  the `11101` of `149³`): `unfactored_composites`. That the printed factors are primes is not
  checked.
* p. 88: the necessity half of Euclid's rule is Euler's (and Mathlib's Archive has it as
  `Theorems100.Nat.eq_two_pow_mul_prime_mersenne_of_even_perfect`, not importable); it is proved
  here along Euler's lines. The form `(4m + 1)⁴ⁿ⁺¹ x²` of odd perfect numbers (Euler's theorem,
  stated here without proof) is left out.
* §§ 10–13: Euler's fractions are proved as the identities they rest on (cleared of
  denominators), and the general method as `amicable_mul_prime_iff` (for `px`, `qy` with `x`, `y`
  primes not dividing `p`, `q`) and `amicable_mul_of_sigma_eq`; Euler's « unde fit `c = 7` » is
  proved to be the only solution (`eq_of_sigma_ratio`).
-/

namespace Euler.E798

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-! ### Tools: sums of divisors from a factorisation -/

/-- `1 + p + p² + ⋯ + pᵏ`, Euler's sum of the divisors of `pᵏ` (§ 5), by recursion so that the
kernel computes it. -/
def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => geomSum p k + p ^ (k + 1)

theorem geomSum_eq (p k : ℕ) : geomSum p k = ∑ i ∈ range (k + 1), p ^ i := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih => rw [geomSum, ih, sum_range_succ _ (k + 1)]

/-- A factorisation `[(p₁, k₁), …, (pᵣ, kᵣ)]`, read as `p₁^k₁ ⋯ pᵣ^kᵣ`. -/
def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | f :: l => f.1 ^ f.2 * factorValue l

/-- The product of the sums `1 + pᵢ + ⋯ + pᵢ^kᵢ` of a factorisation (§ 7). -/
def sigmaValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | f :: l => geomSum f.1 f.2 * sigmaValue l

/-- Every base of a factorisation is prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | f :: l => f.1.Prime ∧ AllPrime l

/-- Each factor of a factorisation is prime to the product of the following ones. -/
def coprimeChain : List (ℕ × ℕ) → Bool
  | [] => true
  | f :: l => Nat.gcd (f.1 ^ f.2) (factorValue l) == 1 && coprimeChain l

/-- **p. 87** (§ 5): for `p` prime, `σ(pᵏ) = 1 + p + ⋯ + pᵏ` (Mathlib's
`sigma_one_apply_prime_pow`). -/
@[euler "E798, 87"]
theorem sigma_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : σ 1 (p ^ k) = geomSum p k := by
  rw [sigma_one_apply_prime_pow hp, geomSum_eq]

/-- **p. 87** (§ 7): the sum of the divisors of `p₁^k₁ ⋯ pᵣ^kᵣ`, the factors prime to each other,
is the product of the sums `1 + pᵢ + ⋯ + pᵢ^kᵢ`. -/
@[euler "E798, 87"]
theorem sigma_factorValue :
    ∀ l : List (ℕ × ℕ), AllPrime l → coprimeChain l = true → σ 1 (factorValue l) = sigmaValue l
  | [], _, _ => by simp [factorValue, sigmaValue]
  | f :: l, hp, hc => by
    simp only [AllPrime] at hp
    simp only [coprimeChain, Bool.and_eq_true, beq_iff_eq] at hc
    rw [factorValue, sigmaValue, isMultiplicative_sigma.map_mul_of_coprime hc.1,
      sigma_prime_pow hp.1, sigma_factorValue l hp.2 hc.2]

/-- The sum of the divisors of `m` from a factorisation of `m`, the arithmetic checked by the
kernel. -/
theorem sigma_of_factors {m s : ℕ} (l : List (ℕ × ℕ)) (hp : AllPrime l)
    (h : factorValue l = m ∧ coprimeChain l = true ∧ sigmaValue l = s) : σ 1 m = s := by
  obtain ⟨hm, hc, hs⟩ := h
  rw [← hm, ← hs]
  exact sigma_factorValue l hp hc

/-- **p. 87** (§ 5): for `a` prime, `A = a + 1`. -/
@[euler "E798, 87"]
theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]

/-- **p. 87** (§ 4 end): `A = 1` for `a = 1`. -/
@[euler "E798, 87"]
theorem sigma_one_one : σ 1 1 = 1 :=
  sigma_one 1

/-- No number is greater than the sum of its divisors (p. 93). -/
theorem le_sigma (b : ℕ) : b ≤ σ 1 b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [sigma_one_apply]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors_self b hb.ne')

/-- For `k ≥ 2`, `k σ(d) < σ(dk)`: the divisors `e k`, `e ∣ d`, and the divisor `1`. -/
theorem mul_sigma_lt_sigma_mul {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k) :
    k * σ 1 d < σ 1 (d * k) := by
  have hk0 : 0 < k := by omega
  have hinj : Set.InjOn (· * k) (d.divisors : Set ℕ) := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_right hk0 h
  have h1 : (1 : ℕ) ∉ d.divisors.image (· * k) := by
    intro h
    obtain ⟨e, _, he⟩ := mem_image.mp h
    have hdvd : k ∣ 1 := Dvd.intro_left e he
    have := Nat.le_of_dvd Nat.one_pos hdvd
    omega
  have hsub : insert 1 (d.divisors.image (· * k)) ⊆ (d * k).divisors := by
    intro f hf
    rw [mem_insert] at hf
    rw [Nat.mem_divisors]
    refine ⟨?_, (Nat.mul_pos hd hk0).ne'⟩
    rcases hf with rfl | hf
    · exact one_dvd _
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hf
      exact mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) k
  calc k * σ 1 d = ∑ f ∈ d.divisors.image (· * k), f := by
        rw [sigma_one_apply, mul_sum, sum_image hinj]
        exact sum_congr rfl fun e _ ↦ Nat.mul_comm k e
    _ < 1 + ∑ f ∈ d.divisors.image (· * k), f := by omega
    _ = ∑ f ∈ insert 1 (d.divisors.image (· * k)), f := (sum_insert h1).symm
    _ ≤ σ 1 (d * k) := by
        rw [sigma_one_apply]
        exact sum_le_sum_of_subset hsub

/-- For `k ≥ 1`, `k σ(d) ≤ σ(dk)`: a multiple of `d` has at least the ratio `σ(d)/d`. -/
theorem mul_sigma_le_sigma_mul {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    k * σ 1 d ≤ σ 1 (d * k) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    simp
  · exact (mul_sigma_lt_sigma_mul hd hk2).le

/-- If `n σ(b) = m b` with `n` prime to `m`, then `b = n k` and `σ(n k) = m k`. -/
theorem sigma_ratio_aux {n m b : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n m)
    (h : n * σ 1 b = m * b) : ∃ k, b = n * k ∧ σ 1 (n * k) = m * k := by
  obtain ⟨k, rfl⟩ : n ∣ b := hcop.dvd_of_dvd_mul_left ⟨σ 1 b, h.symm⟩
  refine ⟨k, rfl, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [h]
  ring

/-- Euler's « unde fit » (pp. 92–94): if `σ(b)/b = m/n` in lowest terms and `σ(n) = m`, then
`b = n`, and no other number. -/
theorem eq_of_sigma_ratio {n m b : ℕ} (hn : 0 < n) (hb : 0 < b) (hcop : Nat.Coprime n m)
    (hσ : σ 1 n = m) (h : n * σ 1 b = m * b) : b = n := by
  obtain ⟨k, rfl, hk⟩ := sigma_ratio_aux hn hcop h
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp at hb
    · simp
  · have hlt := mul_sigma_lt_sigma_mul hn hk2
    rw [hk, hσ, Nat.mul_comm k m] at hlt
    exact absurd hlt (lt_irrefl _)

/-- Euler's impossibilities (pp. 93–94): if `σ(b)/b = m/n` in lowest terms, `σ(n)/n` is a lower
bound, so `m < σ(n)` makes the equation impossible. -/
theorem sigma_ratio_ne {n m b : ℕ} (hn : 0 < n) (hb : 0 < b) (hcop : Nat.Coprime n m)
    (hlt : m < σ 1 n) : n * σ 1 b ≠ m * b := by
  intro h
  obtain ⟨k, rfl, hk⟩ := sigma_ratio_aux hn hcop h
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hb
    · exact hk0
  have hle := mul_sigma_le_sigma_mul hn hk0
  rw [hk] at hle
  nlinarith [hle, hlt, hk0]

/-! ### Pages 86–87: notation, prime powers, products -/

/-- Euler's amicable numbers: each is the sum of the aliquot parts of the other. -/
def Amicable (a b : ℕ) : Prop :=
  ∑ i ∈ a.properDivisors, i = b ∧ ∑ i ∈ b.properDivisors, i = a

/-- **p. 86** (§ 4): `a = 10` gives `A = 18`, `b = 50` gives `B = 93`. -/
@[euler "E798, 86"]
theorem sigma_ten_fifty : σ 1 10 = 18 ∧ σ 1 50 = 93 := by
  decide +kernel

/-- **p. 86** (§ 4): the sum of the aliquot parts of `a` is `A − a`. -/
@[euler "E798, 86"]
theorem sum_properDivisors_eq (a : ℕ) : ∑ i ∈ a.properDivisors, i = σ 1 a - a := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, Nat.add_sub_cancel]

/-- **p. 87** (§ 5): for `a = pⁿ`, `A = (pⁿ⁺¹ − 1)/(p − 1) = (pa − 1)/(p − 1)`. -/
@[euler "E798, 87"]
theorem sigma_prime_pow_eq_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    σ 1 (p ^ n) = (p ^ (n + 1) - 1) / (p - 1) ∧ σ 1 (p ^ n) = (p * p ^ n - 1) / (p - 1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le, ← pow_succ']
  exact ⟨rfl, rfl⟩

/-- **p. 87** (§ 5): for the powers of `2`, `A = 2a − 1`; of `3`, `(3a − 1)/2`; of `5`,
`(5a − 1)/4`. -/
@[euler "E798, 87"]
theorem sigma_two_three_five_pow (n : ℕ) :
    σ 1 (2 ^ n) = 2 * 2 ^ n - 1 ∧ σ 1 (3 ^ n) = (3 * 3 ^ n - 1) / 2 ∧
      σ 1 (5 ^ n) = (5 * 5 ^ n - 1) / 4 := by
  refine ⟨?_, (sigma_prime_pow_eq_div Nat.prime_three n).2, ?_⟩
  · rw [(sigma_prime_pow_eq_div Nat.prime_two n).2]
    simp
  · exact (sigma_prime_pow_eq_div Nat.prime_five n).2

/-- **p. 87** (§ 6): for `p ≠ q` primes, `σ(pq) = (1 + p)(1 + q)`. -/
@[euler "E798, 87"]
theorem sigma_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    σ 1 (p * q) = (1 + p) * (1 + q) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hpq),
    sigma_prime hp, sigma_prime hq]
  ring

/-- **p. 87** (§ 6): for distinct primes `p`, `q`, `r`, `σ(pqr) = (1 + p)(1 + q)(1 + r)`. -/
@[euler "E798, 87"]
theorem sigma_mul_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    σ 1 (p * q * r) = (1 + p) * (1 + q) * (1 + r) := by
  have hc : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_mul_primes hp hq hpq, sigma_prime hr]
  ring

/-- **p. 87** (§ 6): `A = PQ` for `a = pq` with `p`, `q` prime to each other (Mathlib's
`isMultiplicative_sigma`). -/
@[euler "E798, 87"]
theorem sigma_mul_of_coprime {p q : ℕ} (h : Nat.Coprime p q) : σ 1 (p * q) = σ 1 p * σ 1 q :=
  isMultiplicative_sigma.map_mul_of_coprime h

/-! ### Page 88: `7560`, perfect numbers, Schooten's pairs -/

/-- **p. 88** (§ 7): `7560 = 2³·3³·5·7`; the sums `3·5`, `2³·5`, `2·3`, `2³`; and
`σ(7560) = 2⁷·3²·5² = 28800`. -/
@[euler "E798, 88"]
theorem sigma_7560 :
    7560 = 2 ^ 3 * 3 ^ 3 * 5 * 7 ∧
      (σ 1 (2 ^ 3) = 3 * 5 ∧ σ 1 (3 ^ 3) = 2 ^ 3 * 5 ∧ σ 1 5 = 2 * 3 ∧ σ 1 7 = 2 ^ 3) ∧
      σ 1 7560 = 2 ^ 7 * 3 ^ 2 * 5 ^ 2 ∧ 2 ^ 7 * 3 ^ 2 * 5 ^ 2 = 28800 := by
  refine ⟨by norm_num, ⟨?_, ?_, ?_, ?_⟩, ?_, by norm_num⟩
  · rw [sigma_prime_pow Nat.prime_two]
    decide +kernel
  · rw [sigma_prime_pow Nat.prime_three]
    decide +kernel
  · exact sigma_prime Nat.prime_five
  · exact (sigma_prime (by norm_num : Nat.Prime 7)).trans (by norm_num)
  · exact sigma_of_factors [(2, 3), (3, 3), (5, 1), (7, 1)] (by norm_num [AllPrime])
      (by decide +kernel)

/-- **p. 88** (§ 8): `a` is perfect, equal to the sum of its aliquot parts, exactly when
`A = 2a` (Mathlib's `Nat.perfect_iff_sum_divisors_eq_two_mul`). -/
@[euler "E798, 88"]
theorem perfect_iff_sigma {a : ℕ} (ha : 0 < a) : a.Perfect ↔ σ 1 a = 2 * a := by
  rw [sigma_one_apply, Nat.perfect_iff_sum_divisors_eq_two_mul ha]

/-- `σ(2ⁿ) = 2ⁿ⁺¹ − 1`. -/
theorem sigma_two_pow (n : ℕ) : σ 1 (2 ^ n) = 2 ^ (n + 1) - 1 := by
  rw [(sigma_two_three_five_pow n).1, pow_succ']

/-- **p. 88** (§ 8): Euclid's rule: when `2ⁿ⁺¹ − 1` is prime, `2ⁿ(2ⁿ⁺¹ − 1)` is perfect. -/
@[euler "E798, 88"]
theorem perfect_two_pow_mul {n : ℕ} (hM : (2 ^ (n + 1) - 1).Prime) :
    (2 ^ n * (2 ^ (n + 1) - 1)).Perfect := by
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have hpos : 0 < 2 ^ n := by positivity
  have hodd : ¬ 2 ∣ 2 ^ (n + 1) - 1 := by omega
  have hc : Nat.Coprime (2 ^ n) (2 ^ (n + 1) - 1) :=
    Nat.Coprime.pow_left n ((Nat.prime_two.coprime_iff_not_dvd).mpr hodd)
  rw [perfect_iff_sigma (Nat.mul_pos hpos hM.pos), sigma_mul_of_coprime hc, sigma_two_pow,
    sigma_prime hM, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (n + 1)), h2]
  ring

/-- **p. 88** (§ 8): Euler's converse: every even perfect number is `2ⁿ(2ⁿ⁺¹ − 1)` with
`2ⁿ⁺¹ − 1` prime. Euler's argument: with `a = 2ⁿ b`, `b` odd, `(2ⁿ⁺¹ − 1) B = 2ⁿ⁺¹ b`, so
`b = (2ⁿ⁺¹ − 1) c` and `B = b + c`; then `c` is the only aliquot part of `b`, so `c = 1`. -/
@[euler "E798, 88"]
theorem eq_two_pow_mul_of_even_perfect {a : ℕ} (hev : Even a) (hperf : a.Perfect) :
    ∃ n, (2 ^ (n + 1) - 1).Prime ∧ a = 2 ^ n * (2 ^ (n + 1) - 1) := by
  have ha : 0 < a := hperf.2
  obtain ⟨n, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hσ := (perfect_iff_sigma ha).mp hperf
  have hcop : Nat.Coprime (2 ^ n) b :=
    Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr hb)
  rw [sigma_mul_of_coprime hcop, sigma_two_pow] at hσ
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (n + 1) - 1 := ⟨_, rfl⟩
  rw [← hM] at hσ
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have hM1 : M + 1 = 2 ^ (n + 1) := by
    rw [hM]
    exact Nat.sub_add_cancel Nat.one_le_two_pow
  -- `n ≥ 1`, since `a` is even and `b` odd
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, one_mul] at hev
      exact absurd hev (Nat.not_even_iff_odd.mpr hb)
    · exact hn
  have hM3 : 3 ≤ M := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  -- `M σ(b) = (M + 1) b`
  have hkey : M * σ 1 b = (M + 1) * b := by
    rw [hM1, h2, hσ]
    ring
  -- so `M ∣ b`
  have hdvd : M ∣ b := by
    have h1 : M ∣ (M + 1) * b := ⟨σ 1 b, hkey.symm⟩
    have h2' : (M + 1) * b = M * b + b := by ring
    rw [h2'] at h1
    exact (dvd_add_right (dvd_mul_right M b)).mp h1
  obtain ⟨c, rfl⟩ := hdvd
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · rw [Nat.mul_zero] at hb
      exact absurd hb (by decide)
    · exact hc0
  -- `σ(b) = b + c`
  have hσb : σ 1 (M * c) = M * c + c := by
    apply Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by norm_num) hM3)
    rw [hkey]
    ring
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hσb
  have hs : ∑ i ∈ (M * c).properDivisors, i = c := by omega
  -- `c` is an aliquot part of `b`, and so is `1` unless `c = 1`
  have hcb : c < M * c := by nlinarith [hM3, hc0]
  have hcmem : c ∈ (M * c).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left c M, hcb⟩
  have hc1 : c = 1 := by
    by_contra hne
    have h1mem : 1 ∈ (M * c).properDivisors :=
      Nat.one_mem_properDivisors_iff_one_lt.mpr (by nlinarith [hM3, hc0])
    have hsub : ({1, c} : Finset ℕ) ⊆ (M * c).properDivisors := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h1mem
      · exact hcmem
    have hle : ∑ i ∈ ({1, c} : Finset ℕ), i ≤ ∑ i ∈ (M * c).properDivisors, i :=
      sum_le_sum_of_subset hsub
    rw [sum_pair (Ne.symm hne)] at hle
    omega
  subst hc1
  rw [Nat.mul_one] at hs
  subst hM
  exact ⟨n, Nat.sum_properDivisors_eq_one_iff_prime.mp hs, by rw [Nat.mul_one]⟩

/-! ### Pages 86–89: the amicable pairs -/

/-- **p. 89** (§ 10): if `a` and `b` are amicable, `A = B = a + b`, and conversely. -/
@[euler "E798, 89"]
theorem amicable_iff {a b : ℕ} : Amicable a b ↔ σ 1 a = a + b ∧ σ 1 b = a + b := by
  rw [Amicable, sigma_one_apply, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

theorem Amicable.symm {a b : ℕ} (h : Amicable a b) : Amicable b a :=
  ⟨h.2, h.1⟩

/-- **p. 86**: Stifel's pair `220`, `284`. -/
@[euler "E798, 86"]
theorem amicable_220_284 : Amicable 220 284 :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 2), (5, 1), (11, 1)] (by norm_num [AllPrime]) (by decide +kernel),
      sigma_of_factors [(2, 2), (71, 1)] (by norm_num [AllPrime]) (by decide +kernel)⟩

/-- **p. 88** (§ 9): Schooten's second pair, `17296 = 2⁴·23·47`, `18416 = 2⁴·1151`. -/
@[euler "E798, 88"]
theorem amicable_17296_18416 : Amicable 17296 18416 :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 4), (23, 1), (47, 1)] (by norm_num [AllPrime]) (by decide +kernel),
      sigma_of_factors [(2, 4), (1151, 1)] (by norm_num [AllPrime]) (by decide +kernel)⟩

/-- **p. 88** (§ 9): Schooten's third pair, `9363584 = 2⁷·191·383`, `9437056 = 2⁷·73727`. -/
@[euler "E798, 88"]
theorem amicable_9363584_9437056 : Amicable 9363584 9437056 :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 7), (191, 1), (383, 1)] (by norm_num [AllPrime]) (by decide +kernel),
      sigma_of_factors [(2, 7), (73727, 1)] (by norm_num [AllPrime]) (by decide +kernel)⟩

/-- **p. 89** (§ 9): `4·5·131` and `4·17·43`. -/
@[euler "E798, 89"]
theorem amicable_2620_2924 : Amicable (4 * 5 * 131) (4 * 17 * 43) :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 2), (5, 1), (131, 1)] (by norm_num [AllPrime]) (by decide +kernel),
      sigma_of_factors [(2, 2), (17, 1), (43, 1)] (by norm_num [AllPrime]) (by decide +kernel)⟩

/-- **p. 89** (§ 9): `4·5·251` and `4·13·107`. -/
@[euler "E798, 89"]
theorem amicable_5020_5564 : Amicable (4 * 5 * 251) (4 * 13 * 107) :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 2), (5, 1), (251, 1)] (by norm_num [AllPrime]) (by decide +kernel),
      sigma_of_factors [(2, 2), (13, 1), (107, 1)] (by norm_num [AllPrime]) (by decide +kernel)⟩

/-- **p. 89** (§ 9): `16·17·5119` and `16·239·383`. -/
@[euler "E798, 89"]
theorem amicable_1392368_1464592 : Amicable (16 * 17 * 5119) (16 * 239 * 383) :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 4), (17, 1), (5119, 1)] (by norm_num [AllPrime]) (by decide +kernel),
      sigma_of_factors [(2, 4), (239, 1), (383, 1)] (by norm_num [AllPrime])
        (by decide +kernel)⟩

/-- **p. 89** (§ 9): `4·11·17·263` and `4·11·43·107`. -/
@[euler "E798, 89"]
theorem amicable_196724_202444 : Amicable (4 * 11 * 17 * 263) (4 * 11 * 43 * 107) :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 2), (11, 1), (17, 1), (263, 1)] (by norm_num [AllPrime])
        (by decide +kernel),
      sigma_of_factors [(2, 2), (11, 1), (43, 1), (107, 1)] (by norm_num [AllPrime])
        (by decide +kernel)⟩

/-- **p. 89** (§ 9): `32·37·12671` and `32·227·2111`. -/
@[euler "E798, 89"]
theorem amicable_15002464_15334304 : Amicable (32 * 37 * 12671) (32 * 227 * 2111) :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 5), (37, 1), (12671, 1)] (by norm_num [AllPrime])
        (by decide +kernel),
      sigma_of_factors [(2, 5), (227, 1), (2111, 1)] (by norm_num [AllPrime])
        (by decide +kernel)⟩

/-- **p. 89** (§ 9): `4·23·827` and `4·23·5·137`. -/
@[euler "E798, 89"]
theorem amicable_76084_63020 : Amicable (4 * 23 * 827) (4 * 23 * 5 * 137) :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(2, 2), (23, 1), (827, 1)] (by norm_num [AllPrime]) (by decide +kernel),
      sigma_of_factors [(2, 2), (23, 1), (5, 1), (137, 1)] (by norm_num [AllPrime])
        (by decide +kernel)⟩

/-- **p. 89** (§ 9): the odd pair `3²·7·13·5·17` and `3²·7·13·107`. -/
@[euler "E798, 89"]
theorem amicable_69615_87633 : Amicable (3 ^ 2 * 7 * 13 * 5 * 17) (3 ^ 2 * 7 * 13 * 107) :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(3, 2), (7, 1), (13, 1), (5, 1), (17, 1)] (by norm_num [AllPrime])
        (by decide +kernel),
      sigma_of_factors [(3, 2), (7, 1), (13, 1), (107, 1)] (by norm_num [AllPrime])
        (by decide +kernel)⟩

/-- **p. 89** (§ 9): the odd pair `3²·7²·13·5·41` and `3²·7²·13·251`. -/
@[euler "E798, 89"]
theorem amicable_1175265_1438983 :
    Amicable (3 ^ 2 * 7 ^ 2 * 13 * 5 * 41) (3 ^ 2 * 7 ^ 2 * 13 * 251) :=
  amicable_iff.mpr
    ⟨sigma_of_factors [(3, 2), (7, 2), (13, 1), (5, 1), (41, 1)] (by norm_num [AllPrime])
        (by decide +kernel),
      sigma_of_factors [(3, 2), (7, 2), (13, 1), (251, 1)] (by norm_num [AllPrime])
        (by decide +kernel)⟩

/-- **p. 89** (§ 9): the products of p. 89 are the numbers of pp. 93–94. -/
@[euler "E798, 89"]
theorem pairs_values :
    (4 * 5 * 131 = 2620 ∧ 4 * 17 * 43 = 2924) ∧ (4 * 5 * 251 = 5020 ∧ 4 * 13 * 107 = 5564) ∧
      (16 * 17 * 5119 = 1392368 ∧ 16 * 239 * 383 = 1464592) ∧
      (4 * 11 * 17 * 263 = 196724 ∧ 4 * 11 * 43 * 107 = 202444) ∧
      (32 * 37 * 12671 = 15002464 ∧ 32 * 227 * 2111 = 15334304) ∧
      (4 * 23 * 827 = 76084 ∧ 4 * 23 * 5 * 137 = 63020) ∧
      (3 ^ 2 * 7 * 13 * 5 * 17 = 69615 ∧ 3 ^ 2 * 7 * 13 * 107 = 87633) ∧
      (3 ^ 2 * 7 ^ 2 * 13 * 5 * 41 = 1175265 ∧ 3 ^ 2 * 7 ^ 2 * 13 * 251 = 1438983) := by
  norm_num

/-! ### Pages 89–92: the formulae of §§ 10–13 -/

/-- **p. 89** (§ 10): for `px` and `qy` with `x`, `y` primes not dividing `p`, `q`:
they are amicable exactly when `P(x + 1) = Q(y + 1) = px + qy`. -/
@[euler "E798, 89"]
theorem amicable_mul_prime_iff {p q x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hpx : ¬ x ∣ p)
    (hqy : ¬ y ∣ q) :
    Amicable (p * x) (q * y) ↔
      σ 1 p * (x + 1) = p * x + q * y ∧ σ 1 q * (y + 1) = p * x + q * y := by
  have hcx : Nat.Coprime p x := Nat.Coprime.symm ((hx.coprime_iff_not_dvd).mpr hpx)
  have hcy : Nat.Coprime q y := Nat.Coprime.symm ((hy.coprime_iff_not_dvd).mpr hqy)
  rw [amicable_iff, sigma_mul_of_coprime hcx, sigma_mul_of_coprime hcy, sigma_prime hx,
    sigma_prime hy]

/-- **p. 89** (§ 10): from `P(x + 1) = Q(y + 1) = px + qy`,
`x + 1 = Q(p + q)/(Qp + Pq − PQ)` and `y + 1 = P(p + q)/(Qp + Pq − PQ)`, cleared of the
denominator. -/
@[euler "E798, 89"]
theorem sec10_formula {p q P Q x y : ℚ} (h1 : P * (x + 1) = Q * (y + 1))
    (h2 : P * (x + 1) = p * x + q * y) :
    (x + 1) * (Q * p + P * q - P * Q) = Q * (p + q) ∧
      (y + 1) * (Q * p + P * q - P * Q) = P * (p + q) :=
  ⟨by linear_combination q * h1 - Q * h2, by linear_combination (P - p) * h1 - P * h2⟩

/-- **p. 90** (§ 10): with `p = na`, `q = nb`, `P = NA`, `Q = NB` (`n` prime to `a` and `b`), the
denominator `Qp + Pq − PQ` is `N(Bna + Anb − NAB)` and the numerator `Q(p + q)` is
`N · nB(a + b)`: the factor `N` cancels. -/
@[euler "E798, 90"]
theorem sec10_substitution (n N a b A B : ℚ) :
    N * B * (n * a) + N * A * (n * b) - N * A * (N * B) = N * (B * n * a + A * n * b - N * A * B) ∧
      N * B * (n * a + n * b) = N * (n * B * (a + b)) := by
  constructor <;> ring

/-- **p. 90** (§ 11): `a = 1`, `b` prime: `(B + b)n − BN = (2n − N)b − (N − n)` for `B = b + 1`,
and `= b − (n − 1)` when `N = 2n − 1`. -/
@[euler "E798, 90"]
theorem sec11_denominator (n N b : ℚ) :
    ((b + 1) + b) * n - (b + 1) * N = (2 * n - N) * b - (N - n) ∧
      (2 * n - (2 * n - 1)) * b - ((2 * n - 1) - n) = b - (n - 1) := by
  constructor <;> ring

/-- **p. 90** (§ 11): `N = 2n − 1` when `n` is a power of two. -/
@[euler "E798, 90"]
theorem sec11_power_of_two (k : ℕ) : σ 1 (2 ^ k) = 2 * 2 ^ k - 1 :=
  (sigma_two_three_five_pow k).1

/-- **p. 90** (§ 11): `n = 92`, `N = 168`; `92(1 + b)/(16b − 76) = 23(1 + b)/(4b − 19)`; `b = 5`
gives `138`, `x + 1 = 6·138 = 828`, `x = 827`, `y = 137`, both prime. -/
@[euler "E798, 90"]
theorem sec11_ninety_two :
    σ 1 92 = 168 ∧ 2 * 92 = 184 ∧ 168 - 92 = 76 ∧
      (∀ b : ℚ, 4 * b - 19 ≠ 0 → 92 * (1 + b) / (16 * b - 76) = 23 * (1 + b) / (4 * b - 19)) ∧
      (23 * (1 + 5) : ℚ) / (4 * 5 - 19) = 138 ∧ 6 * 138 = 828 ∧ (827 : ℕ).Prime ∧
      (137 : ℕ).Prime := by
  refine ⟨by decide +kernel, rfl, rfl, fun b _ ↦ ?_, by norm_num, rfl, by norm_num, by norm_num⟩
  rw [show 16 * b - 76 = 4 * (4 * b - 19) by ring, show 92 * (1 + b) = 4 * (23 * (1 + b)) by ring,
    mul_div_mul_left _ _ (by norm_num : (4 : ℚ) ≠ 0)]

/-- **p. 90** (§ 11): the pair `92·827`, `92·5·137`. -/
@[euler "E798, 90"]
theorem sec11_pair : Amicable (92 * 827) (92 * 5 * 137) := by
  rw [show (92 * 827 : ℕ) = 4 * 23 * 827 by norm_num,
    show (92 * 5 * 137 : ℕ) = 4 * 23 * 5 * 137 by norm_num]
  exact amicable_76084_63020

/-- **p. 91** (§ 12): `a`, `b` prime: the denominator
`(2ab + a + b)n − (ab + a + b + 1)N = (2n − N)ab − (N − n)(a + b) − N`, and, for `N = 2n − 1`,
`ab − (n − 1)(a + b) − 2n + 1`. -/
@[euler "E798, 91"]
theorem sec12_denominator (n N a b : ℚ) :
    (b + 1) * n * a + (a + 1) * n * b - N * (a + 1) * (b + 1) =
        (2 * a * b + a + b) * n - (a * b + a + b + 1) * N ∧
      (2 * a * b + a + b) * n - (a * b + a + b + 1) * N =
        (2 * n - N) * a * b - (N - n) * (a + b) - N ∧
      (2 * n - (2 * n - 1)) * a * b - ((2 * n - 1) - n) * (a + b) - (2 * n - 1) =
        a * b - (n - 1) * (a + b) - 2 * n + 1 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **p. 91** (§ 12): `n = 4`, `b = 5`: the fraction `4(a + 5)/(2a − 22) = 2(a + 5)/(a − 11)`;
`a = 13` gives `18`, `x = 6·18 − 1 = 107`, `y = 14·18 − 1 = 251`; `a = 17` gives `22/3`,
`x = 43`, `y = 131`; all four prime. -/
@[euler "E798, 91"]
theorem sec12_four :
    (∀ a : ℚ, a * 5 - 3 * (a + 5) - 7 = 2 * a - 22) ∧
      (2 * (13 + 5) : ℚ) / (13 - 11) = 18 ∧ 6 * 18 - 1 = 107 ∧ 14 * 18 - 1 = 251 ∧
      (2 * (17 + 5) : ℚ) / (17 - 11) = 22 / 3 ∧ (6 * (22 / 3) - 1 : ℚ) = 43 ∧
      (18 * (22 / 3) - 1 : ℚ) = 131 ∧
      (107 : ℕ).Prime ∧ (251 : ℕ).Prime ∧ (43 : ℕ).Prime ∧ (131 : ℕ).Prime := by
  refine ⟨fun a ↦ by ring, by norm_num, rfl, rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **p. 91** (§ 12): `n = 44`, `N = 84`: the fraction `11(a + b)/(ab − 10(a + b) − 21)`; with
`b = 17`, `a = 43` it is `6`, so `x = 18·6 − 1 = 107`, `y = 44·6 − 1 = 263`, primes, and the
pair `44·43·107`, `44·17·263` (the fourth of p. 89). -/
@[euler "E798, 91"]
theorem sec12_forty_four :
    σ 1 44 = 84 ∧
      (∀ a b : ℚ, (2 * 44 - 84) * a * b - (84 - 44) * (a + b) - 84 =
        4 * (a * b - 10 * (a + b) - 21)) ∧
      (11 * (43 + 17) : ℚ) / (43 * 17 - 10 * (43 + 17) - 21) = 6 ∧ 18 * 6 - 1 = 107 ∧
      44 * 6 - 1 = 263 ∧ (107 : ℕ).Prime ∧ (263 : ℕ).Prime ∧
      Amicable (44 * 43 * 107) (44 * 17 * 263) := by
  refine ⟨by decide +kernel, fun a b ↦ by ring, by norm_num, rfl, rfl, by norm_num, by norm_num,
    ?_⟩
  rw [show (44 * 43 * 107 : ℕ) = 4 * 11 * 43 * 107 by norm_num,
    show (44 * 17 * 263 : ℕ) = 4 * 11 * 17 * 263 by norm_num]
  exact amicable_196724_202444.symm

/-- **p. 91** (§ 13): `a = cp`, `b = dq`: `A = C(p + 1)`, `Ab + Ba = (Cd + Dc)pq + Cdq + Dcp`,
`AB = CD(pq + p + q + 1)`; for `c = 5`, `d = 11` (`C = 6`, `D = 12`), the denominator is `6` times
`(21n − 12N)pq − (12N − 10n)p − (12N − 11n)q − 12N`. -/
@[euler "E798, 91"]
theorem sec13_expand (n N c d C D p q : ℚ) :
    C * (p + 1) * (d * q) + D * (q + 1) * (c * p) =
        (C * d + D * c) * p * q + C * d * q + D * c * p ∧
      C * (p + 1) * (D * (q + 1)) = C * D * p * q + C * D * p + C * D * q + C * D ∧
      (6 * 11 + 12 * 5) * n * p * q + 12 * 5 * n * p + 6 * 11 * n * q - 6 * 12 * N * p * q -
          6 * 12 * N * p - 6 * 12 * N * q - 6 * 12 * N =
        6 * ((21 * n - 12 * N) * p * q - (12 * N - 10 * n) * p - (12 * N - 11 * n) * q -
          12 * N) := by
  refine ⟨by ring, by ring, by ring⟩

/-- **p. 92** (§ 13): with `n = 2`, `N = 3` the denominator is `6pq − 16p − 14q − 36`, twice
`3pq − 8p − 7q − 18`: the term printed « `14q` » is `7q`. -/
@[euler "E798, 92"]
theorem sec13_n_two (p q : ℚ) :
    (21 * 2 - 12 * 3) * p * q - (12 * 3 - 10 * 2) * p - (12 * 3 - 11 * 2) * q - 12 * 3 =
      2 * (3 * p * q - 8 * p - 7 * q - 18) := by
  ring

/-- **p. 92** (§ 13): the misprint. The printed denominator `3pq − 8p − 14q − 18` gives, for
`p = 7`, Euler's `7q − 74`, and for `q = 61` the integer `2`, `y + 1 = 16`, `y = 15`, not prime;
the right one gives `14q − 74 = 780`, and `706/780` is not an integer; the two fractions differ. -/
@[euler "E798, 92"]
theorem sec13_misprint :
    ((3 * 7 * 61 - 8 * 7 - 14 * 61 - 18 : ℤ) = 7 * 61 - 74 ∧ (7 * 61 - 74 : ℤ) = 353 ∧
        (5 * 7 + 11 * 61 : ℤ) = 2 * 353 ∧ 8 * 2 - 1 = 15 ∧ ¬ (15 : ℕ).Prime) ∧
      ((3 * 7 * 61 - 8 * 7 - 7 * 61 - 18 : ℤ) = 14 * 61 - 74 ∧ (14 * 61 - 74 : ℤ) = 780 ∧
        ¬ (780 : ℤ) ∣ 706) ∧
      (2 * (5 * 7 + 11 * 61) : ℚ) / (6 * 7 * 61 - 16 * 7 - 14 * 61 - 36) ≠
        (5 * 7 + 11 * 61) / (3 * 7 * 61 - 8 * 7 - 14 * 61 - 18) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, rfl, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

/-- **p. 92** (§ 13): `n = 14`, `N = 24`: the denominator is twice `(3p − 67)q − 74p − 144`, the
numerator `14(5p + 11q)` twice `7(5p + 11q)`; `p = 23` gives `2(q − 923)`. -/
@[euler "E798, 92"]
theorem sec13_n_fourteen (p q : ℚ) :
    σ 1 14 = 24 ∧
      (21 * 14 - 12 * 24) * p * q - (12 * 24 - 10 * 14) * p - (12 * 24 - 11 * 14) * q - 12 * 24 =
        2 * ((3 * p - 67) * q - 74 * p - 144) ∧
      (3 * 23 - 67) * q - 74 * 23 - 144 = 2 * (q - 923) ∧
      7 * (5 * 23 + 11 * q) = 7 * (115 + 11 * q) := by
  refine ⟨by decide +kernel, by ring, by ring, by ring⟩

/-! ### Pages 92–94: the method of § 14 -/

/-- **p. 92** (§ 14): if `v` and `u` have the same sum of divisors `V`, and `a` is prime to both
with `A V = a (v + u)`, then `av` and `au` are amicable. -/
@[euler "E798, 92"]
theorem amicable_mul_of_sigma_eq {a v u : ℕ} (hv : Nat.Coprime a v) (hu : Nat.Coprime a u)
    (hvu : σ 1 v = σ 1 u) (h : σ 1 a * σ 1 v = a * (v + u)) : Amicable (a * v) (a * u) := by
  rw [amicable_iff, sigma_mul_of_coprime hv, sigma_mul_of_coprime hu, ← hvu, h]
  constructor <;> ring

/-- **p. 92** (§ 15): `σ(71) = σ(5·11) = 72 = 2³·3²`, `126/72 = 7/4`, `σ(4) = 7`, `7·72 = 4·126`;
and the pair `4·71 = 284`, `4·55 = 220`. -/
@[euler "E798, 92"]
theorem sec15_seventy_one :
    σ 1 71 = 72 ∧ σ 1 (5 * 11) = 72 ∧ 72 = 2 ^ 3 * 3 ^ 2 ∧ ((71 + 55 : ℚ) / 72 = 7 / 4) ∧
      σ 1 4 = 7 ∧ Amicable (4 * 71) (4 * 55) ∧ 4 * 71 = 284 ∧ 4 * 55 = 220 := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num, by norm_num, by decide +kernel,
    amicable_mul_of_sigma_eq (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel),
    rfl, rfl⟩

/-- **p. 92** (§ 15): `B/b = 1` gives `b = 1`. -/
@[euler "E798, 92"]
theorem sigma_eq_self_iff {b : ℕ} (hb : 0 < b) : σ 1 b = b ↔ b = 1 := by
  constructor
  · intro h
    by_contra hne
    have h1 : 1 ∈ b.properDivisors :=
      Nat.one_mem_properDivisors_iff_one_lt.mpr (lt_of_le_of_ne hb (Ne.symm hne))
    have h2 : 1 ≤ ∑ i ∈ b.properDivisors, i := single_le_sum (fun _ _ ↦ Nat.zero_le _) h1
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    exact absurd h2 (by omega)
  · rintro rfl
    simp

/-- **pp. 92–93** (§ 15): `a = 8b`: `σ(8) = 15`, and `B/b = 14/15` is impossible, no number
having a ratio to its sum of divisors greater than one. -/
@[euler "E798, 92–93"]
theorem sec15_eight : σ 1 8 = 15 ∧ ∀ b, 0 < b → 15 * σ 1 b ≠ 14 * b := by
  refine ⟨by decide +kernel, fun b hb ↦ ?_⟩
  have := le_sigma b
  omega

/-- **p. 93** (§ 15): `655 = 5·131` and `731 = 17·43`: `V = 2³·3²·11`,
`1386/(2³·3²·11) = 7/4`, `a = 4`, the pair `2620`, `2924`. -/
@[euler "E798, 93"]
theorem sec15_655_731 :
    σ 1 655 = 2 ^ 3 * 3 ^ 2 * 11 ∧ σ 1 731 = 2 ^ 3 * 3 ^ 2 * 11 ∧
      ((655 + 731 : ℚ) / (2 ^ 3 * 3 ^ 2 * 11) = 7 / 4) ∧ Amicable (4 * 655) (4 * 731) ∧
      4 * 655 = 2620 ∧ 4 * 731 = 2924 := by
  have h1 : σ 1 655 = 2 ^ 3 * 3 ^ 2 * 11 :=
    sigma_of_factors [(5, 1), (131, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  have h2 : σ 1 731 = 2 ^ 3 * 3 ^ 2 * 11 :=
    sigma_of_factors [(17, 1), (43, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  refine ⟨h1, h2, by norm_num,
    amicable_mul_of_sigma_eq (by norm_num) (by norm_num) (h1.trans h2.symm) ?_, rfl, rfl⟩
  have h4 : σ 1 4 = 7 := by decide +kernel
  norm_num [h1, h4]

/-- **p. 93** (§ 15): `5·251 = 1255` and `13·107 = 1391`: `V = 2³·3³·7`,
`2646/(2³·3³·7) = 7/4`, `a = 4`, the pair `5020`, `5564`. -/
@[euler "E798, 93"]
theorem sec15_1255_1391 :
    σ 1 1255 = 2 ^ 3 * 3 ^ 3 * 7 ∧ σ 1 1391 = 2 ^ 3 * 3 ^ 3 * 7 ∧
      ((1255 + 1391 : ℚ) / (2 ^ 3 * 3 ^ 3 * 7) = 7 / 4) ∧ Amicable (4 * 1255) (4 * 1391) ∧
      4 * 1255 = 5020 ∧ 4 * 1391 = 5564 := by
  have h1 : σ 1 1255 = 2 ^ 3 * 3 ^ 3 * 7 :=
    sigma_of_factors [(5, 1), (251, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  have h2 : σ 1 1391 = 2 ^ 3 * 3 ^ 3 * 7 :=
    sigma_of_factors [(13, 1), (107, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  refine ⟨h1, h2, by norm_num,
    amicable_mul_of_sigma_eq (by norm_num) (by norm_num) (h1.trans h2.symm) ?_, rfl, rfl⟩
  have h4 : σ 1 4 = 7 := by decide +kernel
  norm_num [h1, h4]

/-- **pp. 92–93** (§§ 15–16): `B/b = 7/4` forces `b = 4`. -/
@[euler "E798, 92–93"]
theorem eq_four_of_ratio {b : ℕ} (hb : 0 < b) (h : 4 * σ 1 b = 7 * b) : b = 4 :=
  eq_of_sigma_ratio (by norm_num) hb (by norm_num) (by decide +kernel) h

/-- **p. 93** (§ 16): `v = 827`, `u = 5·137`, `V = 2²·3²·23`, `1512/(2²·3²·23) = 42/23`; `a = 23b`,
`A = 2³·3·B`, `B/b = 7/4`, `b = 4`; the pair `4·23·827 = 76084`, `4·23·5·137 = 63020`. -/
@[euler "E798, 93"]
theorem sec16_827_685 :
    σ 1 827 = 2 ^ 2 * 3 ^ 2 * 23 ∧ σ 1 (5 * 137) = 2 ^ 2 * 3 ^ 2 * 23 ∧
      ((827 + 685 : ℚ) / (2 ^ 2 * 3 ^ 2 * 23) = 42 / 23) ∧ σ 1 23 = 2 ^ 3 * 3 ∧
      ((42 / 23 : ℚ) * 23 / (2 ^ 3 * 3) = 7 / 4) ∧ Amicable (4 * 23 * 827) (4 * 23 * (5 * 137)) ∧
      4 * 23 * 827 = 76084 ∧ 4 * 23 * (5 * 137) = 63020 := by
  have h1 : σ 1 827 = 2 ^ 2 * 3 ^ 2 * 23 :=
    (sigma_prime (by norm_num : Nat.Prime 827)).trans (by norm_num)
  have h2 : σ 1 (5 * 137) = 2 ^ 2 * 3 ^ 2 * 23 :=
    sigma_of_factors [(5, 1), (137, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  have h3 : σ 1 92 = 168 :=
    sigma_of_factors [(2, 2), (23, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  refine ⟨h1, h2, by norm_num, (sigma_prime (by norm_num : Nat.Prime 23)).trans (by norm_num),
    by norm_num, amicable_mul_of_sigma_eq (by norm_num) (by norm_num) (h1.trans h2.symm) ?_,
    rfl, rfl⟩
  norm_num [h1, h3]

/-- **p. 93** (§ 16): `v = 17·263`, `u = 43·107`, `V = 2⁴·3³·11`, `9072/V = 21/11`; `a = 11b`,
`A = 12B`, `B/b = 7/4`, `b = 4`, `a = 44`; the pair `196724`, `202444`. -/
@[euler "E798, 93"]
theorem sec16_4471_4601 :
    σ 1 4471 = 2 ^ 4 * 3 ^ 3 * 11 ∧ σ 1 4601 = 2 ^ 4 * 3 ^ 3 * 11 ∧
      ((4471 + 4601 : ℚ) / (2 ^ 4 * 3 ^ 3 * 11) = 21 / 11) ∧ σ 1 11 = 12 ∧
      ((21 / 11 : ℚ) * 11 / 12 = 7 / 4) ∧ Amicable (44 * 4471) (44 * 4601) ∧
      44 * 4471 = 196724 ∧ 44 * 4601 = 202444 := by
  have h1 : σ 1 4471 = 2 ^ 4 * 3 ^ 3 * 11 :=
    sigma_of_factors [(17, 1), (263, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  have h2 : σ 1 4601 = 2 ^ 4 * 3 ^ 3 * 11 :=
    sigma_of_factors [(43, 1), (107, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  have h3 : σ 1 44 = 84 := by decide +kernel
  refine ⟨h1, h2, by norm_num, (sigma_prime (by norm_num : Nat.Prime 11)).trans (by norm_num),
    by norm_num, amicable_mul_of_sigma_eq (by norm_num) (by norm_num) (h1.trans h2.symm) ?_,
    rfl, rfl⟩
  norm_num [h1, h3]

/-- **pp. 93–94** (§ 16): `v = 5·17`, `u = 107`, `V = 2²·3³`, `192/V = 16/9`; `a = 3²b`,
`A = 13B`, `B/b = 16/13`; `b = 13c`, `B = 14C`, `C/c = 8/7`, so `c = 7` (and only `7`),
`a = 3²·7·13`; the pair `69615`, `87633`. -/
@[euler "E798, 93–94"]
theorem sec16_85_107 :
    σ 1 85 = 2 ^ 2 * 3 ^ 3 ∧ σ 1 107 = 2 ^ 2 * 3 ^ 3 ∧
      ((85 + 107 : ℚ) / (2 ^ 2 * 3 ^ 3) = 16 / 9) ∧ σ 1 (3 ^ 2) = 13 ∧
      ((16 / 9 : ℚ) * 9 / 13 = 16 / 13) ∧ σ 1 13 = 14 ∧ ((16 / 13 : ℚ) * 13 / 14 = 8 / 7) ∧
      (∀ c, 0 < c → 7 * σ 1 c = 8 * c → c = 7) ∧
      Amicable (3 ^ 2 * 7 * 13 * 85) (3 ^ 2 * 7 * 13 * 107) ∧
      3 ^ 2 * 7 * 13 * 85 = 69615 ∧ 3 ^ 2 * 7 * 13 * 107 = 87633 := by
  have h1 : σ 1 85 = 2 ^ 2 * 3 ^ 3 :=
    sigma_of_factors [(5, 1), (17, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  have h2 : σ 1 107 = 2 ^ 2 * 3 ^ 3 :=
    (sigma_prime (by norm_num : Nat.Prime 107)).trans (by norm_num)
  refine ⟨h1, h2, by norm_num, by decide +kernel, by norm_num, by decide +kernel, by norm_num,
    fun c hc h ↦ eq_of_sigma_ratio (by norm_num) hc (by norm_num) (by decide +kernel) h,
    amicable_mul_of_sigma_eq (by norm_num) (by norm_num) (h1.trans h2.symm) ?_, rfl, rfl⟩
  have h3 : σ 1 819 = 1456 :=
    sigma_of_factors [(3, 2), (7, 1), (13, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  norm_num [h1, h3]

/-- **p. 94** (§ 16): `a = 3³b`, `A = 2³·5·B` gives `B/b = 6/5`, `b = 5`, `a = 3³·5 = 135`; it
satisfies `A/a = 16/9`, but `5` divides `v = 85`, and `135·85`, `135·107` are not amicable. -/
@[euler "E798, 94"]
theorem sec16_one_three_five :
    σ 1 (3 ^ 3) = 2 ^ 3 * 5 ∧ ((16 / 9 : ℚ) * 27 / 40 = 6 / 5) ∧ σ 1 5 = 6 ∧
      σ 1 135 * (2 ^ 2 * 3 ^ 3) = 135 * (85 + 107) ∧ Nat.gcd 135 85 = 5 ∧
      ¬ Amicable (135 * 85) (135 * 107) := by
  have h135 : σ 1 135 = 240 :=
    sigma_of_factors [(3, 3), (5, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  have h11475 : σ 1 11475 = 22320 :=
    sigma_of_factors [(3, 3), (5, 2), (17, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  refine ⟨by rw [sigma_prime_pow Nat.prime_three]; decide +kernel, by norm_num,
    sigma_prime Nat.prime_five, by norm_num [h135], by norm_num, ?_⟩
  rw [amicable_iff, show (135 * 85 : ℕ) = 11475 by norm_num, h11475]
  norm_num

/-- **p. 94** (§ 17): `v = 5·41`, `u = 251`, `V = 2²·3²·7`, `456/V = 38/21`; `a = 3b`, `A = 4B`,
`B/b = 19/14`, impossible since `19 < σ(2·7) = 24`, and every `b` with that ratio is a multiple
of `14`. -/
@[euler "E798, 94"]
theorem sec17_b_impossible :
    σ 1 205 = 2 ^ 2 * 3 ^ 2 * 7 ∧ σ 1 251 = 2 ^ 2 * 3 ^ 2 * 7 ∧
      ((205 + 251 : ℚ) / (2 ^ 2 * 3 ^ 2 * 7) = 38 / 21) ∧ ((38 / 21 : ℚ) * 3 / 4 = 19 / 14) ∧
      σ 1 14 = 24 ∧ ∀ b, 0 < b → 14 * σ 1 b ≠ 19 * b := by
  refine ⟨sigma_of_factors [(5, 1), (41, 1)] (by norm_num [AllPrime]) (by decide +kernel),
    (sigma_prime (by norm_num : Nat.Prime 251)).trans (by norm_num), by norm_num, by norm_num,
    by decide +kernel,
    fun b hb ↦ sigma_ratio_ne (by norm_num) hb (by norm_num) (by decide +kernel)⟩

/-- **p. 94** (§ 17): `a = 3²b`, `A = 13B`: `B/b = 2·3·19/(7·13)`; `b = 7c`, `B = 8C`:
`C/c = 3·19/(4·13)`, impossible since `c` is then a multiple of `4·13` and
`3·19 = 57 < σ(4·13) = 98` (printed « `4·19` »: `σ(76) = 140` exceeds `57` too). -/
@[euler "E798, 94"]
theorem sec17_c_impossible :
    ((38 / 21 : ℚ) * 9 / 13 = 2 * 3 * 19 / (7 * 13)) ∧
      ((2 * 3 * 19 / (7 * 13) : ℚ) * 7 / 8 = 3 * 19 / (4 * 13)) ∧
      σ 1 (4 * 13) = 98 ∧ σ 1 (4 * 19) = 140 ∧ (∀ c, 0 < c → 52 * σ 1 c ≠ 57 * c) := by
  refine ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel,
    fun c hc ↦ sigma_ratio_ne (by norm_num) hc (by norm_num) (by decide +kernel)⟩

/-- **p. 94** (§ 17): `b = 7²c`, `B = 3·19·C`: `C/c = 14/13`, so `c = 13` (and only `13`),
`a = 3²·7²·13`; the pair `1175265`, `1438983`. -/
@[euler "E798, 94"]
theorem sec17_205_251 :
    σ 1 (7 ^ 2) = 3 * 19 ∧ ((2 * 3 * 19 / (7 * 13) : ℚ) * 49 / 57 = 14 / 13) ∧
      (∀ c, 0 < c → 13 * σ 1 c = 14 * c → c = 13) ∧
      Amicable (3 ^ 2 * 7 ^ 2 * 13 * 205) (3 ^ 2 * 7 ^ 2 * 13 * 251) ∧
      3 ^ 2 * 7 ^ 2 * 13 * 205 = 1175265 ∧ 3 ^ 2 * 7 ^ 2 * 13 * 251 = 1438983 := by
  have h1 : σ 1 205 = 2 ^ 2 * 3 ^ 2 * 7 :=
    sigma_of_factors [(5, 1), (41, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  have h2 : σ 1 251 = 2 ^ 2 * 3 ^ 2 * 7 :=
    (sigma_prime (by norm_num : Nat.Prime 251)).trans (by norm_num)
  refine ⟨by rw [sigma_prime_pow (by norm_num : Nat.Prime 7)]; decide +kernel, by norm_num,
    fun c hc h ↦ eq_of_sigma_ratio (by norm_num) hc (by norm_num) (by decide +kernel) h,
    amicable_mul_of_sigma_eq (by norm_num) (by norm_num) (h1.trans h2.symm) ?_, rfl, rfl⟩
  have h3 : σ 1 5733 = 10374 :=
    sigma_of_factors [(3, 2), (7, 2), (13, 1)] (by norm_num [AllPrime]) (by decide +kernel)
  norm_num [h1, h3]

/-! ### Pages 95–100: the table of `σ(pᵏ)` -/

/-- A prime test the kernel runs: `p < 1024` has no divisor `m` with `2 ≤ m < 32` but itself. -/
theorem prime_of_check {p : ℕ} (h2 : 2 ≤ p) (h1024 : p < 1024)
    (h : ∀ m < 32, 2 ≤ m → ¬ m ∣ p ∨ p = m) : p.Prime := by
  by_contra hnp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  have hlt : p.minFac < 32 := by
    by_contra hge
    push_neg at hge
    have : 32 * 32 ≤ p.minFac ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hge hge
    exact absurd (this.trans hsq) (by omega)
  rcases h p.minFac hlt hq.two_le with hnd | heq
  · exact hnd (Nat.minFac_dvd p)
  · exact hnp (by rw [heq]; exact hq)

/-- An entry of the table: `p` passes the prime test, and the factors `l` multiply to
`1 + p + ⋯ + pᵏ`. -/
abbrev EntryOK (p k : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  (2 ≤ p ∧ p < 1024 ∧ ∀ m < 32, 2 ≤ m → ¬ m ∣ p ∨ p = m) ∧ geomSum p k = factorValue l

theorem sigma_of_entryOK {p k : ℕ} {l : List (ℕ × ℕ)} (h : EntryOK p k l) :
    σ 1 (p ^ k) = factorValue l := by
  obtain ⟨⟨h2, h1024, hm⟩, hv⟩ := h
  rw [sigma_prime_pow (prime_of_check h2 h1024 hm), hv]

/-- The entries of p. 95 printed correctly (108 of 109), as `(p, k, factors of σ(pᵏ))`. -/
def page95 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(2, 1, [(3, 1)]), (2, 2, [(7, 1)]), (2, 3, [(3, 1), (5, 1)]), (2, 4, [(31, 1)]),
    (2, 5, [(3, 2), (7, 1)]), (2, 6, [(127, 1)]), (2, 7, [(3, 1), (5, 1), (17, 1)]),
    (2, 8, [(7, 1), (73, 1)]), (2, 9, [(3, 1), (11, 1), (31, 1)]), (2, 10, [(23, 1), (89, 1)]),
    (2, 11, [(3, 2), (5, 1), (7, 1), (13, 1)]), (2, 12, [(8191, 1)]),
    (2, 13, [(3, 1), (43, 1), (127, 1)]), (2, 14, [(7, 1), (31, 1), (151, 1)]),
    (2, 15, [(3, 1), (5, 1), (17, 1), (257, 1)]), (2, 16, [(131071, 1)]),
    (2, 17, [(3, 3), (7, 1), (19, 1), (73, 1)]), (2, 18, [(524287, 1)]),
    (2, 19, [(3, 1), (5, 2), (11, 1), (31, 1), (41, 1)]), (2, 20, [(7, 2), (127, 1), (337, 1)]),
    (2, 21, [(3, 1), (23, 1), (89, 1), (683, 1)]), (2, 22, [(47, 1), (178481, 1)]),
    (2, 23, [(3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (241, 1)]),
    (2, 24, [(31, 1), (601, 1), (1801, 1)]), (2, 25, [(3, 1), (2731, 1), (8191, 1)]),
    (2, 26, [(7, 1), (73, 1), (262657, 1)]),
    (2, 27, [(3, 1), (5, 1), (29, 1), (43, 1), (113, 1), (127, 1)]),
    (2, 28, [(233, 1), (1103, 1), (2089, 1)]),
    (2, 29, [(3, 2), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]), (2, 30, [(2147483647, 1)]),
    (2, 31, [(3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)]),
    (2, 32, [(7, 1), (23, 1), (89, 1), (599479, 1)]), (2, 33, [(3, 1), (43691, 1), (131071, 1)]),
    (2, 34, [(31, 1), (71, 1), (127, 1), (122921, 1)]),
    (2, 35, [(3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)]),
    (2, 36, [(223, 1), (616318177, 1)]), (3, 1, [(2, 2)]), (3, 2, [(13, 1)]),
    (3, 3, [(2, 3), (5, 1)]), (3, 4, [(11, 2)]), (3, 5, [(2, 2), (7, 1), (13, 1)]),
    (3, 6, [(1093, 1)]), (3, 7, [(2, 4), (5, 1), (41, 1)]), (3, 8, [(13, 1), (757, 1)]),
    (3, 9, [(2, 2), (11, 2), (61, 1)]), (3, 10, [(23, 1), (3851, 1)]),
    (3, 11, [(2, 3), (5, 1), (7, 1), (13, 1), (73, 1)]), (3, 12, [(797161, 1)]),
    (3, 13, [(2, 2), (547, 1), (1093, 1)]), (3, 14, [(11, 2), (13, 1), (4561, 1)]),
    (3, 15, [(2, 5), (5, 1), (17, 1), (41, 1), (193, 1)]), (5, 1, [(2, 1), (3, 1)]),
    (5, 2, [(31, 1)]), (5, 3, [(2, 2), (3, 1), (13, 1)]), (5, 4, [(11, 1), (71, 1)]),
    (5, 6, [(19531, 1)]), (5, 7, [(2, 3), (3, 1), (13, 1), (313, 1)]),
    (5, 8, [(19, 1), (31, 1), (829, 1)]), (5, 9, [(2, 1), (3, 1), (11, 1), (71, 1), (521, 1)]),
    (7, 1, [(2, 3)]), (7, 2, [(3, 1), (19, 1)]), (7, 3, [(2, 4), (5, 2)]), (7, 4, [(2801, 1)]),
    (7, 5, [(2, 3), (3, 1), (19, 1), (43, 1)]), (7, 6, [(29, 1), (4733, 1)]),
    (7, 7, [(2, 5), (5, 2), (1201, 1)]), (7, 8, [(3, 2), (19, 1), (37, 1), (1063, 1)]),
    (7, 9, [(2, 3), (11, 1), (191, 1), (2801, 1)]), (7, 10, [(329554457, 1)]),
    (11, 1, [(2, 2), (3, 1)]), (11, 2, [(7, 1), (19, 1)]), (11, 3, [(2, 3), (3, 1), (61, 1)]),
    (11, 4, [(5, 1), (3221, 1)]), (11, 5, [(2, 2), (3, 2), (7, 1), (19, 1), (37, 1)]),
    (11, 6, [(43, 1), (45319, 1)]), (11, 7, [(2, 4), (3, 1), (61, 1), (7321, 1)]),
    (11, 8, [(7, 1), (19, 1), (1772893, 1)]),
    (11, 9, [(2, 2), (3, 1), (5, 1), (3221, 1), (13421, 1)]), (13, 1, [(2, 1), (7, 1)]),
    (13, 2, [(3, 1), (61, 1)]), (13, 3, [(2, 2), (5, 1), (7, 1), (17, 1)]), (13, 4, [(30941, 1)]),
    (13, 5, [(2, 1), (3, 1), (7, 1), (61, 1), (157, 1)]), (13, 6, [(5229043, 1)]),
    (13, 7, [(2, 3), (5, 1), (7, 1), (17, 1), (14281, 1)]), (17, 1, [(2, 1), (3, 2)]),
    (17, 2, [(307, 1)]), (17, 3, [(2, 2), (3, 2), (5, 1), (29, 1)]), (17, 4, [(88741, 1)]),
    (17, 5, [(2, 1), (3, 3), (7, 1), (13, 1), (307, 1)]), (19, 1, [(2, 2), (5, 1)]),
    (19, 2, [(3, 1), (127, 1)]), (19, 3, [(2, 3), (5, 1), (181, 1)]), (19, 4, [(151, 1), (911, 1)]),
    (19, 5, [(2, 2), (3, 1), (5, 1), (7, 3), (127, 1)]), (23, 1, [(2, 3), (3, 1)]),
    (23, 2, [(7, 1), (79, 1)]), (23, 3, [(2, 4), (3, 1), (5, 1), (53, 1)]), (23, 4, [(292561, 1)]),
    (29, 1, [(2, 1), (3, 1), (5, 1)]), (29, 2, [(13, 1), (67, 1)]),
    (29, 3, [(2, 2), (3, 1), (5, 1), (421, 1)]), (31, 1, [(2, 5)]), (31, 2, [(3, 1), (331, 1)]),
    (31, 3, [(2, 6), (13, 1), (37, 1)]), (37, 1, [(2, 1), (19, 1)]),
    (37, 2, [(3, 1), (7, 1), (67, 1)]), (37, 3, [(2, 2), (5, 1), (2603, 1)])]

/-- The entries of p. 96 printed correctly (97 of 99), as `(p, k, factors of σ(pᵏ))`. -/
def page96 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(41, 1, [(2, 1), (3, 1), (7, 1)]), (41, 2, [(1723, 1)]),
    (41, 3, [(2, 2), (3, 1), (7, 1), (29, 2)]), (43, 1, [(2, 2), (11, 1)]),
    (43, 2, [(3, 1), (631, 1)]), (43, 3, [(2, 3), (5, 2), (11, 1), (37, 1)]),
    (47, 1, [(2, 4), (3, 1)]), (47, 2, [(37, 1), (61, 1)]),
    (47, 3, [(2, 5), (3, 1), (5, 1), (13, 1), (17, 1)]), (53, 1, [(2, 1), (3, 3)]),
    (53, 2, [(7, 1), (409, 1)]), (53, 3, [(2, 2), (3, 3), (5, 1), (281, 1)]),
    (59, 1, [(2, 2), (3, 1), (5, 1)]), (59, 2, [(3541, 1)]),
    (59, 3, [(2, 3), (3, 1), (5, 1), (1741, 1)]), (61, 1, [(2, 1), (31, 1)]),
    (61, 2, [(3, 1), (13, 1), (97, 1)]), (61, 3, [(2, 2), (31, 1), (1861, 1)]),
    (67, 1, [(2, 2), (17, 1)]), (67, 2, [(3, 1), (7, 2), (31, 1)]),
    (67, 3, [(2, 3), (5, 1), (17, 1), (449, 1)]), (71, 1, [(2, 3), (3, 2)]), (71, 2, [(5113, 1)]),
    (71, 3, [(2, 4), (3, 2), (2521, 1)]), (73, 1, [(2, 1), (37, 1)]), (73, 2, [(3, 1), (1801, 1)]),
    (73, 3, [(2, 2), (5, 1), (13, 1), (37, 1), (41, 1)]), (79, 1, [(2, 4), (5, 1)]),
    (79, 2, [(3, 1), (7, 2), (43, 1)]), (79, 3, [(2, 5), (5, 1), (3121, 1)]),
    (83, 1, [(2, 2), (3, 1), (7, 1)]), (83, 2, [(19, 1), (367, 1)]),
    (83, 3, [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (53, 1)]), (89, 1, [(2, 1), (3, 2), (5, 1)]),
    (89, 2, [(8011, 1)]), (89, 3, [(2, 2), (3, 2), (5, 1), (17, 1), (233, 1)]),
    (97, 1, [(2, 1), (7, 2)]), (97, 2, [(3, 1), (3169, 1)]),
    (97, 3, [(2, 2), (5, 1), (7, 2), (941, 1)]), (101, 1, [(2, 1), (3, 1), (17, 1)]),
    (101, 2, [(10303, 1)]), (101, 3, [(2, 2), (3, 1), (17, 1), (5101, 1)]),
    (103, 1, [(2, 3), (13, 1)]), (103, 2, [(3, 1), (3571, 1)]),
    (103, 3, [(2, 4), (5, 1), (13, 1), (1061, 1)]), (107, 1, [(2, 2), (3, 3)]),
    (107, 2, [(7, 1), (13, 1), (127, 1)]), (107, 3, [(2, 3), (3, 3), (5, 2), (229, 1)]),
    (109, 1, [(2, 1), (5, 1), (11, 1)]), (109, 2, [(3, 1), (7, 1), (571, 1)]),
    (109, 3, [(2, 2), (5, 1), (11, 1), (13, 1), (457, 1)]), (113, 1, [(2, 1), (3, 1), (19, 1)]),
    (113, 2, [(13, 1), (991, 1)]), (113, 3, [(2, 2), (3, 1), (5, 1), (19, 1), (1277, 1)]),
    (127, 1, [(2, 7)]), (127, 2, [(3, 1), (5419, 1)]), (127, 3, [(2, 8), (5, 1), (1613, 1)]),
    (131, 1, [(2, 2), (3, 1), (11, 1)]), (131, 2, [(17293, 1)]),
    (131, 3, [(2, 3), (3, 1), (11, 1), (8581, 1)]), (137, 1, [(2, 1), (3, 1), (23, 1)]),
    (137, 2, [(7, 1), (37, 1), (73, 1)]), (137, 3, [(2, 2), (3, 1), (5, 1), (23, 1), (1877, 1)]),
    (139, 1, [(2, 2), (5, 1), (7, 1)]), (139, 2, [(3, 1), (13, 1), (499, 1)]),
    (139, 3, [(2, 3), (5, 1), (7, 1), (9661, 1)]), (149, 1, [(2, 1), (3, 1), (5, 2)]),
    (149, 2, [(7, 1), (31, 1), (103, 1)]), (151, 1, [(2, 3), (19, 1)]),
    (151, 2, [(3, 1), (7, 1), (1093, 1)]), (151, 3, [(2, 4), (13, 1), (19, 1), (877, 1)]),
    (157, 1, [(2, 1), (79, 1)]), (157, 2, [(3, 1), (8269, 1)]),
    (157, 3, [(2, 2), (5, 2), (17, 1), (29, 1), (79, 1)]), (163, 1, [(2, 2), (41, 1)]),
    (163, 2, [(3, 1), (7, 1), (19, 1), (67, 1)]), (163, 3, [(2, 3), (5, 1), (41, 1), (2657, 1)]),
    (167, 1, [(2, 3), (3, 1), (7, 1)]), (167, 2, [(28057, 1)]),
    (167, 3, [(2, 4), (3, 1), (5, 1), (7, 1), (2789, 1)]), (173, 1, [(2, 1), (3, 1), (29, 1)]),
    (173, 3, [(2, 2), (3, 1), (5, 1), (29, 1), (41, 1), (73, 1)]),
    (179, 1, [(2, 2), (3, 2), (5, 1)]), (179, 2, [(7, 1), (4603, 1)]),
    (179, 3, [(2, 3), (3, 2), (5, 1), (37, 1), (433, 1)]), (181, 1, [(2, 1), (7, 1), (13, 1)]),
    (181, 2, [(3, 1), (79, 1), (139, 1)]), (181, 3, [(2, 2), (7, 1), (13, 1), (16381, 1)]),
    (191, 1, [(2, 6), (3, 1)]), (191, 2, [(7, 1), (13, 2), (31, 1)]),
    (191, 3, [(2, 7), (3, 1), (17, 1), (29, 1), (37, 1)]), (193, 1, [(2, 1), (97, 1)]),
    (193, 2, [(3, 1), (7, 1), (1783, 1)]), (193, 3, [(2, 2), (5, 3), (97, 1), (149, 1)]),
    (197, 1, [(2, 1), (3, 2), (11, 1)]), (197, 2, [(19, 1), (2053, 1)]),
    (197, 3, [(2, 2), (3, 2), (5, 1), (11, 1), (3881, 1)])]

/-- The entries of p. 97 printed correctly (98 of 99), as `(p, k, factors of σ(pᵏ))`. -/
def page97 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(199, 1, [(2, 3), (5, 2)]), (199, 2, [(3, 1), (13267, 1)]),
    (199, 3, [(2, 4), (5, 2), (19801, 1)]), (211, 1, [(2, 2), (53, 1)]),
    (211, 2, [(3, 1), (13, 1), (31, 1), (37, 1)]), (211, 3, [(2, 3), (53, 1), (113, 1), (197, 1)]),
    (223, 1, [(2, 5), (7, 1)]), (223, 2, [(3, 1), (16651, 1)]),
    (223, 3, [(2, 6), (5, 1), (7, 1), (4973, 1)]), (227, 1, [(2, 2), (3, 1), (19, 1)]),
    (227, 2, [(73, 1), (709, 1)]), (227, 3, [(2, 3), (3, 1), (5, 1), (19, 1), (5153, 1)]),
    (229, 1, [(2, 1), (5, 1), (23, 1)]), (229, 2, [(3, 1), (97, 1), (181, 1)]),
    (229, 3, [(2, 2), (5, 1), (13, 1), (23, 1), (2017, 1)]), (233, 1, [(2, 1), (3, 2), (13, 1)]),
    (233, 2, [(7, 1), (7789, 1)]), (233, 3, [(2, 2), (3, 2), (5, 1), (13, 1), (61, 1), (89, 1)]),
    (239, 1, [(2, 4), (3, 1), (5, 1)]), (239, 2, [(19, 1), (3019, 1)]),
    (239, 3, [(2, 5), (3, 1), (5, 1), (13, 4)]), (241, 1, [(2, 1), (11, 2)]),
    (241, 2, [(3, 1), (19441, 1)]), (241, 3, [(2, 2), (11, 2), (113, 1), (257, 1)]),
    (251, 1, [(2, 2), (3, 2), (7, 1)]), (251, 2, [(43, 1), (1471, 1)]),
    (251, 3, [(2, 3), (3, 2), (7, 1), (17, 2), (109, 1)]), (257, 1, [(2, 1), (3, 1), (43, 1)]),
    (257, 2, [(61, 1), (1087, 1)]), (257, 3, [(2, 2), (3, 1), (5, 2), (43, 1), (1321, 1)]),
    (263, 1, [(2, 3), (3, 1), (11, 1)]), (263, 2, [(7, 2), (13, 1), (109, 1)]),
    (263, 3, [(2, 4), (3, 1), (5, 1), (11, 1), (6917, 1)]), (269, 1, [(2, 1), (3, 3), (5, 1)]),
    (269, 2, [(13, 1), (37, 1), (151, 1)]), (269, 3, [(2, 2), (3, 3), (5, 1), (97, 1), (373, 1)]),
    (271, 1, [(2, 4), (17, 1)]), (271, 2, [(3, 1), (24571, 1)]),
    (271, 3, [(2, 5), (17, 1), (36721, 1)]), (277, 1, [(2, 1), (139, 1)]),
    (277, 2, [(3, 1), (7, 1), (19, 1), (193, 1)]), (277, 3, [(2, 2), (5, 1), (139, 1), (7673, 1)]),
    (281, 1, [(2, 1), (3, 1), (47, 1)]), (281, 2, [(109, 1), (727, 1)]),
    (281, 3, [(2, 2), (3, 1), (13, 1), (47, 1), (3037, 1)]), (283, 1, [(2, 2), (71, 1)]),
    (283, 2, [(3, 1), (73, 1), (367, 1)]), (293, 1, [(2, 1), (3, 1), (7, 2)]),
    (293, 2, [(86143, 1)]), (293, 3, [(2, 2), (3, 1), (5, 2), (7, 2), (17, 1), (101, 1)]),
    (307, 1, [(2, 2), (7, 1), (11, 1)]), (307, 2, [(3, 1), (43, 1), (733, 1)]),
    (307, 3, [(2, 3), (5, 3), (7, 1), (11, 1), (13, 1), (29, 1)]),
    (311, 1, [(2, 3), (3, 1), (13, 1)]), (311, 2, [(19, 1), (5107, 1)]),
    (311, 3, [(2, 4), (3, 1), (13, 1), (137, 1), (353, 1)]), (313, 1, [(2, 1), (157, 1)]),
    (313, 2, [(3, 1), (181, 2)]), (313, 3, [(2, 2), (5, 1), (97, 1), (101, 1), (157, 1)]),
    (317, 1, [(2, 1), (3, 1), (53, 1)]), (317, 2, [(7, 1), (14401, 1)]),
    (317, 3, [(2, 2), (3, 1), (5, 1), (13, 1), (53, 1), (773, 1)]), (331, 1, [(2, 2), (83, 1)]),
    (331, 2, [(3, 1), (7, 1), (5233, 1)]), (331, 3, [(2, 3), (29, 1), (83, 1), (1889, 1)]),
    (337, 1, [(2, 1), (13, 2)]), (337, 2, [(3, 1), (43, 1), (883, 1)]),
    (337, 3, [(2, 2), (5, 1), (13, 2), (41, 1), (277, 1)]), (347, 1, [(2, 2), (3, 1), (29, 1)]),
    (347, 2, [(7, 1), (13, 1), (1327, 1)]), (347, 3, [(2, 3), (3, 1), (5, 1), (29, 1), (12041, 1)]),
    (349, 1, [(2, 1), (5, 2), (7, 1)]), (349, 2, [(3, 1), (19, 1), (2143, 1)]),
    (349, 3, [(2, 2), (5, 2), (7, 1), (60901, 1)]), (353, 1, [(2, 1), (3, 1), (59, 1)]),
    (353, 2, [(19, 1), (6577, 1)]), (353, 3, [(2, 2), (3, 1), (5, 1), (17, 1), (59, 1), (733, 1)]),
    (359, 1, [(2, 3), (3, 2), (5, 1)]), (359, 2, [(7, 1), (37, 1), (499, 1)]),
    (359, 3, [(2, 4), (3, 2), (5, 1), (13, 1), (4957, 1)]), (367, 1, [(2, 4), (23, 1)]),
    (367, 2, [(3, 1), (13, 1), (3463, 1)]), (367, 3, [(2, 5), (5, 1), (23, 1), (13469, 1)]),
    (373, 1, [(2, 1), (11, 1), (17, 1)]), (373, 2, [(3, 1), (7, 2), (13, 1), (73, 1)]),
    (373, 3, [(2, 2), (5, 1), (11, 1), (17, 1), (13913, 1)]), (379, 1, [(2, 2), (5, 1), (19, 1)]),
    (379, 2, [(3, 1), (61, 1), (787, 1)]), (379, 3, [(2, 3), (5, 1), (19, 1), (71821, 1)]),
    (383, 1, [(2, 7), (3, 1)]), (383, 2, [(147073, 1)]),
    (383, 3, [(2, 8), (3, 1), (5, 1), (14669, 1)]), (389, 1, [(2, 1), (3, 1), (5, 1), (13, 1)]),
    (389, 2, [(7, 1), (21673, 1)]), (389, 3, [(2, 2), (3, 1), (5, 1), (13, 1), (29, 1), (2609, 1)]),
    (397, 1, [(2, 1), (199, 1)]), (397, 2, [(3, 1), (31, 1), (1699, 1)]),
    (397, 3, [(2, 2), (5, 1), (199, 1), (15761, 1)])]

/-- The entries of p. 98 printed correctly (96 of 99), as `(p, k, factors of σ(pᵏ))`. -/
def page98 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(401, 1, [(2, 1), (3, 1), (67, 1)]), (401, 2, [(7, 1), (23029, 1)]),
    (401, 3, [(2, 2), (3, 1), (37, 1), (41, 1), (53, 1), (67, 1)]),
    (409, 1, [(2, 1), (5, 1), (41, 1)]), (409, 2, [(3, 1), (55897, 1)]),
    (409, 3, [(2, 2), (5, 1), (41, 1), (83641, 1)]), (419, 1, [(2, 2), (3, 1), (5, 1), (7, 1)]),
    (419, 2, [(13, 1), (13537, 1)]), (419, 3, [(2, 3), (3, 1), (5, 1), (7, 1), (41, 1), (2141, 1)]),
    (421, 1, [(2, 1), (211, 1)]), (421, 2, [(3, 1), (59221, 1)]),
    (421, 3, [(2, 2), (13, 1), (17, 1), (211, 1), (401, 1)]), (431, 1, [(2, 4), (3, 3)]),
    (431, 2, [(7, 1), (67, 1), (397, 1)]), (431, 3, [(2, 5), (3, 3), (293, 1), (317, 1)]),
    (433, 1, [(2, 1), (7, 1), (31, 1)]), (433, 2, [(3, 1), (37, 1), (1693, 1)]),
    (433, 3, [(2, 2), (5, 1), (7, 1), (31, 1), (18749, 1)]), (439, 1, [(2, 3), (5, 1), (11, 1)]),
    (439, 2, [(3, 1), (31, 2), (67, 1)]), (439, 3, [(2, 4), (5, 1), (11, 1), (173, 1), (557, 1)]),
    (443, 1, [(2, 2), (3, 1), (37, 1)]), (443, 2, [(7, 1), (28099, 1)]),
    (443, 3, [(2, 3), (3, 1), (5, 4), (37, 1), (157, 1)]), (449, 1, [(2, 1), (3, 2), (5, 2)]),
    (449, 2, [(97, 1), (2083, 1)]), (449, 3, [(2, 2), (3, 2), (5, 2), (100801, 1)]),
    (457, 1, [(2, 1), (229, 1)]), (457, 2, [(3, 1), (7, 1), (9967, 1)]),
    (457, 3, [(2, 2), (5, 2), (229, 1), (4177, 1)]), (461, 1, [(2, 1), (3, 1), (7, 1), (11, 1)]),
    (461, 2, [(373, 1), (571, 1)]), (463, 1, [(2, 4), (29, 1)]),
    (463, 2, [(3, 1), (19, 1), (3769, 1)]),
    (463, 3, [(2, 5), (5, 1), (13, 1), (17, 1), (29, 1), (97, 1)]),
    (467, 1, [(2, 2), (3, 2), (13, 1)]), (467, 2, [(19, 1), (11503, 1)]),
    (467, 3, [(2, 3), (3, 2), (5, 1), (13, 1), (113, 1), (193, 1)]),
    (479, 1, [(2, 5), (3, 1), (5, 1)]), (479, 2, [(43, 1), (5347, 1)]),
    (479, 3, [(2, 6), (3, 1), (5, 1), (89, 1), (1289, 1)]), (487, 1, [(2, 3), (61, 1)]),
    (487, 2, [(3, 1), (7, 1), (11317, 1)]), (487, 3, [(2, 4), (5, 1), (37, 1), (61, 1), (641, 1)]),
    (491, 1, [(2, 2), (3, 1), (41, 1)]), (491, 2, [(37, 1), (6529, 1)]),
    (491, 3, [(2, 3), (3, 1), (41, 1), (149, 1), (809, 1)]), (499, 1, [(2, 2), (5, 3)]),
    (499, 2, [(3, 1), (7, 1), (109, 2)]), (499, 3, [(2, 3), (5, 3), (13, 1), (61, 1), (157, 1)]),
    (503, 1, [(2, 3), (3, 2), (7, 1)]), (503, 2, [(13, 1), (19501, 1)]),
    (503, 3, [(2, 4), (3, 2), (5, 1), (7, 1), (25301, 1)]),
    (509, 1, [(2, 1), (3, 1), (5, 1), (17, 1)]), (509, 2, [(43, 1), (6037, 1)]),
    (509, 3, [(2, 2), (3, 1), (5, 1), (17, 1), (281, 1), (461, 1)]),
    (521, 1, [(2, 1), (3, 2), (29, 1)]), (521, 2, [(31, 2), (283, 1)]),
    (521, 3, [(2, 2), (3, 2), (29, 1), (135721, 1)]), (523, 1, [(2, 2), (131, 1)]),
    (523, 2, [(3, 1), (13, 1), (7027, 1)]), (541, 1, [(2, 1), (271, 1)]),
    (541, 2, [(3, 1), (7, 1), (13963, 1)]), (541, 3, [(2, 2), (13, 1), (271, 1), (11257, 1)]),
    (547, 1, [(2, 2), (137, 1)]), (547, 2, [(3, 1), (163, 1), (613, 1)]),
    (547, 3, [(2, 3), (5, 1), (137, 1), (29921, 1)]), (557, 1, [(2, 1), (3, 2), (31, 1)]),
    (557, 2, [(7, 2), (6343, 1)]), (557, 3, [(2, 2), (3, 2), (5, 3), (17, 1), (31, 1), (73, 1)]),
    (563, 1, [(2, 2), (3, 1), (47, 1)]), (563, 2, [(31, 1), (10243, 1)]),
    (563, 3, [(2, 3), (3, 1), (5, 1), (29, 1), (47, 1), (1093, 1)]),
    (569, 1, [(2, 1), (3, 1), (5, 1), (19, 1)]), (569, 2, [(7, 2), (6619, 1)]),
    (569, 3, [(2, 2), (3, 1), (5, 1), (19, 1), (161881, 1)]), (571, 1, [(2, 2), (11, 1), (13, 1)]),
    (571, 2, [(3, 1), (7, 1), (103, 1), (151, 1)]), (577, 1, [(2, 1), (17, 2)]),
    (577, 2, [(3, 1), (19, 1), (5851, 1)]), (577, 3, [(2, 2), (5, 1), (13, 2), (17, 2), (197, 1)]),
    (587, 1, [(2, 2), (3, 1), (7, 2)]), (587, 2, [(547, 1), (631, 1)]),
    (587, 3, [(2, 3), (3, 1), (5, 1), (7, 2), (34457, 1)]), (593, 1, [(2, 1), (3, 3), (11, 1)]),
    (593, 2, [(163, 1), (2161, 1)]), (593, 3, [(2, 2), (3, 3), (5, 2), (11, 1), (13, 1), (541, 1)]),
    (599, 1, [(2, 3), (3, 1), (5, 2)]), (599, 2, [(7, 1), (51343, 1)]),
    (599, 3, [(2, 4), (3, 1), (5, 2), (17, 1), (61, 1), (173, 1)]),
    (601, 1, [(2, 1), (7, 1), (43, 1)]), (601, 2, [(3, 1), (13, 1), (9277, 1)]),
    (601, 3, [(2, 2), (7, 1), (43, 1), (313, 1), (577, 1)]), (607, 1, [(2, 5), (19, 1)]),
    (607, 2, [(3, 1), (13, 1), (9463, 1)]), (607, 3, [(2, 6), (5, 2), (19, 1), (7369, 1)])]

/-- The entries of p. 99 printed correctly (94 of 99), as `(p, k, factors of σ(pᵏ))`. -/
def page99 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(613, 1, [(2, 1), (307, 1)]), (613, 2, [(3, 1), (125461, 1)]),
    (613, 3, [(2, 2), (5, 1), (53, 1), (307, 1), (709, 1)]), (617, 1, [(2, 1), (3, 1), (103, 1)]),
    (617, 2, [(97, 1), (3931, 1)]), (617, 3, [(2, 2), (3, 1), (5, 1), (103, 1), (38069, 1)]),
    (619, 1, [(2, 2), (5, 1), (31, 1)]), (619, 2, [(3, 1), (19, 1), (6733, 1)]),
    (619, 3, [(2, 3), (5, 1), (13, 1), (31, 1), (14737, 1)]), (631, 1, [(2, 3), (79, 1)]),
    (631, 2, [(3, 1), (307, 1), (433, 1)]), (631, 3, [(2, 4), (79, 1), (199081, 1)]),
    (641, 1, [(2, 1), (3, 1), (107, 1)]), (641, 2, [(7, 1), (58789, 1)]),
    (641, 3, [(2, 2), (3, 1), (107, 1), (205441, 1)]), (643, 1, [(2, 2), (7, 1), (23, 1)]),
    (643, 2, [(3, 1), (97, 1), (1423, 1)]), (643, 3, [(2, 3), (5, 2), (7, 1), (23, 1), (8269, 1)]),
    (647, 1, [(2, 3), (3, 4)]), (647, 2, [(211, 1), (1987, 1)]),
    (647, 3, [(2, 4), (3, 4), (5, 1), (41, 1), (1021, 1)]), (653, 1, [(2, 1), (3, 1), (109, 1)]),
    (653, 2, [(7, 1), (13, 2), (19, 2)]), (653, 3, [(2, 2), (3, 1), (5, 1), (109, 1), (42641, 1)]),
    (659, 1, [(2, 2), (3, 1), (5, 1), (11, 1)]), (659, 2, [(13, 1), (33457, 1)]),
    (659, 3, [(2, 3), (3, 1), (5, 1), (11, 1), (17, 1), (53, 1), (241, 1)]),
    (661, 2, [(3, 1), (145861, 1)]), (661, 3, [(2, 2), (331, 1), (218461, 1)]),
    (673, 2, [(3, 1), (151201, 1)]), (673, 3, [(2, 2), (5, 1), (337, 1), (45293, 1)]),
    (677, 1, [(2, 1), (3, 1), (113, 1)]), (677, 2, [(459007, 1)]),
    (677, 3, [(2, 2), (3, 1), (5, 1), (113, 1), (45833, 1)]), (683, 1, [(2, 2), (3, 2), (19, 1)]),
    (683, 2, [(7, 1), (66739, 1)]), (683, 3, [(2, 3), (3, 2), (5, 1), (19, 1), (46649, 1)]),
    (691, 1, [(2, 2), (173, 1)]), (691, 2, [(3, 1), (19, 1), (8389, 1)]),
    (691, 3, [(2, 3), (173, 1), (193, 1), (1237, 1)]), (701, 1, [(2, 1), (3, 3), (13, 1)]),
    (701, 2, [(492103, 1)]), (701, 3, [(2, 2), (3, 3), (13, 1), (17, 1), (97, 1), (149, 1)]),
    (709, 1, [(2, 1), (5, 1), (71, 1)]), (709, 2, [(3, 1), (7, 1), (23971, 1)]),
    (709, 3, [(2, 2), (5, 1), (37, 1), (71, 1), (6793, 1)]), (719, 1, [(2, 4), (3, 2), (5, 1)]),
    (719, 2, [(487, 1), (1063, 1)]), (719, 3, [(2, 5), (3, 2), (5, 1), (53, 1), (4877, 1)]),
    (727, 1, [(2, 3), (7, 1), (13, 1)]), (727, 2, [(3, 1), (176419, 1)]),
    (727, 3, [(2, 4), (5, 1), (7, 1), (13, 1), (17, 1), (3109, 1)]), (733, 1, [(2, 1), (367, 1)]),
    (733, 2, [(3, 1), (19, 1), (9439, 1)]),
    (733, 3, [(2, 2), (5, 1), (13, 1), (367, 1), (4133, 1)]), (739, 1, [(2, 2), (5, 1), (37, 1)]),
    (739, 2, [(3, 1), (7, 1), (26041, 1)]), (739, 3, [(2, 3), (5, 1), (37, 1), (273061, 1)]),
    (743, 1, [(2, 3), (3, 1), (31, 1)]), (743, 2, [(552793, 1)]),
    (743, 3, [(2, 4), (3, 1), (5, 2), (31, 1), (61, 1), (181, 1)]), (751, 1, [(2, 4), (47, 1)]),
    (751, 2, [(3, 1), (7, 1), (26893, 1)]), (751, 3, [(2, 5), (47, 1), (282001, 1)]),
    (757, 1, [(2, 1), (379, 1)]), (757, 2, [(3, 1), (13, 1), (14713, 1)]),
    (757, 3, [(2, 2), (5, 2), (73, 1), (157, 1), (379, 1)]), (761, 1, [(2, 1), (3, 1), (127, 1)]),
    (761, 2, [(579883, 1)]), (761, 3, [(2, 2), (3, 1), (17, 1), (127, 1), (17033, 1)]),
    (769, 1, [(2, 1), (5, 1), (7, 1), (11, 1)]), (769, 2, [(3, 1), (31, 1), (6367, 1)]),
    (773, 1, [(2, 1), (3, 2), (43, 1)]), (773, 2, [(598303, 1)]),
    (773, 3, [(2, 2), (3, 2), (5, 1), (43, 1), (59753, 1)]), (787, 1, [(2, 2), (197, 1)]),
    (787, 2, [(3, 1), (37, 2), (151, 1)]), (787, 3, [(2, 3), (5, 1), (197, 1), (241, 1), (257, 1)]),
    (797, 1, [(2, 1), (3, 1), (7, 1), (19, 1)]), (797, 2, [(157, 1), (4051, 1)]),
    (797, 3, [(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (63521, 1)]),
    (809, 1, [(2, 1), (3, 4), (5, 1)]), (809, 2, [(7, 1), (13, 1), (19, 1), (379, 1)]),
    (809, 3, [(2, 2), (3, 4), (5, 1), (229, 1), (1429, 1)]),
    (811, 2, [(3, 1), (31, 1), (73, 1), (97, 1)]),
    (811, 3, [(2, 3), (7, 1), (13, 1), (29, 1), (41, 1), (617, 1)]),
    (821, 1, [(2, 1), (3, 1), (137, 1)]), (821, 2, [(7, 1), (229, 1), (421, 1)]),
    (821, 3, [(2, 2), (3, 1), (137, 1), (337021, 1)]), (823, 1, [(2, 3), (103, 1)]),
    (823, 2, [(3, 1), (7, 1), (43, 1), (751, 1)]), (823, 3, [(2, 4), (5, 1), (103, 1), (67733, 1)]),
    (827, 2, [(684757, 1)]), (827, 3, [(2, 3), (3, 2), (5, 1), (13, 1), (23, 1), (5261, 1)])]

/-- The entries of p. 100 printed correctly (71 of 72), as `(p, k, factors of σ(pᵏ))`. -/
def page100 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(829, 1, [(2, 1), (5, 1), (83, 1)]), (829, 2, [(3, 1), (211, 1), (1087, 1)]),
    (829, 3, [(2, 2), (5, 1), (17, 2), (29, 1), (41, 1), (83, 1)]),
    (839, 1, [(2, 3), (3, 1), (5, 1), (7, 1)]), (839, 2, [(704761, 1)]),
    (839, 3, [(2, 4), (3, 1), (5, 1), (7, 1), (109, 1), (3229, 1)]),
    (853, 1, [(2, 1), (7, 1), (61, 1)]), (853, 2, [(3, 1), (43, 1), (5647, 1)]),
    (853, 3, [(2, 2), (5, 1), (7, 1), (13, 1), (29, 1), (61, 1), (193, 1)]),
    (857, 1, [(2, 1), (3, 1), (11, 1), (13, 1)]), (857, 2, [(735307, 1)]),
    (857, 3, [(2, 2), (3, 1), (5, 2), (11, 1), (13, 1), (37, 1), (397, 1)]),
    (859, 1, [(2, 2), (5, 1), (43, 1)]), (859, 2, [(3, 1), (246247, 1)]),
    (859, 3, [(2, 3), (5, 1), (43, 1), (137, 1), (2693, 1)]), (863, 1, [(2, 5), (3, 3)]),
    (863, 2, [(7, 2), (15217, 1)]), (863, 3, [(2, 6), (3, 3), (5, 1), (13, 1), (17, 1), (337, 1)]),
    (877, 1, [(2, 1), (439, 1)]), (877, 2, [(3, 1), (7, 1), (37, 1), (991, 1)]),
    (877, 3, [(2, 2), (5, 1), (439, 1), (76913, 1)]), (881, 1, [(2, 1), (3, 2), (7, 2)]),
    (881, 2, [(19, 1), (40897, 1)]), (881, 3, [(2, 2), (3, 2), (7, 2), (388081, 1)]),
    (883, 2, [(3, 1), (260191, 1)]), (883, 3, [(2, 3), (5, 1), (13, 1), (17, 1), (77969, 1)]),
    (887, 1, [(2, 3), (3, 1), (37, 1)]), (887, 2, [(13, 1), (60589, 1)]),
    (887, 3, [(2, 4), (3, 1), (5, 1), (29, 1), (37, 1), (2713, 1)]), (907, 1, [(2, 2), (227, 1)]),
    (907, 2, [(3, 1), (7, 1), (39217, 1)]), (907, 3, [(2, 3), (5, 2), (227, 1), (16453, 1)]),
    (911, 1, [(2, 4), (3, 1), (19, 1)]), (911, 2, [(830833, 1)]),
    (911, 3, [(2, 5), (3, 1), (19, 1), (29, 1), (41, 1), (349, 1)]),
    (919, 1, [(2, 3), (5, 1), (23, 1)]), (919, 2, [(3, 1), (7, 1), (13, 1), (19, 1), (163, 1)]),
    (919, 3, [(2, 4), (5, 1), (23, 1), (37, 1), (101, 1), (113, 1)]),
    (929, 1, [(2, 1), (3, 1), (5, 1), (31, 1)]), (929, 2, [(157, 1), (5503, 1)]),
    (929, 3, [(2, 2), (3, 1), (5, 1), (31, 1), (431521, 1)]), (937, 1, [(2, 1), (7, 1), (67, 1)]),
    (937, 2, [(3, 1), (292969, 1)]), (937, 3, [(2, 2), (5, 1), (7, 1), (67, 1), (87797, 1)]),
    (941, 1, [(2, 1), (3, 1), (157, 1)]), (941, 2, [(811, 1), (1093, 1)]),
    (941, 3, [(2, 2), (3, 1), (13, 1), (157, 1), (34057, 1)]), (947, 1, [(2, 2), (3, 1), (79, 1)]),
    (947, 2, [(7, 1), (277, 1), (463, 1)]), (947, 3, [(2, 3), (3, 1), (5, 1), (79, 1), (89681, 1)]),
    (953, 1, [(2, 1), (3, 2), (53, 1)]), (953, 2, [(181, 1), (5023, 1)]),
    (953, 3, [(2, 2), (3, 2), (5, 1), (53, 1), (90821, 1)]), (967, 1, [(2, 3), (11, 2)]),
    (967, 2, [(3, 1), (67, 1), (4657, 1)]), (967, 3, [(2, 4), (5, 1), (11, 2), (13, 1), (7193, 1)]),
    (971, 1, [(2, 2), (3, 5)]), (971, 2, [(13, 1), (79, 1), (919, 1)]),
    (971, 3, [(2, 3), (3, 5), (197, 1), (2393, 1)]), (977, 1, [(2, 1), (3, 1), (163, 1)]),
    (977, 2, [(7, 1), (136501, 1)]),
    (977, 3, [(2, 2), (3, 1), (5, 1), (53, 1), (163, 1), (1801, 1)]),
    (983, 1, [(2, 3), (3, 1), (41, 1)]), (983, 2, [(103, 1), (9391, 1)]),
    (983, 3, [(2, 4), (3, 1), (5, 1), (13, 1), (41, 1), (7433, 1)]), (991, 1, [(2, 5), (31, 1)]),
    (991, 2, [(3, 1), (7, 1), (13, 2), (277, 1)]), (991, 3, [(2, 6), (31, 1), (491041, 1)]),
    (997, 1, [(2, 1), (499, 1)]), (997, 2, [(3, 1), (13, 1), (31, 1), (823, 1)]),
    (997, 3, [(2, 2), (5, 1), (499, 1), (99401, 1)])]
theorem table_page95_check : ∀ r ∈ page95, EntryOK r.1 r.2.1 r.2.2 := by
  decide +kernel

/-- **p. 95**: every entry of the page printed correctly: `p` is prime and `σ(pᵏ)` is the
printed product. -/
@[euler "E798, 95"]
theorem table_page95 : ∀ r ∈ page95, σ 1 (r.1 ^ r.2.1) = factorValue r.2.2 :=
  fun r hr ↦ sigma_of_entryOK (table_page95_check r hr)

theorem table_page96_check : ∀ r ∈ page96, EntryOK r.1 r.2.1 r.2.2 := by
  decide +kernel

/-- **p. 96**: every entry of the page printed correctly: `p` is prime and `σ(pᵏ)` is the
printed product. -/
@[euler "E798, 96"]
theorem table_page96 : ∀ r ∈ page96, σ 1 (r.1 ^ r.2.1) = factorValue r.2.2 :=
  fun r hr ↦ sigma_of_entryOK (table_page96_check r hr)

theorem table_page97_check : ∀ r ∈ page97, EntryOK r.1 r.2.1 r.2.2 := by
  decide +kernel

/-- **p. 97**: every entry of the page printed correctly: `p` is prime and `σ(pᵏ)` is the
printed product. -/
@[euler "E798, 97"]
theorem table_page97 : ∀ r ∈ page97, σ 1 (r.1 ^ r.2.1) = factorValue r.2.2 :=
  fun r hr ↦ sigma_of_entryOK (table_page97_check r hr)

theorem table_page98_check : ∀ r ∈ page98, EntryOK r.1 r.2.1 r.2.2 := by
  decide +kernel

/-- **p. 98**: every entry of the page printed correctly: `p` is prime and `σ(pᵏ)` is the
printed product. -/
@[euler "E798, 98"]
theorem table_page98 : ∀ r ∈ page98, σ 1 (r.1 ^ r.2.1) = factorValue r.2.2 :=
  fun r hr ↦ sigma_of_entryOK (table_page98_check r hr)

theorem table_page99_check : ∀ r ∈ page99, EntryOK r.1 r.2.1 r.2.2 := by
  decide +kernel

/-- **p. 99**: every entry of the page printed correctly: `p` is prime and `σ(pᵏ)` is the
printed product. -/
@[euler "E798, 99"]
theorem table_page99 : ∀ r ∈ page99, σ 1 (r.1 ^ r.2.1) = factorValue r.2.2 :=
  fun r hr ↦ sigma_of_entryOK (table_page99_check r hr)

theorem table_page100_check : ∀ r ∈ page100, EntryOK r.1 r.2.1 r.2.2 := by
  decide +kernel

/-- **p. 100**: every entry of the page printed correctly: `p` is prime and `σ(pᵏ)` is the
printed product. -/
@[euler "E798, 100"]
theorem table_page100 : ∀ r ∈ page100, σ 1 (r.1 ^ r.2.1) = factorValue r.2.2 :=
  fun r hr ↦ sigma_of_entryOK (table_page100_check r hr)

/-- The 13 entries printed wrongly (14 misprints), as `(p, k, printed, corrected)`: `5⁵` (p. 95);
`149³`, `173²` (p. 96); `283³` (p. 97); `461³`, `523³`, `571³` (p. 98); `661`, `673`, `769³`, `811`,
`827` (p. 99); `883` (p. 100). The `11406261` of `461³` is read with a doubtful digit. -/
def misprints : List (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [(5, 5, [(2, 1), (3, 3), (7, 1), (31, 1)], [(2, 1), (3, 2), (7, 1), (31, 1)]),
    (149, 3, [(2, 2), (3, 1), (5, 2), (11, 1), (101, 1)],
      [(2, 2), (3, 1), (5, 2), (17, 1), (653, 1)]),
    (173, 2, [(67, 1), (449, 1)], [(30103, 1)]),
    (283, 3, [(2, 2), (5, 1), (71, 1), (8009, 1)], [(2, 3), (5, 1), (71, 1), (8009, 1)]),
    (461, 3, [(2, 2), (3, 1), (7, 1), (11406261, 1)],
      [(2, 2), (3, 1), (7, 1), (11, 1), (106261, 1)]),
    (523, 3, [(2, 3), (5, 1), (7, 1), (131, 1), (1609, 1)],
      [(2, 3), (5, 1), (17, 1), (131, 1), (1609, 1)]),
    (571, 3, [(3, 3), (11, 1), (13, 1), (163041, 1)], [(2, 3), (11, 1), (13, 1), (163021, 1)]),
    (661, 1, [(2, 2), (331, 1)], [(2, 1), (331, 1)]),
    (673, 1, [(2, 2), (337, 1)], [(2, 1), (337, 1)]),
    (769, 3, [(2, 2), (5, 1), (7, 1), (11, 1), (71, 1), (17393, 1)],
      [(2, 2), (5, 1), (7, 1), (11, 1), (17, 1), (17393, 1)]),
    (811, 1, [(2, 1), (7, 1), (29, 1)], [(2, 2), (7, 1), (29, 1)]),
    (827, 1, [(2, 2), (3, 3), (23, 1)], [(2, 2), (3, 2), (23, 1)]),
    (883, 1, [(2, 3), (13, 1), (17, 1)], [(2, 2), (13, 1), (17, 1)])]

theorem misprints_check :
    ∀ r ∈ misprints, EntryOK r.1 r.2.1 r.2.2.2 ∧ geomSum r.1 r.2.1 ≠ factorValue r.2.2.1 := by
  decide +kernel

/-- **pp. 95–100**: the 13 misprinted entries: the printed product is not `σ(pᵏ)`, and the
corrected one is. -/
@[euler "E798, 95–100"]
theorem table_misprints :
    ∀ r ∈ misprints,
      σ 1 (r.1 ^ r.2.1) ≠ factorValue r.2.2.1 ∧ σ 1 (r.1 ^ r.2.1) = factorValue r.2.2.2 := by
  intro r hr
  obtain ⟨h, hne⟩ := misprints_check r hr
  have hσ := sigma_of_entryOK h
  refine ⟨?_, hσ⟩
  rw [hσ, ← h.2]
  exact hne

/-- **pp. 95–99**: four entries are printed unfactored though composite: `7¹⁰` (`329554457`),
`37³` (`2603`), `149³` (`11101`) and `613²` (`125461`). -/
@[euler "E798, 95–99"]
theorem unfactored_composites :
    329554457 = 1123 * 293459 ∧ 2603 = 19 * 137 ∧ 11101 = 17 * 653 ∧ 125461 = 7 * 17923 := by
  norm_num

/-- **p. 95**: the four entries used on p. 88 for `7560`. -/
@[euler "E798, 95"]
theorem table_7560 :
    ((2, 3, [(3, 1), (5, 1)]) ∈ page95 ∧ (3, 3, [(2, 3), (5, 1)]) ∈ page95 ∧
      (5, 1, [(2, 1), (3, 1)]) ∈ page95 ∧ (7, 1, [(2, 3)]) ∈ page95) := by
  decide +kernel

end Euler.E798
