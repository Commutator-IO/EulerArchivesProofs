/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.NumberTheory.E788
import Euler.Attr

@[expose] public section

/-!
# Euler, E788: statements on numbers in the letters to Goldbach that fail (pp. 59–631)

Leonhard Euler and Christian Goldbach, letters, in P. H. Fuss (ed.), « Correspondance mathématique
et physique de quelques célèbres géomètres du XVIIIème siècle » 1 (1843).

**What the pages state.** Pp. 59–60: for the primes `n` below `100`, `2ⁿ − 1` is prime except for
`n = 11`, `23`, `83`. Pp. 146–147: every prime `20n + 1`, `3`, `7`, `9` is of the form `5xx + yy`,
and every prime `24n + 1`, `5`, `7`, `11` of the form `6xx + yy`. P. 150: if a prime `4pn + s`
divides `pxx − yy`, every prime `±4np ± s^λ` is itself `pxx − yy` or `xx − pyy`. P. 312: there is no
reason to doubt that, when `emn − m − n` is a square, `e` or `e − 1` divides some `cc + 1`. P. 560:
all the whole `e` for which `2ee − ff + 2` is a square are in the formulas `e = f ± 1`, `5f ± 7`,
`29f ± 41`, … P. 587: the number of primes below `n` is `ln n`. P. 588: a list of the `a` up to
`1500` for which `aa + 1` is prime, and one for `a⁴ + 1`. P. 606: if `2aa + p` is in one way only
twice a square and a prime, then `2bb + p` is so in more than one way. P. 631: hardly any
three numbers smaller than `252782198228`, `1633780814400`, `3474741058973` have a sum, a sum of
products by pairs and a product that are all squares.

**What this file proves.** Each fails. Twelve more primes `n` below `100` make `2ⁿ − 1` composite,
each with a divisor (`mersenne`). The primes `7`, `23`, `43`, `47` and `5`, `11`, `29`, `53` are not
of the forms of p. 146 (`five_xx`, `six_xx`), and `3`, which divides `10 − 1`, is
neither `10xx − yy` nor `xx − 10yy` (`ten_xx`). `9·3·2 − 3 − 2 = 7²`, and neither `9` nor `8`
divides a number `cc + 1` (`converse`). For `f = 11`, `e = 8` gives `9`, and no formula of the
series gives `8` (`not_in_series`). There are `168` primes below `1000`, and `ln 1000 < 7`
(`primes_below`). In the lists `844` and `1234` are wrong, `1080` and `28` are missing (`lists`).
Both `137` and `785 = 2·18² + 137` are in one way only (`one_way`). The numbers `45`, `64`, `180`
satisfy the conditions of p. 631 (`three_numbers`).

**Two more.** P. 371: a sum of sines (`page_371`). P. 632: an equation of Riccati (`page_632`).

**The right list.** For the primes `n` below `100`, `2ⁿ − 1` is prime for `n = 2`, `3`, `5`, `7`,
`13`, `17`, `19`, `31`, `61`, `89` and for no other (`mersenne_iff`), by the test of Lucas and
Lehmer.
-/

namespace Euler.E788

/-- **pp. 59–60**: twelve primes `n` below `100` which the letter does not except, and a divisor of
`2ⁿ − 1` for each. -/
@[euler "E788, 59"]
theorem mersenne : ∀ x ∈ [(29, 233), (37, 223), (41, 13367), (43, 431), (47, 2351), (53, 6361),
    (59, 179951), (67, 193707721), (71, 228479), (73, 439), (79, 2687), (97, 11447)],
    x.1.Prime ∧ x.1 < 100 ∧ ¬ (2 ^ x.1 - 1).Prime := by
  have key : ∀ n d : ℕ, d ∣ 2 ^ n - 1 → 1 < d → d < 2 ^ n - 1 → ¬ (2 ^ n - 1).Prime :=
    fun n d h h1 h2 => Nat.not_prime_of_dvd_of_lt h h1 h2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num, key 29 233 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 37 223 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 41 13367 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 43 431 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 47 2351 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 53 6361 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 59 179951 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 67 193707721 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 71 228479 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 73 439 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 79 2687 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨by norm_num, by norm_num, key 97 11447 (by norm_num) (by norm_num) (by norm_num)⟩

/-- **pp. 59–60**, put right: all the primes `n` below `100` for which `2ⁿ − 1` is prime. -/
@[euler "E788, 59–60"]
theorem mersenne_iff {n : ℕ} (hn : n.Prime) (h : n < 100) : (2 ^ n - 1).Prime ↔
    n ∈ [2, 3, 5, 7, 13, 17, 19, 31, 61, 89] := by
  have key : ∀ n d : ℕ, d ∣ 2 ^ n - 1 → 1 < d → d < 2 ^ n - 1 → ¬ (2 ^ n - 1).Prime :=
    fun n d h h1 h2 => Nat.not_prime_of_dvd_of_lt h h1 h2
  constructor
  · intro hp
    by_contra hl
    have hx := fun d ↦ mersenne (n, d)
    have h11 := key 11 23 (by norm_num) (by norm_num) (by norm_num)
    have h23 := key 23 47 (by norm_num) (by norm_num) (by norm_num)
    have h83 := key 83 167 (by norm_num) (by norm_num) (by norm_num)
    interval_cases n <;> first
      | exact h11 hp
      | exact h23 hp
      | exact h83 hp
      | exact hl (by decide)
      | exact (hx 233 (by decide)).2.2 hp
      | exact (hx 223 (by decide)).2.2 hp
      | exact (hx 13367 (by decide)).2.2 hp
      | exact (hx 431 (by decide)).2.2 hp
      | exact (hx 2351 (by decide)).2.2 hp
      | exact (hx 6361 (by decide)).2.2 hp
      | exact (hx 179951 (by decide)).2.2 hp
      | exact (hx 193707721 (by decide)).2.2 hp
      | exact (hx 228479 (by decide)).2.2 hp
      | exact (hx 439 (by decide)).2.2 hp
      | exact (hx 2687 (by decide)).2.2 hp
      | exact (hx 11447 (by decide)).2.2 hp
      | exact absurd hn (by norm_num)
  · have m : ∀ p, 1 < p → LucasLehmer.LucasLehmerTest p → (2 ^ p - 1).Prime :=
      fun p h1 h2 ↦ lucas_lehmer_sufficiency p h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · norm_num
    all_goals exact m _ (by norm_num) (by norm_num)

/-- **p. 146, IV**: primes `20n + 3` and `20n + 7` that are not `5xx + yy`. -/
@[euler "E788, 146"]
theorem five_xx : ∀ p ∈ [7, 23, 43, 47], p.Prime ∧ (p % 20 = 3 ∨ p % 20 = 7) ∧
    ∀ x y : ℕ, 5 * x ^ 2 + y ^ 2 ≠ p := by
  intro p hp
  refine ⟨?_, ?_, fun x y h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  · revert p; decide
  · have hp' : p % 5 = 2 ∨ p % 5 = 3 := by clear h; revert p; decide
    have h1 : (5 * x ^ 2 + y ^ 2) % 5 = (y % 5) ^ 2 % 5 := by
      rw [Nat.mul_add_mod, Nat.pow_mod]
    have h2 : ∀ r < 5, r ^ 2 % 5 ≠ 2 ∧ r ^ 2 % 5 ≠ 3 := by decide
    have := h2 (y % 5) (Nat.mod_lt _ (by norm_num))
    omega

/-- **p. 147, V**: primes `24n + 5` and `24n + 11` that are not `6xx + yy`. -/
@[euler "E788, 147"]
theorem six_xx : ∀ p ∈ [5, 11, 29, 53], p.Prime ∧ (p % 24 = 5 ∨ p % 24 = 11) ∧
    ∀ x y : ℕ, 6 * x ^ 2 + y ^ 2 ≠ p := by
  intro p hp
  refine ⟨?_, ?_, fun x y h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  · revert p; decide
  · have hp' : p % 6 = 5 := by clear h; revert p; decide
    have h1 : (6 * x ^ 2 + y ^ 2) % 6 = (y % 6) ^ 2 % 6 := by
      rw [Nat.mul_add_mod, Nat.pow_mod]
    have h2 : ∀ r < 6, r ^ 2 % 6 ≠ 5 := by decide
    have := h2 (y % 6) (Nat.mod_lt _ (by norm_num))
    omega

/-- **p. 150**: the prime `3` divides `10·1² − 1²`, but it is not `10xx − yy` nor `xx − 10yy`. -/
@[euler "E788, 150"]
theorem ten_xx : (3 : ℤ) ∣ 10 * 1 ^ 2 - 1 ^ 2 ∧ ∀ x y : ℤ, 10 * x ^ 2 - y ^ 2 ≠ 3 ∧
    x ^ 2 - 10 * y ^ 2 ≠ 3 := by
  refine ⟨by norm_num, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h' : 10 * (x : ZMod 5) ^ 2 - (y : ZMod 5) ^ 2 = 3 := by exact_mod_cast congrArg _ h
    revert h'
    generalize (x : ZMod 5) = a
    generalize (y : ZMod 5) = b
    decide +revert
  · have h' : (x : ZMod 5) ^ 2 - 10 * (y : ZMod 5) ^ 2 = 3 := by exact_mod_cast congrArg _ h
    revert h'
    generalize (x : ZMod 5) = a
    generalize (y : ZMod 5) = b
    decide +revert

/-- **p. 312**: `e = 9`, `m = 3`, `n = 2` make a square, and neither `9` nor `8` divides a number
`cc + 1`. -/
@[euler "E788, 312"]
theorem converse : 9 * 3 * 2 - 3 - 2 = 7 ^ 2 ∧ ∀ c : ℕ, ¬ 9 ∣ c ^ 2 + 1 ∧ ¬ 8 ∣ c ^ 2 + 1 := by
  refine ⟨by norm_num, fun c => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := Nat.pow_mod c 2 9
    have h2 : ∀ r < 9, r ^ 2 % 9 ≠ 8 := by decide
    have := h2 (c % 9) (Nat.mod_lt _ (by norm_num))
    omega
  · have h1 := Nat.pow_mod c 2 8
    have h2 : ∀ r < 8, r ^ 2 % 8 ≠ 7 := by decide
    have := h2 (c % 8) (Nat.mod_lt _ (by norm_num))
    omega

/-- The numbers `M` and `m` of the formulas `e = Mf ± m` of p. 560: `1, 1`, then `5, 7`,
then `29, 41`, and so on. -/
def pair : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | k + 1 => (3 * (pair k).1 + 2 * (pair k).2, 4 * (pair k).1 + 3 * (pair k).2)

/-- **p. 560**: the pairs follow the law of progression of the letter, and begin as printed. -/
@[euler "E788, 560"]
theorem pair_law : [pair 0, pair 1, pair 2, pair 3, pair 4, pair 5] =
      [(1, 1), (5, 7), (29, 41), (169, 239), (985, 1393), (5741, 8119)] ∧
    ∀ k, (pair (k + 2)).1 = 6 * (pair (k + 1)).1 - (pair k).1 ∧
      (pair (k + 2)).2 = 6 * (pair (k + 1)).2 - (pair k).2 := by
  refine ⟨by decide, fun k => ?_⟩
  simp only [pair]
  omega

/-- **p. 560**: for `f = 11`, `e = 8` makes `2ee − ff + 2` a square, but no formula gives `8`. -/
@[euler "E788, 560"]
theorem not_in_series : (2 * 8 ^ 2 - 11 ^ 2 + 2 : ℤ) = 3 ^ 2 ∧
    ∀ k, (pair k).1 * 11 + (pair k).2 ≠ 8 ∧ (pair k).1 * 11 - (pair k).2 ≠ 8 := by
  refine ⟨by norm_num, fun k => ?_⟩
  have h : 1 ≤ (pair k).1 ∧ 0 ≤ (pair k).2 ∧ (pair k).2 ≤ 2 * (pair k).1 := by
    induction k with
    | zero => decide
    | succ k ih => simp only [pair]; omega
  omega

theorem prime_iff_trial {m : ℕ} (hm : m < 1024) : m.Prime ↔ Trial m :=
  ⟨fun h => ⟨h.two_le, fun _ _ h2 hd h0 =>
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h0) h2 hd h⟩, prime_of_trial hm⟩

/-- **p. 587**: there are `168` primes below `1000`, and `ln 1000 < 7`; their number is even above
the square root of `1000`. -/
@[euler "E788, 587"]
theorem primes_below : Nat.primeCounting' 1000 = 168 ∧ Real.log 1000 < 7 ∧ 1000 < 168 ^ 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Nat.primeCounting', Nat.count_eq_card_filter_range,
      Finset.filter_congr fun m hm => prime_iff_trial (by have := Finset.mem_range.1 hm; omega)]
    decide +kernel
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h7]
  calc (1000 : ℝ) < 2.7 ^ 7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := by gcongr; linarith

/-- **p. 588**: `844² + 1` and `1234² + 1` are not primes, `1080² + 1` and `28⁴ + 1` are. -/
@[euler "E788, 588"]
theorem lists : ¬ (844 ^ 2 + 1).Prime ∧ ¬ (1234 ^ 2 + 1).Prime ∧ (1080 ^ 2 + 1).Prime ∧
    (28 ^ 4 + 1).Prime := by
  norm_num

/-- **p. 606**: `137 = 2·0² + 137` and `785 = 2·18² + 137` in this way only. -/
@[euler "E788, 606"]
theorem one_way : (137 : ℕ).Prime ∧ (∀ a q : ℕ, q.Prime → 137 = 2 * a ^ 2 + q → a = 0) ∧
    785 = 2 * 18 ^ 2 + 137 ∧ ∀ a q : ℕ, q.Prime → 785 = 2 * a ^ 2 + q → a = 18 := by
  refine ⟨by norm_num, fun a q hq h => ?_, by norm_num, fun a q hq h => ?_⟩
  · have ha : a < 9 := by nlinarith
    have key : ∀ b < 9, b ≠ 0 → ∃ d < 40, 2 ≤ d ∧ d < 137 - 2 * b ^ 2 ∧
        (137 - 2 * b ^ 2) % d = 0 := by decide
    by_contra hne
    obtain ⟨d, -, h2, hd, h0⟩ := key a ha hne
    obtain rfl : q = 137 - 2 * a ^ 2 := by omega
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h0) h2 hd hq
  · have ha : a < 20 := by nlinarith
    have key : ∀ b < 20, b ≠ 18 → ∃ d < 40, 2 ≤ d ∧ d < 785 - 2 * b ^ 2 ∧
        (785 - 2 * b ^ 2) % d = 0 := by decide
    by_contra hne
    obtain ⟨d, -, h2, hd, h0⟩ := key a ha hne
    obtain rfl : q = 785 - 2 * a ^ 2 := by omega
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h0) h2 hd hq

/-- **p. 631**: `45`, `64` and `180` have a sum, a sum of products by pairs and a product that are
all squares, and are less than the least of Euler's three numbers. -/
@[euler "E788, 631"]
theorem three_numbers : 45 + 64 + 180 = 17 ^ 2 ∧ 45 * 64 + 45 * 180 + 64 * 180 = 150 ^ 2 ∧
    45 * 64 * 180 = 720 ^ 2 ∧ 180 < 252782198228 := by
  norm_num

/-- **p. 371**: the arc `s` being taken at will, a right angle is said to be
`½s + sin s + ½ sin 2s + ⅓ sin 3s + …`. For a whole turn all the sines are `0`, and the sum is two
right angles. -/
@[euler "E788, 371"]
theorem page_371 : (∀ n : ℕ, Real.sin (n * (2 * Real.pi)) / n = 0) ∧
    2 * Real.pi / 2 ≠ Real.pi / 2 := by
  refine ⟨fun n ↦ ?_, fun h ↦ by linarith [Real.pi_pos]⟩
  rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, zero_div]

/-- **p. 632**, corrected: a solution of `dy + yydx = 15dx/(1 − xx)²`. -/
@[euler "E788, 632"]
theorem page_632 {x : ℝ} (hx : 1 - x ^ 2 ≠ 0) :
    let y : ℝ → ℝ := fun x ↦ (15 * x + 10 * x ^ 3 - x ^ 5) / ((1 - x ^ 2) * (1 + 6 * x ^ 2 + x ^ 4))
    HasDerivAt y (15 / (1 - x ^ 2) ^ 2 - y x ^ 2) x := by
  intro y
  have h6 : 1 + 6 * x ^ 2 + x ^ 4 ≠ 0 := by positivity
  have hn : HasDerivAt (fun x : ℝ ↦ 15 * x + 10 * x ^ 3 - x ^ 5)
      (15 + 30 * x ^ 2 - 5 * x ^ 4) x := by
    refine ((((hasDerivAt_id' x).const_mul 15).add ((hasDerivAt_pow 3 x).const_mul 10)).sub
      (hasDerivAt_pow 5 x)).congr_deriv ?_
    norm_num
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) * (1 + 6 * x ^ 2 + x ^ 4))
      (10 * x - 20 * x ^ 3 - 6 * x ^ 5) x := by
    refine (((hasDerivAt_pow 2 x).const_sub 1).mul ((((hasDerivAt_pow 2 x).const_mul 6).const_add
      1).add (hasDerivAt_pow 4 x))).congr_deriv ?_
    simp only [Pi.add_apply]
    norm_num
    ring
  refine (hn.div hd (mul_ne_zero hx h6)).congr_deriv ?_
  simp only [y]
  field_simp
  ring

/-- **p. 632**: the solution of the page fails at the terms with `xx`. With `y = 15x + cx³ + …` the
equation needs `3c + 225 = 30`, so `c = −65`. The numerator `15x + 10x³`, divided by
`(1 − xx)(1 + 6xx + …)`, gives it; the page has `15x + 14x³`, and so `−61`. -/
@[euler "E788, 632"]
theorem page_632_false : (3 * -65 + 15 ^ 2 = (15 * 2 : ℤ)) ∧ (10 - 15 * (6 - 1) = (-65 : ℤ)) ∧
    (14 - 15 * (6 - 1) = (-61 : ℤ)) := by
  norm_num

end Euler.E788
