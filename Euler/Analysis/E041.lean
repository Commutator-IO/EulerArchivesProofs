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
# Euler, E41: on the sums of series of reciprocals (pp. 123–134)

Leonhard Euler, « De summis serierum reciprocarum », Commentarii academiae scientiarum
Petropolitanae 7 (1740), pp. 123–134.

**What the pages state.** Euler treats the series of `sin s` as a polynomial of infinite degree
in `s` whose roots are the arcs with a given sine `y`, and reads sums of powers of the reciprocals
of the roots off its coefficients (Newton's identities, §. 8, and the recursion of §. 9). With `p`
the circumference of the circle of diameter `1`, i.e. `π`, and `q = p/2`: `1 + 1/4 + 1/9 + ⋯
= 1,6449340668482264364` and `√(6 · 1,6449…) = 3,141592653589793238` (§. 2, p. 124); for
`y = 1`, `1 − 1/3 + 1/5 − ⋯ = p/4`, Leibniz's series (§. 10, p. 128); `1 + 1/9 + 1/25 + ⋯ =
p²/8`, hence `1 + 1/4 + 1/9 + ⋯ = p²/6` (§. 11, pp. 128–129); the letters `R = 1/2`, `S = 1/3`,
`T = 5/24`, `V = 2/15`, `W = 61/720`, `X = 17/315`, `1 − 1/3³ + 1/5³ − ⋯ = p³/32`,
`1 + 1/3⁴ + 1/5⁴ + ⋯ = p⁴/96` and, by `16/15`, `1 + 1/2⁴ + 1/3⁴ + ⋯ = p⁴/90` (§. 12, p. 129);
`1 − 1/3⁵ + 1/5⁵ − ⋯ = 5p⁵/1536`, `1 + 1/3⁶ + ⋯ = p⁶/960`, `∑ 1/n⁶ = p⁶/945`,
`1 − 1/3⁷ + ⋯ = 61p⁷/184320`, `1 + 1/3⁸ + ⋯ = 17p⁸/161280`, `∑ 1/n⁸ = p⁸/9450` (§. 13,
pp. 129–130); for `y = 1/√2`, `p/(2√2) = 1 + 1/3 − 1/5 − 1/7 + 1/9 + 1/11 − ⋯` and again
`p²/8` (§. 14, pp. 130–131); for `y = √3/2`, `2p/(3√3) = 1 + 1/2 − 1/4 − 1/5 + 1/7 + 1/8 − ⋯`
and `4p²/27 = 1 + 1/4 + 1/16 + 1/25 + 1/49 + ⋯`, the squares prime to `3` (§. 15, p. 131);
for `y = 0`, the product `1 − s²/6 + s⁴/120 − ⋯ = (1 − s²/p²)(1 − s²/4p²)(1 − s²/9p²)⋯`
(§. 16, p. 132), i.e. `sin s = s ∏ (1 − s²/(k²p²))`; the letters `P = 1/6`, `Q = 1/90`, …,
`V = 691/(6825 · 93555)` of §. 17 (p. 132); the table of §. 18 (p. 133): the sums of `1/n²`,
`1/n⁴`, …, `1/n¹²` are `p²/6`, `p⁴/90`, `p⁶/945`, `p⁸/9450`, `p¹⁰/93555` and
`691 p¹²/(6825 · 93555)`, and `p² = 6P = 15Q/P = 21R/2Q = 10S/R = 99T/10S = 6825V/691T`; and
the seven expressions of `p` of §. 19 (pp. 133–134), `4` times Leibniz's series and the ratios
of consecutive sums over the odd numbers.

**What this file proves.** Each of these values but the two first-power series of §§. 14–15,
derived from Mathlib, which has the even zeta values and the sine series of the Bernoulli
polynomials (`Real.tendsto_sum_pi_div_four`, `hasSum_zeta_two`, `hasSum_zeta_four`,
`hasSum_zeta_nat`, `hasSum_L_function_mod_four_eval_three`, `hasSum_one_div_nat_pow_mul_sin`,
`Real.tendsto_euler_sin_prod`, `Real.pi_gt_d20`): the even values from `hasSum_zeta_nat` and the
Bernoulli numbers `B₆ = 1/42`, `B₈ = −1/30`, `B₁₀ = 5/66`, `B₁₂ = −691/2730`, computed here from
their recursion; the sums over the odd numbers of the even powers by removing the even terms
(`hasSum_odd`), those of the odd powers `5` and `7` from the sine series at `1/4`, with
`B₅(1/4) = −25/1024` and `B₇(1/4) = 427/16384` computed here; the letters of §§. 12 and 17 by
`norm_num` on Euler's recursions. The sums are put in Euler's form, from `n = 1` (Mathlib's start
at `n = 0`, where the term is `1/0 = 0`) and over the odd numbers with `k ↦ 2k + 1`.

**Where they differ.** Euler's method (the factorisation of a power series by its roots, and
Newton's identities of §. 8) is not formalised; the file proves his values, not his derivation.
Leibniz's series converges only conditionally, so it is stated as the limit of its partial sums,
not as a `HasSum` (which in Mathlib means unconditional convergence and fails for it); so are the
two expressions of §. 19 in which it stands; the other series converge absolutely. The product is
likewise the limit of the partial products. Left out: the two first-power series of §§. 14–15,
`π/(2√2)` and `2π/(3√3)`, conditionally convergent like Leibniz's; Mathlib has no sum of
`χ(n)/n` for these characters, and the route through the partial fractions of `1/sin` (from
Mathlib's `cot_series_rep`, over `ℂ`) and the reordering into Euler's order is longer work. Every
value Euler gives is right; the misprints of the page are not his values: the sixth expression of
§. 19 prints `1/3⁵` for `1/3⁶` in its numerator (proved with `1/3⁶`), and the letter `S` of §. 8
is printed with `+4δ` for `−4δ` (here `δ = 0`). In §. 12 the letters `R`, …, `W` come from the
recursion of §. 9 at `y = 1`; `X = 17/315` from the next step of the same law, which Euler does
not print.
-/

namespace Euler.E041

open Real Filter Topology

/-- Shift a sum to start at `n = 1` when its term at `n = 0` vanishes. -/
theorem hasSum_succ {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (h0 : f 0 = 0) :
    HasSum (fun n ↦ f (n + 1)) a := by
  have := (hasSum_nat_add_iff' 1).mpr hf
  simpa [h0] using this

/-! ### Bernoulli numbers -/

theorem bernoulli'_five' : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨2, by norm_num⟩ (by norm_num)

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, bernoulli'_five']

theorem bernoulli'_seven : bernoulli' 7 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨3, by norm_num⟩ (by norm_num)

theorem bernoulli'_eight : bernoulli' 8 = -1 / 30 := by
  have c2 : Nat.choose 8 2 = 28 := by decide
  have c4 : Nat.choose 8 4 = 70 := by decide
  have c6 : Nat.choose 8 6 = 28 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, bernoulli'_five', bernoulli'_six,
    bernoulli'_seven]

theorem bernoulli'_nine : bernoulli' 9 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨4, by norm_num⟩ (by norm_num)

theorem bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  have c2 : Nat.choose 10 2 = 45 := by decide
  have c4 : Nat.choose 10 4 = 210 := by decide
  have c6 : Nat.choose 10 6 = 210 := by decide
  have c8 : Nat.choose 10 8 = 45 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, bernoulli'_five', bernoulli'_six,
    bernoulli'_seven, bernoulli'_eight, bernoulli'_nine]

theorem bernoulli'_eleven : bernoulli' 11 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨5, by norm_num⟩ (by norm_num)

theorem bernoulli'_twelve : bernoulli' 12 = -691 / 2730 := by
  have c2 : Nat.choose 12 2 = 66 := by decide
  have c4 : Nat.choose 12 4 = 495 := by decide
  have c6 : Nat.choose 12 6 = 924 := by decide
  have c8 : Nat.choose 12 8 = 495 := by decide
  have c10 : Nat.choose 12 10 = 66 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, bernoulli'_five', bernoulli'_six,
    bernoulli'_seven, bernoulli'_eight, bernoulli'_nine, bernoulli'_ten, bernoulli'_eleven]

/-! ### `ζ(2k)` in Mathlib's form, for `k = 3, …, 6` -/

theorem hasSum_zeta_six : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 6) (π ^ 6 / 945) := by
  convert hasSum_zeta_nat (by norm_num : (3 : ℕ) ≠ 0) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_six]
  · simp [Nat.factorial]
    ring
  · decide

theorem hasSum_zeta_eight : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 8) (π ^ 8 / 9450) := by
  convert hasSum_zeta_nat (by norm_num : (4 : ℕ) ≠ 0) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_eight]
  · simp [Nat.factorial]
    ring
  · decide

theorem hasSum_zeta_ten : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 10) (π ^ 10 / 93555) := by
  convert hasSum_zeta_nat (by norm_num : (5 : ℕ) ≠ 0) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_ten]
  · simp [Nat.factorial]
    ring
  · decide

theorem hasSum_zeta_twelve :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 12) (691 * π ^ 12 / (6825 * 93555)) := by
  convert hasSum_zeta_nat (by norm_num : (6 : ℕ) ≠ 0) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_twelve]
  · simp [Nat.factorial]
    ring
  · decide

/-! ### Euler's sums -/

/-- **§. 10, p. 128** (Leibniz): `1 − 1/3 + 1/5 − 1/7 + ⋯ = π/4`, as the limit of the partial
sums (the series converges only conditionally). -/
@[euler "E41, 128"]
theorem leibniz :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * i + 1)) atTop (𝓝 (π / 4)) :=
  Real.tendsto_sum_pi_div_four

/-- **§. 11, p. 129**: `1 + 1/4 + 1/9 + 1/16 + ⋯ = π²/6`. -/
@[euler "E41, 129"]
theorem sum_inv_sq : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) hasSum_zeta_two (by simp)

/-- **§. 12, p. 129**: `1 − 1/3³ + 1/5³ − 1/7³ + ⋯ = π³/32`. -/
@[euler "E41, 129"]
theorem sum_alternating_inv_odd_cube :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * k + 1) ^ 3) (π ^ 3 / 32) := by
  have hg : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by
    have : 2 * a + 1 = 2 * b + 1 := hab
    omega
  have hz : ∀ x ∉ Set.range (fun k : ℕ ↦ 2 * k + 1),
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3 * Real.sin (π * n / 2)) x = 0 := by
    intro x hx
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' x
    · subst hm
      have e : π * ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) * π := by push_cast; ring
      dsimp only
      rw [e, Real.sin_nat_mul_pi, mul_zero]
    · exact (hx ⟨m, hm.symm⟩).elim
  have h := (hg.hasSum_iff hz).mpr hasSum_L_function_mod_four_eval_three
  convert h using 1
  funext k
  simp only [Function.comp_apply]
  have e : π * ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) * π + π / 2 := by push_cast; ring
  rw [e, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  push_cast
  ring

/-- **§. 12, p. 129**: `1 + 1/2⁴ + 1/3⁴ + ⋯ = π⁴/90`. -/
@[euler "E41, 129"]
theorem sum_inv_pow_four : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 4) (π ^ 4 / 90) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) hasSum_zeta_four (by simp)

/-- **§. 13, p. 130**: `1 + 1/2⁶ + 1/3⁶ + ⋯ = π⁶/945`. -/
@[euler "E41, 130"]
theorem sum_inv_pow_six : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 6) (π ^ 6 / 945) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 6) hasSum_zeta_six (by simp)

/-- **§. 13, p. 130**: `1 + 1/2⁸ + 1/3⁸ + ⋯ = π⁸/9450`. -/
@[euler "E41, 130"]
theorem sum_inv_pow_eight : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 8) (π ^ 8 / 9450) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 8) hasSum_zeta_eight (by simp)

/-- **§. 18, p. 133**: `1 + 1/2¹⁰ + 1/3¹⁰ + ⋯ = π¹⁰/93555`. -/
@[euler "E41, 133"]
theorem sum_inv_pow_ten : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 10) (π ^ 10 / 93555) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 10) hasSum_zeta_ten (by simp)

/-- **§. 18, p. 133**: `1 + 1/2¹² + 1/3¹² + ⋯ = 691 π¹²/(6825 · 93555)`. -/
@[euler "E41, 133"]
theorem sum_inv_pow_twelve :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 12) (691 * π ^ 12 / (6825 * 93555)) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 12) hasSum_zeta_twelve (by simp)

/-! ### Odd sums of the zeta and sine series -/

/-- The sum over the odd numbers of `1/n^m` is `(1 − 1/2^m)` times the sum over all: the even
terms are `1/2^m` times the whole series. -/
theorem hasSum_odd {m : ℕ} {z : ℝ} (hz : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ m) z) :
    HasSum (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ m) (z - z / 2 ^ m) := by
  have he : HasSum (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ) ^ m) (z / 2 ^ m) := by
    convert hz.div_const (2 ^ m) using 1
    funext k
    push_cast
    rw [mul_pow, div_div, mul_comm ((k : ℝ) ^ m)]
  have hs : Summable (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ m) :=
    hz.summable.comp_injective (i := fun k : ℕ ↦ 2 * k + 1) fun x y hxy ↦ by
      have : 2 * x + 1 = 2 * y + 1 := hxy
      omega
  have h := HasSum.even_add_odd (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ m) he hs.hasSum
  have e : (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ m) =
      fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ m := by
    funext k
    simp
  rw [e]
  convert hs.hasSum using 1
  linear_combination hz.unique h

/-- From the sine series `∑ sin(πn/2)/n^m` to Euler's alternating sum over the odd numbers. -/
theorem hasSum_alternating_odd {m : ℕ} {a : ℝ}
    (h : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ m * Real.sin (π * n / 2)) a) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * k + 1) ^ m) a := by
  have hg : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun x y hxy ↦ by
    have : 2 * x + 1 = 2 * y + 1 := hxy
    omega
  have hz : ∀ x ∉ Set.range (fun k : ℕ ↦ 2 * k + 1),
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ m * Real.sin (π * n / 2)) x = 0 := by
    intro x hx
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' x
    · subst hj
      have e : π * ((2 * j : ℕ) : ℝ) / 2 = (j : ℝ) * π := by push_cast; ring
      dsimp only
      rw [e, Real.sin_nat_mul_pi, mul_zero]
    · exact (hx ⟨j, hj.symm⟩).elim
  have h' := (hg.hasSum_iff hz).mpr h
  convert h' using 1
  funext k
  simp only [Function.comp_apply]
  have e : π * ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) * π + π / 2 := by push_cast; ring
  rw [e, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  push_cast
  ring

/-- `B₅(1/4) = −25/1024`. -/
theorem bernoulli_five_eval_one_quarter :
    (Polynomial.bernoulli 5).eval (1 / 4 : ℚ) = -25 / 1024 := by
  have c2 : Nat.choose 5 2 = 10 := by decide
  have c3 : Nat.choose 5 3 = 10 := by decide
  have c4 : Nat.choose 5 4 = 5 := by decide
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five, c2, c3, c4]
  norm_num

/-- `B₇(1/4) = 427/16384`. -/
theorem bernoulli_seven_eval_one_quarter :
    (Polynomial.bernoulli 7).eval (1 / 4 : ℚ) = 427 / 16384 := by
  have b7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, by norm_num⟩ (by norm_num)
  have c2 : Nat.choose 7 2 = 21 := by decide
  have c3 : Nat.choose 7 3 = 35 := by decide
  have c4 : Nat.choose 7 4 = 35 := by decide
  have c5 : Nat.choose 7 5 = 21 := by decide
  have c6 : Nat.choose 7 6 = 7 := by decide
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five, bernoulli_six, b7, c2, c3, c4,
    c5, c6]
  norm_num

/-- `∑ sin(πn/2)/n⁵ = 5π⁵/1536`, from Mathlib's Fourier series of `B₅` at `1/4`. -/
theorem hasSum_sin_five :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 5 * Real.sin (π * n / 2)) (5 * π ^ 5 / 1536) := by
  apply congr(HasSum $(?_) $(?_)).to_iff.mp <|
    hasSum_one_div_nat_pow_mul_sin two_ne_zero (?_ : 1 / 4 ∈ Set.Icc (0 : ℝ) 1)
  · ext1 n
    ring_nf
  · have : (1 / 4 : ℝ) = (algebraMap ℚ ℝ) (1 / 4 : ℚ) := by simp
    rw [this, mul_pow, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      (by decide : 2 * 2 + 1 = 5), bernoulli_five_eval_one_quarter, eq_ratCast,
      show Nat.factorial 5 = 120 from rfl]
    push_cast
    ring
  · rw [Set.mem_Icc]
    constructor <;> norm_num

/-- `∑ sin(πn/2)/n⁷ = 61π⁷/184320`, from Mathlib's Fourier series of `B₇` at `1/4`. -/
theorem hasSum_sin_seven :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 7 * Real.sin (π * n / 2)) (61 * π ^ 7 / 184320) := by
  apply congr(HasSum $(?_) $(?_)).to_iff.mp <|
    hasSum_one_div_nat_pow_mul_sin three_ne_zero (?_ : 1 / 4 ∈ Set.Icc (0 : ℝ) 1)
  · ext1 n
    ring_nf
  · have : (1 / 4 : ℝ) = (algebraMap ℚ ℝ) (1 / 4 : ℚ) := by simp
    rw [this, mul_pow, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      (by decide : 2 * 3 + 1 = 7), bernoulli_seven_eval_one_quarter, eq_ratCast,
      show Nat.factorial 7 = 5040 from rfl]
    push_cast
    ring
  · rw [Set.mem_Icc]
    constructor <;> norm_num

/-! ### Pages 124–131: the numbers of §. 2 and the sums over the odd numbers -/

/-- **§. 2, p. 124**: `1 + 1/4 + 1/9 + ⋯ = π²/6 = 1,6449340668482264364…` and
`π = √(6 · 1,6449…) = 3,141592653589793238…`, both to the last figure printed. -/
@[euler "E41, 124"]
theorem sum_inv_sq_digits :
    1.6449340668482264364 < π ^ 2 / 6 ∧ π ^ 2 / 6 < 1.6449340668482264365 ∧
      3.141592653589793238 < π ∧ π < 3.141592653589793239 := by
  have l := Real.pi_gt_d20
  have u := Real.pi_lt_d20
  refine ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos], by linarith, by linarith⟩

/-- **§. 11, pp. 128–129**, again in **§. 14, pp. 130–131**: `1 + 1/9 + 1/25 + 1/49 + ⋯ = π²/8`
(`= q²/2`, with `q = π/2`). -/
@[euler "E41, 128–129", euler "E41, 130–131"]
theorem sum_inv_odd_sq : HasSum (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ 2) (π ^ 2 / 8) := by
  convert hasSum_odd hasSum_zeta_two using 1
  ring

/-- **§. 11, p. 129**: the sum of `1/n²` is that over the odd numbers with its third part. -/
@[euler "E41, 129"]
theorem tsum_inv_sq_eq_odd :
    ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2 =
      (∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ 2) + (∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ 2) / 3 := by
  rw [sum_inv_sq.tsum_eq, sum_inv_odd_sq.tsum_eq]
  ring

/-- **§. 12, p. 129**: `1 + 1/3⁴ + 1/5⁴ + ⋯ = π⁴/96` (`= q⁴/6`). -/
@[euler "E41, 129"]
theorem sum_inv_odd_pow_four : HasSum (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ 4) (π ^ 4 / 96) := by
  convert hasSum_odd hasSum_zeta_four using 1
  ring

/-- **§. 12, p. 129**: `16/15` times the sum over the odd fourth powers is `1 + 1/2⁴ + 1/3⁴ + ⋯`.
-/
@[euler "E41, 129"]
theorem tsum_inv_pow_four_eq_odd :
    16 / 15 * ∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ 4 = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 4 := by
  rw [sum_inv_pow_four.tsum_eq, sum_inv_odd_pow_four.tsum_eq]
  ring

/-- **§. 13, p. 129**: `1 − 1/3⁵ + 1/5⁵ − 1/7⁵ + ⋯ = 5π⁵/1536` (`= 5q⁵/48`). -/
@[euler "E41, 129"]
theorem sum_alternating_inv_odd_pow_five :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * k + 1) ^ 5) (5 * π ^ 5 / 1536) :=
  hasSum_alternating_odd hasSum_sin_five

/-- **§. 13, pp. 129–130**: `1 + 1/3⁶ + 1/5⁶ + ⋯ = π⁶/960` (`= q⁶/15`). -/
@[euler "E41, 129–130"]
theorem sum_inv_odd_pow_six : HasSum (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ 6) (π ^ 6 / 960) := by
  convert hasSum_odd hasSum_zeta_six using 1
  ring

/-- **§. 13, p. 130**: from the odd sixth powers, `1 + 1/2⁶ + 1/3⁶ + ⋯ = 64/63` times their sum.
-/
@[euler "E41, 130"]
theorem tsum_inv_pow_six_eq_odd :
    64 / 63 * ∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ 6 = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 6 := by
  rw [sum_inv_pow_six.tsum_eq, sum_inv_odd_pow_six.tsum_eq]
  ring

/-- **§. 13, p. 130**: `1 − 1/3⁷ + 1/5⁷ − 1/7⁷ + ⋯ = 61π⁷/184320` (`= 61q⁷/1440`). -/
@[euler "E41, 130"]
theorem sum_alternating_inv_odd_pow_seven :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * k + 1) ^ 7) (61 * π ^ 7 / 184320) :=
  hasSum_alternating_odd hasSum_sin_seven

/-- **§. 13, p. 130**: `1 + 1/3⁸ + 1/5⁸ + ⋯ = 17π⁸/161280` (`= 17q⁸/630`). -/
@[euler "E41, 130"]
theorem sum_inv_odd_pow_eight :
    HasSum (fun k : ℕ ↦ 1 / (2 * k + 1 : ℝ) ^ 8) (17 * π ^ 8 / 161280) := by
  convert hasSum_odd hasSum_zeta_eight using 1
  ring

/-- **§. 13, p. 130**: whence `1 + 1/2⁸ + 1/3⁸ + ⋯`, `256/255` times the odd eighth powers. -/
@[euler "E41, 130"]
theorem tsum_inv_pow_eight_eq_odd :
    256 / 255 * ∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ 8 = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 8 := by
  rw [sum_inv_pow_eight.tsum_eq, sum_inv_odd_pow_eight.tsum_eq]
  ring

/-- **§. 12, p. 129** (and §. 13, p. 130): for `y = 1`, from `P = Q = 1`, the recursion of §. 9
gives `R = 1/2`, `S = 1/3`, `T = 5/24`, `V = 2/15`, `W = 61/720`, and the next step of its law
`X = 17/315`. Each letter `L_k` is `2/q^k` times the `k`-th sum over the odd numbers, with signs
alternating for `k` odd, `q = π/2`. -/
@[euler "E41, 129"]
theorem letters_sine_one :
    let P : ℚ := 1
    let Q : ℚ := 1
    let R := Q - 1 / 2
    let S := R - P / 6
    let T := S - Q / 6 + 1 / 24
    let V := T - R / 6 + P / 120
    let W := V - S / 6 + Q / 120 - 1 / 720
    let X := W - T / 6 + R / 120 - P / 5040
    R = 1 / 2 ∧ S = 1 / 3 ∧ T = 5 / 24 ∧ V = 2 / 15 ∧ W = 61 / 720 ∧ X = 17 / 315 := by
  norm_num

/-- **§. 15, p. 131**: `1 + 1/4 + 1/16 + 1/25 + 1/49 + 1/64 + ⋯ = 4π²/27`, the sum of `1/n²` over
the `n` not divisible by `3`: `π²/6 · (1 − 1/9)`. -/
@[euler "E41, 131"]
theorem sum_inv_sq_not_dvd_three :
    HasSum (fun n : ℕ ↦ if 3 ∣ n then 0 else 1 / (n : ℝ) ^ 2) (4 * π ^ 2 / 27) := by
  have hi : Function.Injective (fun k : ℕ ↦ 3 * k) := fun x y hxy ↦ by
    have : 3 * x = 3 * y := hxy
    omega
  have h3 : HasSum (fun n : ℕ ↦ if 3 ∣ n then 1 / (n : ℝ) ^ 2 else 0) (π ^ 2 / 6 / 9) := by
    refine (hi.hasSum_iff ?_).mp ?_
    · intro x hx
      have : ¬ 3 ∣ x := fun ⟨k, hk⟩ ↦ hx ⟨k, hk.symm⟩
      simp [this]
    · convert hasSum_zeta_two.div_const 9 using 1
      funext k
      simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte]
      push_cast
      ring
  convert hasSum_zeta_two.sub h3 using 1
  · funext n
    by_cases h : 3 ∣ n <;> simp [h]
  · ring


/-! ### The product of the sine -/

/-- **§. 16, p. 132**: `sin s = s (1 − s²/π²)(1 − s²/4π²)(1 − s²/9π²)⋯`, as the limit of the
partial products. -/
@[euler "E41, 132"]
theorem tendsto_sin_prod (s : ℝ) :
    Tendsto (fun n : ℕ ↦ s * ∏ j ∈ Finset.range n, (1 - s ^ 2 / ((j + 1) ^ 2 * π ^ 2))) atTop
      (𝓝 (Real.sin s)) := by
  have h := Real.tendsto_euler_sin_prod (s / π)
  have e : π * (s / π) = s := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self Real.pi_ne_zero, mul_one]
  rw [e] at h
  refine h.congr fun n ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [div_pow, div_div, mul_comm (π ^ 2)]

/-! ### Pages 132–134: the letters of §. 17, the ratios of §. 18 and the expressions of §. 19 -/

/-- **§. 17, p. 132**: from `α = 1/3!`, `β = 1/5!`, `γ = 1/7!`, … (the coefficients of
`1 − s²/3! + s⁴/5! − ⋯`), the rule of §. 8 gives `P = 1/6`, `Q = 1/90`, `R = 1/945`,
`S = 1/9450`, `T = 1/93555`, `V = 691/(6825 · 93555)`: the sums of the powers of
`1/π², 1/4π², 1/9π², …`. -/
@[euler "E41, 132"]
theorem letters_sine_zero :
    let α : ℚ := 1 / 6
    let β : ℚ := 1 / 120
    let γ : ℚ := 1 / 5040
    let δ : ℚ := 1 / 362880
    let ε : ℚ := 1 / 39916800
    let ζ : ℚ := 1 / 6227020800
    let P := α
    let Q := P * α - 2 * β
    let R := Q * α - P * β + 3 * γ
    let S := R * α - Q * β + P * γ - 4 * δ
    let T := S * α - R * β + Q * γ - P * δ + 5 * ε
    let V := T * α - S * β + R * γ - Q * δ + P * ε - 6 * ζ
    P = 1 / 6 ∧ Q = 1 / 90 ∧ R = 1 / 945 ∧ S = 1 / 9450 ∧ T = 1 / 93555 ∧
      V = 691 / (6825 * 93555) := by
  norm_num

/-- **§. 18, p. 133**: with `P, Q, R, S, T, V` the sums of `1/n²`, `1/n⁴`, …, `1/n¹²`,
`π² = 6P = 15Q/P = 21R/2Q = 10S/R = 99T/10S = 6825V/691T`. -/
@[euler "E41, 133"]
theorem pi_sq_eq_ratios :
    let P := ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2
    let Q := ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 4
    let R := ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 6
    let S := ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 8
    let T := ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 10
    let V := ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 12
    π ^ 2 = 6 * P ∧ π ^ 2 = 15 * Q / P ∧ π ^ 2 = 21 * R / (2 * Q) ∧ π ^ 2 = 10 * S / R ∧
      π ^ 2 = 99 * T / (10 * S) ∧ π ^ 2 = 6825 * V / (691 * T) := by
  intro P Q R S T V
  have hP : P = π ^ 2 / 6 := sum_inv_sq.tsum_eq
  have hQ : Q = π ^ 4 / 90 := sum_inv_pow_four.tsum_eq
  have hR : R = π ^ 6 / 945 := sum_inv_pow_six.tsum_eq
  have hS : S = π ^ 8 / 9450 := sum_inv_pow_eight.tsum_eq
  have hT : T = π ^ 10 / 93555 := sum_inv_pow_ten.tsum_eq
  have hV : V = 691 * π ^ 12 / (6825 * 93555) := sum_inv_pow_twelve.tsum_eq
  rw [hP, hQ, hR, hS, hT, hV]
  have := Real.pi_pos
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [eq_div_iff (by positivity)] <;> ring

/-- **§. 19, pp. 133–134**: `π` as `4` times Leibniz's series and as the ratios of consecutive
sums over the odd numbers: `π = 2 (∑ 1/(2k+1)²)/(∑ (−1)^k/(2k+1))`,
`4 (∑ (−1)^k/(2k+1)³)/(∑ 1/(2k+1)²)`, `3 (∑ 1/(2k+1)⁴)/(∑ (−1)^k/(2k+1)³)`,
`16/5 (∑ (−1)^k/(2k+1)⁵)/(∑ 1/(2k+1)⁴)`, `25/8 (∑ 1/(2k+1)⁶)/(∑ (−1)^k/(2k+1)⁵)` and
`192/61 (∑ (−1)^k/(2k+1)⁷)/(∑ 1/(2k+1)⁶)`. The two in which Leibniz's series stands are limits of
partial sums. -/
@[euler "E41, 133–134"]
theorem pi_eq_ratios :
    let L₂ := ∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ 2
    let L₃ := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 3
    let L₄ := ∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ 4
    let L₅ := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 5
    let L₆ := ∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ 6
    let L₇ := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 7
    Tendsto (fun N ↦ 4 * ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (2 * i + 1)) atTop (𝓝 π) ∧
      Tendsto (fun N ↦ 2 * L₂ / ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (2 * i + 1)) atTop
        (𝓝 π) ∧
      π = 4 * L₃ / L₂ ∧ π = 3 * L₄ / L₃ ∧ π = 16 / 5 * L₅ / L₄ ∧ π = 25 / 8 * L₆ / L₅ ∧
      π = 192 / 61 * L₇ / L₆ := by
  intro L₂ L₃ L₄ L₅ L₆ L₇
  have h₂ : L₂ = π ^ 2 / 8 := sum_inv_odd_sq.tsum_eq
  have h₃ : L₃ = π ^ 3 / 32 := sum_alternating_inv_odd_cube.tsum_eq
  have h₄ : L₄ = π ^ 4 / 96 := sum_inv_odd_pow_four.tsum_eq
  have h₅ : L₅ = 5 * π ^ 5 / 1536 := sum_alternating_inv_odd_pow_five.tsum_eq
  have h₆ : L₆ = π ^ 6 / 960 := sum_inv_odd_pow_six.tsum_eq
  have h₇ : L₇ = 61 * π ^ 7 / 184320 := sum_alternating_inv_odd_pow_seven.tsum_eq
  have := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · have h := leibniz.const_mul 4
    rwa [show 4 * (π / 4) = π by ring] at h
  · have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 2 * L₂) atTop (𝓝 (2 * L₂))).div
      leibniz (by positivity)
    rwa [show 2 * L₂ / (π / 4) = π by rw [h₂, div_eq_iff (by positivity)]; ring] at h
  · rw [h₂, h₃, h₄, h₅, h₆, h₇]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [eq_div_iff (by positivity)] <;> ring

end Euler.E041
