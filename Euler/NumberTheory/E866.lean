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
# Euler, E866: letter to d'Alembert, Berlin, 15 February 1748 (pp. 223–226)

Leonhard Euler, letter to Jean le Rond d'Alembert, Berlin, 15 February 1748, printed by Paul
Stäckel, « Ein Brief Eulers an d'Alembert », Bibliotheca Mathematica (3) 11 (1911), pp. 220–226
(the letter on pp. 223–226).

**What the pages state.** Page 224: in the lunar theory, the mean motion of the moon is to the
motion of the apogee as `LT²` to `6 LA·LB` for an elongated moon (two globes `A`, `B` on a bar
through the centre of gravity `L`, `T` the centre of the earth); the observed ratio `1 : 0,0084473`
less the solar theory's `1 : 0,0041045` leaves `0,0043428`, set equal to `6 LA·LB / LT²`; with
`LA = LB` and `LT = 60` earth radii, `LA = LB = 1¼` and `AB = 2½` radii, more than the diameter of
the earth, which is untenable. Page 224, on logarithms: `y = aˣ` has two values when `x = n/2`
with `n` odd (for `a = 2`, `x = 1/2`: `+√2` and `−√2`), but for `x = 1, 2, 3, 4, …` the values
`2, 4, 8, 16, …` and no negative one. Page 225:
`1 − x − x² + x⁵ + x⁷ − ⋯ = (1 − x)(1 − x²)(1 − x³)⋯`; with `∫n` the sum of the divisors of `n`
(`∫1 = 1`, `∫2 = 3`, …, the values `1, 3, 4, 7, 6, 12, 8, [15,] 13, 18`, the `15` supplied by
Stäckel), the rule
`∫n = ∫(n − 1) + ∫(n − 2) − ∫(n − 5) − ∫(n − 7) + ∫(n − 12) + ∫(n − 15) − ∫(n − 22) − ⋯`, where
1° the numbers `1, 2, 5, 7, 12, 15, 22, 26, 35, 40, …` have the differences `1 3 2 5 3 7 4 9 5`,
taken alternately; 2° only the terms with `n − k ≥ 0` are kept; 3° `∫0`, if it occurs, is
replaced by `n`. Page 226: `∫4 = ∫3 + ∫2 = 7`, `∫9 = ∫8 + ∫7 − ∫4 − ∫2 = 15 + 8 − 7 − 3 = 13`,
`∫15 = 24`, `∫35 = 48`, each as such a sum; and for `n` prime, `∫n = n + 1`.

**What this file proves.** The pentagonal number theorem, from Mathlib
(`PowerSeries.WithPiTopology.hasProd_one_sub_X_pow`, `hasProd_eulerFunction`): in `ℤ⟦X⟧` the
product `∏ (1 − Xⁿ⁺¹)` converges (coefficientwise) to the series whose terms, two by two, are
`(−1)ᵏ (X^(k(3k+1)/2) − X^((k+1)(3k+2)/2))`, and the same for a real `x` with `|x| < 1`; Euler's
first terms `1 − x − x² + x⁵ + ⋯ − x³⁵`; his exponents as the generalised pentagonal numbers
`k(3k ∓ 1)/2` and the two alternating differences, `k` and `2k + 1`, for every `k`. The values
`∫1, …, ∫10` (`σ₁`, `ArithmeticFunction.sigma 1`), `[15]` included. The rule with 2° and 3°, as
`eulerRHS`, holds for every `n` from `1` on (`sigma_eq_eulerRHS`), by the logarithmic derivative of
the product, which is Euler's own route in the « Demonstratio theorematis circa ordinem in summis
divisorum observatum » (1760), which Stäckel cites; here for the finite products, whose coefficients
are those of the infinite one from some point on. The four worked examples term by term; `σ₁(p) =
p + 1` for `p` prime. On p. 224: the subtraction `0,0084473 − 0,0041045`; the two real square
roots `±√2` of `2` and the positivity of `2ˣ` for integer `x`; the lunar equation (below).

**Where they differ.** The pentagonal number theorem, which Euler states without proof, is
Mathlib's. On p. 224 the printed value does not follow from the printed rule:
`6 LA² / 60² = 0,0043428` gives `LA² = 2,60568`, `LA` between `1,61` and `1,62`
(`lunar_solution`), not `1¼` (`lunar_five_fourths`: with `LA = 5/4` the left side is
`0,0026041…`); `AB = 2 LA` is then about `3,2` radii, not `2½`, but still more than the diameter
`2`, so Euler's conclusion stands. Euler's claim on `y = aˣ` for fractional `x` (two real values
exactly when the reduced denominator is even, the « conjugate points » under the axis) is not
formalised beyond the case `x = 1/2`.
-/

namespace Euler.E866

open PowerSeries PowerSeries.WithPiTopology Real Finset
open scoped ArithmeticFunction.sigma

/-! ### Page 224: the moon and the logarithms -/

/-- **p. 224**: the part of the motion of the apogee left unexplained by the solar theory,
`0,0084473 − 0,0041045 = 0,0043428`. -/
@[euler "E866, 224"]
theorem apogee_difference : (0.0084473 : ℝ) - 0.0041045 = 0.0043428 := by
  norm_num

/-- **p. 224**: Euler's value `LA = LB = 1¼` does not satisfy his rule
`6 LA·LB / LT² = 0,0043428` with `LT = 60`. -/
@[euler "E866, 224"]
theorem lunar_five_fourths : 6 * (5 / 4 : ℝ) * (5 / 4) / 60 ^ 2 ≠ 0.0043428 := by
  norm_num

/-- **p. 224**: the rule `6 LA² / 60² = 0,0043428` has a positive solution `LA`, and every
positive solution lies between `1,61` and `1,62`; the bar `AB = 2 LA` is then longer than the
diameter of the earth, `2` radii, as Euler concludes. -/
@[euler "E866, 224"]
theorem lunar_solution :
    (∃ LA : ℝ, 0 < LA ∧ 6 * LA ^ 2 / 60 ^ 2 = 0.0043428) ∧
      ∀ LA : ℝ, 0 < LA → 6 * LA ^ 2 / 60 ^ 2 = 0.0043428 →
        1.61 < LA ∧ LA < 1.62 ∧ 2 < 2 * LA := by
  refine ⟨⟨√2.60568, Real.sqrt_pos.mpr (by norm_num), ?_⟩, fun LA hpos h ↦ ?_⟩
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2.60568)]
    norm_num
  · have h2 : LA ^ 2 = 2.60568 := by
      norm_num at h
      linarith
    refine ⟨by nlinarith [hpos, h2], by nlinarith [hpos, h2], by nlinarith [hpos, h2]⟩

/-- **p. 224**: for `x = 1/2` and `a = 2`, `y = 2ˣ` has the two real values `+√2` and `−√2`:
they are the real numbers whose square is `2`. -/
@[euler "E866, 224"]
theorem two_square_roots (y : ℝ) : y ^ 2 = 2 ↔ y = √2 ∨ y = -√2 := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- **p. 224**: for `x = 1, 2, 3, 4`, `y = 2ˣ` is `2, 4, 8, 16`, and for every integer `x`, `2ˣ`
is positive: no negative value occurs. -/
@[euler "E866, 224"]
theorem two_zpow :
    ((2 : ℝ) ^ (1 : ℤ) = 2 ∧ (2 : ℝ) ^ (2 : ℤ) = 4 ∧ (2 : ℝ) ^ (3 : ℤ) = 8 ∧
      (2 : ℝ) ^ (4 : ℤ) = 16) ∧ ∀ x : ℤ, 0 < (2 : ℝ) ^ x :=
  ⟨by norm_num, fun x ↦ zpow_pos (by norm_num) x⟩

/-! ### Page 225: the pentagonal number theorem -/

/-- **p. 225**: `(1 − x)(1 − x²)(1 − x³)(1 − x⁴)⋯ = 1 − x − x² + x⁵ + x⁷ − ⋯` in `ℤ⟦X⟧`: the
product converges to `PowerSeries.pentagonalSeries`, which is the sum of
`(−1)ᵏ (X^(k(3k+1)/2) − X^((k+1)(3k+2)/2))`, `k ≥ 0` (`1 − X`, `−X² + X⁵`, `X⁷ − X¹²`, …).
Mathlib's pentagonal number theorem. -/
@[euler "E866, 225"]
theorem pentagonal_number_theorem :
    HasProd (fun n : ℕ ↦ (1 - X ^ (n + 1) : ℤ⟦X⟧)) (pentagonalSeries ℤ) ∧
      HasSum (fun k : ℕ ↦
        ((-1) ^ k * (X ^ pentagonal (-(k : ℤ)) - X ^ pentagonal ((k : ℤ) + 1)) : ℤ⟦X⟧))
        (pentagonalSeries ℤ) :=
  ⟨hasProd_one_sub_X_pow ℤ, hasSum_pow_pentagonal_sub_pentagonalSeries ℤ⟩

/-- **p. 225**: the same for a real `x` with `|x| < 1`: the product `∏ (1 − xⁿ⁺¹)` and the series
`1 − x − x² + x⁵ + x⁷ − ⋯` have the same value, `eulerFunction x`. -/
@[euler "E866, 225"]
theorem pentagonal_number_theorem_real {x : ℝ} (hx : |x| < 1) :
    HasProd (fun n : ℕ ↦ 1 - x ^ (n + 1)) (eulerFunction x) ∧
      HasSum (fun k : ℕ ↦ (-1) ^ k * (x ^ pentagonal (-(k : ℤ)) - x ^ pentagonal ((k : ℤ) + 1)))
        (eulerFunction x) := by
  have hx' : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  exact ⟨hasProd_eulerFunction hx', hasSum_eulerFunction_pentagonal_pair hx'⟩

/-- **p. 225**: the first five pairs of terms of the series are Euler's
`1 − x − x² + x⁵ + x⁷ − x¹² − x¹⁵ + x²² + x²⁶ − x³⁵`. -/
@[euler "E866, 225"]
theorem first_terms :
    ∑ k ∈ range 5,
        ((-1) ^ k * (X ^ pentagonal (-(k : ℤ)) - X ^ pentagonal ((k : ℤ) + 1)) : ℤ⟦X⟧) =
      1 - X - X ^ 2 + X ^ 5 + X ^ 7 - X ^ 12 - X ^ 15 + X ^ 22 + X ^ 26 - X ^ 35 := by
  simp [sum_range_succ, pentagonal_def]
  ring

/-- The generalised pentagonal number `k(3k − 1)/2`, as Mathlib's `pentagonal`, written out here
so that the kernel can compute it. -/
def pent (k : ℤ) : ℕ := (k * (3 * k - 1) / 2).toNat

theorem pentagonal_eq_pent (k : ℤ) : pentagonal k = pent k :=
  pentagonal_def k

/-- **p. 225** (1°): Euler's numbers `1, 2, 5, 7, 12, 15, 22, 26, 35, 40` are the generalised
pentagonal numbers `k(3k ∓ 1)/2` for `k = 1, −1, 2, −2, …, 5, −5`, and their differences are
`1 3 2 5 3 7 4 9 5`. -/
@[euler "E866, 225"]
theorem exponents :
    List.map pentagonal [1, -1, 2, -2, 3, -3, 4, -4, 5, -5] =
        [1, 2, 5, 7, 12, 15, 22, 26, 35, 40] ∧
      [2 - 1, 5 - 2, 7 - 5, 12 - 7, 15 - 12, 22 - 15, 26 - 22, 35 - 26, 40 - 35] =
        [1, 3, 2, 5, 3, 7, 4, 9, 5] := by
  rw [show pentagonal = pent from funext pentagonal_eq_pent]
  decide +kernel

/-- **p. 225** (1°): the differences taken alternately: from `k(3k − 1)/2` to `k(3k + 1)/2` the
step is `k` (`1, 2, 3, 4, 5`). -/
@[euler "E866, 225"]
theorem pentagonal_neg_eq (k : ℕ) : pentagonal (-(k : ℤ)) = pentagonal (k : ℤ) + k := by
  have h1 := two_mul_natCast_pentagonal_neg (k : ℤ)
  have h2 := two_mul_natCast_pentagonal (k : ℤ)
  have h : 2 * (pentagonal (-(k : ℤ)) : ℤ) = 2 * ((pentagonal (k : ℤ) : ℤ) + k) := by
    linear_combination h1 - h2
  have h' : (pentagonal (-(k : ℤ)) : ℤ) = (pentagonal (k : ℤ) : ℤ) + k := by omega
  exact_mod_cast h'

/-- **p. 225** (1°): the other differences: from `k(3k + 1)/2` to `(k + 1)(3k + 2)/2` the step is
`2k + 1` (`3, 5, 7, 9`). -/
@[euler "E866, 225"]
theorem pentagonal_succ_eq (k : ℕ) :
    pentagonal ((k : ℤ) + 1) = pentagonal (-(k : ℤ)) + (2 * k + 1) := by
  have h1 := two_mul_natCast_pentagonal_neg (k : ℤ)
  have h3 := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  have h : 2 * (pentagonal ((k : ℤ) + 1) : ℤ) =
      2 * ((pentagonal (-(k : ℤ)) : ℤ) + (2 * k + 1)) := by
    linear_combination h3 - h1
  have h' : (pentagonal ((k : ℤ) + 1) : ℤ) = (pentagonal (-(k : ℤ)) : ℤ) + (2 * k + 1) := by
    omega
  exact_mod_cast h'

/-! ### Pages 225–226: the sums of the divisors -/

/-- **p. 225**: `∫1 = 1`, `∫2 = 3`, `∫3 = 4`, `∫4 = 7`, `∫5 = 6`, `∫6 = 12`, `∫7 = 8`, and the
sequence `1, 3, 4, 7, 6, 12, 8, [15,] 13, 18` of `∫1, …, ∫10` (`∫8 = 15` supplied by Stäckel). -/
@[euler "E866, 225"]
theorem sigma_values :
    List.map (σ 1) (List.range' 1 10) = [1, 3, 4, 7, 6, 12, 8, 15, 13, 18] := by
  decide +kernel

/-- Euler's `∫m` inside the rule for `∫n`: the sum of the divisors of `m`, and `n` itself for
`∫0` (rule 3°). -/
def eulerInt (n m : ℕ) : ℤ := if m = 0 then n else σ 1 m

/-- The right-hand side of Euler's rule,
`∫(n − 1) + ∫(n − 2) − ∫(n − 5) − ∫(n − 7) + ∫(n − 12) + ∫(n − 15) − ⋯`: the `j`-th pair (from
`j = 0`) has the exponents `pent (j + 1)` and `pent (−(j + 1))` and the sign `(−1)ʲ`; only the
terms with `n − k ≥ 0` are kept (rule 2°), and `∫0` is `n` (rule 3°). -/
def eulerRHS (n : ℕ) : ℤ :=
  ∑ j ∈ range n, (-1) ^ j *
    ((if pent (j + 1) ≤ n then eulerInt n (n - pent (j + 1)) else 0) +
      (if pent (-(j + 1)) ≤ n then eulerInt n (n - pent (-(j + 1))) else 0))

/-! The rule for every `n`: `X P' = −P ∑ σ₁(n) Xⁿ` for the finite products `P`, then for the
infinite one, whose coefficients are those of the finite products from some point on. -/

/-- `Xᵐ/(1 − Xᵐ) = Xᵐ + X²ᵐ + X³ᵐ + ⋯`. -/
noncomputable def multiples (m : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ if m ∣ n ∧ n ≠ 0 then 1 else 0

theorem one_sub_mul_multiples {m : ℕ} (hm : 0 < m) : (1 - X ^ m) * multiples m = X ^ m := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow, multiples, coeff_mk]
  by_cases h : m ≤ n
  · rw [ite_eq_left h, coeff_mk]
    have h1 : m ∣ n - m ↔ m ∣ n :=
      ⟨fun h1 ↦ by simpa [Nat.sub_add_cancel h] using dvd_add h1 (dvd_refl m),
        fun h1 ↦ Nat.dvd_sub h1 (dvd_refl m)⟩
    by_cases h2 : n = m
    · subst h2; simp [hm.ne']
    · have h3 : n - m ≠ 0 := by omega
      have h4 : n ≠ 0 := by omega
      simp [h1, h2, h3, h4]
  · have h2 : n ≠ m := by omega
    have h3 : ¬ (m ∣ n ∧ n ≠ 0) := fun h3 ↦ h (Nat.le_of_dvd (by omega) h3.1)
    simp [h, h2, h3]

/-- The logarithmic derivative of the finite products. -/
theorem derivative_prod (s : Finset ℕ) :
    X * derivative (R := ℤ) (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)) =
      -((∏ i ∈ s, (1 - X ^ (i + 1))) * ∑ i ∈ s, ((i + 1 : ℕ) : ℤ⟦X⟧) * multiples (i + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub,
      derivative_one, derivative_X_pow]
    have h := one_sub_mul_multiples (Nat.succ_pos a)
    simp only [Nat.succ_eq_add_one] at h
    rw [Nat.add_sub_cancel, map_natCast]
    linear_combination (1 - X ^ (a + 1)) * ih +
      (∏ i ∈ s, (1 - X ^ (i + 1) : ℤ⟦X⟧)) * ((a + 1 : ℕ) : ℤ⟦X⟧) * h

theorem coeff_sum_multiples {n N : ℕ} (h : n ≤ N) :
    coeff n (∑ i ∈ range N, ((i + 1 : ℕ) : ℤ⟦X⟧) * multiples (i + 1)) = σ 1 n := by
  have e (i : ℕ) : coeff n (((i + 1 : ℕ) : ℤ⟦X⟧) * multiples (i + 1)) =
      if i + 1 ∣ n ∧ n ≠ 0 then ((i + 1 : ℕ) : ℤ) else 0 := by
    rw [← map_natCast (C (R := ℤ)), coeff_C_mul, multiples, coeff_mk]
    simp
  rw [map_sum, sum_congr rfl fun i _ ↦ e i]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.sigma_one_apply, ← sum_filter, Nat.cast_sum]
  refine sum_bij' (fun i _ ↦ i + 1) (fun d _ ↦ d - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact Nat.mem_divisors.2 (mem_filter.1 hi).2
  · intro d hd
    have h1 := Nat.pos_of_mem_divisors hd
    have h2 := Nat.divisor_le hd
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rw [Nat.sub_add_cancel h1]
    exact Nat.mem_divisors.1 hd
  · intro i _
    simp
  · intro d hd
    exact Nat.sub_add_cancel (Nat.pos_of_mem_divisors hd)
  · intro i _
    rfl

/-- The rule in one line: the coefficients of the product and the sums of the divisors, with
`n` for `∫0`. -/
theorem coeff_mul_eulerInt (n : ℕ) :
    coeff n (pentagonalSeries ℤ * PowerSeries.mk (eulerInt n)) = 0 := by
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop, ∀ i ∈ range (n + 1),
      coeff i (∏ k ∈ s, (1 - X ^ (k + 1) : ℤ⟦X⟧)) = coeff i (pentagonalSeries ℤ) :=
    (Filter.eventually_all_finset _).2 fun i _ ↦ coeff_prod_one_sub_X_pow_eventually_eq ℤ i
  obtain ⟨N, hN, hNn⟩ := ((Filter.tendsto_finset_range.eventually hev).and
    (Filter.eventually_ge_atTop n)).exists
  have h := congrArg (coeff n) (derivative_prod (range N))
  have h0 : coeff n (X * derivative (R := ℤ) (∏ i ∈ range N, (1 - X ^ (i + 1) : ℤ⟦X⟧))) =
      n * coeff n (pentagonalSeries ℤ) := by
    rw [← hN n (by simp)]
    rcases n with _ | n
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring
  rw [h0, map_neg, coeff_mul] at h
  rw [coeff_mul]
  have h1 : ∑ p ∈ antidiagonal n, coeff p.1 (pentagonalSeries ℤ) *
      coeff p.2 (PowerSeries.mk (eulerInt n)) =
      ∑ p ∈ antidiagonal n, (coeff p.1 (∏ i ∈ range N, (1 - X ^ (i + 1) : ℤ⟦X⟧)) *
        coeff p.2 (∑ i ∈ range N, ((i + 1 : ℕ) : ℤ⟦X⟧) * multiples (i + 1)) +
        if p.2 = 0 then n * coeff n (pentagonalSeries ℤ) else 0) := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [hN p.1 (by simp; omega), coeff_sum_multiples (by omega), coeff_mk, eulerInt]
    by_cases h2 : p.2 = 0
    · have : p.1 = n := by omega
      simp [h2, this, mul_comm]
    · simp [h2]
  have h2 : ∑ p ∈ antidiagonal n, (if p.2 = 0 then n * coeff n (pentagonalSeries ℤ) else 0) =
      n * coeff n (pentagonalSeries ℤ) := by
    rw [sum_eq_single (n, 0)]
    · simp
    · intro p hp hne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      refine ite_eq_right fun h3 ↦ hne (Prod.ext (by simp; omega) h3)
    · simp
  rw [h1, sum_add_distrib, h2]
  linarith

theorem le_pent (j : ℕ) : j < pentagonal ((j : ℤ) + 1) := by
  have h := two_mul_natCast_pentagonal ((j : ℤ) + 1)
  have : (j : ℤ) < pentagonal ((j : ℤ) + 1) := by nlinarith
  exact_mod_cast this

theorem le_pent_neg (j : ℕ) : j ≤ pentagonal (-(j : ℤ)) := by
  rw [pentagonal_neg_eq]
  omega

/-- **p. 225**: Euler's rule
`∫n = ∫(n − 1) + ∫(n − 2) − ∫(n − 5) − ∫(n − 7) + ∫(n − 12) + ∫(n − 15) − ∫(n − 22) − ⋯`, with
rules 2° and 3°, for every `n` from `1` on. -/
@[euler "E866, 225"]
theorem sigma_eq_eulerRHS {n : ℕ} (hn : 1 ≤ n) : (σ 1 n : ℤ) = eulerRHS n := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℤ, ∀ k, a k =
      if pentagonal k ≤ n then eulerInt n (n - pentagonal k) else 0 := ⟨_, fun _ ↦ rfl⟩
  have hs : HasSum (fun k : ℕ ↦ (-1 : ℤ) ^ k * (a (-(k : ℤ)) - a ((k : ℤ) + 1))) 0 := by
    have h := ((hasSum_pow_pentagonal_sub_pentagonalSeries ℤ).mul_right
      (PowerSeries.mk (eulerInt n))).map (coeff (R := ℤ) n) (continuous_coeff ℤ n)
    rw [coeff_mul_eulerInt] at h
    refine h.congr_fun fun k ↦ ?_
    have hC : ((-1 : ℤ⟦X⟧) ^ k) = C ((-1 : ℤ) ^ k) := by simp
    simp only [Function.comp]
    rw [mul_assoc, hC, coeff_C_mul, sub_mul, map_sub, coeff_X_pow_mul', coeff_X_pow_mul', ha, ha,
      coeff_mk, coeff_mk]
  have hz : ∀ k ∉ range (n + 1), (-1 : ℤ) ^ k * (a (-(k : ℤ)) - a ((k : ℤ) + 1)) = 0 := by
    intro k hk
    rw [mem_range] at hk
    have h1 := le_pent k
    have h2 := le_pent_neg k
    rw [ha, ha, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, mul_zero]
  have h := (hasSum_sum_of_ne_finset_zero hz).unique hs
  have hlast : a ((n : ℤ) + 1) = 0 := by
    rw [ha, ite_eq_right (by have := le_pent n; omega)]
  have h0 : a 0 = σ 1 n := by
    rw [ha]
    simp [pentagonal_def, eulerInt, show n ≠ 0 by omega]
  have hR : eulerRHS n = ∑ j ∈ range n, (-1 : ℤ) ^ j * (a ((j : ℤ) + 1) + a (-((j : ℤ) + 1))) := by
    rw [eulerRHS]
    simp only [ha, pentagonal_eq_pent]
  have e1 : ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (a (-(k : ℤ)) - a ((k : ℤ) + 1)) =
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * a (-(k : ℤ)) -
        ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * a ((k : ℤ) + 1) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [e1, sum_range_succ' _ n, sum_range_succ _ n, hlast] at h
  rw [hR]
  simp only [mul_add, sum_add_distrib]
  have e2 : ∑ k ∈ range n, (-1 : ℤ) ^ (k + 1) * a (-((k + 1 : ℕ) : ℤ)) =
      -∑ k ∈ range n, (-1 : ℤ) ^ k * a (-((k : ℤ) + 1)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [e2] at h
  simp only [Nat.cast_zero, neg_zero, pow_zero, one_mul, h0, mul_zero, add_zero] at h
  linarith

/-- **p. 226**: `∫4 = ∫3 + ∫2 = 7`. -/
@[euler "E866, 226"]
theorem sigma_four : σ 1 4 = σ 1 3 + σ 1 2 ∧ σ 1 3 + σ 1 2 = 7 := by
  decide +kernel

/-- **p. 226**: `∫9 = ∫8 + ∫7 − ∫4 − ∫2 = 15 + 8 − 7 − 3 = 13`. -/
@[euler "E866, 226"]
theorem sigma_nine :
    (σ 1 9 : ℤ) = σ 1 8 + σ 1 7 - σ 1 4 - σ 1 2 ∧
      ((σ 1 8 : ℤ) = 15 ∧ (σ 1 7 : ℤ) = 8 ∧ (σ 1 4 : ℤ) = 7 ∧ (σ 1 2 : ℤ) = 3) ∧
      (15 + 8 - 7 - 3 : ℤ) = 13 := by
  decide +kernel

/-- **p. 226**: `∫15 = ∫14 + ∫13 − ∫10 − ∫8 + ∫3 + ∫0 = 24 + 14 − 18 − 15 + 4 + 15 = 24`, with
`∫0 = 15` (rule 3°). -/
@[euler "E866, 226"]
theorem sigma_fifteen :
    (σ 1 15 : ℤ) = σ 1 14 + σ 1 13 - σ 1 10 - σ 1 8 + σ 1 3 + 15 ∧
      ((σ 1 14 : ℤ) = 24 ∧ (σ 1 13 : ℤ) = 14 ∧ (σ 1 10 : ℤ) = 18 ∧ (σ 1 8 : ℤ) = 15 ∧
        (σ 1 3 : ℤ) = 4) ∧
      (24 + 14 - 18 - 15 + 4 + 15 : ℤ) = 24 ∧ σ 1 15 = 24 := by
  decide +kernel

/-- **p. 226**: `∫35 = ∫34 + ∫33 − ∫30 − ∫28 + ∫23 + ∫20 − ∫13 − ∫9 + ∫0
= 54 + 48 − 72 − 56 + 24 + 42 − 14 − 13 + 35 = 48`, with `∫0 = 35`. -/
@[euler "E866, 226"]
theorem sigma_thirty_five :
    (σ 1 35 : ℤ) = σ 1 34 + σ 1 33 - σ 1 30 - σ 1 28 + σ 1 23 + σ 1 20 - σ 1 13 - σ 1 9 + 35 ∧
      ((σ 1 34 : ℤ) = 54 ∧ (σ 1 33 : ℤ) = 48 ∧ (σ 1 30 : ℤ) = 72 ∧ (σ 1 28 : ℤ) = 56 ∧
        (σ 1 23 : ℤ) = 24 ∧ (σ 1 20 : ℤ) = 42 ∧ (σ 1 13 : ℤ) = 14 ∧ (σ 1 9 : ℤ) = 13) ∧
      (54 + 48 - 72 - 56 + 24 + 42 - 14 - 13 + 35 : ℤ) = 48 ∧ σ 1 35 = 48 := by
  decide +kernel

/-- **p. 226**: the worked examples are instances of the rule as defined in `eulerRHS`. -/
@[euler "E866, 226"]
theorem examples_eulerRHS :
    (σ 1 4 : ℤ) = eulerRHS 4 ∧ (σ 1 9 : ℤ) = eulerRHS 9 ∧ (σ 1 15 : ℤ) = eulerRHS 15 ∧
      (σ 1 35 : ℤ) = eulerRHS 35 := by
  decide +kernel

/-- **p. 226**: for `n` prime, `∫n = n + 1`. -/
@[euler "E866, 226"]
theorem sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors]

end Euler.E866
