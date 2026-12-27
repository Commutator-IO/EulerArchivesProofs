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
# Euler, E432: the sum of a series by a quotient of integrals (§§ 40 and 41, pp. 202–203)

Leonhard Euler, « Exercitationes analyticae », Novi Commentarii academiae scientiarum Petropolitanae
17 (1773), pp. 173–204.

**What the pages state.** The series
`s = 1 + (n/2)aa + ((n+1)(n+2)/(2·4))a⁴ + ((n+2)(n+3)(n+4)/(2·4·6))a⁶ + ⋯`
is to be the quotient of `∫ (2 − yy)^(n−1/2) ((1 + ay)^(1−n) + (1 − ay)^(1−n)) dy` by
`2 ∫ (2 − yy)^(n−1/2) dy`, both from `y = 0` to `y = √2`.

**What this file proves.** The exponent has to be `n − 5/2`. With it the integrals satisfy the
relation of § 41 on which the method rests (`moments`), and the quotient is the sum of the series,
for every real `n > 3/2` and `2aa < 1` (`section_41`). As printed the result is false, for `n = 2`
and `a = 1/2` (`printed`).

**The algebraic value (§ 42).** For the whole numbers `n = 2, 3, 4, …` the sum of the series is
`1/√(1 − 2aa) · ((1 − √(1 − 2aa))/aa)^(n−2)`, as Euler says (`section_42`); so this is also the
value of the quotient of the integrals, the exponent put right (`algebraic_value`).

**Limits.** § 42 is proved for whole `n` only; Euler does not limit it.
-/

namespace Euler.E432

open Real Filter Topology Finset MeasureTheory intervalIntegral

/-- `∫ y^(2k) (2 − yy)^e dy` from `0` to `√2`. -/
@[euler "E432, 202, 203"]
noncomputable def M (e : ℝ) (k : ℕ) : ℝ := ∫ y in (0 : ℝ)..√2, y ^ (2 * k) * (2 - y ^ 2) ^ e

/-- The quotient of the integrals, with the exponent `e`. -/
@[euler "E432, 203"]
noncomputable def quot (e n a : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..√2, (2 - y ^ 2) ^ e * ((1 + a * y) ^ (1 - n) + (1 - a * y) ^ (1 - n))) /
    (2 * ∫ y in (0 : ℝ)..√2, (2 - y ^ 2) ^ e)

/-- The coefficient of `a^(2k)` in the series: `(n + k − 1)(n + k)⋯(n + 2k − 2)/(2·4⋯2k)`. -/
@[euler "E432, 202"]
noncomputable def coeff (n : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ range k, (n + k - 1 + i)) / ∏ i ∈ range k, (2 * (i : ℝ) + 2)

theorem two_sub_pos {y : ℝ} (hy : y ∈ Set.Ioo 0 √2) : 0 < 2 - y ^ 2 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  nlinarith [hy.1, hy.2]

theorem integrable_weight {e : ℝ} (he : -1 < e) :
    IntervalIntegrable (fun y : ℝ ↦ (2 - y ^ 2) ^ e) volume 0 √2 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ √2 := sqrt_nonneg 2
  have h1 : IntervalIntegrable (fun y : ℝ ↦ (√2 - y) ^ e) volume 0 √2 := by
    simpa using (intervalIntegrable_rpow' (a := √2) (b := 0) he).comp_sub_left √2
  have hc : ContinuousOn (fun y : ℝ ↦ (√2 + y) ^ e) (Set.uIcc 0 √2) := by
    rw [Set.uIcc_of_le h0]
    refine ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ .inl ?_
    have := hy.1
    positivity
  refine (h1.mul_continuousOn hc).congr fun y hy ↦ ?_
  rw [Set.uIoc_of_le h0] at hy
  change (√2 - y) ^ e * (√2 + y) ^ e = _
  rw [← mul_rpow (by linarith [hy.2]) (by linarith [hy.1])]
  congr 1
  linear_combination h2

theorem integrable_mul {e : ℝ} (he : -1 < e) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.uIcc 0 √2)) :
    IntervalIntegrable (fun y : ℝ ↦ f y * (2 - y ^ 2) ^ e) volume 0 √2 :=
  (integrable_weight he).continuousOn_mul hf

/-- **§ 41**: the relation of the integrals, for the weight `(2 − yy)^e`. -/
theorem M_succ {e : ℝ} (he : -1 < e) (k : ℕ) :
    (2 * e + 3 + 2 * k) * M e (k + 1) = 2 * (2 * k + 1) * M e k := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ √2 := sqrt_nonneg 2
  have i1 := (integrable_mul he (f := fun y ↦ y ^ (2 * k)) (by fun_prop)).const_mul
    (2 * (2 * k + 1))
  have i2 := (integrable_mul he (f := fun y ↦ y ^ (2 * (k + 1))) (by fun_prop)).const_mul
    (2 * e + 3 + 2 * k)
  have key := integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := √2)
    (f := fun y ↦ y ^ (2 * k + 1) * (2 - y ^ 2) ^ (e + 1)) h0
    (ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const (by fun_prop)
      fun _ _ ↦ .inr (by linarith))) (fun y hy ↦ ?_) (i1.sub i2)
  · rw [integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h2, sub_self, zero_rpow (by linarith), mul_zero,
      zero_pow (by omega), zero_mul, sub_zero] at key
    exact (sub_eq_zero.1 key).symm
  · have hy' := two_sub_pos hy
    have hd : HasDerivAt (fun y : ℝ ↦ 2 - y ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub 2
    refine ((hasDerivAt_pow (2 * k + 1) y).mul
      (hd.rpow_const (p := e + 1) (.inl hy'.ne'))).congr_deriv ?_
    rw [add_sub_cancel_right, rpow_add_one hy'.ne', Nat.add_sub_cancel]
    push_cast
    ring

theorem M_zero_pos {e : ℝ} (he : -1 < e) : 0 < M e 0 := by
  refine intervalIntegral_pos_of_pos_on (integrable_mul he (by fun_prop)) (fun y hy ↦ ?_)
    (by positivity)
  exact mul_pos (pow_pos hy.1 _) (rpow_pos_of_pos (two_sub_pos hy) _)

/-- **§ 41, put right**: with the exponent `n − 5/2` the integrals satisfy the relation that Euler
requires, `∫ y^(2λ) dz = ((2λ − 1)/(n + λ − 2)) ∫ y^(2λ−2) dz`, here for `λ = k + 1`. -/
@[euler "E432, 202, 203"]
theorem moments {n : ℝ} (hn : 3 / 2 < n) (k : ℕ) :
    M (n - 5 / 2) (k + 1) = (2 * k + 1) / (n + k - 1) * M (n - 5 / 2) k := by
  have h := M_succ (e := n - 5 / 2) (by linarith) k
  have h0 : n + k - 1 ≠ 0 := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  generalize M (n - 5 / 2) (k + 1) = A at *
  generalize M (n - 5 / 2) k = B at *
  field_simp
  linear_combination h / 2

theorem choose_succ (r : ℝ) (m : ℕ) :
    (m + 1) * Ring.choose r (m + 1) = Ring.choose r m * (r - m) := by
  have h := Ring.choose_smul_choose r (Nat.le_succ m)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Ring.choose_one_right,
    Nat.choose_succ_self_right, nsmul_eq_mul] at h
  exact_mod_cast h

theorem choose_even (n : ℝ) (k : ℕ) :
    (2 * k + 1) * (2 * k + 2) * Ring.choose (1 - n) (2 * (k + 1)) =
      (n + 2 * k - 1) * (n + 2 * k) * Ring.choose (1 - n) (2 * k) := by
  have h1 := choose_succ (1 - n) (2 * k)
  have h2 := choose_succ (1 - n) (2 * k + 1)
  push_cast at h1 h2
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  linear_combination (2 * k + 1) * h2 + (-n - 2 * k) * h1

theorem choose_nonneg {n : ℝ} (hn : 3 / 2 < n) (k : ℕ) : 0 ≤ Ring.choose (1 - n) (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h := choose_even n k
    have : 0 ≤ (n + 2 * k - 1) * (n + 2 * k) * Ring.choose (1 - n) (2 * k) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) ih
    rw [← h] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)

theorem coeff_succ (n : ℝ) (k : ℕ) :
    coeff n (k + 1) * ((2 * k + 2) * (n + k - 1)) =
      coeff n k * ((n + 2 * k - 1) * (n + 2 * k)) := by
  have h : (∏ i ∈ range k, (n + (k + 1 : ℕ) - 1 + i)) * (n + k - 1) =
      (∏ i ∈ range k, (n + k - 1 + i)) * (n + 2 * k - 1) := by
    have h1 := prod_range_succ (fun i : ℕ ↦ n + k - 1 + i) k
    have h2 := prod_range_succ' (fun i : ℕ ↦ n + k - 1 + i) k
    rw [h1] at h2
    have h3 : ∏ i ∈ range k, (n + (k + 1 : ℕ) - 1 + i) =
        ∏ i ∈ range k, (n + k - 1 + (i + 1 : ℕ)) :=
      prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [h3]
    push_cast at h2 ⊢
    linear_combination -h2
  have hp : ∏ i ∈ range k, (2 * (i : ℝ) + 2) ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ by positivity
  rw [coeff, coeff, prod_range_succ, prod_range_succ (fun i : ℕ ↦ 2 * (i : ℝ) + 2)]
  field_simp
  push_cast at h ⊢
  linear_combination (n + 2 * k) * h

/-- Each term of the binomial series, integrated, gives the term of the series `s`. -/
theorem choose_mul_M {n : ℝ} (hn : 3 / 2 < n) (k : ℕ) :
    Ring.choose (1 - n) (2 * k) * M (n - 5 / 2) k = coeff n k * M (n - 5 / 2) 0 := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h0 : n + k - 1 ≠ 0 := by linarith
    have h1 := choose_even n k
    have h2 := coeff_succ n k
    have h3 : (n + k - 1) * M (n - 5 / 2) (k + 1) = (2 * k + 1) * M (n - 5 / 2) k := by
      rw [moments hn]
      field_simp
    have h4 : (2 * (k : ℝ) + 1) * ((2 * k + 2) * (n + k - 1)) ≠ 0 := by positivity
    refine mul_left_cancel₀ h4 ?_
    linear_combination (n + k - 1) * M (n - 5 / 2) (k + 1) * h1 +
      (n + 2 * k - 1) * (n + 2 * k) * Ring.choose (1 - n) (2 * k) * h3 +
      (2 * k + 1) * (n + 2 * k - 1) * (n + 2 * k) * ih - (2 * k + 1) * M (n - 5 / 2) 0 * h2

theorem M_nonneg {e : ℝ} (k : ℕ) : 0 ≤ M e k := by
  refine integral_nonneg (sqrt_nonneg 2) fun y hy ↦ ?_
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have : 0 ≤ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have := hy.1
  positivity

theorem M_le {n : ℝ} (hn : 3 / 2 < n) (k : ℕ) :
    M (n - 5 / 2) k ≤ 2 ^ k * M (n - 5 / 2) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [moments hn]
    have h1 : (2 * k + 1) / (n + k - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    calc _ ≤ 2 * M (n - 5 / 2) k := mul_le_mul_of_nonneg_right h1 (M_nonneg k)
      _ ≤ 2 * (2 ^ k * M (n - 5 / 2) 0) := by linarith
      _ = _ := by ring

/-- The binomial series. -/
theorem hasSum_binomial (r : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k ↦ Ring.choose r k * x ^ k) ((1 + x) ^ r) := by
  have h := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := r)).hasSum (y := x)
    (by simpa [← ofReal_norm] using hx)
  simpa [binomialSeries, mul_comm] using h

/-- The binomial series for the half sum of `(1 + x)^r` and `(1 − x)^r`. -/
theorem even_binomial (r : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k ↦ 2 * (Ring.choose r (2 * k) * x ^ (2 * k))) ((1 + x) ^ r + (1 - x) ^ r) := by
  have h := (hasSum_binomial r hx).add (hasSum_binomial r (x := -x) (by rwa [abs_neg]))
  rw [← sub_eq_add_neg] at h
  refine (((mul_right_injective₀ (two_ne_zero (α := ℕ))).hasSum_iff fun k hk ↦ ?_).2 h).congr_fun ?_
  · have : Odd k := by
      by_contra h'
      obtain ⟨j, hj⟩ := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 h')
      exact hk ⟨j, hj.symm⟩
    rw [this.neg_pow]
    ring
  · intro k
    simp only [Function.comp_apply]
    rw [(even_two_mul k).neg_pow]
    ring

/-- **§ 41, put right**: with the exponent `n − 5/2` the quotient is the sum of the series. -/
@[euler "E432, 202, 203"]
theorem section_41 {n a : ℝ} (hn : 3 / 2 < n) (ha : 2 * a ^ 2 < 1) :
    HasSum (fun k ↦ coeff n k * a ^ (2 * k)) (quot (n - 5 / 2) n a) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ √2 := sqrt_nonneg 2
  have he : -1 < n - 5 / 2 := by linarith
  have hM := M_zero_pos he
  have hlt {y : ℝ} (hy : y ∈ Set.Ioc 0 √2) : |a * y| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, mul_pow]
    have : y ^ 2 ≤ 2 := by nlinarith [hy.1, hy.2]
    nlinarith [sq_nonneg a, sq_nonneg y]
  have hi (k : ℕ) := (integrable_mul he (f := fun y ↦ y ^ (2 * k)) (by fun_prop)).const_mul
    (2 * (Ring.choose (1 - n) (2 * k) * a ^ (2 * k)))
  have hI (k : ℕ) : ∫ y in Set.Ioc 0 √2, 2 * (Ring.choose (1 - n) (2 * k) * a ^ (2 * k)) *
      (y ^ (2 * k) * (2 - y ^ 2) ^ (n - 5 / 2)) =
        coeff n k * a ^ (2 * k) * (2 * M (n - 5 / 2) 0) := by
    rw [← integral_of_le h0, intervalIntegral.integral_const_mul]
    change _ * M (n - 5 / 2) k = _
    linear_combination 2 * a ^ (2 * k) * choose_mul_M hn k
  have hae (k : ℕ) : ∫ y in Set.Ioc 0 √2, ‖2 * (Ring.choose (1 - n) (2 * k) * a ^ (2 * k)) *
      (y ^ (2 * k) * (2 - y ^ 2) ^ (n - 5 / 2))‖ =
        coeff n k * a ^ (2 * k) * (2 * M (n - 5 / 2) 0) := by
    rw [← hI k]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ Real.norm_of_nonneg ?_
    have h3 : 0 ≤ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h4 := choose_nonneg hn k
    rw [pow_mul a]
    have := hy.1
    positivity
  have key := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) √2))
    (F := fun (k : ℕ) (y : ℝ) ↦ 2 * (Ring.choose (1 - n) (2 * k) * a ^ (2 * k)) *
      (y ^ (2 * k) * (2 - y ^ 2) ^ (n - 5 / 2)))
    (fun k ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 (hi k)) ?_
  · have h5 : ∫ y in Set.Ioc 0 √2, ∑' k : ℕ, 2 * (Ring.choose (1 - n) (2 * k) * a ^ (2 * k)) *
        (y ^ (2 * k) * (2 - y ^ 2) ^ (n - 5 / 2)) = ∫ y in (0 : ℝ)..√2, (2 - y ^ 2) ^ (n - 5 / 2) *
          ((1 + a * y) ^ (1 - n) + (1 - a * y) ^ (1 - n)) := by
      rw [integral_of_le h0]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      refine (((even_binomial (1 - n) (hlt hy)).mul_left ((2 - y ^ 2) ^ (n - 5 / 2))).congr_fun
        fun k ↦ ?_).tsum_eq
      rw [mul_pow]
      ring
    rw [h5] at key
    simp_rw [hI] at key
    have e : quot (n - 5 / 2) n a = (∫ y in (0 : ℝ)..√2, (2 - y ^ 2) ^ (n - 5 / 2) *
        ((1 + a * y) ^ (1 - n) + (1 - a * y) ^ (1 - n))) / (2 * M (n - 5 / 2) 0) := by
      simp [quot, M]
    rw [e]
    refine (key.div_const (2 * M (n - 5 / 2) 0)).congr_fun fun k ↦ ?_
    rw [mul_div_cancel_right₀ _ (by positivity)]
  · simp_rw [hae]
    have hs : Summable fun k ↦ 2 * (Ring.choose (1 - n) (2 * k) * (a * √2) ^ (2 * k)) :=
      (even_binomial (1 - n) (hlt ⟨by positivity, le_rfl⟩)).summable
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hs.mul_right (M (n - 5 / 2) 0))
    · rw [← hae k]
      exact integral_nonneg fun y ↦ norm_nonneg _
    · have h6 := mul_le_mul_of_nonneg_left (M_le hn k) (choose_nonneg hn k)
      rw [choose_mul_M hn] at h6
      have h7 : 0 ≤ a ^ (2 * k) := by rw [pow_mul]; positivity
      rw [mul_pow, pow_mul √2, h2]
      nlinarith [mul_le_mul_of_nonneg_left h6 h7]

/-- **§ 41** as printed is false: for `n = 2` and `a = 1/2` the quotient with the exponent
`n − 1/2` is not the sum of the series. -/
@[euler "E432, 203"]
theorem printed : ¬ HasSum (fun k ↦ coeff 2 k * (1 / 2 : ℝ) ^ (2 * k))
    (quot (2 - 1 / 2) 2 (1 / 2)) := by
  intro h
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ √2 := sqrt_nonneg 2
  have he : (-1 : ℝ) < 2 - 1 / 2 := by norm_num
  have hM := M_zero_pos he
  -- three terms of the series
  have h1 : 1 + 1 / 4 + 3 / 32 ≤ quot (2 - 1 / 2) 2 (1 / 2) := by
    refine le_trans (le_of_eq ?_) (sum_le_hasSum (range 3) (fun k _ ↦ ?_) h)
    · simp [coeff, sum_range_succ, prod_range_succ]
      norm_num
    · refine mul_nonneg (div_nonneg (prod_nonneg fun i _ ↦ ?_)
        (prod_nonneg fun i _ ↦ by positivity)) (by positivity)
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      linarith
  -- the quotient is at most `7/6`
  have hb : ∀ y ∈ Set.Icc 0 √2, (1 + 1 / 2 * y) ^ (1 - 2 : ℝ) + (1 - 1 / 2 * y) ^ (1 - 2 : ℝ) ≤
      2 + y ^ 2 := by
    intro y hy
    have h3 : y ^ 2 ≤ 2 := by nlinarith [hy.1, hy.2]
    have h4 : 0 < 1 - 1 / 2 * y := by nlinarith [hy.1]
    have h5 : 0 < 1 + 1 / 2 * y := by linarith [hy.1]
    rw [show (1 - 2 : ℝ) = -1 by norm_num, rpow_neg_one, rpow_neg_one,
      show (1 + 1 / 2 * y)⁻¹ + (1 - 1 / 2 * y)⁻¹ = 2 / ((1 + 1 / 2 * y) * (1 - 1 / 2 * y)) by
        rw [inv_add_inv h5.ne' h4.ne']; congr 1; ring, div_le_iff₀ (mul_pos h5 h4)]
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h3)]
  have hc : ContinuousOn (fun y : ℝ ↦ (1 + 1 / 2 * y) ^ (1 - 2 : ℝ) +
      (1 - 1 / 2 * y) ^ (1 - 2 : ℝ)) (Set.uIcc 0 √2) := by
    rw [Set.uIcc_of_le h0]
    refine ContinuousOn.add (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ .inl ?_)
      (ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ .inl ?_)
    · have := hy.1
      positivity
    · have : y ^ 2 ≤ 2 := by nlinarith [hy.1, hy.2]
      nlinarith [hy.1]
  have h3 := M_succ he 0
  have i1 := integrable_mul he (f := fun y ↦ y ^ (2 * 0)) (by fun_prop)
  have i2 := integrable_mul he (f := fun y ↦ y ^ (2 * (0 + 1))) (by fun_prop)
  have h4 : ∫ y in (0 : ℝ)..√2, (2 - y ^ 2) ^ (2 - 1 / 2 : ℝ) * ((1 + 1 / 2 * y) ^ (1 - 2 : ℝ) +
      (1 - 1 / 2 * y) ^ (1 - 2 : ℝ)) ≤ 2 * M (2 - 1 / 2) 0 + M (2 - 1 / 2) (0 + 1) := by
    rw [M, M, ← intervalIntegral.integral_const_mul, ← integral_add (i1.const_mul 2) i2]
    refine integral_mono_on h0 ?_ ((i1.const_mul 2).add i2) fun y hy ↦ ?_
    · exact (integrable_mul he hc).congr fun y _ ↦ mul_comm _ _
    · have h5 : 0 ≤ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
      refine (mul_le_mul_of_nonneg_left (hb y hy) (rpow_nonneg h5 _)).trans (le_of_eq ?_)
      ring
  have h5 : quot (2 - 1 / 2) 2 (1 / 2) ≤ 7 / 6 := by
    have e : ∫ y in (0 : ℝ)..√2, (2 - y ^ 2) ^ (2 - 1 / 2 : ℝ) = M (2 - 1 / 2) 0 := by simp [M]
    rw [quot, e, div_le_iff₀ (by positivity)]
    norm_num at h3 ⊢
    norm_num at h4 hM
    linarith
  linarith

/-! ### The algebraic value -/

/-- The relation of the coefficients of three series that follow each other. -/
theorem coeff_three (n : ℝ) (k : ℕ) :
    coeff (n + 1) (k + 1) = coeff n (k + 1) + coeff (n + 2) k / 2 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∏ i ∈ range k, (n + k + 1 + i) := ⟨_, rfl⟩
  have h1 : ∏ i ∈ range (k + 1), (n + 1 + (k + 1 : ℕ) - 1 + i) = C * (n + 2 * k + 1) := by
    rw [prod_range_succ, hC]
    congr 1
    · exact prod_congr rfl fun i _ ↦ by push_cast; ring
    · push_cast; ring
  have h2 : ∏ i ∈ range (k + 1), (n + (k + 1 : ℕ) - 1 + i) = C * (n + k) := by
    rw [prod_range_succ', hC]
    congr 1
    · exact prod_congr rfl fun i _ ↦ by push_cast; ring
    · push_cast; ring
  have h3 : ∏ i ∈ range k, (n + 2 + k - 1 + i) = C := by
    rw [hC]
    exact prod_congr rfl fun i _ ↦ by ring
  have h4 : ∏ i ∈ range k, (2 * (i : ℝ) + 2) ≠ 0 := (prod_pos fun i _ ↦ by positivity).ne'
  rw [coeff, coeff, coeff, h1, h2, h3, prod_range_succ]
  field_simp
  ring

/-- For `n = 2` the coefficients are those of the binomial with the exponent `−1/2`. -/
theorem coeff_two (k : ℕ) : coeff 2 k = Ring.choose (-1 / 2 : ℝ) k * (-2) ^ k := by
  induction k with
  | zero => simp [coeff]
  | succ k ih =>
    have h1 := coeff_succ 2 k
    have h2 := choose_succ (-1 / 2) k
    have h3 : (2 * (k : ℝ) + 2) * (2 + k - 1) ≠ 0 := by
      rw [show 2 + (k : ℝ) - 1 = k + 1 by ring]
      positivity
    refine mul_right_cancel₀ h3 ?_
    rw [h1, ih, pow_succ]
    linear_combination 4 * (k + 1) * (-2) ^ k * h2

theorem coeff_three_eq (k : ℕ) : coeff 3 k = coeff 2 (k + 1) := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih =>
    have h1 := coeff_succ 3 k
    have h2 := coeff_succ 2 (k + 1)
    have h3 : (2 * (k : ℝ) + 2) * (3 + k - 1) * (2 * k + 4) ≠ 0 := by
      rw [show 3 + (k : ℝ) - 1 = k + 2 by ring]
      positivity
    refine mul_right_cancel₀ h3 ?_
    push_cast at h2
    rw [← ih] at h2
    linear_combination (2 * (k : ℝ) + 4) * h1 - (2 * (k : ℝ) + 2) * h2

theorem hasSum_two {a : ℝ} (ha : 2 * a ^ 2 < 1) :
    HasSum (fun k ↦ coeff 2 k * a ^ (2 * k)) (1 / √(1 - 2 * a ^ 2)) := by
  have hx : |-2 * a ^ 2| < 1 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg a]
  have h := hasSum_binomial (-1 / 2) hx
  have e : (1 + -2 * a ^ 2) ^ (-1 / 2 : ℝ) = 1 / √(1 - 2 * a ^ 2) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg (by linarith), ← sqrt_eq_rpow, one_div]
    congr 2
    ring
  rw [e] at h
  refine h.congr_fun fun k ↦ ?_
  rw [coeff_two, pow_mul, mul_pow]
  ring

/-- **§ 42**: the algebraic value of the series, for the whole numbers from `2`. -/
@[euler "E432, 204"]
theorem section_42 (n : ℕ) {a : ℝ} (h0 : a ≠ 0) (ha : 2 * a ^ 2 < 1) :
    HasSum (fun k ↦ coeff ((n + 2 : ℕ) : ℝ) k * a ^ (2 * k))
      (1 / √(1 - 2 * a ^ 2) * ((1 - √(1 - 2 * a ^ 2)) / a ^ 2) ^ n) := by
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 - 2 * a ^ 2) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact sqrt_pos.2 (by linarith)
  have s2 : s ^ 2 = 1 - 2 * a ^ 2 := by rw [hs]; exact sq_sqrt (by linarith)
  have b := hasSum_two ha
  rw [← hs] at b ⊢
  have a0 : coeff 2 0 = 1 := by simp [coeff]
  have both : HasSum (fun k ↦ coeff ((n + 2 : ℕ) : ℝ) k * a ^ (2 * k))
        (1 / s * ((1 - s) / a ^ 2) ^ n) ∧
      HasSum (fun k ↦ coeff ((n + 3 : ℕ) : ℝ) k * a ^ (2 * k))
        (1 / s * ((1 - s) / a ^ 2) ^ (n + 1)) := by
    induction n with
    | zero =>
      refine ⟨by simpa using b, ?_⟩
      have h := ((hasSum_nat_add_iff' 1).2 b).mul_left (1 / a ^ 2)
      simp only [sum_range_one, a0, mul_zero, pow_zero, mul_one] at h
      convert! h using 1
      · ext k
        rw [show ((0 + 3 : ℕ) : ℝ) = 3 by norm_num, coeff_three_eq,
          show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
        field_simp
      · rw [zero_add, pow_one]
        field_simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := ((hasSum_nat_add_iff' 1).2 (ih.2.sub ih.1)).mul_left (2 / a ^ 2)
      have c0 (x : ℝ) : coeff x 0 = 1 := by simp [coeff]
      simp only [sum_range_one, c0, mul_zero, pow_zero, mul_one, sub_self, sub_zero] at h
      convert! h using 1
      · ext k
        have h1 := coeff_three ((n + 2 : ℕ) : ℝ) k
        have e1 : (((n + 2 : ℕ) : ℝ) + 1) = ((n + 3 : ℕ) : ℝ) := by push_cast; ring
        have e2 : (((n + 2 : ℕ) : ℝ) + 2) = ((n + 1 + 3 : ℕ) : ℝ) := by push_cast; ring
        rw [e1, e2] at h1
        rw [h1, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
        field_simp
        ring
      · have e : ((1 - s) / a ^ 2) ^ 2 * a ^ 2 = 2 * ((1 - s) / a ^ 2) - 2 := by
          field_simp
          linear_combination s2
        have h2 : a ^ 2 ≠ 0 := pow_ne_zero 2 h0
        generalize (1 - s) / a ^ 2 = T at e
        have h3 : 2 / a ^ 2 * a ^ 2 = 2 := div_mul_cancel₀ _ h2
        refine mul_right_cancel₀ h2 ?_
        linear_combination 1 / s * T ^ n * e - (1 / s * T ^ (n + 1) - 1 / s * T ^ n) * h3
  exact both.1

/-- **§§ 41 and 42**: the quotient of the integrals has the algebraic value. -/
@[euler "E432, 203, 204"]
theorem algebraic_value (n : ℕ) {a : ℝ} (h0 : a ≠ 0) (ha : 2 * a ^ 2 < 1) :
    quot (((n + 2 : ℕ) : ℝ) - 5 / 2) ((n + 2 : ℕ) : ℝ) a =
      1 / √(1 - 2 * a ^ 2) * ((1 - √(1 - 2 * a ^ 2)) / a ^ 2) ^ n :=
  (section_41 (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ha).unique
    (section_42 n h0 ha)

end Euler.E432
