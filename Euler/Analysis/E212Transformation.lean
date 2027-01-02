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
# Euler, E212: the transformation of series by differences (part II, §§ 1–11, pp. 281–295)

Leonhard Euler, « Institutiones calculi differentialis cum eius usu in analysi finitorum ac doctrina
serierum », Petersburg, 1755, part II, chapter I, « De transformatione serierum ».

**What the pages state.** With `Δa = b − a`, `ΔΔa = c − 2b + a`, … the series
`S = ax + bx² + cx³ + …` becomes `x/(1 − x)·a + x²/(1 − x)²·Δa + x³/(1 − x)³·ΔΔa + …` (§ 3), which
breaks off when the differences do (§ 4). For `a − b + c − d + …` this gives
`S = ½a − ¼Δa + ⅛ΔΔa − …` (§ 8), whether the series diverges, the sum being then the value of the
expression from which the series arises (§ 9), diverges more, when the new series is transformed
again (§ 10), or converges slowly (§ 11).

**What this file proves.**

* When the differences break off, § 4 is right for `x` between `−1` and `1` (`section_4`), and the
  sum of § 9 is the limit of the sum for `x` tending to `1` (`section_9`). Euler's six examples of
  § 9 are right (`examples`).
* The rule of § 8 is right for every convergent series (`section_8`): the new series converges
  too, and to the same sum.
* The two first examples of § 11 are right: for the logarithm of `2` (`example_log_two`) and for the
  quarter of the circle (`example_circle`).
* The series which diverge more, of § 10. For `1 − 2 + 4 − 8 + …` the new series has the sum `⅓`
  of `1/(1 + 2)` (`section_10_geometric`). For `1 − 2 + 5 − 12 + 29 − …` the differences begin
  with `1, 1, 2, 2, 4, 4, …` (`pell_diff`) and the new series has the sum `½` of
  `1/(1 + 2 − 1)` (`section_10_recurrent`). For `1 − 2 + 6 − 24 + …` the numerators of the new
  series (`factorial_diff`) and of the two series transformed after it (`section_10_fractions`)
  are right, with `2⁹` for the printed `29`; but their sum is `0,40082055`, not the printed
  `0,40082038` (`section_10_sum`).

**The way.** The first terms of the new series, `m` in number, make the mean of the first sums of
the old one, taken with the binomial coefficients of the power `m` (`mean`).

**Known.** The rule is called Euler's transformation, and `section_8` is a classical theorem.

**Limits.** In § 10, III the value `0,4036524077` that Euler found « aliunde » is not treated:
its seventh figure is wrong, as the transcription notes. For the first two examples the sum of
the new series is compared only with the value of the fraction, not with a limit.
-/

open Finset Filter Topology

namespace Euler.E212

/-! ### Differences which break off -/

/-- The numbers `a, b, c, …` from the first terms of their differences. -/
theorem newton {a : ℕ → ℝ} {m : ℕ} (h : (fwdDiff 1)^[m] a = 0) (k : ℕ) :
    a k = ∑ j ∈ range m, (k.choose j : ℝ) * (fwdDiff 1)^[j] a 0 := by
  have h0 (j : ℕ) (hj : m ≤ j) : (fwdDiff 1)^[j] a 0 = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, Function.iterate_add_apply, h]
    have : ∀ i, (fwdDiff 1)^[i] (0 : ℕ → ℝ) = 0 := fun i ↦ by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih]; ext; simp [fwdDiff]
    rw [this]
    rfl
  have h1 := shift_eq_sum_fwdDiff_iter 1 a k 0
  simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at h1
  rw [h1]
  rcases le_total m (k + 1) with hk | hk
  · refine (sum_subset (range_subset_range.2 hk) fun j _ hj ↦ ?_).symm
    rw [h0 j (by simpa using hj), mul_zero]
  · refine sum_subset (range_subset_range.2 hk) fun j _ hj ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hj), Nat.cast_zero, zero_mul]

/-- **§§ 3 and 4**: the sum of `ax + bx² + cx³ + …` when the differences break off. -/
@[euler "E212, 282, 283"]
theorem section_4 {a : ℕ → ℝ} {m : ℕ} (h : (fwdDiff 1)^[m] a = 0) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k ↦ a k * x ^ (k + 1))
      (∑ j ∈ range m, (x / (1 - x)) ^ (j + 1) * (fwdDiff 1)^[j] a 0) := by
  have h1 (j : ℕ) : HasSum (fun k ↦ (k.choose j : ℝ) * x ^ (k + 1)) ((x / (1 - x)) ^ (j + 1)) := by
    have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one j
      (show ‖x‖ < 1 by rwa [Real.norm_eq_abs])).mul_left (x ^ (j + 1))
    rw [mul_one_div, ← div_pow] at h2
    refine (Function.Injective.hasSum_iff (add_left_injective j) fun k hk ↦ ?_).1
      (h2.congr_fun fun k ↦ ?_)
    · have : k < j := by
        by_contra h3
        exact hk ⟨k - j, Nat.sub_add_cancel (not_lt.1 h3)⟩
      rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, zero_mul]
    · simp only [Function.comp_apply]
      ring
  refine (hasSum_sum fun j _ ↦ (h1 j).mul_right ((fwdDiff 1)^[j] a 0)).congr_fun fun k ↦ ?_
  rw [newton h k, sum_mul]
  exact sum_congr rfl fun j _ ↦ by ring

/-- **§ 9**: `a − b + c − d + …`, when the differences break off, has the sum
`½a − ¼Δa + ⅛ΔΔa − …`, as the limit of the sum of `ax − bx² + cx³ − …`. -/
@[euler "E212, 289"]
theorem section_9 {a : ℕ → ℝ} {m : ℕ} (h : (fwdDiff 1)^[m] a = 0) :
    Tendsto (fun x : ℝ ↦ ∑' k, (-1) ^ k * a k * x ^ (k + 1)) (𝓝[<] 1)
      (𝓝 (∑ j ∈ range m, (-1) ^ j / 2 ^ (j + 1) * (fwdDiff 1)^[j] a 0)) := by
  have h1 : Tendsto (fun x : ℝ ↦ ∑ j ∈ range m, (-1) ^ j * (x / (1 + x)) ^ (j + 1) *
      (fwdDiff 1)^[j] a 0) (𝓝[<] 1)
      (𝓝 (∑ j ∈ range m, (-1) ^ j / 2 ^ (j + 1) * (fwdDiff 1)^[j] a 0)) := by
    have hc : ContinuousAt (fun x : ℝ ↦ ∑ j ∈ range m, (-1) ^ j * (x / (1 + x)) ^ (j + 1) *
        (fwdDiff 1)^[j] a 0) 1 := by
      have : ContinuousAt (fun x : ℝ ↦ x / (1 + x)) 1 :=
        continuousAt_id.div (by fun_prop) (by norm_num)
      exact tendsto_finsetSum _ fun j _ ↦ ((this.pow _).const_mul _).mul_const _
    convert! hc.tendsto.mono_left nhdsWithin_le_nhds using 2
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, one_div_pow]
    ring
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with x h2 h3
  have h4 := (section_4 h (x := -x) (by rw [abs_neg, abs_of_pos h3]; exact h2)).neg
  rw [← sum_neg_distrib] at h4
  refine ((h4.congr_fun fun k ↦ ?_).tsum_eq.trans (sum_congr rfl fun j _ ↦ ?_)).symm
  · rw [neg_pow x]
    ring
  · rw [sub_neg_eq_add, neg_div, neg_pow (x / (1 + x))]
    ring

/-- **§ 9**: the six examples: `1 − 1 + 1 − …`, `1 − 2 + 3 − …`, `1 − 3 + 5 − …`, the triangular
numbers, the squares and the fourth powers. -/
@[euler "E212, 289, 290"]
theorem examples :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * 1 * x ^ (k + 1)) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) * x ^ (k + 1)) (𝓝[<] 1)
      (𝓝 (1 / 4)) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (2 * (k : ℝ) + 1) * x ^ (k + 1)) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) * (k + 2) / 2) * x ^ (k + 1)) (𝓝[<] 1)
      (𝓝 (1 / 8)) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ 2 * x ^ (k + 1)) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ 4 * x ^ (k + 1)) (𝓝[<] 1)
      (𝓝 0) := by
  have key (a : ℕ → ℝ) (m : ℕ) (s : ℝ) (h : (fwdDiff 1)^[m] a = 0)
      (hs : ∑ j ∈ range m, (-1) ^ j / 2 ^ (j + 1) * (fwdDiff 1)^[j] a 0 = s) :
      Tendsto (fun x : ℝ ↦ ∑' k, (-1) ^ k * a k * x ^ (k + 1)) (𝓝[<] 1) (𝓝 s) :=
    hs ▸ section_9 h
  refine ⟨key (fun _ ↦ 1) 1 _ ?_ ?_, key (fun k ↦ (k : ℝ) + 1) 2 _ ?_ ?_,
    key (fun k ↦ 2 * (k : ℝ) + 1) 2 _ ?_ ?_, key (fun k ↦ ((k : ℝ) + 1) * (k + 2) / 2) 3 _ ?_ ?_,
    key (fun k ↦ ((k : ℝ) + 1) ^ 2) 3 _ ?_ ?_, key (fun k ↦ ((k : ℝ) + 1) ^ 4) 5 _ ?_ ?_⟩
  all_goals
    first
    | (ext k
       simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff,
         Pi.zero_apply]
       push_cast
       ring)
    | (simp only [sum_range_succ, range_zero, sum_empty, Function.iterate_succ,
         Function.iterate_zero, Function.comp_apply, id, fwdDiff]
       norm_num)

/-! ### Convergent series -/

/-- The first `m` terms of the new series make a mean of the first sums of the old one. -/
theorem mean (a : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, (-1) ^ j / 2 ^ (j + 1) * (fwdDiff 1)^[j] a 0 =
      ∑ i ∈ range (m + 1), (m.choose i : ℝ) / 2 ^ m * ∑ k ∈ range i, (-1) ^ k * a k := by
  have e (m : ℕ) (f : ℕ → ℝ) : ∑ i ∈ range (m + 1), (m.choose i : ℝ) / 2 ^ m * f i =
      (∑ i ∈ range (m + 1), (m.choose i : ℝ) * f i) / 2 ^ m := by
    rw [sum_div]
    exact sum_congr rfl fun i _ ↦ by ring
  induction m with
  | zero => simp
  | succ m ih =>
    have h := sum_choose_succ_mul (fun i _ ↦ ∑ k ∈ range i, (-1) ^ k * a k) m
    rw [sum_range_succ, ih, e, e, h, fwdDiff_iter_eq_sum_shift]
    have e1 : ∑ i ∈ range (m + 1), (m.choose i : ℝ) * ∑ k ∈ range (i + 1), (-1) ^ k * a k =
        ∑ i ∈ range (m + 1), (m.choose i : ℝ) * ∑ k ∈ range i, (-1) ^ k * a k +
          (-1) ^ m * ∑ i ∈ range (m + 1), ((-1 : ℤ) ^ (m - i) * m.choose i) • a (0 + i • 1) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have e2 : (-1 : ℝ) ^ m = (-1) ^ (m - i) * (-1) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (mem_range_succ_iff.1 hi)]
      have e3 : (-1 : ℝ) ^ (m - i) * (-1) ^ (m - i) = 1 := by
        rw [← mul_pow]; simp
      rw [sum_range_succ, e2, zsmul_eq_mul, smul_eq_mul, mul_one, zero_add]
      push_cast
      linear_combination -(m.choose i : ℝ) * (-1) ^ i * a i * e3
    rw [e1, pow_succ]
    field_simp
    ring

/-- The means of numbers which tend to a limit tend to it. -/
theorem tendsto_mean {s : ℕ → ℝ} {l : ℝ} (h : Tendsto s atTop (𝓝 l)) :
    Tendsto (fun m ↦ ∑ i ∈ range (m + 1), (m.choose i : ℝ) / 2 ^ m * s i) atTop (𝓝 l) := by
  have h1 (m : ℕ) : ∑ i ∈ range (m + 1), (m.choose i : ℝ) / 2 ^ m = 1 := by
    rw [← sum_div, div_eq_one_iff_eq (by positivity)]
    exact_mod_cast Nat.sum_range_choose m
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, |s i - l| ≤ M := by
    obtain ⟨M, hM⟩ := (h.sub_const l).norm.bddAbove_range
    exact ⟨M, fun i ↦ hM ⟨i, rfl⟩⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h0 (i : ℕ) : Tendsto (fun m : ℕ ↦ (m.choose i : ℝ) / 2 ^ m) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_)
      (tendsto_pow_const_div_const_pow_of_one_lt i one_lt_two)
    gcongr
    exact_mod_cast Nat.choose_le_pow m i
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (ε / 2) (by positivity)
  have h2 : Tendsto (fun m : ℕ ↦ ∑ i ∈ range N, (m.choose i : ℝ) / 2 ^ m * M) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range N) fun i _ ↦ (h0 i).mul_const M
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 h2 (ε / 2) (by positivity)
  refine ⟨max N N', fun m hm ↦ ?_⟩
  have h3 := hN' m (le_of_max_le_right hm)
  rw [Real.dist_eq, sub_zero] at h3
  have hNm : N ≤ m + 1 := (le_of_max_le_left hm).trans (Nat.le_succ m)
  have e1 : ∑ i ∈ range (m + 1), (m.choose i : ℝ) / 2 ^ m * s i - l =
      ∑ i ∈ range (m + 1), (m.choose i : ℝ) / 2 ^ m * (s i - l) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  rw [Real.dist_eq, e1, ← sum_range_add_sum_Ico _ hNm]
  have h4 : |∑ i ∈ range N, (m.choose i : ℝ) / 2 ^ m * (s i - l)| < ε / 2 := by
    refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_))
      ((le_abs_self _).trans_lt h3)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    exact hM i
  have h5 : |∑ i ∈ Ico N (m + 1), (m.choose i : ℝ) / 2 ^ m * (s i - l)| ≤ ε / 2 := by
    calc _ ≤ ∑ i ∈ Ico N (m + 1), (m.choose i : ℝ) / 2 ^ m * (ε / 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          gcongr
          exact (hN i (mem_Ico.1 hi).1).le
      _ ≤ ∑ i ∈ range (m + 1), (m.choose i : ℝ) / 2 ^ m * (ε / 2) := by
          refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ by positivity
          exact mem_range.2 (mem_Ico.1 hi).2
      _ = ε / 2 := by rw [← sum_mul, h1, one_mul]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **§ 8**: when `a − b + c − d + …` converges, `½a − ¼Δa + ⅛ΔΔa − …` converges to the same
sum. -/
@[euler "E212, 288, 289"]
theorem section_8 {a : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * a k) atTop (𝓝 l)) :
    Tendsto (fun m ↦ ∑ j ∈ range m, (-1) ^ j / 2 ^ (j + 1) * (fwdDiff 1)^[j] a 0) atTop (𝓝 l) := by
  simp_rw [mean]
  exact tendsto_mean h

/-! ### The examples of § 11 -/

/-- The differences of `1/b`, `1/(b + 1)`, `1/(b + 2)`, … -/
theorem differences {b : ℝ} (hb : 0 < b) (j k : ℕ) :
    (fwdDiff 1)^[j] (fun k : ℕ ↦ 1 / ((k : ℝ) + b)) k =
      (-1) ^ j * j.factorial / ∏ i ∈ range (j + 1), ((k : ℝ) + b + i) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih]
    have h1 : (∏ i ∈ range (j + 1), ((k : ℝ) + b + i)) * ((k : ℝ) + b + (j + 1 : ℕ)) =
        (k + b) * ∏ i ∈ range (j + 1), (((k + 1 : ℕ) : ℝ) + b + i) := by
      rw [← prod_range_succ, prod_range_succ', mul_comm, Nat.cast_zero, add_zero]
      congr 1
      exact prod_congr rfl fun i _ ↦ by push_cast; ring
    have p1 : 0 < ∏ i ∈ range (j + 1), ((k : ℝ) + b + i) := prod_pos fun i _ ↦ by positivity
    have p2 : 0 < ∏ i ∈ range (j + 1), (((k + 1 : ℕ) : ℝ) + b + i) :=
      prod_pos fun i _ ↦ by positivity
    rw [prod_range_succ _ (j + 1), Nat.factorial_succ]
    generalize ∏ i ∈ range (j + 1), ((k : ℝ) + b + i) = P at *
    generalize ∏ i ∈ range (j + 1), (((k + 1 : ℕ) : ℝ) + b + i) = Q at *
    have p3 : 0 < (k : ℝ) + b + (j + 1 : ℕ) := by positivity
    rw [div_sub_div _ _ p2.ne' p1.ne', div_eq_div_iff (by positivity) (by positivity)]
    push_cast at h1 ⊢
    rw [pow_succ]
    linear_combination (-1) ^ j * j.factorial * P * h1

/-- **§ 11, I**: `1 − ½ + ⅓ − ¼ + … = ½ + 1/(2·4) + 1/(3·8) + 1/(4·16) + …`, both the logarithm
of `2`. -/
@[euler "E212, 294"]
theorem example_log_two :
    HasSum (fun j : ℕ ↦ 1 / (((j : ℝ) + 1) * 2 ^ (j + 1))) (Real.log 2) ∧
    Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (1 / ((k : ℝ) + 1))) atTop (𝓝 (Real.log 2)) := by
  have h1 : HasSum (fun j : ℕ ↦ 1 / (((j : ℝ) + 1) * 2 ^ (j + 1))) (Real.log 2) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / 2) (by norm_num [abs_of_pos])
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg] at h
    refine h.congr_fun fun j ↦ ?_
    rw [one_div_pow, div_div, mul_comm]
  refine ⟨h1, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (1 / ((k : ℝ) + 1))) atTop
      (𝓝 l) := by
    refine Antitone.tendsto_alternating_series_of_tendsto_zero (fun i j hij ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have h2 := section_8 hl
  have h3 := h1.tendsto_sum_nat
  have h4 : l = Real.log 2 := by
    refine tendsto_nhds_unique h2 (h3.congr fun m ↦ sum_congr rfl fun j _ ↦ ?_)
    rw [differences one_pos]
    have e : ∏ i ∈ range (j + 1), (((0 : ℕ) : ℝ) + 1 + i) = (j + 1) * j.factorial := by
      rw [show ((j : ℝ) + 1) * j.factorial = ((j + 1).factorial : ℝ) by
        rw [Nat.factorial_succ]; push_cast; ring, ← prod_range_add_one_eq_factorial]
      push_cast
      exact prod_congr rfl fun i _ ↦ by ring
    have e2 : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    rw [e]
    field_simp
    linear_combination -e2
  rwa [h4] at hl

/-- **§ 11, II**: `1 − ⅓ + ⅕ − … = ½(1 + 1/3 + 1·2/(3·5) + 1·2·3/(3·5·7) + …)`, the quarter
of `π`. -/
@[euler "E212, 295"]
theorem example_circle :
    HasSum (fun j : ℕ ↦ 1 / 2 * (j.factorial / ∏ i ∈ range (j + 1), (2 * (i : ℝ) + 1)))
      (Real.pi / 4) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ by positivity]
  have h := section_8 (a := fun k ↦ 1 / 2 * (1 / ((k : ℝ) + 1 / 2))) (l := Real.pi / 4)
    (Real.tendsto_sum_pi_div_four.congr fun n ↦ sum_congr rfl fun k _ ↦ by field_simp)
  refine h.congr fun m ↦ sum_congr rfl fun j _ ↦ ?_
  have e0 := congrFun (fwdDiff_iter_const_smul 1 (1 / 2 : ℝ)
    (fun k : ℕ ↦ 1 / ((k : ℝ) + 1 / 2)) j) 0
  have e1 : (fun k : ℕ ↦ 1 / 2 * (1 / ((k : ℝ) + 1 / 2))) =
      (1 / 2 : ℝ) • fun k : ℕ ↦ 1 / ((k : ℝ) + 1 / 2) := by ext; simp
  rw [e1, e0, Pi.smul_apply, differences (by norm_num), smul_eq_mul]
  have e : ∏ i ∈ range (j + 1), (2 * (i : ℝ) + 1) =
      2 ^ (j + 1) * ∏ i ∈ range (j + 1), (((0 : ℕ) : ℝ) + 1 / 2 + i) := by
    have e3 : (2 : ℝ) ^ (j + 1) = ∏ _i ∈ range (j + 1), 2 := by simp
    rw [e3, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by push_cast; ring
  have e2 : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have p : 0 < ∏ i ∈ range (j + 1), (((0 : ℕ) : ℝ) + 1 / 2 + i) :=
    prod_pos fun i _ ↦ by positivity
  rw [e]
  field_simp
  linear_combination e2

/-! ### Series which diverge more (§ 10) -/

/-- The term of the new series, without its sign: `Δᵐa/2ᵐ⁺¹`, the differences taken at the
first term. -/
noncomputable def newTerm (a : ℕ → ℝ) (m : ℕ) : ℝ := (fwdDiff 1)^[m] a 0 / 2 ^ (m + 1)

/-- **§ 10, I**: for `1 − 2 + 4 − 8 + …` every difference begins with `1`. -/
theorem geometric_diff (m : ℕ) : (fwdDiff 1)^[m] (fun k : ℕ ↦ (2 : ℝ) ^ k) = fun k ↦ 2 ^ k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext k
    simp only [fwdDiff, pow_succ]
    ring

/-- **§ 10, I** (p. 291): the new series `½ − ¼ + ⅛ − …` has the sum `⅓`, the value of
`1/(1 + 2)`, from which `1 − 2 + 4 − …` arises. -/
@[euler "E212, 291"]
theorem section_10_geometric :
    HasSum (fun m ↦ (-1) ^ m * newTerm (fun k ↦ 2 ^ k) m) (1 / (1 + 2)) := by
  have h := (hasSum_geometric_of_abs_lt_one (r := -1 / 2) (by norm_num [abs_of_pos])).mul_left
    (1 / 2)
  convert h using 1
  · ext m
    simp only [newTerm, geometric_diff, pow_zero]
    rw [div_pow, pow_succ]
    field_simp
  · norm_num

/-- The recurrent series of § 10, II: `1, 2, 5, 12, 29, 70, 169, …`. -/
def pell : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | k + 2 => 2 * pell (k + 1) + pell k

/-- For a series with the scale of relation `2, 1` the second differences are twice the terms. -/
theorem fwdDiff_fwdDiff {a : ℕ → ℝ} (h : ∀ k, a (k + 2) = 2 * a (k + 1) + a k) :
    fwdDiff 1 (fwdDiff 1 a) = 2 • a := by
  ext k
  simp only [fwdDiff, Pi.smul_apply]
  rw [show k + 1 + 1 = k + 2 by ring, h]
  ring

/-- Differences keep the scale of relation. -/
theorem fwdDiff_rec {a : ℕ → ℝ} (h : ∀ k, a (k + 2) = 2 * a (k + 1) + a k) (k : ℕ) :
    fwdDiff 1 a (k + 2) = 2 * fwdDiff 1 a (k + 1) + fwdDiff 1 a k := by
  simp only [fwdDiff]
  rw [show k + 2 + 1 = k + 1 + 2 by ring, h (k + 1), h k]
  ring

theorem pell_rec (k : ℕ) : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl

/-- **§ 10, II**: the first terms of the differences are `1, 1, 2, 2, 4, 4, 8, 8, …`. -/
@[euler "E212, 291"]
theorem pell_diff (j : ℕ) :
    (fwdDiff 1)^[2 * j] pell 0 = 2 ^ j ∧ (fwdDiff 1)^[2 * j + 1] pell 0 = 2 ^ j := by
  have key (a : ℕ → ℝ) (h : ∀ k, a (k + 2) = 2 * a (k + 1) + a k) (j : ℕ) :
      (fwdDiff 1)^[2 * j] a = 2 ^ j • a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 + 2 * j by ring, Function.iterate_add_apply, ih]
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      rw [fwdDiff_const_smul, fwdDiff_const_smul, fwdDiff_fwdDiff h, smul_smul, pow_succ]
  constructor
  · rw [key pell pell_rec]; simp [pell]
  · rw [Function.iterate_succ_apply, fwdDiff_rec pell_rec |> fun h ↦ key _ h j]
    simp [fwdDiff, pell]; norm_num

/-- **§ 10, II** (pp. 291–292): the new series `½ − ¼ + 2/8 − 2/16 + 4/32 − …` has the sum `½`,
the value of `1/(1 + 2 − 1)`, from which `1 − 2 + 5 − 12 + …` arises. -/
@[euler "E212, 292"]
theorem section_10_recurrent :
    HasSum (fun m ↦ (-1) ^ m * newTerm pell m) (1 / (1 + 2 - 1)) := by
  have he : HasSum (fun j ↦ (-1) ^ (2 * j) * newTerm pell (2 * j)) 1 := by
    have h := (hasSum_geometric_of_abs_lt_one (r := 1 / 2) (by norm_num [abs_of_pos])).mul_left
      (1 / 2)
    refine (h.congr_fun fun j ↦ ?_).trans_eq (by norm_num)
    rw [newTerm, (pell_diff j).1, Even.neg_one_pow ⟨j, two_mul j⟩, pow_succ, two_mul, pow_add,
      div_pow]
    field_simp
    rw [one_pow]
  have ho : HasSum (fun j ↦ (-1) ^ (2 * j + 1) * newTerm pell (2 * j + 1)) (-(1 / 2)) := by
    have h := (hasSum_geometric_of_abs_lt_one (r := 1 / 2) (by norm_num [abs_of_pos])).mul_left
      (-(1 / 4))
    refine (h.congr_fun fun j ↦ ?_).trans_eq (by norm_num)
    rw [newTerm, (pell_diff j).2, Odd.neg_one_pow ⟨j, rfl⟩,
      show 2 * j + 1 + 1 = j + j + 2 by ring, pow_add, pow_add, div_pow]
    field_simp
    norm_num
  exact (he.even_add_odd ho).trans_eq (by norm_num)

/-- **§ 10, III** (p. 292): for `1 − 2 + 6 − 24 + 120 − …` the first terms of the differences are
`1, 1, 3, 11, 53, 309, 2119, 16687, 148329, 1468457, 16019531, 190899411`, the numerators of the
new series. -/
@[euler "E212, 292"]
theorem factorial_diff : (List.range 12).map (fun m ↦ ∑ k ∈ range (m + 1),
      (-1 : ℤ) ^ (m - k) * m.choose k * (k + 1).factorial) =
    [1, 1, 3, 11, 53, 309, 2119, 16687, 148329, 1468457, 16019531, 190899411] := by
  decide +kernel

/-- The same transformation on rational terms: `Δᵐb/2ᵐ⁺¹` as a sum. -/
def newQ (b : ℕ → ℚ) (m : ℕ) : ℚ :=
  (∑ k ∈ range (m + 1), (-1 : ℚ) ^ (m - k) * m.choose k * b k) / 2 ^ (m + 1)

/-- The terms of the series for `A`, `3/8 − 11/16 + 53/32 − …`. -/
def termsA (m : ℕ) : ℚ :=
  newQ (fun k ↦ ((k + 1).factorial : ℚ)) (m + 2)

/-- The terms of the series for `B`, `21/2⁸ − 99/2¹⁰ + …`. -/
def termsB (m : ℕ) : ℚ := newQ termsA (m + 2)

/-- **§ 10, III** (pp. 292–293): the series for `A` and `B` and their transforms, as printed
(with `2⁹` for the `29` of the page), and the sums of their first terms. -/
@[euler "E212, 293"]
theorem section_10_fractions :
    (List.range 10).map (newQ termsA) = [3 / 2 ^ 4, 5 / 2 ^ 6, 21 / 2 ^ 8, 99 / 2 ^ 10,
      615 / 2 ^ 12, 4401 / 2 ^ 14, 36585 / 2 ^ 16, 342207 / 2 ^ 18, 3565323 / 2 ^ 20,
      40866525 / 2 ^ 22] ∧
    (List.range 8).map (newQ termsB) = [21 / 2 ^ 9, 15 / 2 ^ 12, 159 / 2 ^ 15, 429 / 2 ^ 18,
      5241 / 2 ^ 21, 26283 / 2 ^ 24, 338835 / 2 ^ 27, 2771097 / 2 ^ 30] ∧
    (1 / 2 - 1 / 4 : ℚ) = 1 / 4 ∧ (3 / 2 ^ 4 - 5 / 2 ^ 6 : ℚ) = 7 / 2 ^ 6 ∧
    (21 / 2 ^ 9 - 15 / 2 ^ 12 : ℚ) = 153 / 2 ^ 12 ∧
    (159 / 2 ^ 15 - 429 / 2 ^ 18 : ℚ) = 843 / 2 ^ 18 := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **§ 10, III** (p. 293): the fractions of the text give `0,40082055`, not the printed
`0,40082038`. -/
@[euler "E212, 293"]
theorem section_10_sum :
    let s : ℚ := 1 / 4 + 7 / 2 ^ 6 + 153 / 2 ^ 12 + 843 / 2 ^ 18 + 15645 / 2 ^ 24 - 60417 / 2 ^ 30
    |s - 0.40082055| < 1 / 10 ^ 8 ∧ 1 / 10 ^ 7 < s - 0.40082038 := by
  norm_num [abs_lt]

end Euler.E212
