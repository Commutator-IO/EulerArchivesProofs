/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E212Transformation
public import Euler.Analysis.E613
import Euler.Attr

@[expose] public section

/-!
# Euler, E613: the area of the curve of the harmonic series in a power series (§§ 22–24)

Leonhard Euler, « Dilucidationes in capita postrema calculi mei differentialis de functionibus
inexplicabilibus », Mémoires de l'Académie des Sciences de St.-Pétersbourg 4 (1813), pp. 88–119.

**What the pages state.** The area of the curve from `0` to `x` is `x − l(1 + x) + ½x − l(1 + ½x) +
…` (§ 22), and, the logarithms being resolved in series and these collected in columns,
`½x²(1 + ¼ + 1/9 + …) − ⅓x³(1 + ⅛ + 1/27 + …) + ¼x⁴(1 + 1/16 + 1/81 + …) − …` (§ 23). For `x = 1`
Euler sums this by the differences.

**What this file proves.** The first is right for every `x` from `0` on (`section_22`), the second
for `x` from `0` to `1`, the end included, where the columns may not be interchanged without a proof
(`section_23`). For `x = 1` the area is Euler's constant (`Euler.E613.area`), so that this is
`½ζ(2) − ⅓ζ(3) + ¼ζ(4) − …` (`constant`); and the sum by the differences is the same
(`constant_by_differences`). The first and the third of the numbers of the table, `0,822467` and
`0,270581`, are right (`numbers`).

**Limits.** The other numbers of the table are not treated.
-/

open Real MeasureTheory Filter Topology Finset

namespace Euler.E613

/-- The sum `1 + 1/2ᵏ + 1/3ᵏ + …`. -/
noncomputable def Z (k : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k

theorem summable_Z {k : ℕ} (hk : 2 ≤ k) : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < k by lia))
  exact h.congr fun n ↦ by push_cast; rfl

/-- What is left of `t − l(1 + t)` when `N` terms of its series are taken away, with its sign. -/
noncomputable def rest (N : ℕ) (t : ℝ) : ℝ :=
  (-1) ^ N * (t - log (1 + t) - ∑ k ∈ range N, (-1) ^ k * t ^ (k + 2) / (k + 2))

theorem hasDerivAt_rest (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (rest N) (t ^ (N + 1) / (1 + t)) t := by
  have h0 : 0 < 1 + t := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ range N, (-1) ^ k * t ^ (k + 2) / (k + 2))
      (∑ k ∈ range N, (-1) ^ k * t ^ (k + 1)) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    refine (((hasDerivAt_pow (k + 2) t).const_mul ((-1) ^ k)).div_const _).congr_deriv ?_
    push_cast
    field_simp
  have h2 := (((hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).const_add 1).log h0.ne')).fun_sub
    h1).const_mul ((-1) ^ N)
  refine h2.congr_deriv ?_
  have h3 : (∑ k ∈ range N, (-1) ^ k * t ^ (k + 1)) * (1 + t) = t * (1 - (-t) ^ N) := by
    have h4 := geom_sum_mul (-t) N
    have h5 : ∑ k ∈ range N, (-1) ^ k * t ^ (k + 1) = t * ∑ k ∈ range N, (-t) ^ k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by rw [neg_pow t]; ring
    rw [h5]
    linear_combination -t * h4
  have h6 : (-1 : ℝ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  rw [neg_pow t] at h3
  field_simp
  rw [pow_succ]
  linear_combination -(-1) ^ N * h3 + t * t ^ N * h6

theorem rest_bounds (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rest N t ∧ rest N t ≤ t ^ (N + 2) / (N + 2) := by
  have h0 : rest N 0 = 0 := by simp [rest]
  constructor
  · have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hasDerivAt_rest N hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_rest N (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) (Set.self_mem_Ici) ht ht
    · rwa [h0] at h
    · have hx : 0 ≤ x := interior_subset hx
      rw [(hasDerivAt_rest N hx).deriv]
      positivity
  · have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt (fun x ↦ x ^ (N + 2) / (N + 2) - rest N x)
        (x ^ (N + 1) - x ^ (N + 1) / (1 + x)) x := by
      refine (((hasDerivAt_pow (N + 2) x).div_const _).fun_sub
        (hasDerivAt_rest N hx)).congr_deriv ?_
      push_cast
      field_simp
    have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) (Set.self_mem_Ici) ht ht
    · simp only [h0, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true,
        zero_pow, zero_div, sub_self] at h
      linarith
    · have hx : 0 ≤ x := interior_subset hx
      rw [(hd x hx).deriv, sub_nonneg]
      exact div_le_self (by positivity) (by linarith)

/-- **§ 22**: the area from `0` to `x`. -/
@[euler "E613, 102"]
theorem section_22 {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ x / ((n : ℝ) + 1) - log (1 + x / ((n : ℝ) + 1)))
      (∫ t in (0 : ℝ)..x, S t) := by
  have h0 (n : ℕ) : IntegrableOn (fun t : ℝ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + t))
      (Set.Ioc 0 x) ∧ ∫ t in Set.Ioc (0 : ℝ) x, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + t)) =
        x / ((n : ℝ) + 1) - log (1 + x / ((n : ℝ) + 1)) := by
    have hc : IntervalIntegrable (fun t : ℝ ↦ 1 / ((n : ℝ) + 1 + t)) volume 0 x := by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun t ht ↦ ?_)
      rw [Set.uIcc_of_le hx] at ht
      have := ht.1
      positivity
    have hk : IntervalIntegrable (fun _ : ℝ ↦ 1 / ((n : ℝ) + 1)) volume 0 x :=
      intervalIntegrable_const
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 (hk.sub hc), ?_⟩
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_sub hk hc,
      intervalIntegral.integral_comp_add_left (fun x ↦ 1 / x), integral_one_div_of_pos
        (by positivity) (by positivity), intervalIntegral.integral_const]
    have h : ((n : ℝ) + 1 + x) / (n + 1 + 0) = 1 + x / ((n : ℝ) + 1) := by field_simp; ring
    rw [h, smul_eq_mul]
    ring
  have h1 (n : ℕ) : ∫ t in Set.Ioc (0 : ℝ) x, ‖1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + t)‖ =
      x / ((n : ℝ) + 1) - log (1 + x / ((n : ℝ) + 1)) := by
    rw [← (h0 n).2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have := ht.1
    exact norm_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have h3 : Summable fun n : ℕ ↦ x / ((n : ℝ) + 1) - log (1 + x / ((n : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      ((summable_Z le_rfl).mul_left (x ^ 2 / 2))
    all_goals have h := rest_bounds 0 (show 0 ≤ x / ((n : ℝ) + 1) by positivity)
    all_goals simp only [rest, pow_zero, range_zero, sum_empty, sub_zero, one_mul, zero_add,
      Nat.cast_zero] at h
    · exact h.1
    · refine h.2.trans (le_of_eq ?_)
      rw [div_pow]
      field_simp
  have h2 := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) x)) (fun n ↦ (h0 n).1) (by simpa only [h1] using h3)
  simp only [(h0 _).2] at h2
  rw [intervalIntegral.integral_of_le hx]
  exact h2

/-- **§ 23**: the same collected in columns, for `x` from `0` to `1`. -/
@[euler "E613, 103"]
theorem section_23 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun N ↦ ∑ k ∈ range N, (-1) ^ k * (Z (k + 2) * x ^ (k + 2) / (k + 2))) atTop
      (𝓝 (∫ t in (0 : ℝ)..x, S t)) := by
  have hs := section_22 hx
  have h1 (k : ℕ) : HasSum (fun n : ℕ ↦ (-1) ^ k * (x / ((n : ℝ) + 1)) ^ (k + 2) / (k + 2))
      ((-1) ^ k * (Z (k + 2) * x ^ (k + 2) / (k + 2))) := by
    have h := (summable_Z (show 2 ≤ k + 2 by lia)).hasSum.mul_left
      ((-1) ^ k * (x ^ (k + 2) / (k + 2)))
    rw [show (-1) ^ k * (Z (k + 2) * x ^ (k + 2) / (k + 2)) =
      (-1) ^ k * (x ^ (k + 2) / (k + 2)) * Z (k + 2) by ring]
    exact h.congr_fun fun n ↦ by rw [div_pow]; ring
  have h2 (N : ℕ) : ‖∑ k ∈ range N, (-1) ^ k * (Z (k + 2) * x ^ (k + 2) / (k + 2)) -
      ∫ t in (0 : ℝ)..x, S t‖ ≤ Z 2 * (1 / ((N : ℝ) + 1)) := by
    have h3 := (hasSum_sum (s := range N) fun k _ ↦ h1 k).sub hs
    rw [← h3.tsum_eq]
    refine tsum_of_norm_bounded ((summable_Z le_rfl).hasSum.mul_right (1 / ((N : ℝ) + 1)))
      fun n ↦ ?_
    have ht : 0 ≤ x / ((n : ℝ) + 1) := by positivity
    have ht1 : x / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
    have ht2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h4 := rest_bounds N ht
    have e : ‖∑ k ∈ range N, (-1) ^ k * (x / ((n : ℝ) + 1)) ^ (k + 2) / (k + 2) -
        (x / ((n : ℝ) + 1) - log (1 + x / ((n : ℝ) + 1)))‖ = |rest N (x / ((n : ℝ) + 1))| := by
      rw [rest, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, norm_eq_abs, abs_sub_comm]
    rw [e, abs_of_nonneg h4.1]
    calc _ ≤ (x / ((n : ℝ) + 1)) ^ (N + 2) / (N + 2) := h4.2
      _ ≤ (1 / ((n : ℝ) + 1)) ^ 2 / (N + 1) := by
          have h5 : (x / ((n : ℝ) + 1)) ^ (N + 2) ≤ (1 / ((n : ℝ) + 1)) ^ 2 :=
            (pow_le_pow_left₀ ht ht1 _).trans
              (pow_le_pow_of_le_one (by positivity) ht2 (by lia))
          gcongr
          norm_num
      _ = _ := by rw [div_pow, one_pow]; ring
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) h2 ?_)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Z 2)

/-- **§§ 23 and 24**: for `x = 1`, Euler's constant is `½ζ(2) − ⅓ζ(3) + ¼ζ(4) − …`. -/
@[euler "E613, 103, 104"]
theorem constant : Tendsto (fun N ↦ ∑ k ∈ range N, (-1) ^ k * (Z (k + 2) / (k + 2))) atTop
    (𝓝 eulerMascheroniConstant) := by
  have h := section_23 zero_le_one le_rfl
  rw [area] at h
  simpa using h

/-- **§§ 23 and 24**: and it is the sum of `½a − ¼Δa + ⅛ΔΔa − …`. -/
@[euler "E613, 103, 104"]
theorem constant_by_differences :
    Tendsto (fun m ↦ ∑ j ∈ range m, (-1) ^ j / 2 ^ (j + 1) *
      (fwdDiff 1)^[j] (fun k : ℕ ↦ Z (k + 2) / (k + 2)) 0) atTop (𝓝 eulerMascheroniConstant) :=
  E212.section_8 constant

/-- **§ 23**: two of the numbers. -/
@[euler "E613, 103"]
theorem numbers : |Z 2 / 2 - 0.822467| < 0.000001 ∧ |Z 4 / 4 - 0.270581| < 0.000001 := by
  have e (k : ℕ) (hk : k ≠ 0) (z : ℝ) (h : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) z) : Z k = z := by
    have h1 := (hasSum_nat_add_iff' 1).2 h
    simp only [range_one, sum_singleton, Nat.cast_zero, ne_eq, hk, not_false_eq_true, zero_pow,
      div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h1
    exact h1.tsum_eq
  rw [e 2 two_ne_zero _ hasSum_zeta_two, e 4 four_ne_zero _ hasSum_zeta_four]
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have h3 : 9.8696 < π ^ 2 := by nlinarith
  have h4 : π ^ 2 < 9.86961 := by nlinarith
  constructor <;> rw [abs_lt] <;> constructor <;> nlinarith

end Euler.E613
