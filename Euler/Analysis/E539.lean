/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
import Euler.Analysis.E063

@[expose] public section

/-!
# Euler, E539: a quotient of two series (§§ 45 and 46, pp. 29–31)

Leonhard Euler, « Supplementum calculi integralis pro integratione formularum irrationalium », Acta
Academiae Scientiarum Imperialis Petropolitanae 1780: I (1783), pp. 3–31.

**What the pages state.** With `1, 1/2, 1·3/(2·4), …` the coefficients of `(1 − u)^(−1/2)`, the
memoir ends on the equation
`π/2 = (1 − 1/(2·5) + 1·3/(2·4·9) − ⋯)/(1 − 1²/2² + 1²·3²/(2²·4²) − ⋯)`.

**What this file proves.** The value of the quotient is `π/(2√2)` (`section_46`), so the equation
is false (`printed`). The series above is `∫ dx/√(1 + x⁴)` from `0` to `1`; the one below, times
`π/2`, is `√2` times that integral, by Euler's own § 45. Hence the numerator has to be multiplied
by `√2`.

The other way to put the equation right is to give all the terms of the numerator the sign `+`:
`1 + 1/(2·5) + 1·3/(2·4·9) + ⋯` is `∫ dv/√(1 − v⁴)`, and the quotient is then `π/2` (`all_plus`).

**Limits.** The integral `∫ dv/√(1 − v⁴)` is taken in the arc of sine `v`.
-/

namespace Euler.E539

open Real Filter Topology Finset MeasureTheory intervalIntegral

/-- The coefficients `1, 1/2, 1·3/(2·4), …`. -/
@[euler "E539, 29"]
noncomputable def c (k : ℕ) : ℝ := ∏ i ∈ range k, (2 * (i : ℝ) + 1) / (2 * i + 2)

theorem c_succ (k : ℕ) : c (k + 1) = c k * ((2 * k + 1) / (2 * k + 2)) := prod_range_succ _ _

theorem c_nonneg (k : ℕ) : 0 ≤ c k := prod_nonneg fun _ _ ↦ by positivity

theorem c_anti (k : ℕ) : c (k + 1) ≤ c k := by
  rw [c_succ]
  refine mul_le_of_le_one_right (c_nonneg k) ?_
  rw [div_le_one (by positivity)]
  linarith

theorem choose_eq (k : ℕ) : Ring.choose (-1 / 2 : ℝ) k = (-1) ^ k * c k := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    have h := Ring.choose_smul_choose (-1 / 2 : ℝ) (Nat.le_succ k)
    rw [ih, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Ring.choose_one_right,
      Nat.choose_succ_self_right, nsmul_eq_mul] at h
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine mul_left_cancel₀ hk (h.trans ?_)
    rw [c_succ]
    push_cast
    field_simp
    ring

/-- The binomial series of `1/√(1 + u)`. -/
theorem binomial {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k * u ^ k)) atTop (𝓝 (1 / √(1 + u))) := by
  have h := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := -1 / 2)).hasSum (y := u)
    (by simpa using (eNorm_eq_ofReal h0).trans_lt (ENNReal.ofReal_lt_one.2 h1))
  have e : (1 + (0 + u)) ^ (-1 / 2 : ℝ) = 1 / √(1 + u) := by
    rw [zero_add, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg (by positivity),
      ← sqrt_eq_rpow, one_div]
  rw [e] at h
  refine h.tendsto_sum_nat.congr fun n ↦ sum_congr rfl fun k _ ↦ ?_
  simp only [binomialSeries_apply, choose_eq, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  ring

/-- The partial sums of an alternating series with decreasing terms. -/
theorem partial_bound {f : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k) (h : ∀ k, f (k + 1) ≤ f k) (n : ℕ) :
    0 ≤ ∑ k ∈ range n, (-1) ^ k * f k ∧ ∑ k ∈ range n, (-1) ^ k * f k ≤ f 0 := by
  induction n generalizing f with
  | zero => simp [h0]
  | succ n ih =>
    have := ih (f := fun k ↦ f (k + 1)) (fun k ↦ h0 _) (fun k ↦ h _)
    have e : ∑ k ∈ range (n + 1), (-1) ^ k * f k =
        f 0 - ∑ k ∈ range n, (-1) ^ k * f (k + 1) := by
      rw [sum_range_succ', pow_zero, one_mul, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
      exact congrArg _ (sum_congr rfl fun k _ ↦ by ring)
    rw [e]
    have := h 0
    constructor <;> linarith

/-- Integration of the binomial series term by term, up to a point where the argument may be `1`. -/
theorem integral_binomial {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x ∈ Set.Ioo a b, 0 ≤ g x ∧ g x < 1) :
    Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k * ∫ x in a..b, g x ^ k)) atTop
      (𝓝 (∫ x in a..b, 1 / √(1 + g x))) := by
  have hae : ∀ᵐ x : ℝ, x ∈ Set.uIoc a b → x ∈ Set.Ioo a b := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) b)] with x hx hx'
    rw [Set.uIoc_of_le hab] at hx'
    exact ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
  have key : Tendsto (fun n ↦ ∫ x in a..b, ∑ k ∈ range n, (-1) ^ k * (c k * g x ^ k)) atTop
      (𝓝 (∫ x in a..b, 1 / √(1 + g x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_ ?_ ?_
    · exact .of_forall fun n ↦ (by fun_prop : Continuous fun x ↦
        ∑ k ∈ range n, (-1) ^ k * (c k * g x ^ k)).aestronglyMeasurable
    · refine .of_forall fun n ↦ ?_
      filter_upwards [hae] with x hx hx'
      obtain ⟨h0, h1⟩ := h x (hx hx')
      have := partial_bound (f := fun k ↦ c k * g x ^ k)
        (fun k ↦ mul_nonneg (c_nonneg k) (pow_nonneg h0 k))
        (fun k ↦ mul_le_mul (c_anti k) (pow_le_pow_of_le_one h0 h1.le (Nat.le_succ k))
          (pow_nonneg h0 _) (c_nonneg k)) n
      rw [Real.norm_of_nonneg this.1]
      simpa [c] using this.2
    · exact intervalIntegrable_const
    · filter_upwards [hae] with x hx hx'
      obtain ⟨h0, h1⟩ := h x (hx hx')
      exact binomial h0 h1
  refine key.congr fun n ↦ ?_
  rw [integral_finsetSum fun k _ ↦ (by fun_prop : Continuous fun x ↦
    (-1 : ℝ) ^ k * (c k * g x ^ k)).intervalIntegrable _ _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **§ 45**: the series `1 − 1/(2·5) + 1·3/(2·4·9) − ⋯` is `∫ dx/√(1 + x⁴)`. -/
@[euler "E539, 29, 30"]
theorem numerator : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k / (4 * k + 1))) atTop
    (𝓝 (∫ x in (0 : ℝ)..1, 1 / √(1 + x ^ 4))) := by
  refine (integral_binomial (a := 0) (b := 1) (g := fun x ↦ x ^ 4) zero_le_one (by fun_prop)
    fun x hx ↦ ⟨by positivity, pow_lt_one₀ hx.1.le hx.2 (by norm_num)⟩).congr fun n ↦ ?_
  refine sum_congr rfl fun k _ ↦ ?_
  simp_rw [← pow_mul]
  rw [integral_pow]
  push_cast
  simp [div_eq_mul_inv]

/-- **§ 46**: the series `1 − 1²/2² + 1²·3²/(2²·4²) − ⋯`, times `π/2`, is `∫ dv/√(1 − v⁴)`, that is
`∫ ds/√(1 + vv)` in the arc `s` of sine `v`. -/
@[euler "E539, 30, 31"]
theorem denominator : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k) ^ 2) atTop
    (𝓝 (2 / π * ∫ s in (0 : ℝ)..π / 2, 1 / √(1 + sin s ^ 2))) := by
  refine ((integral_binomial (a := 0) (b := π / 2) (g := fun s ↦ sin s ^ 2) (by positivity)
    (by fun_prop) fun s hs ↦ ⟨by positivity, ?_⟩).const_mul (2 / π)).congr fun n ↦ ?_
  · have : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], hs.2⟩
    nlinarith [sin_sq_add_cos_sq s]
  · rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp_rw [← pow_mul]
    rw [show ∫ s in (0 : ℝ)..π / 2, sin s ^ (2 * k) = c k * (π / 2) from
      (E063.I_even k).trans (mul_comm _ _)]
    field_simp

/-- The arc of sine `x√2/√(1 + x⁴)`. -/
noncomputable def arc (x : ℝ) : ℝ := arctan (√2 * x + 1) + arctan (√2 * x - 1)

theorem hasDerivAt_arc (x : ℝ) : HasDerivAt arc (√2 * (1 + x ^ 2) / (1 + x ^ 4)) x := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hl : HasDerivAt (fun x ↦ √2 * x) √2 x := by simpa using (hasDerivAt_id x).const_mul √2
  refine ((hl.add_const 1).arctan.add (hl.sub_const 1).arctan).congr_deriv ?_
  have h4 : (√2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
  field_simp
  ring_nf
  simp only [h2, h4]
  ring

theorem sin_arc (x : ℝ) : sin (arc x) ^ 2 = 2 * x ^ 2 / (1 + x ^ 4) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h4 : (√2) ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]; norm_num
  have e1 := sq_sqrt (show 0 ≤ 1 + (√2 * x + 1) ^ 2 by positivity)
  have e2 := sq_sqrt (show 0 ≤ 1 + (√2 * x - 1) ^ 2 by positivity)
  rw [arc, sin_add, sin_arctan, sin_arctan, cos_arctan, cos_arctan]
  rw [show (√2 * x + 1) / √(1 + (√2 * x + 1) ^ 2) * (1 / √(1 + (√2 * x - 1) ^ 2)) +
    1 / √(1 + (√2 * x + 1) ^ 2) * ((√2 * x - 1) / √(1 + (√2 * x - 1) ^ 2)) =
    2 * √2 * x / (√(1 + (√2 * x + 1) ^ 2) * √(1 + (√2 * x - 1) ^ 2)) by ring, div_pow, mul_pow,
    mul_pow, mul_pow, e1, e2, h2,
    show (1 + (√2 * x + 1) ^ 2) * (1 + (√2 * x - 1) ^ 2) = 4 * (1 + x ^ 4) by
      linear_combination x ^ 4 * h4]
  field_simp
  ring

/-- **§ 45**: `∫ dv/√(1 − v⁴) = √2 ∫ dx/√(1 + x⁴)`, by `v = x√2/√(1 + x⁴)`. -/
@[euler "E539, 29, 30"]
theorem section_45 : ∫ s in (0 : ℝ)..π / 2, 1 / √(1 + sin s ^ 2) =
    √2 * ∫ x in (0 : ℝ)..1, 1 / √(1 + x ^ 4) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have a0 : arc 0 = 0 := by simp [arc, arctan_neg]
  have a1 : arc 1 = π / 2 := by
    have : √2 - 1 = (√2 + 1)⁻¹ := by
      field_simp
      linear_combination h2
    rw [arc, mul_one, this, arctan_inv_of_pos (by positivity)]
    ring
  have hc (x : ℝ) : 1 + x ^ 4 ≠ 0 := by positivity
  have key := integral_comp_mul_deriv (a := 0) (b := 1) (f := arc)
    (f' := fun x ↦ √2 * (1 + x ^ 2) / (1 + x ^ 4)) (g := fun s ↦ 1 / √(1 + sin s ^ 2))
    (fun x _ ↦ hasDerivAt_arc x) (Continuous.continuousOn (by fun_prop (disch := exact hc _)))
    (Continuous.div continuous_const (by fun_prop) fun s ↦ by positivity)
  rw [a0, a1] at key
  rw [← key, ← intervalIntegral.integral_const_mul]
  refine integral_congr fun x _ ↦ ?_
  have hs : √(1 + x ^ 4) ^ 2 = 1 + x ^ 4 := sq_sqrt (by positivity)
  have e : √(1 + sin (arc x) ^ 2) = (1 + x ^ 2) / √(1 + x ^ 4) := by
    rw [sin_arc, show 1 + 2 * x ^ 2 / (1 + x ^ 4) = ((1 + x ^ 2) / √(1 + x ^ 4)) ^ 2 by
      rw [div_pow, hs]; field_simp; ring, sqrt_sq (by positivity)]
  simp only [Function.comp_apply]
  rw [e]
  field_simp
  rw [hs]

/-- **§ 46, put right**: the quotient of the two series is `π/(2√2)`. -/
@[euler "E539, 31"]
theorem section_46 {N D : ℝ}
    (hN : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k / (4 * k + 1))) atTop (𝓝 N))
    (hD : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k) ^ 2) atTop (𝓝 D)) :
    N / D = π / (2 * √2) := by
  have hN' := tendsto_nhds_unique hN numerator
  have hD' := tendsto_nhds_unique hD denominator
  have hp : 0 < N := by
    rw [hN']
    refine intervalIntegral_pos_of_pos ((Continuous.div continuous_const (by fun_prop)
      fun x ↦ by positivity).intervalIntegrable _ _) (fun x ↦ by positivity) one_pos
  rw [section_45, ← hN'] at hD'
  rw [hD']
  field_simp

/-- **§ 46** as printed is false. -/
@[euler "E539, 31"]
theorem printed {N D : ℝ}
    (hN : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k / (4 * k + 1))) atTop (𝓝 N))
    (hD : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k) ^ 2) atTop (𝓝 D)) :
    N / D < π / 2 := by
  rw [section_46 hN hD]
  have : 1 < √2 := lt_sqrt_of_sq_lt (by norm_num)
  exact div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)

/-- The binomial series of `1/√(1 − u)`. -/
theorem binomial_plus {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    HasSum (fun k ↦ c k * u ^ k) (1 / √(1 - u)) := by
  have h := (one_add_rpow_hasFPowerSeriesOnBall_zero (a := -1 / 2)).hasSum (y := -u)
    (by simpa using (eNorm_eq_ofReal h0).trans_lt (ENNReal.ofReal_lt_one.2 h1))
  have e : (1 + (0 + -u)) ^ (-1 / 2 : ℝ) = 1 / √(1 - u) := by
    rw [zero_add, ← sub_eq_add_neg, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      rpow_neg (by linarith), ← sqrt_eq_rpow, one_div]
  rw [e] at h
  refine h.congr_fun fun k ↦ ?_
  simp only [binomialSeries_apply, choose_eq, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_pow]
  have : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(c k * u ^ k)) * this

/-- The series of the numerator with the signs `+` is `∫ dv/√(1 − v⁴)`, in the arc of sine `v`. -/
theorem numerator_plus : HasSum (fun k ↦ c k / (4 * k + 1))
    (∫ s in (0 : ℝ)..π / 2, 1 / √(1 + sin s ^ 2)) := by
  have hs : ∀ s ∈ Set.Ioo 0 (π / 2), 0 < cos s ∧ 0 < sin s := fun s hs ↦
    ⟨cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], hs.2⟩,
      sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, pi_pos])⟩
  have key : ∀ s ∈ Set.Ioo 0 (π / 2),
      HasSum (fun k ↦ c k * (sin s ^ (4 * k) * cos s)) (1 / √(1 + sin s ^ 2)) := by
    intro s h
    obtain ⟨h1, h2⟩ := hs s h
    have h3 := sin_sq_add_cos_sq s
    have h4 : sin s ^ 4 < 1 := by nlinarith [pow_pos h1 2, pow_pos h2 2]
    have e : 1 - sin s ^ 4 = cos s ^ 2 * (1 + sin s ^ 2) := by
      linear_combination (-(1 + sin s ^ 2)) * h3
    have h5 := (binomial_plus (by positivity) h4).mul_right (cos s)
    rw [e, sqrt_mul (by positivity), sqrt_sq h1.le] at h5
    have e2 : 1 / (cos s * √(1 + sin s ^ 2)) * cos s = 1 / √(1 + sin s ^ 2) := by
      field_simp
    rw [e2] at h5
    refine h5.congr_fun fun k ↦ ?_
    rw [pow_mul]
    ring
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 (π / 2))), s ∈ Set.Ioo 0 (π / 2) :=
    ae_restrict_mem measurableSet_Ioo
  have hi : IntegrableOn (fun s ↦ 1 / √(1 + sin s ^ 2)) (Set.Ioo 0 (π / 2)) := by
    have : Continuous fun s ↦ 1 / √(1 + sin s ^ 2) :=
      continuous_const.div (by fun_prop) fun s ↦ by positivity
    exact (this.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have h := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioo 0 (π / 2))) (F := fun k s ↦ c k * (sin s ^ (4 * k) * cos s))
    (fun k s ↦ c k * (sin s ^ (4 * k) * cos s))
    (fun k ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun k ↦ hae.mono fun s h ↦ by
      obtain ⟨h1, h2⟩ := hs s h
      have := c_nonneg k
      rw [norm_of_nonneg (by positivity)])
    (hae.mono fun s h ↦ (key s h).summable)
    (hi.congr (hae.mono fun s h ↦ (key s h).tsum_eq.symm))
    (hae.mono fun s h ↦ key s h)
  rw [intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo]
  refine h.congr_fun fun k ↦ ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_const_mul]
  have hd : ∀ s ∈ Set.uIcc 0 (π / 2), HasDerivAt (fun s ↦ sin s ^ (4 * k + 1) / (4 * k + 1))
      (sin s ^ (4 * k) * cos s) s := by
    intro s _
    refine (((hasDerivAt_sin s).pow (4 * k + 1)).div_const _).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _),
    sin_pi_div_two, sin_zero, one_pow, zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero,
    mul_one_div]

/-- **§ 46**, put right in the other way: with the signs `+` above, the quotient is `π/2`. -/
@[euler "E539, 31"]
theorem all_plus {N D : ℝ} (hN : HasSum (fun k ↦ c k / (4 * k + 1)) N)
    (hD : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * (c k) ^ 2) atTop (𝓝 D)) :
    N / D = π / 2 := by
  have h1 : 0 < ∫ s in (0 : ℝ)..π / 2, 1 / √(1 + sin s ^ 2) := by
    refine intervalIntegral_pos_of_pos (Continuous.intervalIntegrable
      (continuous_const.div (by fun_prop) fun s ↦ by positivity) _ _) (fun s ↦ by positivity)
      (by positivity)
  rw [hN.unique numerator_plus, tendsto_nhds_unique hD denominator]
  have := pi_pos
  field_simp

end Euler.E539
