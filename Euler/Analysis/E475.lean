/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E464
import Euler.Attr

@[expose] public section

/-!
# Euler, E475: a sum of two arcs (Theorem 3, p. 64)

Leonhard Euler, « Speculationes analyticae », Novi Commentarii academiae scientiarum Petropolitanae
20 (1776), pp. 59–79.

**What the page states.** `½ arctan (p + q) + ½ arctan (p − q) = ½ arctan (2p/(1 − pp + qq))`, which
is the value of an integral.

**What this file proves.** This is right when `pp − qq < 1` (`right`). When `pp − qq > 1` and
`p > 0`, half a semicircle has to be added (`corrected`), as for `p = 2`, `q = 1`
(`example_two_one`).

**The integrals.** From `x = 0` to `x = 1` the integral of `sin (p lx) cos (q lx)/lx` is the sum of
the two arcs, for all real `p` and `q` (`theorem_three`), and so Theorem 1 is right (`theorem_one`)
and Theorem 3 only for `pp − qq < 1`. Theorem 2, the integral of `sin (p lx) sin (q lx)/lx`, is
right for all `p` and `q` (`theorem_two`).
-/

open Real Filter Topology

namespace Euler.E475

/-- **p. 64**: the case `pp − qq < 1`. -/
@[euler "E475, 64"]
theorem right {p q : ℝ} (h : p ^ 2 - q ^ 2 < 1) :
    arctan (p + q) / 2 + arctan (p - q) / 2 = arctan (2 * p / (1 - p ^ 2 + q ^ 2)) / 2 := by
  rw [← add_div, arctan_add (by linarith [show (p + q) * (p - q) = p ^ 2 - q ^ 2 by ring])]
  congr 3 <;> ring

/-- **p. 64**: the case `pp − qq > 1`, `p > 0`. -/
@[euler "E475, 64"]
theorem corrected {p q : ℝ} (h : 1 < p ^ 2 - q ^ 2) (hp : 0 < p) :
    arctan (p + q) / 2 + arctan (p - q) / 2 =
      arctan (2 * p / (1 - p ^ 2 + q ^ 2)) / 2 + π / 2 := by
  have h1 : 1 < (p + q) * (p - q) := by linarith [show (p + q) * (p - q) = p ^ 2 - q ^ 2 by ring]
  have h0 : 0 < p + q := by
    by_contra hn
    push Not at hn
    nlinarith
  rw [← add_div, arctan_add_eq_add_pi h1 h0, add_div]
  congr 3
  ring

/-- **p. 64**: `p = 2`, `q = 1`. The rule gives a negative number, and the sum is positive. -/
@[euler "E475, 64"]
theorem example_two_one : arctan (2 * 2 / (1 - 2 ^ 2 + 1 ^ 2)) / 2 < 0 ∧
    0 < arctan (2 + 1) / 2 + arctan (2 - 1) / 2 := by
  have h1 : arctan (2 * 2 / (1 - 2 ^ 2 + 1 ^ 2)) < 0 := arctan_lt_zero.2 (by norm_num)
  have h2 : 0 < arctan (2 + 1) := arctan_pos.2 (by norm_num)
  have h3 : 0 < arctan (2 - 1) := arctan_pos.2 (by norm_num)
  exact ⟨div_neg_of_neg_of_pos h1 two_pos, add_pos (half_pos h2) (half_pos h3)⟩

theorem moments (t : ℝ) : ∫ x in (0 : ℝ)..1, cos (t * log x) = 1 / (1 + t ^ 2) ∧
    ∫ x in (0 : ℝ)..1, sin (t * log x) = -t / (1 + t ^ 2) := by
  have h0 : 0 < 1 + t ^ 2 := by positivity
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x ↦ t * log x) (t / x) x := fun x hx ↦
    ((hasDerivAt_log hx.1.ne').const_mul t).congr_deriv (by rw [div_eq_mul_inv])
  have hint {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
      IntervalIntegrable f MeasureTheory.volume 0 1 :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa using hb x)
  have hl {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1 + |t|) :
      Tendsto (fun x ↦ x * f x / (1 + t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ |x| * (1 + |t|) / (1 + t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun x : ℝ ↦ |x| * (1 + |t|) / (1 + t ^ 2) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun x ↦ ?_) h1
    rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos h0]
    gcongr
    exact hb x
  have hr {f : ℝ → ℝ} (hf : ContinuousAt f 1) :
      Tendsto (fun x ↦ x * f x / (1 + t ^ 2)) (𝓝[<] 1) (𝓝 (1 * f 1 / (1 + t ^ 2))) :=
    ((continuousAt_id.mul hf).div_const _).tendsto.mono_left nhdsWithin_le_nhds
  have hc : ContinuousAt (fun x : ℝ ↦ t * log x) 1 :=
    continuousAt_const.mul (continuousAt_log one_ne_zero)
  have hs (x : ℝ) : |t * sin (t * log x)| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (abs_sin_le_one _)
  have hs' (x : ℝ) : |t * cos (t * log x)| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (abs_cos_le_one _)
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto one_pos (fun x hx ↦ ?_)
      (hint (by fun_prop) fun x ↦ abs_cos_le_one _)
      (hl (f := fun x ↦ cos (t * log x) + t * sin (t * log x)) fun x ↦
        (abs_add_le _ _).trans (add_le_add (abs_cos_le_one _) (hs x)))
      (hr ((continuous_cos.continuousAt.comp hc).add
        (continuousAt_const.mul (continuous_sin.continuousAt.comp hc))))]
    · simp
    · refine (((hasDerivAt_id' x).mul ((hd x hx).cos.add ((hd x hx).sin.const_mul t))).div_const
        (1 + t ^ 2)).congr_deriv ?_
      have := hx.1.ne'
      simp only [Pi.add_apply]
      field_simp
      ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto one_pos (fun x hx ↦ ?_)
      (hint (by fun_prop) fun x ↦ abs_sin_le_one _)
      (hl (f := fun x ↦ sin (t * log x) - t * cos (t * log x)) fun x ↦
        (abs_sub _ _).trans (add_le_add (abs_sin_le_one _) (hs' x)))
      (hr ((continuous_sin.continuousAt.comp hc).sub
        (continuousAt_const.mul (continuous_cos.continuousAt.comp hc))))]
    · simp
    · refine (((hasDerivAt_id' x).mul ((hd x hx).sin.sub ((hd x hx).cos.const_mul t))).div_const
        (1 + t ^ 2)).congr_deriv ?_
      have := hx.1.ne'
      simp only [Pi.sub_apply]
      field_simp
      ring

/-- **p. 64**: the integral of Theorem 3 is the sum of the two arcs, for all `p` and `q`. -/
@[euler "E475, 64"]
theorem theorem_three (p q : ℝ) : ∫ x in (0 : ℝ)..1, sin (p * log x) * cos (q * log x) / log x =
    arctan (p + q) / 2 + arctan (p - q) / 2 := by
  wlog hp : 0 ≤ p generalizing p
  · have h := this (-p) (by linarith)
    simp only [neg_mul, sin_neg, neg_div, intervalIntegral.integral_neg] at h
    rw [show -p + q = -(p - q) by ring, show -p - q = -(p + q) by ring, arctan_neg,
      arctan_neg] at h
    linarith
  have h1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, sin (p * log x) * cos (q * log x) / log x =
      ∫ t in (q - p)..(q + p), cos (t * log x) / 2 := by
    intro x hx
    have hl : log x ≠ 0 := (log_neg hx.1 hx.2).ne
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_right _ hl, integral_cos,
      sub_mul, add_mul, sin_add, sin_sub, smul_eq_mul]
    field_simp
    ring
  rw [E464.integral_congr_Ioo h1, E464.swap_bounded (M := 1) (by fun_prop) (by linarith)
    fun x _ t _ ↦ ?_]
  · simp only [intervalIntegral.integral_div, (moments _).1, integral_one_div_one_add_sq]
    rw [show q - p = -(p - q) by ring, arctan_neg, add_comm q]
    ring
  · rw [abs_div, abs_two]
    linarith [abs_cos_le_one (t * log x)]

/-- **p. 60**: Theorem 1. -/
@[euler "E475, 60"]
theorem theorem_one (n : ℝ) : ∫ x in (0 : ℝ)..1, sin (n * log x) / log x = arctan n := by
  have h := theorem_three n 0
  simp only [zero_mul, cos_zero, mul_one, add_zero, sub_zero, add_halves] at h
  exact h

/-- **pp. 62–63**: Theorem 2. -/
@[euler "E475, 63"]
theorem theorem_two (p q : ℝ) : ∫ x in (0 : ℝ)..1, sin (p * log x) * sin (q * log x) / log x =
    1 / 4 * log ((1 + (p - q) ^ 2) / (1 + (p + q) ^ 2)) := by
  wlog hq : 0 ≤ q generalizing q
  · have h := this (-q) (by linarith)
    simp only [neg_mul, sin_neg, mul_neg, neg_div, intervalIntegral.integral_neg] at h
    rw [sub_neg_eq_add, ← sub_eq_add_neg, log_div (by positivity) (by positivity)] at h
    rw [log_div (by positivity) (by positivity)]
    linarith
  have h1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, sin (p * log x) * sin (q * log x) / log x =
      ∫ t in (p - q)..(p + q), sin (t * log x) / 2 := by
    intro x hx
    have hl : log x ≠ 0 := (log_neg hx.1 hx.2).ne
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_right _ hl, integral_sin,
      sub_mul, add_mul, cos_add, cos_sub, smul_eq_mul]
    field_simp
    ring
  have h2 : ∀ t : ℝ, HasDerivAt (fun t ↦ -log (1 + t ^ 2) / 4) (-t / (1 + t ^ 2) / 2) t := by
    intro t
    have h3 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    refine ((h3.log (by positivity)).neg.div_const 4).congr_deriv ?_
    field_simp
    ring
  rw [E464.integral_congr_Ioo h1, E464.swap_bounded (M := 1) (by fun_prop) (by linarith)
    fun x _ t _ ↦ ?_]
  · simp only [intervalIntegral.integral_div, (moments _).2]
    rw [← intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ h2 t) (Continuous.intervalIntegrable (by
        refine (continuous_neg.div (by fun_prop) fun t ↦ ?_).div_const 2
        positivity) _ _), log_div (by positivity) (by positivity)]
    ring
  · rw [abs_div, abs_two]
    linarith [abs_sin_le_one (t * log x)]

end Euler.E475
