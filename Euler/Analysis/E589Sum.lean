/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E059
public import Euler.Analysis.E589
import Euler.Attr

@[expose] public section

/-!
# Euler, E589: where the sum of sines is right (§ 29, pp. 71–72)

Leonhard Euler, « Investigatio valoris integralis ∫xᵐ⁻¹dx/(1 − 2xᵏ cos θ + x²ᵏ) a termino x = 0
usque ad x = ∞ extensi », Opuscula analytica 2 (1785), pp. 55–75.

**What the pages state.** The two series `sin η/m − sin 2η/(m+k) + sin 3η/(m+2k) − …` and
`sin η/(2k−m) − sin 2η/(3k−m) + …` have together the sum `π sin((1−m/k)η)/(k sin(mπ/k))`, for every
angle `η`.

**What this file proves.** This is right for `−π < η < π`, when `0 < m < 2k` and `m` is not `k`
(`section_29`). Outside these limits it fails (`Euler.Analysis.E589`): the angle must first be
brought between them by whole turns.

**The proof.** It is not Euler's. With `a = 1 − m/k`, the terms are integrals of
`cos a(η − t) cos nt` from `0` to `η`, but for a multiple of `sin aη`. The sum of the `cos nt` with
alternate signs is `±cos((N + ½)t)/(2 cos ½t)` (`kernel`), whose integral goes to nothing by the
lemma of Riemann and Lebesgue as long as `cos ½t` does not vanish. What is left is the series for
`π/sin aπ` of E59.
-/

open Real Filter Topology MeasureTheory intervalIntegral

namespace Euler.E589

/-- The alternate sum of the cosines. -/
theorem kernel (t : ℝ) (N : ℕ) :
    2 * cos (t / 2) * (1 / 2 - ∑ i ∈ Finset.range N, (-1) ^ i * cos (((i : ℝ) + 1) * t)) =
      (-1) ^ N * cos ((N + 1 / 2) * t) := by
  induction N with
  | zero => simp; ring_nf
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub, mul_sub, ih]
    have h : 2 * cos (t / 2) * cos (((N : ℝ) + 1) * t) =
        cos ((N + 1 / 2) * t) + cos (((N + 1 : ℕ) + 1 / 2) * t) := by
      have h1 : ((N : ℝ) + 1 / 2) * t = (N + 1) * t - t / 2 := by ring
      have h2 : (((N + 1 : ℕ) : ℝ) + 1 / 2) * t = (N + 1) * t + t / 2 := by push_cast; ring
      rw [h1, h2, cos_sub, cos_add]; ring
    rw [pow_succ]
    linear_combination (-(-1) ^ N) * h

/-- One term as an integral. -/
theorem integral_term {a n : ℝ} (h : n ^ 2 - a ^ 2 ≠ 0) (η : ℝ) :
    ∫ t in (0 : ℝ)..η, cos (a * (η - t)) * cos (n * t) =
      (n * sin (n * η) - a * sin (a * η)) / (n ^ 2 - a ^ 2) := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ (n * (cos (a * (η - t)) * sin (n * t)) +
      a * (sin (a * (η - t)) * cos (n * t))) / (n ^ 2 - a ^ 2))
      (cos (a * (η - t)) * cos (n * t)) t := by
    have h1 : HasDerivAt (fun t ↦ a * (η - t)) (-a) t := by
      simpa using ((hasDerivAt_id t).const_sub η).const_mul a
    have h2 : HasDerivAt (fun t ↦ n * t) n t := by simpa using (hasDerivAt_id t).const_mul n
    refine ((((h1.cos.mul h2.sin).const_mul n).add
      ((h1.sin.mul h2.cos).const_mul a)).div_const _).congr_deriv ?_
    rw [div_eq_iff h]; ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, cos_zero, sin_zero, sub_zero]
  ring

/-- The lemma of Riemann and Lebesgue, for the cosines of the kernel. -/
theorem tendsto_integral_cos {g : ℝ → ℝ} {η : ℝ} (hg : ContinuousOn g (Set.uIcc 0 η)) :
    Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..η, g t * cos ((N + 1 / 2) * t)) atTop (𝓝 0) := by
  have hi : Integrable (fun t ↦ (((Set.uIoc 0 η).indicator g t : ℝ) : ℂ)) := by
    refine Integrable.ofReal ?_
    exact (integrable_indicator_iff measurableSet_uIoc).2 (hg.intervalIntegrable.def')
  have h := Real.tendsto_integral_exp_smul_cocompact fun t ↦
    (((Set.uIoc 0 η).indicator g t : ℝ) : ℂ)
  have hw : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 / 2) / (2 * π)) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atTop_le_cocompact
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
  have h2 := (Complex.continuous_re.tendsto 0).comp (h.comp hw)
  rw [Complex.zero_re] at h2
  rw [tendsto_zero_iff_abs_tendsto_zero] at h2 ⊢
  refine h2.congr fun N ↦ ?_
  simp only [Function.comp_apply]
  rw [abs_integral_eq_abs_integral_uIoc, ← MeasureTheory.integral_indicator measurableSet_uIoc]
  congr 1
  have hint : Integrable fun v : ℝ ↦ Real.fourierChar (-(v * (((N : ℝ) + 1 / 2) / (2 * π)))) •
      (((Set.uIoc 0 η).indicator g v : ℝ) : ℂ) := by
    refine hi.mono (AEStronglyMeasurable.smul (Continuous.aestronglyMeasurable (by fun_prop)) hi.1)
      (.of_forall fun v ↦ ?_)
    rw [Circle.norm_smul]
  rw [← RCLike.re_eq_complex_re, ← integral_re hint]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [RCLike.re_eq_complex_re, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  have : 2 * π * -(t * (((N : ℝ) + 1 / 2) / (2 * π))) = -((N + 1 / 2) * t) := by
    field_simp
  rw [this, cos_neg]
  by_cases ht : t ∈ Set.uIoc 0 η <;> simp [ht, mul_comm]

/-- The series for `π/sin aπ`, with the terms in Euler's order. -/
theorem tendsto_cosec {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Tendsto (fun N ↦ 1 / a + 2 * a * ∑ i ∈ Finset.range N, (-1) ^ i / (((i : ℝ) + 1) ^ 2 - a ^ 2))
      atTop (𝓝 (π / sin (a * π))) := by
  have hs : Summable fun i : ℕ ↦ (-1 : ℝ) ^ i / (((i : ℝ) + 1) ^ 2 - a ^ 2) := by
    have h2 := ((summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left (1 / (1 - a ^ 2))
    refine Summable.of_norm_bounded h2 fun i ↦ ?_
    have h3 : 0 < 1 - a ^ 2 := by nlinarith
    have h4 : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by nlinarith [i.cast_nonneg (α := ℝ)]
    have h5 : 0 < ((i : ℝ) + 1) ^ 2 - a ^ 2 := by linarith
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg h5.le,
      div_mul_div_comm, one_mul]
    push_cast
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [sq_nonneg a]
  have hl := (hs.hasSum.tendsto_sum_nat.const_mul (2 * a)).const_add (1 / a)
  have h2 := (E059.corrected (p := 1) (q := 0) h0 h1).tendsto_sum_nat
  have h3 : Tendsto (fun J : ℕ ↦ 1 / (2 * (J : ℝ) + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
  have h4 := h2.add h3
  have h5 := hl.comp (tendsto_id.const_mul_atTop' (two_pos : 0 < 2))
  have e : (fun J : ℕ ↦ 1 / a + 2 * a * ∑ i ∈ Finset.range (2 * J),
      (-1) ^ i / (((i : ℝ) + 1) ^ 2 - a ^ 2)) = fun J : ℕ ↦
      (∑ j ∈ Finset.range J, ((1 + 0 : ℝ) / (2 * j * 1 + a) + (1 - 0) / ((2 * j + 1) * 1 - a) -
        (1 - 0) / ((2 * j + 1) * 1 + a) - (1 + 0) / ((2 * j + 2) * 1 - a))) + 1 / (2 * J + a) := by
    funext J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, show 2 * (J + 1) = 2 * J + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, mul_add, mul_add, ← add_assoc, ← add_assoc, ih]
      have hJ := J.cast_nonneg (α := ℝ)
      have p1 : (2 * J + 1) - a ≠ 0 := by linarith
      have p2 : (2 * J + 1) + a ≠ 0 := by positivity
      have p3 : (2 * J + 2) - a ≠ 0 := by linarith
      have p4 : (2 * J + 2) + a ≠ 0 := by positivity
      have q1 : 2 * a * ((-1) ^ (2 * J) / ((((2 * J : ℕ) : ℝ) + 1) ^ 2 - a ^ 2)) =
          1 / ((2 * J + 1) - a) - 1 / ((2 * J + 1) + a) := by
        rw [pow_mul, neg_one_sq, one_pow, div_sub_div _ _ p1 p2, sq_sub_sq]
        push_cast; rw [mul_comm (2 * (J : ℝ) + 1 + a)]; ring
      have q2 : 2 * a * ((-1) ^ (2 * J + 1) / ((((2 * J + 1 : ℕ) : ℝ) + 1) ^ 2 - a ^ 2)) =
          1 / ((2 * J + 2) + a) - 1 / ((2 * J + 2) - a) := by
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, div_sub_div _ _ p4 p3, sq_sub_sq]
        push_cast; ring_nf
      rw [q1, q2]
      set P := ∑ j ∈ Finset.range J, ((1 + 0 : ℝ) / (2 * j * 1 + a) +
        (1 - 0) / ((2 * j + 1) * 1 - a) - (1 - 0) / ((2 * j + 1) * 1 + a) -
        (1 + 0) / ((2 * j + 2) * 1 - a))
      clear_value P
      push_cast; ring
  have h6 := tendsto_nhds_unique h5 (by simpa only [e, Function.comp_def, id] using h4)
  rw [h6] at hl
  simpa using hl

/-- The sum, with `a = 1 − m/k` between `0` and `1`. -/
theorem tendsto_of_pos {a η : ℝ} (h0 : 0 < a) (h1 : a < 1) (hη : |η| < π) :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (-1) ^ i * sin (((i : ℝ) + 1) * η) *
      (2 * (i + 1) / (((i : ℝ) + 1) ^ 2 - a ^ 2))) atTop (𝓝 (π * sin (a * η) / sin (a * π))) := by
  obtain ⟨g1, g2⟩ := abs_lt.1 hη
  have hc : ∀ t ∈ Set.uIcc 0 η, 0 < cos (t / 2) := by
    intro t ht
    have := Set.uIcc_subset_Icc (a₂ := -|η|) (b₂ := |η|) ⟨by simp, by simp⟩
      ⟨neg_abs_le η, le_abs_self η⟩ ht
    exact cos_pos_of_mem_Ioo ⟨by linarith [this.1], by linarith [this.2]⟩
  have hn (i : ℕ) : ((i : ℝ) + 1) ^ 2 - a ^ 2 ≠ 0 := by
    have : 0 < ((i : ℝ) + 1) ^ 2 - a ^ 2 := by nlinarith [i.cast_nonneg (α := ℝ)]
    exact this.ne'
  have hR := tendsto_integral_cos (η := η) (g := fun t ↦ cos (a * (η - t)) / (2 * cos (t / 2)))
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by have := hc t ht; positivity)
  have hR' : Tendsto (fun N : ℕ ↦ (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..η,
      cos (a * (η - t)) / (2 * cos (t / 2)) * cos ((N + 1 / 2) * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero] at hR ⊢
    exact hR.congr fun N ↦ by simp [abs_mul]
  have hL := (hR'.const_mul (-2)).add ((tendsto_cosec h0 h1).mul_const (sin (a * η)))
  rw [show -2 * 0 + π / sin (a * π) * sin (a * η) = π * sin (a * η) / sin (a * π) by ring] at hL
  refine hL.congr fun N ↦ ?_
  have e1 : (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..η, cos (a * (η - t)) / (2 * cos (t / 2)) *
      cos ((N + 1 / 2) * t) = ∫ t in (0 : ℝ)..η, (1 / 2 * (cos (a * (η - t)) * cos (0 * t)) -
        ∑ i ∈ Finset.range N, (-1) ^ i * (cos (a * (η - t)) * cos (((i : ℝ) + 1) * t))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun t ht ↦ ?_
    have h2 := (hc t ht).ne'
    have h3 := kernel t N
    have h4 : ∑ i ∈ Finset.range N, (-1) ^ i * (cos (a * (η - t)) * cos (((i : ℝ) + 1) * t)) =
        cos (a * (η - t)) * ∑ i ∈ Finset.range N, (-1) ^ i * cos (((i : ℝ) + 1) * t) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [h4, zero_mul, cos_zero, mul_one]
    calc (-1) ^ N * (cos (a * (η - t)) / (2 * cos (t / 2)) * cos ((N + 1 / 2) * t))
        = cos (a * (η - t)) / (2 * cos (t / 2)) * ((-1) ^ N * cos ((N + 1 / 2) * t)) := by ring
      _ = _ := by rw [← h3]; field_simp
  rw [e1, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_term (by simpa using h0.ne'), intervalIntegral.integral_finsetSum
      fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [intervalIntegral.integral_const_mul, integral_term (hn _)]
  have e2 : ∑ i ∈ Finset.range N, (-1) ^ i * sin (((i : ℝ) + 1) * η) *
      (2 * (i + 1) / (((i : ℝ) + 1) ^ 2 - a ^ 2)) =
      2 * ∑ i ∈ Finset.range N, (-1) ^ i * (((i + 1) * sin (((i : ℝ) + 1) * η) -
        a * sin (a * η)) / (((i : ℝ) + 1) ^ 2 - a ^ 2)) +
      2 * a * sin (a * η) * ∑ i ∈ Finset.range N, (-1) ^ i / (((i : ℝ) + 1) ^ 2 - a ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e2]
  field_simp
  ring

/-- **§ 29, pp. 71–72**: the sum is right for `−π < η < π`. -/
@[euler "E589, 71-72"]
theorem section_29 {m k η : ℝ} (hm : 0 < m) (hm2 : m < 2 * k) (hmk : m ≠ k) (hη : |η| < π) :
    Tendsto (partialSum m k η) atTop (𝓝 (value m k η)) := by
  have hk : 0 < k := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - m / k := ⟨_, rfl⟩
  have hma : m = k * (1 - a) := by rw [ha]; field_simp; ring
  have a1 : a < 1 := by rw [ha]; have : 0 < m / k := by positivity
                        linarith
  have a2 : -1 < a := by
    have : m / k < 2 := (div_lt_iff₀ hk).2 hm2
    linarith
  have a0 : a ≠ 0 := by rintro rfl; exact hmk (by linarith)
  have key : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (-1) ^ i * sin (((i : ℝ) + 1) * η) *
      (2 * (i + 1) / (((i : ℝ) + 1) ^ 2 - a ^ 2))) atTop
      (𝓝 (π * sin (a * η) / sin (a * π))) := by
    rcases lt_or_gt_of_ne a0 with h | h
    · have := tendsto_of_pos (a := -a) (by linarith) (by linarith) hη
      simpa only [neg_sq, neg_mul, sin_neg, mul_neg, neg_div_neg_eq] using this
    · exact tendsto_of_pos h a1 hη
  have hv : value m k η = 1 / k * (π * sin (a * η) / sin (a * π)) := by
    rw [value, ← ha, show m * π / k = π - a * π by rw [hma]; field_simp, sin_pi_sub]
    ring
  rw [hv]
  refine (key.const_mul (1 / k)).congr fun N ↦ ?_
  rw [partialSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.cast_nonneg (α := ℝ)
  have p1 : (i : ℝ) + 1 - a ≠ 0 := by linarith
  have p2 : (i : ℝ) + 1 + a ≠ 0 := by linarith
  rw [show m + i * k = k * (i + 1 - a) by rw [hma]; ring,
    show (i + 2) * k - m = k * (i + 1 + a) by rw [hma]; ring, sq_sub_sq]
  field_simp
  ring

end Euler.E589
