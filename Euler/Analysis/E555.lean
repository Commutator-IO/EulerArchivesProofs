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
# Euler, E555: a wrong exponent in the interpolation of the sine (§§ 30–34, pp. 184–188)

Leonhard Euler, « De eximio usu methodi interpolationum in serierum doctrina », Opuscula analytica
1 (1783), pp. 157–210.

**What the pages state.** The infinite product `𝔄` of the factors `(n+i−ω)(n+i+ω)/(i(2n+i))`,
`i = 1, 2, 3, …`, is said to be `1 : (n−ω)∫z^{n−ω}dz(1−z)^{n−ω−1}`. From this Euler obtains, for
`n = 1/2`, a curve through the points of the line of sines, and in §§ 33 and 34 he says that it may
well be another line.

**What this file proves.** The second exponent should be `n+ω−1`: the product is
`1 : (n+ω)∫z^{n−ω}dz(1−z)^{n+ω−1}` (`section_30`). As printed it is false, for instance for
`n = 3/2`, `ω = 1/2`, where the product is `3` and not `2` (`section_30_printed`). With the right
exponent, the curve of § 34 for `n = 1/2` is the line of sines itself (`section_34`).


**A sign in § 24 (p. 176).** The difference of the two imaginary powers is taken in the wrong order;
for `n = 1/2` the right one gives the sum `t/(1 + tt)` (`section_24`), and the printed one its
opposite.

**Limits.** In `section_34` the sum `(π/8ω) tang ωπ` of the series of § 32 is taken from the text,
not proved. -/

namespace Euler.E555

open Real MeasureTheory intervalIntegral Filter Topology

/-- Euler's integral of the first kind. -/
theorem integral_beta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ z in (0 : ℝ)..1, z ^ (a - 1) * (1 - z) ^ (b - 1) = Gamma a * Gamma b / Gamma (a + b) := by
  have h : Gamma a * Gamma b / Gamma (a + b) = (Complex.betaIntegral a b).re :=
    ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb
  rw [h, Complex.betaIntegral]
  have e : ∫ z in (0 : ℝ)..1, (z : ℂ) ^ ((a : ℂ) - 1) * (1 - (z : ℂ)) ^ ((b : ℂ) - 1) =
      ∫ z in (0 : ℝ)..1, ((z ^ (a - 1) * (1 - z) ^ (b - 1) : ℝ) : ℂ) := by
    refine integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hz
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hz.1, Complex.ofReal_cpow (sub_nonneg.2 hz.2)]
    push_cast
    rfl
  rw [e, intervalIntegral.integral_ofReal, Complex.ofReal_re]

/-- The product of `(a+i)(b+i)/(i(a+b+i))` for `i = 1, …, N` tends to
`Γ(a+b+1)/(Γ(a+1)Γ(b+1))`. -/
theorem tendsto_product (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N,
      (a + (i + 1)) * (b + (i + 1)) / ((i + 1) * (a + b + (i + 1)))) atTop
      (𝓝 (Gamma (a + b + 1) / (Gamma (a + 1) * Gamma (b + 1)))) := by
  have h := (((GammaSeq_tendsto_Gamma (a + b)).const_mul (a + b)).div
    (((GammaSeq_tendsto_Gamma a).const_mul a).mul ((GammaSeq_tendsto_Gamma b).const_mul b))
    (by have := Gamma_pos_of_pos ha; have := Gamma_pos_of_pos hb; positivity))
  rw [← Gamma_add_one (by positivity), ← Gamma_add_one ha.ne', ← Gamma_add_one hb.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN : (0 : ℝ) < N := by exact_mod_cast hN
  have pr : ∀ s : ℝ, 0 < s → s * GammaSeq s N =
      N ^ s * N.factorial / ∏ i ∈ Finset.range N, (s + (i + 1)) := by
    intro s hs
    have : 0 < ∏ i ∈ Finset.range N, (s + ((i : ℝ) + 1)) :=
      Finset.prod_pos fun i _ ↦ by positivity
    rw [GammaSeq, Finset.prod_range_succ']
    push_cast
    rw [add_zero]
    field_simp
  simp only [Pi.div_apply]
  rw [pr _ (by positivity), pr a ha, pr b hb, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, rpow_add hN]
  have hf : ∏ i ∈ Finset.range N, ((i : ℝ) + 1) = N.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  rw [hf]
  have k : ∀ s : ℝ, 0 < s → 0 < ∏ i ∈ Finset.range N, (s + ((i : ℝ) + 1)) :=
    fun s hs ↦ Finset.prod_pos fun i _ ↦ by positivity
  have k1 := k a ha
  have k2 := k b hb
  have k3 := k (a + b) (by positivity)
  have k4 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have k5 := rpow_pos_of_pos hN a
  have k6 := rpow_pos_of_pos hN b
  field_simp

/-- § 30, p. 184, with the exponent `n+ω−1` in the place of `n−ω−1`. -/
@[euler "E555, 184"]
theorem section_30 (n ω : ℝ) (h : |ω| < n) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N,
      (n + (i + 1) - ω) * (n + (i + 1) + ω) / ((i + 1) * (2 * n + (i + 1)))) atTop
      (𝓝 (1 / ((n + ω) * ∫ z in (0 : ℝ)..1, z ^ (n - ω) * (1 - z) ^ (n + ω - 1)))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have ha : 0 < n - ω := by linarith
  have hb : 0 < n + ω := by linarith
  have e := integral_beta (n - ω + 1) (n + ω) (by linarith) hb
  rw [add_sub_cancel_right] at e
  have ht := tendsto_product (n - ω) (n + ω) ha hb
  have g1 := Gamma_pos_of_pos hb
  have g2 := Gamma_pos_of_pos (show 0 < n - ω + 1 by linarith)
  have g3 := Gamma_pos_of_pos (show 0 < n - ω + 1 + (n + ω) by linarith)
  rw [e]
  convert ht using 2
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1 <;> ring
  · rw [Gamma_add_one hb.ne', show n - ω + (n + ω) + 1 = n - ω + 1 + (n + ω) by ring]
    field_simp

/-- As printed the statement is false for `n = 3/2`, `ω = 1/2`: the product is `3`, the printed
expression is `2`. -/
@[euler "E555, 184"]
theorem section_30_printed :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ Finset.range N,
      ((3 / 2 : ℝ) + (i + 1) - 1 / 2) * (3 / 2 + (i + 1) + 1 / 2) /
        ((i + 1) * (2 * (3 / 2) + (i + 1)))) atTop (𝓝 3) ∧
      1 / ((3 / 2 - 1 / 2 : ℝ) *
        ∫ z in (0 : ℝ)..1, z ^ (3 / 2 - 1 / 2 : ℝ) * (1 - z) ^ (3 / 2 - 1 / 2 - 1 : ℝ)) = 2 := by
  constructor
  · have h := tendsto_product 1 2 one_pos two_pos
    have g3 : Gamma (1 + 1) = 1 := by rw [Gamma_add_one one_ne_zero, Gamma_one, mul_one]
    have g4 : Gamma (2 + 1) = 2 := by
      rw [Gamma_add_one two_ne_zero, show (2 : ℝ) = 1 + 1 by norm_num, g3]
      norm_num
    have g5 : Gamma (1 + 2 + 1) = 6 := by
      rw [Gamma_add_one (by norm_num), show (1 : ℝ) + 2 = 2 + 1 by norm_num, g4]
      norm_num
    rw [g3, g4, g5, show (6 : ℝ) / (1 * 2) = 3 by norm_num] at h
    refine h.congr fun N ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1 <;> ring
  · norm_num

/-- § 34, p. 188, for `n = 1/2`, with the right exponent. The equation of § 30 then reads
`(n y : (n−ω)ω) ∫ z^{n−ω}dz(1−z)^{n+ω−1} =` the series, whose sum is `(π/2ω) tang ωπ`; its solution
is `y = sin ωπ`. -/
@[euler "E555, 188"]
theorem section_34 (ω y : ℝ) (h : |ω| < 1 / 2) (h0 : ω ≠ 0)
    (hy : 1 / 2 * y / ((1 / 2 - ω) * ω) *
      ∫ z in (0 : ℝ)..1, z ^ (1 / 2 - ω) * (1 - z) ^ (1 / 2 + ω - 1) =
        π / (2 * ω) * tan (ω * π)) : y = sin (ω * π) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hπ := pi_pos
  have ha : 0 < 1 / 2 - ω := by linarith
  have e := integral_beta (1 / 2 - ω + 1) (1 / 2 + ω) (by linarith) (by linarith)
  have hc : 0 < cos (ω * π) := cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have g := Gamma_mul_Gamma_one_sub (1 / 2 + ω)
  rw [show π * (1 / 2 + ω) = ω * π + π / 2 by ring, sin_add_pi_div_two,
    show 1 - (1 / 2 + ω) = 1 / 2 - ω by ring] at g
  rw [add_sub_cancel_right, Gamma_add_one ha.ne',
    show 1 / 2 - ω + 1 + (1 / 2 + ω) = 1 + 1 by ring, Gamma_add_one one_ne_zero, Gamma_one,
    mul_assoc, mul_comm (Gamma _), g, mul_one, div_one] at e
  rw [e, tan_eq_sin_div_cos] at hy
  have hd : 1 - 2 * ω ≠ 0 := by linarith
  field_simp at hy
  linarith

/-- **§ 24, p. 176**: the difference of the two powers, for `n = 1/2`. The terms of the series are
`t − t³ + …`, that is `t/(1 + tt)`; the page has the two powers in the opposite order. -/
@[euler "E555, 176"]
theorem section_24 (t : ℝ) :
    ((1 - t * Complex.I)⁻¹ - (1 + t * Complex.I)⁻¹) / (2 * Complex.I) =
      ((t / (1 + t ^ 2) : ℝ) : ℂ) := by
  have h0 : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
  have e : (1 - t * Complex.I) * (1 + t * Complex.I) = 1 + (t : ℂ) ^ 2 := by
    linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
  have h1 : 1 - t * Complex.I ≠ 0 := left_ne_zero_of_mul (e ▸ h0)
  have h2 : 1 + t * Complex.I ≠ 0 := right_ne_zero_of_mul (e ▸ h0)
  have hI := Complex.I_ne_zero
  push_cast
  rw [inv_sub_inv h1 h2, e]
  field_simp
  ring

end Euler.E555
