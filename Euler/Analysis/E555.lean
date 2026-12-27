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

**The sum of § 32 (p. 187).** `1/(1 − 4ωω) + 1/(9 − 4ωω) + 1/(25 − 4ωω) + … = (π/8ω) tang ωπ`, which
Euler takes from another work, is right (`section_32`). -/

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

/-- **§ 32, p. 187**: the sum of the series, from that of the cotangent and
`tang z = cot z − 2 cot 2z`. -/
@[euler "E555, 187"]
theorem section_32 {ω : ℝ} (h : |ω| < 1 / 2) (h0 : ω ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / ((2 * n + 1) ^ 2 - 4 * ω ^ 2)) (π / (8 * ω) * tan (ω * π)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hπ := pi_pos
  -- the series of the cotangent, for a real number less than `1`
  have cot (x : ℝ) (hx : |x| < 1) (hx0 : x ≠ 0) : HasSum
      (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2 - x ^ 2)) ((1 / x - π * Real.cot (π * x)) / (2 * x)) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    have hz : (x : ℂ) ∈ Complex.integerComplement := by
      rintro ⟨n, hn⟩
      have hn' : (n : ℝ) = x := by exact_mod_cast hn
      have a1 : (-1 : ℤ) < n := by
        have : (-1 : ℝ) < n := hn' ▸ h1
        exact_mod_cast this
      have a2 : n < (1 : ℤ) := by
        have : (n : ℝ) < 1 := hn' ▸ h2
        exact_mod_cast this
      have : n = 0 := by omega
      rw [this] at hn'
      exact hx0 (by simpa using hn'.symm)
    have hs := (summable_cotTerm hz).hasSum
    have e : (∑' n : ℕ, cotTerm (x : ℂ) n) = ((π * Real.cot (π * x) - 1 / x : ℝ) : ℂ) := by
      push_cast
      exact (cot_series_rep' hz).symm
    rw [e] at hs
    have hr : HasSum (fun n : ℕ ↦ 1 / (x - ((n : ℝ) + 1)) + 1 / (x + ((n : ℝ) + 1)))
        (π * Real.cot (π * x) - 1 / x) := by
      rw [← Complex.hasSum_ofReal]
      convert hs using 2 with n
      simp [cotTerm]
    convert (hr.mul_left (-1 / (2 * x))) using 1
    · ext n
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have b1 : x - ((n : ℝ) + 1) ≠ 0 := by linarith
      have b2 : x + ((n : ℝ) + 1) ≠ 0 := by linarith
      have b3 : ((n : ℝ) + 1) ^ 2 - x ^ 2 ≠ 0 := by
        rw [show ((n : ℝ) + 1) ^ 2 - x ^ 2 = -((x - (n + 1)) * (x + (n + 1))) by ring]
        exact neg_ne_zero.2 (mul_ne_zero b1 b2)
      field_simp
      ring
    · field_simp
      ring
  have t := cot (2 * ω) (by rw [abs_mul, abs_two]; linarith) (by simpa using h0)
  have u := (cot ω (by linarith) h0).mul_left (1 / 4)
  have o := (t.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).hasSum
  have u' : HasSum (fun k : ℕ ↦ 1 / ((((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 - (2 * ω) ^ 2))
      (1 / 4 * ((1 / ω - π * Real.cot (π * ω)) / (2 * ω))) := by
    refine u.congr_fun fun k ↦ ?_
    push_cast
    rw [show (2 * (k : ℝ) + 1 + 1) ^ 2 - (2 * ω) ^ 2 = 4 * ((k + 1) ^ 2 - ω ^ 2) by ring,
      one_div_mul_one_div_rev, mul_comm]
  have hv := (HasSum.even_add_odd (f := fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2 - (2 * ω) ^ 2)) o
    u').unique t
  have hs : sin (π * ω) ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact (sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)).ne
    · exact (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne'
  have hc : cos (π * ω) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩).ne'
  rw [← eq_sub_iff_add_eq] at hv
  rw [hv] at o
  convert o using 1
  · ext n
    simp only [Function.comp_apply]
    push_cast
    congr 1
    ring
  · rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, tan_eq_sin_div_cos, mul_comm ω π,
      show π * (2 * ω) = 2 * (π * ω) by ring, sin_two_mul, cos_two_mul]
    field_simp
    linear_combination (32 * π * ω) * sin_sq_add_cos_sq (π * ω)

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
