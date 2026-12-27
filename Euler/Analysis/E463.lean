/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E254
public import Euler.Analysis.E464
import Euler.Attr

@[expose] public section

/-!
# Euler, E463: a wrong reduction (§ 12, p. 40)

Leonhard Euler, « De valore formulae integralis `∫ (z^(λ−ω) ± z^(λ+ω))/(1 ± z^(2λ)) (dz/z)(lz)^μ`
casu quo post integrationem ponitur `z = 1` », Novi Commentarii academiae scientiarum
Petropolitanae 19 (1775), pp. 30–65.

**What the page states.** For `λ = 3`, from `z = 0` to `z = 1`, the integrals of
`−z(1 + zz) lz/(1 − z⁶)` and of `−z lz/(1 − zz + z⁴)` are equal, with the value `ππ/27`.

**What this file proves.** The first is `ππ/27` (`first`). The second is smaller (`second`): it is
`(1 + zz)/(1 + z⁶)`, and not `(1 + zz)/(1 − z⁶)`, that reduces to `1/(1 − zz + z⁴)`.

**The formula of § 7** is right for all real `λ` and `ω` with `ω` between `−λ` and `λ`
(`section_7`). The proof writes `lz/(z − 1)` as an integral, which makes the whole a product of two
integrals of E254.
-/

namespace Euler.E463

open Real MeasureTheory intervalIntegral

theorem basel_multiples {q : ℕ} (hq : 0 < q) :
    HasSum (fun k : ℕ ↦ 1 / (((q * k + (q - 1) : ℕ) : ℝ) + 1) ^ (1 + 1))
      (π ^ 2 / 6 / q ^ 2) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  refine (h.div_const ((q : ℝ) ^ 2)).congr_fun fun k ↦ ?_
  have e : ((q * k + (q - 1) : ℕ) : ℝ) + 1 = q * (k + 1) := by
    have : q * k + (q - 1) + 1 = q * (k + 1) := by
      rw [mul_add]
      omega
    exact_mod_cast this
  rw [e]
  have : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The integral of `−z^(q−1) lz/(1 − z^q)` is `ππ/(6qq)`. -/
theorem multiples {q : ℕ} (hq : 0 < q) :
    ∫ z in (0 : ℝ)..1, z ^ (q - 1) / (1 - z ^ q) * -log z = π ^ 2 / 6 / q ^ 2 := by
  have h := E464.sum_moments (c := fun _ ↦ 1) (e := fun k ↦ q * k + (q - 1))
    (G := fun z ↦ z ^ (q - 1) / (1 - z ^ q)) 1 (by simp) (basel_multiples hq).summable
    fun z hz ↦ ?_
  · simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
    exact h.unique (basel_multiples hq)
  · have h1 := (hasSum_geometric_of_lt_one (pow_nonneg hz.1.le q)
      (pow_lt_one₀ hz.1.le hz.2 hq.ne')).mul_left (z ^ (q - 1))
    rw [← div_eq_mul_inv] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [pow_add, pow_mul]
    ring

theorem integrable_multiples {q : ℕ} (hq : 0 < q) :
    IntervalIntegrable (fun z : ℝ ↦ z ^ (q - 1) / (1 - z ^ q) * -log z) volume 0 1 := by
  by_contra h
  have h1 := multiples hq
  rw [integral_undef h] at h1
  have : (0 : ℝ) < π ^ 2 / 6 / q ^ 2 := by positivity
  linarith

theorem split {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    -z * (1 + z ^ 2) * log z / (1 - z ^ 6) =
      z ^ (2 - 1) / (1 - z ^ 2) * -log z - z ^ (6 - 1) / (1 - z ^ 6) * -log z := by
  have h1 : 1 - z ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_one₀ hz.1.le hz.2 two_ne_zero)).ne'
  have h2 : 1 - z ^ 6 ≠ 0 := (sub_pos.2 (pow_lt_one₀ hz.1.le hz.2 (by norm_num))).ne'
  norm_num
  field_simp
  ring

theorem integrable_first :
    IntervalIntegrable (fun z : ℝ ↦ -z * (1 + z ^ 2) * log z / (1 - z ^ 6)) volume 0 1 := by
  have h := (integrable_multiples (q := 2) (by norm_num)).sub
    (integrable_multiples (q := 6) (by norm_num))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h ⊢
  exact h.congr_fun (fun z hz ↦ (split hz).symm) measurableSet_Ioo

/-- **§ 12**: the first integral is `ππ/27`. -/
@[euler "E463, 39, 40"]
theorem first : ∫ z in (0 : ℝ)..1, -z * (1 + z ^ 2) * log z / (1 - z ^ 6) = π ^ 2 / 27 := by
  have h : ∫ z in (0 : ℝ)..1, -z * (1 + z ^ 2) * log z / (1 - z ^ 6) =
      ∫ z in (0 : ℝ)..1, (z ^ (2 - 1) / (1 - z ^ 2) * -log z -
        z ^ (6 - 1) / (1 - z ^ 6) * -log z) := by
    rw [integral_of_le zero_le_one, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ split hz
  rw [h, integral_sub (integrable_multiples (by norm_num)) (integrable_multiples (by norm_num)),
    multiples (by norm_num), multiples (by norm_num)]
  push_cast
  ring

/-- **§ 12**: the second integral is smaller than the first, not equal to it. -/
@[euler "E463, 40"]
theorem second : ∫ z in (0 : ℝ)..1, -z * log z / (1 - z ^ 2 + z ^ 4) < π ^ 2 / 27 := by
  have hD (z : ℝ) : 0 < 1 - z ^ 2 + z ^ 4 := by nlinarith [sq_nonneg (z ^ 2 - 1 / 2)]
  have hi : IntervalIntegrable (fun z : ℝ ↦ -z * log z / (1 - z ^ 2 + z ^ 4)) volume 0 1 := by
    refine Continuous.intervalIntegrable (Continuous.div ?_ (by fun_prop)
      fun z ↦ (hD z).ne') _ _
    simpa [neg_mul] using continuous_mul_log.neg
  rw [← first, ← sub_pos, ← integral_sub integrable_first hi]
  refine intervalIntegral_pos_of_pos_on (integrable_first.sub hi) (fun z hz ↦ ?_) zero_lt_one
  have h2 : 0 < 1 - z ^ 6 := sub_pos.2 (pow_lt_one₀ hz.1.le hz.2 (by norm_num))
  have h3 := hD z
  have h4 : 0 < -log z := by linarith [log_neg hz.1 hz.2]
  have h5 := hz.1
  have e : -z * (1 + z ^ 2) * log z / (1 - z ^ 6) - -z * log z / (1 - z ^ 2 + z ^ 4) =
      z * -log z * (2 * z ^ 6) / ((1 - z ^ 6) * (1 - z ^ 2 + z ^ 4)) := by
    field_simp
    ring
  rw [e]
  positivity

theorem kernel {z : ℝ} (hz : 0 < z) (h1 : z ≠ 1) :
    ∫ y in Set.Ioi (0 : ℝ), 1 / ((1 + y) * (1 + y * z)) = log z / (z - 1) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have hd : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y ↦ log ((1 + y * z) / (1 + y)) / (z - 1))
      (1 / ((1 + y) * (1 + y * z))) y := by
    intro y hy
    have hy : 0 ≤ y := hy
    have h2 : 0 < 1 + y := by positivity
    have h3 : 0 < 1 + y * z := by positivity
    have h4 : HasDerivAt (fun y ↦ (1 + y * z) / (1 + y))
        ((z * (1 + y) - (1 + y * z) * 1) / (1 + y) ^ 2) y := by
      refine HasDerivAt.div ?_ ((hasDerivAt_id' y).const_add 1) h2.ne'
      simpa using ((hasDerivAt_id' y).mul_const z).const_add 1
    refine ((h4.log (by positivity)).div_const (z - 1)).congr_deriv ?_
    field_simp
    ring
  have ht : Filter.Tendsto (fun y ↦ log ((1 + y * z) / (1 + y)) / (z - 1)) Filter.atTop
      (nhds (log z / (z - 1))) := by
    refine Filter.Tendsto.div_const (Filter.Tendsto.log ?_ hz.ne') _
    have h2 : Filter.Tendsto (fun y : ℝ ↦ z + (1 - z) * (1 + y)⁻¹) Filter.atTop
        (nhds (z + (1 - z) * 0)) :=
      ((tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ 1
        Filter.tendsto_id)).const_mul _).const_add _
    rw [mul_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with y hy
    have : 0 < 1 + y := by positivity
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun y hy ↦ ?_) ht]
  · simp
  · have hy : 0 < y := hy
    positivity

theorem beta_one {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (a - 1) / (1 + y) = π / sin (a * π) := by
  have h := E254.section_48 h0 h1
  simp only [rpow_one, one_mul, div_one] at h
  exact h

/-- The integral of `z^(a−1) lz/(z − 1)` from `0` to infinity. -/
theorem square {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∫ z in Set.Ioi (0 : ℝ), z ^ (a - 1) * (log z / (z - 1)) = (π / sin (a * π)) ^ 2 := by
  let f (z y : ℝ) : ℝ := z ^ (a - 1) * (1 / ((1 + y) * (1 + y * z)))
  have hP : 0 < π / sin (a * π) :=
    div_pos pi_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos]))
  have e1 : ∫ y in Set.Ioi (0 : ℝ), y ^ (-a) / (1 + y) = π / sin (a * π) := by
    have h := beta_one (a := 1 - a) (by linarith) (by linarith)
    rw [show 1 - a - 1 = -a by ring, show (1 - a) * π = π - a * π by ring, sin_pi_sub] at h
    exact h
  have e2 : ∀ y ∈ Set.Ioi (0 : ℝ), ∫ z in Set.Ioi (0 : ℝ), f z y =
      y ^ (-a) / (1 + y) * (π / sin (a * π)) := by
    intro y hy
    have hy : 0 < y := hy
    have h := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (a - 1) / (1 + u)) 0 hy
    rw [mul_zero, beta_one h0 h1, smul_eq_mul] at h
    have h2 : ∀ z ∈ Set.Ioi (0 : ℝ),
        f z y = y ^ (1 - a) / (1 + y) * ((y * z) ^ (a - 1) / (1 + y * z)) := by
      intro z hz
      have hz : 0 < z := hz
      have h3 : y ^ (1 - a) * y ^ (a - 1) = 1 := by
        rw [← rpow_add hy, show 1 - a + (a - 1) = 0 by ring, rpow_zero]
      simp only [f]
      rw [mul_rpow hy.le hz.le]
      field_simp
      linear_combination (-1 : ℝ) * h3
    rw [setIntegral_congr_fun measurableSet_Ioi h2, MeasureTheory.integral_const_mul, h,
      show -a = 1 - a - 1 by ring, rpow_sub_one hy.ne']
    ring
  have hm : Measurable (Function.uncurry f) := by
    simp only [f, Function.uncurry_def]
    fun_prop
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      by_contra h
      have h2 : ∫ z in Set.Ioi (0 : ℝ), Function.uncurry f (z, y) =
          y ^ (-a) / (1 + y) * (π / sin (a * π)) := e2 y hy
      rw [integral_undef h] at h2
      have hy : 0 < y := hy
      have : 0 < y ^ (-a) / (1 + y) * (π / sin (a * π)) := by positivity
      linarith
    · have h3 : Integrable (fun y : ℝ ↦ y ^ (-a) / (1 + y) * (π / sin (a * π)))
          (volume.restrict (Set.Ioi 0)) := by
        refine Integrable.mul_const ?_ _
        by_contra h
        rw [integral_undef h] at e1
        linarith
      refine h3.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [← e2 y hy]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hy : 0 < y := hy
      have hz : 0 < z := hz
      simp only [f, Function.uncurry_apply_pair]
      rw [norm_of_nonneg (by positivity)]
  have h := integral_integral_swap hi
  rw [setIntegral_congr_fun measurableSet_Ioi e2, MeasureTheory.integral_mul_const, e1] at h
  rw [pow_two, ← h]
  refine integral_congr_ae ?_
  have h4 : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))), z ≠ 1 :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton 1))
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h4] with z hz hz1
  simp only [f]
  rw [MeasureTheory.integral_const_mul, kernel hz hz1]

/-- **p. 35, § 7**: the integral of `(z^(λ−ω) + z^(λ+ω))/(1 − z^(2λ)) · (dz/z) lz` from `0` to
`1`. -/
@[euler "E463, 35"]
theorem section_7 {l w : ℝ} (h1 : -l < w) (h2 : w < l) :
    ∫ z in (0 : ℝ)..1, (z ^ (l - w) + z ^ (l + w)) / (1 - z ^ (2 * l)) * log z / z =
      -π ^ 2 / (4 * l ^ 2 * cos (π * w / (2 * l)) ^ 2) := by
  have hl : 0 < l := by linarith
  let F (z : ℝ) : ℝ := z ^ (l - w - 1) * log z / (z ^ (2 * l) - 1)
  have hc : 0 < cos (π * w / (2 * l)) := by
    refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [pi_pos]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [pi_pos]
  have e0 : ∫ z in Set.Ioi (0 : ℝ), F z = π ^ 2 / (4 * l ^ 2 * cos (π * w / (2 * l)) ^ 2) := by
    have h := integral_comp_rpow_Ioi_of_pos (p := 2 * l)
      (g := fun u : ℝ ↦ u ^ ((l - w) / (2 * l) - 1) * (log u / (u - 1))) (by positivity)
    rw [square (div_pos (by linarith) (by positivity))
      ((div_lt_one (by positivity)).2 (by linarith)),
      show (l - w) / (2 * l) * π = π / 2 - π * w / (2 * l) by field_simp, sin_pi_div_two_sub] at h
    have h3 : ∀ z ∈ Set.Ioi (0 : ℝ), F z = 1 / (2 * l) ^ 2 * ((2 * l * z ^ (2 * l - 1)) •
        ((z ^ (2 * l)) ^ ((l - w) / (2 * l) - 1) * (log (z ^ (2 * l)) / (z ^ (2 * l) - 1)))) := by
      intro z hz
      have hz : 0 < z := hz
      simp only [F, smul_eq_mul]
      rw [← rpow_mul hz.le, log_rpow hz,
        show 2 * l * ((l - w) / (2 * l) - 1) = l - w - 2 * l by field_simp,
        show l - w - 1 = 2 * l - 1 + (l - w - 2 * l) by ring, rpow_add hz]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi h3, MeasureTheory.integral_const_mul, h]
    field_simp
    ring
  have hi : IntegrableOn F (Set.Ioi 0) := by
    by_contra h
    rw [integral_undef h] at e0
    have : 0 < π ^ 2 / (4 * l ^ 2 * cos (π * w / (2 * l)) ^ 2) := by positivity
    linarith
  have him : (fun z : ℝ ↦ z⁻¹) '' Set.Ioo 0 1 = Set.Ioi 1 := by
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (one_lt_inv₀ hz.1).2 hz.2
    · intro hu
      have hu : 1 < u := hu
      exact ⟨u⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ hu⟩, inv_inv u⟩
  have hd : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun z : ℝ ↦ z⁻¹) (-(z ^ 2)⁻¹) (Set.Ioo 0 1) z := fun z hz ↦
    (hasDerivAt_inv hz.1.ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun z : ℝ ↦ z⁻¹) (Set.Ioo 0 1) := inv_injective.injOn
  have e1 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, |(-(z ^ 2)⁻¹)| • F z⁻¹ =
      z ^ (l + w - 1) * log z / (z ^ (2 * l) - 1) := by
    intro z hz
    have hz0 := hz.1
    have h3 : z ^ (2 * l) < 1 := rpow_lt_one hz0.le hz.2 (by positivity)
    have h4 : 0 < z ^ (2 * l) := rpow_pos_of_pos hz0 _
    have h5 : z ^ (l + w - 1) = z ^ (2 * l) / z ^ (l - w - 1) / z ^ 2 := by
      rw [← rpow_two, ← rpow_sub hz0, ← rpow_sub hz0]
      congr 1
      ring
    have h6 : 0 < z ^ (l - w - 1) := rpow_pos_of_pos hz0 _
    have h7 : z ^ (2 * l) - 1 ≠ 0 := by linarith
    have h8 : 1 - z ^ (2 * l) ≠ 0 := by linarith
    have h9 : (z ^ (2 * l))⁻¹ - 1 ≠ 0 := by
      rw [inv_eq_one_div, div_sub_one h4.ne']
      exact div_ne_zero h8 h4.ne'
    simp only [F, smul_eq_mul]
    rw [abs_neg, abs_of_pos (by positivity), inv_rpow hz0.le, inv_rpow hz0.le, log_inv, h5]
    have h10 : (z ^ (2 * l))⁻¹ - 1 = -(z ^ (2 * l) - 1) / z ^ (2 * l) := by
      field_simp
      ring
    rw [h10]
    field_simp
  have i1 : IntegrableOn F (Set.Ioo 0 1) := hi.mono_set Set.Ioo_subset_Ioi_self
  have i2 : IntegrableOn (fun z ↦ z ^ (l + w - 1) * log z / (z ^ (2 * l) - 1)) (Set.Ioo 0 1) := by
    refine IntegrableOn.congr_fun ?_ e1 measurableSet_Ioo
    rw [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj, him]
    exact hi.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have e2 : ∫ z in Set.Ioi (0 : ℝ), F z = (∫ z in Set.Ioo (0 : ℝ) 1, F z) +
      ∫ z in Set.Ioo (0 : ℝ) 1, z ^ (l + w - 1) * log z / (z ^ (2 * l) - 1) := by
    rw [← setIntegral_congr_fun measurableSet_Ioo e1,
      ← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj, him,
      ← integral_Ioc_eq_integral_Ioo, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  rw [e0, ← integral_add i1 i2] at e2
  rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, neg_div, e2,
    ← MeasureTheory.integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hz0 := hz.1
  have h3 : z ^ (2 * l) < 1 := rpow_lt_one hz0.le hz.2 (by positivity)
  have h7 : z ^ (2 * l) - 1 ≠ 0 := by linarith
  have h8 : 1 - z ^ (2 * l) ≠ 0 := by linarith
  simp only [F]
  rw [rpow_sub_one hz0.ne', rpow_sub_one hz0.ne', ← neg_sub (z ^ (2 * l)) 1]
  field_simp

end Euler.E463
