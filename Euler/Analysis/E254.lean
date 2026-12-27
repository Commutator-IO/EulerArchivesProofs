/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E555
import Euler.Attr

@[expose] public section

/-!
# Euler, E254: an integral extended beyond its bounds (§ 48, p. 145)

Leonhard Euler, « De expressione integralium per factores », Novi Commentarii academiae scientiarum
Petropolitanae 6 (1761), pp. 115–154.

**What the page states.** The integral of `yᵐ⁻¹dy/(1 + yⁿ)` from `0` to infinity is
`π/(n sin (mπ/n))`, and keeps this value when `2in + m` is written for `m`.

**What this file proves.** For `n = 3`, `m = 1`, `i = 1` the value would be `2π/(3√3)`; the integral
of `y⁶dy/(1 + y³)` is infinite (`page_145`).

For `0 < m < n` the value is right (`section_48`).
-/

open MeasureTheory

namespace Euler.E254

/-- **p. 145, § 48**: `y⁶/(1 + y³)` has no finite integral from `0` to infinity. -/
@[euler "E254, 145"]
theorem page_145 : ¬ IntegrableOn (fun y : ℝ ↦ y ^ 6 / (1 + y ^ 3)) (Set.Ioi 0) := by
  intro h
  have h1 : IntegrableOn (fun y : ℝ ↦ y ^ 6 / (1 + y ^ 3)) (Set.Ioi 1) :=
    h.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have h2 : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Set.Ioi 1) := by
    refine Integrable.mono' h1 aestronglyMeasurable_const ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy ↦ ?_)
    have hy1 : (1 : ℝ) < y := hy
    have h3 : 1 ≤ y ^ 3 := one_le_pow₀ hy1.le
    rw [Real.norm_of_nonneg (by norm_num), div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  rw [integrableOn_const_iff] at h2
  simp at h2

/-- The integral of `u^(a−1)/(1 + u)^s` from `0` to infinity, by `u = t/(1 − t)`. -/
theorem beta_infinite {a s : ℝ} (ha : 0 < a) (hs : a < s) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * (1 + u) ^ (-s) =
      Real.Gamma a * Real.Gamma (s - a) / Real.Gamma s := by
  have him : (fun t : ℝ ↦ t / (1 - t)) '' Set.Ioo 0 1 = Set.Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact div_pos ht.1 (sub_pos.2 ht.2)
    · intro hu
      have hu : 0 < u := hu
      refine ⟨u / (1 + u), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩, ?_⟩
      have : 1 - u / (1 + u) = 1 / (1 + u) := by field_simp; ring
      simp only [this]
      field_simp
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ t / (1 - t)) (1 / (1 - t) ^ 2) (Set.Ioo 0 1) t := by
    intro t ht
    have h1 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    exact (((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) h1).congr_deriv (by
      ring)).hasDerivWithinAt
  have hi : Set.InjOn (fun t : ℝ ↦ t / (1 - t)) (Set.Ioo 0 1) := by
    intro t ht v hv h
    have h1 : 1 - t ≠ 0 := (sub_pos.2 ht.2).ne'
    have h2 : 1 - v ≠ 0 := (sub_pos.2 hv.2).ne'
    simp only at h
    rw [div_eq_div_iff h1 h2] at h
    linarith
  have hb := E555.integral_beta a (s - a) ha (sub_pos.2 hs)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    add_sub_cancel] at hb
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi, ← hb]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have h1 : 0 < 1 - t := sub_pos.2 ht.2
  have h2 : 1 + t / (1 - t) = (1 - t)⁻¹ := by field_simp; ring
  have hp : (1 - t) ^ (s - a - 1) = (1 - t) ^ s / (1 - t) ^ (a - 1) / (1 - t) ^ 2 := by
    rw [← Real.rpow_sub h1, ← Real.rpow_two, ← Real.rpow_sub h1]
    congr 1
    ring
  simp only [smul_eq_mul]
  rw [h2, abs_of_pos (by positivity), Real.div_rpow ht.1.le h1.le, Real.inv_rpow h1.le,
    Real.rpow_neg h1.le, inv_inv, hp]
  field_simp

/-- **p. 145, § 48**: the value `π/(n sin (mπ/n))`, for `0 < m < n`. -/
@[euler "E254, 145"]
theorem section_48 {m n : ℝ} (hm : 0 < m) (hn : m < n) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (m - 1) / (1 + y ^ n) =
      Real.pi / (n * Real.sin (m * Real.pi / n)) := by
  have hn0 : 0 < n := hm.trans hn
  have h := integral_comp_rpow_Ioi_of_pos (p := n)
    (g := fun u : ℝ ↦ u ^ (m / n - 1) * (1 + u) ^ (-(1 : ℝ))) hn0
  rw [beta_infinite (by positivity) ((div_lt_one hn0).2 hn), Real.Gamma_one, div_one,
    Real.Gamma_mul_Gamma_one_sub] at h
  rw [show m * Real.pi / n = Real.pi * (m / n) by ring, mul_comm n, ← div_div, ← h,
    ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy : 0 < y := hy
  simp only [smul_eq_mul]
  rw [← Real.rpow_mul hy.le, show n * (m / n - 1) = m - n by field_simp, Real.rpow_neg_one,
    show m - 1 = (n - 1) + (m - n) by ring, Real.rpow_add hy]
  field_simp

end Euler.E254
