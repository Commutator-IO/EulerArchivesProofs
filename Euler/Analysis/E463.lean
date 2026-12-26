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
# Euler, E463: a wrong reduction (§ 12, p. 40)

Leonhard Euler, « De valore formulae integralis `∫ (z^(λ−ω) ± z^(λ+ω))/(1 ± z^(2λ)) (dz/z)(lz)^μ`
casu quo post integrationem ponitur `z = 1` », Novi Commentarii academiae scientiarum
Petropolitanae 19 (1775), pp. 30–65.

**What the page states.** For `λ = 3`, from `z = 0` to `z = 1`, the integrals of
`−z(1 + zz) lz/(1 − z⁶)` and of `−z lz/(1 − zz + z⁴)` are equal, with the value `ππ/27`.

**What this file proves.** The first is `ππ/27` (`first`). The second is smaller (`second`): it is
`(1 + zz)/(1 + z⁶)`, and not `(1 + zz)/(1 − z⁶)`, that reduces to `1/(1 − zz + z⁴)`.

**Limits.** The general formula of § 7 is not proved here, only its case `λ = 3`, `ω = 1`.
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

end Euler.E463
