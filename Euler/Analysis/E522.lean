/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.ContFrac
import Euler.Attr

@[expose] public section

/-!
# Euler, E522: continued fractions that converge, but not to Euler's integral (§§ 9–19)

Leonhard Euler, « De formatione fractionum continuarum », Acta Academiae Scientiarum Imperialis
Petropolitanae 1779: I (1782), pp. 3–29.

**What the pages state.** For positive `α` and `β` the inverse of `∫ dx/(α + βx)`, from `0` to `1`,
is `α + αβ/(2α - β + 4αβ/(3α - 2β + 9αβ/(4α - 3β + ⋯)))` (§ 13), and that of `∫ dx/(α + βxx)` is
`α + αβ/(3α - β + 9αβ/(5α - 3β + ⋯))` (§ 16, with `β` added to both sides). As examples of the
first, with `α = 1`, `β = n`, § 12 gives `1/log 2` for `n = 1` and, for `n = 2`,
`2/log 3 = 1 + 2/(0 + 8/(-1 + 18/(-2 + ⋯)))`, which Euler only calls not convenient enough.

**What this file proves.** Both are the cases `θ = 1` and `θ = 2` of one fraction, for the
inverse of `A = ∫ dx/(α + βx^θ)`.

* `convs_eq`: its convergents are exactly the inverses of the partial sums of
  `1/α - β/((θ + 1)α²) + β²/((2θ + 1)α³) - ⋯`;
* `tendsto_of_le`: it converges to `1/A` when `β ≤ α`; so `one_div_log_two`, and Brouncker's
  fraction for `4/π` (§ 17, `brouncker`);
* `tendsto_zero_of_lt`: **it converges to `0` when `β > α`**; so for `2/log 3`
  (`two_div_log_three`), and the fraction of § 16 converges to `β` (`add_tendsto`).

**Conventions.** Convergents are those of Mathlib's `GenContFract.convs`, numerator over
denominator. A denominator can be zero, as the second one is for `n = 2`; this happens a
finite number of times (`eventually_dens_ne_zero`).

**Limits.** That a fraction got from a series has the inverses of its partial sums as convergents is
classical. That the examples of § 12 fail for `n > 1` is not claimed to be new.
-/

open Real Set Filter Topology MeasureTheory
open Euler.ContFrac
namespace Euler.E522

/-- `α + αβ/((θ+1)α - β + (θ+1)²αβ/((2θ+1)α - (θ+1)β + ⋯))`. -/
noncomputable def fraction (θ : ℕ) (α β : ℝ) : GenContFract ℝ :=
  ofSeq α (fun k ↦ (θ * k + 1) ^ 2 * (α * β))
    fun k ↦ (θ * (k + 1) + 1) * α - (θ * k + 1) * β

/-- The partial sums of `1/α - β/((θ+1)α²) + β²/((2θ+1)α³) - ⋯`. -/
noncomputable def partialSum (θ : ℕ) (α β : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (-β) ^ j / (α ^ (j + 1) * (θ * j + 1))

/-- The numerators. -/
noncomputable def num (θ : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  α ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (θ * j + 1 : ℝ)

theorem num_succ (θ : ℕ) (α : ℝ) (n : ℕ) : num θ α (n + 1) = α * (θ * (n + 1) + 1) * num θ α n := by
  rw [num, num, Finset.prod_range_succ _ (n + 1)]
  push_cast
  ring

theorem num_pos (θ : ℕ) {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < num θ α n :=
  mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ by positivity)

/-- The numerator and the denominator of the convergent of index `n`. -/
theorem nums_dens (θ : ℕ) {α : ℝ} (β : ℝ) (hα : 0 < α) (n : ℕ) :
    (fraction θ α β).nums n = num θ α n ∧
      (fraction θ α β).dens n = num θ α n * partialSum θ α β n := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun n : ℕ ↦ (-β) ^ n / (α ^ (n + 1) * (θ * n + 1)) :=
    ⟨_, rfl⟩
  have hs (n : ℕ) : partialSum θ α β (n + 1) = partialSum θ α β n + u (n + 1) := by
    rw [partialSum, Finset.sum_range_succ, ← partialSum, hu]
  -- the last term of the sum, times the numerator
  have key (n : ℕ) : num θ α (n + 1) * u (n + 1) = -β * (θ * n + 1) * (num θ α n * u n) := by
    rw [num_succ, hu]
    push_cast
    field_simp
    ring
  refine nums_dens_eq (q := fun n ↦ num θ α n * partialSum θ α β n) ?_ ?_ (fun k ↦ ?_) ?_ ?_
    (fun k ↦ ?_) n
  · simp [num]
  · rw [num_succ]; simp [num]; ring
  · rw [num_succ, num_succ]; push_cast; ring
  · simp [num, partialSum]; field_simp
  · simp [num, partialSum, Finset.prod_range_succ, Finset.sum_range_succ]; field_simp; ring
  · have h1 := key (k + 1)
    have h3 := num_succ θ α (k + 1)
    have h4 := num_succ θ α k
    simp only [hs]
    push_cast at *
    linear_combination h1 + (partialSum θ α β k + u (k + 1)) * h3 +
      β * (θ * (k + 1) + 1) * partialSum θ α β k * h4

/-- **The convergents** are the inverses of the partial sums. -/
theorem convs_eq (θ : ℕ) {α : ℝ} (β : ℝ) (hα : 0 < α) (n : ℕ) :
    (fraction θ α β).convs n = (partialSum θ α β n)⁻¹ := by
  obtain ⟨h1, h2⟩ := nums_dens θ β hα n
  rw [GenContFract.conv_eq_num_div_den, h1, h2, ← div_div, div_self (num_pos θ hα n).ne', one_div]

/-- Euler's integral `A`. -/
noncomputable def A (θ : ℕ) (α β : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, (α + β * x ^ θ)⁻¹

/-- What is left of the series after the term of index `n`, without its sign. -/
noncomputable def rest (θ : ℕ) (α β : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (β / α * x ^ θ) ^ (n + 1) * (α + β * x ^ θ)⁻¹

theorem denom_pos {θ : ℕ} {α β x : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    0 < α + β * x ^ θ := by positivity

theorem inv_continuousOn {θ : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ContinuousOn (fun x : ℝ ↦ (α + β * x ^ θ)⁻¹) (uIcc 0 1) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  exact (denom_pos hα hβ hx.1).ne'

theorem partialSum_eq (θ : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (n : ℕ) :
    partialSum θ α β n = A θ α β - (-1) ^ (n + 1) * rest θ α β n := by
  have h1 : partialSum θ α β n = ∫ x in (0 : ℝ)..1,
      ∑ j ∈ Finset.range (n + 1), (-β) ^ j / α ^ (j + 1) * x ^ (θ * j) := by
    rw [intervalIntegral.integral_finsetSum
      fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero, div_mul_eq_div_div, mul_one_div]
  have hc := inv_continuousOn (θ := θ) hα hβ
  have hi : IntervalIntegrable (fun x : ℝ ↦ (-1) ^ (n + 1) *
      ((β / α * x ^ θ) ^ (n + 1) * (α + β * x ^ θ)⁻¹)) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop) hc)).intervalIntegrable
  rw [h1, A, rest, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    hc.intervalIntegrable hi]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  have hd := (denom_pos (θ := θ) hα hβ hx.1).ne'
  have h2 : ∑ j ∈ Finset.range (n + 1), (-β) ^ j / α ^ (j + 1) * x ^ (θ * j) =
      α⁻¹ * ∑ j ∈ Finset.range (n + 1), (-(β / α * x ^ θ)) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_mul, neg_pow β, neg_pow (β / α * x ^ θ), mul_pow, div_pow, pow_succ]
    field_simp
  have h3 := mul_neg_geom_sum (-(β / α * x ^ θ)) (n + 1)
  rw [h2]
  have h4 : α * (1 - -(β / α * x ^ θ)) = α + β * x ^ θ := by field_simp; ring
  rw [← mul_assoc, ← mul_pow, neg_one_mul, ← one_sub_mul, ← h3, ← h4]
  have h5 : 1 - -(β / α * x ^ θ) ≠ 0 := by
    intro h; rw [h, mul_zero] at h4; exact hd h4.symm
  generalize β / α * x ^ θ = q at *
  generalize ∑ j ∈ Finset.range (n + 1), (-q) ^ j = T
  field_simp

theorem integral_rest (θ : ℕ) (r c : ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (r * x ^ θ) ^ (n + 1) * c = r ^ (n + 1) / (θ * (n + 1) + 1) * c := by
  simp_rw [mul_pow, ← pow_mul]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  simp [div_eq_mul_inv]

theorem rest_bounds (θ : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (n : ℕ) :
    (β / α) ^ (n + 1) / (θ * (n + 1) + 1) * (α + β)⁻¹ ≤ rest θ α β n ∧
      rest θ α β n ≤ (β / α) ^ (n + 1) / (θ * (n + 1) + 1) * α⁻¹ := by
  have hc := inv_continuousOn (θ := θ) hα hβ
  have hi : IntervalIntegrable (fun x : ℝ ↦ (β / α * x ^ θ) ^ (n + 1) * (α + β * x ^ θ)⁻¹)
      volume 0 1 := (ContinuousOn.mul (by fun_prop) hc).intervalIntegrable
  rw [← integral_rest, ← integral_rest]
  constructor
  · refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) hi fun x hx ↦ ?_
    have h0 := hx.1
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (denom_pos hα hβ hx.1) ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := θ) hx.1 hx.2) hβ
    linarith
  · refine intervalIntegral.integral_mono_on zero_le_one hi
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx ↦ ?_
    have h0 := hx.1
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hα ?_) (by positivity)
    have : 0 ≤ β * x ^ θ := by positivity
    linarith

theorem A_pos (θ : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) : 0 < A θ α β := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (inv_continuousOn hα hβ).intervalIntegrable (fun x hx ↦ ?_) zero_lt_one
  exact inv_pos.2 (denom_pos hα hβ hx.1.le)

/-- **Euler's value is right** when `β ≤ α`. -/
@[euler "E522, 11-15"]
theorem tendsto_of_le {θ : ℕ} (hθ : θ ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (h : β ≤ α) :
    Tendsto (fun n ↦ (fraction θ α β).convs n) atTop (𝓝 (A θ α β)⁻¹) := by
  have h0 : Tendsto (rest θ α β) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * α⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const α⁻¹
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) h1
    · exact le_trans (by positivity) (rest_bounds θ hα hβ n).1
    · refine (rest_bounds θ hα hβ n).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hr : (β / α) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hα).2 h)
      have hθ' : (1 : ℝ) ≤ θ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hθ
      refine div_le_div₀ zero_le_one hr (by positivity) ?_
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : Tendsto (partialSum θ α β) atTop (𝓝 (A θ α β)) := by
    have h3 : Tendsto (fun n ↦ (-1 : ℝ) ^ (n + 1) * rest θ α β n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h0)
      simp
    simpa [funext (partialSum_eq θ hα hβ)] using tendsto_const_nhds.sub h3
  rw [show (fun n ↦ (fraction θ α β).convs n) = fun n ↦ (partialSum θ α β n)⁻¹ from
    funext (convs_eq θ β hα)]
  exact h2.inv₀ (A_pos θ hα hβ).ne'

theorem abs_partialSum_tendsto (θ : ℕ) {α β : ℝ} (hα : 0 < α) (h : α < β) :
    Tendsto (fun n ↦ |partialSum θ α β n|) atTop atTop := by
  have hβ : 0 < β := hα.trans h
  have hr : 1 < β / α := (one_lt_div hα).2 h
  have h1 : Tendsto (rest θ α β) atTop atTop := by
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 1 / (β / α) ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    have h3 : Tendsto (fun n : ℕ ↦ (θ * (n : ℝ) + 1) / (β / α) ^ n) atTop (𝓝 0) := by
      have h4 := (h2.const_mul (θ : ℝ)).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (β / α)⁻¹) (by positivity)
          (inv_lt_one_of_one_lt₀ hr))
      simp only [mul_zero, add_zero] at h4
      refine h4.congr fun n ↦ ?_
      rw [inv_pow]; ring
    have h5 : Tendsto (fun n : ℕ ↦ ((θ * (n : ℝ) + 1) / (β / α) ^ n)⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩)
      exact Eventually.of_forall fun n ↦ mem_Ioi.2 (by positivity)
    have h6 := ((tendsto_add_atTop_iff_nat 1).2 h5).atTop_mul_const
      (show 0 < (α + β)⁻¹ by positivity)
    refine tendsto_atTop_mono (fun n ↦ ?_) h6
    refine le_trans (le_of_eq ?_) (rest_bounds θ hα hβ.le n).1
    rw [inv_div]; push_cast; ring
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_atTop_add_const_right _ (-A θ α β) h1)
  rw [partialSum_eq θ hα hβ.le]
  have h7 := abs_sub_abs_le_abs_sub ((-1) ^ (n + 1) * rest θ α β n) (A θ α β)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (A_pos θ hα hβ.le)] at h7
  rw [abs_sub_comm]
  linarith [le_abs_self (rest θ α β n)]

/-- **When `β > α` the fraction converges to `0`**, not to Euler's value. -/
@[euler "E522, 11-15"]
theorem tendsto_zero_of_lt (θ : ℕ) {α β : ℝ} (hα : 0 < α) (h : α < β) :
    Tendsto (fun n ↦ (fraction θ α β).convs n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine (abs_partialSum_tendsto θ hα h).inv_tendsto_atTop.congr fun n ↦ ?_
  simp [convs_eq θ β hα]

/-- From some place on no denominator is zero. -/
@[euler "E522, 11"]
theorem eventually_dens_ne_zero (θ : ℕ) {α β : ℝ} (hα : 0 < α) (h : α < β) :
    ∀ᶠ n in atTop, (fraction θ α β).dens n ≠ 0 := by
  filter_upwards [(abs_partialSum_tendsto θ hα h).eventually_gt_atTop 0] with n hn
  rw [(nums_dens θ β hα n).2]
  exact mul_ne_zero (num_pos θ hα n).ne' (abs_pos.1 hn)

theorem A_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    A 1 α β = log ((α + β) / α) / β := by
  have h := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1) (fun x : ℝ ↦ x⁻¹) hβ.ne' α
  simp only [A, pow_one]
  rw [h, mul_zero, add_zero, mul_one, integral_inv_of_pos hα (by positivity), smul_eq_mul]
  ring

/-- **§ 13**: `β/log((α + β)/α)` is the value when `β ≤ α`. -/
@[euler "E522, 11"]
theorem tendsto_div_log {α β : ℝ} (hβ : 0 < β) (h : β ≤ α) :
    Tendsto (fun n ↦ (fraction 1 α β).convs n) atTop (𝓝 (β / log ((α + β) / α))) := by
  have := tendsto_of_le one_ne_zero (hβ.trans_le h) hβ.le h
  rwa [A_one (hβ.trans_le h) hβ, inv_div] at this

/-- **§ 12**: the first example, `1/log 2 = 1 + 1/(1 + 4/(1 + 9/(1 + ⋯)))`, is right. -/
@[euler "E522, 11"]
theorem one_div_log_two :
    Tendsto (fun n ↦ (fraction 1 1 1).convs n) atTop (𝓝 (1 / log 2)) := by
  have := tendsto_div_log one_pos (le_refl (1 : ℝ))
  norm_num at this ⊢
  exact this

/-- **§ 17**: Brouncker's fraction `4/π = 1 + 1/(2 + 9/(2 + 25/(2 + ⋯)))`. -/
@[euler "E522, 15"]
theorem brouncker : Tendsto (fun n ↦ (fraction 2 1 1).convs n) atTop (𝓝 (4 / π)) := by
  have h := tendsto_of_le two_ne_zero one_pos zero_le_one (le_refl (1 : ℝ))
  have e : A 2 1 1 = π / 4 := by
    simp only [A, one_mul]
    rw [integral_inv_one_add_sq, arctan_one, arctan_zero, sub_zero]
  rwa [e, inv_div] at h

/-- **§ 16**: the fraction for `β + 1/A` converges to `β` when `β > α`. -/
@[euler "E522, 15-16"]
theorem add_tendsto {α β : ℝ} (hα : 0 < α) (h : α < β) :
    Tendsto (fun n ↦ β + (fraction 2 α β).convs n) atTop (𝓝 β) := by
  simpa using (tendsto_zero_of_lt 2 hα h).const_add β

/-- **§ 12**, for every `n > 1`: the fraction for `n/log(1 + n)` converges to `0`. -/
@[euler "E522, 11"]
theorem tendsto_zero_of_one_lt {n : ℝ} (hn : 1 < n) :
    Tendsto (fun k ↦ (fraction 1 1 n).convs k) atTop (𝓝 0) :=
  tendsto_zero_of_lt 1 one_pos hn

/-- **§ 12**: for `n = 2` the fraction converges to `0`, not to `2/log 3`. -/
@[euler "E522, 11"]
theorem two_div_log_three :
    Tendsto (fun n ↦ (fraction 1 1 2).convs n) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ (fraction 1 1 2).convs n) atTop (𝓝 (2 / log 3)) := by
  have h := tendsto_zero_of_lt 1 one_pos one_lt_two
  refine ⟨h, fun h' ↦ ?_⟩
  have h1 := tendsto_nhds_unique h h'
  have : 0 < log 3 := log_pos (by norm_num)
  exact (div_pos two_pos this).ne h1

end Euler.E522
