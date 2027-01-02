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
# Euler, E20: a faster series for 1 + 1/4 + 1/9 + ⋯ (§ 22, pp. 104–105)

Leonhard Euler, « De summatione innumerabilium progressionum », Commentarii academiae scientiarum
Petropolitanae 5 (1730/31, printed 1738), pp. 91–105.

**What the pages state.** With `y + z = 1`, the sum `1 + 1/4 + 1/9 + ⋯` is the sum of the series
`y + yy/4 + y³/9 + ⋯` and `z + zz/4 + z³/9 + ⋯` and of `log y · log z`. For `y = z = 1/2` this gives
a series whose terms fall as the powers of `1/2`, and the square of `log 2`.

**What this file proves.** Both statements (`split`, `half`), and Euler's three numbers
`1,164481`, `0,480453` and `1,644934`, to the printed decimals (`decimals_series`,
`decimals_log_sq`, `decimals_sum`), from `π²/6` and bounds of `π` and `log 2` in Mathlib.
Euler integrates and determines the constant; here the derivative of the right side is `0`, and
its limit for `y = 0` is the sum.

**Limits.** That a thousand terms are not enough is proved (`thousand_terms`); how many terms
Euler's six decimals would need is not determined.
-/

namespace Euler.E020

open Real Set Filter Topology

/-- `y + y²/4 + y³/9 + ⋯`. -/
noncomputable def L (y : ℝ) : ℝ := ∑' n : ℕ, y ^ (n + 1) / ((n : ℝ) + 1) ^ 2

theorem summable_sq : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  simpa using this

theorem norm_term_le {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ‖y ^ (n + 1) / ((n : ℝ) + 1) ^ 2‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [norm_of_nonneg (by have := hy.1; positivity)]
  gcongr
  exact pow_le_one₀ hy.1 hy.2

theorem hasSum_L {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ y ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (L y) :=
  (Summable.of_norm_bounded summable_sq (norm_term_le hy)).hasSum

theorem continuousOn_L : ContinuousOn L (Icc 0 1) :=
  continuousOn_tsum (fun n ↦ by fun_prop) summable_sq fun n _ hy ↦ norm_term_le hy n

theorem L_zero : L 0 = 0 := by simp [L]

/-- The derivative of the series is `−log (1 − y)/y`. -/
theorem hasDerivAt_L {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    HasDerivAt L (-log (1 - y) / y) y := by
  obtain ⟨ρ, hyρ, hρ⟩ := exists_between h1
  have hρ0 : 0 < ρ := h0.trans hyρ
  have hs : ∑' n : ℕ, y ^ n / ((n : ℝ) + 1) = -log (1 - y) / y := by
    have h := (hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, h1⟩)).div_const y
    refine Eq.trans (tsum_congr fun n ↦ ?_) h.tsum_eq
    field_simp
    ring
  rw [← hs]
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo 0 ρ) (y₀ := y)
    (g := fun (n : ℕ) (y : ℝ) ↦ y ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
    (g' := fun (n : ℕ) (y : ℝ) ↦ y ^ n / ((n : ℝ) + 1))
    (summable_geometric_of_lt_one hρ0.le hρ) isOpen_Ioo isPreconnected_Ioo (fun n x _ ↦ ?_)
    (fun n x hx ↦ ?_) ⟨h0, hyρ⟩ (hasSum_L ⟨h0.le, h1.le⟩).summable ⟨h0, hyρ⟩
  · refine ((hasDerivAt_pow (n + 1) x).div_const _).congr_deriv ?_
    push_cast
    field_simp
  · rw [norm_of_nonneg (by have := hx.1; positivity)]
    calc x ^ n / ((n : ℝ) + 1) ≤ x ^ n / 1 := by
          have := hx.1
          gcongr
          linarith [n.cast_nonneg (α := ℝ)]
      _ ≤ ρ ^ n := by rw [div_one]; exact pow_le_pow_left₀ hx.1.le hx.2.le n

/-- The sum of Euler's three parts. -/
noncomputable def F (y : ℝ) : ℝ := L y + L (1 - y) + log y * log (1 - y)

theorem hasDerivAt_F {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : HasDerivAt F 0 y := by
  have hz : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) y := (hasDerivAt_id y).const_sub 1
  have h1' : 1 - y ≠ 0 := by linarith
  have a := hasDerivAt_L h0 h1
  have b := (hasDerivAt_L (y := 1 - y) (by linarith) (by linarith)).comp y hz
  have c := (hasDerivAt_log h0.ne').mul ((hasDerivAt_log h1').comp y hz)
  refine ((a.add b).add c).congr_deriv ?_
  simp only [sub_sub_cancel, Function.comp_apply]
  field_simp
  ring

theorem F_const {y y' : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hy' : y' ∈ Ioo (0 : ℝ) 1) : F y = F y' :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hx ↦ (hasDerivAt_F hx.1 hx.2).differentiableAt.differentiableWithinAt)
    (fun _ hx ↦ (hasDerivAt_F hx.1 hx.2).deriv) hy hy'

theorem tendsto_F : Tendsto F (𝓝[>] 0) (𝓝 (L 1)) := by
  have hI : ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Icc (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self
  have a : Tendsto L (𝓝[>] 0) (𝓝 (L 0)) :=
    (continuousOn_L 0 (by simp)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds, hI⟩)
  have b : Tendsto (fun y ↦ L (1 - y)) (𝓝[>] 0) (𝓝 (L 1)) := by
    refine (continuousOn_L 1 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝 0) (𝓝 (1 - 0)) :=
        (by fun_prop : Continuous fun y : ℝ ↦ 1 - y).tendsto 0
      rw [sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hI] with y hy
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have c : Tendsto (fun y ↦ log y * log (1 - y)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y * log y) (𝓝[>] 0) (𝓝 0) := by
      have := continuous_mul_log.tendsto 0
      simp only [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y : ℝ ↦ y⁻¹ * log (1 - y)) (𝓝[>] 0) (𝓝 (-1)) := by
      have hd : HasDerivAt (fun y : ℝ ↦ log (1 - y)) (-1) 0 := by
        have hz : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) 0 := (hasDerivAt_id 0).const_sub 1
        simpa using hz.log (by norm_num)
      have := hd.tendsto_slope_zero_right
      simpa using this
    have h3 := h1.mul h2
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : y ≠ 0 := ne_of_gt hy
    field_simp
  have h := (a.add b).add c
  rw [L_zero, zero_add, add_zero] at h
  exact h

/-- **p. 104, § 22**: for `y + z = 1`, `y` and `z` positive, `1 + 1/4 + 1/9 + ⋯` is the sum of the
two series and of `log y · log z`. -/
@[euler "E20, 104"]
theorem split {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (h : y + z = 1) :
    ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 =
      ∑' n : ℕ, (y ^ (n + 1) + z ^ (n + 1)) / ((n : ℝ) + 1) ^ 2 + log y * log z := by
  obtain rfl : z = 1 - y := by linarith
  have e : F y = L 1 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) tendsto_F
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact F_const ⟨hy, by linarith⟩ hx
  have s := (hasSum_L ⟨hy.le, by linarith⟩).add (hasSum_L (y := 1 - y) ⟨hz.le, by linarith⟩)
  simp only [← add_div] at s
  rw [s.tsum_eq]
  have h1 : L 1 = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by simp [L]
  rw [← h1, ← e, F]

/-- **pp. 104–105, § 22**: `1 + 1/4 + 1/9 + ⋯ = (log 2)² + ∑ 1/(n² 2ⁿ⁻¹)`. -/
@[euler "E20, 104–105"]
theorem half : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 =
    log 2 ^ 2 + ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 * 2 ^ n) := by
  rw [split (y := 1 / 2) (z := 1 / 2) (by norm_num) (by norm_num) (by norm_num), add_comm]
  congr 1
  · rw [one_div, log_inv]; ring
  · refine tsum_congr fun n ↦ ?_
    rw [pow_succ, one_div_pow]
    field_simp
    norm_num

/-- `1 + 1/4 + 1/9 + ⋯ = π²/6`, from Mathlib (`hasSum_zeta_two`). -/
theorem tsum_eq_pi_sq : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  exact h.tsum_eq

/-- **p. 104, § 22**: the sum is `1,644934` to six decimals, as printed. -/
@[euler "E20, 104"]
theorem decimals_sum :
    1.644934 < ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ∧
      ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 < 1.6449345 := by
  rw [tsum_eq_pi_sq]
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  constructor <;> nlinarith

/-- **p. 104, § 22**: `(log 2)² = 0,480453`, as printed. -/
@[euler "E20, 104"]
theorem decimals_log_sq : 0.480453 < log 2 ^ 2 ∧ log 2 ^ 2 < 0.4804535 := by
  have h1 := log_two_gt_d9
  have h2 := log_two_lt_d9
  constructor <;> nlinarith

/-- **p. 104, § 22**: `1 + 1/8 + 1/36 + ⋯ = 1,164481`, as printed. -/
@[euler "E20, 104"]
theorem decimals_series :
    1.164481 < ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 * 2 ^ n) ∧
      ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 2 * 2 ^ n) < 1.1644815 := by
  have e := half
  rw [tsum_eq_pi_sq] at e
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have h3 := log_two_gt_d9
  have h4 := log_two_lt_d9
  constructor <;> nlinarith

/-- The partial sums, with `1/(N + 1)` added, increase to `π²/6`. -/
theorem partial_add_le (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 1) ≤ π ^ 2 / 6 := by
  set f : ℕ → ℝ := fun N ↦
    ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 1)
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ fun N ↦ ?_
    simp only [f, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have h0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have key : 1 / ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 1 + 1) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ h0 (by positivity)]
      nlinarith
    linarith
  have hlim : Tendsto f atTop (𝓝 (π ^ 2 / 6 + 0)) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).tendsto_sum_nat
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
    exact h.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim
  exact hmono.ge_of_tendsto hlim N

/-- **p. 105, § 22**: a thousand terms, added one by one, do not give the sum even to the third
decimal; Euler says that more than a thousand would be needed. -/
@[euler "E20, 105"]
theorem thousand_terms {N : ℕ} (hN : N ≤ 1000) :
    ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 < 1.644 := by
  have h := partial_add_le N
  have hN' : (N : ℝ) + 1 ≤ 1001 := by exact_mod_cast Nat.succ_le_succ hN
  have : 1 / (1001 : ℝ) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hN'
  have h2 := pi_lt_d20
  nlinarith [pi_pos]

end Euler.E020
