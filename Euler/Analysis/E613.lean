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
# Euler, E613: the curve of the harmonic series (§§ 19–24)

Leonhard Euler, « Dilucidationes in capita postrema calculi mei differentialis de functionibus
inexplicabilibus », Mémoires de l'Académie des Sciences de St.-Pétersbourg 4 (1813), pp. 88–119.

**What the pages state.** The ordinate `Σ:x` belongs to the sum `1 + 1/2 + ⋯ + 1/x`, carried over
to all `x`. § 19 (p. 101): from `Σ:(x − i) = Σ:x − (x) − (x − 1) − ⋯`, where `(x) = 1/x`, one has
`Σ:−(2 + 1/2) = Σ:1/2 − 2 + 2 − 2/3` and `Σ:−(3 + 1/2) = Σ:1/2 − 2 + 2 − 2/3 + 2/5`. § 22: the area
of the curve is `x + x/2 + x/3 + ⋯ − l(1 + x) − l(1 + x/2) − ⋯`. § 24 (p. 104): from `0` to `1` it
is `0,577190`; a term of the sum is `0,007692/32`, put at `0,000220`.

**What this file proves.** The rule of § 19 holds for the series (`shift`), and gives `+2/3` in
both places; with `−2/3` the two values are false (`section_19`). The area from `0` to `1` is given
by Euler's own series and is Euler's constant (`area`), a thing he does not remark. This constant
lies between `0,577215` and `0,577218` (`constant_bounds`). So the area printed is too small by
more than two units of the fifth decimal, and with the term put right, `0,000240`, the sum
`0,577210` is right to one such unit (`section_24`).

**Limits.** The series of powers of § 23 and its summation by differences are in
`Euler.Analysis.E613Zeta`.
-/

namespace Euler.E613

open Real MeasureTheory Filter Topology

/-- The ordinate `Σ:x`, by the series of its first form. -/
noncomputable def S (x : ℝ) : ℝ := ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x))

theorem hasSum_telescope (x : ℝ) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 + x)) (1 / x) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + x)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ x tendsto_natCast_atTop_atTop)
  have h2 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 + x) := by
    refine summable_of_isBigO_nat (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
    refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [eventually_ge_atTop (⌈2 * |x|⌉₊ + 1)] with n hn
    have hn1 : 2 * |x| + 1 ≤ n := by
      have := Nat.le_ceil (2 * |x|)
      have h' : ((⌈2 * |x|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h'
      linarith
    have hx := neg_abs_le x
    have hx' := abs_nonneg x
    have p1 : (n : ℝ) / 2 ≤ n + x := by linarith
    have p2 : (n : ℝ) / 2 ≤ n + 1 + x := by linarith
    have p0 : (0 : ℝ) < n := by linarith
    have q1 : 0 < (n : ℝ) + x := by linarith
    have q2 : 0 < (n : ℝ) + 1 + x := by linarith
    have e : 1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 + x) = 1 / (((n : ℝ) + x) * (n + 1 + x)) := by
      field_simp
      ring
    rw [e, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul p1 p2 (by positivity) q1.le]
  rw [h2.hasSum_iff_tendsto_nat]
  have h3 (N : ℕ) : ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 + x)) =
      1 / x - 1 / ((N : ℝ) + x) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  simp only [h3]
  simpa using h1.const_sub (1 / x)

theorem summable_S (x : ℝ) : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x) := by
  refine summable_of_isBigO_nat (Real.summable_one_div_nat_pow.2 one_lt_two) ?_
  refine Asymptotics.IsBigO.of_bound (2 * |x|) ?_
  filter_upwards [eventually_ge_atTop (⌈2 * |x|⌉₊ + 1)] with n hn
  have hn1 : 2 * |x| + 1 ≤ n := by
    have := Nat.le_ceil (2 * |x|)
    have h' : ((⌈2 * |x|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h'
    linarith
  have hx := neg_abs_le x
  have hx' := abs_nonneg x
  have p0 : (0 : ℝ) < n := by linarith
  have p2 : (n : ℝ) / 2 ≤ n + 1 + x := by linarith
  have q2 : 0 < (n : ℝ) + 1 + x := by linarith
  have e : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x) = x / (((n : ℝ) + 1) * (n + 1 + x)) := by
    field_simp
    ring
  rw [e, norm_div, norm_eq_abs, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity),
    mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n : ℝ) ^ 2 ≤ 2 * (((n : ℝ) + 1) * (n + 1 + x)) := by
    nlinarith [mul_le_mul (by linarith : (n : ℝ) ≤ n + 1) p2 (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h hx']

/-- § 19. `Σ:(x − 1) = Σ:x − 1/x`. -/
@[euler "E613, 101"]
theorem shift (x : ℝ) : S (x - 1) = S x - 1 / x := by
  have h := (summable_S x).hasSum.sub (hasSum_telescope x)
  rw [S, S, ← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [show (n : ℝ) + 1 + (x - 1) = n + x by ring]
  ring

/-- § 19. The two values with `+2/3`; those printed, with `−2/3`, are false. -/
@[euler "E613, 101"]
theorem section_19 : S (-(2 + 1 / 2)) = S (1 / 2) - 2 + 2 + 2 / 3 ∧
    S (-(3 + 1 / 2)) = S (1 / 2) - 2 + 2 + 2 / 3 + 2 / 5 ∧
    S (-(2 + 1 / 2)) ≠ S (1 / 2) - 2 + 2 - 2 / 3 ∧
    S (-(3 + 1 / 2)) ≠ S (1 / 2) - 2 + 2 - 2 / 3 + 2 / 5 := by
  have h1 := shift (1 / 2)
  have h2 := shift (1 / 2 - 1)
  have h3 := shift (1 / 2 - 1 - 1)
  have h4 := shift (1 / 2 - 1 - 1 - 1)
  norm_num at h1 h2 h3 h4 ⊢
  refine ⟨by linarith, by linarith, fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A term of the area from `0` to `1`. -/
theorem term_area (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x)) (Set.Ioc 0 1) ∧
      ∫ x in Set.Ioc (0 : ℝ) 1, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x)) =
        1 / ((n : ℝ) + 1) - log (1 + 1 / ((n : ℝ) + 1)) := by
  have hc : IntervalIntegrable (fun x : ℝ ↦ 1 / ((n : ℝ) + 1 + x)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun x hx ↦ ?_)
    rw [Set.uIcc_of_le zero_le_one] at hx
    have := hx.1
    positivity
  have hk : IntervalIntegrable (fun _ : ℝ ↦ 1 / ((n : ℝ) + 1)) volume 0 1 :=
    intervalIntegrable_const
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hk.sub hc), ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub hk hc,
    intervalIntegral.integral_comp_add_left (fun x ↦ 1 / x), integral_one_div_of_pos
      (by positivity) (by positivity), intervalIntegral.integral_const]
  have h : ((n : ℝ) + 1 + 1) / (n + 1 + 0) = 1 + 1 / ((n : ℝ) + 1) := by field_simp; ring
  rw [h]
  simp

/-- The series of the area, `1 − l 2 + 1/2 − l(1 + 1/2) + ⋯`, has Euler's constant for its sum. -/
theorem hasSum_constant : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - log (1 + 1 / ((n : ℝ) + 1)))
    eulerMascheroniConstant := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ by
    have := log_le_sub_one_of_pos (x := 1 + 1 / ((n : ℝ) + 1)) (by positivity)
    linarith]
  refine tendsto_eulerMascheroniSeq.congr fun N ↦ ?_
  induction N with
  | zero => simp [eulerMascheroniSeq]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [eulerMascheroniSeq, harmonic_succ]
    have h : 1 + 1 / ((N : ℝ) + 1) = (N + 1 + 1) / (N + 1) := by field_simp
    rw [h, log_div (by positivity) (by positivity)]
    push_cast
    ring

/-- §§ 22–24. The area of the curve from `0` to `1` is Euler's constant. -/
@[euler "E613, 102–104"]
theorem area : ∫ x in (0 : ℝ)..1, S x = eulerMascheroniConstant := by
  have h1 (n : ℕ) : ∫ x in Set.Ioc (0 : ℝ) 1, ‖1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + x)‖ =
      1 / ((n : ℝ) + 1) - log (1 + 1 / ((n : ℝ) + 1)) := by
    rw [← (term_area n).2]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have := hx.1
    exact norm_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have h2 := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (fun n ↦ (term_area n).1)
    (by simpa only [h1] using hasSum_constant.summable)
  simp only [(term_area _).2] at h2
  rw [intervalIntegral.integral_of_le zero_le_one, hasSum_constant.unique h2]
  rfl

/-- The remainder of the series after `x − 1` terms, nearly. -/
noncomputable def g (c x : ℝ) : ℝ := 1 / (2 * x) + 1 / (12 * x ^ 2) - c / x ^ 4

/-- What one term of the series exceeds the difference of two remainders by. -/
noncomputable def u (c x : ℝ) : ℝ := 1 / x - (log (x + 1) - log x) - g c x + g c (x + 1)

theorem hasDerivAt_g (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (g c) (-(1 / (2 * x ^ 2)) - 1 / (6 * x ^ 3) + 4 * c / x ^ 5) x := by
  have h1 := ((hasDerivAt_inv hx.ne').const_mul (1 / 2)).add
    (((hasDerivAt_pow 2 x).inv (by positivity)).const_mul (1 / 12)) |>.sub
    (((hasDerivAt_pow 4 x).inv (by positivity)).const_mul c)
  convert h1 using 1
  · ext y
    simp only [g, Pi.add_apply, Pi.sub_apply, Pi.inv_apply]
    ring
  · push_cast
    field_simp
    ring

theorem hasDerivAt_u (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (u c) (-(1 / x ^ 2) - (1 / (x + 1) - 1 / x) -
      (-(1 / (2 * x ^ 2)) - 1 / (6 * x ^ 3) + 4 * c / x ^ 5) +
      (-(1 / (2 * (x + 1) ^ 2)) - 1 / (6 * (x + 1) ^ 3) + 4 * c / (x + 1) ^ 5)) x := by
  have h0 := (hasDerivAt_id' x).add_const 1
  have h1 := (((hasDerivAt_inv hx.ne').sub ((h0.log (by positivity)).sub
    (hasDerivAt_log hx.ne'))).sub (hasDerivAt_g c hx)).add
    ((hasDerivAt_g c (by positivity : 0 < x + 1)).comp x h0)
  convert h1 using 1
  · ext y
    simp only [u, Pi.add_apply, Pi.sub_apply, Function.comp_apply, one_div]
  · simp only [one_div, mul_one]

theorem tendsto_u (c : ℝ) : Tendsto (u c) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hg : Tendsto (g c) atTop (𝓝 0) := by
    have h := ((hi.const_mul (1 / 2)).add ((hi.pow 2).const_mul (1 / 12))).sub
      ((hi.pow 4).const_mul c)
    norm_num at h
    refine h.congr fun x ↦ ?_
    simp only [g, one_div, mul_inv]
    ring
  have hl : Tendsto (fun x : ℝ ↦ log (x + 1) - log x) atTop (𝓝 0) := by
    have h := (continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using hi.const_add 1 : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 1))
    rw [log_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply, ← log_div (by positivity) hx.ne']
    congr 1
    field_simp
  have h := ((hi.sub hl).sub hg).add
    (hg.comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id))
  norm_num at h
  refine h.congr fun x ↦ ?_
  simp [u]

theorem u_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ u (1 / 120) x := by
  have ha : AntitoneOn (u (1 / 120)) (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun y hy ↦
      (hasDerivAt_u _ (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_) fun y hy ↦ ?_
    · rw [interior_Ici] at hy
      exact (hasDerivAt_u _ (zero_lt_one.trans hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hy
      have hy : 0 < y := zero_lt_one.trans hy
      rw [(hasDerivAt_u _ hy).deriv]
      have e : -(1 / y ^ 2) - (1 / (y + 1) - 1 / y) -
          (-(1 / (2 * y ^ 2)) - 1 / (6 * y ^ 3) + 4 * (1 / 120) / y ^ 5) +
          (-(1 / (2 * (y + 1) ^ 2)) - 1 / (6 * (y + 1) ^ 3) + 4 * (1 / 120) / (y + 1) ^ 5) =
          -((5 * y ^ 2 + 5 * y + 1) / (30 * y ^ 5 * (y + 1) ^ 5)) := by
        field_simp
        ring
      rw [e]
      exact neg_nonpos.2 (by positivity)
  refine le_of_tendsto (tendsto_u (1 / 120)) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact ha hx (hx.trans hy) hy

theorem u_nonpos {x : ℝ} (hx : 1 ≤ x) : u 0 x ≤ 0 := by
  have ha : MonotoneOn (u 0) (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun y hy ↦
      (hasDerivAt_u _ (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_) fun y hy ↦ ?_
    · rw [interior_Ici] at hy
      exact (hasDerivAt_u _ (zero_lt_one.trans hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hy
      have hy : 0 < y := zero_lt_one.trans hy
      rw [(hasDerivAt_u _ hy).deriv]
      have e : -(1 / y ^ 2) - (1 / (y + 1) - 1 / y) -
          (-(1 / (2 * y ^ 2)) - 1 / (6 * y ^ 3) + 4 * 0 / y ^ 5) +
          (-(1 / (2 * (y + 1) ^ 2)) - 1 / (6 * (y + 1) ^ 3) + 4 * 0 / (y + 1) ^ 5) =
          1 / (6 * y ^ 3 * (y + 1) ^ 3) := by
        field_simp
        ring
      rw [e]
      positivity
  refine ge_of_tendsto (tendsto_u 0) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact ha hx (hx.trans hy) hy

theorem tendsto_seq (c : ℝ) :
    Tendsto (fun N : ℕ ↦ eulerMascheroniSeq N + g c ((N : ℝ) + 1)) atTop
      (𝓝 eulerMascheroniConstant) := by
  have hi : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h := ((hi.const_mul (1 / 2)).add ((hi.pow 2).const_mul (1 / 12))).sub
    ((hi.pow 4).const_mul c)
  have h' := tendsto_eulerMascheroniSeq.add h
  norm_num at h'
  refine h'.congr fun N ↦ ?_
  simp only [g, one_div, mul_inv]
  ring

theorem seq_step (c : ℝ) (N : ℕ) :
    eulerMascheroniSeq (N + 1) + g c (((N + 1 : ℕ) : ℝ) + 1) =
      eulerMascheroniSeq N + g c ((N : ℝ) + 1) + u c ((N : ℝ) + 1) := by
  simp only [eulerMascheroniSeq, harmonic_succ, u]
  push_cast
  ring

theorem seq_seven : eulerMascheroniSeq 7 = 363 / 140 - 3 * log 2 := by
  have h : harmonic 7 = 363 / 140 := by norm_num [harmonic, Finset.sum_range_succ]
  rw [eulerMascheroniSeq, h, show ((7 : ℕ) : ℝ) + 1 = 2 ^ 3 by norm_num, log_pow]
  norm_num

/-- Euler's constant lies between `0,577215` and `0,577218`. -/
@[euler "E613, 104"]
theorem constant_bounds :
    0.577215 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.577218 := by
  have p (N : ℕ) : (1 : ℝ) ≤ N + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have m1 : Monotone fun N : ℕ ↦ eulerMascheroniSeq N + g (1 / 120) ((N : ℝ) + 1) :=
    monotone_nat_of_le_succ fun N ↦ by
      rw [seq_step]
      linarith [u_nonneg (p N)]
  have m2 : Antitone fun N : ℕ ↦ eulerMascheroniSeq N + g 0 ((N : ℝ) + 1) :=
    antitone_nat_of_succ_le fun N ↦ by
      rw [seq_step]
      linarith [u_nonpos (p N)]
  have h1 := m1.ge_of_tendsto (tendsto_seq _) 7
  have h2 := m2.le_of_tendsto (tendsto_seq _) 7
  simp only [seq_seven, g] at h1 h2
  norm_num at h1 h2
  constructor
  · linarith [log_two_lt_d9]
  · linarith [log_two_gt_d9]

/-- § 24. The term printed `0,000220` is `0,000240`; the eight terms and `0,421782` make then
`0,577210`. The area printed, `0,577190`, is too small by more than two units of the fifth decimal;
the other differs from the truth by less than one. -/
@[euler "E613, 104"]
theorem section_24 : |(0.007692 : ℝ) / 32 - 0.000240| < 0.000001 ∧
    (0.135290 + 0.015799 + 0.003171 + 0.000815 + 0.000240 + 0.000077 + 0.000026 + 0.000010 +
      0.421782 : ℝ) = 0.577210 ∧
    0.00002 < (∫ x in (0 : ℝ)..1, S x) - 0.577190 ∧
    |(∫ x in (0 : ℝ)..1, S x) - 0.577210| < 0.00001 := by
  obtain ⟨h1, h2⟩ := constant_bounds
  rw [area]
  refine ⟨by norm_num [abs_lt], by norm_num, by linarith, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

end Euler.E613
