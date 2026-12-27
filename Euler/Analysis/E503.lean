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
# Euler, E503: the pendulum near the top (§§ 5–9 and 29–36, pp. 161–164 and 177–181)

Leonhard Euler, « De motu oscillatorio penduli cujuscunque, dum arcus datae amplitudinis
absolvit », Acta Academiae Scientiarum Imperialis Petropolitanae 1777: II (1780), pp. 159–182.

**What the pages state.** The angle `φ` of a pendulum with the vertical obeys
`φ'' = -(2g/b) sin φ` (§ 5), `g` being the height of fall in one second and `b` the length of the
equivalent simple pendulum. If `ζ` is the greatest angle and `c = sin ½ζ`, the time of an ascent is
`√b/√(2g)` times `∫ dy/√((1 - yy)(1 - ccyy))` from `0` to `1` (§§ 7–8), and an oscillation is two
such times. The time of a very small oscillation is `Θ = π√b/√(2g)`. For a pendulum that starts at
`5°`, or at `1°`, from the top, Euler finds the times `4,52023 Θ` (§ 33) and `6,12777 Θ` (§ 36).

**What this file proves.** §§ 5–8 are right: an ascent takes the time given (`ascent_time`), such
a motion exists for every `ζ` between `0` and `180°` (`exists_ascent`), and `Θ` is the limit of the
time of an oscillation when `ζ` tends to `0` (`tendsto_small`). The two numbers are wrong: the times
are between `2.87 Θ` and `2.9 Θ` (`time_five`), and between `3.9 Θ` and `3.91 Θ` (`time_one`).
Euler's numbers are close to the integral itself (`K_five`, `K_one`): the factor `2/π` is missing
in the rule of § 29. (For an arc of `180°`, § 11 finds `1,1805 Θ` by the series, for
`1.1803 Θ`.)

**Conventions.** The integral is taken in the variable `θ`, with `y = sin θ` (`K`). An ascent
(`IsAscent`) begins at the vertical, goes up without stopping and ends at rest at the angle `ζ`.

**Limits.** The bounds do not come from Euler's expansions (`K_le`, `le_K`). These, that of § 9 in
powers of `c` and that of §§ 15–28 for a pendulum near the top, are proved in
`Euler.Analysis.E503Descent`, and the sums of the columns in `Euler.Analysis.E503Columns`.
-/

open Real Set

namespace Euler.E503

/-- The integral of **§ 8**, with `y = sin θ`, taken up to the angle `x`. -/
noncomputable def F (c x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..x, (√(1 - c ^ 2 * sin θ ^ 2))⁻¹

/-- The whole integral of **§ 8**. -/
noncomputable def K (c : ℝ) : ℝ := F c (π / 2)

theorem radicand_pos {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (x : ℝ) : 0 < 1 - c ^ 2 * sin x ^ 2 := by
  have h2 : c ^ 2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  nlinarith [sin_sq_le_one x, sq_nonneg (sin x), sq_nonneg c]

theorem integrand_continuous {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) :
    Continuous fun θ ↦ (√(1 - c ^ 2 * sin θ ^ 2))⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun x ↦ (sqrt_pos.2 (radicand_pos h0 h1 x)).ne'

theorem hasDerivAt_F {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (x : ℝ) :
    HasDerivAt (F c) (√(1 - c ^ 2 * sin x ^ 2))⁻¹ x :=
  (integrand_continuous h0 h1).integral_hasStrictDerivAt 0 x |>.hasDerivAt

theorem F_zero (c : ℝ) : F c 0 = 0 := intervalIntegral.integral_same

/-- **An ascent of the pendulum** (**§ 5**): from the vertical to the angle `ζ`, in the time `τ`. -/
structure IsAscent (g b ζ τ : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  pos : 0 < τ
  cont : ContinuousOn φ (Icc 0 τ)
  cont' : ContinuousOn φ' (Icc 0 τ)
  deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt φ (φ' t) t
  deriv' : ∀ t ∈ Ioo 0 τ, HasDerivAt φ' (-(2 * g / b) * sin (φ t)) t
  start : φ 0 = 0
  up : ∀ t ∈ Ioo 0 τ, 0 < φ' t
  top : φ τ = ζ
  rest : φ' τ = 0

/-- The equation of energy, **§ 6**. -/
@[euler "E503, 162"]
theorem IsAscent.energy {g b ζ τ : ℝ} {φ φ' : ℝ → ℝ} (h : IsAscent g b ζ τ φ φ') {t : ℝ}
    (ht : t ∈ Ioo 0 τ) : φ' t ^ 2 = 4 * g / b * (cos (φ t) - cos ζ) := by
  have hsub : Icc t τ ⊆ Icc 0 τ := Icc_subset_Icc ht.1.le le_rfl
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope
    (fun s ↦ φ' s ^ 2 - 4 * g / b * cos (φ s)) (fun _ ↦ 0) ht.2
    (((h.cont'.mono hsub).pow 2).sub
      ((continuous_cos.comp_continuousOn (h.cont.mono hsub)).const_mul _))
    fun s hs ↦ by
      have hs' : s ∈ Ioo 0 τ := ⟨ht.1.trans hs.1, hs.2⟩
      refine (((h.deriv' s hs').pow 2).sub ((h.deriv s hs').cos.const_mul _)).congr_deriv ?_
      push_cast
      ring
  have h2 : τ - t ≠ 0 := (sub_pos.2 ht.2).ne'
  rw [eq_div_iff h2, zero_mul, h.top, h.rest] at he
  linarith

/-- **§§ 7–8: the time of an ascent.** -/
@[euler "E503, 163"]
theorem ascent_time {g b ζ τ : ℝ} {φ φ' : ℝ → ℝ} (hg : 0 < g) (hb : 0 < b) (hζ0 : 0 < ζ)
    (hζ1 : ζ < π) (h : IsAscent g b ζ τ φ φ') : τ = √b / √(2 * g) * K (sin (ζ / 2)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = sin (ζ / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc1 : c < 1 := by
    rw [hc, ← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  obtain ⟨W, hW⟩ : ∃ W, W = √(2 * g / b) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; positivity
  have hW2 : W ^ 2 = 2 * g / b := by rw [hW, sq_sqrt (by positivity)]
  have hmono : StrictMonoOn φ (Icc 0 τ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 τ) h.cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(h.deriv t ht).deriv]
    exact h.up t ht
  have hG : ContinuousOn (fun t ↦ F c (arcsin (sin (φ t / 2) / c))) (Icc 0 τ) := by
    have hF : Continuous (F c) :=
      continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_F hc0.le hc1 x).continuousAt
    exact hF.comp_continuousOn (continuous_arcsin.comp_continuousOn
      ((continuous_sin.comp_continuousOn (h.cont.div_const 2)).div_const c))
  have hd : ∀ t ∈ Ioo 0 τ, HasDerivAt (fun t ↦ F c (arcsin (sin (φ t / 2) / c))) W t := by
    intro t ht
    have h1 : 0 < φ t := by
      have := hmono (left_mem_Icc.2 h.pos.le) (Ioo_subset_Icc_self ht) ht.1
      rwa [h.start] at this
    have h2 : φ t < ζ := by
      have := hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 h.pos.le) ht.2
      rwa [h.top] at this
    have hs0 : 0 < sin (φ t / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsc : sin (φ t / 2) < c := by
      rw [hc]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hcos : 0 < cos (φ t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hu0 : 0 < sin (φ t / 2) / c := by positivity
    have hu1 : sin (φ t / 2) / c < 1 := (div_lt_one hc0).2 hsc
    have hr : 0 < 1 - (sin (φ t / 2) / c) ^ 2 := by nlinarith
    have hφ' : φ' t = 2 * W * c * √(1 - (sin (φ t / 2) / c) ^ 2) := by
      refine (pow_left_inj₀ (h.up t ht).le (by positivity) two_ne_zero).1 ?_
      rw [h.energy ht, mul_pow, sq_sqrt hr.le, show φ t = 2 * (φ t / 2) by ring,
        show ζ = 2 * (ζ / 2) by ring, cos_two_mul, cos_two_mul, cos_sq', cos_sq', ← hc,
        show 2 * (φ t / 2) / 2 = φ t / 2 by ring, mul_pow, mul_pow, hW2]
      field_simp
      ring
    have hF := (hasDerivAt_F hc0.le hc1 (arcsin (sin (φ t / 2) / c))).comp t
      ((hasDerivAt_arcsin (by linarith) hu1.ne).comp t
        ((((h.deriv t ht).div_const 2).sin).div_const c))
    refine hF.congr_deriv ?_
    have hsq : √(1 - c ^ 2 * (sin (φ t / 2) / c) ^ 2) = cos (φ t / 2) := by
      rw [show 1 - c ^ 2 * (sin (φ t / 2) / c) ^ 2 = cos (φ t / 2) ^ 2 by
        rw [cos_sq']; field_simp, sqrt_sq hcos.le]
    rw [sin_arcsin (by linarith) hu1.le, hsq, hφ']
    have := (sqrt_pos.2 hr).ne'
    generalize √(1 - (sin (φ t / 2) / c) ^ 2) = R at *
    field_simp
  obtain ⟨s, -, he⟩ := exists_hasDerivAt_eq_slope _ _ h.pos hG hd
  have hτ := h.pos.ne'
  rw [h.top, h.start, ← hc, div_self hc0.ne', zero_div, sin_zero, zero_div, arcsin_zero, arcsin_one,
    F_zero, sub_zero, sub_zero, eq_div_iff hτ] at he
  rw [← hc, K, ← he, hW, sqrt_div (by positivity)]
  have h1 : √b ≠ 0 := by positivity
  have h2 : √(2 * g) ≠ 0 := by positivity
  field_simp

theorem F_strictMono {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) : StrictMono (F c) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_F h0 h1 x).deriv]
    exact inv_pos.2 (sqrt_pos.2 (radicand_pos h0 h1 x))

theorem one_le_integrand {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (x : ℝ) :
    1 ≤ (√(1 - c ^ 2 * sin x ^ 2))⁻¹ := by
  refine (one_le_inv₀ (sqrt_pos.2 (radicand_pos h0 h1 x))).2 (sqrt_le_one.2 ?_)
  have := mul_nonneg (sq_nonneg c) (sq_nonneg (sin x))
  linarith

theorem F_surjective {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) : Function.Surjective (F c) := by
  have hm : Monotone fun x ↦ F c x - x := by
    refine monotone_of_deriv_nonneg
      (fun x ↦ ((hasDerivAt_F h0 h1 x).sub (hasDerivAt_id x)).differentiableAt) fun x ↦ ?_
    change 0 ≤ deriv (F c - id) x
    rw [((hasDerivAt_F h0 h1 x).sub (hasDerivAt_id x)).deriv]
    linarith [one_le_integrand h0 h1 x]
  have hF : Continuous (F c) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_F h0 h1 x).continuousAt
  refine hF.surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    have := hm hx
    simp only [F_zero, sub_zero, id] at this ⊢
    linarith
  · refine Filter.tendsto_atBot_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_le_atBot 0] with x hx
    have := hm hx
    simp only [F_zero, sub_zero, id] at this ⊢
    linarith

/-- **The motion exists**: for every `ζ` between `0` and `180°` there is an ascent to `ζ`. -/
@[euler "E503, 161-163"]
theorem exists_ascent {g b ζ : ℝ} (hg : 0 < g) (hb : 0 < b) (hζ0 : 0 < ζ) (hζ1 : ζ < π) :
    ∃ τ φ φ', IsAscent g b ζ τ φ φ' := by
  obtain ⟨c, hc⟩ : ∃ c, c = sin (ζ / 2) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc1 : c < 1 := by
    rw [hc, ← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  obtain ⟨W, hW⟩ : ∃ W, W = √(2 * g / b) := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; positivity
  have hW2 : W ^ 2 = 2 * g / b := by rw [hW, sq_sqrt (by positivity)]
  -- the inverse function of `F`
  let e := (F_strictMono hc0.le hc1).orderIsoOfSurjective _ (F_surjective hc0.le hc1)
  have heF (x : ℝ) : e.symm (F c x) = x := e.symm_apply_apply x
  have hFe (x : ℝ) : F c (e.symm x) = x := e.apply_symm_apply x
  have hed (x : ℝ) : HasDerivAt e.symm √(1 - c ^ 2 * sin (e.symm x) ^ 2) x := by
    have := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (hasDerivAt_F hc0.le hc1 (e.symm x))
      (inv_ne_zero (sqrt_pos.2 (radicand_pos hc0.le hc1 _)).ne') (Filter.Eventually.of_forall hFe)
    rwa [inv_inv] at this
  have ha (t : ℝ) : HasDerivAt (fun t ↦ e.symm (W * t))
      (√(1 - c ^ 2 * sin (e.symm (W * t)) ^ 2) * W) t := by
    have h1 : HasDerivAt (fun t ↦ W * t) W t := by simpa using (hasDerivAt_id t).const_mul W
    exact (hed (W * t)).comp t h1
  have hu (x : ℝ) : -1 < c * sin x ∧ c * sin x < 1 := by
    rw [← abs_lt, ← sq_lt_one_iff_abs_lt_one, mul_pow]
    linarith [radicand_pos hc0.le hc1 x]
  have hd (t : ℝ) : HasDerivAt (fun t ↦ 2 * arcsin (c * sin (e.symm (W * t))))
      (2 * W * c * cos (e.symm (W * t))) t := by
    have h1 := ((hasDerivAt_arcsin (hu (e.symm (W * t))).1.ne' (hu (e.symm (W * t))).2.ne).comp t
      ((ha t).sin.const_mul c)).const_mul 2
    refine h1.congr_deriv ?_
    have := (sqrt_pos.2 (radicand_pos hc0.le hc1 (e.symm (W * t)))).ne'
    rw [mul_pow]
    field_simp
  have hd' (t : ℝ) : HasDerivAt (fun t ↦ 2 * W * c * cos (e.symm (W * t)))
      (-(2 * g / b) * sin (2 * arcsin (c * sin (e.symm (W * t))))) t := by
    refine ((ha t).cos.const_mul (2 * W * c)).congr_deriv ?_
    rw [sin_two_mul, sin_arcsin (hu _).1.le (hu _).2.le, cos_arcsin, ← hW2, mul_pow]
    ring
  have e0 : e.symm 0 = 0 := by simpa [F_zero] using heF 0
  have eK : e.symm (K c) = π / 2 := heF _
  have hK : 0 < K c := by
    have := F_strictMono hc0.le hc1 (show (0 : ℝ) < π / 2 by positivity)
    rwa [F_zero] at this
  have hWτ : W * (K c / W) = K c := by field_simp
  refine ⟨K c / W, fun t ↦ 2 * arcsin (c * sin (e.symm (W * t))),
    fun t ↦ 2 * W * c * cos (e.symm (W * t)), by positivity,
    fun t _ ↦ (hd t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hd' t).continuousAt.continuousWithinAt, fun t _ ↦ hd t, fun t _ ↦ hd' t, ?_,
    fun t ht ↦ ?_, ?_, ?_⟩
  · simp [e0]
  · have h1 : 0 < e.symm (W * t) := by
      rw [← e0]
      exact e.symm.strictMono (mul_pos hW0 ht.1)
    have h2 : e.symm (W * t) < π / 2 := by
      rw [← eK]
      exact e.symm.strictMono (by rw [← hWτ]; exact mul_lt_mul_of_pos_left ht.2 hW0)
    have := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
    positivity
  · simp only [hWτ, eK, sin_pi_div_two, mul_one]
    rw [hc, arcsin_sin (by linarith) (by linarith)]
    ring
  · simp only [hWτ, eK, cos_pi_div_two, mul_zero]

/-! ### Bounds of the integral -/

theorem K_eq {c k : ℝ} (h : c ^ 2 + k ^ 2 = 1) :
    K c = ∫ x in (0 : ℝ)..π / 2, (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹ := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
    (fun θ ↦ (√(1 - c ^ 2 * sin θ ^ 2))⁻¹) (π / 2)
  rw [sub_self, sub_zero] at h1
  rw [K, F, ← h1]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [sin_pi_div_two_sub]
  congr 2
  linear_combination -cos x ^ 2 * h - sin_sq_add_cos_sq x

theorem half_integral_continuous {k : ℝ} (hk : 0 < k) :
    Continuous fun x ↦ (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹ := by
  refine Continuous.inv₀ (by fun_prop) fun x ↦ (sqrt_pos.2 ?_).ne'
  rcases eq_or_ne (sin x) 0 with h | h
  · have := sin_sq_add_cos_sq x
    rw [h] at this ⊢
    nlinarith [pow_pos hk 2]
  · positivity

theorem hasDerivAt_first {k x : ℝ} (hk : 0 < k) (hx : 0 < cos x) :
    HasDerivAt (fun x ↦ arsinh (tan x / k))
      ((√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹ / cos x) x := by
  refine (((hasDerivAt_tan hx.ne').div_const k).arsinh).congr_deriv ?_
  have h1 : √(1 + (tan x / k) ^ 2) = √(sin x ^ 2 + k ^ 2 * cos x ^ 2) / (k * cos x) := by
    rw [show 1 + (tan x / k) ^ 2 = (sin x ^ 2 + k ^ 2 * cos x ^ 2) / (k * cos x) ^ 2 by
      rw [tan_eq_sin_div_cos]; field_simp; ring, sqrt_div (by positivity),
      sqrt_sq (by positivity)]
  have h2 : 0 < √(sin x ^ 2 + k ^ 2 * cos x ^ 2) := sqrt_pos.2 (by positivity)
  rw [h1, smul_eq_mul]
  field_simp

theorem hasDerivAt_second {x : ℝ} (hx : 0 < sin x) :
    HasDerivAt (fun x ↦ -arsinh (cos x / sin x)) (sin x)⁻¹ x := by
  have h0 := (((hasDerivAt_cos x).div (hasDerivAt_sin x) hx.ne').arsinh).neg
  refine h0.congr_deriv ?_
  have h1 : √(1 + (cos x / sin x) ^ 2) = (sin x)⁻¹ := by
    rw [show 1 + (cos x / sin x) ^ 2 = ((sin x)⁻¹) ^ 2 by
      field_simp; linear_combination sin_sq_add_cos_sq x, sqrt_sq (by positivity)]
  simp only [Pi.div_apply]
  rw [h1, smul_eq_mul]
  field_simp
  linear_combination sin_sq_add_cos_sq x

theorem hasDerivAt_tan_sq {x : ℝ} (hx : 0 < cos x) :
    HasDerivAt (fun x ↦ tan x ^ 2 / 4) (sin x / (2 * cos x ^ 3)) x := by
  refine (((hasDerivAt_tan hx.ne').pow 2).div_const 4).congr_deriv ?_
  rw [tan_eq_sin_div_cos, show 2 - 1 = 1 from rfl, pow_one]
  push_cast
  field_simp
  ring

theorem hasDerivAt_cot_sq {k x : ℝ} (hx : 0 < sin x) :
    HasDerivAt (fun x ↦ k ^ 2 * (cos x / sin x) ^ 2 / 4)
      (-(k ^ 2 * cos x / (2 * sin x ^ 3))) x := by
  refine (((((hasDerivAt_cos x).div (hasDerivAt_sin x) hx.ne').pow 2).const_mul
    (k ^ 2)).div_const 4).congr_deriv ?_
  simp only [Pi.div_apply]
  rw [show 2 - 1 = 1 from rfl, pow_one, show -sin x * sin x - cos x * cos x = -1 by
    linear_combination -sin_sq_add_cos_sq x]
  push_cast
  field_simp
  ring

/-- The integral is cut at the angle whose tangent is `√k`. -/
theorem cut_angle {k : ℝ} (hk : 0 < k) :
    0 < arctan √k ∧ arctan √k < π / 2 ∧ tan (arctan √k) / k = (√k)⁻¹ ∧
      cos (arctan √k) / sin (arctan √k) = (√k)⁻¹ := by
  have h0 : 0 < √k := sqrt_pos.2 hk
  refine ⟨arctan_pos.2 h0, arctan_lt_pi_div_two _, ?_, ?_⟩
  · rw [tan_arctan]
    have := mul_self_sqrt hk.le
    field_simp
    linarith
  · rw [← inv_div, ← tan_eq_sin_div_cos, tan_arctan]

/-- An upper bound of the integral. -/
theorem K_le {c k : ℝ} (hk : 0 < k) (h : c ^ 2 + k ^ 2 = 1) : K c ≤ 2 * arsinh (√k)⁻¹ := by
  obtain ⟨h0, h1, h2, h3⟩ := cut_angle hk
  have hc := half_integral_continuous hk
  rw [K_eq h, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 _)
    (hc.intervalIntegrable (arctan √k) _)]
  generalize arctan √k = a at *
  have hcos (x) (hx : x ∈ Icc 0 a) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2.trans_lt h1⟩
  have hsin (x) (hx : x ∈ Icc a (π / 2)) : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi (h0.trans_le hx.1) (by linarith [hx.2, pi_pos])
  have b1 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (φ := fun x ↦ (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹) h0.le
    (fun x hx ↦ (hasDerivAt_first hk (hcos x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_first hk (hcos x (Ioo_subset_Icc_self hx))).hasDerivWithinAt)
    hc.continuousOn.integrableOn_Icc
    (fun x hx ↦ le_div_self (by positivity) (hcos x (Ioo_subset_Icc_self hx)) (cos_le_one x))
  have b2 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (φ := fun x ↦ (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹) h1.le
    (fun x hx ↦ (hasDerivAt_second (hsin x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_second (hsin x (Ioo_subset_Icc_self hx))).hasDerivWithinAt)
    hc.continuousOn.integrableOn_Icc
    (fun x hx ↦ by
      refine inv_anti₀ (hsin x (Ioo_subset_Icc_self hx)) (le_sqrt_of_sq_le ?_)
      linarith [mul_nonneg (sq_nonneg k) (sq_nonneg (cos x))])
  simp only [h2, h3, tan_zero, zero_div, arsinh_zero, cos_pi_div_two, neg_zero] at b1 b2
  linarith

/-- A lower bound of the integral. -/
theorem le_K {c k : ℝ} (hk : 0 < k) (h : c ^ 2 + k ^ 2 = 1) :
    2 * arsinh (√k)⁻¹ - k / 2 ≤ K c := by
  obtain ⟨h0, h1, h2, h3⟩ := cut_angle hk
  have h4 : tan (arctan √k) ^ 2 = k := by rw [tan_arctan, sq_sqrt hk.le]
  have hkk : k ^ 2 * ((√k)⁻¹) ^ 2 = k := by rw [inv_pow, sq_sqrt hk.le]; field_simp
  have hc := half_integral_continuous hk
  rw [K_eq h, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 _)
    (hc.intervalIntegrable (arctan √k) _)]
  generalize arctan √k = a at *
  have hcos (x) (hx : x ∈ Icc 0 a) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2.trans_lt h1⟩
  have hsin (x) (hx : x ∈ Icc a (π / 2)) : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi (h0.trans_le hx.1) (by linarith [hx.2, pi_pos])
  have b1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (φ := fun x ↦ (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹) h0.le
    (fun x hx ↦ ((hasDerivAt_first hk (hcos x hx)).sub
      (hasDerivAt_tan_sq (hcos x hx))).continuousAt.continuousWithinAt)
    (fun x hx ↦ ((hasDerivAt_first hk (hcos x (Ioo_subset_Icc_self hx))).sub
      (hasDerivAt_tan_sq (hcos x (Ioo_subset_Icc_self hx)))).hasDerivWithinAt)
    hc.continuousOn.integrableOn_Icc
    (fun x hx ↦ by
      have c0 := hcos x (Ioo_subset_Icc_self hx)
      have c1 := cos_le_one x
      have s0 : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
      have hD : (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹ ≤ (sin x)⁻¹ :=
        inv_anti₀ s0 (le_sqrt_of_sq_le
          (by linarith [mul_nonneg (sq_nonneg k) (sq_nonneg (cos x))]))
      have hD0 : 0 ≤ (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹ := by positivity
      generalize (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹ = D at *
      have e1 : D / cos x - D = D * ((1 - cos x) / cos x) := by field_simp
      have e2 : D * ((1 - cos x) / cos x) ≤ (sin x)⁻¹ * ((1 - cos x) / cos x) :=
        mul_le_mul_of_nonneg_right hD (div_nonneg (by linarith) c0.le)
      have e3 : (sin x)⁻¹ * ((1 - cos x) / cos x) ≤ sin x / (2 * cos x ^ 3) := by
        rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have e4 := sin_sq_add_cos_sq x
        have e5 : 0 ≤ cos x * (1 - cos x) ^ 2 * (1 + 2 * cos x) := by positivity
        linear_combination e5 - cos x * e4
      linarith)
  have b2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (φ := fun x ↦ (√(sin x ^ 2 + k ^ 2 * cos x ^ 2))⁻¹) h1.le
    (fun x hx ↦ ((hasDerivAt_second (hsin x hx)).add
      (hasDerivAt_cot_sq (k := k) (hsin x hx))).continuousAt.continuousWithinAt)
    (fun x hx ↦ ((hasDerivAt_second (hsin x (Ioo_subset_Icc_self hx))).add
      (hasDerivAt_cot_sq (k := k) (hsin x (Ioo_subset_Icc_self hx)))).hasDerivWithinAt)
    hc.continuousOn.integrableOn_Icc
    (fun x hx ↦ by
      have s0 := hsin x (Ioo_subset_Icc_self hx)
      have c0 : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [h0, hx.1, pi_pos], hx.2⟩
      have c1 := cos_le_one x
      obtain ⟨m, hm⟩ : ∃ m, m = k ^ 2 * cos x ^ 2 / sin x ^ 2 := ⟨_, rfl⟩
      have hm0 : 0 ≤ m := by rw [hm]; positivity
      -- `√(1 + m) ≤ 1 + m/2`
      have hD : √(sin x ^ 2 + k ^ 2 * cos x ^ 2) ≤ sin x * (1 + m / 2) := by
        refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have : k ^ 2 * cos x ^ 2 = sin x ^ 2 * m := by rw [hm]; field_simp
        rw [this]
        nlinarith [mul_nonneg (sq_nonneg (sin x)) (sq_nonneg m)]
      have hD0 : 0 < √(sin x ^ 2 + k ^ 2 * cos x ^ 2) := sqrt_pos.2 (by positivity)
      refine le_trans ?_ (inv_anti₀ hD0 hD)
      have e1 : 1 - m / 2 ≤ (1 + m / 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith
      have e2 : (sin x)⁻¹ * (1 - m / 2) ≤ (sin x * (1 + m / 2))⁻¹ := by
        rw [mul_inv]
        exact mul_le_mul_of_nonneg_left e1 (by positivity)
      refine le_trans ?_ e2
      have e3 : (sin x)⁻¹ * (m / 2) ≤ k ^ 2 * cos x / (2 * sin x ^ 3) := by
        rw [hm, show (sin x)⁻¹ * (k ^ 2 * cos x ^ 2 / sin x ^ 2 / 2) =
          k ^ 2 * cos x ^ 2 / (2 * sin x ^ 3) by field_simp]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg k))
          (by positivity)
        nlinarith
      linarith)
  simp only [Pi.sub_apply, Pi.add_apply, h2, h3, h4, hkk, tan_zero, zero_div, arsinh_zero,
    cos_pi_div_two, neg_zero] at b1 b2
  norm_num at b1 b2
  linarith

theorem two_arsinh {k : ℝ} (hk : 0 < k) :
    2 * arsinh (√k)⁻¹ = log ((1 + √(1 + k)) ^ 2 / k) := by
  have h0 : 0 < √k := sqrt_pos.2 hk
  have h1 : √(1 + ((√k)⁻¹) ^ 2) = √(1 + k) / √k := by
    rw [← sqrt_div (by positivity), inv_pow, sq_sqrt hk.le]
    congr 1
    field_simp
    ring
  rw [arsinh, h1, show (√k)⁻¹ + √(1 + k) / √k = (1 + √(1 + k)) / √k by field_simp,
    ← Nat.cast_ofNat, ← log_pow, div_pow, sq_sqrt hk.le]

theorem log_lt_of_pow {x : ℝ} {p q : ℕ} (hx : 0 < x) (hq : 0 < q) (hp : p ≠ 0)
    (h : x ^ q < 2.7182818283 ^ p) : log x < p / q := by
  rw [lt_div_iff₀ (by positivity), mul_comm, ← log_pow, log_lt_iff_lt_exp (by positivity),
    ← mul_one (p : ℝ), exp_natCast_mul]
  exact h.trans (pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) hp)

theorem lt_log_of_pow {x : ℝ} {p q : ℕ} (hx : 0 < x) (hq : 0 < q) (hp : p ≠ 0)
    (h : 2.7182818286 ^ p < x ^ q) : (p / q : ℝ) < log x := by
  rw [div_lt_iff₀ (by positivity), mul_comm, ← log_pow, lt_log_iff_exp_lt (by positivity),
    ← mul_one (p : ℝ), exp_natCast_mul]
  exact (pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le hp).trans h

theorem arg_le {k : ℝ} (hk : 0 < k) : (1 + √(1 + k)) ^ 2 / k ≤ 4 / k + 2 + k / 4 := by
  have h1 : √(1 + k) ≤ 1 + k / 2 := sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg k]⟩
  have h2 : (1 + √(1 + k)) ^ 2 ≤ (2 + k / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [show 4 / k + 2 + k / 4 = (2 + k / 2) ^ 2 / k by field_simp; ring]
  exact div_le_div_of_nonneg_right h2 hk.le

theorem le_arg {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m) (h : m ^ 2 ≤ 1 + k) :
    (1 + m) ^ 2 / k ≤ (1 + √(1 + k)) ^ 2 / k :=
  div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith [le_sqrt_of_sq_le h]) 2) hk.le

/-- The value of the integral at `5°` from the top. Euler has `4,52023`. -/
@[euler "E503, 179"]
theorem K_five : 4.51 < K (cos (π / 72)) ∧ K (cos (π / 72)) < 4.55 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have hk1 : sin (π / 72) < 0.043634 := (sin_lt (by positivity)).trans (by linarith)
  have hk0 : 0.043612 < sin (π / 72) := by
    have h3 := sin_gt_sub_cube (x := π / 72) (by positivity)
    have h4 : (π / 72) ^ 3 ≤ 0.043634 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    norm_num at h1 h3 h4 ⊢
    linarith
  have hcs : cos (π / 72) ^ 2 + sin (π / 72) ^ 2 = 1 := cos_sq_add_sin_sq _
  generalize sin (π / 72) = k at *
  have hk : 0 < k := lt_trans (by norm_num) hk0
  have u := K_le hk hcs
  have l := le_K hk hcs
  rw [two_arsinh hk] at u l
  constructor
  · have a1 := le_arg (m := 1.0215) hk (by norm_num) (by norm_num at hk0 ⊢; linarith)
    have a2 : 93.6 < (1 + 1.0215 : ℝ) ^ 2 / k := by
      rw [lt_div_iff₀ hk]
      norm_num at hk1 ⊢
      linarith
    have a3 := lt_log_of_pow (x := 93.6) (p := 68) (q := 15) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have a4 := log_lt_log (by norm_num) (a2.trans_le a1)
    norm_num at a3 a4 hk1 ⊢
    linarith
  · have a1 : 4 / k < 91.72 := by
      rw [div_lt_iff₀ hk]
      norm_num at hk0 ⊢
      linarith
    have a2 : (1 + √(1 + k)) ^ 2 / k < 93.8 := by
      refine (arg_le hk).trans_lt ?_
      norm_num at a1 hk1 ⊢
      linarith
    have a3 := log_lt_of_pow (x := 93.8) (p := 91) (q := 20) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have a4 := log_lt_log (by positivity) a2
    norm_num at a3 a4 ⊢
    linarith

/-- The value of the integral at `1°` from the top. Euler has `6,12777`. -/
@[euler "E503, 181"]
theorem K_one : 6.1267 < K (cos (π / 360)) ∧ K (cos (π / 360)) < 6.14 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  have hk1 : sin (π / 360) < 0.0087267 := (sin_lt (by positivity)).trans (by linarith)
  have hk0 : 0.0087264 < sin (π / 360) := by
    have h3 := sin_gt_sub_cube (x := π / 360) (by positivity)
    have h4 : (π / 360) ^ 3 ≤ 0.0087267 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    norm_num at h1 h3 h4 ⊢
    linarith
  have hcs : cos (π / 360) ^ 2 + sin (π / 360) ^ 2 = 1 := cos_sq_add_sin_sq _
  generalize sin (π / 360) = k at *
  have hk : 0 < k := lt_trans (by norm_num) hk0
  have u := K_le hk hcs
  have l := le_K hk hcs
  rw [two_arsinh hk] at u l
  constructor
  · have a1 := le_arg (m := 1.00435) hk (by norm_num) (by norm_num at hk0 ⊢; linarith)
    have a2 : 460.3 < (1 + 1.00435 : ℝ) ^ 2 / k := by
      rw [lt_div_iff₀ hk]
      norm_num at hk1 ⊢
      linarith
    have a3 := lt_log_of_pow (x := 460.3) (p := 233) (q := 38) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have a4 := log_lt_log (by norm_num) (a2.trans_le a1)
    norm_num at a3 a4 hk1 ⊢
    linarith
  · have a1 : 4 / k < 458.4 := by
      rw [div_lt_iff₀ hk]
      norm_num at hk0 ⊢
      linarith
    have a2 : (1 + √(1 + k)) ^ 2 / k < 461 := by
      refine (arg_le hk).trans_lt ?_
      norm_num at a1 hk1 ⊢
      linarith
    have a3 := log_lt_of_pow (x := 461) (p := 135) (q := 22) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have a4 := log_lt_log (by positivity) a2
    norm_num at a3 a4 ⊢
    linarith

/-! ### The times -/

/-- The time `Θ` of a very small oscillation (**§ 9** and **§ 29**). -/
@[euler "E503, 177"]
noncomputable def Θ (g b : ℝ) : ℝ := π * √b / √(2 * g)

/-- **The time of an oscillation**, which is twice that of an ascent: `Θ` times `2/π` times the
integral. The rule of § 29 leaves `2/π` out. -/
@[euler "E503, 164"]
theorem oscillation_time {g b ζ τ : ℝ} {φ φ' : ℝ → ℝ} (hg : 0 < g) (hb : 0 < b) (hζ0 : 0 < ζ)
    (hζ1 : ζ < π) (h : IsAscent g b ζ τ φ φ') : 2 * τ = Θ g b * (2 / π * K (sin (ζ / 2))) := by
  rw [ascent_time hg hb hζ0 hζ1 h, Θ]
  have := pi_pos
  field_simp

theorem le_K_small {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) : π / 2 ≤ K c := by
  have h2 : ∫ _ in (0 : ℝ)..π / 2, (1 : ℝ) = π / 2 := by simp
  rw [← h2]
  exact intervalIntegral.integral_mono_on (by positivity) (by simp)
    ((integrand_continuous h0 h1).intervalIntegrable _ _) fun x _ ↦ one_le_integrand h0 h1 x

theorem K_small_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) : K c ≤ π / 2 * (√(1 - c ^ 2))⁻¹ := by
  have h2 : ∫ _ in (0 : ℝ)..π / 2, (√(1 - c ^ 2))⁻¹ = π / 2 * (√(1 - c ^ 2))⁻¹ := by simp
  rw [← h2]
  refine intervalIntegral.integral_mono_on (by positivity)
    ((integrand_continuous h0 h1).intervalIntegrable _ _) (by simp) fun x _ ↦ ?_
  refine inv_anti₀ (sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ h0 h1 two_ne_zero))) (sqrt_le_sqrt ?_)
  nlinarith [sin_sq_le_one x, sq_nonneg c]

/-- `Θ` is the limit of the time of an oscillation when the angle `ζ` tends to `0`. -/
@[euler "E503, 164"]
theorem tendsto_small (g b : ℝ) :
    Filter.Tendsto (fun ζ ↦ Θ g b * (2 / π * K (sin (ζ / 2)))) (nhdsWithin 0 (Ioi 0))
      (nhds (Θ g b)) := by
  have hK : Filter.Tendsto (fun ζ ↦ K (sin (ζ / 2))) (nhdsWithin 0 (Ioi 0)) (nhds (π / 2)) := by
    have hu : Filter.Tendsto (fun ζ : ℝ ↦ π / 2 * (√(1 - sin (ζ / 2) ^ 2))⁻¹)
        (nhdsWithin 0 (Ioi 0)) (nhds (π / 2)) := by
      have hc : ContinuousAt (fun ζ : ℝ ↦ π / 2 * (√(1 - sin (ζ / 2) ^ 2))⁻¹) 0 :=
        continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by simp))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have hev : ∀ᶠ ζ : ℝ in nhdsWithin 0 (Ioi 0), 0 ≤ sin (ζ / 2) ∧ sin (ζ / 2) < 1 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ζ hζ
      exact ⟨sin_nonneg_of_nonneg_of_le_pi (by linarith [hζ.1]) (by linarith [hζ.2, pi_gt_three]),
        (sin_lt (by linarith [hζ.1])).trans (by linarith [hζ.2])⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hev] with ζ hζ using le_K_small hζ.1 hζ.2
    · filter_upwards [hev] with ζ hζ using K_small_le hζ.1 hζ.2
  have := (hK.const_mul (2 / π)).const_mul (Θ g b)
  have hp := pi_pos.ne'
  rwa [show Θ g b * (2 / π * (π / 2)) = Θ g b by field_simp] at this

theorem Θ_pos {g b : ℝ} (hg : 0 < g) (hb : 0 < b) : 0 < Θ g b := by
  unfold Θ
  positivity

/-- **§§ 30–33, corrected**: the pendulum starts at `5°` from the top and describes `350°`. An
oscillation takes between `2.87 Θ` and `2.9 Θ`, not `4,52023 Θ`. -/
@[euler "E503, 177-179"]
theorem time_five {g b τ : ℝ} {φ φ' : ℝ → ℝ} (hg : 0 < g) (hb : 0 < b)
    (h : IsAscent g b (π - π / 36) τ φ φ') :
    2.87 * Θ g b < 2 * τ ∧ 2 * τ < 2.9 * Θ g b := by
  have hp := pi_pos
  rw [oscillation_time hg hb (by linarith) (by linarith) h,
    show (π - π / 36) / 2 = π / 2 - π / 72 by ring, sin_pi_div_two_sub, mul_comm (Θ g b)]
  obtain ⟨h1, h2⟩ := K_five
  have hΘ := Θ_pos hg hb
  constructor <;> refine mul_lt_mul_of_pos_right ?_ hΘ
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hp]
    have := pi_lt_d6
    norm_num at h1 this ⊢
    linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
    have := pi_gt_d6
    norm_num at h2 this ⊢
    linarith

/-- **§§ 34–36, corrected**: the pendulum starts at `1°` from the top and describes `358°`. An
oscillation takes between `3.9 Θ` and `3.91 Θ`, not `6,12777 Θ`. -/
@[euler "E503, 179-181"]
theorem time_one {g b τ : ℝ} {φ φ' : ℝ → ℝ} (hg : 0 < g) (hb : 0 < b)
    (h : IsAscent g b (π - π / 180) τ φ φ') :
    3.9 * Θ g b < 2 * τ ∧ 2 * τ < 3.91 * Θ g b := by
  have hp := pi_pos
  rw [oscillation_time hg hb (by linarith) (by linarith) h,
    show (π - π / 180) / 2 = π / 2 - π / 360 by ring, sin_pi_div_two_sub, mul_comm (Θ g b)]
  obtain ⟨h1, h2⟩ := K_one
  have hΘ := Θ_pos hg hb
  constructor <;> refine mul_lt_mul_of_pos_right ?_ hΘ
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hp]
    have := pi_lt_d6
    norm_num at h1 this ⊢
    linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
    have := pi_gt_d6
    norm_num at h2 this ⊢
    linarith

end Euler.E503
