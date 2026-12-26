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
# Euler, E16: the quickest descent in a resisting medium (§ 673, p. 365)

Leonhard Euler, « Mechanica sive motus scientia analytice exposita », tomus II, Petropoli 1736.

**What the page states.** In any resisting medium, and for any forces, the curve on which the
centrifugal force is equal to the normal force, and in the same direction, is the brachistochrone.
With `v` the height due to the speed, `r` the radius of curvature and gravity `1` along `x`:
`2v/r = dy/ds`, where `dv = dx − R ds` and `R` is the resistance. Euler has the same theorem in a
letter to Daniel Bernoulli of 1734 (E864, p. 137).

**Already known.** The theorem is false, as Euler says himself in E759, §§ 1–3 (presented in 1780),
where he adds that he had put it right in his book on isoperimetric problems (E65). He then says
that his curves remain the quickest among those which give the body the same speed at the end.

**What this file proves.** That last statement is false as well. Let the resistance be constant,
half of the weight. The curve `x = sin t + (t + sin t cos t)/2`, `y = 1 − cos t + (sin t)²/2`,
described from rest at `t = 0`, satisfies Euler's condition (`condition`). For every `c` between
`0` and `π` there is another smooth curve with the same ends as the arc from `0` to `c`, of the same
length, on which the body arrives with the same speed, and in less time (`not_quickest`). So the
curve is the quickest neither among all curves (E16) nor among those of the same final speed (E759).


**Two more places.** In § 453 (p. 228) the cusp of the curve isochronous with a circle is put at
`x = a` for `L = 2a`. Its condition is not met there (`page_228`); the cusp is near `x = 0,0777a`
(`cusp`). In § 839 (p. 467) `Px + Qy = 0` is written for a function `z` of one dimension; the sum is
`z` (`page_467`).

**Limits.** One law of resistance, `R = 1/2`. For a resistance which depends on the speed nothing is
proved. The true brachistochrone is not determined.
-/

namespace Euler.E016

open Real Set MeasureTheory intervalIntegral

/-! ### The descent -/

/-- `ds/dt`. -/
noncomputable def rate (x y : ℝ → ℝ) (t : ℝ) : ℝ := √(deriv x t ^ 2 + deriv y t ^ 2)

/-- The height due to the speed, from rest at `t = 0`: `dv = dx − ds/2`. -/
noncomputable def height (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t - x 0 - (∫ u in (0 : ℝ)..t, rate x y u) / 2

/-- The time `∫ ds/√v`. -/
noncomputable def time (x y : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..c, rate x y t / √(height x y t)

/-- The curve of the theorem: abscissa, along the vertical. -/
noncomputable def X (t : ℝ) : ℝ := sin t + (t + sin t * cos t) / 2

/-- The curve of the theorem: ordinate. -/
noncomputable def Y (t : ℝ) : ℝ := 1 - cos t + sin t ^ 2 / 2

theorem one_add_cos_nonneg (t : ℝ) : 0 ≤ 1 + cos t := by linarith [neg_one_le_cos t]

theorem one_add_cos_pos {t : ℝ} (h0 : 0 ≤ t) (h : t < π) : 0 < 1 + cos t := by
  have := cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl h
  rw [cos_pi] at this
  linarith

theorem hasDerivAt_X (t : ℝ) : HasDerivAt X (cos t * (1 + cos t)) t := by
  refine ((hasDerivAt_sin t).add (((hasDerivAt_id t).add
    ((hasDerivAt_sin t).mul (hasDerivAt_cos t))).div_const 2)).congr_deriv ?_
  linear_combination (-1 / 2) * sin_sq_add_cos_sq t

theorem hasDerivAt_Y (t : ℝ) : HasDerivAt Y (sin t * (1 + cos t)) t := by
  refine (((hasDerivAt_cos t).const_sub 1).add
    (((hasDerivAt_sin t).pow 2).div_const 2)).congr_deriv ?_
  push_cast
  ring

theorem deriv_X : deriv X = fun t ↦ cos t * (1 + cos t) := funext fun t ↦ (hasDerivAt_X t).deriv

theorem deriv_Y : deriv Y = fun t ↦ sin t * (1 + cos t) := funext fun t ↦ (hasDerivAt_Y t).deriv

theorem rate_XY (t : ℝ) : rate X Y t = 1 + cos t := by
  rw [rate, deriv_X, deriv_Y]
  rw [show (cos t * (1 + cos t)) ^ 2 + (sin t * (1 + cos t)) ^ 2 = (1 + cos t) ^ 2 by
    linear_combination (1 + cos t) ^ 2 * sin_sq_add_cos_sq t]
  exact sqrt_sq (one_add_cos_nonneg t)

theorem integral_one_add_cos (t : ℝ) : ∫ u in (0 : ℝ)..t, (1 + cos u) = t + sin t := by
  rw [integral_add (by simp) (continuous_cos.intervalIntegrable _ _)]
  simp

/-- The height due to the speed is `½ sin t (1 + cos t)`. -/
theorem height_XY (t : ℝ) : height X Y t = sin t * (1 + cos t) / 2 := by
  rw [height, integral_congr fun u _ ↦ rate_XY u, integral_one_add_cos]
  simp only [X, sin_zero]
  ring

/-- Euler's condition `2v/r = dy/ds`, with `1/r = (dx ddy − dy ddx)/ds³`. -/
@[euler "E16, 365"]
theorem condition {t : ℝ} (ht : t ∈ Ioo 0 π) :
    2 * height X Y t * ((deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t) /
      rate X Y t ^ 3) = deriv Y t / rate X Y t := by
  have h := one_add_cos_pos ht.1.le ht.2
  have h1 : deriv (deriv X) t = -sin t * (1 + cos t) + cos t * -sin t := by
    rw [deriv_X]
    exact ((hasDerivAt_cos t).mul ((hasDerivAt_cos t).const_add 1)).deriv
  have h2 : deriv (deriv Y) t = cos t * (1 + cos t) + sin t * -sin t := by
    rw [deriv_Y]
    exact ((hasDerivAt_sin t).mul ((hasDerivAt_cos t).const_add 1)).deriv
  rw [h1, h2, height_XY, rate_XY, deriv_X, deriv_Y]
  field_simp
  linear_combination sin t * (1 + cos t) * sin_sq_add_cos_sq t

/-! ### Two inequalities -/

theorem sqrt_bounds {S w : ℝ} (hS : 0 < S) (hw : 0 ≤ S ^ 2 + w) :
    √(S ^ 2 + w) ≤ S + w / (2 * S) ∧ S + w / (2 * S) - w ^ 2 / (2 * S ^ 3) ≤ √(S ^ 2 + w) := by
  have h0 := sqrt_nonneg (S ^ 2 + w)
  have h1 := sq_sqrt hw
  set s := √(S ^ 2 + w)
  have e : w = (s - S) * (s + S) := by linear_combination -h1
  constructor
  · have : S + w / (2 * S) - s = (s - S) ^ 2 / (2 * S) := by rw [e]; field_simp; ring
    have : 0 ≤ (s - S) ^ 2 / (2 * S) := by positivity
    linarith
  · have : s - (S + w / (2 * S) - w ^ 2 / (2 * S ^ 3)) =
        (s - S) ^ 2 * (s ^ 2 + 2 * s * S) / (2 * S ^ 3) := by rw [e]; field_simp; ring
    have : 0 ≤ (s - S) ^ 2 * (s ^ 2 + 2 * s * S) / (2 * S ^ 3) := by positivity
    linarith

theorem inv_sqrt_le {V η : ℝ} (hV : 0 < V) (h : |η| ≤ V / 2) :
    1 / √(V + η) ≤ 1 / √V - η / (2 * √V ^ 3) + 5 / 2 * η ^ 2 / √V ^ 5 := by
  have hη := (abs_le.1 h).1
  have hr : 0 < √V := sqrt_pos.2 hV
  have hs : 0 < √(V + η) := sqrt_pos.2 (by linarith)
  have h1 := sq_sqrt hV.le
  have h2 := sq_sqrt (show 0 ≤ V + η by linarith)
  set r := √V
  set s := √(V + η)
  have hsr : r ≤ 2 * s := by
    by_contra! h3
    nlinarith
  have e : η = (s - r) * (s + r) := by linear_combination h1 - h2
  have : 1 / r - η / (2 * r ^ 3) + 5 / 2 * η ^ 2 / r ^ 5 - 1 / s =
      (s - r) ^ 2 * (5 * s * (s + r) ^ 2 - r ^ 2 * (s + 2 * r)) / (2 * r ^ 5 * s) := by
    rw [e]; field_simp; ring
  have h4 : 0 ≤ 5 * s * (s + r) ^ 2 - r ^ 2 * (s + 2 * r) := by
    nlinarith [mul_pos hs hr, mul_pos (mul_pos hs hr) hs, mul_pos (mul_pos hs hr) hr,
      mul_le_mul_of_nonneg_left hsr (sq_nonneg r), pow_pos hs 3]
  have : 0 ≤ (s - r) ^ 2 * (5 * s * (s + r) ^ 2 - r ^ 2 * (s + 2 * r)) / (2 * r ^ 5 * s) := by
    positivity
  linarith

/-! ### The neighbouring curves -/

/-- A smooth bump on the middle third of `[0, c]`. -/
noncomputable def h (c t : ℝ) : ℝ := max 0 ((t - c / 3) * (2 * c / 3 - t)) ^ 2

/-- The derivative of the bump. -/
noncomputable def h' (c t : ℝ) : ℝ := 2 * max 0 ((t - c / 3) * (2 * c / 3 - t)) * (c - 2 * t)

theorem hasDerivAt_max_sq (z : ℝ) : HasDerivAt (fun z : ℝ ↦ max 0 z ^ 2) (2 * max 0 z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [max_eq_left hz.le, mul_zero]
    refine (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hz] with w hw
    simp [hw.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun z : ℝ ↦ z ^ 2)
      (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun w ↦ ?_)) ?_
    · rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) (le_abs_self _)
    · exact Asymptotics.isLittleO_pow_id one_lt_two
  · rw [max_eq_right hz.le]
    refine ((hasDerivAt_pow 2 z).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [eventually_gt_nhds hz] with w hw
    simp [hw.le]

theorem hasDerivAt_h (c t : ℝ) : HasDerivAt (h c) (h' c t) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - c / 3) * (2 * c / 3 - t)) (c - 2 * t) t := by
    refine (((hasDerivAt_id t).sub_const (c / 3)).mul
      ((hasDerivAt_id t).const_sub (2 * c / 3))).congr_deriv ?_
    simp only [id_eq]
    ring
  exact (hasDerivAt_max_sq _).comp t h1

@[fun_prop]
theorem continuous_h (c : ℝ) : Continuous (h c) := by unfold h; fun_prop

@[fun_prop]
theorem continuous_h' (c : ℝ) : Continuous (h' c) := by unfold h'; fun_prop

theorem h_nonneg (c t : ℝ) : 0 ≤ h c t := sq_nonneg _

theorem outside {c t : ℝ} (hc : 0 < c) (ht : t ∉ Icc (c / 3) (2 * c / 3)) :
    h c t = 0 ∧ h' c t = 0 := by
  have : (t - c / 3) * (2 * c / 3 - t) ≤ 0 := by
    by_contra! h1
    refine ht ?_
    rcases mul_pos_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · constructor <;> linarith
    · linarith
  simp [h, h', max_eq_left this]

theorem h_symm (c t : ℝ) : h c (c - t) = h c t := by
  unfold h
  ring_nf

/-- `e (t − c/2) + k`. -/
noncomputable def l (c e k t : ℝ) : ℝ := e * (t - c / 2) + k

/-- The derivative of `(sin t)² h l`, divided by `sin t`. -/
noncomputable def d (c e k t : ℝ) : ℝ :=
  (2 * cos t * h c t + sin t * h' c t) * l c e k t + sin t * h c t * e

/-- The abscissa of the neighbouring curve. -/
noncomputable def x (c e k t : ℝ) : ℝ := X t + sin t ^ 2 * h c t * l c e k t

/-- The derivative of the ordinate, such that the arcs keep their length. -/
noncomputable def q (c e k t : ℝ) : ℝ :=
  √((1 + cos t) ^ 2 - (cos t * (1 + cos t) + sin t * d c e k t) ^ 2)

/-- The ordinate of the neighbouring curve. -/
noncomputable def y (c e k t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, q c e k u

theorem hasDerivAt_l (c e k t : ℝ) : HasDerivAt (l c e k) e t := by
  exact ((((hasDerivAt_id t).sub_const (c / 2)).const_mul e).add_const k).congr_deriv (mul_one e)

@[fun_prop]
theorem continuous_l (c e k : ℝ) : Continuous (l c e k) := by unfold l; fun_prop

@[fun_prop]
theorem continuous_d (c e k : ℝ) : Continuous (d c e k) := by unfold d; fun_prop

theorem hasDerivAt_x (c e k t : ℝ) :
    HasDerivAt (x c e k) (cos t * (1 + cos t) + sin t * d c e k t) t := by
  refine ((hasDerivAt_X t).add ((((hasDerivAt_sin t).pow 2).mul (hasDerivAt_h c t)).mul
    (hasDerivAt_l c e k t))).congr_deriv ?_
  unfold d
  simp only [Pi.mul_apply, Pi.pow_apply]
  push_cast
  ring

theorem continuous_q (c e k : ℝ) : Continuous (q c e k) := by unfold q; fun_prop

theorem hasDerivAt_y (c e k t : ℝ) : HasDerivAt (y c e k) (q c e k t) t :=
  integral_hasDerivAt_right ((continuous_q c e k).intervalIntegrable _ _)
    ((continuous_q c e k).stronglyMeasurableAtFilter _ _) (continuous_q c e k).continuousAt

theorem contDiff_x (c e k : ℝ) : ContDiff ℝ 1 (x c e k) := by
  rw [contDiff_one_iff_deriv, funext fun t ↦ (hasDerivAt_x c e k t).deriv]
  exact ⟨fun t ↦ (hasDerivAt_x c e k t).differentiableAt, by fun_prop⟩

theorem contDiff_y (c e k : ℝ) : ContDiff ℝ 1 (y c e k) := by
  rw [contDiff_one_iff_deriv, funext fun t ↦ (hasDerivAt_y c e k t).deriv]
  exact ⟨fun t ↦ (hasDerivAt_y c e k t).differentiableAt, continuous_q c e k⟩

theorem rate_xy {c e k t : ℝ}
    (hq : 0 ≤ (1 + cos t) ^ 2 - (cos t * (1 + cos t) + sin t * d c e k t) ^ 2) :
    rate (x c e k) (y c e k) t = 1 + cos t := by
  rw [rate, (hasDerivAt_x c e k t).deriv, (hasDerivAt_y c e k t).deriv, q, sq_sqrt hq,
    add_sub_cancel, sqrt_sq (one_add_cos_nonneg t)]

/-! ### The integrals -/

theorem integral_h_mul (c : ℝ) : ∫ t in (0 : ℝ)..c, h c t * (t - c / 2) = 0 := by
  have h1 := integral_comp_sub_left (a := 0) (b := c) (fun t ↦ h c t * (t - c / 2)) c
  rw [sub_self, sub_zero] at h1
  have h2 : ∫ t in (0 : ℝ)..c, h c (c - t) * (c - t - c / 2) =
      -∫ t in (0 : ℝ)..c, h c t * (t - c / 2) := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr fun t _ ↦ ?_
    simp only [h_symm]
    ring
  linarith

theorem integral_h_pos {c : ℝ} (hc : 0 < c) : 0 < ∫ t in (0 : ℝ)..c, h c t := by
  refine integral_pos hc (continuous_h c).continuousOn (fun t _ ↦ h_nonneg c t)
    ⟨c / 2, ⟨by linarith, by linarith⟩, ?_⟩
  unfold h
  have : 0 < (c / 2 - c / 3) * (2 * c / 3 - c / 2) := mul_pos (by linarith) (by linarith)
  rw [max_eq_right this.le]
  positivity

/-- `∫ cot t · d(change of dx) = k ∫ h`. -/
theorem integral_cos_mul_d {c : ℝ} (hc : 0 < c) (e k : ℝ) :
    ∫ t in (0 : ℝ)..c, cos t * d c e k t = k * ∫ t in (0 : ℝ)..c, h c t := by
  have h1 : ∫ t in (0 : ℝ)..c, (cos t * d c e k t - h c t * l c e k t) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t ↦ sin t * cos t * h c t * l c e k t)
      (fun t _ ↦ ?_) ((by fun_prop : Continuous fun t ↦
        cos t * d c e k t - h c t * l c e k t).intervalIntegrable _ _)]
    · rw [(outside hc (t := c) (by rw [mem_Icc]; intro h; linarith [h.2])).1]
      simp
    · refine ((((hasDerivAt_sin t).mul (hasDerivAt_cos t)).mul (hasDerivAt_h c t)).mul
        (hasDerivAt_l c e k t)).congr_deriv ?_
      unfold d
      simp only [Pi.mul_apply]
      linear_combination (-(h c t * l c e k t)) * sin_sq_add_cos_sq t
  have h2 : ∫ t in (0 : ℝ)..c, h c t * l c e k t = k * ∫ t in (0 : ℝ)..c, h c t := by
    have : ∀ t, h c t * l c e k t = e * (h c t * (t - c / 2)) + k * h c t := fun t ↦ by
      unfold l; ring
    simp only [this]
    rw [integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_h_mul]
    ring
  rw [integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)] at h1
  linarith

/-- The weight of the change of `x` in the time. -/
noncomputable def g (c t : ℝ) : ℝ := √2 * √(sin t / (1 + cos t)) * h c t

theorem continuousOn_root {c : ℝ} (hc : c < π) :
    ContinuousOn (fun t ↦ √(sin t / (1 + cos t))) (Icc 0 c) :=
  ContinuousOn.sqrt (continuous_sin.continuousOn.div (by fun_prop)
    fun t (ht : t ∈ Icc 0 c) ↦ (one_add_cos_pos ht.1 (ht.2.trans_lt hc)).ne')

theorem root_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < π) :
    √(sin s / (1 + cos s)) < √(sin t / (1 + cos t)) := by
  have e (u : ℝ) (h0 : 0 ≤ u) (hu : u < π) : sin u / (1 + cos u) = tan (u / 2) := by
    have h1 : 0 < cos (u / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 : sin u = 2 * sin (u / 2) * cos (u / 2) := by rw [← sin_two_mul]; ring_nf
    have h3 : cos u = 2 * cos (u / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
    rw [h2, h3, tan_eq_sin_div_cos]
    field_simp
    ring
  have h1 : 0 ≤ tan (s / 2) := tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  rw [e s hs (hst.trans ht), e t (hs.trans hst.le) ht]
  exact sqrt_lt_sqrt h1 (tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith)
    (by linarith))

theorem integral_g_mul_pos {c : ℝ} (hc : 0 < c) (hcπ : c < π) :
    0 < ∫ t in (0 : ℝ)..c, g c t * (t - c / 2) := by
  set m := √(sin (c / 2) / (1 + cos (c / 2)))
  have hr := continuousOn_root hcπ
  have h1 : 0 < ∫ t in (0 : ℝ)..c, (√(sin t / (1 + cos t)) - m) * (h c t * (t - c / 2)) := by
    have hsgn : ∀ t ∈ Ioc 0 c, 0 ≤ (√(sin t / (1 + cos t)) - m) * (h c t * (t - c / 2)) := by
      intro t ht
      have : 0 ≤ (√(sin t / (1 + cos t)) - m) * (t - c / 2) := by
        rcases le_total t (c / 2) with h2 | h2
        · refine mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith)
          rcases h2.eq_or_lt with rfl | h2
          · simp [m]
          · linarith [root_lt ht.1.le h2 (by linarith)]
        · refine mul_nonneg ?_ (by linarith)
          rcases h2.eq_or_lt with h2 | h2
          · simp [m, ← h2]
          · linarith [root_lt (by linarith) h2 (ht.2.trans_lt hcπ)]
      calc _ ≤ h c t * ((√(sin t / (1 + cos t)) - m) * (t - c / 2)) :=
            mul_nonneg (h_nonneg c t) this
        _ = _ := by ring
    refine integral_pos hc ((hr.sub continuousOn_const).mul (by fun_prop)) hsgn
      ⟨7 * c / 12, ⟨by linarith, by linarith⟩, ?_⟩
    have h2 := root_lt (s := c / 2) (t := 7 * c / 12) (by linarith) (by linarith) (by linarith)
    refine mul_pos (sub_pos.2 h2) (mul_pos ?_ (by linarith))
    unfold h
    have : 0 < (7 * c / 12 - c / 3) * (2 * c / 3 - 7 * c / 12) :=
      mul_pos (by linarith) (by linarith)
    rw [max_eq_right this.le]
    positivity
  have hi : IntervalIntegrable (fun t ↦ √(sin t / (1 + cos t)) * (h c t * (t - c / 2)))
      volume 0 c :=
    ContinuousOn.intervalIntegrable_of_Icc hc.le (hr.mul (by fun_prop))
  have h2 : ∫ t in (0 : ℝ)..c, (√(sin t / (1 + cos t)) - m) * (h c t * (t - c / 2)) =
      ∫ t in (0 : ℝ)..c, √(sin t / (1 + cos t)) * (h c t * (t - c / 2)) := by
    simp only [sub_mul]
    rw [integral_sub hi ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_h_mul, mul_zero, sub_zero]
  have h3 : ∀ t, g c t * (t - c / 2) = √2 * (√(sin t / (1 + cos t)) * (h c t * (t - c / 2))) :=
    fun t ↦ by unfold g; ring
  simp only [h3]
  rw [intervalIntegral.integral_const_mul, ← h2]
  positivity

/-! ### The choice of the constants -/

/-- `x = X + O(e)`: a bound of `d`, uniform on `[0, c]`. -/
theorem exists_bound (c : ℝ) : ∃ M, 0 < M ∧
    ∀ e k, ∀ t ∈ Icc 0 c, |d c e k t| ≤ M * (|e| + |k|) := by
  obtain ⟨M1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_d c 1 0).continuousOn (s := Icc 0 c)
  obtain ⟨M2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_d c 0 1).continuousOn (s := Icc 0 c)
  refine ⟨max (max M1 M2) 1, by positivity, fun e k t ht ↦ ?_⟩
  have e1 : d c e k t = e * d c 1 0 t + k * d c 0 1 t := by unfold d l; ring
  have h3 : |d c 1 0 t| ≤ max (max M1 M2) 1 :=
    (h1 t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h4 : |d c 0 1 t| ≤ max (max M1 M2) 1 :=
    (h2 t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  calc |d c e k t| ≤ |e| * |d c 1 0 t| + |k| * |d c 0 1 t| := by
        rw [e1, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |e| * max (max M1 M2) 1 + |k| * max (max M1 M2) 1 := by gcongr
    _ = _ := by ring

/-- The derivative of the ordinate, to the second order. -/
theorem q_bounds {c σ e k t : ℝ} (hc : 0 < c) (hcπ : c < π) (hσ : 0 < σ)
    (hσt : ∀ t ∈ Icc (c / 3) (2 * c / 3), σ ≤ sin t * (1 + cos t)) (ht : t ∈ Icc 0 c)
    (h1 : |d c e k t| ≤ 1) (h5 : 5 * |d c e k t| ≤ σ ^ 2) :
    0 ≤ (1 + cos t) ^ 2 - (cos t * (1 + cos t) + sin t * d c e k t) ^ 2 ∧
    q c e k t ≤ sin t * (1 + cos t) - cos t * d c e k t ∧
    sin t * (1 + cos t) - cos t * d c e k t -
      (1 / (2 * σ) + 25 / (2 * σ ^ 3)) * d c e k t ^ 2 ≤ q c e k t := by
  have hs0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hcπ.le)
  have hA := one_add_cos_pos ht.1 (ht.2.trans_lt hcπ)
  have hid : (1 + cos t) ^ 2 - (cos t * (1 + cos t) + sin t * d c e k t) ^ 2 =
      (sin t * (1 + cos t)) ^ 2 +
        (-(2 * (cos t * (1 + cos t)) * (sin t * d c e k t)) - (sin t * d c e k t) ^ 2) := by
    linear_combination -(1 + cos t) ^ 2 * sin_sq_add_cos_sq t
  by_cases hin : t ∈ Icc (c / 3) (2 * c / 3)
  · set δ := d c e k t
    set S := sin t * (1 + cos t)
    have hS : σ ≤ S := hσt t hin
    have hS0 : 0 < S := hσ.trans_le hS
    set w := -(2 * (cos t * (1 + cos t)) * (sin t * δ)) - (sin t * δ) ^ 2
    have hsδ : |sin t * δ| ≤ |δ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t)
    have hC : |cos t * (1 + cos t)| ≤ 2 := by
      rw [abs_mul, abs_of_pos hA]
      nlinarith [abs_cos_le_one t, abs_nonneg (cos t), cos_le_one t]
    have hw : |w| ≤ 5 * |δ| := by
      have e1 : |w| ≤ 2 * |cos t * (1 + cos t)| * |sin t * δ| + |sin t * δ| ^ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul 2, abs_two, abs_pow]
      have h0 := abs_nonneg (sin t * δ)
      nlinarith [mul_le_mul hC hsδ h0 zero_le_two]
    have hpos : 0 ≤ S ^ 2 + w := by
      have : σ ^ 2 ≤ S ^ 2 := by gcongr
      linarith [(abs_le.1 hw).1]
    obtain ⟨b1, b2⟩ := sqrt_bounds hS0 hpos
    have e2 : S + w / (2 * S) = S - cos t * δ - (sin t * δ) ^ 2 / (2 * S) := by
      have : sin t ≠ 0 := fun h ↦ by simp [S, h] at hS0
      simp only [w, S]
      field_simp
      ring
    have hq : q c e k t = √(S ^ 2 + w) := by rw [q, hid]
    refine ⟨by rw [hid]; exact hpos, ?_, ?_⟩
    · rw [hq]
      have : 0 ≤ (sin t * δ) ^ 2 / (2 * S) := by positivity
      linarith
    · rw [hq]
      have h6 : (sin t * δ) ^ 2 / (2 * S) ≤ δ ^ 2 / (2 * σ) := by
        have : (sin t * δ) ^ 2 ≤ δ ^ 2 := sq_le_sq.2 hsδ
        gcongr
      have h7 : w ^ 2 / (2 * S ^ 3) ≤ 25 * δ ^ 2 / (2 * σ ^ 3) := by
        have : w ^ 2 ≤ 25 * δ ^ 2 := by
          rw [← sq_abs w, ← sq_abs δ]
          nlinarith [abs_nonneg w, abs_nonneg δ]
        gcongr
      have : (1 / (2 * σ) + 25 / (2 * σ ^ 3)) * δ ^ 2 =
        δ ^ 2 / (2 * σ) + 25 * δ ^ 2 / (2 * σ ^ 3) := by ring
      linarith
  · have hd : d c e k t = 0 := by
      unfold d
      rw [(outside hc hin).1, (outside hc hin).2]
      ring
    have hS : 0 ≤ sin t * (1 + cos t) := by positivity
    have hq : q c e k t = sin t * (1 + cos t) := by
      rw [q, hid, hd]
      simp [sqrt_sq hS]
    rw [hq, hid, hd]
    simp
    positivity

theorem Y_eq (c : ℝ) : ∫ t in (0 : ℝ)..c, sin t * (1 + cos t) = Y c := by
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_Y t)
    ((by fun_prop : Continuous fun t ↦ sin t * (1 + cos t)).intervalIntegrable _ _)]
  simp [Y]

/-- For every small `e` there is a `k`, of the second order, which leaves the end in its place. -/
theorem exists_k {c : ℝ} (hc : 0 < c) (hcπ : c < π) : ∃ κ ε : ℝ, 0 < κ ∧ 0 < ε ∧
    ∀ e, 0 < e → e < ε → ∃ k ∈ Icc (-(κ * e ^ 2)) 0, y c e k c = Y c ∧
      ∀ t ∈ Icc 0 c, 0 ≤ (1 + cos t) ^ 2 - (cos t * (1 + cos t) + sin t * d c e k t) ^ 2 := by
  obtain ⟨M, hM, hb⟩ := exists_bound c
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (c / 3) (2 * c / 3))
    ⟨c / 3, ⟨le_rfl, by linarith⟩⟩
    (by fun_prop : Continuous fun t ↦ sin t * (1 + cos t)).continuousOn
  set σ := sin t₀ * (1 + cos t₀) with hσd
  have hσ : 0 < σ := mul_pos (sin_pos_of_pos_of_lt_pi (by linarith [ht₀.1]) (by linarith [ht₀.2]))
    (one_add_cos_pos (by linarith [ht₀.1]) (by linarith [ht₀.2]))
  have hσt : ∀ t ∈ Icc (c / 3) (2 * c / 3), σ ≤ sin t * (1 + cos t) := fun t ht ↦ hmin ht
  set K := 1 / (2 * σ) + 25 / (2 * σ ^ 3) with hK
  have hK0 : 0 < K := by positivity
  set H := ∫ t in (0 : ℝ)..c, h c t with hH
  have hH0 : 0 < H := integral_h_pos hc
  set κ := K * (2 * M) ^ 2 * c / H with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ, min (1 / κ) (min (1 / (2 * M)) (σ ^ 2 / (10 * M))), hκ0, by positivity,
    fun e he0 he ↦ ?_⟩
  have he1 : κ * e < 1 := by
    have := he.trans_le (min_le_left _ _)
    rwa [lt_div_iff₀ hκ0, mul_comm] at this
  have he2 : 2 * M * e < 1 := by
    have := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  have he3 : 10 * M * e < σ ^ 2 := by
    have := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  have hd : ∀ k ∈ Icc (-(κ * e ^ 2)) 0, ∀ t ∈ Icc 0 c, |d c e k t| ≤ 2 * M * e := by
    intro k hk t ht
    have : |k| ≤ e := by
      rw [abs_of_nonpos hk.2]
      nlinarith [hk.1]
    refine (hb e k t ht).trans ?_
    rw [abs_of_pos he0]
    nlinarith
  have hq := fun k hk t ht ↦ q_bounds (e := e) (k := k) hc hcπ hσ hσt ht
    ((hd k hk t ht).trans he2.le) (by linarith [hd k hk t ht])
  have hcont : ContinuousOn (fun k ↦ y c e k c) (Icc (-(κ * e ^ 2)) 0) := by
    refine Continuous.continuousOn ?_
    unfold y
    exact continuous_parametric_intervalIntegral_of_continuous'
      (by unfold q d l Function.uncurry; fun_prop) 0 c
  have hY (k : ℝ) : ∫ t in (0 : ℝ)..c, (sin t * (1 + cos t) - cos t * d c e k t) = Y c - k * H := by
    rw [integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), Y_eq, integral_cos_mul_d hc]
  have m0 : (0 : ℝ) ∈ Icc (-(κ * e ^ 2)) 0 := ⟨by nlinarith [mul_pos hκ0 (pow_pos he0 2)], le_rfl⟩
  have m1 : -(κ * e ^ 2) ∈ Icc (-(κ * e ^ 2)) 0 := ⟨le_rfl, m0.1⟩
  have hup : y c e 0 c ≤ Y c := by
    have := integral_mono_on (μ := volume) hc.le ((continuous_q c e 0).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t ↦
        sin t * (1 + cos t) - cos t * d c e 0 t).intervalIntegrable _ _)
      fun t ht ↦ (hq 0 m0 t ht).2.1
    rw [hY, zero_mul, sub_zero] at this
    exact this
  have hlo : Y c ≤ y c e (-(κ * e ^ 2)) c := by
    have := integral_mono_on (μ := volume) hc.le
      ((by fun_prop : Continuous fun t ↦ sin t * (1 + cos t) - cos t * d c e (-(κ * e ^ 2)) t -
        K * (2 * M * e) ^ 2).intervalIntegrable _ _)
      ((continuous_q c e (-(κ * e ^ 2))).intervalIntegrable 0 c)
      fun t ht ↦ by
        have h1 := (hq _ m1 t ht).2.2
        have h2 : d c e (-(κ * e ^ 2)) t ^ 2 ≤ (2 * M * e) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hd _ m1 t ht) 2
        have := mul_le_mul_of_nonneg_left h2 hK0.le
        linarith
    rw [integral_sub ((by fun_prop : Continuous fun t ↦ sin t * (1 + cos t) -
      cos t * d c e (-(κ * e ^ 2)) t).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), hY,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    have e1 : κ * H = K * (2 * M) ^ 2 * c := by rw [hκ]; field_simp
    refine le_trans (le_of_eq ?_) this
    linear_combination -e ^ 2 * e1
  obtain ⟨k, hk, hk1⟩ := intermediate_value_Icc' m0.1 hcont ⟨hup, hlo⟩
  exact ⟨k, hk, hk1, fun t ht ↦ (hq k hk t ht).1⟩

/-! ### The time -/

theorem height_xy {c e k t : ℝ} (ht : t ∈ Icc 0 c)
    (hq : ∀ t ∈ Icc 0 c, 0 ≤ (1 + cos t) ^ 2 - (cos t * (1 + cos t) + sin t * d c e k t) ^ 2) :
    height (x c e k) (y c e k) t =
      sin t * (1 + cos t) / 2 + sin t ^ 2 * h c t * l c e k t := by
  have h1 : ∫ u in (0 : ℝ)..t, rate (x c e k) (y c e k) u = t + sin t := by
    rw [← integral_one_add_cos]
    refine integral_congr fun u hu ↦ rate_xy (hq u ?_)
    rw [uIcc_of_le ht.1] at hu
    exact ⟨hu.1, hu.2.trans ht.2⟩
  rw [height, h1]
  simp only [x, X, sin_zero]
  ring

theorem integrable_XY {c : ℝ} (hc : 0 < c) (hcπ : c < π) :
    IntervalIntegrable (fun t ↦ (1 + cos t) / √(sin t * (1 + cos t) / 2)) volume 0 c := by
  have hsc : 0 < sin c := sin_pos_of_pos_of_lt_pi hc hcπ
  have hr : IntervalIntegrable (fun t : ℝ ↦ 2 / √(sin c / c) * t ^ (-(1 / 2) : ℝ)) volume 0 c :=
    (intervalIntegrable_rpow' (by norm_num)).const_mul _
  refine hr.mono_fun' (by
    refine Measurable.aestronglyMeasurable ?_
    fun_prop) ?_
  rw [uIoc_of_le hc.le]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have hA := one_add_cos_pos ht.1.le (ht.2.trans_lt hcπ)
  have h1 : sin c / c * t ≤ sin t := by
    have m0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
    have m1 : c ∈ Icc 0 π := ⟨hc.le, hcπ.le⟩
    have a0 : 0 ≤ 1 - t / c := by rw [sub_nonneg, div_le_one hc]; exact ht.2
    have a1 : 0 ≤ t / c := div_nonneg ht.1.le hc.le
    have := strictConcaveOn_sin_Icc.concaveOn.2 m0 m1 a0 a1 (by ring)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at this
    rw [div_mul_cancel₀ t hc.ne'] at this
    calc sin c / c * t = t / c * sin c := by ring
      _ ≤ sin t := this
  have ht0 := ht.1
  have h2 : 0 < sin c / c * t := by positivity
  have hst : 0 < sin t := h2.trans_le h1
  beta_reduce
  rw [norm_of_nonneg (by positivity), rpow_neg ht0.le, ← sqrt_eq_rpow, div_mul_eq_mul_div,
    ← div_eq_mul_inv, div_div, ← sqrt_mul ht0.le, div_le_div_iff₀ (sqrt_pos.2 (by positivity))
    (sqrt_pos.2 (by positivity))]
  have h3 : ((1 + cos t) * √(t * (sin c / c))) ^ 2 ≤ (2 * √(sin t * (1 + cos t) / 2)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    have : (1 + cos t) * (t * (sin c / c)) ≤ 2 * sin t := by
      nlinarith [cos_le_one t]
    nlinarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 h3

/-- The change of `1/√v`, to the second order. -/
theorem quotient_le {c ν e k t : ℝ} (hc : 0 < c) (hcπ : c < π) (hν : 0 < ν)
    (hνt : ∀ t ∈ Icc (c / 3) (2 * c / 3), ν ≤ sin t * (1 + cos t) / 2) (ht : t ∈ Icc 0 c)
    (hs : c ^ 4 * |l c e k t| ≤ ν / 2) (hc4 : ∀ t ∈ Icc 0 c, h c t ≤ c ^ 4) :
    (1 + cos t) / √(sin t * (1 + cos t) / 2 + sin t ^ 2 * h c t * l c e k t) ≤
      (1 + cos t) / √(sin t * (1 + cos t) / 2) - g c t * l c e k t +
        5 * c ^ 8 / √ν ^ 5 * l c e k t ^ 2 := by
  have hA := one_add_cos_pos ht.1 (ht.2.trans_lt hcπ)
  by_cases hin : t ∈ Icc (c / 3) (2 * c / 3)
  · have hV := hνt t hin
    have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith [hin.1]) (by linarith [hin.2])
    set V := sin t * (1 + cos t) / 2 with hVd
    have hV0 : 0 < V := by positivity
    set η := sin t ^ 2 * h c t * l c e k t with hη
    have hz : sin t ^ 2 * h c t ≤ c ^ 4 := by
      have := hc4 t ht
      have h0 := h_nonneg c t
      nlinarith [sin_sq_le_one t]
    have hz0 : 0 ≤ sin t ^ 2 * h c t := mul_nonneg (sq_nonneg _) (h_nonneg c t)
    have hη1 : |η| ≤ c ^ 4 * |l c e k t| := by
      rw [hη, abs_mul, abs_of_nonneg hz0]
      gcongr
    have h1 := mul_le_mul_of_nonneg_left (inv_sqrt_le hV0 (by linarith : |η| ≤ V / 2)) hA.le
    have hr0 : 0 < √V := sqrt_pos.2 hV0
    have e1 : (1 + cos t) * (η / (2 * √V ^ 3)) = g c t * l c e k t := by
      have e2 : √V = √(sin t) * √(1 + cos t) / √2 := by
        rw [hVd, sqrt_div (by positivity), sqrt_mul hst.le]
      have p1 : 0 < √(sin t) := sqrt_pos.2 hst
      have p2 : 0 < √(1 + cos t) := sqrt_pos.2 hA
      have p3 : 0 < √2 := by positivity
      have q1 := sq_sqrt hst.le
      have q2 := sq_sqrt hA.le
      have q3 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
      rw [hη, g, e2, sqrt_div hst.le]
      generalize √(sin t) = s at *
      generalize √(1 + cos t) = a at *
      generalize √2 = b at *
      rw [← q1, ← q2]
      field_simp
      linear_combination (h c t * l c e k t) * q3
    have h3 : (1 + cos t) * (5 / 2 * η ^ 2 / √V ^ 5) ≤ 5 * c ^ 8 / √ν ^ 5 * l c e k t ^ 2 := by
      have a1 : η ^ 2 ≤ c ^ 8 * l c e k t ^ 2 := by
        rw [← sq_abs, ← sq_abs (l c e k t)]
        calc |η| ^ 2 ≤ (c ^ 4 * |l c e k t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hη1 2
          _ = _ := by ring
      have a2 : √ν ≤ √V := sqrt_le_sqrt hV
      have a3 : 0 < √ν := sqrt_pos.2 hν
      calc (1 + cos t) * (5 / 2 * η ^ 2 / √V ^ 5)
          ≤ 2 * (5 / 2 * (c ^ 8 * l c e k t ^ 2) / √ν ^ 5) := by
            gcongr
            linarith [cos_le_one t]
        _ = _ := by ring
    calc (1 + cos t) / √(V + η) = (1 + cos t) * (1 / √(V + η)) := by ring
      _ ≤ _ := h1
      _ = (1 + cos t) / √V - (1 + cos t) * (η / (2 * √V ^ 3)) +
          (1 + cos t) * (5 / 2 * η ^ 2 / √V ^ 5) := by ring
      _ ≤ _ := by rw [e1]; linarith
  · rw [g, (outside hc hin).1]
    simp only [mul_zero, zero_mul, add_zero, sub_zero]
    have : 0 ≤ 5 * c ^ 8 / √ν ^ 5 * l c e k t ^ 2 := by positivity
    linarith

theorem h_le {c t : ℝ} (ht : t ∈ Icc 0 c) : h c t ≤ c ^ 4 := by
  have h0 : 0 ≤ c := ht.1.trans ht.2
  have : max 0 ((t - c / 3) * (2 * c / 3 - t)) ≤ c ^ 2 :=
    max_le (sq_nonneg c) (by nlinarith [ht.1, ht.2, sq_nonneg (t - c / 2)])
  calc h c t ≤ (c ^ 2) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) this 2
    _ = c ^ 4 := by ring

/-- **The curve of § 673 is not the quickest**, not even among the smooth curves with the same ends,
the same length and the same speed at the end, against E16, § 673, and E759, § 3. -/
@[euler "E16, 365", euler "E759, 18", euler "E864, 137"]
theorem not_quickest {c : ℝ} (hc : 0 < c) (hcπ : c < π) : ∃ x y : ℝ → ℝ,
    ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧ x 0 = X 0 ∧ y 0 = Y 0 ∧ x c = X c ∧ y c = Y c ∧
    (∀ t ∈ Icc 0 c, rate x y t = rate X Y t) ∧ (∀ t ∈ Ioc 0 c, 0 < height x y t) ∧
    height x y c = height X Y c ∧
    IntervalIntegrable (fun t ↦ rate x y t / √(height x y t)) volume 0 c ∧
    time x y c < time X Y c := by
  obtain ⟨κ, ε, hκ, hε, hk⟩ := exists_k hc hcπ
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (c / 3) (2 * c / 3))
    ⟨c / 3, ⟨le_rfl, by linarith⟩⟩
    (by fun_prop : Continuous fun t ↦ sin t * (1 + cos t) / 2).continuousOn
  set ν := sin t₀ * (1 + cos t₀) / 2 with hνd
  have hν : 0 < ν := half_pos (mul_pos
    (sin_pos_of_pos_of_lt_pi (by linarith [ht₀.1]) (by linarith [ht₀.2]))
    (one_add_cos_pos (by linarith [ht₀.1]) (by linarith [ht₀.2])))
  have hνt : ∀ t ∈ Icc (c / 3) (2 * c / 3), ν ≤ sin t * (1 + cos t) / 2 := fun t ht ↦ hmin ht
  set J := ∫ t in (0 : ℝ)..c, g c t * (t - c / 2) with hJ
  have hJ0 : 0 < J := integral_g_mul_pos hc hcπ
  set Γ := ∫ t in (0 : ℝ)..c, g c t with hΓ
  have hΓ0 : 0 ≤ Γ := integral_nonneg hc.le fun t _ ↦ by
    have := h_nonneg c t
    unfold g
    positivity
  set K := 5 * c ^ 8 / √ν ^ 5 with hK
  have hK0 : 0 < K := by
    have : 0 < √ν := sqrt_pos.2 hν
    positivity
  set B := κ * Γ + K * (c + 1) ^ 2 * c with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨e, he0, he⟩ := exists_between (show 0 < min ε (min (1 / κ)
    (min (ν / (2 * c ^ 4 * (c + 1))) (J / B))) by positivity)
  have b1 := he.trans_le (min_le_left _ _)
  have b2 : κ * e < 1 := by
    have := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rwa [lt_div_iff₀ hκ, mul_comm] at this
  have b3 : c ^ 4 * (e * (c + 1)) ≤ ν / 2 := by
    have := he.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have b4 : e * B < J := by
    have := he.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [lt_div_iff₀ hB0] at this
  obtain ⟨k, hk1, hky, hq⟩ := hk e he0 b1
  have hka : |k| ≤ e := by
    rw [abs_of_nonpos hk1.2]
    nlinarith [hk1.1]
  have hl : ∀ t ∈ Icc 0 c, |l c e k t| ≤ e * (c + 1) := by
    intro t ht
    have : |t - c / 2| ≤ c := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |l c e k t| ≤ |e * (t - c / 2)| + |k| := abs_add_le _ _
      _ ≤ e * c + e := by rw [abs_mul, abs_of_pos he0]; gcongr
      _ = _ := by ring
  have hhc : h c c = 0 := (outside hc (by rw [mem_Icc]; intro h; linarith [h.2])).1
  have hh0 : h c 0 = 0 := (outside hc (by rw [mem_Icc]; intro h; linarith [h.1])).1
  have hrate : ∀ t ∈ Icc 0 c, rate (x c e k) (y c e k) t = 1 + cos t := fun t ht ↦ rate_xy (hq t ht)
  have hle := fun t ht ↦ quotient_le (e := e) (k := k) hc hcπ hν hνt (t := t) ht
    ((mul_le_mul_of_nonneg_left (hl t ht) (by positivity)).trans b3) fun t ht ↦ h_le ht
  have hg : ContinuousOn (g c) (Icc 0 c) :=
    (continuousOn_const.mul (continuousOn_root hcπ)).mul (continuous_h c).continuousOn
  have hgl : ContinuousOn (fun t ↦ g c t * l c e k t) (Icc 0 c) :=
    hg.mul (continuous_l c e k).continuousOn
  have i0 := integrable_XY hc hcπ
  have i1 : IntervalIntegrable (fun t ↦ g c t * l c e k t) volume 0 c :=
    hgl.intervalIntegrable_of_Icc hc.le
  have i2 : IntervalIntegrable (fun t ↦ K * l c e k t ^ 2) volume 0 c :=
    (by fun_prop : Continuous fun t ↦ K * l c e k t ^ 2).intervalIntegrable _ _
  have i3 := (i0.sub i1).add i2
  have i4 : IntervalIntegrable (fun t ↦ (1 + cos t) /
      √(sin t * (1 + cos t) / 2 + sin t ^ 2 * h c t * l c e k t)) volume 0 c := by
    refine i3.mono_fun' (by
      refine Measurable.aestronglyMeasurable ?_
      have := (continuous_h c).measurable
      have := (continuous_l c e k).measurable
      fun_prop) ?_
    rw [uIoc_of_le hc.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht ↦ ?_)
    beta_reduce
    rw [norm_of_nonneg (div_nonneg (one_add_cos_nonneg t) (sqrt_nonneg _))]
    exact hle t ⟨ht.1.le, ht.2⟩
  have hcongr : EqOn (fun t ↦ (1 + cos t) /
      √(sin t * (1 + cos t) / 2 + sin t ^ 2 * h c t * l c e k t))
      (fun t ↦ rate (x c e k) (y c e k) t / √(height (x c e k) (y c e k) t)) (Icc 0 c) := by
    intro t ht
    simp only [hrate t ht, height_xy ht hq]
  refine ⟨x c e k, y c e k, contDiff_x c e k, contDiff_y c e k, by simp [x, hh0],
    by simp [y, Y], by simp [x, hhc], hky, fun t ht ↦ by rw [hrate t ht, rate_XY], fun t ht ↦ ?_,
    ?_, ?_, ?_⟩
  · have ht' : t ∈ Icc 0 c := ⟨ht.1.le, ht.2⟩
    rw [height_xy ht' hq]
    have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt hcπ)
    have hA := one_add_cos_pos ht.1.le (ht.2.trans_lt hcπ)
    by_cases hin : t ∈ Icc (c / 3) (2 * c / 3)
    · have h1 := hνt t hin
      have h2 : |sin t ^ 2 * h c t * l c e k t| ≤ ν / 2 := by
        have h0 := h_nonneg c t
        rw [abs_mul, abs_of_nonneg (by positivity)]
        refine le_trans ?_ b3
        refine mul_le_mul ?_ (hl t ht') (abs_nonneg _) (by positivity)
        nlinarith [sin_sq_le_one t, h_le ht']
      linarith [(abs_le.1 h2).1]
    · rw [(outside hc hin).1]
      simp only [mul_zero, zero_mul, add_zero]
      positivity
  · rw [height_xy ⟨hc.le, le_rfl⟩ hq, height_XY, hhc]
    ring
  · refine i4.congr ?_
    rw [uIoc_of_le hc.le]
    exact fun t ht ↦ hcongr ⟨ht.1.le, ht.2⟩
  · have t1 : time (x c e k) (y c e k) c = ∫ t in (0 : ℝ)..c, (1 + cos t) /
        √(sin t * (1 + cos t) / 2 + sin t ^ 2 * h c t * l c e k t) := by
      refine integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hc.le] at ht
      exact (hcongr ht).symm
    have t2 : time X Y c = ∫ t in (0 : ℝ)..c, (1 + cos t) / √(sin t * (1 + cos t) / 2) := by
      refine integral_congr fun t _ ↦ ?_
      simp only [rate_XY, height_XY]
    have t3 := integral_mono_on hc.le i4 i3 fun t ht ↦ hle t ht
    rw [integral_add (i0.sub i1) i2, integral_sub i0 i1] at t3
    have t4 : ∫ t in (0 : ℝ)..c, g c t * l c e k t = e * J + k * Γ := by
      have : ∀ t, g c t * l c e k t = e * (g c t * (t - c / 2)) + k * g c t := fun t ↦ by
        unfold l; ring
      simp only [this]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      · exact ((hg.mul (by fun_prop)).intervalIntegrable_of_Icc hc.le).const_mul e
      · exact (hg.intervalIntegrable_of_Icc hc.le).const_mul k
    have t5 : ∫ t in (0 : ℝ)..c, K * l c e k t ^ 2 ≤ K * (e * (c + 1)) ^ 2 * c := by
      have := integral_mono_on hc.le i2 (by simp : IntervalIntegrable
        (fun _ ↦ K * (e * (c + 1)) ^ 2) volume 0 c) fun t ht ↦ by
          rw [← sq_abs (l c e k t)]
          have := hl t ht
          gcongr
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm c] at this
      exact this
    rw [t1, t2]
    have t6 : -(k * Γ) ≤ κ * e ^ 2 * Γ := by nlinarith [hk1.1]
    have t7 : e * (e * B) < e * J := mul_lt_mul_of_pos_left b4 he0
    have t8 : e * (e * B) = κ * e ^ 2 * Γ + K * (e * (c + 1)) ^ 2 * c := by rw [hB]; ring
    linarith

/-- **§ 453, p. 228**: the cusp of the curve is where `√L/√(2x) = 1 + a/√(2ax − xx)`. For `L = 2a`
the point `x = a` makes this `1 = 2`. -/
@[euler "E16, 228"]
theorem page_228 {a : ℝ} (ha : 0 < a) : √(2 * a) / √(2 * a) = 1 ∧
    1 + a / √(2 * a * a - a ^ 2) = 2 := by
  constructor
  · exact div_self (Real.sqrt_pos.2 (by positivity)).ne'
  · rw [show 2 * a * a - a ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha.le, div_self ha.ne']
    norm_num

/-- **§ 453, p. 228**: with `a = 1`, `L = 2` the cusp is between `0,0776` and `0,0778`. -/
@[euler "E16, 228"]
theorem cusp : ∃ x ∈ Set.Icc (0.0776 : ℝ) 0.0778, √2 / √(2 * x) = 1 + 1 / √(2 * x - x ^ 2) := by
  have hc : ContinuousOn (fun x : ℝ ↦ √x + 1 / √(2 - x)) (Set.Icc 0.0776 0.0778) := by
    refine Real.continuous_sqrt.continuousOn.add (continuousOn_const.div ?_ ?_)
    · exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn
    · intro x hx
      exact (Real.sqrt_pos.2 (by linarith [hx.2])).ne'
  have h1 : √0.0776 + 1 / √(2 - 0.0776) ≤ (1 : ℝ) := by
    have a1 : √0.0776 < (0.27857 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have a2 : (1.3864 : ℝ) < √(2 - 0.0776) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have a3 : 1 / √(2 - 0.0776) < (1 / 1.3864 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) a2
    norm_num at a1 a3 ⊢
    linarith
  have h2 : (1 : ℝ) ≤ √0.0778 + 1 / √(2 - 0.0778) := by
    have a1 : (0.2789 : ℝ) < √0.0778 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have a2 : √(2 - 0.0778) < (1.3866 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have a3 : (1 / 1.3866 : ℝ) < 1 / √(2 - 0.0778) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by norm_num)) a2
    norm_num at a1 a3 ⊢
    linarith
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc (by norm_num) hc ⟨h1, h2⟩
  refine ⟨x, hx, ?_⟩
  have p1 : 0 < x := by linarith [hx.1]
  have p2 : 0 < 2 - x := by linarith [hx.2]
  rw [show 2 * x - x ^ 2 = x * (2 - x) by ring, Real.sqrt_mul p1.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have q1 := Real.sqrt_pos.2 p1
  have q2 := Real.sqrt_pos.2 p2
  have q3 : (0 : ℝ) < √2 := by positivity
  simp only at h
  field_simp at h ⊢
  linarith

/-- **§ 839, p. 467**: on a cone `z` is of one dimension in `x` and `y`. Then `Px + Qy = z`, and not
`0`, where `dz = Pdx + Qdy`. -/
@[euler "E16, 467"]
theorem page_467 {z : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ} (hz : HasFDerivAt z L p)
    (h : ∀ t : ℝ, 0 < t → z (t • p) = t * z p) : p.1 * L (1, 0) + p.2 * L (0, 1) = z p := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have hz' : HasFDerivAt z L ((1 : ℝ) • p) := by simpa using hz
  have h2 : HasDerivAt (fun t : ℝ ↦ z (t • p)) (L p) 1 := hz'.comp_hasDerivAt 1 h1
  have h3 : HasDerivAt (fun t : ℝ ↦ z (t • p)) (z p) 1 := by
    have : HasDerivAt (fun t : ℝ ↦ t * z p) (z p) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (z p)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht using h t ht
  rw [← h2.unique h3]
  have : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_rhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]

end Euler.E016
