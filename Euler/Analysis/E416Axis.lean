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
# Euler, E416: the mean distance has no steady change (§§ LII–LVII)

« Meditationes in quæstionem utrum motus medius planetarum semper maneat æque velox, an successu
temporis quampiam mutationem patiatur? & quæ sit ejus causa? », Recueil des pièces qui ont remporté
les prix de l'Académie royale des sciences 8 (1771), pp. 1–44. The lists give the work to Leonhard
Euler; the plate is signed by his son Charles.

**What the pages state.** § LII (p. 39) gives the change `dr/rr` of the inverse axis of a planet
that another disturbs, the two orbits being in one plane. § LVII (pp. 42–43) finds in it a term
`dφ sin(η − x + y)`, a constant angle, the distance of the perihelia; so the axis « continuo vel
crescet vel decrescet uniformiter » when both orbits are excentric.

**What this file proves.** While the disturbing planet stays in its place the whole coefficient of
`dφ` is a differential coefficient (`page_39`), so that its integral over a revolution is nothing
wherever that planet is (`no_constant_term`): the terms of § LVII destroy each other. When both
planets move, with periods that no whole numbers join, the mean in time of the change tends to
nothing (`page_42`).

**Limits.** The formula of § LII is taken as printed. As on the page, the change is calculated along
the undisturbed orbits, that is, to the first power of the disturbing mass; nothing is said of the
second. The two orbits are supposed not to meet, and the periods to be incommensurable. The
longitudes are any functions that grow by a turn in a revolution, with a continuous derivative for
the disturbed planet; the law of areas is not needed.
-/

namespace Euler.E416Axis

open Real Filter Topology MeasureTheory

/-! ### The formula of § LII is a differential -/

/-- The distance from the Sun on an ellipse of semi-parameter `p` and excentricity `q`, the
perihelion being at the longitude `w`. -/
noncomputable def dist (p q w φ : ℝ) : ℝ := p / (1 + q * cos (φ - w))

/-- The square of the distance of the two planets. -/
noncomputable def sq (u θ v φ : ℝ) : ℝ := u ^ 2 - 2 * u * v * cos (φ - θ) + v ^ 2

/-- **p. 39, § LII**: the coefficient of `dφ` in `dr/rr`. The disturbing planet is at the distance
`u` and the longitude `θ`; its mass is `n`. -/
noncomputable def F (n p q w u θ φ : ℝ) : ℝ :=
  -2 * n * q * dist p q w φ ^ 3 * sin (φ - w) / (p * √(sq u θ (dist p q w φ) φ) ^ 3) +
    2 * n * dist p q w φ * (q * dist p q w φ * cos (φ - θ) * sin (φ - w) / p - sin (φ - θ)) *
      (u / √(sq u θ (dist p q w φ) φ) ^ 3 - 1 / u ^ 2)

/-- What is differentiated. -/
noncomputable def R (n p q w u θ φ : ℝ) : ℝ :=
  2 * n * (1 / √(sq u θ (dist p q w φ) φ) - dist p q w φ * cos (φ - θ) / u ^ 2)

theorem den_pos {q : ℝ} (hq : |q| < 1) (x : ℝ) : 0 < 1 + q * cos x := by
  have h : |q * cos x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg q) (abs_cos_le_one x)).trans_lt hq
  linarith [(abs_lt.1 h).1]

theorem hasDerivAt_dist {p q : ℝ} (hq : |q| < 1) (w φ : ℝ) :
    HasDerivAt (dist p q w) (q * dist p q w φ ^ 2 * sin (φ - w) / p) φ := by
  have hd := (den_pos hq (φ - w)).ne'
  have h1 : HasDerivAt (fun φ => 1 + q * cos (φ - w)) (q * -sin (φ - w)) φ := by
    simpa using ((((hasDerivAt_id' φ).sub_const w).cos).const_mul q).const_add 1
  refine ((hasDerivAt_const φ p).fun_div h1 hd).congr_deriv ?_
  rw [dist]
  field_simp
  ring

/-- **p. 39, § LII**: while the disturbing planet stays in its place, the coefficient of `dφ` is a
differential coefficient, whatever the excentricity. -/
@[euler "E416, 39"]
theorem page_39 {n p q w u θ φ : ℝ} (hp : p ≠ 0) (hq : |q| < 1)
    (hu : u ≠ 0) (h : 0 < sq u θ (dist p q w φ) φ) :
    HasDerivAt (R n p q w u θ) (F n p q w u θ φ) φ := by
  have h1 := hasDerivAt_dist (p := p) hq w φ
  have h2 : HasDerivAt (fun φ => cos (φ - θ)) (-sin (φ - θ)) φ := by
    simpa using ((hasDerivAt_id' φ).sub_const θ).cos
  have h3 : HasDerivAt (fun φ => sq u θ (dist p q w φ) φ)
      (-(2 * u * ((q * dist p q w φ ^ 2 * sin (φ - w) / p) * cos (φ - θ) +
        dist p q w φ * -sin (φ - θ))) +
        2 * dist p q w φ * (q * dist p q w φ ^ 2 * sin (φ - w) / p)) φ := by
    have := (((h1.fun_mul h2).const_mul (2 * u)).const_sub (u ^ 2)).add (h1.fun_pow 2)
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)).congr_deriv ?_
    · simp only [sq, Pi.add_apply]; ring
    · push_cast; ring
  have hs := sqrt_pos.2 h
  have h4 := ((((hasDerivAt_const φ (1 : ℝ)).fun_div (h3.sqrt h.ne') hs.ne').sub
    ((h1.fun_mul h2).div_const (u ^ 2))).const_mul (2 * n))
  refine h4.congr_deriv ?_
  rw [F]
  generalize √(sq u θ (dist p q w φ) φ) = s at *
  generalize dist p q w φ = v at *
  field_simp
  ring

theorem continuous_dist {p q : ℝ} (hq : |q| < 1) (w : ℝ) : Continuous (dist p q w) := by
  unfold dist
  exact continuous_const.div (by fun_prop) fun φ => (den_pos hq _).ne'

theorem dist_periodic (p q w φ : ℝ) : dist p q w (φ + 2 * π) = dist p q w φ := by
  rw [dist, dist, show φ + 2 * π - w = φ - w + 2 * π by ring, cos_add_two_pi]

theorem R_periodic (n p q w u θ φ : ℝ) : R n p q w u θ (φ + 2 * π) = R n p q w u θ φ := by
  rw [R, R, sq, sq, dist_periodic, show φ + 2 * π - θ = φ - θ + 2 * π by ring, cos_add_two_pi]

theorem F_periodic (n p q w u θ φ : ℝ) : F n p q w u θ (φ + 2 * π) = F n p q w u θ φ := by
  rw [F, F, sq, sq, dist_periodic, show φ + 2 * π - θ = φ - θ + 2 * π by ring,
    show φ + 2 * π - w = φ - w + 2 * π by ring, cos_add_two_pi, sin_add_two_pi, sin_add_two_pi]

theorem F_periodic' (n p q w u θ φ : ℝ) : F n p q w u (θ + 2 * π) φ = F n p q w u θ φ := by
  rw [F, F, sq, sq, show φ - (θ + 2 * π) = φ - θ - 2 * π by ring, cos_sub_two_pi, sin_sub_two_pi]

theorem continuous_F {n p q w : ℝ} {X : Type*} [TopologicalSpace X] {u θ φ : X → ℝ}
    (hp : p ≠ 0) (hq : |q| < 1) (cu : Continuous u) (cθ : Continuous θ) (cφ : Continuous φ)
    (hu : ∀ x, u x ≠ 0) (h : ∀ x, 0 < sq (u x) (θ x) (dist p q w (φ x)) (φ x)) :
    Continuous fun x => F n p q w (u x) (θ x) (φ x) := by
  have c1 : Continuous fun x => dist p q w (φ x) := (continuous_dist hq w).comp cφ
  have c2 : Continuous fun x => √(sq (u x) (θ x) (dist p q w (φ x)) (φ x)) := by
    unfold sq; fun_prop
  have n2 (x : X) : √(sq (u x) (θ x) (dist p q w (φ x)) (φ x)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (sqrt_pos.2 (h x)).ne'
  unfold F
  refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun x => mul_ne_zero hp (n2 x))
    (Continuous.mul (by fun_prop) (Continuous.sub (Continuous.div cu (by fun_prop) n2)
      (Continuous.div continuous_const (by fun_prop) fun x => pow_ne_zero 2 (hu x))))

/-- **p. 42, § LVII**: the constant term of the coefficient of `dφ` is nothing, wherever the
disturbing planet is, and whatever the excentricities and the distance of the perihelia. -/
@[euler "E416, 42"]
theorem no_constant_term {n p q w u θ : ℝ} (hp : p ≠ 0) (hq : |q| < 1) (hu : u ≠ 0)
    (h : ∀ φ, 0 < sq u θ (dist p q w φ) φ) :
    ∫ φ in (0 : ℝ)..2 * π, F n p q w u θ φ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => page_39 hp hq hu (h φ))
    ((continuous_F hp hq continuous_const continuous_const continuous_id (fun _ => hu)
      h).intervalIntegrable _ _)]
  have := R_periodic n p q w u θ 0
  rw [zero_add] at this
  rw [this, sub_self]

/-! ### The mean along two uniform motions -/

/-- Two parts of a turn. -/
noncomputable def pt (s t : ℝ) : UnitAddTorus (Fin 2) := ![(s : UnitAddCircle), (t : UnitAddCircle)]

theorem continuous_pt {X : Type*} [TopologicalSpace X] {s t : X → ℝ} (hs : Continuous s)
    (ht : Continuous t) : Continuous fun x => pt (s x) (t x) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (AddCircle.continuous_mk' 1).comp hs
  · exact (AddCircle.continuous_mk' 1).comp ht

theorem mFourier_pt (m : Fin 2 → ℤ) (s t : ℝ) : UnitAddTorus.mFourier m (pt s t) =
    Complex.exp ((2 * π * (m 0 * s + m 1 * t) : ℝ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, pt,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The mean over the time `T`. -/
noncomputable def mean (f : ℝ → ℂ) (T : ℝ) : ℂ := (∫ t in (0 : ℝ)..T, f t) / T

/-- The mean of a vibration vanishes. -/
theorem mean_exp {k a : ℝ} (hk : k ≠ 0) :
    Tendsto (mean fun t => Complex.exp ((k * t + a : ℝ) * Complex.I)) atTop (𝓝 0) := by
  have hc : (k * Complex.I : ℂ) ≠ 0 := by simp [hk]
  have e (T : ℝ) : ∫ t in (0 : ℝ)..T, Complex.exp ((k * t + a : ℝ) * Complex.I) =
      (Complex.exp ((k * T + a : ℝ) * Complex.I) - Complex.exp ((a : ℝ) * Complex.I)) /
        (k * Complex.I) := by
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp ((k * t + a : ℝ) * Complex.I) /
        (k * Complex.I)) (Complex.exp ((k * t + a : ℝ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun t : ℝ => k * t + a) k t := by
        simpa using ((hasDerivAt_id' t).const_mul k).add_const a
      refine (((h1.ofReal_comp.mul_const Complex.I).cexp).div_const _).congr_deriv ?_
      rw [mul_div_assoc, div_self hc, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp ((k * t + a : ℝ) * Complex.I)).intervalIntegrable _ _)]
    simp only [mul_zero, zero_add]
    ring
  refine squeeze_zero_norm' (a := fun T : ℝ => 2 / |k| / T) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [mean, e, norm_div, norm_div, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_of_pos hT]
  have := norm_sub_le (Complex.exp ((k * T + a : ℝ) * Complex.I))
    (Complex.exp ((a : ℝ) * Complex.I))
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I] at this
  gcongr
  linarith

/-- The mean over the two parts of a turn. -/
noncomputable def mean₂ (f : ℝ → ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, f s t

theorem continuous_inner {f : ℝ → ℝ → ℂ} (hf : Continuous fun x : ℝ × ℝ => f x.1 x.2) :
    Continuous fun t => ∫ s in (0 : ℝ)..1, f s t :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun t s => f s t)
    (hf.comp continuous_swap) 0 1

theorem norm_mean₂_le {f : ℝ → ℝ → ℂ} {ε : ℝ} (h : ∀ s t, ‖f s t‖ ≤ ε) : ‖mean₂ f‖ ≤ ε := by
  have h1 (t : ℝ) : ‖∫ s in (0 : ℝ)..1, f s t‖ ≤ ε := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      fun s _ => h s t
  rw [mean₂]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun t _ => h1 t

theorem norm_mean_le {f : ℝ → ℂ} {ε T : ℝ} (hT : 0 < T) (h : ∀ t, ‖f t‖ ≤ ε) :
    ‖mean f T‖ ≤ ε := by
  rw [mean, norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos hT, div_le_iff₀ hT]
  simpa [abs_of_pos hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) fun t _ => h t

/-- If the velocities are incommensurable, the mean in time is the mean over the two parts of a
turn. -/
theorem mean_flow {α β : ℝ} (hαβ : ∀ m n : ℤ, m * α + n * β = 0 → m = 0 ∧ n = 0) (a b : ℝ)
    (f : C(UnitAddTorus (Fin 2), ℂ)) :
    Tendsto (mean fun t => f (pt (α * t + a) (β * t + b))) atTop
      (𝓝 (mean₂ fun s t => f (pt s t))) := by
  have cl : Continuous fun t : ℝ => pt (α * t + a) (β * t + b) :=
    continuous_pt (by fun_prop) (by fun_prop)
  have c2 : Continuous fun x : ℝ × ℝ => pt x.1 x.2 := continuous_pt continuous_fst continuous_snd
  have ig (k : C(UnitAddTorus (Fin 2), ℂ)) (T : ℝ) :
      IntervalIntegrable (fun t => k (pt (α * t + a) (β * t + b))) volume 0 T :=
    (k.continuous.comp cl).intervalIntegrable _ _
  have key : ∀ g ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 2))),
      Tendsto (mean fun t => g (pt (α * t + a) (β * t + b))) atTop
        (𝓝 (mean₂ fun s t => g (pt s t))) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨m, rfl⟩ := hg
      by_cases hm : m = 0
      · subst hm
        have : mean₂ (fun s t => UnitAddTorus.mFourier (0 : Fin 2 → ℤ) (pt s t)) = 1 := by
          simp [mean₂, UnitAddTorus.mFourier_zero]
        rw [this]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with T hT
        have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
        simp [mean, UnitAddTorus.mFourier_zero, this]
      · have z : mean₂ (fun s t => UnitAddTorus.mFourier m (pt s t)) = 0 := by
          have int1 (k : ℤ) (hk : k ≠ 0) (c : ℝ) :
              ∫ s in (0 : ℝ)..1, Complex.exp ((2 * π * (k * s + c) : ℝ) * Complex.I) = 0 := by
            have hc : (2 * π * k * Complex.I : ℂ) ≠ 0 := by simp [hk, pi_ne_zero]
            have hd (s : ℝ) : HasDerivAt (fun s : ℝ =>
                Complex.exp ((2 * π * (k * s + c) : ℝ) * Complex.I) / (2 * π * k * Complex.I))
                (Complex.exp ((2 * π * (k * s + c) : ℝ) * Complex.I)) s := by
              have h1 : HasDerivAt (fun s : ℝ => 2 * π * (k * s + c)) (2 * π * k) s := by
                simpa using (((hasDerivAt_id' s).const_mul (k : ℝ)).add_const c).const_mul (2 * π)
              refine (((h1.ofReal_comp.mul_const Complex.I).cexp).div_const _).congr_deriv ?_
              push_cast
              rw [mul_div_assoc, div_self hc, mul_one]
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
              ((by fun_prop : Continuous fun s : ℝ =>
                Complex.exp ((2 * π * (k * s + c) : ℝ) * Complex.I)).intervalIntegrable _ _)]
            have : Complex.exp ((2 * π * (k * 1 + c) : ℝ) * Complex.I) =
                Complex.exp ((2 * π * (k * 0 + c) : ℝ) * Complex.I) := by
              rw [Complex.exp_eq_exp_iff_exists_int]
              exact ⟨k, by push_cast; ring⟩
            rw [this, sub_self]
          simp only [mean₂, mFourier_pt]
          by_cases h0 : m 0 = 0
          · have h1 : m 1 ≠ 0 := fun h1 => hm (by ext i; fin_cases i <;> simp [h0, h1])
            have := int1 (m 1) h1 0
            simpa [h0] using this
          · have (t : ℝ) := int1 (m 0) h0 (m 1 * t)
            simp only [this, intervalIntegral.integral_zero]
        rw [z]
        have hk : 2 * π * (m 0 * α + m 1 * β) ≠ 0 := by
          refine mul_ne_zero (by positivity) fun h => hm ?_
          obtain ⟨h0, h1⟩ := hαβ _ _ h
          ext i; fin_cases i <;> simp [h0, h1]
        refine (mean_exp (a := 2 * π * (m 0 * a + m 1 * b)) hk).congr fun T => ?_
        simp only [mean, mFourier_pt]
        congr 2
        ext t
        congr 3
        ring
    | zero =>
      have : mean (fun _ => (0 : ℂ)) = fun _ => 0 := by ext T; simp [mean]
      simp [mean₂, this]
    | add g h _ _ hg hh =>
      have e1 : mean₂ (fun s t => (g + h) (pt s t)) =
          mean₂ (fun s t => g (pt s t)) + mean₂ (fun s t => h (pt s t)) := by
        have i1 (k : C(UnitAddTorus (Fin 2), ℂ)) (t : ℝ) :
            IntervalIntegrable (fun s => k (pt s t)) volume 0 1 :=
          (k.continuous.comp (continuous_pt continuous_id continuous_const)).intervalIntegrable _ _
        have i2 (k : C(UnitAddTorus (Fin 2), ℂ)) :
            IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..1, k (pt s t)) volume 0 1 :=
          (continuous_inner (k.continuous.comp c2)).intervalIntegrable _ _
        simp only [mean₂, ContinuousMap.add_apply]
        rw [← intervalIntegral.integral_add (i2 g) (i2 h)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        exact intervalIntegral.integral_add (i1 g t) (i1 h t)
      rw [e1]
      refine (hg.add hh).congr fun T => ?_
      simp only [mean, ContinuousMap.add_apply]
      rw [intervalIntegral.integral_add (ig g T) (ig h T), add_div]
    | smul c g _ hg =>
      have e1 : mean₂ (fun s t => (c • g) (pt s t)) = c * mean₂ (fun s t => g (pt s t)) := by
        simp [mean₂, intervalIntegral.integral_const_mul]
      rw [e1]
      refine (hg.const_mul c).congr fun T => ?_
      simp [mean, intervalIntegral.integral_const_mul, mul_div_assoc]
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hd : f ∈ (Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin 2)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hd (ε / 3) (by positivity)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop'.1 (key g hg)) (ε / 3) (by positivity)
  have hn (x : UnitAddTorus (Fin 2)) : ‖(f - g) x‖ ≤ ε / 3 := by
    refine ((f - g).norm_coe_le_norm x).trans ?_
    rw [← dist_eq_norm]; exact hfg.le
  refine ⟨max T₀ 0, fun T hT => ?_⟩
  have h0 : 0 < T := (le_max_right _ _).trans_lt hT
  have a1 := hT₀ T ((le_max_left _ _).trans_lt hT)
  have a2 := norm_mean_le (f := fun t => (f - g) (pt (α * t + a) (β * t + b))) h0 fun t => hn _
  have a3 := norm_mean₂_le (f := fun s t => (f - g) (pt s t)) fun s t => hn _
  have b2 : mean (fun t => (f - g) (pt (α * t + a) (β * t + b))) T =
      mean (fun t => f (pt (α * t + a) (β * t + b))) T -
        mean (fun t => g (pt (α * t + a) (β * t + b))) T := by
    simp only [mean, ContinuousMap.sub_apply]
    rw [intervalIntegral.integral_sub (ig f T) (ig g T), sub_div]
  have b3 : mean₂ (fun s t => (f - g) (pt s t)) =
      mean₂ (fun s t => f (pt s t)) - mean₂ (fun s t => g (pt s t)) := by
    have i1 (k : C(UnitAddTorus (Fin 2), ℂ)) (t : ℝ) :
        IntervalIntegrable (fun s => k (pt s t)) volume 0 1 :=
      (k.continuous.comp (continuous_pt continuous_id continuous_const)).intervalIntegrable _ _
    have i2 (k : C(UnitAddTorus (Fin 2), ℂ)) :
        IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..1, k (pt s t)) volume 0 1 :=
      (continuous_inner (k.continuous.comp c2)).intervalIntegrable _ _
    simp only [mean₂, ContinuousMap.sub_apply]
    rw [← intervalIntegral.integral_sub (i2 f) (i2 g)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact intervalIntegral.integral_sub (i1 f t) (i1 g t)
  rw [b2] at a2
  rw [b3] at a3
  rw [dist_eq_norm] at a1 ⊢
  generalize mean (fun t => f (pt (α * t + a) (β * t + b))) T = x1 at *
  generalize mean (fun t => g (pt (α * t + a) (β * t + b))) T = x2 at *
  generalize mean₂ (fun s t => f (pt s t)) = y1 at *
  generalize mean₂ (fun s t => g (pt s t)) = y2 at *
  have : x1 - y1 = (x1 - x2) + (x2 - y2) - (y1 - y2) := by ring
  rw [this]
  have t1 := norm_sub_le ((x1 - x2) + (x2 - y2)) (y1 - y2)
  have t2 := norm_add_le (x1 - x2) (x2 - y2)
  linarith

/-- A function of two variables with the period 1 in each, whose mean over the first is nothing, has
the mean nothing along two incommensurable motions. -/
theorem mean_zero {α β : ℝ} (hαβ : ∀ m n : ℤ, m * α + n * β = 0 → m = 0 ∧ n = 0) (a b : ℝ)
    {H : ℝ → ℝ → ℝ} (cH : Continuous fun x : ℝ × ℝ => H x.1 x.2) (h1 : ∀ s t, H (s + 1) t = H s t)
    (h2 : ∀ s t, H s (t + 1) = H s t) (h0 : ∀ t, ∫ s in (0 : ℝ)..1, H s t = 0) :
    Tendsto (fun T => (∫ t in (0 : ℝ)..T, H (α * t + a) (β * t + b)) / T) atTop (𝓝 0) := by
  have p1 (t : ℝ) : Function.Periodic (fun s => H s t) 1 := fun s => h1 s t
  have p2 (s : ℝ) : Function.Periodic (H s) 1 := fun t => h2 s t
  let f₀ : UnitAddTorus (Fin 2) → ℂ := fun x =>
    (H (AddCircle.equivIco 1 0 (x 0)) (AddCircle.equivIco 1 0 (x 1)) : ℂ)
  have rep (s : ℝ) : ∃ k : ℤ, ((AddCircle.equivIco 1 0 (s : UnitAddCircle) : ℝ)) = s - k := by
    refine ⟨⌊s⌋, ?_⟩
    rw [AddCircle.coe_equivIco_mk_apply, div_one, mul_one, Int.self_sub_floor]
  have ef (s t : ℝ) : f₀ (pt s t) = H s t := by
    simp only [f₀, pt, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨k, hk⟩ := rep s
    obtain ⟨l, hl⟩ := rep t
    rw [hk, hl]
    have e1 := (p1 (t - l)).sub_int_mul_eq k (x := s)
    have e2 := (p2 s).sub_int_mul_eq l (x := t)
    simp only [mul_one] at e1 e2
    rw [e1, e2]
  have oq : IsOpenQuotientMap (Pi.map fun (_ : Fin 2) (s : ℝ) => (s : UnitAddCircle)) :=
    .piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have cf : Continuous f₀ := by
    rw [oq.isQuotientMap.continuous_iff]
    have : f₀ ∘ (Pi.map fun (_ : Fin 2) (s : ℝ) => (s : UnitAddCircle)) =
        fun v : Fin 2 → ℝ => (H (v 0) (v 1) : ℂ) := by
      ext v
      rw [← ef]
      simp [pt, f₀, Pi.map]
    rw [this]
    have c : Continuous fun v : Fin 2 → ℝ => (v 0, v 1) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    exact Complex.continuous_ofReal.comp (cH.comp c)
  have h := mean_flow hαβ a b ⟨f₀, cf⟩
  simp only [ContinuousMap.coe_mk, ef] at h
  have z : mean₂ (fun s t => (H s t : ℂ)) = 0 := by
    simp only [mean₂, intervalIntegral.integral_ofReal, h0]
    simp
  rw [z] at h
  have := (Complex.continuous_re.tendsto 0).comp h
  refine this.congr fun T => ?_
  simp only [Function.comp_apply, mean, intervalIntegral.integral_ofReal]
  rw [← Complex.ofReal_div, Complex.ofReal_re]

/-- **p. 42, § LVII**: no steady change. Two planets describe two ellipses of any excentricities `q`
and `e`, with any places `w`, `w'` of the perihelia. The longitudes are `φ s` and `θ t`, where `s`
and `t` are the parts of the two revolutions that have passed; these grow uniformly with the time,
with the velocities `α` and `β`, which no whole numbers join. The orbits do not meet. Then the mean
in time of the change of the axis, to the first power of the mass, tends to nothing. -/
@[euler "E416, 42"]
theorem page_42 {n p q w b e w' α β s₀ t₀ : ℝ} (hp : p ≠ 0) (hq : |q| < 1) (hb : b ≠ 0)
    (he : |e| < 1) (hαβ : ∀ m n : ℤ, m * α + n * β = 0 → m = 0 ∧ n = 0) {φ φ' θ : ℝ → ℝ}
    (dφ : ∀ s, HasDerivAt φ (φ' s) s) (cφ' : Continuous φ') (cθ : Continuous θ)
    (hφ : ∀ s, φ (s + 1) = φ s + 2 * π) (hθ : ∀ t, θ (t + 1) = θ t + 2 * π)
    (h : ∀ φ θ, 0 < sq (dist b e w' θ) θ (dist p q w φ) φ) :
    Tendsto (fun T => (∫ t in (0 : ℝ)..T, F n p q w (dist b e w' (θ (β * t + t₀)))
      (θ (β * t + t₀)) (φ (α * t + s₀)) * φ' (α * t + s₀)) / T) atTop (𝓝 0) := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun s => (dφ s).continuousAt
  have hu (t : ℝ) : dist b e w' t ≠ 0 := div_ne_zero hb (den_pos he _).ne'
  have per (s : ℝ) : φ' (s + 1) = φ' s := by
    have h1 := (dφ (s + 1)).comp_add_const s 1
    have h2 := (dφ s).add_const (2 * π)
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall hφ))
  refine mean_zero (H := fun s t => F n p q w (dist b e w' (θ t)) (θ t) (φ s) * φ' s) hαβ s₀ t₀
    ?_ ?_ ?_ ?_
  · exact (continuous_F hp hq ((continuous_dist he w').comp (cθ.comp continuous_snd))
      (cθ.comp continuous_snd) (cφ.comp continuous_fst) (fun _ => hu _) fun _ => h _ _).mul
      (cφ'.comp continuous_fst)
  · intro s t
    simp only [hφ, per, F_periodic]
  · intro s t
    simp only [hθ, dist_periodic, F_periodic']
  · intro t
    have cF : Continuous (F n p q w (dist b e w' (θ t)) (θ t)) :=
      continuous_F hp hq continuous_const continuous_const continuous_id (fun _ => hu _)
        fun _ => h _ _
    have d (s : ℝ) := (page_39 (n := n) hp hq (hu (θ t)) (h (φ s) (θ t))).comp s (dφ s)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
      (((cF.comp cφ).mul cφ').intervalIntegrable _ _)]
    have := hφ 0
    rw [zero_add] at this
    simp only [Function.comp_apply, this, R_periodic, sub_self]

end Euler.E416Axis
