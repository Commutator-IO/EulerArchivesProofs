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
# Euler, E336: a free body does not come to turn about a fixed axis (§§ 45–49, pp. 214–217)

Leonhard Euler, « Du mouvement d'un corps solide quelconque lorsqu'il tourne autour d'un axe mobile
», Mémoires de l'académie des sciences de Berlin 16 (1767), pp. 176–227.

**What the pages state.** For a body on which no force acts, `dR + μPQ dt = 0`, `dP + νQR dt = 0`,
`dQ + λPR dt = 0`. In a particular case the motion approaches a rotation about a fixed axis, and
Euler has « presque aucun doute » that this is much more general: the irregularity will very often
vanish little by little, and the body will come to turn uniformly about a fixed axis.

**What this file proves.** Let `λ`, `μ`, `ν` be different from zero, that is, the three moments
unequal. If the rotation tends to a limit, that limit is a rotation about one of the three
principal axes (`limit_is_axis`), and at the beginning, and always, one of the equations
`νQQ = λPP`, `νRR = μPP`, `λRR = μQQ` holds (`exceptional`). For any other beginning the motion
never settles; so with `ff : gg : hh = 3 : 2 : 1` and the beginning `P = 0,3`, `Q = 1`, `R = 0,4`
(`example_never_settles`).

**Periodic motion.** The converse also holds. If `λ`, `μ`, `ν` are not all of one sign (§ 46 says
this is always the case when the three moments are unequal), then every motion that does not begin
on one of the three equations is periodic: some `T > 0` brings `P`, `Q`, `R` back to their values,
for all time (`periodic_motion`). In terms of the moments `ff`, `gg`, `hh` this is
`periodic_moments`, and for the example, `example_periodic`. The proof uses the integrals of § 45
(`free_integrals`). Two of them are definite, so the motion stays bounded. The third, `λRR − μQQ`,
keeps one letter away from zero, and the other two letters then turn about an ellipse at a speed
bounded below, so they come back to their start (`rotation_returns`). Uniqueness of the solution
(`free_unique`, from Mathlib's `ODE_solution_unique_univ`) then gives the period.

**The second integral (§§ 57–58, p. 226).** For axes that are not the principal ones the integral
lacks `−(llP + mmQ)² − (llR + nnQ)² − (mmR + nnP)²`. With these squares it is constant (`page_226`),
and as printed it is not (`page_226_false`).

**Limits.** The period `T` is not computed (it is an elliptic integral); only its existence is
proved. Nothing is proved for beginnings on the three equations of § 49, where the motion is either
a steady rotation or tends to one (as § 47 shows).
-/

namespace Euler.E336

open Filter Topology

/-- If a function and its derivative both have limits, the limit of the derivative is `0`. -/
theorem deriv_limit_zero (f f' : ℝ → ℝ) (a b : ℝ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto f' atTop (𝓝 b)) : b = 0 := by
  have h : ∀ t : ℝ, ∃ c ∈ Set.Ioo t (t + 1), f' c = f (t + 1) - f t := by
    intro t
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one t)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
    exact ⟨c, hc, by rw [h, add_sub_cancel_left, div_one]⟩
  choose c hc h using h
  have h1 : Tendsto c atTop atTop := tendsto_atTop_mono (fun t ↦ (hc t).1.le) tendsto_id
  have h2 := hb.comp h1
  have h3 : Tendsto (f' ∘ c) atTop (𝓝 (a - a)) := by
    rw [show f' ∘ c = fun t ↦ f (t + 1) - f t from funext h]
    exact (ha.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).sub ha
  rw [sub_self] at h3
  exact tendsto_nhds_unique h2 h3

/-- The equations of § 45. -/
structure Free (lam mu nu : ℝ) (P Q R : ℝ → ℝ) : Prop where
  hR : ∀ t, HasDerivAt R (-(mu * (P t * Q t))) t
  hP : ∀ t, HasDerivAt P (-(nu * (Q t * R t))) t
  hQ : ∀ t, HasDerivAt Q (-(lam * (P t * R t))) t

/-- The limit of a rotation that settles is a rotation about a principal axis: two of the three
letters vanish. -/
@[euler "E336, 217"]
theorem limit_is_axis (lam mu nu : ℝ) (hl : lam ≠ 0) (hm : mu ≠ 0) (hn : nu ≠ 0)
    (P Q R : ℝ → ℝ) (h : Free lam mu nu P Q R) (p q r : ℝ) (lP : Tendsto P atTop (𝓝 p))
    (lQ : Tendsto Q atTop (𝓝 q)) (lR : Tendsto R atTop (𝓝 r)) :
    p * q = 0 ∧ q * r = 0 ∧ p * r = 0 := by
  have h1 := deriv_limit_zero R _ r _ h.hR lR ((lP.mul lQ).const_mul mu).neg
  have h2 := deriv_limit_zero P _ p _ h.hP lP ((lQ.mul lR).const_mul nu).neg
  have h3 := deriv_limit_zero Q _ q _ h.hQ lQ ((lP.mul lR).const_mul lam).neg
  exact ⟨(mul_eq_zero.1 (neg_eq_zero.1 h1)).resolve_left hm,
    (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left hn,
    (mul_eq_zero.1 (neg_eq_zero.1 h3)).resolve_left hl⟩

/-- A constant function with a limit is equal to its limit. -/
theorem eq_limit (f : ℝ → ℝ) (l : ℝ) (hf : ∀ t, HasDerivAt f 0 t) (h : Tendsto f atTop (𝓝 l))
    (t : ℝ) : f t = l := by
  have hc : ∀ s, f s = f t := fun s ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hf x).differentiableAt) (fun x ↦ (hf x).deriv) s t
  rw [funext hc] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- § 49. If the rotation settles, one of three equations held from the beginning. -/
@[euler "E336, 217"]
theorem exceptional (lam mu nu : ℝ) (hl : lam ≠ 0) (hm : mu ≠ 0) (hn : nu ≠ 0)
    (P Q R : ℝ → ℝ) (h : Free lam mu nu P Q R) (p q r : ℝ) (lP : Tendsto P atTop (𝓝 p))
    (lQ : Tendsto Q atTop (𝓝 q)) (lR : Tendsto R atTop (𝓝 r)) (t : ℝ) :
    nu * Q t ^ 2 = lam * P t ^ 2 ∨ nu * R t ^ 2 = mu * P t ^ 2 ∨
      lam * R t ^ 2 = mu * Q t ^ 2 := by
  have i1 := eq_limit (fun s ↦ nu * Q s ^ 2 - lam * P s ^ 2) (nu * q ^ 2 - lam * p ^ 2)
    (fun s ↦ ((((h.hQ s).pow 2).const_mul nu).sub (((h.hP s).pow 2).const_mul lam)).congr_deriv
      (by push_cast; ring)) (((lQ.pow 2).const_mul nu).sub ((lP.pow 2).const_mul lam)) t
  have i2 := eq_limit (fun s ↦ nu * R s ^ 2 - mu * P s ^ 2) (nu * r ^ 2 - mu * p ^ 2)
    (fun s ↦ ((((h.hR s).pow 2).const_mul nu).sub (((h.hP s).pow 2).const_mul mu)).congr_deriv
      (by push_cast; ring)) (((lR.pow 2).const_mul nu).sub ((lP.pow 2).const_mul mu)) t
  have i3 := eq_limit (fun s ↦ lam * R s ^ 2 - mu * Q s ^ 2) (lam * r ^ 2 - mu * q ^ 2)
    (fun s ↦ ((((h.hR s).pow 2).const_mul lam).sub (((h.hQ s).pow 2).const_mul mu)).congr_deriv
      (by push_cast; ring)) (((lR.pow 2).const_mul lam).sub ((lQ.pow 2).const_mul mu)) t
  obtain ⟨h1, h2, h3⟩ := limit_is_axis lam mu nu hl hm hn P Q R h p q r lP lQ lR
  rcases mul_eq_zero.1 h1 with rfl | rfl
  · rcases mul_eq_zero.1 h2 with rfl | rfl
    · left; linarith
    · right; left; linarith
  · rcases mul_eq_zero.1 h3 with rfl | rfl
    · left; linarith
    · right; right; linarith

/-- With `ff : gg : hh = 3 : 2 : 1` one has `μ = 1/3`, `ν = −1/2`, `λ = 1/5`. -/
@[euler "E336, 217"]
theorem example_never_settles (P Q R : ℝ → ℝ) (h : Free (1 / 5) (1 / 3) (-1 / 2) P Q R)
    (h1 : P 0 = 0.3) (h2 : Q 0 = 1) (h3 : R 0 = 0.4) :
    ¬ ∃ p q r, Tendsto P atTop (𝓝 p) ∧ Tendsto Q atTop (𝓝 q) ∧ Tendsto R atTop (𝓝 r) := by
  rintro ⟨p, q, r, lP, lQ, lR⟩
  have := exceptional _ _ _ (by norm_num) (by norm_num) (by norm_num) P Q R h p q r lP lQ lR 0
  rw [h1, h2, h3] at this
  norm_num at this

/-- **§ 57, p. 226**: the second integral that is printed, for `ff`, `gg`, `hh`, `ll`, `mm`, `nn`
equal to `f`, `g`, `h`, `l`, `m`, `n`. -/
def second (f g h l m n P Q R : ℝ) : ℝ :=
  f * (g + h) * R ^ 2 + g * (h + f) * P ^ 2 + h * (f + g) * Q ^ 2 + 2 * h * l * P * R +
    2 * f * n * P * Q + 2 * g * m * Q * R

/-- The equations N° II of § 55 without forces: the moments of the motion about the three axes, and
their changes for axes that turn with the body. -/
structure FreeBody (f g h l m n : ℝ) (P Q R P' Q' R' : ℝ → ℝ) : Prop where
  hP : ∀ t, HasDerivAt P (P' t) t
  hQ : ∀ t, HasDerivAt Q (Q' t) t
  hR : ∀ t, HasDerivAt R (R' t) t
  e₁ : ∀ t, (g + h) * R' t - l * P' t - m * Q' t =
    ((h + f) * P t - l * R t - n * Q t) * Q t - ((f + g) * Q t - m * R t - n * P t) * P t
  e₂ : ∀ t, (h + f) * P' t - l * R' t - n * Q' t =
    ((f + g) * Q t - m * R t - n * P t) * R t - ((g + h) * R t - l * P t - m * Q t) * Q t
  e₃ : ∀ t, (f + g) * Q' t - m * R' t - n * P' t =
    ((g + h) * R t - l * P t - m * Q t) * P t - ((h + f) * P t - l * R t - n * Q t) * R t

/-- **§ 57, p. 226**: the integral with the three squares that are wanting does not change. -/
@[euler "E336, 226"]
theorem page_226 {f g h l m n : ℝ} {P Q R P' Q' R' : ℝ → ℝ}
    (H : FreeBody f g h l m n P Q R P' Q' R') (t : ℝ) :
    HasDerivAt (fun t ↦ second f g h l m n (P t) (Q t) (R t) - (l * P t + m * Q t) ^ 2 -
      (l * R t + n * Q t) ^ 2 - (m * R t + n * P t) ^ 2) 0 t := by
  have p := H.hP t
  have q := H.hQ t
  have r := H.hR t
  unfold second
  have d₁ := (((r.fun_pow 2).const_mul (f * (g + h))).fun_add
    ((p.fun_pow 2).const_mul (g * (h + f)))).fun_add ((q.fun_pow 2).const_mul (h * (f + g)))
  have d₂ := ((d₁.fun_add ((p.const_mul (2 * h * l)).fun_mul r)).fun_add
    ((p.const_mul (2 * f * n)).fun_mul q)).fun_add ((q.const_mul (2 * g * m)).fun_mul r)
  have d := ((d₂.fun_sub (((p.const_mul l).fun_add (q.const_mul m)).fun_pow 2)).fun_sub
    (((r.const_mul l).fun_add (q.const_mul n)).fun_pow 2)).fun_sub
    (((r.const_mul m).fun_add (p.const_mul n)).fun_pow 2)
  refine d.congr_deriv ?_
  have e₁ := H.e₁ t
  have e₂ := H.e₂ t
  have e₃ := H.e₃ t
  push_cast
  linear_combination 2 * (f * R t + l * P t + m * Q t) * e₁ +
    2 * (g * P t + l * R t + n * Q t) * e₂ + 2 * (h * Q t + m * R t + n * P t) * e₃

/-- **§§ 57–58, p. 226**: the printed one does. Here `ff = gg = hh = 1`, `ll = 1/2`, `mm = nn = 0`,
and at one instant `P = 0`, `Q = R = 1`. -/
@[euler "E336, 226"]
theorem page_226_false {P Q R P' Q' R' : ℝ → ℝ} (H : FreeBody 1 1 1 (1 / 2) 0 0 P Q R P' Q' R')
    {t : ℝ} (h1 : P t = 0) (h2 : Q t = 1) (h3 : R t = 1) :
    HasDerivAt (fun t ↦ second 1 1 1 (1 / 2) 0 0 (P t) (Q t) (R t)) (-2 / 15) t := by
  have p := H.hP t
  have r := H.hR t
  have e₁ := H.e₁ t
  have e₂ := H.e₂ t
  rw [h1, h2, h3] at e₁ e₂
  have hR' : R' t = -4 / 15 := by linarith
  have d := (page_226 H t).fun_add
    ((((p.const_mul (1 / 2)).fun_pow 2)).fun_add ((r.const_mul (1 / 2)).fun_pow 2))
  refine (d.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  · rw [h1, h3, hR']; norm_num
  · simp only [zero_mul, add_zero]
    ring

/-- A point `(u, v)` turned by `u' = wv`, `v' = −wu` with `w ≥ c > 0` comes back to its start. -/
theorem rotation_returns (u v w : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hu : ∀ t, HasDerivAt u (w t * v t) t) (hv : ∀ t, HasDerivAt v (-(w t * u t)) t)
    (hw : Continuous w) (hwc : ∀ t, c ≤ w t) :
    ∃ T, 0 < T ∧ u T = u 0 ∧ v T = v 0 := by
  set s : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, w x with hs_def
  have hs : ∀ t, HasDerivAt s (w t) t := fun t ↦ (hw.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hs0 : s 0 = 0 := by simp [hs_def]
  have hmono : Monotone fun t ↦ s t - c * t :=
    monotone_of_hasDerivAt_nonneg (f' := fun t ↦ w t - c * 1)
      (fun t ↦ ((hs t).sub ((hasDerivAt_id t).const_mul c))) (fun t ↦ by
        show (0 : ℝ) ≤ w t - c * 1; linarith [hwc t])
  have hb : 2 * Real.pi ≤ s (2 * Real.pi / c) := by
    have := hmono (show (0 : ℝ) ≤ 2 * Real.pi / c by positivity)
    simp only [hs0, mul_zero, sub_zero] at this
    rw [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  have hcont : Continuous s := continuous_iff_continuousAt.2 fun t ↦ (hs t).continuousAt
  obtain ⟨T, hT, hsT⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * Real.pi / c by positivity)
    hcont.continuousOn ⟨by rw [hs0]; positivity, hb⟩
  have hT0 : 0 < T := by
    rcases hT.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hs0] at hsT; linarith [Real.pi_pos]
  have key : ∀ f : ℝ → ℝ, ∀ f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) → (∀ t, f' t = 0) →
      f T = f 0 := fun f f' hf h0 ↦ is_const_of_deriv_eq_zero
        (fun x ↦ (hf x).differentiableAt) (fun x ↦ by rw [(hf x).deriv, h0]) T 0
  have hA := key (fun t ↦ u t * Real.cos (s t) - v t * Real.sin (s t)) _
    (fun t ↦ ((hu t).mul ((hs t).cos)).sub ((hv t).mul ((hs t).sin)))
    (fun t ↦ by ring)
  have hB := key (fun t ↦ u t * Real.sin (s t) + v t * Real.cos (s t)) _
    (fun t ↦ ((hu t).mul ((hs t).sin)).add ((hv t).mul ((hs t).cos)))
    (fun t ↦ by ring)
  simp only [hsT, hs0, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    at hA hB
  exact ⟨T, hT0, by linarith, by linarith⟩

/-- The three integrals of § 45: `νQQ − λPP`, `νRR − μPP` and `λRR − μQQ` do not change. -/
theorem free_integrals {lam mu nu : ℝ} {P Q R : ℝ → ℝ} (h : Free lam mu nu P Q R) (t : ℝ) :
    nu * Q t ^ 2 - lam * P t ^ 2 = nu * Q 0 ^ 2 - lam * P 0 ^ 2 ∧
      nu * R t ^ 2 - mu * P t ^ 2 = nu * R 0 ^ 2 - mu * P 0 ^ 2 ∧
      lam * R t ^ 2 - mu * Q t ^ 2 = lam * R 0 ^ 2 - mu * Q 0 ^ 2 := by
  have key : ∀ f : ℝ → ℝ, (∀ s, HasDerivAt f 0 s) → f t = f 0 := fun f hf ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hf x).differentiableAt) (fun x ↦ (hf x).deriv) t 0
  exact ⟨key (fun s ↦ nu * Q s ^ 2 - lam * P s ^ 2)
      (fun s ↦ ((((h.hQ s).pow 2).const_mul nu).sub (((h.hP s).pow 2).const_mul lam)).congr_deriv
        (by push_cast; ring)),
    key (fun s ↦ nu * R s ^ 2 - mu * P s ^ 2)
      (fun s ↦ ((((h.hR s).pow 2).const_mul nu).sub (((h.hP s).pow 2).const_mul mu)).congr_deriv
        (by push_cast; ring)),
    key (fun s ↦ lam * R s ^ 2 - mu * Q s ^ 2)
      (fun s ↦ ((((h.hR s).pow 2).const_mul lam).sub (((h.hQ s).pow 2).const_mul mu)).congr_deriv
        (by push_cast; ring))⟩

/-- Two bounded motions that agree at one instant agree always. -/
theorem free_unique {lam mu nu : ℝ} {P Q R P₁ Q₁ R₁ : ℝ → ℝ} (h : Free lam mu nu P Q R)
    (h₁ : Free lam mu nu P₁ Q₁ R₁) (M : ℝ) (hM : ∀ t, |P t| ≤ M ∧ |Q t| ≤ M ∧ |R t| ≤ M)
    (hM₁ : ∀ t, |P₁ t| ≤ M ∧ |Q₁ t| ≤ M ∧ |R₁ t| ≤ M) (t₀ : ℝ)
    (e : P t₀ = P₁ t₀ ∧ Q t₀ = Q₁ t₀ ∧ R t₀ = R₁ t₀) (t : ℝ) :
    P t = P₁ t ∧ Q t = Q₁ t ∧ R t = R₁ t := by
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦
    (-(nu * (x.2.1 * x.2.2)), -(lam * (x.1 * x.2.2)), -(mu * (x.1 * x.2.1))) with hF
  have hd : ContDiff ℝ 1 F := by fun_prop
  obtain ⟨K, hK⟩ := (hd.locallyLipschitz.locallyLipschitzOn (s := Metric.closedBall 0 M))
    |>.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 M)
  have mem : ∀ p q r : ℝ, |p| ≤ M ∧ |q| ≤ M ∧ |r| ≤ M → (p, q, r) ∈ Metric.closedBall 0 M := by
    intro p q r hb
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, max_le_iff]
    exact hb
  have := ODE_solution_unique_univ (v := fun _ ↦ F) (s := fun _ ↦ Metric.closedBall 0 M)
    (f := fun t ↦ (P t, Q t, R t)) (g := fun t ↦ (P₁ t, Q₁ t, R₁ t)) (t₀ := t₀)
    (fun _ ↦ hK) (fun t ↦ ⟨(h.hP t).prodMk ((h.hQ t).prodMk (h.hR t)), mem _ _ _ (hM t)⟩)
    (fun t ↦ ⟨(h₁.hP t).prodMk ((h₁.hQ t).prodMk (h₁.hR t)), mem _ _ _ (hM₁ t)⟩)
    (by rw [e.1, e.2.1, e.2.2])
  have ht := congrFun this t
  simp only [Prod.mk.injEq] at ht
  exact ht

/-- A motion is periodic. -/
def Periodic3 (P Q R : ℝ → ℝ) : Prop :=
  ∃ T, 0 < T ∧ ∀ t, P (t + T) = P t ∧ Q (t + T) = Q t ∧ R (t + T) = R t

/-- A bounded motion that comes back to its beginning is periodic. -/
theorem free_periodic_of_return {lam mu nu : ℝ} {P Q R : ℝ → ℝ} (h : Free lam mu nu P Q R)
    (M : ℝ) (hM : ∀ t, |P t| ≤ M ∧ |Q t| ≤ M ∧ |R t| ≤ M) (T : ℝ) (hT : 0 < T)
    (e : P T = P 0 ∧ Q T = Q 0 ∧ R T = R 0) : Periodic3 P Q R := by
  have hs : Free lam mu nu (fun t ↦ P (t + T)) (fun t ↦ Q (t + T)) (fun t ↦ R (t + T)) :=
    ⟨fun t ↦ (h.hR (t + T)).comp_add_const t T, fun t ↦ (h.hP (t + T)).comp_add_const t T,
      fun t ↦ (h.hQ (t + T)).comp_add_const t T⟩
  refine ⟨T, hT, fun t ↦ free_unique hs h M (fun t ↦ hM (t + T)) hM 0 ?_ t⟩
  simpa only [zero_add] using e

/-- Changing the signs of two of the letters `P`, `Q`, `R` keeps the equations. -/
theorem free_flip {lam mu nu : ℝ} {P Q R : ℝ → ℝ} (h : Free lam mu nu P Q R) :
    Free lam mu nu P (fun t ↦ -Q t) (fun t ↦ -R t) :=
  ⟨fun t ↦ (h.hR t).neg.congr_deriv (by ring), fun t ↦ (h.hP t).congr_deriv (by ring),
    fun t ↦ (h.hQ t).neg.congr_deriv (by ring)⟩

/-- Changing the sign of one letter changes the signs of `λ`, `μ`, `ν`. -/
theorem free_neg {lam mu nu : ℝ} {P Q R : ℝ → ℝ} (h : Free lam mu nu P Q R) :
    Free (-lam) (-mu) (-nu) (fun t ↦ -P t) Q R :=
  ⟨fun t ↦ (h.hR t).congr_deriv (by ring), fun t ↦ (h.hP t).neg.congr_deriv (by ring),
    fun t ↦ (h.hQ t).congr_deriv (by ring)⟩

/-- Exchanging `Q` and `R`. -/
theorem free_swap_qr {lam mu nu : ℝ} {P Q R : ℝ → ℝ} (h : Free lam mu nu P Q R) :
    Free mu lam nu P R Q :=
  ⟨fun t ↦ (h.hQ t).congr_deriv (by ring), fun t ↦ (h.hP t).congr_deriv (by ring),
    fun t ↦ (h.hR t).congr_deriv (by ring)⟩

/-- Exchanging `P` and `Q`. -/
theorem free_swap_pq {lam mu nu : ℝ} {P Q R : ℝ → ℝ} (h : Free lam mu nu P Q R) :
    Free nu mu lam Q P R :=
  ⟨fun t ↦ (h.hR t).congr_deriv (by ring), fun t ↦ (h.hQ t).congr_deriv (by ring),
    fun t ↦ (h.hP t).congr_deriv (by ring)⟩

/-- Exchanging `P` and `R`. -/
theorem free_swap_pr {lam mu nu : ℝ} {P Q R : ℝ → ℝ} (h : Free lam mu nu P Q R) :
    Free lam nu mu R Q P :=
  ⟨fun t ↦ (h.hP t).congr_deriv (by ring), fun t ↦ (h.hR t).congr_deriv (by ring),
    fun t ↦ (h.hQ t).congr_deriv (by ring)⟩

/-- The first case: `λ`, `μ` positive, `ν = −n` negative, `μQQ < λRR` and `R > 0` at the beginning.
Then `(√λ P, √n Q)` turns with the speed `√(λn) R`, which stays above a positive bound. -/
theorem returns_of_r_pos {lam mu n : ℝ} (hl : 0 < lam) (hm : 0 < mu) (hn : 0 < n)
    {P Q R : ℝ → ℝ} (h : Free lam mu (-n) P Q R) (hk : mu * Q 0 ^ 2 < lam * R 0 ^ 2)
    (hR : 0 < R 0) : ∃ T, 0 < T ∧ P T = P 0 ∧ Q T = Q 0 ∧ R T = R 0 := by
  set k := lam * R 0 ^ 2 - mu * Q 0 ^ 2 with hk_def
  have hk0 : 0 < k := by linarith
  have hsq : ∀ t, k / lam ≤ R t ^ 2 := fun t ↦ by
    have := (free_integrals h t).2.2
    rw [div_le_iff₀ hl]; nlinarith [mul_nonneg hm.le (sq_nonneg (Q t))]
  have hkl : 0 < k / lam := div_pos hk0 hl
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun t ↦ (h.hR t).continuousAt
  have hpos : ∀ t, 0 < R t := by
    intro t
    by_contra hneg
    replace hneg := not_lt.1 hneg
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := t) hRc.continuousOn
      (Set.mem_uIcc.2 (Or.inr ⟨hneg, hR.le⟩))
    have := hsq x
    rw [hx] at this
    linarith
  set c := √(k / lam)
  have hc : 0 < c := Real.sqrt_pos.2 hkl
  have hRge : ∀ t, c ≤ R t := fun t ↦ by
    have := Real.sqrt_le_sqrt (hsq t)
    rwa [Real.sqrt_sq (hpos t).le] at this
  have hsl := Real.mul_self_sqrt hl.le
  have hsn := Real.mul_self_sqrt hn.le
  have hl' := Real.sqrt_pos.2 hl
  have hn' := Real.sqrt_pos.2 hn
  obtain ⟨T, hT, hu, hv⟩ := rotation_returns (fun t ↦ √lam * P t) (fun t ↦ √n * Q t)
    (fun t ↦ √lam * √n * R t) (√lam * √n * c) (by positivity)
    (fun t ↦ ((h.hP t).const_mul √lam).congr_deriv
      (by linear_combination (-(√lam * Q t * R t)) * hsn))
    (fun t ↦ ((h.hQ t).const_mul √n).congr_deriv
      (by linear_combination (√n * P t * R t) * hsl))
    (continuous_const.mul hRc) (fun t ↦ mul_le_mul_of_nonneg_left (hRge t) (by positivity))
  have hP := mul_left_cancel₀ hl'.ne' hu
  have hQ := mul_left_cancel₀ hn'.ne' hv
  refine ⟨T, hT, hP, hQ, ?_⟩
  have i := (free_integrals h T).2.1
  rw [hP] at i
  have : n * R T ^ 2 = n * R 0 ^ 2 := by linarith
  exact (pow_left_inj₀ (hpos T).le hR.le two_ne_zero).1 (mul_left_cancel₀ hn.ne' this)

/-- With `λ`, `μ` positive and `ν = −n` negative, off `λRR = μQQ` the motion comes back to its
beginning and is periodic. -/
theorem periodic_core {lam mu n : ℝ} (hl : 0 < lam) (hm : 0 < mu) (hn : 0 < n)
    {P Q R : ℝ → ℝ} (h : Free lam mu (-n) P Q R) (hk : lam * R 0 ^ 2 ≠ mu * Q 0 ^ 2) :
    Periodic3 P Q R := by
  have ret : ∃ T, 0 < T ∧ P T = P 0 ∧ Q T = Q 0 ∧ R T = R 0 := by
    rcases hk.lt_or_gt with hk | hk
    · have h' := free_swap_qr h
      rcases (show Q 0 ≠ 0 from fun e ↦ by rw [e] at hk; nlinarith [sq_nonneg (R 0)]).lt_or_gt
        with hQ | hQ
      · obtain ⟨T, hT, e1, e2, e3⟩ := returns_of_r_pos hm hl hn (free_flip h')
          (by simp only [neg_sq]; exact hk) (by simpa using hQ)
        exact ⟨T, hT, e1, neg_inj.1 e3, neg_inj.1 e2⟩
      · obtain ⟨T, hT, e1, e2, e3⟩ := returns_of_r_pos hm hl hn h' hk hQ
        exact ⟨T, hT, e1, e3, e2⟩
    · rcases (show R 0 ≠ 0 from fun e ↦ by rw [e] at hk; nlinarith [sq_nonneg (Q 0)]).lt_or_gt
        with hR | hR
      · obtain ⟨T, hT, e1, e2, e3⟩ := returns_of_r_pos hl hm hn (free_flip h)
          (by simp only [neg_sq]; exact hk) (by simpa using hR)
        exact ⟨T, hT, e1, neg_inj.1 e2, neg_inj.1 e3⟩
      · exact returns_of_r_pos hl hm hn h hk hR
  obtain ⟨T, hT, e⟩ := ret
  set c₁ := n * Q 0 ^ 2 + lam * P 0 ^ 2
  set c₂ := n * R 0 ^ 2 + mu * P 0 ^ 2
  have h₁ : 0 ≤ c₁ := by positivity
  have h₂ : 0 ≤ c₂ := by positivity
  have hs : 0 ≤ c₁ / lam := by positivity
  have hs₁ : 0 ≤ c₁ / n := by positivity
  have hs₂ : 0 ≤ c₂ / n := by positivity
  refine free_periodic_of_return h (√(c₁ / lam + c₁ / n + c₂ / n)) (fun t ↦ ?_) T hT e
  obtain ⟨i₁, i₂, -⟩ := free_integrals h t
  have a₁ : P t ^ 2 ≤ c₁ / lam := by
    rw [le_div_iff₀ hl]; nlinarith [sq_nonneg (Q t)]
  have a₂ : Q t ^ 2 ≤ c₁ / n := by
    rw [le_div_iff₀ hn]; nlinarith [sq_nonneg (P t)]
  have a₃ : R t ^ 2 ≤ c₂ / n := by
    rw [le_div_iff₀ hn]; nlinarith [sq_nonneg (P t)]
  exact ⟨Real.abs_le_sqrt (by linarith), Real.abs_le_sqrt (by linarith),
    Real.abs_le_sqrt (by linarith)⟩

/-- Two of `λ`, `μ`, `ν` positive and one negative. -/
theorem periodic_two_pos {lam mu nu : ℝ}
    (hs : (0 < lam ∧ 0 < mu ∧ nu < 0) ∨ (lam < 0 ∧ 0 < mu ∧ 0 < nu) ∨
      (0 < lam ∧ mu < 0 ∧ 0 < nu))
    {P Q R : ℝ → ℝ} (h : Free lam mu nu P Q R)
    (h0 : ¬ (nu * Q 0 ^ 2 = lam * P 0 ^ 2 ∨ nu * R 0 ^ 2 = mu * P 0 ^ 2 ∨
      lam * R 0 ^ 2 = mu * Q 0 ^ 2)) : Periodic3 P Q R := by
  rcases hs with ⟨hl, hm, hn⟩ | ⟨hl, hm, hn⟩ | ⟨hl, hm, hn⟩
  · have h' : Free lam mu (-(-nu)) P Q R := by rwa [neg_neg]
    exact periodic_core hl hm (neg_pos.2 hn) h' fun e ↦ h0 (Or.inr (Or.inr e))
  · have h' : Free nu mu (-(-lam)) Q P R := by rw [neg_neg]; exact free_swap_pq h
    obtain ⟨T, hT, e⟩ := periodic_core hn hm (neg_pos.2 hl) h' fun e ↦ h0 (Or.inr (Or.inl e))
    exact ⟨T, hT, fun t ↦ ⟨(e t).2.1, (e t).1, (e t).2.2⟩⟩
  · have h' : Free lam nu (-(-mu)) R Q P := by rw [neg_neg]; exact free_swap_pr h
    obtain ⟨T, hT, e⟩ := periodic_core hl hn (neg_pos.2 hm) h' fun e ↦ h0 (Or.inl e.symm)
    exact ⟨T, hT, fun t ↦ ⟨(e t).2.2, (e t).2.1, (e t).1⟩⟩

/-- **§§ 45–49, pp. 214–217**: the converse of `exceptional`. Let `λ`, `μ`, `ν` be different from
zero and not all of the same sign, as § 46 says they are for three unequal moments. If at the
beginning none of `νQQ = λPP`, `νRR = μPP`, `λRR = μQQ` holds, the motion is periodic: there is
a time `T > 0` after which `P`, `Q`, `R` take again the same values, and so on without end. -/
@[euler "E336, 217"]
theorem periodic_motion (lam mu nu : ℝ) (hl : lam ≠ 0) (hm : mu ≠ 0) (hn : nu ≠ 0)
    (hs : ¬ (0 < lam ∧ 0 < mu ∧ 0 < nu)) (hs' : ¬ (lam < 0 ∧ mu < 0 ∧ nu < 0))
    (P Q R : ℝ → ℝ) (h : Free lam mu nu P Q R)
    (h0 : ¬ (nu * Q 0 ^ 2 = lam * P 0 ^ 2 ∨ nu * R 0 ^ 2 = mu * P 0 ^ 2 ∨
      lam * R 0 ^ 2 = mu * Q 0 ^ 2)) :
    ∃ T, 0 < T ∧ ∀ t, P (t + T) = P t ∧ Q (t + T) = Q t ∧ R (t + T) = R t := by
  have hneg : ¬ ((0 < -lam ∧ 0 < -mu ∧ -nu < 0) ∨ (-lam < 0 ∧ 0 < -mu ∧ 0 < -nu) ∨
      (0 < -lam ∧ -mu < 0 ∧ 0 < -nu)) → Periodic3 P Q R := by
    intro hc
    rcases hl.lt_or_gt with a | a <;> rcases hm.lt_or_gt with b | b <;>
      rcases hn.lt_or_gt with c | c
    · exact absurd ⟨a, b, c⟩ hs'
    · exact absurd (Or.inl ⟨neg_pos.2 a, neg_pos.2 b, neg_lt_zero.2 c⟩) hc
    · exact absurd (Or.inr (Or.inr ⟨neg_pos.2 a, neg_lt_zero.2 b, neg_pos.2 c⟩)) hc
    · exact periodic_two_pos (Or.inr (Or.inl ⟨a, b, c⟩)) h h0
    · exact absurd (Or.inr (Or.inl ⟨neg_lt_zero.2 a, neg_pos.2 b, neg_pos.2 c⟩)) hc
    · exact periodic_two_pos (Or.inr (Or.inr ⟨a, b, c⟩)) h h0
    · exact periodic_two_pos (Or.inl ⟨a, b, c⟩) h h0
    · exact absurd ⟨a, b, c⟩ hs
  by_cases hc : (0 < -lam ∧ 0 < -mu ∧ -nu < 0) ∨ (-lam < 0 ∧ 0 < -mu ∧ 0 < -nu) ∨
      (0 < -lam ∧ -mu < 0 ∧ 0 < -nu)
  · have h0' : ¬ ((-nu) * Q 0 ^ 2 = (-lam) * (-P 0) ^ 2 ∨ (-nu) * R 0 ^ 2 = (-mu) * (-P 0) ^ 2 ∨
        (-lam) * R 0 ^ 2 = (-mu) * Q 0 ^ 2) := by
      simpa only [neg_sq, neg_mul, neg_inj] using h0
    obtain ⟨T, hT, e⟩ := periodic_two_pos hc (free_neg h) h0'
    exact ⟨T, hT, fun t ↦ ⟨neg_inj.1 (e t).1, (e t).2⟩⟩
  · exact hneg hc

/-- **§§ 45–46, pp. 214–216**: with `ff`, `gg`, `hh` positive and unequal, and
`μ = (gg − hh)/(gg + hh)`, `ν = (hh − ff)/(hh + ff)`, `λ = (ff − gg)/(ff + gg)`, the three letters
are not all of one sign, and every motion that does not begin on one of the three equations of
§ 49 is periodic. Here `f`, `g`, `h` stand for `ff`, `gg`, `hh`. -/
@[euler "E336, 216"]
theorem periodic_moments (f g h : ℝ) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hfg : f ≠ g)
    (hgh : g ≠ h) (hhf : h ≠ f) (P Q R : ℝ → ℝ)
    (H : Free ((f - g) / (f + g)) ((g - h) / (g + h)) ((h - f) / (h + f)) P Q R)
    (h0 : ¬ ((h - f) / (h + f) * Q 0 ^ 2 = (f - g) / (f + g) * P 0 ^ 2 ∨
      (h - f) / (h + f) * R 0 ^ 2 = (g - h) / (g + h) * P 0 ^ 2 ∨
      (f - g) / (f + g) * R 0 ^ 2 = (g - h) / (g + h) * Q 0 ^ 2)) :
    ∃ T, 0 < T ∧ ∀ t, P (t + T) = P t ∧ Q (t + T) = Q t ∧ R (t + T) = R t := by
  have p : ∀ x y : ℝ, 0 < x → 0 < y → (0 < (x - y) / (x + y) ↔ y < x) := fun x y hx hy ↦ by
    rw [div_pos_iff_of_pos_right (by linarith), sub_pos]
  have n : ∀ x y : ℝ, 0 < x → 0 < y → ((x - y) / (x + y) < 0 ↔ x < y) := fun x y hx hy ↦ by
    rw [div_neg_iff, sub_neg, sub_pos]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact h
    · intro h
      exact Or.inr ⟨h, by linarith⟩
  refine periodic_motion _ _ _ (div_ne_zero (sub_ne_zero.2 hfg) (by positivity))
    (div_ne_zero (sub_ne_zero.2 hgh) (by positivity)) (div_ne_zero (sub_ne_zero.2 hhf)
    (by positivity)) ?_ ?_ P Q R H h0
  · rw [p f g hf hg, p g h hg hh, p h f hh hf]
    rintro ⟨a, b, c⟩
    linarith
  · rw [n f g hf hg, n g h hg hh, n h f hh hf]
    rintro ⟨a, b, c⟩
    linarith

/-- The example of `example_never_settles`, `ff : gg : hh = 3 : 2 : 1` and the beginning `P = 0,3`,
`Q = 1`, `R = 0,4`: the motion is periodic. -/
@[euler "E336, 217"]
theorem example_periodic (P Q R : ℝ → ℝ) (h : Free (1 / 5) (1 / 3) (-1 / 2) P Q R)
    (h1 : P 0 = 0.3) (h2 : Q 0 = 1) (h3 : R 0 = 0.4) :
    ∃ T, 0 < T ∧ ∀ t, P (t + T) = P t ∧ Q (t + T) = Q t ∧ R (t + T) = R t :=
  periodic_motion _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    P Q R h
    (by rw [h1, h2, h3]; norm_num)

end Euler.E336
