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


**The second integral (§§ 57–58, p. 226).** For axes that are not the principal ones the integral
lacks `−(llP + mmQ)² − (llR + nnQ)² − (mmR + nnP)²`. With these squares it is constant (`page_226`),
and as printed it is not (`page_226_false`).

**Limits.** That the motion is then periodic is not proved.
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

end Euler.E336
