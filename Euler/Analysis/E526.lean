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
# Euler, E526: elastic rods and rings (§§ 23–24, 39, 52, 54; pp. 127–160)

Leonhard Euler, « Investigatio motuum, quibus laminae et virgae elasticae contremiscunt », Acta
academiae scientiarum imperialis Petropolitanae 1779: I (1782), pp. 103–161.

**What the pages state.** A rod free at one end and simply fixed at the other (case II, § 23,
p. 127) vibrates only for the angles `ω = a/f` with `tang.ω = (e^ω − e^(-ω))/(e^ω + e^(-ω))`; the
same equation comes from a rod simply fixed at one end and firmly fixed into a wall at the other
(case V, § 39, p. 144). Apart from `ω = 0` it has no root in the first quadrant nor in any even one;
the first root lies a little below `5π/4`, with `ω = 5π/4 − φ` and `tang.φ = e^(-2ω)`, about
`1/2576` (§ 24, p. 129). For a rod held at a third point, at the part `λ` of its length, the angle
`ω` must make an expression vanish (p. 154). When `λ` is very small Euler finds that there is no
motion. For an elastic ring he asks only that the displacement return to `0` after a circuit, and
finds `sin(s/f)` for every length `iπf` (p. 160).

**What this file proves.** The shape `α e^(s/f) + β e^(-s/f) + γ sin(s/f) + δ cos(s/f)` (`shape`)
satisfies `d⁴y/ds⁴ = y/f⁴` (`shape_fourth_deriv`). With the end conditions of case II (`section_23`)
and of case V (`section_39`), taken on the true derivatives, constants `α, β, γ, δ` not all `0`
exist exactly when `sin ω (e^ω + e^(-ω)) = cos ω (e^ω − e^(-ω))`, which is Euler's
`tang.ω = (e^ω − e^(-ω))/(e^ω + e^(-ω))` and forces `cos ω ≠ 0` (`frequency_iff_tan`); in case II
the vibration is Euler's `α = 1`, `β = −e^(2ω)`, `γ = 1 + e^(2ω)`, `δ = 1 − e^(2ω)` (his
`α/β = −e^(-ω)` on p. 128 is a slip for `−e^(-2ω)`). The values of `sin ω` and `cos ω` Euler draws
from the equation, `±(e^ω ∓ e^(-ω))/√(2(e^(2ω) + e^(-2ω)))` with one sign, follow
(`section_23_sin_cos`). There is no root in `(0, π]` (`section_23_no_root`) nor in an even quadrant
(`section_23_no_root_even`); there is one in `(π, 5π/4)` (`section_24_root`), and for `ω = 5π/4 − φ`
the equation is `tang.φ = e^(-2ω)` (`section_24`); `e^(5π/2)` is `2576` to within `1`
(`section_24_value`). As `λ` tends to `0` the expression of p. 154 tends to `0` whatever `ω` is
(`page_154`): its last term tends to `2(1 − e^(2ω))` and cannot be left out, and so nothing is
excluded. After a circuit of the length `iπf` the slope of `sin(s/f)` returns to its value only when
`i` is even (`page_160`).

**Limits.** Only the equation of cases II and V is derived; the equations of cases I, III, IV and VI
and the sounds of § 26 are not treated. The roots beyond the first (near `9π/4, 13π/4, …`) are not
located, and the bound `φ < 1'` on the first is not proved: `section_24_value` estimates `e^(5π/2)`,
with `φ` left out of the exponent as Euler does.
-/

open Real Filter Topology

namespace Euler.E526

/-- The right side of the last equation of p. 154. -/
noncomputable def expression (ω l : ℝ) : ℝ :=
  2 - 2 * exp (2 * ω) - (exp (l * ω) - exp (ω * (2 - l))) * (exp (l * ω) - exp (-l * ω)) *
    (sin ω / (sin (l * ω) * sin ((1 - l) * ω)))

/-- **p. 154**: the expression tends to `0` with `λ`, for every `ω` with `sin ω ≠ 0`. -/
@[euler "E526, 154"]
theorem page_154 {ω : ℝ} (hω : sin ω ≠ 0) : Tendsto (expression ω) (𝓝[≠] 0) (𝓝 0) := by
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have lin : HasDerivAt (fun l : ℝ ↦ l * ω) ω 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const ω
  have d1 : Tendsto (fun l ↦ (exp (l * ω) - exp (-l * ω)) / l) (𝓝[≠] 0) (𝓝 (2 * ω)) := by
    have h : HasDerivAt (fun l ↦ exp (l * ω) - exp (-l * ω)) (2 * ω) 0 := by
      have h2 : HasDerivAt (fun l : ℝ ↦ -l * ω) (-ω) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const ω
      exact (lin.exp.sub h2.exp).congr_deriv (by simp; ring)
    have := h.tendsto_slope_zero
    simpa [div_eq_inv_mul] using this
  have d2 : Tendsto (fun l ↦ sin (l * ω) / l) (𝓝[≠] 0) (𝓝 ω) := by
    have h : HasDerivAt (fun l ↦ sin (l * ω)) ω 0 := lin.sin.congr_deriv (by simp)
    have := h.tendsto_slope_zero
    simpa [div_eq_inv_mul] using this
  have c1 : Tendsto (fun l ↦ exp (l * ω) - exp (ω * (2 - l))) (𝓝[≠] 0) (𝓝 (1 - exp (2 * ω))) := by
    have : Continuous fun l : ℝ ↦ exp (l * ω) - exp (ω * (2 - l)) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [mul_comm] using h
  have c2 : Tendsto (fun l ↦ sin ((1 - l) * ω)) (𝓝[≠] 0) (𝓝 (sin ω)) := by
    have : Continuous fun l : ℝ ↦ sin ((1 - l) * ω) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h
  have t := (tendsto_const_nhds (x := 2 - 2 * exp (2 * ω)) (f := 𝓝[≠] (0 : ℝ))).sub
    ((c1.mul (d1.div d2 hω0)).mul ((tendsto_const_nhds (x := sin ω)).div c2 hω))
  have e : 2 - 2 * exp (2 * ω) - (1 - exp (2 * ω)) * (2 * ω / ω) * (sin ω / sin ω) = 0 := by
    field_simp
    ring
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl0 : l ≠ 0 := hl
  have r : (exp (l * ω) - exp (-l * ω)) / l / (sin (l * ω) / l) =
      (exp (l * ω) - exp (-l * ω)) / sin (l * ω) := div_div_div_cancel_right₀ hl0 _ _
  simp only [expression, Pi.div_apply, r]
  ring

/-- **§ 54, p. 160**: `y = sin(s/f)` on a ring of the length `iπf`. The displacement returns to `0`
for every `i`, the slope to its first value only for an even `i`. -/
@[euler "E526, 160"]
theorem page_160 {f : ℝ} (hf : f ≠ 0) (i : ℕ) :
    sin (i * π * f / f) = sin (0 / f) ∧
    (deriv (fun s ↦ sin (s / f)) (i * π * f) = deriv (fun s ↦ sin (s / f)) 0 ↔ Even i) := by
  have d : ∀ s, deriv (fun s ↦ sin (s / f)) s = cos (s / f) * (1 / f) := fun s ↦
    (((hasDerivAt_id s).div_const f).sin).deriv
  rw [d, d, mul_div_cancel_right₀ _ hf]
  refine ⟨by simp, ?_⟩
  rw [mul_left_inj' (by positivity), zero_div, cos_zero, cos_nat_mul_pi]
  constructor
  · intro h
    by_contra h1
    rw [(Nat.not_even_iff_odd.1 h1).neg_one_pow] at h
    norm_num at h
  · exact fun h ↦ h.neg_one_pow

/-- The shape of the rod at a given time (§ 9, p. 113), with the four constants `α, β, γ, δ` and
the length `f`: `α e^(s/f) + β e^(-s/f) + γ sin(s/f) + δ cos(s/f)`. -/
noncomputable def shape (α β γ δ f s : ℝ) : ℝ :=
  α * exp (s / f) + β * exp (-s / f) + γ * sin (s / f) + δ * cos (s / f)

/-- The derivative of the shape (§ 11, p. 115): the constants become
`α/f, −β/f, −δ/f, γ/f`. -/
theorem hasDerivAt_shape (α β γ δ f s : ℝ) :
    HasDerivAt (shape α β γ δ f) (shape (α / f) (-β / f) (-δ / f) (γ / f) f s) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / f) (1 / f) s := (hasDerivAt_id s).div_const f
  have h2 : HasDerivAt (fun s : ℝ ↦ -s / f) (-1 / f) s := (hasDerivAt_id s).neg.div_const f
  have := (((h1.exp.const_mul α).add (h2.exp.const_mul β)).add (h1.sin.const_mul γ)).add
    (h1.cos.const_mul δ)
  refine this.congr_deriv ?_
  simp only [shape]
  ring

/-- The derivative of the shape, as a function. -/
theorem deriv_shape (α β γ δ f : ℝ) :
    deriv (shape α β γ δ f) = shape (α / f) (-β / f) (-δ / f) (γ / f) f :=
  funext fun s ↦ (hasDerivAt_shape α β γ δ f s).deriv

/-- **§ 11, p. 115**: the shape satisfies `d⁴y/ds⁴ = y / f⁴`, the equation of § 9. -/
@[euler "E526, 115"]
theorem shape_fourth_deriv (α β γ δ f : ℝ) :
    deriv^[4] (shape α β γ δ f) = fun s ↦ shape α β γ δ f s / f ^ 4 := by
  funext s
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, deriv_shape, shape]
  ring

/-- The shape at the end `E`, `s = 0`. -/
theorem shape_zero (α β γ δ f : ℝ) : shape α β γ δ f 0 = α + β + δ := by
  simp [shape]

/-- Euler's frequency equation `tang.ω = (e^ω − e^(-ω))/(e^ω + e^(-ω))`, cleared of its
denominators: `sin ω (e^ω + e^(-ω)) = cos ω (e^ω − e^(-ω))`. It forces `cos ω ≠ 0`. -/
theorem frequency_iff_tan (ω : ℝ) :
    sin ω * (exp ω + exp (-ω)) = cos ω * (exp ω - exp (-ω)) ↔
      cos ω ≠ 0 ∧ tan ω = (exp ω - exp (-ω)) / (exp ω + exp (-ω)) := by
  have hp : 0 < exp ω + exp (-ω) := by positivity
  constructor
  · intro h
    have hc : cos ω ≠ 0 := by
      intro hc
      rw [hc, zero_mul] at h
      have hs : sin ω = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hp.ne'
      have := sin_sq_add_cos_sq ω
      rw [hs, hc] at this
      norm_num at this
    refine ⟨hc, ?_⟩
    rw [tan_eq_sin_div_cos, div_eq_div_iff hc hp.ne']
    linarith
  · rintro ⟨hc, h⟩
    rw [tan_eq_sin_div_cos, div_eq_div_iff hc hp.ne'] at h
    linarith

/-- **§ 23, p. 127** (case II): a rod free at `E` (`s = 0`: `d²y/ds² = 0`, `d³y/ds³ = 0`) and
simply fixed at `F` (`s = a`: `y = 0`, `d²y/ds² = 0`) can vibrate, with constants `α, β, γ, δ`
not all `0`, exactly when `ω = a/f` satisfies `sin ω (e^ω + e^(-ω)) = cos ω (e^ω − e^(-ω))`, that
is `tang.ω = (e^ω − e^(-ω))/(e^ω + e^(-ω))` (`frequency_iff_tan`). The vibration is then Euler's
`α = 1`, `β = -e^(2ω)`, `γ = 1 + e^(2ω)`, `δ = 1 - e^(2ω)`, up to a factor. -/
@[euler "E526, 127"]
theorem section_23 {a f : ℝ} (hf : f ≠ 0) :
    (∃ α β γ δ : ℝ, ¬(α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0) ∧
      deriv^[2] (shape α β γ δ f) 0 = 0 ∧ deriv^[3] (shape α β γ δ f) 0 = 0 ∧
      shape α β γ δ f a = 0 ∧ deriv^[2] (shape α β γ δ f) a = 0) ↔
      sin (a / f) * (exp (a / f) + exp (-(a / f))) =
        cos (a / f) * (exp (a / f) - exp (-(a / f))) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, deriv_shape, shape_zero]
  set ω := a / f with hω
  have e1 : exp ω * exp (-ω) = 1 := by rw [← exp_add]; simp
  constructor
  · rintro ⟨α, β, γ, δ, hne, h0, h1, h2, h3⟩
    simp only [shape, ← hω, neg_div, neg_neg] at h0 h1 h2 h3
    field_simp at h0 h1 h2 h3
    have hγ : γ = α - β := by linarith
    have hδ : δ = α + β := by linarith
    have hb : α * exp ω + β * exp (-ω) = 0 := by linarith
    have hc : γ * sin ω + δ * cos ω = 0 := by linarith
    subst hγ hδ
    have hβ : β = -α * exp ω * exp ω := by
      have := congrArg (· * exp ω) hb
      simp only [zero_mul] at this
      linear_combination this - β * e1
    have hα : α ≠ 0 := by
      rintro rfl
      apply hne
      simp_all
    have key : α * exp ω * (sin ω * (exp ω + exp (-ω)) - cos ω * (exp ω - exp (-ω))) = 0 := by
      rw [hβ] at hc
      linear_combination hc + (α * sin ω + α * cos ω) * e1
    have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero hα (exp_pos ω).ne')
    linarith
  · intro h
    refine ⟨1, -exp ω * exp ω, 1 + exp ω * exp ω, 1 - exp ω * exp ω, by simp, ?_⟩
    simp only [shape, ← hω, neg_div, neg_neg]
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linear_combination exp ω * h - (exp ω + sin ω + cos ω) * e1
    · linear_combination (-exp ω * h + (sin ω + cos ω - exp ω) * e1) / (f * f)

/-- **§ 39, p. 144** (case V): a rod simply fixed at `E` (`s = 0`: `y = 0`, `d²y/ds² = 0`) and
firmly fixed into a wall at `F` (`s = a`: `y = 0`, `dy/ds = 0`) can vibrate, with constants
`α, β, γ, δ` not all `0`, exactly when `ω = a/f` satisfies the equation of case II,
`sin ω (e^ω + e^(-ω)) = cos ω (e^ω − e^(-ω))`. -/
@[euler "E526, 144"]
theorem section_39 {a f : ℝ} (hf : f ≠ 0) :
    (∃ α β γ δ : ℝ, ¬(α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0) ∧
      shape α β γ δ f 0 = 0 ∧ deriv^[2] (shape α β γ δ f) 0 = 0 ∧
      shape α β γ δ f a = 0 ∧ deriv (shape α β γ δ f) a = 0) ↔
      sin (a / f) * (exp (a / f) + exp (-(a / f))) =
        cos (a / f) * (exp (a / f) - exp (-(a / f))) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, deriv_shape, shape_zero]
  set ω := a / f with hω
  constructor
  · rintro ⟨α, β, γ, δ, hne, h0, h1, h2, h3⟩
    simp only [shape, ← hω, neg_div, neg_neg] at h1 h2 h3
    field_simp at h1 h2 h3
    have hδ : δ = 0 := by linarith
    have hβ : β = -α := by linarith
    subst hδ hβ
    have E1 : α * (exp ω - exp (-ω)) + γ * sin ω = 0 := by linarith
    have E2 : α * (exp ω + exp (-ω)) + γ * cos ω = 0 := by linarith
    by_contra hD
    have hD' : sin ω * (exp ω + exp (-ω)) - cos ω * (exp ω - exp (-ω)) ≠ 0 := sub_ne_zero.2 hD
    have hα : α * (sin ω * (exp ω + exp (-ω)) - cos ω * (exp ω - exp (-ω))) = 0 := by
      linear_combination sin ω * E2 - cos ω * E1
    have hγ : γ * (sin ω * (exp ω + exp (-ω)) - cos ω * (exp ω - exp (-ω))) = 0 := by
      linear_combination (exp ω + exp (-ω)) * E1 - (exp ω - exp (-ω)) * E2
    have ha := (mul_eq_zero.1 hα).resolve_right hD'
    have hg := (mul_eq_zero.1 hγ).resolve_right hD'
    exact hne ⟨ha, by simp [ha], hg, rfl⟩
  · intro h
    have hp : 0 < exp ω + exp (-ω) := by positivity
    refine ⟨-cos ω, cos ω, exp ω + exp (-ω), 0, fun h' ↦ hp.ne' h'.2.2.1, ?_⟩
    simp only [shape, ← hω, neg_div, neg_neg]
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linear_combination h
    · ring

/-- **§ 23, p. 127**: from the equation Euler takes either
`sin ω = (e^ω − e^(-ω))/√(2(e^(2ω) + e^(-2ω)))` and `cos ω = (e^ω + e^(-ω))/√(2(e^(2ω) + e^(-2ω)))`,
or both values with the sign `−`. -/
@[euler "E526, 127"]
theorem section_23_sin_cos {ω : ℝ}
    (h : sin ω * (exp ω + exp (-ω)) = cos ω * (exp ω - exp (-ω))) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      sin ω = ε * (exp ω - exp (-ω)) / √(2 * (exp (2 * ω) + exp (-(2 * ω)))) ∧
      cos ω = ε * (exp ω + exp (-ω)) / √(2 * (exp (2 * ω) + exp (-(2 * ω)))) := by
  set u := exp ω - exp (-ω)
  set v := exp ω + exp (-ω)
  have hv : 0 < v := by positivity
  have hR : 2 * (exp (2 * ω) + exp (-(2 * ω))) = u ^ 2 + v ^ 2 := by
    have e1 : exp ω * exp (-ω) = 1 := by rw [← exp_add]; simp
    have e2 : exp (2 * ω) = exp ω ^ 2 := by rw [sq, ← exp_add]; ring_nf
    have e3 : exp (-(2 * ω)) = exp (-ω) ^ 2 := by rw [sq, ← exp_add]; ring_nf
    rw [e2, e3]
    simp only [u, v]
    ring
  rw [hR]
  have hR0 : 0 < √(u ^ 2 + v ^ 2) := by positivity
  have hsq : √(u ^ 2 + v ^ 2) ^ 2 = u ^ 2 + v ^ 2 := sq_sqrt (by positivity)
  have hs : sin ω = cos ω * u / v := by field_simp; linarith
  have hc2 : (cos ω * √(u ^ 2 + v ^ 2)) ^ 2 = v ^ 2 := by
    have := sin_sq_add_cos_sq ω
    rw [hs] at this
    field_simp at this
    rw [mul_pow, hsq]
    linear_combination this
  have hf : (cos ω * √(u ^ 2 + v ^ 2) - v) * (cos ω * √(u ^ 2 + v ^ 2) + v) = 0 := by
    linear_combination hc2
  rcases mul_eq_zero.1 hf with hc | hc
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [hs]; field_simp; linear_combination u * hc
    · field_simp; linear_combination hc
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · rw [hs]; field_simp; linear_combination u * hc
    · field_simp; linear_combination hc

/-- **§ 24, p. 129**: near `225°` Euler writes `ω = π + ½ϱ − φ` (`ϱ` the right angle, so
`ω = 5π/4 − φ`), and the equation becomes `tang.φ = e^(-2ω)`. -/
@[euler "E526, 129"]
theorem section_24 {ω φ : ℝ} (hω : ω = 5 * π / 4 - φ) (hφ : cos φ ≠ 0) :
    sin ω * (exp ω + exp (-ω)) = cos ω * (exp ω - exp (-ω)) ↔ tan φ = exp (-(2 * ω)) := by
  have hs : sin ω = √2 / 2 * (sin φ - cos φ) := by
    rw [hω, show 5 * π / 4 - φ = (π / 4 - φ) + π by ring, sin_add_pi, sin_sub,
      sin_pi_div_four, cos_pi_div_four]
    ring
  have hc : cos ω = -(√2 / 2) * (sin φ + cos φ) := by
    rw [hω, show 5 * π / 4 - φ = (π / 4 - φ) + π by ring, cos_add_pi, cos_sub,
      sin_pi_div_four, cos_pi_div_four]
    ring
  have h2 : (0 : ℝ) < √2 := by positivity
  have e2 : exp (-(2 * ω)) = exp (-ω) / exp ω := by
    rw [← exp_sub]; ring_nf
  rw [hs, hc, tan_eq_sin_div_cos, e2, div_eq_div_iff hφ (exp_pos ω).ne']
  constructor
  · intro h
    have : √2 * (sin φ * exp ω - exp (-ω) * cos φ) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left h2.ne'
    linarith
  · intro h
    linear_combination √2 * h

/-- **§ 24, p. 129**: leaving out the small angle `φ` in the exponent, `tang.φ = 1/e^(5π/2)`, and
Euler finds `tang.φ = 1/2576`: indeed `e^(5π/2)` is `2576` to within `1`. -/
@[euler "E526, 129"]
theorem section_24_value : |exp (5 * π / 2) - 2576| < 1 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have x1 : (7.85398 : ℝ) < 5 * π / 2 := by linarith
  have x2 : 5 * π / 2 < (7.8539825 : ℝ) := by linarith
  have d : ∀ x : ℝ, exp x = exp 1 ^ 7 * exp (x - 7) := fun x ↦ by
    rw [← exp_natCast_mul, ← exp_add]; ring_nf
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  have lo : (2575 : ℝ) < exp (5 * π / 2) := by
    refine lt_of_lt_of_le ?_ (exp_le_exp.2 x1.le)
    have h7 : (2.7182818283 : ℝ) ^ 7 < exp 1 ^ 7 := by gcongr
    have s := sum_le_exp_of_nonneg (x := 7.85398 - 7) (by norm_num) 10
    rw [d]
    generalize exp 1 ^ 7 = E at h7 ⊢
    norm_num [Finset.sum_range_succ, Nat.factorial] at s h7 ⊢
    nlinarith [exp_pos (0.85398 : ℝ)]
  have hi : exp (5 * π / 2) < 2577 := by
    refine lt_of_le_of_lt (exp_le_exp.2 x2.le) ?_
    have h7 : exp 1 ^ 7 < (2.7182818286 : ℝ) ^ 7 := by gcongr
    have h0 : 0 < exp 1 ^ 7 := by positivity
    have s := exp_bound' (x := 7.8539825 - 7) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    rw [d]
    generalize exp 1 ^ 7 = E at h7 h0 ⊢
    norm_num [Finset.sum_range_succ, Nat.factorial] at s h7 ⊢
    nlinarith [exp_pos (0.8539825 : ℝ)]
  rw [abs_lt]
  constructor <;> linarith

/-- **§ 24, p. 129**: in the third quadrant there is a root `ω` of the equation a little below
`π + 45°`: `π < ω < 5π/4`, and the defect `φ = 5π/4 − ω` has `tang.φ = e^(-2ω)`. -/
@[euler "E526, 129"]
theorem section_24_root : ∃ ω ∈ Set.Ioo π (5 * π / 4),
    sin ω * (exp ω + exp (-ω)) = cos ω * (exp ω - exp (-ω)) ∧
      tan (5 * π / 4 - ω) = exp (-(2 * ω)) := by
  let g : ℝ → ℝ := fun ω ↦ sin ω * (exp ω + exp (-ω)) - cos ω * (exp ω - exp (-ω))
  have hpi := pi_pos
  have ga : 0 < g π := by
    simp only [g, sin_pi, cos_pi]
    have : exp (-π) < exp π := exp_lt_exp.2 (by linarith)
    linarith
  have gb : g (5 * π / 4) < 0 := by
    have hs : sin (5 * π / 4) = -(√2 / 2) := by
      rw [show 5 * π / 4 = π / 4 + π by ring, sin_add_pi, sin_pi_div_four]
    have hc : cos (5 * π / 4) = -(√2 / 2) := by
      rw [show 5 * π / 4 = π / 4 + π by ring, cos_add_pi, cos_pi_div_four]
    simp only [g, hs, hc]
    have : 0 < √2 * exp (-(5 * π / 4)) := by positivity
    linarith
  have hcont : ContinuousOn g (Set.Icc π (5 * π / 4)) := by
    apply Continuous.continuousOn
    fun_prop
  obtain ⟨ω, hω, h0⟩ := intermediate_value_Ioo' (by linarith) hcont ⟨gb, ga⟩
  have h : sin ω * (exp ω + exp (-ω)) = cos ω * (exp ω - exp (-ω)) := sub_eq_zero.1 h0
  refine ⟨ω, hω, h, ?_⟩
  have hφ : cos (5 * π / 4 - ω) ≠ 0 := by
    apply (cos_pos_of_mem_Ioo ⟨_, _⟩).ne' <;> linarith [hω.1, hω.2]
  exact (section_24 (by ring) hφ).1 h

/-- **§ 23, p. 129**: apart from `ω = 0`, the equation has no root in the first quadrant; the
derivative `2 sin ω (e^ω − e^(-ω))` of `sin ω (e^ω + e^(-ω)) − cos ω (e^ω − e^(-ω))` shows that
there is none in the second either. -/
@[euler "E526, 129"]
theorem section_23_no_root {ω : ℝ} (h0 : 0 < ω) (hπ : ω ≤ π) :
    cos ω * (exp ω - exp (-ω)) < sin ω * (exp ω + exp (-ω)) := by
  let g : ℝ → ℝ := fun ω ↦ sin ω * (exp ω + exp (-ω)) - cos ω * (exp ω - exp (-ω))
  have hd : ∀ x, HasDerivAt g (2 * sin x * (exp x - exp (-x))) x := fun x ↦ by
    have hn : HasDerivAt (fun x : ℝ ↦ exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have := ((hasDerivAt_sin x).mul ((hasDerivAt_exp x).add hn)).sub
      ((hasDerivAt_cos x).mul ((hasDerivAt_exp x).sub hn))
    exact this.congr_deriv (by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have mono : StrictMonoOn g (Set.Icc 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 π)
    · exact fun x _ ↦ (hd x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have hs := sin_pos_of_pos_of_lt_pi hx.1 hx.2
      have : exp (-x) < exp x := exp_lt_exp.2 (by linarith [hx.1])
      have : 0 < exp x - exp (-x) := by linarith
      positivity
  have := mono ⟨le_refl 0, pi_pos.le⟩ ⟨h0.le, hπ⟩ h0
  simp only [g, sin_zero, cos_zero, neg_zero, sub_self] at this
  linarith

/-- **§ 23, p. 129**: no root `ω > 0` lies in an even quadrant, where `sin ω` and `cos ω` have
opposite signs, since there the tangent is negative and `(e^ω − e^(-ω))/(e^ω + e^(-ω))` is
positive. -/
@[euler "E526, 129"]
theorem section_23_no_root_even {ω : ℝ} (h0 : 0 < ω) (hq : sin ω * cos ω < 0) :
    sin ω * (exp ω + exp (-ω)) ≠ cos ω * (exp ω - exp (-ω)) := by
  intro h
  have : exp (-ω) < exp ω := exp_lt_exp.2 (by linarith)
  have hp : 0 < exp ω + exp (-ω) := by positivity
  have h2 : sin ω * cos ω * (exp ω + exp (-ω)) = cos ω ^ 2 * (exp ω - exp (-ω)) := by
    linear_combination cos ω * h
  have : 0 ≤ cos ω ^ 2 * (exp ω - exp (-ω)) := by
    have : 0 ≤ exp ω - exp (-ω) := by linarith
    positivity
  nlinarith

end Euler.E526
