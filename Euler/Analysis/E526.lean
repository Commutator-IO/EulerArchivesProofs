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
# Euler, E526: elastic rods and rings (§ 52, p. 154; § 54, p. 160)

Leonhard Euler, « Investigatio motuum, quibus laminae et virgae elasticae contremiscunt », Acta
academiae scientiarum imperialis Petropolitanae 1779: I (1782), pp. 103–161.

**What the pages state.** For a rod held at a third point, at the part `λ` of its length, the angle
`ω` must make an expression vanish (p. 154). When `λ` is very small Euler finds that there is no
motion. For an elastic ring he asks only that the displacement return to `0` after a circuit, and
finds `sin(s/f)` for every length `iπf` (p. 160).

**What this file proves.** As `λ` tends to `0` the expression of p. 154 tends to `0` whatever `ω` is
(`page_154`): its last term tends to `2(1 − e^(2ω))` and cannot be left out, and so nothing is
excluded. After a circuit of the length `iπf` the slope of `sin(s/f)` returns to its value only when
`i` is even (`page_160`).

**Limits.** The equation `tan ω = tanh ω` of the limiting rod is not derived.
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

end Euler.E526
