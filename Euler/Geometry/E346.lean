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
# Euler, E346: arcs of amplitude 360° in a closed curve (§ 23, p. 33)

Leonhard Euler, « De arcubus curvarum aeque amplis eorumque comparatione », Novi Commentarii
academiae scientiarum Petropolitanae 12 (1768), pp. 17–41.

**What the pages state.** The amplitude of an arc is the angle between the normals at its ends.
Question 1 asks for the algebraic curves in which all arcs of amplitude 360° have the same length;
it is plain, Euler says, that all closed curves have this property.

**What this file proves.** They do not. The curve `z = 1 + 2 cos ω` is closed, and its direction
`θ` always turns the same way (`tangent`, `turning`), so that it has no inflexion; but the direction
turns by 720° in one circuit. The arcs from `ω = 0` to `π` and from `π − d` to `π + d`, with
`cos d = 1/4`, both have the amplitude 360°; the first is longer than `2π` and the second shorter
(`section_23`).

For a closed curve without inflexion whose direction turns by 360° in one circuit the statement is
true: all the arcs of amplitude 360° have the length of the whole curve (`section_23_once`).
-/

namespace Euler.E346

open Real intervalIntegral

/-- The abscissa of the curve `z = 1 + 2 cos ω`. -/
@[euler "E346, 33"]
noncomputable def x (ω : ℝ) : ℝ := (1 + 2 * cos ω) * cos ω

/-- The ordinate of the curve `z = 1 + 2 cos ω`. -/
@[euler "E346, 33"]
noncomputable def y (ω : ℝ) : ℝ := (1 + 2 * cos ω) * sin ω

/-- The direction of the tangent, as a continuous function. -/
noncomputable def θ (ω : ℝ) : ℝ := 2 * ω + π / 2 - arctan (sin ω / (2 + cos ω))

/-- The length of the arc from `ω = a` to `ω = b`. -/
noncomputable def length (a b : ℝ) : ℝ := ∫ ω in a..b, √(deriv x ω ^ 2 + deriv y ω ^ 2)

theorem deriv_x (ω : ℝ) : deriv x ω = -sin ω - 4 * sin ω * cos ω := by
  refine (((((hasDerivAt_cos ω).const_mul 2).const_add 1).mul
    (hasDerivAt_cos ω)).congr_deriv ?_).deriv
  ring

theorem deriv_y (ω : ℝ) : deriv y ω = cos ω + 4 * cos ω ^ 2 - 2 := by
  refine (((((hasDerivAt_cos ω).const_mul 2).const_add 1).mul
    (hasDerivAt_sin ω)).congr_deriv ?_).deriv
  linear_combination -2 * sin_sq_add_cos_sq ω

theorem speed (ω : ℝ) : √(deriv x ω ^ 2 + deriv y ω ^ 2) = √(5 + 4 * cos ω) := by
  congr 1
  rw [deriv_x, deriv_y]
  linear_combination (1 + 8 * cos ω + 16 * cos ω ^ 2) * sin_sq_add_cos_sq ω

theorem speed_sq_pos (ω : ℝ) : 0 < 5 + 4 * cos ω := by linarith [neg_one_le_cos ω]

/-- The curve is closed, and `θ` is the direction of its tangent. -/
@[euler "E346, 17, 33"]
theorem tangent (ω : ℝ) : x (ω + 2 * π) = x ω ∧ y (ω + 2 * π) = y ω ∧
    deriv x ω = √(5 + 4 * cos ω) * cos (θ ω) ∧ deriv y ω = √(5 + 4 * cos ω) * sin (θ ω) := by
  have hc : 0 < 2 + cos ω := by linarith [neg_one_le_cos ω]
  have hv := sqrt_pos.2 (speed_sq_pos ω)
  have e : √(1 + (sin ω / (2 + cos ω)) ^ 2) = √(5 + 4 * cos ω) / (2 + cos ω) := by
    rw [← sqrt_sq hc.le, ← sqrt_div' _ (sq_nonneg _), sqrt_sq hc.le]
    congr 1
    field_simp
    linear_combination sin_sq_add_cos_sq ω
  have h1 : √(5 + 4 * cos ω) * cos (arctan (sin ω / (2 + cos ω))) = 2 + cos ω := by
    rw [cos_arctan, e]
    field_simp
  have h2 : √(5 + 4 * cos ω) * sin (arctan (sin ω / (2 + cos ω))) = sin ω := by
    rw [sin_arctan, e]
    field_simp
  have s1 := sin_sq_add_cos_sq ω
  have t1 : θ ω = 2 * ω - arctan (sin ω / (2 + cos ω)) + π / 2 := by rw [θ]; ring
  refine ⟨by rw [x, x, cos_add_two_pi], by rw [y, y, cos_add_two_pi, sin_add_two_pi], ?_, ?_⟩
  · rw [deriv_x, t1, cos_add_pi_div_two, sin_sub, sin_two_mul, cos_two_mul]
    linear_combination 2 * sin ω * cos ω * h1 - (2 * cos ω ^ 2 - 1) * h2
  · rw [deriv_y, t1, sin_add_pi_div_two, cos_sub, sin_two_mul, cos_two_mul]
    linear_combination -(2 * cos ω ^ 2 - 1) * h1 - 2 * sin ω * cos ω * h2 - 2 * cos ω * s1

/-- The direction always turns the same way: the curve has no inflexion. -/
@[euler "E346, 33"]
theorem turning (ω : ℝ) : HasDerivAt θ ((9 + 6 * cos ω) / (5 + 4 * cos ω)) ω ∧
    0 < (9 + 6 * cos ω) / (5 + 4 * cos ω) := by
  have hc : 0 < 2 + cos ω := by linarith [neg_one_le_cos ω]
  have h5 := speed_sq_pos ω
  refine ⟨?_, div_pos (by linarith [neg_one_le_cos ω]) h5⟩
  refine ((((hasDerivAt_id ω).const_mul 2).add_const (π / 2)).sub
    (((hasDerivAt_sin ω).div ((hasDerivAt_cos ω).const_add 2) hc.ne').arctan)).congr_deriv ?_
  have s1 := sin_sq_add_cos_sq ω
  have e : 1 + (sin ω / (2 + cos ω)) ^ 2 = (5 + 4 * cos ω) / (2 + cos ω) ^ 2 := by
    field_simp
    linear_combination s1
  simp only [Pi.div_apply] at *
  rw [e]
  field_simp
  linear_combination -s1

/-- **§ 23** is false: two arcs of this closed curve have the amplitude 360°, and one is longer than
`2π`, the other shorter. -/
@[euler "E346, 33"]
theorem section_23 : θ π - θ 0 = 2 * π ∧ θ (π + arccos (1 / 4)) - θ (π - arccos (1 / 4)) = 2 * π ∧
    2 * π ≤ length 0 π ∧ length (π - arccos (1 / 4)) (π + arccos (1 / 4)) < 2 * π := by
  obtain ⟨d, hd⟩ : ∃ d, d = arccos (1 / 4) := ⟨_, rfl⟩
  rw [← hd]
  have cd : cos d = 1 / 4 := by rw [hd, cos_arccos (by norm_num) (by norm_num)]
  have d0 : 0 ≤ d := hd ▸ arccos_nonneg _
  have dpi : d ≤ π := hd ▸ arccos_le_pi _
  have d2 : d < π / 2 := by rw [hd]; exact arccos_lt_pi_div_two.2 (by norm_num)
  have d4 : π / 4 < d := by
    by_contra! h
    have h1 := cos_le_cos_of_nonneg_of_le_pi d0 (by linarith [pi_pos]) h
    rw [cd, cos_pi_div_four] at h1
    have h2 : (1 : ℝ) ≤ √2 := one_le_sqrt.2 (by norm_num)
    linarith
  have cont : Continuous fun ω ↦ √(5 + 4 * cos ω) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [θ, sin_pi, sin_zero, zero_div, arctan_zero]
    ring
  · have e : arctan (sin d / (2 + -(1 / 4))) = π - 2 * d := by
      rw [← arctan_tan (x := π - 2 * d) (by linarith) (by linarith), tan_eq_sin_div_cos,
        sin_pi_sub, cos_pi_sub, sin_two_mul, cos_two_mul, cd]
      congr 1
      ring
    rw [θ, θ, add_comm π d, sin_add_pi, cos_add_pi, sin_pi_sub, cos_pi_sub, cd, neg_div,
      arctan_neg, e]
    ring
  · have h := integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := π)
      (f := fun ω ↦ 2 + cos ω) pi_pos.le
      ((by fun_prop : Continuous fun ω ↦ 2 + cos ω).intervalIntegrable _ _)
      (cont.intervalIntegrable _ _) fun ω _ ↦ le_sqrt_of_sq_le (by nlinarith [cos_sq_le_one ω])
    rw [length]
    simp_rw [speed]
    refine le_trans (le_of_eq ?_) h
    rw [intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) (continuous_cos.intervalIntegrable _ _)]
    simp [mul_comm]
  · have h := integral_mono_on (μ := MeasureTheory.volume) (a := π - d) (b := π + d)
      (g := fun _ ↦ (2 : ℝ)) (by linarith)
      (cont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun ω hω ↦ ?_
    · rw [length]
      simp_rw [speed]
      refine h.trans_lt ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith
    · have h1 : 1 / 4 ≤ cos (ω - π) := by
        rw [← cd, ← cos_abs (ω - π)]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) dpi
          (abs_le.2 ⟨by linarith [hω.1], by linarith [hω.2]⟩)
      rw [cos_sub_pi] at h1
      exact sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

/-- **p. 33, § 23**, put right: a closed curve, described once while the parameter grows by `T`,
without inflexion (its direction `φ` always turns the same way), whose direction turns by `2π` in
one circuit. Every arc of amplitude `2π` has the length of the whole curve. -/
@[euler "E346, 33"]
theorem section_23_once {X Y φ : ℝ → ℝ} {T a b : ℝ} (hX : Function.Periodic X T)
    (hY : Function.Periodic Y T) (hφ : StrictMono φ) (hT : ∀ ω, φ (ω + T) = φ ω + 2 * π)
    (hab : φ b = φ a + 2 * π) :
    ∫ ω in a..b, √(deriv X ω ^ 2 + deriv Y ω ^ 2) =
      ∫ ω in 0..T, √(deriv X ω ^ 2 + deriv Y ω ^ 2) := by
  have hd : ∀ {Z : ℝ → ℝ}, Function.Periodic Z T → Function.Periodic (deriv Z) T := by
    intro Z hZ ω
    rw [← deriv_comp_add_const, show (fun x ↦ Z (x + T)) = Z from funext hZ]
  have hp : Function.Periodic (fun ω ↦ √(deriv X ω ^ 2 + deriv Y ω ^ 2)) T := fun ω ↦ by
    simp only [hd hX ω, hd hY ω]
  obtain rfl : b = a + T := hφ.injective (hab.trans (hT a).symm)
  simpa using hp.intervalIntegral_add_eq a 0

end Euler.E346
