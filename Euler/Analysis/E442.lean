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
# Euler, E442: a string of varying thickness (p. 448)

Leonhard Euler, « De motu vibratorio chordarum crassitie utcunque variabili praeditarum », Novi
Commentarii academiae scientiarum Petropolitanae 17 (1773), pp. 432–448.

**What the page states.** For a string of any varying thickness `X` the time of a vibration is as
`∫√X dx` over the whole length.

**What this file proves.** With the units taken so that the motion is ruled by `y″ + ω²Xy = 0`, the
rule is `ω = π/∫√X dx`. For `X = 1/(1 + x)²` the string has a vibration with rest at the two ends
only (`vibration`, `ends`) for which `ω² = (π/∫√X dx)² + 1/4` (`page_448`).
-/

open Real

namespace Euler.E442

/-- The shape of the string. -/
noncomputable def y (μ x : ℝ) : ℝ := √(1 + x) * sin (μ * log (1 + x))

/-- Its slope. -/
noncomputable def y' (μ x : ℝ) : ℝ :=
  (sin (μ * log (1 + x)) / 2 + μ * cos (μ * log (1 + x))) / √(1 + x)

/-- **p. 448**: the shape satisfies the equation of the string with `X = 1/(1 + x)²`,
`ω² = μ² + 1/4`. -/
@[euler "E442, 448"]
theorem vibration (μ : ℝ) {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (y μ) (y' μ x) x ∧
    HasDerivAt (y' μ) (-((μ ^ 2 + 1 / 4) * (1 / (1 + x) ^ 2) * y μ x)) x := by
  have p : 0 < 1 + x := by linarith
  have a : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := by simpa using (hasDerivAt_id' x).const_add 1
  have r := a.sqrt p.ne'
  have l := (a.log p.ne').const_mul μ
  have q := sq_sqrt p.le
  have q0 := (sqrt_pos.2 p).ne'
  constructor
  · refine (r.fun_mul l.sin).congr_deriv ?_
    unfold y'
    rw [← q]
    rw [sqrt_sq (sqrt_nonneg _)]
    field_simp
  · refine (((l.sin.div_const 2).fun_add (l.cos.const_mul μ)).fun_div r q0).congr_deriv ?_
    unfold y
    generalize sin (μ * log (1 + x)) = s
    generalize cos (μ * log (1 + x)) = c
    generalize √(1 + x) = v at *
    rw [← q]
    field_simp
    ring

/-- **p. 448**: at the ends `0` and `L` the string is at rest, and nowhere between them. -/
@[euler "E442, 448"]
theorem ends {L : ℝ} (hL : 0 < L) : y (π / log (1 + L)) 0 = 0 ∧ y (π / log (1 + L)) L = 0 ∧
    ∀ x, 0 < x → x < L → 0 < y (π / log (1 + L)) x := by
  have l : 0 < log (1 + L) := log_pos (by linarith)
  refine ⟨by simp [y], ?_, fun x h0 h1 ↦ ?_⟩
  · rw [y, div_mul_cancel₀ _ l.ne', sin_pi, mul_zero]
  · have lx : 0 < log (1 + x) := log_pos (by linarith)
    have lt : log (1 + x) < log (1 + L) := log_lt_log (by linarith) (by linarith)
    refine mul_pos (sqrt_pos.2 (by linarith)) (sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [div_mul_eq_mul_div, div_lt_iff₀ l]
    exact mul_lt_mul_of_pos_left lt pi_pos

/-- **p. 448**: the integral of the rule, and the rule beside the vibration above. -/
@[euler "E442, 448"]
theorem page_448 {L : ℝ} (hL : 0 < L) : ∫ x in (0 : ℝ)..L, √(1 / (1 + x) ^ 2) = log (1 + L) ∧
    √((π / log (1 + L)) ^ 2 + 1 / 4) ≠ π / ∫ x in (0 : ℝ)..L, √(1 / (1 + x) ^ 2) := by
  have i : ∫ x in (0 : ℝ)..L, √(1 / (1 + x) ^ 2) = log (1 + L) := by
    have e : ∫ x in (0 : ℝ)..L, √(1 / (1 + x) ^ 2) = ∫ x in (0 : ℝ)..L, 1 / (1 + x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hx
      have : 0 ≤ 1 + x := by linarith [hx.1]
      simp only [one_div, sqrt_inv, sqrt_sq this]
    rw [e, intervalIntegral.integral_comp_add_left (fun x ↦ 1 / x) 1, add_zero,
      integral_one_div_of_pos one_pos (by linarith), div_one]
  refine ⟨i, ?_⟩
  rw [i]
  have l : 0 < log (1 + L) := log_pos (by linarith)
  refine (lt_sqrt_of_sq_lt ?_).ne'
  linarith

end Euler.E442
