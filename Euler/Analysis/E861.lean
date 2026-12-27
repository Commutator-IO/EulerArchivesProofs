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
# Euler, E861: a repeated factor (letter to Johann Bernoulli, 15 September 1739, p. 44)

Leonhard Euler, extracts of letters to Johann I Bernoulli, printed by G. Eneström in Bibliotheca
Mathematica 1897, pp. 43–49.

**What the page states.** The equation with constant coefficients `0 = y − a dy/dx + b ddy/dx² − …`,
here with signs as they come, leads to an algebraic expression in `p`. Its integral has as many
members as this has factors, and the factor `1 − αp` gives `Ce^(−x/α)`.

**What this file proves.** For `y + 2dy/dx + ddy/dx² = 0` the expression is `(1 − p)²`, and the rule
gives `Ce^(−x)` only, twice. But `xe^(−x)` is a solution too (`solution`), and is not of this kind
(`missing`).

The whole integral is `(C + Dx)e^(−x)` (`whole`).

**Limits.** The extracts do not name the case.
-/

namespace Euler.E861

/-- **p. 44**: every `(C + Dx)e^(−x)` satisfies the equation; `y₁` and `y₂` are its derivatives. -/
@[euler "E861, 44"]
theorem solution (C D x : ℝ) :
    let y : ℝ → ℝ := fun s ↦ (C + D * s) * Real.exp (-s)
    let y₁ : ℝ → ℝ := fun s ↦ (D - (C + D * s)) * Real.exp (-s)
    let y₂ : ℝ → ℝ := fun s ↦ (-(2 * D) + (C + D * s)) * Real.exp (-s)
    HasDerivAt y (y₁ x) x ∧ HasDerivAt y₁ (y₂ x) x ∧ y x + 2 * y₁ x + y₂ x = 0 := by
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-x) * -1) x := (hasDerivAt_neg x).exp
  have hl : HasDerivAt (fun s : ℝ ↦ C + D * s) (D * 1) x :=
    ((hasDerivAt_id' x).const_mul D).const_add C
  refine ⟨(hl.mul he).congr_deriv (by ring), ((hl.const_sub D).mul he).congr_deriv (by ring), ?_⟩
  ring

/-- **p. 44**: `xe^(−x)` is not `Ce^(−x)`. -/
@[euler "E861, 44"]
theorem missing : ¬ ∃ C : ℝ, ∀ x : ℝ, x * Real.exp (-x) = C * Real.exp (-x) := by
  rintro ⟨C, h⟩
  have h0 := mul_right_cancel₀ (Real.exp_pos _).ne' (h 0)
  have h1 := mul_right_cancel₀ (Real.exp_pos _).ne' (h 1)
  linarith

/-- **p. 44**: every solution is of the form `(C + Dx)e^(−x)`. -/
@[euler "E861, 44"]
theorem whole {y y₁ y₂ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt y (y₁ x) x)
    (h2 : ∀ x, HasDerivAt y₁ (y₂ x) x) (h : ∀ x, y x + 2 * y₁ x + y₂ x = 0) :
    ∃ C D : ℝ, ∀ x, y x = (C + D * x) * Real.exp (-x) := by
  have hv (x : ℝ) : HasDerivAt (fun s ↦ (y s + y₁ s) * Real.exp s) 0 x :=
    (((h1 x).add (h2 x)).mul (Real.hasDerivAt_exp x)).congr_deriv (by
      simp only [Pi.add_apply]
      linear_combination Real.exp x * h x)
  have hc (x : ℝ) : (y x + y₁ x) * Real.exp x = (y 0 + y₁ 0) * Real.exp 0 :=
    is_const_of_deriv_eq_zero (fun x ↦ (hv x).differentiableAt) (fun x ↦ (hv x).deriv) x 0
  have hu (x : ℝ) : HasDerivAt (fun s ↦ y s * Real.exp s - (y 0 + y₁ 0) * Real.exp 0 * s) 0 x :=
    (((h1 x).mul (Real.hasDerivAt_exp x)).sub ((hasDerivAt_id' x).const_mul _)).congr_deriv (by
      linear_combination hc x)
  refine ⟨y 0, y 0 + y₁ 0, fun x ↦ ?_⟩
  have := is_const_of_deriv_eq_zero (fun x ↦ (hu x).differentiableAt) (fun x ↦ (hu x).deriv) x 0
  simp only [Real.exp_zero, mul_one, mul_zero, sub_zero] at this
  rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos x).ne']
  linear_combination this

end Euler.E861
