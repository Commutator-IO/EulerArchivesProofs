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

**Limits.** The extracts do not name the case; that `(C + Dx)e^(−x)` is the whole integral is not
proved.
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

end Euler.E861
