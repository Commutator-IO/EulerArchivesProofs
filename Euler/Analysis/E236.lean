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
# Euler, E236: solutions that escape the integration (p. 319)

Leonhard Euler, « Exposition de quelques paradoxes dans le calcul intégral », Mémoires de l'académie
des sciences de Berlin 12 (1758), pp. 300–321.

**What the page states.** A general rule finds the solutions of a differential equation that escape
the ordinary integration: if it is `V dz = Z(P dx + Q dy)`, with `Z` a function of `z`, then
`Z = 0`.

**What this file proves.** `Z = 0` may give a solution that does not escape. For `dz = z dx` it
gives `z = 0`, which is in the complete integral `z = Ceˣ` (`page_319`).

**Limits.** In the examples of the paper, where `Z` is a square root, the solution does escape.
-/

namespace Euler.E236

/-- **p. 319**: all solutions of `dz = z dx` are `Ceˣ`, and `z = 0` is one of them. -/
@[euler "E236, 319"]
theorem page_319 : (∀ z : ℝ → ℝ, (∀ x, HasDerivAt z (z x) x) → ∃ C, ∀ x, z x = C * Real.exp x) ∧
    ∀ x : ℝ, (0 : ℝ) = 0 * Real.exp x := by
  refine ⟨fun z hz ↦ ⟨z 0, fun x ↦ ?_⟩, by simp⟩
  have h : ∀ s, HasDerivAt (fun s ↦ z s * Real.exp (-s)) 0 s := fun s ↦ by
    refine ((hz s).mul (hasDerivAt_neg s).exp).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun s ↦ (h s).differentiableAt) (fun s ↦ (h s).deriv) x 0
  simp only [neg_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add]
  simp

end Euler.E236
