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
# Euler, E635: a constant left out (Order XII, p. 21)

Leonhard Euler, « Innumera theoremata circa formulas integrales, quorum demonstratio vires analyseos
superare videatur », Nova Acta academiae scientiarum imperialis Petropolitanae 5 (1789), pp. 3–26.

**What the page states.** `P = π/2n(e^(pπ/2n) + e^(−pπ/2n))`, and `∫P dp`, which has to vanish for
`p = 0`, is the arc whose tangent is `e^(pπ/2n)`.

**What this file proves.** For `p = 0` this arc is an eighth of the circle, `π/4`, which must be
taken away (`page_21`).
-/

open Real

namespace Euler.E635

/-- **p. 21**: the integral from `0` to `p`. -/
@[euler "E635, 21"]
theorem page_21 {n : ℝ} (p : ℝ) :
    ∫ s in (0 : ℝ)..p, π / (2 * n * (exp (s * π / (2 * n)) + exp (-(s * π / (2 * n))))) =
      arctan (exp (p * π / (2 * n))) - π / 4 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s ↦ arctan (exp (s * π / (2 * n))))
      (π / (2 * n * (exp (s * π / (2 * n)) + exp (-(s * π / (2 * n)))))) s := by
    intro s
    have h1 : HasDerivAt (fun s ↦ s * π / (2 * n)) (1 * π / (2 * n)) s :=
      ((hasDerivAt_id' s).mul_const π).div_const _
    refine h1.exp.arctan.congr_deriv ?_
    rw [exp_neg]
    have := exp_pos (s * π / (2 * n))
    generalize exp (s * π / (2 * n)) = v at *
    rw [show v + v⁻¹ = (1 + v ^ 2) / v by field_simp; ring]
    by_cases hn : n = 0
    · simp [hn]
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)]
  · simp
  · refine Continuous.intervalIntegrable ?_ _ _
    have : ∀ s : ℝ, exp (s * π / (2 * n)) + exp (-(s * π / (2 * n))) ≠ 0 := fun s ↦ by positivity
    exact (Continuous.div₀ (f := fun _ ↦ π / (2 * n)) (by fun_prop) (by fun_prop) this).congr
      fun s ↦ div_div _ _ _

end Euler.E635
