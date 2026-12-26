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
# Euler, E637: what is known from the growth of a function (§ 7, p. 55)

Leonhard Euler, « Nova demonstratio, quod evolutio potestatum binomii Newtoniana etiam pro
exponentibus fractis valeat », Nova Acta academiae scientiarum imperialis Petropolitanae 5 (1789),
pp. 52–58.

**What the page states.** `N` is a function of the exponent `n`, `N'` its value for `n + 1`. If
`N' − N = α` and `N = 0` for `n = 0`, then `N = αn` necessarily; and this is wanted for fractions.

**What this file proves.** `αn + sin 2πn` satisfies both conditions and is not `αn` (`fails`). If
`N` is a polynomial in `n`, as it is in the use Euler makes of it, the conclusion is right
(`polynomial`).

**Limits.** That the coefficients of the binomial series are polynomials is not treated.
-/

namespace Euler.E637

/-- **p. 55, § 7**: a function that is not `αn`. -/
@[euler "E637, 55"]
theorem fails (α : ℝ) : ∃ N : ℝ → ℝ, Continuous N ∧ (∀ n, N (n + 1) - N n = α) ∧ N 0 = 0 ∧
    N (1 / 4) ≠ α * (1 / 4) := by
  refine ⟨fun n ↦ α * n + Real.sin (2 * Real.pi * n), by fun_prop, fun n ↦ ?_, by simp, ?_⟩
  · have : 2 * Real.pi * (n + 1) = 2 * Real.pi * n + 2 * Real.pi := by ring
    simp only [this, Real.sin_add_two_pi]
    ring
  · have : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
    simp only [this, Real.sin_pi_div_two]
    linarith [add_eq_left (a := α * (1 / 4)) (b := (1 : ℝ)) |>.not.2 one_ne_zero]

/-- **p. 55, § 7**: right for a polynomial. -/
@[euler "E637, 55"]
theorem polynomial {N : Polynomial ℝ} {α : ℝ} (h : ∀ n : ℝ, N.eval (n + 1) - N.eval n = α)
    (h0 : N.eval 0 = 0) : N = Polynomial.C α * Polynomial.X := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := h k
    push_cast
    linarith

end Euler.E637
