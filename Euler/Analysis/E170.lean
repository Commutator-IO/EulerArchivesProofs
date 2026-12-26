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
# Euler, E170: real factors of an equation of the eighth degree (p. 244)

Leonhard Euler, « Recherches sur les racines imaginaires des équations », Mémoires de l'académie des
sciences de Berlin 5 (1751), pp. 222–288.

**What the page states.** The equation is divided into two factors that begin with `xⁿ + uxⁿ⁻¹` and
`xⁿ − uxⁿ⁻¹`. Once a real value of `u` is found, the other coefficients are fractions made with it,
and are real too.

**What this file proves.** This does not hold for every real `u`. For `x⁴ + 1` the value `u = 0`
gives `xx + √−1` and `xx − √−1` (`factors`), and no real factors (`not_real`). Another value,
`u = √2`, does serve (`other_value`).

**Limits.** One example, of the fourth degree. The theorem is true.
-/

namespace Euler.E170

/-- **p. 244**: the factors of `x⁴ + 1` with `u = 0`. -/
@[euler "E170, 244"]
theorem factors (x : ℂ) :
    x ^ 4 + 1 = (x ^ 2 + 0 * x + Complex.I) * (x ^ 2 - 0 * x - Complex.I) := by
  linear_combination Complex.I_sq

/-- **p. 244**: with `u = 0` no real numbers `α`, `β` will do. -/
@[euler "E170, 244"]
theorem not_real : ¬ ∃ α β : ℝ, ∀ x : ℝ,
    x ^ 4 + 1 = (x ^ 2 + 0 * x + α) * (x ^ 2 - 0 * x + β) := by
  rintro ⟨α, β, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 : β = -α := by linarith
  subst h2
  nlinarith [sq_nonneg α]

/-- **p. 244**: with `u = √2` they are real. -/
@[euler "E170, 244"]
theorem other_value (x : ℝ) : x ^ 4 + 1 = (x ^ 2 + √2 * x + 1) * (x ^ 2 - √2 * x + 1) := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination x ^ 2 * h

end Euler.E170
