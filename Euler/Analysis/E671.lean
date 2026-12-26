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
# Euler, E671: a factor `1/2` that is lost (§§ 2–4, pp. 184–186)

Leonhard Euler, « De formulis differentialibus angularibus maxime irrationalibus, quas tamen per
logarithmos et arcus circulares integrare licet », Institutiones calculi integralis 4 (1794),
pp. 183–194.

**What the pages state.** With `p = ∫ dφ(cos φ + i sin φ)/ⁿ√cos nφ` and
`q = ∫ dφ(cos φ − i sin φ)/ⁿ√cos nφ` the integral `∫ dφ cos φ/ⁿ√cos nφ` is `(p + q)/2` (§ 2). For
the integral sought one shall have `p + q` (§ 4).

**What this file proves.** `(p + q)/2` is right, and `p + q` is the integral of twice the formula
(`page_186`).
-/

namespace Euler.E671

/-- **§§ 2–4, pp. 184–186**: `c` is the root `ⁿ√cos nφ` at the angle `φ`. -/
@[euler "E671, 186"]
theorem page_186 {p q : ℝ → ℂ} {φ c : ℝ} (hc : c ≠ 0) (h0 : Real.cos φ ≠ 0)
    (hp : HasDerivAt p ((Real.cos φ + Complex.I * Real.sin φ) / c) φ)
    (hq : HasDerivAt q ((Real.cos φ - Complex.I * Real.sin φ) / c) φ) :
    HasDerivAt (fun φ ↦ (p φ + q φ) / 2) (Real.cos φ / c) φ ∧
    ¬ HasDerivAt (fun φ ↦ p φ + q φ) (Real.cos φ / c) φ := by
  have h := hp.fun_add hq
  refine ⟨(h.div_const 2).congr_deriv (by ring), fun h1 ↦ ?_⟩
  have e := h.unique h1
  have : ((Real.cos φ : ℝ) : ℂ) / (c : ℂ) = 0 := by linear_combination e
  rcases div_eq_zero_iff.1 this with h2 | h2
  · exact h0 (by exact_mod_cast h2)
  · exact hc (by exact_mod_cast h2)

end Euler.E671
