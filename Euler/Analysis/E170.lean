/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Archive.Wiedijk100Theorems.AbelRuffini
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

**A slip.** P. 272: an angle and its cosine are confused (`page_272`).


**Roots and radicals (§ 76, p. 263).** The proof that every root has the form `M + N√−1` rests on
the certainty that the roots of an equation of any degree are made up of radicals. They are not: the
equation `x⁵ − 4x + 2 = 0` has a root which is not (`page_263`).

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

/-- **p. 272**: `39° 42' 51"` is said to be the angle whose cosine is the logarithm of `2`. It is
the angle whose length is this logarithm, and its cosine is more than `3/4`. -/
@[euler "E170, 272"]
theorem page_272 : let t : ℝ := (39 + 42 / 60 + 51 / 3600) * (Real.pi / 180)
    |t - Real.log 2| < 0.00001 ∧ Real.log 2 < 0.7 ∧ 0.75 < Real.cos t := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  norm_num at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]
    norm_num
    constructor <;> linarith
  · norm_num
    linarith
  · refine lt_of_lt_of_le ?_ (Real.one_sub_sq_div_two_le_cos (x := _))
    norm_num
    nlinarith

/-- **§ 76, p. 263**: a root of `x⁵ − 4x + 2` is not made up of radicals. The proof is that of the
theorem of Abel and Ruffini in the Archive of Mathlib. -/
@[euler "E170, 263"]
theorem page_263 : ∃ x : ℂ, x ^ 5 - 4 * x + 2 = 0 ∧ x ∉ solvableByRad ℚ ℂ := by
  obtain ⟨x, hx⟩ := (IsAlgClosed.splits (AbelRuffini.Φ ℂ 4 2)).exists_eval_eq_zero
    (by simp [AbelRuffini.degree_Phi])
  refine ⟨x, by simpa [AbelRuffini.Φ] using hx, AbelRuffini.not_solvable_by_rad' x ?_⟩
  rw [← AbelRuffini.map_Phi 4 2 (algebraMap ℚ ℂ), Polynomial.eval_map] at hx
  exact hx

end Euler.E170
