/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E421
import Euler.Attr

@[expose] public section

/-!
# Euler, E588: an exponent that is not too small (p. 54)

Leonhard Euler, « Investigatio formulae integralis `∫ x^(m−1) dx/(1 + x^k)ⁿ` casu, quo post
integrationem statuitur `x = ∞` », Opuscula analytica 2 (1785), pp. 42–54.

**What the page states.** For `m = 1`, `k = 2` the formula is
`∫ dx/(1 + xx)ⁿ = ∫ y^(2(n − 1)) dy/√(1 − yy)`. The exponent `n` must not be less than `1`, or both
integrals would be infinite.

**What this file proves.** For `n > 1/2` both are finite (`left`, `right`), and so for `n = 3/4`
(`page_54`).

**Limits.** That the two are equal for these `n` is not proved.
-/

open Real MeasureTheory

namespace Euler.E588

/-- **p. 54**: the first integral is finite for `n > 1/2`. -/
@[euler "E588, 54"]
theorem left {n : ℝ} (hn : 1 / 2 < n) : Integrable fun x : ℝ ↦ (1 + x ^ 2) ^ (-n) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * n)
    (by simpa using (by linarith : 1 < 2 * n))
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring

/-- **p. 54**: the second integral is finite, and positive, for `n > 1/2`. -/
@[euler "E588, 54"]
theorem right {n : ℝ} (hn : 1 / 2 < n) :
    0 < ∫ y in (0 : ℝ)..1, y ^ (2 * (n - 1)) * (1 - y ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1) ∧
    IntervalIntegrable (fun y ↦ y ^ (2 * (n - 1)) * (1 - y ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1))
      volume 0 1 := by
  have h := E421.beta (p := 2 * n - 1) (q := 1 / 2) (n := 2) (by linarith) (by norm_num)
    (by norm_num)
  rw [show 2 * n - 1 - 1 = 2 * (n - 1) by ring] at h
  have p1 := Gamma_pos_of_pos (show 0 < (2 * n - 1) / 2 by linarith)
  have p2 := Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have p3 := Gamma_pos_of_pos (show 0 < (2 * n - 1) / 2 + 1 / 2 by linarith)
  have p : 0 < ∫ y in (0 : ℝ)..1, y ^ (2 * (n - 1)) * (1 - y ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
    rw [h]; positivity
  refine ⟨p, ?_⟩
  by_contra hi
  rw [intervalIntegral.integral_undef hi] at p
  exact lt_irrefl _ p

/-- **p. 54**: the case `n = 3/4`. -/
@[euler "E588, 54"]
theorem page_54 : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(3 / 4) : ℝ)) ∧
    IntervalIntegrable (fun y : ℝ ↦ y ^ (2 * ((3 / 4 : ℝ) - 1)) *
      (1 - y ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1)) volume 0 1 :=
  ⟨left (by norm_num), (right (by norm_num)).2⟩

end Euler.E588
