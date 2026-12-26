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
# Euler, E269: an integral with `y` constant (p. 11)

Leonhard Euler, « De integratione aequationum differentialium », Novi Commentarii academiae
scientiarum Petropolitanae 8 (1763), pp. 3–63.

**What the page states.** `∫ (y/x³)√(xx + yy) dx`, `y` being constant, has the logarithm of
`(√(xx + yy) − y)/y`.

**What this file proves.** The denominator is `x` (`page_11`). With `y` in its place the derivative
is greater by `1/2x` (`printed`).
-/

open Real

namespace Euler.E269

/-- The derivative of the integral with any divisor `k` constant under the logarithm. -/
theorem aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun x ↦ -(y * √(x ^ 2 + y ^ 2)) / (2 * x ^ 2) + log (√(x ^ 2 + y ^ 2) - y) / 2)
      (y / x ^ 3 * √(x ^ 2 + y ^ 2) + 1 / (2 * x)) x := by
  have h0 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hs : HasDerivAt (fun x ↦ √(x ^ 2 + y ^ 2)) (x / √(x ^ 2 + y ^ 2)) x := by
    refine (((hasDerivAt_pow 2 x).add_const (y ^ 2)).sqrt h0.ne').congr_deriv ?_
    field_simp
    norm_num
  have hl : y < √(x ^ 2 + y ^ 2) := by
    rw [lt_sqrt hy.le]; nlinarith [pow_pos hx 2]
  have hq := (hasDerivAt_pow 2 x).const_mul 2
  refine ((((hs.const_mul y).neg.div hq (by positivity))).add
    (((hs.sub_const y).log (by linarith)).div_const 2)).congr_deriv ?_
  have h2 := sq_sqrt h0.le
  simp only [Pi.neg_apply]
  have hp : 0 < √(x ^ 2 + y ^ 2) := by positivity
  generalize √(x ^ 2 + y ^ 2) = r at h2 hl hp ⊢
  have h3 : r - y ≠ 0 := by linarith
  field_simp
  have h4 : x ^ 2 = r ^ 2 - y ^ 2 := by linarith
  simp only [h4]
  linear_combination x * (x ^ 2 + r ^ 2 - y * r) * h4

/-- **p. 11**: the integral with the divisor `x`. -/
@[euler "E269, 11"]
theorem page_11 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun x ↦ -(y * √(x ^ 2 + y ^ 2)) / (2 * x ^ 2) +
      (log (√(x ^ 2 + y ^ 2) - y) / 2 - log x / 2)) (y / x ^ 3 * √(x ^ 2 + y ^ 2)) x := by
  have h := (aux hx hy).sub ((hasDerivAt_log hx.ne').div_const 2)
  refine (h.congr_deriv (by field_simp; ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply]
  ring

/-- **p. 11**: with the printed divisor `y`, which is constant, `1/2x` too much. -/
@[euler "E269, 11"]
theorem printed {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun x ↦ -(y * √(x ^ 2 + y ^ 2)) / (2 * x ^ 2) +
      log (√(x ^ 2 + y ^ 2) - y) / 2 - log y / 2)
      (y / x ^ 3 * √(x ^ 2 + y ^ 2) + 1 / (2 * x)) x :=
  (aux hx hy).sub_const _

end Euler.E269
