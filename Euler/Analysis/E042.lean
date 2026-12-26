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
# Euler, E42: a differential without its factor dy/ds (§ 27, p. 148)

Leonhard Euler, « De linea celerrimi descensus in medio quocunque resistente », Commentarii
academiae scientiarum Petropolitanae 7 (1734/35, publ. 1740), pp. 135–149.

**What the page states.** From « Huygens's theorem », `v = a dy²/ds²`, with `dx` constant, follows
`dv = 2a dx² ddy/ds³`. The rest of the paragraph is computed from this value.

**What this file proves.** With `p = dy/dx` and `ds = √(1+p²) dx`, the differential is
`dv = 2a dx² dy ddy/ds⁴` (`differential`). The printed value lacks the factor `dy/ds` and is never
right where `a ≠ 0` and `ddy ≠ 0` (`printed`).

**Limits.** The formula alone. Euler's point in the paragraph, that this road leads to another and
more involved equation than his own, does not depend on it. -/

namespace Euler.E042

open Real

/-- `dv = 2a dx² dy ddy/ds⁴`, for `v = a dy²/ds²`. -/
@[euler "E42, 148"]
theorem differential (a : ℝ) (p : ℝ → ℝ) (p' x : ℝ) (hp : HasDerivAt p p' x) :
    HasDerivAt (fun x ↦ a * p x ^ 2 / √(1 + p x ^ 2) ^ 2)
      (2 * a * p x * p' / √(1 + p x ^ 2) ^ 4) x := by
  have e : (fun x ↦ a * p x ^ 2 / √(1 + p x ^ 2) ^ 2) = fun x ↦ a * p x ^ 2 / (1 + p x ^ 2) := by
    funext z
    rw [sq_sqrt (by positivity)]
  have h : √(1 + p x ^ 2) ^ 4 = (1 + p x ^ 2) ^ 2 := by
    rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_sqrt (by positivity)]
  rw [e, h]
  have h1 : 1 + p x ^ 2 ≠ 0 := by positivity
  refine (((hp.pow 2).const_mul a).div ((hp.pow 2).const_add 1) h1).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  push_cast
  ring

/-- `dv = 2a dx² ddy/ds³`, as printed, is never right. -/
@[euler "E42, 148"]
theorem printed {a : ℝ} (ha : a ≠ 0) (p : ℝ → ℝ) {p' x : ℝ} (hp : HasDerivAt p p' x)
    (h0 : p' ≠ 0) :
    ¬ HasDerivAt (fun x ↦ a * p x ^ 2 / √(1 + p x ^ 2) ^ 2)
      (2 * a * p' / √(1 + p x ^ 2) ^ 3) x := by
  intro h
  have e := h.unique (differential a p p' x hp)
  have hs : 0 < √(1 + p x ^ 2) := by positivity
  have h2 : √(1 + p x ^ 2) ^ 2 = 1 + p x ^ 2 := sq_sqrt (by positivity)
  generalize √(1 + p x ^ 2) = S at *
  field_simp at e
  rw [e] at h2
  linarith

end Euler.E042
