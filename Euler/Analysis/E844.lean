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
# Euler, E844: colours removed with one kind of glass (§ 187, p. 604)

Leonhard Euler, « Théorie générale de la dioptrique », Opera postuma 2 (1862), pp. 567–604.

**What the page states.** It is very difficult to make the dispersion of the images along the axis
nothing, and even impossible when only two transparent media are used, as air and glass.

**What this file proves.** Two thin lenses of the same glass, of the focal lengths `1/2` and `−1/8`,
are at the distance `1/2`, and the object at the distance `1` before the first. For another colour
the two powers are multiplied by one number `k`. The place of the last image, `1/6` before the
second lens, has the derivative `0` for `k` at `k = 1` (`page_604`).

**Limits.** The lenses are thin, and the dispersion is of the first order, as in Euler's formula.
-/

namespace Euler.E844

/-- **§ 187, p. 604**: `v₁` and `v₂` are the distances of the two images behind the lenses; by the
law of the lenses `1/v₁ = 2k − 1` and `1/v₂ = −8k + 1/(v₁ − 1/2)`. -/
@[euler "E844, 604"]
theorem page_604 {v₁ v₂ : ℝ → ℝ} (h1 : ∀ k, 1 / v₁ k = 2 * k - 1)
    (h2 : ∀ k, 1 / v₂ k = -8 * k + 1 / (v₁ k - 1 / 2)) :
    v₂ 1 = -(1 / 6) ∧ HasDerivAt v₂ 0 1 := by
  have e1 : v₁ = fun k ↦ (2 * k - 1)⁻¹ := by
    funext k; rw [← h1, one_div, inv_inv]
  have e2 : v₂ = fun k ↦ (-8 * k + ((2 * k - 1)⁻¹ - 1 / 2)⁻¹)⁻¹ := by
    funext k
    have := h2 k
    rw [e1] at this
    simp only [one_div] at this ⊢
    rw [← this, inv_inv]
  rw [e2]
  refine ⟨by norm_num, ?_⟩
  have d1 : HasDerivAt (fun k : ℝ ↦ 2 * k - 1) 2 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul 2).sub_const 1
  have d2 := (d1.fun_inv (by norm_num)).sub_const (1 / 2)
  have d3 := d2.fun_inv (by norm_num)
  have d4 : HasDerivAt (fun k : ℝ ↦ -8 * k) (-8) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (-8)
  refine ((d4.fun_add d3).fun_inv (by norm_num)).congr_deriv ?_
  norm_num

end Euler.E844
