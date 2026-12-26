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
# Euler, E459: an achromatic object glass (§ 4, p. 407)

Leonhard Euler, « Disquisitio de lentibus obiectivis triplicatis », Novi Commentarii academiae
scientiarum Petropolitanae 18 (1774), pp. 377–414.

**What the page states.** The two conditions give `g = ζi/(ζi − ηi + η)` and
`f = −η(i − 1)²/(i(ζi − ηi + η))`. For `ζ = 3`, `η = 4` this makes `f = 4(i − 1)²/(i(i − 4))` and
`g = −3i/(i + 4)`.

**What this file proves.** `g` is `−3i/(i − 4)` (`page_407`). For `i = 12` it is `−9/2` and not
`−9/4`, and with the printed value the second condition fails (`twelve`).
-/

namespace Euler.E459

/-- **§§ 3–4, p. 407**: the two conditions and their solution. -/
@[euler "E459, 407"]
theorem page_407 {i f g : ℚ} (h0 : i ≠ 0) (h1 : i ≠ 1) (h4 : i ≠ 4)
    (e1 : g - 1 = i * f / (1 - i)) (e2 : 3 * f + 4 * g * ((i - 1) / i) ^ 2 = 0) :
    g = -3 * i / (i - 4) ∧ f = 4 * (i - 1) ^ 2 / (i * (i - 4)) := by
  have k1 : 1 - i ≠ 0 := sub_ne_zero.2 h1.symm
  have k4 : i - 4 ≠ 0 := sub_ne_zero.2 h4
  have k2 : i - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [eq_div_iff k1] at e1
  have e3 : 3 * f * i ^ 2 + 4 * g * (i - 1) ^ 2 = 0 := by
    have := congrArg (· * i ^ 2) e2
    simp only [zero_mul] at this
    rw [← this]
    field_simp
  have hg : g = -3 * i / (i - 4) := by
    rw [eq_div_iff k4]
    have : (i - 1) * (g * (i - 4) + 3 * i) = 0 := by linear_combination e3 + 3 * i * e1
    have := (mul_eq_zero.1 this).resolve_left k2
    linarith
  refine ⟨hg, ?_⟩
  rw [eq_div_iff (by positivity)]
  have h5 : g * (i - 4) = -3 * i := by rw [hg]; field_simp
  have : i * (f * (i * (i - 4)) - 4 * (i - 1) ^ 2) = 0 := by
    linear_combination (-i * (i - 4)) * e1 + i * (1 - i) * h5
  linarith [(mul_eq_zero.1 this).resolve_left h0]

/-- **§ 4, p. 407**: `i = 12`. -/
@[euler "E459, 407"]
theorem twelve : (-3 * 12 / (12 - 4) : ℚ) = -9 / 2 ∧ (-3 * 12 / (12 + 4) : ℚ) = -9 / 4 ∧
    (-9 / 4 : ℚ) - 1 ≠ 12 * (4 * (12 - 1) ^ 2 / (12 * (12 - 4))) / (1 - 12) := by
  norm_num

end Euler.E459
