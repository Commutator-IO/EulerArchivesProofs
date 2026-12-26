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
# Euler, E285: a converse that does not hold (§§ 22–25, pp. 181–182)

Leonhard Euler, « Investigatio functionum ex data differentialium conditione », Novi Commentarii
academiae scientiarum Petropolitanae 9 (1764), pp. 170–212.

**What the pages state.** If `dV/dx` is a function of `y` alone, then `V = Px + Y` with `P` and `Y`
functions of `y`, and `dV/dy = x ddV/dxdy + f(y)`. Conversely, Euler says in § 24, this last
equation makes `dV/dx` a function of `y` alone; § 25 says the same with `x` and `y` exchanged.

**What this file proves.** The first statement is true (`direct`). The converses are false, for
`V = xx` and for `V = yy` (`section_24`, `section_25`).

**Limits.** What the equation does give, `V = xY + F(y) + X` with a function `X` of `x` added, is in
the note of the transcription and is not proved here.
-/

namespace Euler.E285

/-- **§§ 22 and 23**: if `dV/dx = P(y)`, then `V = P(y)x + Y(y)`; and if `P` and `Y` have the
derivatives `P'` and `Y'`, then `dV/dy = xP' + Y'`. -/
@[euler "E285, 181"]
theorem direct {V : ℝ → ℝ → ℝ} {P : ℝ → ℝ} (h : ∀ x y, HasDerivAt (fun x ↦ V x y) (P y) x) :
    ∃ Y : ℝ → ℝ, (∀ x y, V x y = P y * x + Y y) ∧ ∀ x y P' Y', HasDerivAt P P' y →
      HasDerivAt Y Y' y → HasDerivAt (fun y ↦ V x y) (x * P' + Y') y := by
  have e (x y : ℝ) : V x y = P y * x + V 0 y := by
    have hd (x : ℝ) := (h x y).sub ((hasDerivAt_id x).const_mul (P y))
    have := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).deriv.trans (by ring)) x 0
    simp only [Pi.sub_apply, id, mul_zero, sub_zero] at this
    linarith
  refine ⟨fun y ↦ V 0 y, e, fun x y P' Y' hP hY ↦ ?_⟩
  refine (((hP.mul_const x).add hY).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  exact .of_forall fun y ↦ e x y

/-- **§ 24** is false: for `V = xx` the equation `dV/dy = x ddV/dxdy + f(y)` holds with `f = 0`, but
`dV/dx = 2x` is not a function of `y` alone. -/
@[euler "E285, 182"]
theorem section_24 : ∃ V : ℝ → ℝ → ℝ, ∃ f : ℝ → ℝ,
    (∀ x y, deriv (fun y ↦ V x y) y = x * deriv (fun x ↦ deriv (fun y ↦ V x y) y) x + f y) ∧
      ¬ ∃ P : ℝ → ℝ, ∀ x y, deriv (fun x ↦ V x y) x = P y := by
  refine ⟨fun x _ ↦ x ^ 2, fun _ ↦ 0, by simp, ?_⟩
  rintro ⟨P, h⟩
  have h0 := h 0 0
  have h1 := h 1 0
  norm_num at h0 h1
  linarith

/-- **§ 25** is false, for `V = yy`. -/
@[euler "E285, 182"]
theorem section_25 : ∃ V : ℝ → ℝ → ℝ, ∃ f : ℝ → ℝ,
    (∀ x y, deriv (fun x ↦ V x y) x = y * deriv (fun y ↦ deriv (fun x ↦ V x y) x) y + f x) ∧
      ¬ ∃ Q : ℝ → ℝ, ∀ x y, deriv (fun y ↦ V x y) y = Q x := by
  refine ⟨fun _ y ↦ y ^ 2, fun _ ↦ 0, by simp, ?_⟩
  rintro ⟨Q, h⟩
  have h0 := h 0 0
  have h1 := h 0 1
  norm_num at h0 h1
  linarith

end Euler.E285
