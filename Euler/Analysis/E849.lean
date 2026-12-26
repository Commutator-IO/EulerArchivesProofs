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
# Euler, E849: an angle that should be obtuse (§ 23, p. 789)

Leonhard Euler, « Réflexions sur la détermination de la déclinaison de la boussole », Opera postuma
2 (1862), pp. 783–789.

**What the page states.** `L` is Berlin, `P` the pole of the earth and `B` a magnetic pole. In the
triangle `BPL` the sides are `PL = 37° 30′`, `PB = 145°` and `BL = 173° 35′`, and the angle at `L`
is `63° 1′`.

**What this file proves.** The angle is greater than `90°` (`page_789`): it is `116° 54′`, nearly
the supplement, which has the same sine.
-/

open Real

namespace Euler.E849

/-- **§ 23, p. 789**: the law of the cosines for the angle `L`, opposite to `PB = 145°`; the angles
are in parts of `π`. -/
@[euler "E849, 789"]
theorem page_789 {L : ℝ} (h0 : 0 ≤ L)
    (h : cos (145 / 180 * π) = cos (37.5 / 180 * π) * cos ((173 + 35 / 60) / 180 * π) +
      sin (37.5 / 180 * π) * sin ((173 + 35 / 60) / 180 * π) * cos L) :
    cos L < 0 ∧ π / 2 < L := by
  have hπ := pi_pos
  have s1 : 0 < sin (37.5 / 180 * π) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have s2 : 0 < sin ((173 + 35 / 60) / 180 * π) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have c1 : cos (145 / 180 * π) = -cos (35 / 180 * π) := by rw [← cos_pi_sub]; congr 1; ring
  have c2 : cos (37.5 / 180 * π) < cos (35 / 180 * π) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have c3 : 0 < cos (37.5 / 180 * π) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c4 := neg_one_le_cos ((173 + 35 / 60) / 180 * π)
  have hL : cos L < 0 := by
    by_contra h1
    have : 0 ≤ sin (37.5 / 180 * π) * sin ((173 + 35 / 60) / 180 * π) * cos L :=
      mul_nonneg (by positivity) (not_lt.1 h1)
    nlinarith
  refine ⟨hL, ?_⟩
  by_contra h1
  exact absurd (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (not_lt.1 h1)) (not_le.2 hL)

end Euler.E849
