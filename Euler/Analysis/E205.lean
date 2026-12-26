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
# Euler, E205: the last map of the atlas (p. XII)

Leonhard Euler, « Atlas geographicus omnes orbis terrarum regiones in XLI tabulis exhibens »,
preface, Berlin 1753, pp. III–XII.

**What the page states.** On this map the parallels are circles about a point, at distances equal to
those on the globe, and the degrees of longitude are right at the elevations of `45°` and `60°`. A
parallel drawn out to a half circle contains `250` degrees of longitude.

**What this file proves.** With the rule of p. XI, by which a degree of longitude takes
`(cos 45° − cos 60°)/(π/12)` of a degree of the circle on the map, the half circle contains `227½`
(`page_XII`).
-/

open Real

namespace Euler.E205

/-- **p. XII**: the degrees of longitude in a half circle. -/
@[euler "E205, XII"]
theorem page_XII : |180 / ((cos (π / 4) - cos (π / 3)) / (π / 12)) - 227.5| < 0.1 := by
  rw [cos_pi_div_four, cos_pi_div_three]
  have h1 : (1.41421 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < (1.41422 : ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have h3 : 0 < √2 - 1 := by linarith
  have e : 180 / ((√2 / 2 - 1 / 2) / (π / 12)) = 30 * π / (√2 - 1) := by
    have : √2 / 2 - 1 / 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [e, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h3]
    norm_num at p1 h2 ⊢
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]
    norm_num at p2 h1 ⊢
    linarith

end Euler.E205
