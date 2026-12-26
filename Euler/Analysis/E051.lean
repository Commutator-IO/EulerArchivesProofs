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
# Euler, E51: curves whose radius of curvature is as the normal (§ 43, p. 83)

Leonhard Euler, « De constructione aequationum ope motus tractorii aliisque ad methodum tangentium
inversam pertinentibus », Commentarii academiae scientiarum Petropolitanae 8 (1741), pp. 66–85.

**What the page states.** The curve depends on a function `q` of the normal `t` with
`dq/q = dt/(t − u)`, where `u` is the radius of curvature. For `u = mt` Euler puts
`q = a^(m − 1) t^(1 − m)`.

**What this file proves.** The solution is `q = (t/a)^(1/(1 − m))` (`corrected`). The one printed
belongs to `u = m/(m − 1)·t` (`page_83`), so that for `m = 3/2` the radius is three times the normal
(`three`).
-/

open Real

namespace Euler.E051

/-- **§ 43, p. 83**: `q = (t/a)^(1/(1 − m))` satisfies `dq/q = dt/(t − mt)`. -/
@[euler "E51, 83"]
theorem corrected {a m t : ℝ} (ha : 0 < a) (ht : 0 < t) (hm : m ≠ 1) :
    HasDerivAt (fun t ↦ (t / a) ^ (1 / (1 - m))) ((t / a) ^ (1 / (1 - m)) / (t - m * t)) t := by
  have h1 : 1 - m ≠ 0 := sub_ne_zero.2 hm.symm
  have h := ((hasDerivAt_id t).div_const a).rpow_const (p := 1 / (1 - m))
    (.inl (div_pos ht ha).ne')
  refine h.congr_deriv ?_
  simp only [id]
  rw [rpow_sub_one (div_pos ht ha).ne', show t - m * t = (1 - m) * t by ring]
  field_simp

/-- **§ 43, p. 83**: the printed `q` satisfies `dq/q = dt/(t − u)` with `u = m/(m − 1)·t`. -/
@[euler "E51, 83"]
theorem page_83 {a m t : ℝ} (ht : 0 < t) (hm : m ≠ 1) :
    HasDerivAt (fun t ↦ a ^ (m - 1) * t ^ (1 - m))
      (a ^ (m - 1) * t ^ (1 - m) / (t - m / (m - 1) * t)) t := by
  have h1 : m - 1 ≠ 0 := sub_ne_zero.2 hm
  have h := ((hasDerivAt_id t).rpow_const (p := 1 - m) (.inl ht.ne')).const_mul (a ^ (m - 1))
  refine h.congr_deriv ?_
  simp only [id]
  rw [rpow_sub_one ht.ne', show t - m / (m - 1) * t = -t / (m - 1) by field_simp; ring]
  field_simp
  ring

/-- **§ 43, p. 83**: for `m = 3/2` the ratio is `3`. -/
@[euler "E51, 83"]
theorem three : (3 / 2 / (3 / 2 - 1) : ℚ) = 3 := by norm_num

end Euler.E051
