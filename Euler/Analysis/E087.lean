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
# Euler, E87: the table of the mean motion of the Sun (p. 142)

Leonhard Euler, « Tabulae astronomicae solis et lunae », Opuscula varii argumenti 1 (Berlin, 1746),
pp. 137–168.

**What the page states.** The mean motion is `46'` in a hundred years, `7° 40'` in a thousand,
`8° 26'` in two thousand and `9° 12'` in three thousand.

**What this file proves.** The motion being even, the last two are `15° 20'` and `23°`; the page has
added once and twice the motion of a hundred years (`page_142`).
-/

namespace Euler.E087

/-- **p. 142**: in minutes of arc. -/
@[euler "E87, 142"]
theorem page_142 : 10 * 46 = 7 * 60 + 40 ∧ 2 * (7 * 60 + 40) = 15 * 60 + 20 ∧
    3 * (7 * 60 + 40) = 23 * 60 ∧ 7 * 60 + 40 + 46 = 8 * 60 + 26 ∧
    7 * 60 + 40 + 2 * 46 = 9 * 60 + 12 := by
  decide

end Euler.E087
