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
# Euler, E18: the sixty years of the Indian calendar (p. 208)

Leonhard Euler, « De Indorum anno solari astronomico », in T. S. Bayer, Historia Regni Graecorum
Bactriani, St. Petersburg 1738, pp. 201–213.

**What the page states.** An Indian year is longer than a number of weeks by one day (feria), `15`
hours, `31'` and `15"`, the day having `60` hours. In `60` years its first day moves on by `6` days
and `46` hours, nearly a week, and this explains the cycle of `60` years.

**What this file proves.** `6` days, `46` hours, `46'` and `15"` is the advance in `61` years. In
`60` years it is `5` days, `31` hours and `15'`, that is `5 25/48` days (`page_208`).
-/

namespace Euler.E018

/-- The advance in a year, in seconds: `60"` make a minute, `60'` an hour and `60` hours a day. -/
def advance : ℕ := ((1 * 60 + 15) * 60 + 31) * 60 + 15

/-- **p. 208**: the advance beyond ten weeks in `61` and in `60` years. -/
@[euler "E18, 208"]
theorem page_208 :
    61 * advance = 70 * 60 ^ 3 + (((6 * 60 + 46) * 60 + 46) * 60 + 15) ∧
    60 * advance = 70 * 60 ^ 3 + (((5 * 60 + 31) * 60 + 15) * 60) ∧
    (((5 * 60 + 31) * 60 + 15) * 60 : ℚ) / 60 ^ 3 = 5 + 25 / 48 := by
  norm_num [advance]

end Euler.E018
