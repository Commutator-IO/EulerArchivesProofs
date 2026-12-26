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
# Euler, E834: days turned into hours (p. 299)

Leonhard Euler, « Astronomia mechanica », Opera postuma 2 (1862), pp. 177–316.

**What the page states.** A comet lengthens the year by `845n` days, `18280n` hours, `1096800n`
minutes. For a comet equal to the Earth this makes `4' 50"`.

**What this file proves.** `845` days are `20280` hours, `1216800` minutes. With `n = 1/227000`, the
number of the transcription, the year grows by between `5' 21"` and `5' 22"`, where the number of
the page gives between `4' 49"` and `4' 50"` (`page_299`).
-/

namespace Euler.E834

/-- **p. 299**: hours, minutes, and seconds for `n = 1/227000`. -/
@[euler "E834, 299"]
theorem page_299 : 845 * 24 = 20280 ∧ 20280 * 60 = 1216800 ∧ 18280 * 60 = 1096800 ∧
    ((5 * 60 + 21 : ℚ) < 1216800 / 227000 * 60 ∧ (1216800 / 227000 * 60 : ℚ) < 5 * 60 + 22) ∧
    ((4 * 60 + 49 : ℚ) < 1096800 / 227000 * 60 ∧ (1096800 / 227000 * 60 : ℚ) < 4 * 60 + 50) := by
  norm_num

end Euler.E834
