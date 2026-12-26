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
# Euler, E125: the fourth power of π (§ 11, p. 122)

Leonhard Euler, « Consideratio progressionis cuiusdam ad circuli quadraturam inveniendam idoneae »,
Commentarii academiae scientiarum Petropolitanae 11 (1750), pp. 116–127.

**What the page states.** `π⁴ = 90.740909`.

**What this file proves.** `π⁴` is between `97.409` and `97.4092` (`page_122`).
-/

namespace Euler.E125

/-- **p. 122**: the fourth power of `π`. -/
@[euler "E125, 122"]
theorem page_122 : 97.409 < Real.pi ^ 4 ∧ Real.pi ^ 4 < 97.4092 := by
  constructor
  · refine lt_trans ?_ (pow_lt_pow_left₀ Real.pi_gt_d6 (by norm_num) (by norm_num))
    norm_num
  · refine lt_trans (pow_lt_pow_left₀ Real.pi_lt_d6 Real.pi_pos.le (by norm_num)) ?_
    norm_num

end Euler.E125
