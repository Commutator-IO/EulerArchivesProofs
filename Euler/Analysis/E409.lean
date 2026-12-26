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
# Euler, E409: the pressure at the bend of a tube (§ 51, p. 263)

Leonhard Euler, « Sectio tertia de motu fluidorum lineari potissimum aquae », Novi Commentarii
academiae scientiarum Petropolitanae 15 (1771), pp. 219–360.

**What the page states.** The pressure at the bend is as `k − bc/(b + c)`, `b` and `c` being the
lengths of the two branches. When each is greater than `k` the pressure is negative.

**What this file proves.** It is negative when, and only when, `1/b + 1/c < 1/k` (`page_263`). For
`b = c = 3k/2` it is `k/4`, positive (`example_263`).
-/

namespace Euler.E409

/-- **§ 51, p. 263**: the condition for a negative pressure. -/
@[euler "E409, 263"]
theorem page_263 {b c k : ℝ} (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) :
    k - b * c / (b + c) < 0 ↔ 1 / b + 1 / c < 1 / k := by
  rw [sub_neg, lt_div_iff₀ (by positivity), div_add_div _ _ hb.ne' hc.ne',
    div_lt_div_iff₀ (by positivity) hk]
  constructor <;> intro h <;> linarith

/-- **§ 51, p. 263**: two branches longer than `k`, and a positive pressure. -/
@[euler "E409, 263"]
theorem example_263 {k : ℝ} (hk : 0 < k) : k < 3 / 2 * k ∧
    k - 3 / 2 * k * (3 / 2 * k) / (3 / 2 * k + 3 / 2 * k) = k / 4 := by
  refine ⟨by linarith, ?_⟩
  field_simp
  norm_num

end Euler.E409
