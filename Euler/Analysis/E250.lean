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
# Euler, E250: a curve with no point of return (p. 36)

Leonhard Euler, « Methodus inveniendi infinitas curvas isoperimetras certa proprietate praeditas »,
Novi Commentarii academiae scientiarum Petropolitanae 6 (1761), pp. 3–36.

**What the page states.** Along the curve `ds/dp = (a(1 + pp)² − 3c(3 − 15pp + 2p⁴))/(1 + pp)³`. The
curve has no point of return if `c` is less than `a/6`.

**What this file proves.** For `c = a/8`, less than `a/6`, the arc decreases at `p = 0` and
increases at `p = 1`, so the curve turns back in between (`page_36`).
-/

namespace Euler.E250

/-- **p. 36**: the sign of `ds/dp` for `c = a/8`. -/
@[euler "E250, 36"]
theorem page_36 {a : ℝ} (ha : 0 < a) : a / 8 < a / 6 ∧
    (a * (1 + 0 ^ 2) ^ 2 - 3 * (a / 8) * (3 - 15 * 0 ^ 2 + 2 * 0 ^ 4)) / (1 + 0 ^ 2) ^ 3 < 0 ∧
    0 < (a * (1 + 1 ^ 2) ^ 2 - 3 * (a / 8) * (3 - 15 * 1 ^ 2 + 2 * 1 ^ 4)) / (1 + 1 ^ 2) ^ 3 := by
  refine ⟨by linarith, ?_, ?_⟩ <;> · norm_num; linarith

end Euler.E250
