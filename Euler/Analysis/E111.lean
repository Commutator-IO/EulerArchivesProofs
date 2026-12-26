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
# Euler, E111: the sail of a ship (§ 824, pp. 443–444)

Leonhard Euler, « Scientia navalis », second part, St. Petersburg 1749.

**What the page states.** A sail is `80` feet wide and as high, so that its surface is `gg = 1600`
square feet. With `f = 10` the speed of the ship is to that of the wind as `g` to `g + 28f`, that is
`1/8`.

**What this file proves.** The surface is `6400` square feet, `g` is `80`, and the ratio is `2/9`
(`page_443`).

**Limits.** Euler adds that sails grow narrower upwards, which may lessen the surface.
-/

namespace Euler.E111

/-- **p. 443**: the surface and the ratio of the speeds. -/
@[euler "E111, 443"]
theorem page_443 : 80 * 80 = 6400 ∧ 40 ^ 2 = 1600 ∧ (40 / (40 + 280) : ℚ) = 1 / 8 ∧
    (80 / (80 + 280) : ℚ) = 2 / 9 := by
  norm_num

end Euler.E111
