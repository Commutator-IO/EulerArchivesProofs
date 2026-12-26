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
# Euler, E68: the common centre of gravity of the planets (p. 44)

Leonhard Euler, « Fortgesetzte Beantwortung der Fragen über die Beschaffenheit, Bewegung und
Würckung der Cometen », Berlin 1744.

**What the page states.** The common centre of gravity falls outside the Sun only seldom.

**What this file proves.** With Newton's masses (Jupiter `1/1067` of the Sun) and distances (Jupiter
`5,2` times as far as the Earth) the centre of gravity of the Sun and Jupiter alone lies outside
the Sun, whose half breadth is seen under `16'` (`page_44`).

**Limits.** The other planets can bring it in or out; how often is not treated.
-/

open Real

namespace Euler.E068

/-- **p. 44**: the distance of the centre of gravity from that of the Sun, against the radius of the
Sun, both in distances of the Earth. -/
@[euler "E68, 44"]
theorem page_44 : sin (16 / 60 * (π / 180)) < 5.2 * (1 / 1067) / (1 + 1 / 1067) := by
  have h := sin_le (show 0 ≤ 16 / 60 * (π / 180) by positivity)
  have := pi_lt_d2
  norm_num at this ⊢
  linarith

end Euler.E068
