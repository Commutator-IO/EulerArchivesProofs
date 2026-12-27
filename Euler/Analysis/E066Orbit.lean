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
# Euler, E66: the orbit of the comet of 1744 (pp. 130–133)

Leonhard Euler, « Theoria motuum planetarum et cometarum », Berolini 1744.

**What the pages state.** Six observations give six equations of the first degree for the
corrections `ζ, ε, δ, γ, α, β` of a fictitious orbit (p. 130). Eliminating one letter after the
other, Euler finds `β = −344,680` (p. 133). « On account of the negative `β` », he concludes, the
orbit of the comet is a hyperbola.

**What this file proves.** The six equations of p. 130 have one solution, and in it `β` is positive,
between 67 and 68 (`page_133`, `solution`). By Euler's own criterion the orbit is then an ellipse.
The values which he prints do not satisfy the equations: they leave more than 59000 in the fourth
(`printed_values`).

**Limits.** The equations are taken as printed. The transcription notes that some of their
coefficients look wrong: 483 in the first should be near 1483. With 1483 `β` is positive too
(`with_1483`). How the equations follow from the observations is not treated.
-/

namespace Euler.E066Orbit

/-- **p. 130**: the six equations. `c` is the coefficient of `ζ` in the first, printed 483. -/
def System (c ζ ε δ γ α β : ℚ) : Prop :=
  c * ζ + 9383 * ε - 6366 * δ - 46 * γ + 335 * α + 4220 * β - 41000 = 0 ∧
  1550 * ζ + 6116 * ε - 3716 * δ - 130 * γ + 179 * α + 3620 * β - 124000 = 0 ∧
  1260 * ζ - 1566 * ε + 6866 * δ - 88 * γ - 495 * α - 1380 * β - 421000 = 0 ∧
  1517 * ζ + 3883 * ε - 1233 * δ - 188 * γ + 63 * α + 2640 * β - 156000 = 0 ∧
  1257 * ζ - 1566 * ε + 5583 * δ - 86 * γ - 459 * α - 1100 * β - 378000 = 0 ∧
  1140 * ζ - 1817 * ε + 1733 * δ - 544 * γ - 250 * α + 560 * β - 131000 = 0

/-- **p. 133**: in every solution of the six equations `β` is positive. The page has
`β = −344,680`, and concludes from the sign that the orbit is a hyperbola. -/
@[euler "E066, 133"]
theorem page_133 {ζ ε δ γ α β : ℚ} (h : System 483 ζ ε δ γ α β) : 67 < β ∧ β < 68 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> linarith

/-- With the coefficient 1483 in the first equation `β` is positive as well. -/
@[euler "E066, 133"]
theorem with_1483 {ζ ε δ γ α β : ℚ} (h : System 1483 ζ ε δ γ α β) : 96 < β ∧ β < 97 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor <;> linarith

/-- The equations have a solution. -/
@[euler "E066, 133"]
theorem solution : ∃ ζ ε δ γ α β : ℚ, System 483 ζ ε δ γ α β :=
  ⟨3526345845660875 / 220306125441342,
    4102633649927875 / 220306125441342,
    6434121262731125 / 220306125441342,
    46215879565013125 / 220306125441342,
    -151819058747543125 / 220306125441342,
    302062913663875 / 4473220821144,
    by norm_num [System]⟩

/-- **p. 133**: the values printed do not satisfy the equations of p. 130. In the fourth they leave
more than 59000. -/
@[euler "E066, 133"]
theorem printed_values : (1517 * 311.44 + 3883 * 101.755 - 1233 * (-81.345) - 188 * (-346.889) +
    63 * (-424.125) + 2640 * (-344.680) - 156000 : ℚ) < -59000 := by norm_num

end Euler.E066Orbit
