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
# Euler, E418: two slips of calculation in the theory of the Moon (pp. 223, 263)

Leonhard Euler, « Theoria motuum lunae, nova methodo pertractata », St. Petersburg 1772.

**What the pages state.** On p. 223 the equation for `d` has the constant `−0,0376`. On p. 263 the
products of `0,11523` by `0,02644`, `0,05253` and `0,04095` are `0,03047`, `0,06053` and `0,04719`.

**What this file proves.** The three products are `0,00305`, `0,00605` and `0,00472` (`page_263`).
The constant is that of the next column; with that of its own column, `−0,1790`, the same
elimination gives `d = −0,1765` and not `−0,0353` (`page_223`).

**Limits.** The constant of the right column and the value `b = 1,3640` are taken from § 225 and
from the note of the transcription.
-/

namespace Euler.E418

/-- **p. 263**: the three products. -/
@[euler "E418, 263"]
theorem page_263 : |(0.11523 * 0.02644 : ℚ) - 0.00305| < 0.00001 ∧
    |(0.11523 * 0.05253 : ℚ) - 0.00605| < 0.00001 ∧
    |(0.11523 * 0.04095 : ℚ) - 0.00472| < 0.00001 := by
  norm_num [abs_lt]

/-- **p. 223**: the four equations of the page with the constant `N` in the second. For `b` near to
`1` the value of `d` is nearly `N + 0,0018b`. -/
@[euler "E418, 223"]
theorem elimination {N b δ d ζ f : ℝ} (hN : |N| < 1) (hb : |b| < 2)
    (h1 : δ = -0.2301 - 0.0048 * ζ + 0.0001 * b - 0.0031 * f)
    (h2 : d = N + 0.0048 * ζ + 0.0018 * b + 0.0040 * f)
    (h3 : ζ = -0.0060 - 0.0010 * δ + 0.0002 * d)
    (h4 : f = 0.0010 - 0.0001 * δ + 0.0006 * d) : |d - (N + 0.0018 * b)| < 0.0001 := by
  rw [abs_lt] at *
  constructor <;> linarith [hN.1, hN.2, hb.1, hb.2]

/-- **p. 223**: the two values of `d`. -/
@[euler "E418, 223"]
theorem page_223 : |(-0.1790 + 0.0018 * 1.3640 : ℚ) + 0.1765| < 0.0001 ∧
    |(-0.0376 + 0.0018 * 1.3662 : ℚ) + 0.0351| < 0.0001 := by
  norm_num [abs_lt]

end Euler.E418
