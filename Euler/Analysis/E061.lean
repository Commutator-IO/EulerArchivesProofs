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
# Euler, E61: the last polynomial for the sums of powers (p. 192)

Leonhard Euler, « De summis serierum reciprocarum ex potestatibus numerorum naturalium ortarum
dissertatio altera », Miscellanea Berolinensia 7 (1743), pp. 172–192.

**What the page states.** The derivatives of `Q` lead to polynomials in `y`, each found from the one
before. The seventh is `64y⁶ + 1824y⁴ + 2880y² + 272`, and the eighth is made of it with the factors
`7`, `5`, `3` in the second row.

**What this file proves.** The law is that `f`, with the factor `n`, is followed by
`n y f + (1 − yy) f'`. This makes the factors `6`, `4`, `2`, and the polynomial
`128y⁷ + 7680y⁵ + 24576y³ + 7936y` (`page_192`). For `y = 1` it is `1·2·3···8 = 40320`, as it must
be; the printed one gives `45088` (`at_one`).
-/

namespace Euler.E061

open Polynomial in
/-- **p. 192**: the polynomial that follows the seventh. -/
@[euler "E61, 192"]
theorem page_192 : 8 * X * (64 * X ^ 6 + 1824 * X ^ 4 + 2880 * X ^ 2 + 272 : ℤ[X]) +
      (1 - X ^ 2) * derivative (64 * X ^ 6 + 1824 * X ^ 4 + 2880 * X ^ 2 + 272 : ℤ[X]) =
    2 * 64 * X ^ 7 + (4 * 1824 + 6 * 64) * X ^ 5 + (6 * 2880 + 4 * 1824) * X ^ 3 +
      (8 * 272 + 2 * 2880) * X := by
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [map_natCast]
  push_cast
  ring

/-- **p. 192**: the values for `y = 1`, with the right factors and with the printed ones. -/
@[euler "E61, 192"]
theorem at_one : 2 * 64 + (4 * 1824 + 6 * 64) + (6 * 2880 + 4 * 1824) + (8 * 272 + 2 * 2880) =
      Nat.factorial 8 ∧
    2 * 64 + (4 * 1824 + 7 * 64) + (6 * 2880 + 5 * 1824) + (8 * 272 + 3 * 2880) = 45088 := by
  decide

end Euler.E061
