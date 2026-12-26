/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-! # Euler and Fuss, E473: the price of a widow's pension (§§ 8–12, 26, 33, pp. 10–13, 25, 31 and
Table I)

Nicolas Fuss, under the direction of Leonhard Euler, « Éclaircissemens sur les établissemens
publics en faveur tant des veuves que des morts », St. Petersburg: Imprimerie de l'Académie
Impériale des Sciences (1776), pp. 1–72.

**What the pages state.** Of `1000` children `1000 (n)` are living after `n` years, by the table of
p. 7. A husband of `a` years buys for his wife of `b` years a pension of `100` roubles a year, to
be paid after his death as long as she lives. The money yields six per cent. The first general
table gives the price `173 R. 31 C.` for `a = 25`, `b = 35` and `170 R. 66 C.` for `a = 20`,
`b = 30`.

**What this file proves.** By the rule of §§ 8–12, summed year by year, the price is between `198`
and `199` roubles in the first case and between `186` and `187` in the second (`price_25_35`,
`price_20_30`). The book replaces the years by steps of five; the difference does not come from
that, but from one value in the table of § 26, printed `34,74608` where the formula gives `32,427`
(`section_26`).

**Limits.** The computation is exact, from the numbers of the table of p. 7, which is taken as it
is. -/

namespace Euler.E473

/-- The table of p. 7: of `1000` born together, the number still living after `1`, `2`, …, `95`
years. -/
def living : Array ℕ := #[1000,
    804, 768, 736, 709, 688, 676, 664, 653, 646, 639, 633, 627, 621, 616, 611, 606, 601,
    596, 590, 584, 577, 571, 565, 559, 552, 544, 535, 525, 516, 507, 499, 490, 482, 475,
    468, 461, 454, 446, 439, 432, 426, 420, 413, 406, 400, 393, 386, 378, 370, 362, 354,
    345, 336, 327, 319, 310, 301, 291, 282, 273, 264, 254, 245, 235, 225, 215, 205, 195,
    185, 175, 165, 155, 145, 135, 125, 114, 104, 93, 82, 72, 63, 54, 46, 39, 32, 26, 20, 15,
    11, 8, 6, 4, 3, 2, 1]

/-- The fraction `(n)` of the book, `0` after `95` years. -/
def frac (n : ℕ) : ℚ := (living.getD n 0 : ℚ) / 1000

/-- The present price, at six per cent, of a pension of `100` a year to a wife of `b` years after
the death of her husband of `a` years. In the year `n` it is paid with the probability that she
lives and he does not (§§ 8–10). -/
def price (a b : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 1 95, 100 * (frac (b + n) / frac b) * (1 - frac (a + n) / frac a) *
    (100 / 106) ^ n

/-- Husband 25, wife 35: the printed price is `173,31`. -/
@[euler "E473, 31"]
theorem price_25_35 : 198 < price 25 35 ∧ price 25 35 < 199 := by
  decide +kernel

/-- Husband 20, wife 30: the printed price is `170,66`. -/
@[euler "E473, 31"]
theorem price_20_30 : 186 < price 20 30 ∧ price 20 30 < 187 := by
  decide +kernel

/-- § 26, the table for `a = b − 10`, the line `b = 35`: `V = 5 (b+3) k^{n−2} (b−7)` with `n = 59`
is `32,427`, not `34,74608`. -/
@[euler "E473, 25"]
theorem section_26 : |5 * frac 38 * (106 / 100) ^ 57 * frac 28 - 32.427| < 0.001 := by
  decide +kernel

end Euler.E473
