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
# Euler, E774: two numbers of the form `xy(x⁴ − y⁴)` with a square quotient (§§ 11–32, pp. 35–45)

Leonhard Euler, « Investigatio binorum numerorum formae `xy(x⁴ − y⁴)`, quorum productum sive quotus
sit quadratum », Mémoires de l'Académie impériale des sciences de St. Pétersbourg 11 (1830),
pp. 31–45.

**What the pages state.** P. 36: with `p = (a + b)(a + 2b)`, `q = b(3b − a)`, `r = 4b(a + 2b)`,
`s = aa + 4ab − bb` the quotient of `pq(p⁴ − q⁴)` by `rs(r⁴ − s⁴)` is
`(aa + bb)/(4(a + 7b)(3b + a))`; so `(t + 3)(t + 7)(tt + 1)`, with `t = a/b`, must be a square.
P. 39: fifteen values of `t`. P. 44: `(pp + qq)(rr + ss)/(2pq(rr − ss))` and
`(pp + qq)(rr + ss)/(2rs(pp − qq))` solve the problem of E405; three solutions, and a fourth on
p. 45.

**What this file proves.** The quotient (`page_36`), the rule of p. 44 (`page_44`), fourteen of the
fifteen values and the fifteenth, `503/329`, with the other sign: `−503/329` (`page_39`,
`put_right_39`). The first, second and fourth solutions are right (`first_44`, `second_44`,
`page_45`). In the third one the second number is wrong: `221 = 13·17` was read as `21` on p. 42
and carried into the result. The right number is `37²·577²/(2·528·599²)` (`put_right_44`); with the
printed one the first condition fails (`third_44`).

**Limits.** The method of §§ 14–16, which derives new values from known ones, is not formalised.
-/

namespace Euler.E774

/-- **§ 3, p. 32**: the four conditions of the problem of E405. -/
def Good (x y : ℚ) : Prop :=
  IsSquare (x * y + (x + y)) ∧ IsSquare (x * y - (x + y)) ∧ IsSquare (x * y + (x - y)) ∧
    IsSquare (x * y - (x - y))

/-- **§ 12, p. 36**: the quotient, in the form of a product. -/
@[euler "E774, 36"]
theorem page_36 (a b p q r s : ℚ) (hp : p = (a + b) * (a + 2 * b)) (hq : q = b * (3 * b - a))
    (hr : r = 4 * b * (a + 2 * b)) (hs : s = a ^ 2 + 4 * a * b - b ^ 2) :
    p * q * (p ^ 4 - q ^ 4) * (4 * (a + 7 * b) * (3 * b + a)) =
      r * s * (r ^ 4 - s ^ 4) * (a ^ 2 + b ^ 2) := by
  subst hp hq hr hs
  ring

/-- **§ 30, p. 44**: the rule. -/
@[euler "E774, 44"]
theorem page_44 {p q r s : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (h1 : p ^ 2 - q ^ 2 ≠ 0) (h2 : r ^ 2 - s ^ 2 ≠ 0)
    (h : IsSquare (p * q * (p ^ 4 - q ^ 4) * (r * s * (r ^ 4 - s ^ 4)))) :
    Good ((p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) / (2 * p * q * (r ^ 2 - s ^ 2)))
      ((p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) / (2 * r * s * (p ^ 2 - q ^ 2))) := by
  obtain ⟨m, hm⟩ := h
  have h3 : p * q * r * s * (p ^ 2 - q ^ 2) * (r ^ 2 - s ^ 2) ≠ 0 := by positivity
  set K := p * q * r * s * (p ^ 2 - q ^ 2) * (r ^ 2 - s ^ 2) with hK
  have key (e : ℚ) (d : ℚ)
      (hd : (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) + 2 * e = d ^ 2) :
      (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) * ((p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) + 2 * e) / (4 * K) =
        m * d / (2 * K) * (m * d / (2 * K)) := by
    rw [hd]
    field_simp
    linear_combination (4 * d ^ 2) * hm
  refine ⟨⟨_, Eq.trans ?_ (key (r * s * (p ^ 2 - q ^ 2) + p * q * (r ^ 2 - s ^ 2))
    ((p * r - q * s) + (p * s + q * r)) (by ring))⟩,
    ⟨_, Eq.trans ?_ (key (-(r * s * (p ^ 2 - q ^ 2) + p * q * (r ^ 2 - s ^ 2)))
    ((p * r - q * s) - (p * s + q * r)) (by ring))⟩,
    ⟨_, Eq.trans ?_ (key (r * s * (p ^ 2 - q ^ 2) - p * q * (r ^ 2 - s ^ 2))
    ((p * r + q * s) + (p * s - q * r)) (by ring))⟩,
    ⟨_, Eq.trans ?_ (key (-(r * s * (p ^ 2 - q ^ 2) - p * q * (r ^ 2 - s ^ 2)))
    ((p * r + q * s) - (p * s - q * r)) (by ring))⟩⟩ <;>
  · rw [hK]; field_simp; ring

/-- **§ 13, p. 36**: the condition on `t`. -/
def Fit (t : ℚ) : Prop := IsSquare ((t + 3) * (t + 7) * (t ^ 2 + 1))

/-- **§ 20, p. 39**: the values I to XIV. -/
@[euler "E774, 39"]
theorem page_39 : ∀ t ∈ [2, -2, -82 / 11, 262 / 649, -3 / 4, -35 / 12, 25 / 312, -3, -1 / 3,
    -41 / 3, 267 / 31, -7, 1, (-17 / 7 : ℚ)], Fit t := by
  unfold Fit
  decide +kernel

/-- **§ 20, p. 39, put right**: the value XV, printed `503/329`, has the wrong sign. -/
@[euler "E774, 39"]
theorem put_right_39 : Fit (-503 / 329) ∧ ¬ Fit (503 / 329) := by
  unfold Fit
  decide +kernel

/-- **§ 31, p. 44**: the first solution. -/
@[euler "E774, 44"]
theorem first_44 : Good (13 * 29 ^ 2 / (8 * 9 ^ 2)) (5 * 29 ^ 2 / (32 * 11 ^ 2)) := by
  unfold Good
  decide +kernel

/-- **§ 31, p. 44**: the second solution. -/
@[euler "E774, 44"]
theorem second_44 : Good (13 ^ 2 * 53 ^ 2 / (3 * 4 * 7 * 59 ^ 2))
    (37 * 13 ^ 2 * 53 ^ 2 / (3 * 7 * 4 ^ 2 * 5 ^ 2 * 19 ^ 2)) := by
  unfold Good
  decide +kernel

/-- **§ 31, p. 44, put right**: the third solution. -/
@[euler "E774, 44"]
theorem put_right_44 :
    Good (5 * 13 * 17 * 37 ^ 2 * 577 ^ 2 / (11 * 24 * 7 ^ 2 * 23 ^ 2 * 71 ^ 2))
      (37 ^ 2 * 577 ^ 2 / (2 * 528 * 599 ^ 2)) := by
  unfold Good
  decide +kernel

/-- **§ 31, p. 44**: the second number of the third solution as printed, `577` or `577²` in the
numerator, does not satisfy the first condition. -/
@[euler "E774, 44"]
theorem third_44 :
    ¬ Good (5 * 13 * 17 * 37 ^ 2 * 577 ^ 2 / (11 * 24 * 7 ^ 2 * 23 ^ 2 * 71 ^ 2))
      (13 * 17 * 37 ^ 2 * 577 / (6 * 7 * 528 * 599 ^ 2)) ∧
    ¬ Good (5 * 13 * 17 * 37 ^ 2 * 577 ^ 2 / (11 * 24 * 7 ^ 2 * 23 ^ 2 * 71 ^ 2))
      (13 * 17 * 37 ^ 2 * 577 ^ 2 / (6 * 7 * 528 * 599 ^ 2)) := by
  unfold Good
  decide +kernel

/-- **§ 32, p. 45**: the fourth solution. The second figure of `65519` is doubtful on the scan
(`65319`); the numbers of the same page give `65519`. -/
@[euler "E774, 45"]
theorem page_45 :
    Good (5 * 17 * 61 * 97 * 313 ^ 2 * 1312897 ^ 2 /
        (3 * 11 * 13 * 59 * 4 ^ 2 * 31 ^ 2 * 47 ^ 2 * 337 ^ 2 * 911 ^ 2))
      (313 ^ 2 * 1312897 ^ 2 / (3 * 11 * 13 * 8 ^ 2 * 59 * 65519 ^ 2)) := by
  unfold Good
  decide +kernel

end Euler.E774
