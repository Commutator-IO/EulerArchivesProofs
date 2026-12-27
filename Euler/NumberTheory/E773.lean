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
# Euler, E773: `a²x² + b²y²` and `a²y² + b²x²` both squares (§§ 2, 19, 20)

Leonhard Euler, « Solutio problematis difficillimi, quo hae duae formulae: aaxx + bbyy &
aayy + bbxx quadrata reddi debent », Mémoires de l'académie des sciences de St.-Pétersbourg 11
(1830; presented 3 July 1780), pp. 12–30.

**What the pages state.** `a = 5`, `b = 3`, `x = 7`, `y = 4` is a solution (p. 13). On p. 22, for a
square `n`, `v = -4(n + 1)/(n - 8)` and `z = -3n/(n - 2)` give, by `p/r = v` and
`q/r = s/r = v - z`, a solution with `a/b = 2rs√n/(p² - q²)` and `x/y = rs√n/(pq)`. For `n = 9/4`
Euler finds `v = 52/23`, then takes `p = 53`, and ends with `a = 23·673`, `b = 242·620`,
`x = 3·23`, `y = 2·53`.

**What this file proves.** The rule is right for every square `n` (`solution`). The four numbers
printed are not a solution (`printed_false`): the second form is a square, the first is not. With
`p = 52` they become `a = 15479`, `b = 150075`, `x = 69`, `y = 104`, a solution (`corrected`),
which is the one the rule gives (`corrected_eq_rule`).

**Limits.** Euler's derivation of the values of `v` and `z`, and his other solutions, are left out.
-/

namespace Euler.E773

/-- Both forms are squares. -/
def Solves {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  IsSquare (a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2) ∧ IsSquare (a ^ 2 * y ^ 2 + b ^ 2 * x ^ 2)

/-- The solution of p. 13. -/
@[euler "E773, 13"]
theorem first_solution : Solves (5 : ℤ) 3 7 4 :=
  ⟨⟨37, by norm_num⟩, ⟨29, by norm_num⟩⟩

section Rule

variable {R : Type*} [CommRing R] (m : R)

/-- The number `p` of § 20, cleared of denominators, for `n = m²`. -/
def p : R := -4 * (m ^ 2 + 1) * (m ^ 2 - 2)

/-- The number `r` of § 20, cleared of denominators, for `n = m²`. -/
def r : R := (m ^ 2 - 8) * (m ^ 2 - 2)

/-- The number `q = s` of § 20, cleared of denominators, for `n = m²`. -/
def q : R := 8 - 20 * m ^ 2 - m ^ 4

/-- **Euler's rule** (§ 20) gives a solution for every square `n = m²`. -/
@[euler "E773, 22"]
theorem solution : Solves (2 * r m * q m * m) (p m ^ 2 - q m ^ 2) (r m * m) (p m) := by
  constructor
  · refine ⟨2 * m ^ 2 * (m ^ 2 - 8) * (m ^ 2 - 2) *
      (m ^ 8 + 10 * m ^ 6 + 258 * m ^ 4 - 320 * m ^ 2 + 160), ?_⟩
    unfold p q r
    ring
  · refine ⟨r m * m * (p m ^ 2 + q m ^ 2), ?_⟩
    ring

end Rule

/-- **The printed numbers are not a solution**, though the second form is a square. -/
@[euler "E773, 22"]
theorem printed_false :
    ¬ Solves (23 * 673 : ℤ) (242 * 620) (3 * 23) (2 * 53) ∧
      IsSquare ((23 * 673 : ℤ) ^ 2 * (2 * 53) ^ 2 + (242 * 620) ^ 2 * (3 * 23) ^ 2) := by
  refine ⟨fun h ↦ ?_, ⟨10481974, by norm_num⟩⟩
  obtain ⟨t, ht⟩ := h.1
  have h1 : t * t = |t| * |t| := (abs_mul_abs_self t).symm
  rw [h1] at ht
  have h2 : 15940062 < |t| := by nlinarith [abs_nonneg t]
  have h3 : |t| < 15940063 := by nlinarith [abs_nonneg t]
  omega

/-- The numbers put right, with `p = 52`. -/
@[euler "E773, 22"]
theorem corrected : Solves (15479 : ℤ) 150075 69 104 :=
  ⟨⟨15644301, by norm_num⟩, ⟨10479559, by norm_num⟩⟩

/-- They are those of the rule for `n = 9/4`: the same ratios `a/b` and `x/y`. -/
@[euler "E773, 22"]
theorem corrected_eq_rule :
    (2 * r (3 / 2) * q (3 / 2) * (3 / 2)) / (p (3 / 2) ^ 2 - q (3 / 2) ^ 2) =
        (-15479 / 150075 : ℚ) ∧
      r (3 / 2) * (3 / 2) / p (3 / 2) = (69 / 104 : ℚ) := by
  unfold p q r
  norm_num

end Euler.E773
