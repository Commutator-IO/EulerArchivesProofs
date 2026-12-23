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
# Euler, E775: two numbers whose sum, more or less the square of either, is a square (§ 1, p. 46)

Leonhard Euler, « De binis numeris quorum summa sive aucta sive minuta tam unius quam alterius
quadrato producat quadrata », Mémoires de l'Académie Impériale des Sciences de St. Pétersbourg 11
(presented 1780, printed 1830), pp. 46–48.

**What the page states.** Two numbers `x/z`, `y/z` are sought such that `(x + y)z ± xx` and
`(x + y)z ± yy` are squares. Euler gives `x = 9028`, `y = 3124`, `z = 5·37²·61²/(2·49·31)`, « which
are without doubt the least ».

**What this file proves.** His numbers are a solution (`euler_solution`), but not the least:
`x = 2448`, `y = 4032`, `z = 3757` is another (`smaller_solution`), and the terms of its fractions
are much smaller than those of his, whose least common denominator is `25470245` (`euler_lowest`,
`smaller_lowest`).

**Limits.** That there is no solution smaller still is not proved.
-/

namespace Euler.E775

/-- The four conditions of **§ 1**, for the numbers `a = x/z` and `b = y/z`. -/
def Solution (a b : ℚ) : Prop :=
  IsSquare (a + b + a ^ 2) ∧ IsSquare (a + b - a ^ 2) ∧
    IsSquare (a + b + b ^ 2) ∧ IsSquare (a + b - b ^ 2)

/-- Euler's two numbers. -/
def eulerZ : ℚ := 5 * 37 ^ 2 * 61 ^ 2 / (2 * 49 * 31)

/-- Euler's solution is right. -/
@[euler "E775, 46"]
theorem euler_solution : Solution (9028 / eulerZ) (3124 / eulerZ) := by
  refine ⟨⟨6 * 37 * 61 / eulerZ, ?_⟩, ⟨2 * 37 * 61 / eulerZ, ?_⟩, ⟨10566 / eulerZ, ?_⟩,
    ⟨9598 / eulerZ, ?_⟩⟩ <;> norm_num [eulerZ]

/-- A solution in smaller numbers. -/
@[euler "E775, 46"]
theorem smaller_solution : Solution (2448 / 3757) (4032 / 3757) :=
  ⟨⟨5508 / 3757, by norm_num⟩, ⟨4284 / 3757, by norm_num⟩, ⟨6372 / 3757, by norm_num⟩,
    ⟨2844 / 3757, by norm_num⟩⟩

/-- Euler's two numbers with their least common denominator, `25470245`. -/
@[euler "E775, 46"]
theorem euler_lowest : 9028 / eulerZ = 27427064 / 25470245 ∧
    3124 / eulerZ = 9490712 / 25470245 ∧
    Nat.gcd (Nat.gcd 27427064 9490712) 25470245 = 1 := by
  norm_num [eulerZ]

/-- The three terms `2448`, `4032`, `3757` are smaller than each of Euler's. -/
@[euler "E775, 46"]
theorem smaller_lowest : Nat.gcd (Nat.gcd 2448 4032) 3757 = 1 ∧
    max 2448 (max 4032 3757) < min 27427064 (min 9490712 25470245) := by
  decide

end Euler.E775
