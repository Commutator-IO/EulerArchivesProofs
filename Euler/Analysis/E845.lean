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
# Euler, E845: the case N = 1 of an equation of dioptrics (§ 82, p. 638)

Leonhard Euler, « Sept chapitres d'un ouvrage de dioptrique », Opera postuma mathematica et physica
2 (1862), pp. 605–667.

**What the page states.** The equation is `ααβ + aαβ + Na(ss − 2αs + αα + βs − αβ) = 0`, to be
solved for `α`. The case `N = 1` is impossible, since `(N − 1)²aβ` must be greater than
`4Ns(a + s + β)`.

**What this file proves.** With `N = 1`, `a = s = 1`, `β = −1/2` both `α = 2 + √3` and `α = 2 − √3`
satisfy the equation (`solutions`). The page takes `β` to be positive without saying so; then the
case is impossible indeed (`impossible`).
-/

namespace Euler.E845

/-- **p. 638, § 82**: `N = 1`, with `β` negative. -/
@[euler "E845, 638"]
theorem solutions : ∀ α ∈ ({2 + √3, 2 - √3} : Set ℝ),
    α * α * (-1 / 2) + 1 * α * (-1 / 2) +
      1 * 1 * (1 * 1 - 2 * α * 1 + α * α + -1 / 2 * 1 - α * (-1 / 2)) = 0 := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rintro α (rfl | rfl)
  · linear_combination 1 / 2 * h
  · linear_combination 1 / 2 * h

/-- **p. 638, § 82**: `N = 1`, with `β` positive. -/
@[euler "E845, 638"]
theorem impossible {a s β α : ℝ} (ha : 0 < a) (hs : 0 < s) (hβ : 0 < β) :
    α * α * β + a * α * β + 1 * a * (s * s - 2 * α * s + α * α + β * s - α * β) ≠ 0 := by
  have h : α * α * β + a * α * β + 1 * a * (s * s - 2 * α * s + α * α + β * s - α * β) =
      α ^ 2 * β + a * (α - s) ^ 2 + a * β * s := by ring
  rw [h]
  positivity

end Euler.E845
