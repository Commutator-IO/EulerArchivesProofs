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
# Euler, E697: surfaces with equal normals (§§ 1–2, pp. 41–42)

Leonhard Euler, « Investigatio superficierum quarum normales ad datum planum productae sint omnes
inter se aequales », Nova Acta academiae scientiarum imperialis Petropolitanae 10 (1797), pp. 41–46.

**What the pages state.** With `p = dz/dx`, `q = dz/dy` the normal continued to the plane is
`z√(1 + pp + qq) = a`. Euler puts `p = tan ω sin φ`, `q = tan ω cos φ`, so that `z = a cos ω`, and
divides by `tan ω`.

**What this file proves.** The plane `z = a` satisfies the condition (`page_42`). It is the case
`tan ω = 0`, and the only one with `ω = 0` everywhere (`only`), and is lost by the division.
-/

namespace Euler.E697

/-- **§ 1, p. 41**: the normals of the surface `z(x, y)` have the length `a`. -/
def EqualNormals (a : ℝ) (z : ℝ → ℝ → ℝ) : Prop := ∀ x y, ∃ p q : ℝ,
  HasDerivAt (fun x ↦ z x y) p x ∧ HasDerivAt (fun y ↦ z x y) q y ∧
    z x y * √(1 + p ^ 2 + q ^ 2) = a

/-- **p. 42**: the plane parallel to the given one, at the distance `a`. -/
@[euler "E697, 42"]
theorem page_42 (a : ℝ) : EqualNormals a fun _ _ ↦ a := fun x y ↦
  ⟨0, 0, hasDerivAt_const x a, hasDerivAt_const y a, by norm_num⟩

/-- **p. 42**: where `z = a cos ω`, `p = tan ω sin φ`, `q = tan ω cos φ` and `ω = 0` everywhere, the
surface is this plane. -/
@[euler "E697, 42"]
theorem only {a : ℝ} {z ω : ℝ → ℝ → ℝ} (h : ∀ x y, z x y = a * Real.cos (ω x y))
    (h0 : ∀ x y, ω x y = 0) : z = fun _ _ ↦ a := by
  funext x y
  rw [h, h0, Real.cos_zero, mul_one]

end Euler.E697
