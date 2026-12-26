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
# Euler, E419: the equation of a developable surface (§ 54, p. 34)

Leonhard Euler, « De solidis quorum superficiem in planum explicare licet », Novi Commentarii
academiae scientiarum Petropolitanae 16 (1772), pp. 3–34.

**What the page states.** The equations `y = 2Φ + 3Φ²x` and `z = Φ² + 2Φ³x` give a surface that can
be laid out in a plane. The elimination of `Φ`, Euler says, gives
`4y³x + 72y²xxz − yy − 18yxz + 27xxzz + 2z = 0`.

**What this file proves.** This is not the result: the point `(1, 5, 3)`, got from `Φ = 1`, does not
satisfy it (`printed`). The surface is given by `4y³x + yy − 18yxz − 27xxzz − 4z = 0`, exactly: each
of its points is satisfied by some `Φ` (`elimination`).
-/

namespace Euler.E419

/-- **§ 54**: the printed equation fails at the point given by `Φ = 1` and `x = 1`. -/
@[euler "E419, 34"]
theorem printed : ∃ Φ x y z : ℝ, y = 2 * Φ + 3 * Φ ^ 2 * x ∧ z = Φ ^ 2 + 2 * Φ ^ 3 * x ∧
    4 * y ^ 3 * x + 72 * y ^ 2 * x ^ 2 * z - y ^ 2 - 18 * y * x * z + 27 * x ^ 2 * z ^ 2 +
      2 * z ≠ 0 :=
  ⟨1, 1, 5, 3, by norm_num, by norm_num, by norm_num⟩

/-- **§ 54, put right**: a point is on the surface if and only if it satisfies the corrected
equation. -/
@[euler "E419, 34"]
theorem elimination (x y z : ℝ) :
    (∃ Φ : ℝ, y = 2 * Φ + 3 * Φ ^ 2 * x ∧ z = Φ ^ 2 + 2 * Φ ^ 3 * x) ↔
      4 * y ^ 3 * x + y ^ 2 - 18 * y * x * z - 27 * x ^ 2 * z ^ 2 - 4 * z = 0 := by
  constructor
  · rintro ⟨Φ, rfl, rfl⟩
    ring
  · intro h
    by_cases hD : 3 * x * y + 1 = 0
    · -- here the quadratic for `Φ` has a double root
      have hx : x ≠ 0 := by
        rintro rfl
        norm_num at hD
      have hy : y = -1 / (3 * x) := by
        field_simp
        linarith
      have hz : z = 1 / (27 * x ^ 2) := by
        have h2 : (27 * x ^ 2 * z - 1) ^ 2 = 0 := by
          rw [hy] at h
          field_simp at h
          linear_combination -h
        have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
        field_simp
        linarith
      refine ⟨-1 / (3 * x), ?_, ?_⟩
      · rw [hy]
        field_simp
        ring
      · rw [hz]
        field_simp
        ring
    · have hD' : 6 * x * y + 2 ≠ 0 := fun h' ↦ hD (by linarith)
      generalize hE : 6 * x * y + 2 = D at hD'
      refine ⟨(y + 9 * x * z) / D, ?_, ?_⟩
      · field_simp
        rw [← hE]
        linear_combination 9 * x * h
      · field_simp
        rw [← hE]
        linear_combination -(-54 * x ^ 2 * z + 2) * h

end Euler.E419
