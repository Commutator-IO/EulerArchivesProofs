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
# Euler, E231: the angles at a corner of a pyramid (§ 22, p. 160)

Leonhard Euler, « Demonstratio nonnullarum insignium proprietatum, quibus solida hedris planis
inclusa sunt praedita », Novi Commentarii academiae scientiarum Petropolitanae 4 (1758), pp.
140–160.

**What the page states.** For the volume of a pyramid to be real, of the three plane angles that
meet at a corner any two together must be greater than the third.

**What this file proves.** Another condition is wanted: the three together are never more than four
right angles (`angle_sum_le`). So no corner has three angles of `130°`, though any two of them are
greater than the third (`page_160`).

**Limits.** That the two conditions together are enough is not proved.
-/

namespace Euler.E231

open InnerProductGeometry

/-- Three directions from a point make angles whose sum is at most four right angles. -/
@[euler "E231, 160"]
theorem angle_sum_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y z : V) :
    angle x y + angle x z + angle y z ≤ 2 * Real.pi := by
  have h := angle_le_angle_add_angle y (-x) z
  rw [angle_neg_right, angle_neg_left, angle_comm y x] at h
  linarith

/-- **p. 160, § 22**: three angles of `130°`. -/
@[euler "E231, 160"]
theorem page_160 : (130 : ℝ) < 130 + 130 ∧ ¬ ∃ x y z : EuclideanSpace ℝ (Fin 3),
    angle x y = 130 * (Real.pi / 180) ∧ angle x z = 130 * (Real.pi / 180) ∧
      angle y z = 130 * (Real.pi / 180) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨x, y, z, h1, h2, h3⟩
  have := angle_sum_le x y z
  rw [h1, h2, h3] at this
  linarith [Real.pi_pos]

end Euler.E231
