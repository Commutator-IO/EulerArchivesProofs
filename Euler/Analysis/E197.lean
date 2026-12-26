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
# Euler, E197: a constant that matters (§ XII, p. 178)

Leonhard Euler, « Harmonie entre les principes généraux de repos et de mouvement de M. de
Maupertuis », Mémoires de l'académie des sciences de Berlin 7 (1753), pp. 169–198.

**What the page states.** The living force is `Muu = Const. − Φ`, where `Φ` is the effort. If
`∫Φ dt` is a maximum or a minimum, `∫Muu dt = ∫Mu ds` is one too, since the term `Const.·t` does not
count.

**What this file proves.** Without forces `Φ` is constant and may be put `= 0`. Then `∫Φ dt` is the
same on every path, while `∫Mu ds` is least on the straight line only (`page_178`). The times on the
paths are different, and `Const.·t` with them (`times`).

**Limits.** The paths compared are those of two straight pieces.
-/

namespace Euler.E197

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [StrictConvexSpace ℝ V]

/-- **p. 178**: the action `∫Mu ds` on the path from `a` by `c` to `b`, with the constant speed `u`.
-/ def action (M u : ℝ) (a c b : V) : ℝ := M * u * (dist a c + dist c b)

/-- The time on the same path. -/
noncomputable def time (u : ℝ) (a c b : V) : ℝ := (dist a c + dist c b) / u

/-- **p. 178**: the action is greater than on the straight line for every point `c` that is not
between `a` and `b`; the integral of the effort, `0·t`, is the same. -/
@[euler "E197, 178"]
theorem page_178 {M u : ℝ} (hM : 0 < M) (hu : 0 < u) {a b c : V} (h : ¬ Wbtw ℝ a c b) :
    0 * time u a c b = 0 * time u a a b ∧ action M u a a b < action M u a c b := by
  refine ⟨by ring, ?_⟩
  have h1 := (dist_triangle a c b).lt_of_ne fun e ↦ h (dist_add_dist_eq_iff.1 e.symm)
  unfold action
  rw [dist_self, zero_add]
  exact mul_lt_mul_of_pos_left h1 (by positivity)

/-- **p. 178**: `∫Muu dt = Const.·t − ∫Φ dt`, where `t` is not the same for the two paths. -/
@[euler "E197, 178"]
theorem times {M u : ℝ} (hu : 0 < u) {a b c : V} (h : ¬ Wbtw ℝ a c b) :
    action M u a c b = M * u ^ 2 * time u a c b ∧ time u a a b < time u a c b := by
  have h1 := (dist_triangle a c b).lt_of_ne fun e ↦ h (dist_add_dist_eq_iff.1 e.symm)
  unfold action time
  constructor
  · field_simp
  · rw [dist_self, zero_add]
    exact div_lt_div_of_pos_right h1 hu

end Euler.E197
