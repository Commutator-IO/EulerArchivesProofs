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

The two conditions together are enough. Three angles, none above two right angles, are those of
three directions exactly when each is at most the sum of the two others and the three together are
at most four right angles (`angles_iff`). When this holds strictly the directions are not in one
plane, and there is a pyramid (`corner`).

**Known.** The theorem is Euclid's: *Elements*, XI, 20, 21 and 23. The proof here is by coordinates.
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

/-! ### The two conditions are enough -/

open Real

/-- The third direction, when the first is `(1, 0, 0)` and the second `(cos α, sin α, 0)`. -/
theorem exists_directions {α β γ h : ℝ} (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π)
    (hγ : γ ∈ Set.Icc 0 π) (hs : sin α ≠ 0)
    (hh : (h * sin α) ^ 2 + (cos γ - cos α * cos β) ^ 2 = (sin α * sin β) ^ 2) :
    ∃ x y z : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 ∧ angle x y = α ∧ angle x z = β ∧
      angle y z = γ ∧ (h ≠ 0 → LinearIndependent ℝ ![x, y, z]) := by
  set u := (cos γ - cos α * cos β) / sin α with hu
  have hu' : u * sin α = cos γ - cos α * cos β := div_mul_cancel₀ _ hs
  have hz : cos β ^ 2 + u ^ 2 + h ^ 2 = 1 := by
    rw [← hu'] at hh
    have : (h ^ 2 + u ^ 2 - sin β ^ 2) * sin α ^ 2 = 0 := by linear_combination hh
    have := (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hs)
    linear_combination this + sin_sq_add_cos_sq β
  have n1 : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have n2 : ‖(!₂[cos α, sin α, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have n3 : ‖(!₂[cos β, u, h] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, hz]
  refine ⟨!₂[1, 0, 0], !₂[cos α, sin α, 0], !₂[cos β, u, h], n1, ?_, ?_, ?_, fun h0 ↦ ?_⟩
  · rw [angle, n1, n2, ← arccos_cos hα.1 hα.2]
    simp [PiLp.inner_apply, Fin.sum_univ_three, arccos_cos hα.1 hα.2]
  · rw [angle, n1, n3, ← arccos_cos hβ.1 hβ.2]
    simp [PiLp.inner_apply, Fin.sum_univ_three, arccos_cos hβ.1 hβ.2]
  · rw [angle, n2, n3, ← arccos_cos hγ.1 hγ.2]
    congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    linear_combination hu'
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have e := fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hg
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp [Fin.sum_univ_three] at e0 e1 e2
    have g2 := e2.resolve_right h0
    simp [g2, hs] at e1
    simp [g2, e1] at e0
    intro i
    fin_cases i <;> simp [g2, e1, e0]

/-- The two conditions say that `cos γ` lies between `cos (α + β)` and `cos (α − β)`. -/
theorem cos_between {α β γ : ℝ} (hγ : γ ∈ Set.Icc 0 π) (h1 : α ≤ β + γ) (h2 : β ≤ α + γ)
    (h3 : γ ≤ α + β) (h4 : α + β + γ ≤ 2 * π) : cos (α + β) ≤ cos γ ∧ cos γ ≤ cos (α - β) := by
  constructor
  · rcases le_total (α + β) π with h | h
    · exact cos_le_cos_of_nonneg_of_le_pi hγ.1 h h3
    · rw [← cos_two_pi_sub (α + β)]
      exact cos_le_cos_of_nonneg_of_le_pi hγ.1 (by linarith) (by linarith)
  · rw [← cos_abs (α - β)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hγ.2 (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The strict form of `cos_between`. -/
theorem cos_between_lt {α β γ : ℝ} (hγ : γ ∈ Set.Icc 0 π) (h1 : α < β + γ) (h2 : β < α + γ)
    (h3 : γ < α + β) (h4 : α + β + γ < 2 * π) : cos (α + β) < cos γ ∧ cos γ < cos (α - β) := by
  constructor
  · rcases le_total (α + β) π with h | h
    · exact cos_lt_cos_of_nonneg_of_le_pi hγ.1 h h3
    · rw [← cos_two_pi_sub (α + β)]
      exact cos_lt_cos_of_nonneg_of_le_pi hγ.1 (by linarith) (by linarith)
  · rw [← cos_abs (α - β)]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hγ.2 (abs_lt.2 ⟨by linarith, by linarith⟩)

theorem factor (α β γ : ℝ) : (sin α * sin β) ^ 2 - (cos γ - cos α * cos β) ^ 2 =
    (cos γ - cos (α + β)) * (cos (α - β) - cos γ) := by
  rw [cos_add, cos_sub]
  ring

/-- **p. 160, § 22, completed**: three angles that satisfy both conditions strictly are those of the
corner of a pyramid. -/
@[euler "E231, 160"]
theorem corner {α β γ : ℝ} (h1 : α < β + γ) (h2 : β < α + γ) (h3 : γ < α + β)
    (h4 : α + β + γ < 2 * π) : ∃ x y z : EuclideanSpace ℝ (Fin 3),
      angle x y = α ∧ angle x z = β ∧ angle y z = γ ∧ LinearIndependent ℝ ![x, y, z] := by
  have hα : α ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
  have hβ : β ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
  have hγ : γ ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc := cos_between_lt hγ h1 h2 h3 h4
  have hD : 0 < (sin α * sin β) ^ 2 - (cos γ - cos α * cos β) ^ 2 := by
    rw [factor]
    exact mul_pos (sub_pos.2 hc.1) (sub_pos.2 hc.2)
  obtain ⟨x, y, z, -, e1, e2, e3, e4⟩ := exists_directions
    (h := √((sin α * sin β) ^ 2 - (cos γ - cos α * cos β) ^ 2) / sin α) hα hβ hγ hs.ne' (by
      rw [div_mul_cancel₀ _ hs.ne', sq_sqrt hD.le]
      ring)
  exact ⟨x, y, z, e1, e2, e3, e4 (div_ne_zero (sqrt_pos.2 hD).ne' hs.ne')⟩

/-- **p. 160, § 22, completed**: the angles that three directions from a point can make. -/
@[euler "E231, 160"]
theorem angles_iff {α β γ : ℝ} (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π)
    (hγ : γ ∈ Set.Icc 0 π) :
    (∃ x y z : EuclideanSpace ℝ (Fin 3), angle x y = α ∧ angle x z = β ∧ angle y z = γ) ↔
      α ≤ β + γ ∧ β ≤ α + γ ∧ γ ≤ α + β ∧ α + β + γ ≤ 2 * π := by
  constructor
  · rintro ⟨x, y, z, rfl, rfl, rfl⟩
    refine ⟨?_, angle_le_angle_add_angle x y z, ?_, angle_sum_le x y z⟩
    · rw [angle_comm y z]
      exact angle_le_angle_add_angle x z y
    · rw [angle_comm x y]
      exact angle_le_angle_add_angle y x z
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hs : sin α = 0
    · obtain ⟨x, -, z, n, -, e, -⟩ := exists_directions (α := π / 2) (β := β) (γ := π / 2)
        (h := sin β) ⟨by positivity, by linarith [pi_pos]⟩ hβ ⟨by positivity, by linarith [pi_pos]⟩
        (by simp) (by simp)
      have hx : x ≠ 0 := norm_ne_zero_iff.1 (by rw [n]; exact one_ne_zero)
      rcases hα.1.eq_or_lt with h0 | h0
      · refine ⟨x, x, z, ?_, e, ?_⟩
        · rw [angle_self hx, h0]
        · rw [e]
          linarith
      · have hπ : α = π := by
          by_contra hne
          exact (sin_pos_of_pos_of_lt_pi h0 (hα.2.lt_of_ne hne)).ne' hs
        refine ⟨x, -x, z, ?_, e, ?_⟩
        · rw [angle_self_neg_of_ne_zero hx, hπ]
        · rw [angle_neg_left, e]
          linarith
    · have hc := cos_between hγ h1 h2 h3 h4
      have hD : 0 ≤ (sin α * sin β) ^ 2 - (cos γ - cos α * cos β) ^ 2 := by
        rw [factor]
        exact mul_nonneg (sub_nonneg.2 hc.1) (sub_nonneg.2 hc.2)
      obtain ⟨x, y, z, -, e1, e2, e3, -⟩ := exists_directions
        (h := √((sin α * sin β) ^ 2 - (cos γ - cos α * cos β) ^ 2) / sin α) hα hβ hγ hs (by
          rw [div_mul_cancel₀ _ hs, sq_sqrt hD]
          ring)
      exact ⟨x, y, z, e1, e2, e3⟩

end Euler.E231
