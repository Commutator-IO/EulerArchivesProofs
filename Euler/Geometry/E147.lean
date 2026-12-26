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
# Euler, E147: curves through the common points of two curves (§ XXIII, p. 233)

Leonhard Euler, « Sur une contradiction apparente dans la doctrine des lignes courbes », Mémoires de
l'académie des sciences de Berlin 4 (written 1747, printed 1750), pp. 219–233.

**What the page states.** When two curves of the fifth order meet in 25 points, a curve of that
order that passes through 19 of them passes through all.

**What this file proves.** This is false for some choices of the 19 points. The quintics
`x(x-1)(x-2)(x-3)(x-4) = 0` and `y(y-1)(y-2)(y-3)(y-4) = 0` meet in the 25 points of a square grid
and nowhere else (`common_iff`). The quintic `(y-1)(y-2)(y-3)(y-4)(x+y-9) = 0` passes through 20 of
them, and through none of the 5 others (`twenty`, `not_five`, `degree`).

**A slip.** P. 226: the second of three equations is not the sum of the others (`page_226`).

**Limits.** That the statement is true for some choice of 19 points is not proved here.
-/

open MvPolynomial

namespace Euler.E147

/-- The coordinate `x`. -/
noncomputable abbrev X₀ : MvPolynomial (Fin 2) ℝ := X 0

/-- The coordinate `y`. -/
noncomputable abbrev Y₀ : MvPolynomial (Fin 2) ℝ := X 1

/-- The product `t(t-1)(t-2)(t-3)(t-4)`. -/
noncomputable def five (t : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  t * (t - C 1) * (t - C 2) * (t - C 3) * (t - C 4)

/-- The third quintic. -/
noncomputable def third : MvPolynomial (Fin 2) ℝ :=
  (Y₀ - C 1) * (Y₀ - C 2) * (Y₀ - C 3) * (Y₀ - C 4) * (X₀ + Y₀ - C 9)

/-- The first two quintics meet exactly in the 25 points of the grid. -/
@[euler "E147, 233"]
theorem common_iff (x y : ℝ) :
    (eval ![x, y] (five X₀) = 0 ∧ eval ![x, y] (five Y₀) = 0) ↔
      ∃ i j : Fin 5, x = (i : ℕ) ∧ y = (j : ℕ) := by
  have key (t : ℝ) : t * (t - 1) * (t - 2) * (t - 3) * (t - 4) = 0 ↔ ∃ i : Fin 5, t = (i : ℕ) := by
    simp only [mul_eq_zero, sub_eq_zero, Fin.exists_fin_succ, Fin.exists_fin_zero]
    norm_num
    tauto
  simp only [five, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    key]
  tauto

/-- **The third quintic passes through the 20 points of the grid that are not on `y = 0`.** -/
@[euler "E147, 233"]
theorem twenty (i j : Fin 5) (hj : j ≠ 0) : eval ![((i : ℕ) : ℝ), ((j : ℕ) : ℝ)] third = 0 := by
  fin_cases j
  · exact absurd rfl hj
  all_goals norm_num [third]

/-- **It passes through none of the 5 others.** -/
@[euler "E147, 233"]
theorem not_five (i : Fin 5) : eval ![((i : ℕ) : ℝ), 0] third ≠ 0 := by
  fin_cases i <;> norm_num [third]

theorem degree_factor (t : MvPolynomial (Fin 2) ℝ) (ht : t.totalDegree ≤ 1) (c : ℝ) :
    (t - C c).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans ?_
  simpa using ht

theorem degree_five {a b c d e : MvPolynomial (Fin 2) ℝ} (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 1) (hc : c.totalDegree ≤ 1) (hd : d.totalDegree ≤ 1)
    (he : e.totalDegree ≤ 1) : (a * b * c * d * e).totalDegree ≤ 5 := by
  have h1 := totalDegree_mul a b
  have h2 := totalDegree_mul (a * b) c
  have h3 := totalDegree_mul (a * b * c) d
  have h4 := totalDegree_mul (a * b * c * d) e
  lia

/-- The three curves are of the fifth order at most. -/
@[euler "E147, 233"]
theorem degree : (five X₀).totalDegree ≤ 5 ∧ (five Y₀).totalDegree ≤ 5 ∧
    third.totalDegree ≤ 5 := by
  have hx : X₀.totalDegree ≤ 1 := (totalDegree_X _).le
  have hy : Y₀.totalDegree ≤ 1 := (totalDegree_X _).le
  have hxy : (X₀ + Y₀).totalDegree ≤ 1 := (totalDegree_add _ _).trans (max_le hx hy)
  exact ⟨degree_five hx (degree_factor _ hx _) (degree_factor _ hx _) (degree_factor _ hx _)
      (degree_factor _ hx _),
    degree_five hy (degree_factor _ hy _) (degree_factor _ hy _) (degree_factor _ hy _)
      (degree_factor _ hy _),
    degree_five (degree_factor _ hy _) (degree_factor _ hy _) (degree_factor _ hy _)
      (degree_factor _ hy _) (degree_factor _ hxy _)⟩

/-- **p. 226, § XIII**: of the three equations `2x − 3y + 5z = 8`, `3x − 5y + 7z = 9`,
`x − y + 3z = 7` the second is said to be the sum of the others. That sum is `3x − 4y + 8z = 15`.
The three depend on one another all the same: the second and the third make twice the first. -/
@[euler "E147, 226"]
theorem page_226 (x y z : ℚ) :
    (2 * x - 3 * y + 5 * z - 8) + (x - y + 3 * z - 7) = 3 * x - 4 * y + 8 * z - 15 ∧
    (3 * x - 5 * y + 7 * z - 9) + (x - y + 3 * z - 7) = 2 * (2 * x - 3 * y + 5 * z - 8) ∧
    (3 * 0 - 4 * 0 + 8 * 0 - 15 : ℚ) ≠ 3 * 0 - 5 * 0 + 7 * 0 - 9 := by
  refine ⟨by ring, by ring, by norm_num⟩

end Euler.E147
