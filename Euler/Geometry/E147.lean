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

**A choice that is right.** On the same grid the statement is true for the 19 points `(i, j)` with
`i + j ≤ 5`: every curve of the fifth order through them passes through the 6 others (`nineteen`).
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

/-- A polynomial of the fifth order. -/
def F (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 6, ∑ j ∈ Finset.range (6 - i), c i j * x ^ i * y ^ j

theorem F_eq (c : ℕ → ℕ → ℝ) (x y : ℝ) : F c x y =
    c 0 0 * x ^ 0 * y ^ 0 + c 0 1 * x ^ 0 * y ^ 1 + c 0 2 * x ^ 0 * y ^ 2 +
    c 0 3 * x ^ 0 * y ^ 3 + c 0 4 * x ^ 0 * y ^ 4 + c 0 5 * x ^ 0 * y ^ 5 +
    c 1 0 * x ^ 1 * y ^ 0 + c 1 1 * x ^ 1 * y ^ 1 + c 1 2 * x ^ 1 * y ^ 2 +
    c 1 3 * x ^ 1 * y ^ 3 + c 1 4 * x ^ 1 * y ^ 4 + c 2 0 * x ^ 2 * y ^ 0 +
    c 2 1 * x ^ 2 * y ^ 1 + c 2 2 * x ^ 2 * y ^ 2 + c 2 3 * x ^ 2 * y ^ 3 +
    c 3 0 * x ^ 3 * y ^ 0 + c 3 1 * x ^ 3 * y ^ 1 + c 3 2 * x ^ 3 * y ^ 2 +
    c 4 0 * x ^ 4 * y ^ 0 + c 4 1 * x ^ 4 * y ^ 1 + c 5 0 * x ^ 5 * y ^ 0 := by
  simp only [F, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem F_2_4 (c : ℕ → ℕ → ℝ) : F c 2 4 =
    12 * F c 1 2 + 4 * F c 0 1 + 4 * F c 0 3 + 4 * F c 2 1 + 4 * F c 2 3 + 2 * F c 1 0 +
      2 * F c 1 4 - F c 0 0 - F c 0 4 - F c 2 0 - 6 * F c 0 2 - 6 * F c 2 2 - 8 * F c 1 1 -
      8 * F c 1 3 := by
  simp only [F_eq]
  ring

theorem F_3_3 (c : ℕ → ℕ → ℝ) : F c 3 3 =
    9 * F c 1 2 + 9 * F c 2 1 + 3 * F c 0 1 + 3 * F c 1 0 + 3 * F c 2 3 + 3 * F c 3 2 + F c 0 3 +
      F c 3 0 - F c 0 0 - 3 * F c 0 2 - 3 * F c 1 3 - 3 * F c 2 0 - 3 * F c 3 1 - 9 * F c 1 1 -
      9 * F c 2 2 := by
  simp only [F_eq]
  ring

theorem F_4_2 (c : ℕ → ℕ → ℝ) : F c 4 2 =
    12 * F c 2 1 + 4 * F c 1 0 + 4 * F c 1 2 + 4 * F c 3 0 + 4 * F c 3 2 + 2 * F c 0 1 +
      2 * F c 4 1 - F c 0 0 - F c 0 2 - F c 4 0 - 6 * F c 2 0 - 6 * F c 2 2 - 8 * F c 1 1 -
      8 * F c 3 1 := by
  simp only [F_eq]
  ring

theorem F_3_4 (c : ℕ → ℕ → ℝ) : F c 3 4 =
    18 * F c 2 2 + 12 * F c 1 1 + 12 * F c 1 3 + 6 * F c 0 2 + 4 * F c 3 1 + 4 * F c 3 3 +
      3 * F c 2 0 + 3 * F c 2 4 + F c 0 0 + F c 0 4 - F c 3 0 - 3 * F c 1 0 - 3 * F c 1 4 -
      4 * F c 0 1 - 4 * F c 0 3 - 6 * F c 3 2 - 12 * F c 2 1 - 12 * F c 2 3 - 18 * F c 1 2 := by
  simp only [F_eq]
  ring

theorem F_4_3 (c : ℕ → ℕ → ℝ) : F c 4 3 =
    18 * F c 2 2 + 12 * F c 1 1 + 12 * F c 3 1 + 6 * F c 2 0 + 4 * F c 1 3 + 4 * F c 3 3 +
      3 * F c 0 2 + 3 * F c 4 2 + F c 0 0 + F c 4 0 - F c 0 3 - 3 * F c 0 1 - 3 * F c 4 1 -
      4 * F c 1 0 - 4 * F c 3 0 - 6 * F c 2 3 - 12 * F c 1 2 - 12 * F c 3 2 - 18 * F c 2 1 := by
  simp only [F_eq]
  ring

theorem F_4_4 (c : ℕ → ℕ → ℝ) : F c 4 4 =
    24 * F c 1 2 + 24 * F c 2 1 + 24 * F c 2 3 + 24 * F c 3 2 + 4 * F c 0 1 + 4 * F c 0 3 +
      4 * F c 1 0 + 4 * F c 1 4 + 4 * F c 3 0 + 4 * F c 3 4 + 4 * F c 4 1 + 4 * F c 4 3 -
      F c 0 0 - F c 0 4 - F c 4 0 - 6 * F c 0 2 - 6 * F c 2 0 - 6 * F c 2 4 - 6 * F c 4 2 -
      16 * F c 1 1 - 16 * F c 1 3 - 16 * F c 3 1 - 16 * F c 3 3 - 36 * F c 2 2 := by
  simp only [F_eq]
  ring

/-- **p. 233**: for the grid, 19 of the 25 points can be so chosen that every curve of the fifth
order `∑ c i j xⁱ yʲ = 0` through them passes through all. -/
@[euler "E147, 233"]
theorem nineteen (c : ℕ → ℕ → ℝ)
    (h : ∀ i j : ℕ, i ≤ 4 → j ≤ 4 → i + j ≤ 5 → F c i j = 0) :
    ∀ i j : ℕ, i ≤ 4 → j ≤ 4 → F c i j = 0 := by
  have h00 := h 0 0 (by omega) (by omega) (by omega)
  have h01 := h 0 1 (by omega) (by omega) (by omega)
  have h02 := h 0 2 (by omega) (by omega) (by omega)
  have h03 := h 0 3 (by omega) (by omega) (by omega)
  have h04 := h 0 4 (by omega) (by omega) (by omega)
  have h10 := h 1 0 (by omega) (by omega) (by omega)
  have h11 := h 1 1 (by omega) (by omega) (by omega)
  have h12 := h 1 2 (by omega) (by omega) (by omega)
  have h13 := h 1 3 (by omega) (by omega) (by omega)
  have h14 := h 1 4 (by omega) (by omega) (by omega)
  have h20 := h 2 0 (by omega) (by omega) (by omega)
  have h21 := h 2 1 (by omega) (by omega) (by omega)
  have h22 := h 2 2 (by omega) (by omega) (by omega)
  have h23 := h 2 3 (by omega) (by omega) (by omega)
  have h30 := h 3 0 (by omega) (by omega) (by omega)
  have h31 := h 3 1 (by omega) (by omega) (by omega)
  have h32 := h 3 2 (by omega) (by omega) (by omega)
  have h40 := h 4 0 (by omega) (by omega) (by omega)
  have h41 := h 4 1 (by omega) (by omega) (by omega)
  push_cast at h00 h01 h02 h03 h04 h10 h11 h12 h13 h14 h20 h21
  push_cast at h22 h23 h30 h31 h32 h40 h41
  have h24 : F c 2 4 = 0 := by
    simp only [F_2_4, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14, h20, h21, h22, h23]
    norm_num
  have h33 : F c 3 3 = 0 := by
    simp only [F_3_3, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31,
      h32]
    norm_num
  have h42 : F c 4 2 = 0 := by
    simp only [F_4_2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41]
    norm_num
  have h34 : F c 3 4 = 0 := by
    simp only [F_3_4, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14, h20, h21, h22, h23,
      h24, h30, h31, h32, h33]
    norm_num
  have h43 : F c 4 3 = 0 := by
    simp only [F_4_3, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31,
      h32, h33, h40, h41, h42]
    norm_num
  have h44 : F c 4 4 = 0 := by
    simp only [F_4_4, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14, h20, h21, h22, h23,
      h24, h30, h31, h32, h33, h34, h40, h41, h42, h43]
    norm_num
  intro i j hi hj
  interval_cases i <;> interval_cases j <;> push_cast <;> assumption

end Euler.E147
