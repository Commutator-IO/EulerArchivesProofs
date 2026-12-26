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
# Euler, E354: the diffusion of a quadruple lens (§§ 34–40)

Leonhard Euler, « Recherches sur les moyens de diminuer ou de réduire même à rien la confusion
causée par l'ouverture des verres », Mémoires de l'académie des sciences de Berlin 17 (1768), pp.
147–180.

**What the pages state.** Four lenses joined together have the powers `A, B, C, D` with
`A + B + C + D = 1`. From the sum of four terms on p. 173 Euler finds for the space of diffusion
`μxx(a + δ)/(a³δ) · (λ(a + δ)² + νaδ)` with `λ = 1 − (ν + 3)(1 − A)(1 − B)(1 − C)(1 − D)`. Hence (§
37) if one of the four numbers is `1`, the diffusion is that of a single lens, `λ = 1`; (§ 39) four
equal lenses, the best with positive numbers, give `λ = −0,02284`; (§ 40) lenses are found that
make `λ = 0`.

**What this file proves.** The sum gives another number: `(1 − A)(1 − B)(1 − C)(1 − D) − ABCD`
stands in place of the product (`diffusion`). The two agree only if one of the lenses does nothing,
which is the case of three lenses (`printed_iff`). So § 37 is false, except when one of the other
three is nought (`section_37`), as for `1, 1, 1, −2` (`example_37`). Four equal lenses give
`−0,0102` (`section_39`), and they are still the best with positive numbers (`equal_best`). Four
lenses that make Euler's coefficient nought never make the true one nought (`section_40`).


**Two lenses (§ 15, p. 158).** Two lenses joined together are said never to make the diffusion
vanish. Euler gives to each the shape that makes its own part least. For a concave second lens that
part is negative, and another shape of it takes away the whole (`page_158`), by his own formula of
p. 150.

**Limits.** The sum on p. 173 is taken as Euler gives it, with its three misprints put right
(`ν + 2` for `ν − 2`). The optics is not treated. -/

namespace Euler.E354

open Real

/-- The sum of four terms on p. 173, without the factor `μxx/π`; `b, c, d` are given by the powers
`A, B, C` as on p. 172, and `p, q, r, s, t` are `1/a, 1/b, 1/c, 1/d, −1/δ`. -/
noncomputable def total (ν a δ A B C D : ℝ) : ℝ :=
  let σ := (a + δ) / (a * δ)
  let p := 1 / a
  let q := p - A * σ
  let r := q - B * σ
  let s := r - C * σ
  δ ^ 2 * (A * (p ^ 2 - (ν + 2) * p * q + q ^ 2) + B * (q ^ 2 - (ν + 2) * q * r + r ^ 2) +
    C * (r ^ 2 - (ν + 2) * r * s + s ^ 2) + D * (s ^ 2 + (ν + 2) * s / δ + 1 / δ ^ 2))

/-- The coefficient of `(a + δ)²` that the sum gives. -/
def coeff (ν A B C D : ℝ) : ℝ :=
  1 - (ν + 3) * ((1 - A) * (1 - B) * (1 - C) * (1 - D) - A * B * C * D)

/-- The coefficient as printed. -/
def printed (ν A B C D : ℝ) : ℝ := 1 - (ν + 3) * ((1 - A) * (1 - B) * (1 - C) * (1 - D))

/-- § 34. The space of diffusion of four lenses, from the sum of four terms. The factor `1/π` is
`(a + δ)/(aδ)`. -/
@[euler "E354, 173"]
theorem diffusion {ν a δ A B C D : ℝ} (ha : a ≠ 0) (hδ : δ ≠ 0) (h : A + B + C + D = 1) :
    (a + δ) / (a * δ) * total ν a δ A B C D =
      (a + δ) / (a ^ 3 * δ) * (coeff ν A B C D * (a + δ) ^ 2 + ν * a * δ) := by
  obtain rfl : D = 1 - A - B - C := by linarith
  simp only [total, coeff]
  field_simp
  ring

/-- The printed coefficient is right only if one of the four lenses does nothing. -/
@[euler "E354, 173"]
theorem printed_iff {ν A B C D : ℝ} (hν : 0 < ν) :
    printed ν A B C D = coeff ν A B C D ↔ A = 0 ∨ B = 0 ∨ C = 0 ∨ D = 0 := by
  have h : printed ν A B C D - coeff ν A B C D = -((ν + 3) * (A * B * C * D)) := by
    simp only [printed, coeff]
    ring
  rw [← sub_eq_zero, h, neg_eq_zero]
  have h3 : ν + 3 ≠ 0 := by positivity
  simp [h3, or_assoc]

/-- § 37. With `A = 1` the diffusion is that of a single lens only if one of the three others does
nothing. -/
@[euler "E354, 175"]
theorem section_37 {ν B C D : ℝ} (hν : 0 < ν) :
    coeff ν 1 B C D = 1 ↔ B = 0 ∨ C = 0 ∨ D = 0 := by
  have h : coeff ν 1 B C D - 1 = (ν + 3) * (B * C * D) := by
    simp only [coeff]
    ring
  rw [← sub_eq_zero, h]
  have h3 : ν + 3 ≠ 0 := by positivity
  simp [h3, or_assoc]

/-- § 37 is false for the powers `1, 1, 1, −2`: with Euler's `ν = 0,23269` the coefficient is not
`1` but less than `−5`. -/
@[euler "E354, 175"]
theorem example_37 : (1 : ℝ) + (1 + 1 + -2) = 1 ∧ coeff 0.23269 1 1 1 (-2) < -5 := by
  norm_num [coeff]

/-- § 39. Four equal lenses, with `ν = 0,23269`: the coefficient is `−0,0102`, not `−0,02284`. -/
@[euler "E354, 176"]
theorem section_39 : |coeff 0.23269 (1 / 4) (1 / 4) (1 / 4) (1 / 4) + 0.01022| < 0.00001 ∧
    |printed 0.23269 (1 / 4) (1 / 4) (1 / 4) (1 / 4) + 0.02284| < 0.00001 := by
  norm_num [coeff, printed, abs_lt]

/-- § 39. Among positive numbers the equal ones give the least coefficient. -/
@[euler "E354, 176"]
theorem equal_best {ν A B C D : ℝ} (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (h : A + B + C + D = 1) :
    coeff ν (1 / 4) (1 / 4) (1 / 4) (1 / 4) ≤ coeff ν A B C D := by
  have e : 3 * ((1 - A) * (1 - B) * (1 - C) * (1 - D) - A * B * C * D) =
      1 - (A ^ 3 + B ^ 3 + C ^ 3 + D ^ 3) := by
    obtain rfl : D = 1 - A - B - C := by linarith
    ring
  have c {x : ℝ} (hx : 0 ≤ x) : 3 / 16 * x - 1 / 32 ≤ x ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x + 1 / 2) (sq_nonneg (x - 1 / 4))]
  have h1 : (1 - A) * (1 - B) * (1 - C) * (1 - D) - A * B * C * D ≤ 5 / 16 := by
    linarith [c hA, c hB, c hC, c hD]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ν + 3)
  simp only [coeff]
  linarith

/-- § 40. Four true lenses that make the printed coefficient nought do not make the diffusion
vanish as intended. -/
@[euler "E354, 177"]
theorem section_40 {ν A B C D : ℝ} (hν : 0 < ν) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hD : D ≠ 0) (h : printed ν A B C D = 0) : coeff ν A B C D ≠ 0 := fun h' ↦ by
  rcases (printed_iff hν).1 (h.trans h'.symm) with h | h | h | h
  · exact hA h
  · exact hB h
  · exact hC h
  · exact hD h

/-- § 5, p. 150: the space of diffusion of two lenses joined together, without the factor `xx`, for
an object at the distance `a` and an image at the distance `β`. The first lens alone has its image
at the distance `α`; `A` and `B` give the shapes of the two. -/
noncomputable def two (n a α β A B : ℝ) : ℝ :=
  (a + α) * β ^ 2 / (2 * n * (n - 1) ^ 2 * a ^ 3 * α ^ 3) *
      (n ^ 3 * (a ^ 2 - a * α + α ^ 2) - n * (2 * n + 1) * (a - α) * A + (n + 2) * A ^ 2) +
    (α - β) / (2 * n * (n - 1) ^ 2 * α ^ 3 * β) *
      (n ^ 3 * (α ^ 2 + α * β + β ^ 2) + n * (2 * n + 1) * (α + β) * B + (n + 2) * B ^ 2)

/-- **§ 15, p. 158**: two lenses of one glass, the second one concave, with no diffusion. The first
lens has its best shape, very nearly. -/
@[euler "E354, 158"]
theorem page_158 : ∃ B : ℝ, two (31 / 20) 10 (4 / 5) 1 8 B = 0 := by
  have c : Continuous fun B ↦ two (31 / 20) 10 (4 / 5) 1 8 B := by
    unfold two
    fun_prop
  obtain ⟨B, -, h⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) c.continuousOn
    (show (0 : ℝ) ∈ _ by constructor <;> norm_num [two])
  exact ⟨B, h⟩

end Euler.E354
