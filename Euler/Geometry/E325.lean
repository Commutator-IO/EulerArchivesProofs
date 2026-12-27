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
# Euler, E325: a triangle from its remarkable points (§§ 30–31, pp. 120–121)

Leonhard Euler, « Solutio facilis problematum quorundam geometricorum difficillimorum », Novi
commentarii academiae scientiarum Petropolitanae 11 (1765, printed 1767), pp. 103–123.

**What the pages state.** A triangle is to be found from its orthocentre `H`, its incentre `I` and
its circumcentre `O`. With `e = HI`, `f = IO`, `k = HO`, § 31 requires, for the sides to be
positive, `2ee + ff < kk < 2ee + 2ff`, and besides, for a quantity `P` to be positive,
`3kk > 4ee + ff + 2√(e⁴ + 11eeff - 8f⁴)`; from this it is concluded that `8/19 < ff/ee < 19/13`.

**What this file proves.** The first two conditions say exactly that `I` is inside the circle whose
diameter is `GH`, `G` being the centre of gravity, and is not the centre `N` of the nine-point
circle (`conditions_iff`): this is the condition of Guinand's theorem (1984). They already make `P`
positive when `e`, `f`, `k` are the distances of three points (`P_pos`). The third condition and
its consequence are wrong: with `ee = 17/5`, `ff = 8/5`, `kk = 47/5` Euler's cubic has the roots
`2, 3, 4`, and the third condition fails (`triangle_two_three_four`); with `ee = 1/15`,
`ff = 4/15`, `kk = 3/5` it has the roots `1, 2, 2`, and `ff/ee = 4` (`triangle_one_two_two`). What
does follow from the first two conditions is `ff/ee > 1/4` (`ratio_gt`). Euler's own example of § 34
breaks the third condition too (`own_example`).

**Known.** The slip was corrected by A. Speiser in the Opera Omnia (I.26).

**A slip.** P. 123: the cosine of an auxiliary angle (`page_123`).

**Limits.** Guinand's converse, that a triangle exists for every such `I`, is in
`Euler.Geometry.E325Guinand`. In `conditions_iff` the points are any three points; `G` and `N` are
placed on the line `OH` by Euler's theorem of §§ 17–18.
-/

open Real RealInnerProductSpace

namespace Euler.E325

/-- The numerator of `P` (**p. 121**), with `E = ee`, `F = ff`, `K = kk`. -/
def numP (E F K : ℝ) : ℝ :=
  4 * E ^ 2 + 11 * F ^ 2 + 3 * K ^ 2 - 12 * E * F + 2 * F * K - 8 * E * K

/-- The two expressions of `P` on p. 121 agree, the misprint `2ee - 2ff` being corrected. -/
@[euler "E325, 121"]
theorem P_eq {E F K : ℝ} (h : 2 * E + 2 * F - K ≠ 0) :
    27 * F ^ 2 / (2 * E + 2 * F - K) + 2 * E - 8 * F - 3 * K =
      numP E F K / (2 * E + 2 * F - K) := by
  have h1 := div_mul_cancel₀ (27 * F ^ 2) h
  rw [numP, eq_div_iff h]
  linear_combination h1

/-- What the first two conditions do give: `ff > ee/4`. -/
@[euler "E325, 121"]
theorem ratio_gt {e f k : ℝ} (hf : 0 < f) (hk : 0 ≤ k) (htri : k ≤ e + f)
    (h1 : 2 * e ^ 2 + f ^ 2 < k ^ 2) : e ^ 2 < 4 * f ^ 2 := by
  have h3 : k ^ 2 ≤ (e + f) ^ 2 := pow_le_pow_left₀ hk htri 2
  have h4 : e * (2 * f - e) > 0 := by nlinarith
  rcases le_or_gt e 0 with h0 | h0
  · nlinarith
  · nlinarith [pos_of_mul_pos_right h4 h0.le]

/-- **The third condition is superfluous**: `P` is positive as soon as the first two hold. -/
@[euler "E325, 121"]
theorem P_pos {e f k : ℝ} (hf : 0 < f) (hk : 0 ≤ k) (htri : k ≤ e + f)
    (h1 : 2 * e ^ 2 + f ^ 2 < k ^ 2) (h2 : k ^ 2 < 2 * e ^ 2 + 2 * f ^ 2) :
    0 < numP (e ^ 2) (f ^ 2) (k ^ 2) := by
  obtain ⟨w, hw⟩ : ∃ w, w = k ^ 2 - 2 * e ^ 2 - f ^ 2 := ⟨_, rfl⟩
  have hw0 : 0 < w := by linarith
  have hwf : 0 < f ^ 2 - w := by linarith
  have he := ratio_gt hf hk htri h1
  have hnum : numP (e ^ 2) (f ^ 2) (k ^ 2) =
      4 * (4 * f ^ 2 - e ^ 2) * (f ^ 2 - w) + 24 * f ^ 2 * w + 3 * w ^ 2 := by
    rw [numP, show k ^ 2 = 2 * e ^ 2 + f ^ 2 + w by linarith]; ring
  rw [hnum]
  have := mul_pos (sub_pos.2 he) hwf
  positivity

/-- Euler's coefficient `q` (**p. 121**). -/
noncomputable def q (E F K : ℝ) : ℝ :=
  (2 * E ^ 2 + F ^ 2 + K ^ 2 - 6 * E * F - 3 * E * K + 2 * F * K) / (2 * E + 2 * F - K)

/-- Euler's `Q` (**p. 120**); his cubic is `z³ - √P z² + q z - Q√P = 0`. -/
noncomputable def Q (E F K : ℝ) : ℝ := F * (K - F - 2 * E) / (2 * E + 2 * F - K)

/-- **The third condition is not necessary**: `√P = 9` and the cubic has the roots `2, 3, 4`, a
triangle, though `3kk > 4ee + ff + 2√(e⁴ + 11eeff - 8f⁴)` fails. -/
@[euler "E325, 121"]
theorem triangle_two_three_four :
    numP (17 / 5) (8 / 5) (47 / 5) / (2 * (17 / 5) + 2 * (8 / 5) - 47 / 5) = 9 ^ 2 ∧
    (∀ z : ℝ, z ^ 3 - 9 * z ^ 2 + q (17 / 5) (8 / 5) (47 / 5) * z -
      Q (17 / 5) (8 / 5) (47 / 5) * 9 = (z - 2) * (z - 3) * (z - 4)) ∧
    ¬ 3 * (47 / 5 : ℝ) > 4 * (17 / 5) + 8 / 5 +
      2 * √((17 / 5) ^ 2 + 11 * (17 / 5) * (8 / 5) - 8 * (8 / 5) ^ 2) := by
  refine ⟨by norm_num [numP], fun z ↦ by norm_num [q, Q]; ring, ?_⟩
  have : (7 : ℝ) ≤ √((17 / 5) ^ 2 + 11 * (17 / 5) * (8 / 5) - 8 * (8 / 5) ^ 2) :=
    le_sqrt_of_sq_le (by norm_num)
  linarith

/-- **`ff/ee < 19/13` is not necessary**: here `ff/ee = 4`, `√P = 5`, and the cubic has the roots
`1, 2, 2`, an isosceles triangle. -/
@[euler "E325, 121"]
theorem triangle_one_two_two :
    numP (1 / 15) (4 / 15) (3 / 5) / (2 * (1 / 15) + 2 * (4 / 15) - 3 / 5) = 5 ^ 2 ∧
    (∀ z : ℝ, z ^ 3 - 5 * z ^ 2 + q (1 / 15) (4 / 15) (3 / 5) * z -
      Q (1 / 15) (4 / 15) (3 / 5) * 5 = (z - 1) * (z - 2) * (z - 2)) ∧
    ¬ (4 / 15 : ℝ) < 19 / 13 * (1 / 15) := by
  refine ⟨by norm_num [numP], fun z ↦ by norm_num [q, Q]; ring, by norm_num⟩

/-- **The first two conditions, read geometrically.** `O` is the origin, `G = H/3`, `N = H/2`: they
say that `I` is inside the circle on the diameter `GH` and is not `N`. -/
@[euler "E325, 121"]
theorem conditions_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (H I : V) :
    (2 * ‖H - I‖ ^ 2 + ‖I‖ ^ 2 < ‖H‖ ^ 2 ∧ ‖H‖ ^ 2 < 2 * ‖H - I‖ ^ 2 + 2 * ‖I‖ ^ 2) ↔
      ⟪I - (3⁻¹ : ℝ) • H, I - H⟫ < 0 ∧ I ≠ (2⁻¹ : ℝ) • H := by
  have e1 : ‖H - I‖ ^ 2 = ‖H‖ ^ 2 - 2 * ⟪I, H⟫ + ‖I‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have e2 : ⟪I - (3⁻¹ : ℝ) • H, I - H⟫ = ‖I‖ ^ 2 - 4 / 3 * ⟪I, H⟫ + 1 / 3 * ‖H‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm I H]
    ring
  have e3 : ‖I - (2⁻¹ : ℝ) • H‖ ^ 2 = ‖I‖ ^ 2 - ⟪I, H⟫ + 1 / 4 * ‖H‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow]
    norm_num
    ring
  have e4 : I ≠ (2⁻¹ : ℝ) • H ↔ 0 < ‖I - (2⁻¹ : ℝ) • H‖ ^ 2 := by
    rw [← sub_ne_zero, ← norm_pos_iff]
    exact ⟨fun h ↦ pow_pos h 2, fun h ↦ (norm_nonneg _).lt_of_ne' fun h0 ↦ by simp [h0] at h⟩
  rw [e4, e3, e2, e1]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **p. 123, § 34**: `z³ − √71 zz + 22z − 2√71 = 0` is solved by `z = ⅓√71 − ⅔√5 cos t` when
`cos 3t = √(71/125)`; the page has `√(71/75)`. -/
@[euler "E325, 123"]
theorem page_123 (t : ℝ) : (let z := √71 / 3 - 2 / 3 * √5 * cos t
    z ^ 3 - z ^ 2 * √71 + 22 * z - 2 * √71 = 0) ↔ cos (3 * t) = √71 / (5 * √5) := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h7 : √71 ^ 2 = 71 := sq_sqrt (by norm_num)
  have h0 : √5 ≠ 0 := by positivity
  have e : (√71 / 3 - 2 / 3 * √5 * cos t) ^ 3 - (√71 / 3 - 2 / 3 * √5 * cos t) ^ 2 * √71 +
      22 * (√71 / 3 - 2 / 3 * √5 * cos t) - 2 * √71 =
      2 / 27 * (√71 - 5 * √5 * (4 * cos t ^ 3 - 3 * cos t)) := by
    linear_combination (-2 / 27 * √71 + 2 / 9 * √5 * cos t) * h7 +
      (-(8 / 27) * √5 * cos t ^ 3) * h5
  simp only [e, cos_three_mul]
  rw [eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- **p. 123, § 34**: the two cosines are different. -/
@[euler "E325, 123"]
theorem page_123_false : √71 / (5 * √5) = √(71 / 125) ∧ √(71 / 125 : ℝ) < √(71 / 75) := by
  constructor
  · rw [show (71 / 125 : ℝ) = 71 / (5 ^ 2 * 5) by norm_num, sqrt_div (by norm_num),
      sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  · exact sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **p. 123, § 34**: Euler's own example, `ee = 3`, `ff = 2`, `kk = 9`, fulfils the first two
conditions of § 31 and breaks the third: `27 < 14 + 2√43`. -/
@[euler "E325, 123"]
theorem own_example : 2 * 3 + 2 < (9 : ℝ) ∧ (9 : ℝ) < 2 * 3 + 2 * 2 ∧
    ¬ 3 * (9 : ℝ) > 4 * 3 + 2 + 2 * √(3 ^ 2 + 11 * 3 * 2 - 8 * 2 ^ 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (3 ^ 2 + 11 * 3 * 2 - 8 * 2 ^ 2 : ℝ) = 43 by norm_num, not_lt]
  have : (13 / 2 : ℝ) < √43 := lt_sqrt_of_sq_lt (by norm_num)
  linarith

end Euler.E325
