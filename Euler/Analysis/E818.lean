/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-! # Euler, E818: the arcs called rectifiable of the hyperbola and of the cubical parabola (§§
41–47, 70)

Leonhard Euler, « De comparatione arcuum curvarum irrectificabilium », Opera postuma mathematica et
physica 1, St Petersburg 1862, pp. 452–486.

**What the pages state.** § 41 (p. 479): on the hyperbola with semi-axes `k` and `1`, `n = 1 + kk`,
the arc from the vertex to the abscissa `e` with `ne⁴ − 1 = 2√((1 + ee)(1 + nee))` has the length
`ne³/3`. For the equilateral hyperbola this gives `2,0830191` (§ 45). § 70 (p. 486): on the cubical
parabola `y = z³/3` the arc to `e = ⁴√(3 + 2√3)` has the length `e⁵(3 − e⁴/3)/6`. Both come from a
sum of three arcs in which the constant of integration is taken wrongly (§§ 38 and 55).

**What this file proves.** For every hyperbola, `n > 1`, the arc is shorter than Euler says
(`hyperbola`); for the equilateral one it is less than `1.9` (`equilateral`). For `n = 1`, his own
test in § 47, the curve is a straight line and the value is right (`straight`). The length given
for the cubical parabola is less than the abscissa, and no arc is (`cubic`). So the sums of three
arcs in §§ 38 and 55 are false too, since these are the cases of three equal arcs.

**A gap.** P. 464: an equation that has no real root (`page_464`).

**Limits.** The right constant, the excess of the asymptote over the curve, is not treated.
-/

namespace Euler.E818

open Real MeasureTheory intervalIntegral

/-- The arc of the hyperbola from the vertex to the abscissa `e`, after § 33. -/
noncomputable def arc (n e : ℝ) : ℝ := ∫ z in (0 : ℝ)..e, √((1 + n * z ^ 2) / (1 + z ^ 2))

/-- The arc is less than the abscissa times the last value of the function. -/
theorem arc_le {n e : ℝ} (hn : 1 ≤ n) (he : 0 ≤ e) :
    arc n e ≤ e * √((1 + n * e ^ 2) / (1 + e ^ 2)) := by
  have hc : Continuous fun z : ℝ ↦ √((1 + n * z ^ 2) / (1 + z ^ 2)) :=
    ((by fun_prop : Continuous fun z : ℝ ↦ 1 + n * z ^ 2).div
      (by fun_prop) fun z ↦ by positivity).sqrt
  have h := integral_mono_on he (hc.intervalIntegrable 0 e)
    (intervalIntegrable_const (μ := volume) (c := √((1 + n * e ^ 2) / (1 + e ^ 2)))) fun z hz ↦ by
      refine sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : z ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hz.1 hz.2 2
      nlinarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 h1)]
  simpa [arc] using h

/-- § 41. The arc said to be `ne³/3` is shorter, for every hyperbola. -/
@[euler "E818, 479"]
theorem hyperbola {n e : ℝ} (hn : 1 < n) (he : 0 < e)
    (h : n * e ^ 4 - 1 = 2 * √((1 + e ^ 2) * (1 + n * e ^ 2))) : arc n e < n * e ^ 3 / 3 := by
  have hE : 0 < e ^ 2 := by positivity
  have hs : (n * e ^ 4 - 1) ^ 2 = 4 * ((1 + e ^ 2) * (1 + n * e ^ 2)) := by
    rw [h, mul_pow, sq_sqrt (by positivity)]; norm_num
  have hpos : 0 < n * e ^ 4 - 1 := by rw [h]; positivity
  -- the key inequality: otherwise `1 + nee ≤ 1 + ee`
  have key : n * e ^ 4 < 3 + 2 * (n * e ^ 2) := by
    by_contra hk
    push Not at hk
    have h1 : (2 * (1 + n * e ^ 2)) ^ 2 ≤ (n * e ^ 4 - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [hs] at h1
    have h2 : 0 < (1 + n * e ^ 2) * ((n - 1) * e ^ 2) :=
      mul_pos (by positivity) (mul_pos (by linarith) hE)
    nlinarith
  have hq : √((1 + n * e ^ 2) / (1 + e ^ 2)) = (n * e ^ 4 - 1) / (2 * (1 + e ^ 2)) := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq, div_pow, hs]
    field_simp
    ring
  refine (arc_le hn.le he.le).trans_lt ?_
  rw [hq, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h3 : 0 < e * (3 + 2 * (n * e ^ 2) - n * e ^ 4) := mul_pos he (by linarith)
  nlinarith

/-- § 47. For `n = 1` the hyperbola is a straight line, and the value is right. -/
@[euler "E818, 480"]
theorem straight : arc 1 √3 = 1 * √3 ^ 3 / 3 := by
  have h : ∀ z : ℝ, √((1 + 1 * z ^ 2) / (1 + z ^ 2)) = 1 := fun z ↦ by
    rw [one_mul, div_self (by positivity), sqrt_one]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  simp only [arc, h, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  linear_combination (-√3 / 3) * h3

/-- §§ 43 and 45. For the equilateral hyperbola Euler's abscissa satisfies the equation of § 41, his
length is more than `2.08`, and the arc is less than `1.9`. -/
@[euler "E818, 480"]
theorem equilateral {e : ℝ} (he : 0 < e) (h : e ^ 2 = (√3 + √(3 + 2 * √3)) / 2) :
    2 * e ^ 4 - 1 = 2 * √((1 + e ^ 2) * (1 + 2 * e ^ 2)) ∧ 2.08 < 2 * e ^ 3 / 3 ∧
      arc 2 e < 1.9 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hr : √(3 + 2 * √3) ^ 2 = 3 + 2 * √3 := sq_sqrt (by positivity)
  have a1 : (1.732 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have a2 : √3 < 1.7321 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have b1 : (2.542 : ℝ) < √(3 + 2 * √3) := lt_sqrt_of_sq_lt (by nlinarith)
  have b2 : √(3 + 2 * √3) < 2.5426 := by rw [sqrt_lt' (by norm_num)]; nlinarith
  have hE1 : 2.137 < e ^ 2 := by rw [h]; linarith
  have hE2 : e ^ 2 < 2.1374 := by rw [h]; linarith
  have e1 : 1.4618 < e := by nlinarith
  have e2 : e < 1.462 := by nlinarith
  refine ⟨?_, by nlinarith [mul_pos (sub_pos.2 hE1) (sub_pos.2 e1)], ?_⟩
  · have hq : e ^ 4 = √3 * e ^ 2 + √3 / 2 := by
      have : e ^ 4 = (e ^ 2) ^ 2 := by ring
      rw [this, h]
      linear_combination (1 / 4) * hr - (1 / 4) * h3
    have hp : 0 ≤ 2 * e ^ 4 - 1 := by nlinarith
    have hX : √((1 + e ^ 2) * (1 + 2 * e ^ 2)) = (2 * e ^ 4 - 1) / 2 := by
      rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hq]
      linear_combination -(e ^ 2 + 1 / 2) ^ 2 * h3 - hq
    rw [hX]
    ring
  · refine (arc_le (by norm_num) he.le).trans_lt ?_
    have hv : √((1 + 2 * e ^ 2) / (1 + e ^ 2)) < 1.2973 := by
      rw [sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith [sqrt_nonneg ((1 + 2 * e ^ 2) / (1 + e ^ 2))]

/-- § 70. The length given for the arc of the cubical parabola is less than the abscissa, which is
less than the arc. -/
@[euler "E818, 486"]
theorem cubic {e : ℝ} (he : 0 < e) (h : e ^ 4 = 3 + 2 * √3) :
    e = 2 * e * √(1 + e ^ 4) / (e ^ 4 - 1) ∧ e ^ 5 * (3 - e ^ 4 / 3) / 6 < e ∧
      e ≤ ∫ z in (0 : ℝ)..e, √(1 + z ^ 4) := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have a1 : (1.732 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have hs : √(1 + e ^ 4) = 1 + √3 := by
      rw [h, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      linear_combination -h3
    rw [hs, h, eq_div_iff (by linarith)]
    ring
  · have h5 : e ^ 5 * (3 - e ^ 4 / 3) / 6 = e * ((3 + 2 * √3) * (3 - (3 + 2 * √3) / 3) / 6) := by
      rw [← h]; ring
    rw [h5]
    refine mul_lt_of_lt_one_right he ?_
    nlinarith
  · have hc : Continuous fun z : ℝ ↦ √(1 + z ^ 4) := by fun_prop
    have h1 := integral_mono_on he.le (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      (hc.intervalIntegrable 0 e) fun z _ ↦ one_le_sqrt.2 (by nlinarith [sq_nonneg (z ^ 2)])
    simpa using h1

/-- **p. 464**: from the equation of the page `P` can always be found, it is said, whatever `n` is.
For `F = 1`, `G = 2`, `n = 3` it has no real root. -/
@[euler "E818, 464"]
theorem page_464 : ¬ ∃ P : ℝ,
    P ^ 4 = 3 * 1 ^ (2 * 3) * (2 ^ 2 - 1 ^ 2) * (1 ^ 2 * 2 ^ 2 + 1) * P ^ 2 /
      (1 ^ 2 * 2 ^ 2 * (2 ^ (2 * 3) - 1 ^ (2 * 3))) - 1 ^ (2 * 3) / 2 ^ (2 * 3) := by
  rintro ⟨P, h⟩
  norm_num at h
  nlinarith [sq_nonneg (P ^ 2 - 5 / 56)]

end Euler.E818
