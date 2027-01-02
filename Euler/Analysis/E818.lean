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

**Put right.** Let `δ` be the excess of the asymptote over the infinite curve, the limit of
`z√n − arc z`. Then the arc to Euler's abscissa is `(ne³ − 2δ)/3` (`hyperbola_right`), and for two
equal arcs and a third the sum is `nef² − 2δ`, `e` and `f` being bound by the equation of § 36
(`two_equal`). Euler's lengths lack the constant `δ`. For the cubical parabola let `δ` be the limit
of `arc z − z³/3`. Two arcs to `f` and one to `g = 2f√(1 + f⁴)/(f⁴ − 1)` make
`½ffg(2ff + gg − ⅓f⁴gg) + 2δ` (`ctwo_equal`). The arc to `e = ⁴√(3 + 2√3)` is then
`(½e⁵(3 − ⅓e⁴) + 2δ)/3` (`cubic_right`).

**Limits.** Three different arcs are not treated. Neither `δ` is computed; for the cubical parabola
the transcription gives `2,47210` by a numerical integration.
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

/-! ### The right constant -/

/-- The element of the arc. -/
noncomputable def element (n z : ℝ) : ℝ := √((1 + n * z ^ 2) / (1 + z ^ 2))

theorem hasDerivAt_arc {n : ℝ} (z : ℝ) : HasDerivAt (arc n) (element n z) z := by
  have hc : Continuous (element n) :=
    ((by fun_prop : Continuous fun z : ℝ ↦ 1 + n * z ^ 2).div
      (by fun_prop) fun z ↦ by positivity).sqrt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem element_bounds {n : ℝ} (hn : 1 < n) (z : ℝ) :
    element n z < √n ∧ √n - element n z ≤ (n - 1) * (1 / (1 + z ^ 2)) := by
  have h0 : 0 < 1 + z ^ 2 := by positivity
  have e : (1 + n * z ^ 2) / (1 + z ^ 2) = n - (n - 1) * (1 / (1 + z ^ 2)) := by field_simp; ring
  have h1 : 0 < (n - 1) * (1 / (1 + z ^ 2)) := by
    have : 0 < n - 1 := by linarith
    positivity
  have h2 : element n z ^ 2 = n - (n - 1) * (1 / (1 + z ^ 2)) := by
    rw [element, sq_sqrt (by positivity), e]
  have h3 : √n ^ 2 = n := sq_sqrt (by linarith)
  have h4 : 1 < √n := by rw [lt_sqrt zero_le_one]; linarith
  have h5 : 0 ≤ element n z := sqrt_nonneg _
  have h6 : element n z < √n := by nlinarith
  exact ⟨h6, by nlinarith⟩

/-- The excess of the asymptote over the curve is finite. -/
theorem exists_excess {n : ℝ} (hn : 1 < n) :
    ∃ δ, 0 < δ ∧ Filter.Tendsto (fun z ↦ z * √n - arc n z) Filter.atTop (nhds δ) := by
  have d (z : ℝ) : HasDerivAt (fun z ↦ z * √n - arc n z) (√n - element n z) z :=
    (((hasDerivAt_id' z).mul_const √n).sub (hasDerivAt_arc z)).congr_deriv (by ring)
  have m1 : StrictMono fun z ↦ z * √n - arc n z :=
    strictMono_of_deriv_pos fun z ↦ by rw [(d z).deriv]; linarith [(element_bounds hn z).1]
  have m2 : Monotone fun z ↦ (n - 1) * arctan z - (z * √n - arc n z) := by
    have d2 (z : ℝ) := ((hasDerivAt_arctan z).const_mul (n - 1)).fun_sub (d z)
    refine monotone_of_deriv_nonneg (fun z ↦ (d2 z).differentiableAt) fun z ↦ ?_
    rw [(d2 z).deriv]
    linarith [(element_bounds hn z).2]
  have z0 : arc n 0 = 0 := by simp [arc]
  have hb : BddAbove (Set.range fun z ↦ z * √n - arc n z) := by
    refine ⟨(n - 1) * (π / 2), ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 : z * √n - arc n z ≤ max z 0 * √n - arc n (max z 0) := m1.monotone (le_max_left z 0)
    have h2 := m2 (le_max_right z 0)
    simp only [arctan_zero, z0] at h2
    have h3 := mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two (max z 0)).le
      (show 0 ≤ n - 1 by linarith)
    simp only
    linarith
  refine ⟨_, ?_, tendsto_atTop_ciSup m1.monotone hb⟩
  have h1 := m1 one_pos
  have h2 := le_ciSup hb 1
  simp only [z0] at h1 h2
  linarith

/-- The third abscissa, when two are equal to `f`: the equation of § 36 for `f = g`. -/
noncomputable def third (n f : ℝ) : ℝ :=
  2 * f * √((1 + f ^ 2) * (1 + n * f ^ 2)) / (n * f ^ 4 - 1)

theorem element_third {n f : ℝ} (hn : 1 < n) (hf : 1 < n * f ^ 4) :
    element n (third n f) = (n * f ^ 4 + 2 * n * f ^ 2 + 1) / (n * f ^ 4 + 2 * f ^ 2 + 1) := by
  have hD : 0 < n * f ^ 4 - 1 := by linarith
  have h0 : 0 < n := by linarith
  have e : third n f ^ 2 = 4 * f ^ 2 * ((1 + f ^ 2) * (1 + n * f ^ 2)) / (n * f ^ 4 - 1) ^ 2 := by
    rw [third, div_pow, mul_pow, sq_sqrt (by positivity)]
    ring
  rw [element, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), e]
  have hD' := hD.ne'
  have h1 : 1 + 4 * f ^ 2 * ((1 + f ^ 2) * (1 + n * f ^ 2)) / (n * f ^ 4 - 1) ^ 2 =
      (n * f ^ 4 + 2 * f ^ 2 + 1) ^ 2 / (n * f ^ 4 - 1) ^ 2 := by
    rw [add_div' _ _ _ (pow_ne_zero 2 hD')]
    congr 1
    ring
  have h2 : 1 + n * (4 * f ^ 2 * ((1 + f ^ 2) * (1 + n * f ^ 2)) / (n * f ^ 4 - 1) ^ 2) =
      (n * f ^ 4 + 2 * n * f ^ 2 + 1) ^ 2 / (n * f ^ 4 - 1) ^ 2 := by
    rw [← mul_div_assoc, add_div' _ _ _ (pow_ne_zero 2 hD')]
    congr 1
    ring
  rw [h1, h2, div_div_div_cancel_right₀ (by positivity), ← div_pow, sq]

theorem hasDerivAt_third {n f : ℝ} (hn : 1 < n) (hf : 1 < n * f ^ 4) :
    HasDerivAt (third n) (-(2 * (n * f ^ 4 + 2 * n * f ^ 2 + 1) * (n * f ^ 4 + 2 * f ^ 2 + 1)) /
      (√((1 + f ^ 2) * (1 + n * f ^ 2)) * (n * f ^ 4 - 1) ^ 2)) f := by
  have hD : 0 < n * f ^ 4 - 1 := by linarith
  have h0 : 0 < n := by linarith
  have hA : 0 < (1 + f ^ 2) * (1 + n * f ^ 2) := by positivity
  have d1 : HasDerivAt (fun f : ℝ ↦ (1 + f ^ 2) * (1 + n * f ^ 2))
      (2 * f * (1 + n * f ^ 2) + (1 + f ^ 2) * (n * (2 * f))) f := by
    refine (((hasDerivAt_pow 2 f).const_add 1).fun_mul
      (((hasDerivAt_pow 2 f).const_mul n).const_add 1)).congr_deriv ?_
    norm_num
  have d2 := (((hasDerivAt_id' f).const_mul 2).fun_mul (d1.sqrt hA.ne')).fun_div
    (((hasDerivAt_pow 4 f).const_mul n).sub_const 1) hD.ne'
  refine d2.congr_deriv ?_
  have hs := sq_sqrt hA.le
  have hp := sqrt_pos.2 hA
  obtain ⟨s, hs'⟩ : ∃ s, s = √((1 + f ^ 2) * (1 + n * f ^ 2)) := ⟨_, rfl⟩
  rw [← hs'] at hs hp ⊢
  field_simp
  norm_num
  ring_nf
  ring_nf at hs
  rw [hs]
  ring

/-- The sum of the three arcs less Euler's term does not change with `f`. -/
theorem deriv_zero {n f : ℝ} (hn : 1 < n) (h0 : 0 < f) (hf : 1 < n * f ^ 4) :
    HasDerivAt (fun f ↦ arc n (third n f) + 2 * arc n f - n * third n f * f ^ 2) 0 f := by
  have hD : 0 < n * f ^ 4 - 1 := by linarith
  have hn0 : 0 < n := by linarith
  have hA : 0 < (1 + f ^ 2) * (1 + n * f ^ 2) := by positivity
  have d := hasDerivAt_third hn hf
  have d1 := (((hasDerivAt_arc (n := n) (third n f)).comp f d).add
    ((hasDerivAt_arc (n := n) f).const_mul 2)).sub ((d.const_mul n).fun_mul (hasDerivAt_pow 2 f))
  refine d1.congr_deriv ?_
  have e1 : element n f = (1 + n * f ^ 2) / √((1 + f ^ 2) * (1 + n * f ^ 2)) := by
    rw [element, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm,
      mul_self_sqrt hA.le]
    field_simp
  rw [element_third hn hf, e1, third]
  have hs := sq_sqrt hA.le
  have hp := sqrt_pos.2 hA
  obtain ⟨s, hs'⟩ : ∃ s, s = √((1 + f ^ 2) * (1 + n * f ^ 2)) := ⟨_, rfl⟩
  rw [← hs'] at hs hp ⊢
  have hV : 0 < n * f ^ 4 + 2 * f ^ 2 + 1 := by positivity
  field_simp
  norm_num
  ring_nf
  ring_nf at hs
  rw [hs]
  ring

/-- For a great `f` Euler's term is near to `2f√n`. -/
theorem term_bound {n f : ℝ} (hn : 1 < n) (hf : 2 ≤ f) :
    |2 * f * √n - n * third n f * f ^ 2| ≤ 4 * √n * (n + 2) / n / f := by
  have h0 : 0 < n := by linarith
  have f0 : 0 < f := by linarith
  have h4 : 16 ≤ f ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hf 4]
  have hD : n * f ^ 4 / 2 ≤ n * f ^ 4 - 1 := by nlinarith
  have hD0 : 0 < n * f ^ 4 - 1 := lt_of_lt_of_le (by positivity) hD
  obtain ⟨r, hr⟩ : ∃ r, r = √n := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.2 h0
  have r2 : r ^ 2 = n := by rw [hr]; exact sq_sqrt h0.le
  obtain ⟨s, hs⟩ : ∃ s, s = √((1 + f ^ 2) * (1 + n * f ^ 2)) := ⟨_, rfl⟩
  have s1 : r * f ^ 2 ≤ s := by
    rw [hs]
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, r2]
    nlinarith [mul_pos h0 (pow_pos f0 2), pow_pos f0 2]
  have s2 : r * s ≤ n * f ^ 2 + (n + 1) := by
    rw [hs, hr, ← sqrt_mul h0.le]
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_pos (mul_pos h0 h0) (pow_pos f0 2), mul_pos h0 (pow_pos f0 2), pow_pos f0 2]
  have e : 2 * f * r - n * third n f * f ^ 2 =
      2 * r * f * (n * f ^ 4 - 1 - f ^ 2 * (r * s)) / (n * f ^ 4 - 1) := by
    have h5 : third n f * (n * f ^ 4 - 1) = 2 * f * s := by
      rw [third, ← hs, div_mul_cancel₀ _ hD0.ne']
    rw [eq_div_iff hD0.ne']
    linear_combination -(n * f ^ 2) * h5 + 2 * f ^ 3 * s * r2
  rw [← hr, e, abs_div, abs_of_pos hD0, abs_mul, abs_of_pos (by positivity)]
  have b1 : |n * f ^ 4 - 1 - f ^ 2 * (r * s)| ≤ (n + 2) * f ^ 2 := by
    have := mul_le_mul_of_nonneg_left s2 (pow_pos f0 2).le
    have := mul_le_mul_of_nonneg_left s1 (mul_pos r0 (pow_pos f0 2)).le
    have h5 : r * f ^ 2 * (r * f ^ 2) = n * f ^ 4 := by rw [← r2]; ring
    rw [abs_le]
    constructor <;> nlinarith
  calc _ ≤ 2 * r * f * ((n + 2) * f ^ 2) / (n * f ^ 4 / 2) := by gcongr
    _ = _ := by field_simp; ring

open Filter Topology in
theorem tendsto_third {n : ℝ} (hn : 1 < n) : Tendsto (third n) atTop (𝓝 0) ∧
    Tendsto (fun f ↦ 2 * f * √n - n * third n f * f ^ 2) atTop (𝓝 0) := by
  have h0 : 0 < n := by linarith
  have h1 : Tendsto (fun f ↦ 2 * f * √n - n * third n f * f ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun f : ℝ ↦ 4 * √n * (n + 2) / n / f) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 2] with f hf using term_bound hn hf
  refine ⟨?_, h1⟩
  have h2 : Tendsto (fun f : ℝ ↦ f⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 := ((h2.const_mul (2 * √n)).sub (h1.mul (h2.pow 2))).div_const n
  simp only [mul_zero, zero_mul, sub_zero, zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with f hf
  field_simp
  ring

open Filter Topology in
/-- **§ 36 put right, for two equal arcs.** With `δ`, the excess of the asymptote over the infinite
curve, two arcs to `f` and one to `e` make `neff − 2δ`, if
`e = 2f√((1 + ff)(1 + nff))/(nf⁴ − 1)`. -/
@[euler "E818, 477, 478"]
theorem two_equal {n δ f : ℝ} (hn : 1 < n) (hδ : Tendsto (fun z ↦ z * √n - arc n z) atTop (𝓝 δ))
    (h0 : 0 < f) (hf : 1 < n * f ^ 4) :
    arc n (third n f) + 2 * arc n f = n * third n f * f ^ 2 - 2 * δ := by
  obtain ⟨h1, h2⟩ := tendsto_third hn
  have h3 : Tendsto (fun f ↦ arc n (third n f)) atTop (𝓝 0) := by
    have := (hasDerivAt_arc (n := n) 0).continuousAt.tendsto.comp h1
    rwa [show arc n 0 = 0 by simp [arc]] at this
  have h4 := (h3.sub (hδ.const_mul 2)).add h2
  have h5 : Tendsto (fun f ↦ arc n (third n f) + 2 * arc n f - n * third n f * f ^ 2) atTop
      (𝓝 (-(2 * δ))) := by
    convert h4 using 2 <;> ring
  have h6 : ∀ g, f ≤ g → arc n (third n g) + 2 * arc n g - n * third n g * g ^ 2 =
      arc n (third n f) + 2 * arc n f - n * third n f * f ^ 2 := by
    intro g hg
    have h7 := (convex_Ici f).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun f ↦ arc n (third n f) + 2 * arc n f - n * third n f * f ^ 2) (f' := fun _ ↦ 0)
      (fun x hx ↦ (deriv_zero hn (h0.trans_le hx) (hf.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h0.le hx 4) (by linarith)))).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hg)
    rw [zero_mul, norm_le_zero_iff] at h7
    exact sub_eq_zero.1 h7
  have h8 := tendsto_nhds_unique h5 (tendsto_const_nhds.congr'
    ((eventually_ge_atTop f).mono fun g hg ↦ (h6 g hg).symm))
  linarith

open Filter Topology in
/-- **§ 41 put right**: the arc to Euler's abscissa is `(ne³ − 2δ)/3`. -/
@[euler "E818, 479"]
theorem hyperbola_right {n : ℝ} (hn : 1 < n) :
    ∃ δ, 0 < δ ∧ Tendsto (fun z ↦ z * √n - arc n z) atTop (𝓝 δ) ∧
      ∀ e, 0 < e → n * e ^ 4 - 1 = 2 * √((1 + e ^ 2) * (1 + n * e ^ 2)) →
        arc n e = (n * e ^ 3 - 2 * δ) / 3 := by
  obtain ⟨δ, d0, hδ⟩ := exists_excess hn
  refine ⟨δ, d0, hδ, fun e he h ↦ ?_⟩
  have h1 : 0 < √((1 + e ^ 2) * (1 + n * e ^ 2)) := sqrt_pos.2 (by positivity)
  have h2 := two_equal hn hδ he (by linarith)
  have h3 : third n e = e := by
    rw [third, h]
    field_simp
  rw [h3] at h2
  linarith

/-! ### The cubical parabola put right -/

/-- The arc of the cubical parabola `y = z³/3` from the vertex to the abscissa `e`. -/
noncomputable def carc (e : ℝ) : ℝ := ∫ z in (0 : ℝ)..e, √(1 + z ^ 4)

theorem hasDerivAt_carc (z : ℝ) : HasDerivAt carc (√(1 + z ^ 4)) z := by
  have hc : Continuous fun z : ℝ ↦ √(1 + z ^ 4) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem celement_bounds (z : ℝ) :
    z ^ 2 < √(1 + z ^ 4) ∧ √(1 + z ^ 4) - z ^ 2 ≤ 2 * (1 / (1 + z ^ 2)) := by
  have hr := sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + z ^ 4)
  have h0 := sqrt_nonneg (1 + z ^ 4)
  have hz : 0 ≤ z ^ 2 := sq_nonneg z
  have h1 : z ^ 2 < √(1 + z ^ 4) := by nlinarith
  have h2 : 1 ≤ √(1 + z ^ 4) := by nlinarith
  refine ⟨h1, ?_⟩
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith

open Filter Topology in
/-- The excess of the arc over `z³/3` is finite. -/
theorem exists_cubic_excess :
    ∃ δ, 0 < δ ∧ Tendsto (fun z ↦ carc z - z ^ 3 / 3) atTop (𝓝 δ) := by
  have d (z : ℝ) : HasDerivAt (fun z ↦ carc z - z ^ 3 / 3) (√(1 + z ^ 4) - z ^ 2) z :=
    ((hasDerivAt_carc z).sub ((hasDerivAt_pow 3 z).div_const 3)).congr_deriv (by ring)
  have m1 : StrictMono fun z ↦ carc z - z ^ 3 / 3 :=
    strictMono_of_deriv_pos fun z ↦ by rw [(d z).deriv]; linarith [(celement_bounds z).1]
  have m2 : Monotone fun z ↦ 2 * arctan z - (carc z - z ^ 3 / 3) := by
    have d2 (z : ℝ) := ((hasDerivAt_arctan z).const_mul 2).fun_sub (d z)
    refine monotone_of_deriv_nonneg (fun z ↦ (d2 z).differentiableAt) fun z ↦ ?_
    rw [(d2 z).deriv]
    linarith [(celement_bounds z).2]
  have z0 : carc 0 = 0 := by simp [carc]
  have hb : BddAbove (Set.range fun z ↦ carc z - z ^ 3 / 3) := by
    refine ⟨2 * (π / 2), ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 : carc z - z ^ 3 / 3 ≤ carc (max z 0) - max z 0 ^ 3 / 3 :=
      m1.monotone (le_max_left z 0)
    have h2 := m2 (le_max_right z 0)
    simp only [arctan_zero, z0] at h2
    have h3 := mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two (max z 0)).le
      (show (0 : ℝ) ≤ 2 by norm_num)
    simp only
    norm_num at h2
    linarith
  refine ⟨_, ?_, tendsto_atTop_ciSup m1.monotone hb⟩
  have h1 := m1 one_pos
  have h2 := le_ciSup hb 1
  simp only [z0] at h1 h2
  norm_num at h1
  linarith

/-- The third abscissa, when two are equal to `f`: § 55 for `e = f`. -/
noncomputable def cthird (f : ℝ) : ℝ := 2 * f * √(1 + f ^ 4) / (f ^ 4 - 1)

/-- The term of § 55 for `e = f`, `½ffg(2ff + gg − ⅓f⁴gg)`, in closed form. -/
noncomputable def cterm (f : ℝ) : ℝ :=
  2 * f ^ 5 * √(1 + f ^ 4) * (f ^ 8 - 2 * f ^ 4 + 9) / (3 * (f ^ 4 - 1) ^ 3)

theorem cterm_eq {f : ℝ} (hf : 1 < f ^ 4) :
    cterm f = f ^ 2 * cthird f * (2 * f ^ 2 + cthird f ^ 2 - f ^ 4 * cthird f ^ 2 / 3) / 2 := by
  have hD : f ^ 4 - 1 ≠ 0 := by linarith
  have hs := sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + f ^ 4)
  rw [cterm, cthird]
  obtain ⟨s, hs'⟩ : ∃ s, s = √(1 + f ^ 4) := ⟨_, rfl⟩
  rw [← hs'] at hs ⊢
  field_simp
  linear_combination 2 * f ^ 5 * s * (f ^ 4 - 3) * hs

theorem celement_third {f : ℝ} (hf : 1 < f ^ 4) :
    √(1 + cthird f ^ 4) = (f ^ 8 + 6 * f ^ 4 + 1) / (f ^ 4 - 1) ^ 2 := by
  have hD : 0 < f ^ 4 - 1 := by linarith
  have hs := sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + f ^ 4)
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), cthird]
  obtain ⟨s, hs'⟩ : ∃ s, s = √(1 + f ^ 4) := ⟨_, rfl⟩
  rw [← hs'] at hs ⊢
  field_simp
  linear_combination 16 * f ^ 4 * (s ^ 2 + 1 + f ^ 4) * hs

/-- The sum of the three arcs less the term of § 55 does not change with `f`. -/
theorem cderiv_zero {f : ℝ} (h0 : 0 < f) (hf : 1 < f ^ 4) :
    HasDerivAt (fun f ↦ carc (cthird f) + 2 * carc f - cterm f) 0 f := by
  have hD : 0 < f ^ 4 - 1 := by linarith
  have hA : (0 : ℝ) < 1 + f ^ 4 := by positivity
  have ds : HasDerivAt (fun f : ℝ ↦ √(1 + f ^ 4)) ((4 * f ^ 3) / (2 * √(1 + f ^ 4))) f := by
    refine (((hasDerivAt_pow 4 f).const_add 1).sqrt hA.ne').congr_deriv ?_
    push_cast; ring
  have dt : HasDerivAt cthird _ f :=
    (((hasDerivAt_id' f).const_mul 2).fun_mul ds).fun_div ((hasDerivAt_pow 4 f).sub_const 1)
      hD.ne'
  have dT : HasDerivAt cterm _ f :=
    ((((hasDerivAt_pow 5 f).const_mul 2).fun_mul ds).fun_mul
      (((hasDerivAt_pow 8 f).sub ((hasDerivAt_pow 4 f).const_mul 2)).add_const 9)).fun_div
      (((hasDerivAt_pow 4 f).sub_const 1).fun_pow 3 |>.const_mul 3)
      (by positivity)
  have d1 := (((hasDerivAt_carc (cthird f)).comp f dt).add
    ((hasDerivAt_carc f).const_mul 2)).sub dT
  refine d1.congr_deriv ?_
  rw [celement_third hf]
  have hs := sq_sqrt hA.le
  have hp := sqrt_pos.2 hA
  obtain ⟨s, hs'⟩ : ∃ s, s = √(1 + f ^ 4) := ⟨_, rfl⟩
  rw [← hs'] at hs hp ⊢
  simp only [Pi.sub_apply]
  field_simp
  linear_combination (4 * f ^ 24 - 36 * f ^ 20 + 72 * f ^ 16 - 40 * f ^ 12 - 12 * f ^ 8 +
    12 * f ^ 4) * hs

/-- For a great `f` the term is near to `2f³/3`, and the third abscissa near to `0`. -/
theorem cbounds {f : ℝ} (hf : 2 ≤ f) :
    |cterm f - 2 * f ^ 3 / 3| ≤ 16 / f ∧ |cthird f| ≤ 8 / f := by
  have f0 : 0 < f := by linarith
  have h4 : 16 ≤ f ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hf 4]
  have hD : f ^ 4 / 2 ≤ f ^ 4 - 1 := by linarith
  have hD0 : 0 < f ^ 4 - 1 := by linarith
  have hs := sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + f ^ 4)
  obtain ⟨s, hs'⟩ : ∃ s, s = √(1 + f ^ 4) := ⟨_, rfl⟩
  rw [← hs'] at hs
  have s0 : 0 ≤ s := hs' ▸ sqrt_nonneg _
  have f2 : 0 < f ^ 2 := by positivity
  have s1 : f ^ 2 ≤ s := by nlinarith
  have s2 : f ^ 2 * s ≤ f ^ 4 + 1 / 2 := by nlinarith [mul_nonneg f2.le s0]
  have hP : 0 < f ^ 8 - 2 * f ^ 4 + 9 := by nlinarith
  constructor
  · have e : cterm f - 2 * f ^ 3 / 3 =
        2 * f ^ 3 * (f ^ 2 * s * (f ^ 8 - 2 * f ^ 4 + 9) - (f ^ 4 - 1) ^ 3) /
          (3 * (f ^ 4 - 1) ^ 3) := by
      rw [cterm, ← hs']
      field_simp
    have X0 : 0 ≤ f ^ 2 * s * (f ^ 8 - 2 * f ^ 4 + 9) - (f ^ 4 - 1) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 f2.le) hP.le]
    have X1 : f ^ 2 * s * (f ^ 8 - 2 * f ^ 4 + 9) - (f ^ 4 - 1) ^ 3 ≤ 3 * f ^ 8 := by
      nlinarith [mul_le_mul_of_nonneg_right s2 hP.le]
    rw [e, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 * f ^ 3 * (3 * f ^ 8) / (3 * (f ^ 4 / 2) ^ 3) := by gcongr
      _ = 16 / f := by field_simp; ring
  · rw [cthird, ← hs', abs_of_nonneg (by positivity)]
    have s3 : s ≤ f ^ 2 + 1 := by nlinarith
    calc _ ≤ 2 * f * (2 * f ^ 2) / (f ^ 4 / 2) := by gcongr; nlinarith
      _ = 8 / f := by field_simp; ring

open Filter Topology in
theorem tendsto_cthird : Tendsto cthird atTop (𝓝 0) ∧
    Tendsto (fun f ↦ cterm f - 2 * f ^ 3 / 3) atTop (𝓝 0) := by
  have h (c : ℝ) : Tendsto (fun f : ℝ ↦ c / f) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  constructor
  · refine squeeze_zero_norm' ?_ (h 8)
    filter_upwards [eventually_ge_atTop 2] with f hf using (cbounds hf).2
  · refine squeeze_zero_norm' ?_ (h 16)
    filter_upwards [eventually_ge_atTop 2] with f hf using (cbounds hf).1

open Filter Topology in
/-- **§ 55 put right, for two equal arcs.** With `δ`, the excess of the infinite arc over `z³/3`,
two arcs to `f` and one to `g = 2f√(1 + f⁴)/(f⁴ − 1)` make `½ffg(2ff + gg − ⅓f⁴gg) + 2δ`. -/
@[euler "E818, 482"]
theorem ctwo_equal {δ f : ℝ} (hδ : Tendsto (fun z ↦ carc z - z ^ 3 / 3) atTop (𝓝 δ))
    (h0 : 0 < f) (hf : 1 < f ^ 4) :
    carc (cthird f) + 2 * carc f =
      f ^ 2 * cthird f * (2 * f ^ 2 + cthird f ^ 2 - f ^ 4 * cthird f ^ 2 / 3) / 2 + 2 * δ := by
  rw [← cterm_eq hf]
  obtain ⟨h1, h2⟩ := tendsto_cthird
  have h3 : Tendsto (fun f ↦ carc (cthird f)) atTop (𝓝 0) := by
    have := (hasDerivAt_carc 0).continuousAt.tendsto.comp h1
    rwa [show carc 0 = 0 by simp [carc]] at this
  have h5 : Tendsto (fun f ↦ carc (cthird f) + 2 * carc f - cterm f) atTop (𝓝 (2 * δ)) := by
    convert (h3.add (hδ.const_mul 2)).sub h2 using 2 <;> ring
  have h6 : ∀ g, f ≤ g → carc (cthird g) + 2 * carc g - cterm g =
      carc (cthird f) + 2 * carc f - cterm f := by
    intro g hg
    have h7 := (convex_Ici f).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun f ↦ carc (cthird f) + 2 * carc f - cterm f) (f' := fun _ ↦ 0)
      (fun x hx ↦ (cderiv_zero (h0.trans_le hx) (hf.trans_le
        (pow_le_pow_left₀ h0.le hx 4))).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hg)
    rw [zero_mul, norm_le_zero_iff] at h7
    exact sub_eq_zero.1 h7
  have h8 := tendsto_nhds_unique h5 (tendsto_const_nhds.congr'
    ((eventually_ge_atTop f).mono fun g hg ↦ (h6 g hg).symm))
  linarith

open Filter Topology in
/-- **§ 70 put right**: the arc to `e = ⁴√(3 + 2√3)` is `(½e⁵(3 − ⅓e⁴) + 2δ)/3`, not Euler's
`⅙e⁵(3 − ⅓e⁴)`. -/
@[euler "E818, 486"]
theorem cubic_right :
    ∃ δ, 0 < δ ∧ Tendsto (fun z ↦ carc z - z ^ 3 / 3) atTop (𝓝 δ) ∧
      ∀ e, 0 < e → e ^ 4 = 3 + 2 * √3 →
        carc e = (e ^ 5 * (3 - e ^ 4 / 3) / 2 + 2 * δ) / 3 := by
  obtain ⟨δ, d0, hδ⟩ := exists_cubic_excess
  refine ⟨δ, d0, hδ, fun e he h ↦ ?_⟩
  have h3 : cthird e = e := (cubic he h).1.symm
  have a1 : (1 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have h2 := ctwo_equal hδ he (by rw [h]; linarith)
  rw [h3] at h2
  linear_combination h2 / 3

end Euler.E818
