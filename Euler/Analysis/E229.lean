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
# Euler, E229: windmills with friction (§§ 66–70, pp. 100–104)

Leonhard Euler, « De constructione aptissima molarum alatarum », Novi Commentarii academiae
scientiarum Petropolitanae 4 (1758), pp. 41–108.

**What the pages state.** For sails inclined by `φ` to the axis, whose tips have the velocity
`u = e x tang φ` in a wind of velocity `e`, the effect of the machine is as
`x (1/3 − x/2 + x²/5) sin²φ − μ x tang φ`, where `μ` measures the friction. From the two conditions
of the maximum Euler draws an equation with `sin²φ` in the denominator (p. 102), and concludes in
§§ 67 and 70 that the wind cannot move the machine unless `μ < 1/(6√2)`.

**What this file proves.** The two conditions give the equation with `sin φ`, not `sin²φ`
(`section_66`), and the printed one is never satisfied (`section_66_printed`). The bound is
`μ < 1/6`: the effect can be made positive if and only if `μ < 1/6` (`moves_iff`), so that Euler's
bound excludes frictions which the wind overcomes (`section_67`).

**Limits.** The law of the force of the wind on a sail is Euler's; it is not discussed.
-/

namespace Euler.E229

open Real

/-- The effect of the machine divided by `n e³ f g` (p. 102). -/
noncomputable def effect (μ x φ : ℝ) : ℝ :=
  x * ((1 / 3 - x / 2 + x ^ 2 / 5) * sin φ ^ 2 - μ * tan φ)

/-- The two conditions of the maximum, as on p. 102. -/
theorem conditions (μ x φ : ℝ) (hx : 0 < x) (h0 : 0 < φ) (h1 : φ < π / 2)
    (ha : deriv (fun y ↦ effect μ y φ) x = 0) (hb : deriv (fun ψ ↦ effect μ x ψ) φ = 0) :
    (1 / 3 - x + 3 / 5 * x ^ 2) * sin φ * cos φ = μ ∧
      2 * (1 / 3 - x / 2 + x ^ 2 / 5) * sin φ * cos φ ^ 3 = μ := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have da : HasDerivAt (fun y ↦ effect μ y φ)
      ((1 / 3 - x + 3 / 5 * x ^ 2) * sin φ ^ 2 - μ * tan φ) x := by
    have h := hasDerivAt_id x
    refine (h.mul (((((h.div_const 2).const_sub (1 / 3)).add ((h.pow 2).div_const 5)).mul_const
      (sin φ ^ 2)).sub_const (μ * tan φ))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, id]
    push_cast
    ring
  have db : HasDerivAt (fun ψ ↦ effect μ x ψ)
      (x * ((1 / 3 - x / 2 + x ^ 2 / 5) * (2 * sin φ * cos φ) - μ * (1 / cos φ ^ 2))) φ := by
    refine ((((hasDerivAt_sin φ).pow 2).const_mul (1 / 3 - x / 2 + x ^ 2 / 5)).sub
      ((hasDerivAt_tan hc.ne').const_mul μ)).const_mul x |>.congr_deriv ?_
    push_cast
    ring
  rw [da.deriv, tan_eq_sin_div_cos] at ha
  rw [db.deriv] at hb
  replace hb := (mul_eq_zero.1 hb).resolve_left hx.ne'
  constructor
  · refine mul_left_cancel₀ hs.ne' ?_
    field_simp at ha
    linear_combination ha / 15
  · field_simp at hb
    linear_combination hb / 15

/-- § 66, p. 102, put right: the bracket is divided by `sin φ cos³φ`. -/
@[euler "E229, 102"]
theorem section_66 (μ x φ : ℝ) (hx : 0 < x) (hx1 : x < 1) (h0 : 0 < φ) (h1 : φ < π / 2)
    (ha : deriv (fun y ↦ effect μ y φ) x = 0) (hb : deriv (fun ψ ↦ effect μ x ψ) φ = 0) :
    1 = 3 * μ / (2 * sin φ * cos φ ^ 3) * (8 + sin φ ^ 2 - √(15 * (4 - sin φ ^ 4))) := by
  obtain ⟨e1, e2⟩ := conditions μ x φ hx h0 h1 ha hb
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := sin_sq_add_cos_sq φ
  -- the equation of the second degree for `x`
  have q : 3 * (1 + 2 * sin φ ^ 2) * x ^ 2 - 15 * sin φ ^ 2 * x + 5 * (2 * sin φ ^ 2 - 1) = 0 := by
    refine mul_left_cancel₀ (mul_pos hs hc).ne' ?_
    linear_combination 15 * e1 - 15 * e2 +
      30 * (1 / 3 - x / 2 + x ^ 2 / 5) * sin φ * cos φ * hsc
  have hs1 : sin φ ^ 2 < 1 := by nlinarith
  -- the root which is less than `1`
  have hr : √(15 * (4 - sin φ ^ 4)) = 15 * sin φ ^ 2 - 6 * (1 + 2 * sin φ ^ 2) * x := by
    have hn : 0 ≤ 15 * sin φ ^ 2 - 6 * (1 + 2 * sin φ ^ 2) * x := by
      by_contra hn
      have h2 : 0 < 3 * (1 + 2 * sin φ ^ 2) * (1 - x) := by
        have := sub_pos.2 hx1
        positivity
      nlinarith [mul_pos (sub_pos.2 hx1) (show 0 < 3 * (1 + 2 * sin φ ^ 2) * (1 + x) -
        15 * sin φ ^ 2 by linarith)]
    rw [← sqrt_sq hn]
    congr 1
    linear_combination -12 * (1 + 2 * sin φ ^ 2) * q
  have k : 3 * (1 / 3 - x / 2 + x ^ 2 / 5) *
      (8 + sin φ ^ 2 - (15 * sin φ ^ 2 - 6 * (1 + 2 * sin φ ^ 2) * x)) = 1 := by
    linear_combination (12 * x - 14) / 10 * q
  rw [hr, ← e2, show 3 * (2 * (1 / 3 - x / 2 + x ^ 2 / 5) * sin φ * cos φ ^ 3) /
    (2 * sin φ * cos φ ^ 3) = 3 * (1 / 3 - x / 2 + x ^ 2 / 5) by field_simp, k]

/-- The equation as printed, with `sin²φ`, is never satisfied together with the two conditions. -/
@[euler "E229, 102"]
theorem section_66_printed (μ x φ : ℝ) (hx : 0 < x) (hx1 : x < 1) (h0 : 0 < φ) (h1 : φ < π / 2)
    (ha : deriv (fun y ↦ effect μ y φ) x = 0) (hb : deriv (fun ψ ↦ effect μ x ψ) φ = 0) :
    1 ≠ 3 * μ / (2 * sin φ ^ 2 * cos φ ^ 3) * (8 + sin φ ^ 2 - √(15 * (4 - sin φ ^ 4))) := by
  have h := section_66 μ x φ hx hx1 h0 h1 ha hb
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := sin_sq_add_cos_sq φ
  have hs1 : sin φ < 1 := by nlinarith
  intro h'
  generalize 8 + sin φ ^ 2 - √(15 * (4 - sin φ ^ 4)) = b at *
  field_simp at h h'
  nlinarith [mul_pos hs (pow_pos hc 3)]

/-- The wind can move the machine if and only if `μ < 1/6`. -/
@[euler "E229, 102"]
theorem moves_iff (μ : ℝ) :
    (∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ φ ∈ Set.Ioo 0 (π / 2), 0 < effect μ x φ) ↔ μ < 1 / 6 := by
  constructor
  · rintro ⟨x, ⟨hx, hx1⟩, φ, ⟨h0, h1⟩, h⟩
    have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have h := (mul_pos_iff_of_pos_left hx).1 h
    rw [tan_eq_sin_div_cos] at h
    have h2 : μ < (1 / 3 - x / 2 + x ^ 2 / 5) * (sin φ * cos φ) := by
      have : 0 < sin φ / cos φ := by positivity
      refine lt_of_mul_lt_mul_right ?_ this.le
      have e : (1 / 3 - x / 2 + x ^ 2 / 5) * (sin φ * cos φ) * (sin φ / cos φ) =
        (1 / 3 - x / 2 + x ^ 2 / 5) * sin φ ^ 2 := by field_simp
      rw [e]
      linarith
    have h3 : sin φ * cos φ ≤ 1 / 2 := by
      nlinarith [sin_sq_add_cos_sq φ, sq_nonneg (sin φ - cos φ)]
    have h4 : 0 < sin φ * cos φ := mul_pos hs hc
    have h5 : 1 / 3 - x / 2 + x ^ 2 / 5 ≤ 1 / 3 := by nlinarith
    nlinarith
  · intro h
    refine ⟨min (1 / 2) ((1 / 6 - μ) * 2), ⟨?_, ?_⟩, π / 4,
      ⟨by positivity, by linarith [pi_pos]⟩, ?_⟩
    · exact lt_min (by norm_num) (by linarith)
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · have hm := min_le_right (1 / 2) ((1 / 6 - μ) * 2)
      have hp : 0 < min (1 / 2) ((1 / 6 - μ) * 2) := lt_min (by norm_num) (by linarith)
      unfold effect
      generalize min (1 / 2) ((1 / 6 - μ) * 2) = x at *
      rw [sin_pi_div_four, tan_pi_div_four, div_pow, sq_sqrt zero_le_two]
      refine mul_pos hp ?_
      nlinarith [sq_nonneg x]

/-- §§ 67, 70. The friction `μ = 3/20` is greater than `1/(6√2)`, and the wind overcomes it. -/
@[euler "E229, 102"]
theorem section_67 : 1 / (6 * √2) < (3 / 20 : ℝ) ∧
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ φ ∈ Set.Ioo 0 (π / 2), 0 < effect (3 / 20) x φ := by
  refine ⟨?_, (moves_iff _).2 (by norm_num)⟩
  have h : (1.4 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  linarith

end Euler.E229
