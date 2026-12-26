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
# Euler, E275: a series with cosines in the denominators (p. 164)

Leonhard Euler, « Annotationes in locum quendam Cartesii ad circuli quadraturam spectantem », Novi
Commentarii academiae scientiarum Petropolitanae 8 (1763), pp. 157–168.

**What the page states.** `1/(1 + cos 2Φ) + 1/4(1 + cos Φ) + 1/4²(1 + cos ½Φ) + …` is
`2/(1 − cos 4Φ) − 1/2ΦΦ`.

**What this file proves.** For `0 < Φ < π/2` the sum is `4/(1 − cos 4Φ) − 1/2ΦΦ` (`corrected`). The
printed value is negative for `Φ = 1/2`, though all the terms are positive (`printed_false`).
-/

open Real Filter Topology

namespace Euler.E275

/-- One term, by the square of the cosine, as a difference. -/
theorem term_eq {t : ℝ} (hs : sin t ≠ 0) (hc : cos t ≠ 0) :
    1 / (1 + cos (2 * t)) = 2 / sin (2 * t) ^ 2 - 1 / (2 * sin t ^ 2) := by
  have h : 1 + cos (2 * t) = 2 * cos t ^ 2 := by rw [cos_two_mul]; ring
  rw [h, sin_two_mul]
  have := sin_sq_add_cos_sq t
  field_simp
  linarith

/-- The sum of `n` terms. -/
theorem partial_sum {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (4 ^ k * (1 + cos (2 * (φ / 2 ^ k)))) =
      2 / sin (2 * φ) ^ 2 - 2 / (4 ^ n * sin (2 * (φ / 2 ^ n)) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (0 : ℝ) < φ / 2 ^ n := by positivity
    have hl : φ / 2 ^ n < π / 2 := lt_of_le_of_lt (div_le_self h0.le (one_le_pow₀ one_le_two)) h1
    have hs := (sin_pos_of_pos_of_lt_pi hp (by linarith)).ne'
    have hc := (cos_pos_of_mem_Ioo ⟨by linarith, hl⟩).ne'
    have e : 2 * (φ / 2 ^ (n + 1)) = φ / 2 ^ n := by rw [pow_succ]; field_simp
    have h2 : sin (2 * (φ / 2 ^ n)) ≠ 0 := by
      rw [sin_two_mul]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hs) hc
    rw [Finset.sum_range_succ, ih, e, mul_comm (4 ^ n) (1 + _),
      ← div_div 1, term_eq hs hc, pow_succ]
    field_simp
    ring

/-- **p. 164**, corrected. -/
@[euler "E275, 164"]
theorem corrected {φ : ℝ} (h0 : 0 < φ) (h1 : φ < π / 2) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, 1 / (4 ^ k * (1 + cos (2 * (φ / 2 ^ k))))) atTop
      (𝓝 (4 / (1 - cos (4 * φ)) - 1 / (2 * φ ^ 2))) := by
  simp only [partial_sum h0 h1]
  have e : 4 / (1 - cos (4 * φ)) = 2 / sin (2 * φ) ^ 2 := by
    have : 1 - cos (4 * φ) = 2 * sin (2 * φ) ^ 2 := by
      rw [show 4 * φ = 2 * (2 * φ) by ring, cos_two_mul, cos_sq']
      ring
    rw [this, ← div_div]
    norm_num
  rw [e]
  refine tendsto_const_nhds.sub ?_
  have hx : Tendsto (fun n : ℕ ↦ 2 * (φ / 2 ^ n)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ ?_⟩
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * φ)
      rw [mul_zero] at this
      refine this.congr fun n ↦ ?_
      rw [div_pow, one_pow]
      ring
    · have : (0 : ℝ) < 2 * (φ / 2 ^ n) := by positivity
      exact this.ne'
  have hsinc : Tendsto (fun x : ℝ ↦ sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_sin 0)
    rw [cos_zero] at h
    refine h.congr fun x ↦ ?_
    simp [slope_def_field]
  have h2 := (hsinc.comp hx).pow 2
  have h3 := (h2.inv₀ (by norm_num)).const_mul (1 / (2 * φ ^ 2))
  rw [one_pow, inv_one, mul_one] at h3
  refine h3.congr fun n ↦ ?_
  simp only [Function.comp]
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [h4, div_pow, inv_div]
  field_simp

/-- **p. 164**: for `Φ = 1/2` the printed value is negative, and every term is positive. -/
@[euler "E275, 164"]
theorem printed_false : 2 / (1 - cos (4 * (1 / 2))) - 1 / (2 * (1 / 2 : ℝ) ^ 2) < 0 ∧
    ∀ k : ℕ, 0 < 1 / (4 ^ k * (1 + cos (2 * ((1 / 2 : ℝ) / 2 ^ k)))) := by
  constructor
  · have h : cos (4 * (1 / 2)) < 0 :=
      cos_neg_of_pi_div_two_lt_of_lt (by linarith [pi_lt_d2]) (by linarith [pi_gt_three])
    have : 2 / (1 - cos (4 * (1 / 2))) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    norm_num at this ⊢
    linarith
  · intro k
    have h1 : (1 / 2 : ℝ) / 2 ^ k ≤ 1 / 2 := div_le_self (by norm_num) (one_le_pow₀ one_le_two)
    have h0 : (0 : ℝ) < 1 / 2 / 2 ^ k := by positivity
    have := cos_pos_of_mem_Ioo (x := 2 * ((1 / 2 : ℝ) / 2 ^ k))
      ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    positivity

end Euler.E275
