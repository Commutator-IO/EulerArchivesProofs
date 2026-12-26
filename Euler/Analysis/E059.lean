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
# Euler, E059: a series for the circle with its terms displaced (§ 25, p. 98)

Leonhard Euler, « Theoremata circa reductionem formularum integralium ad quadraturam circuli »,
Miscellanea Berolinensia 7 (1743), pp. 91–129.

**What the page states.** With `x = sin(mπ/n)`, `y = cos(mπ/n)`,
`π(p + qy)/(nx)` is
`(p + q)/m + (p − q)/(n − m) − (p + q)/(n + m) − (p − q)/(2n − m) + (p + q)/(2n + m) + …`

**What this file proves.** In the terms of `n + m`, `2n − m`, `3n + m`, `4n − m` and so on
`p + q` and `p − q` must change places. So the series is right (`corrected`). As printed it is so
only for `q = 0` or `n = 2m` (`page_98`).
-/

open Real Filter Topology

namespace Euler.E059

/-- The series for the cotangent. -/
theorem half {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasSum (fun j : ℕ ↦ 1 / (j + a) - 1 / (j + 1 - a)) (π * cot (π * a)) := by
  have hz : (a : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have hn' : (n : ℝ) = a := by exact_mod_cast hn
    rw [← hn'] at h0 h1
    have a1 : 0 < n := by exact_mod_cast h0
    have a2 : n < 1 := by exact_mod_cast h1
    omega
  have c := (summable_cotTerm hz).hasSum
  rw [← cot_series_rep' hz] at c
  have c' : HasSum (fun j : ℕ ↦ 1 / (a - (j + 1)) + 1 / (a + (j + 1)))
      (π * cot (π * a) - 1 / a) := by
    rw [← Complex.hasSum_ofReal]
    push_cast
    exact c
  have t : HasSum (fun j : ℕ ↦ 1 / ((j : ℝ) + a) - 1 / (((j + 1 : ℕ) : ℝ) + a)) (1 / a) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp only [Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((j : ℝ) + a))]
      have : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + a)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using this.const_sub (1 / a)
    · intro j
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have h := c'.add t
  rw [sub_add_cancel] at h
  refine h.congr_fun fun j ↦ ?_
  have e1 : 1 / (a - (j + 1)) = -(1 / (j + 1 - a)) := by
    rw [← one_div_neg_eq_neg_one_div]; congr 1; ring
  push_cast
  rw [e1, show (j : ℝ) + 1 + a = a + (j + 1) by ring]
  ring

/-- **§ 25, p. 98**: the series put right, four terms being taken together. -/
@[euler "E059, 98"]
theorem corrected {m n p q : ℝ} (hm : 0 < m) (hmn : m < n) :
    HasSum (fun j : ℕ ↦ (p + q) / (2 * j * n + m) + (p - q) / ((2 * j + 1) * n - m) -
      (p - q) / ((2 * j + 1) * n + m) - (p + q) / ((2 * j + 2) * n - m))
      (π * (p + q * cos (m / n * π)) / (n * sin (m / n * π))) := by
  have hn : 0 < n := hm.trans hmn
  have a0 : 0 < m / n := by positivity
  have a1 : m / n < 1 := (div_lt_one hn).2 hmn
  have hA := (half (a := m / n / 2) (by linarith) (by linarith)).mul_left ((p + q) / (2 * n))
  have hB := (half (a := (1 - m / n) / 2) (by linarith) (by linarith)).mul_left
    ((p - q) / (2 * n))
  have hs := sin_pos_of_pos_of_lt_pi (x := m / n / 2 * π) (by positivity) (by nlinarith [pi_pos])
  have hc := cos_pos_of_mem_Ioo (x := m / n / 2 * π)
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have e1 : cot (π * (m / n / 2)) = cos (m / n / 2 * π) / sin (m / n / 2 * π) := by
    rw [cot_eq_cos_div_sin, mul_comm]
  have e2 : cot (π * ((1 - m / n) / 2)) = sin (m / n / 2 * π) / cos (m / n / 2 * π) := by
    rw [cot_eq_cos_div_sin, show π * ((1 - m / n) / 2) = π / 2 - m / n / 2 * π by ring,
      cos_pi_div_two_sub, sin_pi_div_two_sub]
  have e3 : sin (m / n * π) = 2 * sin (m / n / 2 * π) * cos (m / n / 2 * π) := by
    rw [← sin_two_mul]; congr 1; ring
  have e4 : cos (m / n * π) = cos (m / n / 2 * π) ^ 2 - sin (m / n / 2 * π) ^ 2 := by
    rw [← cos_two_mul']; congr 1; ring
  have e5 := sin_sq_add_cos_sq (m / n / 2 * π)
  have h := hA.add hB
  rw [e1, e2] at h
  have v : (p + q) / (2 * n) * (π * (cos (m / n / 2 * π) / sin (m / n / 2 * π))) +
      (p - q) / (2 * n) * (π * (sin (m / n / 2 * π) / cos (m / n / 2 * π))) =
      π * (p + q * cos (m / n * π)) / (n * sin (m / n * π)) := by
    rw [e3, e4]
    generalize sin (m / n / 2 * π) = s at *
    generalize cos (m / n / 2 * π) = c at *
    field_simp
    linear_combination p * e5
  rw [v] at h
  refine h.congr_fun fun j ↦ ?_
  have hj := j.cast_nonneg (α := ℝ)
  have f1 : (p + q) / (2 * n) * (1 / (j + m / n / 2)) = (p + q) / (2 * j * n + m) := by
    field_simp
  have f2 : (p + q) / (2 * n) * (1 / (j + 1 - m / n / 2)) = (p + q) / ((2 * j + 2) * n - m) := by
    rw [div_mul_div_comm, mul_one]; congr 1; field_simp
  have f3 : (p - q) / (2 * n) * (1 / (j + (1 - m / n) / 2)) = (p - q) / ((2 * j + 1) * n - m) := by
    rw [div_mul_div_comm, mul_one]; congr 1; field_simp; ring
  have f4 : (p - q) / (2 * n) * (1 / (j + 1 - (1 - m / n) / 2)) =
      (p - q) / ((2 * j + 1) * n + m) := by
    rw [div_mul_div_comm, mul_one]; congr 1; field_simp; ring
  rw [mul_sub, mul_sub, f1, f2, f3, f4]
  ring

/-- **§ 25, p. 98**: the printed series has the sum that is stated only for `q = 0` or `n = 2m`. -/
@[euler "E059, 98"]
theorem page_98 {m n p q : ℝ} (hm : 0 < m) (hmn : m < n)
    (h : HasSum (fun j : ℕ ↦ (p + q) / (2 * j * n + m) + (p - q) / ((2 * j + 1) * n - m) -
      (p + q) / ((2 * j + 1) * n + m) - (p - q) / ((2 * j + 2) * n - m))
      (π * (p + q * cos (m / n * π)) / (n * sin (m / n * π)))) : q = 0 ∨ n = 2 * m := by
  have hn : 0 < n := hm.trans hmn
  have g : ∀ j : ℕ, 0 < 1 / (((2 * j + 1) * n + m) * ((2 * j + 2) * n - m)) := fun j ↦ by
    have : 0 < (2 * j + 2) * n - m := by nlinarith [j.cast_nonneg (α := ℝ)]
    positivity
  by_contra hne
  push Not at hne
  have k : 2 * q * (2 * m - n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hne.1) (fun e ↦ hne.2 (by linarith))
  have d := h.sub (corrected (p := p) (q := q) hm hmn)
  rw [sub_self] at d
  have d2 : HasSum (fun j : ℕ ↦ 1 / (((2 * j + 1) * n + m) * ((2 * j + 2) * n - m))) 0 := by
    have := d.mul_left (2 * q * (2 * m - n))⁻¹
    rw [mul_zero] at this
    refine this.congr_fun fun j ↦ ?_
    have h1 : (2 * j + 1) * n + m ≠ 0 := by positivity
    have h2 : (2 * j + 2) * n - m ≠ 0 := by nlinarith [j.cast_nonneg (α := ℝ)]
    have e : ∀ X s t : ℝ, s ≠ 0 → t ≠ 0 → X - (p + q) / s - (p - q) / t -
        (X - (p - q) / s - (p + q) / t) = 2 * q * (s - t) * (1 / (s * t)) := fun X s t hs ht ↦ by
      field_simp
      ring
    have e' : (2 * j + 1) * n + m - ((2 * j + 2) * n - m) = 2 * m - n := by ring
    rw [e _ _ _ h1 h2, e', inv_mul_cancel_left₀ k]
  have z := (hasSum_zero_iff_of_nonneg fun j ↦ (g j).le).1 d2
  exact (g 0).ne' (congrFun z 0)

end Euler.E059
