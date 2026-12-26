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
# Euler, E587: a minus sign lost (§§ 35–36, pp. 34–35)

Leonhard Euler, « Observationes in aliquot theoremata illustrissimi de la Grange », Opuscula
analytica 2 (1785), pp. 16–41.

**What the pages state.** From `x = 0` to `x = ∞` the integral of
`(2x^k − x^(k−n) − x^(k+n))/(1 − x^(2k)) · dx/(x lx)` is `2 l cos (nπ/2k)`. In the example `k = 2`,
`n = 1` it is `−l 2`. In § 35 the integral of `2 dφ sin φ/cos φ` is first given as `−2 l cos φ`,
and the minus is lost in the next member.

**What this file proves.** The function under the sign is never negative (`integrand_nonneg`), so
that the integral cannot be `2 l cos (nπ/2k)`, which is negative, for any `0 < n < k`
(`section_35`), nor `−l 2` in the example (`section_36`). The function to be integrated in § 35 has
`−2 l cos φ` for its integral (`primitive`).

**Limits.** The right value, `−2 l cos (nπ/2k)`, is not proved.
-/

namespace Euler.E587

open Real MeasureTheory

/-- The function under the sign of integration in § 35. -/
noncomputable def f (k n x : ℝ) : ℝ :=
  (2 * x ^ k - x ^ (k - n) - x ^ (k + n)) / (1 - x ^ (2 * k)) / (x * log x)

/-- § 35. The function is nowhere negative. -/
@[euler "E587, 35"]
theorem integrand_nonneg {k n x : ℝ} (hk : 0 < k) (hx : 0 < x) : 0 ≤ f k n x := by
  have h1 : 2 * x ^ k - x ^ (k - n) - x ^ (k + n) ≤ 0 := by
    have e1 : x ^ (k - n) = x ^ k * (x ^ (n / 2) ^ 1)⁻¹ * (x ^ (n / 2))⁻¹ := by
      rw [pow_one, mul_assoc, ← mul_inv, ← rpow_add hx, ← rpow_neg hx.le, ← rpow_add hx]
      ring_nf
    have e2 : x ^ (k + n) = x ^ k * x ^ (n / 2) * x ^ (n / 2) := by
      rw [← rpow_add hx, ← rpow_add hx]
      ring_nf
    have hp : 0 < x ^ (n / 2) := rpow_pos_of_pos hx _
    have hq : 0 < x ^ k := rpow_pos_of_pos hx _
    rw [e1, e2, pow_one]
    generalize x ^ (n / 2) = y at *
    have h : 2 * x ^ k - x ^ k * y⁻¹ * y⁻¹ - x ^ k * y * y = -(x ^ k * (y⁻¹ - y) ^ 2) := by
      field_simp
      ring
    rw [h]
    exact neg_nonpos.2 (by positivity)
  rw [f, div_div]
  refine div_nonneg_of_nonpos h1 ?_
  rcases le_total x 1 with h | h
  · have h2 : x ^ (2 * k) ≤ 1 := rpow_le_one hx.le h (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos hx.le (log_nonpos hx.le h))
  · have h2 : 1 ≤ x ^ (2 * k) := one_le_rpow h (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hx.le (log_nonneg h))

/-- § 35. The integral is not `2 l cos (nπ/2k)`, which is negative. -/
@[euler "E587, 35"]
theorem section_35 {k n : ℝ} (hn : 0 < n) (hnk : n < k) :
    2 * log (cos (n * π / (2 * k))) < 0 ∧
      ∫ x in Set.Ioi (0 : ℝ), f k n x ≠ 2 * log (cos (n * π / (2 * k))) := by
  have hk : 0 < k := hn.trans hnk
  have h0 : 0 < n * π / (2 * k) := by positivity
  have h1 : n * π / (2 * k) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos (sub_pos.2 hnk) pi_pos]
  have h2 : 0 < cos (n * π / (2 * k)) := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have h3 : cos (n * π / (2 * k)) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
  have h4 : 2 * log (cos (n * π / (2 * k))) < 0 := by linarith [log_neg h2 h3]
  have h5 : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), f k n x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦ integrand_nonneg hk hx
  exact ⟨h4, (h4.trans_le h5).ne'⟩

/-- § 36. For `k = 2` and `n = 1` the integral is not `−l 2`. -/
@[euler "E587, 35"]
theorem section_36 : 2 * log (cos (1 * π / (2 * 2))) = -log 2 ∧
    ∫ x in Set.Ioi (0 : ℝ), f 2 1 x ≠ -log 2 := by
  have h : 2 * log (cos (1 * π / (2 * 2))) = -log 2 := by
    rw [show 1 * π / (2 * 2) = π / 4 by ring, cos_pi_div_four,
      log_div (by positivity) (by norm_num),
      log_sqrt (by norm_num)]
    ring
  exact ⟨h, h ▸ (section_35 one_pos one_lt_two).2⟩

/-- § 35. The integral of `2 dφ sin φ/cos φ` is `−2 l cos φ`. -/
@[euler "E587, 35"]
theorem primitive {φ : ℝ} (h : cos φ ≠ 0) :
    HasDerivAt (fun φ ↦ -2 * log (cos φ)) (2 * (sin φ / cos φ)) φ := by
  have h1 := ((hasDerivAt_cos φ).log h).const_mul (-2)
  convert h1 using 1
  ring

end Euler.E587
