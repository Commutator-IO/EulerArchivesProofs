/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E464
import Euler.Attr

@[expose] public section

/-!
# Euler, E587: an integral, and a minus sign lost (§§ 35–36, pp. 34–35)

Leonhard Euler, « Observationes in aliquot theoremata illustrissimi de la Grange », Opuscula
analytica 2 (1785), pp. 16–41.

**What the pages state.** From `x = 0` to `x = ∞` the integral of
`(2x^k − x^(k−n) − x^(k+n))/(1 − x^(2k)) · dx/(x lx)` is `2 l cos (nπ/2k)`. In the example `k = 2`,
`n = 1` it is `−l 2`. In § 35 the integral of `2 dφ sin φ/cos φ` is first given as `−2 l cos φ`,
and the minus is lost in the next member.

**What this file proves.** With the minus put back the theorem is true: the integral converges and
is `−2 l cos (nπ/2k)` for all real `0 < n < k` (`integral_eq`), `l 2` in the example (`example_36`).
As printed it is false for all of them (`section_35`, `section_36`). The integral from `0` to `1` is
the half of it (`half`), as § 35 says. The function to be integrated in § 35 has `−2 l cos φ` for
its integral (`primitive`).

**Limits.** The proof is not Euler's. He integrates in `n` under the sign; here the function is
expanded in powers of `x^(2k)`, each term is integrated by the theorem of E464, § 22, and the sum
is the logarithm of the product for the cosine (`cos_product`).
-/

namespace Euler.E587

open Real MeasureTheory Filter Topology

/-- The function under the sign of integration in § 35. -/
noncomputable def f (k n x : ℝ) : ℝ :=
  (2 * x ^ k - x ^ (k - n) - x ^ (k + n)) / (1 - x ^ (2 * k)) / (x * log x)

/-- The numerator is nowhere positive. -/
theorem num_nonpos {k n x : ℝ} (hx : 0 < x) : 2 * x ^ k - x ^ (k - n) - x ^ (k + n) ≤ 0 := by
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

/-- § 35. The function is nowhere negative. -/
@[euler "E587, 35"]
theorem integrand_nonneg {k n x : ℝ} (hk : 0 < k) (hx : 0 < x) : 0 ≤ f k n x := by
  have h1 := num_nonpos (k := k) (n := n) hx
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

/-! ### The value of the integral -/

/-- The product for the cosine, from Euler's product for the sine. -/
theorem cos_product {x : ℝ} (hx : sin (π * (x / 2)) ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, (1 - x ^ 2 / (2 * (j : ℝ) + 1) ^ 2)) atTop
      (𝓝 (cos (π * (x / 2)))) := by
  have key (N : ℕ) : ∏ j ∈ Finset.range (2 * N), (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) =
      (∏ j ∈ Finset.range N, (1 - x ^ 2 / (2 * (j : ℝ) + 1) ^ 2)) *
        ∏ j ∈ Finset.range N, (1 - (x / 2) ^ 2 / ((j : ℝ) + 1) ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
        ih, Finset.prod_range_succ, Finset.prod_range_succ]
      have h : x ^ 2 / (((2 * N + 1 : ℕ) : ℝ) + 1) ^ 2 = (x / 2) ^ 2 / ((N : ℝ) + 1) ^ 2 := by
        push_cast
        field_simp
        ring
      rw [h]
      push_cast
      ring
  have h1 := (Real.tendsto_euler_sin_prod x).comp
    (tendsto_id.const_mul_atTop' (zero_lt_two (α := ℕ)))
  have h2 := Real.tendsto_euler_sin_prod (x / 2)
  have h3 := h1.div (h2.const_mul 2) (mul_ne_zero two_ne_zero hx)
  have h4 : sin (π * x) / (2 * sin (π * (x / 2))) = cos (π * (x / 2)) := by
    rw [show π * x = 2 * (π * (x / 2)) by ring, sin_two_mul,
      div_eq_iff (mul_ne_zero two_ne_zero hx)]
    ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [h2.eventually_ne hx] with N hN
  simp only [Pi.div_apply, Function.comp_apply, id_eq]
  rw [key]
  rw [div_eq_iff (mul_ne_zero two_ne_zero hN)]
  ring

/-- The series of logarithms for the cosine. -/
theorem hasSum_log_cos {k n : ℝ} (hn : 0 < n) (hnk : n < k) :
    HasSum (fun j : ℕ ↦ -log (1 - (n / ((2 * (j : ℝ) + 1) * k)) ^ 2))
      (-log (cos (n * π / (2 * k)))) := by
  have hk : 0 < k := hn.trans hnk
  have hq (j : ℕ) : (n / ((2 * (j : ℝ) + 1) * k)) ^ 2 < 1 := by
    have h1 : n < (2 * (j : ℝ) + 1) * k := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hk.le]
    have h2 : 0 ≤ n / ((2 * (j : ℝ) + 1) * k) := by positivity
    have h3 : n / ((2 * (j : ℝ) + 1) * k) < 1 := (div_lt_one (hn.trans h1)).2 h1
    exact pow_lt_one₀ h2 h3 two_ne_zero
  have e : π * (n / k / 2) = n * π / (2 * k) := by field_simp
  have h1 : 0 < n * π / (2 * k) := by positivity
  have h2 : n * π / (2 * k) < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos (sub_pos.2 hnk) pi_pos]
  have hs : sin (π * (n / k / 2)) ≠ 0 := by
    rw [e]
    exact (sin_pos_of_pos_of_lt_pi h1 (by linarith)).ne'
  have hc : cos (n * π / (2 * k)) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, h2⟩).ne'
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ neg_nonneg.2
    (log_nonpos (sub_nonneg.2 (hq j).le) (by linarith [sq_nonneg (n / ((2 * (j : ℝ) + 1) * k))]))]
  have h3 := cos_product hs
  rw [e] at h3
  refine (((continuousAt_log hc).tendsto.comp h3).neg).congr fun N ↦ ?_
  rw [Function.comp_apply, Finset.sum_neg_distrib, log_prod]
  · refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 2
    field_simp
  · intro j _ h
    have h4 := hq j
    have h5 : (n / ((2 * (j : ℝ) + 1) * k)) ^ 2 = (n / k) ^ 2 / (2 * (j : ℝ) + 1) ^ 2 := by
      field_simp
    linarith

/-- E464, § 22, with the convergence of the integral. -/
theorem frullani {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : m ≠ n) :
    IntegrableOn (fun z : ℝ ↦ (z ^ m - z ^ n) / log z) (Set.Ioo 0 1) ∧
      ∫ z in Set.Ioo (0 : ℝ) 1, (z ^ m - z ^ n) / log z = log ((m + 1) / (n + 1)) := by
  have h1 := E464.section_22 hm hn
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h1
  refine ⟨Integrable.of_integral_ne_zero ?_, h1⟩
  rw [h1]
  have h2 : 0 < (m + 1) / (n + 1) := by positivity
  refine log_ne_zero_of_pos_of_ne_one h2 fun h3 ↦ h ?_
  rw [div_eq_one_iff_eq (by positivity)] at h3
  linarith

/-- A term of the expansion of the function in powers of `x^(2k)`. -/
noncomputable def term (k n : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (2 * x ^ k - x ^ (k - n) - x ^ (k + n)) * (x ^ (2 * k)) ^ j / (x * log x)

theorem term_nonneg {k n x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) : 0 ≤ term k n j x :=
  div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (num_nonpos hx.1)
    (pow_nonneg (rpow_nonneg hx.1.le _) _))
    (mul_nonpos_of_nonneg_of_nonpos hx.1.le (log_nonpos hx.1.le hx.2.le))

theorem term_integral {k n : ℝ} (hn : 0 < n) (hnk : k - n = 1) (j : ℕ) :
    IntegrableOn (term k n j) (Set.Ioo 0 1) ∧
      ∫ x in Set.Ioo (0 : ℝ) 1, term k n j x = -log (1 - (n / ((2 * (j : ℝ) + 1) * k)) ^ 2) := by
  have hk : 0 < k := by linarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set c : ℝ := (2 * (j : ℝ) + 1) * k with hc
  have hck : k ≤ c := by nlinarith [mul_nonneg hj hk.le]
  have h1 := frullani (m := c - n - 1) (n := c - 1) (by linarith) (by linarith) (by linarith)
  have h2 := frullani (m := c + n - 1) (n := c - 1) (by linarith) (by linarith) (by linarith)
  have e : Set.EqOn (term k n j) (fun x ↦ -((x ^ (c - n - 1) - x ^ (c - 1)) / log x +
      (x ^ (c + n - 1) - x ^ (c - 1)) / log x)) (Set.Ioo 0 1) := by
    intro x hx
    have hl : log x ≠ 0 := (log_neg hx.1 hx.2).ne
    have p (a : ℝ) : x ^ a * (x ^ (2 * k)) ^ j = x * x ^ (a + 2 * k * j - 1) := by
      rw [← rpow_natCast, ← rpow_mul hx.1.le, ← rpow_add hx.1, rpow_sub_one hx.1.ne',
        mul_div_cancel₀ _ hx.1.ne']
    simp only [term]
    rw [sub_mul, sub_mul, mul_assoc, p, p, p,
      show k + 2 * k * j - 1 = c - 1 by rw [hc]; ring,
      show k - n + 2 * k * j - 1 = c - n - 1 by rw [hc]; ring,
      show k + n + 2 * k * j - 1 = c + n - 1 by rw [hc]; ring]
    have := hx.1.ne'
    field_simp
    ring
  refine ⟨((h1.1.add h2.1).neg).congr_fun (fun x hx ↦ (e hx).symm) measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo e, integral_neg, integral_add h1.1 h2.1, h1.2, h2.2]
  have h3 : 0 < c - n := by linarith
  have h4 : 0 < c := by linarith
  have h5 : 0 < c + n := by linarith
  rw [← log_mul (by rw [sub_add_cancel, sub_add_cancel]; positivity)
    (by rw [sub_add_cancel, sub_add_cancel]; positivity)]
  congr 2
  rw [sub_add_cancel, sub_add_cancel, sub_add_cancel]
  field_simp
  ring

theorem log_cos_neg {k n : ℝ} (hn : 0 < n) (hnk : n < k) : log (cos (n * π / (2 * k))) < 0 := by
  linarith [(section_35 hn hnk).1]

/-- From `0` to `1`, when `k − n = 1`. -/
theorem half_one {k n : ℝ} (hn : 0 < n) (hnk : k - n = 1) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f k n x = -log (cos (n * π / (2 * k))) := by
  have hk : 0 < k := by linarith
  have h1 : ∀ j, ∫ x in Set.Ioo (0 : ℝ) 1, ‖term k n j x‖ =
      -log (1 - (n / ((2 * (j : ℝ) + 1) * k)) ^ 2) := fun j ↦ by
    rw [← (term_integral hn hnk j).2]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      simp only [norm_eq_abs, abs_of_nonneg (term_nonneg hx j)]
  have h2 := hasSum_log_cos hn (by linarith : n < k)
  have h3 := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (fun j ↦ (term_integral hn hnk j).1)
    (by simpa only [h1] using h2.summable)
  simp only [(term_integral hn hnk _).2] at h3
  rw [h2.unique h3]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have h4 : x ^ (2 * k) < 1 := rpow_lt_one hx.1.le hx.2 (by linarith)
  have h5 := (hasSum_geometric_of_lt_one (rpow_nonneg hx.1.le (2 * k)) h4).mul_left
    ((2 * x ^ k - x ^ (k - n) - x ^ (k + n)) / (x * log x))
  have h6 : ∀ j, term k n j x = (2 * x ^ k - x ^ (k - n) - x ^ (k + n)) / (x * log x) *
      (x ^ (2 * k)) ^ j := fun j ↦ by rw [term]; ring
  simp only [h6]
  rw [h5.tsum_eq, f]
  ring

/-- The substitution of `x^c` for `x`. -/
theorem f_rpow {k n c x : ℝ} (hc : c ≠ 0) (hx : 0 < x) :
    c * x ^ (c - 1) * f k n (x ^ c) = f (c * k) (c * n) x := by
  have h1 : x ^ (c - 1) = x ^ c / x := by rw [rpow_sub hx, rpow_one]
  have h2 : 0 < x ^ c := rpow_pos_of_pos hx c
  simp only [f, ← rpow_mul hx.le, log_rpow hx, h1]
  rw [mul_sub, mul_add, mul_left_comm c 2 k]
  rcases eq_or_ne (log x) 0 with h | h
  · simp [h]
  rcases eq_or_ne (1 - x ^ (2 * (c * k))) 0 with h' | h'
  · simp [h']
  field_simp

/-- § 35. From `0` to `1` the integral is the half, `−l cos (nπ/2k)`. -/
@[euler "E587, 35"]
theorem half {k n : ℝ} (hn : 0 < n) (hnk : n < k) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f k n x = -log (cos (n * π / (2 * k))) := by
  have hc : 0 < (k - n)⁻¹ := inv_pos.2 (sub_pos.2 hnk)
  have hne : k - n ≠ 0 := (sub_pos.2 hnk).ne'
  set c := (k - n)⁻¹ with hcd
  have h1 := half_one (k := c * k) (n := c * n) (by positivity)
    (by rw [← mul_sub, hcd, inv_mul_cancel₀ hne])
  have h2 : c * n * π / (2 * (c * k)) = n * π / (2 * k) := by
    have : k ≠ 0 := by linarith
    field_simp
  rw [h2] at h1
  rw [← h1]
  have h3 := integral_comp_rpow_Ioi ((Set.Ioo (0 : ℝ) 1).indicator (f k n)) hc.ne'
  have h4 (g : ℝ → ℝ) : ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator g x =
      ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right
      Set.Ioo_subset_Ioi_self]
  rw [← h4 (f k n), ← h3, ← h4]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx : 0 < x := hx
  have h5 : x ^ c ∈ Set.Ioo (0 : ℝ) 1 ↔ x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨fun h ↦ ⟨hx, lt_of_not_ge fun h' ↦ h.2.not_ge (one_le_rpow h' hc.le)⟩,
      fun h ↦ ⟨rpow_pos_of_pos hx c, rpow_lt_one hx.le h.2 hc⟩⟩
  by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (h5.2 h), smul_eq_mul, abs_of_pos hc]
    exact f_rpow hc.ne' hx
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt h5.1 h), smul_zero]

/-- From `1` to `∞` the integral is the same as from `0` to `1`. -/
theorem other_half (k n : ℝ) :
    ∫ x in Set.Ioi (1 : ℝ), f k n x = ∫ x in Set.Ioo (0 : ℝ) 1, f k n x := by
  have h3 := integral_comp_rpow_Ioi ((Set.Ioi (1 : ℝ)).indicator (f k n))
    (neg_ne_zero.2 one_ne_zero)
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi zero_le_one)] at h3
  have h4 : ∫ x in Set.Ioo (0 : ℝ) 1, f k n x =
      ∫ x in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator (f k n) x := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right
      Set.Ioo_subset_Ioi_self]
  rw [← h3, h4]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx : 0 < x := hx
  have h5 : x ^ (-1 : ℝ) ∈ Set.Ioi (1 : ℝ) ↔ x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [rpow_neg_one, Set.mem_Ioi, one_lt_inv₀ hx]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  have h6 := f_rpow (k := k) (n := n) (neg_ne_zero.2 one_ne_zero) hx
  have h7 : f (-1 * k) (-1 * n) x = -f k n x := by
    have a : x ^ k ≠ 0 := (rpow_pos_of_pos hx _).ne'
    have b : x ^ n ≠ 0 := (rpow_pos_of_pos hx _).ne'
    have hk : x ^ (2 * k) = x ^ k * x ^ k := by rw [two_mul, rpow_add hx]
    have hk' : x ^ (2 * -k) = (x ^ k * x ^ k)⁻¹ := by
      rw [← hk, ← rpow_neg hx.le]; ring_nf
    simp only [f, neg_one_mul, hk, hk', rpow_sub hx, rpow_add hx, rpow_neg hx.le]
    rcases eq_or_ne (1 - x ^ k * x ^ k) 0 with h' | h'
    · have h8 : x ^ k * x ^ k = 1 := by linarith
      simp only [h8, inv_one, sub_self, div_zero, zero_div, neg_zero]
    · have h9 : 1 - (x ^ k * x ^ k)⁻¹ = -(1 - x ^ k * x ^ k) / (x ^ k * x ^ k) := by
        field_simp
        ring
      rw [h9]
      rcases eq_or_ne (log x) 0 with h | h
      · simp [h]
      field_simp
      ring
  by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (h5.2 h), smul_eq_mul, abs_neg,
      abs_one]
    linarith
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt h5.1 h), smul_zero]

/-- § 35, with the minus put back. The integral converges and is `−2 l cos (nπ/2k)`. -/
@[euler "E587, 35"]
theorem integral_eq {k n : ℝ} (hn : 0 < n) (hnk : n < k) :
    IntegrableOn (f k n) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), f k n x = -2 * log (cos (n * π / (2 * k))) := by
  have h0 : -log (cos (n * π / (2 * k))) ≠ 0 := (neg_pos.2 (log_cos_neg hn hnk)).ne'
  have h1 := half hn hnk
  have h2 := (other_half k n).trans h1
  have i1 : IntegrableOn (f k n) (Set.Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2
      (Integrable.of_integral_ne_zero (h1 ▸ h0))
  have i2 : IntegrableOn (f k n) (Set.Ioi 1) := Integrable.of_integral_ne_zero (h2 ▸ h0)
  have e : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [e]
  refine ⟨i1.union i2, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    integral_Ioc_eq_integral_Ioo, h1, h2]
  ring

/-- § 36. For `k = 2` and `n = 1` the integral is `l 2`. -/
@[euler "E587, 35"]
theorem example_36 : ∫ x in Set.Ioi (0 : ℝ), f 2 1 x = log 2 := by
  rw [(integral_eq one_pos one_lt_two).2, neg_mul, section_36.1, neg_neg]

end Euler.E587
