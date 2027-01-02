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
# Euler, E101: a sign in the products for the exponential (§§ 162–163, pp. 123–126)

Leonhard Euler, « Introductio in analysin infinitorum », tomus primus, Lausanne 1748.

**What the pages state.** § 162: `(eˣ + eᶜe⁻ˣ)/(1 + eᶜ)` is the product of the factors
`1 − (4cx + 4xx)/(nnππ + cc)` for `n` odd, and `(eˣ − eᶜe⁻ˣ)/(1 − eᶜ)` that of `1 − 2x/c` and the
same factors for `n` even. § 163: `(cos v + cos g)/(1 + cos g)` is the product of
`(1 − vv/(nπ − g)²)(1 − vv/(nπ + g)²)` for `n` odd.

**What this file proves.** In the numerators of § 162 the second sign must be a minus: with
`4cx − 4xx` both products are right (`odd`, `even`). As printed the first is false for all positive
`c` and `x` with `4cx + 4xx ≤ ππ + cc` (`printed`). The product of § 163 is right as printed
(`cosines`); the wrong sign, which recurs on the way to it, has no effect on it.

The products by pairs of pp. 124–125, where the same sign returns: with `2cy − yy` in the factors
the page gives with `−(2cy + yy)`, the four combinations are right (`combination_one` to
`combination_four`). So are those of § 163 for the circle, `(sin g + sin v)/sin g` and
`(cos v − cos g)/(1 − cos g)`, with `2gv + vv` in the factors the page gives with `−(2gv − vv)`
(`circle_second`, `circle_fourth`); the third comes from the second with `−v`.

**Limits.** The factors of § 163 taken one by one, `1 ± v/(nπ ∓ g)`, are not treated, nor the
expressions of § 164.
-/

namespace Euler.E101Products

open Filter Topology
open scoped Real

namespace Complex

open _root_.Complex

/-- The partial products of the cosine. -/
noncomputable def cosPartialProd (z : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - z ^ 2 / (2 * (j : ℂ) + 1) ^ 2)

theorem two_mul_add_one_ne_zero (n : ℕ) : 2 * (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (by omega : 2 * n + 1 ≠ 0)

theorem cosPartialProd_add_two (z : ℂ) (n : ℕ) :
    cosPartialProd (z + 2) n * (2 * n - 1 - z) = -(cosPartialProd z n * (2 * n + 1 + z)) := by
  induction n with
  | zero => simp [cosPartialProd]; ring
  | succ n ih =>
    have h := two_mul_add_one_ne_zero n
    have e (w : ℂ) : cosPartialProd w (n + 1) =
        cosPartialProd w n * ((2 * n + 1 - w) * (2 * n + 1 + w) / (2 * n + 1) ^ 2) := by
      rw [cosPartialProd, Finset.prod_range_succ, ← cosPartialProd]
      congr 1
      field_simp
      ring
    rw [e, e]
    push_cast
    linear_combination (2 * n + 3 + z) * (2 * n + 1 - z) / (2 * n + 1) ^ 2 * ih

theorem tendsto_cosPartialProd_add_two {z l : ℂ}
    (h : Tendsto (cosPartialProd z) atTop (𝓝 l)) :
    Tendsto (cosPartialProd (z + 2)) atTop (𝓝 (-l)) := by
  have hn : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hr : Tendsto (fun n : ℕ ↦ (2 + (1 + z) * (n : ℂ)⁻¹) / (2 - (1 + z) * (n : ℂ)⁻¹)) atTop
      (𝓝 1) := by
    have h := ((hn.const_mul (1 + z)).const_add 2).div ((hn.const_mul (1 + z)).const_sub 2)
      (by simp)
    rw [mul_zero, add_zero, sub_zero, div_self two_ne_zero] at h
    exact h
  have hd : ∀ᶠ n : ℕ in atTop, 2 - (1 + z) * (n : ℂ)⁻¹ ≠ 0 :=
    ((hn.const_mul (1 + z)).const_sub 2).eventually_ne (by simp)
  have h1 := (h.mul hr).neg
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [hd, eventually_ne_atTop 0] with n hn hn0
  have hn0' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have e1 : 2 * (n : ℂ) - 1 - z = n * (2 - (1 + z) * (n : ℂ)⁻¹) := by field_simp; ring
  have e2 : 2 * (n : ℂ) + 1 + z = n * (2 + (1 + z) * (n : ℂ)⁻¹) := by field_simp; ring
  have h2 := cosPartialProd_add_two z n
  rw [e1, e2] at h2
  rw [← mul_div_assoc, neg_eq_iff_eq_neg, div_eq_iff hn]
  refine mul_left_cancel₀ hn0' ?_
  linear_combination h2

theorem tendsto_cosPartialProd_two_mul_nat (m : ℕ) :
    Tendsto (cosPartialProd (2 * m)) atTop (𝓝 (cos (π * (2 * m) / 2))) := by
  induction m with
  | zero => simpa using tendsto_const_nhds.congr fun n ↦ by simp [cosPartialProd]
  | succ m ih =>
    have h := tendsto_cosPartialProd_add_two ih
    rw [← cos_add_pi] at h
    convert h using 2
    · push_cast; ring
    · push_cast; ring_nf

theorem prod_two_mul (z : ℂ) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n), (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2) =
      cosPartialProd z n * ∏ j ∈ Finset.range n, (1 - (z / 2) ^ 2 / ((j : ℂ) + 1) ^ 2) := by
  induction n with
  | zero => simp [cosPartialProd]
  | succ n ih =>
    have h : z ^ 2 / (((2 * n + 1 : ℕ) : ℂ) + 1) ^ 2 = (z / 2) ^ 2 / ((n : ℂ) + 1) ^ 2 := by
      have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [show ((2 * n + 1 : ℕ) : ℂ) + 1 = 2 * ((n : ℂ) + 1) by push_cast; ring]
      field_simp
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, h, cosPartialProd, cosPartialProd, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    ring

/-- **Euler's product for the cosine.** -/
theorem tendsto_euler_cos_prod (z : ℂ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - z ^ 2 / (2 * (j : ℂ) + 1) ^ 2)) atTop
      (𝓝 (cos (π * z / 2))) := by
  change Tendsto (cosPartialProd z) atTop _
  by_cases hs : sin (π * (z / 2)) = 0
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
    have hz : z = 2 * k := by
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      refine mul_left_cancel₀ this ?_
      linear_combination 2 * hk
    have h := tendsto_cosPartialProd_two_mul_nat k.natAbs
    rcases k.natAbs_eq with e | e
    · have e' : (k : ℂ) = (k.natAbs : ℂ) := by simpa using congrArg (Int.cast (R := ℂ)) e
      rwa [hz, e']
    · have e' : (k : ℂ) = -(k.natAbs : ℂ) := by simpa using congrArg (Int.cast (R := ℂ)) e
      rw [hz, e', show (π : ℂ) * (2 * -(k.natAbs : ℂ)) / 2 = -(π * (2 * k.natAbs) / 2) by ring,
        cos_neg]
      refine h.congr fun n ↦ ?_
      simp only [cosPartialProd]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
  · have h1 := (tendsto_euler_sin_prod z).comp (tendsto_id.const_mul_atTop' (zero_lt_two (α := ℕ)))
    have h2 := tendsto_euler_sin_prod (z / 2)
    have h3 := h1.div (h2.const_mul 2) (mul_ne_zero two_ne_zero hs)
    have h4 : sin (π * z) / (2 * sin (π * (z / 2))) = cos (π * z / 2) := by
      rw [show (π : ℂ) * z = 2 * (π * (z / 2)) by ring, sin_two_mul,
        div_eq_iff (mul_ne_zero two_ne_zero hs)]
      ring_nf
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [h2.eventually_ne hs] with n hn
    simp only [Pi.div_apply, Function.comp_apply, id_eq]
    rw [prod_two_mul, div_eq_iff (mul_ne_zero two_ne_zero hn)]
    ring

end Complex

/-- The product for the hyperbolic cosine. -/
theorem cosh_prod (z : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 + 4 * z ^ 2 / ((2 * j + 1) * π) ^ 2)) atTop
      (𝓝 (Real.cosh z)) := by
  have h := (_root_.Complex.continuous_re.tendsto _).comp
    (Complex.tendsto_euler_cos_prod (2 * z / π * _root_.Complex.I))
  have hπ : (π : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (π : ℂ) * (2 * z / π * _root_.Complex.I) / 2 = z * _root_.Complex.I by field_simp,
    _root_.Complex.cos_mul_I, ← _root_.Complex.ofReal_cosh, _root_.Complex.ofReal_re] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, ← _root_.Complex.ofReal_re (∏ j ∈ Finset.range n, _)]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_pow, _root_.Complex.I_sq, div_pow, mul_pow, mul_pow]
  rw [mul_neg_one, neg_div, sub_neg_eq_add, div_div, mul_comm ((π : ℂ) ^ 2)]
  norm_num

/-- The product for the hyperbolic sine. -/
theorem sinh_prod (z : ℝ) :
    Tendsto (fun n : ℕ ↦ z * ∏ j ∈ Finset.range n, (1 + z ^ 2 / ((j + 1) * π) ^ 2)) atTop
      (𝓝 (Real.sinh z)) := by
  have h := (_root_.Complex.continuous_im.tendsto _).comp
    (_root_.Complex.tendsto_euler_sin_prod (z / π * _root_.Complex.I))
  have hπ : (π : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (π : ℂ) * (z / π * _root_.Complex.I) = z * _root_.Complex.I by field_simp,
    _root_.Complex.sin_mul_I, ← _root_.Complex.ofReal_sinh,
    _root_.Complex.im_ofReal_mul, _root_.Complex.I_im, mul_one] at h
  refine h.congr fun n ↦ ?_
  have e : ∏ j ∈ Finset.range n, (1 - (z / π * _root_.Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) =
      ((∏ j ∈ Finset.range n, (1 + z ^ 2 / ((j + 1) * π) ^ 2) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_pow, _root_.Complex.I_sq, div_pow, mul_pow]
    rw [mul_neg_one, neg_div, sub_neg_eq_add, div_div, mul_comm ((π : ℂ) ^ 2)]
  rw [Function.comp_apply, e, mul_right_comm, ← _root_.Complex.ofReal_mul,
    _root_.Complex.im_ofReal_mul, _root_.Complex.I_im, mul_one]

theorem exp_quotient_cosh (c x : ℝ) : (Real.exp x + Real.exp c * Real.exp (-x)) /
    (1 + Real.exp c) = Real.cosh (x - c / 2) / Real.cosh (c / 2) := by
  have h := Real.exp_pos (c / 2)
  have hx := Real.exp_pos x
  have e : Real.exp c = Real.exp (c / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [Real.cosh_eq, Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, e, Real.exp_neg,
    Real.exp_neg]
  generalize Real.exp (c / 2) = a at *
  generalize Real.exp x = b at *
  field_simp
  ring

theorem exp_quotient_sinh {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    (Real.exp x - Real.exp c * Real.exp (-x)) / (1 - Real.exp c) =
      Real.sinh (c / 2 - x) / Real.sinh (c / 2) := by
  have hs : Real.sinh (c / 2) ≠ 0 := by simpa using hc
  have h := Real.exp_pos (c / 2)
  have hx := Real.exp_pos x
  have e : Real.exp c = Real.exp (c / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h1 : 1 - Real.exp c ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ne_eq, Real.exp_eq_one_iff]; exact hc
  rw [div_eq_div_iff h1 hs]
  rw [Real.sinh_eq, Real.sinh_eq, neg_sub, Real.exp_sub, Real.exp_sub, e, Real.exp_neg,
    Real.exp_neg]
  generalize Real.exp (c / 2) = a at *
  generalize Real.exp x = b at *
  field_simp
  ring

/-- § 162, first form, with the sign put right. -/
@[euler "E101, 123"]
theorem odd (c x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n,
      (1 - (4 * c * x - 4 * x ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 + c ^ 2))) atTop
      (𝓝 ((Real.exp x + Real.exp c * Real.exp (-x)) / (1 + Real.exp c))) := by
  rw [exp_quotient_cosh]
  refine ((cosh_prod (x - c / 2)).div (cosh_prod (c / 2)) (Real.cosh_pos _).ne').congr fun n ↦ ?_
  rw [Pi.div_apply, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have : 0 < (2 * (j : ℝ) + 1) ^ 2 * π ^ 2 := by positivity
  have h1 : (2 * (j : ℝ) + 1) ^ 2 * π ^ 2 + c ^ 2 ≠ 0 := by positivity
  rw [mul_pow, div_eq_iff (by positivity)]
  field_simp
  ring

/-- § 162, second form, with the sign put right. -/
@[euler "E101, 123"]
theorem even {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - 2 * x / c) * ∏ j ∈ Finset.range n,
      (1 - (4 * c * x - 4 * x ^ 2) / ((2 * (j + 1)) ^ 2 * π ^ 2 + c ^ 2))) atTop
      (𝓝 ((Real.exp x - Real.exp c * Real.exp (-x)) / (1 - Real.exp c))) := by
  rw [exp_quotient_sinh hc]
  have hs : Real.sinh (c / 2) ≠ 0 := by simpa using hc
  refine ((sinh_prod (c / 2 - x)).div (sinh_prod (c / 2)) hs).congr fun n ↦ ?_
  rw [Pi.div_apply, mul_div_mul_comm, ← Finset.prod_div_distrib]
  congr 1
  · field_simp
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have : 0 < ((j : ℝ) + 1) ^ 2 * π ^ 2 := by positivity
  have h1 : (2 * ((j : ℝ) + 1)) ^ 2 * π ^ 2 + c ^ 2 ≠ 0 := by positivity
  rw [mul_pow, div_eq_iff (by positivity)]
  field_simp
  ring

/-- § 162 as printed, with `4cx + 4xx`, is false. -/
@[euler "E101, 123"]
theorem printed {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (h : 4 * c * x + 4 * x ^ 2 ≤ π ^ 2 + c ^ 2) :
    ¬ Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n,
      (1 - (4 * c * x + 4 * x ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 + c ^ 2))) atTop
      (𝓝 ((Real.exp x + Real.exp c * Real.exp (-x)) / (1 + Real.exp c))) := by
  intro hp
  have ht := odd c x
  set L := (Real.exp x + Real.exp c * Real.exp (-x)) / (1 + Real.exp c)
  have hL : 0 < L := by positivity
  set a : ℕ → ℝ := fun j ↦ 1 - (4 * c * x + 4 * x ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 + c ^ 2) with ha
  set b : ℕ → ℝ := fun j ↦ 1 - (4 * c * x - 4 * x ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 + c ^ 2) with hb
  have hD (j : ℕ) : π ^ 2 + c ^ 2 ≤ (2 * (j : ℝ) + 1) ^ 2 * π ^ 2 + c ^ 2 := by
    have : (1 : ℝ) ≤ (2 * j + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    nlinarith [sq_nonneg π]
  have hD0 (j : ℕ) : 0 < (2 * (j : ℝ) + 1) ^ 2 * π ^ 2 + c ^ 2 := by positivity
  have ha0 (j : ℕ) : 0 ≤ a j := by
    rw [ha, sub_nonneg, div_le_one (hD0 j)]
    exact h.trans (hD j)
  have hab (j : ℕ) : a j < b j := by
    have : (4 * c * x - 4 * x ^ 2) / ((2 * (j : ℝ) + 1) ^ 2 * π ^ 2 + c ^ 2) <
        (4 * c * x + 4 * x ^ 2) / ((2 * (j : ℝ) + 1) ^ 2 * π ^ 2 + c ^ 2) :=
      div_lt_div_of_pos_right (by nlinarith [pow_pos hx 2]) (hD0 j)
    simp only [ha, hb]
    linarith
  have hb0 : 0 < b 0 := (ha0 0).trans_lt (hab 0)
  have h1 : L ≤ a 0 / b 0 * L := by
    refine le_of_tendsto_of_tendsto hp (ht.const_mul (a 0 / b 0)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change ∏ j ∈ Finset.range (m + 1), a j ≤ a 0 / b 0 * ∏ j ∈ Finset.range (m + 1), b j
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have h2 : ∏ j ∈ Finset.range m, a (j + 1) ≤ ∏ j ∈ Finset.range m, b (j + 1) :=
      Finset.prod_le_prod₀ (fun j _ ↦ ha0 _) fun j _ ↦ (hab _).le
    calc _ ≤ (∏ j ∈ Finset.range m, b (j + 1)) * a 0 := mul_le_mul_of_nonneg_right h2 (ha0 0)
      _ = _ := by field_simp
  have h2 : a 0 / b 0 < 1 := (div_lt_one hb0).2 (hab 0)
  nlinarith

/-- The product for the cosine. -/
theorem cos_prod (z : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, (1 - 4 * z ^ 2 / ((2 * j + 1) * π) ^ 2)) atTop
      (𝓝 (Real.cos z)) := by
  have h := (_root_.Complex.continuous_re.tendsto _).comp
    (Complex.tendsto_euler_cos_prod (2 * z / π))
  have hπ : (π : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (π : ℂ) * (2 * z / π) / 2 = z by field_simp,
    ← _root_.Complex.ofReal_cos, _root_.Complex.ofReal_re] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, ← _root_.Complex.ofReal_re (∏ j ∈ Finset.range n, _)]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [div_pow, mul_pow, mul_pow, div_div, mul_comm ((π : ℂ) ^ 2)]
  norm_num

/-- § 163: the product for `(cos v + cos g)/(1 + cos g)`, right as printed. -/
@[euler "E101, 125"]
theorem cosines {g : ℝ} (hg : Real.cos (g / 2) ≠ 0) (v : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n,
      ((1 - v ^ 2 / ((2 * j + 1) * π - g) ^ 2) * (1 - v ^ 2 / ((2 * j + 1) * π + g) ^ 2))) atTop
      (𝓝 ((Real.cos v + Real.cos g) / (1 + Real.cos g))) := by
  have e1 : Real.cos v + Real.cos g = 2 * (Real.cos ((v + g) / 2) * Real.cos ((v - g) / 2)) := by
    rw [Real.cos_add_cos]; ring
  have e2 : 1 + Real.cos g = 2 * (Real.cos (g / 2) * Real.cos (g / 2)) := by
    have := Real.cos_sq (g / 2)
    rw [mul_div_cancel₀ g two_ne_zero] at this
    linarith
  rw [e1, e2, mul_div_mul_left _ _ two_ne_zero]
  refine (((cos_prod _).mul (cos_prod _)).div ((cos_prod _).mul (cos_prod _))
    (mul_ne_zero hg hg)).congr fun n ↦ ?_
  simp only [Pi.div_apply]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hN : (2 * (j : ℝ) + 1) * π ≠ 0 := by positivity
  have hp : (2 * (j : ℝ) + 1) * π - g ≠ 0 := fun h ↦ hg (by
    rw [Real.cos_eq_zero_iff]
    exact ⟨j, by push_cast; linarith⟩)
  have hm : (2 * (j : ℝ) + 1) * π + g ≠ 0 := fun h ↦ hg (by
    rw [Real.cos_eq_zero_iff]
    exact ⟨-j - 1, by push_cast; linarith⟩)
  generalize (2 * (j : ℝ) + 1) * π = N at *
  have h3 : 1 - 4 * (g / 2) ^ 2 / N ^ 2 = (N - g) * (N + g) / N ^ 2 := by field_simp; ring
  rw [h3]
  field_simp
  ring

/-! ### The products by pairs (pp. 124–126) -/

/-- The exponentials of the combinations, in the letters `a = e^(y/2)` and `b = e^c`. -/
theorem exp_letters (c y : ℝ) : Real.exp y = Real.exp (y / 2) ^ 2 ∧
    Real.exp (-y) = (Real.exp (y / 2) ^ 2)⁻¹ ∧ Real.exp (-c) = (Real.exp c)⁻¹ ∧
    Real.exp (-(y / 2)) = (Real.exp (y / 2))⁻¹ := by
  refine ⟨?_, ?_, Real.exp_neg c, Real.exp_neg _⟩
  · rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  · rw [Real.exp_neg, ← Real.exp_natCast_mul]; congr 2; push_cast; ring

/-- **p. 124**, the first form by the third: `y = 2x`, with `2cy − yy` where the page repeats
the sign `+`. -/
@[euler "E101, 124"]
theorem combination_one (c y : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n,
      ((1 - (2 * c * y - y ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 + c ^ 2)) *
        (1 + (2 * c * y + y ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 + c ^ 2)))) atTop
      (𝓝 ((Real.exp y + Real.exp (-y) + Real.exp c + Real.exp (-c)) /
        (2 + Real.exp c + Real.exp (-c)))) := by
  convert (odd c (y / 2)).mul (odd (-c) (y / 2)) using 2 with n
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [neg_sq]; ring
  · obtain ⟨e1, e2, e3, e4⟩ := exp_letters c y
    rw [e1, e2, e3, e4]
    have ha := Real.exp_pos (y / 2)
    have hb := Real.exp_pos c
    generalize Real.exp (y / 2) = a at *
    generalize Real.exp c = b at *
    field_simp
    ring

/-- **p. 124**, the first form by the fourth. -/
@[euler "E101, 124"]
theorem combination_two {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + y / c) * ∏ j ∈ Finset.range n,
      ((1 - (2 * c * y - y ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 + c ^ 2)) *
        (1 + (2 * c * y + y ^ 2) / ((2 * (j + 1)) ^ 2 * π ^ 2 + c ^ 2)))) atTop
      (𝓝 ((Real.exp y - Real.exp (-y) + Real.exp c - Real.exp (-c)) /
        (Real.exp c - Real.exp (-c)))) := by
  convert (odd c (y / 2)).mul (even (neg_ne_zero.2 hc) (y / 2)) using 2 with n
  · rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    · field_simp; ring
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [neg_sq]; ring
  · obtain ⟨e1, e2, e3, e4⟩ := exp_letters c y
    rw [e1, e2, e3, e4]
    have ha := Real.exp_pos (y / 2)
    have hb : Real.exp c ≠ 1 := fun h ↦ hc (Real.exp_eq_one_iff c |>.1 h)
    have hb0 := Real.exp_pos c
    generalize Real.exp (y / 2) = a at *
    generalize Real.exp c = b at *
    have hb1 : b - 1 ≠ 0 := sub_ne_zero.2 hb
    have hb2 : b + 1 ≠ 0 := by positivity
    have i1 : 1 - b⁻¹ = (b - 1) / b := by field_simp
    have i2 : b - b⁻¹ = (b - 1) * (b + 1) / b := by field_simp; ring
    have i3 : 2 - b - b⁻¹ = -((b - 1) * (b - 1)) / b := by field_simp; ring
    have h3 : 1 - b = -(b - 1) := by ring
    simp only [i1, i2]
    field_simp
    ring

/-- **p. 124**, the second form by the third. -/
@[euler "E101, 124"]
theorem combination_three {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - y / c) * ∏ j ∈ Finset.range n,
      ((1 + (2 * c * y + y ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 + c ^ 2)) *
        (1 - (2 * c * y - y ^ 2) / ((2 * (j + 1)) ^ 2 * π ^ 2 + c ^ 2)))) atTop
      (𝓝 ((Real.exp c - Real.exp (-c) - Real.exp y + Real.exp (-y)) /
        (Real.exp c - Real.exp (-c)))) := by
  convert (odd (-c) (y / 2)).mul (even hc (y / 2)) using 2 with n
  · rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    · field_simp
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [neg_sq]; ring
  · obtain ⟨e1, e2, e3, e4⟩ := exp_letters c y
    rw [e1, e2, e3, e4]
    have ha := Real.exp_pos (y / 2)
    have hb : Real.exp c ≠ 1 := fun h ↦ hc (Real.exp_eq_one_iff c |>.1 h)
    have hb0 := Real.exp_pos c
    generalize Real.exp (y / 2) = a at *
    generalize Real.exp c = b at *
    have hb1 : b - 1 ≠ 0 := sub_ne_zero.2 hb
    have hb2 : b + 1 ≠ 0 := by positivity
    have i1 : 1 - b⁻¹ = (b - 1) / b := by field_simp
    have i2 : b - b⁻¹ = (b - 1) * (b + 1) / b := by field_simp; ring
    have i3 : 2 - b - b⁻¹ = -((b - 1) * (b - 1)) / b := by field_simp; ring
    have h3 : 1 - b = -(b - 1) := by ring
    simp only [i2, h3]
    field_simp
    ring

/-- **p. 125**, the second form by the fourth. -/
@[euler "E101, 125"]
theorem combination_four {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - y ^ 2 / c ^ 2) * ∏ j ∈ Finset.range n,
      ((1 - (2 * c * y - y ^ 2) / ((2 * (j + 1)) ^ 2 * π ^ 2 + c ^ 2)) *
        (1 + (2 * c * y + y ^ 2) / ((2 * (j + 1)) ^ 2 * π ^ 2 + c ^ 2)))) atTop
      (𝓝 ((Real.exp y + Real.exp (-y) - Real.exp c - Real.exp (-c)) /
        (2 - Real.exp c - Real.exp (-c)))) := by
  convert (even hc (y / 2)).mul (even (neg_ne_zero.2 hc) (y / 2)) using 2 with n
  · rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    · field_simp; ring
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [neg_sq]; ring
  · obtain ⟨e1, e2, e3, e4⟩ := exp_letters c y
    rw [e1, e2, e3, e4]
    have ha := Real.exp_pos (y / 2)
    have hb : Real.exp c ≠ 1 := fun h ↦ hc (Real.exp_eq_one_iff c |>.1 h)
    have hb0 := Real.exp_pos c
    generalize Real.exp (y / 2) = a at *
    generalize Real.exp c = b at *
    have hb1 : b - 1 ≠ 0 := sub_ne_zero.2 hb
    have hb2 : b + 1 ≠ 0 := by positivity
    have i1 : 1 - b⁻¹ = (b - 1) / b := by field_simp
    have i2 : b - b⁻¹ = (b - 1) * (b + 1) / b := by field_simp; ring
    have i3 : 2 - b - b⁻¹ = -((b - 1) * (b - 1)) / b := by field_simp; ring
    have h3 : 1 - b = -(b - 1) := by ring
    simp only [i1, i3, h3]
    field_simp
    ring

/-- The product for the sine. -/
theorem sin_prod (z : ℝ) :
    Tendsto (fun n : ℕ ↦ z * ∏ j ∈ Finset.range n, (1 - z ^ 2 / ((j + 1) * π) ^ 2)) atTop
      (𝓝 (Real.sin z)) := by
  have h := Real.tendsto_euler_sin_prod (z / π)
  rw [mul_div_cancel₀ z Real.pi_ne_zero] at h
  refine h.congr fun n ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [div_pow, div_div, ← mul_pow, mul_comm π]

/-- A factor of the second combination. -/
theorem factor_second {g : ℝ} (hs : Real.sin (g / 2) ≠ 0) (hc : Real.cos (g / 2) ≠ 0) (j : ℕ)
    (v : ℝ) :
    (1 - ((g + v) / 2) ^ 2 / (((j : ℝ) + 1) * π) ^ 2) /
        (1 - (g / 2) ^ 2 / (((j : ℝ) + 1) * π) ^ 2) *
      ((1 - 4 * ((g - v) / 2) ^ 2 / ((2 * (j : ℝ) + 1) * π) ^ 2) /
        (1 - 4 * (g / 2) ^ 2 / ((2 * (j : ℝ) + 1) * π) ^ 2)) =
    (1 + (2 * g * v - v ^ 2) / ((2 * (j : ℝ) + 1) ^ 2 * π ^ 2 - g ^ 2)) *
      (1 - (2 * g * v + v ^ 2) / ((2 * ((j : ℝ) + 1)) ^ 2 * π ^ 2 - g ^ 2)) := by
  have hM : 0 < ((j : ℝ) + 1) * π := by positivity
  have hN : 0 < (2 * (j : ℝ) + 1) * π := by positivity
  have hs1 : 2 * (((j : ℝ) + 1) * π) - g ≠ 0 := fun h ↦ hs (Real.sin_eq_zero_iff.2
    ⟨j + 1, by push_cast; linarith⟩)
  have hs2 : 2 * (((j : ℝ) + 1) * π) + g ≠ 0 := fun h ↦ hs (Real.sin_eq_zero_iff.2
    ⟨-(j + 1), by push_cast; linarith⟩)
  have hc1 : (2 * (j : ℝ) + 1) * π - g ≠ 0 := fun h ↦ hc (Real.cos_eq_zero_iff.2
    ⟨j, by push_cast; linarith⟩)
  have hc2 : (2 * (j : ℝ) + 1) * π + g ≠ 0 := fun h ↦ hc (Real.cos_eq_zero_iff.2
    ⟨-j - 1, by push_cast; linarith⟩)
  rw [show (2 * (j : ℝ) + 1) ^ 2 * π ^ 2 - g ^ 2 =
      ((2 * (j : ℝ) + 1) * π - g) * ((2 * (j : ℝ) + 1) * π + g) by ring,
    show (2 * ((j : ℝ) + 1)) ^ 2 * π ^ 2 - g ^ 2 =
      (2 * (((j : ℝ) + 1) * π) - g) * (2 * (((j : ℝ) + 1) * π) + g) by ring]
  generalize ((j : ℝ) + 1) * π = M at *
  generalize (2 * (j : ℝ) + 1) * π = N at *
  have r1 : 1 - (g / 2) ^ 2 / M ^ 2 = (2 * M - g) * (2 * M + g) / (4 * M ^ 2) := by
    field_simp; ring
  have r2 : 1 - 4 * (g / 2) ^ 2 / N ^ 2 = (N - g) * (N + g) / N ^ 2 := by
    field_simp; ring
  rw [r1, r2]
  field_simp
  ring

/-- **p. 126**, § 163, the second combination: `(sin g + sin v)/sin g`, with `2gv + vv` where the
page repeats the sign `−`. -/
@[euler "E101, 126"]
theorem circle_second {g : ℝ} (hg : Real.sin g ≠ 0) (v : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 + v / g) * ∏ j ∈ Finset.range n,
      ((1 + (2 * g * v - v ^ 2) / ((2 * j + 1) ^ 2 * π ^ 2 - g ^ 2)) *
        (1 - (2 * g * v + v ^ 2) / ((2 * (j + 1)) ^ 2 * π ^ 2 - g ^ 2)))) atTop
      (𝓝 ((Real.sin g + Real.sin v) / Real.sin g)) := by
  have hs : Real.sin (g / 2) ≠ 0 := fun h ↦ hg (by
    rw [show g = 2 * (g / 2) by ring, Real.sin_two_mul, h, mul_zero, zero_mul])
  have hc : Real.cos (g / 2) ≠ 0 := fun h ↦ hg (by
    rw [show g = 2 * (g / 2) by ring, Real.sin_two_mul, h, mul_zero])
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have e : (Real.sin g + Real.sin v) / Real.sin g =
      Real.sin ((g + v) / 2) / Real.sin (g / 2) * (Real.cos ((g - v) / 2) / Real.cos (g / 2)) := by
    rw [Real.sin_add_sin, show g = 2 * (g / 2) by ring, Real.sin_two_mul]
    rw [show 2 * (g / 2) = g by ring]
    field_simp
  rw [e]
  refine (((sin_prod _).div (sin_prod _) hs).mul ((cos_prod _).div (cos_prod _) hc)).congr
    fun n ↦ ?_
  simp only [Pi.div_apply]
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  · field_simp
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact factor_second hs hc j v

/-- **p. 126**, § 163, the fourth combination: `(cos v − cos g)/(1 − cos g)`, with `2gv + vv`
where the page repeats the sign `−`. -/
@[euler "E101, 126"]
theorem circle_fourth {g : ℝ} (hs : Real.sin (g / 2) ≠ 0) (v : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - v ^ 2 / g ^ 2) * ∏ j ∈ Finset.range n,
      ((1 + (2 * g * v - v ^ 2) / ((2 * (j + 1)) ^ 2 * π ^ 2 - g ^ 2)) *
        (1 - (2 * g * v + v ^ 2) / ((2 * (j + 1)) ^ 2 * π ^ 2 - g ^ 2)))) atTop
      (𝓝 ((Real.cos v - Real.cos g) / (1 - Real.cos g))) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hs
  have e : (Real.cos v - Real.cos g) / (1 - Real.cos g) =
      Real.sin ((g + v) / 2) / Real.sin (g / 2) * (Real.sin ((g - v) / 2) / Real.sin (g / 2)) := by
    have h1 : 1 - Real.cos g = 2 * Real.sin (g / 2) ^ 2 := by
      have := Real.cos_sq (g / 2)
      have := Real.sin_sq_add_cos_sq (g / 2)
      rw [show 2 * (g / 2) = g by ring] at *
      linarith
    rw [Real.cos_sub_cos, h1, show (v + g) / 2 = (g + v) / 2 by ring,
      show (v - g) / 2 = -((g - v) / 2) by ring, Real.sin_neg]
    field_simp
  rw [e]
  refine (((sin_prod _).div (sin_prod _) hs).mul ((sin_prod _).div (sin_prod _) hs)).congr
    fun n ↦ ?_
  simp only [Pi.div_apply]
  rw [mul_div_mul_comm, mul_div_mul_comm ((g - v) / 2), ← Finset.prod_div_distrib,
    ← Finset.prod_div_distrib, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  · field_simp; ring
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hM : 0 < ((j : ℝ) + 1) * π := by positivity
  have hs1 : 2 * (((j : ℝ) + 1) * π) - g ≠ 0 := fun h ↦ hs (Real.sin_eq_zero_iff.2
    ⟨j + 1, by push_cast; linarith⟩)
  have hs2 : 2 * (((j : ℝ) + 1) * π) + g ≠ 0 := fun h ↦ hs (Real.sin_eq_zero_iff.2
    ⟨-(j + 1), by push_cast; linarith⟩)
  rw [show (2 * ((j : ℝ) + 1)) ^ 2 * π ^ 2 - g ^ 2 =
    (2 * (((j : ℝ) + 1) * π) - g) * (2 * (((j : ℝ) + 1) * π) + g) by ring]
  generalize ((j : ℝ) + 1) * π = M at *
  have r1 : 1 - (g / 2) ^ 2 / M ^ 2 = (2 * M - g) * (2 * M + g) / (4 * M ^ 2) := by
    field_simp; ring
  rw [r1]
  field_simp
  ring

end Euler.E101Products
