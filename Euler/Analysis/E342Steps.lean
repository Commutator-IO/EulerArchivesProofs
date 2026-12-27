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
# Euler, E342: the integral of `e^(-1/x)` by ten steps (§ 327, p. 227)

Leonhard Euler, « Institutionum calculi integralis volumen primum », Petropoli 1768.

**What the pages state.** For `z = ∫ e^(-1/x) dx` from `x = 0` to `x = 1`, § 327 divides the
interval into `n` equal steps and gives a formula of approximation (p. 226, `formula`). With
`n = 10`, Euler says, the value of `z` is found exact to a millionth part of unity.

**What this file proves.** It is not: for `n = 10` the formula differs from `z` by more than seven
millionths (`page_227`).

**The proof.** Below the integral lies `e^(-1/x) P(x)/Q(x)` at `x = 1`, where `P/Q` comes from a
continued fraction (`lower`). The ten exponentials of the formula are bounded above by the series
of `e^x`.

**Limits.** The formula is taken with the two misprints of p. 226 put right: `x³` for `α³`, and
`n - 2n` in the last bracket. The difference is in fact about twelve millionths. What Euler adds,
that twenty steps give a value twenty times more exact, is not treated here.
-/

namespace Euler.E342Steps

open Real Set MeasureTheory

/-- **p. 226, § 327**: the formula of approximation with `n` steps. -/
noncomputable def formula (n : ℕ) : ℝ :=
  1 / n * ∑ k ∈ Finset.Icc 1 n, exp (-(n / k)) - 1 / (2 * n) * exp (-1)
    - 1 / (4 * n ^ 2) * exp (-1)
    + 1 / 6 * ∑ k ∈ Finset.Icc 1 n, exp (-(n / k)) * ((n - 2 * k) / k ^ 4)
    + 1 / (12 * n ^ 3) * exp (-1) - 1 / (48 * n ^ 4) * exp (-1)

/-- The numerator of the fraction. -/
def P (x : ℝ) : ℝ :=
  x ^ 2 + 154 * x ^ 3 + 9990 * x ^ 4 + 357840 * x ^ 5 + 7797312 * x ^ 6 + 107364096 * x ^ 7 +
    940020480 * x ^ 8 + 5135155200 * x ^ 9 + 16694596800 * x ^ 10 + 29510248320 * x ^ 11 +
    23786386560 * x ^ 12 + 5748019200 * x ^ 13

/-- The denominator of the fraction. -/
def Q (x : ℝ) : ℝ :=
  1 + 156 * x ^ 1 + 10296 * x ^ 2 + 377520 * x ^ 3 + 8494200 * x ^ 4 + 122316480 * x ^ 5 +
    1141620480 * x ^ 6 + 6849722880 * x ^ 7 + 25686460800 * x ^ 8 + 57081024000 * x ^ 9 +
    68497228800 * x ^ 10 + 37362124800 * x ^ 11 + 6227020800 * x ^ 12

/-- The derivative of `P`. -/
def P' (x : ℝ) : ℝ :=
  2 * x + 462 * x ^ 2 + 39960 * x ^ 3 + 1789200 * x ^ 4 + 46783872 * x ^ 5 + 751548672 * x ^ 6
    + 7520163840 * x ^ 7 + 46216396800 * x ^ 8 + 166945968000 * x ^ 9 + 324612731520 * x ^ 10 +
    285436638720 * x ^ 11 + 74724249600 * x ^ 12

/-- The derivative of `Q`. -/
def Q' (x : ℝ) : ℝ :=
  156 + 20592 * x + 1132560 * x ^ 2 + 33976800 * x ^ 3 + 611582400 * x ^ 4 + 6849722880 * x ^
    5 + 47948060160 * x ^ 6 + 205491686400 * x ^ 7 + 513729216000 * x ^ 8 + 684972288000 * x ^ 9
    + 410983372800 * x ^ 10 + 74724249600 * x ^ 11

theorem hasDerivAt_P (x : ℝ) : HasDerivAt P (P' x) x := by
  have h : P' x = deriv P x := by
    unfold P P'
    simp (disch := fun_prop) only [deriv_fun_add, deriv_const_mul_field', deriv_pow_field]
    push_cast
    ring
  rw [h]
  exact (show Differentiable ℝ P by unfold P; fun_prop).differentiableAt.hasDerivAt

theorem hasDerivAt_Q (x : ℝ) : HasDerivAt Q (Q' x) x := by
  have h : Q' x = deriv Q x := by
    unfold Q Q'
    simp (disch := fun_prop) only [deriv_fun_add, deriv_const_mul_field', deriv_pow_field,
      deriv_const']
    push_cast
    ring
  rw [h]
  exact (show Differentiable ℝ Q by unfold Q; fun_prop).differentiableAt.hasDerivAt

theorem Q_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Q x := by unfold Q; positivity

theorem P_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P x := by unfold P; positivity

/-- The derivative of `e^(-1/x) P/Q` falls short of `e^(-1/x)` by a single term. -/
theorem identity (x : ℝ) : x ^ 2 * Q x ^ 2 - (P x * Q x + x ^ 2 * (P' x * Q x - P x * Q' x)) =
    2982752926433280000 * x ^ 26 := by
  unfold P Q P' Q'; ring

/-- The integral is at least `e⁻¹ P(1)/Q(1)`. -/
theorem lower : exp (-1) * (81929955953 / 202976401213) ≤ ∫ x in (0 : ℝ)..1, exp (-(1 / x)) := by
  let g : ℝ → ℝ := fun x => exp (-(1 / x)) * (P x / Q x)
  let g' : ℝ → ℝ := fun x => exp (-(1 / x)) * (1 / x ^ 2) * (P x / Q x) +
    exp (-(1 / x)) * ((P' x * Q x - P x * Q' x) / Q x ^ 2)
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have h1 : HasDerivAt (fun x : ℝ => exp (-(1 / x))) (exp (-(1 / x)) * (1 / x ^ 2)) x := by
      have := ((hasDerivAt_inv hx.ne').neg).exp
      simpa [one_div] using this
    exact h1.mul ((hasDerivAt_P x).div (hasDerivAt_Q x) (Q_pos hx.le).ne')
  have hc : ContinuousOn g (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h0
    · have hq : ContinuousAt (fun x => P x / Q x) 0 :=
        (hasDerivAt_P 0).continuousAt.div (hasDerivAt_Q 0).continuousAt (Q_pos le_rfl).ne'
      have hz : P 0 / Q 0 = 0 := by simp [P]
      have hg0 : g 0 = 0 := by simp only [g, hz, mul_zero]
      rw [ContinuousWithinAt, hg0]
      have hq' := (hq.continuousWithinAt (s := Icc 0 1)).tendsto
      rw [hz] at hq'
      refine squeeze_zero' ?_ ?_ hq'
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_nonneg (exp_pos _).le (div_nonneg (P_nonneg hy.1) (Q_pos hy.1).le)
      · filter_upwards [self_mem_nhdsWithin] with y hy
        refine mul_le_of_le_one_left (div_nonneg (P_nonneg hy.1) (Q_pos hy.1).le) ?_
        rw [exp_le_one_iff, neg_nonpos]
        exact one_div_nonneg.2 hy.1
    · exact (hd h0).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun x : ℝ => exp (-(1 / x))) (Icc 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_eq_abs, abs_exp, exp_le_one_iff, neg_nonpos]
    exact one_div_nonneg.2 hy.1
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hc
    (fun x hx => (hd hx.1).hasDerivWithinAt) hi (fun x hx => ?_)
  · have e0 : g 0 = 0 := by simp [g, P]
    have e1 : g 1 = exp (-1) * (81929955953 / 202976401213) := by
      simp only [g, P, Q]; norm_num
    rwa [e0, e1, sub_zero] at h
  · have hq := Q_pos hx.1.le
    have hx0 : 0 < x := hx.1
    have : exp (-(1 / x)) - g' x =
        exp (-(1 / x)) * (2982752926433280000 * x ^ 26 / (x ^ 2 * Q x ^ 2)) := by
      rw [← identity x]
      simp only [g']
      field_simp
    have h2 : 0 ≤ exp (-(1 / x)) * (2982752926433280000 * x ^ 26 / (x ^ 2 * Q x ^ 2)) := by
      positivity
    linarith

/-- An upper bound for `e^(-a)` from the series of `e^a`. -/
theorem exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (n : ℕ)
    (h : 1 / b ≤ ∑ i ∈ Finset.range n, a ^ i / i.factorial) : exp (-a) ≤ b := by
  rw [exp_neg]
  exact inv_le_of_inv_le₀ hb (by rw [← one_div]; exact h.trans (sum_le_exp_of_nonneg ha n))

/-- **p. 227, § 327**: with ten steps the formula is more than seven millionths below the
integral. It is not exact to one millionth. -/
@[euler "E342, 227"]
theorem page_227 : formula 10 + 7 / 1000000 < ∫ x in (0 : ℝ)..1, exp (-(1 / x)) := by
  refine lt_of_lt_of_le ?_ lower
  have h1 : exp (-(10 / 1)) ≤ 45473 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 21 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 : exp (-(10 / 2)) ≤ 6738413 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 16 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h3 : exp (-(10 / 3)) ≤ 35675666 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 13 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h4 : exp (-(10 / 4)) ≤ 82086033 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 12 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h5 : exp (-(10 / 5)) ≤ 135336408 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 11 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h6 : exp (-(10 / 6)) ≤ 188877515 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 10 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h7 : exp (-(10 / 7)) ≤ 239651680 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 10 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h8 : exp (-(10 / 8)) ≤ 286506720 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 9 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h9 : exp (-(10 / 9)) ≤ 329193854 / 10 ^ 9 :=
    exp_neg_le (by norm_num) (by norm_num) 9 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h10 := exp_neg_one_gt_d9
  have e10 : exp (-(10 / 10 : ℝ)) = exp (-1) := by norm_num
  rw [formula, show Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  push_cast
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  linarith

end Euler.E342Steps
