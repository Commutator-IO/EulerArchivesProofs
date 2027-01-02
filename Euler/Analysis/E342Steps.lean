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
`n = 10`, Euler says, the value of `z` is found exact to a millionth part of unity, and twenty
times more exact with `n = 20`.

**What this file proves.** It is not: for `n = 10` the formula differs from `z` by more than seven
millionths (`page_227`). What Euler adds is right: with `n = 20` the formula is within the
twentieth part of a millionth of `z` (`twenty_steps`).

**The proof.** Below the integral lies `e^(-1/x) P(x)/Q(x)` at `x = 1`, where `P/Q` comes from a
continued fraction (`lower`). The ten exponentials of the formula are bounded above by the series
of `e^x`. For twenty steps `z` is bounded on both sides in the same way, by two fractions of
the continued fraction of the exponential integral (`lower_fine`, `upper_fine`), and each
`e^(-20/k)` by the twentieth power of the series of `e^(-1/k)` (`exp_twenty`).

**Limits.** The formula is taken with the two misprints of p. 226 put right: `x³` for `α³`, and
`n - 2n` in the last bracket. The difference is in fact about twelve millionths.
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

/-! ### Twenty steps -/

/-- Bounds for the integral from a function `e^(-1/x) P/Q` whose derivative differs from
`e^(-1/x)` by a single power of `x`. -/
theorem bound_of_identity (P Q P' Q' : ℝ → ℝ) (c : ℝ) (N : ℕ)
    (hP : ∀ x, HasDerivAt P (P' x) x) (hQ : ∀ x, HasDerivAt Q (Q' x) x)
    (hQ0 : ∀ x, 0 ≤ x → 0 < Q x) (hP0 : P 0 = 0)
    (hid : ∀ x, x ^ 2 * Q x ^ 2 - (P x * Q x + x ^ 2 * (P' x * Q x - P x * Q' x)) = c * x ^ N) :
    (0 ≤ c → exp (-1) * (P 1 / Q 1) ≤ ∫ x in (0 : ℝ)..1, exp (-(1 / x))) ∧
    (c ≤ 0 → ∫ x in (0 : ℝ)..1, exp (-(1 / x)) ≤ exp (-1) * (P 1 / Q 1)) := by
  let g : ℝ → ℝ := fun x => exp (-(1 / x)) * (P x / Q x)
  let g' : ℝ → ℝ := fun x => exp (-(1 / x)) * (1 / x ^ 2) * (P x / Q x) +
    exp (-(1 / x)) * ((P' x * Q x - P x * Q' x) / Q x ^ 2)
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have h1 : HasDerivAt (fun x : ℝ => exp (-(1 / x))) (exp (-(1 / x)) * (1 / x ^ 2)) x := by
      have := ((hasDerivAt_inv hx.ne').neg).exp
      simpa [one_div] using this
    exact h1.mul ((hP x).div (hQ x) (hQ0 x hx.le).ne')
  have hc : ContinuousOn g (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h0
    · have hq : ContinuousAt (fun x => P x / Q x) 0 :=
        (hP 0).continuousAt.div (hQ 0).continuousAt (hQ0 0 le_rfl).ne'
      have hz : P 0 / Q 0 = 0 := by simp [hP0]
      have hg0 : g 0 = 0 := by simp only [g, hz, mul_zero]
      rw [ContinuousWithinAt, hg0]
      have hq' := (hq.continuousWithinAt (s := Icc 0 1)).tendsto
      rw [hz] at hq'
      refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp hq')
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [norm_mul, Function.comp_apply]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [norm_eq_abs, abs_exp, exp_le_one_iff, neg_nonpos]
      exact one_div_nonneg.2 hy.1
    · exact (hd h0).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun x : ℝ => exp (-(1 / x))) (Icc 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_eq_abs, abs_exp, exp_le_one_iff, neg_nonpos]
    exact one_div_nonneg.2 hy.1
  have e0 : g 0 = 0 := by simp [g, hP0]
  have e1 : g 1 = exp (-1) * (P 1 / Q 1) := by simp [g]
  have hdiff {x : ℝ} (hx : 0 < x) :
      exp (-(1 / x)) - g' x = exp (-(1 / x)) * (c * x ^ N / (x ^ 2 * Q x ^ 2)) := by
    have hq := hQ0 x hx.le
    rw [← hid x]
    simp only [g']
    field_simp
  refine ⟨fun hc0 ↦ ?_, fun hc0 ↦ ?_⟩
  · have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hc
      (fun x hx => (hd hx.1).hasDerivWithinAt) hi (fun x hx => ?_)
    · rwa [e0, e1, sub_zero] at h
    · have := hdiff hx.1
      have h2 : 0 ≤ exp (-(1 / x)) * (c * x ^ N / (x ^ 2 * Q x ^ 2)) := by
        have := hx.1.le; positivity
      linarith
  · have hc' : ContinuousOn (fun x ↦ -g x) (Icc 0 1) := hc.neg
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one hc'
      (fun x hx => (hd hx.1).neg.hasDerivWithinAt) hi.neg (fun x hx => ?_)
    · simp only [Pi.neg_apply, intervalIntegral.integral_neg, e0, e1] at h
      linarith
    · have := hdiff hx.1
      have h2 : exp (-(1 / x)) * (c * x ^ N / (x ^ 2 * Q x ^ 2)) ≤ 0 := by
        have := hx.1.le
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity))
            (by positivity))
      simp only [Pi.neg_apply]
      linarith

/-- The numerator of the upper bound. -/
def PU (x : ℝ) : ℝ :=
  1 * x ^ 2 + 574 * x ^ 3 + 151206 * x ^ 4 + 24278184 * x ^ 5 + 2661626520 * x ^ 6
    + 211514920560 * x ^ 7 + 12625685587440 * x ^ 8 + 578882803676544 * x ^ 9
    + 20675701210798080 * x ^ 10 + 580081497408000000 * x ^ 11 + 12835326228602572800 * x ^ 12
    + 224057275475772211200 * x ^ 13 + 3076359075463145472000 * x ^ 14
    + 33012151050332521267200 * x ^ 15 + 274100619734480867328000 * x ^ 16
    + 1735840665727030646784000 * x ^ 17 + 8219960304284106233856000 * x ^ 18
    + 28327019542622768340172800 * x ^ 19 + 68414509369912254861312000 * x ^ 20
    + 109732055891564884377600000 * x ^ 21 + 107796785633178751549440000 * x ^ 22
    + 56833722312414571560960000 * x ^ 23 + 12547974425199027978240000 * x ^ 24
    + 620448401733239439360000 * x ^ 25

/-- Its denominator. -/
def QU (x : ℝ) : ℝ :=
  1 + 576 * x ^ 1 + 152352 * x ^ 2 + 24579456 * x ^ 3 + 2709885024 * x ^ 4 + 216790801920 * x ^ 5
    + 13043579915520 * x ^ 6 + 603731413232640 * x ^ 7 + 21809797303029120 * x ^ 8
    + 620367567730606080 * x ^ 9 + 13958270273938636800 * x ^ 10 + 248710997608361164800 * x ^ 11
    + 3502679882984419737600 * x ^ 12 + 38798915626904341708800 * x ^ 13
    + 335333485061101810483200 * x ^ 14 + 2235556567074012069888000 * x ^ 15
    + 11317505120812186103808000 * x ^ 16 + 42607078101881171214336000 * x ^ 17
    + 115985934832898743861248000 * x ^ 18 + 219762823893913409421312000 * x ^ 19
    + 274703529867391761776640000 * x ^ 20 + 209297927518012770877440000 * x ^ 21
    + 85621879439187042631680000 * x ^ 22 + 14890761641597746544640000 * x ^ 23
    + 620448401733239439360000 * x ^ 24

def PU' (x : ℝ) : ℝ :=
  2 * x ^ 1 + 1722 * x ^ 2 + 604824 * x ^ 3 + 121390920 * x ^ 4 + 15969759120 * x ^ 5
    + 1480604443920 * x ^ 6 + 101005484699520 * x ^ 7 + 5209945233088896 * x ^ 8
    + 206757012107980800 * x ^ 9 + 6380896471488000000 * x ^ 10 + 154023914743230873600 * x ^ 11
    + 2912744581185038745600 * x ^ 12 + 43069027056484036608000 * x ^ 13
    + 495182265754987819008000 * x ^ 14 + 4385609915751693877248000 * x ^ 15
    + 29509291317359520995328000 * x ^ 16 + 147959285477113912209408000 * x ^ 17
    + 538213371309832598463283200 * x ^ 18 + 1368290187398245097226240000 * x ^ 19
    + 2304373173722862571929600000 * x ^ 20 + 2371529283929932534087680000 * x ^ 21
    + 1307175613185535145902080000 * x ^ 22 + 301151386204776671477760000 * x ^ 23
    + 15511210043330985984000000 * x ^ 24

def QU' (x : ℝ) : ℝ :=
  576 + 304704 * x ^ 1 + 73738368 * x ^ 2 + 10839540096 * x ^ 3 + 1083954009600 * x ^ 4
    + 78261479493120 * x ^ 5 + 4226119892628480 * x ^ 6 + 174478378424232960 * x ^ 7
    + 5583308109575454720 * x ^ 8 + 139582702739386368000 * x ^ 9
    + 2735820973691972812800 * x ^ 10 + 42032158595813036851200 * x ^ 11
    + 504385903149756442214400 * x ^ 12 + 4694668790855425346764800 * x ^ 13
    + 33533348506110181048320000 * x ^ 14 + 181080081932994977660928000 * x ^ 15
    + 724320327731979910643712000 * x ^ 16 + 2087746826992177389502464000 * x ^ 17
    + 4175493653984354779004928000 * x ^ 18 + 5494070597347835235532800000 * x ^ 19
    + 4395256477878268188426240000 * x ^ 20 + 1883681347662114937896960000 * x ^ 21
    + 342487517756748170526720000 * x ^ 22 + 14890761641597746544640000 * x ^ 23

/-- The numerator of the lower bound. -/
def PL (x : ℝ) : ℝ :=
  1 * x ^ 2 + 598 * x ^ 3 + 164406 * x ^ 4 + 27603576 * x ^ 5 + 3171170520 * x ^ 6
    + 264700079280 * x ^ 7 + 16639333565040 * x ^ 8 + 805742382631680 * x ^ 9
    + 30493039358177280 * x ^ 10 + 909827384681779200 * x ^ 11 + 21499329740242636800 * x ^ 12
    + 402734912351592038400 * x ^ 13 + 5967309913217914060800 * x ^ 14
    + 69562506381535796428800 * x ^ 15 + 632442844514094501888000 * x ^ 16
    + 4428361524949859008512000 * x ^ 17 + 23468389780901400631296000 * x ^ 18
    + 91926839927585808617472000 * x ^ 19 + 257621032546012585562112000 * x ^ 20
    + 493420861373562428866560000 * x ^ 21 + 603899697542086414909440000 * x ^ 22
    + 424891498784370273976320000 * x ^ 23 + 142455601751601614192640000 * x ^ 24
    + 14890761641597746544640000 * x ^ 25

/-- Its denominator. -/
def QL (x : ℝ) : ℝ :=
  1 + 600 * x ^ 1 + 165600 * x ^ 2 + 27931200 * x ^ 3 + 3226053600 * x ^ 4 + 270988502400 * x ^ 5
    + 17162605152000 * x ^ 6 + 838515851712000 * x ^ 7 + 32073231327984000 * x ^ 8
    + 969324324579072000 * x ^ 9 + 23263783789897728000 * x ^ 10 + 444126781443502080000 * x ^ 11
    + 6735922851893114880000 * x ^ 12 + 80831074222717378560000 * x ^ 13
    + 762121556957049569280000 * x ^ 14 + 5588891417685030174720000 * x ^ 15
    + 31437514224478294732800000 * x ^ 16 + 133147119068378660044800000 * x ^ 17
    + 414235481546066942361600000 * x ^ 18 + 915678432891305872588800000 * x ^ 19
    + 1373517649336958808883200000 * x ^ 20 + 1308112046987579817984000000 * x ^ 21
    + 713515661993225355264000000 * x ^ 22 + 186134520519971831808000000 * x ^ 23
    + 15511210043330985984000000 * x ^ 24

def PL' (x : ℝ) : ℝ :=
  2 * x ^ 1 + 1794 * x ^ 2 + 657624 * x ^ 3 + 138017880 * x ^ 4 + 19027023120 * x ^ 5
    + 1852900554960 * x ^ 6 + 133114668520320 * x ^ 7 + 7251681443685120 * x ^ 8
    + 304930393581772800 * x ^ 9 + 10008101231499571200 * x ^ 10 + 257991956882911641600 * x ^ 11
    + 5235553860570696499200 * x ^ 12 + 83542338785050796851200 * x ^ 13
    + 1043437595723036946432000 * x ^ 14 + 10119085512225512030208000 * x ^ 15
    + 75282145924147603144704000 * x ^ 16 + 422431016056225211363328000 * x ^ 17
    + 1746609958624130363731968000 * x ^ 18 + 5152420650920251711242240000 * x ^ 19
    + 10361838088844811006197760000 * x ^ 20 + 13285793345925901128007680000 * x ^ 21
    + 9772504472040516301455360000 * x ^ 22 + 3418934442038438740623360000 * x ^ 23
    + 372269041039943663616000000 * x ^ 24

def QL' (x : ℝ) : ℝ :=
  600 + 331200 * x ^ 1 + 83793600 * x ^ 2 + 12904214400 * x ^ 3 + 1354942512000 * x ^ 4
    + 102975630912000 * x ^ 5 + 5869610961984000 * x ^ 6 + 256585850623872000 * x ^ 7
    + 8723918921211648000 * x ^ 8 + 232637837898977280000 * x ^ 9
    + 4885394595878522880000 * x ^ 10 + 80831074222717378560000 * x ^ 11
    + 1050803964895325921280000 * x ^ 12 + 10669701797398693969920000 * x ^ 13
    + 83833371265275452620800000 * x ^ 14 + 503000227591652715724800000 * x ^ 15
    + 2263501024162437220761600000 * x ^ 16 + 7456238667829204962508800000 * x ^ 17
    + 17397890224934811579187200000 * x ^ 18 + 27470352986739176177664000000 * x ^ 19
    + 27470352986739176177664000000 * x ^ 20 + 15697344563850957815808000000 * x ^ 21
    + 4281093971959352131584000000 * x ^ 22 + 372269041039943663616000000 * x ^ 23


theorem hasDerivAt_PU (x : ℝ) : HasDerivAt PU (PU' x) x := by
  have h : PU' x = deriv PU x := by
    unfold PU PU'
    simp (disch := fun_prop) only [deriv_fun_add, deriv_const_mul_field', deriv_pow_field]
    push_cast
    ring
  rw [h]
  exact (show Differentiable ℝ PU by unfold PU; fun_prop).differentiableAt.hasDerivAt

theorem hasDerivAt_QU (x : ℝ) : HasDerivAt QU (QU' x) x := by
  have h : QU' x = deriv QU x := by
    unfold QU QU'
    simp (disch := fun_prop) only [deriv_fun_add, deriv_const_mul_field', deriv_pow_field,
      deriv_const']
    push_cast
    ring
  rw [h]
  exact (show Differentiable ℝ QU by unfold QU; fun_prop).differentiableAt.hasDerivAt

theorem hasDerivAt_PL (x : ℝ) : HasDerivAt PL (PL' x) x := by
  have h : PL' x = deriv PL x := by
    unfold PL PL'
    simp (disch := fun_prop) only [deriv_fun_add, deriv_const_mul_field', deriv_pow_field]
    push_cast
    ring
  rw [h]
  exact (show Differentiable ℝ PL by unfold PL; fun_prop).differentiableAt.hasDerivAt

theorem hasDerivAt_QL (x : ℝ) : HasDerivAt QL (QL' x) x := by
  have h : QL' x = deriv QL x := by
    unfold QL QL'
    simp (disch := fun_prop) only [deriv_fun_add, deriv_const_mul_field', deriv_pow_field,
      deriv_const']
    push_cast
    ring
  rw [h]
  exact (show Differentiable ℝ QL by unfold QL; fun_prop).differentiableAt.hasDerivAt

/-- The integral from below, to about a hundredth of a millionth. -/
theorem lower_fine : exp (-1) * (2057711442708862146011216381 / 5097728684975832001895021401) ≤
    ∫ x in (0 : ℝ)..1, exp (-(1 / x)) := by
  have h := (bound_of_identity PL QL PL' QL' 9623905480333281923493425053824177930240000000000 50
    hasDerivAt_PL hasDerivAt_QL
    (fun x hx ↦ by unfold QL; positivity) (by simp [PL]) (fun x ↦ by unfold PL QL PL' QL'; ring)).1
    (by norm_num)
  convert h using 2
  simp only [PL, QL]; norm_num

/-- The integral from above, to about a hundredth of a millionth. -/
theorem upper_fine : ∫ x in (0 : ℝ)..1, exp (-(1 / x)) ≤
    exp (-1) * (394538743170447537205615109 / 977421343777135316364285889) := by
  have h := (bound_of_identity PU QU PU' QU' (-384956219213331276939737002152967117209600000000) 49
    hasDerivAt_PU hasDerivAt_QU
    (fun x hx ↦ by unfold QU; positivity) (by simp [PU]) (fun x ↦ by unfold PU QU PU' QU'; ring)).2
    (by norm_num)
  convert h using 2
  simp only [PU, QU]; norm_num

/-- `e^(-20/k)` from the series of `e^(-1/k)`, with fourteen terms. -/
theorem exp_twenty {k : ℕ} {l u : ℝ} (hk : 0 < k)
    (h : l ≤ (∑ i ∈ Finset.range 14, (-1 / (k : ℝ)) ^ i / i.factorial -
        (1 / (k : ℝ)) ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)))) ^ 20 ∧
      0 ≤ ∑ i ∈ Finset.range 14, (-1 / (k : ℝ)) ^ i / i.factorial -
        (1 / (k : ℝ)) ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ))) ∧
      (∑ i ∈ Finset.range 14, (-1 / (k : ℝ)) ^ i / i.factorial +
        (1 / (k : ℝ)) ^ 14 * ((Nat.succ 14 : ℕ) / ((Nat.factorial 14 : ℕ) * (14 : ℕ)))) ^ 20 ≤ u) :
    l ≤ exp (-(20 / k)) ∧ exp (-(20 / k)) ≤ u := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : |(-1 / (k : ℝ))| = 1 / k := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  have hx : |(-1 / (k : ℝ))| ≤ 1 := by
    rw [ha]; exact div_le_one_of_le₀ (by exact_mod_cast hk) hk'.le
  have hb := Real.exp_bound hx (n := 14) (by norm_num)
  rw [ha, abs_le] at hb
  have e : exp (-(20 / (k : ℝ))) = exp (-1 / k) ^ 20 := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  obtain ⟨h1, h0, h2⟩ := h
  constructor
  · exact h1.trans (pow_le_pow_left₀ h0 (by linarith) 20)
  · exact (pow_le_pow_left₀ (exp_pos _).le (by linarith) 20).trans h2

/-- **p. 227, § 327**: « ac vicies exactior prodiret, si pro `n` sumeremus `20` ». With twenty
steps the formula is exact to the twentieth part of a millionth, as Euler says. -/
@[euler "E342, 227"]
theorem twenty_steps : |formula 20 - ∫ x in (0 : ℝ)..1, exp (-(1 / x))| < 1 / (20 * 10 ^ 6) := by
  have hl := lower_fine
  have hu := upper_fine
  have a1 := exp_neg_one_gt_d9
  have a2 := exp_neg_one_lt_d9
  have e1 := exp_twenty (k := 1) (l := 2061152 / 10 ^ 15) (u := 2061155 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e2 := exp_twenty (k := 2) (l := 45399929761 / 10 ^ 15) (u := 45399929764 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e3 := exp_twenty (k := 3) (l := 1272633801338 / 10 ^ 15) (u := 1272633801341 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e4 := exp_twenty (k := 4) (l := 6737946999084 / 10 ^ 15) (u := 6737946999087 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e5 := exp_twenty (k := 5) (l := 18315638888733 / 10 ^ 15) (u := 18315638888736 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e6 := exp_twenty (k := 6) (l := 35673993347251 / 10 ^ 15) (u := 35673993347254 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e7 := exp_twenty (k := 7) (l := 57432619267616 / 10 ^ 15) (u := 57432619267619 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e8 := exp_twenty (k := 8) (l := 82084998623897 / 10 ^ 15) (u := 82084998623900 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e9 := exp_twenty (k := 9) (l := 108368023221894 / 10 ^ 15) (u := 108368023221897 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e10 := exp_twenty (k := 10) (l := 135335283236611 / 10 ^ 15) (u := 135335283236614 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e11 := exp_twenty (k := 11) (l := 162320611181847 / 10 ^ 15) (u := 162320611181850 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e12 := exp_twenty (k := 12) (l := 188875602837560 / 10 ^ 15) (u := 188875602837563 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e13 := exp_twenty (k := 13) (l := 214711172341696 / 10 ^ 15) (u := 214711172341699 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e14 := exp_twenty (k := 14) (l := 239651036441774 / 10 ^ 15) (u := 239651036441777 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e15 := exp_twenty (k := 15) (l := 263597138115725 / 10 ^ 15) (u := 263597138115728 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e16 := exp_twenty (k := 16) (l := 286504796860189 / 10 ^ 15) (u := 286504796860192 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e17 := exp_twenty (k := 17) (l := 308365167896580 / 10 ^ 15) (u := 308365167896583 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e18 := exp_twenty (k := 18) (l := 329192987807904 / 10 ^ 15) (u := 329192987807907 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e19 := exp_twenty (k := 19) (l := 349018070931318 / 10 ^ 15) (u := 349018070931321 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have e20 := exp_twenty (k := 20) (l := 367879441171441 / 10 ^ 15) (u := 367879441171444 / 10 ^ 15)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have f20 : exp (-((20 : ℕ) / (20 : ℕ) : ℝ)) = exp (-1) := by norm_num
  rw [formula, show Finset.Icc 1 20 = Finset.range 21 \ {0} by decide]
  simp only [Finset.sum_sdiff_eq_sub (show {0} ⊆ Finset.range 21 by decide),
    Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_singleton]
  push_cast
  norm_num at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 a1 a2 hl hu ⊢
  rw [abs_lt]
  constructor <;> linarith

end Euler.E342Steps
