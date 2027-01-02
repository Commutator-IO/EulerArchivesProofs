/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.ContFrac
import Euler.Attr

@[expose] public section

/-!
# Euler, E594: a continued fraction whose value is given with the wrong sign (§§ 47–49)

Leonhard Euler, « Methodus inveniendi formulas integrales, quae certis casibus datam inter se
teneant rationem », Opuscula analytica 2 (1785), pp. 178–216; and E595, « Summatio fractionis
continuae cuius indices progressionem arithmeticam constituunt », ibid., pp. 217–239.

**What the pages state.** The fraction `m - b + 1/(2m - b + 1/(3m - b + ⋯))` has the value `-A/B`,
where `A` and `B` are the integrals from `0` to `∞` of `x^(-2 - b/m) e^(-(1 + xx)/(mx))` and
`x^(-1 - b/m) e^(-(1 + xx)/(mx))` (E594, p. 215; E595, § 26, p. 233). For `m = 2n`, `b = n`, § 49
gives the value of the fraction in finite terms, and Euler says that no analytic way is yet open
to prove the agreement (p. 216).

**What this file proves.** For `0 < m` and `b < m`:

* `tendsto_limit`: the fraction converges, to a quotient of two positive series;
* `tendsto_besselI`: the value is `I_(-b/m)(2/m) / I_(1-b/m)(2/m)`, a quotient of modified Bessel
  functions, defined here by their series `I_ν(x) = ∑ (x/2)^(2k + ν) / (k! Γ(k + ν + 1))`
  (`besselI`; it converges for every `ν` and `x > 0`, `summable_besselTerm`). The two series of
  `tendsto_limit` are `Γ(s) m^(s - 1) I_(s-1)(2/m)` (`series_eq_besselI`), and the recurrence
  `I_(ν-1)(x) - I_(ν+1)(x) = (2ν/x) I_ν(x)` that makes the fraction is proved from the series
  (`besselI_sub`).
* `not_tendsto_neg`: it does not converge to `-A/B`, which is negative; nor with the exponents
  `-1 - b/m` and `-b/m`, which a slip in `dv` (p. 214) has changed into the printed ones, nor with
  any others;
* `J_eq`, `tail_eq`: with the slip corrected the integrals satisfy exactly the relation behind the
  fraction, at every step. This does not make their quotient its value;
* `tendsto_coth`: the value of § 49 is right, with `e^(2/n) + 1` for the printed `e^(2/n)`;
  `J_half`: there the corrected integrals are equal, so that `-A/B = -1` for every `n`; as
  printed, `A/B = 1 + n` (`J_printed`).

**Limits.** The value is also given by S. Khrushchev, *Orthogonal Polynomials and Continued
Fractions: From Euler's Point of View* (2008), Theorems 4.36 and 4.38. The Bessel functions are
defined here by their series only: their integral representations, and any link with Euler's
integrals `A` and `B`, are not proved.
-/

open Real Set Filter Topology MeasureTheory
open Euler.ContFrac
namespace Euler.E594
/-- The general term `x^j / (j! s (s + 1) ⋯ (s + j - 1))`. -/
noncomputable def term (x s : ℝ) (j : ℕ) : ℝ :=
  x ^ j / (j.factorial * ∏ i ∈ Finset.range j, (s + i))

/-- The series `1 + x/s + x²/(2 s (s + 1)) + ⋯`. -/
noncomputable def series (x s : ℝ) : ℝ := ∑' j, term x s j

theorem prod_pos {s : ℝ} (hs : 0 < s) (j : ℕ) : 0 < ∏ i ∈ Finset.range j, (s + i) :=
  Finset.prod_pos fun _ _ ↦ by positivity

theorem term_pos {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (j : ℕ) : 0 < term x s j :=
  div_pos (by positivity) (mul_pos (by positivity) (prod_pos hs j))

theorem le_prod {s : ℝ} (hs : 0 < s) (j : ℕ) :
    min 1 s ≤ ∏ i ∈ Finset.range j, (s + i) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Finset.prod_range_succ']
    have : 1 ≤ ∏ i ∈ Finset.range j, (s + (i + 1 : ℕ)) :=
      Finset.one_le_prod₀ fun i _ ↦ by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    push_cast at *
    refine (min_le_right _ _).trans ?_
    nlinarith

theorem summable_term {x s : ℝ} (hx : 0 < x) (hs : 0 < s) : Summable (term x s) := by
  have hm : 0 < min 1 s := lt_min one_pos hs
  refine Summable.of_nonneg_of_le (fun j ↦ (term_pos hx hs j).le) (fun j ↦ ?_)
    ((Real.summable_pow_div_factorial x).mul_right (min 1 s)⁻¹)
  rw [term, ← div_div, div_eq_mul_inv _ (∏ i ∈ Finset.range j, (s + i))]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hm (le_prod hs j)) (by positivity)

theorem series_pos {x s : ℝ} (hx : 0 < x) (hs : 0 < s) : 0 < series x s :=
  (summable_term hx hs).tsum_pos (fun j ↦ (term_pos hx hs j).le) 0 (term_pos hx hs 0)

/-- The relation between three series. -/
theorem series_eq {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    series x s = series x (s + 1) + x / (s * (s + 1)) * series x (s + 2) := by
  have h1 := summable_term hx hs
  have h2 := summable_term hx (show 0 < s + 1 by linarith)
  rw [series, series, h1.tsum_eq_zero_add, h2.tsum_eq_zero_add, series, ← tsum_mul_left,
    add_assoc, ← ((summable_nat_add_iff 1).2 h2).tsum_add
      ((summable_term hx (show 0 < s + 2 by linarith)).mul_left _)]
  refine congrArg₂ (· + ·) (by simp [term]) (tsum_congr fun j ↦ ?_)
  have hP := prod_pos (show 0 < s + 2 by linarith) j
  have e1 : ∏ i ∈ Finset.range (j + 1), (s + 1 + i) =
      (s + 1) * ∏ i ∈ Finset.range j, (s + 2 + i) := by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  have e2 : (∏ i ∈ Finset.range (j + 1), (s + i)) * (s + (j + 1)) =
      s * ((s + 1) * ∏ i ∈ Finset.range j, (s + 2 + i)) := by
    have := Finset.prod_range_succ (fun i : ℕ ↦ s + (i : ℝ)) (j + 1)
    rw [Finset.prod_range_succ'] at this
    push_cast at this
    rw [← this, ← e1, mul_comm]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i _ ↦ by ring
  have hj : 0 < s + (j + 1) := by positivity
  rw [term, term, term, e1, eq_div_of_mul_eq hj.ne' e2, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The number `s = k + 1 - b/m` of the partial quotient `(k + 1) m - b`. -/
noncomputable def shift (m b : ℝ) (k : ℕ) : ℝ := k + 1 - b / m

theorem shift_pos {m b : ℝ} (hm : 0 < m) (hb : b < m) (k : ℕ) : 0 < shift m b k := by
  have := (div_lt_one hm).2 hb
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold shift
  linarith

/-- `m - b + 1/(2m - b + 1/(3m - b + ⋯))`. -/
@[euler "E594, 215"]
noncomputable def fraction (m b : ℝ) : GenContFract ℝ :=
  ofSeq (m - b) (fun _ ↦ 1) fun k ↦ (k + 2) * m - b

/-- The value of the fraction. -/
noncomputable def limit (m b : ℝ) : ℝ :=
  (m - b) * series (m ^ 2)⁻¹ (1 - b / m) / series (m ^ 2)⁻¹ (2 - b / m)

/-- **The true value** of the fraction of **§ 47**. -/
@[euler "E594, 215"]
theorem tendsto_limit {m b : ℝ} (hm : 0 < m) (hb : b < m) :
    Tendsto (fun n ↦ (fraction m b).convs n) atTop (𝓝 (limit m b)) := by
  have hx : 0 < (m ^ 2)⁻¹ := by positivity
  have hs := shift_pos hm hb
  have hs1 (k : ℕ) : shift m b (k + 1) = shift m b k + 1 := by unfold shift; push_cast; ring
  have hcm (k : ℕ) : m * shift m b k = (k + 1) * m - b := by unfold shift; field_simp
  have hp (k : ℕ) := series_pos hx (hs k)
  have h := tendsto_of_tails (c := fun k ↦ m * shift m b k)
    (t := fun k ↦ m * shift m b k * series (m ^ 2)⁻¹ (shift m b k) /
      series (m ^ 2)⁻¹ (shift m b (k + 1))) (fun k ↦ mul_pos hm (hs k)) ?_
    (fun k ↦ div_pos (mul_pos (mul_pos hm (hs k)) (hp k)) (hp (k + 1))) fun k ↦ ?_
  · have e : (fraction m b) = ofSeq (m * shift m b 0) (fun _ ↦ 1)
        fun k ↦ m * shift m b (k + 1) := by
      simp only [hcm, fraction]
      push_cast
      ring_nf
    have l : limit m b = m * shift m b 0 * series (m ^ 2)⁻¹ (shift m b 0) /
        series (m ^ 2)⁻¹ (shift m b 1) := by
      have a0 : shift m b 0 = 1 - b / m := by simp [shift]
      have a1 : shift m b 1 = 2 - b / m := by unfold shift; push_cast; ring
      rw [a0, a1, limit, show m * (1 - b / m) = m - b by field_simp]
    rw [e, l]
    exact h
  · simp only [hcm]
    exact tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop).atTop_mul_const hm)
  · have h1 := series_eq hx (hs k)
    have h2 := hp (k + 1)
    have h3 := hp (k + 2)
    have e : shift m b (k + 2) = shift m b k + 2 := by unfold shift; push_cast; ring
    have h4 := hs k
    have h5 := hs (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl]
    rw [e] at h3 ⊢
    rw [hs1] at h2 h5 ⊢
    rw [h1]
    generalize series (m ^ 2)⁻¹ (shift m b k + 1) = X at *
    generalize series (m ^ 2)⁻¹ (shift m b k + 2) = Y at *
    field_simp

theorem limit_pos {m b : ℝ} (hm : 0 < m) (hb : b < m) : 0 < limit m b := by
  have hx : 0 < (m ^ 2)⁻¹ := by positivity
  have h1 := (div_lt_one hm).2 hb
  exact div_pos (mul_pos (sub_pos.2 hb) (series_pos hx (by linarith)))
    (series_pos hx (by linarith))

/-- The product with `s = 1/2`, and with `s = 3/2`: `4^j j!` times it is `(2j)!`, `(2j + 1)!`. -/
theorem factorial_half (j : ℕ) :
    4 ^ j * (j.factorial * ∏ i ∈ Finset.range j, ((1 : ℝ) / 2 + i)) = (2 * j).factorial ∧
    4 ^ j * (j.factorial * ∏ i ∈ Finset.range j, ((3 : ℝ) / 2 + i)) = (2 * j + 1).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ,
      show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      Nat.factorial_succ (2 * j + 1 + 1), Nat.factorial_succ (2 * j + 1)]
    have h3 : ((2 * j + 1).factorial : ℝ) = (2 * j + 1) * (2 * j).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    push_cast
    constructor
    · rw [h3, ← h1, pow_succ]; ring
    · rw [← h2, pow_succ]; ring

/-- **§ 49**: `n + 1/(3n + 1/(5n + ⋯)) = (e^(2/n) + 1)/(e^(2/n) - 1)` (the print has
`e^(2/n)` in the numerator). -/
@[euler "E594, 216"]
theorem tendsto_coth {n : ℝ} (hn : 0 < n) :
    Tendsto (fun k ↦ (fraction (2 * n) n).convs k) atTop
      (𝓝 ((exp (2 / n) + 1) / (exp (2 / n) - 1))) := by
  have h := tendsto_limit (show 0 < 2 * n by linarith) (show n < 2 * n by linarith)
  convert h using 2
  have e0 : n / (2 * n) = 1 / 2 := by field_simp
  have e4 (j : ℕ) : (1 / n) ^ (2 * j) = 4 ^ j * ((2 * n) ^ 2)⁻¹ ^ j := by
    rw [← mul_pow, pow_mul]
    congr 1
    field_simp
    norm_num
  have h4 (j : ℕ) : (4 : ℝ) ^ j ≠ 0 := by positivity
  have e1 : series ((2 * n) ^ 2)⁻¹ (1 - n / (2 * n)) = cosh (1 / n) := by
    rw [e0, ← (hasSum_cosh (1 / n)).tsum_eq, series]
    refine tsum_congr fun j ↦ ?_
    rw [← (factorial_half j).1, term, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, e4,
      mul_div_mul_left _ _ (h4 j)]
  have e2 : series ((2 * n) ^ 2)⁻¹ (2 - n / (2 * n)) = n * sinh (1 / n) := by
    rw [e0, ← (hasSum_sinh (1 / n)).tsum_eq, series, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [← (factorial_half j).2, term, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
      ← mul_div_assoc, pow_succ (1 / n), mul_left_comm, mul_one_div_cancel hn.ne', mul_one, e4,
      mul_div_mul_left _ _ (h4 j)]
  rw [limit, e1, e2]
  have h1 : 1 < exp (1 / n) := one_lt_exp_iff.2 (by positivity)
  have h2 : exp (2 / n) = exp (1 / n) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [h2, cosh_eq, sinh_eq, exp_neg]
  generalize exp (1 / n) = q at *
  have h3 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : q - q⁻¹ ≠ 0 := by
    have := inv_lt_one_of_one_lt₀ h1; linarith
  have h5 : 0 < q := by linarith
  field_simp
  ring

/-! ### Euler's integrals -/

/-- `∫ x^p e^(-(1 + xx)/(mx)) dx` from `0` to `∞`. -/
@[euler "E594, 214-215"]
noncomputable def J (m p : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), x ^ p * exp (-((1 + x ^ 2) / (m * x)))

theorem exp_le {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (K : ℕ) :
    exp (-((1 + x ^ 2) / (m * x))) ≤ K.factorial * m ^ K * x ^ K * exp (-m⁻¹ * x) := by
  have e1 : exp (-((1 + x ^ 2) / (m * x))) = (exp (1 / (m * x)))⁻¹ * exp (-m⁻¹ * x) := by
    rw [← exp_neg, ← exp_add]; congr 1; field_simp; ring
  have e2 := pow_div_factorial_le_exp (1 / (m * x)) (by positivity) K
  rw [e1]
  refine mul_le_mul_of_nonneg_right ((inv_anti₀ (by positivity) e2).trans (le_of_eq ?_))
    (exp_pos _).le
  rw [div_pow, one_pow, mul_pow]
  field_simp

theorem integrableOn {m : ℝ} (hm : 0 < m) (p : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ p * exp (-((1 + x ^ 2) / (m * x)))) (Ioi 0) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (-1 - p)
  have h1 := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p + K) (b := m⁻¹)
    (by linarith) one_pos (by positivity)).const_mul (K.factorial * m ^ K : ℝ)
  refine Integrable.mono' h1 ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
    have hx : 0 < x := hx
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_rpow_const x p (Or.inl hx.ne')).mul
      (Real.continuous_exp.continuousAt.comp ?_)
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).neg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 0 < x := hx
    rw [Real.norm_of_nonneg (by positivity), rpow_one, rpow_add hx, rpow_natCast]
    have e1 := exp_le hm hx K
    calc _ ≤ x ^ p * (K.factorial * m ^ K * x ^ K * exp (-m⁻¹ * x)) := by gcongr
      _ = _ := by ring

theorem J_pos {m : ℝ} (hm : 0 < m) (p : ℝ) : 0 < J m p := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn hm p)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 0 < x := hx
    simp only [Pi.zero_apply]
    positivity
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) fun x hx ↦ ⟨?_, hx⟩)
    · simp
    · have hx : 0 < x := hx
      exact (mul_pos (rpow_pos_of_pos hx p) (exp_pos _)).ne'

/-- **The value of § 47 and of E595, § 26, is false** for all `b < m`, as printed
(`p = 2 + b/m`, `q = 1 + b/m`), and with the slip in `dv` corrected (`p = 1 + b/m`, `q = b/m`): the
quotient has the wrong sign. -/
@[euler "E594, 215", euler "E595, 233"]
theorem not_tendsto_neg {m b : ℝ} (hm : 0 < m) (hb : b < m) (p q : ℝ) :
    ¬ Tendsto (fun n ↦ (fraction m b).convs n) atTop (𝓝 (-(J m (-p) / J m (-q)))) := by
  intro h
  have h1 := tendsto_nhds_unique h (tendsto_limit hm hb)
  have := limit_pos hm hb
  have := div_pos (J_pos hm (-p)) (J_pos hm (-q))
  linarith

/-- The relation between three integrals. -/
@[euler "E594, 214-215"]
theorem J_eq {m : ℝ} (hm : 0 < m) (s : ℝ) : J m (s - 2) = J m s - s * m * J m (s - 1) := by
  have hE (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun x : ℝ ↦ exp (-((1 + x ^ 2) / (m * x))))
        (m⁻¹ * ((x ^ 2)⁻¹ - 1) * exp (-((1 + x ^ 2) / (m * x)))) x := by
    have hx : 0 < x := hx
    have h1 := ((((hasDerivAt_id x).pow 2).const_add 1).div ((hasDerivAt_id x).const_mul m)
      (by simp only [id]; positivity)).neg.exp
    refine h1.congr_deriv ?_
    simp only [id, Pi.pow_apply]
    rw [mul_comm]
    congr 1
    push_cast
    field_simp
    ring
  have hu (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt (fun x : ℝ ↦ x ^ s) (s * x ^ (s - 1)) x :=
    hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  obtain ⟨K, hK⟩ := exists_nat_gt (-s)
  have hbound : ∀ x ∈ Ioi (0 : ℝ), x ^ s * exp (-((1 + x ^ 2) / (m * x))) ≤
      K.factorial * m ^ K * (x ^ (s + K) * exp (-m⁻¹ * x)) := fun x hx ↦ by
    have hx : 0 < x := hx
    rw [rpow_add hx, rpow_natCast]
    calc _ ≤ x ^ s * (K.factorial * m ^ K * x ^ K * exp (-m⁻¹ * x)) := by
          gcongr
          exact exp_le hm hx K
      _ = _ := by ring
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x ^ s * exp (-((1 + x ^ 2) / (m * x))) := fun x hx ↦ by
    have hx : 0 < x := hx
    positivity
  have l0 : Tendsto ((fun x : ℝ ↦ x ^ s) * fun x ↦ exp (-((1 + x ^ 2) / (m * x)))) (𝓝[>] 0)
      (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ K.factorial * m ^ K * (x ^ (s + K) * exp (-m⁻¹ * x)))
        (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun x : ℝ ↦ K.factorial * m ^ K * (x ^ (s + K) * exp (-m⁻¹ * x)))
          0 := by
        refine continuousAt_const.mul
          ((continuousAt_rpow_const 0 (s + K) (Or.inr (by linarith))).mul (by fun_prop))
      have h3 := h2.tendsto
      simp only [zero_rpow (show s + K ≠ 0 by linarith), zero_mul, mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [self_mem_nhdsWithin] with x hx using hnn x hx
    · filter_upwards [self_mem_nhdsWithin] with x hx using hbound x hx
  have l1 : Tendsto ((fun x : ℝ ↦ x ^ s) * fun x ↦ exp (-((1 + x ^ 2) / (m * x)))) atTop
      (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + K) m⁻¹
      (by positivity)).const_mul (K.factorial * m ^ K : ℝ)
    rw [mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [Ioi_mem_atTop 0] with x hx using hnn x hx
    · filter_upwards [Ioi_mem_atTop 0] with x hx using hbound x hx
  have i0 := integrableOn hm s
  have i1 := integrableOn hm (s - 1)
  have i2 := integrableOn hm (s - 2)
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      s * x ^ (s - 1) * exp (-((1 + x ^ 2) / (m * x))) +
        x ^ s * (m⁻¹ * ((x ^ 2)⁻¹ - 1) * exp (-((1 + x ^ 2) / (m * x)))) =
      s * (x ^ (s - 1) * exp (-((1 + x ^ 2) / (m * x)))) +
        m⁻¹ * (x ^ (s - 2) * exp (-((1 + x ^ 2) / (m * x))) -
          x ^ s * exp (-((1 + x ^ 2) / (m * x)))) := fun x hx ↦ by
    have hx : 0 < x := hx
    have : x ^ (s - 2) = x ^ s * (x ^ 2)⁻¹ := by
      rw [rpow_sub hx, div_eq_mul_inv, rpow_two]
    rw [this]
    ring
  have i3 : IntegrableOn (fun x : ℝ ↦ m⁻¹ * (x ^ (s - 2) * exp (-((1 + x ^ 2) / (m * x))) -
      x ^ s * exp (-((1 + x ^ 2) / (m * x))))) (Ioi 0) := (i2.sub i0).const_mul m⁻¹
  have i4 : IntegrableOn (fun x : ℝ ↦ s * (x ^ (s - 1) * exp (-((1 + x ^ 2) / (m * x)))) +
      m⁻¹ * (x ^ (s - 2) * exp (-((1 + x ^ 2) / (m * x))) -
        x ^ s * exp (-((1 + x ^ 2) / (m * x))))) (Ioi 0) := (i1.const_mul s).add i3
  have h := integral_Ioi_deriv_mul_eq_sub hu hE
    (i4.congr_fun (fun x hx ↦ (hcongr x hx).symm) measurableSet_Ioi) l0 l1
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add (i1.const_mul s) i3,
    integral_const_mul, integral_const_mul, integral_sub i2 i0, sub_zero] at h
  change s * J m (s - 1) + m⁻¹ * (J m (s - 2) - J m s) = 0 at h
  field_simp at h
  linarith

/-- **The corrected integrals do satisfy the relation of the fraction**, at every step: with
`T k = ∫ x^(k - 1 - b/m) e^(-(1 + xx)/(mx)) dx` the numbers `-T k/T (k + 1)` are related as the
fraction asks. The first of them is not its value, by `not_tendsto_neg`. -/
@[euler "E594, 214-215"]
theorem tail_eq {m b : ℝ} (hm : 0 < m) (k : ℕ) :
    -(J m (k - 1 - b / m) / J m (k - b / m)) =
      ((k + 1) * m - b) + (-(J m (k - b / m) / J m (k + 1 - b / m)))⁻¹ := by
  have h := J_eq hm (k + 1 - b / m)
  rw [show (k : ℝ) + 1 - b / m - 2 = k - 1 - b / m by ring,
    show (k : ℝ) + 1 - b / m - 1 = k - b / m by ring,
    show ((k : ℝ) + 1 - b / m) * m = (k + 1) * m - b by field_simp] at h
  have h1 := J_pos hm (k - b / m)
  have h2 := J_pos hm (k + 1 - b / m)
  rw [h, ← neg_inv, inv_div]
  generalize J m (k - b / m) = X at *
  generalize J m (k + 1 - b / m) = Y at *
  field_simp
  ring

/-- For `m = 2n`, `b = n` (**§ 49**) the corrected integrals are equal. -/
@[euler "E594, 216"]
theorem J_half {m : ℝ} : J m (-(3 / 2)) = J m (-(1 / 2)) := by
  have h := integral_comp_rpow_Ioi
    (fun x : ℝ ↦ x ^ (-(1 / 2) : ℝ) * exp (-((1 + x ^ 2) / (m * x)))) (p := -1) (by norm_num)
  rw [J, J, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx : 0 < x := hx
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
  rw [← rpow_mul hx.le, ← mul_assoc, ← rpow_add hx, rpow_neg_one]
  congr 2
  · norm_num
  · field_simp
    ring

/-- For `m = 2n`, `b = n` the quotient of the printed integrals is `1 + n`. -/
@[euler "E594, 216"]
theorem J_printed {n : ℝ} (hn : 0 < n) :
    J (2 * n) (-(5 / 2)) / J (2 * n) (-(3 / 2)) = 1 + n := by
  have h := J_eq (show 0 < 2 * n by linarith) (-(1 / 2))
  rw [show (-(1 / 2) : ℝ) - 2 = -(5 / 2) by norm_num,
    show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num, ← J_half] at h
  rw [h, div_eq_iff (J_pos (show 0 < 2 * n by linarith) _).ne']
  ring

/-! ### The two series are Bessel functions -/

/-- The term `(x/2)^(2k + ν) / (k! Γ(k + ν + 1))` of the modified Bessel function. -/
noncomputable def besselTerm (ν x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) ^ (2 * k + ν) / (k.factorial * Gamma (k + ν + 1))

/-- The modified Bessel function of the first kind,
`I_ν(x) = ∑ (x/2)^(2k + ν) / (k! Γ(k + ν + 1))`. -/
noncomputable def besselI (ν x : ℝ) : ℝ := ∑' k, besselTerm ν x k

/-- `1/Γ(s) = s/Γ(s + 1)`, also at `s = 0`, where both sides vanish. -/
theorem inv_Gamma (s : ℝ) : (Gamma s)⁻¹ = s * (Gamma (s + 1))⁻¹ := by
  by_cases hs : s = 0
  · simp [hs, Gamma_zero]
  · rw [Gamma_add_one hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- `Γ(k + a) = Γ(a) a (a + 1) ⋯ (a + k - 1)` for `a > 0`. -/
theorem Gamma_nat_add {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Gamma (k + a) = Gamma a * ∏ i ∈ Finset.range k, (a + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ,
      show (k : ℝ) + 1 + a = k + a + 1 by ring, Gamma_add_one (by positivity)]
    ring

/-- For `ν > -1` the Bessel term is a multiple of the term of `series`. -/
theorem besselTerm_eq {ν x : ℝ} (hx : 0 < x) (hν : -1 < ν) (k : ℕ) :
    besselTerm ν x k = (x / 2) ^ ν / Gamma (ν + 1) * term (x ^ 2 / 4) (ν + 1) k := by
  have hx2 : 0 < x / 2 := by positivity
  have hG := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  rw [besselTerm, term, rpow_add hx2, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
    rpow_natCast, pow_mul, show (k : ℝ) + ν + 1 = k + (ν + 1) by ring,
    Gamma_nat_add (by linarith) k, show (x / 2) ^ 2 = x ^ 2 / 4 by ring]
  field_simp

/-- `I_ν(x) = (x/2)^ν / Γ(ν + 1) · series (x²/4) (ν + 1)` for `ν > -1`. -/
theorem besselI_eq {ν x : ℝ} (hx : 0 < x) (hν : -1 < ν) :
    besselI ν x = (x / 2) ^ ν / Gamma (ν + 1) * series (x ^ 2 / 4) (ν + 1) := by
  rw [besselI, series, ← tsum_mul_left]
  exact tsum_congr (besselTerm_eq hx hν)

/-- `I_ν(x) > 0` for `ν > -1`, `x > 0`. -/
theorem besselI_pos {ν x : ℝ} (hx : 0 < x) (hν : -1 < ν) : 0 < besselI ν x := by
  rw [besselI_eq hx hν]
  have := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  exact mul_pos (by positivity) (series_pos (by positivity) (by linarith))

/-- **The Bessel series converges**, for every order `ν` and every `x > 0`. -/
theorem summable_besselTerm {x : ℝ} (hx : 0 < x) (ν : ℝ) : Summable (besselTerm ν x) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-1 - ν)
  have hx2 : 0 < x / 2 := by positivity
  have hs : Summable (fun k ↦ (x / 2) ^ (N : ℝ) * besselTerm (ν + N) x k) := by
    refine Summable.mul_left _ ?_
    have h := (summable_term (show 0 < x ^ 2 / 4 by positivity)
      (show 0 < ν + N + 1 by linarith)).mul_left ((x / 2) ^ (ν + N) / Gamma (ν + N + 1))
    exact h.congr fun k ↦ (besselTerm_eq hx (by linarith) k).symm
  refine (summable_nat_add_iff N).1 (Summable.of_norm_bounded hs fun k ↦ ?_)
  have hG : 0 < Gamma ((k + N : ℕ) + ν + 1) := Gamma_pos_of_pos (by push_cast; linarith)
  have hF : (k.factorial : ℝ) ≤ (k + N).factorial := by exact_mod_cast Nat.factorial_le (by omega)
  have hk : (0 : ℝ) < k.factorial := by positivity
  rw [besselTerm, besselTerm, Real.norm_of_nonneg (by positivity),
    show ((k + N : ℕ) : ℝ) + ν + 1 = k + (ν + N) + 1 by push_cast; ring] at *
  rw [show 2 * ((k + N : ℕ) : ℝ) + ν = N + (2 * k + (ν + N)) by push_cast; ring,
    rpow_add hx2, mul_div_assoc]
  gcongr

/-- **The recurrence of the Bessel functions**, `I_(ν-1)(x) - I_(ν+1)(x) = (2ν/x) I_ν(x)`, from
their series; it is what makes the fraction. -/
theorem besselI_sub {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    besselI (ν - 1) x - besselI (ν + 1) x = 2 * ν / x * besselI ν x := by
  have hx2 : 0 < x / 2 := by positivity
  have h1 := summable_besselTerm hx (ν - 1)
  have h2 := summable_besselTerm hx (ν + 1)
  have h0 := summable_besselTerm hx ν
  rw [besselI, besselI, besselI, h1.tsum_eq_zero_add, h0.tsum_eq_zero_add, add_sub_assoc,
    ← ((summable_nat_add_iff 1).2 h1).tsum_sub h2, mul_add, ← tsum_mul_left]
  have hp (a : ℝ) : (x / 2) ^ (a + 1) = (x / 2) ^ a * (x / 2) := rpow_add_one hx2.ne' a
  congr 1
  · simp only [besselTerm, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, mul_zero,
      zero_add]
    rw [sub_add_cancel, show (x / 2) ^ ν = (x / 2) ^ (ν - 1) * (x / 2) by
      rw [← hp, sub_add_cancel], div_eq_mul_inv, inv_Gamma ν]
    field_simp
  · refine tsum_congr fun k ↦ ?_
    simp only [besselTerm]
    push_cast
    rw [show 2 * ((k : ℝ) + 1) + (ν - 1) = 2 * k + ν + 1 by ring,
      show 2 * (k : ℝ) + (ν + 1) = 2 * k + ν + 1 by ring,
      show 2 * ((k : ℝ) + 1) + ν = 2 * k + ν + 1 + 1 by ring, hp (2 * k + ν + 1),
      show (k : ℝ) + 1 + (ν - 1) + 1 = k + ν + 1 by ring,
      show (k : ℝ) + (ν + 1) + 1 = k + ν + 1 + 1 by ring,
      show (k : ℝ) + 1 + ν + 1 = k + ν + 1 + 1 by ring, Nat.factorial_succ]
    simp only [div_eq_mul_inv, mul_inv]
    rw [inv_Gamma (k + ν + 1)]
    push_cast
    generalize (Gamma (k + ν + 1 + 1))⁻¹ = g
    generalize (x / 2) ^ (2 * (k : ℝ) + ν + 1) = P
    have : (0 : ℝ) < k.factorial := by positivity
    field_simp
    ring

/-- `series (1/m²) s = Γ(s) m^(s - 1) I_(s-1)(2/m)`. -/
theorem series_eq_besselI {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    series (m ^ 2)⁻¹ s = Gamma s * m ^ (s - 1) * besselI (s - 1) (2 / m) := by
  have hG := Gamma_pos_of_pos hs
  rw [besselI_eq (by positivity) (by linarith), sub_add_cancel,
    show (2 / m) ^ 2 / 4 = (m ^ 2)⁻¹ by field_simp; norm_num, show 2 / m / 2 = m⁻¹ by field_simp,
    inv_rpow hm.le]
  have : 0 < m ^ (s - 1) := by positivity
  field_simp

/-- **The value of the fraction of § 47 is a quotient of Bessel functions**:
`m - b + 1/(2m - b + 1/(3m - b + ⋯)) = I_(-b/m)(2/m) / I_(1-b/m)(2/m)`, for `0 < m`, `b < m`. -/
@[euler "E594, 215"]
theorem tendsto_besselI {m b : ℝ} (hm : 0 < m) (hb : b < m) :
    Tendsto (fun n ↦ (fraction m b).convs n) atTop
      (𝓝 (besselI (-(b / m)) (2 / m) / besselI (1 - b / m) (2 / m))) := by
  convert tendsto_limit hm hb using 2
  have h1 : b / m < 1 := (div_lt_one hm).2 hb
  have hs : 0 < 1 - b / m := by linarith
  have hG := Gamma_pos_of_pos hs
  have hI := besselI_pos (show 0 < 2 / m by positivity) (show -1 < 1 - b / m by linarith)
  have hI0 := besselI_pos (show 0 < 2 / m by positivity) (show -1 < -(b / m) by linarith)
  have hM : 0 < m ^ (-(b / m)) := by positivity
  rw [limit, series_eq_besselI hm hs, series_eq_besselI hm (by linarith),
    show (2 : ℝ) - b / m = 1 - b / m + 1 by ring, Gamma_add_one hs.ne', add_sub_cancel_right,
    show (1 : ℝ) - b / m - 1 = -(b / m) by ring, show (1 : ℝ) - b / m = -(b / m) + 1 by ring,
    rpow_add_one hm.ne']
  rw [show (-(b / m) + 1 : ℝ) = 1 - b / m by ring]
  have hb' : m - b = m * (1 - b / m) := by field_simp
  rw [hb']
  field_simp

end Euler.E594
