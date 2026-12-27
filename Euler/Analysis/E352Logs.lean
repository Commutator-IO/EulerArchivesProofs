/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
public import Euler.Analysis.E352Odd

@[expose] public section

/-!
# Euler, E352: the odd powers by series with logarithms (§§ 18–20)

Leonhard Euler, « Remarques sur un beau rapport entre les séries des puissances tant directes que
réciproques », Mémoires de l'académie des sciences de Berlin 17 (1768), pp. 83–106.

**What the pages state.** Where both sums of the conjecture are nothing, Euler takes the
differentials. So he has, with `l` for the logarithm, for every whole `λ > 0`:
* `1 − 1/2³ + 1/3³ − … = −(2·3π²)/(1·2·7) (1 l1 − 2² l2 + 3² l3 − …)`, and so on (§ 18);
* `1 + 1/3³ + 1/5³ + … = π²/(1·2) (2² l2 − 3² l3 + 4² l4 − …)`, and so on (§ 19);
* `1 − 1/3² + 1/5² − … = π/2 (3 l3 − 5 l5 + 7 l7 − …)`, and so on (§ 20).

The sums on the right he could not find: « cette recherche est peut-être plus difficile que celle
que nous avons en vue ».

**What this file proves.** The three rules for every `λ`, the divergent series having the sum that
Euler gives them, the limit for `x` increasing to `1` when the terms are multiplied by `1, x, x², …`
(`section_18`, `section_19`, `section_20`), and the first case of the last two (`cubes`, `squares`).

**The way.** Euler's sum of `±(k + b)⁻ˢ` is a limit uniform near each `s` (`tendsto_unif`), so that
the derivatives go to the derivative; then the two conjectures are differentiated.
-/

open Filter Topology Finset

namespace Euler.E352

/-! ### The limit is uniform -/

theorem tendsto_unif_zero {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun x s ↦ ∑' k, termFrom b m s x k) (AFrom b m) (𝓝[<] 1)
      {s | 1 < s.re + m} := by
  intro v hv s hs
  obtain ⟨U, hU, hsU, u, hu, hb2⟩ := local_bound hb hb1 hs
  obtain ⟨e, he, hev⟩ := Metric.mem_uniformity_dist.1 hv
  refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hsU), ?_⟩
  have h1 : Tendsto (fun x : ℝ ↦ ∑' k, u k * (1 - x ^ k)) (𝓝[<] 1) (𝓝 0) := by
    rw [← tsum_zero (α := ℝ) (β := ℕ)]
    have hu0 (k : ℕ) : 0 ≤ u k := (norm_nonneg _).trans (hb2 k s hsU)
    refine tendsto_tsum_of_dominated_convergence hu (fun k ↦ ?_) ?_
    · have h : Continuous fun x : ℝ ↦ u k * (1 - x ^ k) := by fun_prop
      have h2 := h.tendsto 1
      rw [one_pow, sub_self, mul_zero] at h2
      exact tendsto_nhdsWithin_of_tendsto_nhds h2
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx k
      have := pow_le_one₀ hx.1.le hx.2.le (n := k)
      have := pow_pos hx.1 k
      rw [Real.norm_of_nonneg (mul_nonneg (hu0 k) (by linarith))]
      exact mul_le_of_le_one_right (hu0 k) (by linarith)
  filter_upwards [h1.eventually (gt_mem_nhds he),
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x h2 hx w hw
  refine hev ?_
  have s1 : Summable fun k : ℕ ↦ (-1 : ℂ) ^ k * D m w (k + b) :=
    Summable.of_norm_bounded hu fun k ↦ by simpa using hb2 k w hw
  have hle (k : ℕ) : ‖(-1 : ℂ) ^ k * D m w (k + b) - termFrom b m w x k‖ ≤ u k * (1 - x ^ k) := by
    have := pow_le_one₀ hx.1.le hx.2.le (n := k)
    have e1 : (-1 : ℂ) ^ k * D m w (k + b) - termFrom b m w x k =
        (-1) ^ k * D m w (k + b) * ((1 - x ^ k : ℝ) : ℂ) := by
      rw [termFrom]; push_cast; ring
    rw [e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    simpa using hb2 k w hw
  have s2 : Summable fun k ↦ u k * (1 - x ^ k) := by
    refine Summable.of_norm_bounded hu fun k ↦ ?_
    have := pow_le_one₀ hx.1.le hx.2.le (n := k)
    have := pow_pos hx.1 k
    have hu0 : 0 ≤ u k := (norm_nonneg _).trans (hb2 k s hsU)
    rw [Real.norm_of_nonneg (mul_nonneg hu0 (by linarith))]
    exact mul_le_of_le_one_right hu0 (by linarith)
  rw [dist_eq_norm, AFrom, ← s1.tsum_sub (summable_termFrom hb hb1 m w hx.1 hx.2)]
  exact (tsum_of_norm_bounded s2.hasSum hle).trans_lt h2

theorem unif_const {f : ℝ → ℂ} {c : ℂ} {l : Filter ℝ} (h : Tendsto f l (𝓝 c)) (U : Set ℂ) :
    TendstoLocallyUniformlyOn (fun x (_ : ℂ) ↦ f x) (fun _ ↦ c) l U := by
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [Metric.tendsto_nhds.1 h e he] with x hx _ _
  rwa [dist_comm]

theorem tendsto_unif {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (r i : ℕ) :
    TendstoLocallyUniformlyOn (fun x s ↦ ∑' k, termFrom b i s x k) (TFrom b r i) (𝓝[<] 1)
      {s | 1 < s.re + i + r} := by
  induction r generalizing i with
  | zero => simpa using! tendsto_unif_zero hb hb1 i
  | succ r ih =>
    have h := ih (i + 1)
    have hset : {s : ℂ | 1 < s.re + (i + 1 : ℕ) + r} = {s : ℂ | 1 < s.re + i + (r + 1 : ℕ)} := by
      ext s
      simp only [Set.mem_ofPred_eq]
      push_cast
      rw [show s.re + (i + 1) + r = s.re + i + (r + 1) by ring]
    rw [hset] at h
    have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      have := Complex.continuous_ofReal.tendsto 1
      rw [Complex.ofReal_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have cT : ContinuousOn (TFrom b r (i + 1)) {s : ℂ | 1 < s.re + i + (r + 1 : ℕ)} := by
      rw [← hset]
      exact fun s hs ↦ (differentiableAt_TFrom hb hb1 r hs).continuousAt.continuousWithinAt
    have cD := (differentiable_D i hb).continuous.continuousOn
      (s := {s : ℂ | 1 < s.re + i + (r + 1 : ℕ)})
    have hD : TendstoLocallyUniformlyOn (fun (_ : ℝ) s ↦ D i s b) (fun s ↦ D i s b) (𝓝[<] 1)
        {s : ℂ | 1 < s.re + i + (r + 1 : ℕ)} := by
      refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      exact .of_forall fun x s _ ↦ by simpa using he
    have h1 := hD.sub ((unif_const hx _).mul₀ h continuousOn_const cT)
    have h2 := h1.div₀ (unif_const (tendsto_const_nhds.add hx) _)
      (cD.sub (continuousOn_const.mul cT)) continuousOn_const
      (fun _ _ ↦ by norm_num : ∀ _ ∈ _, (1 + 1 : ℂ) ≠ 0)
    refine (h2.congr_inseparable ?_).congr_right fun s _ ↦ ?_
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx s _
      refine .of_eq ?_
      have h2 : (1 : ℂ) + x ≠ 0 := by
        have : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
        exact_mod_cast this
      simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply]
      rw [div_eq_iff h2]
      exact (tsum_termFrom hb hb1 i s hx.1 hx.2).symm
    · simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, TFrom]
      rw [one_mul, one_add_one_eq_two]

/-! ### The derivatives of the terms -/

theorem hasDerivAt_termFrom {b : ℝ} (hb : 0 < b) (x : ℝ) (k : ℕ) (s : ℂ) :
    HasDerivAt (fun s ↦ termFrom b 0 s x k)
      (-((-1) ^ k * (Real.log (k + b) : ℂ) * ((k + b : ℝ) : ℂ) ^ (-s) * (x : ℂ) ^ k)) s := by
  have h0 : (0 : ℝ) < k + b := by positivity
  have h := ((hasDerivAt_neg s).const_cpow (c := ((k + b : ℝ) : ℂ))
    (.inl (by exact_mod_cast h0.ne'))).const_mul ((-1 : ℂ) ^ k) |>.mul_const ((x : ℂ) ^ k)
  refine h.congr_deriv ?_
  rw [Complex.ofReal_log h0.le]
  ring

theorem hasSum_deriv {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (s : ℂ) :
    DifferentiableAt ℂ (fun s ↦ ∑' k, termFrom b 0 s x k) s ∧
    HasSum (fun k : ℕ ↦ -((-1) ^ k * (Real.log (k + b) : ℂ) * ((k + b : ℝ) : ℂ) ^ (-s) *
      (x : ℂ) ^ k)) (deriv (fun s ↦ ∑' k, termFrom b 0 s x k) s) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |s.re|
  have hU : IsOpen {w : ℂ | |w.re| < N} :=
    isOpen_lt (Complex.continuous_re.abs) continuous_const
  have hu := (summable_G N (x := x) (by rwa [abs_of_pos h0])).norm.mul_left (b ^ (-(N : ℝ)))
  have hd (k : ℕ) : DifferentiableOn ℂ (fun w ↦ termFrom b 0 w x k) {w : ℂ | |w.re| < N} :=
    fun w _ ↦ (hasDerivAt_termFrom hb x k w).differentiableAt.differentiableWithinAt
  have hle (k : ℕ) (w : ℂ) (hw : w ∈ {w : ℂ | |w.re| < N}) :=
    norm_termFrom_le hb hb1 (N := N) (s := w) (le_of_lt hw) x k
  refine ⟨(Complex.differentiableOn_tsum_of_summable_norm hu hd hU hle).differentiableAt
    (hU.mem_nhds hN), ?_⟩
  refine (Complex.hasSum_deriv_of_summable_norm hu hd hU hle hN).congr_fun fun k ↦ ?_
  exact (hasDerivAt_termFrom hb x k s).deriv.symm

/-- Euler's sum of the series with the logarithms. -/
theorem tendsto_log {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {m : ℕ} {s : ℂ} (hs : 1 < s.re + m) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (Real.log (k + b) : ℂ) * ((k + b : ℝ) : ℂ) ^ (-s) *
      (x : ℂ) ^ k) (𝓝[<] 1) (𝓝 (-deriv (TFrom b m 0) s)) := by
  have hU : IsOpen {s : ℂ | 1 < s.re + (0 : ℕ) + m} :=
    isOpen_lt continuous_const (by fun_prop)
  have h := (tendsto_unif hb hb1 m 0).deriv
    (by filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx s _ using
      (hasSum_deriv hb hb1 hx.1 hx.2 s).1.differentiableWithinAt) hU
  have h2 := (h.tendsto_at (a := s) (by simpa using hs)).neg
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  simp only [Function.comp_apply]
  rw [← (hasSum_deriv hb hb1 hx.1 hx.2 s).2.tsum_eq, tsum_neg, neg_neg]

/-! ### Euler's rules -/

theorem ofReal_logs (b : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∑' k : ℕ, (-1 : ℂ) ^ k * (Real.log (b k) : ℂ) * ((b k : ℝ) : ℂ) ^ (-(-(n : ℂ))) * (x : ℂ) ^ k =
      ((∑' k : ℕ, (-1) ^ k * (b k ^ n * Real.log (b k)) * x ^ k : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [neg_neg, Complex.cpow_natCast]
  push_cast
  ring

/-- The sum of `±(k + 1)ⁿ log(k + 1)` is the derivative of the first function. -/
theorem tendsto_log_eta (n : ℕ) :
    Tendsto (fun x : ℝ ↦ ((∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) ^ n * Real.log (k + 1)) * x ^ k :
      ℝ) : ℂ)) (𝓝[<] 1) (𝓝 (-deriv eta (-n))) := by
  have h := tendsto_log one_pos le_rfl (m := n + 2) (s := -(n : ℂ)) (by simp)
  simp only [ofReal_logs (fun k ↦ k + 1)] at h
  convert h using 3
  refine Filter.EventuallyEq.deriv_eq ?_
  have h1 : ∀ᶠ w : ℂ in 𝓝 (-(n : ℂ)), 1 < w.re + (n + 2 : ℕ) :=
    (Complex.continuous_re.add continuous_const).continuousAt.eventually
      (lt_mem_nhds (by simp))
  have h2 : ∀ᶠ w : ℂ in 𝓝 (-(n : ℂ)), w ≠ 1 := by
    refine isOpen_ne.mem_nhds fun h ↦ ?_
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  filter_upwards [h1, h2] with w h1 h2
  refine tendsto_nhds_unique (tendsto_abel_complex h2) ((tendsto_TFrom one_pos le_rfl (n + 2)
    (i := 0) (by simpa using h1)).congr fun x ↦ tsum_congr fun k ↦ ?_)
  simp [termFrom, D]

/-- The sum of `±(2k + 1)ⁿ log(2k + 1)` is the derivative of the second function. -/
theorem tendsto_log_beta (n : ℕ) :
    Tendsto (fun x : ℝ ↦ ((∑' k : ℕ, (-1) ^ k * ((2 * (k : ℝ) + 1) ^ n * Real.log (2 * k + 1)) *
      x ^ k : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 (-deriv beta (-n))) := by
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hb1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hs : 1 < (-(n : ℂ)).re + (n + 2 : ℕ) := by simp
  have h := tendsto_log hb hb1 hs
  have h0 := tendsto_TFrom hb hb1 (n + 2) (i := 0) (s := -(n : ℂ)) (by simp)
  have hd := differentiableAt_TFrom hb hb1 (n + 2) (i := 0) (s := -(n : ℂ)) (by simp)
  have h2 : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) (-(2 ^ (-(-(n : ℂ))) * Complex.log 2))
      (-(n : ℂ)) :=
    ((hasDerivAt_neg _).const_cpow (.inl two_ne_zero)).congr_deriv (by ring)
  have h1 : ∀ᶠ w : ℂ in 𝓝 (-(n : ℂ)), 1 < w.re + (n + 2 : ℕ) :=
    (Complex.continuous_re.add continuous_const).continuousAt.eventually (lt_mem_nhds hs)
  have e : beta =ᶠ[𝓝 (-(n : ℂ))] fun w ↦ 2 ^ (-w) * TFrom (1 / 2) (n + 2) 0 w := by
    filter_upwards [h1] with w h1
    refine tendsto_nhds_unique (tendsto_abel_beta w) (((tendsto_TFrom hb hb1 (n + 2)
      (i := 0) (by simpa using h1)).const_mul _).congr fun x ↦ ?_)
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← half_cpow, termFrom]
    ring
  rw [e.deriv_eq, (h2.fun_mul hd.hasDerivAt).deriv]
  have h3 := ((h0.const_mul (Complex.log 2)).add h).const_mul (2 ^ (-(-(n : ℂ))))
  convert h3.congr' ?_ using 2
  · ring
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [← tsum_mul_left, ← (summable_termFrom hb hb1 0 _ hx.1 hx.2).mul_left _ |>.tsum_add ?_,
      ← tsum_mul_left, ← ofReal_logs (fun k ↦ 2 * k + 1)]
    · refine tsum_congr fun k ↦ ?_
      have h4 : (0 : ℝ) < k + 1 / 2 := by positivity
      have h5 : (Real.log (2 * k + 1) : ℂ) = Complex.log 2 + Real.log (k + 1 / 2) := by
        rw [show (2 * k + 1 : ℝ) = 2 * (k + 1 / 2) by ring, Real.log_mul two_ne_zero h4.ne',
          Complex.ofReal_add, Complex.ofReal_log (by norm_num)]
        norm_num
      have h6 := half_cpow k (-(n : ℂ))
      simp only [D] at h6
      push_cast at h6 h5 ⊢
      rw [h5, ← h6, termFrom, D]
      push_cast
      ring
    · simpa using (hasSum_deriv hb hb1 hx.1 hx.2 (-(n : ℂ))).2.summable.neg

theorem eventually_ne_neg {s : ℂ} (hs : 1 < s.re) :
    ∀ᶠ w : ℂ in 𝓝 s, (∀ n : ℕ, w ≠ -n) ∧ w ≠ 1 := by
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with w hw
  refine ⟨fun n h ↦ ?_, fun h ↦ ?_⟩ <;> rw [h] at hw
  · simp only [Complex.neg_re, Complex.natCast_re] at hw
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · simp at hw

theorem cos_nat_mul_pi (n : ℕ) : Complex.cos (n * Real.pi) = (-1) ^ n := by
  have := congrArg ((↑) : ℝ → ℂ) (Real.cos_nat_mul_pi n)
  push_cast at this
  exact this

theorem differentiableAt_cpow_nat (a : ℝ) (ha : 0 < a) (s : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ ↦ (a : ℂ) ^ s) s :=
  differentiableAt_id.const_cpow (.inl (by exact_mod_cast ha.ne'))

theorem deriv_beta (j : ℕ) : -deriv beta (-(2 * j + 1 : ℕ)) =
    (-1) ^ (j + 1) * (2 * j + 1).factorial * (2 / Real.pi) ^ (2 * j + 1) *
      beta ((2 * j + 2 : ℕ) : ℂ) := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = ((2 * j + 2 : ℕ) : ℂ) := ⟨_, rfl⟩
  have hre : 1 < s.re := by
    rw [hs, Complex.natCast_re]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hn := (eventually_ne_neg hre).self_of_nhds.1
  have hh : DifferentiableAt ℂ
      (fun s : ℂ ↦ 2 ^ s / (Real.pi : ℂ) ^ s * Complex.Gamma s * beta s) s := by
    have h1 := differentiableAt_cpow_nat 2 two_pos s
    push_cast at h1
    exact ((h1.fun_div (differentiableAt_cpow_nat Real.pi Real.pi_pos s)
      (by simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero])).fun_mul
        (Complex.differentiableAt_Gamma s hn)).fun_mul (differentiable_beta s)
  have hsin : HasDerivAt (fun s : ℂ ↦ Complex.sin (Real.pi * s / 2))
      (Complex.cos (Real.pi * s / 2) * (Real.pi / 2)) s := by
    refine (((hasDerivAt_id s).const_mul (Real.pi : ℂ)).div_const 2).csin.congr_deriv ?_
    simp
  have e1 : (Real.pi : ℂ) * s / 2 = ((j + 1 : ℕ) : ℂ) * Real.pi := by rw [hs]; push_cast; ring
  have h1 : HasDerivAt (fun s ↦ beta (1 - s)) (-deriv beta (1 - s)) s :=
    ((differentiable_beta _).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1)).congr_deriv
      (by simp)
  have h2 := (hh.hasDerivAt.fun_mul hsin).congr_of_eventuallyEq
    (f₁ := fun s ↦ beta (1 - s)) (by
      filter_upwards [eventually_ne_neg hre] with w hw
      rw [beta_one_sub hw.1]
      ring)
  have h3 := h1.unique h2
  rw [e1, Complex.sin_nat_mul_pi, cos_nat_mul_pi, mul_zero, zero_add, hs] at h3
  rw [show (1 : ℂ) - ((2 * j + 2 : ℕ) : ℂ) = -(2 * j + 1 : ℕ) by push_cast; ring] at h3
  rw [h3, Complex.cpow_natCast, Complex.cpow_natCast,
    show ((2 * j + 2 : ℕ) : ℂ) = ((2 * j + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, div_pow, show 2 * j + 2 = 2 * j + 1 + 1 by ring, pow_succ,
    pow_succ (Real.pi : ℂ)]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **§ 20**: the even powers of the odd numbers, by the series with logarithms, for the exponent
`2λ = 2j + 2`. -/
@[euler "E352, 105, 106"]
theorem section_20 (j : ℕ) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((2 * (k : ℝ) + 1) ^ (2 * j + 1) *
      Real.log (2 * k + 1)) * x ^ k) (𝓝[<] 1)
      (𝓝 ((-1) ^ (j + 1) * (2 * j + 1).factorial * (2 / Real.pi) ^ (2 * j + 1) *
        ∑' k : ℕ, (-1) ^ k / (2 * (k : ℝ) + 1) ^ (2 * j + 2))) := by
  have h := tendsto_log_beta (2 * j + 1)
  have hre : 1 < (((2 * j + 2 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have e : beta ((2 * j + 2 : ℕ) : ℂ) =
      ((∑' k : ℕ, (-1) ^ k / (2 * (k : ℝ) + 1) ^ (2 * j + 2) : ℝ) : ℂ) := by
    rw [← (hasSum_beta hre).tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  rw [deriv_beta, e] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re] at h2
  convert h2 using 2
  rw [← Complex.ofReal_re (_ * _)]
  push_cast
  rfl

/-- **§ 20, p. 105**, the first case: `1 − 1/3² + 1/5² − … = π/2 (3 l3 − 5 l5 + 7 l7 − …)`. -/
@[euler "E352, 105"]
theorem squares : Tendsto (fun x : ℝ ↦ Real.pi / 2 * -∑' k : ℕ, (-1) ^ k * ((2 * (k : ℝ) + 1) *
    Real.log (2 * k + 1)) * x ^ k) (𝓝[<] 1) (𝓝 (∑' k : ℕ, (-1) ^ k / (2 * (k : ℝ) + 1) ^ 2)) := by
  have h := (section_20 0).neg.const_mul (Real.pi / 2)
  convert h using 2
  · norm_num
  · have := Real.pi_ne_zero
    norm_num
    field_simp

theorem deriv_eta {l : ℕ} (hl : 1 ≤ l) : -deriv eta (-(2 * l : ℕ)) =
    (-1) ^ l * (2 * l).factorial * (2 ^ (2 * l + 1) - 1) /
      (2 * Real.pi ^ (2 * l) * (2 ^ (2 * l) - 1)) * eta ((2 * l + 1 : ℕ) : ℂ) := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = ((2 * l + 1 : ℕ) : ℂ) := ⟨_, rfl⟩
  have hre : 1 < s.re := by
    rw [hs, Complex.natCast_re]
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    push_cast
    linarith
  obtain ⟨hn, hn1⟩ := (eventually_ne_neg hre).self_of_nhds
  have d2 := differentiableAt_cpow_nat 2 two_pos
  push_cast at d2
  have hh : DifferentiableAt ℂ
      (fun s : ℂ ↦ -(Complex.Gamma s * (2 ^ s - 1)) * eta s) s :=
    ((Complex.differentiableAt_Gamma s hn).fun_mul ((d2 s).sub_const 1)).fun_neg.fun_mul
      (differentiableAt_eta hn1)
  have hk : DifferentiableAt ℂ (fun s : ℂ ↦ (2 ^ (s - 1) - 1) * (Real.pi : ℂ) ^ s) s :=
    (((d2 (s - 1)).comp s (differentiableAt_id.sub_const 1)).sub_const 1).fun_mul
      (differentiableAt_cpow_nat Real.pi Real.pi_pos s)
  have hcos : HasDerivAt (fun s : ℂ ↦ Complex.cos (s * Real.pi / 2))
      (-Complex.sin (s * Real.pi / 2) * (Real.pi / 2)) s := by
    refine (((hasDerivAt_id s).mul_const (Real.pi : ℂ)).div_const 2).ccos.congr_deriv ?_
    simp
  have e1 : s * Real.pi / 2 = (l : ℂ) * Real.pi + Real.pi / 2 := by rw [hs]; push_cast; ring
  have e2 : (1 : ℂ) - s = -(2 * l : ℕ) := by rw [hs]; push_cast; ring
  have hm : (1 : ℂ) - s ≠ 1 := by
    intro h
    rw [sub_eq_self] at h
    rw [h] at hre
    simp at hre
    linarith
  have h1 : HasDerivAt (fun s ↦ eta (1 - s)) (-deriv eta (1 - s)) s :=
    ((differentiableAt_eta hm).hasDerivAt.comp s ((hasDerivAt_id s).const_sub 1)).congr_deriv
      (by simp)
  have hk0 : ((2 : ℂ) ^ (s - 1) - 1) * (Real.pi : ℂ) ^ s =
      (2 ^ (2 * l) - 1) * (Real.pi ^ (2 * l) * Real.pi) := by
    rw [show s - 1 = ((2 * l : ℕ) : ℂ) by rw [hs]; push_cast; ring, hs, Complex.cpow_natCast,
      Complex.cpow_natCast, pow_succ (Real.pi : ℂ)]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : (2 : ℂ) ^ (2 * l) - 1 ≠ 0 := by
    have : (1 : ℝ) < 2 ^ (2 * l) := one_lt_pow₀ (by norm_num) (by lia)
    have h : (2 : ℝ) ^ (2 * l) - 1 ≠ 0 := by linarith
    exact_mod_cast h
  have c0 : Complex.cos (s * Real.pi / 2) = 0 := by
    rw [e1, Complex.cos_add_pi_div_two, Complex.sin_nat_mul_pi, neg_zero]
  have c1 : Complex.sin (s * Real.pi / 2) = (-1) ^ l := by
    rw [e1, Complex.sin_add_pi_div_two, cos_nat_mul_pi]
  have hz : eta (1 - s) = 0 := by
    have h := functional_equation hn hn1
    rw [c0, mul_zero, zero_mul, hk0] at h
    exact (mul_eq_zero.1 h).resolve_right (mul_ne_zero h4 (mul_ne_zero (pow_ne_zero _ hp) hp))
  have h2 := (hh.hasDerivAt.fun_mul hcos).congr_of_eventuallyEq
    (f₁ := fun s ↦ eta (1 - s) * ((2 ^ (s - 1) - 1) * (Real.pi : ℂ) ^ s)) (by
      filter_upwards [eventually_ne_neg hre] with w hw
      rw [functional_equation hw.1 hw.2]
      ring)
  have h3 := (h1.fun_mul hk.hasDerivAt).unique h2
  rw [hz, c0, c1, zero_mul, add_zero, mul_zero, zero_add, hk0, e2, hs, Complex.cpow_natCast,
    show ((2 * l + 1 : ℕ) : ℂ) = ((2 * l : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at h3
  rw [show ((2 * l + 1 : ℕ) : ℂ) = ((2 * l : ℕ) : ℂ) + 1 by push_cast; ring, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hp)) h4)]
  refine mul_right_cancel₀ hp ?_
  linear_combination 2 * h3

/-- **§ 18**: the odd powers by the series with logarithms, the signs changing. -/
@[euler "E352, 102, 103"]
theorem section_18 {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) ^ (2 * l) * Real.log (k + 1)) * x ^ k)
      (𝓝[<] 1) (𝓝 ((-1) ^ l * (2 * l).factorial * (2 ^ (2 * l + 1) - 1) /
        (2 * Real.pi ^ (2 * l) * (2 ^ (2 * l) - 1)) *
          ∑' k : ℕ, (-1) ^ k / ((k : ℝ) + 1) ^ (2 * l + 1))) := by
  have h := tendsto_log_eta (2 * l)
  have hre : 1 < (((2 * l + 1 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    push_cast
    linarith
  have e : eta ((2 * l + 1 : ℕ) : ℂ) =
      ((∑' k : ℕ, (-1) ^ k / ((k : ℝ) + 1) ^ (2 * l + 1) : ℝ) : ℂ) := by
    rw [← (hasSum_eta hre).tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  rw [deriv_eta hl, e] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re] at h2
  convert h2 using 2
  rw [← Complex.ofReal_re (_ * _)]
  push_cast
  rfl

/-- The series with the signs changing, and that of the odd numbers. -/
theorem odd_of_alternating {l : ℕ} (hl : 1 ≤ l) :
    (2 * 2 ^ (2 * l) - 1) * ∑' k : ℕ, (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ (2 * l + 1) =
      2 * (2 ^ (2 * l) - 1) * ∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ (2 * l + 1) := by
  have s0 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (2 * l + 1) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 2 * l + 1 by lia))
    exact_mod_cast this
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (2 * l + 1) := ⟨_, rfl⟩
  rw [← hf] at s0
  have he : Summable fun k ↦ f (2 * k) := s0.comp_injective fun a b h ↦ by simpa using h
  have ho : Summable fun k ↦ f (2 * k + 1) := s0.comp_injective fun a b h ↦ by simpa using h
  have p1 := tsum_even_add_odd he ho
  have e1 (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; simp
  have e2 (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, e1, one_mul]
  have p2 := tsum_even_add_odd (f := fun k ↦ (-1 : ℝ) ^ k * f k)
    (by simpa only [e1, one_mul] using he) (by simpa only [e2, neg_one_mul] using ho.neg)
  simp only [e1, e2, one_mul, neg_one_mul, tsum_neg] at p2
  have a0 : ∑' k, f (2 * k) = ∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ (2 * l + 1) :=
    tsum_congr fun k ↦ by simp [hf]
  have a1 : 2 * 2 ^ (2 * l) * ∑' k, f (2 * k + 1) = ∑' k, f k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [hf]
    rw [show (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * (k + 1) by push_cast; ring, mul_pow]
    field_simp
    ring
  have a2 : ∑' k : ℕ, (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ (2 * l + 1) = ∑' k, (-1 : ℝ) ^ k * f k :=
    tsum_congr fun k ↦ by rw [hf, mul_one_div]
  rw [a2, ← a0]
  linear_combination -(2 * 2 ^ (2 * l) - 1) * p2 + p1 - a1

/-- **§ 19**: the odd powers of the odd numbers by the series with logarithms. -/
@[euler "E352, 103, 104"]
theorem section_19 {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) ^ (2 * l) * Real.log (k + 1)) * x ^ k)
      (𝓝[<] 1) (𝓝 ((-1) ^ l * (2 * l).factorial / Real.pi ^ (2 * l) *
        ∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ (2 * l + 1))) := by
  have h := section_18 hl
  have h1 := odd_of_alternating hl
  have h4 : (2 : ℝ) ^ (2 * l) - 1 ≠ 0 := by
    have : (1 : ℝ) < 2 ^ (2 * l) := one_lt_pow₀ (by norm_num) (by lia)
    linarith
  have hp : Real.pi ^ (2 * l) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  convert h using 2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff hp (mul_ne_zero (mul_ne_zero two_ne_zero hp) h4), pow_succ]
  linear_combination (-1) ^ l * ((2 * l).factorial : ℝ) * Real.pi ^ (2 * l) * -h1

/-- **§ 19, p. 104**, the first case: `1 + 1/3³ + 1/5³ + … = π²/2 (2² l2 − 3² l3 + 4² l4 − …)`. -/
@[euler "E352, 104"]
theorem cubes : Tendsto (fun x : ℝ ↦ Real.pi ^ 2 / 2 * -∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) ^ 2 *
    Real.log (k + 1)) * x ^ k) (𝓝[<] 1) (𝓝 (∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ 3)) := by
  have h := (section_19 le_rfl).neg.const_mul (Real.pi ^ 2 / 2)
  convert h using 2
  have := Real.pi_ne_zero
  norm_num [Nat.factorial]
  field_simp

end Euler.E352
