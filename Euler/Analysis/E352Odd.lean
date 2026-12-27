/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
public import Euler.Analysis.E352Fractions

@[expose] public section

/-!
# Euler, E352: the second conjecture, for the odd numbers (§ 20)

Leonhard Euler, « Remarques sur un beau rapport entre les séries des puissances tant directes que
réciproques », Mémoires de l'académie des sciences de Berlin 17 (1768), pp. 83–106.

**What the page states.** « Une conjecture semblable nous fournit ce théoreme »: the sum of
`1 − 3ⁿ⁻¹ + 5ⁿ⁻¹ − 7ⁿ⁻¹ + …` is to that of `1 − 3⁻ⁿ + 5⁻ⁿ − 7⁻ⁿ + …` as
`1·2·3⋯(n−1)·2ⁿ/πⁿ · sin(nπ/2)` to `1`. Euler holds it to be as certain as the first conjecture, and
hopes for a perfect proof, because the expression is simpler.

**What this file proves.** For every complex `s`, `1 − 3⁻ˢ x + 5⁻ˢ x² − …` has a limit `beta s` when
`x` increases to `1` (`tendsto_abel_beta`), and Euler's ratio is right for every positive number
`n`, whole or not, with `Γ(n)` for `1·2⋯(n−1)` (`second_conjecture`).

**The way.** As in `Euler.Analysis.E352Fractions`: the terms are replaced by their differences;
this gives the limit for every `s`. It is a differentiable function of `s`, so that it is the odd
zeta function of Mathlib, whose functional equation is known.

**Already known.** The theorem is the functional equation of the function `beta`, long since proved.
-/

open Filter Topology Finset

namespace Euler.E352

/-! ### The differences, for the powers of `k + b` -/

/-- The terms of the series of the differences of the order `m`, from the number `b`. -/
noncomputable def termFrom (b : ℝ) (m : ℕ) (s : ℂ) (x : ℝ) (k : ℕ) : ℂ :=
  (-1) ^ k * D m s (k + b) * (x : ℂ) ^ k

theorem rpow_from_le {b c : ℝ} (h0 : 0 < b) (h1 : b ≤ 1) (hc : 0 ≤ c) (k : ℕ) :
    ((k : ℝ) + b) ^ (-c) ≤ b ^ (-c) * ((k : ℝ) + 1) ^ (-c) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [← Real.mul_rpow h0.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)

theorem norm_termFrom_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {N : ℕ} {s : ℂ} (hN : |s.re| ≤ N)
    (x : ℝ) (k : ℕ) :
    ‖termFrom b 0 s x k‖ ≤ b ^ (-(N : ℝ)) * ‖(-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ N * x ^ k‖ := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  have hk0 : (0 : ℝ) < (k : ℝ) + b := by positivity
  simp only [termFrom, D, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hk0, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hbN : 1 ≤ b ^ (-(N : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by simp)
  have hkN : 1 ≤ ((k : ℝ) + 1) ^ N := one_le_pow₀ hk
  rw [Complex.neg_re]
  rcases le_total 0 s.re with h | h
  · refine (rpow_from_le hb hb1 h k).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith [le_abs_self s.re])
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hk (by linarith)).trans hkN
  · calc _ ≤ ((k : ℝ) + 1) ^ (-s.re) :=
          Real.rpow_le_rpow hk0.le (by linarith) (by linarith)
      _ ≤ ((k : ℝ) + 1) ^ N := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hk (by linarith [neg_abs_le s.re])
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hbN

theorem summable_termFrom {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (m : ℕ) (s : ℂ) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 1) : Summable (termFrom b m s x) := by
  induction m with
  | zero =>
    obtain ⟨N, hN⟩ := exists_nat_ge |s.re|
    exact Summable.of_norm_bounded
      ((summable_G N (x := x) (by rwa [abs_of_pos h0])).norm.mul_left (b ^ (-(N : ℝ))))
      (norm_termFrom_le hb hb1 hN x)
  | succ m ih =>
    have h := (((summable_nat_add_iff 1).2 ih).mul_left (-(x : ℂ)⁻¹)).sub ih
    refine h.congr fun k ↦ ?_
    have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [termFrom, D]
    rw [show ((k + 1 : ℕ) : ℝ) + b = k + b + 1 by push_cast; ring]
    field_simp
    ring

theorem tsum_termFrom {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (m : ℕ) (s : ℂ) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 1) :
    (∑' k, termFrom b m s x k) * (1 + x) = D m s b - x * ∑' k, termFrom b (m + 1) s x k := by
  have a := summable_termFrom hb hb1 m s h0 h1
  have c := summable_termFrom hb hb1 (m + 1) s h0 h1
  have e : ∑' k, termFrom b m s x (k + 1) =
      -x * (∑' k, termFrom b (m + 1) s x k + ∑' k, termFrom b m s x k) := by
    rw [← c.tsum_add a, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [termFrom, D]
    rw [show ((k + 1 : ℕ) : ℝ) + b = k + b + 1 by push_cast; ring]
    ring
  have h := a.tsum_eq_zero_add
  rw [e] at h
  have h3 : termFrom b m s x 0 = D m s b := by simp [termFrom]
  rw [h3] at h
  linear_combination h

/-- The sum of the series of the differences for `x = 1`. -/
noncomputable def AFrom (b : ℝ) (m : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, (-1) ^ k * D m s (k + b)

theorem tendsto_AFrom {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {m : ℕ} {s : ℂ} (hs : 1 < s.re + m) :
    Tendsto (fun x ↦ ∑' k, termFrom b m s x k) (𝓝[<] 1) (𝓝 (AFrom b m s)) := by
  refine tendsto_tsum_of_dominated_convergence
    (summable_bound hs (P m s * b ^ (-(s.re + m)))) (fun k ↦ ?_) ?_
  · have h : Continuous fun x : ℝ ↦ termFrom b m s x k := by unfold termFrom; fun_prop
    have h2 := h.tendsto 1
    simp only [termFrom, Complex.ofReal_one, one_pow, mul_one] at h2
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx k
    simp only [termFrom, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h1 := norm_D_le m s (by linarith) (show (0 : ℝ) < (k : ℝ) + b by positivity)
    have h2 : ‖(x : ℂ)‖ ^ k ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact pow_le_one₀ hx.1.le hx.2.le
    calc _ ≤ ‖D m s (k + b)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_one, mul_assoc]
        exact h1.trans (mul_le_mul_of_nonneg_left (rpow_from_le hb hb1 (by linarith) k)
          (P_nonneg _ _))

/-- Near `s` the differences have a common bound, the sum of which converges. -/
theorem local_bound {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {m : ℕ} {s : ℂ} (hs : 1 < s.re + m) :
    ∃ U : Set ℂ, IsOpen U ∧ s ∈ U ∧ ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k : ℕ, ∀ w ∈ U, ‖D m w (k + b)‖ ≤ u k := by
  obtain ⟨a, ha, has⟩ := exists_between hs
  refine ⟨{z | a - m < z.re} ∩ Metric.ball 0 (‖s‖ + 1),
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball,
    ⟨by simp only [Set.mem_ofPred_eq]; linarith, by simp⟩, _,
    summable_bound ha ((‖s‖ + 1 + m) ^ m * b ^ (-(‖s‖ + 1 + m))), fun k w hw ↦ ?_⟩
  have hw1 : a - m < w.re := hw.1
  have hw2 : ‖w‖ < ‖s‖ + 1 := by simpa using hw.2
  have hw3 : w.re ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  refine (norm_D_le m w (by linarith) (show (0 : ℝ) < (k : ℝ) + b by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul ?_ ((rpow_from_le hb hb1 (by linarith) k).trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hk (by linarith)) (by positivity) (by positivity)))
    (by positivity) (by positivity)
  calc P m w ≤ ∏ _i ∈ range m, (‖s‖ + 1 + m) := by
        rw [P]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
          (norm_add_le _ _).trans ?_
        have : (i : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hi).le
        rw [Complex.norm_natCast]
        linarith
    _ = _ := by simp

theorem differentiableAt_AFrom {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {m : ℕ} {s : ℂ}
    (hs : 1 < s.re + m) : DifferentiableAt ℂ (AFrom b m) s := by
  obtain ⟨U, hU, hsU, u, hu, h⟩ := local_bound hb hb1 hs
  refine (Complex.differentiableOn_tsum_of_summable_norm hu
    (fun k ↦ ((differentiable_D m (by positivity)).const_mul _).differentiableOn) hU
    fun k w hw ↦ ?_).differentiableAt (hU.mem_nhds hsU)
  simpa using h k w hw

/-- The value found with `r` differences, for the series of the order `i`. -/
noncomputable def TFrom (b : ℝ) : ℕ → ℕ → ℂ → ℂ
  | 0, i, s => AFrom b i s
  | r + 1, i, s => (D i s b - TFrom b r (i + 1) s) / 2

theorem tendsto_TFrom {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (r : ℕ) {i : ℕ} {s : ℂ}
    (hs : 1 < s.re + i + r) :
    Tendsto (fun x ↦ ∑' k, termFrom b i s x k) (𝓝[<] 1) (𝓝 (TFrom b r i s)) := by
  induction r generalizing i with
  | zero => exact tendsto_AFrom hb hb1 (by simpa using hs)
  | succ r ih =>
    have h := ih (i := i + 1) (by push_cast at hs ⊢; linarith)
    have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      have := Complex.continuous_ofReal.tendsto 1
      rw [Complex.ofReal_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have hl := ((tendsto_const_nhds (x := D i s b)).sub (hx.mul h)).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add hx) (by norm_num)
    rw [one_mul, one_add_one_eq_two] at hl
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have h2 : (1 : ℂ) + x ≠ 0 := by
      have : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
      exact_mod_cast this
    rw [Pi.div_apply, div_eq_iff h2]
    exact (tsum_termFrom hb hb1 i s hx.1 hx.2).symm

theorem differentiableAt_TFrom {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (r : ℕ) {i : ℕ} {s : ℂ}
    (hs : 1 < s.re + i + r) : DifferentiableAt ℂ (TFrom b r i) s := by
  induction r generalizing i with
  | zero => exact differentiableAt_AFrom hb hb1 (by simpa using hs)
  | succ r ih =>
    have h := ih (i := i + 1) (by push_cast at hs ⊢; linarith)
    exact ((differentiable_D i hb s).sub h).div_const 2

/-! ### The sum of the odd numbers -/

/-- The sum of `1 − 3⁻ˢ + 5⁻ˢ − …`, continued to every `s`. -/
noncomputable def beta (s : ℂ) : ℂ := HurwitzZeta.sinZeta ((1 / 4 : ℝ) : UnitAddCircle) s

theorem differentiable_beta : Differentiable ℂ beta := HurwitzZeta.differentiableAt_sinZeta _

theorem hasSum_beta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ ↦ (-1) ^ k / (2 * (k : ℂ) + 1) ^ s) (beta s) := by
  have h := HurwitzZeta.hasSum_nat_sinZeta (1 / 4) hs
  have inj : Function.Injective fun k : ℕ ↦ 2 * k + 1 := fun a b h ↦ by simpa using h
  rw [← inj.hasSum_iff] at h
  · refine h.congr_fun fun k ↦ ?_
    have e : Real.sin (2 * Real.pi * (1 / 4) * ((2 * k + 1 : ℕ) : ℝ)) = (-1) ^ k := by
      rw [show 2 * Real.pi * (1 / 4) * ((2 * k + 1 : ℕ) : ℝ) = Real.pi / 2 + k * Real.pi by
        push_cast; ring, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
    simp only [Function.comp_apply, e]
    push_cast
    rfl
  · intro n hn
    obtain ⟨c, rfl⟩ : Even n := by
      by_contra ho
      obtain ⟨c, hc⟩ := Nat.not_even_iff_odd.1 ho
      exact hn ⟨c, hc.symm⟩
    rw [show 2 * Real.pi * (1 / 4) * ((c + c : ℕ) : ℝ) = c * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp

theorem half_cpow (k : ℕ) (s : ℂ) :
    (2 : ℂ) ^ (-s) * D 0 s (k + 1 / 2) = (2 * (k : ℂ) + 1) ^ (-s) := by
  rw [D, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul_cpow (by norm_num)]
  congr 1
  push_cast
  ring

/-- **Euler's sum of the series `1 − 3⁻ˢ + 5⁻ˢ − …`**, for every `s`. -/
@[euler "E352, 105"]
theorem tendsto_abel_beta (s : ℂ) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (2 * (k : ℂ) + 1) ^ (-s) * (x : ℂ) ^ k) (𝓝[<] 1)
      (𝓝 (beta s)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 - s.re)
  have h2 : Differentiable ℂ fun s : ℂ ↦ (2 : ℂ) ^ (-s) :=
    differentiable_neg.const_cpow (.inl two_ne_zero)
  have key : Set.EqOn (fun s ↦ 2 ^ (-s) * TFrom (1 / 2) (m + 1) 0 s) beta
      {s : ℂ | -(m : ℝ) < s.re} := by
    have hopen : IsOpen {s : ℂ | -(m : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2) ?_ ?_
      (convex_halfSpace_re_gt _).isPreconnected ?_ ?_
    · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen
      have hz' : -(m : ℝ) < z.re := hz
      exact ((h2 z).mul (differentiableAt_TFrom (by norm_num) (by norm_num) (m + 1) (i := 0)
        (by push_cast; linarith))).differentiableWithinAt
    · exact differentiable_beta.differentiableOn.analyticOnNhd hopen
    · have : (0 : ℝ) ≤ m := m.cast_nonneg
      simp only [Set.mem_ofPred_eq, Complex.re_ofNat]
      linarith
    · have h2 : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
        Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
      filter_upwards [h2] with z hz
      have h3 := tendsto_TFrom (b := 1 / 2) (by norm_num) (by norm_num) (m + 1) (i := 0) (s := z)
        (by push_cast; linarith [m.cast_nonneg (α := ℝ)])
      rw [tendsto_nhds_unique h3
        (tendsto_AFrom (by norm_num) (by norm_num) (m := 0) (by simpa using hz)),
        ← (hasSum_beta hz).tsum_eq, AFrom, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [mul_left_comm, half_cpow, Complex.cpow_neg, div_eq_mul_inv]
  rw [← key (show -(m : ℝ) < s.re by linarith)]
  refine ((tendsto_TFrom (b := 1 / 2) (by norm_num) (by norm_num) (m + 1) (i := 0) (s := s)
    (by push_cast; linarith)).const_mul _).congr fun x ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← half_cpow, termFrom]
  ring

theorem quarter_cpow (k : ℕ) (z : ℂ) (c : ℝ) :
    1 / (((k : ℝ) + c : ℝ) : ℂ) ^ z = 4 ^ z * (1 / ((4 * (k + c) : ℝ) : ℂ) ^ z) := by
  have h := Complex.ofReal_mul_cpow (a := 4) (by norm_num) (((k : ℝ) + c : ℝ) : ℂ) z
  rw [← Complex.ofReal_mul] at h
  have h4 : ((4 : ℝ) : ℂ) ^ z ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
  rw [h, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, mul_one_div, ← div_div,
    div_self h4]

theorem hurwitz_quarter_aux {z : ℂ} (hz : 1 < z.re) :
    HurwitzZeta.hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) z = 4 ^ z / 2 * beta z := by
  have h := hasSum_beta hz
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun k : ℕ ↦ (-1) ^ k / (2 * (k : ℂ) + 1) ^ z := ⟨_, rfl⟩
  rw [← hf] at h
  have he : Summable fun k ↦ f (2 * k) :=
    h.summable.comp_injective fun a b h ↦ by simpa using h
  have ho : Summable fun k ↦ f (2 * k + 1) :=
    h.summable.comp_injective fun a b h ↦ by simpa using h
  have h3 := HurwitzZeta.hasSum_nat_hurwitzZetaOdd_of_mem_Icc (a := 1 / 4)
    ⟨by norm_num, by norm_num⟩ hz
  rw [← h3.tsum_eq, ← h.tsum_eq, ← tsum_even_add_odd he ho, ← he.tsum_add ho, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have c1 := quarter_cpow k z (1 / 4)
  have c2 := quarter_cpow k z (3 / 4)
  have e1 : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; simp
  have e2 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_succ, e1, one_mul]
  simp only [hf, e1, e2]
  push_cast at c1 c2 ⊢
  rw [show (k : ℂ) + 1 - 1 / 4 = k + 3 / 4 by ring, c1, c2,
    show (4 : ℂ) * (k + 1 / 4) = 2 * (2 * k) + 1 by ring,
    show (4 : ℂ) * (k + 3 / 4) = 2 * (2 * k + 1) + 1 by ring]
  ring

/-- The other odd zeta function, at the quarter. -/
theorem hurwitz_quarter (s : ℂ) :
    HurwitzZeta.hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle) s = 4 ^ s / 2 * beta s := by
  have h4 : Differentiable ℂ fun s : ℂ ↦ (4 : ℂ) ^ s :=
    differentiable_id.const_cpow (.inl (by norm_num))
  have key : Set.EqOn (HurwitzZeta.hurwitzZetaOdd ((1 / 4 : ℝ) : UnitAddCircle))
      (fun s ↦ 4 ^ s / 2 * beta s) Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
      ((HurwitzZeta.differentiable_hurwitzZetaOdd _).differentiableOn.analyticOnNhd isOpen_univ)
      (((h4.div_const 2).mul differentiable_beta).differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ trivial ?_
    have h2 : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h2] with z hz
    exact hurwitz_quarter_aux hz
  exact key trivial

/-- The functional equation. -/
theorem beta_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) : beta (1 - s) =
    2 ^ s / Real.pi ^ s * Complex.Gamma s * Complex.sin (Real.pi * s / 2) * beta s := by
  rw [beta, HurwitzZeta.sinZeta_one_sub _ hs, hurwitz_quarter, Complex.cpow_neg]
  have e1 : (2 * (Real.pi : ℂ)) ^ s = 2 ^ s * (Real.pi : ℂ) ^ s := by
    have := Complex.ofReal_mul_cpow (a := 2) (by norm_num) (Real.pi : ℂ) s
    exact_mod_cast this
  have e2 : (4 : ℂ) ^ s = 2 ^ s * 2 ^ s := by
    have := Complex.ofReal_mul_cpow (a := 2) (by norm_num) 2 s
    norm_num at this
    exact this
  have h1 : (2 : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
  have h2 : (Real.pi : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero]
  rw [e1, e2]
  field_simp

/-- The same for a real exponent: the limit is a real number. -/
theorem tendsto_abel_beta_real (a : ℝ) : ((beta a).re : ℂ) = beta a ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (2 * (k : ℝ) + 1) ^ (-a) * x ^ k) (𝓝[<] 1)
      (𝓝 (beta a).re) := by
  have h := tendsto_abel_beta a
  have e (x : ℝ) : ∑' k : ℕ, (-1) ^ k * (2 * (k : ℂ) + 1) ^ (-(a : ℂ)) * (x : ℂ) ^ k =
      ((∑' k : ℕ, (-1) ^ k * (2 * (k : ℝ) + 1) ^ (-a) * x ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ 2 * (k : ℝ) + 1 by positivity)]
    rfl
  simp_rw [e] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re] at h2
  exact ⟨tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp h2) h, h2⟩

/-- The lower sum is not zero. -/
theorem beta_pos {a : ℝ} (h0 : 0 < a) : 0 < (beta a).re := by
  have h2 : (3 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine lt_of_lt_of_le (show 0 < 1 - (3 : ℝ) ^ (-a) by linarith)
    (ge_of_tendsto (tendsto_abel_beta_real a).2 ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  let f : ℕ → ℝ := fun k ↦ (-1) ^ k * (2 * (k : ℝ) + 1) ^ (-a) * x ^ k
  have hs : Summable f := by
    have h := (summable_termFrom (b := 1 / 2) (by norm_num) (by norm_num) 0 (a : ℂ) hx.1
      hx.2).mul_left (2 ^ (-(a : ℂ)))
    refine (Complex.reCLM.summable h).congr fun k ↦ ?_
    rw [← Complex.ofReal_re (f k)]
    simp only [Complex.reCLM_apply, f]
    congr 1
    rw [termFrom, show (2 : ℂ) ^ (-(a : ℂ)) * ((-1) ^ k * D 0 a (k + 1 / 2) * (x : ℂ) ^ k) =
      (-1) ^ k * (2 ^ (-(a : ℂ)) * D 0 a (k + 1 / 2)) * (x : ℂ) ^ k by ring, half_cpow]
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ 2 * (k : ℝ) + 1 by positivity)]
    rfl
  have he : Summable fun k ↦ f (2 * k) := hs.comp_injective fun a b h ↦ by simpa using h
  have ho : Summable fun k ↦ f (2 * k + 1) := hs.comp_injective fun a b h ↦ by simpa using h
  have hpair (k : ℕ) : 0 ≤ f (2 * k) + f (2 * k + 1) := by
    have h3 : (2 * ((2 * k : ℕ) + 1 : ℝ) + 1) ^ (-a) ≤ (2 * (2 * k : ℕ) + 1 : ℝ) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h4 : x ^ (2 * k + 1) ≤ x ^ (2 * k) := pow_le_pow_of_le_one hx.1.le hx.2.le (by lia)
    have h5 := mul_le_mul h3 h4 (pow_nonneg hx.1.le _) (by positivity)
    have h6 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have h7 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, h6, one_mul]
    simp only [f, h6, h7]
    push_cast at h5 ⊢
    linarith
  change _ ≤ ∑' k, f k
  rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
  refine le_trans ?_ ((he.add ho).le_tsum 0 fun k _ ↦ hpair k)
  have h6 : (3 : ℝ) ^ (-a) * x ≤ 3 ^ (-a) := mul_le_of_le_one_right (by positivity) hx.2.le
  simp only [f]
  norm_num
  linarith

/-- **§ 20**: Euler's second conjecture, for every positive number `n`, whole or not. -/
@[euler "E352, 105"]
theorem second_conjecture {n : ℝ} (h0 : 0 < n) : ∃ L M : ℝ,
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (2 * (k : ℝ) + 1) ^ (n - 1) * x ^ k) (𝓝[<] 1) (𝓝 L) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (2 * (k : ℝ) + 1) ^ (-n) * x ^ k) (𝓝[<] 1) (𝓝 M) ∧
    L / M = Real.Gamma n * 2 ^ n / Real.pi ^ n * Real.sin (n * Real.pi / 2) := by
  obtain ⟨e1, l1⟩ := tendsto_abel_beta_real (1 - n)
  obtain ⟨e2, l2⟩ := tendsto_abel_beta_real n
  simp only [neg_sub] at l1
  refine ⟨_, _, l1, l2, ?_⟩
  have hf := beta_one_sub (s := (n : ℂ)) fun k h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [← e2, show (1 : ℂ) - n = ((1 - n : ℝ) : ℂ) by push_cast; rfl, ← e1] at hf
  rw [div_eq_iff (beta_pos h0).ne']
  apply Complex.ofReal_injective
  rw [hf]
  push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ 2 by norm_num),
    Complex.ofReal_cpow Real.pi_pos.le, Complex.Gamma_ofReal]
  rw [mul_comm (n : ℂ) Real.pi]
  ring

end Euler.E352
