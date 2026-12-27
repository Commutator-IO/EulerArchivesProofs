/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
public import Euler.Analysis.E352Conjecture

@[expose] public section

/-!
# Euler, E352: the conjecture for fractions, and for `1` (§§ 11, 14–16)

Leonhard Euler, « Remarques sur un beau rapport entre les séries des puissances tant directes que
réciproques », Mémoires de l'académie des sciences de Berlin 17 (1768), pp. 83–106.

**What the pages state.** The conjecture of § 10 must hold for fractions also, with the
interpolated value of `1·2⋯(n−1)`. For `n = 3/2` the ratio of `1 − √2 + √3 − √4 + …` to
`1 − 1/(2√2) + 1/(3√3) − …` is `(3 + √2)/(2π√2) = 0,4967738`; Euler reckons both sums, finds
`0,380129 : 0,765158`, and holds that no doubt is left.

**What this file proves.** For every complex `s ≠ 1`, `1 − 2⁻ˢ x + 3⁻ˢ x² − …` tends to
`(1 − 2¹⁻ˢ) ζ(s)` when `x` increases to `1` (`tendsto_abel_complex`): this is Euler's sum of the
divergent series, for all exponents. Hence the conjecture for every positive number `n ≠ 1`
(`conjecture_real`), with `Γ(n)` for `1·2⋯(n−1)`, and the ratio of § 15 (`section_15`).

**The way.** The terms are replaced by their differences: after enough differences the series
converges, also for `x = 1`. This gives the limit for every `s`; it
is a differentiable function of `s`, and it is `(1 − 2¹⁻ˢ) ζ(s)` where that is the sum.

**The case `n = 1` (§ 11).** The sums are `1/2` and `log 2`, and the right side tends to their ratio
`1/(2 log 2)` when `n` comes to `1` (`section_11`).
-/

open Filter Topology Finset

namespace Euler.E352

/-- The differences of the order `m` of `x⁻ˢ`. -/
noncomputable def D : ℕ → ℂ → ℝ → ℂ
  | 0, s, x => (x : ℂ) ^ (-s)
  | m + 1, s, x => D m s (x + 1) - D m s x

theorem hasDerivAt_D (m : ℕ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (D m s) (-s * D m (s + 1) x) x := by
  induction m generalizing x with
  | zero =>
    have h := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s)
      (Complex.ofReal_mem_slitPlane.2 hx)).comp_ofReal
    refine h.congr_deriv ?_
    simp only [D, id, mul_one]
    congr 2
    ring
  | succ m ih =>
    have h1 := (ih (show 0 < x + 1 by linarith)).comp_add_const x 1
    refine (h1.sub (ih hx)).congr_deriv ?_
    simp only [D]
    ring

/-- The product `|s| |s + 1| ⋯ |s + m − 1|`. -/
noncomputable def P (m : ℕ) (s : ℂ) : ℝ := ∏ i ∈ range m, ‖s + i‖

theorem P_nonneg (m : ℕ) (s : ℂ) : 0 ≤ P m s := prod_nonneg fun _ _ ↦ norm_nonneg _

theorem P_succ (m : ℕ) (s : ℂ) : P (m + 1) s = ‖s‖ * P m (s + 1) := by
  rw [P, prod_range_succ', mul_comm, P]
  congr 1
  · simp
  · refine prod_congr rfl fun i _ ↦ ?_
    push_cast
    congr 1
    ring

/-- The differences decrease as a power. -/
theorem norm_D_le (m : ℕ) (s : ℂ) (hs : 0 ≤ s.re + m) {x : ℝ} (hx : 0 < x) :
    ‖D m s x‖ ≤ P m s * x ^ (-(s.re + m)) := by
  induction m generalizing s x with
  | zero => simp [D, P, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  | succ m ih =>
    have hs' : 0 ≤ (s + 1).re + m := by
      push_cast at hs
      rw [Complex.add_re, Complex.one_re]
      linarith
    have hpos (y : ℝ) (hy : y ∈ Set.Icc x (x + 1)) : 0 < y := hx.trans_le hy.1
    have h := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := D m s) (f' := fun y ↦ -s * D m (s + 1) y)
      (C := ‖s‖ * (P m (s + 1) * x ^ (-((s + 1).re + m))))
      (fun y hy ↦ (hasDerivAt_D m s (hpos y hy)).hasDerivWithinAt)
      (fun y hy ↦ ?_) (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
    · rw [show x + 1 - x = 1 by ring, norm_one, mul_one] at h
      rw [D, P_succ, mul_assoc]
      refine h.trans_eq ?_
      congr 4
      simp
      ring
    · rw [norm_mul, norm_neg]
      refine mul_le_mul_of_nonneg_left ((ih (s + 1) hs' (hpos y hy)).trans ?_)
        (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx hy.1 (by linarith)) (P_nonneg _ _)

theorem differentiable_D (m : ℕ) {x : ℝ} (hx : 0 < x) : Differentiable ℂ fun s ↦ D m s x := by
  induction m generalizing x with
  | zero =>
    simp only [D]
    exact differentiable_neg.const_cpow (.inl (by exact_mod_cast hx.ne'))
  | succ m ih => exact (ih (by linarith)).sub (ih hx)

/-- The terms of the series of the differences of the order `m`. -/
noncomputable def term (m : ℕ) (s : ℂ) (x : ℝ) (k : ℕ) : ℂ :=
  (-1) ^ k * D m s (k + 1) * (x : ℂ) ^ k

theorem summable_term (m : ℕ) (s : ℂ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Summable (term m s x) := by
  induction m with
  | zero =>
    obtain ⟨N, hN⟩ := exists_nat_ge (-s.re)
    refine Summable.of_norm_bounded (summable_G N (x := x) (by rwa [abs_of_pos h0])).norm fun k ↦ ?_
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    simp only [term, D, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hk0, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk (by simpa using hN)
  | succ m ih =>
    have h := (((summable_nat_add_iff 1).2 ih).mul_left (-(x : ℂ)⁻¹)).sub ih
    refine h.congr fun k ↦ ?_
    have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [term, D]
    push_cast
    field_simp
    ring

/-- The passage from the terms to their differences. -/
theorem tsum_term (m : ℕ) (s : ℂ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    (∑' k, term m s x k) * (1 + x) = D m s 1 - x * ∑' k, term (m + 1) s x k := by
  have a := summable_term m s h0 h1
  have b := summable_term (m + 1) s h0 h1
  have e : ∑' k, term m s x (k + 1) = -x * (∑' k, term (m + 1) s x k + ∑' k, term m s x k) := by
    rw [← b.tsum_add a, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    simp only [term, D]
    push_cast
    ring
  have h := a.tsum_eq_zero_add
  rw [e] at h
  have h3 : term m s x 0 = D m s 1 := by simp [term]
  rw [h3] at h
  linear_combination h

/-- The sum of the series of the differences for `x = 1`. -/
noncomputable def A (m : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, (-1) ^ k * D m s (k + 1)

theorem summable_bound {a : ℝ} (ha : 1 < a) (c : ℝ) :
    Summable fun k : ℕ ↦ c * ((k : ℝ) + 1) ^ (-a) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (show -a < -1 by linarith))
  exact (by simpa using h : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-a)).mul_left c

theorem tendsto_A {m : ℕ} {s : ℂ} (hs : 1 < s.re + m) :
    Tendsto (fun x ↦ ∑' k, term m s x k) (𝓝[<] 1) (𝓝 (A m s)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_bound hs (P m s)) (fun k ↦ ?_) ?_
  · have h : Continuous fun x : ℝ ↦ term m s x k := by unfold term; fun_prop
    have h2 := h.tendsto 1
    simp only [term, Complex.ofReal_one, one_pow, mul_one] at h2
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx k
    simp only [term, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h1 := norm_D_le m s (by linarith) (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    have h2 : ‖(x : ℂ)‖ ^ k ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      exact pow_le_one₀ hx.1.le hx.2.le
    calc _ ≤ ‖D m s (k + 1)‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ _ := by rwa [mul_one]

theorem differentiableAt_A {m : ℕ} {s : ℂ} (hs : 1 < s.re + m) : DifferentiableAt ℂ (A m) s := by
  obtain ⟨a, ha, has⟩ := exists_between hs
  let U : Set ℂ := {z | a - m < z.re} ∩ Metric.ball 0 (‖s‖ + 1)
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U := ⟨by simp only [Set.mem_ofPred_eq]; linarith, by simp⟩
  refine (Complex.differentiableOn_tsum_of_summable_norm (summable_bound ha ((‖s‖ + 1 + m) ^ m))
    (fun k ↦ ((differentiable_D m (by positivity)).const_mul _).differentiableOn) hU
    fun k w hw ↦ ?_).differentiableAt (hU.mem_nhds hsU)
  have hw1 : a - m < w.re := hw.1
  have hw2 : ‖w‖ < ‖s‖ + 1 := by simpa using hw.2
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  refine (norm_D_le m w (by linarith) (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).trans ?_
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hk (by linarith)) (by positivity)
    (by positivity)
  calc P m w ≤ ∏ _i ∈ range m, (‖s‖ + 1 + m) := by
        rw [P]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
          (norm_add_le _ _).trans ?_
        have : (i : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hi).le
        rw [Complex.norm_natCast]
        linarith
    _ = _ := by simp

/-- The value found with `r` differences, for the series of the order `i`. -/
noncomputable def T : ℕ → ℕ → ℂ → ℂ
  | 0, i, s => A i s
  | r + 1, i, s => (D i s 1 - T r (i + 1) s) / 2

theorem tendsto_T (r : ℕ) {i : ℕ} {s : ℂ} (hs : 1 < s.re + i + r) :
    Tendsto (fun x ↦ ∑' k, term i s x k) (𝓝[<] 1) (𝓝 (T r i s)) := by
  induction r generalizing i with
  | zero => exact tendsto_A (by simpa using hs)
  | succ r ih =>
    have h := ih (i := i + 1) (by push_cast at hs ⊢; linarith)
    have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      have := Complex.continuous_ofReal.tendsto 1
      rw [Complex.ofReal_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have hl := ((tendsto_const_nhds (x := D i s 1)).sub (hx.mul h)).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add hx) (by norm_num)
    rw [one_mul, one_add_one_eq_two] at hl
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have h2 : (1 : ℂ) + x ≠ 0 := by
      have : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
      exact_mod_cast this
    rw [Pi.div_apply, div_eq_iff h2]
    exact (tsum_term i s hx.1 hx.2).symm

theorem differentiableAt_T (r : ℕ) {i : ℕ} {s : ℂ} (hs : 1 < s.re + i + r) :
    DifferentiableAt ℂ (T r i) s := by
  induction r generalizing i with
  | zero => exact differentiableAt_A (by simpa using hs)
  | succ r ih =>
    have h := ih (i := i + 1) (by push_cast at hs ⊢; linarith)
    exact ((differentiable_D i one_pos s).sub h).div_const 2

theorem differentiableAt_eta {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ eta s := by
  have h : DifferentiableAt ℂ (fun s : ℂ ↦ (2 : ℂ) ^ (1 - s)) s :=
    ((differentiableAt_id).const_sub 1).const_cpow (.inl two_ne_zero)
  exact (h.const_sub 1).mul (differentiableAt_riemannZeta hs)

/-- The half-plane without the point `1` is in one piece. -/
theorem isPreconnected_half {c : ℝ} (hc : c ≤ 0) : IsPreconnected {s : ℂ | c < s.re ∧ s ≠ 1} := by
  have hU : Convex ℝ {s : ℂ | c < s.re} := convex_halfSpace_re_gt c
  have hD := (hU.inter (convex_halfSpace_re_gt 1)).isPreconnected
  have hA := (hU.inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hC := (hU.inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hB := (hU.inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h1 := hD.union (⟨3 / 2, 1⟩ : ℂ) (by norm_num; linarith) (by norm_num; linarith) hA
  have h2 := h1.union (⟨1 / 2, 1⟩ : ℂ) (by norm_num; linarith) (by norm_num; linarith) hC
  have h3 := h2.union (⟨3 / 2, -1⟩ : ℂ) (by norm_num; linarith) (by norm_num; linarith) hB
  convert h3 using 1
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, ne_eq, Complex.ext_iff,
    Complex.one_re, Complex.one_im]
  constructor
  · rintro ⟨h, hn⟩
    rcases lt_trichotomy s.re 1 with h4 | h4 | h4
    · tauto
    · rcases lt_trichotomy s.im 0 with h5 | h5 | h5 <;> tauto
    · tauto
  · rintro (((⟨h, h4⟩ | ⟨h, h4⟩) | ⟨h, h4⟩) | ⟨h, h4⟩) <;>
      exact ⟨h, fun h5 ↦ by linarith [h5.1, h5.2]⟩

/-- **Euler's sum of the series `1 − 2⁻ˢ + 3⁻ˢ − …`**, for every `s ≠ 1`. -/
@[euler "E352, 94, 98"]
theorem tendsto_abel_complex {s : ℂ} (hs : s ≠ 1) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℂ) + 1) ^ (-s) * (x : ℂ) ^ k) (𝓝[<] 1)
      (𝓝 (eta s)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 - s.re)
  have key : Set.EqOn (T (m + 1) 0) eta {s : ℂ | -(m : ℝ) < s.re ∧ s ≠ 1} := by
    have hopen : IsOpen {s : ℂ | -(m : ℝ) < s.re ∧ s ≠ 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2) ?_ ?_
      (isPreconnected_half (by simp)) ?_ ?_
    · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hopen
      exact (differentiableAt_T (m + 1) (i := 0)
        (by push_cast; linarith [hz.1])).differentiableWithinAt
    · exact DifferentiableOn.analyticOnNhd
        (fun z hz ↦ (differentiableAt_eta hz.2).differentiableWithinAt) hopen
    · refine ⟨?_, by norm_num⟩
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      norm_num
      linarith
    · have h2 : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
        Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
      filter_upwards [h2] with z hz
      have h3 := tendsto_T (m + 1) (i := 0) (s := z)
        (by push_cast; linarith [m.cast_nonneg (α := ℝ)])
      rw [tendsto_nhds_unique h3 (tendsto_A (m := 0) (by simpa using hz)),
        ← (hasSum_eta hz).tsum_eq, A]
      refine tsum_congr fun k ↦ ?_
      rw [D, Complex.cpow_neg, div_eq_mul_inv]
      push_cast
      rfl
  rw [← key ⟨by linarith, hs⟩]
  refine (tendsto_T (m + 1) (i := 0) (s := s) (by push_cast; linarith)).congr fun x ↦ ?_
  refine tsum_congr fun k ↦ ?_
  simp [term, D]

/-- The same for a real exponent: the limit is a real number. -/
theorem tendsto_abel_real {a : ℝ} (ha : a ≠ 1) : ((eta a).re : ℂ) = eta a ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ (-a) * x ^ k) (𝓝[<] 1)
      (𝓝 (eta a).re) := by
  have h := tendsto_abel_complex (s := a) (by exact_mod_cast ha)
  have e (x : ℝ) : ∑' k : ℕ, (-1) ^ k * ((k : ℂ) + 1) ^ (-(a : ℂ)) * (x : ℂ) ^ k =
      ((∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ (-a) * x ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
    rfl
  simp_rw [e] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re] at h2
  exact ⟨tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp h2) h, h2⟩

/-- The lower sum is not zero. -/
theorem eta_pos {a : ℝ} (h0 : 0 < a) (ha : a ≠ 1) : 0 < (eta a).re := by
  have h2 : (2 : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine lt_of_lt_of_le (show 0 < 1 - (2 : ℝ) ^ (-a) by linarith)
    (ge_of_tendsto (tendsto_abel_real ha).2 ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  let f : ℕ → ℝ := fun k ↦ (-1) ^ k * ((k : ℝ) + 1) ^ (-a) * x ^ k
  have hs : Summable f := by
    have h := summable_term 0 (a : ℂ) hx.1 hx.2
    refine (Complex.reCLM.summable h).congr fun k ↦ ?_
    rw [← Complex.ofReal_re (f k)]
    simp only [term, D, f]
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
    rfl
  have he : Summable fun k ↦ f (2 * k) := hs.comp_injective fun a b h ↦ by simpa using h
  have ho : Summable fun k ↦ f (2 * k + 1) := hs.comp_injective fun a b h ↦ by simpa using h
  have hpair (k : ℕ) : 0 ≤ f (2 * k) + f (2 * k + 1) := by
    have h3 : ((2 * k : ℕ) + 1 + 1 : ℝ) ^ (-a) ≤ ((2 * k : ℕ) + 1 : ℝ) ^ (-a) :=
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
  have h6 : (2 : ℝ) ^ (-a) * x ≤ 2 ^ (-a) := mul_le_of_le_one_right (by positivity) hx.2.le
  simp only [f]
  norm_num
  linarith

/-- **§§ 14–16**: Euler's conjecture, for every positive number `n ≠ 1`, whole or not. -/
@[euler "E352, 98, 99, 100, 101"]
theorem conjecture_real {n : ℝ} (h0 : 0 < n) (h1 : n ≠ 1) : ∃ L M : ℝ,
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ (n - 1) * x ^ k) (𝓝[<] 1) (𝓝 L) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ (-n) * x ^ k) (𝓝[<] 1) (𝓝 M) ∧
    L / M = -(Real.Gamma n * (2 ^ n - 1)) / ((2 ^ (n - 1) - 1) * Real.pi ^ n) *
      Real.cos (n * Real.pi / 2) := by
  obtain ⟨e1, l1⟩ := tendsto_abel_real (a := 1 - n) fun h ↦ h0.ne' (by linarith)
  obtain ⟨e2, l2⟩ := tendsto_abel_real h1
  have hM := eta_pos h0 h1
  simp only [neg_sub] at l1
  refine ⟨_, _, l1, l2, ?_⟩
  have hf := functional_equation (s := (n : ℂ))
    (fun k h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    (by exact_mod_cast h1)
  rw [← e2, show (1 : ℂ) - n = ((1 - n : ℝ) : ℂ) by push_cast; rfl, ← e1] at hf
  have hf' : (eta (1 - n : ℝ)).re * ((2 ^ (n - 1) - 1) * Real.pi ^ n) =
      -(Real.Gamma n * (2 ^ n - 1)) * Real.cos (n * Real.pi / 2) * (eta n).re := by
    apply Complex.ofReal_injective
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ 2 by norm_num),
      Complex.ofReal_cpow Real.pi_pos.le, Complex.Gamma_ofReal]
    push_cast [Complex.Gamma_ofReal] at hf
    exact hf
  have h3 : (2 : ℝ) ^ (n - 1) - 1 ≠ 0 := by
    intro h
    have h4 : (2 : ℝ) ^ (n - 1) = 2 ^ (0 : ℝ) := by rw [Real.rpow_zero]; linarith
    have h5 := (Real.rpow_right_inj two_pos (by norm_num)).1 h4
    exact h1 (by linarith)
  have hp : Real.pi ^ n ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos n).ne'
  rw [div_eq_iff hM.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h3 hp)]
  exact hf'

/-- **§ 15, p. 99**: `1 − √2 + √3 − √4 + …` to `1 − 1/(2√2) + 1/(3√3) − …` is as `3 + √2` to
`2π√2`. -/
@[euler "E352, 99"]
theorem section_15 : ∃ L M : ℝ,
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * √((k : ℝ) + 1) * x ^ k) (𝓝[<] 1) (𝓝 L) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * x ^ k) (𝓝[<] 1)
      (𝓝 M) ∧ L / M = (3 + √2) / (2 * Real.pi * √2) := by
  obtain ⟨L, M, h1, h2, h3⟩ := conjecture_real (n := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨L, M, ?_, h2, ?_⟩
  · simpa only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] using h1
  · have hg : Real.Gamma (3 / 2) = √Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hc : Real.cos (3 / 2 * Real.pi / 2) = -(√2 / 2) := by
      rw [show 3 / 2 * Real.pi / 2 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    have h4 (a : ℝ) (ha : 0 < a) : a ^ (3 / 2 : ℝ) = a * √a := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [h3, hg, hc, h4 2 two_pos, h4 _ Real.pi_pos, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    have h5 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt two_pos.le
    have h6 : √2 - 1 ≠ 0 := by
      have : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
      linarith
    have h7 := Real.sqrt_pos.2 Real.pi_pos
    have := Real.pi_pos
    field_simp
    linear_combination (2 * √2 - 3) * h5

/-- **§ 11, p. 95**: the case `n = 1`. -/
@[euler "E352, 95"]
theorem section_11 :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ 0 * x ^ k) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k / ((k : ℝ) + 1) * x ^ k) (𝓝[<] 1)
      (𝓝 (Real.log 2)) ∧
    Tendsto (fun n : ℝ ↦ -(Real.Gamma n * (2 ^ n - 1)) / ((2 ^ (n - 1) - 1) * Real.pi ^ n) *
      Real.cos (n * Real.pi / 2)) (𝓝[≠] 1) (𝓝 (1 / 2 / Real.log 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := tendsto_abel 0
    have h1 : ((e 0 : ℚ) : ℝ) = 1 / 2 := by norm_num [e]
    rwa [h1] at h
  · have h : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[<] 1) (𝓝 (Real.log (1 + 1) / 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      exact ((continuousAt_const.add continuousAt_id).log (by norm_num)).div continuousAt_id
        one_ne_zero
    rw [one_add_one_eq_two, div_one] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have h2 := Real.hasSum_pow_div_log_of_abs_lt_one (x := -x)
      (by rw [abs_neg, abs_of_pos hx.1]; exact hx.2)
    have h3 := (h2.mul_left (-x⁻¹)).tsum_eq
    rw [sub_neg_eq_add] at h3
    have hx0 := hx.1.ne'
    rw [show Real.log (1 + x) / x = -x⁻¹ * -Real.log (1 + x) by field_simp, ← h3]
    refine tsum_congr fun k ↦ ?_
    rw [neg_pow x, pow_succ, pow_succ]
    field_simp
  · have hc : HasDerivAt (fun n : ℝ ↦ Real.cos (n * Real.pi / 2)) (-(Real.pi / 2)) 1 := by
      have h := ((((hasDerivAt_id (1 : ℝ)).mul_const Real.pi).div_const 2).cos)
      refine h.congr_deriv ?_
      simp
    have hd : HasDerivAt (fun n : ℝ ↦ (2 : ℝ) ^ (n - 1) - 1) (Real.log 2) 1 := by
      have h := (((hasDerivAt_id (1 : ℝ)).sub_const 1).const_rpow two_pos).sub_const 1
      refine h.congr_deriv ?_
      simp
    have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hq := (hasDerivAt_iff_tendsto_slope.1 hc).div (hasDerivAt_iff_tendsto_slope.1 hd) hl
    have hg : Tendsto (fun n : ℝ ↦ -(Real.Gamma n * (2 ^ n - 1)) / Real.pi ^ n) (𝓝[≠] 1)
        (𝓝 (-(Real.Gamma 1 * (2 ^ (1 : ℝ) - 1)) / Real.pi ^ (1 : ℝ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      have g1 : ContinuousAt Real.Gamma 1 :=
        (Real.differentiableAt_Gamma fun m ↦ by linarith [m.cast_nonneg (α := ℝ)]).continuousAt
      have g2 : ContinuousAt (fun n : ℝ ↦ (2 : ℝ) ^ n) 1 :=
        Real.continuousAt_const_rpow two_ne_zero
      have g3 : ContinuousAt (fun n : ℝ ↦ Real.pi ^ n) 1 :=
        Real.continuousAt_const_rpow Real.pi_ne_zero
      exact ((g1.mul (g2.sub continuousAt_const)).neg).div g3 (by simp [Real.pi_ne_zero])
    have hh := hg.mul hq
    have hv : -(Real.Gamma 1 * ((2 : ℝ) ^ (1 : ℝ) - 1)) / Real.pi ^ (1 : ℝ) *
        (-(Real.pi / 2) / Real.log 2) = 1 / 2 / Real.log 2 := by
      have := Real.pi_ne_zero
      rw [Real.Gamma_one, Real.rpow_one, Real.rpow_one]
      field_simp
      ring
    rw [hv] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with n hn
    have hn' : n - 1 ≠ 0 := sub_ne_zero.2 hn
    simp only [Pi.div_apply, slope_def_field, sub_self, Real.rpow_zero, one_mul,
      Real.cos_pi_div_two, sub_zero]
    rw [div_div_div_cancel_right₀ hn', div_mul_div_comm, div_mul_eq_mul_div, mul_comm (Real.pi ^ n)]

end Euler.E352
