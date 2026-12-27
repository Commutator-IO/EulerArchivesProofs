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
# Euler, E342: when is `x = a` a particular integral? (§§ 547–552, pp. 394–397)

Leonhard Euler, « Institutionum calculi integralis volumen primum », Petropoli 1768.

**What the pages state.** Let `dy = dx/Q` with `Q = 0` for `x = a`. Then `x = a` satisfies the
equation; Euler calls it a particular integral when `∫ dx/Q` is infinite for `x = a`, so that
`x = a` comes from the complete integral with an infinite constant. For `Q = (a - x)ⁿR` he finds
the rule: `x = a` is a particular integral if `dQ/dx` is finite or zero there, and is not one if
`dQ/dx` is infinite (§§ 549–551). § 552 adds that the same rule holds for transcendental
functions, « since they are equivalent to such powers ».

**What this file proves.** The first half is true for every `Q` that has a derivative on the left
at `a` (`particular_of_deriv`). The second half is false for transcendental functions: for
`Q = (a - x) log (1/(a - x))` the derivative is infinite at `a` (`deriv_infinite`), and yet every
solution becomes infinite there (`particular`), so that `x = a` is a particular integral.
`rule_fails` puts the two together.

**A slip.** P. 53: for `n` odd one logarithm is counted twice (`page_53`).


**Four later places.** On p. 108 (§§ 168–170) two integrals are said to agree because both vanish
at `x = 1`; they differ by `π/2·√−1` (`page_108`). On p. 141 (§ 228) the constant that makes
`∫ dz/log z` vanish at `z = 0` is called infinite; it is finite (`page_141`). On p. 171 (§ 269) a
series is summed for every `α`; it always diverges (`page_171`). On p. 225 (§ 326) a sum of
fractions for `π/4` has one too many (`page_225`). For `page_108` the value
`√−1·arcsin(1/x)` of the series is that of § 170 and is not proved here, and the value `0,5772…` of
the constant of p. 141 is not proved either.

**Limits.** `Q` is taken positive on the left of `a`, and as a function of `x` alone. The power
rule itself is right (`power_rule`), `R` tending to a positive number. I have not seen the notes of
the Opera Omnia (I.11) on this work.
-/

namespace Euler.E342

open Real Set Filter Topology

/-- A function that grows at least as fast as one that becomes infinite at `a` does so too. -/
theorem infinite_of_le {y f Y F : ℝ → ℝ} {a b : ℝ} (hb : b < a)
    (hy : ∀ x ∈ Ioo b a, HasDerivAt y (f x) x) (hY : ∀ x ∈ Ioo b a, HasDerivAt Y (F x) x)
    (hF : ∀ x ∈ Ioo b a, F x ≤ f x) (h : Tendsto Y (𝓝[<] a) atTop) :
    Tendsto y (𝓝[<] a) atTop := by
  have hd : ∀ x ∈ Ioo b a, HasDerivAt (fun x => y x - Y x) (f x - F x) x :=
    fun x hx => (hy x hx).sub (hY x hx)
  have hm : MonotoneOn (fun x => y x - Y x) (Ioo b a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo b a)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(hd x hx).deriv]
      exact sub_nonneg.2 (hF x hx)
  obtain ⟨c, hc⟩ := exists_between hb
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (y c - Y c) h)
  filter_upwards [Ioo_mem_nhdsLT hc.2] with x hx
  have := hm ⟨hc.1, hc.2⟩ ⟨hc.1.trans hx.1, hx.2⟩ hx.1.le
  simp only at this
  linarith

/-- `log (a - x)` becomes negatively infinite when `x` comes to `a` from the left. -/
theorem log_sub (a : ℝ) : Tendsto (fun x => log (a - x)) (𝓝[<] a) atBot := by
  apply tendsto_log_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun x : ℝ => a - x) (𝓝 a) (𝓝 (a - a)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.2 (mem_Iio.1 hx)

theorem hasDerivAt_log_sub {a x : ℝ} (hx : x < a) :
    HasDerivAt (fun x => log (a - x)) (-(1 / (a - x))) x := by
  have h := ((hasDerivAt_id x).const_sub a).log (sub_pos.2 hx).ne'
  exact h.congr_deriv (by simp [neg_div])

/-- **§ 550, right for all functions**: if `Q` vanishes at `a` and has a derivative there, every
solution of `dy = dx/Q` becomes infinite at `a`, and `x = a` is a particular integral. -/
@[euler "E342, 396"]
theorem particular_of_deriv {Q y : ℝ → ℝ} {a b m : ℝ} (hb : b < a) (h0 : Q a = 0)
    (hQ : HasDerivWithinAt Q m (Iio a) a) (hpos : ∀ x ∈ Ioo b a, 0 < Q x)
    (hy : ∀ x ∈ Ioo b a, HasDerivAt y (1 / Q x) x) : Tendsto y (𝓝[<] a) atTop := by
  set K : ℝ := |m| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hQ
  have hm : -K < m := by have := neg_abs_le m; linarith
  obtain ⟨c, hc, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hb).1
    (inter_mem (hs.eventually (lt_mem_nhds hm)) (Ioo_mem_nhdsLT hb))
  have hle : ∀ x ∈ Ioo c a, Q x ≤ K * (a - x) := by
    intro x hx
    have h1 : -K < slope Q a x := (hsub hx).1
    rw [slope_def_field, h0, sub_zero, lt_div_iff_of_neg (sub_neg.2 hx.2)] at h1
    linarith
  refine infinite_of_le (Y := fun x => K⁻¹ * -log (a - x)) (F := fun x => K⁻¹ * (1 / (a - x)))
    hc (fun x hx => hy x (hsub hx).2) ?_ ?_ ?_
  · intro x hx
    simpa using ((hasDerivAt_log_sub hx.2).neg).const_mul K⁻¹
  · intro x hx
    have : K⁻¹ * (1 / (a - x)) = 1 / (K * (a - x)) := by
      rw [one_div, one_div, mul_inv]
    rw [this]
    exact one_div_le_one_div_of_le (hpos x (hsub hx).2) (hle x hx)
  · exact (tendsto_neg_atBot_atTop.comp (log_sub a)).const_mul_atTop (inv_pos.2 hK0)

/-- A transcendental function that vanishes at `a`: `(a - x) log (1/(a - x))`. -/
noncomputable def Q (a x : ℝ) : ℝ := (a - x) * log (1 / (a - x))

theorem Q_eq (a x : ℝ) : Q a x = (a - x) * -log (a - x) := by
  rw [Q, one_div, log_inv]

theorem Q_zero (a : ℝ) : Q a a = 0 := by simp [Q]

theorem Q_pos {a x : ℝ} (hx : x ∈ Ioo (a - 1) a) : 0 < Q a x := by
  rw [Q_eq]
  have h1 : 0 < a - x := sub_pos.2 hx.2
  have h2 : a - x < 1 := by linarith [hx.1]
  exact mul_pos h1 (neg_pos.2 (log_neg h1 h2))

/-- `Q` vanishes at `a` also as a limit. -/
theorem Q_tendsto (a : ℝ) : Tendsto (Q a) (𝓝 a) (𝓝 0) := by
  have h : Continuous fun x : ℝ => -((a - x) * log (a - x)) :=
    (continuous_mul_log.comp (continuous_const.sub continuous_id)).neg
  have := h.tendsto a
  simp only [sub_self, zero_mul, neg_zero] at this
  exact this.congr fun x => by rw [Q_eq]; ring

theorem hasDerivAt_Q {a x : ℝ} (hx : x < a) : HasDerivAt (Q a) (1 + log (a - x)) x := by
  have h := ((hasDerivAt_id x).const_sub a).mul (hasDerivAt_log_sub hx).neg
  have hne : a - x ≠ 0 := (sub_pos.2 hx).ne'
  refine (h.congr_of_eventuallyEq (.of_forall fun x => Q_eq a x)).congr_deriv ?_
  simp only [id, Pi.neg_apply]
  field_simp
  ring

/-- `dQ/dx` is infinite for `x = a`: by Euler's rule `x = a` would not be a particular integral. -/
theorem deriv_infinite (a : ℝ) : Tendsto (deriv (Q a)) (𝓝[<] a) atBot := by
  refine (tendsto_atBot_add_const_left _ 1 (log_sub a)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hasDerivAt_Q hx).deriv.symm

/-- Yet every solution of `dy = dx/Q` becomes infinite at `a`. -/
theorem particular {a b : ℝ} {y : ℝ → ℝ} (hb : b < a)
    (hy : ∀ x ∈ Ioo b a, HasDerivAt y (1 / Q a x) x) : Tendsto y (𝓝[<] a) atTop := by
  have hc : max b (a - 1) < a := max_lt hb (by linarith)
  refine infinite_of_le (Y := fun x => log (-log (a - x))) (F := fun x => 1 / Q a x) hc
    (fun x hx => hy x ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩) ?_ (fun _ _ => le_rfl) ?_
  · intro x hx
    have h1 : 0 < a - x := sub_pos.2 hx.2
    have h2 : a - x < 1 := by linarith [(le_max_right b (a - 1)).trans_lt hx.1]
    have h3 : 0 < -log (a - x) := neg_pos.2 (log_neg h1 h2)
    have h := (hasDerivAt_log_sub hx.2).neg.log h3.ne'
    refine h.congr_deriv ?_
    rw [Q_eq, neg_neg, div_div, Pi.neg_apply]
  · exact tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp (log_sub a))

/-- **§ 552 is false**: Euler's rule, that `x = a` is not a particular integral when `dQ/dx` is
infinite, fails for a transcendental function. There is a `Q`, positive on the left of `a` and
zero at `a`, whose derivative is infinite there, and all of whose solutions become infinite. -/
@[euler "E342, 397"]
theorem rule_fails (a : ℝ) : ∃ Q : ℝ → ℝ, Q a = 0 ∧ Tendsto Q (𝓝 a) (𝓝 0) ∧
    (∀ x ∈ Ioo (a - 1) a, 0 < Q x) ∧ Tendsto (deriv Q) (𝓝[<] a) atBot ∧
    ∀ y : ℝ → ℝ, (∀ x ∈ Ioo (a - 1) a, HasDerivAt y (1 / Q x) x) →
      Tendsto y (𝓝[<] a) atTop :=
  ⟨Q a, Q_zero a, Q_tendsto a, fun _ hx => Q_pos hx, deriv_infinite a,
    fun _ hy => particular (by linarith) hy⟩

/-- **p. 53, § 83**: `n = 3`, `m = 1`. The integral of `(1 − x)dx/(1 + x³)` has the member
`⅔ log (1 + x)`; the rule gives `4/3` of the logarithm. -/
@[euler "E342, 53"]
theorem page_53 {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun s ↦ 2 / 3 * log (1 + s) - 1 / 3 * log (s ^ 2 - s + 1))
      ((1 - x) / (1 + x ^ 3)) x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : x ^ 2 - x + 1 ≠ 0 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have d1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 x := (hasDerivAt_id' x).const_add 1
  have d2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s + 1) (2 * x - 1) x := by
    refine (((hasDerivAt_pow 2 x).sub (hasDerivAt_id' x)).add_const 1).congr_deriv ?_
    norm_num
  refine (((d1.log h1).const_mul _).sub ((d2.log h2).const_mul _)).congr_deriv ?_
  rw [show 1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) by ring]
  obtain ⟨D, hD⟩ : ∃ D, D = x ^ 2 - x + 1 := ⟨_, rfl⟩
  rw [← hD] at h2 ⊢
  field_simp
  rw [hD]
  ring

/-! ### Later places of the volume -/

/-- **§§ 168–170, p. 108**: for `x > 1` the logarithm of `(1 − √(1 − xx))/x`, with `√−1√(xx − 1)`
for the root, is not `√−1·arcsin(1/x)`, the value of the series by § 170, but less by `π/2·√−1`. -/
@[euler "E342, 108"]
theorem page_108 {x : ℝ} (hx : 1 < x) :
    Complex.log ((1 - Complex.I * √(x ^ 2 - 1)) / x) =
      Complex.I * arcsin (1 / x) - π / 2 * Complex.I := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < 1 / x := by positivity
  have h2 : 1 / x < 1 := by rw [div_lt_one h0]; exact hx
  have hs : √(1 - (1 / x) ^ 2) = √(x ^ 2 - 1) / x := by
    rw [show 1 - (1 / x) ^ 2 = (x ^ 2 - 1) / x ^ 2 by field_simp, sqrt_div (by nlinarith),
      sqrt_sq h0.le]
  have e : (1 - Complex.I * √(x ^ 2 - 1)) / x =
      Complex.exp (((-arccos (1 / x) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
      cos_arccos (by linarith) h2.le, sin_arccos, hs]
    push_cast
    ring
  have p1 := arccos_nonneg (1 / x)
  have p2 : arccos (1 / x) < π := lt_of_le_of_ne (arccos_le_pi _) fun h ↦ by
    have := arccos_eq_pi.1 h
    linarith
  rw [e, Complex.log_exp (by simpa using p2) (by simpa using (neg_nonpos.2 p1).trans pi_pos.le),
    arccos]
  push_cast
  ring

/-- **§ 228, p. 141**: every integral of `dz/log z` has a finite limit at `z = 0`, so that the
constant which makes it vanish there is finite. -/
@[euler "E342, 141"]
theorem page_141 {F : ℝ → ℝ} (hF : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt F (1 / log z) z) :
    ∃ C, Tendsto F (𝓝[>] 0) (𝓝 C) := by
  have hl : log 2 = -log (1 / 2) := by rw [one_div, log_inv, neg_neg]
  have hb : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), log z < -(1 / 2) := fun z hz ↦ by
    have h1 := log_lt_log hz.1 hz.2
    have h2 := log_two_gt_d9
    linarith
  have hd : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt F (1 / log z) z := fun z hz ↦
    hF z ⟨hz.1, hz.2.trans (by norm_num)⟩
  have h1 : AntitoneOn F (Ioo 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro z hz
      rw [(hd z hz).deriv]
      exact div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith [hb z hz])
  have h2 : MonotoneOn (fun z ↦ F z + 2 * z) (Ioo 0 (1 / 2)) := by
    have d : ∀ z ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun z ↦ F z + 2 * z) (1 / log z + 2) z :=
      fun z hz ↦ ((hd z hz).add ((hasDerivAt_id' z).const_mul 2)).congr_deriv (by ring)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun z hz ↦ (d z hz).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun z hz ↦ (d z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro z hz
      rw [(d z hz).deriv]
      have h3 := hb z hz
      have h4 : -2 ≤ 1 / log z := by
        rw [le_div_iff_of_neg (by linarith)]
        linarith
      linarith
  refine ⟨_, h1.tendsto_nhdsWithin_Ioo_right (by norm_num) ⟨F (1 / 4) + 1 / 2, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  have m : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num
  rcases le_total z (1 / 4) with h | h
  · have := h2 hz m h
    simp only at this
    linarith [hz.1]
  · linarith [h1 m hz h]

/-- **§ 326, p. 225**: four times the sum of the fractions, the last of which, `1/(128·256)`, should
be `0`. Without it the sum is much nearer to `π`. -/
@[euler "E342, 225"]
theorem page_225 : ∃ s : ℚ, s = 1 / 4 + 4 / 17 + 4 / 20 + 4 / 25 + 1 / 8 - 1 / 8 - 1 / 16 +
      1 / 128 - 4 / 3 * (1 / 256 + 13 / 17 ^ 3 + 4 / 20 ^ 3 - 11 / 25 ^ 3 - 32 / 32 ^ 3) +
      1 / 384 - 1 / 1536 ∧
    |4 * (s : ℝ) - π| < 0.00001 ∧ 0.0001 < 4 * ((s : ℝ) + 1 / (128 * 256)) - π := by
  refine ⟨_, rfl, ?_, ?_⟩
  · have h1 := pi_gt_d6
    have h2 := pi_lt_d6
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  · have h2 := pi_lt_d6
    push_cast
    linarith

/-- The terms of the series of § 269: `1`, `1·2/(αα + 4)`, `1·2·3·4/((αα + 4)(αα + 16))`, …. -/
noncomputable def term269 (α : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1) * (2 * j + 2) / (α ^ 2 + (2 * j + 2) ^ 2)

/-- **§ 269, p. 171**: this series is divergent for every `α`. -/
@[euler "E342, 171"]
theorem page_171 (α : ℝ) : ¬ Summable (term269 α) := by
  have pos : ∀ k, 0 < term269 α k := fun k ↦ Finset.prod_pos fun j _ ↦ by positivity
  have step : ∀ k, term269 α (k + 1) =
      term269 α k * ((2 * (k : ℝ) + 1) * (2 * k + 2) / (α ^ 2 + (2 * k + 2) ^ 2)) := fun k ↦
    Finset.prod_range_succ _ _
  obtain ⟨N, hN⟩ := exists_nat_ge (α ^ 2 + 1)
  have hN0 : (0 : ℝ) < N := by nlinarith [sq_nonneg α]
  have mono : ∀ k, N ≤ k → N * term269 α N ≤ k * term269 α k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      refine ih.trans ?_
      have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
      have p := pos k
      rw [step]
      have : (k : ℝ) ≤ (k + 1) * ((2 * (k : ℝ) + 1) * (2 * k + 2) / (α ^ 2 + (2 * k + 2) ^ 2)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by positivity)
          (show 0 ≤ (k : ℝ) - α ^ 2 by linarith)]
      push_cast
      nlinarith
  intro h
  have c : 0 < N * term269 α N := mul_pos hN0 (pos N)
  refine not_summable_one_div_natCast ((summable_nat_add_iff N).1 ?_)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (((summable_nat_add_iff N).2 h).div_const (N * term269 α N))
  have hk : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by push_cast; positivity
  rw [div_le_div_iff₀ hk c, one_mul, mul_comm (term269 α (k + N))]
  exact mono (k + N) (by omega)

/-- **§§ 549–551**: Euler's rule for `Q = (a − x)ⁿR`. The solution becomes infinite at `a` for
`n ≥ 1`, and has a finite value there for `n < 1`. -/
@[euler "E342, 395, 396"]
theorem power_rule {R y : ℝ → ℝ} {a b n r : ℝ} (hb : b < a) (hr : 0 < r)
    (hR : Tendsto R (𝓝[<] a) (𝓝 r))
    (hy : ∀ x ∈ Ioo b a, HasDerivAt y (1 / ((a - x) ^ n * R x)) x) :
    (1 ≤ n → Tendsto y (𝓝[<] a) atTop) ∧ (n < 1 → ∃ c, Tendsto y (𝓝[<] a) (𝓝 c)) := by
  obtain ⟨c, hc, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hb).1
    (inter_mem (inter_mem (hR.eventually (gt_mem_nhds (show r < 2 * r by linarith)))
      (hR.eventually (lt_mem_nhds (show r / 2 < r by linarith))))
      (inter_mem (Ioo_mem_nhdsLT hb) (Ioo_mem_nhdsLT (show a - 1 < a by linarith))))
  have hc : c < a := hc
  have p (x : ℝ) (hx : x ∈ Ioo c a) : 0 < a - x ∧ a - x < 1 ∧ R x < 2 * r ∧ r / 2 < R x := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsub hx
    exact ⟨by linarith [hx.2], by linarith [h4.1], h1, h2⟩
  have hyc (x : ℝ) (hx : x ∈ Ioo c a) := hy x (hsub hx).2.1
  constructor
  · intro hn
    refine infinite_of_le (Y := fun x ↦ -(1 / (2 * r)) * log (a - x))
      (F := fun x ↦ 1 / (2 * r) * (1 / (a - x))) hc hyc (fun x hx ↦
        ((hasDerivAt_log_sub hx.2).const_mul _).congr_deriv (by ring)) (fun x hx ↦ ?_)
      ((log_sub a).const_mul_atBot_of_neg (by rw [neg_neg_iff_pos]; positivity))
    obtain ⟨h1, h2, h3, h4⟩ := p x hx
    have h5 : (a - x) ^ n ≤ a - x := by
      simpa using rpow_le_rpow_of_exponent_ge h1 h2.le hn
    rw [div_mul_div_comm, one_mul, mul_comm (2 * r)]
    exact one_div_le_one_div_of_le (mul_pos (rpow_pos_of_pos h1 n) (by linarith))
      (mul_le_mul h5 h3.le (by linarith) h1.le)
  · intro hn
    have hn1 : 0 < 1 - n := by linarith
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, Y = fun x ↦ -(2 / r / (1 - n)) * (a - x) ^ (1 - n) := ⟨_, rfl⟩
    have dY (x : ℝ) (hx : x ∈ Ioo c a) : HasDerivAt Y (2 / r * (a - x) ^ (-n)) x := by
      rw [hY]
      have h1 := (((hasDerivAt_id' x).const_sub a).rpow_const (p := 1 - n)
        (.inl (p x hx).1.ne')).const_mul (-(2 / r / (1 - n)))
      refine h1.congr_deriv ?_
      rw [show 1 - n - 1 = -n by ring]
      field_simp
    have m1 : MonotoneOn y (Ioo c a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
        (fun x hx ↦ (hyc x hx).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioo]
      · exact fun x hx ↦ (hyc x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨h1, h2, h3, h4⟩ := p x hx
        rw [(hyc x hx).deriv]
        have := rpow_pos_of_pos h1 n
        have : 0 < R x := by linarith
        positivity
    have m2 : MonotoneOn (fun x ↦ Y x - y x) (Ioo c a) := by
      have d (x : ℝ) (hx : x ∈ Ioo c a) := (dY x hx).fun_sub (hyc x hx)
      refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
        (fun x hx ↦ (d x hx).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioo]
      · exact fun x hx ↦ (d x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨h1, h2, h3, h4⟩ := p x hx
        rw [(d x hx).deriv, rpow_neg h1.le, sub_nonneg]
        have h5 := rpow_pos_of_pos h1 n
        have h6 : 0 < R x := by linarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hr]
        field_simp
        linarith
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 hc
    refine ⟨_, m1.tendsto_nhdsWithin_Ioo_left ⟨m, hm⟩ ⟨max (y m) (y m - Y m), ?_⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x m with h | h
    · exact (m1 hx hm h).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h1 := m2 hm hx h
      have h2 : Y x ≤ 0 := by
        rw [hY]
        have := rpow_pos_of_pos (p x hx).1 (1 - n)
        have : 0 < 2 / r / (1 - n) := by positivity
        simp only
        nlinarith
      simp only at h1
      linarith

end Euler.E342
