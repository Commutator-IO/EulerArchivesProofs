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
# Euler, E464: an integral found through its parameter (§§ 20–24), and the signs of six (§ 55)

Leonhard Euler, « Nova methodus quantitates integrales determinandi », Novi Commentarii academiae
scientiarum Petropolitanae 19 (1775), pp. 66–102.

**What the pages state.** From `z = 0` to `z = 1`, with `D = 1 − 2z cos u + zz`, the integrals of
`−(cos u − z)/D`, `(sin u/D) lz`, `−((cos u − z)/D)(lz)²/2`, `(sin u/D)(lz)³/6` and so on are
`−l 2 sin(u/2)`, `sin u + sin 2u/2² + sin 3u/3² + ⋯`, `cos u + cos 2u/2³ + cos 3u/3³ + ⋯`, and so
on. Before that (§§ 20–24, pp. 77–80), `∫ zᵘ dz = 1/(u + 1)` is integrated for `u` from `n` to `m`,
which gives `∫ (zᵐ − zⁿ)/lz dz = l (m + 1)/(n + 1)`; a second integration gives, among others,
`∫ (z − 1)²/(lz)² dz = l 27/16`.

**What this file proves.** §§ 21–22 for all real `m, n ≥ 0` (`section_22`), the first example, equal
to `l 2` (`example_log_two`), and the first of § 24 (`section_24`), by Euler's exchange of the two
integrations. § 55: all six signs are wrong. The right values are proved for every power of
the logarithm (`cos_zero`, `section_55_sin`, `section_55_cos`). As printed, the first is false
unless `2 sin(u/2) = 1` (`printed_zero`), those with `sin u` are false for every `u` between `0`
and `π` (`printed_sin`), and those with `cos u − z` are false for `u = π` (`printed_cos`).

**Already known.** Euler's own table on p. 91 has the right signs.
-/

namespace Euler.E464

open Real MeasureTheory intervalIntegral Filter Topology

theorem tendsto_pow_mul_log (k m : ℕ) :
    Tendsto (fun z : ℝ ↦ z ^ (k + 1) * (-log z) ^ (m + 1)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := (k + 1) / (m + 1)) (by positivity)).neg.pow
    (m + 1)
  rw [neg_zero, zero_pow (Nat.succ_ne_zero m)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz : 0 < z := hz
  have e : (z ^ (((k : ℝ) + 1) / (m + 1))) ^ (m + 1) = z ^ (k + 1) := by
    rw [← rpow_natCast, ← rpow_mul hz.le, ← rpow_natCast z]
    congr 1
    push_cast
    field_simp
  rw [← e, ← neg_mul, mul_pow, mul_comm]

/-- A primitive of `z^k (−lz)^m`. -/
theorem primitive (k m : ℕ) : ∃ G : ℝ → ℝ, ContinuousOn G (Set.Icc 0 1) ∧
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (z ^ k * (-log z) ^ m) z) ∧ G 0 = 0 ∧
      G 1 = m.factorial / (k + 1) ^ (m + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  induction m with
  | zero =>
    refine ⟨fun z ↦ z ^ (k + 1) / (k + 1), by fun_prop, fun z _ ↦ ?_, by simp, by simp⟩
    refine ((hasDerivAt_pow (k + 1) z).div_const _).congr_deriv ?_
    push_cast
    field_simp
  | succ m ih =>
    obtain ⟨G, hc, hd, h0, h1⟩ := ih
    refine ⟨fun z ↦ (z ^ (k + 1) * (-log z) ^ (m + 1) + (m + 1) * G z) / (k + 1), ?_,
      fun z hz ↦ ?_, by simp [h0], ?_⟩
    · refine ContinuousOn.div_const (ContinuousOn.add (fun z hz ↦ ?_)
        (continuousOn_const.mul hc)) _
      rcases hz.1.eq_or_lt with rfl | hz0
      · have h : ContinuousWithinAt (fun z : ℝ ↦ z ^ (k + 1) * (-log z) ^ (m + 1))
            (Set.Ioi 0) 0 := by
          rw [ContinuousWithinAt]
          simpa using tendsto_pow_mul_log k m
        exact (continuousWithinAt_Ioi_iff_Ici.1 h).mono Set.Icc_subset_Ici_self
      · have := hz0.ne'
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    · have hz0 := hz.1.ne'
      refine ((((hasDerivAt_pow (k + 1) z).mul ((hasDerivAt_log hz0).neg.pow (m + 1))).add
        ((hd z hz).const_mul ((m : ℝ) + 1))).div_const ((k : ℝ) + 1)).congr_deriv ?_
      simp only [Pi.neg_apply, Pi.pow_apply, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    · simp only [one_pow, log_one, neg_zero, h1, Nat.factorial_succ]
      rw [zero_pow (Nat.succ_ne_zero m)]
      push_cast
      field_simp
      ring

theorem integrable_moment (k m : ℕ) :
    IntervalIntegrable (fun z : ℝ ↦ z ^ k * (-log z) ^ m) volume 0 1 := by
  obtain ⟨G, hc, hd, -, -⟩ := primitive k m
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine integrableOn_deriv_of_nonneg hc hd fun z hz ↦ ?_
  have h1 := log_nonpos hz.1.le hz.2.le
  have h2 := hz.1
  have : 0 ≤ -log z := by linarith
  positivity

/-- The integral of `z^k (−lz)^m` from `0` to `1`. -/
theorem moment (k m : ℕ) :
    ∫ z in (0 : ℝ)..1, z ^ k * (-log z) ^ m = m.factorial / (k + 1) ^ (m + 1) := by
  obtain ⟨G, hc, hd, h0, h1⟩ := primitive k m
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd (integrable_moment k m), h0, h1,
    sub_zero]

/-- A power series multiplied by `(−lz)^m/m!` is integrated term by term from `0` to `1`. -/
theorem sum_moments {c : ℕ → ℝ} {e : ℕ → ℕ} {G : ℝ → ℝ} (m : ℕ) (hc : ∀ k, |c k| ≤ 1)
    (hs : Summable fun k ↦ 1 / ((e k : ℝ) + 1) ^ (m + 1))
    (hG : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun k ↦ c k * z ^ e k) (G z)) :
    HasSum (fun k ↦ c k / ((e k : ℝ) + 1) ^ (m + 1))
      (∫ z in (0 : ℝ)..1, G z * ((-log z) ^ m / m.factorial)) := by
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  let F (k : ℕ) (z : ℝ) : ℝ := c k / m.factorial * (z ^ e k * (-log z) ^ m)
  have hi (k : ℕ) : ∫ z in Set.Ioo (0 : ℝ) 1, F k z = c k / ((e k : ℝ) + 1) ^ (m + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, moment]
    field_simp
  have hn (k : ℕ) : ∫ z in Set.Ioo (0 : ℝ) 1, ‖F k z‖ = |c k| / ((e k : ℝ) + 1) ^ (m + 1) := by
    have : ∫ z in Set.Ioo (0 : ℝ) 1, ‖F k z‖ =
        ∫ z in Set.Ioo (0 : ℝ) 1, |c k| / m.factorial * (z ^ e k * (-log z) ^ m) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      have h1 := log_nonpos hz.1.le hz.2.le
      have h2 := hz.1
      have h3 : 0 ≤ -log z := by linarith
      simp only [F]
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ z ^ e k * (-log z) ^ m), norm_div,
        Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ m.factorial)]
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, moment]
    field_simp
  have key := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (F := F) (fun k ↦ ?_) ?_
  · simp_rw [hi] at key
    convert key using 1
    rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    refine (((hG z hz).mul_right ((-log z) ^ m / m.factorial)).congr_fun fun k ↦ ?_).tsum_eq.symm
    simp only [F]
    ring
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (integrable_moment (e k) m)).const_mul _
  · simp_rw [hn]
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hs
    exact div_le_div_of_nonneg_right (hc k) (by positivity)

theorem summable_succ {m : ℕ} (hm : 1 ≤ m) :
    Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (m + 1) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < m + 1))
  exact_mod_cast h

/-- The denominator `1 − 2z cos u + zz`. -/
theorem den_pos {u z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - 2 * z * cos u + z ^ 2 := by
  nlinarith [cos_le_one u, hz.1, hz.2, mul_nonneg hz.1.le (sub_nonneg.2 (cos_le_one u)),
    mul_pos (sub_pos.2 hz.2) (sub_pos.2 hz.2)]

/-- The two series of § 39, from the geometric one. -/
theorem geometric (u : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ sin ((k + 1) * u) * z ^ k) (sin u / (1 - 2 * z * cos u + z ^ 2)) ∧
    HasSum (fun k : ℕ ↦ cos ((k + 1) * u) * z ^ k)
      ((cos u - z) / (1 - 2 * z * cos u + z ^ 2)) := by
  have hD := den_pos (u := u) hz
  have hs1 : Summable fun k : ℕ ↦ sin ((k + 1) * u) * z ^ k := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hz.1.le hz.2) fun k ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hz.1.le k)]
    exact mul_le_of_le_one_left (pow_nonneg hz.1.le k) (abs_sin_le_one _)
  have hs2 : Summable fun k : ℕ ↦ cos ((k + 1) * u) * z ^ k := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hz.1.le hz.2) fun k ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hz.1.le k)]
    exact mul_le_of_le_one_left (pow_nonneg hz.1.le k) (abs_cos_le_one _)
  have h1 := hs1.tsum_eq_zero_add
  have h2 := hs2.tsum_eq_zero_add
  have e1 : ∑' k : ℕ, sin (((k + 1 : ℕ) + 1) * u) * z ^ (k + 1) =
      z * cos u * ∑' k : ℕ, sin ((k + 1) * u) * z ^ k +
        z * sin u * ∑' k : ℕ, cos ((k + 1) * u) * z ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add (hs2.mul_left _)]
    refine tsum_congr fun k ↦ ?_
    rw [show ((k + 1 : ℕ) + 1 : ℝ) * u = (k + 1) * u + u by push_cast; ring, sin_add]
    ring
  have e2 : ∑' k : ℕ, cos (((k + 1 : ℕ) + 1) * u) * z ^ (k + 1) =
      z * cos u * ∑' k : ℕ, cos ((k + 1) * u) * z ^ k -
        z * sin u * ∑' k : ℕ, sin ((k + 1) * u) * z ^ k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs2.mul_left _).tsum_sub (hs1.mul_left _)]
    refine tsum_congr fun k ↦ ?_
    rw [show ((k + 1 : ℕ) + 1 : ℝ) * u = (k + 1) * u + u by push_cast; ring, cos_add]
    ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one] at h1 h2
  have h3 := sin_sq_add_cos_sq u
  constructor
  · convert hs1.hasSum using 1
    rw [div_eq_iff hD.ne']
    generalize ∑' k : ℕ, sin ((k + 1) * u) * z ^ k = A at *
    generalize ∑' k : ℕ, cos ((k + 1) * u) * z ^ k = B at *
    linear_combination -(1 - z * cos u) * h1 - z * sin u * h2 + A * z ^ 2 * h3
  · convert hs2.hasSum using 1
    rw [div_eq_iff hD.ne']
    generalize ∑' k : ℕ, sin ((k + 1) * u) * z ^ k = A at *
    generalize ∑' k : ℕ, cos ((k + 1) * u) * z ^ k = B at *
    linear_combination -(1 - z * cos u) * h2 + z * sin u * h1 + (z + B * z ^ 2) * h3

/-- **§ 55, II, IV, VI, put right**, with `−lz` for `lz`, for every power `m`. -/
@[euler "E464, 91, 101"]
theorem section_55_sin (u : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ sin ((k + 1) * u) / ((k : ℝ) + 1) ^ (m + 1))
      (∫ z in (0 : ℝ)..1, sin u / (1 - 2 * z * cos u + z ^ 2) *
        ((-log z) ^ m / m.factorial)) :=
  sum_moments (e := id) m (fun _ ↦ abs_sin_le_one _) (summable_succ hm)
    fun _ hz ↦ (geometric u hz).1

/-- **§ 55, III and V, put right**, for every power `m`. -/
@[euler "E464, 91, 101"]
theorem section_55_cos (u : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ cos ((k + 1) * u) / ((k : ℝ) + 1) ^ (m + 1))
      (∫ z in (0 : ℝ)..1, (cos u - z) / (1 - 2 * z * cos u + z ^ 2) *
        ((-log z) ^ m / m.factorial)) :=
  sum_moments (e := id) m (fun _ ↦ abs_cos_le_one _) (summable_succ hm)
    fun _ hz ↦ (geometric u hz).2

theorem den_pos' {u : ℝ} (hu : 0 < sin (u / 2)) {z : ℝ} (hz : 0 ≤ z) :
    0 < 1 - 2 * z * cos u + z ^ 2 := by
  have h1 : cos u = 1 - 2 * sin (u / 2) ^ 2 := by
    rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ u two_ne_zero]
  rw [h1]
  have h2 : 0 < sin (u / 2) ^ 2 := by positivity
  rcases hz.eq_or_lt with rfl | hz
  · norm_num
  · nlinarith [sq_nonneg (1 - z), mul_pos hz h2]

/-- **§ 55, I, put right**: the integral of `(cos u − z)/(1 − 2z cos u + zz)` is `−l 2 sin(u/2)`. -/
@[euler "E464, 99, 101"]
theorem cos_zero {u : ℝ} (hu : 0 < sin (u / 2)) :
    ∫ z in (0 : ℝ)..1, (cos u - z) / (1 - 2 * z * cos u + z ^ 2) = -log (2 * sin (u / 2)) := by
  have hD {z : ℝ} (hz : z ∈ Set.uIcc (0 : ℝ) 1) : 1 - 2 * z * cos u + z ^ 2 ≠ 0 := by
    rw [Set.uIcc_of_le zero_le_one] at hz
    exact (den_pos' hu hz.1).ne'
  have hd (z : ℝ) (hz : z ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z ↦ -(log (1 - 2 * z * cos u + z ^ 2) / 2))
        ((cos u - z) / (1 - 2 * z * cos u + z ^ 2)) z := by
    have h1 : HasDerivAt (fun z ↦ 1 - 2 * z * cos u + z ^ 2) (-(2 * cos u) + 2 * z) z := by
      refine ((((hasDerivAt_id z).const_mul 2).mul_const (cos u)).const_sub 1 |>.add
        (hasDerivAt_pow 2 z)).congr_deriv ?_
      norm_num
    refine ((h1.log (hD hz)).div_const 2).neg.congr_deriv ?_
    have := hD hz
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable ?_)]
  · have h1 : 1 - 2 * 1 * cos u + 1 ^ 2 = (2 * sin (u / 2)) ^ 2 := by
      have : cos u = 1 - 2 * sin (u / 2) ^ 2 := by
        rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ u two_ne_zero]
      rw [this]
      ring
    rw [h1, log_pow]
    norm_num
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ hD hz

/-- **§ 55, I** as printed is false, unless `2 sin(u/2) = 1`. -/
@[euler "E464, 101"]
theorem printed_zero {u : ℝ} (hu : 0 < sin (u / 2))
    (h : -∫ z in (0 : ℝ)..1, (cos u - z) / (1 - 2 * z * cos u + z ^ 2) =
      -log (2 * sin (u / 2))) : 2 * sin (u / 2) = 1 := by
  rw [cos_zero hu] at h
  exact eq_one_of_pos_of_log_eq_zero (by positivity) (by linarith)

theorem integral_pos_of {g : ℝ → ℝ} (m : ℕ) (hc : ContinuousOn g (Set.uIcc 0 1))
    (hg : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < g z) :
    0 < ∫ z in (0 : ℝ)..1, g z * ((-log z) ^ m / m.factorial) := by
  refine intervalIntegral_pos_of_pos_on ?_ (fun z hz ↦ ?_) zero_lt_one
  · have h := ((integrable_moment 0 m).div_const (m.factorial : ℝ)).continuousOn_mul hc
    simpa using h
  · have h1 := log_neg hz.1 hz.2
    have h2 := hg z hz
    have h3 : 0 < -log z := by linarith
    positivity

/-- **§ 55, II, IV, VI** as printed are false, for every `u` between `0` and `π`. -/
@[euler "E464, 101"]
theorem printed_sin {u : ℝ} (h0 : 0 < u) (hπ : u < π) {m : ℕ} (hm : Odd m) :
    ¬ HasSum (fun k : ℕ ↦ sin ((k + 1) * u) / ((k : ℝ) + 1) ^ (m + 1))
      (∫ z in (0 : ℝ)..1, sin u / (1 - 2 * z * cos u + z ^ 2) *
        (log z ^ m / m.factorial)) := by
  intro h
  have hs := sin_pos_of_pos_of_lt_pi h0 hπ
  have hu : 0 < sin (u / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 := h.unique (section_55_sin u hm.pos)
  have h2 : ∫ z in (0 : ℝ)..1, sin u / (1 - 2 * z * cos u + z ^ 2) *
      (log z ^ m / m.factorial) = -∫ z in (0 : ℝ)..1, sin u / (1 - 2 * z * cos u + z ^ 2) *
        ((-log z) ^ m / m.factorial) := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr fun z _ ↦ ?_
    simp only [hm.neg_pow]
    ring
  have h3 := integral_pos_of (g := fun z ↦ sin u / (1 - 2 * z * cos u + z ^ 2)) m
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_) fun z hz ↦ ?_
  · linarith
  · rw [Set.uIcc_of_le zero_le_one] at hz
    exact (den_pos' hu hz.1).ne'
  · exact div_pos hs (den_pos hz)

/-- **§ 55, III and V** as printed are false for `u = π`. -/
@[euler "E464, 101"]
theorem printed_cos {m : ℕ} (hm : Even m) (h0 : m ≠ 0) :
    ¬ HasSum (fun k : ℕ ↦ cos ((k + 1) * π) / ((k : ℝ) + 1) ^ (m + 1))
      (-∫ z in (0 : ℝ)..1, (cos π - z) / (1 - 2 * z * cos π + z ^ 2) *
        (log z ^ m / m.factorial)) := by
  intro h
  have h1 := h.unique (section_55_cos π (Nat.one_le_iff_ne_zero.2 h0))
  have hu : 0 < sin (π / 2) := by simp
  simp only [hm.neg_pow] at h1
  have h3 := integral_pos_of (g := fun z ↦ -((cos π - z) / (1 - 2 * z * cos π + z ^ 2))) m
    (ContinuousOn.neg (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_)) fun z hz ↦ ?_
  · simp only [hm.neg_pow, neg_mul, intervalIntegral.integral_neg] at h3
    linarith
  · rw [Set.uIcc_of_le zero_le_one] at hz
    exact (den_pos' hu hz.1).ne'
  · rw [← neg_div]
    refine div_pos ?_ (den_pos hz)
    rw [cos_pi]
    linarith [hz.1]

/-- § 17. The exchange of the two integrations, for a bounded function. -/
@[euler "E464, 76–77"]
theorem swap_bounded {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) {a b M : ℝ}
    (hab : a ≤ b) (h : ∀ z ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioc a b, |f z u| ≤ M) :
    ∫ z in (0 : ℝ)..1, ∫ u in a..b, f z u = ∫ u in a..b, ∫ z in (0 : ℝ)..1, f z u := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le zero_le_one]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  refine Measure.integrableOn_of_bounded (M := M) ?_ hf.aestronglyMeasurable ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  · refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (ae_of_all _ ?_)
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    exact h z hz u hu

/-- The integral of `zᵘ` for `u` from `a` to `b`. -/
theorem integral_exponent {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (a b : ℝ) :
    ∫ u in a..b, z ^ u = (z ^ b - z ^ a) / log z := by
  have hl : log z ≠ 0 := (log_neg hz.1 hz.2).ne
  have hd : ∀ u ∈ Set.uIcc a b, HasDerivAt (fun u ↦ z ^ u / log z) (z ^ u) u := by
    intro u _
    have h := ((hasStrictDerivAt_const_rpow hz.1 u).hasDerivAt).div_const (log z)
    rwa [mul_div_cancel_right₀ _ hl] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.rpow continuous_id fun _ ↦ Or.inl hz.1.ne').intervalIntegrable _ _), sub_div]

/-- Two functions equal between `0` and `1` have the same integral. -/
theorem integral_congr_Ioo {f g : ℝ → ℝ} (h : ∀ z ∈ Set.Ioo (0 : ℝ) 1, f z = g z) :
    ∫ z in (0 : ℝ)..1, f z = ∫ z in (0 : ℝ)..1, g z := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem section_22_le {m n : ℝ} (hn : 0 ≤ n) (hnm : n ≤ m) :
    ∫ z in (0 : ℝ)..1, (z ^ m - z ^ n) / log z = log ((m + 1) / (n + 1)) := by
  rw [← integral_congr_Ioo fun z hz ↦ integral_exponent hz n m,
    swap_bounded (M := 1) (measurable_fst.pow measurable_snd) hnm fun z hz u hu ↦ ?_]
  · have h1 : ∀ u ∈ Set.uIcc n m, ∫ z in (0 : ℝ)..1, z ^ u = (u + 1)⁻¹ := by
      intro u hu
      rw [Set.uIcc_of_le hnm] at hu
      have hu0 : 0 < u + 1 := by linarith [hu.1]
      rw [integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow hu0.ne', sub_zero, one_div]
    rw [intervalIntegral.integral_congr h1,
      intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x⁻¹),
      integral_inv_of_pos (by linarith) (by linarith)]
  · rw [abs_of_nonneg (rpow_nonneg hz.1.le u)]
    exact rpow_le_one hz.1.le hz.2 (hn.trans hu.1.le)

/-- § 22. `∫ (zᵐ − zⁿ)/lz dz = l (m + 1)/(n + 1)`, from `0` to `1`. -/
@[euler "E464, 79"]
theorem section_22 {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ∫ z in (0 : ℝ)..1, (z ^ m - z ^ n) / log z = log ((m + 1) / (n + 1)) := by
  rcases le_total n m with h | h
  · exact section_22_le hn h
  · have h1 := section_22_le hm h
    rw [log_div (by linarith) (by linarith)] at h1 ⊢
    have h2 : ∀ z : ℝ, (z ^ m - z ^ n) / log z = -((z ^ n - z ^ m) / log z) := fun z ↦ by ring
    simp only [h2, intervalIntegral.integral_neg, h1]
    ring

/-- §§ 2 and 5. `∫ (z − 1)/lz dz = l 2`. -/
@[euler "E464, 68–70"]
theorem example_log_two : ∫ z in (0 : ℝ)..1, (z - 1) / log z = log 2 := by
  have h := section_22 (m := 1) (n := 0) zero_le_one le_rfl
  norm_num [rpow_one, rpow_zero] at h
  exact h

/-- § 24, I. `∫ (z − 1)²/(lz)² dz = 3 l 3 − 4 l 2 = l 27/16`. -/
@[euler "E464, 80"]
theorem section_24 : ∫ z in (0 : ℝ)..1, (z - 1) ^ 2 / log z ^ 2 = log (27 / 16) := by
  have e1 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, ∫ u in (0 : ℝ)..1, (z ^ (u + 1) - z ^ u) / log z =
      (z - 1) ^ 2 / log z ^ 2 := by
    intro z hz
    have hl : log z ≠ 0 := (log_neg hz.1 hz.2).ne
    have h2 : ∀ u : ℝ, (z ^ (u + 1) - z ^ u) / log z = (z - 1) / log z * z ^ u := fun u ↦ by
      rw [rpow_add hz.1, rpow_one]; ring
    simp only [h2]
    rw [intervalIntegral.integral_const_mul, integral_exponent hz, rpow_one, rpow_zero]
    field_simp
  have hm : Measurable (Function.uncurry fun z u : ℝ ↦ (z ^ (u + 1) - z ^ u) / log z) :=
    ((measurable_fst.pow (measurable_snd.add_const 1)).sub (measurable_fst.pow measurable_snd)).div
      (measurable_log.comp measurable_fst)
  have hb : ∀ z ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      |(z ^ (u + 1) - z ^ u) / log z| ≤ 1 := by
    intro z hz u hu
    rcases hz.2.eq_or_lt with h1 | h1
    · simp [h1]
    · rw [← integral_exponent ⟨hz.1, h1⟩]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u + 1) (C := 1)
        (f := fun v ↦ z ^ v) fun v hv ↦ by
          rw [Set.uIoc_of_le (by linarith)] at hv
          rw [norm_eq_abs, abs_of_nonneg (rpow_nonneg hz.1.le v)]
          exact rpow_le_one hz.1.le hz.2 (by linarith [hu.1, hv.1])
      simpa using h
  rw [← integral_congr_Ioo e1, swap_bounded hm zero_le_one hb]
  have h3 : ∀ u ∈ Set.uIcc (0 : ℝ) 1, ∫ z in (0 : ℝ)..1, (z ^ (u + 1) - z ^ u) / log z =
      log (u + 2) - log (u + 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [section_22 (by linarith [hu.1]) hu.1, log_div (by linarith [hu.1]) (by linarith [hu.1])]
    ring_nf
  have i1 : IntervalIntegrable (fun u : ℝ ↦ log (u + 2)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.log (by fun_prop) fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; linarith [hu.1])
  have i2 : IntervalIntegrable (fun u : ℝ ↦ log (u + 1)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.log (by fun_prop) fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu; linarith [hu.1])
  rw [intervalIntegral.integral_congr h3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_comp_add_right (fun x ↦ log x),
    intervalIntegral.integral_comp_add_right (fun x ↦ log x), integral_log, integral_log,
    log_div (by norm_num) (by norm_num), show (27 : ℝ) = 3 ^ 3 by norm_num,
    show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow, log_pow]
  norm_num
  ring

end Euler.E464
