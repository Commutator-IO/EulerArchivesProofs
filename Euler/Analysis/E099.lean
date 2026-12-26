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
# Euler, E99: curves said to make an integral a maximum (§ 10)

Leonhard Euler, « Solutio problematis cuiusdam a Celeberrimo Daniele Bernoullio propositi »,
Commentarii academiae scientiarum Petropolitanae 10 (1747), pp. 164–180.

**What the pages state.** Among the curves between two given points those are sought for which
`∫ rᵐ ds` is a maximum or a minimum, `r` being the radius of curvature. § 10 (pp. 171–172): if `m`
is negative, the straight line gives the minimum, nought, and the curves found give a maximum. For
`m = −2` the curve that among all those between the same ends has the greatest `∫ ds/r²` is the
elastica `x = ∫ yy dy/√(c⁴ − y⁴)`, and there `∫ ds/r² = 4x/cc`.

**What this file proves.** Euler's curves are `Aq = (1 + pp)^((3m+1)/2m)` (§ 8). With
`U = ∫ (1 + pp)^(−(3m+1)/2m) dp` one has `rᵐ ds = |dU/dx|^(−m) dx`, and his are the curves on which
`U` grows uniformly with `x` (`isExtremal_iff`). They exist for any two different end tangents
(`exists_isExtremal`). Among the curves over the same abscissae with the same end tangents, by the
inequality of Bernoulli, they give

* for `m < −1` the least value, not the greatest (`IsExtremal.minimum`); so for the elastica,
`m = −2` (`elastica_minimum`), on which the value `4x/cc` is right (`elastica`);

* for `−1 < m < 0` the greatest, if there is no inflexion (`IsExtremal.maximum`);

* for `m > 0` the least, if the curvature is nowhere nought (`IsExtremal.minimum_of_pos`).

In each case no other curve gives the same value, but for a shift along the ordinates. There is no
maximum for `m < −1`. Whatever the curve, there are others with the same ends and end tangents, as
near to it as one likes in ordinates and slopes, on which the integral is as great as one likes
(`unbounded`). A curve without inflexion is not even a maximum among those near to it in curvature
too (`not_maximum`). If inflexions are allowed, the integral is without bound for `−1/2 < m < 0` as
well (`unbounded_small`).

**Limits.** The curves are graphs `y = y(x)` with a continuous second differential. The curves for
which `B` is not nought in `Ap + B = (m + 1)(1 + pp)^((3m+1)/2)/qᵐ` are not treated; Euler gets rid
of `B` by turning the axes. -/

namespace Euler.E099

open Real MeasureTheory Set

/-- A curve over the abscissae from `a` to `b`: the ordinate `y`, with Euler's `p = dy/dx` and
`q = dp/dx`. -/
structure Curve (a b : ℝ) where
  /-- the ordinate -/
  y : ℝ → ℝ
  /-- the slope -/
  p : ℝ → ℝ
  /-- the second differential -/
  q : ℝ → ℝ
  dy : ∀ x ∈ Icc a b, HasDerivWithinAt y (p x) (Icc a b) x
  dp : ∀ x ∈ Icc a b, HasDerivWithinAt p (q x) (Icc a b) x
  cq : ContinuousOn q (Icc a b)

variable {a b : ℝ}

/-- Two curves with the same ends and the same tangents there. -/
def SameEnds (γ γ' : Curve a b) : Prop :=
  γ'.y a = γ.y a ∧ γ'.y b = γ.y b ∧ γ'.p a = γ.p a ∧ γ'.p b = γ.p b

/-- Euler's `Z`, for which `rᵐ ds = Z dx`. -/
noncomputable def Z (m p q : ℝ) : ℝ := (1 + p ^ 2) ^ ((3 * m + 1) / 2) * |q| ^ (-m)

/-- The integral `∫ rᵐ ds`. -/
noncomputable def J (m : ℝ) (γ : Curve a b) : ℝ := ∫ x in a..b, Z m (γ.p x) (γ.q x)

/-- `Z` is `rᵐ √(1 + pp)`, with `r = (1 + pp)^(3/2)/q`. -/
@[euler "E99, 170"]
theorem Z_eq (m p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    Z m p q = ((1 + p ^ 2) ^ (3 / 2 : ℝ) / |q|) ^ m * √(1 + p ^ 2) := by
  have h : 0 < 1 + p ^ 2 := by positivity
  have hq' : 0 < |q| := abs_pos.2 hq
  rw [Z, div_rpow (by positivity) hq'.le, ← rpow_mul h.le, sqrt_eq_rpow, rpow_neg hq'.le,
    show (3 * m + 1) / 2 = 3 / 2 * m + 1 / 2 by ring, rpow_add h]
  ring

theorem Z_nonneg (m p q : ℝ) : 0 ≤ Z m p q := by unfold Z; positivity

theorem Curve.cp (γ : Curve a b) : ContinuousOn γ.p (Icc a b) :=
  fun x hx ↦ (γ.dp x hx).continuousWithinAt

theorem Curve.integrable (γ : Curve a b) (hab : a ≤ b) {m : ℝ} (hm : m < 0) :
    IntervalIntegrable (fun x ↦ Z m (γ.p x) (γ.q x)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  refine ContinuousOn.mul ?_ ?_
  · exact ((γ.cp.pow 2).const_add 1).rpow_const fun x _ ↦
      Or.inl (by simp only [Pi.pow_apply]; positivity)
  · exact γ.cq.abs.rpow_const fun x _ ↦ Or.inr (by linarith)

/-- The curve with the wave `A(1 − cos ω(x − a))/ω` added to its ordinates. -/
noncomputable def Curve.wave (γ : Curve a b) (A ω : ℝ) (hω : ω ≠ 0) : Curve a b where
  y x := γ.y x + A * (1 - cos (ω * (x - a))) / ω
  p x := γ.p x + A * sin (ω * (x - a))
  q x := γ.q x + A * ω * cos (ω * (x - a))
  dy x hx := by
    have h1 : HasDerivAt (fun x ↦ ω * (x - a)) ω x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul ω
    have h2 := (((h1.cos.const_sub 1).const_mul A).div_const ω).hasDerivWithinAt (s := Icc a b)
    refine ((γ.dy x hx).add h2).congr_deriv ?_
    field_simp
  dp x hx := by
    have h1 : HasDerivAt (fun x ↦ ω * (x - a)) ω x := by
      simpa using ((hasDerivAt_id' x).sub_const a).const_mul ω
    refine ((γ.dp x hx).add (h1.sin.const_mul A).hasDerivWithinAt).congr_deriv ?_
    ring
  cq := γ.cq.add (by fun_prop)

/-- A whole number of waves between the two ends. -/
noncomputable def freq (a b : ℝ) (k : ℕ) : ℝ := 2 * π * (k + 1) / (b - a)

theorem freq_pos (hab : a < b) (k : ℕ) : 0 < freq a b k := by
  have := sub_pos.2 hab
  unfold freq
  positivity

theorem freq_end (hab : a < b) (k : ℕ) : freq a b k * (b - a) = ((k + 1 : ℕ) : ℝ) * (2 * π) := by
  have := (sub_pos.2 hab).ne'
  unfold freq
  push_cast
  field_simp

theorem tendsto_freq (hab : a < b) : Filter.Tendsto (freq a b) Filter.atTop Filter.atTop := by
  have h : 0 < 2 * π / (b - a) := div_pos two_pi_pos (sub_pos.2 hab)
  refine ((Filter.tendsto_atTop_add_const_right _ (1 : ℝ)
    tendsto_natCast_atTop_atTop).const_mul_atTop h).congr fun k ↦ ?_
  unfold freq
  ring

theorem wave_ends (hab : a < b) (γ : Curve a b) (A : ℝ) (k : ℕ) :
    SameEnds γ (γ.wave A (freq a b k) (freq_pos hab k).ne') := by
  have h1 : cos (freq a b k * (b - a)) = 1 := by rw [freq_end hab, cos_nat_mul_two_pi]
  have h2 : sin (freq a b k * (b - a)) = 0 := by
    rw [freq_end hab, ← mul_assoc]
    exact_mod_cast sin_nat_mul_pi ((k + 1) * 2)
  simp [SameEnds, Curve.wave, h1, h2]

/-- The square of the cosine over whole waves. -/
theorem integral_cos_wave (hab : a < b) (k : ℕ) :
    ∫ x in a..b, cos (freq a b k * (x - a)) ^ 2 = (b - a) / 2 := by
  have hω := (freq_pos hab k).ne'
  have h2 : sin (freq a b k * (b - a)) = 0 := by
    rw [freq_end hab, ← mul_assoc]
    exact_mod_cast sin_nat_mul_pi ((k + 1) * 2)
  have h := intervalIntegral.integral_comp_mul_sub (a := a) (b := b) (fun x ↦ cos x ^ 2) hω
    (freq a b k * a)
  simp only [← mul_sub] at h
  rw [h, integral_cos_sq, h2]
  simp only [sub_self, mul_zero, sin_zero, sub_zero, smul_eq_mul, zero_add]
  field_simp

theorem exists_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ C, 0 < C ∧ ∀ x ∈ Icc a b, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max C 1, by positivity, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

/-- § 10 is false for `m < −1`. Near any curve, in ordinates and slopes, and with the same ends and
end tangents, there are curves on which `∫ rᵐ ds` is as great as one likes. -/
@[euler "E99, 172"]
theorem unbounded (hab : a < b) {m : ℝ} (hm : m < -1) (γ : Curve a b) (M : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ γ' : Curve a b, SameEnds γ γ' ∧
      (∀ x ∈ Icc a b, |γ'.y x - γ.y x| ≤ δ ∧ |γ'.p x - γ.p x| ≤ δ) ∧ M < J m γ' := by
  obtain ⟨P, hP0, hP⟩ := exists_bound γ.cp
  obtain ⟨Q, hQ0, hQ⟩ := exists_bound γ.cq
  have hL := sub_pos.2 hab
  set w : ℝ := (1 + (P + δ) ^ 2) ^ ((3 * m + 1) / 2) with hw
  have hw0 : 0 < w := by positivity
  have ht := ((tendsto_freq hab).const_mul_atTop
    (by positivity : 0 < w * (δ * (b - a) / 2))).eventually_gt_atTop (M + w * ((Q + 1) * (b - a)))
  obtain ⟨k, hk, hk2⟩ := (ht.and ((tendsto_freq hab).eventually_ge_atTop 2)).exists
  set ω := freq a b k with hω
  have hω0 : 0 < ω := freq_pos hab k
  refine ⟨γ.wave δ ω hω0.ne', wave_ends hab γ δ k, fun x _ ↦ ⟨?_, ?_⟩, ?_⟩
  · have h1 := neg_one_le_cos (ω * (x - a))
    have h2 := cos_le_one (ω * (x - a))
    simp only [Curve.wave, add_sub_cancel_left]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hδ.le (by linarith)) hω0.le), div_le_iff₀ hω0]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  · simp only [Curve.wave, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (abs_sin_le_one _)
  · have hle : ∀ x ∈ Icc a b, w * (δ * ω * cos (ω * (x - a)) ^ 2 - (Q + 1)) ≤
        Z m ((γ.wave δ ω hω0.ne').p x) ((γ.wave δ ω hω0.ne').q x) := by
      intro x hx
      simp only [Curve.wave, Z]
      set s := sin (ω * (x - a)) with hs
      set c := cos (ω * (x - a)) with hc
      have hs1 : |s| ≤ 1 := abs_sin_le_one _
      have hc1 : |c| ≤ 1 := abs_cos_le_one _
      have h1 : |γ.p x + δ * s| ≤ P + δ := by
        refine (abs_add_le _ _).trans (add_le_add (hP x hx) ?_)
        rw [abs_mul, abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le hs1
      have h2 : w ≤ (1 + (γ.p x + δ * s) ^ 2) ^ ((3 * m + 1) / 2) := by
        refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
        have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        linarith
      have h3 : δ * ω * c ^ 2 - Q ≤ |γ.q x + δ * ω * c| := by
        have h4 : |δ * ω * c| - |γ.q x| ≤ |γ.q x + δ * ω * c| := by
          have := abs_sub_abs_le_abs_sub (δ * ω * c) (-γ.q x)
          rwa [abs_neg, sub_neg_eq_add, add_comm (δ * ω * c)] at this
        have h5 : |δ * ω * c| = δ * ω * |c| := by rw [abs_mul, abs_of_pos (by positivity)]
        have h6 : c ^ 2 ≤ |c| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg c]
        have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ δ * ω)
        linarith [hQ x hx]
      have h8 (t : ℝ) (ht : 0 ≤ t) : t - 1 ≤ t ^ (-m) := by
        rcases le_total t 1 with h | h
        · linarith [rpow_nonneg ht (-m)]
        · have := rpow_le_rpow_of_exponent_le h (by linarith : 1 ≤ -m)
          rw [rpow_one] at this
          linarith
      have h9 := h8 _ (abs_nonneg (γ.q x + δ * ω * c))
      have h10 : 0 ≤ |γ.q x + δ * ω * c| ^ (-m) := by positivity
      calc w * (δ * ω * c ^ 2 - (Q + 1)) ≤ w * |γ.q x + δ * ω * c| ^ (-m) :=
            mul_le_mul_of_nonneg_left (by linarith) hw0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 h10
    have hc1 : IntervalIntegrable (fun x ↦ δ * ω * cos (ω * (x - a)) ^ 2) volume a b :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on hab.le
      ((hc1.sub (intervalIntegrable_const (c := Q + 1))).const_mul w)
      ((γ.wave δ ω hω0.ne').integrable hab.le (by linarith : m < 0)) hle
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hc1
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_cos_wave hab k,
      intervalIntegral.integral_const, smul_eq_mul] at h
    refine lt_of_lt_of_le ?_ h
    linarith

/-- The powers above the first are convex, with a measure of it on an interval. -/
theorem gain {n A B : ℝ} (hn : 1 < n) (hA : 0 < A) (hB : 0 < B) : ∃ c, 0 < c ∧ ∀ q u : ℝ,
    A ≤ |q| - |u| → |q| + |u| ≤ B →
      2 * |q| ^ n + 2 * c * u ^ 2 ≤ |q + u| ^ n + |q - u| ^ n := by
  set c := n * (n - 1) * min (A ^ (n - 2)) (B ^ (n - 2)) / 2 with hc
  have hc0 : 0 < c := by
    have h1 : 0 < min (A ^ (n - 2)) (B ^ (n - 2)) := lt_min (by positivity) (by positivity)
    have h2 := sub_pos.2 hn
    positivity
  have hconv : ConvexOn ℝ (Icc A B) fun t ↦ t ^ n - c * t ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc A B)
      (f' := fun t ↦ n * t ^ (n - 1) - c * (2 * t))
      (f'' := fun t ↦ n * ((n - 1) * t ^ (n - 1 - 1)) - c * 2) ?_ ?_ ?_ ?_
    · exact (continuousOn_id.rpow_const fun x _ ↦ Or.inr (by linarith)).sub (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      have h0 : t ≠ 0 := (hA.trans ht.1).ne'
      have h := (hasDerivAt_rpow_const (p := n) (Or.inl h0)).sub ((hasDerivAt_pow 2 t).const_mul c)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp
    · intro t ht
      rw [interior_Icc] at ht
      have h0 : t ≠ 0 := (hA.trans ht.1).ne'
      have h := ((hasDerivAt_rpow_const (p := n - 1) (Or.inl h0)).const_mul n).sub
        (((hasDerivAt_id' t).const_mul 2).const_mul c)
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp
    · intro t ht
      rw [interior_Icc] at ht
      have h0 : 0 < t := hA.trans ht.1
      have h1 : min (A ^ (n - 2)) (B ^ (n - 2)) ≤ t ^ (n - 2) := by
        rcases le_total 2 n with h | h
        · exact (min_le_left _ _).trans (rpow_le_rpow hA.le ht.1.le (by linarith))
        · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos h0 ht.2.le (by linarith))
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by linarith) (by linarith) : 0 ≤ n * (n - 1))
      rw [show n - 1 - 1 = n - 2 by ring, hc]
      linarith
  have key (t v : ℝ) (h1 : A ≤ t - |v|) (h2 : t + |v| ≤ B) :
      2 * t ^ n + 2 * c * v ^ 2 ≤ (t + v) ^ n + (t - v) ^ n := by
    have hv := abs_le.1 (le_refl |v|)
    have h := hconv.2 (x := t + v) (y := t - v) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1 / 2 * (t + v) + 1 / 2 * (t - v) = t by ring] at h
    linarith
  refine ⟨c, hc0, fun q u h1 h2 ↦ ?_⟩
  have hu := abs_le.1 (le_refl |u|)
  rcases abs_cases q with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at h1 h2 ⊢
    rw [abs_of_pos (by linarith : 0 < q + u), abs_of_pos (by linarith : 0 < q - u)]
    exact key q u h1 h2
  · rw [e] at h1 h2 ⊢
    rw [abs_of_neg (by linarith : q + u < 0), abs_of_neg (by linarith : q - u < 0)]
    have h := key (-q) u h1 h2
    rw [show -(q + u) = -q - u by ring, show -(q - u) = -q + u by ring]
    linarith

/-- § 10 is false for `m < −1`, near the curve too. If the curve has no inflexion, there is another
with the same ends and end tangents, as near to it as one likes in ordinates, slopes and second
differentials, on which `∫ rᵐ ds` is greater. -/
@[euler "E99, 172"]
theorem not_maximum (hab : a < b) {m : ℝ} (hm : m < -1) (γ : Curve a b)
    (hq : ∀ x ∈ Icc a b, γ.q x ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ' : Curve a b, SameEnds γ γ' ∧ (∀ x ∈ Icc a b, |γ'.y x - γ.y x| ≤ δ ∧
      |γ'.p x - γ.p x| ≤ δ ∧ |γ'.q x - γ.q x| ≤ δ) ∧ J m γ < J m γ' := by
  obtain ⟨P, hP0, hP⟩ := exists_bound γ.cp
  obtain ⟨Q, hQ0, hQ⟩ := exists_bound γ.cq
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) γ.cq.abs
  have hL := sub_pos.2 hab
  set q₀ := |γ.q x₀| with hq₀
  have hq0 : 0 < q₀ := abs_pos.2 (hq x₀ hx₀)
  set η := min δ (q₀ / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by positivity)
  obtain ⟨c, hc0, hc⟩ := gain (n := -m) (A := q₀ / 2) (B := Q + η) (by linarith) (by positivity)
    (by positivity)
  set w : ℝ := (1 + P ^ 2) ^ ((3 * m + 1) / 2) with hw
  have hw0 : 0 < w := by positivity
  set G := w * (2 * c * η ^ 2) * ((b - a) / 2) with hG
  have hG0 : 0 < G := by positivity
  -- the loss through the change of the slopes
  have ht : Filter.Tendsto (fun k ↦ (1 + η / freq a b k) ^ (3 * m + 1) * (2 * J m γ + G))
      Filter.atTop (nhds (2 * J m γ + G)) := by
    have h1 : Filter.Tendsto (fun k ↦ 1 + η / freq a b k) Filter.atTop (nhds 1) := by
      simpa using ((tendsto_freq hab).const_div_atTop η).const_add 1
    have h2 := (h1.rpow_const (p := 3 * m + 1) (Or.inl one_ne_zero)).mul_const (2 * J m γ + G)
    rwa [one_rpow, one_mul] at h2
  obtain ⟨k, hk, hk2⟩ := ((ht.eventually_const_lt (by linarith : 2 * J m γ < 2 * J m γ + G)).and
    ((tendsto_freq hab).eventually_ge_atTop 2)).exists
  set ω := freq a b k with hω
  have hω0 : 0 < ω := freq_pos hab k
  set lam := (1 + η / ω) ^ (3 * m + 1) with hlam
  have hlam0 : 0 < lam := by positivity
  set γ₁ := γ.wave (η / ω) ω hω0.ne' with hγ₁
  set γ₂ := γ.wave (-(η / ω)) ω hω0.ne' with hγ₂
  have hηω : η / ω ≤ η := div_le_self hη0.le (by linarith)
  have near (A : ℝ) (hA : |A| = η / ω) : ∀ x ∈ Icc a b,
      |(γ.wave A ω hω0.ne').y x - γ.y x| ≤ δ ∧ |(γ.wave A ω hω0.ne').p x - γ.p x| ≤ δ ∧
        |(γ.wave A ω hω0.ne').q x - γ.q x| ≤ δ := by
    intro x _
    have h1 := neg_one_le_cos (ω * (x - a))
    have h2 := cos_le_one (ω * (x - a))
    have hd : η ≤ δ := min_le_left _ _
    simp only [Curve.wave, add_sub_cancel_left]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_div, abs_mul, hA, abs_of_pos hω0, abs_of_nonneg (by linarith : 0 ≤ 1 - cos _),
        div_le_iff₀ hω0]
      have h3 : η / ω * (1 - cos (ω * (x - a))) ≤ δ * 2 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) hδ.le
      nlinarith
    · rw [abs_mul, hA]
      exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (by linarith)
    · rw [abs_mul, abs_mul, hA, abs_of_pos hω0, div_mul_cancel₀ _ hω0.ne']
      exact (mul_le_of_le_one_right hη0.le (abs_cos_le_one _)).trans hd
  -- the slope factor
  have slope (p v : ℝ) (hv : |v| ≤ η / ω) :
      lam * (1 + p ^ 2) ^ ((3 * m + 1) / 2) ≤ (1 + (p + v) ^ 2) ^ ((3 * m + 1) / 2) := by
    have h1 : 1 + (p + v) ^ 2 ≤ (1 + η / ω) ^ 2 * (1 + p ^ 2) := by
      have h2 : 1 + (p + v) ^ 2 ≤ (1 + |v|) ^ 2 * (1 + p ^ 2) := by
        have h3 : p * v ≤ |p| * |v| := (le_abs_self _).trans (abs_mul p v).le
        have h4 : |p| ≤ 1 + p ^ 2 := by nlinarith [sq_abs p, sq_nonneg (|p| - 1), abs_nonneg p]
        have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg v)
        have h6 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
        nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg |v|)]
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 := rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : (3 * m + 1) / 2 ≤ 0)
    rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)] at h2
    convert h2 using 3
    push_cast
    ring
  have hle : ∀ x ∈ Icc a b, lam * (2 * Z m (γ.p x) (γ.q x) +
      w * (2 * c * η ^ 2) * cos (ω * (x - a)) ^ 2) ≤
        Z m (γ₁.p x) (γ₁.q x) + Z m (γ₂.p x) (γ₂.q x) := by
    intro x hx
    simp only [hγ₁, hγ₂, Curve.wave, Z]
    set s := sin (ω * (x - a))
    set co := cos (ω * (x - a))
    have hs1 : |s| ≤ 1 := abs_sin_le_one _
    have hc1 : |co| ≤ 1 := abs_cos_le_one _
    have e1 : η / ω * ω * co = η * co := by field_simp
    have e2 : -(η / ω) * ω * co = -(η * co) := by field_simp
    have hu : |η * co| ≤ η := by
      rw [abs_mul, abs_of_pos hη0]
      exact mul_le_of_le_one_right hη0.le hc1
    have hv : |η / ω * s| ≤ η / ω := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < η / ω)]
      exact mul_le_of_le_one_right (by positivity) hs1
    have hv' : |-(η / ω) * s| ≤ η / ω := by rwa [neg_mul, abs_neg]
    have hη2 : η ≤ q₀ / 2 := min_le_right _ _
    have hqx : q₀ ≤ |γ.q x| := hmin hx
    have g := hc (γ.q x) (η * co) (by linarith) (by linarith [hQ x hx])
    have s1 := slope (γ.p x) _ hv
    have s2 := slope (γ.p x) _ hv'
    have hwx : w ≤ (1 + γ.p x ^ 2) ^ ((3 * m + 1) / 2) := by
      refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      have := sq_le_sq' (abs_le.1 (hP x hx)).1 (abs_le.1 (hP x hx)).2
      linarith
    rw [e1, e2, ← sub_eq_add_neg (γ.q x)]
    set W := (1 + γ.p x ^ 2) ^ ((3 * m + 1) / 2)
    set X := |γ.q x + η * co| ^ (-m)
    set Y := |γ.q x - η * co| ^ (-m)
    have hX : 0 ≤ X := by positivity
    have hY : 0 ≤ Y := by positivity
    have hW : 0 < W := by positivity
    have t1 := mul_le_mul_of_nonneg_right s1 hX
    have t2 := mul_le_mul_of_nonneg_right s2 hY
    have t3 := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ lam * W)
    have t4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwx
      (by positivity : 0 ≤ 2 * c * (η * co) ^ 2)) hlam0.le
    calc lam * (2 * (W * |γ.q x| ^ (-m)) + w * (2 * c * η ^ 2) * co ^ 2)
        = lam * W * (2 * |γ.q x| ^ (-m)) + lam * (w * (2 * c * (η * co) ^ 2)) := by ring
      _ ≤ lam * W * (2 * |γ.q x| ^ (-m)) + lam * (W * (2 * c * (η * co) ^ 2)) := by linarith
      _ = lam * W * (2 * |γ.q x| ^ (-m) + 2 * c * (η * co) ^ 2) := by ring
      _ ≤ lam * W * (X + Y) := t3
      _ = lam * W * X + lam * W * Y := by ring
      _ ≤ _ := add_le_add t1 t2
  have hm0 : m < 0 := by linarith
  have i0 := γ.integrable hab.le hm0
  have i1 := γ₁.integrable hab.le hm0
  have i2 := γ₂.integrable hab.le hm0
  have i3 : IntervalIntegrable (fun x ↦ w * (2 * c * η ^ 2) * cos (ω * (x - a)) ^ 2) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hab.le (((i0.const_mul 2).add i3).const_mul lam)
    (i1.add i2) hle
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i0.const_mul 2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_wave hab k, ← hG] at h
  change lam * (2 * J m γ + G) ≤ J m γ₁ + J m γ₂ at h
  have hp : 0 < η / ω := by positivity
  rcases lt_or_ge (J m γ) (J m γ₁) with h1 | h1
  · exact ⟨γ₁, wave_ends hab γ _ k, near _ (abs_of_pos hp), h1⟩
  · exact ⟨γ₂, wave_ends hab γ _ k, near _ (by rw [abs_neg, abs_of_pos hp]), by linarith⟩

/-- For `−1/2 < m < 0` the integral is without bound too, among the curves with the same ends and
end tangents. -/
@[euler "E99, 172"]
theorem unbounded_small (hab : a < b) {m : ℝ} (hm : -(1 / 2) < m) (hm0 : m < 0) (γ : Curve a b)
    (M : ℝ) : ∃ γ' : Curve a b, SameEnds γ γ' ∧ M < J m γ' := by
  obtain ⟨P, hP0, hP⟩ := exists_bound γ.cp
  obtain ⟨Q, hQ0, hQ⟩ := exists_bound γ.cq
  set ω := freq a b 0 with hω
  have hω0 : 0 < ω := freq_pos hab 0
  have hωL : ω * (b - a) = 2 * π := by simpa using freq_end hab 0
  set u := a + π / 6 / ω with hu
  set v := a + π / 3 / ω with hv
  have hπ := pi_pos
  have huv : u < v := by
    rw [hu, hv, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hω0]
    linarith
  have hau : a ≤ u := by rw [hu]; linarith [(by positivity : 0 < π / 6 / ω)]
  have hvb : v ≤ b := by
    have h1 : π / 3 / ω ≤ b - a := by
      rw [div_le_iff₀ hω0, mul_comm, hωL]
      linarith
    linarith
  set e := 3 * m + 1 with he
  set C := min ((1 / 4 : ℝ) ^ e) (3 ^ e) * (ω / 4) ^ (-m) * (v - u) with hC
  have hC0 : 0 < C := by
    have h1 : 0 < min ((1 / 4 : ℝ) ^ e) (3 ^ e) := lt_min (by positivity) (by positivity)
    have h2 := sub_pos.2 huv
    positivity
  have ht : Filter.Tendsto (fun K : ℝ ↦ C * K ^ (2 * m + 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).const_mul_atTop hC0
  obtain ⟨K, hK, hK1, hK2, hK3⟩ := ((ht.eventually_gt_atTop M).and
    ((Filter.eventually_ge_atTop (1 : ℝ)).and ((Filter.eventually_ge_atTop (4 * P)).and
      (Filter.eventually_ge_atTop (4 * Q / ω))))).exists
  have hK0 : 0 < K := by linarith
  refine ⟨γ.wave K ω hω0.ne', wave_ends hab γ K 0, hK.trans_le ?_⟩
  set γ' := γ.wave K ω hω0.ne' with hγ'
  have hi := γ'.integrable hab.le hm0
  have hle : ∀ x ∈ Icc u v, min ((1 / 4 : ℝ) ^ e) (3 ^ e) * (ω / 4) ^ (-m) * K ^ (2 * m + 1) ≤
      Z m (γ'.p x) (γ'.q x) := by
    intro x hx
    have hxab : x ∈ Icc a b := ⟨hau.trans hx.1, hx.2.trans hvb⟩
    have a1 : π / 6 ≤ ω * (x - a) := by
      have : π / 6 / ω ≤ x - a := by linarith [hx.1]
      rwa [div_le_iff₀ hω0, mul_comm] at this
    have a2 : ω * (x - a) ≤ π / 3 := by
      have : x - a ≤ π / 3 / ω := by linarith [hx.2]
      rwa [le_div_iff₀ hω0, mul_comm] at this
    have hs : 1 / 2 ≤ sin (ω * (x - a)) := by
      rw [← sin_pi_div_six]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) a1
    have hc : 1 / 2 ≤ cos (ω * (x - a)) := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) a2
    have hs1 := sin_le_one (ω * (x - a))
    simp only [hγ', Curve.wave, Z]
    set s := sin (ω * (x - a))
    set co := cos (ω * (x - a))
    have p1 := abs_le.1 (hP x hxab)
    have q1 := abs_le.1 (hQ x hxab)
    have b1 : K / 4 ≤ γ.p x + K * s := by nlinarith
    have b2 : γ.p x + K * s ≤ 2 * K := by nlinarith
    have b3 : K * (ω / 4) ≤ |γ.q x + K * ω * co| := by
      refine le_trans ?_ (le_abs_self _)
      have h1 : 4 * Q ≤ K * ω := by rwa [div_le_iff₀ hω0] at hK3
      have h2 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ K * ω)
      linarith
    set T := √(1 + (γ.p x + K * s) ^ 2) with hT
    have hT0 : 0 < T := by positivity
    have c1 : K / 4 ≤ T := le_sqrt_of_sq_le (by nlinarith)
    have c2 : T ≤ 3 * K := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have hTe : (1 + (γ.p x + K * s) ^ 2) ^ (e / 2) = T ^ e := by
      rw [hT, sqrt_eq_rpow, ← rpow_mul (by positivity)]
      ring_nf
    have d1 : min ((1 / 4 : ℝ) ^ e) (3 ^ e) * K ^ e ≤ T ^ e := by
      rcases le_total 0 e with h | h
      · calc _ ≤ (1 / 4 : ℝ) ^ e * K ^ e :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (1 / 4 * K) ^ e := (mul_rpow (by norm_num) hK0.le).symm
          _ ≤ T ^ e := rpow_le_rpow (by positivity) (by linarith) h
      · calc _ ≤ (3 : ℝ) ^ e * K ^ e :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (3 * K) ^ e := (mul_rpow (by norm_num) hK0.le).symm
          _ ≤ T ^ e := rpow_le_rpow_of_nonpos hT0 c2 h
    have d2 : K ^ (-m) * (ω / 4) ^ (-m) ≤ |γ.q x + K * ω * co| ^ (-m) := by
      rw [← mul_rpow hK0.le (by positivity)]
      exact rpow_le_rpow (by positivity) b3 (by linarith)
    have d3 : K ^ (2 * m + 1) = K ^ e * K ^ (-m) := by
      rw [← rpow_add hK0, he]
      ring_nf
    rw [hTe, d3]
    calc _ = min ((1 / 4 : ℝ) ^ e) (3 ^ e) * K ^ e * (K ^ (-m) * (ω / 4) ^ (-m)) := by ring
      _ ≤ _ := mul_le_mul d1 d2 (by positivity) (by positivity)
  have h1 := intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
    (hi.mono_set (by rw [uIcc_of_le huv.le, uIcc_of_le hab.le]; exact Icc_subset_Icc hau hvb)) hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := intervalIntegral.integral_mono_interval hau huv.le hvb
    (Filter.Eventually.of_forall fun x ↦ Z_nonneg m (γ'.p x) (γ'.q x)) hi
  calc C * K ^ (2 * m + 1) = (v - u) * (min ((1 / 4 : ℝ) ^ e) (3 ^ e) * (ω / 4) ^ (-m) *
        K ^ (2 * m + 1)) := by rw [hC]; ring
    _ ≤ _ := h1.trans h2

/-- § 10. The elastica: `dx = yy dy/√(c⁴ − y⁴)`. -/
def IsElastica (c : ℝ) (γ : Curve a b) : Prop :=
  ∀ x ∈ Icc a b, 0 < γ.y x ∧ γ.y x < c ∧ γ.p x = √(c ^ 4 - γ.y x ^ 4) / γ.y x ^ 2

/-- The second differential on the elastica. -/
theorem elastica_q (hab : a < b) {c : ℝ} {γ : Curve a b} (h : IsElastica c γ) :
    ∀ x ∈ Icc a b, γ.q x = -(2 * c ^ 4 / γ.y x ^ 5) := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h x hx
  have hc : 0 < c ^ 4 - γ.y x ^ 4 := sub_pos.2 (pow_lt_pow_left₀ h2 h1.le (by norm_num))
  have hs := sqrt_pos.2 hc
  have d1 := (((γ.dy x hx).pow 4).const_sub (c ^ 4)).sqrt hc.ne'
  have d2 := d1.div ((γ.dy x hx).pow 2) (by simp only [Pi.pow_apply]; positivity)
  have d3 := (γ.dp x hx).congr_of_eventuallyEq_of_mem
    (f₁ := fun x ↦ √(c ^ 4 - γ.y x ^ 4) / γ.y x ^ 2)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ((h z hz).2.2).symm) hx
  have e := (uniqueDiffOn_Icc hab x hx).eq_deriv _ d3 d2
  rw [e, h3]
  have hsq := sq_sqrt hc.le
  simp only [Pi.pow_apply]
  generalize √(c ^ 4 - γ.y x ^ 4) = S at *
  rw [show c ^ 4 = S ^ 2 + γ.y x ^ 4 by linarith]
  field_simp
  push_cast
  ring

/-- § 10. On the elastica `∫ ds/r²` is `4x/cc`. -/
@[euler "E99, 172"]
theorem elastica (hab : a < b) {c : ℝ} {γ : Curve a b} (h : IsElastica c γ) :
    J (-2) γ = 4 * (b - a) / c ^ 2 := by
  have hZ : ∀ x ∈ uIcc a b, Z (-2) (γ.p x) (γ.q x) = 4 / c ^ 2 := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    obtain ⟨h1, h2, h3⟩ := h x hx
    have hc0 : 0 < c := h1.trans h2
    have hc : 0 ≤ c ^ 4 - γ.y x ^ 4 := (sub_pos.2 (pow_lt_pow_left₀ h2 h1.le (by norm_num))).le
    have h4 : 1 + γ.p x ^ 2 = (c / γ.y x) ^ 4 := by
      rw [h3, div_pow, sq_sqrt hc]
      field_simp
      ring
    rw [Z, h4, elastica_q hab h x hx, abs_neg, abs_of_pos (by positivity),
      show -(-2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, ← rpow_natCast (c / γ.y x),
      ← rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * ((3 * -2 + 1) / 2) = -((10 : ℕ) : ℝ) by norm_num,
      rpow_neg (by positivity), rpow_natCast]
    field_simp
    ring
  rw [J, intervalIntegral.integral_congr hZ, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- § 10. The elastica does not make `∫ ds/r²` a maximum, not even among the curves near to it with
the same ends and end tangents. -/
@[euler "E99, 172"]
theorem elastica_not_maximum (hab : a < b) {c : ℝ} {γ : Curve a b} (h : IsElastica c γ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ γ' : Curve a b, SameEnds γ γ' ∧ (∀ x ∈ Icc a b, |γ'.y x - γ.y x| ≤ δ ∧
      |γ'.p x - γ.p x| ≤ δ ∧ |γ'.q x - γ.q x| ≤ δ) ∧ 4 * (b - a) / c ^ 2 < J (-2) γ' := by
  rw [← elastica hab h]
  refine not_maximum hab (by norm_num) γ (fun x hx ↦ ?_) hδ
  obtain ⟨h1, h2, -⟩ := h x hx
  have hc0 : 0 < c := h1.trans h2
  rw [elastica_q hab h x hx]
  exact neg_ne_zero.2 (by positivity)

/-! ### What the curves found are -/

/-- The function of the slope for which the integral has the form `∫ |du/dx|^(−m) dx`. -/
noncomputable def U (m p : ℝ) : ℝ := ∫ t in (0 : ℝ)..p, (1 + t ^ 2) ^ (-((3 * m + 1) / (2 * m)))

theorem hasStrictDerivAt_U (m p : ℝ) :
    HasStrictDerivAt (U m) ((1 + p ^ 2) ^ (-((3 * m + 1) / (2 * m)))) p :=
  ((by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2).rpow_const fun _ ↦
    Or.inl (by positivity)).integral_hasStrictDerivAt 0 p

theorem strictMono_U (m : ℝ) : StrictMono (U m) :=
  strictMono_of_hasDerivAt_pos (fun p ↦ (hasStrictDerivAt_U m p).hasDerivAt) fun _ ↦ by positivity

/-- The differential of `U` along a curve. -/
noncomputable def Curve.v (m : ℝ) (γ : Curve a b) (x : ℝ) : ℝ :=
  (1 + γ.p x ^ 2) ^ (-((3 * m + 1) / (2 * m))) * γ.q x

theorem Curve.hasDerivWithinAt_U (m : ℝ) (γ : Curve a b) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ U m (γ.p x)) (γ.v m x) (Icc a b) x :=
  (hasStrictDerivAt_U m (γ.p x)).hasDerivAt.comp_hasDerivWithinAt x (γ.dp x hx)

theorem Curve.cv (m : ℝ) (γ : Curve a b) : ContinuousOn (γ.v m) (Icc a b) :=
  (((γ.cp.pow 2).const_add 1).rpow_const fun x _ ↦
    Or.inl (by simp only [Pi.pow_apply]; positivity)).mul γ.cq

theorem Curve.integral_v (hab : a ≤ b) (m : ℝ) (γ : Curve a b) :
    ∫ x in a..b, γ.v m x = U m (γ.p b) - U m (γ.p a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun _ hx ↦ (γ.hasDerivWithinAt_U m hx).continuousWithinAt)
    (fun _ hx ↦ (γ.hasDerivWithinAt_U m (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2))
    ((γ.cv m).intervalIntegrable_of_Icc hab)

/-- `rᵐ ds = |dU/dx|^(−m) dx`. -/
theorem Z_eq_v {m : ℝ} (hm : m ≠ 0) (γ : Curve a b) (x : ℝ) :
    Z m (γ.p x) (γ.q x) = |γ.v m x| ^ (-m) := by
  have h : 0 < 1 + γ.p x ^ 2 := by positivity
  rw [Curve.v, abs_mul, abs_of_pos (rpow_pos_of_pos h _), mul_rpow (by positivity) (abs_nonneg _),
    ← rpow_mul h.le, Z]
  congr 2
  field_simp

/-- The curves Euler finds: `Aq = (1 + pp)^((3m+1)/2m)`. -/
def IsExtremal (m A : ℝ) (γ : Curve a b) : Prop :=
  ∀ x ∈ Icc a b, A * γ.q x = (1 + γ.p x ^ 2) ^ ((3 * m + 1) / (2 * m))

/-- On these curves, and only on them, `U` grows uniformly with the abscissa. -/
@[euler "E99, 170"]
theorem isExtremal_iff {m A : ℝ} {γ : Curve a b} :
    IsExtremal m A γ ↔ ∀ x ∈ Icc a b, A * γ.v m x = 1 := by
  refine forall₂_congr fun x _ ↦ ?_
  have h := rpow_pos_of_pos (by positivity : 0 < 1 + γ.p x ^ 2) ((3 * m + 1) / (2 * m))
  rw [Curve.v, rpow_neg (by positivity), mul_left_comm, inv_mul_eq_one₀ h.ne']
  exact eq_comm

/-- Two curves with the same tangents at the ends. -/
def SameTangents (γ γ' : Curve a b) : Prop := γ'.p a = γ.p a ∧ γ'.p b = γ.p b

theorem IsExtremal.ne_zero (hab : a ≤ b) {m A : ℝ} {γ : Curve a b} (h : IsExtremal m A γ) :
    A ≠ 0 := by
  rintro rfl
  simpa using isExtremal_iff.1 h a (left_mem_Icc.2 hab)

/-- `∫ rᵐ ds` in terms of `A dU/dx`, which is `1` on Euler's curve. -/
theorem J_eq {m A : ℝ} (hm : m ≠ 0) (hA : A ≠ 0) (γ : Curve a b) :
    J m γ = |A| ^ m * ∫ x in a..b, |A * γ.v m x| ^ (-m) := by
  rw [J, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have h := abs_pos.2 hA
  rw [Z_eq_v hm, abs_mul, mul_rpow h.le (abs_nonneg _), ← mul_assoc, ← rpow_add h, add_neg_cancel,
    rpow_zero, one_mul]

/-- On Euler's curve `∫ rᵐ ds` is `|A|^m` times the difference of the abscissae. -/
@[euler "E99, 170"]
theorem IsExtremal.J_eq (hab : a ≤ b) {m A : ℝ} (hm : m ≠ 0) {γ : Curve a b}
    (h : IsExtremal m A γ) : J m γ = |A| ^ m * (b - a) := by
  rw [E099.J_eq hm (h.ne_zero hab)]
  have h1 : ∀ x ∈ uIcc a b, |A * γ.v m x| ^ (-m) = 1 := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    rw [isExtremal_iff.1 h x hx, abs_one, one_rpow]
  rw [intervalIntegral.integral_congr h1]
  simp

/-- The mean of `A dU/dx` is `1` on every curve with the end tangents of Euler's. -/
theorem IsExtremal.integral_v (hab : a ≤ b) {m A : ℝ} {γ γ' : Curve a b} (h : IsExtremal m A γ)
    (ht : SameTangents γ γ') : ∫ x in a..b, (1 + -m * (A * γ'.v m x - 1)) = b - a := by
  have h1 : ∫ x in a..b, A * γ.v m x = b - a := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le hab] at hx
      exact isExtremal_iff.1 h x hx]
    simp
  rw [intervalIntegral.integral_const_mul, γ.integral_v hab, ← ht.1, ← ht.2,
    ← γ'.integral_v hab] at h1
  have i1 := ((γ'.cv m).intervalIntegrable_of_Icc (μ := volume) hab).const_mul A
  have ic (c : ℝ) : IntervalIntegrable (fun _ ↦ c) volume a b := intervalIntegrable_const
  rw [intervalIntegral.integral_add (ic 1) ((i1.sub (ic 1)).const_mul (-m)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i1 (ic 1),
    intervalIntegral.integral_const_mul, h1]
  simp

/-- Two of Euler's curves with the same constant and the same tangent at the beginning have the same
slope everywhere. -/
theorem IsExtremal.slope_eq {m A : ℝ} {γ γ' : Curve a b} (h : IsExtremal m A γ)
    (h' : IsExtremal m A γ') (ha : γ'.p a = γ.p a) : ∀ x ∈ Icc a b, γ'.p x = γ.p x := by
  intro x hx
  have hA := h.ne_zero (hx.1.trans hx.2)
  refine (strictMono_U m).injective (eq_of_has_deriv_right_eq (f' := fun _ ↦ A⁻¹)
    (f := fun x ↦ U m (γ'.p x)) (g := fun x ↦ U m (γ.p x)) ?_ ?_
    (fun z hz ↦ (γ'.hasDerivWithinAt_U m hz).continuousWithinAt)
    (fun z hz ↦ (γ.hasDerivWithinAt_U m hz).continuousWithinAt) (by simp only [ha]) x hx)
  · intro z hz
    have e : γ'.v m z = A⁻¹ :=
      eq_inv_of_mul_eq_one_right (isExtremal_iff.1 h' z (Ico_subset_Icc_self hz))
    rw [← e]
    exact ((γ'.hasDerivWithinAt_U m (Ico_subset_Icc_self hz)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hz))
  · intro z hz
    have e : γ.v m z = A⁻¹ :=
      eq_inv_of_mul_eq_one_right (isExtremal_iff.1 h z (Ico_subset_Icc_self hz))
    rw [← e]
    exact ((γ.hasDerivWithinAt_U m (Ico_subset_Icc_self hz)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hz))

theorem continuousOn_power {m : ℝ} (A : ℝ) (γ : Curve a b)
    (h : m < 0 ∨ ∀ x ∈ Icc a b, 0 < A * γ.q x) :
    ContinuousOn (fun x ↦ |A * γ.v m x| ^ (-m)) (Icc a b) := by
  refine ((γ.cv m).const_mul A).abs.rpow_const fun x hx ↦ ?_
  rcases h with h | h
  · exact Or.inr (by linarith)
  · refine Or.inl (abs_pos.2 ?_).ne'
    have := h x hx
    rw [Curve.v, mul_left_comm]
    positivity

/-- If the power lies above its tangent, Euler's curve gives the least integral. -/
theorem IsExtremal.least (hab : a < b) {m A : ℝ} (hm : m ≠ 0) {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ')
    (hc : m < 0 ∨ ∀ x ∈ Icc a b, 0 < A * γ'.q x)
    (hp : ∀ x ∈ Icc a b, A * γ'.v m x ≠ 1 →
      1 + -m * (A * γ'.v m x - 1) < |A * γ'.v m x| ^ (-m)) :
    J m γ ≤ J m γ' ∧ (J m γ' = J m γ → ∀ x ∈ Icc a b, γ'.p x = γ.p x) := by
  have hA : 0 < |A| ^ m := rpow_pos_of_pos (abs_pos.2 (h.ne_zero hab.le)) m
  rw [h.J_eq hab.le hm, E099.J_eq hm (h.ne_zero hab.le) γ', ← h.integral_v hab.le ht]
  by_cases hall : ∀ x ∈ Icc a b, A * γ'.v m x = 1
  · refine ⟨le_of_eq ?_, fun _ ↦ h.slope_eq (isExtremal_iff.2 hall) ht.1⟩
    refine congrArg _ (intervalIntegral.integral_congr fun x hx ↦ ?_)
    rw [uIcc_of_le hab.le] at hx
    simp [hall x hx]
  · push Not at hall
    obtain ⟨z, hz, hz1⟩ := hall
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (((((γ'.cv m).const_mul A).sub continuousOn_const).const_mul (-m)).const_add 1)
      (continuousOn_power A γ' hc)
      (fun x hx ↦ by
        by_cases e : A * γ'.v m x = 1
        · simp [e]
        · exact (hp x (Ioc_subset_Icc_self hx) e).le) ⟨z, hz, hp z hz hz1⟩
    have hlt' := mul_lt_mul_of_pos_left hlt hA
    exact ⟨hlt'.le, fun e ↦ absurd e hlt'.ne'⟩

/-- § 10. For `m < −1` the curve found gives the least value of `∫ rᵐ ds`, not the greatest, among
all the curves with the same end tangents, wherever their ends lie on the same two ordinates; and it
is the only one, but for a shift along the ordinates. -/
@[euler "E99, 172"]
theorem IsExtremal.minimum (hab : a < b) {m A : ℝ} (hm : m < -1) {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ') :
    J m γ ≤ J m γ' ∧ (J m γ' = J m γ → ∀ x ∈ Icc a b, γ'.p x = γ.p x) := by
  refine h.least hab (by linarith) ht (Or.inl (by linarith)) fun x _ hne ↦ ?_
  generalize A * γ'.v m x = s at *
  rcases le_or_gt 0 s with hs | hs
  · have := one_add_mul_self_lt_rpow_one_add (s := s - 1) (by linarith) (sub_ne_zero.2 hne)
      (by linarith : 1 < -m)
    rw [abs_of_nonneg hs]
    rwa [add_sub_cancel] at this
  · have : 0 ≤ |s| ^ (-m) := by positivity
    nlinarith

/-- § 9. For `m > 0` the curve found gives the least value among the curves with the same end
tangents whose curvature is never nought and lies on the same side. -/
@[euler "E99, 171"]
theorem IsExtremal.minimum_of_pos (hab : a < b) {m A : ℝ} (hm : 0 < m) {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ') (hc : ∀ x ∈ Icc a b, 0 < A * γ'.q x) :
    J m γ ≤ J m γ' ∧ (J m γ' = J m γ → ∀ x ∈ Icc a b, γ'.p x = γ.p x) := by
  refine h.least hab hm.ne' ht (Or.inr hc) fun x hx hne ↦ ?_
  have hs : 0 < A * γ'.v m x := by
    have := hc x hx
    rw [Curve.v, mul_left_comm]
    positivity
  generalize A * γ'.v m x = s at *
  rw [abs_of_pos hs, rpow_def_of_pos hs]
  have h1 := log_lt_sub_one_of_pos hs hne
  have h2 := add_one_le_exp (log s * -m)
  nlinarith [mul_pos hm (sub_pos.2 h1)]

/-- § 10. For `−1 < m < 0` the curve found does give the greatest value, but only among the curves
with the same end tangents and without inflexion. -/
@[euler "E99, 172"]
theorem IsExtremal.maximum (hab : a < b) {m A : ℝ} (hm : -1 < m) (hm0 : m < 0) {γ γ' : Curve a b}
    (h : IsExtremal m A γ) (ht : SameTangents γ γ') (hc : ∀ x ∈ Icc a b, 0 ≤ A * γ'.q x) :
    J m γ' ≤ J m γ ∧ (J m γ' = J m γ → ∀ x ∈ Icc a b, γ'.p x = γ.p x) := by
  have hA : 0 < |A| ^ m := rpow_pos_of_pos (abs_pos.2 (h.ne_zero hab.le)) m
  have hp : ∀ x ∈ Icc a b, A * γ'.v m x ≠ 1 →
      |A * γ'.v m x| ^ (-m) < 1 + -m * (A * γ'.v m x - 1) := fun x hx hne ↦ by
    have hs : 0 ≤ A * γ'.v m x := by
      have := hc x hx
      rw [Curve.v, mul_left_comm]
      positivity
    have := rpow_one_add_lt_one_add_mul_self (s := A * γ'.v m x - 1) (by linarith)
      (sub_ne_zero.2 hne) (by linarith : 0 < -m) (by linarith)
    rw [abs_of_nonneg hs]
    rwa [add_sub_cancel] at this
  rw [h.J_eq hab.le hm0.ne, E099.J_eq hm0.ne (h.ne_zero hab.le) γ',
    ← h.integral_v hab.le ht]
  by_cases hall : ∀ x ∈ Icc a b, A * γ'.v m x = 1
  · refine ⟨le_of_eq ?_, fun _ ↦ h.slope_eq (isExtremal_iff.2 hall) ht.1⟩
    refine congrArg _ (intervalIntegral.integral_congr fun x hx ↦ ?_)
    rw [uIcc_of_le hab.le] at hx
    simp [hall x hx]
  · push Not at hall
    obtain ⟨z, hz, hz1⟩ := hall
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (continuousOn_power A γ' (Or.inl hm0))
      (((((γ'.cv m).const_mul A).sub continuousOn_const).const_mul (-m)).const_add 1)
      (fun x hx ↦ by
        by_cases e : A * γ'.v m x = 1
        · simp [e]
        · exact (hp x (Ioc_subset_Icc_self hx) e).le) ⟨z, hz, hp z hz hz1⟩
    have hlt' := mul_lt_mul_of_pos_left hlt hA
    exact ⟨hlt'.le, fun e ↦ absurd e hlt'.ne⟩

/-- The elastica of § 10 is the curve found for `m = −2`, with `A = −c/2`. -/
@[euler "E99, 172"]
theorem IsElastica.isExtremal (hab : a < b) {c : ℝ} {γ : Curve a b} (h : IsElastica c γ) :
    IsExtremal (-2) (-(c / 2)) γ := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h x hx
  have hc0 : 0 < c := h1.trans h2
  have hc : 0 ≤ c ^ 4 - γ.y x ^ 4 := (sub_pos.2 (pow_lt_pow_left₀ h2 h1.le (by norm_num))).le
  have h4 : 1 + γ.p x ^ 2 = (c / γ.y x) ^ 4 := by
    rw [h3, div_pow, sq_sqrt hc]
    field_simp
    ring
  rw [h4, elastica_q hab h x hx, ← rpow_natCast (c / γ.y x), ← rpow_mul (by positivity),
    show ((4 : ℕ) : ℝ) * ((3 * -2 + 1) / (2 * -2)) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
  field_simp

/-- § 10. The elastica gives the least `∫ ds/r²`, not the greatest, among all the curves over the
same abscissae with the same end tangents. -/
@[euler "E99, 172"]
theorem elastica_minimum (hab : a < b) {c : ℝ} {γ γ' : Curve a b} (h : IsElastica c γ)
    (ht : SameTangents γ γ') : 4 * (b - a) / c ^ 2 ≤ J (-2) γ' := by
  rw [← elastica hab h]
  exact ((h.isExtremal hab).minimum hab (by norm_num) ht).1

/-- The curves found exist, with any two different tangents at the ends. -/
@[euler "E99, 170"]
theorem exists_isExtremal (hab : a < b) (m y₀ : ℝ) {p₀ p₁ : ℝ} (hp : p₀ ≠ p₁) :
    ∃ (γ : Curve a b) (A : ℝ), IsExtremal m A γ ∧ γ.y a = y₀ ∧ γ.p a = p₀ ∧ γ.p b = p₁ := by
  have hL := (sub_pos.2 hab).ne'
  set k := (U m p₁ - U m p₀) / (b - a) with hk
  have hk0 : k ≠ 0 := div_ne_zero (sub_ne_zero.2 fun e ↦ hp ((strictMono_U m).injective e).symm) hL
  let u : ℝ → ℝ := fun x ↦ U m p₀ + k * (x - a)
  have hu (x : ℝ) : HasDerivAt u k x := by
    exact ((((hasDerivAt_id' x).sub_const a).const_mul k).const_add (U m p₀)).congr_deriv
      (mul_one k)
  let g := Function.invFun (U m)
  have hg : ∀ p, g (U m p) = p := Function.leftInverse_invFun (strictMono_U m).injective
  have cU : Continuous (U m) :=
    continuous_iff_continuousAt.2 fun p ↦ (hasStrictDerivAt_U m p).hasDerivAt.continuousAt
  have dg (p : ℝ) : HasDerivAt g ((1 + p ^ 2) ^ ((3 * m + 1) / (2 * m))) (U m p) := by
    have := ((hasStrictDerivAt_U m p).to_local_left_inverse (by positivity)
      (Filter.Eventually.of_forall hg)).hasDerivAt
    rwa [rpow_neg (by positivity), inv_inv] at this
  have ub : u b = U m p₁ := by
    simp only [u, hk]
    field_simp
    ring
  have ua : u a = U m p₀ := by simp [u]
  have hs : ∀ x ∈ Icc a b, ∃ p, U m p = u x := by
    intro x hx
    have hr := isPreconnected_range cU
    refine hr.ordConnected.uIcc_subset ⟨p₀, rfl⟩ ⟨p₁, rfl⟩ ?_
    rw [← ua, ← ub]
    rcases le_total 0 k with h | h
    · exact Icc_subset_uIcc ⟨by simp only [u]; nlinarith [hx.1], by simp only [u]; nlinarith [hx.2]⟩
    · exact Icc_subset_uIcc' ⟨by simp only [u]; nlinarith [hx.2],
        by simp only [u]; nlinarith [hx.1]⟩
  have dp : ∀ x ∈ Icc a b,
      HasDerivAt (fun x ↦ g (u x)) ((1 + g (u x) ^ 2) ^ ((3 * m + 1) / (2 * m)) * k) x := by
    intro x hx
    obtain ⟨p, e⟩ := hs x hx
    have h1 := dg p
    rw [e] at h1
    have h2 : g (u x) = p := by rw [← e, hg]
    rw [h2]
    exact h1.comp x (hu x)
  have cp : ContinuousOn (fun x ↦ g (u x)) (Icc a b) :=
    fun x hx ↦ (dp x hx).continuousAt.continuousWithinAt
  refine ⟨⟨fun x ↦ y₀ + ∫ t in a..x, g (u t), fun x ↦ g (u x),
    fun x ↦ (1 + g (u x) ^ 2) ^ ((3 * m + 1) / (2 * m)) * k, ?_,
    fun x hx ↦ (dp x hx).hasDerivWithinAt, ?_⟩, k⁻¹, ?_, by simp, ?_, ?_⟩
  · intro x hx
    have := Fact.mk hx
    exact (intervalIntegral.integral_hasDerivWithinAt_right
      ((cp.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      (cp.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (cp x hx)).const_add y₀
  · exact (((cp.pow 2).const_add 1).rpow_const fun x _ ↦
      Or.inl (by simp only [Pi.pow_apply]; positivity)).mul continuousOn_const
  · intro x _
    simp only
    field_simp
  · simp only [ua, hg]
  · simp only [ub, hg]

end Euler.E099
