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
# Euler, E414: the excentricity of the disturbing planet and the aphelion (§ CII, p. 77)

Leonhard Euler, « Investigatio perturbationum quibus planetarum motus ob actionem eorum mutuam
afficiuntur », Recueil des pièces qui ont remporté les prix de l'Académie royale des sciences 8
(1771), prize of 1756.

**What the pages state.** § LXXV (pp. 57–58) has the motions of the two planets, § LXXIX (p. 60) and
§ LXXXI (p. 61) the forces `M` and `N`, § LXXXV (p. 64) the motion of the aphelion of the disturbed
planet, `(n i b²/k) (M (2 sin v + ½ k sin 2v) − N cos v) dω`. § CII (p. 77) concludes that the
excentricity `e` of the disturbing planet « nihil ad motum aphelii conferre ».

**What this file proves.** Averaged over both orbits, the formula of § LXXXV does depend on `e`. If
the disturbing planet is the farther one, and the two aphelia are not at right angles, the part due
to `e` grows beyond every limit when the excentricity `k` of the disturbed orbit diminishes
(`page_77`): it is then as `cos D`, where `D` is the distance of the aphelia, divided by `k`
(`tendsto_mean`, `total_excentric`, `K_cos_neg`). With `e = 0` nothing
of that size appears (`total_round`). The reason is that a ring of matter acts the more strongly on
the disturbed planet the nearer it is (`act_strictMono`), which comes from the series of
`(1 − z)^(−3/2)`.

**Limits.** The formula of § LXXXV is taken as given, with the denominator `k`; the print has
`f³ k`, by a slip that the transcription notes. `M` and `N` are the whole expressions, not cut off
at the first powers. The mean is the double one, over the times of both orbits; that it is the mean
in time supposes the periods incommensurable, and is not proved here. The case where the disturbing
planet is the nearer one is not treated.
-/

namespace Euler.E414

open Real Filter Topology MeasureTheory

/-! ### The powers of the distance in a series -/

/-- The coefficients of `(1 − z)^(−3/2)`. -/
noncomputable def coef : ℕ → ℝ
  | 0 => 1
  | n + 1 => coef n * (n + 3 / 2) / (n + 1)

theorem coef_pos (n : ℕ) : 0 < coef n := by
  induction n with
  | zero => simp [coef]
  | succ n ih => rw [coef]; positivity

theorem coef_eq (n : ℕ) : (coef n : ℂ) = Ring.choose (((3 / 2 : ℝ) : ℂ) + n - 1) n := by
  rw [← Ring.multichoose_eq]
  induction n with
  | zero => simp [coef]
  | succ n ih =>
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (((3 / 2 : ℝ) : ℂ)) n
    have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (((3 / 2 : ℝ) : ℂ)) (n + 1)
    rw [Polynomial.ascPochhammer_smeval_eq_eval] at h1 h2
    rw [ascPochhammer_succ_eval, ← h1, ← ih, Nat.factorial_succ] at h2
    simp only [nsmul_eq_mul] at h2
    have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h4 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h5 : ((n : ℂ) + 1) * Ring.multichoose (((3 / 2 : ℝ) : ℂ)) (n + 1) =
        coef n * (((3 / 2 : ℝ) : ℂ) + n) := by
      apply mul_left_cancel₀ h3
      push_cast at h2 ⊢
      linear_combination h2
    rw [coef]
    push_cast at h5 ⊢
    rw [div_eq_iff h4]
    linear_combination -h5

theorem hasSum_coef {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (coef n : ℂ) * z ^ n) (1 / (1 - z) ^ (((3 / 2 : ℝ) : ℂ))) := by
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (((3 / 2 : ℝ) : ℂ))).hasSum
    (y := z) (by simpa [← ofReal_norm] using hz)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul, ← coef_eq] at h
  exact h

theorem summable_coef {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : Summable fun n => coef n * s ^ n := by
  have := (hasSum_coef (z := (s : ℂ)) (by simpa [abs_of_nonneg h0] using h1)).summable.norm
  refine this.congr fun n => ?_
  simp [abs_of_pos (coef_pos n), abs_of_nonneg h0]

/-- The number on the circle. -/
noncomputable def ex (k : ℤ) (h : ℝ) : ℂ := Complex.exp ((k * h : ℝ) * Complex.I)

theorem norm_ex (k : ℤ) (h : ℝ) : ‖ex k h‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_ex (k : ℤ) : Continuous (ex k) := by unfold ex; fun_prop

theorem ex_add (k l : ℤ) (h : ℝ) : ex k h * ex l h = ex (k + l) h := by
  rw [ex, ex, ex, ← Complex.exp_add]; congr 1; push_cast; ring

theorem integral_ex (k : ℤ) : ∫ h in (0 : ℝ)..2 * π, ex k h = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · simp [hk, ex]
  · have hc : (k * Complex.I : ℂ) ≠ 0 := by simp [hk]
    have hd (s : ℝ) : HasDerivAt (fun s : ℝ => ex k s / (k * Complex.I)) (ex k s) s := by
      have h1 : HasDerivAt (fun s : ℝ => k * s) k s := by
        simpa using (hasDerivAt_id' s).const_mul (k : ℝ)
      refine (((h1.ofReal_comp.mul_const Complex.I).cexp).div_const _).congr_deriv ?_
      push_cast
      rw [mul_div_assoc, div_self hc, mul_one, ex]
      push_cast; rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((continuous_ex k).intervalIntegrable _ _)]
    have : ex k (2 * π) = ex k 0 := by
      rw [ex, ex, Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [this, sub_self, Complex.ofReal_zero]

/-- `(1 − s e^{ih})^(−3/2)`. -/
noncomputable def G (s h : ℝ) : ℂ := 1 / (1 - s * ex 1 h) ^ (((3 / 2 : ℝ) : ℂ))

theorem hasSum_G {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (h : ℝ) :
    HasSum (fun n : ℕ => ((coef n * s ^ n : ℝ) : ℂ) * ex n h) (G s h) := by
  have := hasSum_coef (z := s * ex 1 h) (by simpa [norm_ex, abs_of_nonneg h0] using h1)
  refine this.congr_fun fun n => ?_
  have : ex 1 h ^ n = ex n h := by
    rw [ex, ex, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [mul_pow, this]; push_cast; ring

theorem continuous_G {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : Continuous (G s) := by
  have : G s = fun h => ∑' n : ℕ, ((coef n * s ^ n : ℝ) : ℂ) * ex n h :=
    funext fun h => (hasSum_G h0 h1 h).tsum_eq.symm
  rw [this]
  refine continuous_tsum (fun n => continuous_const.mul (continuous_ex n)) (summable_coef h0 h1)
    fun n h => ?_
  rw [norm_mul, norm_ex, mul_one, Complex.norm_real, norm_eq_abs,
    abs_of_nonneg (mul_nonneg (coef_pos n).le (pow_nonneg h0 n))]

/-- Term by term. -/
theorem hasSum_integral {a : ℕ → ℝ} (ha : Summable a) {f : ℕ → ℝ → ℂ}
    {g : ℝ → ℂ} (cf : ∀ n, Continuous (f n)) (hf : ∀ n h, ‖f n h‖ ≤ a n)
    (hg : ∀ h, HasSum (fun n => f n h) (g h)) :
    HasSum (fun n => ∫ h in (0 : ℝ)..2 * π, f n h) (∫ h in (0 : ℝ)..2 * π, g h) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => a n)
    (fun n => (cf n).aestronglyMeasurable) (fun n => Eventually.of_forall fun h _ => hf n h)
    (Eventually.of_forall fun _ _ => ha) intervalIntegrable_const
    (Eventually.of_forall fun h _ => hg h)

theorem integral_G {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (k : ℕ) :
    ∫ h in (0 : ℝ)..2 * π, G s h * ex (-k) h = 2 * π * (coef k * s ^ k : ℝ) := by
  have pos (n : ℕ) : 0 ≤ coef n * s ^ n := mul_nonneg (coef_pos n).le (pow_nonneg h0 n)
  have H := hasSum_integral (summable_coef h0 h1)
    (f := fun n h => ((coef n * s ^ n : ℝ) : ℂ) * ex n h * ex (-k) h)
    (fun n => (continuous_const.mul (continuous_ex _)).mul (continuous_ex _))
    (fun n h => by
      rw [norm_mul, norm_mul, norm_ex, norm_ex, mul_one, mul_one, Complex.norm_real, norm_eq_abs,
        abs_of_nonneg (pos n)])
    (fun h => (hasSum_G h0 h1 h).mul_right (ex (-k) h))
  refine H.unique ?_
  have e (n : ℕ) : ∫ h in (0 : ℝ)..2 * π, ((coef n * s ^ n : ℝ) : ℂ) * ex n h * ex (-k) h =
      if n = k then 2 * π * ((coef k * s ^ k : ℝ) : ℂ) else 0 := by
    simp only [mul_assoc, ex_add]
    rw [intervalIntegral.integral_const_mul, integral_ex]
    by_cases hn : n = k
    · subst hn; simp; ring
    · have : ¬((n : ℤ) + -(k : ℤ) = 0) := by omega
      rw [ite_eq_right this, ite_eq_right hn, Complex.ofReal_zero, mul_zero]
  simp only [e]
  exact hasSum_ite_eq k _

/-- The square of the distance, that of the farther planet being 1. -/
noncomputable def sq (s h : ℝ) : ℝ := 1 - 2 * s * cos h + s ^ 2

theorem sq_pos {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (h : ℝ) : 0 < sq s h := by
  have : (1 - s) ^ 2 ≤ sq s h := by unfold sq; nlinarith [cos_le_one h]
  exact (pow_pos (by linarith) 2).trans_le this

theorem norm_G {s : ℝ} (h : ℝ) : ‖G s h‖ ^ 2 = 1 / √(sq s h) ^ 3 := by
  have e : ‖1 - s * ex 1 h‖ = √(sq s h) := by
    rw [← sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1
    simp only [ex, Int.cast_one, one_mul, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, sq]
    linear_combination s ^ 2 * sin_sq_add_cos_sq h
  rw [G, norm_div, norm_one, Complex.norm_cpow_real, e, div_pow, one_pow, ← rpow_natCast,
    ← rpow_mul (sqrt_nonneg _), ← rpow_natCast]
  norm_num

/-- The integrals of `cos jh` over the cube of the distance. -/
noncomputable def J (j : ℕ) (s : ℝ) : ℝ := ∫ h in (0 : ℝ)..2 * π, cos (j * h) / √(sq s h) ^ 3

theorem hasSum_J {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (j : ℕ) :
    HasSum (fun n => 2 * π * (coef n * coef (n + j) * s ^ (2 * n + j))) (J j s) := by
  have pos (n : ℕ) : 0 ≤ coef n * s ^ n := mul_nonneg (coef_pos n).le (pow_nonneg h0 n)
  obtain ⟨C, hC⟩ : ∃ C, ∀ h, ‖G s h‖ ≤ C := by
    refine ⟨∑' n, coef n * s ^ n, fun h => ?_⟩
    rw [← (hasSum_G h0 h1 h).tsum_eq]
    refine tsum_of_norm_bounded (summable_coef h0 h1).hasSum fun n => ?_
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, norm_eq_abs, abs_of_nonneg (pos n)]
  have H := hasSum_integral ((summable_coef h0 h1).mul_right C)
    (f := fun n h => ((coef n * s ^ n : ℝ) : ℂ) * (G s h * ex (-((n + j : ℕ) : ℤ)) h))
    (g := fun h => ((‖G s h‖ ^ 2 : ℝ) : ℂ) * ex (-j) h)
    (fun n => continuous_const.mul ((continuous_G h0 h1).mul (continuous_ex _)))
    (fun n h => by
      rw [norm_mul, norm_mul, norm_ex, mul_one, Complex.norm_real, norm_eq_abs,
        abs_of_nonneg (pos n)]
      exact mul_le_mul_of_nonneg_left (hC h) (pos n))
    (fun h => by
      have c := ((Complex.hasSum_conj'.2 (hasSum_G h0 h1 h))).mul_left (G s h * ex (-j) h)
      have e1 : G s h * ex (-j) h * (starRingEnd ℂ) (G s h) =
          ((‖G s h‖ ^ 2 : ℝ) : ℂ) * ex (-j) h := by
        rw [mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e1] at c
      refine c.congr_fun fun n => ?_
      have e2 : (starRingEnd ℂ) (ex n h) = ex (-n) h := by
        rw [ex, ex, ← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      have e3 : ex (-((n + j : ℕ) : ℤ)) h = ex (-j) h * ex (-n) h := by
        rw [ex_add]; congr 1; push_cast; ring
      rw [map_mul, Complex.conj_ofReal, e2, e3]
      ring)
  have R := Complex.hasSum_re H
  have e4 : (∫ h in (0 : ℝ)..2 * π, ((‖G s h‖ ^ 2 : ℝ) : ℂ) * ex (-j) h).re = J j s := by
    have ci : IntervalIntegrable (fun h => ((‖G s h‖ ^ 2 : ℝ) : ℂ) * ex (-j) h) volume 0 (2 * π) :=
      ((Complex.continuous_ofReal.comp ((continuous_G h0 h1).norm.pow 2)).mul
        (continuous_ex _)).intervalIntegrable _ _
    have := Complex.reCLM.intervalIntegral_comp_comm ci
    simp only [Complex.reCLM_apply] at this
    rw [← this, J]
    refine intervalIntegral.integral_congr fun h _ => ?_
    simp only [Complex.re_ofReal_mul, ex, Complex.exp_ofReal_mul_I_re, norm_G]
    rw [show ((-(j : ℤ) : ℤ) : ℝ) * h = -(j * h) by push_cast; ring, cos_neg]
    ring
  rw [e4] at R
  refine R.congr_fun fun n => ?_
  rw [intervalIntegral.integral_const_mul, integral_G h0 h1]
  rw [Complex.re_ofReal_mul, show (2 * π * ((coef (n + j) * s ^ (n + j) : ℝ) : ℂ)) =
    ((2 * π * (coef (n + j) * s ^ (n + j)) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  ring

/-- What the ring of the disturbing planet does. -/
noncomputable def act (s : ℝ) : ℝ :=
  ∫ h in (0 : ℝ)..2 * π, (2 * sin h ^ 2 - s * cos h + cos h ^ 2) / √(sq s h) ^ 3

theorem continuous_J {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun h => f h / √(sq s h) ^ 3 := by
  refine hf.div (by unfold sq; fun_prop) fun h => ?_
  exact pow_ne_zero 3 (sqrt_pos.2 (sq_pos h0 h1 h)).ne'

theorem act_eq {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    act s = 3 / 2 * J 0 s - s * J 1 s - 1 / 2 * J 2 s := by
  have c (j : ℕ) : IntervalIntegrable (fun h => cos (j * h) / √(sq s h) ^ 3) volume 0 (2 * π) :=
    (continuous_J h0 h1 (by fun_prop)).intervalIntegrable _ _
  rw [J, J, J, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((c 0).const_mul _)
    ((c 1).const_mul _), ← intervalIntegral.integral_sub
    (((c 0).const_mul _).sub ((c 1).const_mul _)) ((c 2).const_mul _), act]
  refine intervalIntegral.integral_congr fun h _ => ?_
  simp only [Nat.cast_zero, zero_mul, cos_zero, Nat.cast_one, one_mul, Nat.cast_ofNat, cos_two_mul]
  linear_combination 2 / √(sq s h) ^ 3 * sin_sq_add_cos_sq h

/-- The coefficients of `act`. -/
noncomputable def d (n : ℕ) : ℝ :=
  3 / 2 * coef (n + 1) ^ 2 - coef n * coef (n + 1) - 1 / 2 * (coef n * coef (n + 2))

theorem d_pos (n : ℕ) : 0 < d n := by
  have h := coef_pos n
  have e1 : coef (n + 1) = coef n * (n + 3 / 2) / (n + 1) := rfl
  have e2 : coef (n + 2) = coef (n + 1) * (n + 1 + 3 / 2) / (n + 1 + 1) := by
    rw [coef]; push_cast; rfl
  have : d n = coef n ^ 2 * ((n + 3 / 2) * (n + 5 / 2) / (2 * (n + 1) ^ 2 * (n + 2))) := by
    rw [d, e2, e1]; field_simp; ring
  rw [this]; positivity

theorem hasSum_act {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) :
    HasSum (fun n => 2 * π * (d n * s ^ (2 * n + 2))) (act s - 3 * π) := by
  have a0 := (hasSum_nat_add_iff' 1).2 (hasSum_J h0 h1 0)
  have a := ((a0.mul_left (3 / 2)).sub ((hasSum_J h0 h1 1).mul_left s)).sub
    ((hasSum_J h0 h1 2).mul_left (1 / 2))
  have e : act s - 3 * π = 3 / 2 * (J 0 s - ∑ i ∈ Finset.range 1,
      2 * π * (coef i * coef (i + 0) * s ^ (2 * i + 0))) - s * J 1 s - 1 / 2 * J 2 s := by
    rw [act_eq h0 h1]; simp [coef]; ring
  rw [e]
  refine a.congr_fun fun n => ?_
  simp only [d, add_zero]
  ring

/-- The action of the ring grows as it comes nearer. -/
theorem act_strictMono {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t < 1) : act s < act t := by
  have a := hasSum_act h0 (hst.trans h1)
  have b := hasSum_act (h0.trans hst.le) h1
  have hp (n : ℕ) : s ^ (2 * n + 2) < t ^ (2 * n + 2) := pow_lt_pow_left₀ hst h0 (by omega)
  have := hasSum_lt (i := 0) (fun n => ?_) ?_ a b
  · linarith
  · have := d_pos n; have := hp n; gcongr
  · have := d_pos 0; have := hp 0; gcongr

/-! ### The formula of § LXXXV -/

/-- The distances from the Sun: semi-parameter `b`, excentricity `k`, and `v` counted from the
aphelion. -/
noncomputable def orb (b k v : ℝ) : ℝ := b / (1 - k * cos v)

/-- The square of the distance of the two planets; `h` is the angle between them. -/
noncomputable def zz (x y h : ℝ) : ℝ := x ^ 2 - 2 * x * y * cos h + y ^ 2

/-- **p. 60, § LXXIX**. -/
noncomputable def M (x y h : ℝ) : ℝ := y * sin h / √(zz x y h) ^ 3 - sin h / y ^ 2

/-- **p. 61, § LXXXI**. -/
noncomputable def N (x y h : ℝ) : ℝ := (x - y * cos h) / √(zz x y h) ^ 3 + cos h / y ^ 2

/-- **p. 64, § LXXXV**: the bracket in the motion of the aphelion. -/
noncomputable def E (k x y v h : ℝ) : ℝ :=
  M x y h * (2 * sin v + 1 / 2 * k * sin (2 * v)) - N x y h * cos v

/-- The bracket, summed over the times of both orbits: in equal times each planet sweeps equal
areas, so that the times are as `x² dv` and `y² du`. The angle between the planets is
`v − u − D`, where `D` is the distance of the two aphelia. -/
noncomputable def total (b c k e D : ℝ) : ℝ := ∫ u in (0 : ℝ)..2 * π, ∫ v in (0 : ℝ)..2 * π,
  E k (orb b k v) (orb c e u) v (v - u - D) * orb b k v ^ 2 * orb c e u ^ 2

/-- The mean motion of the aphelion of the disturbed planet: the mean over both orbits of
`(n i b²/k) (M (2 sin v + ½ k sin 2v) − N cos v)`. -/
noncomputable def meanMotion (n i b c k e D : ℝ) : ℝ := n * i * b ^ 2 / k * (total b c k e D /
  ((∫ v in (0 : ℝ)..2 * π, orb b k v ^ 2) * ∫ u in (0 : ℝ)..2 * π, orb c e u ^ 2))

theorem den_pos {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) (v : ℝ) : 0 < 1 - k * cos v := by
  nlinarith [cos_le_one v]

theorem orb_pos {b k : ℝ} (hb : 0 < b) (h0 : 0 ≤ k) (h1 : k < 1) (v : ℝ) : 0 < orb b k v :=
  div_pos hb (den_pos h0 h1 v)

theorem orb_le {b k : ℝ} (hb : 0 < b) (h0 : 0 ≤ k) (h1 : k < 1) (v : ℝ) :
    orb b k v ≤ b / (1 - k) := by
  unfold orb
  have := cos_le_one v
  have : 0 < 1 - k := by linarith
  gcongr
  nlinarith

theorem le_orb {b k : ℝ} (hb : 0 < b) (h0 : 0 ≤ k) (h1 : k < 1) (v : ℝ) :
    b / (1 + k) ≤ orb b k v := by
  unfold orb
  have := neg_one_le_cos v
  have := den_pos h0 h1 v
  gcongr
  nlinarith

theorem zz_pos {x y : ℝ} (hx : 0 < x) (h : x < y) (t : ℝ) : 0 < zz x y t := by
  have : (y - x) ^ 2 ≤ zz x y t := by
    unfold zz; nlinarith [cos_le_one t, mul_pos hx (hx.trans h)]
  exact (pow_pos (by linarith) 2).trans_le this

theorem continuous_E {X : Type*} [TopologicalSpace X] {k x y v h : X → ℝ} (ck : Continuous k)
    (cx : Continuous x) (cy : Continuous y) (cv : Continuous v) (ch : Continuous h)
    (hy : ∀ t, y t ≠ 0) (hz : ∀ t, 0 < zz (x t) (y t) (h t)) :
    Continuous fun t => E (k t) (x t) (y t) (v t) (h t) := by
  have c : Continuous fun t => √(zz (x t) (y t) (h t)) ^ 3 := by unfold zz; fun_prop
  have n1 (t : X) : √(zz (x t) (y t) (h t)) ^ 3 ≠ 0 := pow_ne_zero 3 (sqrt_pos.2 (hz t)).ne'
  have n2 (t : X) : y t ^ 2 ≠ 0 := pow_ne_zero 2 (hy t)
  have cM : Continuous fun t => M (x t) (y t) (h t) := by
    unfold M
    exact ((by fun_prop : Continuous fun t => y t * sin (h t)).div c n1).sub
      ((by fun_prop : Continuous fun t => sin (h t)).div (by fun_prop) n2)
  have cN : Continuous fun t => N (x t) (y t) (h t) := by
    unfold N
    exact ((by fun_prop : Continuous fun t => x t - y t * cos (h t)).div c n1).add
      ((by fun_prop : Continuous fun t => cos (h t)).div (by fun_prop) n2)
  unfold E
  fun_prop

/-! ### The orbit of the disturbed planet nearly round -/

theorem sqrt_zz {b y : ℝ} (hy : 0 < y) (h : ℝ) : √(zz b y h) = y * √(sq (b / y) h) := by
  have : zz b y h = y ^ 2 * sq (b / y) h := by rw [zz, sq]; field_simp; ring
  rw [this, sqrt_mul (sq_nonneg y), sqrt_sq hy.le]

/-- The part of the bracket that does not change sign with the angle. -/
theorem even_part {b y : ℝ} (hb : 0 < b) (h : b < y) (t : ℝ) :
    y ^ 2 * (2 * M b y t * sin t - N b y t * cos t) =
      (2 * sin t ^ 2 - b / y * cos t + cos t ^ 2) / √(sq (b / y) t) ^ 3 -
        (2 * sin t ^ 2 + cos t ^ 2) := by
  have hy := hb.trans h
  have hs := sqrt_pos.2 (sq_pos (div_pos hb hy).le ((div_lt_one hy).2 h) t)
  rw [M, N, sqrt_zz hy]
  generalize √(sq (b / y) t) = r at *
  field_simp
  ring

theorem integral_odd {f : ℝ → ℝ} (h : ∀ t, f (2 * π - t) = -f t) :
    ∫ t in (0 : ℝ)..2 * π, f t = 0 := by
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) f (2 * π)
  simp only [h, intervalIntegral.integral_neg, sub_self, sub_zero] at this
  linarith

/-- One place of the disturbing planet; the disturbed one goes round. -/
theorem inner {b y θ : ℝ} (hb : 0 < b) (h : b < y) :
    ∫ v in (0 : ℝ)..2 * π, E 0 b y v (v - θ) * b ^ 2 * y ^ 2 =
      b ^ 2 * cos θ * (act (b / y) - 3 * π) := by
  have hy := hb.trans h
  have s0 := (div_pos hb hy).le
  have s1 := (div_lt_one hy).2 h
  let f : ℝ → ℝ := fun t => E 0 b y (t + θ) t * b ^ 2 * y ^ 2
  have pf : Function.Periodic f (2 * π) := fun t => by
    simp only [f, E, M, N, zz, show t + 2 * π + θ = t + θ + 2 * π by ring, cos_add_two_pi,
      sin_add_two_pi, zero_mul, mul_zero]
  have cE : Continuous fun t => E 0 b y t t :=
    continuous_E continuous_const continuous_const continuous_const continuous_id continuous_id
      (fun _ => hy.ne') (zz_pos hb h)
  have cE' : Continuous fun t => E 0 b y (t + π / 2) t :=
    continuous_E continuous_const continuous_const continuous_const (by fun_prop) continuous_id
      (fun _ => hy.ne') (zz_pos hb h)
  have e1 : ∫ v in (0 : ℝ)..2 * π, E 0 b y v (v - θ) * b ^ 2 * y ^ 2 =
      ∫ t in (0 : ℝ)..2 * π, f t := by
    have := intervalIntegral.integral_comp_sub_right (a := 0) (b := 2 * π) f θ
    simp only [f, sub_add_cancel] at this
    rw [this]
    have p := pf.intervalIntegral_add_eq (0 - θ) 0
    rw [show 0 - θ + 2 * π = 2 * π - θ by ring, zero_add] at p
    exact p
  have e2 (t : ℝ) : f t = b ^ 2 * cos θ * (y ^ 2 * E 0 b y t t) +
      b ^ 2 * sin θ * (y ^ 2 * E 0 b y (t + π / 2) t) := by
    simp only [f, E, zero_mul, mul_zero, sin_add, cos_add, cos_pi_div_two, sin_pi_div_two]
    ring
  have odd : ∫ t in (0 : ℝ)..2 * π, y ^ 2 * E 0 b y (t + π / 2) t = 0 := by
    refine integral_odd fun t => ?_
    simp only [E, M, N, zz, zero_mul, mul_zero, sin_add, cos_add, cos_pi_div_two, sin_pi_div_two,
      sin_two_pi_sub, cos_two_pi_sub]
    ring
  have even : ∫ t in (0 : ℝ)..2 * π, y ^ 2 * E 0 b y t t = act (b / y) - 3 * π := by
    have e3 (t : ℝ) : y ^ 2 * E 0 b y t t =
        (2 * sin t ^ 2 - b / y * cos t + cos t ^ 2) / √(sq (b / y) t) ^ 3 -
          (2 * sin t ^ 2 + cos t ^ 2) := by
      rw [← even_part hb h, E]; ring
    simp only [e3]
    rw [intervalIntegral.integral_sub
      ((continuous_J s0 s1 (by fun_prop)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => 2 * sin t ^ 2 + cos t ^ 2).intervalIntegrable _ _),
      act]
    congr 1
    have e4 (t : ℝ) : 2 * sin t ^ 2 + cos t ^ 2 = 1 + sin t ^ 2 := by
      linear_combination sin_sq_add_cos_sq t
    simp only [e4]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ => sin t ^ 2).intervalIntegrable _ _), integral_sin_sq]
    simp
    ring
  rw [e1]
  simp only [e2]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun t =>
      b ^ 2 * cos θ * (y ^ 2 * E 0 b y t t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t =>
      b ^ 2 * sin θ * (y ^ 2 * E 0 b y (t + π / 2) t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul (b ^ 2 * cos θ),
    intervalIntegral.integral_const_mul (b ^ 2 * sin θ), odd, even, mul_zero, add_zero]

/-- The action of the ring at the place `u` of the disturbing planet. -/
noncomputable def K (b c e u : ℝ) : ℝ := act (b / orb c e u) - 3 * π

theorem total_zero {b c e : ℝ} (D : ℝ) (hb : 0 < b) (hc : 0 < c) (h0 : 0 ≤ e) (h1 : e < 1)
    (h : b < c / (1 + e)) :
    total b c 0 e D = ∫ u in (0 : ℝ)..2 * π, b ^ 2 * cos (u + D) * K b c e u := by
  refine intervalIntegral.integral_congr fun u _ => ?_
  have e1 (v : ℝ) : orb b 0 v = b := by simp [orb]
  simp only [e1, show ∀ v, v - u - D = v - (u + D) from fun v => by ring]
  exact inner hb (h.trans_le (le_orb hc h0 h1 u))

theorem ratio (b : ℝ) {c e u : ℝ} (hc : 0 < c) (h0 : 0 ≤ e) (h1 : e < 1) :
    b / orb c e u = b * (1 - e * cos u) / c := by
  have := (den_pos h0 h1 u).ne'
  rw [orb]; field_simp

theorem continuous_K {b c e : ℝ} (hb : 0 < b) (hc : 0 < c) (h0 : 0 ≤ e) (h1 : e < 1)
    (h : b < c / (1 + e)) : Continuous (K b c e) := by
  unfold K act
  refine Continuous.sub ?_ continuous_const
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
  have cs : Continuous fun p : ℝ × ℝ => b / orb c e p.1 := by
    simp only [ratio b hc h0 h1]; fun_prop
  refine Continuous.div (by fun_prop) (by unfold sq; fun_prop) fun p => ?_
  have hy := orb_pos hc h0 h1 p.1
  exact pow_ne_zero 3 (sqrt_pos.2 (sq_pos (div_pos hb hy).le
    ((div_lt_one hy).2 (h.trans_le (le_orb hc h0 h1 p.1))) p.2)).ne'

/-- With a round orbit of the disturbing planet nothing remains. -/
theorem total_round {b c : ℝ} (D : ℝ) (hb : 0 < b) (h : b < c) : total b c 0 0 D = 0 := by
  rw [total_zero D hb (hb.trans h) le_rfl one_pos (by simpa using h)]
  have : ∀ u, b ^ 2 * cos (u + D) * K b c 0 u = b ^ 2 * (act (b / c) - 3 * π) * cos (u + D) :=
    fun u => by simp only [K, orb, zero_mul, sub_zero, div_one]; ring
  simp only [this]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun u => cos u), integral_cos, zero_add, add_comm,
    sin_add_two_pi, sub_self, mul_zero]

/-- The disturbing planet acts more strongly in its perihelion. -/
theorem K_cos_neg {b c e : ℝ} (hb : 0 < b) (hc : 0 < c) (h0 : 0 < e) (h1 : e < 1)
    (h : b < c / (1 + e)) : ∫ u in (0 : ℝ)..2 * π, cos u * K b c e u < 0 := by
  have cK := continuous_K hb hc h0.le h1 h
  have pK (u : ℝ) : K b c e (u + 2 * π) = K b c e u := by simp only [K, orb, cos_add_two_pi]
  have per : Function.Periodic (fun u => cos u * K b c e u) (2 * π) := fun u => by
    simp only [cos_add_two_pi, pK]
  have lt {u v : ℝ} (huv : cos u < cos v) : K b c e v < K b c e u := by
    have hy := orb_pos hc h0.le h1 v
    have hy' := orb_pos hc h0.le h1 u
    have := act_strictMono (div_pos hb hy).le (t := b / orb c e u) (by
      rw [ratio b hc h0.le h1, ratio b hc h0.le h1]; gcongr)
      ((div_lt_one hy').2 (h.trans_le (le_orb hc h0.le h1 u)))
    unfold K; linarith
  have shift : ∫ u in (0 : ℝ)..2 * π, cos u * K b c e u =
      ∫ u in (0 : ℝ)..2 * π, -(cos u * K b c e (u + π)) := by
    have := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun u => cos u * K b c e u) π
    have p := per.intervalIntegral_add_eq (0 + π) 0
    rw [show 0 + π + 2 * π = 2 * π + π by ring, zero_add (2 * π)] at p
    rw [← p, ← this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [cos_add_pi]; ring
  have pos : 0 < ∫ u in (0 : ℝ)..2 * π, cos u * (K b c e (u + π) - K b c e u) := by
    refine intervalIntegral.integral_pos (by positivity) (by fun_prop) (fun u _ => ?_)
      ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    · rcases lt_trichotomy (cos u) 0 with hu | hu | hu
      · have := lt (u := u) (v := u + π) (by rw [cos_add_pi]; linarith)
        nlinarith
      · rw [hu, zero_mul]
      · have := lt (u := u + π) (v := u) (by rw [cos_add_pi]; linarith)
        nlinarith
    · have := lt (u := 0 + π) (v := 0) (by rw [cos_add_pi, cos_zero]; norm_num)
      rw [cos_zero]; linarith
  have i1 : IntervalIntegrable (fun u => cos u * K b c e u) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun u => cos u * K b c e u).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u => -(cos u * K b c e (u + π))) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun u => -(cos u * K b c e (u + π))).intervalIntegrable _ _
  have add := intervalIntegral.integral_add i1 i2
  rw [← shift] at add
  have : ∫ u in (0 : ℝ)..2 * π, (cos u * K b c e u + -(cos u * K b c e (u + π))) =
      -∫ u in (0 : ℝ)..2 * π, cos u * (K b c e (u + π) - K b c e u) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  linarith

/-- With an excentric orbit a part remains, as the cosine of the distance of the aphelia. -/
theorem total_excentric {b c e : ℝ} (D : ℝ) (hb : 0 < b) (hc : 0 < c) (h0 : 0 ≤ e) (h1 : e < 1)
    (h : b < c / (1 + e)) :
    total b c 0 e D = b ^ 2 * cos D * ∫ u in (0 : ℝ)..2 * π, cos u * K b c e u := by
  have cK := continuous_K hb hc h0 h1 h
  have odd : ∫ u in (0 : ℝ)..2 * π, sin u * K b c e u = 0 := by
    refine integral_odd fun u => ?_
    simp only [K, orb, sin_two_pi_sub, cos_two_pi_sub]; ring
  have e1 (u : ℝ) : b ^ 2 * cos (u + D) * K b c e u =
      b ^ 2 * cos D * (cos u * K b c e u) - b ^ 2 * sin D * (sin u * K b c e u) := by
    rw [cos_add]; ring
  rw [total_zero D hb hc h0 h1 h]
  simp only [e1]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun u =>
      b ^ 2 * cos D * (cos u * K b c e u)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u =>
      b ^ 2 * sin D * (sin u * K b c e u)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, odd, mul_zero,
    sub_zero]

/-- The sums change continuously with the excentricity `k` of the disturbed orbit. -/
theorem tendsto_total {b c e : ℝ} (D : ℝ) (hb : 0 < b) (hc : 0 < c) (h0 : 0 ≤ e) (h1 : e < 1)
    (h : b < c / (1 + e)) :
    Tendsto (fun k => total b c k e D) (𝓝[>] 0) (𝓝 (total b c 0 e D)) := by
  have hr : b / (c / (1 + e)) < 1 := (div_lt_one (by positivity)).2 h
  have hr0 : 0 < b / (c / (1 + e)) := by positivity
  set k₀ := (1 - b / (c / (1 + e))) / 2 with hk
  have k0 : 0 < k₀ := by rw [hk]; linarith
  have k1 : k₀ < 1 := by rw [hk]; linarith
  have k2 : b / (1 - k₀) < c / (1 + e) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← div_lt_iff₀ (by positivity)]
    rw [hk]; linarith
  let κ : ℝ → ℝ := fun k => max 0 (min k k₀)
  have cκ : Continuous κ := by fun_prop
  have κ0 (k : ℝ) : 0 ≤ κ k := le_max_left _ _
  have κ1 (k : ℝ) : κ k ≤ k₀ := max_le k0.le (min_le_right _ _)
  have κ2 (k : ℝ) : κ k < 1 := (κ1 k).trans_lt k1
  have key : Continuous fun k => total b c (κ k) e D := by
    unfold total
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) v => E (κ p.1) (orb b (κ p.1) v) (orb c e p.2) v (v - p.2 - D) *
        orb b (κ p.1) v ^ 2 * orb c e p.2 ^ 2) ?_ 0 (2 * π)
    have cx : Continuous fun q : (ℝ × ℝ) × ℝ => orb b (κ q.1.1) q.2 := by
      unfold orb
      exact continuous_const.div (by fun_prop) fun q => (den_pos (κ0 _) (κ2 _) _).ne'
    have cy : Continuous fun q : (ℝ × ℝ) × ℝ => orb c e q.1.2 := by
      unfold orb
      exact continuous_const.div (by fun_prop) fun q => (den_pos h0 h1 _).ne'
    refine ((continuous_E (cκ.comp (by fun_prop)) cx cy continuous_snd (by fun_prop)
      (fun q => (orb_pos hc h0 h1 _).ne') fun q => zz_pos (orb_pos hb (κ0 _) (κ2 _) _) ?_ _).mul
      (cx.pow 2)).mul (cy.pow 2)
    refine (orb_le hb (κ0 _) (κ2 _) _).trans_lt
      (lt_of_le_of_lt ?_ (k2.trans_le (le_orb hc h0 h1 _)))
    have := κ1 q.1.1
    have : 0 < 1 - k₀ := by linarith
    gcongr
  have lim := (key.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have z : κ 0 = 0 := by simp [κ, k0.le]
  rw [z] at lim
  refine lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT k0] with k hk'
  have : κ k = k := by simp only [κ]; rw [min_eq_left hk'.2.le, max_eq_right hk'.1.le]
  rw [this]

theorem tendsto_time (b : ℝ) :
    Tendsto (fun k => ∫ v in (0 : ℝ)..2 * π, orb b k v ^ 2) (𝓝[>] 0) (𝓝 (2 * π * b ^ 2)) := by
  let κ : ℝ → ℝ := fun k => max 0 (min k (1 / 2))
  have cκ : Continuous κ := by fun_prop
  have κ0 (k : ℝ) : 0 ≤ κ k := le_max_left _ _
  have κ2 (k : ℝ) : κ k < 1 :=
    (max_le (by norm_num) (min_le_right _ _) : κ k ≤ 1 / 2).trans_lt (by norm_num)
  have key : Continuous fun k => ∫ v in (0 : ℝ)..2 * π, orb b (κ k) v ^ 2 := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π)
    unfold orb
    exact (continuous_const.div (by fun_prop) fun q => (den_pos (κ0 _) (κ2 _) _).ne').pow 2
  have lim := (key.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have z : ∫ v in (0 : ℝ)..2 * π, orb b (κ 0) v ^ 2 = 2 * π * b ^ 2 := by simp [κ, orb]
  rw [z] at lim
  refine lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk'
  have : κ k = k := by simp only [κ]; rw [min_eq_left hk'.2.le, max_eq_right hk'.1.le]
  rw [this]

/-- `k` times the mean motion of the aphelion, when `k` diminishes. -/
theorem tendsto_mean (n i : ℝ) {b c e : ℝ} (D : ℝ) (hb : 0 < b) (hc : 0 < c) (h0 : 0 ≤ e)
    (h1 : e < 1) (h : b < c / (1 + e)) :
    Tendsto (fun k => k * meanMotion n i b c k e D) (𝓝[>] 0) (𝓝 (n * i * b ^ 2 *
      (total b c 0 e D / (2 * π * b ^ 2 * ∫ u in (0 : ℝ)..2 * π, orb c e u ^ 2)))) := by
  have hY : 0 < ∫ u in (0 : ℝ)..2 * π, orb c e u ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable ?_ _ _)
      (fun u => pow_pos (orb_pos hc h0 h1 u) 2) (by positivity)
    unfold orb
    exact (continuous_const.div (by fun_prop) fun q => (den_pos h0 h1 _).ne').pow 2
  refine (((tendsto_total D hb hc h0 h1 h).div ((tendsto_time b).mul_const _)
    (by positivity)).const_mul (n * i * b ^ 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  rw [meanMotion, ← mul_assoc, mul_div_cancel₀ _ hk.ne']
  rfl

/-- **p. 77, § CII**: « excentricitatem planetæ perturbantis e nihil ad motum aphelii conferre » is
false. Let the disturbing planet be the farther one, with the excentricity `e`, and let the aphelia
not be at right angles. When the excentricity `k` of the disturbed orbit diminishes, the part of the
mean motion of its aphelion that is due to `e` grows beyond every limit. -/
@[euler "E414, 77"]
theorem page_77 {n i b c e D : ℝ} (hn : n ≠ 0) (hi : i ≠ 0) (hb : 0 < b) (h0 : 0 < e) (h1 : e < 1)
    (h : b < c / (1 + e)) (hD : cos D ≠ 0) :
    Tendsto (fun k => |meanMotion n i b c k e D - meanMotion n i b c k 0 D|) (𝓝[>] 0) atTop := by
  have hc : 0 < c := by
    by_contra hc
    have : c / (1 + e) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by linarith)
    linarith
  have hbc : b < c := h.trans_le (div_le_self hc.le (by linarith))
  have a := tendsto_mean n i D hb hc h0.le h1 h
  have a' := tendsto_mean n i D hb hc le_rfl one_pos (by simpa using hbc)
  rw [total_round D hb hbc, zero_div, mul_zero] at a'
  have hY : 0 < ∫ u in (0 : ℝ)..2 * π, orb c e u ^ 2 := by
    refine intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable ?_ _ _)
      (fun u => pow_pos (orb_pos hc h0.le h1 u) 2) (by positivity)
    unfold orb
    exact (continuous_const.div (by fun_prop) fun q => (den_pos h0.le h1 _).ne').pow 2
  have hT : total b c 0 e D ≠ 0 := by
    rw [total_excentric D hb hc h0.le h1 h]
    exact mul_ne_zero (mul_ne_zero (by positivity) hD) (K_cos_neg hb hc h0 h1 h).ne
  have hW : n * i * b ^ 2 *
      (total b c 0 e D / (2 * π * b ^ 2 * ∫ u in (0 : ℝ)..2 * π, orb c e u ^ 2)) - 0 ≠ 0 := by
    rw [sub_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn hi) (by positivity))
      (div_ne_zero hT (by positivity))
  have t := ((a.sub a').abs.pos_mul_atTop (abs_pos.2 hW) tendsto_inv_nhdsGT_zero)
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  rw [← mul_sub, abs_mul, abs_of_pos hk]
  field_simp

end Euler.E414
