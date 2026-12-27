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
# Euler, E503: the sums in the time of the pendulum near the top (§§ 21–28, pp. 172–176)

Leonhard Euler, « De motu oscillatorio penduli cujuscunque, dum arcus datae amplitudinis
absolvit », Acta Academiae Scientiarum Imperialis Petropolitanae 1777: II (1780), pp. 159–182.

**What the pages state.** For a pendulum that starts near the top, Euler writes the time of the
descent in columns (§ 21). The second column is `cos α` times
`1/2² + 1·3/(2·4²) + 1·3·5/(2·4·6²) + …`, whose sum he finds to be `log 2` (§ 22). The third is
`cos α sin² α` times `1·3²/(2²·4²) + 1·3·5²/(2·4²·6²) + …`, whose sum is `¾ log 2` (§ 27). For the
fourth, `cos α sin⁴ α` times `1·3²·5²/(2²·4²·6²) + 1·3·5²·7²/(2·4²·6²·8²) + …`, he says that the
calculation would be much more laborious, and that « satis probabile videtur » that the sum is
again of the form `β log 2`, `β` being a fraction smaller than `¾` (§ 28).

**What this file proves.** The two sums are right (`hasSum_second`, `hasSum_third`). The fourth
column has the sum `(41/64) log 2 - 1/128` (`hasSum_fourth`), and this is not a rational multiple
of `log 2` (`fourth_ne_rat_mul_log_two`): what seemed probable to Euler is false. The proof needs
that `log 2` is irrational (`irrational_log_two`), which is well known.

**Conventions.** `w m` is `1·3·5⋯(2m-1) / (2·4·6⋯2m)`. The term of a column that comes from the
line of `sin^(2m) α` in § 21 has the number `m`, so that the columns begin at `m = 1`, `2` and `3`;
the first two terms of each are compared with the printed ones.

**Limits.** That the time of the descent is the sum of the columns (§§ 15–21) is proved in
`Euler.Analysis.E503Descent`.
-/

open Real Set Filter Finset MeasureTheory
open scoped Topology Nat

namespace Euler.E503

/-! ### The irrationality of `log 2` -/

/-- `(x (1 - x))^N / N!`. -/
noncomputable def bump (N : ℕ) (x : ℝ) : ℝ := (x * (1 - x)) ^ N / N !

/-- The integral of `bump N x * exp (p x)` from `0` to `1`. -/
noncomputable def J (p : ℝ) (N : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, bump N x * exp (p * x)

theorem bump_continuous (N : ℕ) : Continuous (bump N) := by unfold bump; fun_prop

theorem hasDerivAt_bump (N : ℕ) (x : ℝ) :
    HasDerivAt (bump (N + 1)) (bump N x * (1 - 2 * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).congr_deriv
      (by simp; ring)
  refine ((h1.pow (N + 1)).div_const ((N + 1)! : ℝ)).congr_deriv ?_
  have h2 : (N ! : ℝ) ≠ 0 := by positivity
  rw [bump, Nat.factorial_succ]
  push_cast
  field_simp

theorem hasDerivAt_exp_mul (p x : ℝ) : HasDerivAt (fun y ↦ exp (p * y)) (p * exp (p * x)) x :=
  (((hasDerivAt_id x).const_mul p).exp).congr_deriv (by simp; ring)

theorem bump_succ (N : ℕ) (x : ℝ) : (N + 1) * bump (N + 1) x = bump N x * (x * (1 - x)) := by
  have h2 : (N ! : ℝ) ≠ 0 := by positivity
  rw [bump, bump, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem J_rec (p : ℝ) (N : ℕ) : p ^ 2 * J p (N + 2) = J p N - (4 * N + 6) * J p (N + 1) := by
  have hc (N : ℕ) : IntervalIntegrable (fun x ↦ bump N x * exp (p * x)) volume 0 1 :=
    ((bump_continuous N).mul (by fun_prop)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x ↦ (bump (N + 1) x * (1 - 2 * x) - p * bump (N + 2) x) * exp (p * x))
    (f' := fun x ↦ bump N x * exp (p * x) - (4 * N + 6) * (bump (N + 1) x * exp (p * x))
      - p ^ 2 * (bump (N + 2) x * exp (p * x))) (fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by simp)
        refine ((((hasDerivAt_bump N x).mul h1).sub
          ((hasDerivAt_bump (N + 1) x).const_mul p)).mul
          (hasDerivAt_exp_mul p x)).congr_deriv ?_
        simp only [Pi.mul_apply, Pi.sub_apply]
        linear_combination (4 * exp (p * x)) * bump_succ N x)
      ((((hc N).sub ((hc (N + 1)).const_mul _)).sub ((hc (N + 2)).const_mul _)))
  rw [intervalIntegral.integral_sub ((hc N).sub ((hc (N + 1)).const_mul _))
    ((hc (N + 2)).const_mul _), intervalIntegral.integral_sub (hc N) ((hc (N + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [bump] at h
  simp only [J, bump]
  simp at h
  linarith

theorem J_zero (p : ℝ) : p * J p 0 = exp p - 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x ↦ exp (p * x)) (f' := fun x ↦ p * exp (p * x))
    (fun x _ ↦ hasDerivAt_exp_mul p x) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  simp [J, bump, h]

theorem J_one (p : ℝ) : p ^ 3 * J p 1 = (p - 2) * exp p + p + 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x ↦ (p ^ 2 * (x * (1 - x)) - p * (1 - 2 * x) - 2) * exp (p * x))
    (f' := fun x ↦ p ^ 3 * (bump 1 x * exp (p * x))) (fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ p ^ 2 * (y * (1 - y)) - p * (1 - 2 * y) - 2)
          (p ^ 2 * (1 - 2 * x) + 2 * p) x := by
        have h2 := (hasDerivAt_id x)
        refine ((((h2.mul (h2.const_sub 1)).const_mul (p ^ 2)).sub
          (((h2.const_mul 2).const_sub 1).const_mul p)).sub_const 2).congr_deriv ?_
        simp
        ring
      refine (h1.mul (hasDerivAt_exp_mul p x)).congr_deriv ?_
      simp only [bump, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      ring)
    ((continuous_const.mul ((bump_continuous 1).mul (by fun_prop))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h
  rw [J, h]
  simp
  ring

theorem J_int {p : ℕ} {e : ℤ} (he : exp p = e) (N : ℕ) :
    (∃ z : ℤ, (p : ℝ) ^ (2 * N + 1) * J p N = z) ∧
      ∃ z : ℤ, (p : ℝ) ^ (2 * N + 3) * J p (N + 1) = z := by
  induction N with
  | zero =>
    refine ⟨⟨e - 1, ?_⟩, ⟨(p - 2) * e + p + 2, ?_⟩⟩
    · rw [mul_zero, zero_add, pow_one, J_zero, he]
      push_cast
      ring
    · rw [mul_zero, zero_add, zero_add, J_one, he]
      push_cast
      ring
  | succ N ih =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := ih
    refine ⟨⟨b, by rw [← hb]; ring_nf⟩, ⟨p ^ 2 * a - (4 * N + 6) * b, ?_⟩⟩
    push_cast
    rw [← ha, ← hb]
    linear_combination (p : ℝ) ^ (2 * N + 3) * J_rec p N

theorem J_pos (p : ℝ) (N : ℕ) : 0 < J p N := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (((bump_continuous N).mul (by fun_prop)).intervalIntegrable _ _) (fun x hx ↦ ?_) one_pos
  have h1 : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  unfold bump
  positivity

theorem J_le {p : ℝ} (hp : 0 ≤ p) (N : ℕ) : J p N ≤ exp p / N ! := by
  have h := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
    (μ := volume)
    (((bump_continuous N).mul (by fun_prop : Continuous fun x ↦ exp (p * x))).intervalIntegrable
      _ _) (intervalIntegrable_const (c := exp p / N !)) (fun x hx ↦ by
        have h1 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
        have h2 : (x * (1 - x)) ^ N ≤ 1 := pow_le_one₀ h1 (by nlinarith [hx.1, hx.2])
        have h3 : exp (p * x) ≤ exp p := exp_le_exp.2 (mul_le_of_le_one_right hp hx.2)
        calc bump N x * exp (p * x) ≤ 1 / N ! * exp p := by
              unfold bump
              gcongr
          _ = exp p / N ! := by ring)
  simpa [J] using h

/-- **`log 2` is irrational.** -/
theorem irrational_log_two : Irrational (log 2) := by
  rintro ⟨r, hr⟩
  have hr0 : 0 < r := by
    have := log_pos one_lt_two
    rw [← hr] at this
    exact_mod_cast this
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 hr0.le)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hr0.ne' (Rat.num_eq_zero.1 (by simpa using hp))
  have he : exp p = ((2 ^ r.den : ℕ) : ℤ) := by
    have h1 : (p : ℝ) = r.den * log 2 := by
      have h2 : (r.num : ℝ) = r * r.den := by exact_mod_cast (Rat.mul_den_eq_num r).symm
      rw [hp] at h2
      rw [← hr, mul_comm, ← h2]
      simp
    rw [h1, exp_natCast_mul, exp_log two_pos]
    push_cast
    rfl
  have h0 := (FloorSemiring.tendsto_pow_div_factorial_atTop ((p : ℝ) ^ 2)).const_mul
    ((p : ℝ) * exp p)
  rw [mul_zero] at h0
  obtain ⟨N, hN⟩ := (h0.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨z, hz⟩ := (J_int he N).1
  have hpp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have h1 : (0 : ℝ) < z := hz ▸ mul_pos (by positivity) (J_pos _ _)
  have h2 : (z : ℝ) < 1 := by
    rw [← hz]
    calc (p : ℝ) ^ (2 * N + 1) * J p N ≤ p ^ (2 * N + 1) * (exp p / N !) := by
          gcongr
          exact J_le hpp.le N
      _ = p * exp p * ((p ^ 2) ^ N / N !) := by ring
      _ < 1 := hN
  have h3 : 0 < z := by exact_mod_cast h1
  have h4 : z < 1 := by exact_mod_cast h2
  omega

/-! ### The columns -/

/-- `1·3·5⋯(2m-1) / (2·4·6⋯2m)`. -/
noncomputable def w (m : ℕ) : ℝ := ∏ i ∈ range m, (2 * (i : ℝ) + 1) / (2 * i + 2)

/-- The terms of the second column. -/
noncomputable def second (m : ℕ) : ℝ := w m / (2 * m)

/-- The terms of the third column. -/
noncomputable def third (m : ℕ) : ℝ := w m * (2 * m - 1) / (2 * m * (2 * m - 2))

/-- The terms of the fourth column. -/
noncomputable def fourth (m : ℕ) : ℝ :=
  w m * ((2 * m - 1) * (2 * m - 3)) / (2 * m * (2 * m - 2) * (2 * m - 4))

/-- The first terms as printed in **§ 22**, **§ 23** and **§ 21**. -/
@[euler "E503, 172-173"]
theorem printed_terms :
    (second 1 = 1 / 2 ^ 2 ∧ second 2 = 1 * 3 / (2 * 4 ^ 2)) ∧
    (third 2 = 1 * 3 ^ 2 / (2 ^ 2 * 4 ^ 2) ∧ third 3 = 1 * 3 * 5 ^ 2 / (2 * 4 ^ 2 * 6 ^ 2)) ∧
    (fourth 3 = 1 * 3 ^ 2 * 5 ^ 2 / (2 ^ 2 * 4 ^ 2 * 6 ^ 2) ∧
      fourth 4 = 1 * 3 * 5 ^ 2 * 7 ^ 2 / (2 * 4 ^ 2 * 6 ^ 2 * 8 ^ 2)) := by
  norm_num [second, third, fourth, w, prod_range_succ]

theorem w_pos (m : ℕ) : 0 < w m := prod_pos fun i _ ↦ by positivity

theorem w_succ (m : ℕ) : w (m + 1) = w m * ((2 * m + 1) / (2 * m + 2)) := prod_range_succ _ _

theorem w_sq_le (m : ℕ) : w m ^ 2 * (2 * m + 1) ≤ 1 := by
  induction m with
  | zero => simp [w]
  | succ m ih =>
    have h : ((2 * (m : ℝ) + 1) / (2 * m + 2)) ^ 2 * (2 * (m + 1 : ℝ) + 1) ≤ 2 * m + 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [w_succ, mul_pow, mul_assoc]
    push_cast
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ih

theorem tendsto_w : Tendsto w atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ w m ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ sq_nonneg _) (fun m ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [le_div_iff₀ (by positivity)]
    nlinarith [w_sq_le m, sq_nonneg (w m), (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
      mul_nonneg (sq_nonneg (w m)) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h2 := h1.sqrt
  simpa [sqrt_sq (w_pos _).le] using h2

/-- A series of nonnegative terms `G n - G (n + 1)`, with `G` tending to `0`. -/
theorem hasSum_telescope {t G : ℕ → ℝ} (h0 : ∀ n, 0 ≤ t n) (h : ∀ n, t n = G n - G (n + 1))
    (hG : Tendsto G atTop (𝓝 0)) : HasSum t (G 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg h0]
  simp_rw [h, sum_range_sub']
  simpa using hG.const_sub (G 0)

theorem summable_second : Summable fun n ↦ second (n + 1) := by
  have h := (hasSum_telescope (t := fun n ↦ w n / (2 * n + 2)) (G := w)
    (fun n ↦ div_nonneg (w_pos n).le (by positivity)) (fun n ↦ by
      rw [w_succ]
      field_simp
      ring) tendsto_w).summable
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (w_pos _).le (by positivity))
    (fun n ↦ ?_) h
  rw [second, w_succ]
  push_cast
  rw [mul_add, mul_one]
  gcongr
  refine mul_le_of_le_one_right (w_pos n).le ?_
  rw [div_le_one (by positivity)]
  linarith

theorem integral_cos (m : ℕ) : ∫ x in (0 : ℝ)..π / 2, (cos x ^ 2) ^ m = π / 2 * w m := by
  simp_rw [← pow_mul]
  rw [EulerSine.integral_cos_pow_eq, integral_sin_pow_even, w]
  ring

/-- **§ 22**: the sum of the second column is `log 2`. -/
@[euler "E503, 173"]
theorem hasSum_second : HasSum (fun n ↦ second (n + 1)) (log 2) := by
  have hpi : 0 ≤ π / 2 := by positivity
  let F (n : ℕ) (x : ℝ) : ℝ := (cos x ^ 2) ^ (n + 1) / (n + 1) / 2
  have hF (n : ℕ) : ∫ x in Ioc 0 (π / 2), F n x = π / 2 * second (n + 1) := by
    rw [← intervalIntegral.integral_of_le hpi]
    simp only [F]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_div, integral_cos, second]
    push_cast
    field_simp
  have hF0 (n : ℕ) (x : ℝ) : 0 ≤ F n x := by positivity
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioc 0 (π / 2)))
    (F := F) (fun n ↦ (Continuous.integrableOn_Ioc (by fun_prop))) (by
      simp_rw [norm_of_nonneg (hF0 _ _), hF]
      exact summable_second.mul_left _)
  simp_rw [hF] at h
  have h1 : ∫ x in Ioc 0 (π / 2), ∑' n, F n x = π / 2 * log 2 := by
    rw [setIntegral_congr_fun (g := fun x ↦ -log (sin x)) measurableSet_Ioc (fun x hx ↦ ?_),
      ← intervalIntegral.integral_of_le hpi, intervalIntegral.integral_neg,
      integral_log_sin_zero_pi_div_two]
    · ring
    · have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
      have hc : |cos x ^ 2| < 1 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [sin_sq_add_cos_sq x]
      have h2 := ((hasSum_pow_div_log_of_abs_lt_one hc).div_const 2).tsum_eq
      rw [← sin_sq, log_pow] at h2
      simp only [F]
      rw [h2]
      push_cast
      ring
  rw [h1] at h
  exact (hasSum_mul_left_iff (by positivity)).1 h

/-- **§ 27**: the sum of the third column is `¾ log 2`. -/
@[euler "E503, 176"]
theorem hasSum_third : HasSum (fun n ↦ third (n + 2)) (3 / 4 * log 2) := by
  have h1 := ((hasSum_nat_add_iff 1).2 (by simpa using hasSum_second :
    HasSum (fun n ↦ second (n + 1)) (log 2 - second 1 + ∑ i ∈ range 1, second (i + 1))))
  have h2 := hasSum_telescope (t := fun n ↦ third (n + 2) - 3 / 4 * second (n + 2))
    (G := fun n ↦ w (n + 2) * ((n + 2) / (4 * (n + 1)))) (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · have h3 := h2.add (h1.mul_left (3 / 4))
    convert h3 using 1
    · ext n
      ring_nf
    · norm_num [second, w, prod_range_succ]
      ring
  · have : third (n + 2) - 3 / 4 * second (n + 2)
        = w (n + 2) * ((n + 3) / (8 * (n + 2) * (n + 1))) := by
      rw [third, second]
      push_cast
      rw [show (2 * ((n : ℝ) + 2) - 2) = 2 * (n + 1) by ring]
      field_simp
      ring
    rw [this]
    exact mul_nonneg (w_pos _).le (by positivity)
  · rw [w_succ (n + 2), third, second]
    push_cast
    rw [show (2 * ((n : ℝ) + 2) - 2) = 2 * (n + 1) by ring]
    field_simp
    ring
  · refine squeeze_zero (fun n ↦ mul_nonneg (w_pos _).le (by positivity)) (fun n ↦ ?_)
      (tendsto_w.comp (tendsto_add_atTop_nat 2))
    refine mul_le_of_le_one_right (w_pos _).le ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **§ 28**: the sum of the fourth column, which Euler did not compute. -/
@[euler "E503, 176"]
theorem hasSum_fourth : HasSum (fun n ↦ fourth (n + 3)) (41 / 64 * log 2 - 1 / 128) := by
  have h1 := ((hasSum_nat_add_iff 2).2 (by simpa using hasSum_second :
    HasSum (fun n ↦ second (n + 1))
      (log 2 - ∑ i ∈ range 2, second (i + 1) + ∑ i ∈ range 2, second (i + 1))))
  have h2 := hasSum_telescope (t := fun n ↦ fourth (n + 3) - 41 / 64 * second (n + 3))
    (G := fun n ↦ w (n + 3) * ((n + 3) * (23 * n + 29) / (64 * (n + 2) * (n + 1))))
    (fun n ↦ ?_) (fun n ↦ ?_) ?_
  · have h3 := h2.add (h1.mul_left (41 / 64))
    convert h3 using 1
    · ext n
      ring_nf
    · norm_num [second, w, prod_range_succ]
      ring
  · have : fourth (n + 3) - 41 / 64 * second (n + 3)
        = w (n + 3) * ((23 * n ^ 2 + 133 * n + 158) / (128 * (n + 3) * (n + 2) * (n + 1))) := by
      rw [fourth, second]
      push_cast
      rw [show (2 * ((n : ℝ) + 3) - 2) = 2 * (n + 2) by ring,
        show (2 * ((n : ℝ) + 3) - 4) = 2 * (n + 1) by ring]
      field_simp
      ring
    rw [this]
    exact mul_nonneg (w_pos _).le (by positivity)
  · rw [w_succ (n + 3), fourth, second]
    push_cast
    rw [show (2 * ((n : ℝ) + 3) - 2) = 2 * (n + 2) by ring,
      show (2 * ((n : ℝ) + 3) - 4) = 2 * (n + 1) by ring]
    field_simp
    ring
  · refine squeeze_zero (fun n ↦ mul_nonneg (w_pos _).le (by positivity)) (fun n ↦ ?_)
      (tendsto_w.comp (tendsto_add_atTop_nat 3))
    refine mul_le_of_le_one_right (w_pos _).le ?_
    rw [div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **§ 28**: the sum of the fourth column is not a fraction times `log 2`, against what Euler
thought quite probable. -/
@[euler "E503, 176"]
theorem fourth_ne_rat_mul_log_two (β : ℚ) :
    ¬ HasSum (fun n ↦ fourth (n + 3)) (β * log 2) := by
  intro h
  have h1 := h.unique hasSum_fourth
  have h2 : (41 / 64 - β : ℝ) * log 2 = 1 / 128 := by linear_combination -h1
  have h3 : (41 / 64 - β : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at h2
    norm_num at h2
  refine irrational_log_two ⟨1 / 128 / (41 / 64 - β), ?_⟩
  push_cast
  rw [← h2, mul_div_cancel_left₀ _ h3]

end Euler.E503
