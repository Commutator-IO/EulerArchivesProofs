/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
public import Euler.Analysis.E432
public import Euler.Analysis.E503
public import Euler.Analysis.E503Columns

@[expose] public section

/-!
# Euler, E503: the two series for the time of the pendulum (§§ 9, 11 and 15–28, pp. 164–176)

Leonhard Euler, « De motu oscillatorio penduli cujuscunque, dum arcus datae amplitudinis absolvit »,
Acta Academiae Scientiarum Imperialis Petropolitanae 1777: II (1780), pp. 159–182.

**What the pages state.** The time of an oscillation is `Θ` times `1 + (1²/2²) cc + (1²·3²/(2²·4²))
c⁴ + …` (§ 9), and this series is infinite for `c = 1` (§ 11). For a pendulum which starts near the
top, `α` being half the angle from the top, the time of the descent is `√b/√(2g)` times `(1 +
(1²/2²) sin²α + (1²·3²/(2²·4²)) sin⁴α + …) l cot ½α`, with the columns `cos α (1/2² + 1·3/(2·4²) +
…)`, `cos α sin²α (1·3²/(2²·4²) + …)`, and so on (§ 21).

**What this file proves.** The first series is right for every `c` below `1` (`section_9`,
`oscillation`; the `1` is missing in print), and it diverges for `c = 1` (`section_11`). The second
is right for every `α` between `0` and `90°`: the integral of § 8 with `c = cos α` is the first
column and the sum of the others (`descent`), each of which converges (`summable_column`). With the
sums found in `Euler.Analysis.E503Columns` the first three of the others are `log 2 · cos α`, `¾ log
2 · cos α sin²α` and `((41/64) log 2 − 1/128) cos α sin⁴α` (`columns`). So the time of the motion
itself has this value (`time`).

**The way.** Euler's: the root is resolved in a series, and the integrals are reduced one to the
other (`I_succ`, § 18). The integrals are in the variable of § 8, with `cos ω = cos α sin θ`. All
the terms are positive, so that they may be summed in lines and in columns.
-/

open Finset Real MeasureTheory

namespace Euler.E503

theorem w_eq (m : ℕ) : w m = Ring.choose (-1 / 2 : ℝ) m * (-1) ^ m := by
  induction m with
  | zero => simp [w]
  | succ m ih =>
    have h := E432.choose_succ (-1 / 2) m
    rw [w_succ, ih, pow_succ]
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination 2 * (-1) ^ m * h

/-- **§ 22**: `1/√(1 − u) = 1 + ½u + (1·3/(2·4))uu + …`. -/
@[euler "E503, 172"]
theorem hasSum_root {u : ℝ} (hu : |u| < 1) : HasSum (fun m ↦ w m * u ^ m) (√(1 - u))⁻¹ := by
  have h := E432.hasSum_binomial (-1 / 2) (x := -u) (by rwa [abs_neg])
  have h1 : 0 < 1 - u := by linarith [(abs_lt.1 hu).2]
  rw [← sub_eq_add_neg, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg h1.le,
    ← sqrt_eq_rpow] at h
  refine h.congr_fun fun m ↦ ?_
  rw [w_eq, neg_pow u, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  ring

/-! ### The series of § 9 -/

theorem integral_sin (m : ℕ) : ∫ x in (0 : ℝ)..π / 2, (sin x ^ 2) ^ m = π / 2 * w m := by
  rw [← integral_cos]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
    (fun x ↦ (sin x ^ 2) ^ m) (π / 2)
  simpa [sin_pi_div_two_sub] using h.symm

/-- **§ 9**: the whole integral in a series. -/
@[euler "E503, 164"]
theorem section_9 {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) :
    HasSum (fun m ↦ w m ^ 2 * c ^ (2 * m)) (K c / (π / 2)) := by
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hc : c ^ 2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  have hw (m : ℕ) : w m ≤ 1 := by
    have := w_sq_le m
    have := w_pos m
    nlinarith [mul_nonneg (sq_nonneg (w m)) (Nat.cast_nonneg (α := ℝ) m)]
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := π / 2)
    (μ := volume) (F := fun m θ ↦ w m * (c ^ 2 * sin θ ^ 2) ^ m)
    (f := fun θ ↦ (√(1 - c ^ 2 * sin θ ^ 2))⁻¹) (fun m _ ↦ (c ^ 2) ^ m)
    (fun m ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun m ↦ .of_forall fun θ _ ↦ ?_)
    (.of_forall fun θ _ ↦ summable_geometric_of_lt_one (sq_nonneg c) hc)
    intervalIntegrable_const (.of_forall fun θ _ ↦ hasSum_root ?_)
  · refine (h.div_const (π / 2)).congr_fun fun m ↦ ?_
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
      pow_mul]
    field_simp
  · have := w_pos m
    rw [norm_of_nonneg (by positivity), mul_pow]
    have h2 : (sin θ ^ 2) ^ m ≤ 1 := pow_le_one₀ (sq_nonneg _) (sin_sq_le_one θ)
    have h3 : 0 ≤ (c ^ 2) ^ m := by positivity
    calc _ ≤ 1 * ((c ^ 2) ^ m * 1) := by gcongr; exact hw m
      _ = _ := by ring
  · rw [abs_of_nonneg (by positivity)]
    nlinarith [sin_sq_le_one θ, sq_nonneg c]

/-- **§ 9**: the time of an oscillation up to the angle `ζ`, twice that of an ascent. -/
@[euler "E503, 164"]
theorem oscillation {g b ζ τ : ℝ} {φ φ' : ℝ → ℝ} (hg : 0 < g) (hb : 0 < b) (h0 : 0 < ζ)
    (h1 : ζ < π) (h : IsAscent g b ζ τ φ φ') :
    2 * τ = π * √b / √(2 * g) * ∑' m, w m ^ 2 * sin (ζ / 2) ^ (2 * m) := by
  have hs : sin (ζ / 2) < 1 := by
    rw [← sin_pi_div_two]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  rw [(section_9 (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hs).tsum_eq,
    ascent_time hg hb h0 h1 h]
  field_simp

/-- **§ 11**: for `c = 1` the sum of the series is infinite. -/
@[euler "E503, 166"]
theorem section_11 : ¬ Summable fun m ↦ w m ^ 2 := by
  have h (m : ℕ) : 1 ≤ w (m + 1) ^ 2 * (4 * (m + 1)) := by
    induction m with
    | zero => norm_num [w]
    | succ m ih =>
      refine ih.trans ?_
      rw [w_succ (m + 1), mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      push_cast
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
  intro hs
  have h2 : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      (((summable_nat_add_iff 1).2 hs).mul_right 4)
    rw [div_le_iff₀ (by positivity)]
    linarith [h m]
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (h2.congr fun m ↦ ?_))
  push_cast
  rfl

/-! ### The integrals for a pendulum near the top -/

/-- The square of `sin ω`, when `cos ω = c sin θ`. -/
noncomputable def X (c θ : ℝ) : ℝ := 1 - c ^ 2 * sin θ ^ 2

theorem X_pos {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (θ : ℝ) : 0 < X c θ := radicand_pos h0.le h1 θ

/-- The integral of `dω/sin^(2m+1) ω`. -/
noncomputable def I (c : ℝ) (m : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π / 2, c * cos θ / X c θ ^ (m + 1)

theorem continuous_term {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (m : ℕ) :
    Continuous fun θ ↦ c * cos θ / X c θ ^ m := by
  have : Continuous (X c) := by unfold X; fun_prop
  exact Continuous.div (by fun_prop) (this.pow _) fun θ ↦ (pow_pos (X_pos h0 h1 θ) _).ne'

/-- **§ 16**: the first integral, `l cot ½α`. -/
theorem I_zero {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : I c 0 = log ((1 + c) / (1 - c)) / 2 := by
  have hd (θ : ℝ) (_ : θ ∈ Set.uIcc 0 (π / 2)) :
      HasDerivAt (fun θ ↦ (log (1 + c * sin θ) - log (1 - c * sin θ)) / 2)
        (c * cos θ / X c θ ^ (0 + 1)) θ := by
    have h2 : 0 < 1 + c * sin θ := by nlinarith [neg_one_le_sin θ]
    have h3 : 0 < 1 - c * sin θ := by nlinarith [sin_le_one θ]
    have d := (hasDerivAt_sin θ).const_mul c
    refine (((d.const_add 1).log h2.ne').fun_sub ((d.const_sub 1).log h3.ne')).div_const 2
      |>.congr_deriv ?_
    rw [X, show 1 - c ^ 2 * sin θ ^ 2 = (1 + c * sin θ) * (1 - c * sin θ) by ring]
    field_simp
    ring
  rw [I, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_term h0 h1 _).intervalIntegrable _ _),
    log_div (by linarith) (by linarith)]
  simp

/-- **§ 18**: the reduction of the integrals. -/
@[euler "E503, 170"]
theorem I_succ {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (m : ℕ) :
    (2 * m + 2) * I c (m + 1) = (2 * m + 1) * I c m + c / (1 - c ^ 2) ^ (m + 1) := by
  have hd (θ : ℝ) (_ : θ ∈ Set.uIcc 0 (π / 2)) :
      HasDerivAt (fun θ ↦ c * sin θ / X c θ ^ (m + 1))
        ((2 * m + 2) * (c * cos θ / X c θ ^ (m + 1 + 1)) -
          (2 * m + 1) * (c * cos θ / X c θ ^ (m + 1))) θ := by
    have hX := X_pos h0 h1 θ
    have d1 : HasDerivAt (X c) (-(c ^ 2 * (2 * sin θ * cos θ))) θ := by
      refine ((((hasDerivAt_sin θ).fun_pow 2).const_mul (c ^ 2)).const_sub 1).congr_deriv ?_
      norm_num
    refine (((hasDerivAt_sin θ).const_mul c).fun_div (d1.fun_pow (m + 1))
      (pow_pos hX _).ne').congr_deriv ?_
    have e : c ^ 2 * sin θ ^ 2 = 1 - X c θ := by rw [X]; ring
    generalize X c θ = Y at *
    rw [Nat.add_sub_cancel]
    have e2 : c * cos θ * Y ^ (m + 1) - c * sin θ * ((m + 1 : ℕ) * Y ^ m *
        -(c ^ 2 * (2 * sin θ * cos θ))) = c * cos θ * Y ^ m * (Y + (2 * m + 2) * (1 - Y)) := by
      push_cast
      linear_combination (2 * m + 2) * c * cos θ * Y ^ m * e
    rw [e2]
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_term h0 h1 _).const_mul _).sub
      ((continuous_term h0 h1 _).const_mul _) |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    (((continuous_term h0 h1 _).const_mul _).intervalIntegrable _ _)
    (((continuous_term h0 h1 _).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simp only [X, sin_pi_div_two, sin_zero] at h
  norm_num at h
  simp only [I, X]
  linarith

/-- The term of the column `i + 2` in the line `i + j + 1`, without `cos α sin²ⁱ α`. -/
noncomputable def column (i j : ℕ) : ℝ := w (i + j + 1) ^ 2 / (w (j + 1) * (2 * j + 2))

theorem column_nonneg (i j : ℕ) : 0 ≤ column i j := by
  have := w_pos (j + 1)
  unfold column
  positivity

/-- **§§ 20 and 21**: the lines. -/
@[euler "E503, 171, 172"]
theorem line {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (m : ℕ) :
    w m * (1 - c ^ 2) ^ m * I c m = w m ^ 2 * (1 - c ^ 2) ^ m * I c 0 +
      c * ∑ p ∈ antidiagonal m, if p.2 = 0 then 0 else
        (1 - c ^ 2) ^ p.1 * column p.1 (p.2 - 1) := by
  have hs : 0 < 1 - c ^ 2 := by nlinarith
  have key : (1 - c ^ 2) ^ m * I c m = w m * (1 - c ^ 2) ^ m * I c 0 +
      c * ∑ i ∈ range m, (1 - c ^ 2) ^ i * (w m / (w (m - i) * (2 * (m - i : ℕ)))) := by
    induction m with
    | zero => simp [w]
    | succ m ih =>
      have h := I_succ h0 h1 m
      have e : ∑ i ∈ range (m + 1), (1 - c ^ 2) ^ i *
          (w (m + 1) / (w (m + 1 - i) * (2 * (m + 1 - i : ℕ)))) =
          (1 - c ^ 2) * ((2 * m + 1) / (2 * m + 2)) *
            ∑ i ∈ range m, (1 - c ^ 2) ^ i * (w m / (w (m - i) * (2 * (m - i : ℕ)))) +
              1 / (2 * m + 2) := by
        rw [sum_range_succ', mul_sum]
        congr 1
        · refine sum_congr rfl fun i hi ↦ ?_
          rw [show m + 1 - (i + 1) = m - i by lia, w_succ, pow_succ]
          ring
        · have := (w_pos (m + 1)).ne'
          rw [Nat.sub_zero]
          push_cast
          field_simp
      have h2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      refine mul_left_cancel₀ h2 ?_
      rw [e, w_succ, pow_succ]
      have h3 : (1 - c ^ 2) ^ (m + 1) * (c / (1 - c ^ 2) ^ (m + 1)) = c :=
        mul_div_cancel₀ _ (pow_pos hs _).ne'
      rw [pow_succ] at h3 h
      generalize ∑ i ∈ range m, (1 - c ^ 2) ^ i * (w m / (w (m - i) * (2 * (m - i : ℕ)))) = S
        at ih ⊢
      field_simp
      linear_combination (1 - c ^ 2) ^ m * (1 - c ^ 2) * h + h3 +
        (2 * m + 1) * (1 - c ^ 2) * ih
  rw [mul_assoc, key, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [Nat.sub_self, ite_true, add_zero, mul_add, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    rw [ite_eq_right (by lia), column, show i + (m - i - 1) + 1 = m by lia,
      show m - i - 1 + 1 = m - i by lia]
    have e : 2 * ((m - i - 1 : ℕ) : ℝ) + 2 = 2 * (m - i : ℕ) := by
      rw [show m - i = m - i - 1 + 1 by lia]
      push_cast
      ring
    rw [e]
    ring

/-! ### The sum of the lines -/

theorem hasSum_lines {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    HasSum (fun m ↦ w m * (1 - c ^ 2) ^ m * I c m) (K c) := by
  have hs : 0 < 1 - c ^ 2 := by nlinarith
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℝ,
      F = fun m θ ↦ w m * (1 - c ^ 2) ^ m * (c * cos θ / X c θ ^ (m + 1)) := ⟨_, rfl⟩
  have hc (m : ℕ) : Continuous (F m) := by
    rw [hF]
    exact (continuous_term h0 h1 _).const_mul _
  have hpt (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (π / 2)) : HasSum (fun m ↦ F m θ) (√(X c θ))⁻¹ := by
    have hX := X_pos h0 h1 θ
    have hco : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have e : X c θ - (1 - c ^ 2) = (c * cos θ) ^ 2 := by
      rw [X]; linear_combination -c ^ 2 * sin_sq_add_cos_sq θ
    have hu : |(1 - c ^ 2) / X c θ| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one hX]
      nlinarith [pow_pos (mul_pos h0 hco) 2]
    have h := (hasSum_root hu).mul_left (c * cos θ / X c θ)
    have e2 : c * cos θ / X c θ * (√(1 - (1 - c ^ 2) / X c θ))⁻¹ = (√(X c θ))⁻¹ := by
      rw [show 1 - (1 - c ^ 2) / X c θ = (c * cos θ) ^ 2 / X c θ by rw [← e]; field_simp,
        sqrt_div (sq_nonneg _), sqrt_sq (by positivity)]
      have h2 := sq_sqrt hX.le
      have h3 := sqrt_pos.2 hX
      field_simp
      linarith
    rw [e2] at h
    refine h.congr_fun fun m ↦ ?_
    rw [hF]
    simp only [div_pow, pow_succ]
    field_simp
  have hnn (m : ℕ) (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (π / 2)) : 0 ≤ F m θ := by
    have := X_pos h0 h1 θ
    have := w_pos m
    have hco : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    rw [hF]
    positivity
  have hint (m : ℕ) : IntegrableOn (F m) (Set.Ioo 0 (π / 2)) :=
    ((hc m).integrableOn_Icc (a := 0) (b := π / 2)).mono_set Set.Ioo_subset_Icc_self
  have hK : IntegrableOn (fun θ ↦ (√(X c θ))⁻¹) (Set.Ioo 0 (π / 2)) :=
    ((integrand_continuous h0.le h1).integrableOn_Icc (a := 0) (b := π / 2)).mono_set
      Set.Ioo_subset_Icc_self
  have hI (m : ℕ) : ∫ θ in Set.Ioo 0 (π / 2), F m θ = w m * (1 - c ^ 2) ^ m * I c m := by
    rw [I, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hpi,
      integral_Ioc_eq_integral_Ioo, hF]
  have hKc : ∫ θ in Set.Ioo 0 (π / 2), (√(X c θ))⁻¹ = K c := by
    rw [K, Euler.E503.F, intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]
    rfl
  have hsum : Summable fun m ↦ ∫ θ in Set.Ioo 0 (π / 2), ‖F m θ‖ := by
    have e (m : ℕ) : ∫ θ in Set.Ioo 0 (π / 2), ‖F m θ‖ = ∫ θ in Set.Ioo 0 (π / 2), F m θ :=
      setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ Real.norm_of_nonneg (hnn m θ hθ)
    simp_rw [e]
    refine summable_of_sum_range_le (c := K c)
      (fun m ↦ setIntegral_nonneg measurableSet_Ioo (hnn m)) fun n ↦ ?_
    rw [← integral_finsetSum _ fun m _ ↦ hint m, ← hKc]
    exact setIntegral_mono_on (integrable_finsetSum _ fun m _ ↦ hint m) hK measurableSet_Ioo
      fun θ hθ ↦ sum_le_hasSum _ (fun m _ ↦ hnn m θ hθ) (hpt θ hθ)
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioo 0 (π / 2)))
    hint hsum
  simp only [hI] at h
  rwa [setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ (hpt θ hθ).tsum_eq, hKc] at h

/-! ### The sum of the columns -/

theorem summable_first {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    Summable fun m ↦ w m ^ 2 * (1 - c ^ 2) ^ m := by
  have hs : 0 < 1 - c ^ 2 := by nlinarith
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (summable_geometric_of_lt_one hs.le (by nlinarith : 1 - c ^ 2 < 1))
  have h2 := w_sq_le m
  have h3 : w m ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (w m), mul_nonneg (sq_nonneg (w m)) (Nat.cast_nonneg (α := ℝ) m)]
  exact mul_le_of_le_one_left (by positivity) h3

/-- The table of the columns, all its terms together. -/
theorem hasSum_table {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    HasSum (fun p : ℕ × ℕ ↦ if p.2 = 0 then 0 else (1 - c ^ 2) ^ p.1 * column p.1 (p.2 - 1))
      ((K c - I c 0 * ∑' m, w m ^ 2 * (1 - c ^ 2) ^ m) / c) := by
  have hs : 0 < 1 - c ^ 2 := by nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℕ × ℕ → ℝ, g = fun p : ℕ × ℕ ↦
    if p.2 = 0 then 0 else (1 - c ^ 2) ^ p.1 * column p.1 (p.2 - 1) := ⟨_, rfl⟩
  have hnn : 0 ≤ g := fun p ↦ by
    rw [hg]
    have := column_nonneg p.1 (p.2 - 1)
    simp only [Pi.zero_apply]
    split_ifs
    · exact le_rfl
    · positivity
  have h2 : HasSum (fun m ↦ ∑ p ∈ antidiagonal m, g p)
      ((K c - I c 0 * ∑' m, w m ^ 2 * (1 - c ^ 2) ^ m) / c) := by
    refine (((hasSum_lines h0 h1).sub ((summable_first h0 h1).hasSum.mul_left (I c 0))).div_const
      c).congr_fun fun m ↦ ?_
    rw [line h0 h1, hg]
    field_simp
    ring
  rw [← hg]
  have e : HasSum (fun x : Σ n, antidiagonal n ↦ g x.2.1)
      ((K c - I c 0 * ∑' m, w m ^ 2 * (1 - c ^ 2) ^ m) / c) := by
    have h3 : Summable fun x : Σ n, antidiagonal n ↦ g x.2.1 := by
      refine (summable_sigma_of_nonneg fun x ↦ hnn _).2 ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
      refine h2.summable.congr fun m ↦ ?_
      rw [tsum_fintype, ← sum_coe_sort (antidiagonal m) g]
    have h4 := h3.hasSum.sigma fun n ↦ hasSum_fintype _
    have h5 := h4.unique (h2.congr_fun fun m ↦ (sum_coe_sort (antidiagonal m) g).symm ▸ rfl)
    rw [← h5]
    exact h3.hasSum
  let E : (Σ n : ℕ, antidiagonal n) ≃ ℕ × ℕ :=
    HasAntidiagonal.sigmaAntidiagonalEquivProd
  exact (E.hasSum_iff (f := g)).1 e

/-- **§ 21**: each column converges. -/
@[euler "E503, 172"]
theorem summable_column (i : ℕ) : Summable (column i) := by
  have h := (hasSum_table (c := 1 / 2) (by norm_num) (by norm_num)).summable
  have h2 := (summable_nat_add_iff 1).2 (h.prod_factor i)
  simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] at h2
  exact (summable_mul_left_iff (by norm_num)).1 h2

/-- **§§ 15–21**: the integral of § 8 for `c = cos α` is the sum of the columns. -/
@[euler "E503, 168, 171, 172"]
theorem descent {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) :
    HasSum (fun i ↦ cos α * sin α ^ (2 * i) * ∑' j, column i j)
      (K (cos α) - log (cot (α / 2)) * ∑' m, w m ^ 2 * sin α ^ (2 * m)) := by
  have hc0 : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hc1 : cos α < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
  have hs : 1 - cos α ^ 2 = sin α ^ 2 := by linarith [sin_sq_add_cos_sq α]
  have hI : I (cos α) 0 = log (cot (α / 2)) := by
    have h2 : 0 < sin (α / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h3 : 0 < cos (α / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have e1 : 1 + cos α = 2 * cos (α / 2) ^ 2 := by
      rw [cos_sq, show 2 * (α / 2) = α by ring]; ring
    have e2 : 1 - cos α = 2 * sin (α / 2) ^ 2 := by
      rw [sin_sq, cos_sq, show 2 * (α / 2) = α by ring]; ring
    rw [I_zero hc0 hc1, e1, e2, mul_div_mul_left _ _ two_ne_zero, ← div_pow, log_pow,
      cot_eq_cos_div_sin]
    push_cast
    ring
  have h := hasSum_table hc0 hc1
  have h2 := (h.prod_fiberwise fun i ↦ (h.summable.prod_factor i).hasSum).mul_left (cos α)
  rw [mul_div_cancel₀ _ hc0.ne', hI] at h2
  simp only [hs, ← pow_mul] at h2
  refine h2.congr_fun fun i ↦ ?_
  have h3 := (h.summable.prod_factor i).tsum_eq_zero_add
  simp only [hs, ← pow_mul, ite_true, zero_add, Nat.add_sub_cancel, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ite_false, tsum_mul_left] at h3
  rw [h3, mul_assoc]

/-- **§ 21**: the time of the motion between the vertical and the angle `π − 2α` from it. -/
@[euler "E503, 172"]
theorem time {g b α τ : ℝ} {φ φ' : ℝ → ℝ} (hg : 0 < g) (hb : 0 < b) (h0 : 0 < α)
    (h1 : α < π / 2) (h : IsAscent g b (π - 2 * α) τ φ φ') :
    τ * √(2 * g) / √b = log (cot (α / 2)) * ∑' m, w m ^ 2 * sin α ^ (2 * m) +
      cos α * ∑' i, sin α ^ (2 * i) * ∑' j, column i j := by
  have h2 := ascent_time hg hb (by linarith) (by linarith) h
  rw [show (π - 2 * α) / 2 = π / 2 - α by ring, sin_pi_div_two_sub] at h2
  have h3 : 0 < √b := sqrt_pos.2 hb
  have h4 : 0 < √(2 * g) := sqrt_pos.2 (by linarith)
  have h5 := (descent h0 h1).tsum_eq
  simp_rw [mul_assoc (cos α), tsum_mul_left] at h5
  rw [h5, h2]
  field_simp
  ring

/-- **§§ 22, 27 and 28**: the sums of the first three columns. -/
@[euler "E503, 172, 175, 176"]
theorem columns : ∑' j, column 0 j = log 2 ∧ ∑' j, column 1 j = 3 / 4 * log 2 ∧
    ∑' j, column 2 j = 41 / 64 * log 2 - 1 / 128 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hasSum_second.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have := (w_pos (j + 1)).ne'
    rw [column, second, zero_add]
    push_cast
    field_simp
  · rw [← hasSum_third.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have := (w_pos (j + 1)).ne'
    rw [column, third, show 1 + j + 1 = j + 1 + 1 by ring, show j + 2 = j + 1 + 1 by ring,
      w_succ (j + 1)]
    push_cast
    rw [show 2 * ((j : ℝ) + 1 + 1) - 2 = 2 * j + 2 by ring]
    field_simp
    ring
  · rw [← hasSum_fourth.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have := (w_pos (j + 1)).ne'
    rw [column, fourth, show 2 + j + 1 = j + 1 + 1 + 1 by ring,
      show j + 3 = j + 1 + 1 + 1 by ring, w_succ (j + 1 + 1), w_succ (j + 1)]
    push_cast
    rw [show 2 * ((j : ℝ) + 1 + 1 + 1) - 2 = 2 * j + 4 by ring,
      show 2 * ((j : ℝ) + 1 + 1 + 1) - 4 = 2 * j + 2 by ring]
    field_simp
    ring

end Euler.E503
