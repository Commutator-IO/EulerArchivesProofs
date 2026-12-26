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
# Euler, E43: the sum of 1 − 1/2 + 1/3 + 1/4 − 2/5 + … (§ 18, p. 161)

Leonhard Euler, « De progressionibus harmonicis observationes », Commentarii academiae scientiarum
Petropolitanae 7 (1734/35, publ. 1740), pp. 150–161.

**What the page states.** The series `1 − 1/2 + 1/3 + 1/4 − 2/5 + 1/6 + 1/7 + 1/8 − 3/9 + …` is the
difference of the harmonic series up to `1/(i(i+3)/2)` and of `2/2 + 3/5 + 4/9 + 5/14 + …` up to
`(i+1)/(i(i+3)/2)`. Its sum is `−C + 22/9 − l 2`, `C` being the constant of § 11, « seu 1,173078 ».

**What this file proves.** The second series is `⅔H(i) + 4/3 H(i+3) − 22/9` (`second_series`), and
the sum is `22/9 − C − l 2` (`sum_eq`): the formula is right. The number is not: the sum is greater
than 1,1738 (`sum_gt`), and with Euler's own value `C = 0,577218` the formula gives 1,17408
(`with_C`). On the way: the constant `C` is at most `H(n) − l(n + ½)` for every `n` (`const_le`).

**Limits.** Whether the wrong digit is Euler's or the printer's cannot be told. -/

namespace Euler.E043

open Real Filter Topology

/-- Twice the `i`-th denominator `i(i+3)/2` is `i(i+3)`. -/
theorem two_mul_den (i : ℕ) : 2 * (i * (i + 3) / 2) = i * (i + 3) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd i with h | h
  · exact h.two_dvd.mul_right _
  · exact (h.add_odd (by decide)).two_dvd.mul_left _

/-- The sum of the second series, `2/2 + 3/5 + 4/9 + …`, to `i` terms. -/
@[euler "E43, 161"]
theorem second_series (i : ℕ) :
    ∑ k ∈ Finset.range i, ((k : ℝ) + 2) / ((k + 1) * (k + 4) / 2) =
      2 / 3 * (harmonic i : ℝ) + 4 / 3 * (harmonic (i + 3) : ℝ) - 22 / 9 := by
  induction i with
  | zero => norm_num [harmonic, Finset.sum_range_succ]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, show i + 1 + 3 = i + 3 + 1 by ring, harmonic_succ i,
      harmonic_succ (i + 3)]
    push_cast
    field_simp
    ring

/-- Euler's series, up to the `i`-th negative term. -/
noncomputable def partialSum (i : ℕ) : ℝ :=
  (harmonic (i * (i + 3) / 2) : ℝ) - ∑ k ∈ Finset.range i, ((k : ℝ) + 2) / ((k + 1) * (k + 4) / 2)

theorem tendsto_shift : Tendsto (fun i : ℕ ↦ log ((i : ℝ) + 3) - log i) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).const_add 1
  have h2 := (continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp h
  rw [add_zero, log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have : (0 : ℝ) < i := by exact_mod_cast hi
  rw [Function.comp_apply, ← log_div (by positivity) this.ne']
  congr 1
  field_simp

/-- The sum of the series is `22/9 − C − l 2`, as Euler finds. -/
@[euler "E43, 161"]
theorem sum_eq :
    Tendsto partialSum atTop (𝓝 (22 / 9 - eulerMascheroniConstant - log 2)) := by
  have hγ := tendsto_harmonic_sub_log
  have t1 : Tendsto (fun i : ℕ ↦ i * (i + 3) / 2) atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) tendsto_id
    have := two_mul_den i
    simp only [id]
    nlinarith
  have t2 : Tendsto (fun i : ℕ ↦ i + 3) atTop atTop := tendsto_add_atTop_nat 3
  have h := (((hγ.comp t1).sub (hγ.const_mul (2 / 3))).sub ((hγ.comp t2).const_mul (4 / 3))).sub
    (tendsto_shift.const_mul (1 / 3))
  have h' := h.add_const (22 / 9 - log 2)
  rw [show eulerMascheroniConstant - 2 / 3 * eulerMascheroniConstant -
    4 / 3 * eulerMascheroniConstant - 1 / 3 * 0 + (22 / 9 - log 2) =
    22 / 9 - eulerMascheroniConstant - log 2 by ring] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have e : ((i * (i + 3) / 2 : ℕ) : ℝ) = i * (i + 3) / 2 := by
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact_mod_cast two_mul_den i
  simp only [Function.comp_apply, partialSum]
  rw [second_series, e, log_div (by positivity) two_ne_zero, log_mul hi'.ne' (by positivity)]
  push_cast
  ring

/-- `H(n) − l(n + ½)` decreases. -/
theorem step (n : ℕ) :
    (harmonic (n + 1) : ℝ) - log ((n : ℝ) + 1 + 1 / 2) ≤ harmonic n - log ((n : ℝ) + 1 / 2) := by
  have h := le_log_one_add_of_nonneg (x := 1 / ((n : ℝ) + 1 / 2)) (by positivity)
  have e : 1 + 1 / ((n : ℝ) + 1 / 2) = ((n : ℝ) + 1 + 1 / 2) / (n + 1 / 2) := by
    field_simp
    ring
  rw [e, log_div (by positivity) (by positivity)] at h
  have e2 : 2 * (1 / ((n : ℝ) + 1 / 2)) / (1 / ((n : ℝ) + 1 / 2) + 2) = ((n : ℝ) + 1)⁻¹ := by
    field_simp
    ring
  rw [e2] at h
  rw [harmonic_succ]
  push_cast
  linarith

/-- Euler's constant is at most `H(n) − l(n + ½)`. -/
theorem const_le (n : ℕ) :
    eulerMascheroniConstant ≤ harmonic n - log ((n : ℝ) + 1 / 2) := by
  have h : Antitone fun n : ℕ ↦ (harmonic n : ℝ) - log ((n : ℝ) + 1 / 2) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    push_cast
    exact step n
  refine le_of_tendsto tendsto_harmonic_sub_log_add_one ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  refine le_trans ?_ (h hm)
  have := log_le_log (by positivity : (0 : ℝ) < m + 1 / 2) (by linarith : (m : ℝ) + 1 / 2 ≤ m + 1)
  simp only
  linarith

/-- The sum is greater than 1,1738, so that 1,173078 is wrong in the third decimal. -/
@[euler "E43, 161"]
theorem sum_gt : 1.1738 < 22 / 9 - eulerMascheroniConstant - log 2 := by
  have h := const_le 32
  have h1 : (harmonic 32 : ℝ) < 4.058496 := by
    have : harmonic 32 < 4.058496 := by norm_num [harmonic, Finset.sum_range_succ]
    refine ((Rat.cast_lt (K := ℝ)).2 this).trans_le ?_
    norm_num
  have h2 : 5 * log 2 + 1 / 65 ≤ log (((32 : ℕ) : ℝ) + 1 / 2) := by
    rw [show ((32 : ℕ) : ℝ) + 1 / 2 = 2 ^ 5 * (65 / 64) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 65 / 64)
    norm_num at this ⊢
    linarith
  have := log_two_gt_d9
  linarith

/-- With Euler's `C = 0,577218` the formula gives 1,17408. -/
@[euler "E43, 161"]
theorem with_C : |(22 / 9 - 0.577218 - log 2) - 1.17408| < 0.00001 := by
  have h1 := log_two_gt_d9
  have h2 := log_two_lt_d9
  rw [abs_lt]
  constructor <;> linarith

end Euler.E043
