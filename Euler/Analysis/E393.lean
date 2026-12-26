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
# Euler, E393: an integral that lacks a term (§ 23, p. 153)

Leonhard Euler, « De summis serierum numeros Bernoullianos involventium », Novi Commentarii
academiae scientiarum Petropolitanae 14 (1770), pp. 129–167.

**What the page states.** Let `O = 1 + 1/2ⁿ + 1/3ⁿ + ⋯` without end and `S` the sum of its first `m`
terms. Then `∫ e^(−y) y^(n−1) dy/(1 − e^(−y:m)) = 1·2⋯(n − 1) mⁿ (O − S)`, from `y = 0` to `y = ∞`.

**What this file proves.** The value is `1·2⋯(n − 1) (mⁿ(O − S) + 1)`, for all `n ≥ 2` and `m ≥ 1`
(`section_23`); so the printed one is always too small (`printed`).
-/

namespace Euler.E393

open MeasureTheory Set Real Finset

/-- `O = 1 + 1/2ⁿ + 1/3ⁿ + ⋯`. -/
@[euler "E393, 153"]
noncomputable def O (n : ℕ) : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ n

/-- `S = 1 + 1/2ⁿ + ⋯ + 1/mⁿ`. -/
@[euler "E393, 153"]
noncomputable def S (n m : ℕ) : ℝ := ∑ k ∈ range m, 1 / ((k : ℝ) + 1) ^ n

theorem summable_O {n : ℕ} (hn : 2 ≤ n) : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ n := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < n))
  simpa using this

/-- `∫ y^q e^(−ry) dy = 1·2⋯q/r^(q+1)`. -/
theorem integral_term (q : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ y ^ q * exp (-(r * y))) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), y ^ q * exp (-(r * y)) = q.factorial * (1 / r) ^ (q + 1) := by
  have e : ∫ y in Ioi (0 : ℝ), y ^ q * exp (-(r * y)) = q.factorial * (1 / r) ^ (q + 1) := by
    have := integral_rpow_mul_exp_neg_mul_Ioi (a := q + 1) (by positivity) hr
    rw [add_sub_cancel_right, Gamma_nat_eq_factorial] at this
    simp_rw [rpow_natCast] at this
    rw [this, ← rpow_natCast (1 / r) (q + 1), mul_comm]
    push_cast
    rfl
  exact ⟨.of_integral_ne_zero (by rw [e]; positivity), e⟩

/-- **§ 23, put right**: the integral is `1·2⋯(n − 1) (mⁿ(O − S) + 1)`. -/
@[euler "E393, 153"]
theorem section_23 {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) :
    ∫ y in Ioi (0 : ℝ), exp (-y) * y ^ (n - 1) / (1 - exp (-y / m)) =
      (n - 1).factorial * (m ^ n * (O n - S n m) + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hM : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = ((l + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMd] at hM ⊢
  have hr (k : ℕ) : 0 < (M + k) / M := by positivity
  -- the terms and their integrals
  have hs := (summable_nat_add_iff l).2 (summable_O hn)
  have ei (k : ℕ) : ∫ y in Ioi (0 : ℝ), y ^ q * exp (-((M + k) / M * y)) =
      q.factorial * M ^ (q + 1) * (1 / (((k + l : ℕ) : ℝ) + 1) ^ (q + 1)) := by
    rw [(integral_term q (hr k)).2, one_div_div, div_pow, hMd]
    push_cast
    rw [show (l : ℝ) + 1 + k = k + l + 1 by ring]
    ring
  have key := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (k : ℕ) (y : ℝ) ↦ y ^ q * exp (-((M + k) / M * y)))
    (fun k ↦ (integral_term q (hr k)).1) ?_
  · have h1 : ∫ y in Ioi (0 : ℝ), exp (-y) * y ^ q / (1 - exp (-y / M)) =
        ∫ y in Ioi (0 : ℝ), ∑' k : ℕ, y ^ q * exp (-((M + k) / M * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have h2 : exp (-y / M) < 1 := exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hy) hM)
      have h3 (k : ℕ) : y ^ q * exp (-((M + k) / M * y)) =
          exp (-y) * y ^ q * exp (-y / M) ^ k := by
        rw [← exp_natCast_mul, mul_right_comm, mul_comm, ← exp_add]
        congr 2
        field_simp
        ring
      simp_rw [h3]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le h2, div_eq_mul_inv]
    rw [h1, ← key.tsum_eq]
    simp_rw [ei]
    rw [tsum_mul_left]
    have h4 := (summable_O hn).sum_add_tsum_nat_add l
    have h5 : O (q + 1) - S (q + 1) (l + 1) + 1 / M ^ (q + 1) =
        ∑' k : ℕ, 1 / (((k + l : ℕ) : ℝ) + 1) ^ (q + 1) := by
      rw [O, S, sum_range_succ, ← h4, hMd]
      push_cast
      ring
    rw [← h5]
    field_simp
  · have : (fun k : ℕ ↦ ∫ y in Ioi (0 : ℝ), ‖y ^ q * exp (-((M + k) / M * y))‖) = fun k : ℕ ↦
        q.factorial * M ^ (q + 1) * (1 / (((k + l : ℕ) : ℝ) + 1) ^ (q + 1)) := by
      funext k
      rw [← ei k]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      exact Real.norm_of_nonneg (by positivity)
    rw [this]
    exact hs.mul_left _

/-- **§ 23** as printed is false, for all `n ≥ 2` and `m ≥ 1`. -/
@[euler "E393, 153"]
theorem printed {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) : (n - 1).factorial * m ^ n * (O n - S n m) <
    ∫ y in Ioi (0 : ℝ), exp (-y) * y ^ (n - 1) / (1 - exp (-y / m)) := by
  rw [section_23 hn hm]
  have : (0 : ℝ) < (n - 1).factorial := by positivity
  linarith

end Euler.E393
