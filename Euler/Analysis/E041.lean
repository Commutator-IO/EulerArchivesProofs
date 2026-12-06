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
# Euler, E41: on the sums of series of reciprocals (pp. 123–134)

Leonhard Euler, « De summis serierum reciprocarum », Commentarii academiae scientiarum
Petropolitanae 7 (1740), pp. 123–134.

**What the pages state.** Euler treats the series of `sin s` as a polynomial of infinite degree
in `s` whose roots are the arcs with a given sine, and reads sums of powers of the roots off its
coefficients (Newton's identities, §. 8). With `p` the circumference of the circle of diameter
`1`, i.e. `π`: `1 − 1/3 + 1/5 − ⋯ = p/4`, Leibniz's series (§. 10, p. 128);
`1 + 1/4 + 1/9 + ⋯ = p²/6` (§. 11, p. 129); `1 − 1/3³ + 1/5³ − ⋯ = p³/32` and
`1 + 1/2⁴ + 1/3⁴ + ⋯ = p⁴/90` (§. 12, p. 129); `∑ 1/n⁶ = p⁶/945`, `∑ 1/n⁸ = p⁸/9450`
(§. 13, p. 130); the product `1 − s²/6 + s⁴/120 − ⋯ = (1 − s²/p²)(1 − s²/4p²)(1 − s²/9p²)⋯`
(§. 16, p. 132), i.e. `sin s = s ∏ (1 − s²/(k²p²))`; and the table of §. 18 (p. 133): the sums of
`1/n²`, `1/n⁴`, …, `1/n¹²` are `p²/6`, `p⁴/90`, `p⁶/945`, `p⁸/9450`, `p¹⁰/93555` and
`691 p¹²/(6825 · 93555)`.

**What this file proves.** Each of these values, derived from Mathlib, which already has them
(`Real.tendsto_sum_pi_div_four`, `hasSum_zeta_two`, `hasSum_zeta_four`,
`hasSum_L_function_mod_four_eval_three`, `hasSum_zeta_nat` with the Bernoulli numbers, and
`Real.tendsto_euler_sin_prod`): the even values from `hasSum_zeta_nat` and the Bernoulli numbers
`B₆ = 1/42`, `B₈ = −1/30`, `B₁₀ = 5/66`, `B₁₂ = −691/2730`, computed here from their recursion;
the sums are put in Euler's form, from `n = 1` (Mathlib's start at `n = 0`, where the term is
`1/0 = 0`) and over the odd numbers for `p³/32`.

**Where they differ.** Euler's method (the factorisation of a power series by its roots) is not
formalised; the file proves his values, not his derivation. Leibniz's series converges only
conditionally, so it is stated as the limit of its partial sums, not as a `HasSum` (which in
Mathlib means unconditional convergence and fails for it); the other series converge absolutely.
The product is likewise the limit of the partial products. Every value Euler gives is right.
-/

namespace Euler.E041

open Real Filter Topology

/-- Shift a sum to start at `n = 1` when its term at `n = 0` vanishes. -/
theorem hasSum_succ {f : ℕ → ℝ} {a : ℝ} (hf : HasSum f a) (h0 : f 0 = 0) :
    HasSum (fun n ↦ f (n + 1)) a := by
  have := (hasSum_nat_add_iff' 1).mpr hf
  simpa [h0] using this

/-! ### Bernoulli numbers -/

theorem bernoulli'_five' : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨2, by norm_num⟩ (by norm_num)

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, bernoulli'_five']

theorem bernoulli'_seven : bernoulli' 7 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨3, by norm_num⟩ (by norm_num)

theorem bernoulli'_eight : bernoulli' 8 = -1 / 30 := by
  have c2 : Nat.choose 8 2 = 28 := by decide
  have c4 : Nat.choose 8 4 = 70 := by decide
  have c6 : Nat.choose 8 6 = 28 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, bernoulli'_five', bernoulli'_six,
    bernoulli'_seven]

theorem bernoulli'_nine : bernoulli' 9 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨4, by norm_num⟩ (by norm_num)

theorem bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  have c2 : Nat.choose 10 2 = 45 := by decide
  have c4 : Nat.choose 10 4 = 210 := by decide
  have c6 : Nat.choose 10 6 = 210 := by decide
  have c8 : Nat.choose 10 8 = 45 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, bernoulli'_five', bernoulli'_six,
    bernoulli'_seven, bernoulli'_eight, bernoulli'_nine]

theorem bernoulli'_eleven : bernoulli' 11 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨5, by norm_num⟩ (by norm_num)

theorem bernoulli'_twelve : bernoulli' 12 = -691 / 2730 := by
  have c2 : Nat.choose 12 2 = 66 := by decide
  have c4 : Nat.choose 12 4 = 495 := by decide
  have c6 : Nat.choose 12 6 = 924 := by decide
  have c8 : Nat.choose 12 8 = 495 := by decide
  have c10 : Nat.choose 12 10 = 66 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, c2, c4, c6, c8, c10, bernoulli'_five', bernoulli'_six,
    bernoulli'_seven, bernoulli'_eight, bernoulli'_nine, bernoulli'_ten, bernoulli'_eleven]

/-! ### `ζ(2k)` in Mathlib's form, for `k = 3, …, 6` -/

theorem hasSum_zeta_six : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 6) (π ^ 6 / 945) := by
  convert hasSum_zeta_nat (by norm_num : (3 : ℕ) ≠ 0) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_six]
  · first
      | (simp [Nat.factorial]; ring)
      | (norm_num [Nat.factorial]; ring)
      | norm_num [Nat.factorial]
  · decide

theorem hasSum_zeta_eight : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 8) (π ^ 8 / 9450) := by
  convert hasSum_zeta_nat (by norm_num : (4 : ℕ) ≠ 0) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_eight]
  · first
      | (simp [Nat.factorial]; ring)
      | (norm_num [Nat.factorial]; ring)
      | norm_num [Nat.factorial]
  · decide

theorem hasSum_zeta_ten : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 10) (π ^ 10 / 93555) := by
  convert hasSum_zeta_nat (by norm_num : (5 : ℕ) ≠ 0) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_ten]
  · first
      | (simp [Nat.factorial]; ring)
      | (norm_num [Nat.factorial]; ring)
      | norm_num [Nat.factorial]
  · decide

theorem hasSum_zeta_twelve :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 12) (691 * π ^ 12 / (6825 * 93555)) := by
  convert hasSum_zeta_nat (by norm_num : (6 : ℕ) ≠ 0) using 1
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_twelve]
  · first
      | (simp [Nat.factorial]; ring)
      | (norm_num [Nat.factorial]; ring)
      | norm_num [Nat.factorial]
  · decide

/-! ### Euler's sums -/

/-- **§. 10, p. 128** (Leibniz): `1 − 1/3 + 1/5 − 1/7 + ⋯ = π/4`, as the limit of the partial
sums (the series converges only conditionally). -/
@[euler "E41, 128"]
theorem leibniz :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * i + 1)) atTop (𝓝 (π / 4)) :=
  Real.tendsto_sum_pi_div_four

/-- **§. 11, p. 129**: `1 + 1/4 + 1/9 + 1/16 + ⋯ = π²/6`. -/
@[euler "E41, 129"]
theorem sum_inv_sq : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) hasSum_zeta_two (by simp)

/-- **§. 12, p. 129**: `1 − 1/3³ + 1/5³ − 1/7³ + ⋯ = π³/32`. -/
@[euler "E41, 129"]
theorem sum_alternating_inv_odd_cube :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (2 * k + 1) ^ 3) (π ^ 3 / 32) := by
  have hg : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by
    have : 2 * a + 1 = 2 * b + 1 := hab
    omega
  have hz : ∀ x ∉ Set.range (fun k : ℕ ↦ 2 * k + 1),
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 3 * Real.sin (π * n / 2)) x = 0 := by
    intro x hx
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' x
    · subst hm
      have e : π * ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) * π := by push_cast; ring
      dsimp only
      rw [e, Real.sin_nat_mul_pi, mul_zero]
    · exact (hx ⟨m, hm.symm⟩).elim
  have h := (hg.hasSum_iff hz).mpr hasSum_L_function_mod_four_eval_three
  convert h using 1
  funext k
  simp only [Function.comp_apply]
  have e : π * ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) * π + π / 2 := by push_cast; ring
  rw [e, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  push_cast
  ring

/-- **§. 12, p. 129**: `1 + 1/2⁴ + 1/3⁴ + ⋯ = π⁴/90`. -/
@[euler "E41, 129"]
theorem sum_inv_pow_four : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 4) (π ^ 4 / 90) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 4) hasSum_zeta_four (by simp)

/-- **§. 13, p. 130**: `1 + 1/2⁶ + 1/3⁶ + ⋯ = π⁶/945`. -/
@[euler "E41, 130"]
theorem sum_inv_pow_six : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 6) (π ^ 6 / 945) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 6) hasSum_zeta_six (by simp)

/-- **§. 13, p. 130**: `1 + 1/2⁸ + 1/3⁸ + ⋯ = π⁸/9450`. -/
@[euler "E41, 130"]
theorem sum_inv_pow_eight : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 8) (π ^ 8 / 9450) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 8) hasSum_zeta_eight (by simp)

/-- **§. 18, p. 133**: `1 + 1/2¹⁰ + 1/3¹⁰ + ⋯ = π¹⁰/93555`. -/
@[euler "E41, 133"]
theorem sum_inv_pow_ten : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 10) (π ^ 10 / 93555) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 10) hasSum_zeta_ten (by simp)

/-- **§. 18, p. 133**: `1 + 1/2¹² + 1/3¹² + ⋯ = 691 π¹²/(6825 · 93555)`. -/
@[euler "E41, 133"]
theorem sum_inv_pow_twelve :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 12) (691 * π ^ 12 / (6825 * 93555)) :=
  hasSum_succ (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 12) hasSum_zeta_twelve (by simp)

/-! ### The product of the sine -/

/-- **§. 16, p. 132**: `sin s = s (1 − s²/π²)(1 − s²/4π²)(1 − s²/9π²)⋯`, as the limit of the
partial products. -/
@[euler "E41, 132"]
theorem tendsto_sin_prod (s : ℝ) :
    Tendsto (fun n : ℕ ↦ s * ∏ j ∈ Finset.range n, (1 - s ^ 2 / ((j + 1) ^ 2 * π ^ 2))) atTop
      (𝓝 (Real.sin s)) := by
  have h := Real.tendsto_euler_sin_prod (s / π)
  have e : π * (s / π) = s := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self Real.pi_ne_zero, mul_one]
  rw [e] at h
  refine h.congr fun n ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [div_pow, div_div, mul_comm (π ^ 2)]

end Euler.E041
