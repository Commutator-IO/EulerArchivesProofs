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
# Euler, E477: a sign in the general rule for double sums (§ 36, p. 183)

Leonhard Euler, « Meditationes circa singulare serierum genus », Novi Commentarii academiae
scientiarum Petropolitanae 20 (1776), pp. 140–186.

**What the page states.** `qᵐ` is the sum of `1/zᵐ(1 + 1/2ⁿ + … + 1/zⁿ)`, `pᵏ` that of `1/zᵏ`. For
`m + n = 5`, `m = 2` the general rule is `q² = p² + (11/2)p⁵ + 3p³`; here `p²` and `p³` both stand
for the product of the two sums.

**What this file proves.** The sum is less than `3` (`sum_lt`) and the printed value is greater than
`9` (`page_183`). With the bracketed terms taken with the opposite sign the rule is that of p. 179,
`q² = (11/2)p⁵ − 2p²p³`.

It also proves two relations of the paper: a sum and the one with the exponents exchanged are
together the product of the two simple sums with the sum of the total exponent
(`exchange`), so that for equal exponents each sum is known (`equal_exponents`).

That the right rule holds is proved in `Euler.Analysis.E477Odd` (`general_even`, `general_odd`).
-/

open Real

namespace Euler.E477

/-- Euler's `pᵏ`. -/
noncomputable def p (k : ℕ) : ℝ := ∑' z : ℕ, 1 / ((z : ℝ) + 1) ^ k

/-- Euler's `qᵐ`, with the exponent `n` in the bracket. -/
noncomputable def q (m n : ℕ) : ℝ :=
  ∑' z : ℕ, 1 / ((z : ℝ) + 1) ^ m * ∑ i ∈ Finset.range (z + 1), 1 / ((i : ℝ) + 1) ^ n

theorem summable_p {k : ℕ} (hk : 1 < k) : Summable fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ k := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 hk)
  exact_mod_cast h

theorem p_two : p 2 = π ^ 2 / 6 := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at h
  unfold p
  rw [← h.tsum_eq]
  push_cast
  rfl

theorem one_lt_p {k : ℕ} (hk : 1 < k) : 1 < p k := by
  have h := (summable_p hk).sum_le_tsum (Finset.range 2) fun z _ ↦ by positivity
  have h2 : 0 < 1 / (((1 : ℕ) : ℝ) + 1) ^ k := by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at h
  exact (lt_add_of_pos_right 1 h2).trans_le h

theorem p_anti {k : ℕ} (hk : 2 ≤ k) : p k ≤ p 2 := by
  refine (summable_p (by omega)).tsum_le_tsum (fun z ↦ ?_) (summable_p (by norm_num))
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith [z.cast_nonneg (α := ℝ)]) hk)

theorem inner_le {n : ℕ} (hn : 1 < n) (z : ℕ) :
    ∑ i ∈ Finset.range (z + 1), 1 / ((i : ℝ) + 1) ^ n ≤ p n :=
  (summable_p hn).sum_le_tsum _ fun i _ ↦ by positivity

/-- Every sum `qᵐ` is less than `pᵐpⁿ`. -/
@[euler "E477, 183"]
theorem q_le {m n : ℕ} (hm : 1 < m) (hn : 1 < n) : q m n ≤ p m * p n := by
  unfold q
  have s := (summable_p hm).mul_right (p n)
  have b : ∀ z : ℕ, 1 / ((z : ℝ) + 1) ^ m * ∑ i ∈ Finset.range (z + 1), 1 / ((i : ℝ) + 1) ^ n ≤
      1 / ((z : ℝ) + 1) ^ m * p n := fun z ↦
    mul_le_mul_of_nonneg_left (inner_le hn z) (by positivity)
  rw [p, ← tsum_mul_right]
  exact (s.of_nonneg_of_le (fun z ↦ by positivity) b).tsum_le_tsum b s

theorem summable_q {m n : ℕ} (hm : 1 < m) (hn : 1 < n) : Summable fun z : ℕ ↦
    1 / ((z : ℝ) + 1) ^ m * ∑ i ∈ Finset.range (z + 1), 1 / ((i : ℝ) + 1) ^ n :=
  ((summable_p hm).mul_right (p n)).of_nonneg_of_le (fun z ↦ by positivity) fun z ↦
    mul_le_mul_of_nonneg_left (inner_le hn z) (by positivity)

/-- The two sums with the exponents exchanged: `S(m, n) + S(n, m) = pᵐ pⁿ + pᵐ⁺ⁿ`. -/
@[euler "E477, 142"]
theorem exchange {m n : ℕ} (hm : 1 < m) (hn : 1 < n) :
    q m n + q n m = p m * p n + p (m + n) := by
  have h1 := ((summable_q hm hn).hasSum.add (summable_q hn hm).hasSum).tendsto_sum_nat
  have h2 := ((summable_p hm).hasSum.tendsto_sum_nat.mul
    (summable_p hn).hasSum.tendsto_sum_nat).add
    (summable_p (k := m + n) (by lia)).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    rw [← ih, pow_add]
    field_simp
    ring

/-- For equal exponents the sum is known. -/
@[euler "E477, 143"]
theorem equal_exponents {m : ℕ} (hm : 1 < m) : q m m = (p m ^ 2 + p (2 * m)) / 2 := by
  have h := exchange hm hm
  rw [← two_mul m] at h
  linarith

/-- **§ 36, p. 183**: the sum for `m = 2`, `n = 3`. -/
@[euler "E477, 183"]
theorem sum_lt : q 2 3 < 3 := by
  have h := q_le (m := 2) (n := 3) (by norm_num) (by norm_num)
  have h3 := p_anti (k := 3) (by norm_num)
  have h1 := one_lt_p (k := 3) (by norm_num)
  rw [p_two] at h h3
  have u : π ^ 2 / 6 < 1.7 := by nlinarith [pi_lt_d2, pi_pos]
  nlinarith

/-- **§ 36, p. 183**: the printed rule. -/
@[euler "E477, 183"]
theorem page_183 : 9 < p 2 * p 3 + 11 / 2 * p 5 + 3 * (p 2 * p 3) ∧
    q 2 3 ≠ p 2 * p 3 + 11 / 2 * p 5 + 3 * (p 2 * p 3) := by
  have h2 := one_lt_p (k := 2) (by norm_num)
  have h3 := one_lt_p (k := 3) (by norm_num)
  have h5 := one_lt_p (k := 5) (by norm_num)
  have h23 : 1 < p 2 * p 3 := by nlinarith
  have h : 9 < p 2 * p 3 + 11 / 2 * p 5 + 3 * (p 2 * p 3) := by linarith
  exact ⟨h, by linarith [sum_lt] |> fun a : q 2 3 < _ ↦ a.ne⟩

end Euler.E477
