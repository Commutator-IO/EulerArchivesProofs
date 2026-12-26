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
# Euler, E123: a continued fraction that does not converge (§ 1, p. 32)

Leonhard Euler, « De fractionibus continuis observationes », Commentarii academiae scientiarum
Petropolitanae 11 (1750), pp. 32–81.

**What the page states.** The value of a continued fraction is the sum of a series with alternate
signs, `B/P − BD/PQ + BDF/QR − …`, and this series « semper est convergens » when all the letters
are positive, because each term is less than the one before.

**What this file proves.** Take all the numerators equal to `1` and denominators `b₀, b₁, …` that
are positive. The terms do decrease (`term_antitone`), but if the sum of the denominators is finite
they do not tend to `0`, and the series does not converge (`not_convergent`). So it is for the
denominators `1/2, 1/4, 1/8, …` (`halves`).


**The fraction for the exponent 2.** On p. 37 (§ 9) only the fractions with negative members are
said to diverge. The first, for `∫ x^(n−1) dx/(1 + x^m)²`, has positive members when `m > n`. For
`m = 2`, `n = 1` its convergents are the sums of `1 − 2/3 + 3/5 − 4/7 + …`, whose terms tend to
`1/2`, and it does not converge either (`page_37`).

**Limits.** Only numerators equal to `1`.

**Already known.** The condition on the sum of the denominators is the theorem of Stern and Stolz.
-/

namespace Euler.E123

open Filter Topology

/-- Euler's letters `1, P, Q, R, …` for numerators equal to `1`. -/
def den (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => b 0
  | n + 2 => b (n + 1) * den b (n + 1) + den b n

theorem den_pos (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) : ∀ n, 0 < den b n
  | 0 => one_pos
  | 1 => hb 0
  | n + 2 => add_pos (mul_pos (hb _) (den_pos b hb (n + 1))) (den_pos b hb n)

/-- The terms of the series, without their signs, do not increase, as Euler says. -/
@[euler "E123, 32"]
theorem term_antitone (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (n : ℕ) :
    1 / (den b (n + 1) * den b (n + 2)) < 1 / (den b n * den b (n + 1)) := by
  have h0 := den_pos b hb n
  have h1 := den_pos b hb (n + 1)
  refine one_div_lt_one_div_of_lt (mul_pos h0 h1) ?_
  rw [den, mul_comm (den b n)]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ (mul_pos (hb _) h1)) h1

/-- If the sum of the denominators is finite, the letters `P, Q, R, …` are bounded. -/
theorem den_bounded (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ C, 0 < C ∧ ∀ n, den b n ≤ C := by
  have key : ∀ n, den b n + den b (n + 1) ≤
      (1 + b 0) * Real.exp (∑ i ∈ Finset.range n, b (i + 1)) := by
    intro n
    induction n with
    | zero => simp [den]
    | succ n ih =>
      have h0 := den_pos b hb n
      have h1 := den_pos b hb (n + 1)
      rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      calc den b (n + 1) + den b (n + 2)
          ≤ (den b n + den b (n + 1)) * (1 + b (n + 1)) := by
            rw [den]
            nlinarith [mul_pos (hb (n + 1)) h0]
        _ ≤ _ := by
            refine mul_le_mul ih ?_ (by linarith [hb (n + 1)]) (by have := hb 0; positivity)
            linarith [Real.add_one_le_exp (b (n + 1))]
  refine ⟨(1 + b 0) * Real.exp (∑' i, b (i + 1)), by have := hb 0; positivity, fun n ↦ ?_⟩
  have hs' : Summable fun i ↦ b (i + 1) := (summable_nat_add_iff 1).2 hs
  calc den b n ≤ den b n + den b (n + 1) := by linarith [den_pos b hb (n + 1)]
    _ ≤ _ := key n
    _ ≤ _ := by
      have := hb 0
      gcongr
      exact hs'.sum_le_tsum _ fun i _ ↦ (hb _).le

/-- § 1. The series of the continued fraction does not converge if the sum of the denominators is
finite. -/
@[euler "E123, 32"]
theorem not_convergent (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ¬ ∃ L, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (den b i * den b (i + 1)))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨C, hC, h⟩ := den_bounded b hb hs
  have h1 := ((hL.comp (tendsto_add_atTop_nat 1)).sub hL).abs
  rw [sub_self, abs_zero] at h1
  have h2 : 1 / (C * C) ≤ 0 := by
    refine ge_of_tendsto' h1 fun n ↦ ?_
    have p0 := den_pos b hb n
    have p1 := den_pos b hb (n + 1)
    simp only [Function.comp_apply]
    rw [Finset.sum_range_succ, add_sub_cancel_left, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (mul_pos p0 p1)]
    exact one_div_le_one_div_of_le (mul_pos p0 p1) (mul_le_mul (h _) (h _) p1.le hC.le)
  have : 0 < 1 / (C * C) := by positivity
  linarith

/-- The denominators `1/2, 1/4, 1/8, …`. -/
@[euler "E123, 32"]
theorem halves : ¬ ∃ L, Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
    (-1 : ℝ) ^ i / (den (fun n ↦ (1 / 2) ^ (n + 1)) i * den (fun n ↦ (1 / 2) ^ (n + 1)) (i + 1)))
      atTop (𝓝 L) :=
  not_convergent _ (fun n ↦ by positivity)
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num)))

/-! ### The fraction for the exponent `2` -/

/-- The numerators of the fraction for the exponent `2` with `m = 2`, `n = 1`:
`2·1`, `1·3·3²`, `2·4·5²`, `3·5·7²`, …; all the denominators are `1`. -/
def num2 : ℕ → ℝ
  | 0 => 2
  | k + 1 => (k + 1) * (k + 3) * (2 * k + 3) ^ 2

/-- The numerators of its convergents. -/
def P2 : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => P2 (k + 1) + num2 (k + 1) * P2 k

/-- The denominators of its convergents. -/
def Q2 : ℕ → ℝ
  | 0 => 1
  | 1 => 3
  | k + 2 => Q2 (k + 1) + num2 (k + 1) * Q2 k

theorem Q2_step (k : ℕ) : 0 < Q2 k ∧ Q2 (k + 1) = (k + 1) * (2 * k + 3) * Q2 k := by
  induction k with
  | zero => norm_num [Q2]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [h2]; positivity, ?_⟩
    rw [show Q2 (k + 1 + 1) = Q2 (k + 1) + num2 (k + 1) * Q2 k from rfl, h2]
    simp only [num2]
    push_cast
    ring

theorem P2_step (k : ℕ) : P2 (k + 1) / Q2 (k + 1) - P2 k / Q2 k =
    (-1) ^ (k + 1) * ((k + 2) / (2 * k + 3)) := by
  induction k with
  | zero => norm_num [P2, Q2]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := Q2_step k
    have h3 := (Q2_step (k + 1)).2
    have h4 : (0 : ℝ) < 2 * k + 3 := by positivity
    have h5 : (0 : ℝ) < 2 * k + 5 := by positivity
    rw [h2] at h3 ih
    rw [h3, h2, show P2 (k + 1 + 1) = P2 (k + 1) + num2 (k + 1) * P2 k from rfl]
    generalize P2 (k + 1) = p₁ at ih ⊢
    generalize P2 k = p₀ at ih ⊢
    generalize Q2 k = q at h1 ih ⊢
    simp only [num2]
    rw [pow_succ (-1 : ℝ) (k + 1)]
    have e : (-1 : ℝ) ^ (k + 1) = (p₁ / ((k + 1) * (2 * k + 3) * q) - p₀ / q) *
        ((2 * k + 3) / (k + 2)) := by
      rw [ih]; field_simp
    rw [e]
    push_cast
    field_simp
    ring

/-- **§ 9, p. 37**: this fraction does not converge, though all its members are positive. -/
@[euler "E123, 37"]
theorem page_37 : ¬ ∃ L, Tendsto (fun k ↦ P2 k / Q2 k) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h := (((tendsto_add_atTop_iff_nat 1).2 hL).sub hL).abs
  rw [sub_self, abs_zero] at h
  have h1 := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨k, hk⟩ := h1.exists
  rw [P2_step, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity), div_lt_iff₀ (by positivity)] at hk
  linarith

end Euler.E123
