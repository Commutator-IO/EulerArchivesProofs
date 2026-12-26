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

end Euler.E123
