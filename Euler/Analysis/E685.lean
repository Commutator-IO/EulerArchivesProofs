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
# Euler, E685: a series said always to have a sum (§ 19, p. 52)

Leonhard Euler, « Exercitatio analytica, ubi imprimis seriei maxime generalis summatio traditur »,
Nova Acta academiae scientiarum imperialis Petropolitanae 9 (1795), pp. 41–53.

**What the page states.** `a/θ = a/(b + θ) + a/(b + θ) · b/(c + θ) + …` without end, for any
letters: the last term vanishes, because all its factors are less than `1`.

**What this file proves.** With `a = θ = 1` and `b`, `c`, `d`, … the numbers `2`, `4`, `8`, … every
sum of the terms is less than `2/3`, and `a/θ` is `1` (`page_52`). The formula for a limited number
of terms is right (`finite_sum`).

**Limits.** The condition for the infinite series, that `θ/b + θ/c + …` be infinite, is not proved.
-/

namespace Euler.E685

/-- The terms: `a/(b₀ + θ)`, and each is the one before times `bₖ/(bₖ₊₁ + θ)`. -/
noncomputable def term (a θ : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => a / (b 0 + θ)
  | k + 1 => term a θ b k * (b k / (b (k + 1) + θ))

/-- **p. 52, § 19**: a limited number of terms, the last one being multiplied by `(bₙ + θ)/θ`. -/
@[euler "E685, 52"]
theorem finite_sum {a θ : ℝ} {b : ℕ → ℝ} (hθ : θ ≠ 0) (hb : ∀ k, b k + θ ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, term a θ b k + term a θ b n * ((b n + θ) / θ) = a / θ := by
  induction n with
  | zero =>
    have := hb 0
    simp only [Finset.range_zero, Finset.sum_empty, term]
    field_simp
    ring
  | succ n ih =>
    rw [← ih, Finset.sum_range_succ]
    have := hb (n + 1)
    simp only [term]
    field_simp
    ring

/-- **p. 52, § 19**: `b`, `c`, `d`, … `= 2, 4, 8, …` and `a = θ = 1`. -/
@[euler "E685, 52"]
theorem page_52 (n : ℕ) :
    ∑ k ∈ Finset.range n, term 1 1 (fun k ↦ 2 ^ (k + 1)) k < 2 / 3 ∧ (2 / 3 : ℝ) < 1 / 1 := by
  refine ⟨?_, by norm_num⟩
  have hp : ∀ k, 0 < term 1 1 (fun k ↦ 2 ^ (k + 1)) k := by
    intro k
    induction k with
    | zero => norm_num [term]
    | succ k ih => simp only [term]; positivity
  have h : ∀ n, ∑ k ∈ Finset.range (n + 1), term 1 1 (fun k ↦ 2 ^ (k + 1)) k +
      term 1 1 (fun k ↦ 2 ^ (k + 1)) n ≤ 2 / 3 := by
    intro n
    induction n with
    | zero => norm_num [term]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : term 1 1 (fun k ↦ 2 ^ (k + 1)) (n + 1) ≤
          term 1 1 (fun k ↦ 2 ^ (k + 1)) n * (1 / 2) := by
        simp only [term]
        refine mul_le_mul_of_nonneg_left ?_ (hp n).le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        ring_nf
        linarith
      linarith
  cases n with
  | zero => norm_num
  | succ n => linarith [h n, hp n]

end Euler.E685
