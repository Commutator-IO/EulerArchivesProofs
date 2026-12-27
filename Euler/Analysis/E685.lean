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

The right condition, for positive letters, is that `θ/b + θ/c + θ/d + …` be infinite: the series
has the sum `a/θ` then, and only then (`sum_iff`).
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

/-- The last term, with its multiplier, is `a/θ` times a product. -/
theorem last_term {a θ : ℝ} {b : ℕ → ℝ} (hθ : 0 < θ) (hb : ∀ k, 0 < b k) (n : ℕ) :
    term a θ b n * ((b n + θ) / θ) = a / θ * (∏ k ∈ Finset.range n, (1 + θ / b k))⁻¹ := by
  induction n with
  | zero =>
    have := hb 0
    simp only [term, Finset.range_zero, Finset.prod_empty]
    field_simp
  | succ n ih =>
    have h1 := hb n
    have h2 := hb (n + 1)
    rw [Finset.prod_range_succ, mul_inv, ← mul_assoc, ← ih]
    simp only [term]
    field_simp

/-- **p. 52, § 19**, put right: for positive letters the series without end has the sum `a/θ`
exactly when `θ/b + θ/c + θ/d + …` is infinite. -/
@[euler "E685, 52"]
theorem sum_iff {a θ : ℝ} {b : ℕ → ℝ} (ha : 0 < a) (hθ : 0 < θ) (hb : ∀ k, 0 < b k) :
    HasSum (term a θ b) (a / θ) ↔ ¬ Summable fun k ↦ θ / b k := by
  have hp : ∀ k, 0 < term a θ b k := by
    intro k
    induction k with
    | zero => exact div_pos ha (add_pos (hb 0) hθ)
    | succ k ih => exact mul_pos ih (div_pos (hb k) (add_pos (hb _) hθ))
  have hq : ∀ k, 0 < θ / b k := fun k ↦ div_pos hθ (hb k)
  have hs : ∀ n, ∑ k ∈ Finset.range n, term a θ b k =
      a / θ - a / θ * (∏ k ∈ Finset.range n, (1 + θ / b k))⁻¹ := fun n ↦ by
    rw [← last_term hθ hb, eq_sub_iff_add_eq]
    exact finite_sum hθ.ne' (fun k ↦ (add_pos (hb k) hθ).ne') n
  have h1 : ∀ n, 1 ≤ ∏ k ∈ Finset.range n, (1 + θ / b k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      nlinarith [hq n]
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ (hp k).le]
  simp only [hs]
  constructor
  · intro h hsum
    have hle : ∀ n, a / θ - a / θ * (∏ k ∈ Finset.range n, (1 + θ / b k))⁻¹ ≤
        a / θ - a / θ * (Real.exp (∑' k, θ / b k))⁻¹ := by
      intro n
      have : ∏ k ∈ Finset.range n, (1 + θ / b k) ≤ Real.exp (∑' k, θ / b k) :=
        (Real.prod_one_add_le_exp_sum _ fun k ↦ (hq k).le).trans
          (Real.exp_le_exp.2 (hsum.sum_le_tsum _ fun k _ ↦ (hq k).le))
      have := inv_anti₀ (by linarith [h1 n]) this
      have := mul_le_mul_of_nonneg_left this (div_pos ha hθ).le
      linarith
    have := le_of_tendsto' h hle
    have : 0 < a / θ * (Real.exp (∑' k, θ / b k))⁻¹ := by positivity
    linarith
  · intro h
    have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ (hq k).le).1 h
    have hP : Filter.Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 + θ / b k)) Filter.atTop
        Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun n ↦ ?_) ht
      have : ∀ n, 1 + ∑ k ∈ Finset.range n, θ / b k ≤ ∏ k ∈ Finset.range n, (1 + θ / b k) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, Finset.prod_range_succ]
          nlinarith [mul_le_mul_of_nonneg_right (h1 n) (hq n).le]
      linarith [this n]
    have := (hP.inv_tendsto_atTop.const_mul (a / θ)).const_sub (a / θ)
    simpa using this

end Euler.E685
