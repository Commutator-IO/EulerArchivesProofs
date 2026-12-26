/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E477
import Euler.Attr

@[expose] public section

/-!
# Euler, E788: the double sums of the eighth order (letter to Goldbach, p. 190)

Leonhard Euler to Christian Goldbach, in P.-H. Fuss, « Correspondance mathématique et physique de
quelques célèbres géomètres du XVIIIème siècle », t. I, St. Petersburg 1843.

**What the page states.** `c = 1 + (1/2⁶)(1 + 1/2²) + (1/3⁶)(1 + 1/2² + 1/3²) + …` is
`2BD − (3/2)CC + (1/4)G`, where `B`, `C`, `D`, `G` are the sums of the inverse powers of the
exponents `3`, `4`, `5`, `8`.

**What this file proves.** `c` is greater than `1`, as its first term is `1`, and the expression is
less than `1` (`page_190`).

**Limits.** The true value of `c`, `1,021897…`, is not given in terms of `B`, `C`, `D`, `G`.
-/

namespace Euler.E788

/-- **p. 190**: the sum of the inverse powers of the exponent `k`, for `k` from `3` on: the first
twenty terms and what the others make at most. -/
theorem p_le {k : ℕ} (hk : 3 ≤ k) :
    E477.p k ≤ (∑ z ∈ Finset.range 20, 1 / ((z : ℝ) + 1) ^ k) + 1 / 840 := by
  refine Real.tsum_le_of_sum_range_le (fun z ↦ by positivity) fun N ↦ ?_
  have h : ∀ M : ℕ, ∑ z ∈ Finset.range (20 + M), 1 / ((z : ℝ) + 1) ^ k ≤
      (∑ z ∈ Finset.range 20, 1 / ((z : ℝ) + 1) ^ k) + 1 / 840 -
        1 / (2 * ((20 + M : ℝ) * (21 + M))) := by
    intro M
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [← add_assoc, Finset.sum_range_succ]
      have h1 : 1 / (((20 + M : ℕ) : ℝ) + 1) ^ k ≤ 1 / ((21 + M : ℝ)) ^ 3 := by
        push_cast
        rw [show (20 + M + 1 : ℝ) = 21 + M by ring]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by linarith [M.cast_nonneg (α := ℝ)]) hk)
      have h2 : 1 / ((21 + M : ℝ)) ^ 3 ≤ 1 / (2 * ((20 + M : ℝ) * (21 + M))) -
          1 / (2 * ((21 + M : ℝ) * (22 + M))) := by
        have hM := M.cast_nonneg (α := ℝ)
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        have : 0 ≤ (21 + M : ℝ) ^ 2 * 4 := by positivity
        nlinarith
      push_cast at h1 ih ⊢
      rw [show (20 + (M + 1) : ℝ) = 21 + M by ring, show (21 + (M + 1) : ℝ) = 22 + M by ring]
      linarith
  have m : ∑ z ∈ Finset.range N, 1 / ((z : ℝ) + 1) ^ k ≤
      ∑ z ∈ Finset.range (20 + N), 1 / ((z : ℝ) + 1) ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun z _ _ ↦ by positivity
  have := h N
  have : 0 ≤ 1 / (2 * ((20 + N : ℝ) * (21 + N))) := by positivity
  linarith

/-- **p. 190**: `c` and the expression that is given for it. -/
@[euler "E788, 190"]
theorem page_190 : 1 < E477.q 6 2 ∧
    2 * E477.p 3 * E477.p 5 - 3 / 2 * (E477.p 4 * E477.p 4) + 1 / 4 * E477.p 8 < 1 := by
  constructor
  · have s : Summable fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ 6 *
        ∑ i ∈ Finset.range (z + 1), 1 / ((i : ℝ) + 1) ^ 2 :=
      ((E477.summable_p (by norm_num)).mul_right (E477.p 2)).of_nonneg_of_le
        (fun z ↦ by positivity) fun z ↦
          mul_le_mul_of_nonneg_left (E477.inner_le (by norm_num) z) (by positivity)
    have h := s.sum_le_tsum (Finset.range 2) fun z _ ↦ by positivity
    refine lt_of_lt_of_le ?_ h
    norm_num [Finset.sum_range_succ]
  · have b := p_le (k := 3) (by norm_num)
    have d := p_le (k := 5) (by norm_num)
    have g := p_le (k := 8) (by norm_num)
    have c : ∑ z ∈ Finset.range 20, 1 / ((z : ℝ) + 1) ^ 4 ≤ E477.p 4 :=
      (E477.summable_p (by norm_num)).sum_le_tsum _ fun z _ ↦ by positivity
    have b' : E477.p 3 ≤ 1.2021 := b.trans (by norm_num [Finset.sum_range_succ])
    have d' : E477.p 5 ≤ 1.0382 := d.trans (by norm_num [Finset.sum_range_succ])
    have g' : E477.p 8 ≤ 1.0053 := g.trans (by norm_num [Finset.sum_range_succ])
    have c' : 1.0822 ≤ E477.p 4 := le_trans (by norm_num [Finset.sum_range_succ]) c
    have b0 := E477.one_lt_p (k := 3) (by norm_num)
    have h1 : E477.p 3 * E477.p 5 ≤ 1.2021 * 1.0382 :=
      mul_le_mul b' d' (by linarith [E477.one_lt_p (k := 5) (by norm_num)]) (by norm_num)
    have h2 : 1.0822 * 1.0822 ≤ E477.p 4 * E477.p 4 :=
      mul_le_mul c' c' (by norm_num) (by linarith)
    linarith

end Euler.E788
