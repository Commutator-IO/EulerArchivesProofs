/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
public import Euler.Analysis.E352Conjecture

@[expose] public section

/-!
# Euler, E592: a slip in the series for φ^γ/sin φ (§§ 13–15)

Leonhard Euler, « De resolutione fractionum transcendentium in infinitas fractiones simplices »,
Opuscula analytica 2 (1785), pp. 102–137.

**What the pages state.** For an odd number `γ` (§ 14, p. 113)
`λ^γ π/(2 sin λπ) = 1/(1 − λλ) − 2^γ/(4 − λλ) + 3^γ/(9 − λλ) − ⋯`, obtained by joining the terms of
`1/(nπ − φ)` and `1/(nπ + φ)` two by two.

**What this file proves.** The numerators should be `n^(γ+1)`, as the joining of two terms shows
(`two_terms`). For `γ = 1`, `λ = 1/2` the printed series converges, but to `1`, while the left side
is `π/4` (`printed`). The series with `n^(γ+1)` does not converge; with the sum `1/2` that Euler
gives to `1 − 1 + 1 − ⋯` in § 13, it has the value `π/4` (`right`).

**In general.** For every odd `γ` and every `λ` that is not a whole number the corrected series,
with the numerators `n^(γ+1)`, has the sum `λ^γ π/(2 sin λπ)`, the sum being taken as Euler takes
it: the limit of `u₁ − u₂ x + u₃ x² − ⋯` when `x` increases to `1` (`general`).
-/

namespace Euler.E592

open Filter Topology Real Finset

/-- **§ 14**: two terms joined, the numerator being `n^γ`: it becomes `n^(γ+1)`. -/
@[euler "E592, 113"]
theorem two_terms {n φ : ℝ} (γ : ℕ) (h1 : n * π - φ ≠ 0) (h2 : n * π + φ ≠ 0) :
    n ^ γ / (n * π - φ) + n ^ γ / (n * π + φ) =
      2 * π * (n ^ (γ + 1) / (n ^ 2 * π ^ 2 - φ ^ 2)) := by
  have h3 : n ^ 2 * π ^ 2 - φ ^ 2 ≠ 0 := by
    rw [show n ^ 2 * π ^ 2 - φ ^ 2 = (n * π - φ) * (n * π + φ) by ring]
    exact mul_ne_zero h1 h2
  field_simp
  ring

/-- The left side of the formula of § 14 for `γ = 1`, `λ = 1/2`. -/
theorem left_side : (1 / 2 : ℝ) ^ 1 * π / (2 * sin (1 / 2 * π)) = π / 4 := by
  rw [show 1 / 2 * π = π / 2 by ring, sin_pi_div_two]
  ring

theorem tendsto_small : Tendsto (fun N : ℕ ↦ (-1 : ℝ) ^ N / (2 * N + 1)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) (fun N ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h : (0 : ℝ) < 2 * N + 1 := by positivity
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg h.le]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [N.cast_nonneg (α := ℝ)])

/-- **§ 14** does not hold for `γ = 1`, `λ = 1/2`: the series has the sum `1`, not `π/4`. -/
@[euler "E592, 113"]
theorem printed : Tendsto (fun N ↦ ∑ i ∈ range N,
    (-1 : ℝ) ^ i * (((i : ℝ) + 1) ^ 1 / (((i : ℝ) + 1) ^ 2 - (1 / 2) ^ 2))) atTop (𝓝 1) ∧
      (1 / 2 : ℝ) ^ 1 * π / (2 * sin (1 / 2 * π)) ≠ 1 := by
  constructor
  · have key (N : ℕ) : ∑ i ∈ range N,
        (-1 : ℝ) ^ i * (((i : ℝ) + 1) ^ 1 / (((i : ℝ) + 1) ^ 2 - (1 / 2) ^ 2)) =
          1 - (-1 : ℝ) ^ N / (2 * N + 1) := by
      induction N with
      | zero => norm_num
      | succ N ih =>
        have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (2 * ((N : ℝ) + 1) + 1) ≠ 0 := by positivity
        have h3 : ((N : ℝ) + 1) ^ 2 - (1 / 2) ^ 2 = (2 * N + 1) * (2 * (N + 1) + 1) / 4 := by ring
        rw [sum_range_succ, ih, h3, pow_succ]
        push_cast
        field_simp
        ring
    simp_rw [key]
    simpa using tendsto_small.const_sub 1
  · rw [left_side]
    linarith [pi_lt_four]

/-- **§ 14, put right**, for `γ = 1`, `λ = 1/2`: with the numerators `n²`, each term diminished by
`1`, the series has the sum `π/4 − 1/2`, the `1/2` being Euler's sum of `1 − 1 + 1 − ⋯`. -/
@[euler "E592, 112, 113"]
theorem right : Tendsto (fun N ↦ ∑ i ∈ range N,
    (-1 : ℝ) ^ i * (((i : ℝ) + 1) ^ (1 + 1) / (((i : ℝ) + 1) ^ 2 - (1 / 2) ^ 2) - 1)) atTop
      (𝓝 ((1 / 2 : ℝ) ^ 1 * π / (2 * sin (1 / 2 * π)) - 1 / 2)) := by
  rw [left_side]
  have key (N : ℕ) : ∑ i ∈ range N,
      (-1 : ℝ) ^ i * (((i : ℝ) + 1) ^ (1 + 1) / (((i : ℝ) + 1) ^ 2 - (1 / 2) ^ 2) - 1) =
        ∑ i ∈ range N, (-1 : ℝ) ^ i / (2 * i + 1) + ((-1 : ℝ) ^ N / (2 * N + 1) - 1) / 2 := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * ((N : ℝ) + 1) + 1) ≠ 0 := by positivity
      have h3 : ((N : ℝ) + 1) ^ 2 - (1 / 2) ^ 2 = (2 * N + 1) * (2 * (N + 1) + 1) / 4 := by ring
      rw [sum_range_succ, ih, h3, sum_range_succ, pow_succ (-1 : ℝ)]
      push_cast
      field_simp
      ring
  simp_rw [key]
  convert tendsto_sum_pi_div_four.add ((tendsto_small.sub_const 1).div_const 2) using 2
  ring

/-- The series of the cotangent, twice its terms of even rank less all its terms: the series of
`1/sin`. -/
theorem hasSum_csc {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (2 * z / (((k : ℂ) + 1) ^ 2 - z ^ 2)))
      (π / Complex.sin (π * z) - 1 / z) := by
  let g (z : ℂ) (k : ℕ) : ℂ := 1 / (z - ((k : ℂ) + 1)) + 1 / (z + ((k : ℂ) + 1))
  have cot {z : ℂ} (hz : z ∈ Complex.integerComplement) :
      HasSum (g z) (π * Complex.cot (π * z) - 1 / z) := by
    have h1 : Summable (g z) := by
      refine (summable_cotTerm hz).congr fun k ↦ ?_
      simp [cotTerm, g]
    rw [cot_series_rep' hz]
    exact h1.hasSum
  have hz2 : z / 2 ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    exact hz ⟨2 * n, by push_cast; rw [hn]; ring⟩
  have h2 : HasSum (fun k : ℕ ↦ if Odd k then 2 * g z k else 0)
      (π * Complex.cot (π * (z / 2)) - 1 / (z / 2)) := by
    have hinj : Function.Injective fun j : ℕ ↦ 2 * j + 1 := fun a b h ↦ by simpa using h
    rw [← hinj.hasSum_iff]
    · refine (cot hz2).congr_fun fun j ↦ ?_
      have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
      simp only [Function.comp_apply, ho, ite_true, g]
      have e1 : z / 2 - ((j : ℂ) + 1) = (z - (((2 * j + 1 : ℕ) : ℂ) + 1)) / 2 := by
        push_cast; ring
      have e2 : z / 2 + ((j : ℂ) + 1) = (z + (((2 * j + 1 : ℕ) : ℂ) + 1)) / 2 := by
        push_cast; ring
      rw [e1, e2, one_div_div, one_div_div]
      ring
    · intro k hk
      rw [ite_eq_right]
      rintro ⟨j, rfl⟩
      exact hk ⟨j, rfl⟩
  have hs : Complex.sin (π * z) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.1 h
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    exact hz ⟨n, mul_left_cancel₀ hp (by rw [hn]; ring)⟩
  convert h2.sub (cot hz) using 1
  · ext k
    have a1 : z - ((k : ℂ) + 1) ≠ 0 := fun h ↦ hz ⟨k + 1, by push_cast; linear_combination -h⟩
    have a2 : z + ((k : ℂ) + 1) ≠ 0 := fun h ↦ hz ⟨-(k + 1), by push_cast; linear_combination -h⟩
    have a3 : ((k : ℂ) + 1) ^ 2 - z ^ 2 ≠ 0 := by
      rw [show ((k : ℂ) + 1) ^ 2 - z ^ 2 = -((z - ((k : ℂ) + 1)) * (z + ((k : ℂ) + 1))) by ring]
      exact neg_ne_zero.2 (mul_ne_zero a1 a2)
    have e : g z k = -(2 * z / (((k : ℂ) + 1) ^ 2 - z ^ 2)) := by
      simp only [g]
      field_simp
      ring
    rcases Nat.even_or_odd k with h | h
    · simp only [h.neg_one_pow, Nat.not_odd_iff_even.2 h, ite_false, e]
      ring
    · simp only [h.neg_one_pow, h, ite_true, e]
      ring
  · have e1 : π * z = 2 * (π * (z / 2)) := by ring
    rw [e1, Complex.sin_two_mul] at hs
    have h3 : Complex.sin (π * (z / 2)) ≠ 0 := fun h ↦ hs (by rw [h]; ring)
    have h4 : Complex.cos (π * (z / 2)) ≠ 0 := fun h ↦ hs (by rw [h]; ring)
    have h5 : z ≠ 0 := Complex.integerComplement.ne_zero hz
    rw [Complex.cot, Complex.cot, e1, Complex.sin_two_mul, Complex.cos_two_mul]
    generalize Complex.sin (π * (z / 2)) = a at h3 ⊢
    generalize Complex.cos (π * (z / 2)) = b at h4 ⊢
    field_simp
    ring

/-- The part that converges. -/
theorem hasSum_csc_real {l : ℝ} (hl : ∀ n : ℤ, l ≠ n) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (2 * l / (((k : ℝ) + 1) ^ 2 - l ^ 2)))
      (π / sin (l * π) - 1 / l) := by
  have h := hasSum_csc (z := l) (by
    rintro ⟨n, hn⟩
    exact hl n (by exact_mod_cast hn.symm))
  rw [← Complex.hasSum_ofReal]
  push_cast
  rwa [mul_comm (l : ℂ)]

/-- **§ 14, put right**: for every odd `γ = 2q + 1` and every `λ` that is not a whole number. -/
@[euler "E592, 113"]
theorem general (q : ℕ) {l : ℝ} (hl : ∀ n : ℤ, l ≠ n) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ,
      (-1) ^ k * (((k : ℝ) + 1) ^ (2 * q + 2) / (((k : ℝ) + 1) ^ 2 - l ^ 2)) * x ^ k) (𝓝[<] 1)
      (𝓝 (l ^ (2 * q + 1) * π / (2 * sin (l * π)))) := by
  have h0 : l ≠ 0 := by simpa using hl 0
  have hd (k : ℕ) : ((k : ℝ) + 1) ^ 2 - l ^ 2 ≠ 0 := by
    rw [show ((k : ℝ) + 1) ^ 2 - l ^ 2 = -((l - (k + 1)) * (l + (k + 1))) by ring]
    refine neg_ne_zero.2 (mul_ne_zero (fun h ↦ hl (k + 1) ?_) fun h ↦ hl (-(k + 1)) ?_) <;>
      push_cast <;> linarith
  have hs : sin (l * π) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
    exact hl n (mul_right_cancel₀ pi_ne_zero hn.symm)
  -- the series and its limit, `r q` standing for the fraction
  let r (q k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (2 * q + 2) / (((k : ℝ) + 1) ^ 2 - l ^ 2)
  let c (k : ℕ) : ℝ := (-1) ^ k * (2 * l / (((k : ℝ) + 1) ^ 2 - l ^ 2))
  have hc := hasSum_csc_real hl
  have sc {x : ℝ} (hx : |x| < 1) : Summable fun k ↦ c k * x ^ k := by
    refine Summable.of_norm_bounded hc.summable.norm fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.le)
  have e0 (k : ℕ) (x : ℝ) : (-1) ^ k * r 0 k * x ^ k =
      (-1) ^ k * ((k : ℝ) + 1) ^ 0 * x ^ k + l / 2 * (c k * x ^ k) := by
    have := hd k
    simp only [r, c]
    field_simp
    ring
  have e1 (q k : ℕ) (x : ℝ) : (-1) ^ k * r (q + 1) k * x ^ k =
      (-1) ^ k * ((k : ℝ) + 1) ^ (2 * q + 2) * x ^ k + l ^ 2 * ((-1) ^ k * r q k * x ^ k) := by
    have := hd k
    simp only [r]
    field_simp
    ring
  have sr (q : ℕ) {x : ℝ} (hx : |x| < 1) : Summable fun k ↦ (-1) ^ k * r q k * x ^ k := by
    induction q with
    | zero =>
      simp_rw [e0]
      exact (E352.summable_G 0 hx).add ((sc hx).mul_left _)
    | succ q ih =>
      simp_rw [e1]
      exact (E352.summable_G _ hx).add (ih.mul_left _)
  have near : ∀ᶠ x : ℝ in 𝓝[<] 1, |x| < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [abs_of_pos hx.1]
    exact hx.2
  change Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * r q k * x ^ k) _ _
  induction q with
  | zero =>
    have h1 := (E352.tendsto_abel 0).add
      ((tendsto_tsum_powerSeries_nhdsWithin_lt hc.tendsto_sum_nat).const_mul (l / 2))
    have h2 : (E352.e 0 : ℝ) + l / 2 * (π / sin (l * π) - 1 / l) =
        l ^ (2 * 0 + 1) * π / (2 * sin (l * π)) := by
      have : E352.e 0 = 1 / 2 := by norm_num [E352.e]
      rw [this]
      push_cast
      field_simp
      ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [near] with x hx
    simp_rw [e0]
    rw [(E352.summable_G 0 hx).tsum_add ((sc hx).mul_left _), tsum_mul_left]
    rfl
  | succ q ih =>
    have h1 := (E352.tendsto_abel (2 * q + 2)).add (ih.const_mul (l ^ 2))
    have h2 : (E352.e (2 * q + 2) : ℝ) + l ^ 2 * (l ^ (2 * q + 1) * π / (2 * sin (l * π))) =
        l ^ (2 * (q + 1) + 1) * π / (2 * sin (l * π)) := by
      have : E352.e (2 * q + 2) = 0 := by
        rw [E352.e, bernoulli'_eq_zero_of_odd ⟨q + 1, by ring⟩ (by lia)]
        simp
      rw [this]
      push_cast
      ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [near] with x hx
    simp_rw [e1]
    rw [(E352.summable_G _ hx).tsum_add ((sr q hx).mul_left _), tsum_mul_left]
    rfl

end Euler.E592
