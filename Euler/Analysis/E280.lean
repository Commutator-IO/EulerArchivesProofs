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
# Euler, E280: series of arcs whose tangents follow a law (§§ 1–19, pp. 40–50)

Leonhard Euler, « De progressionibus arcuum circularium, quorum tangentes secundum certam legem
procedunt », Novi commentarii academiae scientiarum Petropolitanae 9 (1762/63, publ. 1764),
pp. 40–52.

**What the pages state.** P. 40: `π/4` is the sum of the arcs with the tangents `1/2`, `1/8`,
`1/18`, … or `1/(2xx)`, and of those with `1/3`, `1/7`, `1/13`, … or `1/(xx + x + 1)`. P. 42: the
sum of arcs with the tangents `(α − β)/(αβ + 1)`, `(β − γ)/(βγ + 1)`, …, and the case of a harmonic
progression. P. 46: the arcs with the tangents `1/(Lxx + Mx + N)` have the sum
`A tang. 2/(L + M)` if `MM + 4 = LL + 4LN`. P. 50: `π/8` is the sum of the arcs with the tangents
`1/2`, `−1/12`, `1/70`, `−1/408`, `1/2378`, ….

**What this file proves.** These statements (`page_42_finite`, `page_42`, `page_46`, `page_40`,
`page_50`), some of the series of pp. 43–45 (`page_44`, `page_45`), and the misprint of p. 44: the
page has `1/174` where the general term `1/(5xx − x − 1)` gives `1/173` (`misprint_44`).

From the fractions of `√3` (§ 20, pp. 50–51): the series of arcs with the tangents
`1/(2·1²)`, `1/(2·3²)`, `1/(2·11²)`, … for `π/6` (`page_51_doubled`) and `1/4`, `1/64`, `1/900`, …
for `π/12` (`page_51_twelfth`), and the numbers of the page, which confirm the two doubtful
readings `659` and `900` (`page_51_numbers`).

The general theorem on continued fractions (§§ 15–18): the fractions `1/0`, `a/1`,
`(ab + 1)/b`, … have the determinant `±1` (`det`), the denominators of the arcs grow by
`c(BB + 𝔅𝔅)` (`section_18`), and `A tang. 1/z` is the alternating sum of the arcs, exactly at
each fraction (`section_17`) and in the limit (`section_17_limit`). For `√2` (§ 19) the
denominators are `1, 5, 31, 179, 1045`, which confirms the doubtful reading `179`
(`section_19`). For `√3` (§ 20) the alternating sum of the arcs with the tangents `1`, `−1/3`,
`1/13`, `−1/47`, … tends to `π/6` (`section_20`, `section_20_numbers`). The converse of § 21,
the first step of its continued fraction (`section_21`).

**Limits.** Of § 21 only the first step of the continued fraction is formalised.
-/

namespace Euler.E280

open Real Filter Finset Topology

/-- **§ 2, p. 41**: the difference of two arcs. -/
theorem arctan_sub_eq {x y : ℝ} (h : -1 < x * y) :
    arctan x - arctan y = arctan ((x - y) / (x * y + 1)) := by
  have h1 := arctan_add (x := x) (y := -y) (by linarith)
  rw [arctan_neg, ← sub_eq_add_neg] at h1
  rw [h1]
  congr 1
  ring

/-- **§ 2, pp. 41–42**: the general form, for a finite number of arcs. -/
@[euler "E280, 42"]
theorem page_42_finite (u : ℕ → ℝ) (h : ∀ i, -1 < u i * u (i + 1)) (n : ℕ) :
    ∑ i ∈ range n, arctan ((u i - u (i + 1)) / (u i * u (i + 1) + 1)) =
      arctan (u 0) - arctan (u n) := by
  rw [← sum_range_sub' (fun i ↦ arctan (u i))]
  exact sum_congr rfl fun i _ ↦ (arctan_sub_eq (h i)).symm

/-- **§ 3, p. 42**: the harmonic progression. -/
@[euler "E280, 42"]
theorem page_42 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasSum (fun n : ℕ ↦ arctan (b * c / ((a + n * b) * (a + (n + 1) * b) + c ^ 2)))
      (arctan (c / a)) := by
  have hp (n : ℕ) : 0 < a + n * b := by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ arctan_nonneg.2 (by positivity)]
  have h1 (n : ℕ) : ∑ i ∈ range n, arctan (b * c / ((a + i * b) * (a + (i + 1) * b) + c ^ 2)) =
      arctan (c / a) - arctan (c / (a + n * b)) := by
    have h := page_42_finite (fun i ↦ c / (a + i * b)) (fun i ↦ by
      have := hp i
      have := hp (i + 1)
      have : 0 < c / (a + i * b) * (c / (a + ((i + 1 : ℕ) : ℝ) * b)) := by positivity
      linarith) n
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    rw [← h]
    refine sum_congr rfl fun i _ ↦ ?_
    have h2 := hp i
    have h3 := hp (i + 1)
    push_cast at h3 ⊢
    congr 1
    field_simp
    ring
  simp only [h1]
  have h2 : Tendsto (fun n : ℕ ↦ c / (a + n * b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hb))
  have h3 := (continuous_arctan.tendsto 0).comp h2
  rw [arctan_zero] at h3
  simpa using tendsto_const_nhds.sub h3

/-- **§ 12, p. 46**: the general theorem; `x` is `n + 1`. -/
@[euler "E280, 46"]
theorem page_46 {L M N : ℝ} (hL : 0 < L) (hM : 0 < L + M) (h : M ^ 2 + 4 = L ^ 2 + 4 * L * N) :
    HasSum (fun n : ℕ ↦ arctan (1 / (L * (n + 1) ^ 2 + M * (n + 1) + N)))
      (arctan (2 / (L + M))) := by
  have h1 := page_42 (a := (L + M) / 2) (b := L) (c := 1) (by linarith) hL one_pos
  rw [show 1 / ((L + M) / 2) = 2 / (L + M) by field_simp] at h1
  refine h1.congr_fun fun n ↦ ?_
  have h2 : ((L + M) / 2 + n * L) * ((L + M) / 2 + (n + 1) * L) + 1 ^ 2 =
      L * (L * (n + 1) ^ 2 + M * (n + 1) + N) := by linear_combination h / 4
  rw [h2, mul_one, ← div_div, div_self hL.ne']

/-- **§ 1, p. 40**: the two series for `π/4`. -/
@[euler "E280, 40"]
theorem page_40 : HasSum (fun n : ℕ ↦ arctan (1 / (2 * ((n : ℝ) + 1) ^ 2))) (π / 4) ∧
    HasSum (fun n : ℕ ↦ arctan (1 / (((n : ℝ) + 1) ^ 2 + (n + 1) + 1))) (π / 4) := by
  have h1 := page_46 (L := 2) (M := 0) (N := 0) (by norm_num) (by norm_num) (by norm_num)
  have h2 := page_46 (L := 1) (M := 1) (N := 1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h2
  constructor
  · simpa using h1
  · simpa using h2

/-- **§ 6, p. 44**: the series with `5xx − x − 1` and `5xx + x − 1`. -/
@[euler "E280, 44"]
theorem page_44 :
    HasSum (fun n : ℕ ↦ arctan (1 / (5 * ((n : ℝ) + 1) ^ 2 + -1 * (n + 1) + -1)))
      (arctan (1 / 2)) ∧
    HasSum (fun n : ℕ ↦ arctan (1 / (5 * ((n : ℝ) + 1) ^ 2 + 1 * (n + 1) + -1)))
      (arctan (1 / 3)) := by
  have h1 := page_46 (L := 5) (M := -1) (N := -1) (by norm_num) (by norm_num) (by norm_num)
  have h2 := page_46 (L := 5) (M := 1) (N := -1) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 / (5 + -1) : ℝ) = 1 / 2 by norm_num] at h1
  rw [show (2 / (5 + 1) : ℝ) = 1 / 3 by norm_num] at h2
  exact ⟨h1, h2⟩

/-- **§ 6, p. 44**: the terms of the first series; the sixth is `173`, not `174`. -/
@[euler "E280, 44"]
theorem misprint_44 : (List.range 6).map (fun n ↦ 5 * (n + 1) ^ 2 - (n + 1) - 1) =
    [3, 17, 41, 75, 119, 173] := by decide

/-- **§§ 9, 10, p. 45**: the series with `17xx − 9x − 3` and `25xx − 11x − 5`. -/
@[euler "E280, 45"]
theorem page_45 :
    HasSum (fun n : ℕ ↦ arctan (1 / (17 * ((n : ℝ) + 1) ^ 2 + -9 * (n + 1) + -3)))
      (arctan (1 / 4)) ∧
    HasSum (fun n : ℕ ↦ arctan (1 / (25 * ((n : ℝ) + 1) ^ 2 + -11 * (n + 1) + -5)))
      (arctan (1 / 7)) := by
  have h1 := page_46 (L := 17) (M := -9) (N := -3) (by norm_num) (by norm_num) (by norm_num)
  have h2 := page_46 (L := 25) (M := -11) (N := -5) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2 / (17 + -9) : ℝ) = 1 / 4 by norm_num] at h1
  rw [show (2 / (25 + -11) : ℝ) = 1 / 7 by norm_num] at h2
  exact ⟨h1, h2⟩

/-- **§ 19, p. 50**: the numbers `0, 1, 2, 5, 12, 29, 70, …` of the fractions. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

theorem pell_pos : ∀ n, 0 < pell (n + 1)
  | 0 => by decide
  | n + 1 => by rw [pell]; have := pell_pos n; omega

theorem pell_det (n : ℕ) :
    (pell (n + 1) : ℝ) ^ 2 - pell n * pell (n + 2) = (-1) ^ n := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    have h1 : (pell (n + 2) : ℝ) = 2 * pell (n + 1) + pell n := by rw [pell]; push_cast; ring
    have h2 : (pell (n + 3) : ℝ) = 2 * pell (n + 2) + pell (n + 1) := by
      rw [pell]; push_cast; ring
    rw [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl, h2,
      pow_succ (-1 : ℝ), ← ih, h1]
    ring

/-- **§ 19, p. 50**: the denominators `2, 12, 70, 408, 2378`, which satisfy the recurrence
`70 = 6·12 − 2`, and so on. -/
@[euler "E280, 50"]
theorem page_50_terms :
    (List.range 5).map (fun n ↦ pell (n + 1) * (pell n + pell (n + 2))) =
      [2, 12, 70, 408, 2378] ∧ 6 * 12 - 2 = 70 ∧ 6 * 70 - 12 = 408 ∧ 6 * 408 - 70 = 2378 := by
  decide +kernel

/-- **§ 19, p. 50**: `A tang. 1/(1 + √2) = π/8`. -/
@[euler "E280, 50"]
theorem arctan_eq : arctan (√2 - 1) = π / 8 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 : 1 < √2 := by rw [lt_sqrt] <;> norm_num
  have h4 : √2 < 2 := by rw [sqrt_lt'] <;> norm_num
  have h := arctan_add (x := √2 - 1) (y := √2 - 1) (by nlinarith)
  rw [show (√2 - 1 + (√2 - 1)) / (1 - (√2 - 1) * (√2 - 1)) = 1 by
    rw [div_eq_one_iff_eq (by nlinarith)]; linear_combination h2, arctan_one] at h
  linarith

/-- **§ 19, p. 50**: the series for `π/8`, by its partial sums. -/
@[euler "E280, 50"]
theorem page_50 : Tendsto (fun n ↦ ∑ i ∈ range n,
    arctan ((-1) ^ i / (pell (i + 1) * (pell i + pell (i + 2))))) atTop (𝓝 (π / 8)) := by
  have hpos (n : ℕ) : (0 : ℝ) < pell (n + 1) := by exact_mod_cast pell_pos n
  have hnn (n : ℕ) : (0 : ℝ) ≤ pell n := Nat.cast_nonneg _
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h3 : 1 < √2 := by rw [lt_sqrt] <;> norm_num
  have h4 : √2 < 2 := by rw [sqrt_lt'] <;> norm_num
  have hsum (n : ℕ) : ∑ i ∈ range n,
      arctan ((-1) ^ i / (pell (i + 1) * (pell i + pell (i + 2)))) =
        arctan (pell n / pell (n + 1)) := by
    have h := page_42_finite (fun i ↦ (pell i / pell (i + 1) : ℝ)) (fun i ↦ by
      have : (0 : ℝ) ≤ pell i / pell (i + 1) * (pell (i + 1) / pell (i + 1 + 1)) := by positivity
      linarith) n
    simp only [show pell 0 = 0 from rfl, Nat.cast_zero, zero_div, arctan_zero, zero_sub] at h
    rw [← neg_inj, ← h, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← arctan_neg, ← pell_det i]
    have p1 := hpos i
    have p2 := hpos (i + 1)
    have p3 := hnn i
    congr 1
    rw [show i + 1 + 1 = i + 2 from rfl] at p2 ⊢
    field_simp
    ring
  have herr (n : ℕ) : (pell n : ℝ) - (√2 - 1) * pell (n + 1) = -(√2 - 1) * (-(√2 - 1)) ^ n := by
    induction n with
    | zero => simp [pell]
    | succ n ih =>
      have h1 : (pell (n + 1 + 1) : ℝ) = 2 * pell (n + 1) + pell n := by
        rw [pell]; push_cast; ring
      rw [pow_succ, ← mul_assoc, ← ih, h1]
      linear_combination -(pell (n + 1) : ℝ) * h2
  have h0 : Tendsto (fun n ↦ -(√2 - 1) * (-(√2 - 1)) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := -(√2 - 1))
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).const_mul (-(√2 - 1))
    simpa using this
  have hlim : Tendsto (fun n ↦ (pell n / pell (n + 1) : ℝ)) atTop (𝓝 (√2 - 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 h0)
    have h1 : (1 : ℝ) ≤ pell (n + 1) := by exact_mod_cast pell_pos n
    rw [← herr n, div_sub' (hpos n).ne', norm_div, Real.norm_of_nonneg (hpos n).le,
      mul_comm (pell (n + 1) : ℝ)]
    exact div_le_self (norm_nonneg _) h1
  rw [← arctan_eq]
  exact ((continuous_arctan.tendsto _).comp hlim).congr fun n ↦ (hsum n).symm

/-- The numbers `a + b√3` multiplied by `2 + √3`, as pairs: from `(1, 0)` the fractions
`2/1, 7/4, 26/15, 97/56, …` of § 20, and from `(1, 1)` the others, `5/3, 19/11, 71/41, …`. -/
def step3 (x : ℕ × ℕ) : ℕ × ℕ := (2 * x.fst + 3 * x.snd, x.fst + 2 * x.snd)

/-- One step of the arcs: with `a² − 3b² = k`, the arc of the next fraction, taken as
`A tang (b/a)`, exceeds that of `b/a` by `A tang (k/(2(a + b)²))`. -/
theorem arctan_step {a b k : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hk : a ^ 2 - 3 * b ^ 2 = k)
    (h : b / a * (k / (2 * (a + b) ^ 2)) < 1) :
    arctan ((a + 2 * b) / (2 * a + 3 * b)) = arctan (b / a) + arctan (k / (2 * (a + b) ^ 2)) := by
  rw [arctan_add h]
  congr 1
  have hs : 0 < a + b := by linarith
  have hd : 1 - b / a * (k / (2 * (a + b) ^ 2)) ≠ 0 := by linarith
  rw [div_eq_div_iff (by positivity) hd]
  field_simp
  rw [← hk]
  ring

theorem step3_iterate_fst_pos (x : ℕ × ℕ) (hx : 0 < x.fst) (n : ℕ) : 0 < (step3^[n] x).fst := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [step3]; lia

theorem step3_iterate_fst_ge (x : ℕ × ℕ) (hx : 0 < x.fst) (n : ℕ) : n + 1 ≤ (step3^[n] x).fst := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [step3]; lia

/-- `a² − 3b²` does not change from one fraction to the next. -/
theorem step3_norm (x : ℕ × ℕ) (n : ℕ) :
    ((step3^[n] x).fst : ℝ) ^ 2 - 3 * (step3^[n] x).snd ^ 2 = (x.fst : ℝ) ^ 2 - 3 * x.snd ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; simp only [step3]; push_cast; ring

/-- `b/a` goes to `1/√3` along the fractions. -/
theorem tendsto_step3 (x : ℕ × ℕ) (hx : 0 < x.fst) :
    Tendsto (fun n ↦ ((step3^[n] x).snd : ℝ) / (step3^[n] x).fst) atTop (𝓝 (√(1 / 3))) := by
  set k : ℝ := (x.fst : ℝ) ^ 2 - 3 * x.snd ^ 2
  have hA : Tendsto (fun n ↦ ((step3^[n] x).fst : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1))
    simp only [Function.comp]
    exact_mod_cast step3_iterate_fst_ge x hx n
  have hsq : Tendsto (fun n ↦ 1 / 3 - k / 3 * (((step3^[n] x).fst : ℝ) ^ 2)⁻¹) atTop
      (𝓝 (1 / 3 - k / 3 * 0)) :=
    tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hA)).const_mul _)
  rw [mul_zero, sub_zero] at hsq
  refine ((continuous_sqrt.tendsto _).comp hsq).congr fun n ↦ ?_
  simp only [Function.comp]
  have ha : (0 : ℝ) < (step3^[n] x).fst := by exact_mod_cast step3_iterate_fst_pos x hx n
  have hn := step3_norm x n
  rw [← sqrt_sq (div_nonneg (Nat.cast_nonneg _) ha.le)]
  congr 1
  field_simp
  linear_combination hn

/-- **§ 20, p. 51**: `A tang. 1/√3 = π/6` is the sum of the arcs with the tangents
`1/(2·1²)`, `1/(2·3²)`, `1/(2·11²)`, `1/(2·41²)`, `1/(2·153²)`, …, the roots being the sums
`a + b` of the fractions `1/0, 2/1, 7/4, 26/15, …` written `a/b`. -/
@[euler "E280, 51"]
theorem page_51_doubled : Tendsto (fun n ↦ ∑ i ∈ range n,
    arctan (1 / (2 * (((step3^[i] (1, 0)).fst + (step3^[i] (1, 0)).snd : ℕ) : ℝ) ^ 2)))
      atTop (𝓝 (π / 6)) := by
  have hsum (n : ℕ) : ∑ i ∈ range n,
      arctan (1 / (2 * (((step3^[i] (1, 0)).fst + (step3^[i] (1, 0)).snd : ℕ) : ℝ) ^ 2)) =
        arctan (((step3^[n] (1, 0)).snd : ℝ) / (step3^[n] (1, 0)).fst) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Function.iterate_succ_apply']
      have ha : (0 : ℝ) < (step3^[n] (1, 0)).fst := by
        exact_mod_cast step3_iterate_fst_pos _ (by norm_num) n
      have hb : (0 : ℝ) ≤ (step3^[n] (1, 0)).snd := Nat.cast_nonneg _
      have hk := step3_norm (1, 0) n
      norm_num at hk
      have hba : ((step3^[n] (1, 0)).snd : ℝ) / (step3^[n] (1, 0)).fst ≤ 1 := by
        rw [div_le_one ha]; nlinarith
      have hs : (1 : ℝ) ≤ (step3^[n] (1, 0)).fst + (step3^[n] (1, 0)).snd := by
        have h1 : ((n : ℝ) + 1) ≤ (step3^[n] (1, 0)).fst := by
          exact_mod_cast step3_iterate_fst_ge (1, 0) (by norm_num) n
        linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      have h := arctan_step ha hb hk (by
        have : 1 / (2 * (((step3^[n] (1, 0)).fst : ℝ) + (step3^[n] (1, 0)).snd) ^ 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        nlinarith [div_nonneg hb ha.le])
      simp only [step3]
      push_cast at h ⊢
      rw [h]
  have h6 : arctan (√(1 / 3)) = π / 6 := by
    rw [show √(1 / 3) = 1 / √3 by rw [sqrt_div zero_le_one, sqrt_one], ← tan_pi_div_six]
    exact arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [← h6]
  exact ((continuous_arctan.tendsto _).comp (tendsto_step3 (1, 0) (by norm_num))).congr
    fun n ↦ (hsum n).symm

/-- **§ 20, p. 51**: `π/12` is the sum of the arcs with the tangents `1/4`, `1/64`, `1/900`,
`1/12544`, …, the roots `2, 8, 30, 112, …` being the sums `a + b` of the fractions
`1/1, 5/3, 19/11, 71/41, …`. -/
@[euler "E280, 51"]
theorem page_51_twelfth : Tendsto (fun n ↦ ∑ i ∈ range n,
    arctan (1 / (((step3^[i] (1, 1)).fst + (step3^[i] (1, 1)).snd : ℕ) : ℝ) ^ 2))
      atTop (𝓝 (π / 12)) := by
  have hsum (n : ℕ) : ∑ i ∈ range n,
      arctan (1 / (((step3^[i] (1, 1)).fst + (step3^[i] (1, 1)).snd : ℕ) : ℝ) ^ 2) =
        π / 4 - arctan (((step3^[n] (1, 1)).snd : ℝ) / (step3^[n] (1, 1)).fst) := by
    induction n with
    | zero => simp [arctan_one]
    | succ n ih =>
      rw [sum_range_succ, ih, Function.iterate_succ_apply']
      have ha : (0 : ℝ) < (step3^[n] (1, 1)).fst := by
        exact_mod_cast step3_iterate_fst_pos _ (by norm_num) n
      have hb : (0 : ℝ) ≤ (step3^[n] (1, 1)).snd := Nat.cast_nonneg _
      have hk := step3_norm (1, 1) n
      norm_num at hk
      have h := arctan_step ha hb hk (by
        have : ((step3^[n] (1, 1)).snd : ℝ) / (step3^[n] (1, 1)).fst *
            (-2 / (2 * (((step3^[n] (1, 1)).fst : ℝ) + (step3^[n] (1, 1)).snd) ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_nonneg hb ha.le)
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
        linarith)
      simp only [step3]
      push_cast at h ⊢
      rw [h, show (-2 : ℝ) / (2 * (((step3^[n] (1, 1)).fst : ℝ) + (step3^[n] (1, 1)).snd) ^ 2) =
        -(1 / (((step3^[n] (1, 1)).fst : ℝ) + (step3^[n] (1, 1)).snd) ^ 2) by
          rw [div_mul_eq_div_div, show (-2 : ℝ) / 2 = -1 by norm_num, neg_div], arctan_neg]
      ring
  have h6 : arctan (√(1 / 3)) = π / 6 := by
    rw [show √(1 / 3) = 1 / √3 by rw [sqrt_div zero_le_one, sqrt_one], ← tan_pi_div_six]
    exact arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
  have hl := ((continuous_arctan.tendsto _).comp (tendsto_step3 (1, 1) (by norm_num))).const_sub
    (π / 4)
  rw [h6, show π / 4 - π / 6 = π / 12 by ring] at hl
  exact hl.congr fun n ↦ (hsum n).symm

/-- **§ 20, pp. 50–51**: the numbers of the page. The denominators `1, 3, 13, 47, 177, 659` of the
first series, `αγ + ββ'` of two neighbouring fractions of `√3`, confirm the doubtful `659`; the
roots `2, 8, 30, 112, 418` give the doubtful `900`; and the roots `1, 3, 11, 41, 153`. -/
@[euler "E280, 50"]
theorem page_51_numbers :
    let f : List (ℕ × ℕ) := [(1, 0), (1, 1), (2, 1), (5, 3), (7, 4), (19, 11), (26, 15)]
    (List.zipWith (fun x y ↦ x.fst * y.fst + x.snd * y.snd) f f.tail) = [1, 3, 13, 47, 177, 659] ∧
    (List.range 5).map (fun i ↦ (step3^[i] (1, 1)).fst + (step3^[i] (1, 1)).snd) =
      [2, 8, 30, 112, 418] ∧ (List.range 4).map (fun i ↦
        ((step3^[i] (1, 1)).fst + (step3^[i] (1, 1)).snd) ^ 2) = [4, 64, 900, 12544] ∧
    (List.range 5).map (fun i ↦ (step3^[i] (1, 0)).fst + (step3^[i] (1, 0)).snd) =
      [1, 3, 11, 41, 153] := by
  decide +kernel

/-! ### The general theorem on continued fractions (§§ 15–19) -/

section ContinuedFraction

variable (a : ℕ → ℝ)

/-- **§§ 15–16, p. 47**: the numerators of the fractions `1/0`, `a/1`, `(ab + 1)/b`, …. -/
noncomputable def num : ℕ → ℝ
  | 0 => 1
  | 1 => a 0
  | k + 2 => a (k + 1) * num (k + 1) + num k

/-- **§§ 15–16, p. 47**: the denominators. -/
noncomputable def den : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => a (k + 1) * den (k + 1) + den k

theorem num_add_two (k : ℕ) : num a (k + 2) = a (k + 1) * num a (k + 1) + num a k := rfl

theorem den_add_two (k : ℕ) : den a (k + 2) = a (k + 1) * den a (k + 1) + den a k := rfl

/-- The denominator of the `k`-th arc of § 17: `p_k p_{k+1} + q_k q_{k+1}`. -/
noncomputable def arcDen (k : ℕ) : ℝ := num a k * num a (k + 1) + den a k * den a (k + 1)

/-- **§ 17**: the numerators of the tangents are `±1`. -/
theorem det (k : ℕ) : den a k * num a (k + 1) - num a k * den a (k + 1) = (-1) ^ (k + 1) := by
  induction k with
  | zero => simp [num, den]
  | succ k ih =>
    rw [num_add_two, den_add_two, pow_succ, ← ih]
    ring

theorem pos (h : ∀ k, 0 < a k) (k : ℕ) :
    0 < num a k ∧ 0 < num a (k + 1) ∧ 0 ≤ den a k ∧ 0 < den a (k + 1) := by
  induction k with
  | zero => exact ⟨by simp [num], by simp [num, h 0], by simp [den], by simp [den]⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨h2, ?_, h4.le, ?_⟩
    · rw [num_add_two]; have := h (k + 1); positivity
    · rw [den_add_two]; have := h (k + 1); positivity

/-- **§ 18, pp. 48–49**: the denominators of the arcs are `a`, `a + b(aa + 1)`,
`a + b(aa + 1) + c(BB + 𝔅𝔅)`, …: each adds the next index times the sum of the squares. -/
@[euler "E280, 49"]
theorem section_18 (k : ℕ) :
    arcDen a 0 = a 0 ∧
      arcDen a (k + 1) = arcDen a k + a (k + 1) * (num a (k + 1) ^ 2 + den a (k + 1) ^ 2) := by
  refine ⟨by simp [arcDen, num, den], ?_⟩
  rw [arcDen, arcDen, show k + 1 + 1 = k + 2 from rfl, num_add_two, den_add_two]
  ring

theorem arctan_neg_one_pow (m : ℕ) (x : ℝ) : arctan ((-1) ^ m * x) = (-1) ^ m * arctan x := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, one_mul, one_mul]
  · rw [hm.neg_one_pow, neg_one_mul, neg_one_mul, arctan_neg]

/-- **§ 17, p. 48**: for a continued fraction `z = a + 1/(b + 1/(c + ⋯))` with positive indices,
cut after `n + 1` of them, `A tang. 1/z` is the sum of the arcs with the tangents
`1/a`, `−1/(a + b(aa + 1))`, `+1/(a + b(aa + 1) + c(BB + 𝔅𝔅))`, …. -/
@[euler "E280, 48"]
theorem section_17 (h : ∀ k, 0 < a k) (n : ℕ) :
    arctan (den a (n + 1) / num a (n + 1)) =
      ∑ k ∈ range (n + 1), (-1) ^ k * arctan (1 / arcDen a k) := by
  have hu : ∀ i, -1 < den a i / num a i * (den a (i + 1) / num a (i + 1)) := fun i ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := pos a h i
    have : 0 ≤ den a i / num a i * (den a (i + 1) / num a (i + 1)) := by positivity
    linarith
  have h42 := page_42_finite (fun i ↦ den a i / num a i) hu (n + 1)
  simp only [den, num, div_one, arctan_zero, zero_sub] at h42
  rw [← neg_neg (arctan _), ← h42, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := pos a h k
  have hS : 0 < arcDen a k := by unfold arcDen; positivity
  have e : (den a k / num a k - den a (k + 1) / num a (k + 1)) /
      (den a k / num a k * (den a (k + 1) / num a (k + 1)) + 1) =
        (-1) ^ (k + 1) * (1 / arcDen a k) := by
    rw [← det a k, arcDen]
    field_simp
    ring
  rw [e, arctan_neg_one_pow, pow_succ]
  ring

/-- **§ 17**: when the fractions tend to `z > 0`, the series of arcs tends to `A tang. 1/z`. -/
@[euler "E280, 48"]
theorem section_17_limit (h : ∀ k, 0 < a k) {z : ℝ} (hz : 0 < z)
    (hl : Tendsto (fun n ↦ num a n / den a n) atTop (𝓝 z)) :
    Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * arctan (1 / arcDen a k)) atTop
      (𝓝 (arctan (1 / z))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun n ↦ (num a (n + 1) / den a (n + 1))⁻¹) atTop (𝓝 z⁻¹) :=
    ((tendsto_add_atTop_iff_nat 1).2 hl).inv₀ hz.ne'
  have h2 := (continuous_arctan.tendsto _).comp h1
  rw [one_div]
  refine h2.congr fun n ↦ ?_
  simp only [Function.comp_apply, inv_div]
  exact section_17 a h n

/-- The indices of § 19: `1, 2, 2, 2, …`, for `√2`. -/
noncomputable def sqrtTwo (k : ℕ) : ℝ := if k = 0 then 1 else 2

/-- **§ 19, p. 49**: for `√2` the arcs have the tangents `1`, `−1/5`, `1/31`, `−1/179`, `1/1045`,
which confirms the doubtful reading `179`. -/
@[euler "E280, 49"]
theorem section_19 : (arcDen sqrtTwo 0, arcDen sqrtTwo 1, arcDen sqrtTwo 2, arcDen sqrtTwo 3,
    arcDen sqrtTwo 4) = (1, 5, 31, 179, 1045) := by
  simp only [arcDen, num, den, sqrtTwo]
  norm_num

end ContinuedFraction

/-- The indices `1, 1, 2, 1, 2, 1, 2, …` of `√3` (§ 20). -/
noncomputable def sqrtThree (k : ℕ) : ℝ := if k ≠ 0 ∧ Even k then 2 else 1

theorem step3_one_one (n : ℕ) : step3^[n] (1, 1) =
    ((step3^[n] (1, 0)).fst + 3 * (step3^[n] (1, 0)).snd,
      (step3^[n] (1, 0)).fst + (step3^[n] (1, 0)).snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [step3, Prod.mk.injEq]
    constructor <;> ring

/-- The fractions of § 20 are those of `step3`: from `(1, 0)` at the even places and from
`(1, 1)` at the odd ones. -/
theorem num_den_sqrtThree (n : ℕ) :
    num sqrtThree (2 * n) = (step3^[n] (1, 0)).fst ∧
      den sqrtThree (2 * n) = (step3^[n] (1, 0)).snd ∧
      num sqrtThree (2 * n + 1) = (step3^[n] (1, 1)).fst ∧
      den sqrtThree (2 * n + 1) = (step3^[n] (1, 1)).snd := by
  induction n with
  | zero => simp [num, den, sqrtThree]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have o : sqrtThree (2 * n + 1) = 1 := by
      simp [sqrtThree]
    have e : sqrtThree (2 * n + 2) = 2 := by
      simp [sqrtThree, show Even (2 * n + 2) from ⟨n + 1, by ring⟩]
    have hE : num sqrtThree (2 * (n + 1)) = num sqrtThree (2 * n + 1) + num sqrtThree (2 * n) ∧
        den sqrtThree (2 * (n + 1)) = den sqrtThree (2 * n + 1) + den sqrtThree (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, num_add_two, den_add_two, o]
      constructor <;> ring
    have hO : num sqrtThree (2 * (n + 1) + 1) =
          2 * num sqrtThree (2 * (n + 1)) + num sqrtThree (2 * n + 1) ∧
        den sqrtThree (2 * (n + 1) + 1) =
          2 * den sqrtThree (2 * (n + 1)) + den sqrtThree (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, num_add_two, den_add_two,
        show 2 * n + 1 + 1 = 2 * (n + 1) by ring, show 2 * (n + 1) = 2 * n + 2 by ring, e]
      exact ⟨rfl, rfl⟩
    rw [step3_one_one] at h3 h4 ⊢
    rw [Function.iterate_succ_apply']
    simp only [step3] at hE hO ⊢
    rw [hO.1, hO.2, hE.1, hE.2, h1, h2, h3, h4]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- **§ 20, p. 50**: `A tang. 1/√3 = π/6` is the alternating sum of the arcs with the tangents
`1`, `−1/3`, `1/13`, `−1/47`, `1/177`, `−1/659`, …. -/
@[euler "E280, 50"]
theorem section_20 : Tendsto (fun n ↦ ∑ k ∈ range n, (-1) ^ k * arctan (1 / arcDen sqrtThree k))
    atTop (𝓝 (π / 6)) := by
  have hpos : ∀ k, 0 < sqrtThree k := fun k ↦ by unfold sqrtThree; split_ifs <;> norm_num
  have hE : Tendsto (fun n ↦ den sqrtThree (2 * n) / num sqrtThree (2 * n)) atTop
      (𝓝 (√(1 / 3))) := by
    refine (tendsto_step3 (1, 0) one_pos).congr fun n ↦ ?_
    rw [(num_den_sqrtThree n).1, (num_den_sqrtThree n).2.1]
  have hO : Tendsto (fun n ↦ den sqrtThree (2 * n + 1) / num sqrtThree (2 * n + 1)) atTop
      (𝓝 (√(1 / 3))) := by
    refine (tendsto_step3 (1, 1) one_pos).congr fun n ↦ ?_
    rw [(num_den_sqrtThree n).2.2.1, (num_den_sqrtThree n).2.2.2]
  have hAll : Tendsto (fun n ↦ den sqrtThree n / num sqrtThree n) atTop (𝓝 (√(1 / 3))) := by
    rw [Metric.tendsto_atTop] at hE hO ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := hE ε hε
    obtain ⟨N2, hN2⟩ := hO ε hε
    refine ⟨2 * (N1 + N2) + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact hN1 m (by omega)
    · exact hN2 m (by omega)
  have h6 : arctan (√(1 / 3)) = π / 6 := by
    rw [show √(1 / 3) = 1 / √3 by rw [sqrt_div zero_le_one, sqrt_one], ← tan_pi_div_six]
    exact arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [← h6, ← tendsto_add_atTop_iff_nat 1]
  refine (((continuous_arctan.tendsto _).comp hAll).comp (tendsto_add_atTop_nat 1)).congr
    fun n ↦ ?_
  exact section_17 sqrtThree hpos n

/-- **§ 20**: the denominators of the arcs as printed, `1, 3, 13, 47, 177, 659`. -/
@[euler "E280, 50"]
theorem section_20_numbers : (arcDen sqrtThree 0, arcDen sqrtThree 1, arcDen sqrtThree 2,
    arcDen sqrtThree 3, arcDen sqrtThree 4, arcDen sqrtThree 5) = (1, 3, 13, 47, 177, 659) := by
  simp only [arcDen, num, den, sqrtThree]
  norm_num

/-- **§ 21, pp. 51–52**: the converse. If `A tang. 1/z = A tang. 1/a − A tang. 1/B`, then
`z = (aB + 1)/(B − a) = a + (aa + 1)/(−a + B)`, the first step of the continued fraction. -/
@[euler "E280, 51"]
theorem section_21 {a B : ℝ} (ha : 0 < a) (hB : a < B) :
    arctan (1 / a) - arctan (1 / B) = arctan (1 / ((a * B + 1) / (B - a))) ∧
      (a * B + 1) / (B - a) = a + (a ^ 2 + 1) / (-a + B) := by
  have hB0 : 0 < B := ha.trans hB
  have hBa : B - a ≠ 0 := (sub_pos.2 hB).ne'
  have hBa' : -a + B ≠ 0 := by rwa [neg_add_eq_sub]
  refine ⟨?_, ?_⟩
  · rw [arctan_sub_eq (by have : 0 < 1 / a * (1 / B) := by positivity
                          linarith)]
    congr 1
    field_simp
    ring
  · field_simp
    ring

end Euler.E280
