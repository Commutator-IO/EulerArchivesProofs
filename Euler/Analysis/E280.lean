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

**Limits.** The general theorem on continued fractions (§§ 15–18), the series for `√3` (§ 20) and
the last sections are not formalised.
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

end Euler.E280
