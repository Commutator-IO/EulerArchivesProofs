/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

@[expose] public section

/-!
# Continued fractions given by two sequences

`ofSeq h a b` is the fraction `h + a₀/(b₀ + a₁/(b₁ + ⋯))`, a generalized continued fraction of
Mathlib; its convergents are the quotients of the numerators and the denominators given by the
usual recurrence. Two tools for E522 and E594: `nums_dens_eq` recognises the numerators and the
denominators, `tendsto_of_tails` gives the value of a fraction with the numerators `1` when its
positive tails are known.
-/

open Real Set Filter Topology MeasureTheory

namespace Euler.ContFrac

/-- `h + a₀/(b₀ + a₁/(b₁ + ⋯))` as a generalized continued fraction of Mathlib. -/
def ofSeq (h : ℝ) (a b : ℕ → ℝ) : GenContFract ℝ :=
  ⟨h, Stream'.Seq.ofStream fun k ↦ ⟨a k, b k⟩⟩

theorem get?_ofSeq (h : ℝ) (a b : ℕ → ℝ) (k : ℕ) : (ofSeq h a b).s.get? k = some ⟨a k, b k⟩ := rfl

/-- Two sequences with the recurrence and the first two values are the numerators and the
denominators. -/
theorem nums_dens_eq {h : ℝ} {a b p q : ℕ → ℝ} (p0 : p 0 = h) (p1 : p 1 = b 0 * h + a 0)
    (hp : ∀ k, p (k + 2) = b (k + 1) * p (k + 1) + a (k + 1) * p k)
    (q0 : q 0 = 1) (q1 : q 1 = b 0) (hq : ∀ k, q (k + 2) = b (k + 1) * q (k + 1) + a (k + 1) * q k)
    (n : ℕ) : (ofSeq h a b).nums n = p n ∧ (ofSeq h a b).dens n = q n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨p0.symm, q0.symm⟩
  | one =>
    rw [GenContFract.first_num_eq (get?_ofSeq h a b 0), GenContFract.first_den_eq
      (get?_ofSeq h a b 0), p1, q1]
    exact ⟨rfl, rfl⟩
  | more n h1 h2 =>
    rw [GenContFract.nums_recurrence (get?_ofSeq h a b (n + 1)) h1.1 h2.1,
      GenContFract.dens_recurrence (get?_ofSeq h a b (n + 1)) h1.2 h2.2, hp, hq]
    exact ⟨rfl, rfl⟩

/-- **A fraction with the numerators `1`** and positive denominators that grow without limit
converges to `t 0`, if `t k` are positive numbers with `t k = c k + 1/t (k + 1)`. -/
theorem tendsto_of_tails {c t : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc' : Tendsto c atTop atTop)
    (ht : ∀ k, 0 < t k) (h : ∀ k, t k = c k + (t (k + 1))⁻¹) :
    Tendsto (fun n ↦ (ofSeq (c 0) (fun _ ↦ 1) fun k ↦ c (k + 1)).convs n) atTop (𝓝 (t 0)) := by
  obtain ⟨g, hg⟩ : ∃ g, g = ofSeq (c 0) (fun _ ↦ 1) fun k ↦ c (k + 1) := ⟨_, rfl⟩
  have hs (k : ℕ) : g.s.get? k = some ⟨1, c (k + 1)⟩ := by rw [hg]; rfl
  have p0 : g.nums 0 = c 0 := by rw [hg]; rfl
  have q0 : g.dens 0 = 1 := GenContFract.zeroth_den_eq_one
  have p1 : g.nums 1 = c 1 * c 0 + 1 := by
    rw [GenContFract.first_num_eq (hs 0), hg]; rfl
  have q1 : g.dens 1 = c 1 := GenContFract.first_den_eq (hs 0)
  have hp (k : ℕ) : g.nums (k + 2) = c (k + 2) * g.nums (k + 1) + 1 * g.nums k :=
    GenContFract.nums_recurrence (hs (k + 1)) rfl rfl
  have hq (k : ℕ) : g.dens (k + 2) = c (k + 2) * g.dens (k + 1) + 1 * g.dens k :=
    GenContFract.dens_recurrence (hs (k + 1)) rfl rfl
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (c 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min one_pos (hc 1)
  have hqδ (n : ℕ) : δ ≤ g.dens n := by
    induction n using Nat.twoStepInduction with
    | zero => rw [q0, hδ]; exact min_le_left _ _
    | one => rw [q1, hδ]; exact min_le_right _ _
    | more n h1 h2 =>
      rw [hq]
      have := mul_pos (hc (n + 2)) (hδ0.trans_le h2)
      linarith
  -- the errors `e n = t 0 * dens n - nums n`
  have key (n : ℕ) : t 0 * g.dens n - g.nums n =
      -(t (n + 2) * (t 0 * g.dens (n + 1) - g.nums (n + 1))) ∧
      (t 0 * g.dens (n + 1) - g.nums (n + 1)) * (t (n + 2) * g.dens (n + 1) + g.dens n) =
        (-1) ^ (n + 1) := by
    induction n with
    | zero =>
      have h0 := h 0
      have h1 := h 1
      have t1 := (ht 1).ne'
      have t2 := (ht 2).ne'
      simp only [zero_add, Nat.reduceAdd] at *
      have h0' : (t 0 - c 0) * t 1 = 1 := by rw [h0]; field_simp; ring
      have h1' : (t 1 - c 1) * t 2 = 1 := by rw [h1]; field_simp; ring
      rw [p0, q0, p1, q1]
      have e1 : (t 0 * c 1 - (c 1 * c 0 + 1)) * (t 1 * t 2) = -1 := by
        linear_combination (c 1 * t 2) * h0' - h1'
      constructor
      · refine mul_right_cancel₀ t1 ?_
        linear_combination h0' + e1
      · linear_combination e1 - (t 0 * c 1 - (c 1 * c 0 + 1)) * h1'
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      have h2 : (t (n + 2) - c (n + 2)) * t (n + 3) = 1 := by
        rw [h (n + 2)]
        have := (ht (n + 3)).ne'
        field_simp
        ring
      have i3 : t 0 * g.dens (n + 1) - g.nums (n + 1) =
          -(t (n + 1 + 2) * (t 0 * g.dens (n + 1 + 1) - g.nums (n + 1 + 1))) := by
        rw [hp, hq]
        linear_combination t (n + 3) * i1 -
          (t 0 * g.dens (n + 1) - g.nums (n + 1)) * h2
      refine ⟨i3, ?_⟩
      have h4 : t (n + 1 + 2) * g.dens (n + 1 + 1) + g.dens (n + 1) =
          t (n + 3) * (t (n + 2) * g.dens (n + 1) + g.dens n) := by
        rw [hq]
        linear_combination -g.dens (n + 1) * h2
      rw [h4]
      rw [i3] at i2
      rw [pow_succ, ← i2]
      ring
  have h5 (n : ℕ) : |g.convs (n + 1) - t 0| ≤ (δ ^ 2)⁻¹ * (c (n + 2))⁻¹ := by
    obtain ⟨-, i2⟩ := key n
    have hq1 := hδ0.trans_le (hqδ (n + 1))
    have hq0 := hδ0.trans_le (hqδ n)
    have hD : 0 < t (n + 2) * g.dens (n + 1) + g.dens n := by
      have := mul_pos (ht (n + 2)) hq1
      linarith
    have hct : c (n + 2) ≤ t (n + 2) := by
      rw [h (n + 2)]; have := inv_pos.2 (ht (n + 3)); linarith
    have e1 : g.convs (n + 1) - t 0 = -((-1) ^ (n + 1) /
        (g.dens (n + 1) * (t (n + 2) * g.dens (n + 1) + g.dens n))) := by
      rw [GenContFract.conv_eq_num_div_den, ← i2]
      generalize t (n + 2) * g.dens (n + 1) + g.dens n = D at *
      field_simp
      ring
    rw [e1, abs_neg, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
      ← mul_inv, one_div]
    have hc2 := hc (n + 2)
    refine inv_anti₀ (by positivity) ?_
    have a1 : δ * c (n + 2) ≤ t (n + 2) * g.dens (n + 1) + g.dens n := by
      have := mul_le_mul hct (hqδ (n + 1)) hδ0.le (ht (n + 2)).le
      linarith
    calc δ ^ 2 * c (n + 2) = δ * (δ * c (n + 2)) := by ring
      _ ≤ _ := mul_le_mul (hqδ (n + 1)) a1 (by positivity) hq1.le
  rw [← hg, ← tendsto_add_atTop_iff_nat 1, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ h5 n) ?_
  have := ((tendsto_add_atTop_iff_nat 2).2 hc').inv_tendsto_atTop.const_mul (δ ^ 2)⁻¹
  simpa using this

end Euler.ContFrac
