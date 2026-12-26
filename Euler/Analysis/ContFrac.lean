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
positive tails are known. For E550 and E553 `tendsto_of_pos_tails` does so for any positive
numerators, and `break_off` treats a fraction that has a numerator zero.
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

theorem nums_dens_rec (h : ℝ) (a b : ℕ → ℝ) : (ofSeq h a b).nums 0 = h ∧ (ofSeq h a b).dens 0 = 1 ∧
    (ofSeq h a b).nums 1 = b 0 * h + a 0 ∧ (ofSeq h a b).dens 1 = b 0 ∧
    (∀ k, (ofSeq h a b).nums (k + 2) =
      b (k + 1) * (ofSeq h a b).nums (k + 1) + a (k + 1) * (ofSeq h a b).nums k) ∧
    ∀ k, (ofSeq h a b).dens (k + 2) =
      b (k + 1) * (ofSeq h a b).dens (k + 1) + a (k + 1) * (ofSeq h a b).dens k :=
  ⟨rfl, rfl, GenContFract.first_num_eq (get?_ofSeq h a b 0),
    GenContFract.first_den_eq (get?_ofSeq h a b 0),
    fun k ↦ GenContFract.nums_recurrence (get?_ofSeq h a b (k + 1)) rfl rfl,
    fun k ↦ GenContFract.dens_recurrence (get?_ofSeq h a b (k + 1)) rfl rfl⟩

/-- **A fraction breaks off** where a numerator is zero: from there on its convergents, as far as
their denominators are not zero, do not change. -/
theorem break_off {h : ℝ} {a b : ℕ → ℝ} {k n : ℕ} (hk : a k = 0) (hn : k ≤ n)
    (hd : (ofSeq h a b).dens n ≠ 0) : (ofSeq h a b).convs n = (ofSeq h a b).convs k := by
  obtain ⟨p0, q0, p1, q1, hp, hq⟩ := nums_dens_rec h a b
  have first : (ofSeq h a b).nums (k + 1) = b k * (ofSeq h a b).nums k ∧
      (ofSeq h a b).dens (k + 1) = b k * (ofSeq h a b).dens k := by
    rcases k with _ | k
    · rw [zero_add, p1, q1, p0, q0, hk]; constructor <;> ring
    · rw [hp, hq, hk]; constructor <;> ring
  have key : ∀ j, ∃ r, (ofSeq h a b).nums (k + j) = r * (ofSeq h a b).nums k ∧
      (ofSeq h a b).dens (k + j) = r * (ofSeq h a b).dens k := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => exact ⟨1, by simp, by simp⟩
    | one => exact ⟨b k, first.1, first.2⟩
    | more j h1 h2 =>
      obtain ⟨r, r1, r2⟩ := h1
      obtain ⟨s, s1, s2⟩ := h2
      refine ⟨b (k + j + 1) * s + a (k + j + 1) * r, ?_, ?_⟩
      · rw [← add_assoc k j 2, hp, add_assoc k j 1, s1, r1]; ring
      · rw [← add_assoc k j 2, hq, add_assoc k j 1, s2, r2]; ring
  obtain ⟨r, r1, r2⟩ := key (n - k)
  rw [Nat.add_sub_cancel' hn] at r1 r2
  have hr : r ≠ 0 := by rintro rfl; exact hd (by rw [r2, zero_mul])
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den, r1, r2,
    mul_div_mul_left _ _ hr]

/-- **Convergence, with any positive numerators**: the fraction `c 0 + a 0/(c 1 + a 1/(c 2 + ⋯))`
tends to `t 0`, if the `t k` are positive numbers with `t k = c k + a k/t (k + 1)` and the products
`c (k + 1) c (k + 2)` are, from some place on, at least the double of `a (k + 1)`. -/
theorem tendsto_of_pos_tails {a c t : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hc : ∀ k, 0 < c k)
    (hac : ∀ᶠ k in atTop, 2 * a (k + 1) ≤ c (k + 1) * c (k + 2)) (ht : ∀ k, 0 < t k)
    (h : ∀ k, t k = c k + a k / t (k + 1)) :
    Tendsto (fun n ↦ (ofSeq (c 0) a fun k ↦ c (k + 1)).convs n) atTop (𝓝 (t 0)) := by
  have hrec := nums_dens_rec (c 0) a fun k ↦ c (k + 1)
  obtain ⟨g, hg⟩ : ∃ g, g = ofSeq (c 0) a fun k ↦ c (k + 1) := ⟨_, rfl⟩
  rw [← hg] at hrec ⊢
  obtain ⟨p0, q0, p1, q1, hp, hq⟩ := hrec
  have hpos : ∀ n, 0 < g.dens n := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero => rw [q0]; exact one_pos
    | one => rw [q1]; exact hc 1
    | more n h1 h2 =>
      rw [hq]
      exact add_pos (mul_pos (hc _) h2) (mul_pos (ha _) h1)
  have hgrow : ∀ n, c (n + 1) * g.dens n ≤ g.dens (n + 1) := fun n ↦ by
    rcases n with _ | n
    · rw [q0, q1, mul_one]
    · rw [hq]
      exact le_add_of_nonneg_right (mul_pos (ha _) (hpos _)).le
  have h' : ∀ k, (t k - c k) * t (k + 1) = a k := fun k ↦ by
    rw [h k, add_sub_cancel_left, div_mul_cancel₀ _ (ht _).ne']
  -- the errors `t 0 * dens n - nums n`
  have key : ∀ n, (t 0 * g.dens (n + 1) - g.nums (n + 1)) * t (n + 2) =
      -(a (n + 1) * (t 0 * g.dens n - g.nums n)) := fun n ↦ by
    induction n with
    | zero =>
      rw [p0, q0, p1, q1]
      refine mul_right_cancel₀ (ht 1).ne' ?_
      linear_combination (c 1 * t 2 + a 1) * h' 0 - a 0 * h' 1
    | succ n ih =>
      rw [hp, hq]
      linear_combination t (n + 3) * ih - (t 0 * g.dens (n + 1) - g.nums (n + 1)) * h' (n + 2)
  have hsum : Summable fun n ↦ g.convs n - t 0 := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) (hac.mono fun n hn ↦ ?_)
    have e : ∀ n, g.convs n - t 0 = -(t 0 * g.dens n - g.nums n) / g.dens n := fun n ↦ by
      rw [GenContFract.conv_eq_num_div_den]
      have := (hpos n).ne'
      field_simp
      ring
    have hct : c (n + 2) ≤ t (n + 2) := by
      rw [h (n + 2)]
      exact le_add_of_nonneg_right (div_pos (ha _) (ht _)).le
    have h1 := hpos n
    have h2 := hpos (n + 1)
    rw [e, e, norm_div, norm_div, norm_neg, norm_neg, Real.norm_of_nonneg h1.le,
      Real.norm_of_nonneg h2.le, div_le_iff₀ h2]
    have k1 := congrArg norm (key n)
    rw [norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg (ht _).le,
      Real.norm_of_nonneg (ha _).le] at k1
    generalize ‖t 0 * g.dens (n + 1) - g.nums (n + 1)‖ = x at *
    obtain ⟨y, hy⟩ : ∃ y, y = ‖t 0 * g.dens n - g.nums n‖ := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; exact norm_nonneg _
    rw [← hy] at k1 ⊢
    refine le_of_mul_le_mul_right ?_ (ht (n + 2))
    rw [k1, show 1 / 2 * (y / g.dens n) * g.dens (n + 1) * t (n + 2) =
      y * (g.dens (n + 1) * t (n + 2) / (2 * g.dens n)) by field_simp, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hy0
    rw [le_div_iff₀ (by positivity)]
    calc a (n + 1) * (2 * g.dens n) = 2 * a (n + 1) * g.dens n := by ring
      _ ≤ c (n + 1) * c (n + 2) * g.dens n := mul_le_mul_of_nonneg_right hn h1.le
      _ = c (n + 1) * g.dens n * c (n + 2) := by ring
      _ ≤ _ := mul_le_mul (hgrow n) hct (hc _).le h2.le
  simpa using hsum.tendsto_atTop_zero.add_const (t 0)

end Euler.ContFrac
