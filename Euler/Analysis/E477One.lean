/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Euler.Analysis.E477
import Euler.Attr

@[expose] public section

/-!
# Euler, E477: the double sums with an exponent `1` (§§ 21–22, pp. 163–165)

Leonhard Euler, « Meditationes circa singulare serierum genus », Novi Commentarii academiae
scientiarum Petropolitanae 20 (1776), pp. 140–186.

**What the pages state.** In every order one series is always determined, that of `1/zᵐ` with the
partial sums of `1/y`. Its sum is given by a rule drawn from the first cases by interpolation (p.
165).

**What this file proves.** The rule, for every whole `m ≥ 2`: with `pᵏ` the sum of `1/zᵏ`,
`2 S(m, 1) = (m + 2) pᵐ⁺¹ − (p² pᵐ⁻¹ + p³ pᵐ⁻² + … + pᵐ⁻¹ p²)` (`section_22`). For `m = 2` the sum
is `2p³` (`order_three`).

**The order five (p. 179).** `S(2, 3) = (11/2)p⁵ − 2p²p³` and `S(3, 2) = 3p²p³ − (9/2)p⁵`
(`order_five`), the first being the rule which § 36 has with a wrong sign (`E477.page_183`).

The rule for every odd total exponent is proved in `Euler.Analysis.E477Odd`.
-/

open Finset Filter Topology

namespace Euler.E477

/-- The partial sums of `1/y`. -/
noncomputable def H (z : ℕ) : ℝ := ∑ i ∈ range (z + 1), 1 / ((i : ℝ) + 1)

theorem H_nonneg (z : ℕ) : 0 ≤ H z := sum_nonneg fun i _ ↦ by positivity

theorem H_le (z : ℕ) : H z ≤ 2 * √((z : ℝ) + 1) := by
  unfold H
  induction z with
  | zero => simp
  | succ z ih =>
    rw [sum_range_succ]
    push_cast
    have h1 : 0 < √((z : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 : √((z : ℝ) + 1) ^ 2 = z + 1 := Real.sq_sqrt (by positivity)
    have h3 : √((z : ℝ) + 1 + 1) ^ 2 = z + 1 + 1 := Real.sq_sqrt (by positivity)
    have h4 : 0 < √((z : ℝ) + 1 + 1) := Real.sqrt_pos.2 (by positivity)
    have h5 : √((z : ℝ) + 1) ≤ √((z : ℝ) + 1 + 1) := Real.sqrt_le_sqrt (by linarith)
    have h6 : (1 : ℝ) ≤ √((z : ℝ) + 1 + 1) := Real.one_le_sqrt.2 (by
      linarith [z.cast_nonneg (α := ℝ)])
    have : 1 / ((z : ℝ) + 1 + 1) ≤ 2 * √((z : ℝ) + 1 + 1) - 2 * √((z : ℝ) + 1) := by
      generalize √((z : ℝ) + 1 + 1) = b at *
      generalize √((z : ℝ) + 1) = a at *
      have h7 : 1 ≤ 2 * b * (b - a) := by nlinarith [sq_nonneg (b - a)]
      rw [div_le_iff₀ (by positivity), ← h3]
      nlinarith [mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 2 * b * (b - a))]
    linarith

theorem summable_H {m : ℕ} (hm : 2 ≤ m) : Summable fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ m * H z := by
  have h := (summable_nat_add_iff 1).2
    (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2))
  refine (h.mul_left 2).of_nonneg_of_le
    (fun z ↦ mul_nonneg (by positivity) (H_nonneg z)) fun z ↦ ?_
  have hz : (0 : ℝ) < z + 1 := by positivity
  push_cast
  have e : ((z : ℝ) + 1) ^ (3 / 2 : ℝ) * √((z : ℝ) + 1) = ((z : ℝ) + 1) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hz, ← Real.rpow_natCast]
    norm_num
  have h0 : 0 < ((z : ℝ) + 1) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hz _
  calc 1 / ((z : ℝ) + 1) ^ m * H z ≤ 1 / ((z : ℝ) + 1) ^ 2 * (2 * √((z : ℝ) + 1)) := by
        refine mul_le_mul (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ?_ hm))
          (H_le z) (H_nonneg z) (by positivity)
        linarith [z.cast_nonneg (α := ℝ)]
    _ = 2 * (((z : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← e]
        have : √((z : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
        field_simp

/-- The terms of the double series, summed first along `j`, then along `i + j`. -/
noncomputable def F (m : ℕ) (x : ℕ × ℕ) : ℝ :=
  1 / ((x.1 : ℝ) + 1) ^ m * (1 / ((x.2 : ℝ) + 1) - 1 / ((x.1 : ℝ) + 1 + ((x.2 : ℝ) + 1)))

theorem F_nonneg (m : ℕ) (x : ℕ × ℕ) : 0 ≤ F m x := by
  refine mul_nonneg (by positivity) (sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) ?_))
  linarith [x.1.cast_nonneg (α := ℝ)]

theorem hasSum_inner (i : ℕ) :
    HasSum (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) - 1 / ((i : ℝ) + 1 + ((j : ℝ) + 1))) (H i) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ sub_nonneg.2
    (one_div_le_one_div_of_le (by positivity) (by linarith [i.cast_nonneg (α := ℝ)]))]
  have e : ∀ N : ℕ, ∑ j ∈ range N, (1 / ((j : ℝ) + 1) - 1 / ((i : ℝ) + 1 + ((j : ℝ) + 1))) =
      H i - ∑ r ∈ range (i + 1), 1 / ((N : ℝ) + ((r : ℝ) + 1)) := by
    intro N
    have h1 := sum_range_add (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) N (i + 1)
    have h2 := sum_range_add (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (i + 1) N
    rw [add_comm (i + 1) N, h1] at h2
    rw [sum_sub_distrib, H]
    push_cast at h2
    simp only [add_assoc] at h2 ⊢
    linarith
  simp_rw [e]
  have : Tendsto (fun N : ℕ ↦ ∑ r ∈ range (i + 1), 1 / ((N : ℝ) + ((r : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← sum_const_zero (s := range (i + 1))]
    refine tendsto_finsetSum _ fun r _ ↦ ?_
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  simpa using this.const_sub (H i)

theorem hasSum_antidiagonal {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦ ∑ x ∈ antidiagonal n, F m x) (∑' z : ℕ, 1 / ((z : ℝ) + 1) ^ m * H z) := by
  have hin : ∀ i, HasSum (fun j ↦ F m (i, j)) (1 / ((i : ℝ) + 1) ^ m * H i) := fun i ↦
    (hasSum_inner i).mul_left _
  have hs : Summable (F m) := by
    refine (summable_prod_of_nonneg (F_nonneg m)).2 ⟨fun i ↦ (hin i).summable, ?_⟩
    simp_rw [fun i ↦ (hin i).tsum_eq]
    exact summable_H hm
  have h := hs.hasSum
  rw [hs.tsum_prod' fun i ↦ (hin i).summable] at h
  simp_rw [fun i ↦ (hin i).tsum_eq] at h
  have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd : (Σ n : ℕ, antidiagonal n) ≃
    ℕ × ℕ).hasSum_iff.2 h
  refine (h'.sigma fun n ↦ hasSum_fintype _).congr_fun fun n ↦ ?_
  rw [← sum_coe_sort]
  rfl

/-- The geometric progression behind the rule. -/
theorem progression {m : ℕ} (hm : 2 ≤ m) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    ∑ k ∈ Ico 2 m, 1 / (a + d) ^ k * (1 / a ^ (m + 1 - k)) =
      1 / a ^ m * (1 / d - 1 / (a + d)) - 1 / (a + d) ^ m * (1 / a + 1 / d) := by
  induction m, hm using Nat.le_induction with
  | base => simp; field_simp; ring
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm]
    have : ∀ k ∈ Ico 2 m, 1 / (a + d) ^ k * (1 / a ^ (m + 1 + 1 - k)) =
        1 / a * (1 / (a + d) ^ k * (1 / a ^ (m + 1 - k))) := fun k hk ↦ by
      rw [show m + 1 + 1 - k = (m + 1 - k) + 1 by have := mem_Ico.1 hk; lia, pow_succ]
      field_simp
    rw [sum_congr rfl this, ← mul_sum, ih, show m + 1 + 1 - m = 2 by lia]
    field_simp
    ring

/-- A double sum without its last terms. -/
theorem hasSum_strict {k l : ℕ} (hk : 2 ≤ k) (hl : 1 < l) : HasSum (fun n : ℕ ↦
    1 / ((n : ℝ) + 1 + 1) ^ k * ∑ i ∈ range (n + 1), 1 / ((i : ℝ) + 1) ^ l)
    (q k l - p (k + l)) := by
  have h := (summable_q (m := k) (n := l) hk hl).hasSum.sub
    (summable_p (k := k + l) (by lia)).hasSum
  have h' := (hasSum_nat_add_iff' 1).2 h
  simp only [sum_range_one, zero_add, Nat.cast_zero, one_pow, div_one, mul_one, sub_self,
    sub_zero] at h'
  refine h'.congr_fun fun n ↦ ?_
  rw [sum_range_succ _ (n + 1), pow_add]
  push_cast
  field_simp
  ring

theorem q_one (m : ℕ) : q m 1 = ∑' z : ℕ, 1 / ((z : ℝ) + 1) ^ m * H z := by
  simp only [q, H, pow_one]

theorem hasSum_strict_one {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 + 1) ^ m * H n) (q m 1 - p (m + 1)) := by
  rw [q_one]
  have h' := (hasSum_nat_add_iff' 1).2
    ((summable_H hm).hasSum.sub (summable_p (k := m + 1) (by lia)).hasSum)
  simp only [H, sum_range_one, zero_add, Nat.cast_zero, one_pow, div_one, mul_one, sub_self,
    sub_zero] at h'
  refine h'.congr_fun fun n ↦ ?_
  rw [H, sum_range_succ _ (n + 1), pow_succ _ m]
  push_cast
  field_simp
  ring

/-- **§§ 21–22**: the double sums in which the exponent of the partial sums is `1`. -/
@[euler "E477, 163, 164, 165"]
theorem section_22 {m : ℕ} (hm : 2 ≤ m) :
    2 * q m 1 = (m + 2) * p (m + 1) - ∑ k ∈ Ico 2 m, p k * p (m + 1 - k) := by
  have h1 : HasSum (fun n : ℕ ↦ ∑ k ∈ Ico 2 m,
      1 / ((n : ℝ) + 1 + 1) ^ k * ∑ i ∈ range (n + 1), 1 / ((i : ℝ) + 1) ^ (m + 1 - k))
      (∑ k ∈ Ico 2 m, (q k (m + 1 - k) - p (m + 1))) := by
    refine hasSum_sum fun k hk ↦ ?_
    have hk' := mem_Ico.1 hk
    have := hasSum_strict (k := k) (l := m + 1 - k) hk'.1 (by lia)
    rwa [show k + (m + 1 - k) = m + 1 by lia] at this
  have h2 := (hasSum_antidiagonal hm).sub ((hasSum_strict_one hm).mul_left 2)
  have e := h1.unique (h2.congr_fun fun n ↦ ?_)
  · rw [← q_one, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm] at e
    have h3 : ∑ k ∈ Ico 2 m, p k * p (m + 1 - k) =
        ∑ k ∈ Ico 2 m, (q k (m + 1 - k) + q (m + 1 - k) k - p (m + 1)) := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hk' := mem_Ico.1 hk
      have := exchange (m := k) (n := m + 1 - k) hk'.1 (by lia)
      rw [show k + (m + 1 - k) = m + 1 by lia] at this
      linarith
    have h4 : ∑ k ∈ Ico 2 m, q (m + 1 - k) k = ∑ k ∈ Ico 2 m, q k (m + 1 - k) := by
      refine sum_nbij' (fun k ↦ m + 1 - k) (fun k ↦ m + 1 - k) ?_ ?_ ?_ ?_ ?_ <;> intro k hk <;>
        have hk' := mem_Ico.1 hk
      · exact mem_Ico.2 (by lia)
      · exact mem_Ico.2 (by lia)
      · lia
      · lia
      · rw [show m + 1 - (m + 1 - k) = k by lia]
    rw [h3, sum_sub_distrib, sum_add_distrib, h4, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hm]
    push_cast at e ⊢
    linarith
  · -- the terms of the same `z = i + j + 2`
    have a1 : ∀ f : ℕ → ℝ, ∑ i ∈ range (n + 1), f i = ∑ x ∈ antidiagonal n, f x.1 := fun f ↦
      (Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun x ↦ f x.1) n).symm
    have a2 : ∀ f : ℕ → ℝ, ∑ i ∈ range (n + 1), f i = ∑ x ∈ antidiagonal n, f x.2 := fun f ↦ by
      rw [a1, ← Nat.sum_antidiagonal_swap]; rfl
    have h5 : 2 * (1 / ((n : ℝ) + 1 + 1) ^ m * H n) = ∑ x ∈ antidiagonal n,
        1 / ((n : ℝ) + 1 + 1) ^ m * (1 / ((x.1 : ℝ) + 1) + 1 / ((x.2 : ℝ) + 1)) := by
      rw [← mul_sum, sum_add_distrib, ← a1 fun i ↦ 1 / ((i : ℝ) + 1),
        ← a2 fun i ↦ 1 / ((i : ℝ) + 1), H]
      ring
    rw [h5, ← sum_sub_distrib]
    simp_rw [mul_sum]
    rw [sum_comm, a1 fun i ↦ ∑ k ∈ Ico 2 m,
      1 / ((n : ℝ) + 1 + 1) ^ k * (1 / ((i : ℝ) + 1) ^ (m + 1 - k))]
    refine sum_congr rfl fun x hx ↦ ?_
    have hn : (n : ℝ) + 1 + 1 = (x.1 : ℝ) + 1 + ((x.2 : ℝ) + 1) := by
      rw [← mem_antidiagonal.1 hx]; push_cast; ring
    rw [hn, F]
    exact progression hm (by positivity) (by positivity)

/-- **§ 21**: `1 + (1/2²)(1 + 1/2) + (1/3²)(1 + 1/2 + 1/3) + …` is twice the sum of the reciprocal
cubes. -/
@[euler "E477, 164"]
theorem order_three : q 2 1 = 2 * p 3 := by
  have h := section_22 (m := 2) le_rfl
  norm_num at h
  linarith

/-- The product `p²p³`, its terms put together after `z = i + j + 2`. -/
theorem product_two_three : p 2 * p 3 =
    (q 2 3 - p 5) + 3 * (q 3 2 - p 5) + 6 * (q 4 1 - p 5) := by
  have s2 := summable_p (k := 2) (by norm_num)
  have s3 := summable_p (k := 3) (by norm_num)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = (fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ 2) :=
    ⟨fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ 2, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = (fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ 3) :=
    ⟨fun z : ℕ ↦ 1 / ((z : ℝ) + 1) ^ 3, rfl⟩
  have h1 : HasSum (fun n ↦ ∑ x ∈ antidiagonal n, f x.1 * g x.2) (p 2 * p 3) := by
    rw [← hf] at s2
    rw [← hg] at s3
    have hm := s2.mul_of_nonneg s3 (fun z ↦ by rw [hf]; positivity) (fun z ↦ by rw [hg]; positivity)
    have := (summable_sum_mul_antidiagonal_of_summable_mul hm).hasSum
    rw [← s2.tsum_mul_tsum_eq_tsum_sum_antidiagonal s3 hm] at this
    have e2 : ∑' z, f z = p 2 := by rw [hf, p]
    have e3 : ∑' z, g z = p 3 := by rw [hg, p]
    rwa [e2, e3] at this
  rw [hf, hg] at h1
  have h2 := ((hasSum_strict (k := 2) (l := 3) le_rfl (by norm_num)).add
    ((hasSum_strict (k := 3) (l := 2) (by norm_num) (by norm_num)).mul_left 3)).add
    ((hasSum_strict_one (m := 4) (by norm_num)).mul_left 6)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  have a1 : ∀ f : ℕ → ℝ, ∑ i ∈ range (n + 1), f i = ∑ x ∈ antidiagonal n, f x.1 := fun f ↦
    (Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun x ↦ f x.1) n).symm
  have a2 : ∀ f : ℕ → ℝ, ∑ i ∈ range (n + 1), f i = ∑ x ∈ antidiagonal n, f x.2 := fun f ↦ by
    rw [a1, ← Nat.sum_antidiagonal_swap]; rfl
  have e : ∀ A B C D : ℝ, A + 3 * B + 6 * C = A + 2 * B + 3 * C + B + 3 * C + D * 0 := by
    intros; ring
  rw [e _ _ _ 0, H]
  nth_rewrite 1 [a2 fun i ↦ 1 / ((i : ℝ) + 1) ^ 3]
  nth_rewrite 1 [a2 fun i ↦ 1 / ((i : ℝ) + 1) ^ 2]
  nth_rewrite 1 [a2 fun i ↦ 1 / ((i : ℝ) + 1)]
  rw [a1 fun i ↦ 1 / ((i : ℝ) + 1) ^ 2, a1 fun i ↦ 1 / ((i : ℝ) + 1)]
  simp only [mul_sum, ← sum_add_distrib, mul_zero, add_zero]
  refine sum_congr rfl fun x hx ↦ ?_
  have hn : (n : ℝ) + 1 + 1 = (x.1 : ℝ) + 1 + ((x.2 : ℝ) + 1) := by
    rw [← mem_antidiagonal.1 hx]; push_cast; ring
  rw [hn]
  have ha : (0 : ℝ) < (x.1 : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) < (x.2 : ℝ) + 1 := by positivity
  generalize (x.1 : ℝ) + 1 = a at *
  generalize (x.2 : ℝ) + 1 = d at *
  field_simp
  ring

/-- **p. 179**, the order five; the rule of **§ 36, p. 183**, with the right sign. -/
@[euler "E477, 179, 183"]
theorem order_five : q 4 1 = 3 * p 5 - p 2 * p 3 ∧ q 3 2 = 3 * (p 2 * p 3) - 9 / 2 * p 5 ∧
    q 2 3 = 11 / 2 * p 5 - 2 * (p 2 * p 3) := by
  have h1 := section_22 (m := 4) (by norm_num)
  rw [show Ico 2 4 = {2, 3} by decide, sum_pair (by norm_num)] at h1
  norm_num at h1
  have h2 := exchange (m := 2) (n := 3) (by norm_num) (by norm_num)
  norm_num at h2
  have h3 := product_two_three
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Euler.E477
