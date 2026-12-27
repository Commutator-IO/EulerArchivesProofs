/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Analysis.E212Transformation
import Euler.Attr

@[expose] public section

/-!
# Euler, E542: the powers of the pentagonal numbers (§§ 22–31, pp. 69–75)

Leonhard Euler, « De mirabilibus proprietatibus numerorum pentagonalium », Acta academiae
scientiarum Petropolitanae 1780: I (1783), pp. 56–75.

**What the pages state.** With the signs of `1 − x − xx + x⁵ + x⁷ − x¹² − …`, the sum
`−1^λ α − 2^λ α² + 5^λ α⁵ + 7^λ α⁷ − 12^λ α¹² − …` is nought for every root of unity `α` and every
whole `λ` (§ 25). So it is too when only those pentagonal numbers are kept which leave the same
remainder `r` by `n` (§ 31, « generalissime »). The series diverge.

**What this file proves.** Both are right, in the sense of the limit of the power series: when each
term is multiplied by the power of `x` which belongs to it, the sum tends to nought as `x` tends
to `1` from below (`section_25`, `section_31`). Euler's checks by the differences are
right: `−1/8` and `1/8` for the numbers themselves (`section_28`), `3/16` and `−3/16` for their
squares (`section_29`), as three doubtful readings of the transcription have them.

**The way.** Euler argues that `α` is a root of the infinite product « infinitely many times ». The
proof here is nearer to his check by differences in §§ 27–29. The sign with the power of `α`
changes to its opposite when the rank `k` of the pentagonal number grows by the order of `α`
(`sign_shift`). So the sum may be replaced by half that of the differences, as often as one likes,
and each difference makes the terms smaller.

**Limits.** Euler does not say what the sum of a divergent series is. In his checks he parts the
series in two, whose terms are counted by their rank; there the sum is taken as the limit of the
series in which the power of `x` is the rank.
-/

open Polynomial Filter Topology

namespace Euler.E542

/-! ### Functions which decrease fast -/

/-- `e^(−(3vv − sv)/2)`: with `v = sk` it is `e^(−ssp)`, `p` being the pentagonal number of `k`. -/
noncomputable def e (s v : ℝ) : ℝ := Real.exp (-((3 * v ^ 2 - s * v) / 2))

/-- The product of `e` by a polynomial in `v` and `s`. -/
noncomputable def F (R : ℝ[X][X]) (s v : ℝ) : ℝ := (R.map (evalRingHom s)).eval v * e s v

/-- The polynomial which belongs to the differential. -/
noncomputable def D (R : ℝ[X][X]) : ℝ[X][X] := derivative R + (C (C (1 / 2) * X) - 3 * X) * R

theorem hasDerivAt_F (R : ℝ[X][X]) (s v : ℝ) : HasDerivAt (F R s) (F (D R) s v) v := by
  have h1 : HasDerivAt (e s) ((s / 2 - 3 * v) * e s v) v := by
    have h := (((((hasDerivAt_id v).fun_pow 2).const_mul 3).fun_sub
      ((hasDerivAt_id v).const_mul s)).div_const 2).fun_neg.exp
    refine h.congr_deriv ?_
    simp only [id, e]
    push_cast
    ring
  refine (((R.map (evalRingHom s)).hasDerivAt v).mul h1).congr_deriv ?_
  simp only [F, D, derivative_map, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    map_C, map_X, eval_add, eval_mul, eval_sub, eval_C, eval_X, coe_evalRingHom,
    Polynomial.map_ofNat, eval_ofNat]
  ring

theorem bound (R : ℝ[X][X]) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v, |F R s v| ≤ B / (1 + v ^ 2) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨B, hB, h⟩ := hp
    obtain ⟨B', hB', h'⟩ := hq
    refine ⟨B + B', by positivity, fun s hs v ↦ ?_⟩
    have e1 : F (p + q) s v = F p s v + F q s v := by
      simp only [F, Polynomial.map_add, eval_add]
      ring
    rw [e1, add_div]
    exact (abs_add_le _ _).trans (add_le_add (h s hs v) (h' s hs v))
  | monomial n a =>
    obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) 1) (f := fun s ↦ a.eval s) a.continuous.continuousOn
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
    refine ⟨A * ((n + 1).factorial * Real.exp 2), by positivity, fun s hs v ↦ ?_⟩
    have hy : 0 < 1 + v ^ 2 := by positivity
    have h1 : e s v ≤ Real.exp (1 - v ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith [hs.1, hs.2, sq_nonneg (v - s / 2), sq_nonneg s]
    have h2 : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v, abs_nonneg v]
    have h3 := Real.pow_div_factorial_le_exp (1 + v ^ 2) hy.le (n + 1)
    rw [div_le_iff₀ (by positivity)] at h3
    have e1 : F (monomial n a) s v = a.eval s * v ^ n * e s v := by simp [F]
    rw [e1, abs_mul, abs_mul, abs_pow, le_div_iff₀ hy,
      abs_of_pos (show 0 < e s v from Real.exp_pos _)]
    calc |a.eval s| * |v| ^ n * e s v * (1 + v ^ 2)
        ≤ A * (1 + v ^ 2) ^ n * Real.exp (1 - v ^ 2) * (1 + v ^ 2) := by
          have := hA s hs
          rw [Real.norm_eq_abs] at this
          have : 0 < e s v := Real.exp_pos _
          gcongr
      _ = A * ((1 + v ^ 2) ^ (n + 1) * Real.exp (1 - v ^ 2)) := by ring
      _ ≤ A * (Real.exp (1 + v ^ 2) * (n + 1).factorial * Real.exp (1 - v ^ 2)) := by gcongr
      _ = _ := by
          have h4 : Real.exp (1 + v ^ 2) * Real.exp (1 - v ^ 2) = Real.exp 2 := by
            rw [← Real.exp_add]
            norm_num
          linear_combination A * (n + 1).factorial * h4

/-! ### The differences -/

/-- The difference of a function for the step `a`. -/
def L (a : ℝ) (h : ℝ → ℝ) (v : ℝ) : ℝ := h v - h (v + a)

theorem hasDerivAt_L {h h' : ℝ → ℝ} (a : ℝ) (H : ∀ v, HasDerivAt h (h' v) v) (m : ℕ) (v : ℝ) :
    HasDerivAt ((L a)^[m] h) ((L a)^[m] h' v) v := by
  induction m generalizing v with
  | zero => exact H v
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ih v).fun_sub ((ih (v + a)).comp_add_const v a)

/-- Each difference brings in a factor `s`. -/
theorem bound_L (N m : ℕ) (R : ℝ[X][X]) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v,
      |(L (s * N))^[m] (F R s) v| ≤ s ^ m * B / (1 + v ^ 2) := by
  induction m generalizing R with
  | zero => simpa using bound R
  | succ m ih =>
    obtain ⟨B, hB, h⟩ := ih (D R)
    refine ⟨N * (B * (2 * (1 + N ^ 2))), by positivity, fun s hs v ↦ ?_⟩
    have ha : 0 ≤ s * N := mul_nonneg hs.1 (Nat.cast_nonneg _)
    have ha' : s * N ≤ N := mul_le_of_le_one_left (Nat.cast_nonneg _) hs.2
    have hd (w : ℝ) (hw : w ∈ Set.Icc v (v + s * N)) :
        ‖(L (s * N))^[m] (F (D R) s) w‖ ≤ s ^ m * (B * (2 * (1 + N ^ 2))) / (1 + v ^ 2) := by
      refine (h s hs w).trans ?_
      have hs' : 0 ≤ s ^ m := pow_nonneg hs.1 m
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 1 + v ^ 2 ≤ 2 * (1 + (N : ℝ) ^ 2) * (1 + w ^ 2) := by
        have h2 : (w - v) ^ 2 ≤ (N : ℝ) ^ 2 := by
          have := hw.1
          have := hw.2
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        nlinarith [sq_nonneg (v - 2 * w), mul_nonneg (sq_nonneg (N : ℝ)) (sq_nonneg w)]
      calc s ^ m * B * (1 + v ^ 2)
          ≤ s ^ m * B * (2 * (1 + (N : ℝ) ^ 2) * (1 + w ^ 2)) := by gcongr
        _ = _ := by ring
    have h2 := (convex_Icc v (v + s * N)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ ↦ (hasDerivAt_L (s * N) (hasDerivAt_F R s) m w).hasDerivWithinAt) hd
      (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
    rw [Function.iterate_succ_apply', L, abs_sub_comm, ← Real.norm_eq_abs]
    refine h2.trans (le_of_eq ?_)
    rw [add_sub_cancel_left, Real.norm_of_nonneg ha]
    ring

/-! ### Sums with signs which change after `n` steps -/

theorem summable_sq : Summable fun k : ℤ ↦ 1 / (1 + (k : ℝ) ^ 2) := by
  have h := ((Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two).mul_left 2
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h
  have h1 : (k : ℝ) + 1 / 2 ≠ 0 := by
    intro h2
    have h3 : 2 * k + 1 = 0 := by
      have : 2 * (k : ℝ) + 1 = 0 := by linarith
      exact_mod_cast this
    lia
  have h2 : 0 < ((k : ℝ) + 1 / 2) ^ 2 := by positivity
  rw [Real.rpow_two, sq_abs, mul_one_div, div_le_div_iff₀ (by positivity) h2]
  nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)]

theorem term_le {c : ℤ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {h : ℝ → ℝ} {s A : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hA : 0 ≤ A) (hh : ∀ v, |h v| ≤ A / (1 + v ^ 2)) (k : ℤ) :
    ‖c k * (h (s * k) : ℂ)‖ ≤ A / s ^ 2 * (1 / (1 + (k : ℝ) ^ 2)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖c k‖ * |h (s * k)| ≤ 1 * (A / (1 + (s * k) ^ 2)) := by gcongr; exacts [hc k, hh _]
    _ ≤ _ := by
      rw [one_mul, div_mul_div_comm, mul_one, mul_pow]
      refine div_le_div_of_nonneg_left hA (by positivity) ?_
      nlinarith [pow_le_one₀ (n := 2) hs.le hs1]

theorem sum_eq {c : ℤ → ℂ} {n : ℕ} (hc : ∀ k, ‖c k‖ ≤ 1) (hn : ∀ k, c (k + n) = -c k) {h : ℝ → ℝ}
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hh : ∀ m, ∃ A, 0 ≤ A ∧ ∀ v, |(L (s * n))^[m] h v| ≤ A / (1 + v ^ 2)) (m : ℕ) :
    ∑' k, c k * (h (s * k) : ℂ) = (1 / 2) ^ m * ∑' k, c k * ((L (s * n))^[m] h (s * k) : ℂ) := by
  have hsum (m : ℕ) : Summable fun k ↦ c k * ((L (s * n))^[m] h (s * k) : ℂ) := by
    obtain ⟨A, hA, h1⟩ := hh m
    exact .of_norm_bounded (summable_sq.mul_left _) (term_le hc hs hs1 hA h1)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, pow_succ, mul_assoc]
    congr 1
    have h1 := (Equiv.addRight (n : ℤ)).tsum_eq fun k ↦ c k * ((L (s * n))^[m] h (s * k) : ℂ)
    have h2 := ((Equiv.addRight (n : ℤ)).summable_iff
      (f := fun k ↦ c k * ((L (s * n))^[m] h (s * k) : ℂ))).2 (hsum m)
    have h3 := (hsum m).tsum_add h2
    simp only [Function.comp_def] at h3
    rw [h1, ← two_mul] at h3
    rw [one_div, eq_inv_mul_iff_mul_eq₀ two_ne_zero, ← h3]
    refine tsum_congr fun k ↦ ?_
    rw [Equiv.coe_addRight, hn, Function.iterate_succ_apply', L]
    push_cast
    rw [show s * ((k : ℝ) + n) = s * k + s * n by ring]
    ring

/-! ### The pentagonal numbers -/

theorem cast_pentagonal (k : ℤ) : (pentagonal k : ℝ) = (3 * (k : ℝ) ^ 2 - k) / 2 := by
  have h : 2 * (pentagonal k : ℝ) = k * (3 * k - 1) := by
    exact_mod_cast two_mul_natCast_pentagonal k
  linarith

/-- **§ 22**: the sign with the power of `α` turns to its opposite after `n` steps. -/
@[euler "E542, 69"]
theorem sign_shift {α : ℂ} {n : ℕ} (hα : IsPrimitiveRoot α n) (hn : 0 < n) (k : ℤ) :
    (-1 : ℂ) ^ (k + n) * α ^ pentagonal (k + n) = -((-1 : ℂ) ^ k * α ^ pentagonal k) := by
  have h0 : α ≠ 0 := hα.ne_zero hn.ne'
  have h1 := two_mul_natCast_pentagonal k
  have h2 := two_mul_natCast_pentagonal (k + n)
  have hz (z : ℤ) : α ^ ((n : ℤ) * z) = 1 := by rw [zpow_mul, zpow_natCast, hα.pow_eq_one, one_zpow]
  rw [← zpow_natCast α, ← zpow_natCast α, zpow_add₀ (by simp), zpow_natCast]
  obtain ⟨j, hj⟩ := Nat.even_or_odd' n
  rcases hj with hj | hj
  · have e1 : (pentagonal (k + n) : ℤ) = pentagonal k + (n * (3 * k) + j * (6 * j - 1)) := by
      rw [hj] at h2 ⊢
      push_cast at h2 ⊢
      linarith
    have e2 : α ^ (j : ℤ) = -1 := by
      rw [zpow_natCast]
      exact (hα.pow hn (by rw [hj, mul_comm])).eq_neg_one_of_two_right
    have e3 : (-1 : ℂ) ^ (6 * (j : ℤ) - 1) = -1 := Odd.neg_one_zpow ⟨3 * j - 1, by ring⟩
    rw [e1, zpow_add₀ h0, zpow_add₀ h0, hz, zpow_mul, e2, e3, hj, pow_mul]
    simp
  · have e1 : (pentagonal (k + n) : ℤ) = pentagonal k + n * (3 * k + 3 * j + 1) := by
      rw [hj] at h2 ⊢
      push_cast at h2 ⊢
      linarith
    rw [e1, zpow_add₀ h0, hz, Odd.neg_one_pow ⟨j, hj⟩]
    ring

/-- The polynomial of the powers of the pentagonal numbers. -/
noncomputable def R (l : ℕ) : ℝ[X][X] := (C (C (1 / 2)) * (3 * X ^ 2 - C X * X)) ^ l

theorem F_R (l : ℕ) (s : ℝ) (k : ℤ) :
    F (R l) s (s * k) = s ^ (2 * l) * (pentagonal k ^ l * Real.exp (-s ^ 2) ^ pentagonal k) := by
  rw [← Real.exp_natCast_mul, cast_pentagonal, F, R, e]
  simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, eval_pow,
    eval_mul, eval_sub, eval_C, eval_X, coe_evalRingHom, Polynomial.map_ofNat, eval_ofNat]
  rw [show 1 / 2 * (3 * (s * (k : ℝ)) ^ 2 - s * (s * k)) = s ^ 2 * ((3 * (k : ℝ) ^ 2 - k) / 2) by
    ring, mul_pow, pow_mul, mul_assoc]
  congr 3
  ring

/-- The sum for `x = e^(−ss)` is smaller than a multiple of `s`. -/
theorem small {α : ℂ} {n : ℕ} (hα : IsPrimitiveRoot α n) (hn : 0 < n) (l : ℕ) :
    ∃ B, ∀ s : ℝ, 0 < s → s ≤ 1 → ‖∑' k : ℤ, (-1 : ℂ) ^ k * (pentagonal k : ℂ) ^ l *
      (α * (Real.exp (-s ^ 2) : ℝ)) ^ pentagonal k‖ ≤ s * B := by
  obtain ⟨B, hB, h⟩ := bound_L n (2 * l + 3) (R l)
  refine ⟨B * ∑' k : ℤ, 1 / (1 + (k : ℝ) ^ 2), fun s hs hs1 ↦ ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = fun k ↦ (-1 : ℂ) ^ k * α ^ pentagonal k := ⟨_, rfl⟩
  have hc1 (k : ℤ) : ‖c k‖ ≤ 1 := by
    rw [hc]
    simp [hα.norm'_eq_one hn.ne']
  have hc2 (k : ℤ) : c (k + n) = -c k := by
    rw [hc]
    exact sign_shift hα hn k
  have hh (m : ℕ) : ∃ A, 0 ≤ A ∧ ∀ v, |(L (s * n))^[m] (F (R l) s) v| ≤ A / (1 + v ^ 2) := by
    obtain ⟨A, hA, h1⟩ := bound_L n m (R l)
    exact ⟨s ^ m * A, by positivity, h1 s ⟨hs.le, hs1⟩⟩
  have h1 := sum_eq hc1 hc2 hs hs1 hh (2 * l + 3)
  have h2 := tsum_of_norm_bounded (summable_sq.mul_left (s ^ (2 * l + 3) * B / s ^ 2)).hasSum
    (term_le hc1 hs hs1 (by positivity) (h s ⟨hs.le, hs1⟩))
  have e1 : ∑' k, c k * (F (R l) s (s * k) : ℂ) = (s : ℂ) ^ (2 * l) * ∑' k : ℤ, (-1 : ℂ) ^ k *
      (pentagonal k : ℂ) ^ l * (α * (Real.exp (-s ^ 2) : ℝ)) ^ pentagonal k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [F_R, hc, mul_pow]
    push_cast
    ring
  rw [e1] at h1
  have h3 := congrArg norm h1
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le] at h3
  have h4 : ‖(1 / 2 : ℂ)‖ ^ (2 * l + 3) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by norm_num)
  have h5 := h3.le.trans ((mul_le_of_le_one_left (norm_nonneg _) h4).trans h2)
  rw [tsum_mul_left] at h5
  refine le_of_mul_le_mul_left (h5.trans (le_of_eq ?_)) (pow_pos hs (2 * l))
  rw [pow_add]
  field_simp

/-- **§ 25**: `−1^λ α − 2^λ α² + 5^λ α⁵ + 7^λ α⁷ − … = 0` for every root of unity. -/
@[euler "E542, 71"]
theorem section_25 {α : ℂ} {n : ℕ} (hn : 0 < n) (hα : α ^ n = 1) (l : ℕ) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℤ, (-1 : ℂ) ^ k * (pentagonal k : ℂ) ^ l *
      (α * x) ^ pentagonal k) (𝓝[<] 1) (𝓝 0) := by
  have h0 : 0 < orderOf α := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hα⟩)
  obtain ⟨B, h⟩ := small (IsPrimitiveRoot.orderOf α) h0 l
  have hs : Tendsto (fun x : ℝ ↦ √(-Real.log x)) (𝓝[<] 1) (𝓝 0) := by
    have : ContinuousAt (fun x : ℝ ↦ √(-Real.log x)) 1 :=
      (Real.continuousAt_log one_ne_zero).neg.sqrt
    have h1 := this.tendsto
    simp only [Real.log_one, neg_zero, Real.sqrt_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ ↦ √(-Real.log x) * B) (𝓝[<] 1) (𝓝 0) := by
    simpa using hs.mul_const B
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hs.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with x h3 h4 h5
  have h6 : 0 < -Real.log x := neg_pos.2 (Real.log_neg h5 h4)
  have h7 := h _ (Real.sqrt_pos.2 h6) h3.le
  rwa [Real.sq_sqrt h6.le, neg_neg, Real.exp_log h5] at h7

theorem summable_term (β : ℂ) (hβ : ‖β‖ = 1) (l : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Summable fun k : ℤ ↦ (-1 : ℂ) ^ k * (pentagonal k : ℂ) ^ l * (β * x) ^ pentagonal k := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one l (r := x)
    (by rwa [Real.norm_of_nonneg h0.le])).comp_injective pentagonal_injective
  refine .of_norm_bounded h fun k ↦ le_of_eq ?_
  simp [hβ, abs_of_pos h0]

/-- **§ 31**, « generalissime »: the same for the pentagonal numbers which leave the remainder `r`
by `n`. -/
@[euler "E542, 74, 75"]
theorem section_31 {n : ℕ} (hn : 0 < n) (r l : ℕ) :
    Tendsto (fun x : ℝ ↦ ∑' k : ℤ, if pentagonal k ≡ r [MOD n] then
      (-1 : ℂ) ^ k * (pentagonal k : ℂ) ^ l * (x : ℂ) ^ pentagonal k else 0) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have hz0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hz1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hn.ne'
  have hm (a : ℕ) : ζ ^ a = ζ ^ r ↔ a ≡ r [MOD n] := by
    have h := (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hζ.pow_eq_one⟩).pow_eq_pow_iff_modEq
      (n := a) (m := r)
    rwa [← hζ.eq_orderOf] at h
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : Tendsto (fun x : ℝ ↦ (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, (ζ ^ r)⁻¹ ^ j *
      ∑' k : ℤ, (-1 : ℂ) ^ k * (pentagonal k : ℂ) ^ l * (ζ ^ j * x) ^ pentagonal k)
      (𝓝[<] 1) (𝓝 0) := by
    have h2 := (tendsto_finsetSum (Finset.range n) fun j _ ↦ (section_25 (α := ζ ^ j) hn
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) l).const_mul
        ((ζ ^ r)⁻¹ ^ j)).const_mul (n : ℂ)⁻¹
    simpa using h2
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with x h3 h4
  have hs (j : ℕ) := (summable_term (ζ ^ j) (by simp [hz1]) l h4 h3).mul_left ((ζ ^ r)⁻¹ ^ j)
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ ↦ hs j, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have e1 : ∑ j ∈ Finset.range n, (ζ ^ r)⁻¹ ^ j * ((-1 : ℂ) ^ k * (pentagonal k : ℂ) ^ l *
      (ζ ^ j * x) ^ pentagonal k) = (-1 : ℂ) ^ k * (pentagonal k : ℂ) ^ l *
        (x : ℂ) ^ pentagonal k * ∑ j ∈ Finset.range n, (ζ ^ pentagonal k * (ζ ^ r)⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j]
    ring
  rw [e1]
  by_cases hk : pentagonal k ≡ r [MOD n]
  · rw [ite_eq_left hk, (hm _).2 hk, mul_inv_cancel₀ (pow_ne_zero _ hz0)]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have e2 : ζ ^ pentagonal k * (ζ ^ r)⁻¹ ≠ 1 := by
      intro h
      rw [mul_inv_eq_one₀ (pow_ne_zero _ hz0), hm] at h
      exact hk h
    have e3 : (ζ ^ pentagonal k * (ζ ^ r)⁻¹) ^ n = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ n, mul_comm r n, pow_mul, pow_mul,
        hζ.pow_eq_one]
      simp
    rw [ite_eq_right hk, geom_sum_eq e2, e3]
    simp

/-! ### Euler's check by the differences -/

/-- **§§ 26 and 28**: `1 − 5 + 12 − 22 + …` is `−1/8`, and `2 − 7 + 15 − 26 + …` is `1/8`, so that
together they make nought. -/
@[euler "E542, 71, 72, 73"]
theorem section_28 :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) * (3 * k + 2) / 2) * x ^ (k + 1))
      (𝓝[<] 1) (𝓝 (-1 / 8)) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) * (3 * k + 4) / 2) * x ^ (k + 1))
      (𝓝[<] 1) (𝓝 (1 / 8)) := by
  have key (a : ℕ → ℝ) (m : ℕ) (s : ℝ) (h : (fwdDiff 1)^[m] a = 0)
      (hs : ∑ j ∈ Finset.range m, (-1) ^ j / 2 ^ (j + 1) * (fwdDiff 1)^[j] a 0 = s) :
      Tendsto (fun x : ℝ ↦ ∑' k, (-1) ^ k * a k * x ^ (k + 1)) (𝓝[<] 1) (𝓝 s) :=
    hs ▸ E212.section_9 h
  refine ⟨key (fun k ↦ ((k : ℝ) + 1) * (3 * k + 2) / 2) 3 _ ?_ ?_,
    key (fun k ↦ ((k : ℝ) + 1) * (3 * k + 4) / 2) 3 _ ?_ ?_⟩
  all_goals
    first
    | (ext k
       simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff,
         Pi.zero_apply]
       push_cast
       ring)
    | (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
         Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff]
       norm_num)

/-- **§ 29**: for the squares, `3/16` and `−3/16`. -/
@[euler "E542, 73, 74"]
theorem section_29 :
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) * (3 * k + 2) / 2) ^ 2 * x ^ (k + 1))
      (𝓝[<] 1) (𝓝 (3 / 16)) ∧
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * (((k : ℝ) + 1) * (3 * k + 4) / 2) ^ 2 * x ^ (k + 1))
      (𝓝[<] 1) (𝓝 (-3 / 16)) := by
  have key (a : ℕ → ℝ) (m : ℕ) (s : ℝ) (h : (fwdDiff 1)^[m] a = 0)
      (hs : ∑ j ∈ Finset.range m, (-1) ^ j / 2 ^ (j + 1) * (fwdDiff 1)^[j] a 0 = s) :
      Tendsto (fun x : ℝ ↦ ∑' k, (-1) ^ k * a k * x ^ (k + 1)) (𝓝[<] 1) (𝓝 s) :=
    hs ▸ E212.section_9 h
  refine ⟨key (fun k ↦ (((k : ℝ) + 1) * (3 * k + 2) / 2) ^ 2) 5 _ ?_ ?_,
    key (fun k ↦ (((k : ℝ) + 1) * (3 * k + 4) / 2) ^ 2) 5 _ ?_ ?_⟩
  all_goals
    first
    | (ext k
       simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff,
         Pi.zero_apply]
       push_cast
       ring)
    | (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
         Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff]
       norm_num)

end Euler.E542
