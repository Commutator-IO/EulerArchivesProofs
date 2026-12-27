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
# Euler, E136: the velocity of sound along a row of particles (§§ 47–56, pp. 98–103)

Leonhard Euler, « De propagatione pulsuum per medium elasticum », Novi commentarii academiae
scientiarum Petropolitanae 1 (1750), pp. 67–105.

**What the pages state.** `λ − 1` equal particles, held apart by the elasticity of the air, fill the
interval `f`; the first is pushed. The pulse is said to have come to the last at the time
`t = m f : √(g/2)`, where `m` is the first root of (§ 47, p. 98)

`0 = sin²(2ϱ/λ) cos(2λm sin(ϱ/λ)) − sin²(4ϱ/λ) cos(2λm sin(2ϱ/λ)) + …`, `λ − 1` terms, `ϱ = π/2`.

For `λ = 2` Euler finds `m = 0,554`, for `λ = 3` `m = 0,766` (p. 102). For `λ` infinite he cannot
find it. By the observed velocity of sound `m = 5√14/22 = 0,8504`, and the values seem to him to
converge rather quickly to this one (§ 56, p. 103). Newton's theory gives `m = 1`.

**What this file proves.** The first root tends to `1`, Newton's value (`page_103`). For `λ ≥ 10` it
lies between `1 − 3/(2λ)` and `1` (`first_root`), so that from `λ = 11` on it is greater than
`0,8504` (`passed`). Euler's two roots are right (`page_102_two`, `page_102_three`), and so is what
he draws from them, `m > 0,766`, for `λ ≥ 11`.

**The proof** is not Euler's. By the generating function of the Bessel functions the sum is
`λ/2` times the sum of `J(n − 4) − 2J(n) + J(n + 4)` at the argument `2λm`, over the orders
`n = 2λ, 6λ, 10λ, …` (`hasSum_S`). As long as the argument is smaller than the order, `J` is a
convex function of the order, and each term is positive. At the argument `2λ` the first term is
negative and the others are too small to matter.

**Limits.** The equation of § 47 is taken from the page. That it follows from the motion of the
particles, and that its first root marks the coming of the pulse, are not treated.
-/

namespace Euler.E136

open Finset Filter Topology Real

/-! ### Bessel functions of whole order, by their series -/

/-- The terms of the series of `J`. -/
noncomputable def term (w : ℝ) (n j : ℕ) : ℝ :=
  (-1) ^ j * w ^ (n + 2 * j) / (j.factorial * (n + j).factorial)

/-- The Bessel function of order `n` at `2w`. -/
noncomputable def J (w : ℝ) (n : ℕ) : ℝ := ∑' j, term w n j

theorem abs_term_le (w : ℝ) (n j : ℕ) :
    |term w n j| ≤ |w| ^ n / n.factorial * ((w ^ 2) ^ j / j.factorial) := by
  rw [term, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_mul,
    Nat.abs_cast, Nat.abs_cast, div_mul_div_comm, pow_add, pow_mul, sq_abs,
    mul_comm (j.factorial : ℝ)]
  have h : (n.factorial : ℝ) ≤ (n + j).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n j)
  gcongr

theorem summable_term (w : ℝ) (n : ℕ) : Summable (term w n) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (w ^ 2)).mul_left _)
    (abs_term_le w n)

theorem hasSum_J (w : ℝ) (n : ℕ) : HasSum (term w n) (J w n) := (summable_term w n).hasSum

/-- Three orders that follow each other. -/
theorem recurrence (w : ℝ) (n : ℕ) : (n + 1) * J w (n + 1) = w * (J w n + J w (n + 2)) := by
  have h1 := (hasSum_J w (n + 1)).mul_left ((n : ℝ) + 1)
  have h2 := (hasSum_J w n).mul_left w
  have h3 := (hasSum_J w (n + 2)).mul_left w
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  have e (j : ℕ) : ((n : ℝ) + 1) * term w (n + 1) (j + 1) =
      w * term w n (j + 1) + w * term w (n + 2) j := by
    simp only [term, show n + 1 + (j + 1) = n + j + 1 + 1 by ring,
      show n + 2 + j = n + j + 1 + 1 by ring, show n + (j + 1) = n + j + 1 by ring,
      Nat.factorial_succ]
    push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    have : ((n + j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have e0 : ((n : ℝ) + 1) * term w (n + 1) 0 = w * term w n 0 := by
    simp only [term, Nat.factorial_succ, add_zero, mul_zero, Nat.factorial_zero]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have := h1.unique ((h2.add h3).congr_fun fun j => e j)
  simp only [sum_range_one, e0] at this
  linarith

/-- For great orders the first term prevails. -/
theorem near_first {w : ℝ} (hw : 0 < w) :
    ∀ᶠ n : ℕ in atTop, |J w n - w ^ n / n.factorial| ≤ w ^ n / n.factorial / 2 := by
  have h0 : Tendsto (fun n : ℕ => w ^ 2 * exp (w ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (w ^ 2 * exp (w ^ 2)) |>.comp (tendsto_add_atTop_nat 1)
      |>.congr fun n => by simp
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  have h1 := hasSum_J w n
  rw [← hasSum_nat_add_iff' 1] at h1
  have e0 : term w n 0 = w ^ n / n.factorial := by simp [term]
  rw [sum_range_one, e0] at h1
  have h2 : HasSum (fun j : ℕ =>
      w ^ n / n.factorial * (w ^ 2 / (n + 1)) * ((w ^ 2) ^ j / j.factorial))
      (w ^ n / n.factorial * (w ^ 2 / (n + 1)) * exp (w ^ 2)) := by
    have := NormedSpace.expSeries_div_hasSum_exp (w ^ 2)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_left _
  have b (j : ℕ) : ‖term w n (j + 1)‖ ≤
      w ^ n / n.factorial * (w ^ 2 / (n + 1)) * ((w ^ 2) ^ j / j.factorial) := by
    rw [term, norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hw _), abs_of_pos (by positivity), div_mul_div_comm, div_mul_div_comm,
      show w ^ (n + 2 * (j + 1)) = w ^ n * w ^ 2 * (w ^ 2) ^ j by ring]
    have f1 : ((n.factorial * (n + 1) : ℕ) : ℝ) ≤ (n + (j + 1)).factorial := by
      have := Nat.factorial_le (show n + 1 ≤ n + (j + 1) by lia)
      rw [Nat.factorial_succ, mul_comm] at this
      exact_mod_cast this
    have f2 : (j.factorial : ℝ) ≤ (j + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    push_cast at f1
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [mul_comm ((j + 1).factorial : ℝ)]
    gcongr
  have h3 := h1.norm_le_of_bounded h2 b
  rw [norm_eq_abs] at h3
  refine h3.trans ?_
  have : w ^ n / n.factorial * (w ^ 2 / (n + 1)) * exp (w ^ 2) =
      w ^ n / n.factorial * (w ^ 2 * exp (w ^ 2) / (n + 1)) := by ring
  rw [this, div_eq_mul_one_div _ (2 : ℝ)]
  gcongr

/-- From the order `2w − 1` on, the functions are positive and decrease. -/
theorem decreasing {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 2 * w ≤ n + 1) :
    0 < J w (n + 1) ∧ J w (n + 1) < J w n := by
  have h0 : Tendsto (fun n : ℕ => 3 * w / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (3 * w) |>.comp (tendsto_add_atTop_nat 1)
      |>.congr fun n => by simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((near_first hw).and
    (h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  have big (k : ℕ) (hk : N ≤ k) : 0 < J w (k + 1) ∧ J w (k + 1) < J w k := by
    obtain ⟨a1, a2⟩ := hN k hk
    obtain ⟨b1, -⟩ := hN (k + 1) (by lia)
    rw [abs_le] at a1 b1
    have p : 0 < w ^ k / k.factorial := by positivity
    have e : w ^ (k + 1) / (k + 1).factorial = w ^ k / k.factorial * (3 * w / (k + 1)) / 3 := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    have p' : 0 < w ^ (k + 1) / (k + 1).factorial := by positivity
    have := mul_lt_mul_of_pos_left a2 p
    constructor <;> linarith [a1.1, b1.1, b1.2]
  suffices ∀ d k : ℕ, k + d = max N n → n ≤ k → 0 < J w (k + 1) ∧ J w (k + 1) < J w k from
    this (max N n - n) n (by lia) le_rfl
  intro d
  induction d with
  | zero => intro k hk _; exact big k (by lia)
  | succ d ih =>
    intro k hk hnk
    obtain ⟨i1, i2⟩ := ih (k + 1) (by lia) (by lia)
    have r := recurrence w k
    have hk' : (n : ℝ) ≤ k := by exact_mod_cast hnk
    have p := i1.trans i2
    refine ⟨p, ?_⟩
    have : 2 * w * J w (k + 1) ≤ w * (J w k + J w (k + 2)) := by
      rw [← r]; exact mul_le_mul_of_nonneg_right (by linarith) p.le
    have h2 : 2 * J w (k + 1) ≤ J w k + J w (k + 2) := by
      by_contra! h
      have := mul_lt_mul_of_pos_left h hw
      linarith
    have i2' : J w (k + 2) < J w (k + 1) := i2
    linarith

theorem J_pos {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 2 * w ≤ n) : 0 < J w n := by
  obtain ⟨h1, h2⟩ := decreasing hw (n := n) (by linarith)
  exact h1.trans h2

/-- The combination of three orders which Euler's sum contains. -/
noncomputable def D (w : ℝ) (n : ℕ) : ℝ := J w n - 2 * J w (n + 4) + J w (n + 8)

theorem convex {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 2 * w ≤ n + 1) :
    2 * J w (n + 1) ≤ J w n + J w (n + 2) := by
  have r := recurrence w n
  have p := (decreasing hw hn).1
  by_contra! h
  have h1 := mul_lt_mul_of_pos_left h hw
  have h2 := mul_le_mul_of_nonneg_right hn p.le
  linarith

/-- The combination is positive while the argument is smaller than the order. -/
theorem D_pos {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 2 * w ≤ n + 1) : 0 < D w n := by
  have c (k : ℕ) : 2 * J w (n + k + 1) ≤ J w (n + k) + J w (n + k + 2) :=
    convex hw (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have r := recurrence w (n + 1)
  have p := (decreasing hw (n := n + 1) (by push_cast; linarith)).1
  have s : 2 * J w (n + 2) < J w (n + 1) + J w (n + 3) := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left h hw.le
    have h2 := mul_lt_mul_of_pos_right (show 2 * w < (n : ℝ) + 1 + 1 by linarith) p
    push_cast at r
    simp only [add_assoc] at *
    norm_num at *
    linarith
  have c0 := c 0; have c2 := c 2; have c3 := c 3; have c4 := c 4; have c5 := c 5; have c6 := c 6
  simp only [add_assoc, D] at *
  norm_num at *
  linarith

/-! ### The generating function -/

/-- The function of a whole order, positive or negative. -/
noncomputable def A (w : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then J w n.natAbs else (-1) ^ n.natAbs * J w n.natAbs

theorem A_even (w : ℝ) {n : ℤ} (h : Even n) : A w n = J w n.natAbs := by
  rw [A, (Int.natAbs_even.2 h).neg_one_pow, one_mul, ite_self]

/-- A pair of whole numbers is given by their difference and the smaller of the two. -/
def pairs : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.1.toNat + p.2, (-p.1).toNat + p.2)
  invFun q := ((q.1 : ℤ) - q.2, min q.1 q.2)
  left_inv p := by
    ext
    · simp only; lia
    · simp only; lia
  right_inv q := by
    ext
    · simp only; lia
    · simp only; lia

/-- The generating function. -/
theorem generating (w : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ => (A w n : ℂ) * z ^ n) (Complex.exp (w * (z - z⁻¹))) := by
  have ex (u : ℂ) : HasSum (fun n : ℕ => u ^ n / n.factorial) (Complex.exp u) := by
    have := NormedSpace.expSeries_div_hasSum_exp u
    rwa [← Complex.exp_eq_exp_ℂ] at this
  have nm (u : ℂ) : Summable fun n : ℕ => ‖u ^ n / (n.factorial : ℂ)‖ :=
    NormedSpace.norm_expSeries_div_summable u
  have h := (ex (w * z)).mul (ex (-w * z⁻¹)) (summable_mul_of_summable_norm (nm _) (nm _))
  rw [← Complex.exp_add, show (w * z + -w * z⁻¹ : ℂ) = w * (z - z⁻¹) by ring,
    ← pairs.hasSum_iff] at h
  refine h.prod_fiberwise fun n => ?_
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · have := ((Complex.hasSum_ofReal.2 (hasSum_J w m)).mul_right (z ^ m))
    have e : A w (m : ℤ) = J w m := by simp [A]
    rw [e, zpow_natCast]
    refine this.congr_fun fun j => ?_
    simp only [pairs, Equiv.coe_fn_mk, Function.comp_apply, Int.toNat_natCast,
      Int.toNat_neg_natCast, zero_add, term]
    push_cast
    rw [mul_pow, mul_pow, pow_add z, inv_pow, neg_pow (w : ℂ) j]
    have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h2 : ((m + j).factorial : ℂ) ≠ 0 := by exact_mod_cast (m + j).factorial_ne_zero
    field_simp
    ring
  · have := ((Complex.hasSum_ofReal.2 (hasSum_J w m)).mul_left ((-1 : ℂ) ^ m)).mul_right
      (z ^ (-m : ℤ))
    have e : (A w (-(m : ℤ)) : ℂ) = (-1) ^ m * J w m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [A]
      · rw [A, ite_eq_right (by lia)]
        simp
    rw [e]
    refine this.congr_fun fun j => ?_
    simp only [pairs, Equiv.coe_fn_mk, Function.comp_apply, Int.toNat_natCast,
      Int.toNat_neg_natCast, neg_neg, zero_add, term, zpow_neg, zpow_natCast]
    push_cast
    rw [mul_pow, mul_pow, inv_pow, pow_add z, neg_pow (w : ℂ) (m + j), pow_add (-1 : ℂ)]
    have h1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h2 : ((m + j).factorial : ℂ) ≠ 0 := by exact_mod_cast (m + j).factorial_ne_zero
    field_simp
    ring

/-! ### Euler's sum -/

theorem roots_sum {N : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ N) (n : ℤ) :
    ∑ k ∈ range N, (ζ ^ n) ^ k = if (N : ℤ) ∣ n then (N : ℂ) else 0 := by
  split_ifs with hd
  · simp [(h.zpow_eq_one_iff_dvd n).2 hd]
  · have h1 : ζ ^ n ≠ 1 := fun e => hd ((h.zpow_eq_one_iff_dvd n).1 e)
    have h2 : (ζ ^ n) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

/-- The orders in an arithmetic progression are picked out by a sum over the roots of unity. -/
theorem picked (w : ℝ) {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : IsPrimitiveRoot ζ N) (r : ℤ) :
    HasSum (fun l : ℤ => (N : ℂ) * A w (N * l - r))
      (∑ k ∈ range N, (ζ ^ r) ^ k * Complex.exp (w * (ζ ^ k - (ζ ^ k)⁻¹))) := by
  have z0 : ζ ≠ 0 := h.ne_zero hN
  have h1 : HasSum (fun n : ℤ => ∑ k ∈ range N, (ζ ^ r) ^ k * (A w n * (ζ ^ k) ^ n))
      (∑ k ∈ range N, (ζ ^ r) ^ k * Complex.exp (w * (ζ ^ k - (ζ ^ k)⁻¹))) :=
    hasSum_sum fun k _ => (generating w (pow_ne_zero k z0)).mul_left _
  have h2 (n : ℤ) : ∑ k ∈ range N, (ζ ^ r) ^ k * (A w n * (ζ ^ k) ^ n) =
      A w n * if (N : ℤ) ∣ n + r then (N : ℂ) else 0 := by
    rw [← roots_sum h, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have : (ζ ^ k) ^ n = (ζ ^ n) ^ k := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [this, zpow_add₀ z0, mul_pow]
    ring
  simp only [h2] at h1
  have hi : Function.Injective fun l : ℤ => (N : ℤ) * l - r := fun a b e => by
    have : (N : ℤ) * a = N * b := by simpa using e
    exact mul_left_cancel₀ (by exact_mod_cast hN) this
  rw [← hi.hasSum_iff] at h1
  · refine h1.congr_fun fun l => ?_
    simp [mul_comm]
  · intro n hn
    rw [ite_eq_right, mul_zero]
    rintro ⟨l, hl⟩
    exact hn ⟨l, by simp only; lia⟩

/-- **p. 98, § 47**: the sum which Euler puts equal to nought, with `λ` particles less one, for the
time `m f : √(g/2)`. -/
noncomputable def S (L : ℕ) (m : ℝ) : ℝ :=
  ∑ k ∈ Ico 1 L, (-1) ^ (k + 1) * sin (k * π / L) ^ 2 * cos (2 * L * m * sin (k * π / (2 * L)))

/-- One term, without the sign. -/
noncomputable def g (L : ℕ) (m : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k * sin (k * π / L) ^ 2 * cos (2 * L * m * sin (k * π / (2 * L)))

theorem sum_g {L : ℕ} (hL : 0 < L) (m : ℝ) : ∑ k ∈ range (4 * L), g L m k = -(4 * S L m) := by
  have l0 : (L : ℝ) ≠ 0 := by positivity
  have p1 (k : ℕ) : g L m (2 * L + k) = g L m k := by
    rw [g, g]
    push_cast
    rw [show (2 * L + k) * π / L = k * π / L + 2 * π by field_simp; ring,
      show (2 * L + k) * π / (2 * L) = k * π / (2 * L) + π by field_simp; ring, sin_add_two_pi,
      sin_add_pi, mul_neg, cos_neg, pow_add, pow_mul]
    norm_num
  have p2 (k : ℕ) (hk : k ≤ 2 * L) : g L m (2 * L - k) = g L m k := by
    rw [g, g, Nat.cast_sub hk]
    push_cast
    rw [show (2 * L - k) * π / L = 2 * π - k * π / L by field_simp,
      show (2 * L - k) * π / (2 * L) = π - k * π / (2 * L) by field_simp, sin_two_pi_sub,
      sin_pi_sub, neg_sq]
    congr 2
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k)]
    congr 1
    lia
  have g0 : g L m 0 = 0 := by simp [g]
  have gL : g L m L = 0 := by
    rw [g, mul_div_assoc, mul_div_cancel₀ _ l0]
    simp
  have h1 : ∑ k ∈ range L, g L m (L + k) = ∑ k ∈ range L, g L m k := by
    have a : ∑ k ∈ range L, g L m (L + k) = ∑ k ∈ range L, g L m (k + 1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [← p2 (k + 1) (by lia)]
      congr 1
      lia
    have b := sum_range_succ (g L m) L
    rw [sum_range_succ', g0, gL] at b
    linarith
  have h2 : ∑ k ∈ range L, g L m k = -S L m := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hL, g0, S, ← sum_neg_distrib, zero_add]
    refine sum_congr rfl fun k _ => ?_
    rw [g, pow_succ]
    ring
  rw [show 4 * L = 2 * L + 2 * L by ring, sum_range_add]
  simp only [p1]
  rw [show 2 * L = L + L by ring, sum_range_add, h1, h2]
  ring

/-- Euler's sum in Bessel functions: only the orders `2λ`, `6λ`, `10λ`, … and those four units off
occur. -/
theorem hasSum_S {L : ℕ} (hL : 2 ≤ L) (m : ℝ) :
    HasSum (fun l : ℕ => D (L * m) (4 * L * l + (2 * L - 4))) (2 / L * S L m) := by
  have l0 : (L : ℝ) ≠ 0 := by positivity
  have lc : (L : ℂ) ≠ 0 := by exact_mod_cast l0
  have hN : 4 * L ≠ 0 := by lia
  have hp := Complex.isPrimitiveRoot_exp (4 * L) hN
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Complex.exp (2 * π * Complex.I / (4 * L : ℕ)) := ⟨_, rfl⟩
  rw [← hζ] at hp
  have zk (k : ℕ) : ζ ^ k = Complex.exp ((k * π / (2 * L) : ℝ) * Complex.I) := by
    rw [hζ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
    ring
  have zr (k : ℕ) (r : ℤ) :
      (ζ ^ r) ^ k = Complex.exp ((r * (k * π / (2 * L)) : ℝ) * Complex.I) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zk, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    ring
  have h := ((picked (L * m) hN hp (-2 * L + 4)).sub
    ((picked (L * m) hN hp (-2 * L)).mul_left 2)).add (picked (L * m) hN hp (-2 * L - 4))
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib] at h
  have hr := Complex.hasSum_re h
  rw [Complex.re_sum] at hr
  have e : ∑ k ∈ range (4 * L), ((ζ ^ (-2 * L + 4 : ℤ)) ^ k *
        Complex.exp ((L * m : ℝ) * (ζ ^ k - (ζ ^ k)⁻¹)) -
      2 * ((ζ ^ (-2 * L : ℤ)) ^ k * Complex.exp ((L * m : ℝ) * (ζ ^ k - (ζ ^ k)⁻¹))) +
      (ζ ^ (-2 * L - 4 : ℤ)) ^ k * Complex.exp ((L * m : ℝ) * (ζ ^ k - (ζ ^ k)⁻¹))).re =
      16 * S L m := by
    have := sum_g (show 0 < L by lia) m
    rw [show 16 * S L m = -4 * -(4 * S L m) by ring, ← this, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = k * π / (2 * L) := ⟨_, rfl⟩
    have e1 : Complex.exp ((L * m : ℝ) * (ζ ^ k - (ζ ^ k)⁻¹)) =
        Complex.exp ((2 * L * m * sin θ : ℝ) * Complex.I) := by
      rw [zk, ← hθ, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I,
        Complex.exp_mul_I]
      congr 1
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    have c (r : ℤ) : (ζ ^ (-2 * L + r : ℤ)) ^ k =
        ((-1 : ℝ) ^ k : ℝ) * Complex.exp ((r * θ : ℝ) * Complex.I) := by
      rw [zr, ← hθ]
      have : (((-2 * L + r : ℤ) : ℝ) * θ : ℝ) = r * θ - k * π := by
        rw [hθ]; push_cast; field_simp; ring
      rw [this, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_sub_nat_mul_pi, sin_sub_nat_mul_pi]
      push_cast
      ring
    have c4 := c 4
    have c0 := c 0
    have cm := c (-4)
    rw [add_zero, Int.cast_zero, zero_mul] at c0
    rw [← sub_eq_add_neg] at cm
    rw [e1, c4, c0, cm, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have d : sin (k * π / L) = sin (2 * θ) := by
      congr 1; rw [hθ]; field_simp
    have d2 : cos (4 * θ) = 1 - 2 * sin (2 * θ) ^ 2 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, cos_two_mul, ← cos_sq_add_sin_sq (2 * θ)]
      linarith [cos_sq_add_sin_sq (2 * θ)]
    rw [g, ← hθ, d]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    push_cast
    rw [show (-4 : ℝ) * θ = -(4 * θ) by ring, cos_neg, sin_neg, cos_zero, sin_zero, d2]
    ring
  rw [e] at hr
  have h3 := (HasSum.nat_add_neg_add_one hr).mul_left (1 / (8 * L : ℝ))
  rw [show 1 / (8 * L : ℝ) * (16 * S L m) = 2 / L * S L m by field_simp; ring] at h3
  refine h3.congr_fun fun l => ?_
  have a (n : ℤ) (q : ℕ) (hn : Even n) (hq : n.natAbs = q) :
      (((4 * L : ℕ) : ℂ) * (A (L * m) n : ℂ)).re = 4 * L * J (L * m) q := by
    rw [A_even _ hn, hq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    push_cast
    ring
  have ev (n : ℤ) (h : ∃ r, n = 2 * r) : Even n := (even_iff_exists_two_mul).2 h
  have two (z : ℂ) : (2 * z).re = 2 * z.re := by simp
  simp only [Complex.add_re, Complex.sub_re, two]
  rw [a _ (4 * L * l + (2 * L - 4)) (ev _ ⟨2 * L * l + L - 2, by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * l - (-2 * L + 4) : ℤ) =
        ((4 * L * l + (2 * L - 4) : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring]; rfl),
    a _ (4 * L * l + (2 * L - 4) + 4) (ev _ ⟨2 * L * l + L, by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * l - -2 * L : ℤ) = ((4 * L * l + (2 * L - 4) + 4 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring]; rfl),
    a _ (4 * L * l + (2 * L - 4) + 8) (ev _ ⟨2 * L * l + L + 2, by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * l - (-2 * L - 4) : ℤ) =
        ((4 * L * l + (2 * L - 4) + 8 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring]; rfl),
    a _ (4 * L * l + (2 * L - 4) + 8) (ev _ ⟨-(2 * L * l + L + 2), by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * -(l + 1) - (-2 * L + 4) : ℤ) =
        -((4 * L * l + (2 * L - 4) + 8 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring, Int.natAbs_neg]; rfl),
    a _ (4 * L * l + (2 * L - 4) + 4) (ev _ ⟨-(2 * L * l + L), by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * -(l + 1) - -2 * L : ℤ) =
        -((4 * L * l + (2 * L - 4) + 4 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring, Int.natAbs_neg]; rfl),
    a _ (4 * L * l + (2 * L - 4)) (ev _ ⟨-(2 * L * l + L - 2), by push_cast; ring⟩)
      (by push_cast; rw [show (4 * L * -(l + 1) - (-2 * L - 4) : ℤ) =
        -((4 * L * l + (2 * L - 4) : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]; ring, Int.natAbs_neg]; rfl), D]
  field_simp
  ring

/-! ### The first root -/

/-- The sum is positive for all times up to `m = 1 − 3/(2λ)`: the pulse has not yet arrived. -/
@[euler "E136, 98"]
theorem S_pos {L : ℕ} (hL : 2 ≤ L) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1 - 3 / (2 * L)) : 0 < S L m := by
  have l0 : (0 : ℝ) < L := by positivity
  have h2 : 2 * (L * m) ≤ 2 * L - 3 := by
    have := mul_le_mul_of_nonneg_left h1 l0.le
    have e : (L : ℝ) * (1 - 3 / (2 * L)) = L - 3 / 2 := by field_simp
    linarith
  have hp (l : ℕ) : 0 < D (L * m) (4 * L * l + (2 * L - 4)) := by
    refine D_pos (by positivity) ?_
    push_cast [Nat.cast_sub (show 4 ≤ 2 * L by lia)]
    have : (0 : ℝ) ≤ 4 * L * l := by positivity
    linarith
  have h := hasSum_S hL m
  have := h.summable.tsum_pos (fun l => (hp l).le) 0 (hp 0)
  rw [h.tsum_eq] at this
  exact (mul_pos_iff_of_pos_left (by positivity)).1 this

/-- At the argument `2λ` the functions of an order above `4λ` fall to a third at each step. -/
theorem J_third {L : ℕ} (hL : 0 < L) (j : ℕ) : J L (4 * L + j) ≤ J L (2 * L) * (1 / 3) ^ j := by
  have l0 : (0 : ℝ) < L := by positivity
  induction j with
  | zero =>
    have mono : ∀ i : ℕ, J L (2 * L + i) ≤ J L (2 * L) := fun i => by
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        refine le_trans (decreasing l0 (n := 2 * L + i) ?_).2.le ih
        push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have := mono (2 * L)
    rw [show 2 * L + 2 * L = 4 * L by ring] at this
    simpa using this
  | succ j ih =>
    have r := recurrence L (4 * L + j)
    have p := decreasing l0 (n := 4 * L + j + 1)
      (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have q := p.1.trans p.2
    have h1 : 4 * L * J L (4 * L + j + 1) ≤ L * (J L (4 * L + j) + J L (4 * L + j + 2)) := by
      rw [← r]
      refine mul_le_mul_of_nonneg_right ?_ q.le
      push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h2 : 4 * J L (4 * L + j + 1) ≤ J L (4 * L + j) + J L (4 * L + j + 2) := by
      refine le_of_mul_le_mul_left ?_ l0
      linarith
    have p2 : J L (4 * L + j + 2) < J L (4 * L + j + 1) := p.2
    rw [pow_succ, show 4 * L + (j + 1) = 4 * L + j + 1 by ring]
    linarith

/-- The first term of the series at `m = 1`. -/
theorem D_neg {L : ℕ} (hL : 10 ≤ L) :
    D L (2 * L - 4) ≤ -(50 * (1 / (L : ℝ)) ^ 2) * J L (2 * L) := by
  have l0 : (0 : ℝ) < L := by positivity
  obtain ⟨n, hn⟩ : ∃ n, 2 * L = n + 4 := ⟨2 * L - 4, by lia⟩
  have hn' : (n : ℝ) = 2 * L - 4 := by
    have : ((2 * L : ℕ) : ℝ) = (n + 4 : ℕ) := by rw [hn]
    push_cast at this; linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / L := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 / 10 := by
    rw [he]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL)
  have r (k : ℕ) : J L (n + k) + J L (n + k + 2) = (2 + (k - 3) * e) * J L (n + k + 1) := by
    have := recurrence L (n + k)
    push_cast at this
    rw [hn'] at this
    rw [he]
    field_simp
    linarith
  have a := decreasing l0 (n := n + 6) (by push_cast; linarith)
  have p := J_pos l0 (n := n + 4) (by push_cast; linarith)
  rw [hn, Nat.add_sub_cancel, ← he, D]
  have r0 := r 0; have r1 := r 1; have r2 := r 2; have r3 := r 3
  have r4 := r 4; have r5 := r 5; have r6 := r 6
  simp only [add_assoc] at *
  norm_num at *
  obtain ⟨u, hu⟩ : ∃ u, u = J L (n + 4) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = J L (n + 4) - J L (n + 5) := ⟨_, rfl⟩
  have b5 : J L (n + 5) = u - d := by rw [hu, hd]; ring
  have b6 : J L (n + 6) = (2 + e) * (u - d) - u := by rw [← b5, hu]; linarith
  have b7 : J L (n + 7) = (2 + 2 * e) * ((2 + e) * (u - d) - u) - (u - d) := by
    rw [← b6, ← b5]; linarith
  have b8 : J L (n + 8) = (2 + 3 * e) * ((2 + 2 * e) * ((2 + e) * (u - d) - u) - (u - d)) -
      ((2 + e) * (u - d) - u) := by rw [← b7, ← b6]; linarith
  have b3 : J L (n + 3) = 2 * u - (u - d) := by rw [← b5, hu]; linarith
  have b2 : J L (n + 2) = (2 - e) * (2 * u - (u - d)) - u := by rw [← b3, hu]; linarith
  have b1 : J L (n + 1) = (2 - 2 * e) * ((2 - e) * (2 * u - (u - d)) - u) -
      (2 * u - (u - d)) := by rw [← b2, ← b3]; linarith
  have b0 : J L n = (2 - 3 * e) * ((2 - 2 * e) * ((2 - e) * (2 * u - (u - d)) - u) -
      (2 * u - (u - d))) - ((2 - e) * (2 * u - (u - d)) - u) := by rw [← b1, ← b2]; linarith
  have lo : u * (2 * e ^ 2 + 3 * e) ≤ d * (2 * e ^ 2 + 5 * e + 1) := by
    have := a.2
    rw [b6, b7] at this
    linarith
  rw [← hu] at p ⊢
  have lo2 : u * (21 / 10 * e) ≤ d := by
    have hc : 21 / 10 * e * (2 * e ^ 2 + 5 * e + 1) ≤ 2 * e ^ 2 + 3 * e := by
      nlinarith [mul_pos e0 e0, mul_nonneg (mul_pos e0 e0).le (sub_nonneg.2 e1)]
    have := (mul_le_mul_of_nonneg_left hc p.le).trans lo
    refine le_of_mul_le_mul_right ?_ (show 0 < 2 * e ^ 2 + 5 * e + 1 by positivity)
    linarith
  have key : J L n - 2 * u + J L (n + 8) = 32 * u * e ^ 2 - d * (12 * e ^ 3 + 40 * e) := by
    rw [b0, b8]; ring
  rw [key]
  have := mul_le_mul_of_nonneg_right lo2 (show 0 ≤ 12 * e ^ 3 + 40 * e by positivity)
  have q : 0 ≤ u * e ^ 4 := by positivity
  have q2 : 0 ≤ u * e ^ 2 := by positivity
  linarith

/-- At `m = 1` the sum is negative: the pulse has arrived. -/
@[euler "E136, 98"]
theorem S_neg {L : ℕ} (hL : 10 ≤ L) : S L 1 < 0 := by
  have l0 : (0 : ℝ) < L := by positivity
  have h := hasSum_S (show 2 ≤ L by lia) 1
  rw [mul_one, ← hasSum_nat_add_iff' 1, sum_range_one, mul_zero, zero_add] at h
  have p := J_pos l0 (n := 2 * L) (by push_cast; exact le_rfl)
  have b (l : ℕ) : D L (4 * L * (l + 1) + (2 * L - 4)) ≤
      2 * J L (2 * L) * (1 / 3) ^ L * (1 / 3) ^ l := by
    have hl : l ≤ 4 * L * l := Nat.le_mul_of_pos_left l (by lia)
    have a1 := J_third (show 0 < L by lia) (4 * L * l + (2 * L - 4))
    have a2 := J_third (show 0 < L by lia) (4 * L * l + (2 * L - 4) + 8)
    have c1 : (1 / 3 : ℝ) ^ (4 * L * l + (2 * L - 4)) ≤ (1 / 3) ^ (L + l) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
    have c2 : (1 / 3 : ℝ) ^ (4 * L * l + (2 * L - 4) + 8) ≤ (1 / 3) ^ (L + l) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by lia)
    have d1 := mul_le_mul_of_nonneg_left c1 p.le
    have d2 := mul_le_mul_of_nonneg_left c2 p.le
    have q := J_pos l0 (n := 4 * L * (l + 1) + (2 * L - 4) + 4) (by
      have : (0 : ℝ) ≤ (4 * L * l + (2 * L - 4) + 4 + 2 * L : ℕ) := by positivity
      have e : 4 * L * (l + 1) + (2 * L - 4) + 4 =
          2 * L + (4 * L * l + (2 * L - 4) + 4 + 2 * L) := by
        ring
      rw [e, Nat.cast_add]
      push_cast at this ⊢
      linarith)
    rw [D, show 4 * L * (l + 1) + (2 * L - 4) = 4 * L + (4 * L * l + (2 * L - 4)) by ring] at *
    rw [show 4 * L + (4 * L * l + (2 * L - 4)) + 8 = 4 * L + (4 * L * l + (2 * L - 4) + 8) by ring]
    rw [pow_add _ L l] at d1 d2
    linarith
  have hg := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (2 * J L (2 * L) * (1 / 3) ^ L)
  have t := hasSum_le b h hg
  have n := D_neg hL
  have k : (L : ℝ) ^ 2 * (1 / 3) ^ L ≤ 1 := by
    have : ∀ n : ℕ, n ^ 2 ≤ 3 ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rcases n with _ | _ | n
        · norm_num
        · norm_num
        · rw [pow_succ 3]
          have h9 : (n + 1 + 1 + 1) ^ 2 ≤ (n + 1 + 1) ^ 2 * 3 := by
            have : 0 ≤ n ^ 2 := Nat.zero_le _
            ring_nf
            lia
          exact h9.trans (Nat.mul_le_mul_right 3 ih)
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast this L
  have k2 : (1 / 3 : ℝ) ^ L ≤ (1 / (L : ℝ)) ^ 2 := by
    rw [one_div_pow (L : ℝ), le_div_iff₀ (by positivity)]
    linarith
  have k3 := mul_le_mul_of_nonneg_left k2 p.le
  have k4 : 0 < J L (2 * L) * (1 / (L : ℝ)) ^ 2 := by positivity
  norm_num at t
  by_contra! hS
  have : 0 ≤ 2 / (L : ℝ) * S L 1 := by positivity
  norm_num at *
  linarith

/-- The times, as multiples of `f : √(g/2)`, at which Euler's sum is nought. -/
def roots (L : ℕ) : Set ℝ := {m | 0 < m ∧ S L m = 0}

/-- Euler's number `m`, the first of them. -/
noncomputable def first (L : ℕ) : ℝ := sInf (roots L)

theorem continuous_S (L : ℕ) : Continuous (S L) := by unfold S; fun_prop

/-- For ten intervals or more there is a first root, and it lies between `1 − 3/(2λ)` and `1`. -/
@[euler "E136, 103"]
theorem first_root {L : ℕ} (hL : 10 ≤ L) :
    IsLeast (roots L) (first L) ∧ 1 - 3 / (2 * L) < first L ∧ first L < 1 := by
  have l0 : (10 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - 3 / (2 * L) := ⟨_, rfl⟩
  have c0 : 0 < c := by
    rw [hc, sub_pos, div_lt_one (by positivity)]; linarith
  have c1 : c ≤ 1 := by rw [hc]; linarith [show 0 ≤ 3 / (2 * (L : ℝ)) by positivity]
  have lb : ∀ m ∈ roots L, c < m := fun m hm => by
    by_contra! h
    exact (S_pos (by lia) hm.1 (h.trans_eq hc)).ne' hm.2
  have e : roots L = Set.Ici c ∩ S L ⁻¹' {0} := by
    ext m
    exact ⟨fun h => ⟨(lb m h).le, h.2⟩, fun h => ⟨c0.trans_le h.1, h.2⟩⟩
  have cl : IsClosed (roots L) := by
    rw [e]; exact isClosed_Ici.inter (isClosed_singleton.preimage (continuous_S L))
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' c1 (continuous_S L).continuousOn
    ⟨(S_neg hL).le, (S_pos (by lia) c0 hc.le).le⟩
  have hxr : x ∈ roots L := ⟨c0.trans_le hx.1, hx0⟩
  have hb : BddBelow (roots L) := ⟨c, fun m hm => (lb m hm).le⟩
  have hm : first L ∈ roots L := cl.csInf_mem ⟨x, hxr⟩ hb
  have x1 : x < 1 := lt_of_le_of_ne hx.2 fun h => (S_neg hL).ne (h ▸ hx0)
  rw [← hc]
  exact ⟨⟨hm, fun m h => csInf_le hb h⟩, lb _ hm, (csInf_le hb hxr).trans_lt x1⟩

/-- **p. 103, § 56**: with the number of particles `m` tends to `1`, not to `0,8504`. -/
@[euler "E136, 103"]
theorem page_103 : Tendsto first atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℕ => 1 - 3 / 2 / (L : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (3 / 2)).const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 10] with L hL
    rw [div_div]
    exact (first_root hL).2.1.le
  · filter_upwards [eventually_ge_atTop 10] with L hL
    exact (first_root hL).2.2.le

/-- The value `m = 5√14/22 = 0,8504`, which Euler draws from the observed velocity of sound, is
passed for good from `λ = 11` on. -/
@[euler "E136, 103"]
theorem passed {L : ℕ} (hL : 11 ≤ L) : 5 * √14 / 22 < first L := by
  have h := (first_root (show 10 ≤ L by lia)).2.1
  have l0 : (11 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : 3 / (2 * (L : ℝ)) ≤ 3 / 22 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith)
  have h2 : √14 < 3.75 := by rw [sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- **p. 102, § 54**: for `λ = 2` Euler's root `m = ϱ/(2√2)`, with `ϱ = π/2`, is right. -/
@[euler "E136, 102"]
theorem page_102_two : IsLeast (roots 2) (π / 2 / (2 * √2)) := by
  have s2 : (0 : ℝ) < √2 := by positivity
  have e (m : ℝ) : S 2 m = cos (2 * √2 * m) := by
    have : S 2 m = sin (π / 2) ^ 2 * cos (2 * 2 * m * sin (π / 4)) := by
      rw [S, show Ico 1 2 = {1} by rfl, sum_singleton]
      norm_num
    rw [this, sin_pi_div_two, sin_pi_div_four]
    ring_nf
  constructor
  · refine ⟨by positivity, ?_⟩
    rw [e, mul_div_cancel₀ _ (by positivity), cos_pi_div_two]
  · rintro m ⟨m0, hm⟩
    rw [e] at hm
    rw [div_le_iff₀ (by positivity)]
    by_contra! h
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' hm
    · have : 0 < 2 * √2 * m := by positivity
      linarith [pi_pos]
    · linarith

/-- **p. 102, § 54**: for `λ = 3` his root `m = 4ϱ/(3(1 + √3))` is right too. -/
@[euler "E136, 102"]
theorem page_102_three : IsLeast (roots 3) (4 * (π / 2) / (3 * (1 + √3))) := by
  have s1 : 1 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have e (m : ℝ) : S 3 m =
      3 / 2 * (sin (3 * (1 + √3) * m / 2) * sin (3 * (√3 - 1) * m / 2)) := by
    have : S 3 m = sin (π / 3) ^ 2 * cos (6 * m * sin (π / 6)) -
        sin (π - π / 3) ^ 2 * cos (6 * m * sin (π / 3)) := by
      rw [S, show Ico 1 3 = {1, 2} by rfl, sum_pair (by norm_num),
        show ((2 : ℕ) : ℝ) * π / (3 : ℕ) = π - π / 3 by push_cast; ring,
        show ((2 : ℕ) : ℝ) * π / (2 * (3 : ℕ)) = π / 3 by push_cast; ring,
        show ((1 : ℕ) : ℝ) * π / (3 : ℕ) = π / 3 by push_cast; ring,
        show ((1 : ℕ) : ℝ) * π / (2 * (3 : ℕ)) = π / 6 by push_cast; ring,
        show 2 * ((3 : ℕ) : ℝ) * m = 6 * m by push_cast; ring]
      ring
    have h3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    rw [this, sin_pi_sub, sin_pi_div_three, sin_pi_div_six, h3,
      show 6 * m * (1 / 2) = 3 * (1 + √3) * m / 2 - 3 * (√3 - 1) * m / 2 by ring,
      show 6 * m * (√3 / 2) = 3 * (1 + √3) * m / 2 + 3 * (√3 - 1) * m / 2 by ring, cos_add, cos_sub]
    ring
  constructor
  · refine ⟨by positivity, ?_⟩
    rw [e, show 3 * (1 + √3) * (4 * (π / 2) / (3 * (1 + √3))) / 2 = π by field_simp; norm_num,
      sin_pi]
    ring
  · rintro m ⟨m0, hm⟩
    rw [e] at hm
    rw [div_le_iff₀ (by positivity)]
    by_contra! h
    have a : 0 < 3 * (1 + √3) * m / 2 := by positivity
    have b : 0 < 3 * (√3 - 1) * m / 2 := by
      have := sub_pos.2 s1
      positivity
    have p := sin_pos_of_pos_of_lt_pi a (by linarith)
    have q := sin_pos_of_pos_of_lt_pi b (by linarith)
    have := mul_pos p q
    linarith

end Euler.E136
