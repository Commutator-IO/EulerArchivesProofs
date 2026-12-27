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
# Euler, E788: the lowest point of the curve of factorials (p. 283)

Leonhard Euler and Christian Goldbach, letters, in P. H. Fuss (ed.), « Correspondance mathématique
et physique de quelques célèbres géomètres du XVIIIème siècle » 1 (1843), p. 283.

**What the page states.** The curve `y = 1·2·3 … x`, which is `Γ(1 + x)`, has a smallest ordinate
between the abscissas 0 and 1. Putting `dy = 0`, Euler finds « very nearly » `x = 0,46096`, or
`x = 6/13`.

**What this file proves.** The smallest ordinate is at an `x` between `0,4616` and `0,4617`
(`exists_minimum`, `minimum`). Neither `0,46096` nor `6/13 = 0,46153…` is there (`page_283`).

**The proof.** The slope of `log Γ` is bounded by `log y - 1/(2y)` from above and by
`log y - 1/(2y) - 1/(8yy)` from below (`slope_le`, `le_slope`), at `y = x + 128`; 127 steps bring
this back to `x + 1`.

**Limits.** The minimum is taken over `x > -1`. The page says « proxime », so the fault is in the
last three figures printed and not in the claim. They may be the copyist's or the printer's.
-/

namespace Euler.E788Minimum

open Real Set Filter Topology

/-- The logarithm of the ordinate, as a function of `z = 1 + x`. -/
noncomputable def g (z : ℝ) : ℝ := log (Gamma z)

theorem differentiableAt_g {z : ℝ} (hz : 0 < z) : DifferentiableAt ℝ g z :=
  (differentiableAt_Gamma fun m => by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith).log
    (Gamma_pos_of_pos hz).ne'

theorem convexOn_g : ConvexOn ℝ (Ioi 0) g := convexOn_log_Gamma

theorem g_add_one {z : ℝ} (hz : 0 < z) : g (z + 1) = g z + log z := by
  rw [g, Gamma_add_one hz.ne', log_mul hz.ne' (Gamma_pos_of_pos hz).ne', add_comm, g]

/-- One step of the slope. -/
theorem deriv_add_one {z : ℝ} (hz : 0 < z) : deriv g (z + 1) = deriv g z + 1 / z := by
  have h1 : HasDerivAt (fun w => g (w + 1)) (deriv g (z + 1)) z :=
    (differentiableAt_g (by linarith)).hasDerivAt.comp_add_const z 1
  have h2 : HasDerivAt (fun w => g w + log w) (deriv g z + 1 / z) z := by
    rw [one_div]
    exact (differentiableAt_g hz).hasDerivAt.add (hasDerivAt_log hz.ne')
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hz] with w hw using g_add_one hw

/-- `n` steps of the slope. -/
theorem deriv_add_nat {z : ℝ} (hz : 0 < z) (n : ℕ) :
    deriv g (z + n) = deriv g z + ∑ k ∈ Finset.range n, 1 / (z + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← deriv_add_one (by positivity)]
    push_cast
    rw [add_assoc]

theorem deriv_le_log {z : ℝ} (hz : 0 < z) : deriv g z ≤ log z := by
  have h := convexOn_g.deriv_le_slope (x := z) (y := z + 1) hz
    (show 0 < z + 1 by linarith) (by linarith) (differentiableAt_g hz)
  rwa [slope_def_field, g_add_one hz, add_sub_cancel_left, add_sub_cancel_left, div_one] at h

theorem log_le_deriv {z : ℝ} (hz : 0 < z) : log z ≤ deriv g (z + 1) := by
  have h := convexOn_g.slope_le_deriv (x := z) (y := z + 1) hz
    (show 0 < z + 1 by linarith) (by linarith) (differentiableAt_g (by linarith))
  rwa [slope_def_field, g_add_one hz, add_sub_cancel_left, add_sub_cancel_left, div_one] at h

/-- `log (1 + 1/y)` is at most the mean of `1/y` and `1/(y+1)`. -/
theorem log_step_le {y : ℝ} (hy : 0 < y) : log (y + 1) - log y ≤ (1 / y + 1 / (y + 1)) / 2 := by
  have h1 : 1 ≤ (y + 1) / y := by rw [le_div_iff₀ hy]; linarith
  rw [← log_div (by positivity) hy.ne']
  refine (self_le_sinh_iff.2 (log_nonneg h1)).trans_eq ?_
  rw [sinh_log (by positivity)]
  field_simp
  ring

/-- `log (1 + 1/y)` is at least `2/(2y+1)`. -/
theorem le_log_step {y : ℝ} (hy : 0 < y) : 2 / (2 * y + 1) ≤ log (y + 1) - log y := by
  rw [← log_div (by positivity) hy.ne']
  have h := le_log_one_add_of_nonneg (x := 1 / y) (by positivity)
  convert h using 1
  · field_simp
    ring
  · congr 1
    field_simp

theorem tendsto_step (y : ℝ) : Tendsto (fun n : ℕ => 1 / (y + n)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop)

/-- The slope is at most `log y - 1/(2y)`. -/
theorem slope_le {y : ℝ} (hy : 0 < y) : deriv g y ≤ log y - 1 / (2 * y) := by
  let d : ℝ → ℝ := fun y => deriv g y - log y + 1 / 2 * (1 / y)
  have hstep {y : ℝ} (hy : 0 < y) : d y ≤ d (y + 1) := by
    simp only [d, deriv_add_one hy]
    linarith [log_step_le hy]
  have hn (n : ℕ) : d y ≤ d (y + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ((hstep (by positivity)).trans_eq ?_)
      push_cast
      rw [add_assoc]
  have hle (n : ℕ) : d y ≤ 1 / 2 * (1 / (y + n)) := by
    refine (hn n).trans ?_
    have := deriv_le_log (z := y + n) (by positivity)
    simp only [d]
    linarith
  have h0 : d y ≤ 1 / 2 * 0 := ge_of_tendsto' ((tendsto_step y).const_mul _) hle
  have e : 1 / (2 * y) = 1 / 2 * (1 / y) := by field_simp
  simp only [d] at h0
  linarith

/-- The slope is at least `log y - 1/(2y) - 1/(8yy)`. -/
theorem le_slope {y : ℝ} (hy : 0 < y) :
    log y - 1 / (2 * y) - 1 / (8 * y ^ 2) ≤ deriv g y := by
  let d : ℝ → ℝ := fun y => deriv g y - log y + 1 / 2 * (1 / y) + 1 / (8 * y ^ 2)
  have hstep {y : ℝ} (hy : 0 < y) : d (y + 1) ≤ d y := by
    have h := le_log_step hy
    have e : 1 / y + 1 / 2 * (1 / (y + 1)) + 1 / (8 * (y + 1) ^ 2) ≤
        2 / (2 * y + 1) + 1 / 2 * (1 / y) + 1 / (8 * y ^ 2) := by
      rw [← sub_nonneg]
      have : 2 / (2 * y + 1) + 1 / 2 * (1 / y) + 1 / (8 * y ^ 2) -
          (1 / y + 1 / 2 * (1 / (y + 1)) + 1 / (8 * (y + 1) ^ 2)) =
          1 / (8 * y ^ 2 * (y + 1) ^ 2 * (2 * y + 1)) := by
        field_simp
        ring
      rw [this]
      positivity
    simp only [d, deriv_add_one hy]
    linarith
  have hn (n : ℕ) : d (y + n) ≤ d y := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans (le_of_eq ?_) ((hstep (y := y + n) (by positivity)).trans ih)
      push_cast
      rw [add_assoc]
  have hge (n : ℕ) : -(1 / (y + n)) ≤ d y := by
    refine le_trans ?_ (hn (n + 1))
    have hz : 0 < y + n := by positivity
    have h1 := log_le_deriv hz
    have h2 : log (y + n + 1) - log (y + n) ≤ 1 / (y + n) := by
      rw [← log_div (by positivity) hz.ne']
      refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      field_simp
      ring
    have h3 : 0 ≤ 1 / 2 * (1 / (y + n + 1)) + 1 / (8 * (y + n + 1) ^ 2) := by positivity
    simp only [d]
    push_cast
    rw [← add_assoc]
    linarith
  have h0 : -(0 : ℝ) ≤ d y := le_of_tendsto' (tendsto_step y).neg hge
  have e : 1 / (2 * y) = 1 / 2 * (1 / y) := by field_simp
  simp only [d] at h0
  linarith

/-- The sum of the 127 steps from `1 + a/10000`, within `127/10⁹`, by whole numbers. -/
theorem steps (a : ℕ) (ha : 0 < a) :
    ((∑ k ∈ Finset.range 127, 10 ^ 13 / (a + 10 ^ 4 * k) : ℕ) : ℝ) / 10 ^ 9 ≤
      ∑ k ∈ Finset.range 127, 1 / ((a : ℝ) / 10 ^ 4 + k) ∧
    ∑ k ∈ Finset.range 127, 1 / ((a : ℝ) / 10 ^ 4 + k) ≤
      ((∑ k ∈ Finset.range 127, (10 ^ 13 / (a + 10 ^ 4 * k) + 1) : ℕ) : ℝ) / 10 ^ 9 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have e (k : ℕ) : 1 / ((a : ℝ) / 10 ^ 4 + k) =
      ((10 ^ 13 : ℕ) : ℝ) / ((a + 10 ^ 4 * k : ℕ) : ℝ) / 10 ^ 9 := by
    push_cast
    field_simp
    ring
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  constructor <;> refine Finset.sum_le_sum fun k _ => ?_ <;> rw [e] <;> gcongr
  · exact Nat.cast_div_le
  · rw [div_le_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := 10 ^ 13) (b := a + 10 ^ 4 * k) (by positivity)
    have h2 : 10 ^ 13 ≤ (10 ^ 13 / (a + 10 ^ 4 * k) + 1) * (a + 10 ^ 4 * k) := by
      rw [add_mul, one_mul]; exact this.le
    exact_mod_cast h2

/-- The slope is negative at `x = 0,4616`. -/
theorem slope_neg : deriv g 1.4616 < 0 := by
  have h := deriv_add_nat (z := 1.4616) (by norm_num) 127
  have h1 := slope_le (y := 1.4616 + (127 : ℕ)) (by norm_num)
  have hs := (steps 14616 (by norm_num)).1
  rw [show ∑ k ∈ Finset.range 127, 10 ^ 13 / (14616 + 10 ^ 4 * k) = 4851763810 by decide +kernel,
    show ((14616 : ℕ) : ℝ) / 10 ^ 4 = 1.4616 by norm_num] at hs
  have hl : log (1.4616 + (127 : ℕ)) = 7 * log 2 + log (128.4616 / 128) := by
    rw [← log_rpow (by norm_num), ← log_mul (by positivity) (by norm_num)]
    norm_num
  have h2 := log_two_lt_d9
  have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < 128.4616 / 128 by norm_num)
  rw [hl] at h1
  norm_num at h h1 h2 h3 hs ⊢
  linarith

/-- The slope is positive at `x = 0,4617`. -/
theorem slope_pos : 0 < deriv g 1.4617 := by
  have h := deriv_add_nat (z := 1.4617) (by norm_num) 127
  have h1 := le_slope (y := 1.4617 + (127 : ℕ)) (by norm_num)
  have hs := (steps 14617 (by norm_num)).2
  rw [show ∑ k ∈ Finset.range 127, (10 ^ 13 / (14617 + 10 ^ 4 * k) + 1) = 4851667944 by
      decide +kernel,
    show ((14617 : ℕ) : ℝ) / 10 ^ 4 = 1.4617 by norm_num] at hs
  have hl : log (1.4617 + (127 : ℕ)) = 7 * log 2 + log (1 + 0.4617 / 128) := by
    rw [← log_rpow (by norm_num), ← log_mul (by positivity) (by norm_num)]
    norm_num
  have h2 := log_two_gt_d9
  have h3 := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 0.4617 / 128 by norm_num)
  rw [hl] at h1
  norm_num at h h1 h2 h3 hs ⊢
  linarith

/-- The slope increases. -/
theorem slope_mono {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) : deriv g y ≤ deriv g z := by
  rcases hyz.eq_or_lt with rfl | h
  · exact le_rfl
  have hz : 0 < z := hy.trans h
  exact (convexOn_g.deriv_le_slope hy hz h (differentiableAt_g hy)).trans
    (convexOn_g.slope_le_deriv hy hz h (differentiableAt_g hz))

/-- The slope vanishes where `Γ` is smallest. -/
theorem slope_zero {z : ℝ} (hz : 0 < z) (h : ∀ w > 0, Gamma z ≤ Gamma w) : deriv g z = 0 := by
  refine IsLocalMin.deriv_eq_zero ?_
  filter_upwards [lt_mem_nhds hz] with w hw
  exact log_le_log (Gamma_pos_of_pos hz) (h w hw)

/-- **p. 283**: wherever the smallest ordinate is, its abscissa lies between `0,4616` and
`0,4617`. -/
theorem minimum {x₀ : ℝ} (h0 : -1 < x₀) (h : ∀ x > -1, Gamma (1 + x₀) ≤ Gamma (1 + x)) :
    0.4616 < x₀ ∧ x₀ < 0.4617 := by
  have hz : deriv g (1 + x₀) = 0 := slope_zero (by linarith) fun w hw => by
    have := h (w - 1) (by linarith)
    rwa [add_sub_cancel] at this
  constructor
  · by_contra hc
    have := slope_mono (y := 1 + x₀) (z := 1.4616) (by linarith) (by norm_num at hc ⊢; linarith)
    linarith [slope_neg]
  · by_contra hc
    have := slope_mono (y := 1.4617) (z := 1 + x₀) (by norm_num) (by norm_num at hc ⊢; linarith)
    linarith [slope_pos]

/-- **p. 283**: the ordinate `Γ(1 + x)` has a smallest value. -/
theorem exists_minimum : ∃ x₀ : ℝ, -1 < x₀ ∧ ∀ x > -1, Gamma (1 + x₀) ≤ Gamma (1 + x) := by
  have hc : ContinuousOn g (Icc 1.4616 1.4617) := fun z hz =>
    (differentiableAt_g (lt_of_lt_of_le (by norm_num) hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num)) hc
  have h0 : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  have hg (w : ℝ) (hw : 0 < w) : g z ≤ g w := by
    rcases lt_or_ge w 1.4616 with h1 | h1
    · refine (hzmin (left_mem_Icc.2 (by norm_num))).trans ?_
      have := convexOn_g.slope_le_deriv hw (show (0 : ℝ) < 1.4616 by norm_num) h1
        (differentiableAt_g (by norm_num))
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      nlinarith [slope_neg]
    · rcases le_or_gt w 1.4617 with h2 | h2
      · exact hzmin ⟨h1, h2⟩
      · refine (hzmin (right_mem_Icc.2 (by norm_num))).trans ?_
        have := convexOn_g.deriv_le_slope (show (0 : ℝ) < 1.4617 by norm_num) hw h2
          (differentiableAt_g (by norm_num))
        rw [slope_def_field, le_div_iff₀ (by linarith)] at this
        nlinarith [slope_pos]
  refine ⟨z - 1, by linarith, fun x hx => ?_⟩
  rw [add_sub_cancel]
  exact (log_le_log_iff (Gamma_pos_of_pos h0) (Gamma_pos_of_pos (by linarith))).1
    (hg (1 + x) (by linarith))

/-- **p. 283**: the ordinate is smallest neither at `x = 0,46096` nor at `x = 6/13`. -/
@[euler "E788, 283"]
theorem page_283 : ∃ x₀ : ℝ, 0.4616 < x₀ ∧ x₀ < 0.4617 ∧
    (∀ x > -1, Gamma (1 + x₀) ≤ Gamma (1 + x)) ∧
    ¬ (∀ x > -1, Gamma (1 + 0.46096) ≤ Gamma (1 + x)) ∧
    ¬ (∀ x > -1, Gamma (1 + 6 / 13) ≤ Gamma (1 + x)) := by
  obtain ⟨x₀, h0, h⟩ := exists_minimum
  refine ⟨x₀, (minimum h0 h).1, (minimum h0 h).2, h, fun h1 => ?_, fun h1 => ?_⟩
  · have := (minimum (by norm_num) h1).1
    norm_num at this
  · have := (minimum (by norm_num) h1).1
    norm_num at this

end Euler.E788Minimum
