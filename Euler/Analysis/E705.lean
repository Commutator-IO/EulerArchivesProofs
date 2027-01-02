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
# Euler, E74 and E705: arcs with rational tangents, for the computation of π

Leonhard Euler, « De variis modis circuli quadraturam numeris proxime exprimendi », Commentarii
academiae scientiarum Petropolitanae 9 (1737, printed 1744), pp. 222–236, and « Investigatio
quarundam serierum, quae ad rationem peripheriae circuli ad diametrum vero proxime definiendam
maxime sunt accommodatae », Nova Acta Academiae Scientiarum Imperialis Petropolitanae 11 (1798),
pp. 133–149.

**What the pages state.** E74 (§§ 9–14) writes `π/4` as a sum of arcs whose tangents are small
rational numbers, with a rule for splitting `A tang 1/p`. E705 transforms the series of the arc into
`A tang t = t/(1 + tt) · (1 + (2/3) u + (2·4)/(3·5) uu + ⋯)` with `u = tt/(1 + tt)`, so that
`t = 1/3`, `1/7` and `3/79` give `u = 1/10`, `2/100` and `144/100000`; and it has
`π = 20 A tang 1/7 + 8 A tang 3/79`.

**What this file proves.** The splittings and the rule of E74 (`splittings`, `split_rule`); the
transformed series, for every real `t` (`hasSum_arctan`); the values of `u` (`ratios`); the formula
for `π` (`pi_eq`); that the first five terms of the series for `3/79` make a decimal that stops at
the 26th place (`five_terms`); the figures of `π` that E705 prints (`eight_figures`,
`sixteen_figures`); and the 127 decimals that E74 copies from Lagny, all right but the 113th, `7`
for `8` (`figures_127`), computed from the formula of E705 and its series with the rest bounded
(`arctan_bounds`).

**Limits.** The figures that E705 prints are checked against Mathlib's bounds of `π`, not
recomputed from Euler's own terms. The proof of the series is not
his: the coefficients are the integrals of `(1 − ss)ᵏ` from `0` to `1`.
-/

namespace Euler.E705

open Real MeasureTheory intervalIntegral

/-- **E74, pp. 228–230**: the arcs of tangents `1/2` and `1/3`, twice `1/3` and `1/7`, four times
`1/5` less `1/239` make the eighth part of the circumference. -/
@[euler "E74, 228–230"]
theorem splittings : arctan 2⁻¹ + arctan 3⁻¹ = π / 4 ∧ 2 * arctan 3⁻¹ + arctan 7⁻¹ = π / 4 ∧
    4 * arctan 5⁻¹ - arctan 239⁻¹ = π / 4 :=
  ⟨arctan_inv_2_add_arctan_inv_3, two_mul_arctan_inv_3_add_arctan_inv_7,
    four_mul_arctan_inv_5_sub_arctan_inv_239⟩

/-- **E74, p. 229**: the rule for splitting `A tang 1/p`. -/
@[euler "E74, 229"]
theorem split_rule {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    arctan (1 / p) = arctan (1 / (p + q)) + arctan (q / (p ^ 2 + p * q + 1)) := by
  have h : 1 / (p + q) * (q / (p ^ 2 + p * q + 1)) < 1 := by
    rw [div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith [mul_nonneg hp.le hq, mul_pos hp hp, mul_nonneg (mul_nonneg hp.le hq) hp.le,
      mul_nonneg (mul_nonneg hp.le hq) hq, pow_pos hp 3]
  rw [arctan_add h]
  congr 1
  have h' : 1 - 1 / (p + q) * (q / (p ^ 2 + p * q + 1)) ≠ 0 := by linarith
  rw [eq_div_iff h']
  field_simp
  ring

/-- Euler's coefficients `1, 2/3, (2·4)/(3·5), …`. -/
noncomputable def c : ℕ → ℝ
  | 0 => 1
  | k + 1 => c k * ((2 * k + 2) / (2 * k + 3))

theorem integral_eq (k : ℕ) : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ k = c k := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * (1 - s ^ 2) ^ (k + 1))
        ((2 * k + 3) * (1 - s ^ 2) ^ (k + 1) - (2 * k + 2) * (1 - s ^ 2) ^ k) s := fun s _ ↦ by
      refine ((hasDerivAt_id s).mul (((hasDerivAt_pow 2 s).const_sub 1).pow (k + 1))).congr_deriv ?_
      simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel]
      push_cast
      ring
    have h := integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih] at h
    have h3 : (2 * k + 3 : ℝ) ≠ 0 := by positivity
    rw [c, mul_div_assoc', eq_div_iff h3]
    norm_num at h
    linear_combination h

/-- **E705, pp. 136–138**: the transformed series of the arc. -/
@[euler "E705, 136–138"]
theorem hasSum_arctan (t : ℝ) : HasSum
    (fun k : ℕ ↦ t / (1 + t ^ 2) * (c k * (t ^ 2 / (1 + t ^ 2)) ^ k)) (arctan t) := by
  set u := t ^ 2 / (1 + t ^ 2) with hu
  have ht : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one ht]; linarith
  have key : HasSum (fun k : ℕ ↦ ∫ s in (0 : ℝ)..1, u ^ k * (1 - s ^ 2) ^ k)
      (∫ s in (0 : ℝ)..1, (1 + t ^ 2) / (1 + (t * s) ^ 2)) := by
    refine hasSum_integral_of_dominated_convergence (fun k _ ↦ u ^ k)
      (fun k ↦ (by fun_prop : Continuous fun s : ℝ ↦ u ^ k * (1 - s ^ 2) ^ k).aestronglyMeasurable)
      (fun k ↦ .of_forall fun s hs ↦ ?_)
      (.of_forall fun s _ ↦ summable_geometric_of_lt_one hu0 hu1)
      intervalIntegrable_const (.of_forall fun s hs ↦ ?_)
    · rw [Set.uIoc_of_le zero_le_one] at hs
      have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      rw [norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ h0 (by linarith [sq_nonneg s]))
    · rw [Set.uIoc_of_le zero_le_one] at hs
      have h0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have h1 : u * (1 - s ^ 2) < 1 :=
        (mul_le_of_le_one_right hu0 (by linarith [sq_nonneg s])).trans_lt hu1
      have h2 := hasSum_geometric_of_lt_one (mul_nonneg hu0 h0) h1
      have h3 : 1 - u * (1 - s ^ 2) = (1 + (t * s) ^ 2) / (1 + t ^ 2) := by
        rw [hu]
        field_simp
        ring
      rw [h3, inv_div] at h2
      simpa only [mul_pow] using h2
  have hi : ∫ s in (0 : ℝ)..1, (1 + t ^ 2) / (1 + (t * s) ^ 2) = (1 + t ^ 2) / t * arctan t ∨
      t = 0 := by
    rcases eq_or_ne t 0 with h | h
    · exact Or.inr h
    · left
      have := integral_comp_mul_left (a := 0) (b := 1) (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) h
      simp only [mul_zero, mul_one, integral_inv_one_add_sq, arctan_zero, sub_zero,
        smul_eq_mul] at this
      have e : ∀ s : ℝ, (1 + t ^ 2) / (1 + (t * s) ^ 2) = (1 + t ^ 2) * (1 + (t * s) ^ 2)⁻¹ :=
        fun s ↦ div_eq_mul_inv _ _
      simp only [e, intervalIntegral.integral_const_mul, this]
      field_simp
  rcases hi with hi | rfl
  · rw [hi] at key
    simp only [intervalIntegral.integral_const_mul, integral_eq] at key
    have h := key.mul_left (t / (1 + t ^ 2))
    rcases eq_or_ne t 0 with rfl | h0
    · simp
    · convert h using 1
      · funext k; ring
      · field_simp
  · simp

/-- **E705, pp. 138–146**: `t = 1/3`, `1/7`, `3/79` give `u = 1/10`, `2/100`, `144/100000`. -/
@[euler "E705, 138–146"]
theorem ratios : (1 / 3 : ℚ) ^ 2 / (1 + (1 / 3) ^ 2) = 1 / 10 ∧
    (1 / 7 : ℚ) ^ 2 / (1 + (1 / 7) ^ 2) = 2 / 100 ∧
    (3 / 79 : ℚ) ^ 2 / (1 + (3 / 79) ^ 2) = 144 / 100000 := by
  norm_num

/-- **E705, p. 146**: `π = 20 A tang 1/7 + 8 A tang 3/79`. -/
@[euler "E705, 146"]
theorem pi_eq : π = 20 * arctan (1 / 7) + 8 * arctan (3 / 79) := by
  have h1 := two_mul_arctan_inv_3_add_arctan_inv_7
  have h2 : arctan (1 / 7) + arctan (2 / 11) = arctan 3⁻¹ := by
    rw [arctan_add (by norm_num)]; norm_num
  have h3 : arctan (1 / 7) + arctan (3 / 79) = arctan (2 / 11) := by
    rw [arctan_add (by norm_num)]; norm_num
  rw [show (7 : ℝ)⁻¹ = 1 / 7 by norm_num] at h1
  linarith

/-- **E705, p. 147**: the first five terms of `8 A tang 3/79` make a decimal of 26 places, and no
fewer. -/
@[euler "E705, 147"]
theorem five_terms :
    let s : ℚ := 8 * ((3 / 79) / (1 + (3 / 79) ^ 2) * (1 + 2 / 3 * (144 / 100000)
      + 2 / 3 * (4 / 5) * (144 / 100000) ^ 2 + 2 / 3 * (4 / 5) * (6 / 7) * (144 / 100000) ^ 3
      + 2 / 3 * (4 / 5) * (6 / 7) * (8 / 9) * (144 / 100000) ^ 4))
    (s * 10 ^ 26).isInt ∧ ¬ (s * 10 ^ 25).isInt := by
  norm_num [Rat.isInt]

/-- **E705, p. 146, § 15**: eight terms give `π = 3,14159265`, « where not even the last figure is
wrong ». -/
@[euler "E705, 146"]
theorem eight_figures : 3.14159265 < π ∧ π < 3.14159266 :=
  ⟨by linarith [pi_gt_d20], by linarith [pi_lt_d20]⟩

/-- **E705, p. 147**: of the value `3,14159265358979315` that Euler draws from the series, the
first sixteen figures are right. The next is not: `π` has `2` where the print has `1`. -/
@[euler "E705, 147"]
theorem sixteen_figures :
    3.141592653589793 < π ∧ π < 3.141592653589794 ∧ 3.1415926535897932 < π :=
  ⟨by linarith [pi_gt_d20], by linarith [pi_lt_d20], by linarith [pi_gt_d20]⟩

/-- Euler's coefficients `c k` as rational numbers, to compute with. -/
def cq : ℕ → ℚ
  | 0 => 1
  | k + 1 => cq k * ((2 * k + 2) / (2 * k + 3))

theorem c_eq_cq (k : ℕ) : c k = cq k := by
  induction k with
  | zero => simp [c, cq]
  | succ k ih => rw [c, cq, ih]; push_cast; ring

theorem c_nonneg (k : ℕ) : 0 ≤ c k := by
  rw [c_eq_cq]
  induction k with
  | zero => simp [cq]
  | succ k ih => rw [cq]; push_cast; positivity

theorem c_le_one (k : ℕ) : c k ≤ 1 := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    rw [c]
    have h : (2 * (k : ℝ) + 2) / (2 * k + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc c k * ((2 * k + 2) / (2 * k + 3)) ≤ 1 * 1 :=
          mul_le_mul ih h (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- The first `N` terms of the transformed series of `A tang t`, in rational numbers. -/
def partialArc (t : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, t / (1 + t ^ 2) * (cq k * (t ^ 2 / (1 + t ^ 2)) ^ k)

/-- `A tang t` lies between the first `N` terms of its transformed series and these with the rest
bounded by a geometric series. -/
theorem arctan_bounds {t : ℚ} (ht : 0 ≤ t) (N : ℕ) :
    (partialArc t N : ℝ) ≤ arctan t ∧ arctan t ≤ partialArc t N +
      t / (1 + t ^ 2) * (t ^ 2 / (1 + t ^ 2)) ^ N / (1 - t ^ 2 / (1 + t ^ 2)) := by
  have h := hasSum_arctan (t : ℝ)
  set u : ℝ := (t : ℝ) ^ 2 / (1 + (t : ℝ) ^ 2) with hu
  set A : ℝ := (t : ℝ) / (1 + (t : ℝ) ^ 2) with hA
  have htr : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one (by positivity)]; linarith
  have hA0 : 0 ≤ A := by positivity
  have hp : (partialArc t N : ℝ) = ∑ k ∈ Finset.range N, A * (c k * u ^ k) := by
    simp only [partialArc, c_eq_cq]; push_cast; rfl
  have hf0 : ∀ k, 0 ≤ A * (c k * u ^ k) := fun k ↦
    mul_nonneg hA0 (mul_nonneg (c_nonneg k) (pow_nonneg hu0 k))
  have e := (h.summable.sum_add_tsum_nat_add N).symm
  rw [h.tsum_eq] at e
  rw [hp]
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ ∑' k : ℕ, A * (c (k + N) * u ^ (k + N)) := tsum_nonneg fun k ↦ hf0 (k + N)
    rw [e]; linarith
  · rw [e]
    have hg : HasSum (fun k : ℕ ↦ A * u ^ N * u ^ k) (A * u ^ N * (1 - u)⁻¹) :=
      (hasSum_geometric_of_lt_one hu0 hu1).mul_left _
    have hle : ∑' k : ℕ, A * (c (k + N) * u ^ (k + N)) ≤ A * u ^ N * (1 - u)⁻¹ := by
      refine ((summable_nat_add_iff N).2 h.summable).tsum_le_tsum (fun k ↦ ?_) hg.summable
        |>.trans hg.tsum_eq.le
      rw [pow_add]
      have := c_le_one (k + N)
      have h1 : 0 ≤ u ^ k * u ^ N := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this h1]
    rw [div_eq_mul_inv]
    linarith

/-- **E74, § 2, p. 223**: of the 127 decimals of `π` that Euler copies, « the first hundred due to
Machin, all of them to Lagny », the 113th is wrong: `π` has `8` there, where the print has `7`.
The other 126 are right: `T`, the printed decimal with that figure put right, is the true one cut
at the 127th place. Computed from `π = 20 A tang 1/7 + 8 A tang 3/79` and the series of E705. -/
@[euler "E74, 223"]
theorem figures_127 :
    let T : ℚ := (3141592653589793238462643383279502884197 * 10 ^ 88 +
      1693993751058209749445923078164062862089 * 10 ^ 48 +
      986280348253421170679821480865132823066470938446) / 10 ^ 127
    let printed : ℚ := (3141592653589793238462643383279502884197 * 10 ^ 88 +
      1693993751058209749445923078164062862089 * 10 ^ 48 +
      986280348253421170679821480865132723066470938446) / 10 ^ 127
    printed + 1 / 10 ^ 113 = T ∧ (T : ℝ) < π ∧ π < T + 1 / 10 ^ 127 := by
  intro T printed
  have h7 := arctan_bounds (t := 1 / 7) (by norm_num) 78
  have h79 := arctan_bounds (t := 3 / 79) (by norm_num) 46
  have hlo : T < 20 * partialArc (1 / 7) 78 + 8 * partialArc (3 / 79) 46 := by decide +kernel
  have hhi : 20 * partialArc (1 / 7) 78 + 8 * partialArc (3 / 79) 46 +
      20 * ((1 / 7) / (1 + (1 / 7) ^ 2) * ((1 / 7) ^ 2 / (1 + (1 / 7) ^ 2)) ^ 78 /
        (1 - (1 / 7) ^ 2 / (1 + (1 / 7) ^ 2))) +
      8 * ((3 / 79) / (1 + (3 / 79) ^ 2) * ((3 / 79) ^ 2 / (1 + (3 / 79) ^ 2)) ^ 46 /
        (1 - (3 / 79) ^ 2 / (1 + (3 / 79) ^ 2))) < T + 1 / 10 ^ 127 := by decide +kernel
  have hlo' := (Rat.cast_lt (K := ℝ)).2 hlo
  have hhi' := (Rat.cast_lt (K := ℝ)).2 hhi
  push_cast at hlo' hhi' h7 h79
  rw [pi_eq]
  refine ⟨by norm_num [T, printed], by linarith [h7.1, h79.1], by linarith [h7.2, h79.2]⟩

end Euler.E705
