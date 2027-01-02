/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr
import TauCeti.Analysis.Asymptotics.Sum.Harmonic

/-!
# Euler, E583: the constant `C` and the number `N = e^C` (§§ 1–2, pp. 45–47)

Leonhard Euler, « De numero memorabili in summatione progressionis harmonicae naturalis
occurrente », Acta academiae scientiarum imperialis Petropolitanae 1781, part II (1785),
pp. 45–75.

**What the pages state.** The sum `1 + 1/2 + ⋯ + 1/x` is `C + l x` plus terms that vanish with
`1/x`, and from `x = 10` Euler finds `C = 0,5772156649015325` (§ 1, p. 46). Since he cannot reduce
`C` to any known measure, he computes the number `N` whose logarithm is `C`, in case someone
recognises it, and finds `N = 1,78106` (§ 2, p. 47).

**What this file proves.** Two-sided bounds from the first terms of the Euler–Maclaurin series,
`1/(2n)`, `1/(12n²)` and `1/(120n⁴)`: from `n = 4` on, `Hₙ − log n − 1/(2n) + 1/(12n²)` decreases
and the same less `1/(120n⁴)` increases, both to `C` (`le_upper`, `lower_le`). At `n = 64`, with
the bound of `log 2` that Mathlib gives, `0,5772156643 < C < 0,5772156661` (`bounds`). So Euler's
value agrees with `C` to within `2·10⁻⁹` (`section_1`), and the first eight decimals of `C`,
`0,57721566`, are certain; the interval does not fix the ninth, `4` or `5` or `6`. Also
`1,78107 < N < 1,78108`: the last figure of his `N` is wrong (`section_2`).

Then, from Tau Ceti's Euler–Maclaurin formula with its remainder enclosed
(`TauCeti.exists_mem_Icc_sum_Ico_inv_eq`, DLMF 2.10.8) at `n = 128`, after the term in `n⁻⁶`, and
`log 2` from its series to `2⁻⁷²`: `0,57721566490153286 < C < 0,57721566490153287`
(`bounds_seventeen`). So of the sixteen decimals that § 8 calls certain the first fifteen are right
and the sixteenth, `5`, is not (`section_8`).

**Already known.** J. C. Lagarias, « Euler's constant: Euler's work and modern developments »,
Bull. Amer. Math. Soc. 50 (2013), § 2.2, marks the last figure of Euler's `N` as wrong. The
two-sided bounds, for every `n ≥ 1`, also follow from the same theorem of Tau Ceti at `m = 2`.

**Limits.** That `C` is irrational, or the logarithm of a notable number, is not known.
-/

@[expose] public section

open Real Filter Topology

namespace Euler.E583

/-- `Hₙ − log n − 1/(2n) + 1/(12n²)`, which decreases to `C`. -/
noncomputable def upper (n : ℕ) : ℝ :=
  harmonic n - log n - 1 / (2 * n) + 1 / (12 * n ^ 2)

/-- The same, less `1/(120n⁴)`, which increases to `C`. -/
noncomputable def lower (n : ℕ) : ℝ := upper n - 1 / (120 * n ^ 4)

/-- The first ten terms of the series of `log (1 + x)`. -/
noncomputable def series (x : ℝ) : ℝ :=
  x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6 + x ^ 7 / 7 - x ^ 8 / 8 +
    x ^ 9 / 9 - x ^ 10 / 10

theorem abs_log_sub_series {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    |log (1 + x) - series x| ≤ x ^ 11 / (1 - x) := by
  have h := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, abs_of_pos h0]; exact h1) 10
  rw [abs_neg, abs_of_pos h0, sub_neg_eq_add] at h
  have e : (∑ i ∈ Finset.range 10, (-x) ^ (i + 1) / (i + 1 : ℝ)) + log (1 + x) =
      log (1 + x) - series x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, series]
    ring
  rwa [e] at h

theorem harmonic_succ_real (n : ℕ) : (harmonic (n + 1) : ℝ) = harmonic n + 1 / (n + 1) := by
  rw [harmonic_succ]
  push_cast
  ring

theorem log_succ {n : ℕ} (hn : 0 < n) :
    log ((n + 1 : ℕ) : ℝ) = log n + log (1 + 1 / n) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← log_mul h.ne' (by positivity)]
  congr 1
  push_cast
  field_simp

/-- The step of `upper`, by the lower bound of the logarithm. -/
theorem upper_succ_le (k : ℕ) : upper (k + 4 + 1) ≤ upper (k + 4) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hn : (0 : ℝ) < (k + 4 : ℕ) := by positivity
  have h1 : 1 / ((k + 4 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hn]; push_cast; linarith
  have hb := abs_le.1 (abs_log_sub_series (one_div_pos.2 hn) h1)
  have key : 0 ≤ series (1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) : ℝ)) ^ 11 /
      (1 - 1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) + 1 : ℝ) - 1 / (2 * ((k + 4 : ℕ) + 1 : ℝ)) +
      1 / (12 * ((k + 4 : ℕ) + 1 : ℝ) ^ 2) + 1 / (2 * ((k + 4 : ℕ) : ℝ)) -
      1 / (12 * ((k + 4 : ℕ) : ℝ) ^ 2)) := by
    have e : series (1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) : ℝ)) ^ 11 /
        (1 - 1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) + 1 : ℝ) - 1 / (2 * ((k + 4 : ℕ) + 1 : ℝ)) +
        1 / (12 * ((k + 4 : ℕ) + 1 : ℝ) ^ 2) + 1 / (2 * ((k + 4 : ℕ) : ℝ)) -
        1 / (12 * ((k + 4 : ℕ) : ℝ) ^ 2)) =
        (84 * k ^ 8 + 2562 * k ^ 7 + 34170 * k ^ 6 + 260265 * k ^ 5 + 1238125 * k ^ 4 +
          3766559 * k ^ 3 + 7152227 * k ^ 2 + 7731580 * k + 3610020) /
        (2520 * ((k : ℝ) + 4) ^ 10 * ((k : ℝ) + 3) * ((k : ℝ) + 5) ^ 2) := by
      simp only [series]
      push_cast
      have e1 : (1 : ℝ) - 1 / ((k : ℝ) + 4) = ((k : ℝ) + 3) / ((k : ℝ) + 4) := by
        field_simp; ring
      have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (k : ℝ) + 4 ≠ 0 := by positivity
      have h5 : (k : ℝ) + 4 + 1 ≠ 0 := by positivity
      rw [e1]
      field_simp
      ring
    rw [e]
    positivity
  unfold upper
  rw [harmonic_succ_real (k + 4), log_succ (n := k + 4) (by omega)]
  push_cast at hb key ⊢
  linarith [hb.1, key]

/-- The step of `lower`, by the upper bound of the logarithm. -/
theorem lower_le_succ (k : ℕ) : lower (k + 4) ≤ lower (k + 4 + 1) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hn : (0 : ℝ) < (k + 4 : ℕ) := by positivity
  have h1 : 1 / ((k + 4 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hn]; push_cast; linarith
  have hb := abs_le.1 (abs_log_sub_series (one_div_pos.2 hn) h1)
  have key : 0 ≤ 1 / (120 * ((k + 4 : ℕ) : ℝ) ^ 4) - 1 / (120 * ((k + 4 : ℕ) + 1 : ℝ) ^ 4) -
      (series (1 / ((k + 4 : ℕ) : ℝ)) + (1 / ((k + 4 : ℕ) : ℝ)) ^ 11 /
      (1 - 1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) + 1 : ℝ) - 1 / (2 * ((k + 4 : ℕ) + 1 : ℝ)) +
      1 / (12 * ((k + 4 : ℕ) + 1 : ℝ) ^ 2) + 1 / (2 * ((k + 4 : ℕ) : ℝ)) -
      1 / (12 * ((k + 4 : ℕ) : ℝ) ^ 2))) := by
    have e : 1 / (120 * ((k + 4 : ℕ) : ℝ) ^ 4) - 1 / (120 * ((k + 4 : ℕ) + 1 : ℝ) ^ 4) -
        (series (1 / ((k + 4 : ℕ) : ℝ)) + (1 / ((k + 4 : ℕ) : ℝ)) ^ 11 /
        (1 - 1 / ((k + 4 : ℕ) : ℝ)) - (1 / ((k + 4 : ℕ) + 1 : ℝ) - 1 / (2 * ((k + 4 : ℕ) + 1 : ℝ)) +
        1 / (12 * ((k + 4 : ℕ) + 1 : ℝ) ^ 2) + 1 / (2 * ((k + 4 : ℕ) : ℝ)) -
        1 / (12 * ((k + 4 : ℕ) : ℝ) ^ 2))) =
        (60 * k ^ 8 + 1890 * k ^ 7 + 26006 * k ^ 6 + 204150 * k ^ 5 + 997666 * k ^ 4 +
          3082975 * k ^ 3 + 5758905 * k ^ 2 + 5623484 * k + 1819212) /
        (2520 * ((k : ℝ) + 4) ^ 10 * ((k : ℝ) + 3) * ((k : ℝ) + 5) ^ 4) := by
      simp only [series]
      push_cast
      have e1 : (1 : ℝ) - 1 / ((k : ℝ) + 4) = ((k : ℝ) + 3) / ((k : ℝ) + 4) := by
        field_simp; ring
      have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (k : ℝ) + 4 ≠ 0 := by positivity
      have h5 : (k : ℝ) + 4 + 1 ≠ 0 := by positivity
      rw [e1]
      field_simp
      ring
    rw [e]
    positivity
  unfold lower upper
  rw [harmonic_succ_real (k + 4), log_succ (n := k + 4) (by omega)]
  push_cast at hb key ⊢
  linarith [hb.2, key]

theorem tendsto_upper : Tendsto upper atTop (𝓝 eulerMascheroniConstant) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := (tendsto_harmonic_sub_log.sub (h.const_mul (1 / 2))).add
    ((h.pow 2).const_mul (1 / 12))
  simp only [mul_zero, sub_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h2
  refine h2.congr fun n ↦ ?_
  simp only [upper]
  ring

theorem tendsto_lower : Tendsto lower atTop (𝓝 eulerMascheroniConstant) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h2 := tendsto_upper.sub ((h.pow 4).const_mul (1 / 120))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at h2
  refine h2.congr fun n ↦ ?_
  simp only [lower]
  ring

/-- `C ≤ Hₙ − log n − 1/(2n) + 1/(12n²)` for `n ≥ 4`. -/
theorem le_upper {n : ℕ} (hn : 4 ≤ n) : eulerMascheroniConstant ≤ upper n := by
  have ha : Antitone fun k ↦ upper (k + 4) := antitone_nat_of_succ_le fun k ↦ upper_succ_le k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ha.le_of_tendsto (tendsto_upper.comp (tendsto_add_atTop_nat 4)) k

/-- `Hₙ − log n − 1/(2n) + 1/(12n²) − 1/(120n⁴) ≤ C` for `n ≥ 4`. -/
theorem lower_le {n : ℕ} (hn : 4 ≤ n) : lower n ≤ eulerMascheroniConstant := by
  have hm : Monotone fun k ↦ lower (k + 4) := monotone_nat_of_le_succ fun k ↦ lower_le_succ k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hm.ge_of_tendsto (tendsto_lower.comp (tendsto_add_atTop_nat 4)) k

theorem harmonic_64 :
    harmonic 64 = 623171679694215690971693339 / 131362987122535807501262400 := by
  decide +kernel

theorem log_64 : log ((64 : ℕ) : ℝ) = 6 * log 2 := by
  rw [show ((64 : ℕ) : ℝ) = 2 ^ 6 by norm_num, log_pow]
  norm_num

/-- **Euler's constant to eight decimals**: `0,5772156643 < C < 0,5772156661`. -/
theorem bounds :
    0.5772156643 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.5772156661 := by
  have h2 := abs_le.1 log_two_near_10
  have hu := le_upper (n := 64) (by norm_num)
  have hl := lower_le (n := 64) (by norm_num)
  simp only [lower, upper, harmonic_64, log_64] at hu hl
  push_cast at hu hl
  constructor <;> nlinarith [h2.1, h2.2]

/-- **§ 1**: Euler's `C = 0,5772156649015325` is right to within `2·10⁻⁹`. -/
@[euler "E583, 46"]
theorem section_1 : |eulerMascheroniConstant - 0.5772156649015325| < 2 / 10 ^ 9 := by
  obtain ⟨h1, h2⟩ := bounds
  rw [abs_lt]
  constructor <;> norm_num <;> linarith

/-- **§ 2**: `N = e^C` lies between `1,78107` and `1,78108`, so Euler's `N = 1,78106` has its last
figure wrong. -/
@[euler "E583, 47"]
theorem section_2 : 1.78107 < exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant < 1.78108 ∧
    exp eulerMascheroniConstant ≠ 1.78106 := by
  obtain ⟨h1, h2⟩ := bounds
  have hlo : 1.78107 < exp 0.5772156643 := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi : exp 0.5772156661 < 1.78108 := by
    refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n := 10) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have a := exp_lt_exp.2 h1
  have b := exp_lt_exp.2 h2
  refine ⟨hlo.trans a, b.trans hhi, ?_⟩
  intro h
  linarith [hlo.trans a]

/-- `log 2` to `2⁻⁷²`, from its series `∑ 1/(k 2ᵏ)`. -/
theorem log_two_near_72 :
    |log 2 - ∑ i ∈ Finset.range 72, (1 / 2 : ℝ) ^ (i + 1) / (i + 1)| ≤ 1 / 2 ^ 72 := by
  have h := abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) 72
  rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, log_inv,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  rw [abs_sub_comm, show ∑ i ∈ Finset.range 72, (1 / 2 : ℝ) ^ (i + 1) / (i + 1) - log 2 =
    (∑ i ∈ Finset.range 72, (1 / 2 : ℝ) ^ (i + 1) / (i + 1)) + -log 2 by ring]
  refine h.trans (le_of_eq ?_)
  norm_num

theorem bernoulli_eight : bernoulli 8 = -30⁻¹ := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [bernoulli'_eq_zero_of_odd, ← bernoulli_eq_bernoulli'_of_ne_one, Nat.choose]

theorem harmonic_127 : harmonic 127 =
    36224297430743310519741406921577722033292201622850612663 /
      6676878045498705789701874602220118271269436344024536000 := by
  decide +kernel

/-- **Euler's constant to seventeen decimals**, from the Euler–Maclaurin series at `n = 128` with
its remainder enclosed (Tau Ceti, `TauCeti.exists_mem_Icc_sum_Ico_inv_eq`, after the term in
`n⁻⁶`). -/
theorem bounds_seventeen : 0.57721566490153286 < eulerMascheroniConstant ∧
    eulerMascheroniConstant < 0.57721566490153287 := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, h⟩ :=
    TauCeti.exists_mem_Icc_sum_Ico_inv_eq (m := 4) (by norm_num) (n := 128) (by norm_num)
  have hH : ∑ j ∈ Finset.Ico 1 128, ((j : ℕ) : ℝ)⁻¹ = ((harmonic 127 : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  have hl : log ((128 : ℕ) : ℝ) = 7 * log 2 := by
    rw [show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, log_pow]; norm_num
  rw [hH, harmonic_127, hl] at h
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, bernoulli_eight] at h
  have h2 := abs_le.1 log_two_near_72
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num at h2
  constructor <;> nlinarith [h2.1, h2.2]

/-- **§ 8**: of the sixteen decimals of `C = 0,5772156649015325` that Euler calls certain, the first
fifteen are right and the sixteenth is not: `C` is `0,57721566490153286…`, so that figure is `8`,
or `9` rounded. -/
@[euler "E583, 52"]
theorem section_8 : |eulerMascheroniConstant - 0.5772156649015325| < 4 / 10 ^ 16 ∧
    0.5772156649015328 < eulerMascheroniConstant ∧
    eulerMascheroniConstant < 0.5772156649015329 := by
  obtain ⟨h1, h2⟩ := bounds_seventeen
  norm_num at h1 h2 ⊢
  refine ⟨?_, by linarith, by linarith⟩
  rw [abs_lt]
  constructor <;> norm_num <;> linarith

end Euler.E583
