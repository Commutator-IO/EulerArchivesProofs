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
# Euler, E352: the functional equation (§§ 10–11, pp. 93–95)

Leonhard Euler, « Remarques sur un beau rapport entre les séries des puissances tant directes que
réciproques », Mémoires de l'académie des sciences de Berlin 17 (1768), pp. 83–106.

**What the pages state.** Euler ventures the conjecture that, whatever the exponent `n`,
`(1 − 2ⁿ⁻¹ + 3ⁿ⁻¹ − 4ⁿ⁻¹ + …)/(1 − 2⁻ⁿ + 3⁻ⁿ − 4⁻ⁿ + …) = − 1·2⋯(n−1) (2ⁿ − 1) cos(nπ/2) /
((2ⁿ⁻¹ − 1) πⁿ)`. The upper series diverges; its sum is the limit of
`1 − 2ⁿ⁻¹ x + 3ⁿ⁻¹ x² − …` when `x` comes to `1`. He has found the ratio for `n = 2, …, 10`.

**What this file proves.** The conjecture for every whole number `n ≥ 2`, the upper sum being
Euler's limit (`conjecture`). For a complex exponent, the same equation between the values of
`(1 − 2¹⁻ˢ) ζ(s)` (`functional_equation`), from Riemann's functional equation in Mathlib; this
function is the lower series where that converges absolutely (`hasSum_eta`), and Euler's sum of the
upper one for whole exponents (`tendsto_abel`).

**Limits.** That the limit of the upper series is `(1 − 2¹⁻ˢ) ζ(s)` is proved here for whole
exponents only; for the others, the fractions of § 14 and after, and the case `n = 1`, which Euler
treats apart in § 11, see `E352Fractions`.
-/

open Filter Topology Finset

namespace Euler.E352

/-- The sum of `1 − 2⁻ˢ + 3⁻ˢ − …`, continued to all `s`. -/
noncomputable def eta (s : ℂ) : ℂ := (1 - 2 ^ (1 - s)) * riemannZeta s

/-- The lower series, for a real part greater than `1`. -/
@[euler "E352, 94"]
theorem hasSum_eta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ ↦ (-1) ^ k / ((k : ℂ) + 1) ^ s) (eta s) := by
  have h1 : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (by simpa using (summable_nat_add_iff 1).2 this : Summable _).hasSum
  -- the terms of even rank `2(j + 1)`, taken twice
  have h2 : HasSum (fun k : ℕ ↦ if Odd k then 2 * (1 / ((k : ℂ) + 1) ^ s) else 0)
      (2 ^ (1 - s) * riemannZeta s) := by
    have hinj : Function.Injective fun j : ℕ ↦ 2 * j + 1 := fun a b h ↦ by simpa using h
    rw [← hinj.hasSum_iff]
    · convert h1.mul_left (2 ^ (1 - s)) using 2 with j
      have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
      simp only [Function.comp_apply, ho, ite_true]
      rw [show ((2 * j + 1 : ℕ) : ℂ) + 1 = ((2 : ℕ) : ℂ) * ((j + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.natCast_mul_cpow, Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
      push_cast
      field_simp
    · intro k hk
      rw [ite_eq_right]
      rintro ⟨j, rfl⟩
      exact hk ⟨j, rfl⟩
  convert h1.sub h2 using 1
  · ext k
    rcases Nat.even_or_odd k with h | h
    · simp [h.neg_one_pow, Nat.not_odd_iff_even.2 h]
    · simp only [h.neg_one_pow, h, ite_true]; ring
  · rw [eta]; ring

/-- **§ 10, p. 94**, for a complex exponent: the functional equation. -/
@[euler "E352, 94"]
theorem functional_equation {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs1 : s ≠ 1) :
    eta (1 - s) * ((2 ^ (s - 1) - 1) * (Real.pi : ℂ) ^ s) =
      -(Complex.Gamma s * (2 ^ s - 1)) * Complex.cos (s * Real.pi / 2) * eta s := by
  have h2 : (2 : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
  have hp : (Real.pi : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero]
  have e1 : (2 * (Real.pi : ℂ)) ^ (-s) = ((2 : ℂ) ^ s * (Real.pi : ℂ) ^ s)⁻¹ := by
    rw [Complex.cpow_neg]
    congr 1
    simpa using Complex.natCast_mul_cpow 2 Real.pi s
  have e2 : (2 : ℂ) ^ (1 - s) = 2 / 2 ^ s := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  have e3 : (2 : ℂ) ^ (s - 1) = 2 ^ s / 2 := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  rw [eta, eta, riemannZeta_one_sub hs hs1, e1, e2, e3, show 1 - (1 - s) = s by ring,
    show (Real.pi : ℂ) * s / 2 = s * Real.pi / 2 by ring]
  field_simp
  ring

/-- The upper series with the powers of `x`: `1 − 2ᵐ x + 3ᵐ x² − …`. -/
noncomputable def G (m : ℕ) (x : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ m * x ^ k

theorem summable_G (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦ (-1) ^ k * ((k : ℝ) + 1) ^ m * x ^ k := by
  have h : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * (-x) ^ k := by
    have e : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * (-x) ^ k) =
        fun k : ℕ ↦ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * ((k : ℝ) ^ j * (-x) ^ k) := by
      ext k
      rw [add_pow, sum_mul]
      exact sum_congr rfl fun j _ ↦ by simp; ring
    rw [e]
    have hn : ‖-x‖ < 1 := by rwa [norm_neg, Real.norm_eq_abs]
    refine summable_sum (s := range (m + 1))
      (f := fun (j k : ℕ) ↦ (m.choose j : ℝ) * ((k : ℝ) ^ j * (-x) ^ k)) fun j _ ↦ ?_
    exact (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) j hn).mul_left _
  exact h.congr fun k ↦ by rw [neg_pow x]; ring

/-- `(1 + x) G m` in terms of the `G j` with `j < m`. -/
theorem G_rec (m : ℕ) {x : ℝ} (hx : |x| < 1) :
    G m x = 1 - x * ∑ j ∈ range (m + 1), (m.choose j : ℝ) * G j x := by
  have h0 := (summable_G m hx).tsum_eq_zero_add
  rw [G, h0, sub_eq_add_neg]
  congr 1
  · simp
  · simp only [G]
    rw [← neg_mul, mul_sum]
    have : ∀ j ∈ range (m + 1), -x * ((m.choose j : ℝ) *
        ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ j * x ^ k) =
        ∑' k : ℕ, -x * ((m.choose j : ℝ) * ((-1) ^ k * ((k : ℝ) + 1) ^ j * x ^ k)) := fun j _ ↦ by
      rw [tsum_mul_left, tsum_mul_left]
    rw [sum_congr rfl this, ← Summable.tsum_finsetSum fun j _ ↦
      ((summable_G j hx).mul_left _).mul_left _]
    refine tsum_congr fun k ↦ ?_
    push_cast
    rw [add_pow ((k : ℝ) + 1) 1 m, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ by simp; ring

/-- The values `(1 − 2ᵐ⁺¹) ζ(−m)`, as rational numbers. -/
noncomputable def e (m : ℕ) : ℚ := (2 ^ (m + 1) - 1) * bernoulli' (m + 1) / (m + 1)

theorem eta_neg (m : ℕ) : eta (-m) = (e m : ℂ) := by
  rw [eta, riemannZeta_neg_nat_eq_bernoulli', e, show (1 : ℂ) - -m = ((m + 1 : ℕ) : ℂ) by
    push_cast; ring, Complex.cpow_natCast]
  push_cast
  ring

open PowerSeries in
/-- The relation of these numbers, from the generating function of Bernoulli's numbers. -/
theorem e_rec (m : ℕ) : ∑ j ∈ range (m + 1), (m.choose j : ℚ) * e j + e m = 1 := by
  set B := bernoulli'PowerSeries ℚ with hB
  set E := PowerSeries.exp ℚ with hE
  have h1 : B * (E - 1) = X * E := bernoulli'PowerSeries_mul_exp_sub_one ℚ
  have h2 : rescale 2 B * (E ^ 2 - 1) = 2 * X * E ^ 2 := by
    have h := congrArg (rescale (2 : ℚ)) h1
    have hE2 : E ^ 2 = rescale (2 : ℚ) E := by
      simpa using PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2
    rw [map_mul, map_sub, map_one, map_mul, rescale_X, ← hE2] at h
    rw [h]
    exact congrArg (· * X * E ^ 2) (map_ofNat C 2)
  have hne : E - 1 ≠ 0 := fun h ↦ by
    have := congrArg (coeff 1) h
    simp [hE, coeff_exp, coeff_one] at this
  have h3 : (rescale 2 B - B) * E + (rescale 2 B - B) = X * E :=
    mul_right_cancel₀ hne (by linear_combination h2 - (E + 1) * h1)
  have hD : ∀ i, coeff i (rescale 2 B - B) = (2 ^ i - 1) * bernoulli' i / i.factorial := fun i ↦ by
    simp [hB, bernoulli'PowerSeries, coeff_rescale]
    ring
  have h4 := congrArg (coeff (m + 1)) h3
  rw [map_add, coeff_mul, coeff_succ_X_mul, hD,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ'] at h4
  simp only [hD, hE, coeff_exp, Nat.add_sub_add_right] at h4
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have h5 : ∑ j ∈ range (m + 1), (m.choose j : ℚ) * e j = m.factorial *
      ∑ j ∈ range (m + 1), (2 ^ (j + 1) - 1) * bernoulli' (j + 1) / (j + 1).factorial *
        (1 / (m - j).factorial) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
    rw [Nat.cast_choose ℚ hj', e, Nat.factorial_succ]
    push_cast
    field_simp
  have h6 : e m = m.factorial * ((2 ^ (m + 1) - 1) * bernoulli' (m + 1) / (m + 1).factorial) := by
    rw [e, Nat.factorial_succ]
    push_cast
    field_simp
  rw [h5, h6, ← mul_add]
  have h7 : (m.factorial : ℚ) * (1 / m.factorial) = 1 := by field_simp
  have h8 : ((2 : ℚ) ^ 0 - 1) * bernoulli' 0 / (Nat.factorial 0) *
      algebraMap ℚ ℚ (1 / (m + 1 - 0).factorial) = 0 := by simp
  rw [h8, add_zero] at h4
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h4
  rw [h4, h7]

/-- **The sum of the upper series**: `1 − 2ᵐ x + 3ᵐ x² − …` tends to `(1 − 2ᵐ⁺¹) ζ(−m)` when `x`
increases to `1`. -/
@[euler "E352, 94"]
theorem tendsto_abel (m : ℕ) : Tendsto (G m) (𝓝[<] 1) (𝓝 (e m : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : Tendsto (fun x ↦ ∑ j ∈ range m, (m.choose j : ℝ) * G j x) (𝓝[<] 1)
      (𝓝 (∑ j ∈ range m, (m.choose j : ℝ) * (e j : ℝ))) :=
    tendsto_finsetSum _ fun j hj ↦ (ih j (mem_range.1 hj)).const_mul _
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx.mul hs)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hx) (by norm_num)
  have he : (1 - 1 * ∑ j ∈ range m, (m.choose j : ℝ) * (e j : ℝ)) / (1 + 1) = (e m : ℝ) := by
    have h := e_rec m
    rw [sum_range_succ, Nat.choose_self] at h
    have h' : ∑ j ∈ range m, (m.choose j : ℝ) * (e j : ℝ) + 1 * (e m : ℝ) + e m = 1 := by
      exact_mod_cast h
    linarith
  rw [he] at hl
  refine hl.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have h := G_rec m (x := x) (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)
  rw [sum_range_succ, Nat.choose_self] at h
  rw [Pi.div_apply, div_eq_iff (by linarith [hx.1])]
  push_cast at h
  linarith

/-- **§ 10, p. 94**: Euler's conjecture, for every whole number `n ≥ 2`. -/
@[euler "E352, 94"]
theorem conjecture {n : ℕ} (hn : 2 ≤ n) : ∃ L : ℝ,
    Tendsto (fun x : ℝ ↦ ∑' k : ℕ, (-1) ^ k * ((k : ℝ) + 1) ^ (n - 1) * x ^ k) (𝓝[<] 1) (𝓝 L) ∧
    L / ∑' k : ℕ, (-1) ^ k / ((k : ℝ) + 1) ^ n =
      -((n - 1).factorial * (2 ^ n - 1)) / ((2 ^ (n - 1) - 1) * Real.pi ^ n) *
        Real.cos (n * Real.pi / 2) := by
  refine ⟨e (n - 1), tendsto_abel (n - 1), ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hm : 1 ≤ m := by lia
  simp only [Nat.add_sub_cancel]
  have hre : 1 < ((m + 1 : ℕ) : ℂ).re := by simp; lia
  have hS : ((∑' k : ℕ, (-1) ^ k / ((k : ℝ) + 1) ^ (m + 1) : ℝ) : ℂ) = eta ((m + 1 : ℕ) : ℂ) := by
    rw [← (hasSum_eta hre).tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  have h2 : (2 : ℝ) ^ m - 1 ≠ 0 := by
    have : (1 : ℝ) < 2 ^ m := one_lt_pow₀ one_lt_two (by lia)
    linarith
  have hne : eta ((m + 1 : ℕ) : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ (riemannZeta_ne_zero_of_one_le_re hre.le)
    rw [show (1 : ℂ) - ((m + 1 : ℕ) : ℂ) = -(m : ℂ) by push_cast; ring, Complex.cpow_neg,
      Complex.cpow_natCast]
    intro h
    have h4 : (2 : ℂ) ^ m = 1 := inv_eq_one.1 (sub_eq_zero.1 h).symm
    have h5 : (2 : ℝ) ^ m = 1 := by exact_mod_cast h4
    exact h2 (sub_eq_zero.2 h5)
  have hS0 : (∑' k : ℕ, (-1) ^ k / ((k : ℝ) + 1) ^ (m + 1) : ℝ) ≠ 0 := fun h ↦
    hne (by rw [← hS, h, Complex.ofReal_zero])
  have hf := functional_equation (s := ((m + 1 : ℕ) : ℂ))
    (fun k h ↦ by
      have := congrArg Complex.re h
      simp at this
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    (fun h ↦ by rw [h] at hre; simp at hre)
  rw [show (1 : ℂ) - ((m + 1 : ℕ) : ℂ) = -(m : ℂ) by push_cast; ring, eta_neg, ← hS,
    show ((m + 1 : ℕ) : ℂ) - 1 = (m : ℂ) by push_cast; ring, Complex.cpow_natCast,
    Complex.cpow_natCast, Complex.cpow_natCast] at hf
  have hG : Complex.Gamma ((m + 1 : ℕ) : ℂ) = (m.factorial : ℂ) := by
    push_cast
    exact Complex.Gamma_nat_eq_factorial m
  rw [hG] at hf
  have hf' : (e m : ℝ) * ((2 ^ m - 1) * Real.pi ^ (m + 1)) =
      -(m.factorial * (2 ^ (m + 1) - 1)) * Real.cos ((m + 1 : ℕ) * Real.pi / 2) *
        ∑' k : ℕ, (-1) ^ k / ((k : ℝ) + 1) ^ (m + 1) := by
    apply Complex.ofReal_injective
    push_cast at hf ⊢
    exact hf
  have hp : Real.pi ^ (m + 1) ≠ 0 := by positivity
  rw [div_eq_iff hS0, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h2 hp)]
  exact hf'

end Euler.E352
