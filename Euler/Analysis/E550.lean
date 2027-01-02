/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Euler.Analysis.ContFrac
import Euler.Attr

@[expose] public section

/-!
# Euler, E550: three slips in the continued fractions (pp. 26–47)

Leonhard Euler, « De seriebus in quibus producta ex binis terminis contiguis datam constituunt
progressionem », Opuscula analytica 1 (1783), pp. 3–47.

**What the pages state.** To solve `xxyy = nn`, where `y` is what `x` becomes for `n + 1`, Euler
gives among others a fraction in which each of the numbers `g, g', …` has two values, the first
being `g = −1` or `g = 0` (§ 64, from § 57). In § 43 he has two fractions in `A`, `N`, `α` equal
« whatever numbers are taken ». In § 77 he gives the value of
`s = (αα − δδ)/(m + (4αα − δδ)/(m + (9αα − δδ)/(m + ⋯)))` by two integrals `P` and `Q`.

**What this file proves.** All three fail where a fraction breaks off. With `g = 0` the first gives
`xx = n − 1/2`, so that `xxyy = nn − 1/4` (`section_64`). For `A = 4`, `N = α = 1` the two of § 43
are `3` and `45/17`; with `2α − A` for `A` at the heads of the second, both are `3` (`section_43`).
For `δ = 2α` the value of `s` is `−3αα/m`, while the integrals of § 77 give `−3αα/(m − α)`; with
`(m + α)/2` for `m/2` in the exponents, and `m + α` for `m` after them, they give the right one
(`section_77`, `section_77_integrals`, `section_77_right`).

**All admissible m.** The integral `∫₀¹ z^(p−1) dz/√(1 − z^(2α))` exists exactly for `p > 0`
(`J_int_iff`). So Euler's `P` exists exactly for `m > 4α`, and for every such `m` his formula gives
`−3αα/(m − α)` for `δ = 2α` (`section_77_integrals_of_lt`). The corrected `P` exists exactly for
`m > 3α`, and for every such `m` it gives `−3αα/m` (`section_77_right_of_lt`). The corrected formula
also gives the value of the fraction where it breaks off at `δ = α` (`0`, for `m > α`) and at
`δ = 3α` (`−8ααm/(mm − 5αα)`, for `m > 5α`) (`section_77_right_one`, `section_77_right_three`). The
equality of § 43, with `2α − A` at the heads of the second fraction, holds for every `A`, `N`, `α`
in terms of tails: if `t k` are the tails of the first, then `t k − A + α` are the tails of the
second and it has the same value (`section_43_tails`). In § 52, with `xx` and `yy` as Euler
substitutes them, `xxyy = ααnn + 2αβn + γ` is equivalent to `(X + αn − α + δ)(Y + αn − α + δ) = ⋯`,
and not to his `(X + αn − α + δ)(Y + αn + δ) = ⋯` (`section_52`). § 57 is false whenever `γ = ββ`
and the lower value `g = 2β − δ` is taken: the fraction then breaks off at `αn − α/2 + β`, and
`xxyy = (αn + β)² − αα/4` (`section_57`); `section_64` is the case `α = 1`, `β = 0`.

**Limits.** § 77 is proved only where the fraction breaks off, for `δ = α`, `2α` and `3α`: for
`δ = kα` in general, and for the infinite fraction of any other `δ`, its value is not proved equal
to the corrected formula. § 43 is proved for tails, where the fractions have them: their convergence
is not proved (as computed, only the convergents of even index tend to the value; the others are all
`A − N` or have the denominator zero). The corrected fraction of § 57, and the fraction of § 60, are
not proved. After a fraction has broken off, convergents with the denominator zero are left out.
-/

namespace Euler.E550

open Real ContFrac MeasureTheory intervalIntegral

/-! ### The equation `xxyy = nn` -/

/-- **§ 64** does not hold for `g = 0`. The fraction
`n − 1 + (n − 1)/(2n − 2 + g − 2g(n − 1 + g)/(⋯))` breaks off, whatever follows, at `n − 1/2`; and
the product of this and of its value for `n + 1` is not `nn`. -/
@[euler "E550, 38"]
theorem section_64 {n : ℝ} (hn : n ≠ 1) {a b : ℕ → ℝ} (a0 : a 0 = n - 1)
    (b0 : b 0 = 2 * n - 2 + 0) (a1 : a 1 = -(2 * 0 * (n - 1 + 0))) :
    (∀ k, 1 ≤ k → (ofSeq (n - 1) a b).dens k ≠ 0 → (ofSeq (n - 1) a b).convs k = n - 1 / 2) ∧
      (n - 1 / 2) * (n + 1 - 1 / 2) ≠ n ^ 2 := by
  refine ⟨fun k hk hd ↦ ?_, fun h ↦ by nlinarith [h]⟩
  obtain ⟨-, -, p1, q1, -⟩ := nums_dens_rec (n - 1) a b
  rw [break_off (by rw [a1]; ring) hk hd, GenContFract.conv_eq_num_div_den, p1, q1, a0, b0]
  have : 2 * n - 2 ≠ 0 := fun h ↦ hn (by linarith)
  field_simp
  ring

/-! ### The equality of § 43 -/

/-- **§ 43**: `A − N/(1 + (N + α − A)/(A − (N + α)/(1 + (N + 2α − A)/(A − ⋯))))`. -/
@[euler "E550, 27"]
noncomputable def first (A N α : ℝ) : GenContFract ℝ :=
  ofSeq A (fun k ↦ if k % 2 = 0 then -(N + (k / 2 : ℕ) * α) else N + ((k / 2 : ℕ) + 1) * α - A)
    fun k ↦ if k % 2 = 0 then 1 else A

/-- **§ 43**: `α − (N + α − A)/(1 + N/(A' − (N + 2α − A)/(1 + (N + α)/(A' − ⋯))))`, with a letter
`A'` of its own for the `A` at the heads; Euler has `A' = A`. -/
@[euler "E550, 27"]
noncomputable def second (A A' N α : ℝ) : GenContFract ℝ :=
  ofSeq α (fun k ↦ if k % 2 = 0 then -(N + ((k / 2 : ℕ) + 1) * α - A) else N + (k / 2 : ℕ) * α)
    fun k ↦ if k % 2 = 0 then 1 else A'

/-- **§ 43** does not hold for `A = 4`, `N = α = 1`: the first fraction breaks off at `3`, the
second at `45/17`; with `2α − A` for `A` at the heads, the second breaks off at `3` too. -/
@[euler "E550, 27"]
theorem section_43 :
    ((first 4 1 1).dens 5 ≠ 0 ∧
      ∀ k, 5 ≤ k → (first 4 1 1).dens k ≠ 0 → (first 4 1 1).convs k = 3) ∧
    ((second 4 4 1 1).dens 4 ≠ 0 ∧
      ∀ k, 4 ≤ k → (second 4 4 1 1).dens k ≠ 0 → (second 4 4 1 1).convs k = 45 / 17) ∧
    ((second 4 (2 * 1 - 4) 1 1).dens 4 ≠ 0 ∧ ∀ k, 4 ≤ k → (second 4 (2 * 1 - 4) 1 1).dens k ≠ 0 →
      (second 4 (2 * 1 - 4) 1 1).convs k = 3) := by
  have r := fun A A' N α : ℝ ↦ nums_dens_rec α
    (fun k : ℕ ↦ if k % 2 = 0 then -(N + ((k / 2 : ℕ) + 1) * α - A) else N + (k / 2 : ℕ) * α)
    fun k ↦ if k % 2 = 0 then 1 else A'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p0, q0, p1, q1, hp, hq⟩ := nums_dens_rec 4
      (fun k : ℕ ↦ if k % 2 = 0 then -((1 : ℝ) + (k / 2 : ℕ) * 1)
        else 1 + ((k / 2 : ℕ) + 1) * 1 - 4) fun k ↦ if k % 2 = 0 then 1 else 4
    refine ⟨by rw [first, hq, hq, hq, hq, q1, q0]; norm_num, fun k hk hd ↦ ?_⟩
    rw [first, break_off (k := 5) (by norm_num) hk hd, GenContFract.conv_eq_num_div_den,
      hp, hp, hp, hp, hq, hq, hq, hq, p1, q1, p0, q0]
    norm_num
  · obtain ⟨p0, q0, p1, q1, hp, hq⟩ := r 4 4 1 1
    refine ⟨by rw [second, hq, hq, hq, q1, q0]; norm_num, fun k hk hd ↦ ?_⟩
    rw [second, break_off (k := 4) (by norm_num) hk hd, GenContFract.conv_eq_num_div_den,
      hp, hp, hp, hq, hq, hq, p1, q1, p0, q0]
    norm_num
  · obtain ⟨p0, q0, p1, q1, hp, hq⟩ := r 4 (2 * 1 - 4) 1 1
    refine ⟨by rw [second, hq, hq, hq, q1, q0]; norm_num, fun k hk hd ↦ ?_⟩
    rw [second, break_off (k := 4) (by norm_num) hk hd, GenContFract.conv_eq_num_div_den,
      hp, hp, hp, hq, hq, hq, p1, q1, p0, q0]
    norm_num

/-! ### The value of § 77 -/

/-- **§ 77**: for `δ = 2α` the fraction `s` breaks off, and is `−3αα/m`. -/
@[euler "E550, 46"]
theorem section_77 {α m : ℝ} (hm : 0 < m) : ∀ n, 1 ≤ n →
    (ofSeq 0 (fun k ↦ (k + 1) ^ 2 * α ^ 2 - (2 * α) ^ 2) fun _ ↦ m).convs n = -3 * α ^ 2 / m := by
  obtain ⟨p0, q0, p1, q1, hp, hq⟩ := nums_dens_rec 0
    (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * α ^ 2 - (2 * α) ^ 2) fun _ ↦ m
  have key : ∀ n, 0 < (ofSeq 0 (fun k ↦ (k + 1) ^ 2 * α ^ 2 - (2 * α) ^ 2)
      fun _ ↦ m).dens (n + 1) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rw [q1]; exact hm
    | one => rw [hq, q1, q0]; norm_num; nlinarith
    | more n h1 h2 =>
      rw [show n + 2 + 1 = n + 1 + 2 by ring, hq]
      refine add_pos_of_pos_of_nonneg (mul_pos hm h2) (mul_nonneg ?_ h1.le)
      have := n.cast_nonneg (α := ℝ)
      have e : ((n + 1 + 1 : ℕ) + 1 : ℝ) ^ 2 * α ^ 2 - (2 * α) ^ 2 = (n + 1) * (n + 5) * α ^ 2 := by
        push_cast; ring
      rw [e]
      positivity
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [break_off (k := 1) (by push_cast; ring) hn (key j).ne', GenContFract.conv_eq_num_div_den,
    p1, q1]
  push_cast
  ring

/-- `∫₀¹ z^(p−1) dz/√(1 − z^(2α))`. -/
noncomputable def J (α p : ℝ) : ℝ := ∫ z in (0 : ℝ)..1, z ^ (p - 1) / √(1 - z ^ (2 * α))

theorem root_pos {α z : ℝ} (hα : 0 < α) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - z ^ (2 * α) :=
  sub_pos.2 (rpow_lt_one hz.1.le hz.2 (by linarith))

theorem J_int_self {α : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun z ↦ z ^ (α - 1) / √(1 - z ^ (2 * α))) volume 0 1 := by
  have h : IntervalIntegrable (fun z ↦ α * (z ^ (α - 1) / √(1 - z ^ (2 * α)))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine integrableOn_deriv_of_nonneg (g := fun z ↦ arcsin (z ^ α)) ?_ (fun z hz ↦ ?_)
      fun z hz ↦ ?_
    · exact (continuous_arcsin.comp (continuous_id.rpow_const fun _ ↦ .inr hα.le)).continuousOn
    · have h1 : z ^ α < 1 := rpow_lt_one hz.1.le hz.2 hα
      have h2 : 0 < z ^ α := rpow_pos_of_pos hz.1 _
      have h3 := (hasDerivAt_arcsin (by linarith) h1.ne).comp z
        (hasDerivAt_rpow_const (p := α) (.inl hz.1.ne'))
      refine HasDerivAt.congr_deriv (f := fun z ↦ arcsin (z ^ α)) h3 ?_
      rw [← rpow_natCast (z ^ α) 2, ← rpow_mul hz.1.le]
      push_cast
      rw [mul_comm α 2]
      ring
    · have := rpow_pos_of_pos hz.1 (α - 1)
      positivity
  simpa [mul_assoc, inv_mul_cancel_left₀ hα.ne'] using h.const_mul α⁻¹

theorem J_int {α p : ℝ} (hα : 0 < α) (hp : α ≤ p) :
    IntervalIntegrable (fun z ↦ z ^ (p - 1) / √(1 - z ^ (2 * α))) volume 0 1 := by
  have h := (J_int_self hα).mul_continuousOn (g := fun z : ℝ ↦ z ^ (p - α))
    (continuous_id.rpow_const fun _ ↦ .inr (by linarith)).continuousOn
  refine h.congr_ae ?_
  rw [Set.uIoc_of_le zero_le_one]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun z hz ↦ ?_)
  simp only
  rw [show p - 1 = α - 1 + (p - α) by ring, rpow_add hz.1]
  ring

theorem J_pos {α p : ℝ} (hα : 0 < α) (hp : α ≤ p) : 0 < J α p :=
  intervalIntegral_pos_of_pos_on (J_int hα hp) (fun _ hz ↦
    div_pos (rpow_pos_of_pos hz.1 _) (sqrt_pos.2 (root_pos hα hz))) one_pos

/-- `(p + α) ∫ z^(p+2α−1) dz/√(1 − z^(2α)) = p ∫ z^(p−1) dz/√(1 − z^(2α))`. -/
theorem J_rec {α p : ℝ} (hα : 0 < α) (hp : α ≤ p) : (p + α) * J α (p + 2 * α) = p * J α p := by
  have i1 := (J_int hα hp).const_mul p
  have i2 := (J_int hα (p := p + 2 * α) (by linarith)).const_mul (p + α)
  have h := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun z ↦ z ^ p * √(1 - z ^ (2 * α))) ?_ (fun z hz ↦ ?_) (i1.sub i2)
  · rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    simp only [one_rpow, sub_self, sqrt_zero, mul_zero, zero_rpow (by linarith : p ≠ 0),
      zero_mul] at h
    rw [J, J]
    linarith
  · exact ((continuous_id.rpow_const fun _ ↦ .inr (by linarith)).mul
      (continuous_const.sub
        (continuous_id.rpow_const fun _ ↦ .inr (by linarith))).sqrt).continuousOn
  · have h0 := root_pos hα hz
    have hs := sqrt_pos.2 h0
    have d1 := hasDerivAt_rpow_const (x := z) (p := p) (.inl hz.1.ne')
    have d2 := ((hasDerivAt_rpow_const (x := z) (p := 2 * α) (.inl hz.1.ne')).const_sub 1).sqrt
      h0.ne'
    convert d1.mul d2 using 1
    have e1 : z ^ (p + 2 * α - 1) = z ^ (p - 1) * z ^ (2 * α) := by
      rw [← rpow_add hz.1]; ring_nf
    have e2 : z ^ p * z ^ (2 * α - 1) = z ^ (p - 1) * z ^ (2 * α) := by
      rw [← rpow_add hz.1, ← rpow_add hz.1]; ring_nf
    have e3 := sq_sqrt h0.le
    rw [e1]
    clear e1 d1 d2 h0
    generalize √(1 - z ^ (2 * α)) = r at *
    generalize z ^ (2 * α) = X at *
    generalize z ^ (2 * α - 1) = Y at *
    field_simp
    linear_combination -(z ^ (p - 1) * p) * e3 + α * e2

/-- **§ 77** does not hold for `δ = 2α`: with Euler's `P` and `Q`, the formula
`((m − α + δ)Q − (m − α − δ)P)/(P − Q)` gives `−3αα/(m − α)`, and not `−3αα/m`. -/
@[euler "E550, 46"]
theorem section_77_integrals {α m P Q : ℝ} (hα : 0 < α) (hm : 6 * α ≤ m)
    (hP : P = J α (m / 2 - 2 * α)) (hQ : Q = J α (m / 2 + 2 * α)) :
    ((m - α + 2 * α) * Q - (m - α - 2 * α) * P) / (P - Q) = -3 * α ^ 2 / (m - α) ∧
      -3 * α ^ 2 / (m - α) ≠ -3 * α ^ 2 / m := by
  have h1 := J_rec hα (p := m / 2 - 2 * α) (by linarith)
  have h2 := J_rec hα (p := m / 2) (by linarith)
  rw [show m / 2 - 2 * α + 2 * α = m / 2 by ring, ← hP] at h1
  rw [← hQ] at h2
  have hP0 : 0 < P := hP ▸ J_pos hα (by linarith)
  have a1 : 0 < m / 2 - α := by linarith
  have a2 : 0 < m / 2 + α := by linarith
  have a3 : 0 < m - α := by linarith
  have e : Q * ((m - 2 * α) * (m + 2 * α)) = m * (m - 4 * α) * P := by
    linear_combination 2 * (m - 2 * α) * h2 + 2 * m * h1
  have b1 : 0 < (m - 2 * α) * (m + 2 * α) := by nlinarith
  have hQ' : Q = m * (m - 4 * α) * P / ((m - 2 * α) * (m + 2 * α)) := by
    rw [eq_div_iff b1.ne']; exact e
  have hPQ : P - Q ≠ 0 := by
    have : (P - Q) * ((m - 2 * α) * (m + 2 * α)) = 4 * α * (m - α) * P := by
      linear_combination -e
    intro h0
    rw [h0, zero_mul] at this
    exact absurd this (by positivity)
  constructor
  · rw [div_eq_div_iff hPQ a3.ne']
    refine mul_right_cancel₀ b1.ne' ?_
    linear_combination ((m + α) * (m - α) - 3 * α ^ 2) * e
  · intro h
    rw [div_eq_div_iff a3.ne' (by linarith)] at h
    nlinarith [mul_pos hα (pow_pos hα 2)]

/-- **§ 77, put right**: with `(m + α)/2` for `m/2` in the exponents and `m` for `m − α` in the
formula, the integrals give `−3αα/m`, as the fraction does. -/
@[euler "E550, 46"]
theorem section_77_right {α m P Q : ℝ} (hα : 0 < α) (hm : 5 * α ≤ m)
    (hP : P = J α ((m + α) / 2 - 2 * α)) (hQ : Q = J α ((m + α) / 2 + 2 * α)) :
    ((m + 2 * α) * Q - (m - 2 * α) * P) / (P - Q) = -3 * α ^ 2 / m := by
  have := (section_77_integrals (m := m + α) hα (by linarith) hP hQ).1
  rw [show m + α - α = m by ring] at this
  exact this

/-! ### The integrals of § 77 for every admissible `m` -/

/-- `∫₀¹ z^(p−1) dz/√(1 − z^(2α))` exists for every `p > 0`. -/
theorem J_int_of_pos {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    IntervalIntegrable (fun z ↦ z ^ (p - 1) / √(1 - z ^ (2 * α))) volume 0 1 := by
  have h1 : IntervalIntegrable (fun z ↦ z ^ (p - 1) / √(1 - z ^ (2 * α))) volume 0 (1 / 2) := by
    have hc : ContinuousOn (fun z : ℝ ↦ (√(1 - z ^ (2 * α)))⁻¹) (Set.uIcc 0 (1 / 2)) := by
      refine ContinuousOn.inv₀ (Continuous.continuousOn ?_) fun z hz ↦ ?_
      · exact (continuous_const.sub (continuous_id.rpow_const fun _ ↦ .inr (by linarith))).sqrt
      · rw [Set.uIcc_of_le (by norm_num)] at hz
        have : z ^ (2 * α) < 1 := rpow_lt_one hz.1 (by linarith [hz.2]) (by linarith)
        exact (sqrt_pos.2 (by linarith)).ne'
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2)
      (by linarith : -1 < p - 1)).mul_continuousOn hc
    simpa [div_eq_mul_inv] using this
  have h2 : IntervalIntegrable (fun z ↦ z ^ (p - 1) / √(1 - z ^ (2 * α))) volume (1 / 2) 1 := by
    have hs := (J_int_self hα).mono_set (c := 1 / 2) (d := 1) (by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
    have hc : ContinuousOn (fun z : ℝ ↦ z ^ (p - α)) (Set.uIcc (1 / 2) 1) := fun z hz ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hz
      have hz0 : (0 : ℝ) < z := by linarith [hz.1]
      exact (continuousAt_id.rpow_const (.inl (ne_of_gt hz0))).continuousWithinAt
    refine (hs.mul_continuousOn hc).congr_ae ?_
    rw [Set.uIoc_of_le (by norm_num)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun z hz ↦ ?_)
    have hz0 : 0 < z := by linarith [hz.1]
    simp only
    rw [show p - 1 = α - 1 + (p - α) by ring, rpow_add hz0]
    ring
  exact h1.trans h2

/-- `∫₀¹ z^(p−1) dz/√(1 − z^(2α))` does not exist for `p ≤ 0`. -/
theorem J_not_int {α p : ℝ} (hα : 0 < α) (hp : p ≤ 0) :
    ¬ IntervalIntegrable (fun z ↦ z ^ (p - 1) / √(1 - z ^ (2 * α))) volume 0 1 := by
  intro h
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  have h' : MeasureTheory.IntegrableOn (fun z : ℝ ↦ z ^ (p - 1)) (Set.Ioo 0 1) := by
    refine h.mono' (measurable_id.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h0 := root_pos hα hz
    have hr := rpow_pos_of_pos hz.1 (p - 1)
    rw [Real.norm_of_nonneg hr.le]
    have h3 := rpow_pos_of_pos hz.1 (2 * α)
    exact le_div_self hr.le (sqrt_pos.2 h0)
      ((sqrt_le_sqrt (by linarith : 1 - z ^ (2 * α) ≤ 1)).trans_eq sqrt_one)
  have := (integrableOn_Ioo_rpow_iff one_pos).1 h'
  linarith

/-- The integral exists exactly for `p > 0`. -/
theorem J_int_iff {α p : ℝ} (hα : 0 < α) :
    IntervalIntegrable (fun z ↦ z ^ (p - 1) / √(1 - z ^ (2 * α))) volume 0 1 ↔ 0 < p :=
  ⟨fun h ↦ not_le.1 fun hp ↦ J_not_int hα hp h, J_int_of_pos hα⟩

theorem J_pos_of_pos {α p : ℝ} (hα : 0 < α) (hp : 0 < p) : 0 < J α p :=
  intervalIntegral_pos_of_pos_on (J_int_of_pos hα hp) (fun _ hz ↦
    div_pos (rpow_pos_of_pos hz.1 _) (sqrt_pos.2 (root_pos hα hz))) one_pos

/-- `(p + α) ∫ z^(p+2α−1) dz/√(1 − z^(2α)) = p ∫ z^(p−1) dz/√(1 − z^(2α))`, for every `p > 0`. -/
theorem J_rec_of_pos {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    (p + α) * J α (p + 2 * α) = p * J α p := by
  have i1 := (J_int_of_pos hα hp).const_mul p
  have i2 := (J_int_of_pos hα (p := p + 2 * α) (by linarith)).const_mul (p + α)
  have h := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun z ↦ z ^ p * √(1 - z ^ (2 * α))) ?_ (fun z hz ↦ ?_) (i1.sub i2)
  · rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    simp only [one_rpow, sub_self, sqrt_zero, mul_zero, zero_rpow hp.ne', zero_mul] at h
    rw [J, J]
    linarith
  · exact ((continuous_id.rpow_const fun _ ↦ .inr hp.le).mul
      (continuous_const.sub
        (continuous_id.rpow_const fun _ ↦ .inr (by linarith))).sqrt).continuousOn
  · have h0 := root_pos hα hz
    have d1 := hasDerivAt_rpow_const (x := z) (p := p) (.inl hz.1.ne')
    have d2 := ((hasDerivAt_rpow_const (x := z) (p := 2 * α) (.inl hz.1.ne')).const_sub 1).sqrt
      h0.ne'
    convert d1.mul d2 using 1
    have e1 : z ^ (p + 2 * α - 1) = z ^ (p - 1) * z ^ (2 * α) := by
      rw [← rpow_add hz.1]; ring_nf
    have e2 : z ^ p * z ^ (2 * α - 1) = z ^ (p - 1) * z ^ (2 * α) := by
      rw [← rpow_add hz.1, ← rpow_add hz.1]; ring_nf
    have e3 := sq_sqrt h0.le
    have hs := sqrt_pos.2 h0
    rw [e1]
    clear e1 d1 d2 h0
    generalize √(1 - z ^ (2 * α)) = r at *
    generalize z ^ (2 * α) = X at *
    generalize z ^ (2 * α - 1) = Y at *
    field_simp
    linear_combination -(z ^ (p - 1) * p) * e3 + α * e2

/-- **§ 77**, for every `m` for which Euler's `P` exists: `P = ∫ z^(m/2−2α−1) dz/√(1 − z^(2α))`
exists exactly for `m > 4α`, and then, for `δ = 2α`, the formula
`((m − α + δ)Q − (m − α − δ)P)/(P − Q)` gives `−3αα/(m − α)`, and not `−3αα/m`. -/
@[euler "E550, 46"]
theorem section_77_integrals_of_lt {α m P Q : ℝ} (hα : 0 < α) :
    (IntervalIntegrable (fun z ↦ z ^ (m / 2 - 2 * α - 1) / √(1 - z ^ (2 * α))) volume 0 1 ↔
      4 * α < m) ∧
    (4 * α < m → P = J α (m / 2 - 2 * α) → Q = J α (m / 2 + 2 * α) →
      ((m - α + 2 * α) * Q - (m - α - 2 * α) * P) / (P - Q) = -3 * α ^ 2 / (m - α) ∧
        -3 * α ^ 2 / (m - α) ≠ -3 * α ^ 2 / m) := by
  refine ⟨by rw [J_int_iff hα]; constructor <;> intro h <;> linarith, fun hm hP hQ ↦ ?_⟩
  have h1 := J_rec_of_pos hα (p := m / 2 - 2 * α) (by linarith)
  have h2 := J_rec_of_pos hα (p := m / 2) (by linarith)
  rw [show m / 2 - 2 * α + 2 * α = m / 2 by ring, ← hP] at h1
  rw [← hQ] at h2
  have hP0 : 0 < P := hP ▸ J_pos_of_pos hα (by linarith)
  have a3 : 0 < m - α := by linarith
  have e : Q * ((m - 2 * α) * (m + 2 * α)) = m * (m - 4 * α) * P := by
    linear_combination 2 * (m - 2 * α) * h2 + 2 * m * h1
  have b1 : 0 < (m - 2 * α) * (m + 2 * α) := mul_pos (by linarith) (by linarith)
  have hPQ : P - Q ≠ 0 := by
    have : (P - Q) * ((m - 2 * α) * (m + 2 * α)) = 4 * α * (m - α) * P := by
      linear_combination -e
    intro h0
    rw [h0, zero_mul] at this
    exact absurd this (by positivity)
  constructor
  · rw [div_eq_div_iff hPQ a3.ne']
    refine mul_right_cancel₀ b1.ne' ?_
    linear_combination ((m + α) * (m - α) - 3 * α ^ 2) * e
  · intro h
    rw [div_eq_div_iff a3.ne' (by linarith)] at h
    nlinarith [mul_pos hα (pow_pos hα 2)]

/-- **§ 77, put right**, for every `m` for which the corrected `P` exists: with `(m + α)/2` for
`m/2` in the exponents, `P = ∫ z^((m+α)/2−2α−1) dz/√(1 − z^(2α))` exists exactly for `m > 3α`, and
then, for `δ = 2α`, `((m + δ)Q − (m − δ)P)/(P − Q)` is `−3αα/m`, the value of the fraction. -/
@[euler "E550, 46"]
theorem section_77_right_of_lt {α m P Q : ℝ} (hα : 0 < α) :
    (IntervalIntegrable (fun z ↦ z ^ ((m + α) / 2 - 2 * α - 1) / √(1 - z ^ (2 * α))) volume 0 1 ↔
      3 * α < m) ∧
    (3 * α < m → P = J α ((m + α) / 2 - 2 * α) → Q = J α ((m + α) / 2 + 2 * α) →
      ((m + 2 * α) * Q - (m - 2 * α) * P) / (P - Q) = -3 * α ^ 2 / m) := by
  refine ⟨by rw [J_int_iff hα]; constructor <;> intro h <;> linarith, fun hm hP hQ ↦ ?_⟩
  have := ((section_77_integrals_of_lt (m := m + α) hα).2 (by linarith) hP hQ).1
  rw [show m + α - α = m by ring] at this
  exact this

/-! ### The equality of § 43, put right, for every `A`, `N`, `α` -/

/-- **§ 43, put right, whatever numbers are taken for `A`, `N`, `α`**: if `t k` are the tails of the
first fraction, `t k = A − (N + kα)/(1 + (N + (k+1)α − A)/t (k+1))`, then `t k − A + α` are the
tails of the second with `2α − A` at the heads of its levels,
`t k − A + α = 2α − A − (N + (k+1)α − A)/(1 + (N + kα)/(t (k+1) − A + α))`, and the second has the
same value: `t 0 = α − (N + α − A)/(1 + N/(t 1 − A + α))`, where no denominator is zero. -/
@[euler "E550, 27"]
theorem section_43_tails {A N α : ℝ} {t : ℕ → ℝ}
    (ht : ∀ k : ℕ, t k = A - (N + k * α) / (1 + (N + (k + 1) * α - A) / t (k + 1)))
    (h0 : ∀ k, t k ≠ 0) (h1 : ∀ k, t k - A + α ≠ 0)
    (h2 : ∀ k : ℕ, t (k + 1) + N + (k + 1) * α - A ≠ 0) :
    (∀ k : ℕ, t k - A + α =
      2 * α - A - (N + (k + 1) * α - A) / (1 + (N + k * α) / (t (k + 1) - A + α))) ∧
    t 0 = α - (N + α - A) / (1 + N / (t 1 - A + α)) := by
  have key : ∀ k : ℕ, t k - A + α =
      2 * α - A - (N + (k + 1) * α - A) / (1 + (N + k * α) / (t (k + 1) - A + α)) := by
    intro k
    have a0 := h0 (k + 1)
    have a1 := h1 (k + 1)
    have a2 := h2 k
    rw [ht k, one_add_div a0, one_add_div a1, div_div_eq_mul_div, div_div_eq_mul_div]
    have c1 : t (k + 1) + (N + (k + 1) * α - A) ≠ 0 := fun h ↦ a2 (by linarith)
    rw [show t (k + 1) - A + α + (N + k * α) = t (k + 1) + (N + (k + 1) * α - A) by ring,
      div_eq_mul_inv, div_eq_mul_inv]
    have hI := mul_inv_cancel₀ c1
    generalize (t (k + 1) + (N + (k + 1) * α - A))⁻¹ = I at hI ⊢
    linear_combination (α - A) * hI
  refine ⟨key, ?_⟩
  have := key 0
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at this
  linarith

/-! ### The slip of § 52, and § 57 -/

/-- **§ 52, put right**: with `γ = δ(2β − δ)`, as for `δ = β + √(ββ − γ)`, the substitution
`xx = αn − α + δ + (−α − 2β + 2δ)(αn − α + δ)/X`, `yy = αn + δ + (−α − 2β + 2δ)(αn + δ)/Y`
turns `xxyy = ααnn + 2αβn + γ` into
`(X + αn − α + δ)(Y + αn − α + δ) = ααnn + α(2β − α)n + (δ − α)(2β − δ)`, and back (for `X`, `Y`,
`αn + δ` and `−α − 2β + 2δ` not zero). Euler has `Y + αn + δ` in the second factor, and his
equation is not the one that follows: for `α = 1`, `β = γ = δ = 0`, `n = 2`, `X = 3`, `Y = −1/2`
the first holds and his does not. -/
@[euler "E550, 32"]
theorem section_52 :
    (∀ {α β γ δ n X Y : ℝ}, X ≠ 0 → Y ≠ 0 → α * n + δ ≠ 0 → -α - 2 * β + 2 * δ ≠ 0 →
      γ = δ * (2 * β - δ) →
      ((α * n - α + δ + (-α - 2 * β + 2 * δ) * (α * n - α + δ) / X) *
          (α * n + δ + (-α - 2 * β + 2 * δ) * (α * n + δ) / Y) =
        α ^ 2 * n ^ 2 + 2 * α * β * n + γ ↔
      (X + α * n - α + δ) * (Y + α * n - α + δ) =
        α ^ 2 * n ^ 2 + α * (2 * β - α) * n + (δ - α) * (2 * β - δ))) ∧
    ((1 * 2 - 1 + 0 + (-1 - 2 * 0 + 2 * 0) * (1 * 2 - 1 + 0) / 3) *
        (1 * 2 + 0 + (-1 - 2 * 0 + 2 * 0) * (1 * 2 + 0) / (-1 / 2)) =
      (1 : ℝ) ^ 2 * 2 ^ 2 + 2 * 1 * 0 * 2 + 0 ∧
    (3 + 1 * 2 - 1 + 0) * (-1 / 2 + 1 * 2 + 0) ≠
      (1 : ℝ) ^ 2 * 2 ^ 2 + 1 * (2 * 0 - 1) * 2 + (0 - 1) * (2 * 0 - 0)) := by
  refine ⟨fun {α β γ δ n X Y} hX hY hn hk hγ ↦ ?_, by norm_num, by norm_num⟩
  subst hγ
  have hM : α * n + δ = α * n - α + δ + α := by ring
  have e1 : α ^ 2 * n ^ 2 + 2 * α * β * n + δ * (2 * β - δ) =
      (α * n - α + δ + α) * (α * n - α + δ - (-α - 2 * β + 2 * δ)) := by ring
  have e2 : α ^ 2 * n ^ 2 + α * (2 * β - α) * n + (δ - α) * (2 * β - δ) =
      (α * n - α + δ) * (α * n - α + δ - (-α - 2 * β + 2 * δ)) := by ring
  rw [hM] at hn ⊢
  rw [e1, e2, show X + α * n - α + δ = X + (α * n - α + δ) by ring,
    show Y + α * n - α + δ = Y + (α * n - α + δ) by ring]
  generalize α * n - α + δ = L at *
  generalize -α - 2 * β + 2 * δ = k at *
  have ex : L + k * L / X = L * (X + k) / X := by field_simp
  have ey : L + α + k * (L + α) / Y = (L + α) * (Y + k) / Y := by field_simp
  rw [ex, ey, div_mul_div_comm, div_eq_iff (mul_ne_zero hX hY)]
  constructor
  · intro h
    have : (L + α) * k * ((X + L) * (Y + L) - L * (L - k)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (mul_ne_zero hn hk)
    · linear_combination h'
  · intro h
    linear_combination (L + α) * k * h

/-- **§ 57** is false. Take `γ = ββ`, so that `δ = β + √(ββ − γ) = β`, and the lower value
`g = 2β − δ`: the fraction
`xx = αn − α + δ + (α + 2β − 2δ)(αn − α + δ)/(2αn − 2α + δ + g − (2β − 2g)(αn − α + g)/(⋯))`
breaks off, whatever follows, at `αn − α/2 + β`, and the product of this and of its value for
`n + 1` is `(αn + β)² − αα/4`, not `ααnn + 2αβn + γ`. -/
@[euler "E550, 35"]
theorem section_57 {α β γ δ g n : ℝ} (hα : α ≠ 0) (hn : α * n - α + β ≠ 0) (hγ : γ = β ^ 2)
    (hδ : δ = β + √(β ^ 2 - γ)) (hg : g = 2 * β - δ) {a b : ℕ → ℝ}
    (a0 : a 0 = (α + 2 * β - 2 * δ) * (α * n - α + δ)) (b0 : b 0 = 2 * α * n - 2 * α + δ + g)
    (a1 : a 1 = -((2 * β - 2 * g) * (α * n - α + g))) :
    (∀ k, 1 ≤ k → (ofSeq (α * n - α + δ) a b).dens k ≠ 0 →
      (ofSeq (α * n - α + δ) a b).convs k = α * n - α / 2 + β) ∧
    (α * n - α / 2 + β) * (α * (n + 1) - α / 2 + β) ≠ α ^ 2 * n ^ 2 + 2 * α * β * n + γ := by
  have hδ' : δ = β := by rw [hδ, hγ, sub_self, sqrt_zero, add_zero]
  subst hδ' hγ
  have hg' : g = δ := by rw [hg]; ring
  subst hg'
  refine ⟨fun k hk hd ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨-, -, p1, q1, -⟩ := nums_dens_rec (α * n - α + g) a b
    rw [break_off (by rw [a1]; ring) hk hd, GenContFract.conv_eq_num_div_den, p1, q1, a0, b0]
    have : 2 * α * n - 2 * α + g + g ≠ 0 := fun h ↦ hn (by linarith)
    rw [div_eq_iff this]
    ring
  · have : α ^ 2 = 0 := by linarith
    exact hα (pow_eq_zero_iff two_ne_zero |>.1 this)

/-! ### Two more cases of § 77 in which the fraction breaks off -/

/-- **§ 77, put right, for `δ = α`**: the fraction `s` is `0` at once, and for every `m > α` the
integrals `P`, `Q` with `(m + α)/2` for `m/2` give `((m + δ)Q − (m − δ)P)/(P − Q) = 0`. -/
@[euler "E550, 46"]
theorem section_77_right_one {α m P Q : ℝ} (hα : 0 < α) (hm : α < m)
    (hP : P = J α ((m + α) / 2 - α)) (hQ : Q = J α ((m + α) / 2 + α)) :
    (∀ n, (ofSeq 0 (fun k ↦ (k + 1) ^ 2 * α ^ 2 - α ^ 2) fun _ ↦ m).convs n = 0) ∧
      ((m + α) * Q - (m - α) * P) / (P - Q) = 0 := by
  obtain ⟨p0, q0, -, q1, -, hq⟩ := nums_dens_rec 0
    (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * α ^ 2 - α ^ 2) fun _ ↦ m
  have key : ∀ n, 0 < (ofSeq 0 (fun k ↦ (k + 1) ^ 2 * α ^ 2 - α ^ 2) fun _ ↦ m).dens n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rw [q0]; exact one_pos
    | one => rw [q1]; linarith
    | more n h1 h2 =>
      rw [hq]
      refine add_pos_of_pos_of_nonneg (mul_pos (by linarith) h2) (mul_nonneg ?_ h1.le)
      have := n.cast_nonneg (α := ℝ)
      have e : ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * α ^ 2 - α ^ 2 = (n + 1) * (n + 3) * α ^ 2 := by
        push_cast; ring
      rw [e]
      positivity
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [break_off (k := 0) (by push_cast; ring) (Nat.zero_le n) (key n).ne',
      GenContFract.conv_eq_num_div_den, p0, q0, zero_div]
  · have h1 := J_rec_of_pos hα (p := (m + α) / 2 - α) (by linarith)
    rw [show (m + α) / 2 - α + 2 * α = (m + α) / 2 + α by ring, ← hP, ← hQ] at h1
    rw [div_eq_zero_iff]
    left
    linear_combination 2 * h1

/-- **§ 77, put right, for `δ = 3α`**: the fraction `s` breaks off and is
`−8ααm/(mm − 5αα)`; for every `m > 5α` the integrals `P`, `Q` with `(m + α)/2` for `m/2` give
the same value by `((m + δ)Q − (m − δ)P)/(P − Q)`. -/
@[euler "E550, 46"]
theorem section_77_right_three {α m P Q : ℝ} (hα : 0 < α) (hm : 5 * α < m)
    (hP : P = J α ((m + α) / 2 - 3 * α)) (hQ : Q = J α ((m + α) / 2 + 3 * α)) :
    (∀ n, 2 ≤ n → (ofSeq 0 (fun k ↦ (k + 1) ^ 2 * α ^ 2 - (3 * α) ^ 2) fun _ ↦ m).convs n =
      -8 * α ^ 2 * m / (m ^ 2 - 5 * α ^ 2)) ∧
      ((m + 3 * α) * Q - (m - 3 * α) * P) / (P - Q) = -8 * α ^ 2 * m / (m ^ 2 - 5 * α ^ 2) := by
  have hm2 : 0 < m ^ 2 - 5 * α ^ 2 := by nlinarith
  obtain ⟨p0, q0, p1, q1, hp, hq⟩ := nums_dens_rec 0
    (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 * α ^ 2 - (3 * α) ^ 2) fun _ ↦ m
  have d2 : (ofSeq 0 (fun k ↦ (k + 1) ^ 2 * α ^ 2 - (3 * α) ^ 2) fun _ ↦ m).dens 2 =
      m ^ 2 - 5 * α ^ 2 := by
    rw [hq, q1, q0]; push_cast; ring
  have key : ∀ n, 0 < (ofSeq 0 (fun k ↦ (k + 1) ^ 2 * α ^ 2 - (3 * α) ^ 2)
      fun _ ↦ m).dens (n + 2) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => rw [d2]; exact hm2
    | one =>
      rw [hq, d2]
      push_cast
      nlinarith [q1]
    | more n h1 h2 =>
      rw [show n + 2 + 2 = n + 2 + 0 + 2 by ring, hq]
      refine add_pos_of_pos_of_nonneg (mul_pos (by linarith) h2) (mul_nonneg ?_ h1.le)
      have := n.cast_nonneg (α := ℝ)
      have e : ((n + 2 + 0 + 1 : ℕ) + 1 : ℝ) ^ 2 * α ^ 2 - (3 * α) ^ 2 =
          (n + 1) * (n + 7) * α ^ 2 := by
        push_cast; ring
      rw [e]
      positivity
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    rw [break_off (k := 2) (by push_cast; ring) hn (key j).ne', GenContFract.conv_eq_num_div_den,
      hp, p1, p0, d2]
    push_cast
    ring
  · have h1 := J_rec_of_pos hα (p := (m + α) / 2 - 3 * α) (by linarith)
    have h2 := J_rec_of_pos hα (p := (m + α) / 2 - α) (by linarith)
    have h3 := J_rec_of_pos hα (p := (m + α) / 2 + α) (by linarith)
    rw [show (m + α) / 2 - 3 * α + 2 * α = (m + α) / 2 - α by ring, ← hP] at h1
    rw [show (m + α) / 2 - α + 2 * α = (m + α) / 2 + α by ring] at h2
    rw [show (m + α) / 2 + α + 2 * α = (m + α) / 2 + 3 * α by ring, ← hQ] at h3
    have hP0 : 0 < P := hP ▸ J_pos_of_pos hα (by linarith)
    set c := (m + α) / 2 with hc
    have e : Q * ((m - 3 * α) * (m + α) * (m + 5 * α)) =
        (m - 5 * α) * (m - α) * (m + 3 * α) * P := by
      rw [show m = 2 * c - α by rw [hc]; ring]
      linear_combination 8 * (c * (c - 2 * α) * h3 + (c + α) * (c - 2 * α) * h2 +
        (c + α) * (c - α) * h1)
    have b1 : 0 < (m - 3 * α) * (m + α) * (m + 5 * α) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hPQ : P - Q ≠ 0 := by
      have : (P - Q) * ((m - 3 * α) * (m + α) * (m + 5 * α)) =
          6 * α * (m ^ 2 - 5 * α ^ 2) * P := by
        linear_combination -e
      intro h0
      rw [h0, zero_mul] at this
      exact absurd this (by positivity)
    rw [div_eq_div_iff hPQ hm2.ne']
    refine mul_right_cancel₀ b1.ne' ?_
    linear_combination ((m + 3 * α) * (m ^ 2 - 5 * α ^ 2) - 8 * α ^ 2 * m) * e

end Euler.E550
