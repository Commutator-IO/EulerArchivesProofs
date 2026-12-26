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

**Limits.** The corrected forms are proved only for the cases named, and the integrals for
`m ≥ 6α`. After a fraction has broken off, convergents with the denominator zero are left out.
The slip of § 52, from which § 57 is false, is told in the transcription.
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

end Euler.E550
