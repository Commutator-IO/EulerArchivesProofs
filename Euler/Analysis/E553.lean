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
# Euler, E553: continued fractions called equal (pp. 85–120)

Leonhard Euler, « Observationes analyticae », Opuscula analytica 1 (1783), pp. 85–120.

**What the pages state.** The fraction `f(n) = 1 + n/(2 + (n + 1)/(3 + (n + 2)/(4 + ⋯)))` is
`1/(e − 2)` for `n = 1`, `e − 1` for `n = 2`, and rational from `n = 3` on (§ 1). More generally
`I = a + f/(a + b + (f + bh)/(a + 2b + (f + 2bh)/(a + 3b + ⋯)))` is said to be equal to three others
(§ 17), among them `II = (f − bh)/(b − a + (f − 2bh)/(2b − a + (f − 3bh)/(3b − a + ⋯)))` and
`III = a + h + (f − (a + b)h − hh)/(a + b + 2h + (f − (a + 2b)h − hh)/(a + 2b + 2h + ⋯))`.
In § 29 a fraction with four parameters is said to have the value `α`.

**What this file proves.** The values of `f(1)` and `f(2)` (`section_1_one`, `section_1_two`). For
positive `a`, `b`, `h`, when `III` breaks off, `I` converges to the value of `III` (`section_14`),
as Euler says in § 14; so the values printed for `n = 3, …, 8` are right (`section_1`). But `I` and
`II` are not equal (`section_17`): for `a = −1/2`, `b = h = 1`, `f = 2` all convergents of `II`
after the first are `2/3`, and those of `I` are above `0.68` from the fourth on. Nor is the value
in § 29 always `α` (`section_29`): for `α = 1`, `β = −2`, `γ = 3`, `δ = 1` the fraction is `1/5`.

**Limits.** That `I = III` is proved only where `III` breaks off. For the fourth fraction, and for
the conditions under which the others are equal, see the notes of the transcription.
-/

namespace Euler.E553

open Filter Topology Real ContFrac MeasureTheory intervalIntegral

/-! ### The first fraction and the third -/

/-- The first of the four fractions of § 17. -/
@[euler "E553, 102"]
noncomputable def I (a b f h : ℝ) : GenContFract ℝ :=
  ofSeq a (fun k ↦ f + k * b * h) fun k ↦ a + (k + 1) * b

/-- The first fraction converges to `t 0` when its tails `t k` are known and positive. -/
theorem tendsto_I {a b f h : ℝ} (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (hh : 0 < h) {t : ℕ → ℝ}
    (ht : ∀ k, 0 < t k) (e : ∀ k : ℕ, t k = a + k * b + (f + k * b * h) / t (k + 1)) :
    Tendsto (I a b f h).convs atTop (𝓝 (t 0)) := by
  have := tendsto_of_pos_tails (a := fun k : ℕ ↦ f + k * b * h) (c := fun k : ℕ ↦ a + k * b)
    (t := t)
    (fun k ↦ by positivity) (fun k ↦ by positivity) ?_ ht e
  · simpa [I] using this
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 * h + 2 * f / b) / b)
  filter_upwards [eventually_ge_atTop K] with k hk
  have h1 : 2 * h + 2 * f / b ≤ (k + 1) * b := by
    have : (K : ℝ) ≤ k + 1 := by exact_mod_cast hk.trans k.le_succ
    exact (div_le_iff₀ hb).1 (hK.trans this)
  have h2 : b ≤ (k + 1) * b := le_mul_of_one_le_left hb.le (by linarith [k.cast_nonneg (α := ℝ)])
  have h3 : 2 * f ≤ (k + 1) * b * (2 * f / b) := by
    rw [mul_div_assoc', le_div_iff₀ hb]
    nlinarith
  have h4 : 0 < (k + 1) * b := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 h4.le, mul_pos ha h4, mul_pos ha hb, mul_pos ha ha]

/-- The value of the third fraction of § 17 when `f = (a + (i + 1)b)h + hh`, so that it breaks off:
`a + h + ibh/(a + b + 2h + (i − 1)bh/(a + 2b + 2h + ⋯ ))`. -/
@[euler "E553, 100"]
noncomputable def III (b h : ℝ) : ℕ → ℝ → ℝ
  | 0, a => a + h
  | i + 1, a => a + h + (i + 1) * b * h / (III b h i (a + b) + h)

theorem III_pos {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (i : ℕ) :
    ∀ {a : ℝ}, 0 < a → 0 < III b h i a := by
  induction i with
  | zero => intro a ha; rw [III]; positivity
  | succ i ih =>
    intro a ha
    have := ih (add_pos ha hb)
    rw [III]
    positivity

theorem III_rec {b h : ℝ} (hb : 0 < b) (hh : 0 < h) (i : ℕ) : ∀ {a : ℝ}, 0 < a →
    III b h i a * III b h i (a + b) = a * III b h i (a + b) + ((a + (i + 1) * b) * h + h ^ 2) := by
  induction i with
  | zero => intro a _; rw [III, III]; push_cast; ring
  | succ i ih =>
    intro a ha
    have e := ih (add_pos ha hb)
    have h1 := III_pos hb hh i (add_pos ha hb)
    have h2 := III_pos hb hh i (add_pos (add_pos ha hb) hb)
    rw [III, III]
    generalize III b h i (a + b) = U at *
    generalize III b h i (a + b + b) = V at *
    have h3 : U + h ≠ 0 := by positivity
    have h4 : V + h ≠ 0 := by positivity
    push_cast
    field_simp
    linear_combination -(i + 1) * b * h * e

/-- **§ 14**: where the third fraction breaks off, for `f = (a + ib)h + hh`, `i = 1, 2, …`, the
first converges to its value. -/
@[euler "E553, 100"]
theorem section_14 {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (i : ℕ) :
    Tendsto (I a b ((a + (i + 1) * b) * h + h ^ 2) h).convs atTop (𝓝 (III b h i a)) := by
  have := tendsto_I ha hb (f := (a + (i + 1) * b) * h + h ^ 2) (by positivity) hh
    (t := fun k ↦ III b h i (a + k * b)) (fun k ↦ III_pos hb hh i (by positivity)) fun k ↦ ?_
  · simpa using this
  have hk : 0 < a + k * b := by positivity
  have e := III_rec hb hh i hk
  have h1 := (III_pos hb hh i (add_pos hk hb)).ne'
  push_cast
  rw [show a + (k + 1) * b = a + k * b + b by ring]
  field_simp
  linear_combination e

/-! ### The values of § 1 -/

/-- **§ 1**: the fraction `f(n) = 1 + n/(2 + (n + 1)/(3 + ⋯))`. -/
@[euler "E553, 85"]
noncomputable def F (n : ℝ) : GenContFract ℝ := I 1 1 n 1

/-- **§ 1**: the rational values, for `n = 3, …, 8`. -/
@[euler "E553, 86"]
theorem section_1 : Tendsto (F 3).convs atTop (𝓝 2) ∧ Tendsto (F 4).convs atTop (𝓝 (9 / 4)) ∧
    Tendsto (F 5).convs atTop (𝓝 (52 / 21)) ∧ Tendsto (F 6).convs atTop (𝓝 (365 / 136)) ∧
    Tendsto (F 7).convs atTop (𝓝 (3006 / 1045)) ∧
    Tendsto (F 8).convs atTop (𝓝 (28357 / 9276)) := by
  have key := fun i ↦ section_14 one_pos one_pos one_pos i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert key 0 using 2; norm_num [F, III]
  · convert key 1 using 2; norm_num [F, III]
  · convert key 2 using 2; norm_num [F, III]
  · convert key 3 using 2; norm_num [F, III]
  · convert key 4 using 2; norm_num [F, III]
  · convert key 5 using 2; norm_num [F, III]

/-- `∫₀¹ xᵏ eˣ dx`. -/
noncomputable def z (k : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ k * exp x

theorem z_int (k : ℕ) : IntervalIntegrable (fun x ↦ x ^ k * exp x) volume 0 1 :=
  (by fun_prop : Continuous fun x : ℝ ↦ x ^ k * exp x).intervalIntegrable _ _

theorem z_pos (k : ℕ) : 0 < z k :=
  intervalIntegral_pos_of_pos_on (z_int k)
    (fun x hx ↦ mul_pos (pow_pos hx.1 _) (exp_pos x)) one_pos

theorem z_zero : z 0 = exp 1 - 1 := by simp [z]

theorem z_succ (k : ℕ) : z (k + 1) = exp 1 - (k + 1) * z k := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ x ^ (k + 1) * exp x)
      ((k + 1) * (x ^ k * exp x) + x ^ (k + 1) * exp x) x := fun x _ ↦ by
    convert (hasDerivAt_pow (k + 1) x).mul (hasDerivAt_exp x) using 1
    push_cast
    ring
  have e := integral_eq_sub_of_hasDerivAt h (((z_int k).const_mul _).add (z_int (k + 1)))
  rw [intervalIntegral.integral_add ((z_int k).const_mul _) (z_int (k + 1)),
    intervalIntegral.integral_const_mul] at e
  simp only [one_pow, one_mul, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    sub_zero] at e
  rw [z, z]
  linarith

/-- **§ 1**: `f(2) = e − 1`. -/
@[euler "E553, 85"]
theorem section_1_two : Tendsto (F 2).convs atTop (𝓝 (exp 1 - 1)) := by
  have := tendsto_I one_pos one_pos two_pos one_pos (t := fun k ↦ (k + 1) * z k / z (k + 1))
    (fun k ↦ by have := z_pos k; have := z_pos (k + 1); positivity) fun k ↦ ?_
  · have h1 : z 1 = 1 := by rw [z_succ, z_zero]; push_cast; ring
    simpa [F, h1, z_zero] using this
  have h0 := (z_pos k).ne'
  have h1 := (z_pos (k + 1)).ne'
  have h2 := (z_pos (k + 1 + 1)).ne'
  have e1 := z_succ k
  have e2 := z_succ (k + 1)
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk' : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast at *
  field_simp
  linear_combination (k + 2) * (e1 - e2)

/-- `∫₀¹ xᵏ (1 − x) eˣ dx`. -/
noncomputable def y (k : ℕ) : ℝ := z k - z (k + 1)

theorem y_pos (k : ℕ) : 0 < y k := by
  rw [y, z, z, ← intervalIntegral.integral_sub (z_int k) (z_int (k + 1))]
  refine intervalIntegral_pos_of_pos_on ((z_int k).sub (z_int (k + 1))) (fun x hx ↦ ?_) one_pos
  have h1 := mul_pos (pow_pos hx.1 k) (exp_pos x)
  have : x ^ k * exp x - x ^ (k + 1) * exp x = x ^ k * exp x * (1 - x) := by ring
  rw [this]
  exact mul_pos h1 (sub_pos.2 hx.2)

/-- The tails for `n = 1`. -/
noncomputable def u : ℕ → ℝ
  | 0 => 1 / y 0
  | k + 1 => (k + 1) * y k / y (k + 1)

/-- **§ 1**: `f(1) = 1/(e − 2)`. -/
@[euler "E553, 85"]
theorem section_1_one : Tendsto (F 1).convs atTop (𝓝 (1 / (exp 1 - 2))) := by
  have z1 : z 1 = 1 := by rw [z_succ, z_zero]; push_cast; ring
  have z2 : z 2 = exp 1 - 2 := by rw [z_succ, z1]; push_cast; ring
  have y0 : y 0 = exp 1 - 2 := by rw [y, z_zero, z1]; ring
  have y1 : y 1 = 3 - exp 1 := by rw [y, z1, z2]; ring
  have := tendsto_I one_pos one_pos one_pos one_pos (t := u) ?_ ?_
  · rwa [u, y0] at this
  · rintro (_ | k)
    · rw [u]; exact one_div_pos.2 (y_pos 0)
    · rw [u]
      have := y_pos k
      have := y_pos (k + 1)
      positivity
  · rintro (_ | k)
    · have h0 := (y_pos 0).ne'
      have h1 := (y_pos 1).ne'
      rw [u, u]
      push_cast
      rw [zero_add]
      field_simp
      rw [y0, y1]
      ring
    · have h0 := (y_pos k).ne'
      have h1 := (y_pos (k + 1)).ne'
      have h2 := (y_pos (k + 1 + 1)).ne'
      have e : (k + 1) * y k = (k + 2) * y (k + 1) + y (k + 1 + 1) := by
        have e1 := z_succ k
        have e2 := z_succ (k + 1)
        have e3 := z_succ (k + 1 + 1)
        rw [y, y, y]
        push_cast at *
        linear_combination e1 - 2 * e2 + e3
      have hk : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      rw [u, u]
      push_cast
      field_simp
      linear_combination (k + 2) * e

/-! ### The first fraction and the second -/

/-- The second of the four fractions of § 17. -/
@[euler "E553, 102"]
noncomputable def II (a b f h : ℝ) : GenContFract ℝ :=
  ofSeq 0 (fun k ↦ f - (k + 1) * b * h) fun k ↦ (k + 1) * b - a

/-- **§ 17** does not hold for `a = −1/2`, `b = h = 1`, `f = 2`: the convergents of the second
fraction are all `2/3`, those of the first are above `0.68`. -/
@[euler "E553, 101, 102"]
theorem section_17 : (∀ n, 1 ≤ n → (II (-1 / 2) 1 2 1).convs n = 2 / 3) ∧
    ∀ n, 4 ≤ n → 17 / 25 < (I (-1 / 2) 1 2 1).convs n := by
  constructor
  · obtain ⟨p0, q0, p1, q1, hp, hq⟩ := nums_dens_rec 0 (fun k : ℕ ↦ (2 : ℝ) - (k + 1) * 1 * 1)
      fun k ↦ (k + 1) * 1 - (-1 / 2)
    have key : ∀ n, 0 < (II (-1 / 2) 1 2 1).dens (n + 1) ∧
        (n + 1) * (II (-1 / 2) 1 2 1).dens (n + 1) ≤ 2 * (II (-1 / 2) 1 2 1).dens (n + 2) := by
      intro n
      induction n with
      | zero =>
        rw [II, hq, q1, q0]
        norm_num
      | succ n ih =>
        obtain ⟨i1, i2⟩ := ih
        have i3 : 0 < (II (-1 / 2) 1 2 1).dens (n + 2) := by
          have := mul_pos (by positivity : (0 : ℝ) < n + 1) i1
          linarith
        refine ⟨i3, ?_⟩
        have e := hq (n + 1)
        rw [II] at *
        rw [e]
        push_cast at *
        nlinarith [mul_nonneg (n.cast_nonneg (α := ℝ)) i3.le]
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [II, break_off (k := 1) (by norm_num) hn (key m).1.ne', GenContFract.conv_eq_num_div_den,
      p1, q1]
    norm_num
  · obtain ⟨p0, q0, p1, q1, hp, hq⟩ := nums_dens_rec (-1 / 2) (fun k : ℕ ↦ (2 : ℝ) + k * 1 * 1)
      fun k ↦ -1 / 2 + (k + 1) * 1
    have key : ∀ n, 0 < (I (-1 / 2) 1 2 1).dens (n + 4) ∧
        0 < (I (-1 / 2) 1 2 1).nums (n + 4) - 17 / 25 * (I (-1 / 2) 1 2 1).dens (n + 4) := by
      intro n
      rw [I]
      induction n using Nat.twoStepInduction with
      | zero => rw [hp, hq, hp, hq, hp, hq, p1, q1, p0, q0]; norm_num
      | one => rw [hp, hq, hp, hq, hp, hq, hp, hq, p1, q1, p0, q0]; norm_num
      | more n h1 h2 =>
        have c1 : (0 : ℝ) < -1 / 2 + ((n + 4 + 1 : ℕ) + 1) * 1 := by
          push_cast; linarith [n.cast_nonneg (α := ℝ)]
        have c2 : (0 : ℝ) < 2 + (n + 4 + 1 : ℕ) * 1 * 1 := by positivity
        rw [show n + 2 + 4 = n + 4 + 2 by ring, hp, hq]
        refine ⟨add_pos (mul_pos c1 h2.1) (mul_pos c2 h1.1), ?_⟩
        have := add_pos (mul_pos c1 h2.2) (mul_pos c2 h1.2)
        convert this using 1
        ring
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [GenContFract.conv_eq_num_div_den, lt_div_iff₀ (key m).1]
    linarith [(key m).2]

/-! ### The fraction with four parameters -/

/-- **§ 29**: `α(β + δ)/(β − α + (δ − γ) + (α + γ)(β + 2δ)/(β − α + 2(δ − γ) + ⋯))`. -/
@[euler "E553, 117"]
noncomputable def G (α β γ δ : ℝ) : GenContFract ℝ :=
  ofSeq 0 (fun k ↦ (α + k * γ) * (β + (k + 1) * δ)) fun k ↦ β - α + (k + 1) * (δ - γ)

/-- **§ 29** does not hold for `α = 1`, `β = −2`, `γ = 3`, `δ = 1`: the value is `1/5`, not `α`. -/
@[euler "E553, 117"]
theorem section_29 : ∀ n, 1 ≤ n → (G 1 (-2) 3 1).convs n = 1 / 5 := by
  obtain ⟨p0, q0, p1, q1, hp, hq⟩ := nums_dens_rec 0
    (fun k : ℕ ↦ ((1 : ℝ) + k * 3) * (-2 + (k + 1) * 1)) fun k ↦ -2 - 1 + (k + 1) * (1 - 3)
  have key : ∀ n, 0 < (-1) ^ (n + 1) * (G 1 (-2) 3 1).dens (n + 1) := by
    intro n
    rw [G]
    induction n using Nat.twoStepInduction with
    | zero => rw [q1]; norm_num
    | one => rw [hq, q1, q0]; norm_num
    | more n h1 h2 =>
      have c1 : (0 : ℝ) < 3 + 2 * ((n + 1 + 1 : ℕ) + 1) := by positivity
      have c2 : (0 : ℝ) < (1 + (n + 1 + 1 : ℕ) * 3) * (-2 + ((n + 1 + 1 : ℕ) + 1) * 1) := by
        push_cast
        have := n.cast_nonneg (α := ℝ)
        refine mul_pos (by positivity) (by linarith)
      rw [show n + 2 + 1 = n + 1 + 2 by ring, hq]
      have := add_pos (mul_pos c1 h2) (mul_pos c2 h1)
      convert this using 1
      ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hd : (G 1 (-2) 3 1).dens (m + 1) ≠ 0 := fun h ↦ by
    have := key m
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  rw [G, break_off (k := 1) (by norm_num) hn hd, GenContFract.conv_eq_num_div_den, p1, q1]
  norm_num

end Euler.E553
