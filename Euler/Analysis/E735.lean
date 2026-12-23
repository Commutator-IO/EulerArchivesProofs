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
# Euler, E735: a paradox in the calculus of variations (§§ 9–15, pp. 20–25)

Leonhard Euler, « De insigni paradoxo, quod in analysi maximorum et minimorum occurrit », Mémoires
de l'Académie des sciences de St.-Pétersbourg 3 (presented 1779, printed 1811), pp. 16–25.

**What the pages state.** Among the curves from `F` to `H`, at the depths `f` and `h` below a
horizontal line and at the horizontal distance `2g`, the one that makes `∫ √x ds` (the *momentum*)
least is a parabola. If `gg < fh` there are two, and Euler calls both of them minima. Their momenta
are `2/3 (f + h ∓ √(fh - gg)) √(f + h ± 2√(fh - gg))` (§ 12). The broken line that goes straight up,
along the horizontal and straight down has the momentum `2/3 (f√f + h√h)` (§ 14), often smaller.

**What this file proves.** Euler's two values are `((s + c)^(3/2) ± (s - c)^(3/2)) / (3√2)`, with
`s = f + h` and `c` the chord (`upper_eq`, `lower_eq`). The greater one, that of the upper parabola,
is always above the momentum of the broken line (`broken_lt_upper`), so the upper parabola is never
the least. Every curve from `F` to `H` has at least the momentum of the lower parabola or that of
the broken line (`absolute`), and at least that of the broken line when `gg ≥ fh`
(`absolute_far`). A curve that stays inside the bounding parabola `y² = 4fx` has at least the
momentum of the lower one (`inside`); one that reaches it, at least that of the broken line
(`through_boundary`).

**The proof** compares a curve with the function `lower`: its gradient has the length `√x`.

**Known.** The mathematics is in I. Todhunter, *Researches in the calculus of variations* (1871),
Arts. 164–176; the proof here is another one.

**Limits.** A curve is a pair of functions `y`, `x` on `[0, 1]`, continuous, differentiable inside,
with integrable `√x · √(y'² + x'²)`, that does not come back to `F`. That the parabolas and the
broken line have the momenta given by Euler is taken from the page, not proved. That the upper
parabola is not even a minimum among the neighbouring curves (Todhunter, 1871) is not proved here.
-/

open Real Set

namespace Euler.E735

/-- The distance from `F`, at the depth `f`, to the point at the distance `y` and the depth `x`. -/
noncomputable def chord (f y x : ℝ) : ℝ := √(y ^ 2 + (x - f) ^ 2)

/-- The momentum of the lower parabola from `F` to the point `(y, x)`. -/
noncomputable def lower (f y x : ℝ) : ℝ :=
  ((f + x + chord f y x) ^ (3 / 2 : ℝ) - (f + x - chord f y x) ^ (3 / 2 : ℝ)) / (3 * √2)

/-- The momentum of the upper parabola from `F` to the point `(y, x)`. -/
noncomputable def upper (f y x : ℝ) : ℝ :=
  ((f + x + chord f y x) ^ (3 / 2 : ℝ) + (f + x - chord f y x) ^ (3 / 2 : ℝ)) / (3 * √2)

/-- The momentum of the broken line: up, along the horizontal, down. -/
noncomputable def broken (f h : ℝ) : ℝ := 2 / 3 * (f ^ (3 / 2 : ℝ) + h ^ (3 / 2 : ℝ))

theorem chord_sq (f y x : ℝ) : chord f y x ^ 2 = y ^ 2 + (x - f) ^ 2 := sq_sqrt (by positivity)

theorem chord_nonneg (f y x : ℝ) : 0 ≤ chord f y x := sqrt_nonneg _

/-- Inside the bounding parabola, or on it, the chord is at most `f + x`. -/
theorem chord_le {f y x : ℝ} (hf : 0 < f) (hx : 0 ≤ x) (hD : y ^ 2 ≤ 4 * f * x) :
    chord f y x ≤ f + x := by
  refine sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

theorem chord_lt {f y x : ℝ} (hf : 0 < f) (hx : 0 ≤ x) (hD : y ^ 2 < 4 * f * x) :
    chord f y x < f + x := by
  refine (sqrt_lt' (by positivity)).2 (by nlinarith)

theorem chord_boundary {f y x : ℝ} (hf : 0 < f) (hx : 0 ≤ x) (hD : y ^ 2 = 4 * f * x) :
    chord f y x = f + x := by
  rw [chord, show y ^ 2 + (x - f) ^ 2 = (f + x) ^ 2 by rw [hD]; ring, sqrt_sq (by positivity)]

theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]; norm_num

/-- `√(fh - gg)` is half the product of `√(s + c)` and `√(s - c)`. -/
theorem sqrt_mul {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) :
    √(f + h + chord f (2 * g) h) * √(f + h - chord f (2 * g) h) = 2 * √(f * h - g ^ 2) := by
  have hc := chord_nonneg f (2 * g) h
  rw [← Real.sqrt_mul (by positivity), show (f + h + chord f (2 * g) h) *
    (f + h - chord f (2 * g) h) = 2 ^ 2 * (f * h - g ^ 2) by
      linear_combination -chord_sq f (2 * g) h, Real.sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

/-- **§ 12**, the sign of the upper parabola. -/
@[euler "E735, 22-23"]
theorem upper_eq {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : g ^ 2 ≤ f * h) :
    upper f (2 * g) h =
      2 / 3 * (f + h - √(f * h - g ^ 2)) * √(f + h + 2 * √(f * h - g ^ 2)) := by
  have hc := chord_nonneg f (2 * g) h
  have hle := chord_le (y := 2 * g) hf hh.le (by nlinarith)
  have hm := sqrt_mul (g := g) hf hh
  have hp : 0 ≤ f + h + chord f (2 * g) h := by positivity
  have hq : 0 ≤ f + h - chord f (2 * g) h := by linarith
  rw [upper, rpow_three_halves hp, rpow_three_halves hq]
  have hu := sq_sqrt hp
  have hw := sq_sqrt hq
  have hu0 := sqrt_nonneg (f + h + chord f (2 * g) h)
  have hw0 := sqrt_nonneg (f + h - chord f (2 * g) h)
  generalize √(f + h + chord f (2 * g) h) = u at *
  generalize √(f + h - chord f (2 * g) h) = w at *
  generalize √(f * h - g ^ 2) = r at *
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have hs : √(f + h + 2 * r) = (u + w) / √2 := by
    rw [show f + h + 2 * r = ((u + w) / √2) ^ 2 by
      rw [div_pow, h2]; linear_combination -(1 / 2) * hu - (1 / 2) * hw - hm]
    exact sqrt_sq (by positivity)
  rw [hs]
  field_simp
  linear_combination (u + w) * (hu + hw - hm)

/-- **§ 12**, the sign of the lower parabola. -/
@[euler "E735, 22-23"]
theorem lower_eq {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : g ^ 2 ≤ f * h) :
    lower f (2 * g) h =
      2 / 3 * (f + h + √(f * h - g ^ 2)) * √(f + h - 2 * √(f * h - g ^ 2)) := by
  have hc := chord_nonneg f (2 * g) h
  have hle := chord_le (y := 2 * g) hf hh.le (by nlinarith)
  have hm := sqrt_mul (g := g) hf hh
  have hp : 0 ≤ f + h + chord f (2 * g) h := by positivity
  have hq : 0 ≤ f + h - chord f (2 * g) h := by linarith
  rw [lower, rpow_three_halves hp, rpow_three_halves hq]
  have hu := sq_sqrt hp
  have hw := sq_sqrt hq
  have huw : √(f + h - chord f (2 * g) h) ≤ √(f + h + chord f (2 * g) h) :=
    sqrt_le_sqrt (by linarith)
  generalize √(f + h + chord f (2 * g) h) = u at *
  generalize √(f + h - chord f (2 * g) h) = w at *
  generalize √(f * h - g ^ 2) = r at *
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  have hs : √(f + h - 2 * r) = (u - w) / √2 := by
    rw [show f + h - 2 * r = ((u - w) / √2) ^ 2 by
      rw [div_pow, h2]; linear_combination -(1 / 2) * hu - (1 / 2) * hw + hm]
    exact sqrt_sq (div_nonneg (by linarith) (by positivity))
  rw [hs]
  field_simp
  linear_combination (u - w) * (hu + hw + hm)

/-- On the bounding parabola the two values are `2/3 (f + x)^(3/2)` (**§ 14**). -/
@[euler "E735, 24"]
theorem lower_boundary {f y x : ℝ} (hf : 0 < f) (hx : 0 ≤ x) (hD : y ^ 2 = 4 * f * x) :
    lower f y x = 2 / 3 * (f + x) ^ (3 / 2 : ℝ) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : √2 ≠ 0 := by positivity
  rw [lower, chord_boundary hf hx hD, sub_self, zero_rpow (by norm_num), sub_zero,
    show f + x + (f + x) = 2 * (f + x) by ring, mul_rpow (by norm_num) (by positivity),
    rpow_three_halves (x := 2) (by norm_num)]
  field_simp
  linear_combination h2

theorem lower_start {f : ℝ} : lower f 0 f = 0 := by simp [lower, chord]

/-- The derivative of `lower` at the point `(y, x)`, in the direction `(y', x')`. -/
noncomputable def slope (f y x y' x' : ℝ) : ℝ :=
  (√(f + x + chord f y x) * (x' + (y * y' + (x - f) * x') / chord f y x) -
    √(f + x - chord f y x) * (x' - (y * y' + (x - f) * x') / chord f y x)) / (2 * √2)

/-- The derivative of `lower` along a curve. -/
theorem hasDerivAt_lower {f : ℝ} {y x : ℝ → ℝ} {y' x' t : ℝ} (hf : 0 < f) (hx : 0 < x t)
    (hD : y t ^ 2 < 4 * f * x t) (hF : 0 < chord f (y t) (x t))
    (hy : HasDerivAt y y' t) (hx' : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ lower f (y s) (x s))
      (slope f (y t) (x t) y' x') t := by
  have hpos : y t ^ 2 + (x t - f) ^ 2 ≠ 0 := by
    intro h0
    rw [chord, h0, sqrt_zero] at hF
    exact lt_irrefl _ hF
  have hc : HasDerivAt (fun s ↦ chord f (y s) (x s))
      ((y t * y' + (x t - f) * x') / chord f (y t) (x t)) t := by
    have := ((hy.pow 2).add ((hx'.sub_const f).pow 2)).sqrt hpos
    refine this.congr_deriv ?_
    simp only [chord, Pi.add_apply, Pi.pow_apply] at hF ⊢
    field_simp
    push_cast
    simp only [pow_one]
    ring
  have hlt := chord_lt hf hx.le hD
  have h1 := ((hx'.const_add f).add hc).rpow_const (p := 3 / 2) (Or.inr (by norm_num))
  have h2 := ((hx'.const_add f).sub hc).rpow_const (p := 3 / 2) (Or.inr (by norm_num))
  refine ((h1.sub h2).div_const (3 * √2)).congr_deriv ?_
  simp only [slope, Pi.add_apply, Pi.sub_apply, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    ← sqrt_eq_rpow]
  have h20 : √2 ≠ 0 := by positivity
  generalize (y t * y' + (x t - f) * x') / chord f (y t) (x t) = z
  field_simp

/-- The gradient of `lower` has the length `√x`: along a curve its derivative is at most `√x` times
the speed. -/
theorem deriv_le {f y x y' x' : ℝ} (hf : 0 < f) (hx : 0 < x) (hD : y ^ 2 < 4 * f * x)
    (hF : 0 < chord f y x) :
    slope f y x y' x' ≤ √x * √(y' ^ 2 + x' ^ 2) := by
  unfold slope
  have hlt := chord_lt hf hx.le hD
  have hsq := chord_sq f y x
  rw [← Real.sqrt_mul hx.le]
  refine le_sqrt_of_sq_le ?_
  have hu := sq_sqrt (show 0 ≤ f + x + chord f y x by positivity)
  have hw := sq_sqrt (show 0 ≤ f + x - chord f y x by linarith)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  generalize chord f y x = c at *
  generalize √(f + x + c) = u at *
  generalize √(f + x - c) = w at *
  -- the gradient `(p, q)`, along `x` and `y`
  obtain ⟨p, hp⟩ : ∃ p, p = ((u - w) + (u + w) * ((x - f) / c)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (u + w) * (y / c) := ⟨_, rfl⟩
  have hn : (y / c) ^ 2 + ((x - f) / c) ^ 2 = 1 := by
    field_simp; linear_combination -hsq
  have hgrad : p ^ 2 + q ^ 2 = 8 * x := by
    have hcc : c * ((x - f) / c) = x - f := by field_simp
    rw [hp, hq]
    linear_combination (u + w) ^ 2 * hn + (2 + 2 * ((x - f) / c)) * hu +
      (2 - 2 * ((x - f) / c)) * hw + 4 * hcc
  have hval : (u * (x' + (y * y' + (x - f) * x') / c) -
      w * (x' - (y * y' + (x - f) * x') / c)) = p * x' + q * y' := by
    rw [hp, hq]; field_simp; ring
  rw [hval, div_pow, mul_pow, h2, div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (p * y' - q * x')]

theorem lower_comp {f : ℝ} {y x : ℝ → ℝ} {s : Set ℝ} (hy : ContinuousOn y s)
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ lower f (y t) (x t)) s := by
  have hc : ContinuousOn (fun t ↦ chord f (y t) (x t)) s :=
    ((hy.pow 2).add ((hx.sub continuousOn_const).pow 2)).sqrt
  have hs : ContinuousOn (fun t ↦ f + x t) s := continuousOn_const.add hx
  exact (((hs.add hc).rpow_const fun _ _ ↦ Or.inr (by norm_num)).sub
    ((hs.sub hc).rpow_const fun _ _ ↦ Or.inr (by norm_num))).div_const _

/-- A curve from `F` to `H`, with its derivative `(y', x')`. -/
structure Path (f h g : ℝ) where
  /-- The horizontal distance from `F`. -/
  y : ℝ → ℝ
  /-- The depth. -/
  x : ℝ → ℝ
  /-- The derivative of `y`. -/
  y' : ℝ → ℝ
  /-- The derivative of `x`. -/
  x' : ℝ → ℝ
  cont_y : ContinuousOn y (Icc 0 1)
  cont_x : ContinuousOn x (Icc 0 1)
  deriv_y : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y' t) t
  deriv_x : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (x' t) t
  integrable : MeasureTheory.IntegrableOn (fun t ↦ √(x t) * √(y' t ^ 2 + x' t ^ 2)) (Icc 0 1)
  depth : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t
  start_y : y 0 = 0
  start_x : x 0 = f
  end_y : y 1 = 2 * g
  end_x : x 1 = h
  leaves : ∀ t ∈ Ioc (0 : ℝ) 1, y t ≠ 0 ∨ x t ≠ f

namespace Path

variable {f h g : ℝ} (γ : Path f h g)

/-- The momentum of a part of the curve. -/
noncomputable def part (a b : ℝ) : ℝ := ∫ t in a..b, √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2)

/-- The momentum `∫ √x ds` of the curve (**§ 2**). -/
noncomputable def momentum : ℝ := γ.part 0 1

theorem chord_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < chord f (γ.y t) (γ.x t) := by
  refine sqrt_pos.2 ?_
  rcases γ.leaves t ⟨ht.1, ht.2.le⟩ with h0 | h0
  · positivity
  · have := sub_ne_zero.2 h0
    positivity

theorem integrableOn {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    MeasureTheory.IntegrableOn (fun t ↦ √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2)) (Icc a b) :=
  γ.integrable.mono_set (Icc_subset_Icc ha hb)

theorem continuousOn_lower {T : ℝ} (hT1 : T ≤ 1) :
    ContinuousOn (fun s ↦ lower f (γ.y s) (γ.x s)) (Icc 0 T) := by
  have hs : Icc 0 T ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hT1
  exact lower_comp (γ.cont_y.mono hs) (γ.cont_x.mono hs)

/-- Up to a time before which the curve is inside the bounding parabola, its momentum is at least
that of the lower parabola to the point reached. -/
theorem lower_le_part (hf : 0 < f) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hD : ∀ t ∈ Ioo 0 T, γ.y t ^ 2 < 4 * f * γ.x t) :
    lower f (γ.y T) (γ.x T) ≤ γ.part 0 T := by
  have h1 (t) (ht : t ∈ Ioo 0 T) : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hT1⟩
  have hx (t) (ht : t ∈ Ioo 0 T) : 0 < γ.x t := by nlinarith [hD t ht, sq_nonneg (γ.y t)]
  have hd (t) (ht : t ∈ Ioo 0 T) : HasDerivWithinAt (fun s ↦ lower f (γ.y s) (γ.x s))
      (slope f (γ.y t) (γ.x t) (γ.y' t) (γ.x' t)) (Ioi t) t :=
    (hasDerivAt_lower hf (hx t ht) (hD t ht) (γ.chord_pos (h1 t ht)) (γ.deriv_y t (h1 t ht))
      (γ.deriv_x t (h1 t ht))).hasDerivWithinAt
  have hle (t) (ht : t ∈ Ioo 0 T) : slope f (γ.y t) (γ.x t) (γ.y' t) (γ.x' t) ≤
      √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2) :=
    deriv_le hf (hx t ht) (hD t ht) (γ.chord_pos (h1 t ht))
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT0
    (γ.continuousOn_lower hT1) hd (γ.integrableOn le_rfl hT1) hle
  rw [γ.start_y, γ.start_x, lower_start, sub_zero] at key
  exact key

/-- The momentum of a part of a curve is at least that of the vertical line to the same depth. -/
theorem vertical_le_part {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    2 / 3 * (h ^ (3 / 2 : ℝ) - γ.x T ^ (3 / 2 : ℝ)) ≤ γ.part T 1 := by
  have hsub : Icc T 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hT0 le_rfl
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun s ↦ 2 / 3 * γ.x s ^ (3 / 2 : ℝ))
    (g' := fun t ↦ √(γ.x t) * γ.x' t)
    (φ := fun t ↦ √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2)) hT1
    (((γ.cont_x.mono hsub).rpow_const fun _ _ ↦ Or.inr (by norm_num)).const_mul _)
    ?_ (γ.integrable.mono_set hsub) ?_
  · simp only [γ.end_x] at key
    rw [part]
    linarith
  · intro t ht
    have := ((γ.deriv_x t ⟨hT0.trans_lt ht.1, ht.2⟩).rpow_const (p := 3 / 2)
      (Or.inr (by norm_num))).const_mul (2 / 3 : ℝ)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    ring
  · intro t _
    refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (sqrt_nonneg _)
    nlinarith [sq_nonneg (γ.y' t)]

theorem part_add {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) : γ.part 0 T + γ.part T 1 = γ.momentum := by
  refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).2
      (γ.integrable.mono_set (Icc_subset_Icc le_rfl hT1))
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT1).2
      (γ.integrable.mono_set (Icc_subset_Icc hT0 le_rfl))

/-- A curve inside the bounding parabola has at least the momentum of the lower parabola. -/
@[euler "E735, 21-23"]
theorem inside (hf : 0 < f) (hD : ∀ t ∈ Ioo (0 : ℝ) 1, γ.y t ^ 2 < 4 * f * γ.x t) :
    lower f (2 * g) h ≤ γ.momentum := by
  simpa [γ.end_y, γ.end_x, momentum] using γ.lower_le_part hf zero_le_one le_rfl hD

/-- A curve that reaches the bounding parabola has at least the momentum of the broken line. -/
@[euler "E735, 24-25"]
theorem through_boundary (hf : 0 < f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hD : 4 * f * γ.x t ≤ γ.y t ^ 2) : broken f h ≤ γ.momentum := by
  -- the first time on the bounding parabola
  let φ : ℝ → ℝ := fun s ↦ γ.y s ^ 2 - 4 * f * γ.x s
  have hφ : ContinuousOn φ (Icc 0 1) := (γ.cont_y.pow 2).sub (γ.cont_x.const_mul _)
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨T, ⟨hT, hTφ⟩, hmin⟩ := hK.exists_isLeast ⟨t, ht, by simpa [φ] using hD⟩
  have hTφ : 0 ≤ φ T := hTφ
  have hbefore : ∀ s ∈ Ico 0 T, φ s < 0 := fun s hs ↦ by
    by_contra! h0
    exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans hT.2⟩, h0⟩) (not_le.2 hs.2)
  have h0 : φ 0 < 0 := by simp only [φ, γ.start_y, γ.start_x]; nlinarith
  have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun h ↦ by rw [← h] at hTφ; linarith
  have hzero : φ T = 0 := by
    refine le_antisymm ?_ hTφ
    have hcl : T ∈ closure (Ico 0 T) := by rw [closure_Ico hT0.ne]; exact ⟨hT0.le, le_rfl⟩
    exact ContinuousWithinAt.closure_le hcl
      ((hφ T hT).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hT.2⟩) continuousWithinAt_const
      fun s hs ↦ (hbefore s hs).le
  have hx := γ.depth T hT
  have h1 := γ.lower_le_part hf hT.1 hT.2 fun s hs ↦ by
    have := hbefore s ⟨hs.1.le, hs.2⟩
    simp only [φ] at this
    linarith
  rw [lower_boundary hf hx (by simp only [φ] at hzero; linarith)] at h1
  have h2 := γ.vertical_le_part hT.1 hT.2
  have h3 := add_rpow_le_rpow_add hf.le hx (show (1 : ℝ) ≤ 3 / 2 by norm_num)
  rw [← γ.part_add hT.1 hT.2, broken]
  linarith

/-- **The answer to Euler's problem**: every curve from `F` to `H` has at least the momentum of the
lower parabola or that of the broken line. -/
@[euler "E735, 23-25"]
theorem absolute (hf : 0 < f) : min (lower f (2 * g) h) (broken f h) ≤ γ.momentum := by
  by_cases hD : ∀ t ∈ Ioo (0 : ℝ) 1, γ.y t ^ 2 < 4 * f * γ.x t
  · exact (min_le_left _ _).trans (γ.inside hf hD)
  · push Not at hD
    obtain ⟨t, ht, hD⟩ := hD
    exact (min_le_right _ _).trans (γ.through_boundary hf ⟨ht.1.le, ht.2.le⟩ hD)

/-- When there is no parabola, or a single one (`gg ≥ fh`), the broken line is the least. -/
@[euler "E735, 24-25"]
theorem absolute_far (hf : 0 < f) (hg : f * h ≤ g ^ 2) : broken f h ≤ γ.momentum :=
  γ.through_boundary hf (t := 1) (by simp) (by rw [γ.end_x, γ.end_y]; nlinarith)

end Path

/-- **The upper parabola is never the least**: the broken line has a smaller momentum. -/
@[euler "E735, 23-24"]
theorem broken_lt_upper {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg0 : g ≠ 0) (hg : g ^ 2 ≤ f * h) :
    broken f h < upper f (2 * g) h := by
  have hc := chord_nonneg f (2 * g) h
  have hle := chord_le (y := 2 * g) hf hh.le (by nlinarith)
  have hsq := chord_sq f (2 * g) h
  have hg2 : 0 < g ^ 2 := by positivity
  have hm := sqrt_mul (g := g) hf hh
  have hp : 0 ≤ f + h + chord f (2 * g) h := by positivity
  have hq : 0 ≤ f + h - chord f (2 * g) h := by linarith
  have hr : √(f * h - g ^ 2) < √f * √h := by
    rw [← Real.sqrt_mul hf.le]
    exact sqrt_lt_sqrt (by linarith) (by linarith)
  have hr0 := sqrt_nonneg (f * h - g ^ 2)
  rw [broken, upper, rpow_three_halves hp, rpow_three_halves hq, rpow_three_halves hf.le,
    rpow_three_halves hh.le]
  have hu := sq_sqrt hp
  have hw := sq_sqrt hq
  have hu0 := sqrt_nonneg (f + h + chord f (2 * g) h)
  have hw0 := sqrt_nonneg (f + h - chord f (2 * g) h)
  have ha := sq_sqrt hf.le
  have hb := sq_sqrt hh.le
  have ha0 := sqrt_pos.2 hf
  have hb0 := sqrt_pos.2 hh
  generalize √(f + h + chord f (2 * g) h) = u at *
  generalize √(f + h - chord f (2 * g) h) = w at *
  generalize √(f * h - g ^ 2) = r at *
  generalize √f = a at *
  generalize √h = b at *
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h20 : 0 < √2 := by positivity
  rw [lt_div_iff₀ (by positivity)]
  -- both sides are positive: compare the squares
  have hsum : u ^ 2 + w ^ 2 = 2 * (a ^ 2 + b ^ 2) := by rw [hu, hw, ha, hb]; ring
  have hR : (u ^ 3 + w ^ 3) ^ 2 = 8 * (a ^ 2 + b ^ 2 + 2 * r) * (a ^ 2 + b ^ 2 - r) ^ 2 := by
    have e1 : (u + w) ^ 2 = 2 * (a ^ 2 + b ^ 2) + 4 * r := by linear_combination hsum + 2 * hm
    have e2 : u ^ 2 - u * w + w ^ 2 = 2 * (a ^ 2 + b ^ 2) - 2 * r := by
      linear_combination hsum - hm
    calc (u ^ 3 + w ^ 3) ^ 2 = (u + w) ^ 2 * (u ^ 2 - u * w + w ^ 2) ^ 2 := by ring
      _ = _ := by rw [e1, e2]; ring
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [hR, show (2 / 3 * (a ^ 3 + b ^ 3) * (3 * √2)) ^ 2 =
    4 * √2 ^ 2 * (a ^ 3 + b ^ 3) ^ 2 by ring, h2]
  have hk : (a ^ 2 + b ^ 2 + 2 * r) * (a ^ 2 + b ^ 2 - r) ^ 2 - (a ^ 3 + b ^ 3) ^ 2 =
      (a * b - r) * (3 * (a ^ 2 + b ^ 2) * (a * b + r) -
        2 * ((a * b) ^ 2 + a * b * r + r ^ 2)) := by ring
  have hpos : 0 < (a * b - r) * (3 * (a ^ 2 + b ^ 2) * (a * b + r) -
      2 * ((a * b) ^ 2 + a * b * r + r ^ 2)) := by
    refine mul_pos (by linarith) ?_
    have hab : 0 < a * b := by positivity
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (add_nonneg hab.le hr0), mul_nonneg hab.le hr0,
      mul_nonneg hr0 (sub_nonneg.2 hr.le)]
  linarith

end Euler.E735
