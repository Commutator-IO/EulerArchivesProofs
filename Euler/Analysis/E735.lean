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

**What this file proves.** The parabolas and the broken line are given as curves (`parabola`,
`brokenLine`), and their momenta are those of Euler (`parabola_momentum`, `value_eq_lower`,
`value_eq_upper`, `brokenLine_momentum`). Then:

* the broken line is always a local minimum (`brokenLine_isLocalMin`), as Euler says in § 15;
* the lower parabola is a local minimum (`lower_isLocalMin`), the upper one is not
  (`upper_not_isLocalMin`), against § 13, and its momentum is greater than that of the broken line
  (`broken_lt_upper`);
* the single parabola of the case `gg = fh` is not a local minimum (`single_not_isLocalMin`),
  against § 14;
* the least momentum of all is attained (`exists_least`): it is that of the broken line if
  `gg ≥ fh`, and the lesser of that and the momentum of the lower parabola if `gg < fh`.

**The proof** compares a curve with the function `lower`, whose gradient has the length `√x`: a
curve inside the bounding parabola `y² = 4fx` has at least the momentum of the lower parabola
(`inside`), one that reaches it, at least that of the broken line (`through_boundary`). The two
negative statements replace the beginning of the upper parabola, or the whole of the single one, by
other parabolas (`TwoArcs`).

**Definitions.** A curve is a pair of continuous functions `y`, `x ≥ 0` on `[0, 1]`, with a
derivative on the right inside, so that corners are allowed, and with `√x · √(y'² + x'²)`
integrable. A local minimum has at most the momentum of all the curves with the same ends that are
close to it at every point (`IsLocalMin`).

**Known.** The mathematics is in I. Todhunter, *Researches in the calculus of variations* (1871),
Arts. 164–176; the proof here is another one.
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
theorem hasDeriv_lower {f : ℝ} {y x : ℝ → ℝ} {y' x' t : ℝ} {s : Set ℝ} (hf : 0 < f) (hx : 0 < x t)
    (hD : y t ^ 2 < 4 * f * x t) (hF : 0 < chord f (y t) (x t))
    (hy : HasDerivWithinAt y y' s t) (hx' : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun s ↦ lower f (y s) (x s)) (slope f (y t) (x t) y' x') s t := by
  have hpos : y t ^ 2 + (x t - f) ^ 2 ≠ 0 := by
    intro h0
    rw [chord, h0, sqrt_zero] at hF
    exact lt_irrefl _ hF
  have hc : HasDerivWithinAt (fun s ↦ chord f (y s) (x s))
      ((y t * y' + (x t - f) * x') / chord f (y t) (x t)) s t := by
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

/-- A curve from `F` to `H`, with its derivative `(y', x')` on the right: the curve may have
corners. -/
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
  deriv_y : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Ioi t) t
  deriv_x : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt x (x' t) (Ioi t) t
  integrable : MeasureTheory.IntegrableOn (fun t ↦ √(x t) * √(y' t ^ 2 + x' t ^ 2)) (Icc 0 1)
  depth : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t
  start_y : y 0 = 0
  start_x : x 0 = f
  end_y : y 1 = 2 * g
  end_x : x 1 = h

namespace Path

variable {f h g : ℝ} (γ : Path f h g)

/-- The momentum of a part of the curve. -/
noncomputable def part (a b : ℝ) : ℝ := ∫ t in a..b, √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2)

/-- The momentum `∫ √x ds` of the curve (**§ 2**). -/
noncomputable def momentum : ℝ := γ.part 0 1

theorem integrableOn {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    MeasureTheory.IntegrableOn (fun t ↦ √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2)) (Icc a b) :=
  γ.integrable.mono_set (Icc_subset_Icc ha hb)

theorem part_nonneg {a b : ℝ} (hab : a ≤ b) : 0 ≤ γ.part a b :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity

theorem part_add' {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    γ.part a b + γ.part b c = γ.part a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (γ.integrableOn ha (hbc.trans hc)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hbc).2 (γ.integrableOn (ha.trans hab) hc))

theorem continuousOn_lower {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ContinuousOn (fun s ↦ lower f (γ.y s) (γ.x s)) (Icc a b) := by
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  exact lower_comp (γ.cont_y.mono hs) (γ.cont_x.mono hs)

theorem lower_sub_le (hf : 0 < f) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (hT1 : T ≤ 1)
    (hD : ∀ t ∈ Ioo a T, γ.y t ^ 2 < 4 * f * γ.x t)
    (hF : ∀ t ∈ Ioo a T, 0 < γ.y t ^ 2 + (γ.x t - f) ^ 2) :
    lower f (γ.y T) (γ.x T) - lower f (γ.y a) (γ.x a) ≤ γ.part a T := by
  have h1 (t) (ht : t ∈ Ioo a T) : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt ht.1, ht.2.trans_le hT1⟩
  have hx (t) (ht : t ∈ Ioo a T) : 0 < γ.x t := by nlinarith [hD t ht, sq_nonneg (γ.y t)]
  have hc (t) (ht : t ∈ Ioo a T) : 0 < chord f (γ.y t) (γ.x t) := sqrt_pos.2 (hF t ht)
  have hd (t) (ht : t ∈ Ioo a T) : HasDerivWithinAt (fun s ↦ lower f (γ.y s) (γ.x s))
      (slope f (γ.y t) (γ.x t) (γ.y' t) (γ.x' t)) (Ioi t) t :=
    hasDeriv_lower hf (hx t ht) (hD t ht) (hc t ht) (γ.deriv_y t (h1 t ht))
      (γ.deriv_x t (h1 t ht))
  have hle (t) (ht : t ∈ Ioo a T) : slope f (γ.y t) (γ.x t) (γ.y' t) (γ.x' t) ≤
      √(γ.x t) * √(γ.y' t ^ 2 + γ.x' t ^ 2) :=
    deriv_le hf (hx t ht) (hD t ht) (hc t ht)
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le haT
    (γ.continuousOn_lower ha hT1) hd (γ.integrableOn ha hT1) hle
  exact key

/-- The last time at `F`. -/
theorem exists_last {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ∃ a ∈ Icc 0 T, γ.y a = 0 ∧ γ.x a = f ∧
      ∀ t ∈ Ioo a T, 0 < γ.y t ^ 2 + (γ.x t - f) ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ γ.y s ^ 2 + (γ.x s - f) ^ 2
  have hφ : ContinuousOn φ (Icc 0 T) :=
    ((γ.cont_y.pow 2).add ((γ.cont_x.sub continuousOn_const).pow 2)).mono
      (Icc_subset_Icc le_rfl hT1)
  have hK : IsCompact (Icc (0 : ℝ) T ∩ φ ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨a, ⟨ha, haφ⟩, hmax⟩ := hK.exists_isGreatest
    ⟨0, ⟨le_rfl, hT0⟩, by simp [φ, γ.start_y, γ.start_x]⟩
  have haφ : γ.y a ^ 2 + (γ.x a - f) ^ 2 ≤ 0 := haφ
  refine ⟨a, ha, ?_, ?_, fun t ht ↦ ?_⟩
  · exact pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (γ.y a), sq_nonneg (γ.x a - f)])
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (γ.y a), sq_nonneg (γ.x a - f)]))
  · by_contra! h0
    exact absurd (hmax ⟨⟨ha.1.trans ht.1.le, ht.2.le⟩, h0⟩) (not_le.2 ht.1)

/-- Up to a time before which the curve is inside the bounding parabola, its momentum is at least
that of the lower parabola to the point reached. -/
theorem lower_le_part (hf : 0 < f) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hD : ∀ t ∈ Ioo 0 T, γ.y t ^ 2 < 4 * f * γ.x t) :
    lower f (γ.y T) (γ.x T) ≤ γ.part 0 T := by
  obtain ⟨a, ha, hay, hax, hF⟩ := γ.exists_last hT0 hT1
  have key := γ.lower_sub_le hf ha.1 ha.2 hT1 (fun t ht ↦ hD t ⟨ha.1.trans_lt ht.1, ht.2⟩) hF
  rw [hay, hax, lower_start, sub_zero] at key
  rw [← γ.part_add' le_rfl ha.1 ha.2 hT1]
  linarith [γ.part_nonneg ha.1]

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
    refine this.congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    ring
  · intro t _
    refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (sqrt_nonneg _)
    nlinarith [sq_nonneg (γ.y' t)]

theorem part_add {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) : γ.part 0 T + γ.part T 1 = γ.momentum :=
  γ.part_add' le_rfl hT0 hT1 le_rfl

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

/-! ### Curves made of two pieces -/

/-- `u` before the time `T`, `v` from `T` on. -/
noncomputable def glue (T : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ := if t < T then u t else v t

theorem glue_left {T : ℝ} {u v : ℝ → ℝ} {t : ℝ} (h : t < T) : glue T u v t = u t := by
  simp [glue, h]

theorem glue_right {T : ℝ} {u v : ℝ → ℝ} {t : ℝ} (h : T ≤ t) : glue T u v t = v t := by
  simp [glue, not_lt.2 h]

theorem glue_continuous {T : ℝ} {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : u T = v T) : Continuous (glue T u v) := by
  have : glue T u v = fun t ↦ if T ≤ t then v t else u t := by
    ext t
    rcases lt_or_ge t T with ht | ht
    · simp [glue_left ht, not_le.2 ht]
    · simp [glue_right ht, ht]
  rw [this]
  exact Continuous.if_le hv hu continuous_const continuous_id fun t ht ↦ by rw [← ht, h]

theorem glue_deriv {T : ℝ} {u v u' v' : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (u' t) (Ioi t) t) (hv : HasDerivWithinAt v (v' t) (Ioi t) t) :
    HasDerivWithinAt (glue T u v) (glue T u' v' t) (Ioi t) t := by
  rcases lt_or_ge t T with ht | ht
  · rw [glue_left ht]
    refine hu.congr_of_eventuallyEq ?_ (glue_left ht)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs using glue_left hs
  · rw [glue_right ht]
    exact hv.congr (fun s hs ↦ glue_right (ht.trans (le_of_lt hs))) (glue_right ht)

theorem glue_integral {a T b : ℝ} {u v : ℝ → ℝ} (haT : a ≤ T) (hTb : T ≤ b)
    (hu : IntervalIntegrable u MeasureTheory.volume a T)
    (hv : IntervalIntegrable v MeasureTheory.volume T b) :
    IntervalIntegrable (glue T u v) MeasureTheory.volume a b ∧
      ∫ t in a..b, glue T u v t = (∫ t in a..T, u t) + ∫ t in T..b, v t := by
  have h1 : IntervalIntegrable (glue T u v) MeasureTheory.volume a T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le haT] at hu ⊢
    exact hu.congr_fun (fun t ht ↦ (glue_left ht.2).symm) measurableSet_Ioo
  have h2 : IntervalIntegrable (glue T u v) MeasureTheory.volume T b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hTb] at hv ⊢
    exact hv.congr_fun (fun t ht ↦ (glue_right ht.1.le).symm) measurableSet_Ioo
  refine ⟨h1.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton T)]
      with t ht hm
    rw [uIoc_of_le haT] at hm
    exact glue_left (lt_of_le_of_ne hm.2 ht)
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t hm ↦ ?_)
    rw [uIoc_of_le hTb] at hm
    exact glue_right hm.1.le

/-! ### The broken line -/

theorem vertical_integral {c m a b : ℝ} :
    ∫ t in a..b, √(c + m * t) * m =
      2 / 3 * (c + m * b) ^ (3 / 2 : ℝ) - 2 / 3 * (c + m * a) ^ (3 / 2 : ℝ) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ 2 / 3 * (c + m * t) ^ (3 / 2 : ℝ)) (fun t _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have := ((((hasDerivAt_id t).const_mul m).const_add c).rpow_const (p := 3 / 2)
    (Or.inr (by norm_num))).const_mul (2 / 3 : ℝ)
  refine this.congr_deriv ?_
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow]
  simp only [id]
  ring

/-- The weight `√x ds/dt` of the broken line. -/
theorem brokenLine_weight {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) :
    (fun t ↦ √(glue (1 / 3) (fun t ↦ f + -(3 * f) * t)
        (glue (2 / 3) (fun _ ↦ 0) (fun t ↦ -(2 * h) + 3 * h * t)) t) *
      √(glue (1 / 3) (fun _ ↦ 0) (glue (2 / 3) (fun _ ↦ 6 * g) (fun _ ↦ 0)) t ^ 2 +
        glue (1 / 3) (fun _ ↦ -(3 * f)) (glue (2 / 3) (fun _ ↦ 0) (fun _ ↦ 3 * h)) t ^ 2)) =
      glue (1 / 3) (fun t ↦ -(√(f + -(3 * f) * t) * -(3 * f)))
        (glue (2 / 3) (fun _ ↦ 0) (fun t ↦ √(-(2 * h) + 3 * h * t) * (3 * h))) := by
  have e1 : √(0 ^ 2 + (-(3 * f)) ^ 2) = 3 * f := by
    rw [show (0 : ℝ) ^ 2 + (-(3 * f)) ^ 2 = (3 * f) ^ 2 by ring, sqrt_sq (by positivity)]
  have e2 : √(0 ^ 2 + (3 * h) ^ 2) = 3 * h := by
    rw [show (0 : ℝ) ^ 2 + (3 * h) ^ 2 = (3 * h) ^ 2 by ring, sqrt_sq (by positivity)]
  ext t
  unfold glue
  split_ifs
  · rw [e1]; ring
  · rw [sqrt_zero, zero_mul]
  · rw [e2]

theorem brokenLine_integral {f h : ℝ} :
    IntervalIntegrable (glue (1 / 3) (fun t ↦ -(√(f + -(3 * f) * t) * -(3 * f)))
        (glue (2 / 3) (fun _ ↦ 0) (fun t ↦ √(-(2 * h) + 3 * h * t) * (3 * h))))
        MeasureTheory.volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, glue (1 / 3) (fun t ↦ -(√(f + -(3 * f) * t) * -(3 * f)))
        (glue (2 / 3) (fun _ ↦ 0) (fun t ↦ √(-(2 * h) + 3 * h * t) * (3 * h))) t =
        broken f h := by
  obtain ⟨i2, e2⟩ := glue_integral (a := 1 / 3) (T := 2 / 3) (b := 1) (u := fun _ ↦ 0)
    (v := fun t ↦ √(-(2 * h) + 3 * h * t) * (3 * h)) (by norm_num) (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  obtain ⟨i1, e1⟩ := glue_integral (a := 0) (T := 1 / 3) (b := 1)
    (u := fun t ↦ -(√(f + -(3 * f) * t) * -(3 * f))) (by norm_num) (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) i2
  refine ⟨i1, ?_⟩
  rw [e1, e2, intervalIntegral.integral_neg, vertical_integral, vertical_integral,
    intervalIntegral.integral_zero, broken, show f + -(3 * f) * (1 / 3) = 0 by ring,
    show f + -(3 * f) * 0 = f by ring, show -(2 * h) + 3 * h * 1 = h by ring,
    show -(2 * h) + 3 * h * (2 / 3) = 0 by ring, zero_rpow (by norm_num)]
  ring

/-- **The broken line** `FfhH` of § 14: straight up, along the horizontal, straight down. -/
@[euler "E735, 24"]
noncomputable def brokenLine {f h : ℝ} (g : ℝ) (hf : 0 < f) (hh : 0 < h) : Path f h g where
  y := glue (1 / 3) (fun _ ↦ 0) (glue (2 / 3) (fun t ↦ -(2 * g) + 6 * g * t) (fun _ ↦ 2 * g))
  x := glue (1 / 3) (fun t ↦ f + -(3 * f) * t)
    (glue (2 / 3) (fun _ ↦ 0) (fun t ↦ -(2 * h) + 3 * h * t))
  y' := glue (1 / 3) (fun _ ↦ 0) (glue (2 / 3) (fun _ ↦ 6 * g) (fun _ ↦ 0))
  x' := glue (1 / 3) (fun _ ↦ -(3 * f)) (glue (2 / 3) (fun _ ↦ 0) (fun _ ↦ 3 * h))
  cont_y := (glue_continuous (by fun_prop)
    (glue_continuous (by fun_prop) (by fun_prop) (by ring))
    (by rw [glue_left (by norm_num)]; ring)).continuousOn
  cont_x := (glue_continuous (by fun_prop)
    (glue_continuous (by fun_prop) (by fun_prop) (by ring))
    (by rw [glue_left (by norm_num)]; ring)).continuousOn
  deriv_y t _ := by
    refine glue_deriv (hasDerivWithinAt_const _ _ _)
      (glue_deriv ?_ (hasDerivWithinAt_const _ _ _))
    simpa using (((hasDerivAt_id t).const_mul (6 * g)).const_add (-(2 * g))).hasDerivWithinAt
  deriv_x t _ := by
    refine glue_deriv ?_ (glue_deriv (hasDerivWithinAt_const _ _ _) ?_)
    · simpa using (((hasDerivAt_id t).const_mul (-(3 * f))).const_add f).hasDerivWithinAt
    · simpa using (((hasDerivAt_id t).const_mul (3 * h)).const_add (-(2 * h))).hasDerivWithinAt
  integrable := by
    rw [brokenLine_weight hf hh]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 brokenLine_integral.1
  depth t ht := by
    unfold glue
    split_ifs with h1 h2
    · nlinarith
    · exact le_rfl
    · nlinarith [not_lt.1 h2]
  start_y := glue_left (by norm_num)
  start_x := by rw [glue_left (by norm_num)]; ring
  end_y := by rw [glue_right (by norm_num), glue_right (by norm_num)]
  end_x := by rw [glue_right (by norm_num), glue_right (by norm_num)]; ring

/-- **§ 14**: the momentum of the broken line. -/
@[euler "E735, 24"]
theorem brokenLine_momentum {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) :
    (brokenLine g hf hh).momentum = broken f h := by
  rw [← (brokenLine_integral (f := f) (h := h)).2, ← brokenLine_weight (g := g) hf hh]
  rfl

/-! ### The parabolas -/

/-- The depth of the parabola from `F` to `H`, at the horizontal distance `2gt` from `F`; the
number `r` is `√(fh - gg)` for the lower parabola and `-√(fh - gg)` for the upper one. -/
def bow (f h r t : ℝ) : ℝ := f - 2 * (f - r) * t + (f + h - 2 * r) * t ^ 2

/-- The derivative of `bow`. -/
def bow' (f h r t : ℝ) : ℝ := -(2 * (f - r)) + 2 * (f + h - 2 * r) * t

/-- Euler's value of the momentum of a parabola (**§ 12**). -/
noncomputable def value (f h r : ℝ) : ℝ := 2 / 3 * (f + h + r) * √(f + h - 2 * r)

theorem bow_mul {f h g r : ℝ} (hr : r ^ 2 = f * h - g ^ 2) (t : ℝ) :
    4 * (f + h - 2 * r) * bow f h r t = (2 * g) ^ 2 + bow' f h r t ^ 2 := by
  unfold bow bow'
  linear_combination -4 * hr

theorem bow_pos {f h g r : ℝ} (hg : 0 < g) (hr : r ^ 2 = f * h - g ^ 2)
    (hs : 0 < f + h - 2 * r) (t : ℝ) : 0 < bow f h r t := by
  have h1 := bow_mul hr t
  have h2 : 0 < (2 * g) ^ 2 + bow' f h r t ^ 2 := by positivity
  rw [← h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

/-- With `4aa(1 + x'x') = 4ax`, the weight `√x ds` of a parabola is a polynomial. -/
theorem bow_weight {f h g r l : ℝ} (hg : 0 < g) (hl : 0 < l) (hr : r ^ 2 = f * h - (g * l) ^ 2)
    (hs : 0 < f + h - 2 * r) (t : ℝ) :
    √(bow f h r t) * √((2 * g) ^ 2 + (bow' f h r t / l) ^ 2) =
      2 * √(f + h - 2 * r) * bow f h r t / l := by
  have h0 := bow_pos (mul_pos hg hl) hr hs t
  have h1 := bow_mul hr t
  rw [show (2 * g) ^ 2 + (bow' f h r t / l) ^ 2 =
    (2 * √(f + h - 2 * r) * √(bow f h r t) / l) ^ 2 by
      rw [div_pow, div_pow, mul_pow _ √(bow f h r t), mul_pow 2 √(f + h - 2 * r), sq_sqrt hs.le,
        sq_sqrt h0.le]
      field_simp
      linear_combination -h1, sqrt_sq (by positivity)]
  have := mul_self_sqrt h0.le
  field_simp
  linear_combination this

theorem hasDerivAt_bow (f h r a l t : ℝ) :
    HasDerivAt (fun t ↦ bow f h r ((t - a) / l)) (bow' f h r ((t - a) / l) / l) t := by
  have h1 : HasDerivAt (fun t ↦ (t - a) / l) (1 / l) t :=
    ((hasDerivAt_id t).sub_const a).div_const l
  have h2 := ((h1.const_mul (2 * (f - r))).const_sub f).add
    ((h1.pow 2).const_mul (f + h - 2 * r))
  refine h2.congr_deriv ?_
  unfold bow'
  push_cast
  ring

theorem bow_continuous (f h r a l : ℝ) : Continuous fun t ↦ bow f h r ((t - a) / l) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_bow f h r a l t).continuousAt

theorem bow_weight_continuous (f h r a l : ℝ) :
    Continuous fun t ↦ 2 * √(f + h - 2 * r) * bow f h r ((t - a) / l) / l :=
  (continuous_const.mul (bow_continuous f h r a l)).div_const _

/-- The momentum of a parabola described between the times `a` and `b`. -/
theorem bow_integral {f h r a b : ℝ} (hab : a < b) :
    ∫ t in a..b, 2 * √(f + h - 2 * r) * bow f h r ((t - a) / (b - a)) / (b - a) =
      value f h r := by
  have hl : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ 2 * √(f + h - 2 * r) * (f * ((t - a) / (b - a)) -
      (f - r) * ((t - a) / (b - a)) ^ 2 + (f + h - 2 * r) / 3 * ((t - a) / (b - a)) ^ 3))
    (fun t _ ↦ ?_) ((bow_weight_continuous f h r a (b - a)).intervalIntegrable _ _)]
  · rw [div_self hl, sub_self, zero_div, value]
    ring
  · have h1 : HasDerivAt (fun t ↦ (t - a) / (b - a)) (1 / (b - a)) t :=
      ((hasDerivAt_id t).sub_const a).div_const _
    have h2 := (((h1.const_mul f).sub ((h1.pow 2).const_mul (f - r))).add
      ((h1.pow 3).const_mul ((f + h - 2 * r) / 3))).const_mul (2 * √(f + h - 2 * r))
    refine h2.congr_deriv ?_
    unfold bow
    push_cast
    ring

/-- **A parabola from `F` to `H`**, for `r = ±√(fh - gg)` (**§§ 10–11**). -/
@[euler "E735, 21-22"]
noncomputable def parabola {f h g r : ℝ} (hg : 0 < g) (hr : r ^ 2 = f * h - g ^ 2)
    (hs : 0 < f + h - 2 * r) : Path f h g where
  y t := 2 * g * t
  x t := bow f h r ((t - 0) / (1 - 0))
  y' _ := 2 * g
  x' t := bow' f h r ((t - 0) / (1 - 0)) / (1 - 0)
  cont_y := by fun_prop
  cont_x := (bow_continuous f h r 0 (1 - 0)).continuousOn
  deriv_y t _ := by simpa using ((hasDerivAt_id t).const_mul (2 * g)).hasDerivWithinAt
  deriv_x t _ := (hasDerivAt_bow f h r 0 (1 - 0) t).hasDerivWithinAt
  integrable := by
    simp_rw [bow_weight (l := 1 - 0) hg (by norm_num) (by rw [hr]; ring) hs]
    exact (((continuous_const.mul (bow_continuous f h r 0 (1 - 0))).div_const
      _).continuousOn).integrableOn_Icc
  depth t _ := (bow_pos hg hr hs _).le
  start_y := by ring
  start_x := by unfold bow; ring
  end_y := by ring
  end_x := by unfold bow; ring

/-- **§ 12**: the momentum of the parabola. -/
@[euler "E735, 22-23"]
theorem parabola_momentum {f h g r : ℝ} (hg : 0 < g) (hr : r ^ 2 = f * h - g ^ 2)
    (hs : 0 < f + h - 2 * r) : (parabola hg hr hs).momentum = value f h r := by
  rw [← bow_integral (f := f) (h := h) (r := r) (zero_lt_one' ℝ)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact bow_weight (l := 1 - 0) hg (by norm_num) (by rw [hr]; ring) hs _

/-- Two parabolas, from `F` to a point at the depth `k` and from there to `H`. -/
structure TwoArcs (f h g T k r₁ r₂ : ℝ) : Prop where
  hg : 0 < g
  hT0 : 0 < T
  hT1 : T < 1
  h₁ : r₁ ^ 2 = f * k - (g * T) ^ 2
  h₂ : r₂ ^ 2 = k * h - (g * (1 - T)) ^ 2
  s₁ : 0 < f + k - 2 * r₁
  s₂ : 0 < k + h - 2 * r₂

theorem TwoArcs.weight {f h g T k r₁ r₂ : ℝ} (H : TwoArcs f h g T k r₁ r₂) :
    (fun t ↦ √(glue T (fun t ↦ bow f k r₁ ((t - 0) / (T - 0)))
        (fun t ↦ bow k h r₂ ((t - T) / (1 - T))) t) *
      √((2 * g) ^ 2 + glue T (fun t ↦ bow' f k r₁ ((t - 0) / (T - 0)) / (T - 0))
        (fun t ↦ bow' k h r₂ ((t - T) / (1 - T)) / (1 - T)) t ^ 2)) =
      glue T (fun t ↦ 2 * √(f + k - 2 * r₁) * bow f k r₁ ((t - 0) / (T - 0)) / (T - 0))
        (fun t ↦ 2 * √(k + h - 2 * r₂) * bow k h r₂ ((t - T) / (1 - T)) / (1 - T)) := by
  ext t
  unfold glue
  split_ifs
  · exact bow_weight H.hg (by linarith [H.hT0]) (by rw [H.h₁, sub_zero]) H.s₁ _
  · exact bow_weight H.hg (by linarith [H.hT1]) H.h₂ H.s₂ _

theorem TwoArcs.integral {f h g T k r₁ r₂ : ℝ} (H : TwoArcs f h g T k r₁ r₂) :
    IntervalIntegrable
      (glue T (fun t ↦ 2 * √(f + k - 2 * r₁) * bow f k r₁ ((t - 0) / (T - 0)) / (T - 0))
        (fun t ↦ 2 * √(k + h - 2 * r₂) * bow k h r₂ ((t - T) / (1 - T)) / (1 - T)))
      MeasureTheory.volume 0 1 ∧
      ∫ t in (0 : ℝ)..1,
        glue T (fun t ↦ 2 * √(f + k - 2 * r₁) * bow f k r₁ ((t - 0) / (T - 0)) / (T - 0))
          (fun t ↦ 2 * √(k + h - 2 * r₂) * bow k h r₂ ((t - T) / (1 - T)) / (1 - T)) t =
        value f k r₁ + value k h r₂ := by
  have := glue_integral H.hT0.le H.hT1.le
    ((bow_weight_continuous f k r₁ 0 (T - 0)).intervalIntegrable 0 T)
    ((bow_weight_continuous k h r₂ T (1 - T)).intervalIntegrable T 1)
  rwa [bow_integral H.hT0, bow_integral H.hT1] at this

/-- The curve made of the two parabolas. -/
noncomputable def TwoArcs.path {f h g T k r₁ r₂ : ℝ} (H : TwoArcs f h g T k r₁ r₂) :
    Path f h g where
  y t := 2 * g * t
  x := glue T (fun t ↦ bow f k r₁ ((t - 0) / (T - 0))) (fun t ↦ bow k h r₂ ((t - T) / (1 - T)))
  y' _ := 2 * g
  x' := glue T (fun t ↦ bow' f k r₁ ((t - 0) / (T - 0)) / (T - 0))
    (fun t ↦ bow' k h r₂ ((t - T) / (1 - T)) / (1 - T))
  cont_y := by fun_prop
  cont_x := (glue_continuous (bow_continuous _ _ _ _ _) (bow_continuous _ _ _ _ _) (by
    have := H.hT0.ne'
    rw [sub_zero, div_self this, sub_self, zero_div]
    unfold bow
    ring)).continuousOn
  deriv_y t _ := by simpa using ((hasDerivAt_id t).const_mul (2 * g)).hasDerivWithinAt
  deriv_x t _ := glue_deriv (hasDerivAt_bow _ _ _ _ _ t).hasDerivWithinAt
    (hasDerivAt_bow _ _ _ _ _ t).hasDerivWithinAt
  integrable := by
    rw [H.weight]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 H.integral.1
  depth t _ := by
    unfold glue
    split_ifs
    · exact (bow_pos (mul_pos H.hg H.hT0) H.h₁ H.s₁ _).le
    · exact (bow_pos (mul_pos H.hg (sub_pos.2 H.hT1)) H.h₂ H.s₂ _).le
  start_y := by ring
  start_x := by rw [glue_left H.hT0]; unfold bow; ring
  end_y := by ring
  end_x := by
    rw [glue_right H.hT1.le, div_self (sub_pos.2 H.hT1).ne']
    unfold bow
    ring

theorem TwoArcs.momentum {f h g T k r₁ r₂ : ℝ} (H : TwoArcs f h g T k r₁ r₂) :
    H.path.momentum = value f k r₁ + value k h r₂ := by
  rw [← H.integral.2, ← H.weight]
  rfl

/-! ### Local minima -/

/-- **A minimum « in its kind »** (§§ 14–15): the curve has at most the momentum of every curve
from `F` to `H` that is close to it at every point. -/
@[euler "E735, 24-25"]
def Path.IsLocalMin {f h g : ℝ} (γ : Path f h g) : Prop :=
  ∃ ε > 0, ∀ δ : Path f h g,
    (∀ t ∈ Icc (0 : ℝ) 1, |δ.y t - γ.y t| < ε ∧ |δ.x t - γ.x t| < ε) → γ.momentum ≤ δ.momentum

/-- `f + h > 2r` when `rr = fh - gg` and `g ≠ 0`. -/
theorem sum_pos {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g)
    (hr : r ^ 2 = f * h - g ^ 2) : 0 < f + h - 2 * r := by
  have : 2 * r < f + h := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by nlinarith [sq_nonneg (f - h), pow_pos hg 2])
  linarith

/-- **The broken line is a local minimum**, as Euler says. -/
@[euler "E735, 24-25"]
theorem brokenLine_isLocalMin {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g) :
    (brokenLine g hf hh).IsLocalMin := by
  refine ⟨min (g / 2) (g ^ 2 / (16 * f)), by positivity, fun δ hδ ↦ ?_⟩
  rw [brokenLine_momentum]
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨h1, h2⟩ := hδ _ hm
  have ey : (brokenLine g hf hh).y (1 / 2) = g := by
    dsimp only [brokenLine]
    rw [glue_right (by norm_num), glue_left (by norm_num)]
    ring
  have ex : (brokenLine g hf hh).x (1 / 2) = 0 := by
    dsimp only [brokenLine]
    rw [glue_right (by norm_num), glue_left (by norm_num)]
  rw [ey] at h1
  rw [ex, sub_zero] at h2
  have h3 := (abs_lt.1 (h1.trans_le (min_le_left _ _))).1
  have h4 := (abs_lt.1 (h2.trans_le (min_le_right _ _))).2
  refine δ.through_boundary hf hm ?_
  rw [lt_div_iff₀ (by positivity)] at h4
  nlinarith

theorem value_eq_lower {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hr0 : 0 ≤ r)
    (hr : r ^ 2 = f * h - g ^ 2) : value f h r = lower f (2 * g) h := by
  rw [lower_eq hf hh (by nlinarith [sq_nonneg r]), ← hr, sqrt_sq hr0, value]

@[euler "E735, 24-25"]
theorem value_eq_upper {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hr0 : r ≤ 0)
    (hr : r ^ 2 = f * h - g ^ 2) : value f h r = upper f (2 * g) h := by
  rw [upper_eq hf hh (by nlinarith [sq_nonneg r]), ← hr, sqrt_sq_eq_abs, abs_of_nonpos hr0, value]
  ring_nf

/-- **The lower parabola is a local minimum.** -/
@[euler "E735, 23"]
theorem lower_isLocalMin {f h g r : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g) (hR : 0 < r)
    (hr : r ^ 2 = f * h - g ^ 2) : (parabola hg hr (sum_pos hf hh hg hr)).IsLocalMin := by
  obtain ⟨m, hm⟩ : ∃ m, m = min f r := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min hf hR
  have hmf : m ≤ f := hm ▸ min_le_left _ _
  have hmr : m ≤ r := hm ▸ min_le_right _ _
  refine ⟨min 1 (4 * m ^ 2 / (4 * f + 4 * g + 1)), by positivity, fun δ hδ ↦ ?_⟩
  rw [parabola_momentum, value_eq_lower hf hh hR.le hr]
  refine δ.inside hf fun t ht ↦ ?_
  obtain ⟨h1, h2⟩ := hδ t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min 1 (4 * m ^ 2 / (4 * f + 4 * g + 1)) := ⟨_, rfl⟩
  rw [← hε] at h1 h2
  have he1 : ε ≤ 1 := hε ▸ min_le_left _ _
  have he2 : ε * (4 * f + 4 * g + 1) ≤ 4 * m ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hε ▸ min_le_right _ _
  have he0 : 0 < ε := (abs_nonneg _).trans_lt h1
  change |δ.y t - 2 * g * t| < ε at h1
  change |δ.x t - bow f h r ((t - 0) / (1 - 0))| < ε at h2
  rw [sub_zero, sub_zero, div_one] at h2
  have hb : 4 * f * bow f h r t = (2 * g * t) ^ 2 + 4 * (f * (1 - t) + r * t) ^ 2 := by
    unfold bow
    linear_combination -4 * t ^ 2 * hr
  have hb2 : m ≤ f * (1 - t) + r * t := by nlinarith [ht.1, ht.2]
  have hb3 : m ^ 2 ≤ (f * (1 - t) + r * t) ^ 2 := pow_le_pow_left₀ hm0.le hb2 2
  have h3 := (abs_lt.1 h2).1
  have h4 : δ.y t ^ 2 < (2 * g * t + ε) ^ 2 := by
    refine sq_lt_sq' ?_ ?_
    · have := (abs_lt.1 h1).1
      have : 0 < 2 * g * t := mul_pos (by positivity) ht.1
      linarith
    · linarith [(abs_lt.1 h1).2]
  have h5 : 2 * g * t * ε ≤ 2 * g * ε :=
    mul_le_mul_of_nonneg_right (by nlinarith [ht.2]) he0.le
  have h6 : ε ^ 2 ≤ ε := by nlinarith
  have h7 : 4 * f * (bow f h r t - ε) < 4 * f * δ.x t :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  nlinarith

/-- The other parabola through the same two points has a smaller momentum when it is the lower
one. -/
theorem value_lt {f h r : ℝ} (hr : 0 < r) (hs : 0 < f + h - 2 * r) :
    value f h r < value f h (-r) := by
  unfold value
  have h1 := sq_sqrt hs.le
  have h2 := sq_sqrt (show 0 ≤ f + h - 2 * -r by linarith)
  refine lt_of_pow_lt_pow_left₀ 2
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sqrt_nonneg _)) ?_
  rw [mul_pow, mul_pow _ √(f + h - 2 * -r), h1, h2]
  nlinarith [pow_pos hr 3]

/-- **The upper parabola is not a local minimum**, against **§ 13**. -/
@[euler "E735, 23"]
theorem upper_not_isLocalMin {f h g R : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g) (hR : 0 < R)
    (hr' : (-R) ^ 2 = f * h - g ^ 2) :
    ¬ (parabola hg hr' (sum_pos hf hh hg hr')).IsLocalMin := by
  rintro ⟨ε, hε, hmin⟩
  have hr : R ^ 2 = f * h - g ^ 2 := by rw [← hr', neg_sq]
  have hs := sum_pos hf hh hg hr'
  rw [parabola_momentum] at hmin
  dsimp only [parabola] at hmin
  -- the point `P`, a little after the conjugate point
  obtain ⟨d, hd0, hdε, hdR⟩ : ∃ d, 0 < d ∧ d < ε ∧ d < R :=
    ⟨min ε R / 2, by positivity, by linarith [min_le_left ε R, lt_min hε hR],
      by linarith [min_le_right ε R, lt_min hε hR]⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (f + d) / (f + R) := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have hT1 : T < 1 := by rw [hT, div_lt_one (by positivity)]; linarith
  have hTd : T * (f + R) = f + d := by rw [hT]; field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = bow f h (-R) T := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact bow_pos hg (by rw [neg_sq, hr]) hs T
  have hd2 : d ^ 2 = f * k - (g * T) ^ 2 := by
    rw [show d = T * (f + R) - f by linarith, hk, bow]
    linear_combination T ^ 2 * hr
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, r₂ = k + (1 - T) * (-(f + R) + (f + h + 2 * R) * T) := ⟨_, rfl⟩
  have h2 : r₂ ^ 2 = k * h - (g * (1 - T)) ^ 2 := by
    rw [hr₂, hk, bow]
    linear_combination (1 - T) ^ 2 * hr
  have H : TwoArcs f h g T k d r₂ := ⟨hg, hT0, hT1, hd2, h2, sum_pos hf hk0 (mul_pos hg hT0) hd2,
    sum_pos hk0 hh (mul_pos hg (sub_pos.2 hT1)) h2⟩
  have hs' : 0 < f + h - 2 * -R := hs
  have e1 : √(f + k - 2 * -d) = T * √(f + h - 2 * -R) := by
    rw [show f + k - 2 * -d = T ^ 2 * (f + h - 2 * -R) by
      rw [show d = T * (f + R) - f by linarith, hk, bow]; ring, Real.sqrt_mul (by positivity),
      sqrt_sq hT0.le]
  have e2 : √(k + h - 2 * r₂) = (1 - T) * √(f + h - 2 * -R) := by
    rw [show k + h - 2 * r₂ = (1 - T) ^ 2 * (f + h - 2 * -R) by
      rw [hr₂, hk, bow]; ring, Real.sqrt_mul (by positivity), sqrt_sq (by linarith)]
  -- the upper parabola is made of two arcs
  have hsum : value f k (-d) + value k h r₂ = value f h (-R) := by
    unfold value
    rw [e1, e2, hr₂, show d = T * (f + R) - f by linarith, hk, bow]
    ring
  have hle := hmin H.path fun t ht ↦ ?_
  · rw [H.momentum, ← hsum] at hle
    linarith [value_lt hd0 H.s₁]
  · refine ⟨by simpa [TwoArcs.path] using hε, ?_⟩
    dsimp only [TwoArcs.path]
    rcases lt_or_ge t T with hlt | hlt
    · rw [glue_left hlt]
      have hτ0 : 0 ≤ t / T := div_nonneg ht.1 hT0.le
      have hτ1 : t / T ≤ 1 := (div_le_one hT0).2 hlt.le
      have : bow f k d ((t - 0) / (T - 0)) - bow f h (-R) ((t - 0) / (1 - 0)) =
          4 * d * (t / T * (1 - t / T)) := by
        have ht' : t = t / T * T := by field_simp
        rw [sub_zero, sub_zero, sub_zero, div_one]
        generalize t / T = u at *
        rw [ht', show d = T * (f + R) - f by linarith, hk]
        unfold bow
        ring
      rw [this, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hτ0 (by linarith)))]
      nlinarith [sq_nonneg (t / T - 1 / 2)]
    · rw [glue_right hlt]
      have : bow k h r₂ ((t - T) / (1 - T)) - bow f h (-R) ((t - 0) / (1 - 0)) = 0 := by
        have h1T : 1 - T ≠ 0 := (sub_pos.2 hT1).ne'
        have ht' : t = T + (t - T) / (1 - T) * (1 - T) := by field_simp; ring
        rw [sub_zero, sub_zero, div_one]
        generalize (t - T) / (1 - T) = u at *
        rw [ht', hr₂, hk]
        unfold bow
        ring
      rw [this, abs_zero]
      exact hε

theorem gain_aux {σ ρ β N : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) (hρσ : ρ < σ) (hσN : σ < N)
    (hNβ : N < β) (hD : β ^ 2 - N ^ 2 = σ ^ 2 - ρ ^ 2) :
    (β - N) ^ 2 * (2 * β + N) < (σ - ρ) ^ 2 * (σ + 2 * ρ) := by
  have hL : 4 * N * ((β - N) ^ 2 * (2 * β + N)) ≤ 3 * (β ^ 2 - N ^ 2) ^ 2 := by
    have : 0 ≤ (β - N) ^ 2 * ((β - N) * (3 * β + N)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    linear_combination this
  have hR : 3 * (σ ^ 2 - ρ ^ 2) ^ 2 ≤ 4 * σ * ((σ - ρ) ^ 2 * (σ + 2 * ρ)) := by
    have : 0 ≤ (σ - ρ) ^ 2 * ((σ - ρ) * (σ + 3 * ρ)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    linear_combination this
  have hR0 : 0 < (σ - ρ) ^ 2 * (σ + 2 * ρ) :=
    mul_pos (pow_pos (sub_pos.2 hρσ) 2) (by linarith)
  have h1 : 4 * σ * ((σ - ρ) ^ 2 * (σ + 2 * ρ)) < 4 * N * ((σ - ρ) ^ 2 * (σ + 2 * ρ)) :=
    mul_lt_mul_of_pos_right (by linarith) hR0
  rw [hD] at hL
  exact lt_of_mul_lt_mul_left ((hL.trans hR).trans_lt h1) (by linarith)

/-- The gain in the limiting case. With `N = hT + f`, `σ = hT`, `D = fh(1 - T)²` it comes down to
`(β - N)² (2β + N) < (σ - ρ)² (σ + 2ρ)`, where `ββ = NN + D` and `ρρ = σσ - D`. -/
theorem limit_gain {f h T ρ : ℝ} (hf : 0 < f) (hh : 0 < h) (hT0 : 0 < T) (hT1 : T < 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 = (h * T) ^ 2 - f * h * (1 - T) ^ 2) :
    value f (h * T ^ 2) 0 + value (h * T ^ 2) h ρ < value f h 0 := by
  have hk : 0 < h * T ^ 2 := by positivity
  have hD : 0 < f * h * (1 - T) ^ 2 := mul_pos (by positivity) (pow_pos (sub_pos.2 hT1) 2)
  have hs : 0 < h * T ^ 2 + h - 2 * ρ := by
    have : ρ < h * T := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
    nlinarith [mul_pos hh (pow_pos (sub_pos.2 hT1) 2)]
  have hX := sq_sqrt hs.le
  have hA := sq_sqrt (show 0 ≤ f + h by positivity)
  have hB := sq_sqrt (show 0 ≤ f + h * T ^ 2 by positivity)
  have hBA : √(f + h * T ^ 2) < √(f + h) := by
    refine sqrt_lt_sqrt (by positivity) ?_
    nlinarith [mul_pos hh (sub_pos.2 (pow_lt_one₀ hT0.le hT1 two_ne_zero))]
  have hB0 := sqrt_pos.2 (show 0 < f + h * T ^ 2 by positivity)
  unfold value
  simp only [mul_zero, sub_zero, add_zero]
  generalize √(f + h) = A at *
  generalize √(f + h * T ^ 2) = B at *
  have hA0 : 0 < A := hB0.trans hBA
  suffices hX2 : (h * T ^ 2 + h + ρ) * √(h * T ^ 2 + h - 2 * ρ) < A ^ 3 - B ^ 3 by
    have e1 : (f + h) * A = A ^ 3 := by rw [← hA]; ring
    have e2 : (f + h * T ^ 2) * B = B ^ 3 := by rw [← hB]; ring
    linarith
  refine lt_of_pow_lt_pow_left₀ 2 (sub_nonneg.2 (pow_le_pow_left₀ hB0.le hBA.le 3)) ?_
  rw [mul_pow, hX]
  obtain ⟨β, hβ⟩ : ∃ β, β = A * B := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = h * T := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = σ + f := ⟨_, rfl⟩
  obtain ⟨D, hDe⟩ : ∃ D, D = f * h * (1 - T) ^ 2 := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ2 : β ^ 2 = N ^ 2 + D := by
    rw [hβ, mul_pow, hA, hB, hN, hσ, hDe]; ring
  rw [← hσ, ← hDe] at hρ
  rw [← hDe] at hD
  have hNβ : N < β := lt_of_pow_lt_pow_left₀ 2 hβ0.le (by linarith)
  have hρσ : ρ < σ := lt_of_pow_lt_pow_left₀ 2 hσ0.le (by linarith)
  have hsq : (A ^ 3 - B ^ 3) ^ 2 = (A ^ 2 + B ^ 2 - 2 * β) * (A ^ 2 + B ^ 2 + β) ^ 2 := by
    rw [hβ]; ring
  have hdiff : (A ^ 3 - B ^ 3) ^ 2 - (h * T ^ 2 + h + ρ) ^ 2 * (h * T ^ 2 + h - 2 * ρ) =
      (σ - ρ) ^ 2 * (σ + 2 * ρ) - (β - N) ^ 2 * (2 * β + N) := by
    have e1 : (A ^ 2 + B ^ 2 - 2 * β) * (A ^ 2 + B ^ 2 + β) ^ 2 =
        (A ^ 2 + B ^ 2) ^ 3 - 3 * (A ^ 2 + B ^ 2) * β ^ 2 - 2 * β * β ^ 2 := by ring
    have e2 : (h * T ^ 2 + h + ρ) ^ 2 * (h * T ^ 2 + h - 2 * ρ) =
        (h * T ^ 2 + h) ^ 3 - 3 * (h * T ^ 2 + h) * ρ ^ 2 - 2 * ρ * ρ ^ 2 := by ring
    have e3 : (σ - ρ) ^ 2 * (σ + 2 * ρ) = σ ^ 3 - 3 * σ * ρ ^ 2 + 2 * ρ * ρ ^ 2 := by ring
    have e4 : (β - N) ^ 2 * (2 * β + N) = N ^ 3 - 3 * N * β ^ 2 + 2 * β * β ^ 2 := by ring
    rw [hsq, e1, e2, e3, e4, hβ2, hρ, hA, hB, hDe, hN, hσ]
    ring
  have := gain_aux hσ0 hρ0 hρσ (by linarith) hNβ (by linarith)
  linarith

/-- **The single parabola of the limiting case `gg = fh` is not a local minimum**, against
**§ 14**. -/
@[euler "E735, 24"]
theorem single_not_isLocalMin {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g)
    (hgg : g ^ 2 = f * h) :
    ¬ (parabola (r := 0) hg (by rw [hgg]; ring)
      (show 0 < f + h - 2 * 0 by linarith)).IsLocalMin := by
  rintro ⟨ε, hε, hmin⟩
  rw [parabola_momentum] at hmin
  dsimp only [parabola] at hmin
  -- a point `P` of the bounding parabola, close to `H`
  let q : ℝ → ℝ := fun T ↦ (h * T) ^ 2 - f * h * (1 - T) ^ 2
  let B : ℝ → ℝ := fun T ↦ 2 * |h * T ^ 2 - √(q T)| + |h * T ^ 2 + h - 2 * √(q T)| +
    |h * T ^ 2 - h| + 2 * (f + h) * |1 - T|
  have hq : Continuous q := by fun_prop
  have hB : Continuous B := by fun_prop
  have hq1 : q 1 = h ^ 2 := by simp only [q]; ring
  have hB1 : B 1 = 0 := by
    simp only [B, hq1, sqrt_sq hh.le]
    norm_num
    ring_nf
  have e1 : ∀ᶠ T in nhdsWithin 1 (Iio (1 : ℝ)), 0 < q T :=
    nhdsWithin_le_nhds (hq.continuousAt.eventually_const_lt (by rw [hq1]; positivity))
  have e2 : ∀ᶠ T in nhdsWithin 1 (Iio (1 : ℝ)), B T < ε :=
    nhdsWithin_le_nhds (hB.continuousAt.eventually_lt_const (by rw [hB1]; exact hε))
  have e3 : ∀ᶠ T in nhdsWithin 1 (Iio (1 : ℝ)), 0 < T :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  obtain ⟨T, ⟨⟨hqT, hBT⟩, hT0⟩, hT1⟩ := (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
  have hT1 : T < 1 := hT1
  have hρ := sq_sqrt hqT.le
  have hρ0 := sqrt_nonneg (q T)
  simp only [B] at hBT
  generalize √(q T) = ρ at *
  simp only [q] at hρ
  have h1T := sub_pos.2 hT1
  have h2 : ρ ^ 2 = h * T ^ 2 * h - (g * (1 - T)) ^ 2 := by rw [hρ, mul_pow g, hgg]; ring
  have H : TwoArcs f h g T (h * T ^ 2) 0 ρ := ⟨hg, hT0, hT1, by rw [mul_pow, hgg]; ring, h2,
    by simp only [mul_zero, sub_zero]; positivity,
    sum_pos (by positivity) hh (mul_pos hg h1T) h2⟩
  have hle := hmin H.path fun t ht ↦ ?_
  · rw [H.momentum] at hle
    exact absurd hle (not_le.2 (limit_gain hf hh hT0 hT1 hρ0 hρ))
  · refine ⟨by simpa [TwoArcs.path] using hε, ?_⟩
    dsimp only [TwoArcs.path]
    rw [sub_zero t, sub_zero (1 : ℝ), div_one]
    rw [abs_of_pos h1T] at hBT
    have hfh : 0 < (f + h) * (1 - T) := by positivity
    rcases lt_or_ge t T with hlt | hlt
    · rw [glue_left hlt]
      have hτ0 : 0 ≤ t / T := div_nonneg ht.1 hT0.le
      have hτ1 : t / T ≤ 1 := (div_le_one hT0).2 hlt.le
      have : bow f (h * T ^ 2) 0 ((t - 0) / (T - 0)) - bow f h 0 t =
          -(f * (1 - T) * (t / T * (2 - t / T * (1 + T)))) := by
        have ht' : t = t / T * T := by field_simp
        rw [sub_zero, sub_zero]
        generalize t / T = u at *
        rw [ht']
        unfold bow
        ring
      have h3 : 0 ≤ t / T * (2 - t / T * (1 + T)) := mul_nonneg hτ0 (by nlinarith)
      have h4 : t / T * (2 - t / T * (1 + T)) ≤ 2 := by nlinarith [mul_nonneg hτ0 hτ0]
      rw [this, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) h3)]
      have h5 : f * (1 - T) * (t / T * (2 - t / T * (1 + T))) ≤ f * (1 - T) * 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have := mul_pos hh h1T
      linarith [abs_nonneg (h * T ^ 2 - ρ), abs_nonneg (h * T ^ 2 + h - 2 * ρ),
        abs_nonneg (h * T ^ 2 - h)]
    · rw [glue_right hlt]
      have hu0 : 0 ≤ (t - T) / (1 - T) := div_nonneg (sub_nonneg.2 hlt) h1T.le
      have hu1 : (t - T) / (1 - T) ≤ 1 := (div_le_one h1T).2 (by linarith [ht.2])
      generalize (t - T) / (1 - T) = u at *
      have : bow (h * T ^ 2) h ρ u - bow f h 0 t = -(2 * u) * (h * T ^ 2 - ρ) +
          u ^ 2 * (h * T ^ 2 + h - 2 * ρ) + (h * T ^ 2 - h) +
          (1 - t) * (-(2 * f) + (f + h) * (1 + t)) := by
        unfold bow
        ring
      rw [this]
      have a1 : |-(2 * u) * (h * T ^ 2 - ρ)| ≤ 2 * |h * T ^ 2 - ρ| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have a2 : |u ^ 2 * (h * T ^ 2 + h - 2 * ρ)| ≤ |h * T ^ 2 + h - 2 * ρ| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu0 hu1)
      have a3 : |(1 - t) * (-(2 * f) + (f + h) * (1 + t))| ≤ (1 - T) * (2 * (f + h)) := by
        rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
        refine mul_le_mul (by linarith) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) h1T.le
        · nlinarith [ht.1, mul_nonneg (add_pos hf hh).le ht.1]
        · nlinarith [ht.2, mul_nonneg (add_pos hf hh).le (sub_nonneg.2 ht.2)]
      refine (abs_add_le _ _).trans_lt ?_
      have b1 := abs_add_le (-(2 * u) * (h * T ^ 2 - ρ) + u ^ 2 * (h * T ^ 2 + h - 2 * ρ))
        (h * T ^ 2 - h)
      have b2 := abs_add_le (-(2 * u) * (h * T ^ 2 - ρ)) (u ^ 2 * (h * T ^ 2 + h - 2 * ρ))
      linarith

/-- **The least momentum of all** is attained: by the broken line, or by the lower parabola. -/
@[euler "E735, 23-25"]
theorem exists_least {f h g : ℝ} (hf : 0 < f) (hh : 0 < h) (hg : 0 < g) :
    ∃ γ : Path f h g, (∀ δ : Path f h g, γ.momentum ≤ δ.momentum) ∧
      γ.momentum = if g ^ 2 < f * h then min (lower f (2 * g) h) (broken f h) else broken f h := by
  split_ifs with hgg
  · have hr := sq_sqrt (sub_nonneg.2 hgg.le)
    have hp := parabola_momentum hg hr (sum_pos hf hh hg hr)
    rw [value_eq_lower hf hh (sqrt_nonneg _) hr] at hp
    rcases le_total (lower f (2 * g) h) (broken f h) with hl | hl
    · refine ⟨parabola hg hr (sum_pos hf hh hg hr), fun δ ↦ ?_, by rw [hp, min_eq_left hl]⟩
      rw [hp]
      exact (min_eq_left hl).symm.le.trans (δ.absolute hf)
    · refine ⟨brokenLine g hf hh, fun δ ↦ ?_, by rw [brokenLine_momentum, min_eq_right hl]⟩
      rw [brokenLine_momentum]
      exact (min_eq_right hl).symm.le.trans (δ.absolute hf)
  · refine ⟨brokenLine g hf hh, fun δ ↦ ?_, brokenLine_momentum hf hh⟩
    rw [brokenLine_momentum]
    exact δ.absolute_far hf (not_lt.1 hgg)

end Euler.E735
