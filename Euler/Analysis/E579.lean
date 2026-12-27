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
# Euler, E579: the balloon on the slate (pp. 265–268)

« Calculs sur les ballons aérostatiques faits par feu M. Léonard Euler, tels qu'on les a trouvés sur
son ardoise, après sa mort arrivée le 7 septembre 1783 », Mémoires de l'académie royale des sciences
de Paris 1781 (printed 1784), pp. 264–268.

**What the pages state.** A globe of radius `a` rises from rest. The air that it displaces weighs `λ`
times as much as the globe, and the pressure at the height `x` is `e^(-x/k)`. With `g` for the height
of fall in one second, and `b = 8a/3λ`, the speed `v` obeys (p. 266)
`2v dv + (vv/b) e^(-x/k) dx = 4g dx (λ e^(-x/k) - 1)`.
The « integral » given next is that of `2v dv + (vv/b) dx = 4g dx (λ - 1 - λx/k)`:
`vv = (4λgb/k)((b + f)(1 - e^(-x/b)) - x)`, with `f = (λ - 1)k/λ`. The page does not mention the
change. The greatest height `AH` is where this vanishes. For `a = 30` feet, `λ = 5`, `k = 24000` feet
the page finds `b = 16`, `AH = 19200` feet, the greatest speed `64` feet, and the time `10'32"`.

**What this file proves.** Euler's integral is right for the simplified equation (`euler_integral`),
and so is the place of the greatest speed (`euler_fastest`). But a globe that obeys the first
equation comes to rest between the heights `k log λ` and `k log λ + 4a` (`height`; `exists_top`
shows that there is exactly one such height). In the example this is between `38600` and `38760`
feet, more than twice the height that the simplified equation gives (`example_height`), and the
ascent takes more than `650"` (`example_time`). The time printed, `632"`, does not follow from the
formula of p. 267 either, which gives `600"` (`euler_numbers`).

**Conventions.** The equation of motion is in the time `t`, `v dv = dx (dv/dt)`. The example is
taken with `g = 16` feet, the value that gives the printed `64` feet exactly.

**Limits.** Euler's model of the air and of its resistance is taken as it stands. That the globe
comes to rest after a finite time is a hypothesis (`IsAscent`), not a theorem. The text printed is a
copy of a slate, so that the silence about the change may not be Euler's.
-/

open Real Set

namespace Euler.E579

/-! ### The simplified equation -/

/-- Euler's expression for the square of the speed at the height `x` (**p. 266**). -/
noncomputable def V (g b k l x : ℝ) : ℝ :=
  4 * l * g * b / k * ((b + (l - 1) * k / l) * (1 - exp (-x / b)) - x)

/-- **Euler's integral** (**p. 266**) solves the simplified equation. -/
@[euler "E579, 266"]
theorem euler_integral {g b k l : ℝ} (hb : b ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) (x : ℝ) :
    V g b k l 0 = 0 ∧
      HasDerivAt (V g b k l) (4 * g * (l - 1 - l * x / k) - V g b k l x / b) x := by
  refine ⟨by simp [V], ?_⟩
  have h1 : HasDerivAt (fun x ↦ exp (-x / b)) (exp (-x / b) * (-1 / b)) x :=
    ((hasDerivAt_neg x).div_const b).exp
  refine ((((h1.const_sub 1).const_mul (b + (l - 1) * k / l)).sub
    (hasDerivAt_id x)).const_mul (4 * l * g * b / k)).congr_deriv ?_
  unfold V
  field_simp
  ring

/-- **The greatest speed** of the simplified equation is at `AF = b log (n + 1)`, where
`n + 1 = (b + f)/b` (**p. 268**). -/
@[euler "E579, 268"]
theorem euler_fastest {g b k l : ℝ} (hg : 0 < g) (hb : 0 < b) (hk : 0 < k) (hl : 1 < l) (x : ℝ) :
    V g b k l x ≤ V g b k l (b * log ((b + (l - 1) * k / l) / b)) := by
  have hl0 : 0 < l := by linarith
  have hf : 0 < b + (l - 1) * k / l := by
    have : 0 < l - 1 := by linarith
    positivity
  obtain ⟨u, hu⟩ : ∃ u, u = (b + (l - 1) * k / l) / b := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hbf : b + (l - 1) * k / l = b * u := by rw [hu]; field_simp
  unfold V
  rw [← hu, hbf]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : exp (-(b * log u) / b) = u⁻¹ := by
    rw [show -(b * log u) / b = -log u by field_simp, exp_neg, exp_log hu0]
  have h2 := add_one_le_exp (log u + -x / b)
  rw [exp_add, exp_log hu0] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hb.le
  have h4 : b * (log u + -x / b + 1) = b * log u - x + b := by field_simp; ring
  have h5 : b * u * (1 - u⁻¹) = b * u - b := by field_simp
  rw [h1, h5]
  linarith

/-- The height where Euler's expression vanishes is below `b + f` (**p. 267**). -/
theorem euler_height_lt {g b k l H : ℝ} (hg : 0 < g) (hb : 0 < b) (hk : 0 < k) (hl : 1 < l)
    (hH : V g b k l H = 0) : H < b + (l - 1) * k / l := by
  have hl0 : 0 < l := by linarith
  have hf : 0 < b + (l - 1) * k / l := by
    have : 0 < l - 1 := by linarith
    positivity
  unfold V at hH
  have h1 := (mul_eq_zero.1 hH).resolve_left (by positivity)
  nlinarith [mul_pos hf (exp_pos (-H / b))]

/-- **The numbers of the example** (**p. 268**) that follow from Euler's formulas: `b = 16`,
`n = 1200`, the greatest speed `64`; and the time of the ascent, `600"`, where the page has
`10'32"`. -/
@[euler "E579, 268"]
theorem euler_numbers :
    (8 * 30 / (3 * 5) : ℝ) = 16 ∧ (3 * (5 - 1) * 24000 / (8 * 30) : ℝ) = 1200 ∧
      2 * 16 * √(5 * 1200 * 16 / 24000) = 64 ∧ √(24000 * 19200 / (5 * 16 * 16)) = 600 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [show (5 * 1200 * 16 / 24000 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    norm_num
  · rw [show (24000 * 19200 / (5 * 16 * 16) : ℝ) = 600 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-! ### The equation of p. 266 as it stands -/

/-- The integrating factor. -/
noncomputable def E (b k x : ℝ) : ℝ := exp (-(k / b) * exp (-x / k))

/-- The square of the speed at the height `x` times `E`. -/
noncomputable def G (g b k l x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, 4 * g * (l * exp (-s / k) - 1) * E b k s

theorem E_pos (b k x : ℝ) : 0 < E b k x := exp_pos _

theorem hasDerivAt_exp (k x : ℝ) :
    HasDerivAt (fun x ↦ exp (-x / k)) (exp (-x / k) * (-1 / k)) x :=
  ((hasDerivAt_neg x).div_const k).exp

theorem hasDerivAt_E {b k : ℝ} (hb : b ≠ 0) (hk : k ≠ 0) (x : ℝ) :
    HasDerivAt (E b k) (exp (-x / k) / b * E b k x) x := by
  refine (((hasDerivAt_exp k x).const_mul (-(k / b))).exp).congr_deriv ?_
  unfold E
  field_simp

theorem hasDerivAt_G (g b k l x : ℝ) :
    HasDerivAt (G g b k l) (4 * g * (l * exp (-x / k) - 1) * E b k x) x := by
  have : Continuous fun s ↦ 4 * g * (l * exp (-s / k) - 1) * E b k s := by
    unfold E
    fun_prop
  exact (this.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem G_zero (g b k l : ℝ) : G g b k l 0 = 0 := intervalIntegral.integral_same

theorem continuous_G (g b k l : ℝ) : Continuous (G g b k l) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_G g b k l x).continuousAt

theorem lift_eq {k l : ℝ} (hk : k ≠ 0) (hl : 0 < l) (x : ℝ) :
    l * exp (-x / k) = exp ((k * log l - x) / k) := by
  rw [show (k * log l - x) / k = log l + -x / k by field_simp; ring, exp_add, exp_log hl]

theorem G_strictMonoOn {g b k l : ℝ} (hg : 0 < g) (hk : 0 < k) (hl : 0 < l) :
    StrictMonoOn (G g b k l) (Iic (k * log l)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_G ..).continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_G ..).deriv, lift_eq hk.ne' hl]
  have h1 : 1 < exp ((k * log l - x) / k) :=
    one_lt_exp_iff.2 (div_pos (sub_pos.2 hx) hk)
  exact mul_pos (mul_pos (by positivity) (by linarith)) (E_pos ..)

theorem G_strictAntiOn {g b k l : ℝ} (hg : 0 < g) (hk : 0 < k) (hl : 0 < l) :
    StrictAntiOn (G g b k l) (Ici (k * log l)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (continuous_G ..).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_G ..).deriv, lift_eq hk.ne' hl]
  have h1 : exp ((k * log l - x) / k) < 1 := by
    rw [← exp_zero]
    exact exp_lt_exp.2 (div_neg_of_neg_of_pos (sub_neg.2 hx) hk)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (E_pos ..)

/-- A bound for the square of the speed up to the height `k log λ`. -/
theorem G_le {g b k l : ℝ} (hg : 0 < g) (hb : 0 < b) (hk : 0 < k) (hl : 1 < l) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ k * log l) :
    G g b k l x ≤ (4 * g * b * (l - exp (x / k)) + 4 * g * b ^ 2 * l ^ 2 / k) * E b k x := by
  have hl0 : 0 < l := by linarith
  have hd : ∀ y, HasDerivAt (fun y ↦ (4 * g * b * (l - exp (y / k)) + 4 * g * b ^ 2 * l ^ 2 / k) *
      E b k y - G g b k l y)
      (4 * g * b / k * exp (-y / k) * (l ^ 2 - exp (y / k) ^ 2) * E b k y) y := by
    intro y
    have h1 : HasDerivAt (fun y ↦ exp (y / k)) (exp (y / k) * (1 / k)) y :=
      ((hasDerivAt_id y).div_const k).exp
    refine (((((h1.const_sub l).const_mul (4 * g * b)).add_const _).mul
      (hasDerivAt_E hb.ne' hk.ne' y)).sub (hasDerivAt_G g b k l y)).congr_deriv ?_
    have h2 : exp (-y / k) * exp (y / k) = 1 := by
      rw [← exp_add, show -y / k + y / k = 0 by ring, exp_zero]
    obtain ⟨p, hp⟩ : ∃ p, p = exp (y / k) := ⟨_, rfl⟩
    have hp0 : p ≠ 0 := by rw [hp]; exact (exp_pos _).ne'
    rw [← hp] at h2 ⊢
    rw [eq_inv_of_mul_eq_one_left h2]
    field_simp
    ring
  have hm : MonotoneOn (fun y ↦ (4 * g * b * (l - exp (y / k)) + 4 * g * b ^ 2 * l ^ 2 / k) *
      E b k y - G g b k l y) (Icc 0 (k * log l)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have h3 : exp (y / k) ≤ l := by
      rw [← le_log_iff_exp_le hl0, div_le_iff₀ hk]
      linarith [hy.2]
    have h4 : 0 ≤ l ^ 2 - exp (y / k) ^ 2 := by
      have := pow_le_pow_left₀ (exp_pos (y / k)).le h3 2
      linarith
    have := E_pos b k y
    positivity
  have h5 := hm (left_mem_Icc.2 (hx0.trans hx)) ⟨hx0, hx⟩ hx0
  have h6 : 0 ≤ (4 * g * b * (l - exp (0 / k)) + 4 * g * b ^ 2 * l ^ 2 / k) * E b k 0 := by
    have : 0 ≤ l - 1 := by linarith
    have := E_pos b k 0
    rw [zero_div, exp_zero]
    positivity
  simp only [G_zero] at h5
  linarith

theorem exp_neg_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    1 - y + y ^ 2 / 2 - 2 / 9 * y ^ 3 ≤ exp (-y) := by
  have h2 := exp_bound (x := -y) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 3) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at h2
  have h3 := (abs_le.1 h2).1
  simp [Finset.sum_range_succ, Nat.factorial] at h3
  linarith

/-- At the height `k log λ + 4a` the globe would have come down already. Here `4a = 3bλ/2`. -/
theorem G_neg {g b k l : ℝ} (hg : 0 < g) (hb : 0 < b) (hk : 0 < k) (hl : 1 < l)
    (hs : 15 * (b * l) ≤ 2 * k) : G g b k l (k * log l + 3 / 2 * (b * l)) < 0 := by
  have hl0 : 0 < l := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = k * log l := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 3 / 2 * (b * l) := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; exact mul_nonneg hk.le (log_nonneg hl.le)
  rw [← hc, ← hL]
  by_contra! hcon
  have hanti := G_strictAntiOn (b := b) hg hk hl0
  rw [← hc] at hanti
  -- the square of the speed, and what it loses above `k log λ`
  have hd : ∀ x, HasDerivAt (fun x ↦ G g b k l x / E b k x +
      4 * g * ((x - c) + k * exp (-(x - c) / k))) (-(exp (-x / k) / b * (G g b k l x / E b k x))) x := by
    intro x
    have hE := (E_pos b k x).ne'
    have h1 : HasDerivAt (fun x ↦ exp (-(x - c) / k)) (exp (-(x - c) / k) * (-1 / k)) x :=
      ((((hasDerivAt_id x).sub_const c).neg).div_const k).exp
    refine (((hasDerivAt_G g b k l x).div (hasDerivAt_E hb.ne' hk.ne' x) hE).add
      ((((hasDerivAt_id x).sub_const c).add (h1.const_mul k)).const_mul (4 * g))).congr_deriv ?_
    rw [show -(x - c) / k = (k * log l - x) / k by rw [← hc]; ring, ← lift_eq hk.ne' hl0]
    field_simp
    ring
  have hm : AntitoneOn (fun x ↦ G g b k l x / E b k x +
      4 * g * ((x - c) + k * exp (-(x - c) / k))) (Icc c (c + L)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have h2 : 0 ≤ G g b k l y :=
      hcon.trans (hanti (mem_Ici.2 hy.1.le) (mem_Ici.2 (by linarith)) hy.2).le
    have := E_pos b k y
    have : 0 ≤ exp (-y / k) / b * (G g b k l y / E b k y) := by positivity
    linarith
  have h3 := hm (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  simp only [sub_self, neg_zero, zero_div, exp_zero, add_sub_cancel_left] at h3
  have h4 : G g b k l c / E b k c ≤ 4 * g * b ^ 2 * l ^ 2 / k := by
    rw [div_le_iff₀ (E_pos ..)]
    have h5 := G_le hg hb hk hl hc0 hc.le
    rwa [show c / k = log l by rw [hc]; field_simp, exp_log hl0, sub_self, mul_zero, zero_add] at h5
  have h6 : 0 ≤ G g b k l (c + L) / E b k (c + L) := div_nonneg hcon (E_pos ..).le
  obtain ⟨y, hy⟩ : ∃ y, y = L / k := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 / 5 := by
    rw [hy, div_le_iff₀ hk]
    linarith
  have h7 := exp_neg_ge hy0.le (by linarith)
  have h8 : 4 * g * b ^ 2 * l ^ 2 / k = 4 * g * k * (4 / 9 * y ^ 2) := by
    rw [hy, hL]
    field_simp
    ring
  rw [show -L / k = -y by rw [hy]; ring, show L = k * y by rw [hy]; field_simp] at h3
  rw [show L = k * y by rw [hy]; field_simp] at h6
  have h9 : 4 * g * k * (y - 1 + exp (-y) - 4 / 9 * y ^ 2) ≤ 0 := by linarith
  have h10 : 0 < y - 1 + exp (-y) - 4 / 9 * y ^ 2 := by nlinarith [pow_pos hy0 2]
  have : 0 < 4 * g * k * (y - 1 + exp (-y) - 4 / 9 * y ^ 2) := by positivity
  linarith

/-- Where the speed vanishes, the height is between `k log λ` and `k log λ + 4a`. -/
theorem top_bounds {g b k l h : ℝ} (hg : 0 < g) (hb : 0 < b) (hk : 0 < k) (hl : 1 < l)
    (hs : 15 * (b * l) ≤ 2 * k) (h0 : 0 < h) (hh : G g b k l h = 0) :
    k * log l < h ∧ h < k * log l + 3 / 2 * (b * l) := by
  have hl0 : 0 < l := by linarith
  have hc0 : 0 ≤ k * log l := mul_nonneg hk.le (log_nonneg hl.le)
  have h1 : k * log l < h := by
    by_contra! hcon
    have := G_strictMonoOn (b := b) hg hk hl0 (mem_Iic.2 hc0) (mem_Iic.2 hcon) h0
    rw [G_zero, hh] at this
    exact lt_irrefl _ this
  refine ⟨h1, ?_⟩
  by_contra! hcon
  have h2 := (G_strictAntiOn (b := b) hg hk hl0).antitoneOn
    (mem_Ici.2 (by have := mul_pos hb hl0; linarith)) (mem_Ici.2 h1.le) hcon
  rw [hh] at h2
  linarith [G_neg hg hb hk hl hs]

/-- **There is exactly one greatest height.** -/
@[euler "E579, 268"]
theorem exists_top {g b k l : ℝ} (hg : 0 < g) (hb : 0 < b) (hk : 0 < k) (hl : 1 < l)
    (hs : 15 * (b * l) ≤ 2 * k) : ∃! h, 0 < h ∧ G g b k l h = 0 := by
  have hl0 : 0 < l := by linarith
  have hc0 : 0 < k * log l := mul_pos hk (log_pos hl)
  have h1 : 0 < G g b k l (k * log l) := by
    have := G_strictMonoOn (b := b) hg hk hl0 (mem_Iic.2 hc0.le) (mem_Iic.2 le_rfl) hc0
    rwa [G_zero] at this
  have h2 : k * log l ≤ k * log l + 3 / 2 * (b * l) := by
    have := mul_pos hb hl0
    linarith
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc' h2 (continuous_G g b k l).continuousOn
    ⟨(G_neg hg hb hk hl hs).le, h1.le⟩
  refine ⟨h, ⟨hc0.trans_le hh.1, he⟩, fun h' ⟨h0', he'⟩ ↦ ?_⟩
  exact (G_strictAntiOn (b := b) hg hk hl0).injOn
    (mem_Ici.2 (top_bounds hg hb hk hl hs h0' he').1.le) (mem_Ici.2 hh.1) (he'.trans he.symm)

/-- **An ascent of the globe**: it starts from rest at the ground, goes up without stopping, and is at
rest again after the time `τ`. The equation of motion is that of **p. 266**. -/
structure IsAscent (g a k l τ : ℝ) (x v : ℝ → ℝ) : Prop where
  pos : 0 < τ
  cont : ContinuousOn x (Icc 0 τ)
  cont' : ContinuousOn v (Icc 0 τ)
  deriv : ∀ t ∈ Ioo 0 τ, HasDerivAt x (v t) t
  deriv' : ∀ t ∈ Ioo 0 τ, HasDerivAt v (2 * g * (l * exp (-x t / k) - 1 -
    3 * l / (8 * a) * (v t ^ 2 / (4 * g)) * exp (-x t / k))) t
  start : x 0 = 0
  rest : v 0 = 0
  up : ∀ t ∈ Ioo 0 τ, 0 < v t
  top : v τ = 0

theorem IsAscent.strictMonoOn {g a k l τ : ℝ} {x v : ℝ → ℝ} (h : IsAscent g a k l τ x v) :
    StrictMonoOn x (Icc 0 τ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 τ) h.cont fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(h.deriv t ht).deriv]
  exact h.up t ht

/-- **The equation of p. 266 integrated**: the square of the speed as a function of the height. -/
@[euler "E579, 266"]
theorem IsAscent.speed {g a k l τ : ℝ} {x v : ℝ → ℝ} (h : IsAscent g a k l τ x v) (hg : 0 < g)
    (ha : 0 < a) (hk : 0 < k) (hl : 0 < l) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    v t ^ 2 * E (8 * a / (3 * l)) k (x t) = G g (8 * a / (3 * l)) k l (x t) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 8 * a / (3 * l) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  rw [← hb]
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [h.rest, h.start, G_zero]
    ring
  have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl ht.2
  have hEc : Continuous (E b k) :=
    continuous_iff_continuousAt.2 fun y ↦ (hasDerivAt_E hb0.ne' hk.ne' y).continuousAt
  obtain ⟨s, -, he⟩ := exists_hasDerivAt_eq_slope
    (fun s ↦ v s ^ 2 * E b k (x s) - G g b k l (x s)) (fun _ ↦ 0) ht0
    ((((h.cont'.mono hsub).pow 2).mul (hEc.comp_continuousOn (h.cont.mono hsub))).sub
      ((continuous_G g b k l).comp_continuousOn (h.cont.mono hsub)))
    fun s hs ↦ by
      have hs' : s ∈ Ioo 0 τ := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hx := h.deriv s hs'
      refine ((((h.deriv' s hs').pow 2).mul ((hasDerivAt_E hb0.ne' hk.ne' (x s)).comp s hx)).sub
        ((hasDerivAt_G g b k l (x s)).comp s hx)).congr_deriv ?_
      rw [show 3 * l / (8 * a) = 1 / b by rw [hb]; field_simp]
      simp only [Function.comp, Pi.pow_apply]
      push_cast
      field_simp
      ring
  rw [eq_div_iff (sub_pos.2 ht0).ne', zero_mul, h.rest, h.start, G_zero] at he
  linarith

/-- **The greatest height**: the globe comes to rest less than two diameters above `k log λ`. -/
@[euler "E579, 267"]
theorem height {g a k l τ : ℝ} {x v : ℝ → ℝ} (h : IsAscent g a k l τ x v) (hg : 0 < g)
    (ha : 0 < a) (hk : 20 * a ≤ k) (hl : 1 < l) :
    k * log l < x τ ∧ x τ < k * log l + 4 * a := by
  have hl0 : 0 < l := by linarith
  have hk0 : 0 < k := by linarith
  have hbl : 8 * a / (3 * l) * l = 8 / 3 * a := by field_simp
  have h0 : 0 < x τ := by
    have := h.strictMonoOn (left_mem_Icc.2 h.pos.le) (right_mem_Icc.2 h.pos.le) h.pos
    rwa [h.start] at this
  have h1 := h.speed hg ha hk0 hl0 (right_mem_Icc.2 h.pos.le)
  rw [h.top, zero_pow two_ne_zero, zero_mul] at h1
  have h2 := top_bounds hg (by positivity) hk0 hl (by rw [hbl]; linarith) h0 h1.symm
  rw [hbl] at h2
  exact ⟨h2.1, by linarith [h2.2]⟩

/-! ### The example -/

theorem log_five : 1.609 < log 5 ∧ log 5 < 1.61 := by
  have h1 : (65 : ℝ) * log 2 < 28 * log 5 := by
    have := log_lt_log (by norm_num) (show (2 : ℝ) ^ 65 < 5 ^ 28 by norm_num)
    rw [log_pow, log_pow] at this
    exact_mod_cast this
  have h2 : (31 : ℝ) * log 5 < 72 * log 2 := by
    have := log_lt_log (by norm_num) (show (5 : ℝ) ^ 31 < 2 ^ 72 by norm_num)
    rw [log_pow, log_pow] at this
    exact_mod_cast this
  have h3 := log_two_gt_d9
  have h4 := log_two_lt_d9
  constructor <;> linarith

/-- **The height in the example**: between `38600` and `38760` feet, more than twice the height `H`
of the simplified equation, where the page has `19200` feet. -/
@[euler "E579, 268"]
theorem example_height {τ H : ℝ} {x v : ℝ → ℝ} (h : IsAscent 16 30 24000 5 τ x v)
    (hH : V 16 16 24000 5 H = 0) : 38600 < x τ ∧ x τ < 38760 ∧ H < 19216 ∧ 2 * H < x τ := by
  obtain ⟨h1, h2⟩ := height h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h3, h4⟩ := log_five
  have h5 := euler_height_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) hH
  norm_num at h5
  refine ⟨by linarith, by linarith, h5, by linarith⟩

/-- The speed in the example, below the height `k log λ`. -/
theorem example_speed {τ : ℝ} {x v : ℝ → ℝ} (h : IsAscent 16 30 24000 5 τ x v) {t : ℝ}
    (ht : t ∈ Icc 0 τ) (hx : x t ≤ 24000 * log 5) :
    v t ^ 2 ≤ 1024 * (5 - exp (x t / 24000)) + 18 := by
  have h0 : 0 ≤ x t := by
    have := h.strictMonoOn.monotoneOn (left_mem_Icc.2 h.pos.le) ht ht.1
    rwa [h.start] at this
  have h1 := h.speed (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  rw [show (8 * 30 / (3 * 5) : ℝ) = 16 by norm_num] at h1
  have h2 := G_le (g := 16) (b := 16) (k := 24000) (l := 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h0 hx
  rw [← h1] at h2
  have h3 := le_of_mul_le_mul_right h2 (E_pos ..)
  norm_num at h3
  linarith

/-- The mean value theorem on a part of the ascent. -/
theorem IsAscent.sub_le {g a k l τ : ℝ} {x v : ℝ → ℝ} (h : IsAscent g a k l τ x v) {p q B : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ τ) (hB : ∀ t ∈ Ioo p q, v t ≤ B) :
    x q - x p ≤ B * (q - p) := by
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope x v hpq (h.cont.mono (Icc_subset_Icc hp hq))
    fun s hs ↦ h.deriv s ⟨hp.trans_lt hs.1, hs.2.trans_le hq⟩
  have h1 := hB s hs
  rwa [he, div_le_iff₀ (sub_pos.2 hpq)] at h1

/-- **The time of the ascent in the example** is above `650"`, where the page has `10'32"`. -/
@[euler "E579, 268"]
theorem example_time {τ : ℝ} {x v : ℝ → ℝ} (h : IsAscent 16 30 24000 5 τ x v) : 650 < τ := by
  obtain ⟨h1, -⟩ := height h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h3, -⟩ := log_five
  have hm := h.strictMonoOn
  -- the times when the globe is at `19200` feet and at `k log λ`
  obtain ⟨q, hq, hxq⟩ := intermediate_value_Icc h.pos.le h.cont
    (show 24000 * log 5 ∈ Icc (x 0) (x τ) from ⟨by rw [h.start]; linarith, h1.le⟩)
  obtain ⟨p, hp, hxp⟩ := intermediate_value_Icc h.pos.le h.cont
    (show (19200 : ℝ) ∈ Icc (x 0) (x τ) from ⟨by rw [h.start]; norm_num, by linarith⟩)
  have hpq : p < q := (hm.lt_iff_lt hp hq).1 (by rw [hxp, hxq]; linarith)
  have hp0 : 0 < p := (hm.lt_iff_lt (left_mem_Icc.2 h.pos.le) hp).1 (by
    rw [hxp, h.start]; norm_num)
  have h4 : x p - x 0 ≤ 64.2 * (p - 0) := by
    refine h.sub_le le_rfl hp0 hp.2 fun t ht ↦ ?_
    have ht' : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2.le.trans hp.2⟩
    have h5 : x t < 19200 := by rw [← hxp]; exact hm ht' hp ht.2
    have h6 := example_speed h ht' (by linarith)
    have h7 : 0 ≤ x t := by
      have := hm.monotoneOn (left_mem_Icc.2 h.pos.le) ht' ht'.1
      rwa [h.start] at this
    have h8 : 1 ≤ exp (x t / 24000) := one_le_exp (by positivity)
    exact le_of_sq_le_sq (by linarith) (by norm_num)
  have h5 : x q - x p ≤ 53.9 * (q - p) := by
    refine h.sub_le hp0.le hpq hq.2 fun t ht ↦ ?_
    have ht' : t ∈ Icc 0 τ := ⟨hp0.le.trans ht.1.le, ht.2.le.trans hq.2⟩
    have h6 : 19200 < x t := by rw [← hxp]; exact hm hp ht' ht.1
    have h7 : x t < 24000 * log 5 := by rw [← hxq]; exact hm ht' hq ht.2
    have h8 := example_speed h ht' h7.le
    have h9 : (2.19 : ℝ) ≤ exp (x t / 24000) := by
      have h10 := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.4 by norm_num)
      have h11 : exp (0.4 : ℝ) ^ 2 = exp 0.8 := by rw [← exp_natCast_mul]; norm_num
      have h12 : exp (0.8 : ℝ) ≤ exp (x t / 24000) := exp_le_exp.2 (by linarith)
      nlinarith
    exact le_of_sq_le_sq (by linarith) (by norm_num)
  rw [h.start, hxp] at h4
  rw [hxq, hxp] at h5
  linarith [hq.2]

end Euler.E579
