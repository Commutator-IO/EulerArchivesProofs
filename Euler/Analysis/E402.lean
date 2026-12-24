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
# Euler, E402: the apsides and nodes of Jupiter's satellites, each twice too fast (§§ 12–16, 31–32)

Leonhard Euler, on the irregularities that the figure of Jupiter causes in the motion of its
satellites, Mémoires de l'académie des sciences de Berlin 19 (1763), printed 1770, pp. 311–338.

**What the pages state.** The satellite moves about a flattened planet; `k = cc - aa` measures the
flattening, `h` is the radius of the equator, and Euler takes `k = hh/24`. The orbit is written
`v = p/(1 + q cos s)`, with the constants `p` and `q` and the true anomaly `s`.

* §§ 12–14: in the plane of the equator the longitude is `φ = ∫ G(s) ds` with an explicit `G`, and
  the apsides go forward by `3k/(2pp) · 360°` in one turn of `s`, to the first order;
* § 15: with `k = hh/24` this is `hh/(8pp + hh) · 360°` in one turn of the satellite; hence, § 16,
  288° a year for the first satellite;
* § 31: for an inclination `ω` the apsides go forward by `3k/(2pp) · (1 - 3/2 sin² ω) · 360°`;
* § 32: the nodes go back by `3k cos ω/pp · 360°`, for small `ω` twice as fast as the apsides go
  forward.

**What this file proves.** The theory is right, and the numbers of §§ 15–16 and the rule of § 32 are
wrong, each by a factor two.

* `orbit_binet`: the orbit of §§ 13–14 satisfies exactly the equation of the motion of § 12, in the
  form `d²u/dφ² + u = 1/(2E) + 3k uu/(4E)` with `u = 1/v`; `orbit_energy` is the integral of p. 321;
* `hasDerivAt_turn`: the angle between two passages at the nearest point is `2π + 3π/pp · k` to the
  first order in `k`, as § 14 has it;
* `section15`: with `k = hh/24` the fraction of § 15 is `hh/(16pp + hh)`, not `hh/(8pp + hh)`;
  `section15_ratio`: Euler's value is `2 - hh/(8pp + hh)` times the right one;
  `first_satellite`: for `p = 17h/3` it is `9/4633` of a turn, less than 42', not 1° 23';
* `apsides_mean`: the mean motion of § 31 is right;
* `nodes_mean`: the mean motion of the nodes is `-3k cos ω/(2pp)` of a turn, half of that of § 32,
  where `sin² u` is replaced by `1 - 1/2 cos 2u` for `1/2 - 1/2 cos 2u`;
* `ratio_tendsto`: so for small inclinations the nodes go back just as fast as the apsides go forward.

**Limits.** The differentials of §§ 28 and 31–32 for an inclined orbit are taken from Euler and not
derived; the means are taken, as he does, with the elements held constant. Both slips are noted in
the editorial notes (8 and 19) of the translation of E402 by Open Math Heritage (Zenodo, 2026).
-/

open Real intervalIntegral Filter Topology MeasureTheory
namespace Euler.E402

/-! ### The orbit in the plane of the equator (§§ 12–14) -/

/-- The constant `E` of § 13. -/
@[euler "E402, 322"]
noncomputable def constE (p q k : ℝ) : ℝ := p / 2 + k * (3 + q ^ 2) / (4 * p)

/-- The constant `D` of § 13. -/
@[euler "E402, 322"]
noncomputable def constD (p q k : ℝ) : ℝ :=
  (-1 + q ^ 2) / (2 * p) + k * (1 - q ^ 2) ^ 2 / (4 * p ^ 3)

/-- The inverse of the distance, `1/v = (1 + q cos s)/p`. -/
@[euler "E402, 321"]
noncomputable def invDist (p q s : ℝ) : ℝ := (1 + q * cos s) / p

/-- The square of `dφ/ds` in § 14. -/
noncomputable def rateSq (p q k s : ℝ) : ℝ :=
  (p ^ 2 + k / 2 * (3 + q ^ 2)) / (p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2))

/-- `dφ/ds` of § 14. -/
@[euler "E402, 322"]
noncomputable def rate (p q k s : ℝ) : ℝ := √(rateSq p q k s)

/-- The orbit is regular: both roots of § 14 are of positive numbers for every `s`. -/
structure Regular (p q k : ℝ) : Prop where
  p_pos : 0 < p
  num : 0 < p ^ 2 + k / 2 * (3 + q ^ 2)
  den : ∀ s, 0 < p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2)

variable {p q k : ℝ}

theorem Regular.rate_pos (h : Regular p q k) (s : ℝ) : 0 < rate p q k s :=
  sqrt_pos.2 (div_pos h.num (h.den s))

theorem Regular.rate_sq (h : Regular p q k) (s : ℝ) : rate p q k s ^ 2 = rateSq p q k s :=
  sq_sqrt (div_pos h.num (h.den s)).le

theorem Regular.constE_pos (h : Regular p q k) : 0 < constE p q k := by
  have hp := h.p_pos
  have : constE p q k = (p ^ 2 + k / 2 * (3 + q ^ 2)) / (2 * p) := by
    rw [constE]; field_simp; ring
  rw [this]
  exact div_pos h.num (by positivity)

/-- `du/dφ` along the orbit, `u` being the inverse of the distance. -/
noncomputable def slope (p q k s : ℝ) : ℝ := -(q * sin s) / p / rate p q k s

theorem hasDerivAt_invDist (p q s : ℝ) : HasDerivAt (invDist p q) (-(q * sin s) / p) s := by
  have := (((hasDerivAt_cos s).const_mul q).const_add 1).div_const p
  exact this.congr_deriv (by ring)

/-- The integral of § 12, p. 321, holds along the orbit: `(du/dφ)² = (D + u - E uu + k u³/2)/E`. -/
@[euler "E402, 321-322"]
theorem orbit_energy (h : Regular p q k) (s : ℝ) :
    slope p q k s ^ 2 = (constD p q k + invDist p q s - constE p q k * invDist p q s ^ 2 +
      k / 2 * invDist p q s ^ 3) / constE p q k := by
  have hp := h.p_pos.ne'
  have hE := h.constE_pos.ne'
  have hd := (h.den s).ne'
  have hn := h.num.ne'
  have hEp : constE p q k = (p ^ 2 + k / 2 * (3 + q ^ 2)) / (2 * p) := by
    rw [constE]; field_simp; ring
  have hs : sin s ^ 2 = 1 - cos s ^ 2 := sin_sq s
  rw [slope, div_pow, h.rate_sq, rateSq, eq_div_iff hE, div_pow, neg_sq, mul_pow, hs, hEp, constD,
    invDist]
  generalize hN : p ^ 2 + k / 2 * (3 + q ^ 2) = n at *
  generalize hD : p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2) = d at *
  have e1 : q ^ 2 * (1 - cos s ^ 2) / p ^ 2 / (n / d) * (n / (2 * p)) =
      q ^ 2 * (1 - cos s ^ 2) * d / (2 * p ^ 3) := by
    field_simp
  rw [e1, ← hN, ← hD]
  field_simp
  ring

/-- The orbit of §§ 13–14 satisfies the equation of the motion exactly: with `u = 1/v` and `φ` the
longitude, so that `dφ = rate ds`, one has `d²u/dφ² + u = 1/(2E) + 3k uu/(4E)`. -/
@[euler "E402, 320-322"]
theorem orbit_binet (h : Regular p q k) (s : ℝ) :
    HasDerivAt (slope p q k)
      (rate p q k s * (1 / (2 * constE p q k) +
        3 * k * invDist p q s ^ 2 / (4 * constE p q k) - invDist p q s)) s := by
  have hp := h.p_pos.ne'
  have hd := (h.den s).ne'
  have hn := h.num.ne'
  have hr := (h.rate_pos s).ne'
  have hEp : constE p q k = (p ^ 2 + k / 2 * (3 + q ^ 2)) / (2 * p) := by
    rw [constE]; field_simp; ring
  have hden : HasDerivAt (fun s ↦ p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2))
      (k * q * sin s) s := by
    have := (((((hasDerivAt_cos s).const_mul (2 * q)).const_add 3).sub_const (q ^ 2)).const_mul
      (k / 2)).const_sub (p ^ 2)
    exact this.congr_deriv (by ring)
  have hsq : HasDerivAt (rateSq p q k)
      (-(p ^ 2 + k / 2 * (3 + q ^ 2)) * (k * q * sin s) /
        (p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2)) ^ 2) s := by
    refine ((hasDerivAt_const s (p ^ 2 + k / 2 * (3 + q ^ 2))).div hden hd).congr_deriv ?_
    ring
  have hrate := hsq.sqrt (div_pos h.num (h.den s)).ne'
  have hq : HasDerivAt (fun s ↦ -(q * sin s) / p) (-(q * cos s) / p) s :=
    ((hasDerivAt_sin s).const_mul q).neg.div_const p
  have hsin := hq.div hrate hr
  refine hsin.congr_deriv ?_
  change (_ * rate p q k s - _ * (_ / (2 * rate p q k s))) / rate p q k s ^ 2 = _
  have key : ∀ A B N C R : ℝ, R ≠ 0 → R ^ 2 = rateSq p q k s →
      A - B * N / (2 * rateSq p q k s) = rateSq p q k s * C →
      (A * R - B * (N / (2 * R))) / R ^ 2 = R * C := by
    intro A B N C R hR hR2 hC
    rw [← hR2] at hC
    field_simp at hC ⊢
    linear_combination hC
  refine key _ _ _ _ _ hr (h.rate_sq s) ?_
  have hs : sin s ^ 2 = 1 - cos s ^ 2 := sin_sq s
  rw [rateSq, invDist, hEp]
  generalize hN : p ^ 2 + k / 2 * (3 + q ^ 2) = n at *
  generalize hD : p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2) = d at *
  have e1 : -(q * cos s) / p - -(q * sin s) / p * (-n * (k * q * sin s) / d ^ 2) / (2 * (n / d)) =
      (-(2 * q * cos s * d) - k * q ^ 2 * sin s ^ 2) / (2 * p * d) := by
    field_simp
  have e2 : n / d * (1 / (2 * (n / (2 * p))) +
      3 * k * ((1 + q * cos s) / p) ^ 2 / (4 * (n / (2 * p))) - (1 + q * cos s) / p) =
      (2 * p ^ 2 + 3 * k * (1 + q * cos s) ^ 2 - 2 * n * (1 + q * cos s)) / (2 * p * d) := by
    field_simp; ring
  rw [e1, e2, hs, ← hN, ← hD]
  congr 1
  ring

/-! ### The motion of the apsides in the plane of the equator -/

/-- The angle described between two passages at the nearest point. -/
@[euler "E402, 323"]
noncomputable def turn (p q k : ℝ) : ℝ := ∫ s in (0 : ℝ)..2 * π, rate p q k s

/-- For a small flattening the orbit is regular, with bounds that do not depend on `s`. -/
theorem bounds_of_small (hp : 0 < p) (hk : |k| * (3 + 2 * |q| + q ^ 2) ≤ p ^ 2) (s : ℝ) :
    p ^ 2 / 2 ≤ p ^ 2 + k / 2 * (3 + q ^ 2) ∧
      p ^ 2 / 2 ≤ p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2) ∧
      p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2) ≤ 3 / 2 * p ^ 2 := by
  have hc : |q * cos s| ≤ |q| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg q) (abs_cos_le_one s)
  have h1 : |k * (3 + q ^ 2)| ≤ p ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 + q ^ 2)]
    exact (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg q]) (abs_nonneg k)).trans hk
  have h2 : |k * (3 + 2 * q * cos s - q ^ 2)| ≤ p ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)).trans hk
    rw [abs_le]
    constructor <;> nlinarith [abs_le.1 hc, sq_nonneg q, abs_nonneg q]
  have := hp
  refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_le.1 h1, abs_le.1 h2]

theorem regular_of_small (hp : 0 < p) (hk : |k| * (3 + 2 * |q| + q ^ 2) ≤ p ^ 2) :
    Regular p q k where
  p_pos := hp
  num := lt_of_lt_of_le (by positivity) (bounds_of_small hp hk 0).1
  den s := lt_of_lt_of_le (by positivity) (bounds_of_small hp hk s).2.1

/-- The derivative of `dφ/ds` with respect to the flattening `k`. -/
noncomputable def rateDeriv (p q k s : ℝ) : ℝ :=
  p ^ 2 * (3 + q * cos s) / (p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2)) ^ 2 / (2 * rate p q k s)

theorem hasDerivAt_rate (h : Regular p q k) (s : ℝ) :
    HasDerivAt (fun k ↦ rate p q k s) (rateDeriv p q k s) k := by
  have hn : HasDerivAt (fun k ↦ p ^ 2 + k / 2 * (3 + q ^ 2)) ((3 + q ^ 2) / 2) k :=
    ((((hasDerivAt_id k).div_const 2).mul_const _).const_add _).congr_deriv (by ring)
  have hd : HasDerivAt (fun k ↦ p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2))
      (-(3 + 2 * q * cos s - q ^ 2) / 2) k :=
    ((((hasDerivAt_id k).div_const 2).mul_const _).const_sub _).congr_deriv (by ring)
  refine ((hn.div hd (h.den s).ne').sqrt (div_pos h.num (h.den s)).ne').congr_deriv ?_
  rw [rateDeriv, rate, rateSq]
  congr 2
  ring

/-- § 14: from one passage at the nearest point to the next the satellite describes
`(1 + 3k/(2pp)) · 360°`, to the first order in the flattening `k`. -/
@[euler "E402, 323"]
theorem hasDerivAt_turn (hp : 0 < p) (q : ℝ) :
    turn p q 0 = 2 * π ∧ HasDerivAt (turn p q) (2 * π * (3 / (2 * p ^ 2))) 0 := by
  have hp' := hp.ne'
  have h0 : ∀ s, rate p q 0 s = 1 := fun s ↦ by
    rw [rate, rateSq, zero_div, zero_mul, zero_mul, add_zero, sub_zero,
      div_self (pow_ne_zero 2 hp'), sqrt_one]
  refine ⟨by simp [turn, h0], ?_⟩
  set B := 3 + 2 * |q| + q ^ 2 with hB
  have hBpos : 0 < B := by positivity
  have hball : ∀ k ∈ Metric.ball (0 : ℝ) (p ^ 2 / B), |k| * B ≤ p ^ 2 := fun k hk ↦ by
    rw [mem_ball_zero_iff, norm_eq_abs, lt_div_iff₀ hBpos] at hk
    exact hk.le
  have hcont : ∀ k ∈ Metric.ball (0 : ℝ) (p ^ 2 / B), Continuous (rate p q k) := fun k hk ↦ by
    have hr := regular_of_small hp (hball k hk)
    refine Continuous.sqrt (Continuous.div (by fun_prop) (by fun_prop) fun s ↦ (hr.den s).ne')
  have hmem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (p ^ 2 / B) := Metric.mem_ball_self (by positivity)
  have hd0 : ∀ s, rateDeriv p q 0 s = (3 + q * cos s) / (2 * p ^ 2) := fun s ↦ by
    rw [rateDeriv, h0]
    field_simp
    ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun k s ↦ rate p q k s) (F' := fun k s ↦ rateDeriv p q k s) (x₀ := 0)
    (bound := fun _ ↦ 4 * B / p ^ 2) (a := 0) (b := 2 * π)
    (Metric.ball_mem_nhds 0 (by positivity : 0 < p ^ 2 / B))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity : 0 < p ^ 2 / B))
      fun k hk ↦ (hcont k hk).aestronglyMeasurable)
    ((hcont 0 hmem).intervalIntegrable _ _)
    (by
      rw [show (fun s ↦ rateDeriv p q 0 s) = fun s ↦ (3 + q * cos s) / (2 * p ^ 2) from funext hd0]
      exact (by fun_prop : Continuous fun s ↦ (3 + q * cos s) / (2 * p ^ 2)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s _ k hk ↦ ?_)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s _ k hk ↦
      hasDerivAt_rate (regular_of_small hp (hball k hk)) s)).2
  · refine key.congr_deriv ?_
    simp only [hd0]
    have hi : IntervalIntegrable (fun s ↦ q * cos s) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const_mul, integral_cos, intervalIntegral.integral_const, sin_zero,
      sin_two_pi, smul_eq_mul]
    ring
  · have hr := regular_of_small hp (hball k hk)
    obtain ⟨b1, b2, b3⟩ := bounds_of_small hp (hball k hk) s
    have hc : |q * cos s| ≤ |q| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg q) (abs_cos_le_one s)
    have hA : |3 + q * cos s| ≤ B := by
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 hc, sq_nonneg q, abs_nonneg q]
    have hrate : 1 / 2 ≤ rate p q k s := by
      refine le_sqrt_of_sq_le ?_
      rw [rateSq, le_div_iff₀ (hr.den s)]
      nlinarith [sq_nonneg p]
    have hsq : p ^ 4 / 4 ≤ (p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) b2 2
      linarith [show (p ^ 2 / 2) ^ 2 = p ^ 4 / 4 by ring]
    rw [rateDeriv, norm_eq_abs, abs_div, abs_div, abs_mul, abs_of_nonneg (sq_nonneg p),
      abs_of_nonneg (a := (p ^ 2 - k / 2 * (3 + 2 * q * cos s - q ^ 2)) ^ 2) (sq_nonneg _),
      abs_of_pos (by linarith : 0 < 2 * rate p q k s)]
    calc _ ≤ p ^ 2 * B / (p ^ 4 / 4) / 1 := by gcongr; linarith
      _ = 4 * B / p ^ 2 := by field_simp

/-! ### The numbers of §§ 15 and 16 -/

/-- The part of a turn by which the apsides advance while the satellite makes one turn (§ 15). -/
@[euler "E402, 323"]
noncomputable def advance (p k : ℝ) : ℝ := 3 * k / (2 * p ^ 2 + 3 * k)

/-- With `k = hh/24` the fraction is `hh/(16pp + hh)`; Euler has `hh/(8pp + hh)`. -/
@[euler "E402, 323"]
theorem section15 (p h : ℝ) : advance p (h ^ 2 / 24) = h ^ 2 / (16 * p ^ 2 + h ^ 2) := by
  rw [advance, show 3 * (h ^ 2 / 24) = h ^ 2 / 8 by ring,
    show 2 * p ^ 2 + h ^ 2 / 8 = (16 * p ^ 2 + h ^ 2) / 8 by ring,
    div_div_div_cancel_right₀ (by norm_num)]

/-- Euler's value is `2 - hh/(8pp + hh)` times the right one: all but twice too great. -/
@[euler "E402, 323"]
theorem section15_ratio {p h : ℝ} (hp : p ≠ 0) :
    h ^ 2 / (8 * p ^ 2 + h ^ 2) =
      (2 - h ^ 2 / (8 * p ^ 2 + h ^ 2)) * advance p (h ^ 2 / 24) := by
  have h1 : 8 * p ^ 2 + h ^ 2 ≠ 0 := by positivity
  have h2 : 16 * p ^ 2 + h ^ 2 ≠ 0 := by positivity
  rw [section15]
  field_simp
  ring

/-- The first satellite, `p = 17h/3`: in one turn the apsides advance by `9/4633` of a turn, which is
less than 42 minutes; Euler finds 1° 23'. -/
@[euler "E402, 324"]
theorem first_satellite {h : ℝ} (hh : h ≠ 0) :
    advance (17 / 3 * h) (h ^ 2 / 24) = 9 / 4633 ∧
      advance (17 / 3 * h) (h ^ 2 / 24) * 360 * 60 < 42 := by
  have : advance (17 / 3 * h) (h ^ 2 / 24) = 9 / 4633 := by
    rw [section15]
    field_simp
    norm_num
  exact ⟨this, by rw [this]; norm_num⟩

/-! ### The inclined orbit (§§ 28, 31, 32) -/

/-- `d(φ - s)/dφ` of § 28, for the inclination `ω`, the longitudes `a` and `b` of the apsis and of
the node being held constant, and `k = mhh`. -/
@[euler "E402, 334"]
noncomputable def apsidesRate (p q k ω a b φ : ℝ) : ℝ :=
  k * (3 + q * cos (φ - a)) * (1 - 3 * sin (φ - b) ^ 2 * sin ω ^ 2) / (2 * p ^ 2) +
    3 * k * (1 + q ^ 2) * sin (φ - b) * cos (φ - b) * sin ω ^ 2 * sin (φ - a) / (p ^ 2 * q)

/-- `dψ/dφ` of § 28, the motion of the node. -/
@[euler "E402, 334"]
noncomputable def nodesRate (p q k ω a b φ : ℝ) : ℝ :=
  -3 * k * (1 + q * cos (φ - a)) / p ^ 2 * sin (φ - b) ^ 2 * cos ω

/-- The mean over one turn of a combination of the products that come in. -/
theorem mean_products (a b c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, (c₀ + c₁ * cos (φ - a) + c₂ * sin (φ - b) ^ 2 +
      c₃ * (cos (φ - a) * sin (φ - b) ^ 2) + c₄ * (sin (φ - b) * cos (φ - b) * sin (φ - a))) =
      2 * π * (c₀ + c₂ / 2) := by
  have hd : ∀ φ : ℝ, HasDerivAt (fun φ ↦ c₀ * φ + c₁ * sin (φ - a) +
      c₂ * (φ / 2 - sin (2 * φ - 2 * b) / 4) +
      c₃ * (sin (φ - a) / 2 - sin (3 * φ - (a + 2 * b)) / 12 - sin (φ - (2 * b - a)) / 4) +
      c₄ * (sin (φ - (2 * b - a)) / 4 - sin (3 * φ - (a + 2 * b)) / 12))
      (c₀ + c₁ * cos (φ - a) + c₂ * sin (φ - b) ^ 2 +
      c₃ * (cos (φ - a) * sin (φ - b) ^ 2) +
      c₄ * (sin (φ - b) * cos (φ - b) * sin (φ - a))) φ := by
    intro φ
    have hs : ∀ m c : ℝ, HasDerivAt (fun φ ↦ sin (m * φ - c)) (cos (m * φ - c) * m) φ := fun m c ↦
      (((hasDerivAt_id φ).const_mul m).sub_const c).sin.congr_deriv (by simp)
    have hs1 : ∀ c : ℝ, HasDerivAt (fun φ ↦ sin (φ - c)) (cos (φ - c)) φ := fun c ↦
      ((hasDerivAt_id φ).sub_const c).sin.congr_deriv (by simp)
    refine (((((hasDerivAt_id φ).const_mul c₀).add ((hs1 a).const_mul c₁)).add
      ((((hasDerivAt_id φ).div_const 2).sub ((hs 2 (2 * b)).div_const 4)).const_mul c₂)).add
      (((((hs1 a).div_const 2).sub ((hs 3 (a + 2 * b)).div_const 12)).sub
        ((hs1 (2 * b - a)).div_const 4)).const_mul c₃) |>.add
      ((((hs1 (2 * b - a)).div_const 4).sub
        ((hs 3 (a + 2 * b)).div_const 12)).const_mul c₄)).congr_deriv ?_
    rw [show 2 * φ - 2 * b = 2 * (φ - b) by ring,
      show 3 * φ - (a + 2 * b) = (φ - a) + 2 * (φ - b) by ring,
      show φ - (2 * b - a) = 2 * (φ - b) - (φ - a) by ring]
    generalize φ - a = A
    generalize φ - b = B
    rw [cos_add, cos_sub, cos_two_mul, sin_two_mul, sin_sq B]
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hd φ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have p1 : ∀ c : ℝ, sin (2 * π - c) = sin (0 - c) := fun c ↦ by
    rw [show 2 * π - c = (0 - c) + 2 * π by ring, sin_add_two_pi]
  have p2 : ∀ c : ℝ, sin (2 * (2 * π) - c) = sin (2 * 0 - c) := fun c ↦ by
    rw [show 2 * (2 * π) - c = (2 * 0 - c) + (2 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi]
  have p3 : ∀ c : ℝ, sin (3 * (2 * π) - c) = sin (3 * 0 - c) := fun c ↦ by
    rw [show 3 * (2 * π) - c = (3 * 0 - c) + (3 : ℕ) * (2 * π) by push_cast; ring,
      sin_add_nat_mul_two_pi]
  simp only [p1, p2, p3]
  ring

/-- § 31 is right: in one turn the apsides advance by `3k/(2pp) · (1 - 3/2 sin² ω)` of a turn. -/
@[euler "E402, 337-338"]
theorem apsides_mean (p q k ω a b : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, apsidesRate p q k ω a b φ =
      2 * π * (3 * k / (2 * p ^ 2) * (1 - 3 / 2 * sin ω ^ 2)) := by
  have := mean_products a b (3 * k / (2 * p ^ 2)) (k * q / (2 * p ^ 2))
    (-(9 * k * sin ω ^ 2) / (2 * p ^ 2)) (-(3 * k * q * sin ω ^ 2) / (2 * p ^ 2))
    (3 * k * (1 + q ^ 2) * sin ω ^ 2 / (p ^ 2 * q))
  rw [show 2 * π * (3 * k / (2 * p ^ 2) * (1 - 3 / 2 * sin ω ^ 2)) =
    2 * π * (3 * k / (2 * p ^ 2) + -(9 * k * sin ω ^ 2) / (2 * p ^ 2) / 2) by ring, ← this]
  refine integral_congr fun φ _ ↦ ?_
  simp only [apsidesRate]
  ring

/-- § 32 corrected: in one turn the nodes go back by `3k cos ω/(2pp)` of a turn. Euler has
`3k cos ω/pp`, from `sin² u = 1 - 1/2 cos 2u`. -/
@[euler "E402, 338"]
theorem nodes_mean (p q k ω a b : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, nodesRate p q k ω a b φ =
      2 * π * -(3 * k * cos ω / (2 * p ^ 2)) := by
  have := mean_products a b 0 0 (-3 * k / p ^ 2 * cos ω) (-3 * k * q / p ^ 2 * cos ω) 0
  rw [show 2 * π * -(3 * k * cos ω / (2 * p ^ 2)) =
    2 * π * (0 + -3 * k / p ^ 2 * cos ω / 2) by ring, ← this]
  refine integral_congr fun φ _ ↦ ?_
  simp only [nodesRate]
  ring

/-- For a small inclination the nodes go back as fast as the apsides advance: the ratio of the two
mean motions tends to `-1`, not to `-2`. -/
@[euler "E402, 338"]
theorem ratio_tendsto {p k : ℝ} (hp : p ≠ 0) (hk : k ≠ 0) (q a b : ℝ) :
    Tendsto (fun ω ↦ (∫ φ in (0 : ℝ)..2 * π, nodesRate p q k ω a b φ) /
      ∫ φ in (0 : ℝ)..2 * π, apsidesRate p q k ω a b φ) (𝓝 0) (𝓝 (-1)) := by
  simp only [apsides_mean, nodes_mean]
  have hc : ContinuousAt (fun ω ↦ 2 * π * -(3 * k * cos ω / (2 * p ^ 2)) /
      (2 * π * (3 * k / (2 * p ^ 2) * (1 - 3 / 2 * sin ω ^ 2)))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have := pi_ne_zero
    simp [hp, hk, this]
  have h0 : 2 * π * -(3 * k * cos 0 / (2 * p ^ 2)) /
      (2 * π * (3 * k / (2 * p ^ 2) * (1 - 3 / 2 * sin 0 ^ 2))) = -1 := by
    have := pi_ne_zero
    rw [cos_zero, sin_zero]
    field_simp
    ring
  exact h0 ▸ hc.tendsto

end Euler.E402
