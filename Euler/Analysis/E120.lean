/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Euler.Attr

@[expose] public section

/-! # Euler, E120: the error of sign in the theory of Saturn (§§ LXIII–LXXX, pp. 55–70, and § CXXV,
p. 107)

Leonhard Euler, « Recherches sur la question des inégalités du mouvement de Saturne et de Jupiter
», Piece qui a remporté le prix de l'Académie royale des sciences en 1748 (Paris, 1749), pp. 1–123.

**What the pages state.** With `m` the ratio of the mean motions and `ω` the angle between the
planets, Euler solves two equations for the distance and the longitude of Saturn to the first order
in the eccentricity `e` of Jupiter, and finds in the longitude the term `−243″ sin (2ω − p)`. The
observations ask for about `+297″` (p. 107). He suspected an error of sign, repeated the
calculation, did not find one, and concluded: « c'est une preuve évidente que la théorie
Newtonienne n'est pas trop d'accord avec les observations ».

**What this file proves.** There is an error of sign, on p. 69. The denominator `(1 − 2m)² − m²` is
negative (`denominator_neg`), so that with Euler's own numbers the coefficient printed `+12,63013`
is `−12,630` (`romR''_value`). His formulas then give between `+413″` and `+414″` in the place of
`−243″` (`longitude_seconds`). The printed `−243″` does not follow from the printed `+12,63013`
either (`printed_coefficient`). The formulas themselves are right: the terms in `2ω`, `2ω + p`,
`2ω − p` satisfy both equations up to a bounded multiple of `e²` (`first_order`). There are two
more slips, in the small term in `e cos p`: `λA` for `½B` in `M'` on p. 62 (`mean_term`), and a
wrong value of `M'` on p. 69 (`M'_value`, `M'_corrected`).


**The aphelion of Saturn (§ LVIII, p. 52).** The advance printed as `821″` in a revolution, or `28″`
a year, is `525″` or `18″` by the formula and the numbers of the text (`page_52`).

**Limits.** `first_order` treats Euler's approximate equations of § LXVII for the terms in `2ω` and
`2ω ± p`, not the motion of three bodies. The coefficients `C'` and `R'` of the perturbing force
and the values of `A`, `B`, `P✓`, … are taken from the pages. Nothing is proved about the
observations.

**Already known.** C. Wilson, « The great inequality of Jupiter and Saturn: from Kepler to Laplace
», Archive for History of Exact Sciences 33 (1985), pp. 15–290, is the reference on this subject;
it was not consulted and may say this already. -/

namespace Euler.E120

open Real intervalIntegral

/-! ## The term in `e cos p` (§ LXXI) -/

/-- § LXXI, the constant term in `ω` of the equation for the distance. `F` and `G` stand for
`(1 − g cos ω)^{−3/2}` and for the function whose coefficients are `P✓`, `Q✓`, …; `A`, `B`, `P`, `Q`
are their first two Fourier coefficients. The integrand is `1 − e cos p` times the perturbing
terms of equation I of § LXVII, without their constant part. To the first order in `e` the mean is
`−((½B + λP − ½Q)/h) e cos p`: Euler has `λA` in the place of `½B`. -/
@[euler "E120, 62"]
theorem mean_term (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G) (lam h e c A B P Q : ℝ)
    (hh : h ≠ 0) (hA : ∫ w in (0 : ℝ)..2 * π, F w = 2 * π * A)
    (hB : ∫ w in (0 : ℝ)..2 * π, F w * cos w = π * B)
    (hP : ∫ w in (0 : ℝ)..2 * π, G w = 2 * π * P)
    (hQ : ∫ w in (0 : ℝ)..2 * π, G w * cos w = π * Q) :
    1 / (2 * π) * ∫ w in (0 : ℝ)..2 * π, (1 - e * c) *
      ((F w - e * c * G w) / h * (lam - cos w + lam * e * c - 2 * e * cos w * c)
        - (lam * A / h - B / (2 * h)) - (2 * lam * A - B) / (2 * h) * (e * c)) =
      -((B / 2 + lam * P - Q / 2) / h) * (e * c)
        + e ^ 2 * c ^ 2 * ((B / 2 + Q / 2) / h + e * c * ((lam * P - Q) / h)) := by
  have e1 : ∀ w, (1 - e * c) *
      ((F w - e * c * G w) / h * (lam - cos w + lam * e * c - 2 * e * cos w * c)
        - (lam * A / h - B / (2 * h)) - (2 * lam * A - B) / (2 * h) * (e * c)) =
      (1 - e * c) * lam * (1 + e * c) / h * F w
      + -((1 - e * c) * (1 + 2 * e * c) / h) * (F w * cos w)
      + -((1 - e * c) * (e * c) * lam * (1 + e * c) / h) * G w
      + (1 - e * c) * (e * c) * (1 + 2 * e * c) / h * (G w * cos w)
      + -((1 - e * c) * ((lam * A / h - B / (2 * h)) + (2 * lam * A - B) / (2 * h) * (e * c))) := by
    intro w
    field_simp
    ring
  have i1 : ∀ a : ℝ, IntervalIntegrable (fun w ↦ a * F w) MeasureTheory.volume 0 (2 * π) :=
    fun a ↦ (by fun_prop : Continuous fun w ↦ a * F w).intervalIntegrable _ _
  have i2 : ∀ a : ℝ, IntervalIntegrable (fun w ↦ a * (F w * cos w)) MeasureTheory.volume 0
      (2 * π) :=
    fun a ↦ (by fun_prop : Continuous fun w ↦ a * (F w * cos w)).intervalIntegrable _ _
  have i3 : ∀ a : ℝ, IntervalIntegrable (fun w ↦ a * G w) MeasureTheory.volume 0 (2 * π) :=
    fun a ↦ (by fun_prop : Continuous fun w ↦ a * G w).intervalIntegrable _ _
  have i4 : ∀ a : ℝ, IntervalIntegrable (fun w ↦ a * (G w * cos w)) MeasureTheory.volume 0
      (2 * π) :=
    fun a ↦ (by fun_prop : Continuous fun w ↦ a * (G w * cos w)).intervalIntegrable _ _
  simp_rw [e1]
  rw [integral_add (((i1 _).add (i2 _)).add (i3 _) |>.add (i4 _)) intervalIntegrable_const,
    integral_add (((i1 _).add (i2 _)).add (i3 _)) (i4 _),
    integral_add ((i1 _).add (i2 _)) (i3 _), integral_add (i1 _) (i2 _)]
  simp only [integral_const_mul, integral_const, hA, hB, hP, hQ, smul_eq_mul, sub_zero]
  have := pi_ne_zero
  field_simp
  ring

/-! ## The terms in `2ω`, `2ω + p` and `2ω − p` (§§ LXVIII–LXXVIII)

The letters are Euler's: `rB`, `rQ` stand for his roman `B`, `Q` of § LXVIII, `C'`, `R'` for those
of § LXXI. -/

/-- The roman `B'` of § LXX. -/
noncomputable def romB' (m rB : ℝ) : ℝ := rB / (2 * (1 - m))

/-- The roman `Q'` of § LXX. -/
noncomputable def romQ' (m rB rQ : ℝ) : ℝ := rQ / 2 - (1 + m) * rB / (2 * (1 - m))

/-- `C''` of § LXXIV. -/
noncomputable def C'' (m rB C' : ℝ) : ℝ := (2 * m * romB' m rB + C') / (4 * (1 - m) ^ 2 - m ^ 2)

/-- `R''` of § LXXIV, the coefficient of `e cos (2ω + p)` in `r`. -/
noncomputable def R'' (m rB rQ C' R' : ℝ) : ℝ :=
  (2 * (5 - 4 * m) * C'' m rB C' - 2 * m / (3 - 2 * m) * romQ' m rB rQ - R') /
    ((3 - 2 * m) ^ 2 - m ^ 2)

/-- The roman `R''` of § LXXIV, the coefficient of `e cos (2ω − p)` in `r`. -/
noncomputable def romR'' (m rB rQ C' R' : ℝ) : ℝ :=
  (2 * (3 - 4 * m) * C'' m rB C' - 2 * m / (1 - 2 * m) * romQ' m rB rQ - R') /
    ((1 - 2 * m) ^ 2 - m ^ 2)

/-- The roman `C''` of § LXXVIII. -/
noncomputable def romC'' (m rB C' : ℝ) : ℝ := (2 * m * C'' m rB C' + romB' m rB) / (1 - m)

/-- The coefficient of `e sin (2ω + p)` in `x` (§ LXXVIII). -/
noncomputable def xPlus (m rB rQ C' R' : ℝ) : ℝ :=
  -(1 / (3 - 2 * m)) *
    (romC'' m rB C' + 2 * m * R'' m rB rQ C' R' - 1 / (3 - 2 * m) * romQ' m rB rQ)

/-- The coefficient of `e sin (2ω − p)` in `x` (§ LXXVIII), if that of `e cos (2ω − p)` in `r`
is `rho`. -/
noncomputable def xMinus (m rB rQ C' rho : ℝ) : ℝ :=
  -(1 / (1 - 2 * m)) * (romC'' m rB C' + 2 * m * rho - 1 / (1 - 2 * m) * romQ' m rB rQ)

/-- The angle `ω` between the two planets: `dω = dp (1 − m − (1 + m) e cos p)`. -/
noncomputable def omega (m e w₀ p : ℝ) : ℝ := w₀ + (1 - m) * p - (1 + m) * e * sin p

/-- A distance with terms in `cos 2ω`, `cos (2ω + p)`, `cos (2ω − p)`. -/
noncomputable def dist (m e w₀ a b d p : ℝ) : ℝ :=
  a * cos (2 * omega m e w₀ p) + b * e * cos (2 * omega m e w₀ p + p) +
    d * e * cos (2 * omega m e w₀ p - p)

/-- A longitude with terms in `sin 2ω`, `sin (2ω + p)`, `sin (2ω − p)`. -/
noncomputable def long (m e w₀ a b d p : ℝ) : ℝ :=
  a * sin (2 * omega m e w₀ p) + b * e * sin (2 * omega m e w₀ p + p) +
    d * e * sin (2 * omega m e w₀ p - p)

theorem hasDerivAt_omega (m e w₀ p : ℝ) :
    HasDerivAt (omega m e w₀) (1 - m - (1 + m) * e * cos p) p := by
  unfold omega
  refine ((((hasDerivAt_id p).const_mul (1 - m)).const_add w₀).sub
    ((hasDerivAt_sin p).const_mul ((1 + m) * e))).congr_deriv ?_
  ring

theorem deriv_dist (m e w₀ a b d : ℝ) : deriv (dist m e w₀ a b d) = fun p ↦
    -(a * (2 * (1 - m - (1 + m) * e * cos p)) * sin (2 * omega m e w₀ p) +
      b * e * (2 * (1 - m - (1 + m) * e * cos p) + 1) * sin (2 * omega m e w₀ p + p) +
      d * e * (2 * (1 - m - (1 + m) * e * cos p) - 1) * sin (2 * omega m e w₀ p - p)) := by
  funext p
  have h := (hasDerivAt_omega m e w₀ p).const_mul 2
  refine (((h.cos.const_mul a).add ((h.add (hasDerivAt_id p)).cos.const_mul (b * e))).add
    ((h.sub (hasDerivAt_id p)).cos.const_mul (d * e))).congr_deriv ?_ |>.deriv
  simp only [Pi.add_apply, Pi.sub_apply, id]
  ring

theorem deriv_long (m e w₀ a b d : ℝ) : deriv (long m e w₀ a b d) = fun p ↦
    a * (2 * (1 - m - (1 + m) * e * cos p)) * cos (2 * omega m e w₀ p) +
      b * e * (2 * (1 - m - (1 + m) * e * cos p) + 1) * cos (2 * omega m e w₀ p + p) +
      d * e * (2 * (1 - m - (1 + m) * e * cos p) - 1) * cos (2 * omega m e w₀ p - p) := by
  funext p
  have h := (hasDerivAt_omega m e w₀ p).const_mul 2
  refine (((h.sin.const_mul a).add ((h.add (hasDerivAt_id p)).sin.const_mul (b * e))).add
    ((h.sub (hasDerivAt_id p)).sin.const_mul (d * e))).congr_deriv ?_ |>.deriv
  simp only [Pi.add_apply, Pi.sub_apply, id]
  ring

theorem deriv2_dist (m e w₀ a b d p : ℝ) : deriv (deriv (dist m e w₀ a b d)) p =
    -(a * (2 * (1 - m - (1 + m) * e * cos p)) ^ 2 * cos (2 * omega m e w₀ p) +
      b * e * (2 * (1 - m - (1 + m) * e * cos p) + 1) ^ 2 * cos (2 * omega m e w₀ p + p) +
      d * e * (2 * (1 - m - (1 + m) * e * cos p) - 1) ^ 2 * cos (2 * omega m e w₀ p - p)) -
    2 * (1 + m) * e * sin p * (a * sin (2 * omega m e w₀ p) +
      b * e * sin (2 * omega m e w₀ p + p) + d * e * sin (2 * omega m e w₀ p - p)) := by
  rw [deriv_dist]
  have h := (hasDerivAt_omega m e w₀ p).const_mul 2
  have k := (((hasDerivAt_cos p).const_mul ((1 + m) * e)).const_sub (1 - m)).const_mul 2
  refine ((((k.const_mul a).mul h.sin).add
    (((k.add_const 1).const_mul (b * e)).mul (h.add (hasDerivAt_id p)).sin)).add
    (((k.sub_const 1).const_mul (d * e)).mul (h.sub (hasDerivAt_id p)).sin)).neg.congr_deriv ?_
      |>.deriv
  simp only [Pi.add_apply, Pi.sub_apply, id]
  ring

theorem deriv2_long (m e w₀ a b d p : ℝ) :
    deriv (fun q ↦ deriv (long m e w₀ a b d) q * (1 - e * cos q)) p =
    (-(a * (2 * (1 - m - (1 + m) * e * cos p)) ^ 2 * sin (2 * omega m e w₀ p) +
      b * e * (2 * (1 - m - (1 + m) * e * cos p) + 1) ^ 2 * sin (2 * omega m e w₀ p + p) +
      d * e * (2 * (1 - m - (1 + m) * e * cos p) - 1) ^ 2 * sin (2 * omega m e w₀ p - p)) +
    2 * (1 + m) * e * sin p * (a * cos (2 * omega m e w₀ p) +
      b * e * cos (2 * omega m e w₀ p + p) + d * e * cos (2 * omega m e w₀ p - p))) *
      (1 - e * cos p) + deriv (long m e w₀ a b d) p * (e * sin p) := by
  rw [deriv_long]
  have h := (hasDerivAt_omega m e w₀ p).const_mul 2
  have k := (((hasDerivAt_cos p).const_mul ((1 + m) * e)).const_sub (1 - m)).const_mul 2
  refine ((((k.const_mul a).mul h.cos).add
    (((k.add_const 1).const_mul (b * e)).mul (h.add (hasDerivAt_id p)).cos)).add
    (((k.sub_const 1).const_mul (d * e)).mul (h.sub (hasDerivAt_id p)).cos)).mul
    (((hasDerivAt_cos p).const_mul e).const_sub 1) |>.congr_deriv ?_ |>.deriv
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
  ring

/-- The terms of the second order in `e` in equation I. -/
def rest₁ (m C2 Rp Rm Xp Xm : ℝ) (v : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  match v with
  | (e, c, s, C, S) =>
    4*C*C2*c^2*m^2 - 8*C*C2*c^2*m - 12*C*C2*c^2 - 7*C*Rm*c^2*m^2 - 8*C*Rm*c^2*m + 5*C*Rm*c^2 +
    3*C*Rm*s^2 - 7*C*Rp*c^2*m^2 - 8*C*Rp*c^2*m + 21*C*Rp*c^2 - 5*C*Rp*s^2 + 4*C*Xm*c^2*m^2 +
    4*C*Xm*c^2*m + 4*C*Xp*c^2*m^2 + 4*C*Xp*c^2*m + 4*C2*S*c*m*s + 4*C2*S*c*s -
    7*Rm*S*c*m^2*s - 8*Rm*S*c*m*s + 2*Rm*S*c*s + 7*Rp*S*c*m^2*s + 8*Rp*S*c*m*s - 26*Rp*S*c*s +
    4*S*Xm*c*m^2*s + 4*S*Xm*c*m*s - 4*S*Xp*c*m^2*s - 4*S*Xp*c*m*s + e^2*(4*C*Rm*c^4*m^2 +
    8*C*Rm*c^4*m + 4*C*Rm*c^4 + 4*C*Rp*c^4*m^2 + 8*C*Rp*c^4*m + 4*C*Rp*c^4 +
    4*Rm*S*c^3*m^2*s + 8*Rm*S*c^3*m*s + 4*Rm*S*c^3*s - 4*Rp*S*c^3*m^2*s - 8*Rp*S*c^3*m*s -
    4*Rp*S*c^3*s) + e*(4*C*C2*c^3*m^2 + 8*C*C2*c^3*m + 4*C*C2*c^3 + 4*C*Rm*c^3*m^2 -
    4*C*Rm*c^3*m - 8*C*Rm*c^3 - 4*C*Rm*c*m*s^2 - 4*C*Rm*c*s^2 + 4*C*Rp*c^3*m^2 -
    12*C*Rp*c^3*m - 16*C*Rp*c^3 + 4*C*Rp*c*m*s^2 + 4*C*Rp*c*s^2 + 4*Rm*S*c^2*m^2*s -
    4*Rm*S*c^2*s - 4*Rp*S*c^2*m^2*s + 16*Rp*S*c^2*m*s + 20*Rp*S*c^2*s)

/-- The terms of the second order in `e` in equation II. -/
def rest₂ (m CC Rp Rm Xp Xm : ℝ) (v : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  match v with
  | (e, c, s, C, S) =>
    2*C*CC*c*m*s + 2*C*CC*c*s - 4*C*Rm*c*m^2*s - 4*C*Rm*c*m*s + 4*C*Rp*c*m^2*s +
    4*C*Rp*c*m*s + 4*C*Xm*c*m^2*s + 8*C*Xm*c*m*s - 2*C*Xm*c*s - 4*C*Xp*c*m^2*s -
    8*C*Xp*c*m*s + 26*C*Xp*c*s - 2*CC*S*c^2*m^2 + 4*CC*S*c^2*m + 6*CC*S*c^2 + 4*Rm*S*c^2*m^2 +
    4*Rm*S*c^2*m + 4*Rp*S*c^2*m^2 + 4*Rp*S*c^2*m - 4*S*Xm*c^2*m^2 - 8*S*Xm*c^2*m +
    5*S*Xm*c^2 + 3*S*Xm*s^2 - 4*S*Xp*c^2*m^2 - 8*S*Xp*c^2*m + 21*S*Xp*c^2 - 5*S*Xp*s^2 +
    e^2*(-4*C*Xm*c^3*m^2*s - 8*C*Xm*c^3*m*s - 4*C*Xm*c^3*s + 4*C*Xp*c^3*m^2*s +
    8*C*Xp*c^3*m*s + 4*C*Xp*c^3*s + 4*S*Xm*c^4*m^2 + 8*S*Xm*c^4*m + 4*S*Xm*c^4 +
    4*S*Xp*c^4*m^2 + 8*S*Xp*c^4*m + 4*S*Xp*c^4) + e*(-4*C*Xm*c^2*m^2*s + 4*C*Xm*c^2*s +
    4*C*Xp*c^2*m^2*s - 16*C*Xp*c^2*m*s - 20*C*Xp*c^2*s - 2*CC*S*c^3*m^2 - 4*CC*S*c^3*m -
    2*CC*S*c^3 + 4*S*Xm*c^3*m^2 - 4*S*Xm*c^3*m - 8*S*Xm*c^3 - 4*S*Xm*c*m*s^2 - 4*S*Xm*c*s^2 +
    4*S*Xp*c^3*m^2 - 12*S*Xp*c^3*m - 16*S*Xp*c^3 + 4*S*Xp*c*m*s^2 + 4*S*Xp*c*s^2)

/-- A continuous function is bounded where the five variables are at most `1`. -/
theorem bounded (K : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (hK : Continuous K) : ∃ M, ∀ e c s C S : ℝ,
    |e| ≤ 1 → |c| ≤ 1 → |s| ≤ 1 → |C| ≤ 1 → |S| ≤ 1 → |K (e, c, s, C, S)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := ((-1, -1, -1, -1, -1) : ℝ × ℝ × ℝ × ℝ × ℝ))
    (b := (1, 1, 1, 1, 1))).exists_bound_of_continuousOn hK.continuousOn
  refine ⟨M, fun e c s C S h1 h2 h3 h4 h5 ↦ ?_⟩
  rw [abs_le] at h1 h2 h3 h4 h5
  exact hM (e, c, s, C, S) ⟨⟨h1.1, h2.1, h3.1, h4.1, h5.1⟩, ⟨h1.2, h2.2, h3.2, h4.2, h5.2⟩⟩

/-- §§ LXVIII–LXXVIII. With the coefficients given by Euler's formulas, the terms of `r` and `x` in
`2ω`, `2ω + p`, `2ω − p` satisfy his two equations up to terms of the second order in `e`: the
formulas of §§ LXXIV and LXXVIII are right, with the denominator `(1 − 2m)² − m²` and its sign. -/
@[euler "E120, 64"]
theorem first_order (m w₀ rB rQ C' R' : ℝ) (h1 : 1 - m ≠ 0) (h2 : 1 - 2 * m ≠ 0)
    (h3 : 3 - 2 * m ≠ 0) (h4 : 4 * (1 - m) ^ 2 - m ^ 2 ≠ 0) (h5 : (1 - 2 * m) ^ 2 - m ^ 2 ≠ 0)
    (h6 : (3 - 2 * m) ^ 2 - m ^ 2 ≠ 0) : ∃ M, ∀ e p : ℝ, |e| ≤ 1 →
    let r := dist m e w₀ (C'' m rB C') (R'' m rB rQ C' R') (romR'' m rB rQ C' R')
    let x := long m e w₀ (-(romC'' m rB C' / 2)) (xPlus m rB rQ C' R')
      (xMinus m rB rQ C' (romR'' m rB rQ C' R'))
    |deriv (deriv r) p * (1 - e * cos p) + e * deriv r p * sin p
      - 3 * m ^ 2 * r p * (1 + e * cos p) - 2 * m * deriv x p
      + C' * cos (2 * omega m e w₀ p) + (C' / 2 - R') * e *
        (cos (2 * omega m e w₀ p + p) + cos (2 * omega m e w₀ p - p))| ≤ M * e ^ 2 ∧
    |deriv (fun q ↦ deriv x q * (1 - e * cos q)) p + 2 * m * deriv r p
      - rB * sin (2 * omega m e w₀ p) + rQ / 2 * e *
        (sin (2 * omega m e w₀ p + p) + sin (2 * omega m e w₀ p - p))| ≤ M * e ^ 2 := by
  have hB : romB' m rB * (2 * (1 - m)) = rB := by unfold romB'; field_simp
  have hQ : romQ' m rB rQ * (2 * (1 - m)) = rQ * (1 - m) - (1 + m) * rB := by
    unfold romQ'; field_simp
  have hC : C'' m rB C' * (4 * (1 - m) ^ 2 - m ^ 2) = 2 * m * romB' m rB + C' := by
    unfold C''; field_simp
  have hRp : R'' m rB rQ C' R' * ((3 - 2 * m) ^ 2 - m ^ 2) * (3 - 2 * m) =
      (2 * (5 - 4 * m) * C'' m rB C' - R') * (3 - 2 * m) - 2 * m * romQ' m rB rQ := by
    unfold R''
    generalize C'' m rB C' = a, romQ' m rB rQ = b
    field_simp
    ring
  have hRm : romR'' m rB rQ C' R' * ((1 - 2 * m) ^ 2 - m ^ 2) * (1 - 2 * m) =
      (2 * (3 - 4 * m) * C'' m rB C' - R') * (1 - 2 * m) - 2 * m * romQ' m rB rQ := by
    unfold romR''
    generalize C'' m rB C' = a, romQ' m rB rQ = b
    field_simp
    ring
  have hCC : romC'' m rB C' * (1 - m) = 2 * m * C'' m rB C' + romB' m rB := by
    unfold romC''; field_simp
  have hXp : xPlus m rB rQ C' R' * (3 - 2 * m) ^ 2 = romQ' m rB rQ -
      (3 - 2 * m) * (romC'' m rB C' + 2 * m * R'' m rB rQ C' R') := by
    unfold xPlus
    generalize romC'' m rB C' = a, romQ' m rB rQ = b, R'' m rB rQ C' R' = d
    field_simp
    ring
  have hXm : xMinus m rB rQ C' (romR'' m rB rQ C' R') * (1 - 2 * m) ^ 2 = romQ' m rB rQ -
      (1 - 2 * m) * (romC'' m rB C' + 2 * m * romR'' m rB rQ C' R') := by
    unfold xMinus
    generalize romC'' m rB C' = a, romQ' m rB rQ = b, romR'' m rB rQ C' R' = d
    field_simp
    ring
  generalize C'' m rB C' = C2, romC'' m rB C' = CC, R'' m rB rQ C' R' = Rp,
    romR'' m rB rQ C' R' = Rm, xPlus m rB rQ C' R' = Xp, romQ' m rB rQ = Q1, romB' m rB = B1 at *
  generalize xMinus m rB rQ C' Rm = Xm at *
  have a0 : -7 * C2 * m ^ 2 + 8 * C2 * m - 4 * C2 - 2 * CC * m ^ 2 + 2 * CC * m + C' = 0 := by
    linear_combination -hC + 2 * m * hCC
  have q1 : 2 * Q1 = rQ - 2 * (1 + m) * B1 :=
    mul_right_cancel₀ h1 (by linear_combination hQ + (1 + m) * hB)
  have b0 : -rB + 4 * C2 * m ^ 2 - 4 * C2 * m + 2 * CC * m ^ 2 - 4 * CC * m + 2 * CC = 0 := by
    linear_combination 2 * (1 - m) * hCC + hB
  have xp : Xp * (3 - 2 * m) * (3 - 2 * m) = Q1 - (3 - 2 * m) * (CC + 2 * m * Rp) := by
    linear_combination hXp
  have xm : Xm * (1 - 2 * m) * (1 - 2 * m) = Q1 - (1 - 2 * m) * (CC + 2 * m * Rm) := by
    linear_combination hXm
  -- the coefficients of `e cos (2ω ± p)` in equation I and of `e sin (2ω ± p)` in equation II
  have bp : 2 * C2 * m ^ 2 + 2 * C2 * m + CC * m ^ 2 + 2 * CC * m - 4 * CC + rQ / 2
      + 4 * Rp * m ^ 2 - 6 * Rp * m - 4 * Xp * m ^ 2 + 12 * Xp * m - 9 * Xp = 0 := by
    linear_combination -xp - q1 / 2 - (1 + m) * hCC
  have bm : 2 * C2 * m ^ 2 + 2 * C2 * m + CC * m ^ 2 + 2 * CC * m - 2 * CC + rQ / 2
      + 4 * Rm * m ^ 2 - 2 * Rm * m - 4 * Xm * m ^ 2 + 4 * Xm * m - Xm = 0 := by
    linear_combination -xm - q1 / 2 - (1 + m) * hCC
  have ap : -7 * C2 * m ^ 2 / 2 - 4 * C2 * m + 8 * C2 - CC * m ^ 2 - CC * m + C' / 2 - R'
      - 7 * Rp * m ^ 2 + 12 * Rp * m - 9 * Rp + 4 * Xp * m ^ 2 - 6 * Xp * m = 0 := by
    refine mul_right_cancel₀ h3 ?_
    linear_combination -hRp - 2 * m * xp + (3 - 2 * m) * a0 / 2
  have am : -7 * C2 * m ^ 2 / 2 - 4 * C2 * m + 4 * C2 - CC * m ^ 2 - CC * m + C' / 2 - R'
      - 7 * Rm * m ^ 2 + 4 * Rm * m - Rm + 4 * Xm * m ^ 2 - 2 * Xm * m = 0 := by
    refine mul_right_cancel₀ h2 ?_
    linear_combination -hRm - 2 * m * xm + (1 - 2 * m) * a0 / 2
  obtain ⟨M₁, hM₁⟩ := bounded (rest₁ m C2 Rp Rm Xp Xm) (by unfold rest₁; fun_prop)
  obtain ⟨M₂, hM₂⟩ := bounded (rest₂ m CC Rp Rm Xp Xm) (by unfold rest₂; fun_prop)
  refine ⟨max M₁ M₂, fun e p he ↦ ?_⟩
  have key : ∀ a K M M' : ℝ, a = e ^ 2 * K → |K| ≤ M → M ≤ M' → |a| ≤ M' * e ^ 2 := by
    intro a K M M' h hK hM
    rw [h, abs_mul, abs_of_nonneg (sq_nonneg e), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK.trans hM) (sq_nonneg e)
  have hs := sin_sq_add_cos_sq p
  constructor
  · refine key _ _ _ _ ?_ (hM₁ e (cos p) (sin p) (cos (2 * omega m e w₀ p))
      (sin (2 * omega m e w₀ p)) he (abs_cos_le_one _) (abs_sin_le_one _) (abs_cos_le_one _)
      (abs_sin_le_one _)) (le_max_left _ _)
    rw [deriv2_dist]
    simp only [deriv_dist, deriv_long, dist, rest₁, cos_add, cos_sub, sin_add, sin_sub]
    generalize cos (2 * omega m e w₀ p) = C, sin (2 * omega m e w₀ p) = S, cos p = c,
      sin p = s at *
    linear_combination C * a0 + e * (c * C - s * S) * ap + e * (c * C + s * S) * am
  · refine key _ _ _ _ ?_ (hM₂ e (cos p) (sin p) (cos (2 * omega m e w₀ p))
      (sin (2 * omega m e w₀ p)) he (abs_cos_le_one _) (abs_sin_le_one _) (abs_cos_le_one _)
      (abs_sin_le_one _)) (le_max_right _ _)
    rw [deriv2_long]
    simp only [deriv_dist, deriv_long, rest₂, cos_add, cos_sub, sin_add, sin_sub]
    generalize cos (2 * omega m e w₀ p) = C, sin (2 * omega m e w₀ p) = S, cos p = c,
      sin p = s at *
    linear_combination S * b0 + e * (S * c + C * s) * bp + e * (S * c - C * s) * bm

/-! ## The numbers of § LXXIX -/

/-- `(1 − 2m)² − m² = (1 − m)(1 − 3m)`: the denominator of the roman `R''` is negative as soon as
`1/3 < m < 1`. For Saturn and Jupiter `m = 0,40253`. -/
@[euler "E120, 64"]
theorem denominator_neg (m : ℝ) (h1 : 1 / 3 < m) (h2 : m < 1) : (1 - 2 * m) ^ 2 - m ^ 2 < 0 := by
  nlinarith

/-- The roman `B` of § LXVIII from `B = 4,70357`, `D = 1,92413`, `h = 16,72585` (pp. 37, 69). -/
noncomputable def rBn : ℝ := (4.70357 - 1.92413) / (2 * 16.72585)

/-- The roman `Q` of § LXVIII from `Q✓ = −12,2555`, `S✓ = −8,7228`, `B`, `D`, `h`. -/
noncomputable def rQn : ℝ := (-12.2555 / 2 + 8.7228 / 2 - 4.70357 + 1.92413) / 16.72585

/-- `C'` of § LXXI from `λ = 1,83429`, `C = 3,07731`, `B`, `D`, `h`. -/
noncomputable def Cn : ℝ := (1.83429 * 3.07731 - 4.70357 / 2 - 1.92413 / 2) / 16.72585

/-- `R'` of § LXXI from `λ`, `R✓ = −10,6902`, `Q✓`, `S✓`, `B`, `D`, `h`. -/
noncomputable def Rn : ℝ :=
  (1.83429 * -10.6902 + 12.2555 / 2 + 8.7228 / 2 + 4.70357 / 2 + 1.92413 / 2) / (2 * 16.72585)

/-- The other numbers of p. 69 do follow from the formulas: `C'' = 0,15431`, roman `C'' = 0,32430`,
roman `Q' = −0,23341`, `R' = −0,17356`. -/
@[euler "E120, 69"]
theorem page_69_right :
    |C'' 0.40253 rBn Cn - 0.15431| < 0.00001 ∧ |romC'' 0.40253 rBn Cn - 0.32430| < 0.00001 ∧
    |romQ' 0.40253 rBn rQn + 0.23341| < 0.00001 ∧ |Rn + 0.17356| < 0.00001 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;>
    norm_num [C'', romC'', romQ', romB', rBn, rQn, Cn, Rn]

/-- § LXXIX. The roman `R''` is `−12,630`; the print has `+12,63013`. -/
@[euler "E120, 69"]
theorem romR''_value : |romR'' 0.40253 rBn rQn Cn Rn + 12.630| < 0.001 := by
  rw [abs_lt]
  norm_num [C'', romR'', romQ', romB', rBn, rQn, Cn, Rn]

/-- § LXXX. The coefficient of `sin (2ω − p)` in `x`, with `e = 0,048219`, is `+2,139`; the print
has `−1,25258`. -/
@[euler "E120, 69"]
theorem coefficient_value :
    |xMinus 0.40253 rBn rQn Cn (romR'' 0.40253 rBn rQn Cn Rn) * 0.048219 - 2.139| < 0.001 := by
  rw [abs_lt]
  norm_num [xMinus, romC'', C'', romR'', romQ', romB', rBn, rQn, Cn, Rn]

/-- Closer bounds for the coefficient of `coefficient_value`. -/
theorem coefficient_bounds :
    xMinus 0.40253 rBn rQn Cn (romR'' 0.40253 rBn rQn Cn Rn) * 0.048219 ∈
      Set.Ioo 2.1386 2.1387 := by
  constructor <;> norm_num [xMinus, romC'', C'', romR'', romQ', romB', rBn, rQn, Cn, Rn]

/-- Even with the printed `+12,63013` the formula of p. 68 does not give `−1,25258`, but `−2,892`.
-/
@[euler "E120, 68-69"]
theorem printed_coefficient :
    |xMinus 0.40253 rBn rQn Cn 12.63013 * 0.048219 + 2.892| < 0.001 := by
  rw [abs_lt]
  norm_num [xMinus, romC'', C'', romQ', romB', rBn, rQn, Cn]

/-- § LXXX. In seconds of arc, with `n = 1/1067`, the inequality of the longitude of Saturn in
`sin (2ω − p)` is between `+413″` and `+414″`; the print has `−243″`, and the observations asked for
about `+297″` (§ CXXV). -/
@[euler "E120, 70"]
theorem longitude_seconds :
    1 / 1067 * (xMinus 0.40253 rBn rQn Cn (romR'' 0.40253 rBn rQn Cn Rn) * 0.048219) *
      (180 * 3600 / π) ∈ Set.Ioo 413 414 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have h := coefficient_bounds
  have hp := pi_pos
  generalize xMinus 0.40253 rBn rQn Cn (romR'' 0.40253 rBn rQn Cn Rn) * 0.048219 = X at *
  rw [show 1 / 1067 * X * (180 * 3600 / π) = X * 648000 / (1067 * π) by field_simp; ring]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [h.1]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [h.2]

/-- § LXXIX. By Euler's formula of p. 62, `M'` is `0,07076` and not the printed `0,30991`. -/
@[euler "E120, 69"]
theorem M'_value :
    |((1.83429 * 3.21789 + 1.83429 * -5.9133 + 12.2555 / 2) / 16.72585 : ℝ) - 0.07076| <
      0.00001 := by
  rw [abs_lt]
  norm_num

/-- With `½B` in the place of `λA` (`mean_term`), `M'` is `−0,1415` and `M''` is `+0,1689`; the
print has `M'' = −0,36984`. -/
@[euler "E120, 69"]
theorem M'_corrected :
    |((4.70357 / 2 + 1.83429 * -5.9133 + 12.2555 / 2) / 16.72585 : ℝ) + 0.1415| < 0.0001 ∧
    |(-((4.70357 / 2 + 1.83429 * -5.9133 + 12.2555 / 2) / 16.72585) / (1 - 0.40253 ^ 2) : ℝ)
      - 0.1689| < 0.0001 := by
  constructor <;> rw [abs_lt] <;> norm_num

/-- § LVII, p. 52: the advance of the aphelion of Saturn in a revolution, in seconds, with the
numbers that Euler gives for `n`, `m`, `h`, `λ`, `A`, `B`, `P°`, `Q°`. -/
noncomputable def aphelion : ℝ :=
  1 / 1067 / (0.40253 ^ 2 * 16.72585) *
    (1.83429 * 15.5662 - 26.4102 / 2 - 3 * 1.83429 * 3.21789 + 4.70357) * 180 * 3600

/-- **§ LVIII, p. 52**: the formula gives `525″` in a revolution and not `821″`, which is `18″` and
not `28″` a year, the revolution being of 29 years and 5 months. -/
@[euler "E120, 52"]
theorem page_52 : |aphelion - 525| < 1 ∧ |aphelion / (29 + 5 / 12) - 18| < 0.2 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num [aphelion]

end Euler.E120
