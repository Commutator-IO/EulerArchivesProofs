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
# Euler, E423: the five lunes that can be squared (§§ 13–18, pp. 164–169)

Leonhard Euler, « Considerationes cyclometricae », Novi Commentarii academiae scientiarum
Petropolitanae 16 (1772), pp. 160–170.

**What the page states.** A lune is squared if the half angles `m` and `n` of its two arcs are as
the squares of their sines, `m/sin²m = n/sin²n`, and it can be drawn with ruler and compass if both
angles can. With `m = ½μω` and `n = ½νω` the condition is `μ (1 − cos νω) = ν (1 − cos μω)`, and five
pairs `μ : ν` lead to square roots only: `1 : 2` (the lune of Hippocrates), `1 : 3`, `2 : 3`, `1 : 5`
and `3 : 5`. The page gives `cos ω`, and most often `cos 2ω`. It is not shown, Euler says, that the
two angles must be commensurable (§ 13), nor known whether two such angles can be to one another as
`1 : √2` (§ 14).

**What this file proves.** The five lunes exist, with the values of `cos ω` and `cos 2ω` that are
printed (`case_1` to `case_5`): the angles lie between `0` and `π`, fulfil the condition, and have
sines that are had from the rational numbers by the four operations and square roots
(`Constructible`). If the condition is fulfilled, the lune is equal to a difference of triangles
(`area`). The two questions are answered on the assumption of the theorem of Gelfond and Schneider,
which stands as a hypothesis: two angles whose sines are algebraic have no ratio that is algebraic
and irrational (`section_14`), and the angles of a lune squared in this way are commensurable
(`section_13`).

**What is misprinted.** In § 17, cases III and VI, the sign stands before the whole fraction,
`−(1 + √33)/8` and `−(1 + √(5 + 4√5))/4`, where `(−1 + √33)/8` and `(−1 + √(5 + 4√5))/4` are meant; § 18
has them right.

**Already known.** The answer on the ratio `1 : √2` is a case of the theorem of Gelfond and Schneider
(1934). That there are no other lunes with commensurable angles is due to N. Chebotarëv and
A. V. Dorodnov.

**Limits.** That the five are the only ones is not proved. The area of a segment of a circle is taken
from its formula. Only lunes whose two sectors are equal are treated, as in Euler.
-/

open Real

namespace Euler.E423

/-! ### Numbers had by ruler and compass -/

/-- The real numbers had from the rational ones by the four operations and square roots. -/
inductive Constructible : ℝ → Prop
  | rat (q : ℚ) : Constructible q
  | add {x y : ℝ} : Constructible x → Constructible y → Constructible (x + y)
  | mul {x y : ℝ} : Constructible x → Constructible y → Constructible (x * y)
  | inv {x : ℝ} : Constructible x → Constructible x⁻¹
  | sqrt {x : ℝ} : Constructible x → Constructible √x

namespace Constructible

theorem nat (n : ℕ) : Constructible n := by exact_mod_cast rat n

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Constructible (ofNat(n) : ℝ) := nat n

theorem one : Constructible 1 := by exact_mod_cast nat 1

theorem neg {x : ℝ} (h : Constructible x) : Constructible (-x) := by
  have := (rat (-1)).mul h
  simpa using this

theorem sub {x y : ℝ} (h : Constructible x) (h' : Constructible y) : Constructible (x - y) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem div {x y : ℝ} (h : Constructible x) (h' : Constructible y) : Constructible (x / y) := by
  rw [div_eq_mul_inv]; exact h.mul h'.inv

/-- Such a number is algebraic. -/
theorem isAlgebraic {x : ℝ} (h : Constructible x) : IsAlgebraic ℚ x := by
  induction h with
  | rat q => exact isAlgebraic_algebraMap q
  | add _ _ h h' => exact h.add h'
  | mul _ _ h h' => exact h.mul h'
  | inv _ h => exact h.inv
  | @sqrt x _ h =>
    rcases le_total 0 x with h0 | h0
    · exact IsAlgebraic.of_pow two_pos (by rwa [sq_sqrt h0])
    · rw [sqrt_eq_zero_of_nonpos h0]; exact isAlgebraic_zero

/-- With the cosine of an angle those of its multiples are had. -/
theorem cos_mul {w : ℝ} (h : Constructible (cos w)) (k : ℕ) : Constructible (cos (k * w)) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using one
  | one => simpa using h
  | more k h1 h2 =>
    have e : cos ((k + 2 : ℕ) * w) = 2 * cos w * cos ((k + 1 : ℕ) * w) - cos (k * w) := by
      have e1 : ((k + 2 : ℕ) : ℝ) * w = (k + 1 : ℕ) * w + w := by push_cast; ring
      have e2 : (k : ℝ) * w = (k + 1 : ℕ) * w - w := by push_cast; ring
      rw [e1, e2, cos_add, cos_sub]; ring
    rw [e]
    exact (((ofNat 2).mul h).mul h2).sub h1

/-- The sine of an angle is had from the cosine of its double. -/
theorem sin_of_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) (h : Constructible (cos (2 * x))) :
    Constructible (sin x) := by
  rw [sin_eq_sqrt_one_sub_cos_sq h0 h1, show 1 - cos x ^ 2 = (1 - cos (2 * x)) / 2 by
    rw [cos_two_mul]; ring]
  exact ((one.sub h).div (ofNat 2)).sqrt

end Constructible

/-! ### The condition -/

/-- Two arcs with the half angles `m < n` on the same chord bound a lune that is squared by ruler and
compass, their sectors being equal. -/
structure Squared (m n : ℝ) : Prop where
  pos : 0 < m
  lt : m < n
  lt_pi : n < π
  sin_left : Constructible (sin m)
  sin_right : Constructible (sin n)
  eq : m / sin m ^ 2 = n / sin n ^ 2

/-- The segment that an arc with the half angle `m` cuts from a circle of radius `r`. -/
noncomputable def segment (r m : ℝ) : ℝ := r ^ 2 * m - r ^ 2 * (sin m * cos m)

/-- **§ 1, p. 160**: if the condition is fulfilled, the lune between the two arcs on the chord
`2 r sin m = 2 s sin n` is the difference of the triangles on this chord with the centres as
vertices. -/
@[euler "E423, 160"]
theorem area {m n r s : ℝ} (h : Squared m n) (hc : r * sin m = s * sin n) :
    segment s n - segment r m = r ^ 2 * (sin m * cos m) - s ^ 2 * (sin n * cos n) := by
  have h1 : sin m ≠ 0 := (sin_pos_of_pos_of_lt_pi h.pos (h.lt.trans h.lt_pi)).ne'
  have h2 : sin n ≠ 0 := (sin_pos_of_pos_of_lt_pi (h.pos.trans h.lt) h.lt_pi).ne'
  have h3 := (div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)).1 h.eq
  have h4 : r ^ 2 * m = s ^ 2 * n := by
    refine mul_right_cancel₀ (pow_ne_zero 2 h2) ?_
    linear_combination r ^ 2 * h3 + n * (r * sin m + s * sin n) * hc
  rw [segment, segment, h4]
  ring

/-- **§ 16, p. 165**: the angles `½μω` and `½νω`. -/
@[euler "E423, 165"]
theorem section_16 {μ ν : ℕ} (hμ : 0 < μ) (hμν : μ < ν) {w : ℝ} (hw : 0 < w) (hν : ν * w < 2 * π)
    (hc : Constructible (cos w)) (h : μ * (1 - cos (ν * w)) = ν * (1 - cos (μ * w))) :
    Squared (μ * w / 2) (ν * w / 2) := by
  have h0 : (0 : ℝ) < μ := by exact_mod_cast hμ
  have h1 : (μ : ℝ) < ν := by exact_mod_cast hμν
  have h2 : (μ : ℝ) * w < ν * w := by gcongr
  have h3 : 0 < (μ : ℝ) * w := by positivity
  have s1 : 0 < sin (μ * w / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < sin (ν * w / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : ∀ x : ℝ, 1 - cos x = 2 * sin (x / 2) ^ 2 := fun x ↦ by
    rw [sin_sq_eq_half_sub, mul_div_cancel₀ x two_ne_zero]; ring
  refine ⟨by positivity, by linarith, by linarith, ?_, ?_, ?_⟩
  · refine Constructible.sin_of_cos (by positivity) (by linarith) ?_
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hc.cos_mul μ
  · refine Constructible.sin_of_cos (by linarith) (by linarith) ?_
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hc.cos_mul ν
  · rw [e, e] at h
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination w / 4 * h

/-- The cosine of the fivefold angle, as in § 16. -/
theorem cos_five (x : ℝ) : cos (5 * x) = 16 * cos x ^ 5 - 20 * cos x ^ 3 + 5 * cos x := by
  rw [show 5 * x = 3 * x + 2 * x by ring, cos_add, cos_three_mul, sin_three_mul, cos_two_mul,
    sin_two_mul]
  have h := sin_sq_add_cos_sq x
  linear_combination (-6 * cos x + 8 * cos x * (sin x ^ 2 + 1 - cos x ^ 2)) * h

/-! ### The five cases -/

/-- An angle `ω` with a given cosine `z`, and with it `cos 2ω`. -/
theorem angle {z c : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (hc : 2 * z ^ 2 - 1 = c) :
    0 < arccos z ∧ arccos z ≤ π / 2 ∧ cos (arccos z) = z ∧ cos (2 * arccos z) = c := by
  have h2 : cos (arccos z) = z := cos_arccos (by linarith) h1.le
  exact ⟨arccos_pos.2 h1, arccos_le_pi_div_two.2 h0, h2, by rw [cos_two_mul, h2, hc]⟩

/-- **§ 18, I, p. 169**: `m = 45°`, `n = 90°`, the lune of Hippocrates. -/
@[euler "E423, 166", euler "E423, 169"]
theorem case_1 : Squared (π / 4) (π / 2) := by
  have h := section_16 (μ := 1) (ν := 2) one_pos one_lt_two (w := π / 2) (by positivity)
    (by push_cast; linarith [pi_pos]) (by simpa using Constructible.nat 0)
    (by push_cast; rw [mul_div_cancel₀ _ two_ne_zero]; norm_num)
  push_cast at h
  convert h using 1 <;> ring

/-- **§ 18, II, p. 169**: `m = ½ω`, `n = 3/2 ω` with `cos ω = (√3 − 1)/2`, `cos 2ω = 1 − √3`. -/
@[euler "E423, 166", euler "E423, 169"]
theorem case_2 : ∃ w, cos w = (√3 - 1) / 2 ∧ cos (2 * w) = 1 - √3 ∧
    Squared (w / 2) (3 / 2 * w) := by
  have q : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have q0 : 0 ≤ √3 := sqrt_nonneg 3
  obtain ⟨h0, h1, h2, h3⟩ := angle (z := (√3 - 1) / 2) (c := 1 - √3) (by nlinarith) (by nlinarith)
    (by linear_combination q / 2)
  refine ⟨_, h2, h3, ?_⟩
  have h := section_16 (μ := 1) (ν := 3) one_pos (by norm_num) h0
    (by push_cast; linarith [pi_pos])
    (by rw [h2]; exact ((Constructible.ofNat 3).sqrt.sub .one).div (.ofNat 2))
    (by
      push_cast
      simp only [one_mul]
      rw [cos_three_mul, h2]
      linear_combination (3 / 2 - √3 / 2) * q)
  push_cast at h
  convert h using 1 <;> ring

/-- **§ 18, III, p. 169**: `m = ω`, `n = 3/2 ω` with `cos ω = (√33 − 1)/8`,
`cos 2ω = (1 − √33)/16`. -/
@[euler "E423, 167", euler "E423, 169"]
theorem case_3 : ∃ w, cos w = (√33 - 1) / 8 ∧ cos (2 * w) = (1 - √33) / 16 ∧
    Squared w (3 / 2 * w) := by
  have q : √33 ^ 2 = 33 := sq_sqrt (by norm_num)
  have q0 : 0 ≤ √33 := sqrt_nonneg 33
  obtain ⟨h0, h1, h2, h3⟩ := angle (z := (√33 - 1) / 8) (c := (1 - √33) / 16) (by nlinarith)
    (by nlinarith) (by linear_combination q / 32)
  refine ⟨_, h2, h3, ?_⟩
  have h := section_16 (μ := 2) (ν := 3) two_pos (by norm_num) h0
    (by push_cast; linarith [pi_pos])
    (by rw [h2]; exact ((Constructible.ofNat 33).sqrt.sub .one).div (.ofNat 8))
    (by
      push_cast
      rw [cos_three_mul, h3, h2]
      linear_combination (3 / 64 - √33 / 64) * q)
  push_cast at h
  convert h using 1 <;> ring

/-- An angle whose cosine is greater than `½` is less than `60°`. -/
theorem arccos_lt {z : ℝ} (h : 1 / 2 < z) (h1 : z < 1) : arccos z < π / 3 := by
  rw [← arccos_cos (x := π / 3) (by positivity) (by linarith [pi_pos]), cos_pi_div_three]
  exact arccos_lt_arccos (by norm_num) h h1.le

/-- **§ 18, IV, p. 169**: `m = ½ω`, `n = 5/2 ω` with `cos ω = (√(5 + 4√5) − 1)/4`; and by § 17
`cos 2ω = (2√5 − 1 − √(5 + 4√5))/4`. -/
@[euler "E423, 167", euler "E423, 169"]
theorem case_4 : ∃ w, cos w = (√(5 + 4 * √5) - 1) / 4 ∧
    cos (2 * w) = (2 * √5 - 1 - √(5 + 4 * √5)) / 4 ∧ Squared (w / 2) (5 / 2 * w) := by
  have q : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have q0 : 0 ≤ √5 := sqrt_nonneg 5
  have q1 : 2 < √5 := by nlinarith
  have q2 : √5 < 3 := by nlinarith
  have p : √(5 + 4 * √5) ^ 2 = 5 + 4 * √5 := sq_sqrt (by linarith)
  have p0 : 0 ≤ √(5 + 4 * √5) := sqrt_nonneg _
  have hk : Constructible ((√(5 + 4 * √5) - 1) / 4) :=
    ((((Constructible.ofNat 5).add ((Constructible.ofNat 4).mul (.sqrt (.ofNat 5)))).sqrt).sub
      .one).div (.ofNat 4)
  generalize √(5 + 4 * √5) = u at *
  have p1 : 3 < u := by nlinarith
  have p2 : u < 5 := by nlinarith
  obtain ⟨h0, -, h2, h3⟩ := angle (z := (u - 1) / 4) (c := (2 * √5 - 1 - u) / 4) (by linarith)
    (by linarith) (by linear_combination p / 8)
  refine ⟨_, h2, h3, ?_⟩
  have h4 := arccos_lt (z := (u - 1) / 4) (by linarith) (by linarith)
  have h := section_16 (μ := 1) (ν := 5) one_pos (by norm_num) h0
    (by push_cast; linarith [pi_pos]) (by rwa [h2])
    (by
      push_cast
      simp only [one_mul]
      rw [cos_five, h2]
      have k : (2 * ((u - 1) / 4) ^ 2 + (u - 1) / 4 - 1 / 2) ^ 2 = 5 / 4 := by
        have : 2 * ((u - 1) / 4) ^ 2 + (u - 1) / 4 - 1 / 2 = √5 / 2 := by linear_combination p / 8
        rw [this]; linear_combination q / 4
      linear_combination 4 * (1 - (u - 1) / 4) * k)
  push_cast at h
  convert h using 1 <;> ring

/-- **§ 18, V, p. 169**: `m = 3/2 ω`, `n = 5/2 ω` with `cos ω = (√15 − 3 + √(60 + 6√15))/12`,
`cos 2ω = (1 + √(25 − 6√15))/6`. -/
@[euler "E423, 168", euler "E423, 169"]
theorem case_5 : ∃ w, cos w = (√15 - 3 + √(60 + 6 * √15)) / 12 ∧
    cos (2 * w) = (1 + √(25 - 6 * √15)) / 6 ∧ Squared (3 / 2 * w) (5 / 2 * w) := by
  have q : √15 ^ 2 = 15 := sq_sqrt (by norm_num)
  have q0 : 0 ≤ √15 := sqrt_nonneg 15
  have q1 : 3 < √15 := by nlinarith
  have q2 : √15 < 4 := by nlinarith
  have p : √(60 + 6 * √15) ^ 2 = 60 + 6 * √15 := sq_sqrt (by linarith)
  have p0 : 0 ≤ √(60 + 6 * √15) := sqrt_nonneg _
  have hk : Constructible ((√15 - 3 + √(60 + 6 * √15)) / 12) :=
    ((((Constructible.ofNat 15).sqrt).sub (.ofNat 3)).add
      ((Constructible.ofNat 60).add ((Constructible.ofNat 6).mul (.sqrt (.ofNat 15)))).sqrt).div
      (.ofNat 12)
  generalize √(60 + 6 * √15) = u at *
  have p1 : 8 < u := by nlinarith
  have p2 : u < 10 := by nlinarith
  -- the two forms of `cos 2ω`
  have r : √(25 - 6 * √15) = (√15 - 3) * u / 6 := by
    rw [← sqrt_sq (show 0 ≤ (√15 - 3) * u / 6 from by nlinarith)]
    congr 1
    linear_combination -(√15 ^ 2 / 36 - √15 / 6 + 1 / 4) * p - (√15 / 6 + 2 / 3) * q
  obtain ⟨h0, -, h2, h3⟩ := angle (z := (√15 - 3 + u) / 12)
    (c := (1 + √(25 - 6 * √15)) / 6) (by linarith) (by linarith) (by
      rw [r]; linear_combination p / 72 + q / 72)
  refine ⟨_, h2, h3, ?_⟩
  have h4 := arccos_lt (z := (√15 - 3 + u) / 12) (by linarith) (by linarith)
  have h := section_16 (μ := 3) (ν := 5) three_pos (by norm_num) h0
    (by push_cast; linarith [pi_pos]) (by rwa [h2])
    (by
      push_cast
      rw [cos_five, cos_three_mul, h2]
      linear_combination
        (-5*√15^3/2592 - 5*√15^2*u/2592 + 5*√15^2/432 - 5*√15*u^2/5184 + √15*u/96 + 5*√15/108 -
        u^3/5184 + 5*u^2/1728 + 5*u/288 - 55/288) * p +
        (-√15^3/5184 - 5*√15^2*u/5184 - 5*√15^2/576 - 35*√15/1728 + 11*u/576 + 275/576) * q)
  push_cast at h
  convert h using 1 <;> ring

/-! ### The two questions -/

/-- The theorem of Gelfond and Schneider: `aᵇ`, for any value `l` of the logarithm of `a` but `0`, is
transcendental if `a` is algebraic and `b` algebraic and irrational. -/
def GelfondSchneider : Prop := ∀ l b : ℂ, l ≠ 0 → IsAlgebraic ℚ (Complex.exp l) → IsAlgebraic ℚ b →
  (∀ q : ℚ, b ≠ q) → Transcendental ℚ (Complex.exp (b * l))

/-- With the sine of an angle the number `e^{iθ}` is algebraic. -/
theorem isAlgebraic_exp {x : ℝ} (h : IsAlgebraic ℚ (sin x)) :
    IsAlgebraic ℚ (Complex.exp (x * Complex.I)) := by
  have hI : IsAlgebraic ℚ Complex.I := IsAlgebraic.of_pow two_pos (by
    rw [Complex.I_sq]; exact isAlgebraic_one.neg)
  have hc : IsAlgebraic ℚ (cos x) := IsAlgebraic.of_pow two_pos (by
    rw [cos_sq']; exact isAlgebraic_one.sub (h.pow 2))
  have t : ∀ y : ℝ, IsAlgebraic ℚ y → IsAlgebraic ℚ (y : ℂ) := fun y hy ↦ hy.algebraMap
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact (t _ hc).add ((t _ h).mul hI)

/-- **§ 14, p. 165**: two angles whose sines are algebraic, such as those had by ruler and compass,
do not have an algebraic ratio that is irrational. -/
@[euler "E423, 165"]
theorem section_14 (gs : GelfondSchneider) {m b : ℝ} (hm : m ≠ 0) (hb : IsAlgebraic ℚ b)
    (hi : Irrational b) (h1 : IsAlgebraic ℚ (sin m)) : ¬ IsAlgebraic ℚ (sin (b * m)) := by
  intro h2
  refine gs (m * Complex.I) b (by simp [hm]) (isAlgebraic_exp h1) hb.algebraMap ?_ ?_
  · exact fun q hq ↦ hi ⟨q, by exact_mod_cast hq.symm⟩
  · have := isAlgebraic_exp h2
    push_cast at this
    rwa [mul_assoc] at this

/-- **§ 14, p. 165**: angles as `1 : √2` cannot both be had by ruler and compass. -/
@[euler "E423, 165"]
theorem ratio_sqrt_two (gs : GelfondSchneider) {m : ℝ} (hm : m ≠ 0) (h : Constructible (sin m)) :
    ¬ Constructible (sin (√2 * m)) := fun h' ↦
  section_14 gs hm (Constructible.ofNat 2).sqrt.isAlgebraic irrational_sqrt_two h.isAlgebraic
    h'.isAlgebraic

/-- **§ 13, p. 164**: the angles of a lune squared in this way are commensurable. -/
@[euler "E423, 164"]
theorem section_13 (gs : GelfondSchneider) {m n : ℝ} (h : Squared m n) : ∃ q : ℚ, n = q * m := by
  have h1 : sin m ≠ 0 := (sin_pos_of_pos_of_lt_pi h.pos (h.lt.trans h.lt_pi)).ne'
  have h2 : sin n ≠ 0 := (sin_pos_of_pos_of_lt_pi (h.pos.trans h.lt) h.lt_pi).ne'
  have e : n = (sin n / sin m) ^ 2 * m := by
    have h3 := (div_eq_div_iff (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)).1 h.eq
    field_simp
    linear_combination -h3
  by_contra! hq
  refine section_14 gs h.pos.ne' ((h.sin_right.div h.sin_left).isAlgebraic.pow 2) ?_
    h.sin_left.isAlgebraic (e ▸ h.sin_right.isAlgebraic)
  rintro ⟨q, hq'⟩
  exact hq q (by rw [hq', ← e])

end Euler.E423
