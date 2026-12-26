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
# Euler, E286: a thread loaded with any number of bodies (pp. 215–245)

Leonhard Euler, « De motu vibratorio fili flexilis, corpusculis quotcunque onusti », Novi
Commentarii academiae scientiarum Petropolitanae 9 (1764), pp. 215–245.

**What the pages state.** A stretched thread carries bodies `A, B, C, …`; `a, b, c, …` are the
intervals. A vibration `cos nω` of the whole has amplitudes `𝔄, 𝔅, ℭ, …` with
`𝔄/A·(1/a + 1/b) − 𝔅/(Ab) = 𝔄z` and so on (p. 229), where `z = nn/2Kk`. With `P = 1/A·(1/a + 1/b)`,
`Q = 1/B·(1/b + 1/c)`, … Euler writes the equation for `z` for five and for six bodies, « easily
seen » from the cases before (§ 36). For equal bodies and intervals he gives the equations in
`y = Aaz` (§§ 38, 40) and their roots `y = 4 sin²(iϱ/(m + 1))`, `ϱ` a right angle (§§ 41, 43).

**What this file proves.** The equation for five bodies lacks a term, and that for six lacks three:
every two, or three, links without a common body give a product. Put right, they hold exactly when
there is a vibration (`five`, `six`). As printed the first fails already for equal bodies
(`five_printed`). For equal bodies the general equation is right but for the exponents of `z`,
which should be `m`, `m − 1`, … for `2m`, `2m − 1`, … (`coeff_F`, `degree_F`), and the roots are
right for every `m` (`root_F`).

**Limits.** The equations are taken where `P − z`, `Q − z`, … do not vanish, as Euler's form with
fractions demands. The motion from a given beginning (§ 43) is not treated.
-/

namespace Euler.E286

open Polynomial Real

/-! ### Five and six bodies -/

theorem scale {x y : ℝ} (k : ℝ) (hk : k ≠ 0) (h : x = k * y) : x = 0 ↔ y = 0 := by
  rw [h, mul_eq_zero, or_iff_right hk]

theorem chain_five {α β γ δ ε u w k m : ℝ} (hu : u ≠ 0) (hw : w ≠ 0) (hk : k ≠ 0) (hm : m ≠ 0) :
    (∃ x₁ x₂ x₃ x₄ x₅ : ℝ, (¬(x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0)) ∧
      α * x₁ = u * x₂ ∧ β * x₂ = u * x₁ + w * x₃ ∧ γ * x₃ = w * x₂ + k * x₄ ∧
      δ * x₄ = k * x₃ + m * x₅ ∧ ε * x₅ = m * x₄) ↔
    α * β * γ * δ * ε - u ^ 2 * γ * δ * ε - w ^ 2 * α * δ * ε - k ^ 2 * α * β * ε
      - m ^ 2 * α * β * γ + u ^ 2 * k ^ 2 * ε + u ^ 2 * m ^ 2 * γ + w ^ 2 * m ^ 2 * α = 0 := by
  constructor
  · rintro ⟨x₁, x₂, x₃, x₄, x₅, h0, h1, h2, h3, h4, h5⟩
    have e2 : x₂ = α * x₁ / u := by field_simp; linarith
    have e3 : x₃ = (β * x₂ - u * x₁) / w := by field_simp; linarith
    have e4 : x₄ = (γ * x₃ - w * x₂) / k := by field_simp; linarith
    have e5 : x₅ = (δ * x₄ - k * x₃) / m := by field_simp; linarith
    have hx : x₁ ≠ 0 := by
      rintro rfl
      have a2 : x₂ = 0 := by rw [e2]; simp
      have a3 : x₃ = 0 := by rw [e3, a2]; simp
      have a4 : x₄ = 0 := by rw [e4, a3, a2]; simp
      have a5 : x₅ = 0 := by rw [e5, a4, a3]; simp
      exact h0 ⟨rfl, a2, a3, a4, a5⟩
    refine mul_right_cancel₀ hx ?_
    rw [e5, e4, e3, e2] at h5
    field_simp at h5
    linear_combination x₁ * h5
  · intro h
    refine ⟨u * w * k * m, w * k * m * α, k * m * (α * β - u ^ 2),
      m * (α * β * γ - u ^ 2 * γ - w ^ 2 * α),
      α * β * γ * δ - u ^ 2 * γ * δ - w ^ 2 * α * δ - k ^ 2 * α * β + u ^ 2 * k ^ 2,
      fun h0 ↦ ?_, by ring, by ring, by ring, by ring, by linear_combination h⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu hw) hk) hm h0.1

theorem chain_six {α β γ δ ε ζ u w k m n : ℝ} (hu : u ≠ 0) (hw : w ≠ 0) (hk : k ≠ 0) (hm : m ≠ 0)
    (hn : n ≠ 0) :
    (∃ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, (¬(x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0 ∧ x₆ = 0)) ∧
      α * x₁ = u * x₂ ∧ β * x₂ = u * x₁ + w * x₃ ∧ γ * x₃ = w * x₂ + k * x₄ ∧
      δ * x₄ = k * x₃ + m * x₅ ∧ ε * x₅ = m * x₄ + n * x₆ ∧ ζ * x₆ = n * x₅) ↔
    ζ * (α * β * γ * δ * ε - u ^ 2 * γ * δ * ε - w ^ 2 * α * δ * ε - k ^ 2 * α * β * ε
      - m ^ 2 * α * β * γ + u ^ 2 * k ^ 2 * ε + u ^ 2 * m ^ 2 * γ + w ^ 2 * m ^ 2 * α)
      - n ^ 2 * (α * β * γ * δ - u ^ 2 * γ * δ - w ^ 2 * α * δ - k ^ 2 * α * β
        + u ^ 2 * k ^ 2) = 0 := by
  constructor
  · rintro ⟨x₁, x₂, x₃, x₄, x₅, x₆, h0, h1, h2, h3, h4, h5, h6⟩
    have e2 : x₂ = α * x₁ / u := by field_simp; linarith
    have e3 : x₃ = (β * x₂ - u * x₁) / w := by field_simp; linarith
    have e4 : x₄ = (γ * x₃ - w * x₂) / k := by field_simp; linarith
    have e5 : x₅ = (δ * x₄ - k * x₃) / m := by field_simp; linarith
    have e6 : x₆ = (ε * x₅ - m * x₄) / n := by field_simp; linarith
    have hx : x₁ ≠ 0 := by
      rintro rfl
      have a2 : x₂ = 0 := by rw [e2]; simp
      have a3 : x₃ = 0 := by rw [e3, a2]; simp
      have a4 : x₄ = 0 := by rw [e4, a3, a2]; simp
      have a5 : x₅ = 0 := by rw [e5, a4, a3]; simp
      have a6 : x₆ = 0 := by rw [e6, a5, a4]; simp
      exact h0 ⟨rfl, a2, a3, a4, a5, a6⟩
    refine mul_right_cancel₀ hx ?_
    rw [e6, e5, e4, e3, e2] at h6
    field_simp at h6
    linear_combination x₁ * h6
  · intro h
    refine ⟨u * w * k * m * n, w * k * m * n * α, k * m * n * (α * β - u ^ 2),
      m * n * (α * β * γ - u ^ 2 * γ - w ^ 2 * α),
      n * (α * β * γ * δ - u ^ 2 * γ * δ - w ^ 2 * α * δ - k ^ 2 * α * β + u ^ 2 * k ^ 2),
      α * β * γ * δ * ε - u ^ 2 * γ * δ * ε - w ^ 2 * α * δ * ε - k ^ 2 * α * β * ε
        - m ^ 2 * α * β * γ + u ^ 2 * k ^ 2 * ε + u ^ 2 * m ^ 2 * γ + w ^ 2 * m ^ 2 * α,
      fun h0 ↦ ?_, by ring, by ring, by ring, by ring, by ring, by linear_combination h⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu hw) hk) hm) hn h0.1

/-- **§ 36, put right**: the equation for five bodies. Here `p`, `q`, … stand for `P − z`,
`Q − z`, …, and the five equations for the amplitudes have been multiplied by the masses. -/
@[euler "E286, 237"]
theorem five {A B C D E b c d e p q r s t : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    (∃ x₁ x₂ x₃ x₄ x₅ : ℝ, (¬(x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0)) ∧
      A * p * x₁ = x₂ / b ∧ B * q * x₂ = x₁ / b + x₃ / c ∧ C * r * x₃ = x₂ / c + x₄ / d ∧
      D * s * x₄ = x₃ / d + x₅ / e ∧ E * t * x₅ = x₄ / e) ↔
    1 - 1 / (A * B * b ^ 2 * p * q) - 1 / (B * C * c ^ 2 * q * r) - 1 / (C * D * d ^ 2 * r * s)
    - 1 / (D * E * e ^ 2 * s * t) + 1 / ((A * B * b ^ 2 * p * q) * (C * D * d ^ 2 * r * s))
    + 1 / ((A * B * b ^ 2 * p * q) * (D * E * e ^ 2 * s * t))
    + 1 / ((B * C * c ^ 2 * q * r) * (D * E * e ^ 2 * s * t)) = 0 := by
  have hu : 1 / b ≠ 0 := one_div_ne_zero hb
  have hw : 1 / c ≠ 0 := one_div_ne_zero hc
  have hk : 1 / d ≠ 0 := one_div_ne_zero hd
  have hm : 1 / e ≠ 0 := one_div_ne_zero he
  have key := chain_five (α := A * p) (β := B * q) (γ := C * r) (δ := D * s) (ε := E * t)
    hu hw hk hm
  simp only [one_div_mul_eq_div] at key
  rw [key]
  exact scale (A * p * (B * q) * (C * r) * (D * s) * (E * t))
    (by positivity) (by field_simp)

/-- **§ 36, put right**: the equation for six bodies. Here `p`, `q`, … stand for `P − z`,
`Q − z`, …, and the six equations for the amplitudes have been multiplied by the masses. -/
@[euler "E286, 237"]
theorem six {A B C D E F b c d e f p q r s t v : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hE : E ≠ 0) (hF : F ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) :
    (∃ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ, (¬(x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0 ∧ x₆ = 0)) ∧
      A * p * x₁ = x₂ / b ∧ B * q * x₂ = x₁ / b + x₃ / c ∧ C * r * x₃ = x₂ / c + x₄ / d ∧
      D * s * x₄ = x₃ / d + x₅ / e ∧ E * t * x₅ = x₄ / e + x₆ / f ∧ F * v * x₆ = x₅ / f) ↔
    1 - 1 / (A * B * b ^ 2 * p * q) - 1 / (B * C * c ^ 2 * q * r) - 1 / (C * D * d ^ 2 * r * s)
    - 1 / (D * E * e ^ 2 * s * t) - 1 / (E * F * f ^ 2 * t * v)
    + 1 / ((A * B * b ^ 2 * p * q) * (C * D * d ^ 2 * r * s))
    + 1 / ((A * B * b ^ 2 * p * q) * (D * E * e ^ 2 * s * t))
    + 1 / ((A * B * b ^ 2 * p * q) * (E * F * f ^ 2 * t * v))
    + 1 / ((B * C * c ^ 2 * q * r) * (D * E * e ^ 2 * s * t))
    + 1 / ((B * C * c ^ 2 * q * r) * (E * F * f ^ 2 * t * v))
    + 1 / ((C * D * d ^ 2 * r * s) * (E * F * f ^ 2 * t * v))
    - 1 / ((A * B * b ^ 2 * p * q) * (C * D * d ^ 2 * r * s) * (E * F * f ^ 2 * t * v)) = 0 := by
  have hu : 1 / b ≠ 0 := one_div_ne_zero hb
  have hw : 1 / c ≠ 0 := one_div_ne_zero hc
  have hk : 1 / d ≠ 0 := one_div_ne_zero hd
  have hm : 1 / e ≠ 0 := one_div_ne_zero he
  have hn : 1 / f ≠ 0 := one_div_ne_zero hf
  have key := chain_six (α := A * p) (β := B * q) (γ := C * r) (δ := D * s) (ε := E * t)
    (ζ := F * v) hu hw hk hm hn
  simp only [one_div_mul_eq_div] at key
  rw [key]
  exact scale (A * p * (B * q) * (C * r) * (D * s) * (E * t) * (F * v))
    (by positivity) (by field_simp; ring)

/-- **§ 36** as printed, without the seventh term, fails for equal bodies at equal intervals: with
all masses and intervals `1` and `z = 1`, so that `P − z = 1`, … there is a vibration, and the
printed left side is `−1`. -/
@[euler "E286, 237"]
theorem five_printed : (∃ x₁ x₂ x₃ x₄ x₅ : ℝ,
      (¬(x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0)) ∧
      x₁ = x₂ ∧ x₂ = x₁ + x₃ ∧ x₃ = x₂ + x₄ ∧ x₄ = x₃ + x₅ ∧ x₅ = x₄) ∧
    (1 : ℝ) - 1 - 1 - 1 - 1 + 1 + 1 = -1 :=
  ⟨⟨1, 1, 0, -1, -1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, by norm_num⟩

/-! ### Any number of equal bodies -/

/-- The left side of the equation in `y = Aaz` for `m` equal bodies at equal intervals: by the
equations of the motion, that for `m + 2` is `y − 2` times that for `m + 1`, less that for `m`. -/
noncomputable def F : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X - 2
  | m + 2 => (X - 2) * F (m + 1) - F m

/-- **§ 40**: the equations up to four bodies, and those for five and six of § 38. -/
@[euler "E286, 238, 240"]
theorem table : F 1 = X - 2 ∧ F 2 = X ^ 2 - 4 * X + 3 ∧ F 3 = X ^ 3 - 6 * X ^ 2 + 10 * X - 4 ∧
    F 4 = X ^ 4 - 8 * X ^ 3 + 21 * X ^ 2 - 20 * X + 5 ∧
    F 5 = X ^ 5 - 10 * X ^ 4 + 36 * X ^ 3 - 56 * X ^ 2 + 35 * X - 6 ∧
    F 6 = X ^ 6 - 12 * X ^ 5 + 55 * X ^ 4 - 120 * X ^ 3 + 126 * X ^ 2 - 56 * X + 7 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [F] <;> ring

/-- **§ 38**: the coefficients for any number `m` of bodies. That of `y^(m−k)` is, but for the sign,
`(2m+1−k)(2m−k)…/(1·2·…·k)` with `k` factors, as Euler gives it; here `j = m − k`. -/
@[euler "E286, 239"]
theorem coeff_F (m : ℕ) : ∀ j,
    (F m).coeff j = (-1) ^ (m + j) * ((m + 1 + j).choose (2 * j + 1)) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rintro (_ | j)
    · simp [F]
    · rw [F, coeff_one, ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | one =>
    rintro (_ | _ | j)
    · simp [F]
    · simp [F, coeff_X]
    · rw [F, coeff_sub, coeff_X, ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | more m h0 h1 =>
    have e : F (m + 2) = X * F (m + 1) - 2 * F (m + 1) - F m := by rw [F]; ring
    have two : ∀ j, (2 * F (m + 1)).coeff j = 2 * (F (m + 1)).coeff j := fun j ↦ by
      rw [two_mul, coeff_add, two_mul]
    rintro (_ | j)
    · rw [e, coeff_sub, coeff_sub, two, h0, h1, mul_coeff_zero, coeff_X_zero]
      simp only [mul_zero, zero_add, add_zero, Nat.choose_one_right]
      push_cast
      ring
    · rw [e, coeff_sub, coeff_sub, two, h0, h1, coeff_X_mul, h1]
      have a : (m + 2 + 1 + (j + 1)).choose (2 * (j + 1) + 1) =
          (m + 2 + j).choose (2 * j + 1) + 2 * (m + 2 + j).choose (2 * j + 2) +
            (m + 2 + j).choose (2 * j + 3) := by
        rw [show m + 2 + 1 + (j + 1) = m + 2 + j + 1 + 1 by ring,
          show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Nat.choose_succ_succ,
          Nat.choose_succ_succ, Nat.choose_succ_succ]
        ring
      have b : (m + 1 + 1 + (j + 1)).choose (2 * (j + 1) + 1) =
          (m + 2 + j).choose (2 * j + 2) + (m + 2 + j).choose (2 * j + 3) := by
        rw [show m + 1 + 1 + (j + 1) = m + 2 + j + 1 by ring,
          show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring, Nat.choose_succ_succ]
      rw [a, b, show m + 1 + 1 + j = m + 2 + j by ring, show m + 1 + (j + 1) = m + 2 + j by ring,
        show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
      push_cast
      ring

/-- **§ 38**: the equation for `m` bodies is of degree `m`, not `2m` as the exponents printed on
p. 239 would have it, and its first term is `y^m`. -/
@[euler "E286, 239"]
theorem degree_F (m : ℕ) : (F m).natDegree = m ∧ (F m).Monic := by
  have h1 : (F m).coeff m = 1 := by
    rw [coeff_F, show m + 1 + m = 2 * m + 1 by ring, Nat.choose_self, ← two_mul, pow_mul]
    norm_num
  have h2 : (F m).natDegree = m := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_)
      (by rw [h1]; exact one_ne_zero)
    rw [coeff_F, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  exact ⟨h2, by rw [Monic, leadingCoeff, h2, h1]⟩

theorem eval_F (m : ℕ) (φ : ℝ) : aeval (4 * sin φ ^ 2) (F m) * sin (2 * φ) =
    (-1) ^ m * sin ((m + 1) * (2 * φ)) := by
  have hc : 4 * sin φ ^ 2 - 2 = -(2 * cos (2 * φ)) := by rw [cos_two_mul, cos_sq']; ring
  induction m using Nat.twoStepInduction with
  | zero => simp [F]
  | one =>
    rw [F, map_sub, aeval_X, map_ofNat, hc, show ((1 : ℕ) + 1 : ℝ) * (2 * φ) = 2 * (2 * φ) by
      push_cast; ring, sin_two_mul (2 * φ)]
    ring
  | more m h0 h1 =>
    rw [F, map_sub, map_mul, map_sub, aeval_X, map_ofNat, hc]
    have e : sin ((((m + 2 : ℕ) : ℝ) + 1) * (2 * φ)) =
        2 * cos (2 * φ) * sin ((((m + 1 : ℕ) : ℝ) + 1) * (2 * φ)) - sin ((m + 1) * (2 * φ)) := by
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = (((m + 1 : ℕ) : ℝ) + 1) * (2 * φ) := ⟨_, rfl⟩
      rw [show (((m + 2 : ℕ) : ℝ) + 1) * (2 * φ) = θ + 2 * φ by rw [hθ]; push_cast; ring,
        show ((m : ℝ) + 1) * (2 * φ) = θ - 2 * φ by rw [hθ]; push_cast; ring, ← hθ, sin_add,
        sin_sub]
      ring
    rw [e, sub_mul, mul_assoc, h1, h0]
    ring

/-- **§§ 41, 43**: for `m` bodies the roots are `4 sin²(iϱ/(m + 1))`, `i = 1, …, m`, where `ϱ` is a
right angle. -/
@[euler "E286, 240, 242"]
theorem root_F {m : ℕ} (y : ℝ) : aeval y (F m) = 0 ↔
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ y = 4 * sin (i * (π / 2) / (m + 1)) ^ 2 := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  let r : ℕ → ℝ := fun i ↦ 4 * sin (i * (π / 2) / (m + 1)) ^ 2
  have ang : ∀ i, 1 ≤ i → i ≤ m → 0 < (i : ℝ) * (π / 2) / (m + 1) ∧
      (i : ℝ) * (π / 2) / (m + 1) < π / 2 := by
    intro i h1 h2
    have a : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have b : (i : ℝ) ≤ m := by exact_mod_cast h2
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hm]
    nlinarith [pi_pos]
  have root : ∀ i, 1 ≤ i → i ≤ m → aeval (r i) (F m) = 0 := by
    intro i h1 h2
    obtain ⟨a, b⟩ := ang i h1 h2
    have h := eval_F m (i * (π / 2) / (m + 1))
    rw [show ((m : ℝ) + 1) * (2 * (i * (π / 2) / (m + 1))) = i * π by field_simp,
      sin_nat_mul_pi, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have inj : Set.InjOn r (Finset.Icc 1 m) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    obtain ⟨a, b⟩ := ang i hi.1 hi.2
    obtain ⟨c, d⟩ := ang j hj.1 hj.2
    have h1 : sin (i * (π / 2) / (m + 1)) = sin (j * (π / 2) / (m + 1)) := by
      refine (pow_left_inj₀ (sin_pos_of_pos_of_lt_pi a (by linarith)).le
        (sin_pos_of_pos_of_lt_pi c (by linarith)).le two_ne_zero).1 ?_
      have : (4 : ℝ) * _ = 4 * _ := hij
      linarith
    have h2 := injOn_sin ⟨by linarith, b.le⟩ ⟨by linarith, d.le⟩ h1
    have h3 : (i : ℝ) = j := by
      field_simp at h2
      exact h2
    exact_mod_cast h3
  obtain ⟨hd, hmon⟩ := degree_F m
  constructor
  · intro hy
    by_contra! hn
    have hP : (F m).map (algebraMap ℤ ℝ) ≠ 0 := (hmon.map _).ne_zero
    have hs : insert y ((Finset.Icc 1 m).image r) ⊆
        ((F m).map (algebraMap ℤ ℝ)).roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_map_algebraMap]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hy
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_Icc] at hi
        exact root i hi.1 hi.2
    have h1 := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn inj, Nat.card_Icc] at h1
    · have h2 := (Multiset.toFinset_card_le _).trans (card_roots' ((F m).map (algebraMap ℤ ℝ)))
      rw [hmon.natDegree_map, hd] at h2
      omega
    · intro h
      obtain ⟨i, hi, h⟩ := Finset.mem_image.1 h
      rw [Finset.mem_Icc] at hi
      exact hn i hi.1 hi.2 h.symm
  · rintro ⟨i, h1, h2, rfl⟩
    exact root i h1 h2

end Euler.E286
