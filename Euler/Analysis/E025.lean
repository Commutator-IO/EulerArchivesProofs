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
# Euler, E25: the partial fractions of p. 80 (Methodus generalis summandi progressiones, §11)

Leonhard Euler, « Methodus generalis summandi progressiones », Commentarii academiae scientiarum
Petropolitanae 6 (1732/33, publ. 1738), pp. 68–97. Pages are those of that printing.

**What the page states.** For the general term `xⁿ/((an+b)(cn+e)(fn+g))` the summatory term is
a sum of three pieces `a x^(−b/a) ∫ x^(b/a) dx (1−xⁿ)/(1−x) / ((ae−bc)(ag−bf))` and two like
it (pp. 79–80). Since `x^(−b/a) ∫₀ˣ x^(b/a) (1−xⁿ)/(1−x) dx = Σ_{j=1}^{n} x^j/(j + b/a)`, the page
rests on the partial fractions
`1/((an+b)(cn+e)(fn+g)) = Σ a/((ae−bc)(ag−bf)) · 1/(n + b/a)`. For four factors
`(an+b)(cn+e)(fn+g)(hn+k)` Euler prints the same shape with first powers `a, c, f, h` and the
denominators `(ae−bc)(ag−bf)(ak−bh)`, `(bc−ae)(cg−ef)(ck−eh)`, `(bf−ag)(ef−cg)(fk−gh)`,
`(bh−ak)(eh−ck)(gh−fk)` (p. 80).

**What this file proves.** The three-factor decomposition, in Euler's shape, over any field
(`three_factors`); the correct four-factor decomposition, whose numerators are `a², c², f², h²`
(`four_factors`) — with `m` factors the numerator is `p^(m−2)`; and that Euler's printed
four-factor formula, with first powers, fails at `(n, a, b, c, e, f, g, h, k) =
(3, 2, 1, 3, 5, 1, 4, 5, 2)`, where the left side is `1/11662` and the right side
`−13627/1994202` (`four_factors_printed_false`).

**Where they differ.** The three-factor formula is right. In the four-factor formula the page
has two misprints — `fk − gk` for `fk − gh` in the third denominator, `k x^(k/h)` for
`h x^(−k/h)` in the last numerator — corrected here, and beyond them a real slip: the four
coefficients should be the squares `a², c², f², h²`. The integrals themselves are not formalised;
only the algebraic identity behind them.
-/

namespace Euler.E025

variable {K : Type*} [Field K]

/-- `n + q/p = (p n + q)/p`, the passage between Euler's `1/(n + b/a)` and `1/(an + b)`. -/
theorem add_div_eq (n p q : K) (hp : p ≠ 0) : n + q / p = (p * n + q) / p := by
  rw [eq_div_iff hp, add_mul, div_mul_cancel₀ _ hp]; ring

/-- A term in Euler's shape `x/D · 1/(n + q/p)` is `x p/(D (p n + q))`. -/
theorem euler_shape (n p q x D : K) (hp : p ≠ 0) :
    x / D * (1 / (n + q / p)) = x * p / (D * (p * n + q)) := by
  rw [add_div_eq n p q hp, one_div_div, div_mul_div_comm]

/-- **p. 80**, three factors, in the polynomial denominators `an + b`. -/
theorem three_factors_poly (n a b c e f g : K)
    (h₁ : a * n + b ≠ 0) (h₂ : c * n + e ≠ 0) (h₃ : f * n + g ≠ 0)
    (hac : a * e - b * c ≠ 0) (haf : a * g - b * f ≠ 0) (hcf : c * g - e * f ≠ 0) :
    1 / ((a * n + b) * (c * n + e) * (f * n + g)) =
      a ^ 2 / ((a * e - b * c) * (a * g - b * f) * (a * n + b)) +
      c ^ 2 / ((b * c - a * e) * (c * g - e * f) * (c * n + e)) +
      f ^ 2 / ((b * f - a * g) * (e * f - c * g) * (f * n + g)) := by
  have hca : b * c - a * e ≠ 0 := fun hz ↦ hac (by linear_combination -hz)
  have hfa : b * f - a * g ≠ 0 := fun hz ↦ haf (by linear_combination -hz)
  have hfc : e * f - c * g ≠ 0 := fun hz ↦ hcf (by linear_combination -hz)
  rw [div_add_div _ _ (mul_ne_zero (mul_ne_zero hac haf) h₁)
      (mul_ne_zero (mul_ne_zero hca hcf) h₂),
    div_add_div _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hac haf) h₁)
      (mul_ne_zero (mul_ne_zero hca hcf) h₂)) (mul_ne_zero (mul_ne_zero hfa hfc) h₃),
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hac haf) h₁) (mul_ne_zero (mul_ne_zero hca hcf) h₂))
      (mul_ne_zero (mul_ne_zero hfa hfc) h₃))]
  ring

/-- **p. 80**, Euler's three-factor formula, as printed: the coefficient of
`x^(−b/a) ∫ x^(b/a) dx (1−xⁿ)/(1−x)`, i.e. of `1/(n + b/a)`, is `a/((ae−bc)(ag−bf))`. -/
@[euler "E25, 80"]
theorem three_factors (n a b c e f g : K) (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0)
    (h₁ : a * n + b ≠ 0) (h₂ : c * n + e ≠ 0) (h₃ : f * n + g ≠ 0)
    (hac : a * e - b * c ≠ 0) (haf : a * g - b * f ≠ 0) (hcf : c * g - e * f ≠ 0) :
    1 / ((a * n + b) * (c * n + e) * (f * n + g)) =
      a / ((a * e - b * c) * (a * g - b * f)) * (1 / (n + b / a)) +
      c / ((b * c - a * e) * (c * g - e * f)) * (1 / (n + e / c)) +
      f / ((b * f - a * g) * (e * f - c * g)) * (1 / (n + g / f)) := by
  rw [euler_shape n a b _ _ ha, euler_shape n c e _ _ hc, euler_shape n f g _ _ hf,
    three_factors_poly n a b c e f g h₁ h₂ h₃ hac haf hcf]
  ring

/-- **p. 80**, four factors, in the polynomial denominators: the numerators are cubes. -/
theorem four_factors_poly (n a b c e f g h k : K)
    (h₁ : a * n + b ≠ 0) (h₂ : c * n + e ≠ 0) (h₃ : f * n + g ≠ 0)
    (h₄ : h * n + k ≠ 0) (hac : a * e - b * c ≠ 0) (haf : a * g - b * f ≠ 0)
    (hah : a * k - b * h ≠ 0) (hcf : c * g - e * f ≠ 0) (hch : c * k - e * h ≠ 0)
    (hfh : f * k - g * h ≠ 0) :
    1 / ((a * n + b) * (c * n + e) * (f * n + g) * (h * n + k)) =
      a ^ 3 / ((a * e - b * c) * (a * g - b * f) * (a * k - b * h) * (a * n + b)) +
      c ^ 3 / ((b * c - a * e) * (c * g - e * f) * (c * k - e * h) * (c * n + e)) +
      f ^ 3 / ((b * f - a * g) * (e * f - c * g) * (f * k - g * h) * (f * n + g)) +
      h ^ 3 / ((b * h - a * k) * (e * h - c * k) * (g * h - f * k) * (h * n + k)) := by
  have hca : b * c - a * e ≠ 0 := fun hz ↦ hac (by linear_combination -hz)
  have hfa : b * f - a * g ≠ 0 := fun hz ↦ haf (by linear_combination -hz)
  have hha : b * h - a * k ≠ 0 := fun hz ↦ hah (by linear_combination -hz)
  have hfc : e * f - c * g ≠ 0 := fun hz ↦ hcf (by linear_combination -hz)
  have hhc : e * h - c * k ≠ 0 := fun hz ↦ hch (by linear_combination -hz)
  have hhf : g * h - f * k ≠ 0 := fun hz ↦ hfh (by linear_combination -hz)
  have dA := mul_ne_zero (mul_ne_zero (mul_ne_zero hac haf) hah) h₁
  have dC := mul_ne_zero (mul_ne_zero (mul_ne_zero hca hcf) hch) h₂
  have dF := mul_ne_zero (mul_ne_zero (mul_ne_zero hfa hfc) hfh) h₃
  have dH := mul_ne_zero (mul_ne_zero (mul_ne_zero hha hhc) hhf) h₄
  rw [div_add_div _ _ dA dC, div_add_div _ _ (mul_ne_zero dA dC) dF,
    div_add_div _ _ (mul_ne_zero (mul_ne_zero dA dC) dF) dH,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) h₄)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero dA dC) dF) dH)]
  ring

/-- **p. 80**, four factors, corrected: in Euler's shape the coefficient of `1/(n + b/a)` is
`a²/((ae−bc)(ag−bf)(ak−bh))`, not `a/(…)` as printed. -/
@[euler "E25, 80"]
theorem four_factors (n a b c e f g h k : K) (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0)
    (hh : h ≠ 0) (h₁ : a * n + b ≠ 0) (h₂ : c * n + e ≠ 0) (h₃ : f * n + g ≠ 0)
    (h₄ : h * n + k ≠ 0) (hac : a * e - b * c ≠ 0) (haf : a * g - b * f ≠ 0)
    (hah : a * k - b * h ≠ 0) (hcf : c * g - e * f ≠ 0) (hch : c * k - e * h ≠ 0)
    (hfh : f * k - g * h ≠ 0) :
    1 / ((a * n + b) * (c * n + e) * (f * n + g) * (h * n + k)) =
      a ^ 2 / ((a * e - b * c) * (a * g - b * f) * (a * k - b * h)) * (1 / (n + b / a)) +
      c ^ 2 / ((b * c - a * e) * (c * g - e * f) * (c * k - e * h)) * (1 / (n + e / c)) +
      f ^ 2 / ((b * f - a * g) * (e * f - c * g) * (f * k - g * h)) * (1 / (n + g / f)) +
      h ^ 2 / ((b * h - a * k) * (e * h - c * k) * (g * h - f * k)) * (1 / (n + k / h)) := by
  rw [euler_shape n a b _ _ ha, euler_shape n c e _ _ hc, euler_shape n f g _ _ hf,
    euler_shape n h k _ _ hh,
    four_factors_poly n a b c e f g h k h₁ h₂ h₃ h₄ hac haf hah hcf hch hfh]
  ring

/-- The right side of Euler's printed four-factor formula (misprints `fk − gk` and `k x^(k/h)`
corrected), with the first powers `a, c, f, h` as printed. -/
def fourPrinted (n a b c e f g h k : ℚ) : ℚ :=
  a / ((a * e - b * c) * (a * g - b * f) * (a * k - b * h)) * (1 / (n + b / a)) +
  c / ((b * c - a * e) * (c * g - e * f) * (c * k - e * h)) * (1 / (n + e / c)) +
  f / ((b * f - a * g) * (e * f - c * g) * (f * k - g * h)) * (1 / (n + g / f)) +
  h / ((b * h - a * k) * (e * h - c * k) * (g * h - f * k)) * (1 / (n + k / h))

set_option maxRecDepth 20000 in
/-- **p. 80**: Euler's printed four-factor formula is false — at
`(n, a, b, c, e, f, g, h, k) = (3, 2, 1, 3, 5, 1, 4, 5, 2)`, where no factor or difference
vanishes, the left side is `1/11662` and the printed right side `−13627/1994202`. -/
@[euler "E25, 80"]
theorem four_factors_printed_false :
    ¬ ∀ n a b c e f g h k : ℚ,
      1 / ((a * n + b) * (c * n + e) * (f * n + g) * (h * n + k)) =
        fourPrinted n a b c e f g h k := by
  intro H
  have := H 3 2 1 3 5 1 4 5 2
  norm_num [fourPrinted] at this

end Euler.E025
