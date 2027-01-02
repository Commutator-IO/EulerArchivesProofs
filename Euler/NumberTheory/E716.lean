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
# Euler, E716: `ab(ma² + nb²) = cd(mc² + nd²)` (pp. 45–63)

Leonhard Euler, « Resolutio formulae Diophanteae ab(maa + nbb) = cd(mcc + ndd) per numeros
rationales », Nova acta academiae scientiarum Petropolitanae 13 (1795/6, printed 1802), pp. 45–63.

**What the pages state.** For any `q`, with `α = nq²/(nq² - m)`, `β = m/(nq² - m)`,
`s = (3α + β)/2` and `z = -3/(4α + β(4α - 1)²)`, the numbers with `a/c = 1 + sz`,
`b/c = q(1 + z)` and `d = aq` solve the equation (§ 17). Examples for `m = 1` and `n = 2` or `3`
follow (§§ 18–22); the last (`n = 3`, `q = 2`, p. 54) is `523, 11936, 13954, 1046`.

**What this file proves.** The rule is right: cleared of denominators it is an identity
(`solution`). So are the four examples of §§ 18–21 (`examples_eighteen_to_twentyone`). The last
one is not a solution (`last_example_false`): in the denominator of `z`, `48 · 121 + 37²` is
`7177`, printed `6977` (`denominator`). The rule gives `923, 12736, 14354, 1846`
(`last_example_corrected`).

The derivation: `134⁴ + 133⁴ = 158⁴ + 59⁴` (`section_5`); the reduction of
`A⁴ + B⁴ = C⁴ + D⁴` to the equation (`section_6`) and of the equation to a square
(`section_7`, `sections_8_9`); the first method, by the square of `1 + fz + gzz` (`section_9`);
the second, by `a/c = 1 + sz` (`section_12`, `section_16`); the case `ab(aa − bb) = cd(cc − dd)`
(`section_14`), whose example has `24·46` for the printed `24·56` (`section_15`).

The case `m = n = 1`: `25, 291, 193, 75`, with `42874` for `42879` (`section_24`); the passage to
biquadrates (`section_25`, `sections_26_to_28`); the theorem of § 29 (`theorem_29`); the rule in
integers and its examples (`section_31`, `sections_32_33`), with the conjugate
`2379, 27, −577, −729`; the other way of §§ 34–40 (`section_34`, `section_35`, where the print has
the exponent `2` for `3`, `section_38`, `sections_39_40`). The problem of §§ 41–42 with the value
of `x/y` put right (`section_42`): the print's numerator is wrong. The factorisation of § 45
(`section_45`).

**Limits.** The example of § 37, which Euler leaves unfinished, and the case of §§ 43–44, where
`h` and `k` are interchanged, are not treated.
-/

namespace Euler.E716

/-- The equation `ab(ma² + nb²) = cd(mc² + nd²)`. -/
def Solves {R : Type*} [CommRing R] (m n a b c d : R) : Prop :=
  a * b * (m * a ^ 2 + n * b ^ 2) = c * d * (m * c ^ 2 + n * d ^ 2)

section Rule

variable {R : Type*} [CommRing R] (m n q : R)

/-- The number `a` of § 17, cleared of denominators. -/
def a : R := (m + n * q ^ 2) * (18 * m * n * q ^ 2 - m ^ 2 - n ^ 2 * q ^ 4)

/-- The number `b` of § 17, cleared of denominators. -/
def b : R := 2 * q * (4 * m ^ 3 + m ^ 2 * n * q ^ 2 + 10 * m * n ^ 2 * q ^ 4 + n ^ 3 * q ^ 6)

/-- The number `c` of § 17, cleared of denominators. -/
def c : R := 2 * (m ^ 3 + 10 * m ^ 2 * n * q ^ 2 + m * n ^ 2 * q ^ 4 + 4 * n ^ 3 * q ^ 6)

/-- **Euler's rule** (§ 17) gives a solution for every `m`, `n` and `q`. -/
@[euler "E716, 52-53"]
theorem solution : Solves m n (a m n q) (b m n q) (c m n q) (a m n q * q) := by
  unfold Solves a b c
  ring

end Rule

/-- The numbers of `solution` are those of § 17: `a/c = 1 + sz` and `b/c = q(1 + z)`. -/
@[euler "E716, 52"]
theorem rule_eq {m n q : ℚ} (h : n * q ^ 2 - m ≠ 0) (hc : c m n q ≠ 0) :
    let α := n * q ^ 2 / (n * q ^ 2 - m)
    let β := m / (n * q ^ 2 - m)
    let s := (3 * α + β) / 2
    let z := -3 / (4 * α + β * (4 * α - 1) ^ 2)
    a m n q / c m n q = 1 + s * z ∧ b m n q / c m n q = q * (1 + z) := by
  intro α β s z
  have hd : 4 * α + β * (4 * α - 1) ^ 2 = c m n q / (2 * (n * q ^ 2 - m) ^ 3) := by
    simp only [α, β, c]
    field_simp
    ring
  have hz : z = -6 * (n * q ^ 2 - m) ^ 3 / c m n q := by
    simp only [z]
    rw [hd]
    field_simp
    ring
  constructor
  · rw [hz]
    simp only [s, α, β]
    field_simp
    unfold a c
    ring
  · rw [hz]
    field_simp
    unfold b c
    ring

/-- The examples of §§ 18–21. -/
@[euler "E716, 53-54"]
theorem examples_eighteen_to_twentyone :
    Solves (1 : ℤ) 2 31 36 38 31 ∧ Solves (1 : ℤ) 2 62 38 72 31 ∧
      Solves (1 : ℤ) 3 22 31 37 22 ∧ Solves (1 : ℤ) 3 2674 1382 2752 1337 := by
  unfold Solves
  norm_num

/-- The sum of § 22: `7177`, where the print has `6977`. -/
@[euler "E716, 54"]
theorem denominator : 48 * 121 + 37 ^ 2 = 7177 := by norm_num

/-- **The last example is wrong**: `523, 11936, 13954, 1046` (§ 22) is not a solution. -/
@[euler "E716, 54"]
theorem last_example_false : ¬ Solves (1 : ℤ) 3 523 11936 13954 1046 := by
  unfold Solves
  norm_num

/-- The last example put right: Euler's rule for `m = 1`, `n = 3`, `q = 2`. -/
@[euler "E716, 54"]
theorem last_example_corrected :
    (a 1 3 2, b 1 3 2, c 1 3 2, a 1 3 2 * 2) = ((923, 12736, 14354, 1846) : ℤ × ℤ × ℤ × ℤ) ∧
      Solves (1 : ℤ) 3 923 12736 14354 1846 := by
  unfold Solves a b c
  norm_num

/-! ### The derivation (§§ 4–16) -/

/-- **§ 5, p. 47**: `134⁴ + 133⁴ = 158⁴ + 59⁴`. -/
@[euler "E716, 47"]
theorem section_5 : (134 : ℤ) ^ 4 + 133 ^ 4 = 158 ^ 4 + 59 ^ 4 := by norm_num

/-- **§ 6, p. 47**: with `A = a + b`, `C = a − b`, `D = c + d`, `B = c − d`, the difference
`(A⁴ − C⁴) − (D⁴ − B⁴)` is `8(ab(aa + bb) − cd(cc + dd))`. -/
@[euler "E716, 47"]
theorem section_6 {R : Type*} [CommRing R] (a b c d : R) :
    ((a + b) ^ 4 - (a - b) ^ 4) - ((c + d) ^ 4 - (c - d) ^ 4) =
      8 * (a * b * (a ^ 2 + b ^ 2) - c * d * (c ^ 2 + d ^ 2)) := by
  ring

/-- **§ 7, p. 48**: with `b = cp` and `d = aq`, the equation is `aa/cc = (np³ − mq)/(nq³ − mp)`. -/
@[euler "E716, 48"]
theorem section_7 {K : Type*} [Field K] {m n a c p q : K} (ha : a ≠ 0) (hc : c ≠ 0) :
    Solves m n a (c * p) c (a * q) ↔
      a ^ 2 * (n * q ^ 3 - m * p) = c ^ 2 * (n * p ^ 3 - m * q) := by
  unfold Solves
  constructor
  · intro h
    have h' : a * c * (a ^ 2 * (n * q ^ 3 - m * p)) = a * c * (c ^ 2 * (n * p ^ 3 - m * q)) := by
      linear_combination -h
    exact mul_left_cancel₀ (mul_ne_zero ha hc) h'
  · intro h
    linear_combination (-(a * c)) * h

/-- **§§ 8–9, p. 48**: with `p = q(1 + z)`, `α = nqq/(nqq − m)` and `β = m/(nqq − m)`, the
numerator `nqq(1 + z)³ − m` and the denominator `nqq − m(1 + z)` are `nqq − m` times
`1 + 3αz + 3αzz + αz³` and `1 − βz`. -/
@[euler "E716, 48"]
theorem sections_8_9 {K : Type*} [Field K] {m n q z : K} (h : n * q ^ 2 - m ≠ 0) :
    n * q ^ 2 * (1 + z) ^ 3 - m = (n * q ^ 2 - m) * (1 + 3 * (n * q ^ 2 / (n * q ^ 2 - m)) * z +
      3 * (n * q ^ 2 / (n * q ^ 2 - m)) * z ^ 2 + n * q ^ 2 / (n * q ^ 2 - m) * z ^ 3) ∧
    n * q ^ 2 - m * (1 + z) = (n * q ^ 2 - m) * (1 - m / (n * q ^ 2 - m) * z) := by
  constructor <;> field_simp <;> ring

/-- **§ 9, pp. 48–49**: the numerator multiplied by `1 − βz`, and Euler's first method: with
`2f = 3α − β`, `ff + 2g = 3α(1 − β)` and `(αβ + gg)z = α(1 − 3β) − 2fg`, it is the square of
`1 + fz + gzz` (the print has `2fg` for `2g` in the square). -/
@[euler "E716, 49"]
theorem section_9 {R : Type*} [CommRing R] {α β f g z : R} (hf : 2 * f = 3 * α - β)
    (hg : f ^ 2 + 2 * g = 3 * α * (1 - β))
    (hz : (α * β + g ^ 2) * z = α * (1 - 3 * β) - 2 * f * g) :
    (1 - β * z) * (1 + 3 * α * z + 3 * α * z ^ 2 + α * z ^ 3) =
        1 + (3 * α - β) * z + 3 * α * (1 - β) * z ^ 2 + α * (1 - 3 * β) * z ^ 3 -
          α * β * z ^ 4 ∧
    (1 - β * z) * (1 + 3 * α * z + 3 * α * z ^ 2 + α * z ^ 3) = (1 + f * z + g * z ^ 2) ^ 2 := by
  refine ⟨by ring, ?_⟩
  linear_combination (-z) * hf + (-z ^ 2) * hg + (-z ^ 3) * hz

/-- **§ 12, p. 50**: the new method, `a/c = 1 + sz`: the difference of the two sides is `z` times
`3α − 2s + β + (3α + 2βs − ss)z + (α + βss)zz`. -/
@[euler "E716, 50"]
theorem section_12 {R : Type*} [CommRing R] (α β s z : R) :
    (1 + 3 * α * z + 3 * α * z ^ 2 + α * z ^ 3) - (1 - β * z) * (1 + s * z) ^ 2 =
      z * (3 * α - 2 * s + β + (3 * α + 2 * β * s - s ^ 2) * z + (α + β * s ^ 2) * z ^ 2) := by
  ring

/-- **§ 14, p. 51**: the rule for `ab(aa − bb) = cd(cc − dd)`, cleared of denominators: with
`z = (1 + 2q − 3qq + 2q³)/(q(−2 + 2q − q³))`, `c = q(2q − 2 − q³)`, `a = c(1 + qz)`,
`b = cq(1 + z)` and `d = aq`. -/
@[euler "E716, 51"]
theorem section_14 {R : Type*} [CommRing R] (q : R) :
    let N := 1 + 2 * q - 3 * q ^ 2 + 2 * q ^ 3
    let c := q * (2 * q - 2 - q ^ 3)
    Solves 1 (-1) (c + q * N) (q * (c + N)) c ((c + q * N) * q) := by
  intro N c
  unfold Solves
  simp only [N, c]
  ring

/-- **§ 15, pp. 51–52**: `q = 3` gives `11, −35, −23, 33`, three times smaller than the numbers
of `section_14`; both sides are `2⁴·3·5·7·11·23`, `35² − 11²` is `24·46`, printed `24·56`, and
the two right triangles have equal areas. -/
@[euler "E716, 51-52"]
theorem section_15 :
    (3 * (2 * 3 - 2 - 3 ^ 3) + 3 * (1 + 2 * 3 - 3 * 3 ^ 2 + 2 * 3 ^ 3) : ℤ) = 3 * 11 ∧
    Solves (1 : ℤ) (-1) 11 (-35) (-23) 33 ∧
    11 * 35 * (35 ^ 2 - 11 ^ 2) = (2 ^ 4 * 3 * 5 * 7 * 11 * 23 : ℤ) ∧
    23 * 33 * (33 ^ 2 - 23 ^ 2) = (2 ^ 4 * 3 * 5 * 7 * 11 * 23 : ℤ) ∧
    (35 ^ 2 - 11 ^ 2 : ℤ) = 24 * 46 ∧ (35 ^ 2 - 11 ^ 2 : ℤ) ≠ 24 * 56 ∧
    (33 ^ 2 - 23 ^ 2 : ℤ) = 10 * 56 ∧
    (2 * 11 * 35) * (24 * 46) = ((2 * 23 * 33) * (10 * 56) : ℤ) := by
  unfold Solves
  norm_num

/-- **§ 16, p. 52**: with `α − β = 1` and `s = (3α + β)/2`, the absolute term vanishes and the
next is `3/4`, so that `z = −3/(4α + 4βss)`. -/
@[euler "E716, 52"]
theorem section_16 {α β : ℚ} (h : α - β = 1) :
    3 * α - 2 * ((3 * α + β) / 2) + β = 0 ∧
    3 * α + 2 * β * ((3 * α + β) / 2) - ((3 * α + β) / 2) ^ 2 = 3 / 4 ∧
    (3 * α + β) / 2 = (4 * α - 1) / 2 := by
  obtain rfl : β = α - 1 := by linarith
  refine ⟨by ring, by ring, by ring⟩

/-! ### The case `m = n = 1` (§§ 23–40) -/

/-- **§ 24, p. 55**: `q = 3` gives `25, 291, 193, 75`; `193² + 75²` is `42874`, printed `42879`. -/
@[euler "E716, 55"]
theorem section_24 : Solves (1 : ℤ) 1 25 291 193 75 ∧ (25 : ℤ) ^ 2 + 291 ^ 2 = 2 * 13 * 17 * 193 ∧
    (193 : ℤ) ^ 2 + 75 ^ 2 = 2 * 13 * 17 * 97 ∧ (193 : ℤ) ^ 2 + 75 ^ 2 ≠ 42879 := by
  unfold Solves
  norm_num

/-- **§ 25, p. 55**: with `a = p + q` and `b = p − q`, `ab(aa + bb) = 2(p⁴ − q⁴)`. -/
@[euler "E716, 55"]
theorem section_25 {R : Type*} [CommRing R] (p q : R) :
    (p + q) * (p - q) * ((p + q) ^ 2 + (p - q) ^ 2) = 2 * (p ^ 4 - q ^ 4) := by
  ring

/-- **§§ 26–28, pp. 56–57**: `158⁴ + 59⁴ = 133⁴ + 134⁴`, and the smaller solution
`146, 12, 96, 37`, which `291, 25, 193, 75` gives by the theorem of § 29 as `584, 48, 384, 148`. -/
@[euler "E716, 56-57"]
theorem sections_26_to_28 : (158 : ℤ) ^ 4 + 59 ^ 4 = 133 ^ 4 + 134 ^ 4 ∧
    Solves (1 : ℤ) 1 12 146 37 96 ∧ Solves (1 : ℤ) 1 146 12 96 37 ∧
    ((291 + 25) + (193 + 75), (291 + 25) - (193 + 75), (291 - 25) + (193 - 75),
      (291 - 25) - (193 - 75)) = ((4 * 146, 4 * 12, 4 * 96, 4 * 37) : ℤ × ℤ × ℤ × ℤ) ∧
    (146 : ℤ) ^ 2 + 12 ^ 2 = 2 ^ 2 * 5 * 29 * 37 ∧ (96 : ℤ) ^ 2 + 37 ^ 2 = 5 * 29 * 73 := by
  unfold Solves
  norm_num

/-- **Theorem of § 29, p. 57**: from a solution `a, b, c, d` of `ab(aa + bb) = cd(cc + dd)`, the
numbers `A = (a + b) + (c + d)`, `B = (a + b) − (c + d)`, `C = (a − b) + (c − d)`,
`D = (a − b) − (c − d)` are another. -/
@[euler "E716, 57"]
theorem theorem_29 {R : Type*} [CommRing R] {a b c d : R} (h : Solves 1 1 a b c d) :
    Solves 1 1 ((a + b) + (c + d)) ((a + b) - (c + d)) ((a - b) + (c - d))
      ((a - b) - (c - d)) := by
  unfold Solves at *
  linear_combination 16 * h

/-- **§§ 30–31, pp. 57–58**: the rule in integers, with `q = f/g`. -/
@[euler "E716, 58"]
theorem section_31 {R : Type*} [CommRing R] (f g : R) :
    Solves 1 1 (g * (f ^ 2 + g ^ 2) * (-f ^ 4 + 18 * f ^ 2 * g ^ 2 - g ^ 4))
      (2 * f * (f ^ 6 + 10 * f ^ 4 * g ^ 2 + f ^ 2 * g ^ 4 + 4 * g ^ 6))
      (2 * g * (4 * f ^ 6 + f ^ 4 * g ^ 2 + 10 * f ^ 2 * g ^ 4 + g ^ 6))
      (f * (f ^ 2 + g ^ 2) * (-f ^ 4 + 18 * f ^ 2 * g ^ 2 - g ^ 4)) := by
  unfold Solves
  ring

/-- **§§ 32–33, p. 58**: `f = 3`, `g = 1` give `800, 9312, 6176, 2400`, which are `32` times
`25, 291, 193, 75`; `f = 2`, `g = 1` give `275, 928, 626, 550`, whose conjugate by § 29 is
`2379, 27, −577, −729`, printed `2379, 27, 729, 577`. -/
@[euler "E716, 58"]
theorem sections_32_33 :
    ((1 : ℤ) * (3 ^ 2 + 1) * (-3 ^ 4 + 18 * 3 ^ 2 - 1), 2 * 3 * (3 ^ 6 + 10 * 3 ^ 4 + 3 ^ 2 + 4),
      2 * (4 * 3 ^ 6 + 3 ^ 4 + 10 * 3 ^ 2 + 1), 3 * (3 ^ 2 + 1) * (-3 ^ 4 + 18 * 3 ^ 2 - 1)) =
      (32 * 25, 32 * 291, 32 * 193, 32 * 75) ∧
    ((1 : ℤ) * (2 ^ 2 + 1) * (-2 ^ 4 + 18 * 2 ^ 2 - 1), 2 * 2 * (2 ^ 6 + 10 * 2 ^ 4 + 2 ^ 2 + 4),
      2 * (4 * 2 ^ 6 + 2 ^ 4 + 10 * 2 ^ 2 + 1), 2 * (2 ^ 2 + 1) * (-2 ^ 4 + 18 * 2 ^ 2 - 1)) =
      (275, 928, 626, 550) ∧
    Solves (1 : ℤ) 1 2379 27 (-577) (-729) ∧ Solves (1 : ℤ) 1 2379 27 729 577 := by
  unfold Solves
  norm_num

/-- **§ 34, pp. 58–59**: with `p = 1 + αz` and `q = 1 + βz`, `p³ − q` and `q³ − p` are `z` times
`3α − β + 3ααz + α³zz` and `3β − α + 3ββz + β³zz`. -/
@[euler "E716, 59"]
theorem section_34 {R : Type*} [CommRing R] (α β z : R) :
    (1 + α * z) ^ 3 - (1 + β * z) = z * (3 * α - β + 3 * α ^ 2 * z + α ^ 3 * z ^ 2) ∧
    (1 + β * z) ^ 3 - (1 + α * z) = z * (3 * β - α + 3 * β ^ 2 * z + β ^ 3 * z ^ 2) :=
  ⟨by ring, by ring⟩

/-- **§ 35, p. 59**: `3α − β = ff` and `3β − α = gg` give `α = (3ff + gg)/8`, `β = (ff + 3gg)/8`,
and `ααgg − ββff = (β − α)³`, where the print has the exponent `2`. -/
@[euler "E716, 59"]
theorem section_35 {α β f g : ℚ} (hf : 3 * α - β = f ^ 2) (hg : 3 * β - α = g ^ 2) :
    α = (3 * f ^ 2 + g ^ 2) / 8 ∧ β = (f ^ 2 + 3 * g ^ 2) / 8 ∧
    α ^ 2 * g ^ 2 - β ^ 2 * f ^ 2 = (β - α) ^ 3 := by
  refine ⟨by linear_combination (3 * hf + hg) / 8, by linear_combination (hf + 3 * hg) / 8, ?_⟩
  rw [← hf, ← hg]
  ring

/-- **§ 38, p. 61**: when `α : β = (3ff + gg) : (3gg + ff)`, with
`Δ = (α + β)(αα − 3αβ + ββ)`, the numbers `a = fΔ`, `b = g(β³ − 5αββ + 4ααβ − 2α³)`, `c = gΔ`,
`d = f(α³ − 5ααβ + 4αββ − 2β³)` solve `ab(aa + bb) = cd(cc + dd)`; and
`b = g(Δ − 3α(α − β)²)`, `d = f(Δ − 3β(α − β)²)`. -/
@[euler "E716, 61"]
theorem section_38 {R : Type*} [CommRing R] {α β f g : R}
    (h : α * (3 * g ^ 2 + f ^ 2) = β * (3 * f ^ 2 + g ^ 2)) :
    let Δ := (α + β) * (α ^ 2 - 3 * α * β + β ^ 2)
    Solves 1 1 (f * Δ) (g * (β ^ 3 - 5 * α * β ^ 2 + 4 * α ^ 2 * β - 2 * α ^ 3)) (g * Δ)
        (f * (α ^ 3 - 5 * α ^ 2 * β + 4 * α * β ^ 2 - 2 * β ^ 3)) ∧
      β ^ 3 - 5 * α * β ^ 2 + 4 * α ^ 2 * β - 2 * α ^ 3 = Δ - 3 * α * (α - β) ^ 2 ∧
      α ^ 3 - 5 * α ^ 2 * β + 4 * α * β ^ 2 - 2 * β ^ 3 = Δ - 3 * β * (α - β) ^ 2 := by
  intro Δ
  refine ⟨?_, by ring, by ring⟩
  unfold Solves
  simp only [Δ]
  linear_combination (-3 * f * g * (α - β) ^ 2 * (α + β) * (α ^ 2 + β ^ 2) *
    (α ^ 2 - 3 * α * β + β ^ 2) *
    (α ^ 4 - 4 * α ^ 3 * β + 8 * α ^ 2 * β ^ 2 - 4 * α * β ^ 3 + β ^ 4)) * h

/-- **§§ 39–40, p. 61**: `f = 3`, `g = 1`, `α = 7`, `β = 3` give `Δ = −50` and, up to the sign,
`150, 386, 50, 582`, that is `2` times `75, 193, 25, 291`; `f = 2`, `g = 1`, `α = 13`, `β = 7` give
`Δ = −1100` and `2200, 2504, 1100, 3712`, `4` times `550, 626, 275, 928`, the solution of § 33. -/
@[euler "E716, 61"]
theorem sections_39_40 :
    (7 + 3) * (7 ^ 2 - 3 * 7 * 3 + 3 ^ 2) = (-50 : ℤ) ∧
    (3 ^ 3 - 5 * 7 * 3 ^ 2 + 4 * 7 ^ 2 * 3 - 2 * 7 ^ 3 : ℤ) = -386 ∧
    3 * (7 ^ 3 - 5 * 7 ^ 2 * 3 + 4 * 7 * 3 ^ 2 - 2 * 3 ^ 3 : ℤ) = -582 ∧
    Solves (1 : ℤ) 1 75 193 25 291 ∧
    (13 + 7) * (13 ^ 2 - 3 * 13 * 7 + 7 ^ 2) = (-1100 : ℤ) ∧
    (7 ^ 3 - 5 * 13 * 7 ^ 2 + 4 * 13 ^ 2 * 7 - 2 * 13 ^ 3 : ℤ) = -2504 ∧
    2 * (13 ^ 3 - 5 * 13 ^ 2 * 7 + 4 * 13 * 7 ^ 2 - 2 * 7 ^ 3 : ℤ) = -3712 ∧
    Solves (1 : ℤ) 1 550 626 275 928 := by
  unfold Solves
  norm_num

/-- **The problem of §§ 41–42, p. 62**, with the value of `x/y` put right: if
`4(f − g)(ff − gg − h + k)·x = ((f − g)⁴ − 2(h + k)(f − g)² + (h − k)²)·y`, then both
`xx + 2fxy + hyy` and `xx + 2gxy + kyy`, times `(2(f − g))²`, are squares, of `2(f − g)P` and
`2(f − g)Q` with `P − Q = (f − g)y`. The print has `(f − g)⁴ − 2(h + k)[(f − g)² + (h − k)²]`. -/
@[euler "E716, 62"]
theorem section_42 {R : Type*} [CommRing R] {f g h k x y : R}
    (hx : 4 * (f - g) * (f ^ 2 - g ^ 2 - h + k) * x =
      ((f - g) ^ 4 - 2 * (h + k) * (f - g) ^ 2 + (h - k) ^ 2) * y) :
    (2 * (f - g)) ^ 2 * (x ^ 2 + 2 * f * x * y + h * y ^ 2) =
        ((f - g) ^ 2 * y + 2 * (f - g) * x + (h - k) * y) ^ 2 ∧
    (2 * (f - g)) ^ 2 * (x ^ 2 + 2 * g * x * y + k * y ^ 2) =
        (-(f - g) ^ 2 * y + 2 * (f - g) * x + (h - k) * y) ^ 2 := by
  constructor
  · linear_combination y * hx
  · linear_combination y * hx

/-- **§ 45, p. 63**: with `p = nn(q + 1) − 1`, both `p³ − q` and `q³ − p` have the factor `q + 1`,
and the quotients are `n⁶qq + n⁴(2nn − 3)q + (nn − 1)³` and `qq − q + 1 − nn`. -/
@[euler "E716, 63"]
theorem section_45 {R : Type*} [CommRing R] (n q : R) :
    (n ^ 2 * (q + 1) - 1) ^ 3 - q =
        (q + 1) * (n ^ 6 * q ^ 2 + n ^ 4 * (2 * n ^ 2 - 3) * q + (n ^ 2 - 1) ^ 3) ∧
    q ^ 3 - (n ^ 2 * (q + 1) - 1) = (q + 1) * (q ^ 2 - q + 1 - n ^ 2) :=
  ⟨by ring, by ring⟩

end Euler.E716
