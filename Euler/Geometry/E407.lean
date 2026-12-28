/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Root
import Euler.Attr

@[expose] public section

/-!
# Euler, E407: numbers disposed in a square, or orthogonal matrices (pp. 75–106)

Leonhard Euler, « Problema algebraicum ob affectiones prorsus singulares memorabile », Novi
commentarii academiae scientiarum Petropolitanae 15 (1770, publ. 1771), pp. 75–106.

**What the pages state.** P. 76: nine numbers that satisfy the six conditions on the columns
satisfy the six on the rows; p. 96: the same for `16`, `25` or more numbers. P. 101: a solution in
rational numbers for nine, and « the simplest numbers, all unequal », with the denominator `57`.
P. 102: a solution for sixteen, in eight arbitrary numbers. Pp. 105–106: sixteen numbers of which
the diagonals too have the same sum of squares.

**What this file proves.** The theorem, for any number of columns (`page_76`); the two solutions
(`page_101`, `page_102`); that no denominator below `57` gives nine unequal numbers (`simplest`),
which is what the page says; the examples of pp. 101–106 (`square_57`, `square_63`, `square_71`,
`square_99`, `square_103`, `square_106`, `last_square`), with the misprints put right.

**Limits.** That the solution for sixteen numbers contains all the others (p. 103), which Euler
finds hard to doubt, is not proved.
-/

namespace Euler.E407

open Matrix

/-- **§ II, p. 76**: the conditions on the columns give those on the rows. -/
@[euler "E407, 76"]
theorem page_76 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ j k, ∑ i, M i j * M i k = if j = k then 1 else 0) (j k : Fin n) :
    ∑ i, M j i * M k i = if j = k then 1 else 0 := by
  have h1 : Mᵀ * M = 1 := by
    ext a b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h a b
  have h2 : (M * Mᵀ) j k = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
    rw [mul_eq_one_comm.1 h1]
  simpa [Matrix.mul_apply, Matrix.one_apply] using h2

/-- **§ XXXIII, p. 101**: the nine numbers, multiplied by `u`. -/
def nine (p q r s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2, 2 * q * r + 2 * p * s, 2 * q * s - 2 * p * r;
    2 * q * r - 2 * p * s, p ^ 2 - q ^ 2 + r ^ 2 - s ^ 2, 2 * p * q + 2 * r * s;
    2 * q * s + 2 * p * r, 2 * r * s - 2 * p * q, p ^ 2 - q ^ 2 - r ^ 2 + s ^ 2]

/-- **§ XXXIII, p. 101**: they satisfy the twelve conditions. -/
@[euler "E407, 101"]
theorem page_101 (p q r s : ℤ) :
    nine p q r s * (nine p q r s)ᵀ = ((p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) ^ 2) • 1 ∧
    (nine p q r s)ᵀ * nine p q r s = ((p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) ^ 2) • 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nine, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- **§ XXXIV, p. 102**: the sixteen numbers. -/
def sixteen (a b c d p q r s : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a * p + b * q + c * r + d * s, a * q - b * p + c * s - d * r,
      a * r - b * s - c * p + d * q, a * s + b * r - c * q - d * p;
    a * q - b * p - c * s + d * r, -a * p - b * q + c * r + d * s,
      -a * s - b * r - c * q - d * p, a * r - b * s + c * p - d * q;
    a * r + b * s - c * p - d * q, a * s - b * r - c * q + d * p,
      -a * p + b * q - c * r + d * s, -a * q - b * p - c * s - d * r;
    a * s - b * r + c * q - d * p, -a * r - b * s - c * p - d * q,
      a * q + b * p - c * s - d * r, -a * p + b * q + c * r - d * s]

/-- **§ XXXIV, p. 102**: they satisfy the conditions, with the sum
`(aa + bb + cc + dd)(pp + qq + rr + ss)` for the squares. -/
@[euler "E407, 102"]
theorem page_102 (a b c d p q r s : ℤ) :
    sixteen a b c d p q r s * (sixteen a b c d p q r s)ᵀ =
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) • 1 ∧
    (sixteen a b c d p q r s)ᵀ * sixteen a b c d p q r s =
      ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) • 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sixteen, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- A square whose columns and rows satisfy the conditions, with the sum `N` for the squares. -/
abbrev Good {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (N : ℤ) : Prop :=
  M * Mᵀ = N • 1 ∧ Mᵀ * M = N • 1

/-- **p. 101**: the denominator `57`; the page prints `−28` for `+28`. -/
@[euler "E407, 101"]
theorem square_57 : nine 6 4 2 1 = !![47, 28, -16; 4, 23, 52; 32, -44, 17] ∧
    Good !![47, 28, -16; 4, 23, 52; 32, -44, 17] (57 ^ 2) ∧
    ¬ Good !![47, -28, -16; 4, 23, 52; 32, -44, 17] (57 ^ 2) := by decide +kernel

/-- **p. 101**: the denominator `63`. -/
@[euler "E407, 101"]
theorem square_63 : nine 7 3 2 1 = !![53, 26, -22; -2, 43, 46; 34, -38, 37] ∧
    Good !![53, 26, -22; -2, 43, 46; 34, -38, 37] (63 ^ 2) := by decide +kernel

/-- **p. 102**: the denominator `71`; the page prints `53` for `51`. -/
@[euler "E407, 102"]
theorem square_71 : Good !![51, -42, 26; -18, 19, 66; 46, 54, -3] (71 ^ 2) ∧
    ¬ Good !![53, -42, 26; -18, 19, 66; 46, 54, -3] (71 ^ 2) := by decide +kernel

/-- **p. 102**: the denominator `99`. -/
@[euler "E407, 102"]
theorem square_99 : Good !![86, 38, -31; -14, 79, 58; 47, -46, 74] (99 ^ 2) := by
  decide +kernel

/-- **§ XXXV, p. 103**: sixteen unequal numbers. -/
@[euler "E407, 103"]
theorem square_103 :
    Good !![37, 4, 1, 12; -6, 33, -18, 9; 11, 8, -7, -36; -2, 19, 34, -3] 1530 := by
  decide +kernel

/-- **p. 104**: the two diagonals have the same sum of squares too. -/
abbrev Diagonal (M : Matrix (Fin 4) (Fin 4) ℤ) (N : ℤ) : Prop :=
  M 0 0 ^ 2 + M 1 1 ^ 2 + M 2 2 ^ 2 + M 3 3 ^ 2 = N ∧
    M 0 3 ^ 2 + M 1 2 ^ 2 + M 2 1 ^ 2 + M 3 0 ^ 2 = N

/-- **p. 106**: the first square with the diagonals; the page prints `+11` for `−11`. -/
@[euler "E407, 106"]
theorem square_106 :
    Good !![73, -85, 65, -11; -53, 31, 107, 41; -89, -67, 1, -67; -29, -65, -35, 103] 16900 ∧
    Diagonal !![73, -85, 65, -11; -53, 31, 107, 41; -89, -67, 1, -67; -29, -65, -35, 103]
      16900 := by decide +kernel

/-- **p. 106**: the second square, with the numbers at the corners and in the middle. -/
@[euler "E407, 106"]
theorem last_square :
    Good !![68, -29, 41, -37; -17, 31, 79, 32; 59, 28, -23, 61; -11, -77, 8, 49] 8515 ∧
    Diagonal !![68, -29, 41, -37; -17, 31, 79, 32; 59, 28, -23, 61; -11, -77, 8, 49] 8515 ∧
    68 ^ 2 + 37 ^ 2 + 11 ^ 2 + 49 ^ 2 = 8515 ∧ 31 ^ 2 + 79 ^ 2 + 28 ^ 2 + 23 ^ 2 = 8515 := by
  decide +kernel

/-- The roots `(a, b, c)` of `aa + bb + cc = NN`. -/
def roots (N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (N + 1)).flatMap fun a ↦ (List.range (N + 1)).flatMap fun b ↦
    bif Nat.ble (a * a + b * b) (N * N) && isSq (N * N - a * a - b * b)
    then force (root (N * N - a * a - b * b)) fun c ↦ [(a, b, c)] else []

theorem mem_roots {N a b c : ℕ} (hN : N < 57) (h : a * a + b * b + c * c = N * N) :
    (a, b, c) ∈ roots N := by
  have hc : N * N - a * a - b * b = c * c := by omega
  simp only [roots, List.mem_flatMap, List.mem_range]
  refine ⟨a, by nlinarith, b, by nlinarith, ?_⟩
  have h1 : Nat.ble (a * a + b * b) (N * N) = true := by rw [Nat.ble_eq]; omega
  have h2 : c < 1024 := by nlinarith
  rw [hc, root_eq h2, h1, isSq_sq (by omega), Bool.true_and, Bool.cond_true, force_eq]
  exact List.mem_singleton.2 rfl

/-- Two rows, taken without their signs, whose products can vanish together. -/
def ortho (u v : ℕ × ℕ × ℕ) : Bool :=
  Nat.beq (u.1 * v.1) (u.2.1 * v.2.1 + u.2.2 * v.2.2) ||
    Nat.beq (u.2.1 * v.2.1) (u.1 * v.1 + u.2.2 * v.2.2) ||
    Nat.beq (u.2.2 * v.2.2) (u.1 * v.1 + u.2.1 * v.2.1)

/-- The third row, from the first two. -/
def third (N : ℕ) (u v : ℕ × ℕ × ℕ) : List ℕ :=
  [root (N * N - u.1 * u.1 - v.1 * v.1), root (N * N - u.2.1 * u.2.1 - v.2.1 * v.2.1),
    root (N * N - u.2.2 * u.2.2 - v.2.2 * v.2.2)]

/-- The search. -/
theorem search : ((List.range 57).all fun N ↦ (roots N).all fun u ↦ (roots N).all fun v ↦
    !ortho u v || !decide ([u.1, u.2.1, u.2.2, v.1, v.2.1, v.2.2] ++ third N u v).Nodup) =
      true := by
  decide +kernel

/-- **§ XXXIII, p. 101**: with a common denominator below `57`, the nine numbers, taken without
their signs, are not all unequal. -/
@[euler "E407, 101"]
theorem simplest {N : ℕ} (hN : N < 57) {a b c d e f g h i : ℤ}
    (h1 : a ^ 2 + b ^ 2 + c ^ 2 = N ^ 2) (h2 : d ^ 2 + e ^ 2 + f ^ 2 = N ^ 2)
    (h3 : a * d + b * e + c * f = 0) (h4 : a ^ 2 + d ^ 2 + g ^ 2 = N ^ 2)
    (h5 : b ^ 2 + e ^ 2 + h ^ 2 = N ^ 2) (h6 : c ^ 2 + f ^ 2 + i ^ 2 = N ^ 2) :
    ¬ [a.natAbs, b.natAbs, c.natAbs, d.natAbs, e.natAbs, f.natAbs, g.natAbs, h.natAbs,
      i.natAbs].Nodup := by
  have nat {x y z : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = N ^ 2) :
      x.natAbs * x.natAbs + y.natAbs * y.natAbs + z.natAbs * z.natAbs = N * N := by
    zify
    simp only [abs_mul_abs_self]
    linarith
  have s := search
  simp only [List.all_eq_true, List.mem_range] at s
  have key := s N hN _ (mem_roots hN (nat h1)) _ (mem_roots hN (nat h2))
  have ho : ortho (a.natAbs, b.natAbs, c.natAbs) (d.natAbs, e.natAbs, f.natAbs) = true := by
    simp only [ortho, Bool.or_eq_true, Nat.beq_eq, ← Int.natAbs_mul]
    omega
  have t {x y z : ℤ} (h : x ^ 2 + y ^ 2 + z ^ 2 = N ^ 2) :
      root (N * N - x.natAbs * x.natAbs - y.natAbs * y.natAbs) = z.natAbs := by
    have := nat h
    have hz : z.natAbs < 1024 := by nlinarith
    rw [show N * N - x.natAbs * x.natAbs - y.natAbs * y.natAbs = z.natAbs * z.natAbs by omega,
      root_eq hz]
  simp only [ho, third, t h4, t h5, t h6, Bool.not_true, Bool.false_or, Bool.not_eq_true',
    decide_eq_false_iff_not, List.cons_append, List.nil_append] at key
  exact key

end Euler.E407
