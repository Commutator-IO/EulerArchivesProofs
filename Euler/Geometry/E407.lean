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

**All the others.** The solution for sixteen numbers contains all the others, in the form that is
true (p. 103): every square of sixteen whole numbers with the conditions and a negative determinant
is the square of p. 102 for eight whole numbers, up to a common factor (`page_103`); one with a
positive determinant becomes so once the signs of its second column are changed (`page_103_flip`),
and is never so as it stands (`not_all`), since the square of p. 102 has the determinant
`−(aa + bb + cc + dd)²(pp + qq + rr + ss)²` (`det_sixteen`). So the example of p. 103 is not itself
of the form of p. 102: it is the square for `5, 5, 1, 0` and `4, 3, 2, 1` with the second column's
signs changed (`square_103_sixteen`). The proof reads `a, b, c, d` and `p, q, r, s` back from the
square as a matrix `quat M` of rank one, using the minors of order two (Cauchy–Binet and the pairing
of complementary minors). With whole numbers the common factor cannot always be dropped, but it can
always be taken `1/4`: four times a square of sixteen whole numbers with the conditions and a
negative determinant is the square of p. 102 for eight whole numbers (`page_103_four`; with a
positive determinant, after the signs of the second column are changed, `page_103_flip_four`). More
exactly, `m` times such a square is of the form of p. 102 with whole numbers exactly when `4`
divides the sixteen numbers `m • quat M` (`page_103_mul`, and `page_103_int` for `m = 1`), since
`quat` of the square of p. 102 is `4` times the products `ap, aq, …, ds` (`quat_sixteen`) and a
matrix of whole numbers of rank one is a column times a row of whole numbers (`rank_one_int`). The
factors `1/2` and `1/4` are needed already for `N = 1`: the two first rows of the unit square
exchanged are the half of the square for `1, 1, 0, 0` and `−1, 1, 0, 0`, and not that of any whole
numbers (`not_page_103_two`); the square `−1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0` is the
quarter of the square for `1, 1, 1, 1` and `−1, −1, −1, −1`, and neither it nor its double is of the
form of p. 102 for whole numbers (`not_page_103`).

**Limits.** The claim of p. 103 holds only up to the signs of one column. With whole numbers
`a, …, s` the common factor is `1`, `1/2` or `1/4` (then `(aa + bb + cc + dd)(pp + qq + rr + ss)` is
`N`, `4N` or `16N`, by `page_102`), and which one is decided by the divisibility of `quat M` by `4`;
the file does not describe further which squares need which factor (a count of all squares with
`N ≤ 6` suggests that for even `N` the factor `1/2` always suffices, but this is not proved). The
question of p. 104, whether such solutions exist for `25`, `36` or more numbers, is not taken up.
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

/-- The pairs of indices `01, 02, 03, 12, 13, 23`. -/
def pairs : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The `2 × 2` minors of a square of sixteen numbers. -/
def minors {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun u v ↦ M (pairs u).1 (pairs v).1 * M (pairs u).2 (pairs v).2 -
    M (pairs u).1 (pairs v).2 * M (pairs u).2 (pairs v).1

theorem minors_apply {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (u v : Fin 6) :
    minors M u v = M (pairs u).1 (pairs v).1 * M (pairs u).2 (pairs v).2 -
      M (pairs u).1 (pairs v).2 * M (pairs u).2 (pairs v).1 := rfl

/-- The pairing of the minors with their complements. -/
def hodge : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0;
    0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0]

/-- The minors of a product (Cauchy–Binet). -/
theorem minors_mul (M P : Matrix (Fin 4) (Fin 4) ℚ) : minors (M * P) = minors M * minors P := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [minors, pairs, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem minors_transpose (M : Matrix (Fin 4) (Fin 4) ℚ) : minors Mᵀ = (minors M)ᵀ := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [minors, pairs] <;> ring

theorem minors_smul_one (N : ℚ) : minors (N • 1 : Matrix (Fin 4) (Fin 4) ℚ) = N ^ 2 • 1 := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [minors, pairs, Matrix.one_apply] <;> ring

/-- The determinant of a square of sixteen numbers. -/
theorem det_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : M.det =
    M 0 0 * M 1 1 * M 2 2 * M 3 3 - M 0 0 * M 1 1 * M 2 3 * M 3 2 - M 0 0 * M 1 2 * M 2 1 * M 3 3
      + M 0 0 * M 1 2 * M 2 3 * M 3 1 + M 0 0 * M 1 3 * M 2 1 * M 3 2
      - M 0 0 * M 1 3 * M 2 2 * M 3 1 - M 0 1 * M 1 0 * M 2 2 * M 3 3
      + M 0 1 * M 1 0 * M 2 3 * M 3 2 + M 0 1 * M 1 2 * M 2 0 * M 3 3
      - M 0 1 * M 1 2 * M 2 3 * M 3 0 - M 0 1 * M 1 3 * M 2 0 * M 3 2
      + M 0 1 * M 1 3 * M 2 2 * M 3 0 + M 0 2 * M 1 0 * M 2 1 * M 3 3
      - M 0 2 * M 1 0 * M 2 3 * M 3 1 - M 0 2 * M 1 1 * M 2 0 * M 3 3
      + M 0 2 * M 1 1 * M 2 3 * M 3 0 + M 0 2 * M 1 3 * M 2 0 * M 3 1
      - M 0 2 * M 1 3 * M 2 1 * M 3 0 - M 0 3 * M 1 0 * M 2 1 * M 3 2
      + M 0 3 * M 1 0 * M 2 2 * M 3 1 + M 0 3 * M 1 1 * M 2 0 * M 3 2
      - M 0 3 * M 1 1 * M 2 2 * M 3 0 - M 0 3 * M 1 2 * M 2 0 * M 3 1
      + M 0 3 * M 1 2 * M 2 1 * M 3 0 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- The minors paired with their complements give the determinant. -/
theorem minors_hodge (M : Matrix (Fin 4) (Fin 4) ℚ) :
    (minors M)ᵀ * hodge * minors M = M.det • hodge := by
  rw [det_four]
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [minors, pairs, hodge, Matrix.mul_apply, Fin.sum_univ_succ, Function.swap] <;> ring
/-- The sixteen products `ap, aq, …, ds` read back from a square (times `4` and a factor): the
square `spread (vecMulVec ![a, b, c, d] ![p, q, r, s])` gives
`4 (aa + bb + cc + dd)(pp + qq + rr + ss) • vecMulVec ![a, b, c, d] ![p, q, r, s]`. -/
def quat {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  !![
    M 0 0 - M 1 1 - M 2 2 - M 3 3, M 0 1 + M 1 0 - M 2 3 + M 3 2,
    M 0 2 + M 1 3 + M 2 0 - M 3 1, M 0 3 - M 1 2 + M 2 1 + M 3 0;
    -M 0 1 - M 1 0 - M 2 3 + M 3 2, M 0 0 - M 1 1 + M 2 2 + M 3 3,
    M 0 3 - M 1 2 - M 2 1 - M 3 0, -M 0 2 - M 1 3 + M 2 0 - M 3 1;
    -M 0 2 + M 1 3 - M 2 0 - M 3 1, -M 0 3 - M 1 2 - M 2 1 + M 3 0,
    M 0 0 + M 1 1 - M 2 2 + M 3 3, M 0 1 - M 1 0 - M 2 3 - M 3 2;
    -M 0 3 - M 1 2 + M 2 1 - M 3 0, M 0 2 - M 1 3 - M 2 0 - M 3 1,
    -M 0 1 + M 1 0 - M 2 3 - M 3 2, M 0 0 + M 1 1 + M 2 2 - M 3 3]

/-- The square of p. 102, as a linear function of the products `ap, aq, …, ds`. -/
def spread {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  !![
    X 0 0 + X 1 1 + X 2 2 + X 3 3, X 0 1 - X 1 0 + X 2 3 - X 3 2,
    X 0 2 - X 1 3 - X 2 0 + X 3 1, X 0 3 + X 1 2 - X 2 1 - X 3 0;
    X 0 1 - X 1 0 - X 2 3 + X 3 2, -X 0 0 - X 1 1 + X 2 2 + X 3 3,
    -X 0 3 - X 1 2 - X 2 1 - X 3 0, X 0 2 - X 1 3 + X 2 0 - X 3 1;
    X 0 2 + X 1 3 - X 2 0 - X 3 1, X 0 3 - X 1 2 - X 2 1 + X 3 0,
    -X 0 0 + X 1 1 - X 2 2 + X 3 3, -X 0 1 - X 1 0 - X 2 3 - X 3 2;
    X 0 3 - X 1 2 + X 2 1 - X 3 0, -X 0 2 - X 1 3 - X 2 0 - X 3 1,
    X 0 1 + X 1 0 - X 2 3 - X 3 2, -X 0 0 + X 1 1 + X 2 2 - X 3 3]

/-- The square is read back from `quat`. -/
theorem spread_quat (M : Matrix (Fin 4) (Fin 4) ℚ) : spread (quat M) = (4 : ℚ) • M := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [spread, quat] <;> ring

theorem spread_smul (c : ℚ) (X : Matrix (Fin 4) (Fin 4) ℚ) : spread (c • X) = c • spread X := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [spread] <;> ring

/-- The square of p. 102 is `spread` of the products `ap, aq, …, ds`. -/
theorem sixteen_eq (a b c d p q r s : ℤ) :
    (sixteen a b c d p q r s).map (Int.cast : ℤ → ℚ) =
      spread (vecMulVec ![(a : ℚ), b, c, d] ![(p : ℚ), q, r, s]) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [sixteen, spread, vecMulVec]

/-- The products of the two quaternions: the `2 × 2` minors of `quat M` vanish. -/
theorem quat_minor {M : Matrix (Fin 4) (Fin 4) ℚ} {N : ℚ}
    (o : ∀ i j, ∑ k, M i k * M j k = if i = j then N else 0)
    (t : ∀ i j, ∑ k, M k i * M k j = if i = j then N else 0)
    (hh : ∀ u v, (hodge * minors M + minors M * hodge) u v = 0) :
    ∀ i k j l, i < k → j < l → quat M i j * quat M k l = quat M i l * quat M k j := by
  intro i k j l
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> intro h1 h2 <;>
    try first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · linear_combination (norm := skip) -(o 2 2 - o 0 0) - (o 3 3 - o 0 0) + (t 0 0 - o 0 0) + (t 1
        1 - o 0 0) - 2 * hh 0 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 3 + o 1 2 + t 0 3 + t 1 2 - hh 0 1 + hh 0 4 + hh 1 0 -
        hh 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 2 + o 1 3 - t 0 2 + t 1 3 - hh 0 2 - hh 0 3 + hh 2 0 -
        hh 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 2 - o 1 3 - t 0 2 + t 1 3 - hh 0 2 - hh 0 3 - hh 2 0 +
        hh 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 3 + o 1 2 - t 0 3 - t 1 2 + hh 0 1 - hh 0 4 + hh 1 0 -
        hh 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -(o 1 1 - o 0 0) + (t 0 0 - o 0 0) + (t 1 1 - o 0 0) - 2 *
        hh 0 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 3 + o 1 2 - t 0 3 + t 1 2 + hh 0 1 + hh 0 4 - hh 1 0 -
        hh 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -(o 1 1 - o 0 0) - (o 3 3 - o 0 0) + (t 0 0 - o 0 0) + (t 2
        2 - o 0 0) + 2 * hh 1 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 1 + o 2 3 + t 0 1 + t 2 3 - hh 1 2 - hh 1 3 + hh 2 1 +
        hh 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 1 - o 2 3 + t 0 1 + t 2 3 - hh 1 2 - hh 1 3 - hh 2 1 -
        hh 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) (o 2 2 - o 0 0) - (t 0 0 - o 0 0) - (t 2 2 - o 0 0) + 2 * hh
        1 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 3 - o 1 2 - t 0 3 + t 1 2 - hh 0 1 - hh 0 4 - hh 1 0 -
        hh 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 2 + o 1 3 + t 0 2 + t 1 3 + hh 0 2 - hh 0 3 - hh 2 0 -
        hh 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 1 + o 2 3 - t 0 1 + t 2 3 + hh 1 2 - hh 1 3 - hh 2 1 +
        hh 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) (o 3 3 - o 0 0) - (t 1 1 - o 0 0) - (t 2 2 - o 0 0) - 2 * hh
        2 3
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) (o 1 1 - o 0 0) + (o 2 2 - o 0 0) - (t 1 1 - o 0 0) - (t 2 2
        - o 0 0) - 2 * hh 2 2
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 1 + o 2 3 + t 0 1 - t 2 3 + hh 1 2 - hh 1 3 + hh 2 1 -
        hh 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 2 - o 1 3 + t 0 2 + t 1 3 - hh 0 2 + hh 0 3 - hh 2 0 -
        hh 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 2 - o 1 3 + t 0 2 + t 1 3 + hh 0 2 - hh 0 3 + hh 2 0 +
        hh 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 1 - o 2 3 - t 0 1 + t 2 3 + hh 1 2 - hh 1 3 + hh 2 1 -
        hh 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) (o 1 1 - o 0 0) + (o 2 2 - o 0 0) - (t 1 1 - o 0 0) - (t 2 2
        - o 0 0) + 2 * hh 2 2
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) (o 3 3 - o 0 0) - (t 1 1 - o 0 0) - (t 2 2 - o 0 0) + 2 * hh
        2 3
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 1 - o 2 3 + t 0 1 - t 2 3 + hh 1 2 - hh 1 3 - hh 2 1 +
        hh 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 2 + o 1 3 + t 0 2 + t 1 3 - hh 0 2 + hh 0 3 + hh 2 0 +
        hh 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 3 + o 1 2 + t 0 3 - t 1 2 - hh 0 1 - hh 0 4 - hh 1 0 -
        hh 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) (o 2 2 - o 0 0) - (t 0 0 - o 0 0) - (t 2 2 - o 0 0) - 2 * hh
        1 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 1 + o 2 3 - t 0 1 - t 2 3 - hh 1 2 - hh 1 3 - hh 2 1 -
        hh 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 1 - o 2 3 - t 0 1 - t 2 3 - hh 1 2 - hh 1 3 + hh 2 1 +
        hh 2 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -(o 1 1 - o 0 0) - (o 3 3 - o 0 0) + (t 0 0 - o 0 0) + (t 2
        2 - o 0 0) - 2 * hh 1 4
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 3 - o 1 2 + t 0 3 - t 1 2 + hh 0 1 + hh 0 4 - hh 1 0 -
        hh 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -(o 1 1 - o 0 0) + (t 0 0 - o 0 0) + (t 1 1 - o 0 0) + 2 *
        hh 0 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 3 - o 1 2 + t 0 3 + t 1 2 + hh 0 1 - hh 0 4 + hh 1 0 -
        hh 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -o 0 2 - o 1 3 - t 0 2 + t 1 3 + hh 0 2 + hh 0 3 + hh 2 0 -
        hh 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 2 + o 1 3 - t 0 2 + t 1 3 + hh 0 2 + hh 0 3 - hh 2 0 +
        hh 2 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) o 0 3 - o 1 2 - t 0 3 - t 1 2 - hh 0 1 + hh 0 4 + hh 1 0 -
        hh 1 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring
  · linear_combination (norm := skip) -(o 2 2 - o 0 0) - (o 3 3 - o 0 0) + (t 0 0 - o 0 0) + (t 1
        1 - o 0 0) + 2 * hh 0 5
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [quat, minors_apply, pairs, hodge]
    ring

/-- The conditions on the rows give those on the columns. -/
theorem transpose_mul_self {M : Matrix (Fin 4) (Fin 4) ℚ} {N : ℚ} (hN : N ≠ 0)
    (h : M * Mᵀ = N • 1) : Mᵀ * M = N • 1 := by
  have h1 : (N⁻¹ • M) * Mᵀ = 1 := by
    rw [smul_mul_assoc, h, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have h2 := mul_eq_one_comm.1 h1
  rw [Matrix.mul_smul] at h2
  rw [← h2, smul_smul, mul_inv_cancel₀ hN, one_smul]

/-- A square of the sign of p. 102 gives a matrix `quat M` of rank one. -/
theorem quat_rank_one {M : Matrix (Fin 4) (Fin 4) ℚ} {N : ℚ} (hN : N ≠ 0)
    (h : M * Mᵀ = N • 1) (hd : M.det = -N ^ 2) (i j k l : Fin 4) :
    quat M i j * quat M k l = quat M i l * quat M k j := by
  have hT := transpose_mul_self hN h
  have o : ∀ i j, ∑ k, M i k * M j k = if i = j then N else 0 := by
    intro i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) j
  have t : ∀ i j, ∑ k, M k i * M k j = if i = j then N else 0 := by
    intro i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hT i) j
  have hW : minors M * (minors M)ᵀ = N ^ 2 • 1 := by
    rw [← minors_transpose, ← minors_mul, h, minors_smul_one]
  have key : (N ^ 2) • (hodge * minors M) = (N ^ 2) • -(minors M * hodge) := by
    calc (N ^ 2) • (hodge * minors M) = minors M * ((minors M)ᵀ * hodge * minors M) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, smul_mul_assoc, smul_mul_assoc,
            Matrix.one_mul]
      _ = _ := by rw [minors_hodge, hd, Matrix.mul_smul, neg_smul, smul_neg]
  have hh : ∀ u v, (hodge * minors M + minors M * hodge) u v = 0 := by
    intro u v
    rw [smul_right_injective _ (pow_ne_zero 2 hN) key, neg_add_cancel]
    rfl
  have m := quat_minor o t hh
  rcases lt_trichotomy i k with hik | rfl | hik
  · rcases lt_trichotomy j l with hjl | rfl | hjl
    · exact m i k j l hik hjl
    · ring
    · exact (m i k l j hik hjl).symm
  · ring
  · rcases lt_trichotomy j l with hjl | rfl | hjl
    · linear_combination -m k i j l hik hjl
    · ring
    · linear_combination m k i l j hik hjl

/-- A square of the sign of p. 102, with rational numbers, is of the form of p. 102. -/
theorem of_det_neg {M : Matrix (Fin 4) (Fin 4) ℚ} {N : ℚ} (hN : N ≠ 0)
    (h : M * Mᵀ = N • 1) (hd : M.det = -N ^ 2) :
    ∃ x y : Fin 4 → ℚ, ∃ t : ℚ, M = t • spread (vecMulVec x y) := by
  have r := quat_rank_one hN h hd
  obtain ⟨i0, j0, h0⟩ : ∃ i j, quat M i j ≠ 0 := by
    by_contra hc
    push Not at hc
    have h4 := spread_quat M
    have hq : spread (quat M) = 0 := by
      ext k l
      fin_cases k <;> fin_cases l <;> simp [spread, hc]
    rw [hq] at h4
    have hM : M = 0 := (smul_eq_zero.1 h4.symm).resolve_left (by norm_num)
    have := congrFun (congrFun h 0) 0
    simp [hM] at this
    exact hN this.symm
  refine ⟨fun i ↦ quat M i j0, fun j ↦ quat M i0 j, (4 * quat M i0 j0)⁻¹, ?_⟩
  have hv : vecMulVec (fun i ↦ quat M i j0) (fun j ↦ quat M i0 j) = quat M i0 j0 • quat M := by
    ext i j
    simp only [vecMulVec, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination r i j0 i0 j
  rw [hv, spread_smul, spread_quat, smul_smul, smul_smul,
    show (4 * quat M i0 j0)⁻¹ * quat M i0 j0 * 4 = 1 by field_simp, one_smul]

/-- Rational numbers brought to a common denominator. -/
theorem common_den (x : Fin 4 → ℚ) : ∃ D : ℚ, D ≠ 0 ∧ ∃ n : Fin 4 → ℤ, ∀ i, D * x i = n i := by
  refine ⟨∏ j, ((x j).den : ℚ), Finset.prod_ne_zero_iff.2 fun j _ ↦ by positivity,
    fun i ↦ (x i).num * ∏ j ∈ Finset.univ.erase i, ((x j).den : ℤ), fun i ↦ ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  push_cast
  rw [← Rat.mul_den_eq_num (x i)]
  ring

/-- The determinant of the square of p. 102. -/
theorem det_sixteen (a b c d p q r s : ℤ) : (sixteen a b c d p q r s).det =
    -((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) ^ 2) := by
  rw [det_four]
  simp [sixteen]
  ring

theorem det_map (M : Matrix (Fin 4) (Fin 4) ℤ) : (M.map (Int.cast : ℤ → ℚ)).det = M.det :=
  (RingHom.map_det (Int.castRingHom ℚ) M).symm

/-- The conditions fix the determinant up to its sign. -/
theorem det_sq {M : Matrix (Fin 4) (Fin 4) ℤ} {N : ℤ} (h : M * Mᵀ = N • 1) :
    M.det ^ 2 = N ^ 4 := by
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one] at this
  simpa [sq] using this

/-- **§ XXXVI, p. 103**: every square of sixteen whole numbers satisfying the conditions, with a
negative determinant, is the square of p. 102 for eight whole numbers `a, b, c, d, p, q, r, s`,
up to a common factor. -/
@[euler "E407, 103"]
theorem page_103 {M : Matrix (Fin 4) (Fin 4) ℤ} {N : ℤ} (h : Good M N) (hd : M.det < 0) :
    ∃ a b c d p q r s : ℤ, ∃ t : ℚ,
      M.map (Int.cast : ℤ → ℚ) = t • (sixteen a b c d p q r s).map (Int.cast : ℤ → ℚ) := by
  have hN : N ≠ 0 := by
    rintro rfl
    have := det_sq h.1
    simp at this
    omega
  have hQ : M.map (Int.cast : ℤ → ℚ) * (M.map (Int.cast : ℤ → ℚ))ᵀ = (N : ℚ) • 1 := by
    ext i j
    have := congrFun (congrFun h.1 i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.map_apply, Matrix.transpose_apply] at this ⊢
    exact_mod_cast this
  have hdQ : (M.map (Int.cast : ℤ → ℚ)).det = -(N : ℚ) ^ 2 := by
    have h2 := det_sq h.1
    have h3 : M.det = -N ^ 2 := by
      have : (M.det + N ^ 2) * (M.det - N ^ 2) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h4 | h4
      · linarith
      · nlinarith
    rw [det_map, h3]
    push_cast
    ring
  obtain ⟨x, y, t, hM⟩ := of_det_neg (by exact_mod_cast hN) hQ hdQ
  obtain ⟨D, hD, n, hn⟩ := common_den x
  obtain ⟨E, hE, k, hk⟩ := common_den y
  refine ⟨n 0, n 1, n 2, n 3, k 0, k 1, k 2, k 3, t * (D * E)⁻¹, ?_⟩
  have hv : vecMulVec ![(n 0 : ℚ), n 1, n 2, n 3] ![(k 0 : ℚ), k 1, k 2, k 3] =
      (D * E) • vecMulVec x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec, ← hn, ← hk] <;> ring
  rw [sixteen_eq, hv, spread_smul, smul_smul, hM, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hD hE),
    mul_one]

/-- The sign of the second column, changed. -/
def colSign : Matrix (Fin 4) (Fin 4) ℤ := diagonal ![1, -1, 1, 1]

/-- **§ XXXVI, p. 103**: every square of sixteen whole numbers satisfying the conditions, with a
positive determinant, is the square of p. 102 once the signs of its second column are changed. -/
@[euler "E407, 103"]
theorem page_103_flip {M : Matrix (Fin 4) (Fin 4) ℤ} {N : ℤ} (h : Good M N) (hd : 0 < M.det) :
    ∃ a b c d p q r s : ℤ, ∃ t : ℚ, (M * colSign).map (Int.cast : ℤ → ℚ) =
      t • (sixteen a b c d p q r s).map (Int.cast : ℤ → ℚ) := by
  have hF : colSign * colSignᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [colSign, Matrix.mul_apply, Fin.sum_univ_four]
  have hFF : colSignᵀ * colSign = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [colSign, Matrix.mul_apply, Fin.sum_univ_four]
  refine page_103 (N := N) ⟨?_, ?_⟩ ?_
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc colSign, hF, Matrix.one_mul, h.1]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, h.2, smul_mul_assoc,
      Matrix.one_mul, Matrix.mul_smul, hFF]
  · rw [Matrix.det_mul]
    simp [colSign, Fin.prod_univ_four]
    exact hd

/-- **§ XXXVI, p. 103**: the squares of p. 102 do not contain all the others: those with a
positive determinant are left out. -/
@[euler "E407, 103"]
theorem not_all {M : Matrix (Fin 4) (Fin 4) ℤ} (hd : 0 < M.det) (a b c d p q r s : ℤ) (t : ℚ) :
    M.map (Int.cast : ℤ → ℚ) ≠ t • (sixteen a b c d p q r s).map (Int.cast : ℤ → ℚ) := by
  intro hM
  have := congrArg Matrix.det hM
  rw [Matrix.det_smul, det_map, det_map, det_sixteen] at this
  simp at this
  have h1 : (0 : ℚ) < M.det := by exact_mod_cast hd
  nlinarith [sq_nonneg (t ^ 2), sq_nonneg ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℚ) *
    (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) * t ^ 2)]

/-- **§ XXXV, p. 103**: the example of p. 103 is the square of p. 102 for `a, b, c, d = 5, 5, 1, 0`
and `p, q, r, s = 4, 3, 2, 1`, with the signs of the second column changed; as printed, with a
positive determinant, it is of the form of p. 102 for no numbers (`not_all`). -/
@[euler "E407, 103"]
theorem square_103_sixteen :
    sixteen 5 5 1 0 4 3 2 1 * colSign =
      !![37, 4, 1, 12; -6, 33, -18, 9; 11, 8, -7, -36; -2, 19, 34, -3] ∧
    (!![37, 4, 1, 12; -6, 33, -18, 9; 11, 8, -7, -36; -2, 19, 34, -3] :
      Matrix (Fin 4) (Fin 4) ℤ).det = 1530 ^ 2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sixteen, colSign, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [det_four]
    simp

/-- `quat` undoes `spread`, up to the factor `4`. -/
theorem quat_spread {R : Type*} [CommRing R] (X : Matrix (Fin 4) (Fin 4) R) :
    quat (spread X) = (4 : R) • X := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [spread, quat] <;> ring

/-- `spread` undoes `quat`, up to the factor `4`, over the whole numbers. -/
theorem spread_quat_int (M : Matrix (Fin 4) (Fin 4) ℤ) : spread (quat M) = (4 : ℤ) • M := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [spread, quat] <;> ring

/-- The square of p. 102 is `spread` of the products `ap, aq, …, ds`, over the whole numbers. -/
theorem sixteen_eq_int (a b c d p q r s : ℤ) :
    sixteen a b c d p q r s = spread (vecMulVec ![a, b, c, d] ![p, q, r, s]) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [sixteen, spread, vecMulVec]

/-- The sixteen products `ap, aq, …, ds`, times `4`, are read back from the square of p. 102. -/
theorem quat_sixteen (a b c d p q r s : ℤ) :
    quat (sixteen a b c d p q r s) = (4 : ℤ) • vecMulVec ![a, b, c, d] ![p, q, r, s] := by
  rw [sixteen_eq_int, quat_spread]

theorem quat_map (M : Matrix (Fin 4) (Fin 4) ℤ) :
    quat (M.map (Int.cast : ℤ → ℚ)) = (quat M).map (Int.cast : ℤ → ℚ) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [quat]

/-- A square of whole numbers with the conditions and a negative determinant gives a matrix
`quat M` of whole numbers of rank one. -/
theorem quat_rank_one_int {M : Matrix (Fin 4) (Fin 4) ℤ} {N : ℤ} (h : Good M N)
    (hd : M.det < 0) (i j k l : Fin 4) :
    quat M i j * quat M k l = quat M i l * quat M k j := by
  have hN : N ≠ 0 := by
    rintro rfl
    have := det_sq h.1
    simp at this
    omega
  have hQ : M.map (Int.cast : ℤ → ℚ) * (M.map (Int.cast : ℤ → ℚ))ᵀ = (N : ℚ) • 1 := by
    ext i j
    have := congrFun (congrFun h.1 i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.map_apply, Matrix.transpose_apply] at this ⊢
    exact_mod_cast this
  have hdQ : (M.map (Int.cast : ℤ → ℚ)).det = -(N : ℚ) ^ 2 := by
    have h2 := det_sq h.1
    have h3 : M.det = -N ^ 2 := by
      have : (M.det + N ^ 2) * (M.det - N ^ 2) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h4 | h4
      · linarith
      · nlinarith
    rw [det_map, h3]
    push_cast
    ring
  have := quat_rank_one (by exact_mod_cast hN) hQ hdQ i j k l
  rw [quat_map] at this
  simp only [Matrix.map_apply] at this
  exact_mod_cast this

/-- Bézout for four whole numbers. -/
theorem bezout_four (v : Fin 4 → ℤ) :
    ∃ g : ℤ, (∀ j, g ∣ v j) ∧ ∃ u : Fin 4 → ℤ, ∑ j, u j * v j = g := by
  set g1 := Int.gcd (v 0) (v 1)
  set g2 := Int.gcd (v 2) (v 3)
  refine ⟨Int.gcd g1 g2, fun j ↦ ?_, ![Int.gcdA g1 g2 * Int.gcdA (v 0) (v 1),
    Int.gcdA g1 g2 * Int.gcdB (v 0) (v 1), Int.gcdB g1 g2 * Int.gcdA (v 2) (v 3),
    Int.gcdB g1 g2 * Int.gcdB (v 2) (v 3)], ?_⟩
  · have a1 : (Int.gcd g1 g2 : ℤ) ∣ g1 := Int.gcd_dvd_left _ _
    have a2 : (Int.gcd g1 g2 : ℤ) ∣ g2 := Int.gcd_dvd_right _ _
    fin_cases j
    · exact a1.trans (Int.gcd_dvd_left _ _)
    · exact a1.trans (Int.gcd_dvd_right _ _)
    · exact a2.trans (Int.gcd_dvd_left _ _)
    · exact a2.trans (Int.gcd_dvd_right _ _)
  · rw [Int.gcd_eq_gcd_ab (g1 : ℤ) g2, Int.gcd_eq_gcd_ab (v 0) (v 1),
      Int.gcd_eq_gcd_ab (v 2) (v 3)]
    simp [Fin.sum_univ_four]
    ring

/-- A matrix of whole numbers of rank one is the product of a column and a row of whole
numbers. -/
theorem rank_one_int (X : Matrix (Fin 4) (Fin 4) ℤ)
    (hX : ∀ i j k l, X i j * X k l = X i l * X k j) :
    ∃ x y : Fin 4 → ℤ, X = vecMulVec x y := by
  by_cases h0 : X = 0
  · exact ⟨0, 0, by rw [h0]; ext i j; simp [vecMulVec]⟩
  obtain ⟨i0, j0, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (Matrix.ext hc)
  obtain ⟨g, hg, u, hu⟩ := bezout_four (X i0)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hij (zero_dvd_iff.1 (hg j0))
  refine ⟨fun i ↦ ∑ l, u l * X i l, fun j ↦ X i0 j / g, ?_⟩
  ext i j
  simp only [vecMulVec, Matrix.of_apply]
  refine (mul_left_cancel₀ hg0 ?_).symm
  have hy : g * (X i0 j / g) = X i0 j := Int.mul_ediv_cancel' (hg j)
  calc g * ((∑ l, u l * X i l) * (X i0 j / g)) = (∑ l, u l * X i l) * (g * (X i0 j / g)) := by
        ring
    _ = ∑ l, u l * X i0 l * X i j := by
        rw [hy, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by linear_combination u l * hX i l i0 j
    _ = g * X i j := by rw [← Finset.sum_mul, hu]

theorem spread_smul_int (c : ℤ) (X : Matrix (Fin 4) (Fin 4) ℤ) :
    spread (c • X) = c • spread X := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [spread] <;> ring

theorem quat_smul_int (c : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) : quat (c • M) = c • quat M := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [quat] <;> ring

/-- **§ XXXVI, p. 103**, with whole numbers: a square of sixteen whole numbers with the
conditions and a negative determinant, multiplied by `m`, is the square of p. 102 for eight whole
numbers exactly when the sixteen numbers `m • quat M` are all divisible by `4`. -/
@[euler "E407, 103"]
theorem page_103_mul {M : Matrix (Fin 4) (Fin 4) ℤ} {N : ℤ} (h : Good M N) (hd : M.det < 0)
    (m : ℤ) : (∃ a b c d p q r s : ℤ, m • M = sixteen a b c d p q r s) ↔
      ∀ i j, 4 ∣ m * quat M i j := by
  constructor
  · rintro ⟨a, b, c, d, p, q, r, s, hM⟩ i j
    have := congrFun (congrFun (congrArg quat hM) i) j
    rw [quat_smul_int, quat_sixteen] at this
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact ⟨_, this⟩
  · intro h4
    set X : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ m * quat M i j / 4
    have hX4 : (4 : ℤ) • X = m • quat M := by
      ext i j
      simp [X, Int.mul_ediv_cancel' (h4 i j)]
    have hr : ∀ i j k l, X i j * X k l = X i l * X k j := by
      intro i j k l
      have e := fun i j ↦ congrFun (congrFun hX4 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at e
      have := quat_rank_one_int h hd i j k l
      have h16 : (16 : ℤ) * (X i j * X k l) = 16 * (X i l * X k j) := by
        linear_combination 4 * X k l * e i j + m * quat M i j * e k l - 4 * X k j * e i l -
          m * quat M i l * e k j + m ^ 2 * this
      exact mul_left_cancel₀ (by norm_num) h16
    obtain ⟨x, y, hxy⟩ := rank_one_int X hr
    refine ⟨x 0, x 1, x 2, x 3, y 0, y 1, y 2, y 3, ?_⟩
    apply smul_right_injective _ (four_ne_zero (α := ℤ))
    have hx : ![x 0, x 1, x 2, x 3] = x := by ext i; fin_cases i <;> rfl
    have hy : ![y 0, y 1, y 2, y 3] = y := by ext i; fin_cases i <;> rfl
    simp only
    rw [sixteen_eq_int, hx, hy, ← hxy, ← spread_smul_int, hX4, spread_smul_int,
      spread_quat_int, smul_comm]

/-- **§ XXXVI, p. 103**, with whole numbers: a square of sixteen whole numbers with the conditions
and a negative determinant is the square of p. 102 for eight whole numbers exactly when the sixteen
numbers `quat M` are all divisible by `4`. -/
@[euler "E407, 103"]
theorem page_103_int {M : Matrix (Fin 4) (Fin 4) ℤ} {N : ℤ} (h : Good M N) (hd : M.det < 0) :
    (∃ a b c d p q r s : ℤ, M = sixteen a b c d p q r s) ↔ ∀ i j, 4 ∣ quat M i j := by
  simpa using page_103_mul h hd 1

/-- **§ XXXVI, p. 103**, with whole numbers: the common factor can always be taken `1 / 4`; four
times a square of sixteen whole numbers with the conditions and a negative determinant is the
square of p. 102 for eight whole numbers. -/
@[euler "E407, 103"]
theorem page_103_four {M : Matrix (Fin 4) (Fin 4) ℤ} {N : ℤ} (h : Good M N) (hd : M.det < 0) :
    ∃ a b c d p q r s : ℤ, (4 : ℤ) • M = sixteen a b c d p q r s :=
  (page_103_mul h hd 4).2 fun _ _ ↦ dvd_mul_right _ _

/-- **§ XXXVI, p. 103**, with whole numbers: with a positive determinant, four times the square
with the signs of its second column changed is the square of p. 102 for eight whole numbers. -/
@[euler "E407, 103"]
theorem page_103_flip_four {M : Matrix (Fin 4) (Fin 4) ℤ} {N : ℤ} (h : Good M N)
    (hd : 0 < M.det) :
    ∃ a b c d p q r s : ℤ, (4 : ℤ) • (M * colSign) = sixteen a b c d p q r s := by
  have hF : colSign * colSignᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [colSign, Matrix.mul_apply, Fin.sum_univ_four]
  have hFF : colSignᵀ * colSign = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [colSign, Matrix.mul_apply, Fin.sum_univ_four]
  refine page_103_four (N := N) ⟨?_, ?_⟩ ?_
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc colSign, hF, Matrix.one_mul,
      h.1]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, h.2, smul_mul_assoc,
      Matrix.one_mul, Matrix.mul_smul, hFF]
  · rw [Matrix.det_mul]
    simp [colSign, Fin.prod_univ_four]
    exact hd

/-- **§ XXXVI, p. 103**: with the factor `1`, the claim fails; the square of the numbers
`−1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0` has the conditions and the determinant `−1`,
and neither it nor its double is the square of p. 102 for whole numbers; four times it is, for
`1, 1, 1, 1` and `−1, −1, −1, −1`. -/
@[euler "E407, 103"]
theorem not_page_103 :
    Good !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0] 1 ∧
    (!![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℤ).det = -1 ∧
    (4 : ℤ) • !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0] =
      sixteen 1 1 1 1 (-1) (-1) (-1) (-1) ∧
    ∀ a b c d p q r s : ℤ,
      !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0] ≠ sixteen a b c d p q r s ∧
      (2 : ℤ) • !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0] ≠
        sixteen a b c d p q r s := by
  refine ⟨by decide +kernel, by rw [det_four]; simp, by decide +kernel, fun a b c d p q r s ↦
    ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩⟩ <;>
  · have := congrFun (congrFun (congrArg quat hM) 0) 0
    rw [quat_sixteen] at this
    simp [quat, vecMulVec] at this
    omega

/-- **§ XXXVI, p. 103**: the simplest squares that need the factor `1 / 2`: the two first rows
exchanged, whose double is the square of p. 102 for `1, 1, 0, 0` and `−1, 1, 0, 0`. -/
@[euler "E407, 103"]
theorem not_page_103_two :
    Good !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] 1 ∧
    (!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℤ).det = -1 ∧
    (2 : ℤ) • !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] = sixteen 1 1 0 0 (-1) 1 0 0 ∧
    ∀ a b c d p q r s : ℤ,
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] ≠ sixteen a b c d p q r s := by
  refine ⟨by decide +kernel, by rw [det_four]; simp, by decide +kernel,
    fun a b c d p q r s hM ↦ ?_⟩
  have := congrFun (congrFun (congrArg quat hM) 0) 0
  rw [quat_sixteen] at this
  simp [quat, vecMulVec] at this
  omega

end Euler.E407
