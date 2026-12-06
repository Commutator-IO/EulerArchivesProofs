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
# Euler, E558: how many terms of a progression make every number (pp. 296–309)

Leonhard Euler, « Proposita quacunque progressione ab vnitate incipiente, quaeritur, quot eius
terminos ad minimum addi oporteat, vt omnes numeri producantur », Opuscula analytica 1 (1783),
pp. 296–309.

**What the pages state.** For a progression `1, A, B, C, …`, `Θ` is the least number of its terms
(repetitions allowed) whose sums make every number. Page 296: every number is a sum of four squares
or fewer (Fermat, Bachet, Lagrange). Pages 296–297: Béguelin's table, as Euler reports it: for the
series whose terms are `1, (n + a)/1, (n + 1)(n + 2a)/1·2, (n + 1)(n + 2)(n + 3a)/1·2·3, …` (the
polygonal numbers for `n = 2`, their repeated sums for `n > 2`), `Θ = a + 2n − 2` (Béguelin's rule);
the six rows of the table for `n = 1, …, 6`. Page 298, §. 1: `Θ ≥ A − 1`. Pages 298–300, §§. 2–4: if
`B` exceeds `nA − 1`, the number `nA − 1` needs `A + n − 2` terms (`2A − 1` needs `A`). Pages
300–303, §§. 4–9: the step-by-step bounds for `Θ` as more terms are admitted. Page 303, §. 10: Euler
takes Béguelin's rule `Θ = a + 2n − 2` as certain (« de qua adfirmare possumus »), and reports
Béguelin's broader rule `Θ = a + n − 1` for a series of order `n` whose differences start at
`a, b, …, i`. Page 304, §. 11: for `1, 2, 4, 7, 11, 16, 22, 29, …` the rule gives `2`, but three
terms are needed; Béguelin adds `i/a`, which gives `3`. Page 305, §. 12: the series
`1, 1 + a, 1 + 2a + b, 1 + 3a + 3b, …`; for `a = 1`, `b = 100`, the series
`1, 2, 103, 304, 605, 1006, 1507, 2108, 2810`, up to `103` `Θ = 51`, up to `304` `Θ = 52`, up to
`605` `Θ = 53`, still `53` beyond `1006`, against `102` by the rule. Page 306, §. 13: the table of
`Θ` for `a = 1`, `b = 1, …, 10` (`3, 4, 4, 5, 5, 6, 6, 7, 7, 8`), whence `Θ = 3 + b/2`. Pages
306–307, §. 14: the same for `a = 2` (`3, 4, 4, 5, 5, 5, 5, 6, 6, 7`), and `Θ = 37` for `b = 100`.
Pages 307–308, §§. 15–17: the third order `1, 1 + a, 1 + 2a + b, 1 + 3a + 3b + c, …`; for `a = 2`,
`b = 6`, `c = 1` (`1, 3, 11, 26, 49, …`) the rule gives `4` but `21` needs `5` terms; for `a = 2`,
`b = 1`, `c = 10` (`1, 3, 6, 20, 55, 121, 228`) the rule gives `9`, but `Θ` is « not above `6` ».
Page 309, §. 19: up to `2ⁿ` in the double progression `Θ = n` (`Θ = 5` up to `2⁵`), up to `3ⁿ` in
the triple `Θ = 2n`, up to `mⁿ` `Θ = (m − 1)n`; in Wallis's `1, 2, 6, 24, 120, …` `Θ = 3` up to `6`,
`6` up to `24`, `n(n − 1)/2` up to `n!`; §. 20: in `1, 2, 3, 5, 8, 13, 21, 34, 55`, up to the term
of index `n`, `Θ = n/2`, rounded up.

**What this file proves.** `Rep a k n`: `n` is a sum of at most `k` terms `a i`;
`Suffices a k`: every number is (`Θ ≤ k`); `ThetaUpTo a X v`: every number up to `X` is a sum of
at most `v` terms and some number up to `X` is not a sum of `v − 1`, that is `Θ = v` for the
numbers up to `X`. The finite statements are checked by `decide +kernel` through a bit set of the
reachable sums (`bits`, proved equivalent to `Rep` in `bits_iff`). Page 296: `Θ = 4` for the
squares (`Suffices` with `4`, not with `3`), from Mathlib's four-square theorem. Page 297: the
table's coefficients, Euler's general term `(k + 1) · term = C(n + k, k) (n + 1 + (k + 1) a)`, the
squares as the row `n = 2`, `a = 2`; the rule holds up to `200` for `n = 2`, `a = 1, …, 4` and
`n = 3`, `a = 1, 2, 4`. Pages 298–300: §§. 1–3 for every monotone progression. Page 304: the
series of §. 11, `Θ = 3` up to `200`, and `2` does not suffice. Page 305: the series of §. 12 and
the four values of `Θ` up to `103`, `304`, `605`, `1006`. Pages 306–307: the series of both
tables; `Θ` up to `200` for every row; `Θ = 37` up to `1011` for `a = 2`, `b = 100`. Page 308:
§. 16 (`21` needs five terms) and §. 17. Page 309: up to `mⁿ`, `(m − 1)n` terms suffice, for every
`m ≥ 2` and `n ≥ 1`; `Θ = 5` up to `2⁵`, `6` up to `3³` and `4²`; Wallis's `3`, `6`, `10` up to
`6`, `24`, `120`; the Fibonacci values `3`, `4`, `4` up to `21`, `34`, `55`.

**Where they differ.**
* p. 297 and p. 303 (§. 10): the rule `Θ = a + 2n − 2` is Béguelin's, which Euler repeats as
  certain in §. 10; it fails for `n = 3`, `a = 3` (`1, 6, 18, 40, 75, …`: `35` needs `8` terms,
  not `7`) and for `n = 4`, `a = 1` (`1, 5, 15, 35, 70, …`: `64` needs `8`):
  `figurate_rule_fails`. The failure at `64` is already in the literature (Dickson, *History of
  the Theory of Numbers* II, pp. 13–15).
* p. 307 (§. 14): three values of the table are Euler's slips: for `b = 6`, `7`, `9` five, five
  and six terms do not suffice (`66`, `23`, `61`; `table_fourteen_misprints`); the true values up
  to `200` are `6`, `6`, `7` (`table_fourteen`).
* p. 308 (§. 17): `Θ` is not « at most `6` »: `109 = 55 + 20 + 20 + 6 + 6 + 1 + 1` needs seven
  terms (`section_seventeen`); up to `300` `Θ = 7`, still below the `9` of the rule.
* p. 305: the ninth term of the series of §. 12 is printed `2810`; it is `2809` (`series_b100`).
* Every value of `Θ` for an infinite progression is proved here only up to a bound (the numbers
  above), except for the squares; the full values (Gauss's three triangular numbers, Cauchy's
  polygonal number theorem, and the conjectural ones) are not formalised. Where Euler's value is
  wrong, the refutation (`¬ Suffices`) is for the whole progression.
* Left out: the step-by-step bounds of §§. 4–9 (pp. 300–303), Béguelin's corrected rule with
  `i/a` beyond the example of §. 11, the heuristic of §. 15, Euler's « hardly beyond `54` » of
  §. 12, the guessed rule `a/1 + b/a + c/b + ⋯` of §. 19, and the general formulas of §§. 19–20
  (`(m − 1)n` is proved as an upper bound for every `m`, `n`; the lower bounds and the values for
  `n!` and the Fibonacci numbers only in the cases listed).
-/

namespace Euler.E558

/-! ### Sums of terms of a progression -/

/-- `n` is a sum of at most `k` terms of the progression `a` (repetitions allowed): `l` lists the
indices of the terms used. -/
def Rep (a : ℕ → ℕ) (k n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ k ∧ (l.map a).sum = n

/-- `k` terms suffice to make every number: `Θ ≤ k`. -/
def Suffices (a : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ n, Rep a k n

/-- `Θ = v` for the numbers up to `X`: each is a sum of at most `v` terms, and some is not a sum
of `v − 1`. -/
def ThetaUpTo (a : ℕ → ℕ) (X v : ℕ) : Prop :=
  (∀ m ≤ X, Rep a v m) ∧ ∃ m ≤ X, ¬ Rep a (v - 1) m

theorem rep_mono {a : ℕ → ℕ} {k k' n : ℕ} (h : k ≤ k') : Rep a k n → Rep a k' n :=
  fun ⟨l, hl, hs⟩ ↦ ⟨l, hl.trans h, hs⟩

/-- One step of the bit set of reachable sums: `s` or `s` shifted by a term of `T`. -/
def step (T : List ℕ) (s : ℕ) : ℕ :=
  T.foldr (fun t acc ↦ acc ||| s <<< t) s

/-- The bit set of the sums of at most `k` elements of `T`: bit `n` is set when `n` is one. -/
def bits (T : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => step T (bits T k)

/-- The first `M` terms of the progression. -/
abbrev terms (a : ℕ → ℕ) (M : ℕ) : List ℕ :=
  (List.range M).map a

theorem testBit_step (T : List ℕ) (s n : ℕ) :
    (step T s).testBit n = true ↔
      s.testBit n = true ∨ ∃ t ∈ T, t ≤ n ∧ s.testBit (n - t) = true := by
  induction T with
  | nil => simp [step]
  | cons t T ih =>
    rw [show step (t :: T) s = step T s ||| s <<< t from rfl, Nat.testBit_or,
      Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ((h | ⟨u, hu, hun, h⟩) | ⟨htn, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hun, h⟩
      · exact Or.inr ⟨t, List.mem_cons_self, htn, h⟩
    · rintro (h | ⟨u, hu, hun, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact Or.inr ⟨hun, h⟩
        · exact Or.inl (Or.inr ⟨u, hu, hun, h⟩)

/-- The bit set computes `Rep`, for the numbers below the first term left out. -/
theorem bits_iff {a : ℕ → ℕ} (ha : Monotone a) {M : ℕ} (k : ℕ) :
    ∀ {n : ℕ}, n < a M → ((bits (terms a M) k).testBit n = true ↔ Rep a k n) := by
  induction k with
  | zero =>
    intro n _
    rw [show bits (terms a M) 0 = 1 from rfl, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨[], le_rfl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      rcases l with _ | ⟨i, l⟩
      · rfl
      · simp at hl
  | succ k ih =>
    intro n hn
    rw [show bits (terms a M) (k + 1) = step (terms a M) (bits (terms a M) k) from rfl,
      testBit_step]
    constructor
    · rintro (h | ⟨t, ht, htn, h⟩)
      · exact rep_mono (Nat.le_succ k) ((ih hn).1 h)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
        obtain ⟨l, hl, hs⟩ := (ih (by omega)).1 h
        refine ⟨i :: l, Nat.succ_le_succ hl, ?_⟩
        simp only [List.map_cons, List.sum_cons, hs]
        omega
    · rintro ⟨l, hl, rfl⟩
      rcases l with _ | ⟨i, l⟩
      · exact Or.inl ((ih hn).2 ⟨[], Nat.zero_le _, rfl⟩)
      · simp only [List.map_cons, List.sum_cons] at hn ⊢
        have hi : i < M := by
          by_contra h
          have := ha (not_lt.1 h)
          omega
        refine Or.inr ⟨a i, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, by omega, ?_⟩
        rw [show a i + (l.map a).sum - a i = (l.map a).sum by omega]
        exact (ih (by omega)).2 ⟨l, Nat.le_of_succ_le_succ hl, rfl⟩

theorem testBit_of_mask {x N : ℕ} (h : x &&& (2 ^ N - 1) = 2 ^ N - 1) {m : ℕ} (hm : m < N) :
    x.testBit m = true := by
  have := congrArg (fun y ↦ y.testBit m) h
  simpa [hm] using this

theorem not_rep_of_bits {a : ℕ → ℕ} (ha : Monotone a) {M k n : ℕ} (hM : n < a M)
    (h : (bits (terms a M) k).testBit n = false) : ¬ Rep a k n := fun hr ↦ by
  have := (bits_iff ha k hM).2 hr
  rw [h] at this
  exact Bool.false_ne_true this

theorem thetaUpTo_of_bits {a : ℕ → ℕ} (ha : Monotone a) {M X v w : ℕ} (hM : X < a M)
    (hw : w ≤ X)
    (h : bits (terms a M) v &&& (2 ^ (X + 1) - 1) = 2 ^ (X + 1) - 1 ∧
      (bits (terms a M) (v - 1)).testBit w = false) :
    ThetaUpTo a X v :=
  ⟨fun _ hm ↦ (bits_iff ha v (lt_of_le_of_lt hm hM)).1 (testBit_of_mask h.1 (by omega)),
    w, hw, not_rep_of_bits ha (lt_of_le_of_lt hw hM) h.2⟩

/-! ### The progressions -/

/-- Béguelin's series of order `n` (p. 297): the term of index `k` is
`C(k + n − 1, n − 1) + a C(k + n − 1, n)`, that is `1, n + a, (n + 1)(n + 2a)/2, …`. -/
def figurate (n a k : ℕ) : ℕ :=
  (k + n - 1).choose (n - 1) + a * (k + n - 1).choose n

/-- The progression of §§. 12–17: `1, 1 + a, 1 + 2a + b, 1 + 3a + 3b + c, …`, whose differences
start at `a`, `b`, `c`. -/
def progression (a b c i : ℕ) : ℕ :=
  1 + a * i + b * i.choose 2 + c * i.choose 3

theorem figurate_mono (n a : ℕ) : Monotone (figurate n a) := by
  intro i j h
  unfold figurate
  have h1 := Nat.choose_le_choose (n - 1) (show i + n - 1 ≤ j + n - 1 by omega)
  have h2 := Nat.mul_le_mul_left a (Nat.choose_le_choose n (show i + n - 1 ≤ j + n - 1 by omega))
  omega

theorem progression_mono (a b c : ℕ) : Monotone (progression a b c) := by
  intro i j h
  unfold progression
  have h1 := Nat.mul_le_mul_left a h
  have h2 := Nat.mul_le_mul_left b (Nat.choose_le_choose 2 h)
  have h3 := Nat.mul_le_mul_left c (Nat.choose_le_choose 3 h)
  omega

/-! ### Page 296: four squares -/

theorem figurate_two_two (i : ℕ) : figurate 2 2 i = (i + 1) ^ 2 := by
  have e : i + 2 - 1 = i + 1 := by omega
  have hd : 2 ∣ (i + 1) * i := by
    rw [mul_comm]
    exact (Nat.even_mul_succ_self i).two_dvd
  have h2 : 2 * (i + 1).choose 2 = (i + 1) * i := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' hd
  show (i + 2 - 1).choose (2 - 1) + 2 * (i + 2 - 1).choose 2 = (i + 1) ^ 2
  rw [e, show (2 : ℕ) - 1 = 1 from rfl, Nat.choose_one_right, h2]
  ring

theorem lift_squares (xs : List ℕ) :
    ∃ l : List ℕ, l.length ≤ xs.length ∧
      (l.map fun i ↦ (i + 1) ^ 2).sum = (xs.map fun x ↦ x ^ 2).sum := by
  induction xs with
  | nil => exact ⟨[], le_rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨l, hl, hs⟩ := ih
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · refine ⟨l, Nat.le_succ_of_le hl, ?_⟩
      rw [hs]
      simp
    · have hx1 : 1 ≤ x := hx
      refine ⟨(x - 1) :: l, Nat.succ_le_succ hl, ?_⟩
      simp only [List.map_cons, List.sum_cons, hs, Nat.sub_add_cancel hx1]

/-- **p. 296**: every number is a sum of four squares or fewer, and three do not suffice
(`7 = 4 + 1 + 1 + 1`): `Θ = 4` for the squares `1, 4, 9, 16, …`, Béguelin's row `n = 2`,
`a = 2`. From Mathlib's `Nat.sum_four_squares` (Lagrange). -/
@[euler "E558, 296"]
theorem four_squares : Suffices (figurate 2 2) 4 ∧ ¬ Suffices (figurate 2 2) 3 := by
  refine ⟨fun n ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
    obtain ⟨l, hl, hs⟩ := lift_squares [a, b, c, d]
    refine ⟨l, hl, ?_⟩
    rw [show figurate 2 2 = fun i ↦ (i + 1) ^ 2 from funext figurate_two_two, hs, ← h]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  · exact not_rep_of_bits (figurate_mono 2 2) (M := 3) (by decide +kernel) (by decide +kernel)
      (h 7)

/-! ### Page 297: Béguelin's table and his rule -/

/-- **p. 297**: the table: the terms of index `0, …, 4` of the rows `n = 1, …, 6`, each as the
pair `(c, d)` of the term `c + d a`: `1, 1 + a, 1 + 2a, …`, `1, 2 + a, 3 + 3a, 4 + 6a, 5 + 10a`,
…, `1, 6 + a, 21 + 7a, 56 + 28a, 126 + 84a`. -/
@[euler "E558, 297"]
theorem table_rows :
    (List.range' 1 6).map (fun n ↦ (List.range 5).map fun k ↦
        ((k + n - 1).choose (n - 1), (k + n - 1).choose n)) =
      [[(1, 0), (1, 1), (1, 2), (1, 3), (1, 4)],
        [(1, 0), (2, 1), (3, 3), (4, 6), (5, 10)],
        [(1, 0), (3, 1), (6, 4), (10, 10), (15, 20)],
        [(1, 0), (4, 1), (10, 5), (20, 15), (35, 35)],
        [(1, 0), (5, 1), (15, 6), (35, 21), (70, 56)],
        [(1, 0), (6, 1), (21, 7), (56, 28), (126, 84)]] := by
  decide +kernel

/-- **p. 297**: Euler's general term: the term of index `k + 1` of the row `n + 1` is
`(n + 1)(n + 2)⋯(n + k)(n + 1 + (k + 1)a) / 1·2⋯(k + 1)`, i.e.
`(k + 1) · term = C(n + k + 1, k) (n + 1 + (k + 1) a)`. -/
@[euler "E558, 297"]
theorem general_term (n a k : ℕ) :
    (k + 1) * figurate (n + 1) a (k + 1) = (n + k + 1).choose k * (n + 1 + (k + 1) * a) := by
  have e1 : k + 1 + (n + 1) - 1 = k + n + 1 := by omega
  have e2 : n + 1 - 1 = n := by omega
  have h1 : (k + n + 1).choose (n + 1) * (n + 1) = (k + n + 1).choose n * (k + 1) := by
    rw [Nat.choose_succ_right_eq]
    congr 1
    omega
  have h2 : (n + k + 1).choose k = (k + n + 1).choose (n + 1) := by
    rw [show n + k + 1 = k + (n + 1) by omega, show k + n + 1 = k + (n + 1) by omega]
    exact Nat.choose_symm_add
  have h3 : (k + 1) * (k + n + 1).choose n = (k + n + 1).choose (n + 1) * (n + 1) := by
    rw [h1, mul_comm]
  unfold figurate
  rw [e1, e2, h2, mul_add, h3]
  ring

/-- **p. 297**: the rule `Θ = a + 2n − 2` holds for the numbers up to `200` for the polygonal
numbers (`n = 2`, `a = 1, …, 4`: triangular, square, pentagonal, hexagonal numbers; `5`, `7`, `9`,
`11` need `3`, `4`, `5`, `6` terms) and for `n = 3`, `a = 1, 2, 4` (`17`, `23`, `20` need `5`,
`6`, `8`). -/
@[euler "E558, 297"]
theorem figurate_rule_holds :
    ThetaUpTo (figurate 2 1) 200 3 ∧ ThetaUpTo (figurate 2 2) 200 4 ∧
      ThetaUpTo (figurate 2 3) 200 5 ∧ ThetaUpTo (figurate 2 4) 200 6 ∧
      ThetaUpTo (figurate 3 1) 200 5 ∧ ThetaUpTo (figurate 3 2) 200 6 ∧
      ThetaUpTo (figurate 3 4) 200 8 :=
  ⟨thetaUpTo_of_bits (figurate_mono 2 1) (M := 19) (w := 5) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits (figurate_mono 2 2) (M := 14) (w := 7) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits (figurate_mono 2 3) (M := 11) (w := 9) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits (figurate_mono 2 4) (M := 10) (w := 11) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits (figurate_mono 3 1) (M := 9) (w := 17) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits (figurate_mono 3 2) (M := 7) (w := 23) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits (figurate_mono 3 4) (M := 6) (w := 20) (by decide +kernel) (by decide)
      (by decide +kernel)⟩

/-- **p. 297** (and p. 303, §. 10): Béguelin's rule `Θ = a + 2n − 2`, which Euler repeats, fails
for `n = 3`, `a = 3` (`1, 6, 18, 40, 75, …`: `35` is not a sum of `7` terms) and for `n = 4`,
`a = 1` (`1, 5, 15, 35, 70, …`: `64` is not); up to `200`, `Θ = 8` for both. -/
@[euler "E558, 297"]
theorem figurate_rule_fails :
    ¬ Suffices (figurate 3 3) 7 ∧ ¬ Suffices (figurate 4 1) 7 ∧
      ThetaUpTo (figurate 3 3) 200 8 ∧ ThetaUpTo (figurate 4 1) 200 8 :=
  ⟨fun h ↦ not_rep_of_bits (figurate_mono 3 3) (M := 4) (by decide +kernel)
      (by decide +kernel) (h 35),
    fun h ↦ not_rep_of_bits (figurate_mono 4 1) (M := 5) (by decide +kernel)
      (by decide +kernel) (h 64),
    thetaUpTo_of_bits (figurate_mono 3 3) (M := 7) (w := 35) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits (figurate_mono 4 1) (M := 6) (w := 64) (by decide +kernel) (by decide)
      (by decide +kernel)⟩

/-! ### Pages 298–300: the first three terms -/

/-- Indices whose terms are all `1` or `A`: `x` ones and `y` terms `A`. -/
theorem count_one_A {a : ℕ → ℕ} {A : ℕ} :
    ∀ l : List ℕ, (∀ i ∈ l, a i = 1 ∨ a i = A) →
      ∃ x y, x + y = l.length ∧ x + A * y = (l.map a).sum := by
  intro l
  induction l with
  | nil => exact fun _ ↦ ⟨0, 0, rfl, by simp⟩
  | cons i l ih =>
    intro h
    obtain ⟨x, y, hxy, hs⟩ := ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
    rcases h i List.mem_cons_self with h1 | h1
    · refine ⟨x + 1, y, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.map_cons, List.sum_cons, h1]
        omega
    · refine ⟨x, y + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.map_cons, List.sum_cons, h1, Nat.mul_succ]
        omega

/-- **pp. 298–299** (§§. 2–3): if the third term `B` exceeds `nA − 1`, the number `nA − 1` is a
sum of `A + n − 2` terms and of no fewer: `2A − 1` needs `A` terms, `3A − 1` needs `A + 1`, and in
general `nA − 1` needs `A + n − 2`. -/
@[euler "E558, 298–299"]
theorem nA_sub_one {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 1) {n : ℕ} (hn : 1 ≤ n)
    (hB : n * a 1 - 1 < a 2) :
    Rep a (a 1 + n - 2) (n * a 1 - 1) ∧ ∀ k, Rep a k (n * a 1 - 1) → a 1 + n - 2 ≤ k := by
  have hA : 1 ≤ a 1 := by
    have : a 0 ≤ a 1 := ha (by norm_num)
    omega
  constructor
  · refine ⟨List.replicate (a 1 - 1) 0 ++ List.replicate (n - 1) 1, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate_nat, h0]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_sub_cancel_left, Nat.add_mul, one_mul]
      omega
  · rintro k ⟨l, hl, hs⟩
    have hval : ∀ i ∈ l, a i = 1 ∨ a i = a 1 := by
      intro i hi
      have hle : a i ≤ (l.map a).sum := List.le_sum_of_mem (List.mem_map.2 ⟨i, hi, rfl⟩)
      by_cases h2 : 2 ≤ i
      · have := ha h2
        exfalso
        omega
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact Or.inl h0
        · exact Or.inr rfl
    obtain ⟨x, y, hxy, hxs⟩ := count_one_A l hval
    have hnA : 1 ≤ n * a 1 := Nat.mul_pos hn hA
    have hc := Nat.mul_comm n (a 1)
    have hy : y < n := Nat.lt_of_mul_lt_mul_left (a := a 1) (by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hy
    have e : (y + d + 1) * a 1 = a 1 * y + a 1 + a 1 * d := by ring
    have hd : d ≤ a 1 * d := Nat.le_mul_of_pos_left d hA
    omega

/-- **p. 298** (§. 1): `Θ ≥ A − 1`: the number `A − 1` needs `A − 1` terms, all equal to `1`. -/
@[euler "E558, 298"]
theorem theta_ge {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 1) {k : ℕ} (h : Suffices a k) :
    a 1 - 1 ≤ k := by
  have h01 : a 0 ≤ a 1 := ha (by norm_num)
  have h12 : a 1 ≤ a 2 := ha (by norm_num)
  have h1 := (nA_sub_one ha h0 le_rfl (by omega)).2 k (h _)
  omega

/-- **p. 299** (§. 2): if `B > 2A − 1`, the number `2A − 1` needs `A` terms. -/
@[euler "E558, 299"]
theorem two_A_sub_one {a : ℕ → ℕ} (ha : Monotone a) (h0 : a 0 = 1) (hB : 2 * a 1 - 1 < a 2)
    {k : ℕ} (h : Rep a k (2 * a 1 - 1)) : a 1 ≤ k := by
  have := (nA_sub_one ha h0 (by norm_num) hB).2 k h
  omega

/-! ### Page 304: §. 11 -/

/-- **p. 304** (§. 11): the series `1, 2, 4, 7, 11, 16, 22, 29`, whose first differences are
`1, 2, 3, …` and second differences `1`. -/
@[euler "E558, 304"]
theorem series_eleven :
    (List.range 8).map (progression 1 1 0) = [1, 2, 4, 7, 11, 16, 22, 29] := by
  decide +kernel

/-- **p. 304** (§. 11): Béguelin's rule gives `Θ = 2`, but two terms do not suffice (`10`), and
three make every number up to `200`. -/
@[euler "E558, 304"]
theorem section_eleven :
    ¬ Suffices (progression 1 1 0) 2 ∧ ThetaUpTo (progression 1 1 0) 200 3 :=
  ⟨fun h ↦ not_rep_of_bits (progression_mono 1 1 0) (M := 5) (by decide +kernel)
      (by decide +kernel) (h 10),
    thetaUpTo_of_bits (progression_mono 1 1 0) (M := 20) (w := 10) (by decide +kernel)
      (by decide) (by decide +kernel)⟩

/-! ### Page 305: §. 12, `a = 1`, `b = 100` -/

/-- **p. 305** (§. 12): the series `1, 2, 103, 304, 605, 1006, 1507, 2108, 2809`; the ninth term
is printed `2810`. -/
@[euler "E558, 305"]
theorem series_b100 :
    (List.range 9).map (progression 1 100 0) =
      [1, 2, 103, 304, 605, 1006, 1507, 2108, 2809] ∧ progression 1 100 0 8 ≠ 2810 := by
  decide +kernel

/-- **p. 305** (§. 12): `Θ = 51` up to `103`, `52` up to `304`, `53` up to `605`, and still `53`
up to `1006`. -/
@[euler "E558, 305"]
theorem section_twelve :
    ThetaUpTo (progression 1 100 0) 103 51 ∧ ThetaUpTo (progression 1 100 0) 304 52 ∧
      ThetaUpTo (progression 1 100 0) 605 53 ∧ ThetaUpTo (progression 1 100 0) 1006 53 :=
  ⟨thetaUpTo_of_bits (progression_mono 1 100 0) (M := 3) (w := 101) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 100 0) (M := 4) (w := 204) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 100 0) (M := 5) (w := 509) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 100 0) (M := 6) (w := 509) (by decide +kernel)
      (by decide) (by decide +kernel)⟩

/-! ### Pages 306–307: the tables of §§. 13–14 -/

/-- **p. 306** (§. 13): the series of the table, `a = 1`, `b = 1, …, 10`, first seven terms. -/
@[euler "E558, 306"]
theorem table_thirteen_series :
    (List.range' 1 10).map (fun b ↦ (List.range 7).map (progression 1 b 0)) =
      [[1, 2, 4, 7, 11, 16, 22], [1, 2, 5, 10, 17, 26, 37], [1, 2, 6, 13, 23, 36, 52],
        [1, 2, 7, 16, 29, 46, 67], [1, 2, 8, 19, 35, 56, 82], [1, 2, 9, 22, 41, 66, 97],
        [1, 2, 10, 25, 47, 76, 112], [1, 2, 11, 28, 53, 86, 127],
        [1, 2, 12, 31, 59, 96, 142], [1, 2, 13, 34, 65, 106, 157]] := by
  decide +kernel

/-- **p. 306** (§. 13): the values `3, 4, 4, 5, 5, 6, 6, 7, 7, 8` of `Θ` for `b = 1, …, 10`, that
is `3 + b/2` (rounded down), for the numbers up to `200`. -/
@[euler "E558, 306"]
theorem table_thirteen :
    ThetaUpTo (progression 1 1 0) 200 3 ∧ ThetaUpTo (progression 1 2 0) 200 4 ∧
      ThetaUpTo (progression 1 3 0) 200 4 ∧ ThetaUpTo (progression 1 4 0) 200 5 ∧
      ThetaUpTo (progression 1 5 0) 200 5 ∧ ThetaUpTo (progression 1 6 0) 200 6 ∧
      ThetaUpTo (progression 1 7 0) 200 6 ∧ ThetaUpTo (progression 1 8 0) 200 7 ∧
      ThetaUpTo (progression 1 9 0) 200 7 ∧ ThetaUpTo (progression 1 10 0) 200 8 :=
  ⟨thetaUpTo_of_bits (progression_mono 1 1 0) (M := 20) (w := 10) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 2 0) (M := 15) (w := 58) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 3 0) (M := 12) (w := 11) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 4 0) (M := 11) (w := 42) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 5 0) (M := 10) (w := 15) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 6 0) (M := 9) (w := 39) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 7 0) (M := 8) (w := 19) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 8 0) (M := 8) (w := 49) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 9 0) (M := 8) (w := 23) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 1 10 0) (M := 7) (w := 59) (by decide +kernel)
      (by decide) (by decide +kernel)⟩

/-- **p. 307** (§. 14): the series of the table, `a = 2`, `b = 1, …, 10`, first seven terms. -/
@[euler "E558, 307"]
theorem table_fourteen_series :
    (List.range' 1 10).map (fun b ↦ (List.range 7).map (progression 2 b 0)) =
      [[1, 3, 6, 10, 15, 21, 28], [1, 3, 7, 13, 21, 31, 43], [1, 3, 8, 16, 27, 41, 58],
        [1, 3, 9, 19, 33, 51, 73], [1, 3, 10, 22, 39, 61, 88], [1, 3, 11, 25, 45, 71, 103],
        [1, 3, 12, 28, 51, 81, 118], [1, 3, 13, 31, 57, 91, 133],
        [1, 3, 14, 34, 63, 101, 148], [1, 3, 15, 37, 69, 111, 163]] := by
  decide +kernel

/-- **p. 307** (§. 14): the values of `Θ` for `b = 1, …, 10` up to `200`: `3, 4, 4, 5, 5, 6, 6,
6, 7, 7` (Euler prints `5, 5, 6` for `b = 6, 7, 9`). -/
@[euler "E558, 307"]
theorem table_fourteen :
    ThetaUpTo (progression 2 1 0) 200 3 ∧ ThetaUpTo (progression 2 2 0) 200 4 ∧
      ThetaUpTo (progression 2 3 0) 200 4 ∧ ThetaUpTo (progression 2 4 0) 200 5 ∧
      ThetaUpTo (progression 2 5 0) 200 5 ∧ ThetaUpTo (progression 2 6 0) 200 6 ∧
      ThetaUpTo (progression 2 7 0) 200 6 ∧ ThetaUpTo (progression 2 8 0) 200 6 ∧
      ThetaUpTo (progression 2 9 0) 200 7 ∧ ThetaUpTo (progression 2 10 0) 200 7 :=
  ⟨thetaUpTo_of_bits (progression_mono 2 1 0) (M := 19) (w := 5) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 2 0) (M := 14) (w := 12) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 3 0) (M := 12) (w := 13) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 4 0) (M := 10) (w := 17) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 5 0) (M := 10) (w := 18) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 6 0) (M := 9) (w := 66) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 7 0) (M := 8) (w := 23) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 8 0) (M := 8) (w := 24) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 9 0) (M := 7) (w := 61) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (progression_mono 2 10 0) (M := 7) (w := 29) (by decide +kernel)
      (by decide) (by decide +kernel)⟩

/-- **p. 307** (§. 14): Euler's values for `b = 6`, `7`, `9` are too small: five terms of
`1, 3, 11, 25, 45, …` do not make `66 = 45 + 11 + 3 + 3 + 3 + 1`, five of `1, 3, 12, 28, …` do not
make `23`, six of `1, 3, 14, 34, …` do not make `61`. -/
@[euler "E558, 307"]
theorem table_fourteen_misprints :
    ¬ Suffices (progression 2 6 0) 5 ∧ ¬ Suffices (progression 2 7 0) 5 ∧
      ¬ Suffices (progression 2 9 0) 6 :=
  ⟨fun h ↦ not_rep_of_bits (progression_mono 2 6 0) (M := 6) (by decide +kernel)
      (by decide +kernel) (h 66),
    fun h ↦ not_rep_of_bits (progression_mono 2 7 0) (M := 3) (by decide +kernel)
      (by decide +kernel) (h 23),
    fun h ↦ not_rep_of_bits (progression_mono 2 9 0) (M := 4) (by decide +kernel)
      (by decide +kernel) (h 61)⟩

/-- **p. 307** (§. 14): for `b = 100`, the series `1, 3, 105, 307, 609, 1011, 1513, 2115` and
`Θ = 37` up to `1011`, against `53` by the rule. -/
@[euler "E558, 307"]
theorem table_fourteen_b100 :
    (List.range 8).map (progression 2 100 0) = [1, 3, 105, 307, 609, 1011, 1513, 2115] ∧
      ThetaUpTo (progression 2 100 0) 1011 37 :=
  ⟨by decide +kernel,
    thetaUpTo_of_bits (progression_mono 2 100 0) (M := 6) (w := 209) (by decide +kernel)
      (by decide) (by decide +kernel)⟩

/-! ### Page 308: the third order, §§. 16–17 -/

/-- **p. 308** (§. 16): `a = 2`, `c = 1`, `b = 6`: the series `1, 3, 11, 26, 49, 81, 123, 176,
241`; the rule gives `4`, but `21` is a sum of five terms and not of four. Up to `200`, `Θ = 6`
(`68`). -/
@[euler "E558, 308"]
theorem section_sixteen :
    (List.range 9).map (progression 2 6 1) = [1, 3, 11, 26, 49, 81, 123, 176, 241] ∧
      ¬ Rep (progression 2 6 1) 4 21 ∧ Rep (progression 2 6 1) 5 21 ∧
      ThetaUpTo (progression 2 6 1) 200 6 :=
  ⟨by decide +kernel,
    not_rep_of_bits (progression_mono 2 6 1) (M := 3) (by decide +kernel) (by decide +kernel),
    ⟨[2, 1, 1, 1, 0], by decide, by decide +kernel⟩,
    thetaUpTo_of_bits (progression_mono 2 6 1) (M := 8) (w := 68) (by decide +kernel)
      (by decide) (by decide +kernel)⟩

/-- **p. 308** (§. 17): `a = 2`, `b = 1`, `c = 10`: the series `1, 3, 6, 20, 55, 121, 228`; the
rule gives `9`, and `Θ` is not « at most `6` »: `109 = 55 + 20 + 20 + 6 + 6 + 1 + 1` is not a sum
of six terms. Up to `300`, `Θ = 7`. -/
@[euler "E558, 308"]
theorem section_seventeen :
    (List.range 7).map (progression 2 1 10) = [1, 3, 6, 20, 55, 121, 228] ∧
      ¬ Suffices (progression 2 1 10) 6 ∧ Rep (progression 2 1 10) 7 109 ∧
      ThetaUpTo (progression 2 1 10) 300 7 :=
  ⟨by decide +kernel,
    fun h ↦ not_rep_of_bits (progression_mono 2 1 10) (M := 5) (by decide +kernel)
      (by decide +kernel) (h 109),
    ⟨[4, 3, 3, 2, 2, 0, 0], by decide, by decide +kernel⟩,
    thetaUpTo_of_bits (progression_mono 2 1 10) (M := 7) (w := 109) (by decide +kernel)
      (by decide) (by decide +kernel)⟩

/-! ### Page 309: geometric, Wallis's and Fibonacci's progressions -/

/-- Every number below `mⁿ` is a sum of at most `(m − 1)n` powers `1, m, …, mⁿ⁻¹`: its digits
in base `m`. -/
theorem rep_pow_lt {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∀ x < m ^ n, Rep (m ^ ·) ((m - 1) * n) x := by
  induction n with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst this
    exact ⟨[], Nat.zero_le _, rfl⟩
  | succ n ih =>
    intro x hx
    have hpos : 0 < m ^ n := pow_pos hm n
    rw [pow_succ] at hx
    have hq : x / m ^ n < m := Nat.div_lt_of_lt_mul hx
    obtain ⟨l, hl, hs⟩ := ih (x % m ^ n) (Nat.mod_lt x hpos)
    refine ⟨List.replicate (x / m ^ n) n ++ l, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate]
      calc x / m ^ n + l.length ≤ (m - 1) + (m - 1) * n := Nat.add_le_add (by omega) hl
        _ = (m - 1) * (n + 1) := by ring
    · rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate_nat, hs]
      exact Nat.div_add_mod' x (m ^ n)

/-- **p. 309** (§. 19): in the progression `1, m, m², …`, every number up to `mⁿ` is a sum of at
most `(m − 1)n` terms (`n` for the double progression, `2n` for the triple). -/
@[euler "E558, 309"]
theorem power_upTo {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∀ x ≤ m ^ n, Rep (m ^ ·) ((m - 1) * n) x := by
  intro x hx
  rcases lt_or_eq_of_le hx with hx | rfl
  · exact rep_pow_lt (by omega) n x hx
  · exact rep_mono (k := 1) (Nat.mul_pos (by omega) hn) ⟨[n], le_rfl, by simp⟩

theorem pow_mono {m : ℕ} (hm : 1 ≤ m) : Monotone (m ^ · : ℕ → ℕ) :=
  fun _ _ h ↦ Nat.pow_le_pow_right hm h

/-- **p. 309** (§. 19): `Θ = 5` up to `2⁵` (`31` needs five terms), `Θ = 6` up to `3³` (`26`)
and up to `4²` (`15`): `(m − 1)n` is reached. -/
@[euler "E558, 309"]
theorem powers :
    ThetaUpTo (2 ^ ·) 32 5 ∧ ThetaUpTo (3 ^ ·) 27 6 ∧ ThetaUpTo (4 ^ ·) 16 6 :=
  ⟨thetaUpTo_of_bits (pow_mono (by norm_num)) (M := 6) (w := 31) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (pow_mono (by norm_num)) (M := 4) (w := 26) (by decide +kernel)
      (by decide) (by decide +kernel),
    thetaUpTo_of_bits (pow_mono (by norm_num)) (M := 3) (w := 15) (by decide +kernel)
      (by decide) (by decide +kernel)⟩

/-- **p. 309** (§. 19): in Wallis's progression `1, 2, 6, 24, 120, …`, `Θ = 3` up to `6`, `6`
up to `24`, `10` up to `120`: `n(n − 1)/2` for `n = 3, 4, 5`. -/
@[euler "E558, 309"]
theorem wallis :
    ThetaUpTo (fun i ↦ (i + 1).factorial) 6 3 ∧ ThetaUpTo (fun i ↦ (i + 1).factorial) 24 6 ∧
      ThetaUpTo (fun i ↦ (i + 1).factorial) 120 10 := by
  have ha : Monotone (fun i ↦ (i + 1).factorial) :=
    fun _ _ h ↦ Nat.factorial_le (Nat.succ_le_succ h)
  exact ⟨thetaUpTo_of_bits ha (M := 3) (w := 5) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits ha (M := 4) (w := 23) (by decide +kernel) (by decide) (by decide +kernel),
    thetaUpTo_of_bits ha (M := 5) (w := 119) (by decide +kernel) (by decide)
      (by decide +kernel)⟩

/-- **p. 309** (§. 20): in `1, 2, 3, 5, 8, 13, 21, 34, 55` (index `0, …, 8`), `Θ = n/2` rounded
up, up to the term of index `n`: `3` up to `21` (`n = 6`), `4` up to `34` (`n = 7`), `4` up to
`55` (`n = 8`). -/
@[euler "E558, 309"]
theorem fibonacci :
    ThetaUpTo (fun i ↦ Nat.fib (i + 2)) 21 3 ∧ ThetaUpTo (fun i ↦ Nat.fib (i + 2)) 34 4 ∧
      ThetaUpTo (fun i ↦ Nat.fib (i + 2)) 55 4 := by
  have ha : Monotone (fun i ↦ Nat.fib (i + 2)) :=
    fun _ _ h ↦ Nat.fib_mono (Nat.add_le_add_right h 2)
  exact ⟨thetaUpTo_of_bits ha (M := 7) (w := 12) (by decide +kernel) (by decide)
      (by decide +kernel),
    thetaUpTo_of_bits ha (M := 8) (w := 33) (by decide +kernel) (by decide) (by decide +kernel),
    thetaUpTo_of_bits ha (M := 9) (w := 33) (by decide +kernel) (by decide)
      (by decide +kernel)⟩

end Euler.E558
