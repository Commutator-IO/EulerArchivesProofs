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
# Euler, E101: logarithms from ratios near 1, and roots from recurrent series (§§ 123, 335–342)

Leonhard Euler, « Introductio in analysin infinitorum », tomus primus, Lausanne 1748, pp. 90–91 and
276–284.

**What the pages state.** § 123: the series for `log ((1 + x)/(1 − x))` with `x = 1/5`, `1/7`,
`1/9` gives the logarithms of `3/2`, `4/3`, `5/4`, and sums of these give the logarithms of `2`,
`3`, `4`, `5`, `6`, `8`, `9`, `10`; `x = 1/99` gives that of `50/49`, whence `log 7`. The table has
25 decimals. §§ 335–338, after Daniel Bernoulli: if one root of an equation is greater in absolute
value than all the others, it is the limit of the quotient of consecutive terms of a recurrent
series. Examples: `xx = 3x + 1`, the sine of `10°`, `x³ − x² − 5x + 5 = 0`.

**What this file proves.** The sums of logarithms (`combinations`), and that the table is right to
one unit of the 25th decimal (`table`), except `log 7`, which is too great by more than `10⁻²²`
(`table_seven`). The limit of the quotient, for any number of roots (`dominant`), and for
`xx = 3x + 1` (`example_one`, `example_one_value`). In the second example the value `311/1791` is
less than the sine of `10°`, not greater as printed (`example_two`). For `x³ − x² − 5x + 5` the
quotient has no limit, as Euler says, while that of the alternate terms is `5` (`no_limit`,
`alternate`).

**A gap.** P. 299: a fraction may be farther than the one before it (`page_299`).

**Two more slips.** P. 193: a factor `α` too many (`page_193`, proved in general). P. 286: `−517`
for `−417` (`page_286`).

**Examples III and IV (pp. 281–283).** The series of Example III are right (`example_three_series`),
and their quotients give `−0,957` and `−0,918`, far from `−sin 70°`, as Euler says
(`example_three`). The series of Example IV is right too (`example_four_series`), and it gives
`sin 70°` to seven figures, not to the last of the eight printed (`example_four`).

**Limits.** Simple real roots only in `dominant`.
-/

namespace Euler.E101

open Real Filter Topology

/-- The bounds of the series of § 123 for `log ((1 + x)/(1 − x))`, cut after `n` terms. -/
theorem bounds {x y : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (hy : (1 + x) / (1 - x) = y) (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1) ≤ log y ∧
      log y ≤ 2 * ((∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) +
        x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  have a := sum_range_le_log_div h0 h1 n
  have b := log_div_le_sum_range_add h0 h1 n
  rw [hy] at a b
  constructor <;> linarith

/-- § 123. The logarithms of the whole numbers from those of `3/2`, `4/3`, `5/4` and `50/49`. -/
@[euler "E101, 91"]
theorem combinations :
    log 2 = log (3 / 2) + log (4 / 3) ∧ log 3 = log (3 / 2) + log 2 ∧ log 4 = 2 * log 2 ∧
      log 5 = log (5 / 4) + log 4 ∧ log 6 = log 2 + log 3 ∧ log 8 = 3 * log 2 ∧
      log 9 = 2 * log 3 ∧ log 10 = log 2 + log 5 ∧
      log 7 = (2 * log 5 + log 2 - log (50 / 49)) / 2 := by
  have h32 : log (3 / 2) = log 3 - log 2 := log_div (by norm_num) (by norm_num)
  have h43 : log (4 / 3) = log 4 - log 3 := log_div (by norm_num) (by norm_num)
  have h54 : log (5 / 4) = log 5 - log 4 := log_div (by norm_num) (by norm_num)
  have h50 : log (50 / 49) = log 50 - log 49 := log_div (by norm_num) (by norm_num)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have h6 : log 6 = log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have h9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
  have h10 : log 10 = log 2 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h49 : log 49 = 2 * log 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, log_pow]; norm_num
  have h50' : log 50 = 2 * log 5 + log 2 := by
    rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  refine ⟨?_, ?_, h4, ?_, h6, h8, h9, h10, ?_⟩ <;> linarith

/-- The logarithm of `3/2`, from `x = 1/5`. -/
theorem log_three_halves :
    |log (3 / 2) - 0.40546510810816438197801311546| < 1 / 10 ^ 28 := by
  have h := bounds (x := 1 / 5) (y := 3 / 2) (by norm_num) (by norm_num) (by norm_num) 20
  norm_num [Finset.sum_range_succ] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- The logarithm of `4/3`, from `x = 1/7`. -/
theorem log_four_thirds :
    |log (4 / 3) - 0.28768207245178092743921900599| < 1 / 10 ^ 28 := by
  have h := bounds (x := 1 / 7) (y := 4 / 3) (by norm_num) (by norm_num) (by norm_num) 17
  norm_num [Finset.sum_range_succ] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- The logarithm of `5/4`, from `x = 1/9`. -/
theorem log_five_fourths :
    |log (5 / 4) - 0.22314355131420975576629509031| < 1 / 10 ^ 28 := by
  have h := bounds (x := 1 / 9) (y := 5 / 4) (by norm_num) (by norm_num) (by norm_num) 15
  norm_num [Finset.sum_range_succ] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- The logarithm of `50/49`, from `x = 1/99`. -/
theorem log_fifty :
    |log (50 / 49) - 0.02020270731751944840804530102| < 1 / 10 ^ 28 := by
  have h := bounds (x := 1 / 99) (y := 50 / 49) (by norm_num) (by norm_num) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at h
  rw [abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- § 123. The table of logarithms is right to one unit of the 25th decimal. -/
@[euler "E101, 91"]
theorem table :
    |log 2 - 0.6931471805599453094172321| < 1 / 10 ^ 25 ∧
    |log 3 - 1.0986122886681096913952452| < 1 / 10 ^ 25 ∧
    |log 4 - 1.3862943611198906188344642| < 1 / 10 ^ 25 ∧
    |log 5 - 1.6094379124341003746007593| < 1 / 10 ^ 25 ∧
    |log 6 - 1.7917594692280550008124773| < 1 / 10 ^ 25 ∧
    |log 8 - 2.0794415416798359282516964| < 1 / 10 ^ 25 ∧
    |log 9 - 2.1972245773362193827904905| < 1 / 10 ^ 25 ∧
    |log 10 - 2.3025850929940456840179914| < 1 / 10 ^ 25 := by
  obtain ⟨h2, h3, h4, h5, h6, h8, h9, h10, -⟩ := combinations
  have a := abs_lt.1 log_three_halves
  have b := abs_lt.1 log_four_thirds
  have c := abs_lt.1 log_five_fourths
  norm_num at a b c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;>
    linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- § 123. The last figures of `log 7` are `53527`, and not `54639` as printed. -/
@[euler "E101, 91"]
theorem table_seven : |log 7 - 1.9459101490553133051053527| < 1 / 10 ^ 25 ∧
    1 / 10 ^ 22 < 1.9459101490553133051054639 - log 7 := by
  obtain ⟨h2, h3, h4, h5, h6, h8, h9, h10, h7⟩ := combinations
  have a := abs_lt.1 log_three_halves
  have b := abs_lt.1 log_four_thirds
  have c := abs_lt.1 log_five_fourths
  have d := abs_lt.1 log_fifty
  norm_num at a b c d
  refine ⟨?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]
  · linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

/-- §§ 334–335. If `r j` is greater in absolute value than the other roots, and its coefficient is
not zero, the quotient of consecutive terms of the recurrent series tends to `r j`. -/
@[euler "E101, 277–278"]
theorem dominant {ι : Type*} (s : Finset ι) (c r : ι → ℝ) {j : ι} (hj : j ∈ s) (hc : c j ≠ 0)
    (h0 : r j ≠ 0) (h : ∀ i ∈ s, i ≠ j → |r i| < |r j|) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ s, c i * r i ^ (n + 1)) / ∑ i ∈ s, c i * r i ^ n) atTop
      (𝓝 (r j)) := by
  classical
  have key : Tendsto (fun n : ℕ ↦ ∑ i ∈ s, c i * (r i / r j) ^ n) atTop (𝓝 (c j)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∑ i ∈ s, c i * (r i / r j) ^ n) atTop
        (𝓝 (∑ i ∈ s, if i = j then c i else 0)) := by
      refine tendsto_finsetSum _ fun i hi ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [div_self h0]
      · have h2 : |r i / r j| < 1 := by
          rw [abs_div, div_lt_one (abs_pos.2 h0)]
          exact h i hi hij
        simpa [hij] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h2).const_mul (c i)
    simpa [Finset.sum_ite_eq', hj] using h1
  have hs : ∀ n : ℕ, ∑ i ∈ s, c i * r i ^ n = r j ^ n * ∑ i ∈ s, c i * (r i / r j) ^ n := by
    intro n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow]
    field_simp
  have h3 := ((key.comp (tendsto_add_atTop_nat 1)).div key hc).const_mul (r j)
  rw [div_self hc, mul_one] at h3
  refine h3.congr fun n ↦ ?_
  simp only [Function.comp_apply, Pi.div_apply]
  rw [hs n, hs (n + 1), pow_succ, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero n h0), mul_div_assoc]

/-- The recurrent series `1, 2, 7, 23, 76, …` of the first example. -/
def ser : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n + 2 => 3 * ser (n + 1) + ser n

theorem ser_eq (n : ℕ) : ser n = (13 + √13) / 26 * ((3 + √13) / 2) ^ n +
    (13 - √13) / 26 * ((3 - √13) / 2) ^ n := by
  have h13 : √13 ^ 2 = 13 := sq_sqrt (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero => simp only [ser, pow_zero]; ring
  | one => simp only [ser, pow_one]; linear_combination (-1 / 26) * h13
  | more n h1 h2 =>
    rw [ser, h1, h2]
    linear_combination (-(13 + √13) / 26 * ((3 + √13) / 2) ^ n / 4 -
      (13 - √13) / 26 * ((3 - √13) / 2) ^ n / 4) * h13

/-- Example I. The quotients tend to the greatest root of `xx − 3x − 1 = 0`. -/
@[euler "E101, 280"]
theorem example_one : Tendsto (fun n ↦ ser (n + 1) / ser n) atTop (𝓝 ((3 + √13) / 2)) := by
  have hp : 0 < √13 := sqrt_pos.2 (by norm_num)
  have h := dominant (Finset.univ : Finset (Fin 2)) ![(13 + √13) / 26, (13 - √13) / 26]
    ![(3 + √13) / 2, (3 - √13) / 2] (j := 0) (Finset.mem_univ _)
    (by simp only [Matrix.cons_val_zero]; positivity)
    (by simp only [Matrix.cons_val_zero]; positivity) (by
      intro i _ hi
      fin_cases i
      · exact absurd rfl hi
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        rw [abs_of_pos (by positivity : 0 < (3 + √13) / 2), abs_lt]
        constructor <;> linarith)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← ser_eq] using h

/-- Example I. The terms printed, and the error of `2738/829`, less than two millionths. -/
@[euler "E101, 280"]
theorem example_one_value :
    ser 2 = 7 ∧ ser 3 = 23 ∧ ser 4 = 76 ∧ ser 5 = 251 ∧ ser 6 = 829 ∧ ser 7 = 2738 ∧
      0 < (3 + √13) / 2 - 2738 / 829 ∧ (3 + √13) / 2 - 2738 / 829 < 2 / 10 ^ 6 := by
  have h1 : (3.60555127 : ℝ) < √13 := lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √13 < 3.60555128 := by rw [sqrt_lt' (by norm_num)]; norm_num
  norm_num [ser]
  constructor <;> linarith

/-- Example II. The root found, `311/1791`, is less than the sine of `10°`; the page has it greater.
The second value, `199/1146`, is nearer. -/
@[euler "E101, 281"]
theorem example_two :
    2 / 10 ^ 6 < sin (π / 18) - 311 / 1791 ∧ sin (π / 18) - 311 / 1791 < 3 / 10 ^ 6 ∧
      0 < sin (π / 18) - 199 / 1146 ∧ sin (π / 18) - 199 / 1146 < 1 / 10 ^ 6 := by
  have h3 := sin_three_mul (π / 18)
  rw [show 3 * (π / 18) = π / 6 by ring, sin_pi_div_six] at h3
  have hpos : 0 < sin (π / 18) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hle : sin (π / 18) ≤ 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith [pi_pos])
  generalize sin (π / 18) = x at *
  have lo : (0.17364817 : ℝ) < x := by
    by_contra hx
    push Not at hx
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (x + 0.17364817)), mul_pos hpos hpos,
      mul_nonneg (sub_nonneg.2 hx) hpos.le]
  have hi : x < 0.17364819 := by
    by_contra hx
    push Not at hx
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hle),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hle)) hpos.le]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The recurrent series `1, 2, 3, 8, 13, 38, …` of § 342, for `x³ − x² − 5x + 5 = 0`. -/
def alt : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | n + 3 => alt (n + 2) + 5 * alt (n + 1) - 5 * alt n

theorem alt_eq (k : ℕ) : alt (2 * k) = (5 ^ k + 1) / 2 ∧ alt (2 * k + 1) = (3 * 5 ^ k + 1) / 2 := by
  suffices h : alt (2 * k) = (5 ^ k + 1) / 2 ∧ alt (2 * k + 1) = (3 * 5 ^ k + 1) / 2 ∧
      alt (2 * k + 2) = (5 ^ (k + 1) + 1) / 2 from ⟨h.1, h.2.1⟩
  induction k with
  | zero => norm_num [alt]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have h3 : alt (2 * k + 3) = (3 * 5 ^ (k + 1) + 1) / 2 := by
      rw [alt, h0, h1, h2]; ring
    refine ⟨h2, h3, ?_⟩
    change alt (2 * k + 1 + 3) = _
    rw [alt, show 2 * k + 1 + 2 = 2 * k + 3 by ring, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
      h1, h2, h3]
    ring

/-- § 342. The quotient of alternate terms tends to `5`, the square of the root. -/
@[euler "E101, 284"]
theorem alternate : Tendsto (fun k ↦ alt (2 * (k + 1)) / alt (2 * k)) atTop (𝓝 5) := by
  have h5 : Tendsto (fun k : ℕ ↦ ((5 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).inv_tendsto_atTop
  have h := (h5.const_add 5).div (h5.const_add 1) (by norm_num)
  norm_num at h
  refine h.congr fun k ↦ ?_
  rw [(alt_eq _).1, (alt_eq _).1]
  have : (0 : ℝ) < 5 ^ k := by positivity
  simp only [Pi.div_apply]
  field_simp
  ring

/-- § 342. The quotient of consecutive terms has no limit. -/
@[euler "E101, 284"]
theorem no_limit : ¬ ∃ L, Tendsto (fun n ↦ alt (n + 1) / alt n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h5 : Tendsto (fun k : ℕ ↦ ((5 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).inv_tendsto_atTop
  have e : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have o : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp e
  have h1 : Tendsto (fun k : ℕ ↦ (3 + ((5 : ℝ) ^ k)⁻¹) / (1 + ((5 : ℝ) ^ k)⁻¹)) atTop
      (𝓝 ((3 + 0) / (1 + 0))) := (h5.const_add 3).div (h5.const_add 1) (by norm_num)
  have h2 : Tendsto (fun k : ℕ ↦ (5 + ((5 : ℝ) ^ k)⁻¹) / (3 + ((5 : ℝ) ^ k)⁻¹)) atTop
      (𝓝 ((5 + 0) / (3 + 0))) := (h5.const_add 5).div (h5.const_add 3) (by norm_num)
  have e1 := tendsto_nhds_unique (hL.comp e) (h1.congr fun k ↦ by
    have : (0 : ℝ) < 5 ^ k := by positivity
    simp only [Function.comp_apply]
    rw [(alt_eq _).1, (alt_eq _).2]
    field_simp)
  have e2 := tendsto_nhds_unique (hL.comp o) (h2.congr fun k ↦ by
    have : (0 : ℝ) < 5 ^ k := by positivity
    simp only [Function.comp_apply]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, (alt_eq _).1, (alt_eq _).2]
    field_simp
    ring)
  rw [e1] at e2
  norm_num at e2

/-- **p. 299, § 362**: each fraction is said to come closer than all before it, with any numerators.
For `x = 0 + 1/(1 + 100/1)` the fractions are `0` and then `1`, which is farther. -/
@[euler "E101, 299"]
theorem page_299 : let x : ℚ := 0 + 1 / (1 + 100 / 1); |x - 0| < |x - (0 + 1 / 1)| := by
  norm_num [abs_of_neg]

/-- A recurring series with the scale of relation `α`, `−β`, from `A` and `B`. -/
def rec (α β A B : ℚ) : ℕ → ℚ
  | 0 => A
  | 1 => B
  | n + 2 => α * rec α β A B (n + 1) - β * rec α β A B n

/-- The rule for two places of the series, of which § 229 is a case. -/
theorem rec_add (α β A B : ℚ) (m n : ℕ) :
    (B ^ 2 - α * A * B + β * A ^ 2) * rec α β A B (n + m + 1) =
      -β * B * rec α β A B n * rec α β A B m +
      β * A * (rec α β A B n * rec α β A B (m + 1) + rec α β A B (n + 1) * rec α β A B m) +
      (B - α * A) * rec α β A B (n + 1) * rec α β A B (m + 1) := by
  induction m generalizing n with
  | zero => simp only [add_zero, rec]; ring
  | succ m ih =>
    have h := ih (n + 1)
    rw [show n + (m + 1) + 1 = n + 1 + m + 1 by ring, h]
    simp only [rec]
    ring

/-- **p. 193, § 229**, corrected: the coefficient `Y` of the place `2n + 1`, from `P` and `Q`. The
page has `α(B − αA)` in place of `B − αA`. -/
@[euler "E101, 193"]
theorem page_193 (α β A B : ℚ) (n : ℕ) :
    (B ^ 2 - α * A * B + β * A ^ 2) * rec α β A B (2 * n + 1) =
      -β * B * rec α β A B n ^ 2 + 2 * β * A * rec α β A B n * rec α β A B (n + 1) +
      (B - α * A) * rec α β A B (n + 1) ^ 2 := by
  rw [show 2 * n + 1 = n + n + 1 by ring, rec_add]
  ring

/-- **p. 193, § 229**: `α = 5`, `β = 2`, `A = 3`, `B = 7`, `n = 1`, where the page does not give the
term `131`. -/
@[euler "E101, 193"]
theorem page_193_false : rec 5 2 3 7 3 = 131 ∧
    (7 ^ 2 - 5 * 3 * 7 + 2 * 3 ^ 2 : ℚ) * 131 ≠
      -2 * 7 * 7 ^ 2 + 2 * 2 * 3 * 7 * 29 + 5 * (7 - 5 * 3) * 29 ^ 2 := by
  norm_num [rec]

/-- The series of p. 286: each term is `3` times the last but one, less the one before that. -/
def cubic : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | n + 3 => 3 * cubic (n + 1) - cubic n

/-- **p. 286, § 345**: the terms. The page has `−517` for `−417`, and goes on with it. -/
@[euler "E101, 286"]
theorem page_286 : (List.range 16).map cubic =
    [1, 0, 3, -1, 9, -6, 28, -27, 90, -109, 297, -417, 1000, -1548, 3417, -5644] := by
  decide +kernel

/-- The sine of `70°` lies between `0,939692620` and `0,939692621`. -/
theorem sin_seventy :
    0.939692620 < sin (7 * π / 18) ∧ sin (7 * π / 18) < 0.939692621 := by
  have h3 := sin_three_mul (7 * π / 18)
  rw [show 3 * (7 * π / 18) = π / 6 + π by ring, sin_add_pi, sin_pi_div_six] at h3
  have hlo : 1 / 2 < sin (7 * π / 18) := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith [pi_pos])
  have hle := sin_le_one (7 * π / 18)
  generalize sin (7 * π / 18) = x at *
  constructor
  · by_contra hx
    push Not at hx
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hlo.le),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hlo.le)) (sub_nonneg.2 hlo.le)]
  · by_contra hx
    push Not at hx
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hlo.le),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hlo.le)) (sub_nonneg.2 hlo.le)]

/-- The recurrent series with the scale `0, 3, −1`, from three given terms. -/
def scale3 (a b c : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | 2 => c
  | n + 3 => 3 * scale3 a b c (n + 1) - scale3 a b c n

/-- **Example III** (pp. 281–282): the two series for `y³ − 3y + 1 = 0`. -/
@[euler "E101, 281, 282"]
theorem example_three_series :
    (List.range 13).map (scale3 1 1 1) = [1, 1, 1, 2, 2, 5, 4, 13, 7, 35, 8, 98, -11] ∧
    (List.range 11).map (scale3 1 (-2) 4) = [1, -2, 4, -7, 14, -25, 49, -89, 172, -316, 605] := by
  decide

/-- **Example III**: the quotients `−605/632` and `−79/86` are far from `−sin 70°`. -/
@[euler "E101, 282"]
theorem example_three :
    0.017 < |(-605 / 632 : ℝ) - -sin (7 * π / 18)| ∧
      0.02 < |(-79 / 86 : ℝ) - -sin (7 * π / 18)| := by
  obtain ⟨h1, h2⟩ := sin_seventy
  constructor <;> rw [lt_abs] <;> [right; left] <;> linarith

/-- The recurrent series with the scale `9, −6, +1`. -/
def scale4 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => 9 * scale4 (n + 2) - 6 * scale4 (n + 1) + scale4 n

/-- **Example IV** (p. 283): the series for `z³ − 6zz + 9z − 1 = 0`. -/
@[euler "E101, 283"]
theorem example_four_series :
    (List.range 9).map scale4 = [1, 1, 1, 4, 31, 256, 2122, 17593, 145861] := by
  decide

/-- **Example IV**: `1 − ½·17593/145861` is less than `sin 70°` by more than `3` and less than `4`
units of the eighth decimal; the printed `0,93969258` differs from it in the last figure. -/
@[euler "E101, 283"]
theorem example_four :
    3 / 10 ^ 8 < sin (7 * π / 18) - (1 - 17593 / (2 * 145861)) ∧
      sin (7 * π / 18) - (1 - 17593 / (2 * 145861)) < 4 / 10 ^ 8 ∧
      4 / 10 ^ 8 < sin (7 * π / 18) - 0.93969258 := by
  obtain ⟨h1, h2⟩ := sin_seventy
  norm_num
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Euler.E101
