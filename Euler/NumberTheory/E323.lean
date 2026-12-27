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
# Euler, E323: the equation pp − 61qq = 1 (§§ 10 and 37–39, pp. 34–35 and 59–61)

Leonhard Euler, « De usu novi algorithmi in problemate Pelliano solvendo », Novi Commentarii
academiae scientiarum Petropolitanae 11 (1765, printed 1767), pp. 28–66.

**What the pages state.** The partial quotients of `√61` read the same backwards, so one may stop
half-way: the fractions `164/21` and `453/58` give `x = 58·453 + 21·164 = 29718` and
`y = 58² + 21² = 3805`, with `xx − 61yy = −1`; then `p = 2xx + 1 = 1766319049` and
`q = 2xy = 226153980`.

**What this file proves.** These equations (`sixty_one`), and the general step from a solution of
`xx − lyy = −1` to one of `pp − lqq = 1` (`double`).

**Two slips.** P. 63: the numbers for `l = 367` are wrong (`three_sixty_seven`). P. 64: for `l = 53`
the last doubling was forgotten (`fifty_three`).

**The least numbers.** `1766319049` and `226153980` for `61`, `66249` and `9100` for `53`,
`19019995568` and `992835687` for `367` are the least that satisfy (`least_sixty_one`,
`least_fifty_three`, `least_three_sixty_seven`).
-/

namespace Euler.E323

/-- **p. 59, § 37**: if `xx − lyy = −1`, then `p = 2xx + 1`, `q = 2xy` give `pp − lqq = 1`. -/
@[euler "E323, 59"]
theorem double {l x y : ℤ} (h : x ^ 2 - l * y ^ 2 = -1) :
    (2 * x ^ 2 + 1) ^ 2 - l * (2 * x * y) ^ 2 = 1 := by
  linear_combination 4 * x ^ 2 * h

/-- **pp. 34–35 and 59–61**: Euler's numbers for `l = 61`. -/
@[euler "E323, 34–35, 59–61"]
theorem sixty_one : (58 * 453 + 21 * 164 : ℤ) = 29718 ∧ (58 ^ 2 + 21 ^ 2 : ℤ) = 3805 ∧
    (29718 : ℤ) ^ 2 - 61 * 3805 ^ 2 = -1 ∧ 2 * (29718 : ℤ) ^ 2 + 1 = 1766319049 ∧
    2 * (29718 : ℤ) * 3805 = 226153980 ∧
    (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1 := by
  norm_num

/-- **pp. 63–64**: for `pp = 367qq + 1` the numbers of the page are wrong, and others satisfy. -/
@[euler "E323, 63"]
theorem three_sixty_seven : (110413985786 : ℤ) ^ 2 ≠ 367 * 5763448635 ^ 2 + 1 ∧
    (19019995568 : ℤ) ^ 2 = 367 * 992835687 ^ 2 + 1 := by
  norm_num

/-- **p. 64**: the entry `53` of the table. The page has `182² + 1` in place of `2·182² + 1`. -/
@[euler "E323, 64"]
theorem fifty_three : (33125 : ℤ) ^ 2 ≠ 53 * 9100 ^ 2 + 1 ∧ (33125 : ℤ) = 182 ^ 2 + 1 ∧
    (2 * 182 ^ 2 + 1 : ℤ) = 66249 ∧ (66249 : ℤ) ^ 2 = 53 * 9100 ^ 2 + 1 := by
  norm_num

open Pell in
/-- A solution is the least when no number up to `B` that divides its `y` gives another. -/
theorem least {d X Y k B : ℤ} (hd : 0 < d) (h : X ^ 2 = d * Y ^ 2 + 1) (hX : 1 < X) (hY : 0 < Y)
    (hk : 0 < k) (hkd : k ^ 2 ≤ d) (hB : Y < 2 * k * (B + 1) ^ 2) (hB0 : 0 ≤ B)
    (hs : ∀ y, 0 < y → y ≤ B → y ∣ Y → ¬ IsSquare (d * y ^ 2 + 1)) {x y : ℤ} (hx : 1 < x)
    (hy : 0 < y) (hxy : x ^ 2 = d * y ^ 2 + 1) : X ≤ x ∧ Y ≤ y := by
  let b : Solution₁ d := Solution₁.mk X Y (by linear_combination h)
  let c : Solution₁ d := Solution₁.mk x y (by linear_combination hxy)
  have hns : ¬ IsSquare d := (exists_iff_not_isSquare hd).1
    ⟨X, Y, by linear_combination h, hY.ne'⟩
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare hd hns
  obtain ⟨n, hn⟩ := ha.eq_pow_of_nonneg (a := b) (show 0 < X by linarith) hY.le
  have hdvd : ∀ m : ℕ, a.y ∣ (a ^ m).y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Solution₁.y_mul]
      exact dvd_add (dvd_mul_left _ _) (ih.mul_right _)
  have hYn : Y = (a ^ n).y := congrArg Solution₁.y hn
  have hle : n ≤ 1 := by
    by_contra hlt
    have h2 : (a ^ 2).y ≤ (a ^ n).y := by
      have := ha.y_strictMono.monotone (show ((2 : ℕ) : ℤ) ≤ (n : ℤ) by exact_mod_cast (by omega))
      simpa only [zpow_natCast] using this
    rw [← hYn, sq, Solution₁.y_mul] at h2
    have hay := ha.2.1
    have hax := ha.1
    have hkx : k * a.y < a.x := by
      refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
      have := a.prop
      nlinarith [mul_le_mul_of_nonneg_right hkd (sq_nonneg a.y)]
    have hyB : a.y ≤ B := by
      by_contra hlt
      have h3 : (B + 1) ^ 2 ≤ a.y ^ 2 := pow_le_pow_left₀ (by linarith) (by omega) 2
      nlinarith [mul_lt_mul_of_pos_right hkx hay, mul_le_mul_of_nonneg_left h3 hk.le]
    exact hs a.y hay hyB (hYn ▸ hdvd n) ⟨a.x, by linear_combination -a.prop⟩
  have hb : b = a := by
    interval_cases n
    · rw [pow_zero] at hYn
      simp [hYn] at hY
    · rw [hn, pow_one]
  have h1 := ha.x_le_x (a := c) hx
  have h2 := ha.y_le_y (a := c) hx hy
  rw [← hb] at h1 h2
  exact ⟨h1, h2⟩

/-- The divisors of `Y` up to `B`, from a search. -/
theorem of_search {Y B : ℕ} {l : List ℕ}
    (h : ((List.range 72).all fun u ↦ (List.range 72).all fun v ↦
      Y % (72 * u + v) != 0 || 72 * u + v == 0 || l.contains (72 * u + v)) = true) (hB : B < 5184)
    {y : ℤ} (h0 : 0 < y) (h1 : y ≤ B) (h2 : y ∣ Y) : ∃ z ∈ l, y = (z : ℤ) := by
  lift y to ℕ using h0.le
  have h3 : Y % y = 0 := Nat.mod_eq_zero_of_dvd (by exact_mod_cast h2)
  have h4 : y ≠ 0 := by omega
  have := List.all_eq_true.1 (List.all_eq_true.1 h (y / 72) (List.mem_range.2 (by omega))) (y % 72)
    (List.mem_range.2 (by omega))
  rw [Nat.div_add_mod] at this
  refine ⟨y, ?_, rfl⟩
  simpa [h3, h4] using this

/-- **pp. 34–35 and 59–61**: Euler's numbers for `61` are the least. -/
@[euler "E323, 34–35, 59–61"]
theorem least_sixty_one {x y : ℤ} (hx : 1 < x) (hy : 0 < y) (h : x ^ 2 = 61 * y ^ 2 + 1) :
    1766319049 ≤ x ∧ 226153980 ≤ y := by
  refine least (k := 7) (B := 4019) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h0 h1 h2 ↦ ?_) hx hy h
  obtain ⟨w, hw, rfl⟩ := of_search (Y := 226153980) (B := 4019)
    (l := [1, 2, 3, 4, 5, 6, 9, 10, 12, 13, 15, 18, 20, 26, 30, 36, 39, 45, 52, 60, 65, 78,
      90, 117, 127, 130, 156, 180, 195, 234, 254, 260, 381, 390, 468, 508, 585, 635, 761,
      762, 780, 1143, 1170, 1270, 1522, 1524, 1651, 1905, 2283, 2286, 2340, 2540, 3044,
      3302, 3805, 3810, 4566, 4572, 4953])
    (by decide +kernel) (by norm_num) h0 h1 h2
  revert w
  norm_num

/-- **p. 64**: the least numbers for `53`. -/
@[euler "E323, 64"]
theorem least_fifty_three {x y : ℤ} (hx : 1 < x) (hy : 0 < y) (h : x ^ 2 = 53 * y ^ 2 + 1) :
    66249 ≤ x ∧ 9100 ≤ y := by
  refine least (k := 7) (B := 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h0 h1 h2 ↦ ?_) hx hy h
  interval_cases z <;> norm_num

/-- **p. 63**: the least numbers for `367`. -/
@[euler "E323, 63"]
theorem least_three_sixty_seven {x y : ℤ} (hx : 1 < x) (hy : 0 < y)
    (h : x ^ 2 = 367 * y ^ 2 + 1) : 19019995568 ≤ x ∧ 992835687 ≤ y := by
  refine least (k := 19) (B := 5112) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun z h0 h1 h2 ↦ ?_) hx hy h
  obtain ⟨w, hw, rfl⟩ := of_search (Y := 992835687) (B := 5112)
    (l := [1, 3, 23, 69, 313, 939])
    (by decide +kernel) (by norm_num) h0 h1 h2
  revert w
  norm_num

end Euler.E323
