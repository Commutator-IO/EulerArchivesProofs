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
# Euler, E36: a number with given remainders for given divisors (pp. 46–66)

Leonhard Euler, « Solutio problematis arithmetici de inveniendo numero, qui per datos numeros
divisus relinquat data residua », Commentarii academiae scientiarum Petropolitanae 7 (1740),
pp. 46–66.

**What the pages state.** Pages 47–48 (§. 3): the numbers leaving `p` when divided by `a` are the
`m a + p`. Pages 48–50 (§§. 4–7): for two divisors `a > b`, put `v = p − q` and look for `m` with
`b ∣ m a + v`; dividing successively `a = α b + c`, `b = β c + d`, `c = γ d + e`, … (the scheme
of the greatest common divisor), one stops at the first remainder dividing `v`. Pages 50–52
(§§. 8–9): the tables of `m` and of `z = m a + p` at each stop: if `v / c` is an integer,
`m = −v/c`; if `v / d`, `m = +β v/d`; …, the coefficients `1, β, βγ + 1, βγδ + δ + β, …` each
the preceding times the next quotient plus the one before; and `z = q + v`, `q − (bv/c) α`,
`q + (bv/d)(αβ + 1)`, `q − (bv/e)(αβγ + α + γ)`, … Pages 52–53 (§. 10): the rule: with
`Q = v / (remainder)`, the last term of the series `1, α, αβ + 1, αβγ + α + γ, …`, with the sign of
the alternation `+ − + − …`, times `Q` and `b`, plus `q`, is a number sought. Pages 53–54 (§. 11):
adding multiples of the least common multiple `M` of `a` and `b` gives all of them. Page 54
(§. 12): `103 → 87`, `57 → 25` gives `25 − 57 · 279`, the least being `1735`. Pages 54–55 (§. 13):
`41 → 10`, `29 → 28` (taking the remainder `−1`) gives `666`. Page 56 (§. 14): reducing the product
modulo `a` gives the least number directly (`−279 ≡ 30`, `25 + 57 · 30 = 1735`). Pages 56–57
(§. 15): `24 → 13`, `15 → 9` has no solution; there is one exactly when the greatest common divisor
of `a` and `b` divides `v`. Pages 57–58 (§. 16): the rule as an alternating series
`z = q + a b v (1/ab − 1/bc + 1/cd − …)`, stopped when `v` is divisible by a factor of the
denominator; `16 → 1`, `9 → 7` gives `−47`, the least being `97`. Pages 58–60 (§§. 17–20): for
`b = a − 1`, `z = p − a p + a q`; Stifel's rule `b² p + (b + 1) q` for the divisors `b + 1` and `b`;
the rule of §. 19 and its example `100 → 75`, `101 → 37`, giving `3875`; for `nb + 1` and `b`,
`z = (nb + 1) q − n b p`. Pages 60–61 (§. 21): equal remainders `p` for any number of divisors
amount to the remainder `p` for their least common multiple. Pages 61–62 (§§. 22–23): the problem
`2, 3, 4, 5, 6 → 1`, `7 → 0` gives `301`, and `2, …, 6 → 1, …, 5`, `7 → 0` gives `119`. Pages 62–65
(§§. 25–27): `7 → 6`, `9 → 7`, `11 → 8`, `17 → 1`, by three reductions: `34` modulo `63`, `349`
modulo `693`, `1735` modulo `11781`. Page 65 (§. 28): the year from the solar cycle `p`, the lunar
cycle `q` and the indiction `r`: the remainder of `4845 p + 4200 q + 6916 r + 3267` by `7980`;
without `3267`, the year of the Julian period. Page 66 (§. 29): for divisors `a, b, c, …` prime to
each other, `A p + B q + C r + … + m · abc…` where `A` leaves `1` divided by `a` and `0` divided by
`bc…`, and so on, these being found by the rule for two divisors.

**What this file proves.** The rule in general (`rule`, `rule_modEq`): for any integers `r j`
and `α j` with `r j = α j · r (j+1) + r (j+2)` up to the stop (so Euler's negative remainder of
§. 27, `693 = 41 · 17 − 4`, is allowed), and `p − q = Q · r (k+1)`, the number
`q + (−1)^k b P_k Q`, where `P = 1, α, αβ + 1, …` is `series α 1 (α 0)`, equals `m a + p` with
`m = (−1)^k M_k Q`, `M = 0, 1, β, βγ + 1, …` being `series α 0 1`; it is the key identity
`(−1)^k b P_k − r (k+1) = (−1)^k a M_k` (`key`). Euler's printed coefficients are checked up to
the last row of his tables (`mSeries_six`, `zSeries_five`). The alternating series of §. 16 is
proved equal to the rule in any field (`alternating`, `alternating_rule`). Every worked example is
derived from the rule applied to Euler's chain of divisions (`rule_chain`), then its least positive
solution and the form of all solutions are proved (`le_of_mod_eq_mod`, `both_iff`). The criterion
of §. 15 is `exists_iff_gcd_dvd`; the special rules of §§. 17–20 hold as identities; the year rule
of §. 28 holds for every year (`omega`); the rule of §. 29 is `several` with the existence of the
numbers `A, B, …` for pairwise coprime divisors (`exists_units`).

**Where they differ.** The transcription marks two misprints in the formulas. On p. 50 the second
line of the scheme reads `n = (A b − v)/c` for `m = (A b − v)/c`; the file uses `m`. On p. 58 the
first expression for `z` lacks the term `q = 7`: as printed it gives `−54`, not `−47`
(`ex_sixteen_misprint`; the transcription's note says `−48`); the file proves the corrected
value. Euler proves the rule by substituting step by step; here it is proved at once by induction
on the stop. The general
solutions in terms of a free integer (the first table of p. 51) are not formalised; their
particular values (the tables of p. 52) are. Mathlib has the Chinese remainder theorem
(`Nat.chineseRemainder`, `Int.modEq_and_modEq_iff_modEq_mul`); the second is used for the uniqueness
modulo `ab`, the existence being Euler's rule.
-/

namespace Euler.E036

/-! ### Page 47: one divisor -/

/-- **p. 47, §. 3.** The numbers leaving `p` when divided by `a` are exactly the `m a + p`. -/
@[euler "E36, 47"]
theorem modEq_iff_exists (a p z : ℤ) : z ≡ p [ZMOD a] ↔ ∃ m, z = m * a + p := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨-c, by linear_combination -hc⟩
  · rintro ⟨m, hm⟩
    exact ⟨-m, by linear_combination -hm⟩

/-! ### Pages 50–53: the series of the quotients and the rule -/

section Series

variable {K : Type*} [CommRing K]

/-- The series built from the quotients `α 0 = α`, `α 1 = β`, `α 2 = γ`, …: it starts `x₀, x₁`
and each term is the preceding one times the next quotient plus the one before it (p. 51). With
`x₀ = 1`, `x₁ = α` it is the series `1, α, αβ + 1, αβγ + α + γ, …` of the rule (p. 53); with
`x₀ = 0`, `x₁ = 1` it is the series `0, 1, β, βγ + 1, …` of the values of `m` (p. 51). -/
def series (α : ℕ → K) (x₀ x₁ : K) : ℕ → K
  | 0 => x₀
  | 1 => x₁
  | k + 2 => α (k + 1) * series α x₀ x₁ (k + 1) + series α x₀ x₁ k

theorem series_zero (α : ℕ → K) (x₀ x₁ : K) : series α x₀ x₁ 0 = x₀ := rfl

theorem series_one (α : ℕ → K) (x₀ x₁ : K) : series α x₀ x₁ 1 = x₁ := rfl

theorem series_add_two (α : ℕ → K) (x₀ x₁ : K) (k : ℕ) :
    series α x₀ x₁ (k + 2) = α (k + 1) * series α x₀ x₁ (k + 1) + series α x₀ x₁ k := rfl

/-- **pp. 51–52.** The coefficients of `v` in the values of `m`, as printed up to the last row:
`1, β, βγ + 1, βγδ + δ + β, βγδε + δε + βε + βγ + 1` and
`δεζ + βγδεζ + βεζ + βγζ + ζ + δ + βγδ + β`. -/
@[euler "E36, 51–52"]
theorem mSeries_six (α : ℕ → K) :
    series α 0 1 1 = 1 ∧ series α 0 1 2 = α 1 ∧ series α 0 1 3 = α 1 * α 2 + 1 ∧
    series α 0 1 4 = α 1 * α 2 * α 3 + α 3 + α 1 ∧
    series α 0 1 5 = α 1 * α 2 * α 3 * α 4 + α 3 * α 4 + α 1 * α 4 + α 1 * α 2 + 1 ∧
    series α 0 1 6 = α 3 * α 4 * α 5 + α 1 * α 2 * α 3 * α 4 * α 5 + α 1 * α 4 * α 5 +
      α 1 * α 2 * α 5 + α 5 + α 3 + α 1 * α 2 * α 3 + α 1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [series_add_two, series_zero, series_one, Nat.reduceAdd] <;> ring

/-- **pp. 52–53.** The coefficients of `bv/c, bv/d, …` in the values of `z`, as printed up to the
last row: `1, α, αβ + 1, αβγ + α + γ, αβγδ + αβ + αδ + γδ + 1` and
`αβγδε + αβγ + αβε + αδε + γδε + α + γ + ε`. -/
@[euler "E36, 52–53"]
theorem zSeries_five (α : ℕ → K) :
    series α 1 (α 0) 1 = α 0 ∧ series α 1 (α 0) 2 = α 0 * α 1 + 1 ∧
    series α 1 (α 0) 3 = α 0 * α 1 * α 2 + α 0 + α 2 ∧
    series α 1 (α 0) 4 = α 0 * α 1 * α 2 * α 3 + α 0 * α 1 + α 0 * α 3 + α 2 * α 3 + 1 ∧
    series α 1 (α 0) 5 = α 0 * α 1 * α 2 * α 3 * α 4 + α 0 * α 1 * α 2 + α 0 * α 1 * α 4 +
      α 0 * α 3 * α 4 + α 2 * α 3 * α 4 + α 0 + α 2 + α 4 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [series_add_two, series_zero, series_one, Nat.reduceAdd] <;> ring

variable {r α : ℕ → K} {a b : K}

/-- The key identity at `k` and `k + 1`, by induction. -/
theorem key_pair (ha : r 0 = a) (hb : r 1 = b) (k : ℕ)
    (hr : ∀ j < k + 1, r j = α j * r (j + 1) + r (j + 2)) :
    ((-1) ^ k * b * series α 1 (α 0) k - r (k + 1) = (-1) ^ k * a * series α 0 1 k) ∧
    ((-1) ^ (k + 1) * b * series α 1 (α 0) (k + 1) - r (k + 1 + 1) =
      (-1) ^ (k + 1) * a * series α 0 1 (k + 1)) := by
  induction k with
  | zero =>
    have h0 : r 0 = α 0 * r 1 + r 2 := hr 0 (by omega)
    refine ⟨?_, ?_⟩
    · show (-1) ^ 0 * b * 1 - r 1 = (-1) ^ 0 * a * 0
      linear_combination -hb
    · show (-1) ^ (0 + 1) * b * α 0 - r 2 = (-1) ^ (0 + 1) * a * 1
      linear_combination h0 - ha + α 0 * hb
  | succ k ih =>
    have ih' := ih fun j hj => hr j (by omega)
    have h1 : r (k + 1) = α (k + 1) * r (k + 1 + 1) + r (k + 1 + 1 + 1) := hr (k + 1) (by omega)
    refine ⟨ih'.2, ?_⟩
    show (-1) ^ (k + 1 + 1) * b *
        (α (k + 1) * series α 1 (α 0) (k + 1) + series α 1 (α 0) k) - r (k + 1 + 1 + 1) =
      (-1) ^ (k + 1 + 1) * a * (α (k + 1) * series α 0 1 (k + 1) + series α 0 1 k)
    linear_combination ih'.1 - α (k + 1) * ih'.2 + h1

/-- The identity behind the rule: `(−1)^k b P_k − r (k+1) = (−1)^k a M_k`, where `P` is the series
`1, α, αβ + 1, …` and `M` the series `0, 1, β, βγ + 1, …`, as long as the divisions
`r j = α j · r (j+1) + r (j+2)` hold for `j < k`. -/
theorem key (ha : r 0 = a) (hb : r 1 = b) (k : ℕ)
    (hr : ∀ j < k, r j = α j * r (j + 1) + r (j + 2)) :
    (-1) ^ k * b * series α 1 (α 0) k - r (k + 1) = (-1) ^ k * a * series α 0 1 k := by
  cases k with
  | zero =>
    show (-1) ^ 0 * b * 1 - r 1 = (-1) ^ 0 * a * 0
    linear_combination -hb
  | succ k => exact (key_pair ha hb k hr).2

/-- **pp. 51–53, §§. 8–10, the rule.** Divide `a = r 0` by `b = r 1`, the divisor by the
remainder, and so on, with quotients `α 0, α 1, …`; if the remainder `r (k+1)` divides
`v = p − q`, with quotient `Q`, then the number `q + (−1)^k b P_k Q` of the rule (§. 10, the
second table of p. 52) equals `m a + p` with `m = (−1)^k M_k Q` (the first table of p. 52). -/
@[euler "E36, 51–53"]
theorem rule (ha : r 0 = a) (hb : r 1 = b) {p q Q : K} (k : ℕ)
    (hr : ∀ j < k, r j = α j * r (j + 1) + r (j + 2)) (hv : p - q = Q * r (k + 1)) :
    q + (-1) ^ k * b * series α 1 (α 0) k * Q = (-1) ^ k * series α 0 1 k * Q * a + p := by
  linear_combination Q * key ha hb k hr - hv

/-- The invariant `P_{k+1} r (k+1) + P_k r (k+2) = a` of the series of the rule. -/
theorem series_mul_add (k : ℕ) (hr : ∀ j < k + 1, r j = α j * r (j + 1) + r (j + 2)) :
    series α 1 (α 0) (k + 1) * r (k + 1) + series α 1 (α 0) k * r (k + 1 + 1) = r 0 := by
  induction k with
  | zero =>
    have h0 : r 0 = α 0 * r 1 + r 2 := hr 0 (by omega)
    show α 0 * r 1 + 1 * r 2 = r 0
    linear_combination -h0
  | succ k ih =>
    have ih' := ih fun j hj => hr j (by omega)
    have h1 : r (k + 1) = α (k + 1) * r (k + 1 + 1) + r (k + 1 + 1 + 1) := hr (k + 1) (by omega)
    show (α (k + 1) * series α 1 (α 0) (k + 1) + series α 1 (α 0) k) * r (k + 1 + 1) +
      series α 1 (α 0) (k + 1) * r (k + 1 + 1 + 1) = r 0
    linear_combination ih' - series α 1 (α 0) (k + 1) * h1

end Series

/-! ### Pages 52–56: the rule for integers -/

/-- **pp. 52–53, §. 10.** The number given by the rule leaves `p` when divided by `a` and `q` when
divided by `b`. -/
@[euler "E36, 52–53"]
theorem rule_modEq {r α : ℕ → ℤ} {a b p q Q : ℤ} (ha : r 0 = a) (hb : r 1 = b) (k : ℕ)
    (hr : ∀ j < k, r j = α j * r (j + 1) + r (j + 2)) (hv : p - q = Q * r (k + 1)) :
    q + (-1) ^ k * b * series α 1 (α 0) k * Q ≡ p [ZMOD a] ∧
      q + (-1) ^ k * b * series α 1 (α 0) k * Q ≡ q [ZMOD b] := by
  have h := rule ha hb k hr hv
  exact ⟨Int.modEq_iff_dvd.2 ⟨-((-1) ^ k * series α 0 1 k * Q), by linear_combination -h⟩,
    Int.modEq_iff_dvd.2 ⟨-((-1) ^ k * series α 1 (α 0) k * Q), by ring⟩⟩

/-- The rule on a finite chain of divisions, for the worked examples: `rs = [a, b, c, …]` the
divisors and remainders, `qs = [α, β, …]` the quotients. -/
theorem rule_chain (rs qs : List ℤ) (k : ℕ) {a b p q Q z : ℤ}
    (hchain : ∀ j < k, rs.getD j 0 = qs.getD j 0 * rs.getD (j + 1) 0 + rs.getD (j + 2) 0)
    (hv : p - q = Q * rs.getD (k + 1) 0) (ha : rs.getD 0 0 = a) (hb : rs.getD 1 0 = b)
    (hz : z = q + (-1) ^ k * b * series (fun j => qs.getD j 0) 1 (qs.getD 0 0) k * Q) :
    z ≡ p [ZMOD a] ∧ z ≡ q [ZMOD b] := by
  subst hz
  exact rule_modEq (r := fun j => rs.getD j 0) (α := fun j => qs.getD j 0) ha hb k hchain hv

/-- **pp. 53–54, §. 11.** Given one solution `z`, the solutions are the numbers congruent to `z`
modulo the least common multiple of `a` and `b`. -/
@[euler "E36, 53–54"]
theorem modEq_both_iff {a b p q z z' : ℤ} (hp : z ≡ p [ZMOD a]) (hq : z ≡ q [ZMOD b]) :
    (z' ≡ p [ZMOD a] ∧ z' ≡ q [ZMOD b]) ↔ z' ≡ z [ZMOD lcm a b] := by
  constructor
  · rintro ⟨h1, h2⟩
    exact Int.modEq_iff_dvd.2 (lcm_dvd_iff.2
      ⟨Int.modEq_iff_dvd.1 (h1.trans hp.symm), Int.modEq_iff_dvd.1 (h2.trans hq.symm)⟩)
  · intro h
    have h' := lcm_dvd_iff.1 (Int.modEq_iff_dvd.1 h)
    exact ⟨(Int.modEq_iff_dvd.2 h'.1).trans hp, (Int.modEq_iff_dvd.2 h'.2).trans hq⟩

/-- §. 11 for coprime divisors, as used in the examples: all solutions are `m a b + z₀`. -/
theorem both_iff {a b p q z₀ : ℤ} (hab : a.natAbs.Coprime b.natAbs) (hp : z₀ ≡ p [ZMOD a])
    (hq : z₀ ≡ q [ZMOD b]) (z : ℤ) :
    (z ≡ p [ZMOD a] ∧ z ≡ q [ZMOD b]) ↔ ∃ m, z = m * (a * b) + z₀ :=
  (and_congr ⟨fun h => h.trans hp.symm, fun h => h.trans hp⟩
    ⟨fun h => h.trans hq.symm, fun h => h.trans hq⟩).trans
    ((Int.modEq_and_modEq_iff_modEq_mul hab).trans (modEq_iff_exists _ _ _))

/-- A solution below `a b`, for coprime `a` and `b`, is the least natural number that is one. -/
theorem le_of_mod_eq_mod {a b z n : ℕ} (hab : a.Coprime b) (hz : z < a * b)
    (ha : n % a = z % a) (hb : n % b = z % b) : z ≤ n := by
  have h : n ≡ z [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨ha, hb⟩
  have h' : n % (a * b) = z % (a * b) := h
  have := Nat.mod_le n (a * b)
  rw [h', Nat.mod_eq_of_lt hz] at this
  exact this

/-- **p. 54, §. 12.** `103 → 87`, `57 → 25`: the divisions `103 = 1 · 57 + 46`, `57 = 1 · 46 + 11`,
`46 = 4 · 11 + 2`, `Q = 62 / 2 = 31`, the series `1, 1, 2, 9` with the sign `−`, give
`25 − 57 · 279`. -/
@[euler "E36, 54"]
theorem ex_twelve : (25 - 57 * 279 : ℤ) ≡ 87 [ZMOD 103] ∧ (25 - 57 * 279 : ℤ) ≡ 25 [ZMOD 57] :=
  rule_chain [103, 57, 46, 11, 2] [1, 1, 4] 3 (Q := 31) (by decide) (by decide) rfl rfl
    (by decide)

/-- **p. 54, §. 12.** Adding `3 · 57 · 103` gives `1735`, the least number sought. -/
@[euler "E36, 54"]
theorem ex_twelve_least : (25 - 57 * 279 + 3 * 57 * 103 : ℤ) = 1735 ∧
    1735 % 103 = 87 ∧ 1735 % 57 = 25 ∧ ∀ n : ℕ, n % 103 = 87 → n % 57 = 25 → 1735 ≤ n :=
  ⟨by norm_num, by norm_num, by norm_num, fun _ ha hb =>
    le_of_mod_eq_mod (by decide) (by decide) (ha.trans (by norm_num)) (hb.trans (by norm_num))⟩

/-- **p. 54, §. 12.** All the numbers sought are `m · 103 · 57 + 1735`. -/
@[euler "E36, 54"]
theorem ex_twelve_all (z : ℤ) :
    (z ≡ 87 [ZMOD 103] ∧ z ≡ 25 [ZMOD 57]) ↔ ∃ m, z = m * (103 * 57) + 1735 :=
  both_iff (by decide) (by decide) (by decide) z

/-- **pp. 54–55, §. 13.** `41 → 10`, `29 → 28`, taking the remainder `−1` for `29`: the divisions
`41 = 1 · 29 + 12`, `29 = 2 · 12 + 5`, `12 = 2 · 5 + 2`, `5 = 2 · 2 + 1`, `Q = 11`, the series
`1, 1, 3, 7, 17` with the sign `+`, give `−1 + 29 · 187`. -/
@[euler "E36, 54–55"]
theorem ex_thirteen :
    (-1 + 29 * 187 : ℤ) ≡ 10 [ZMOD 41] ∧ (-1 + 29 * 187 : ℤ) ≡ 28 [ZMOD 29] := by
  obtain ⟨h1, h2⟩ := rule_chain [41, 29, 12, 5, 2, 1] [1, 2, 2, 2] 4 (a := 41) (b := 29)
    (p := 10) (q := -1) (Q := 11) (z := -1 + 29 * 187) (by decide) (by decide) rfl rfl (by decide)
  exact ⟨h1, h2.trans (by decide)⟩

/-- **p. 55, §. 13.** Subtracting `29 · 4 · 41` gives `666`, and all the numbers sought are
`m · 41 · 29 + 666`. -/
@[euler "E36, 55"]
theorem ex_thirteen_least : (-1 + 29 * 187 - 29 * 4 * 41 : ℤ) = 666 ∧
    (∀ n : ℕ, n % 41 = 10 → n % 29 = 28 → 666 ≤ n) ∧
    ∀ z : ℤ, (z ≡ 10 [ZMOD 41] ∧ z ≡ 28 [ZMOD 29]) ↔ ∃ m, z = m * (41 * 29) + 666 :=
  ⟨by norm_num, fun _ ha hb =>
    le_of_mod_eq_mod (by decide) (by decide) (ha.trans (by norm_num)) (hb.trans (by norm_num)),
    both_iff (by decide) (by decide) (by decide)⟩

/-- **p. 56, §. 14.** The shortcut: reduce the product modulo the larger divisor `a`; with
`0 ≤ q < b`, the number `q + b (x mod a)` lies in `[0, a b)` and is congruent to `q + b x` modulo
`a b`, so it is the least number sought. -/
@[euler "E36, 56"]
theorem compendium {a b q : ℤ} (x : ℤ) (ha : 0 < a) (hq : 0 ≤ q) (hqb : q < b) :
    0 ≤ q + b * (x % a) ∧ q + b * (x % a) < a * b ∧
      q + b * (x % a) ≡ q + b * x [ZMOD a * b] := by
  have h0 : 0 ≤ x % a := Int.emod_nonneg x ha.ne'
  have h1 : x % a ≤ a - 1 := by have := Int.emod_lt_of_pos x ha; omega
  have hb : 0 ≤ b := by omega
  refine ⟨add_nonneg hq (mul_nonneg hb h0), ?_, Int.modEq_iff_dvd.2 ⟨x / a, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_left h1 hb
    linarith
  · rw [Int.emod_def]
    ring

/-- **p. 56, §. 14.** In §. 12, `−279` divided by `103` with the quotient `−3` leaves `30`, and
`25 + 57 · 30 = 1735`. -/
@[euler "E36, 56"]
theorem ex_fourteen : (-279 : ℤ) % 103 = 30 ∧ (25 + 57 * 30 : ℤ) = 1735 := by decide

/-! ### Pages 56–58: when there is no solution; the alternating series -/

/-- **pp. 56–57, §. 15.** No number leaves `13` divided by `24` and `9` divided by `15`: it would
be divisible by `3` by the second condition and not by the first. -/
@[euler "E36, 56–57"]
theorem ex_fifteen : ¬ ∃ z : ℤ, z ≡ 13 [ZMOD 24] ∧ z ≡ 9 [ZMOD 15] := by
  rintro ⟨z, h1, h2⟩
  have h : (13 : ℤ) ≡ 9 [ZMOD 3] :=
    ((h1.of_dvd (by norm_num : (3 : ℤ) ∣ 24)).symm).trans (h2.of_dvd (by norm_num))
  exact absurd h (by decide)

/-- **p. 57, §. 15.** The criterion: there is a number leaving `p` divided by `a` and `q` divided
by `b` exactly when the greatest common divisor of `a` and `b` divides `v = p − q`. -/
@[euler "E36, 57"]
theorem exists_iff_gcd_dvd (a b p q : ℤ) :
    (∃ z, z ≡ p [ZMOD a] ∧ z ≡ q [ZMOD b]) ↔ (Int.gcd a b : ℤ) ∣ p - q := by
  constructor
  · rintro ⟨z, h1, h2⟩
    have e : p - q = (z - q) - (z - p) := by ring
    rw [e]
    exact dvd_sub ((Int.gcd_dvd_right a b).trans (Int.modEq_iff_dvd.1 h2.symm))
      ((Int.gcd_dvd_left a b).trans (Int.modEq_iff_dvd.1 h1.symm))
  · rintro ⟨t, ht⟩
    have hg := Int.gcd_eq_gcd_ab a b
    refine ⟨p - a * Int.gcdA a b * t, Int.modEq_iff_dvd.2 ⟨Int.gcdA a b * t, by ring⟩,
      Int.modEq_iff_dvd.2 ⟨-(Int.gcdB a b * t), ?_⟩⟩
    rw [hg] at ht
    linear_combination -ht

/-- **pp. 57–58, §. 16.** The alternating series: `a (1/ab − 1/bc + 1/cd − …)`, stopped at the
term `± 1 / (r k · r (k+1))`, equals `(−1)^k P_k / r (k+1)`, the coefficient of the rule. -/
theorem alternating {K : Type*} [Field K] {r α : ℕ → K} (k : ℕ)
    (hr : ∀ j < k, r j = α j * r (j + 1) + r (j + 2)) (hne : ∀ j ≤ k + 1, r j ≠ 0) :
    r 0 * ∑ j ∈ Finset.range (k + 1), (-1) ^ j / (r j * r (j + 1)) =
      (-1) ^ k * series α 1 (α 0) k / r (k + 1) := by
  induction k with
  | zero =>
    have h0 : r 0 ≠ 0 := hne 0 (by omega)
    have h1 : r 1 ≠ 0 := hne 1 (by omega)
    simp only [zero_add, Finset.sum_range_one, pow_zero, series_zero]
    rw [mul_one_div, div_eq_div_iff (mul_ne_zero h0 h1) h1]
    ring
  | succ k ih =>
    have ih' := ih (fun j hj => hr j (by omega)) (fun j hj => hne j (by omega))
    have inv := series_mul_add (α := α) k hr
    have h1 : r (k + 1) ≠ 0 := hne (k + 1) (by omega)
    have h2 : r (k + 1 + 1) ≠ 0 := hne (k + 1 + 1) (by omega)
    rw [Finset.sum_range_succ, mul_add, ih', mul_div_assoc',
      div_add_div _ _ h1 (mul_ne_zero h1 h2),
      div_eq_div_iff (mul_ne_zero h1 (mul_ne_zero h1 h2)) h2]
    linear_combination (-1) ^ k * r (k + 1) * r (k + 1 + 1) * inv

/-- **pp. 57–58, §. 16.** Euler's form: `z = q + a b v (1/ab − 1/bc + 1/cd − …)` is the number
`q + (−1)^k b P_k (v / r (k+1))` of the rule. -/
@[euler "E36, 57–58"]
theorem alternating_rule {K : Type*} [Field K] {r α : ℕ → K} (k : ℕ)
    (hr : ∀ j < k, r j = α j * r (j + 1) + r (j + 2)) (hne : ∀ j ≤ k + 1, r j ≠ 0) (q v : K) :
    q + r 0 * r 1 * v * ∑ j ∈ Finset.range (k + 1), (-1) ^ j / (r j * r (j + 1)) =
      q + (-1) ^ k * r 1 * series α 1 (α 0) k * (v / r (k + 1)) := by
  have h := alternating k hr hne
  calc q + r 0 * r 1 * v * ∑ j ∈ Finset.range (k + 1), (-1) ^ j / (r j * r (j + 1))
      = q + r 1 * v * (r 0 * ∑ j ∈ Finset.range (k + 1), (-1) ^ j / (r j * r (j + 1))) := by
        ring
    _ = q + (-1) ^ k * r 1 * series α 1 (α 0) k * (v / r (k + 1)) := by
        rw [h]
        ring

/-- **p. 58, §. 16.** `16 → 1`, `9 → 7`, `v = −6`: the divisions `16 = 1 · 9 + 7`,
`9 = 1 · 7 + 2`, and `2` divides `6`, give `z = 7 − 6 · 9 · 16 (1/(16·9) − 1/(9·7) + 1/(7·2))
= −47`, which is also the rule `7 + 9 · 2 · (−3)`. -/
@[euler "E36, 58"]
theorem ex_sixteen : (7 - 6 * 9 * 16 * (1 / (16 * 9) - 1 / (9 * 7) + 1 / (7 * 2)) : ℚ) = -47 ∧
    (-47 : ℤ) ≡ 1 [ZMOD 16] ∧ (-47 : ℤ) ≡ 7 [ZMOD 9] :=
  ⟨by norm_num, rule_chain [16, 9, 7, 2] [1, 1] 2 (Q := -3) (by decide) (by decide) rfl rfl
    (by decide)⟩

/-- **p. 58.** The misprint: the first expression for `z`, printed without the term `q = 7`,
gives `−54`. -/
theorem ex_sixteen_misprint :
    (-6 * 9 * 16 * (1 / (16 * 9) - 1 / (9 * 7) + 1 / (7 * 2)) : ℚ) = -54 := by norm_num

/-- **p. 58, §. 16.** All the numbers sought are `m · 144 + 97`, the least being `97`. -/
@[euler "E36, 58"]
theorem ex_sixteen_least : (∀ n : ℕ, n % 16 = 1 → n % 9 = 7 → 97 ≤ n) ∧
    ∀ z : ℤ, (z ≡ 1 [ZMOD 16] ∧ z ≡ 7 [ZMOD 9]) ↔ ∃ m, z = m * (16 * 9) + 97 :=
  ⟨fun _ ha hb =>
    le_of_mod_eq_mod (by decide) (by decide) (ha.trans (by norm_num)) (hb.trans (by norm_num)),
    both_iff (by decide) (by decide) (by decide)⟩

/-! ### Pages 58–61: particular cases -/

/-- **pp. 58–59, §. 17.** For the divisors `a` and `b = a − 1`: `z = p − a v = p − a p + a q`. -/
@[euler "E36, 58–59"]
theorem pred_divisor (a p q : ℤ) :
    p - a * (p - q) ≡ p [ZMOD a] ∧ p - a * (p - q) ≡ q [ZMOD a - 1] :=
  ⟨Int.modEq_iff_dvd.2 ⟨p - q, by ring⟩, Int.modEq_iff_dvd.2 ⟨p - q, by ring⟩⟩

/-- **p. 59, §. 18.** Stifel's rule: for the remainder `p` by `b + 1` and `q` by `b`, the number
`b² p + (b + 1) q` (to be reduced modulo `b² + b`). -/
@[euler "E36, 59"]
theorem stifel (b p q : ℤ) :
    b ^ 2 * p + (b + 1) * q ≡ p [ZMOD b + 1] ∧ b ^ 2 * p + (b + 1) * q ≡ q [ZMOD b] :=
  ⟨Int.modEq_iff_dvd.2 ⟨p * (1 - b) - q, by ring⟩, Int.modEq_iff_dvd.2 ⟨-(b * p) - q, by ring⟩⟩

/-- **pp. 59–60, §. 19.** The rule of §. 19: `(b + 1) q + (b² + b) − b p`. -/
@[euler "E36, 59–60"]
theorem nineteen (b p q : ℤ) :
    (b + 1) * q + (b ^ 2 + b) - b * p ≡ p [ZMOD b + 1] ∧
      (b + 1) * q + (b ^ 2 + b) - b * p ≡ q [ZMOD b] :=
  ⟨Int.modEq_iff_dvd.2 ⟨p - q - b, by ring⟩, Int.modEq_iff_dvd.2 ⟨p - q - b - 1, by ring⟩⟩

/-- **p. 60, §. 19.** `100 → 75`, `101 → 37`: `10100 + 7575 − 3700 = 13975`, less `10100` gives
`3875`, the least number sought. -/
@[euler "E36, 60"]
theorem ex_nineteen : 10100 + 75 * 101 - 37 * 100 = 13975 ∧ 13975 - 10100 = 3875 ∧
    3875 % 100 = 75 ∧ 3875 % 101 = 37 ∧ ∀ n : ℕ, n % 100 = 75 → n % 101 = 37 → 3875 ≤ n :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun _ ha hb =>
    le_of_mod_eq_mod (by decide) (by decide) (ha.trans (by norm_num)) (hb.trans (by norm_num))⟩

/-- **p. 60, §. 20.** For the divisors `b` and `nb + 1`: `z = (nb + 1) q − n b p`. -/
@[euler "E36, 60"]
theorem twenty (n b p q : ℤ) :
    (n * b + 1) * q - n * b * p ≡ p [ZMOD n * b + 1] ∧
      (n * b + 1) * q - n * b * p ≡ q [ZMOD b] :=
  ⟨Int.modEq_iff_dvd.2 ⟨p - q, by ring⟩, Int.modEq_iff_dvd.2 ⟨n * (p - q), by ring⟩⟩

/-- **pp. 60–61, §. 21.** The same remainder `p` for any number of divisors is the remainder `p`
for their least common multiple. -/
@[euler "E36, 60–61"]
theorem modEq_lcm_iff (s : Finset ℤ) (p z : ℤ) :
    (∀ d ∈ s, z ≡ p [ZMOD d]) ↔ z ≡ p [ZMOD s.lcm id] := by
  simp only [Int.modEq_iff_dvd]
  exact Finset.lcm_dvd_iff.symm

/-- **p. 61, §. 22.** Leaving `1` divided by `2, 3, 4, 5, 6` is leaving `1` divided by `60`. -/
@[euler "E36, 61"]
theorem sixty (z : ℤ) : (∀ d ∈ [2, 3, 4, 5, 6], z ≡ 1 [ZMOD d]) ↔ z ≡ 1 [ZMOD 60] := by
  constructor
  · intro h
    have h12 : z ≡ 1 [ZMOD 4 * 3] :=
      (Int.modEq_and_modEq_iff_modEq_mul (by decide)).1 ⟨h 4 (by simp), h 3 (by simp)⟩
    have h60 : (60 : ℤ) = 4 * 3 * 5 := by norm_num
    rw [h60]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by decide)).1 ⟨h12, h 5 (by simp)⟩
  · intro h d hd
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact h.of_dvd (by norm_num)

/-- **p. 61, §. 22.** `60 → 1`, `7 → 0`: the divisions `60 = 8 · 7 + 4`, `7 = 1 · 4 + 3`,
`4 = 1 · 3 + 1`, `Q = 1`, the series `1, 8, 9, 17` with the sign `−`, give `−119`; adding `420`
gives `301`, which leaves `1` divided by `2, 3, 4, 5, 6` and is divisible by `7`. -/
@[euler "E36, 61"]
theorem ex_twenty_two : ((-119 : ℤ) ≡ 1 [ZMOD 60] ∧ (-119 : ℤ) ≡ 0 [ZMOD 7]) ∧
    301 % 2 = 1 ∧ 301 % 3 = 1 ∧ 301 % 4 = 1 ∧ 301 % 5 = 1 ∧ 301 % 6 = 1 ∧ 301 % 7 = 0 ∧
    ∀ n : ℕ, n % 60 = 1 → n % 7 = 0 → 301 ≤ n :=
  ⟨rule_chain [60, 7, 4, 3, 1] [8, 1, 1] 3 (Q := 1) (by decide) (by decide) rfl rfl (by decide),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun _ ha hb =>
    le_of_mod_eq_mod (by decide) (by decide) (ha.trans (by norm_num)) (hb.trans (by norm_num))⟩

/-- **pp. 61–62, §. 23.** The remainders `1, 2, 3, 4, 5` for `2, 3, 4, 5, 6` and `0` for `7`: the
remainder `−1` for `60`, `Q = −1`, give `119`. -/
@[euler "E36, 61–62"]
theorem ex_twenty_three : ((119 : ℤ) ≡ -1 [ZMOD 60] ∧ (119 : ℤ) ≡ 0 [ZMOD 7]) ∧
    119 % 2 = 1 ∧ 119 % 3 = 2 ∧ 119 % 4 = 3 ∧ 119 % 5 = 4 ∧ 119 % 6 = 5 ∧ 119 % 7 = 0 :=
  ⟨rule_chain [60, 7, 4, 3, 1] [8, 1, 1] 3 (Q := -1) (by decide) (by decide) rfl rfl (by decide),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Pages 62–65: four divisors, by three reductions -/

/-- **pp. 62–63, §. 25.** `9 → 7`, `7 → 6`: `9 = 1 · 7 + 2`, `7 = 3 · 2 + 1`, `Q = 1`, the series
`1, 1, 4`, give `34`; all are `63 m + 34`. -/
@[euler "E36, 62–63"]
theorem ex_twenty_five : ((34 : ℤ) ≡ 7 [ZMOD 9] ∧ (34 : ℤ) ≡ 6 [ZMOD 7]) ∧
    ∀ z : ℤ, (z ≡ 7 [ZMOD 9] ∧ z ≡ 6 [ZMOD 7]) ↔ ∃ m, z = m * (9 * 7) + 34 :=
  ⟨rule_chain [9, 7, 2, 1] [1, 3] 2 (Q := 1) (by decide) (by decide) rfl rfl (by decide),
    both_iff (by decide) (by decide) (by decide)⟩

/-- **pp. 63–64, §. 26.** `63 → 34`, `11 → 8`: `63 = 5 · 11 + 8`, `11 = 1 · 8 + 3`, `8 = 2 · 3 + 2`,
`Q = 13`, the series `1, 5, 6, 17` with the sign `−`, give `8 − 13 · 17 · 11`; with `m = 4`,
`349`; all are `693 m + 349`. -/
@[euler "E36, 63–64"]
theorem ex_twenty_six : ((8 - 13 * 17 * 11 : ℤ) ≡ 34 [ZMOD 63] ∧
      (8 - 13 * 17 * 11 : ℤ) ≡ 8 [ZMOD 11]) ∧
    (4 * 63 * 11 + 8 - 13 * 17 * 11 : ℤ) = 349 ∧
    ∀ z : ℤ, (z ≡ 34 [ZMOD 63] ∧ z ≡ 8 [ZMOD 11]) ↔ ∃ m, z = m * (63 * 11) + 349 :=
  ⟨rule_chain [63, 11, 8, 3, 2] [5, 1, 2] 3 (Q := 13) (by decide) (by decide) rfl rfl (by decide),
    by norm_num, both_iff (by decide) (by decide) (by decide)⟩

/-- **pp. 64–65, §. 27.** `693 → 349`, `17 → 1`: one division with a negative remainder,
`693 = 41 · 17 − 4`, `Q = 348 / (−4) = −87`, give `1 + 41 · 87 · 17`; with `m = −5`, `1735`. -/
@[euler "E36, 64–65"]
theorem ex_twenty_seven : ((1 + 41 * 87 * 17 : ℤ) ≡ 349 [ZMOD 693] ∧
      (1 + 41 * 87 * 17 : ℤ) ≡ 1 [ZMOD 17]) ∧
    (-5 * 693 * 17 + 1 + 41 * 87 * 17 : ℤ) = 1735 :=
  ⟨rule_chain [693, 17, -4] [41] 1 (Q := -87) (by decide) (by decide) rfl rfl (by decide),
    by norm_num⟩

/-- **p. 65, §. 27.** `1735` is the least number leaving `6, 7, 8, 1` divided by `7, 9, 11, 17`, and
all of them are `11781 m + 1735`. -/
@[euler "E36, 65"]
theorem ex_twenty_seven_least : 1735 % 7 = 6 ∧ 1735 % 9 = 7 ∧ 1735 % 11 = 8 ∧ 1735 % 17 = 1 ∧
    (∀ n : ℕ, n % 7 = 6 → n % 9 = 7 → n % 11 = 8 → n % 17 = 1 → 1735 ≤ n) ∧
    ∀ z : ℤ, (z ≡ 349 [ZMOD 693] ∧ z ≡ 1 [ZMOD 17]) ↔ ∃ m, z = m * (693 * 17) + 1735 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun n h7 h9 h11 h17 => ?_,
    both_iff (by decide) (by decide) (by decide)⟩
  have h63 : n ≡ 1735 [MOD 7 * 9] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).1
    ⟨h7.trans (by norm_num), h9.trans (by norm_num)⟩
  have h693 : n ≡ 1735 [MOD 7 * 9 * 11] := (Nat.modEq_and_modEq_iff_modEq_mul (by decide)).1
    ⟨h63, h11.trans (by norm_num)⟩
  exact le_of_mod_eq_mod (b := 17) (by decide) (by decide) h693 (h17.trans (by norm_num))

/-! ### Page 65: the chronological rule -/

/-- **p. 65, §. 28.** The year from the solar cycle (the remainder of the year plus `9` by `28`),
the lunar cycle (the year plus `1` by `19`) and the indiction (the year plus `3` by `15`): the
remainder of `4845 p + 4200 q + 6916 r + 3267` by `7980`. -/
@[euler "E36, 65"]
theorem chronology (y : ℕ) :
    (4845 * ((y + 9) % 28) + 4200 * ((y + 1) % 19) + 6916 * ((y + 3) % 15) + 3267) % 7980 =
      y % 7980 := by
  omega

/-- **p. 65, §. 28.** For a year below `7980`, the rule gives the year itself. -/
@[euler "E36, 65"]
theorem chronology_year {y : ℕ} (hy : y < 7980) :
    (4845 * ((y + 9) % 28) + 4200 * ((y + 1) % 19) + 6916 * ((y + 3) % 15) + 3267) % 7980 = y := by
  rw [chronology, Nat.mod_eq_of_lt hy]

/-- **p. 65, §. 28.** Without `3267`, the year of the Julian period, the Christian year plus
`4713`. -/
@[euler "E36, 65"]
theorem chronology_julian (y : ℕ) :
    (4845 * ((y + 9) % 28) + 4200 * ((y + 1) % 19) + 6916 * ((y + 3) % 15)) % 7980 =
      (y + 4713) % 7980 := by
  omega

/-- **p. 65, §. 28.** Each multiplier leaves `1` divided by its own cycle, `0` by the two others.
-/
@[euler "E36, 65"]
theorem chronology_multipliers : 4845 % 28 = 1 ∧ 4845 % 19 = 0 ∧ 4845 % 15 = 0 ∧
    4200 % 28 = 0 ∧ 4200 % 19 = 1 ∧ 4200 % 15 = 0 ∧ 6916 % 28 = 0 ∧ 6916 % 19 = 0 ∧
    6916 % 15 = 1 ∧ 28 * 19 * 15 = 7980 := by
  norm_num

/-! ### Page 66: several divisors prime to each other -/

/-- **p. 66, §. 29.** If `A` leaves `1` divided by `a` and is divisible by `b`, and so on, the
number `A p + B q + C r + … + m · abc…` leaves `p` divided by `a`, `q` divided by `b`, … -/
@[euler "E36, 66"]
theorem several {ι : Type*} [Fintype ι] [DecidableEq ι] (m e r : ι → ℤ)
    (he1 : ∀ i, e i ≡ 1 [ZMOD m i]) (he0 : ∀ i j, i ≠ j → m j ∣ e i) (t : ℤ) (j : ι) :
    ∑ i, e i * r i + t * ∏ i, m i ≡ r j [ZMOD m j] := by
  rw [Int.modEq_iff_dvd, ← Finset.add_sum_erase Finset.univ (fun i => e i * r i)
    (Finset.mem_univ j)]
  have h1 : m j ∣ (1 - e j) * r j := dvd_mul_of_dvd_left (Int.modEq_iff_dvd.1 (he1 j)) _
  have h2 : m j ∣ ∑ i ∈ Finset.univ.erase j, e i * r i :=
    Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (he0 i j (Finset.ne_of_mem_erase hi)) _
  have h3 : m j ∣ t * ∏ i, m i :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) _
  have hx : r j - (e j * r j + ∑ i ∈ Finset.univ.erase j, e i * r i + t * ∏ i, m i) =
      (1 - e j) * r j - ∑ i ∈ Finset.univ.erase j, e i * r i - t * ∏ i, m i := by ring
  rw [hx]
  exact dvd_sub (dvd_sub h1 h2) h3

/-- **p. 66, §. 29.** For divisors prime to each other, the numbers `A, B, …` exist: `A` leaving `1`
divided by `a` and divisible by the product of the others. -/
@[euler "E36, 66"]
theorem exists_units {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℤ)
    (hm : Pairwise fun i j => IsCoprime (m i) (m j)) :
    ∃ e : ι → ℤ, (∀ i, e i ≡ 1 [ZMOD m i]) ∧ ∀ i j, i ≠ j → m j ∣ e i := by
  have h : ∀ i, ∃ x, x ≡ 1 [ZMOD m i] ∧ ∏ j ∈ Finset.univ.erase i, m j ∣ x := by
    intro i
    obtain ⟨u, v, huv⟩ : IsCoprime (m i) (∏ j ∈ Finset.univ.erase i, m j) :=
      IsCoprime.prod_right fun j hj => hm (Finset.ne_of_mem_erase hj).symm
    exact ⟨v * ∏ j ∈ Finset.univ.erase i, m j,
      Int.modEq_iff_dvd.2 ⟨u, by linear_combination -huv⟩, dvd_mul_left _ _⟩
  choose e he1 he0 using h
  exact ⟨e, he1, fun i j hij =>
    (Finset.dvd_prod_of_mem m (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)).trans (he0 i)⟩

end Euler.E036
