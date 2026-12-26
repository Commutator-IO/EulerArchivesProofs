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
# Euler, E71: the leap years by a continued fraction (§ 17, pp. 114–115)

Leonhard Euler, « De fractionibus continuis dissertatio », Commentarii academiae scientiarum
Petropolitanae 9 (1744), pp. 98–137.

**What the pages state.** With a year of 365 days 5 h 49′ 8″ there should be 5237 leap years in
21600. The divisions give the quotients `4, 8, 31, 21` and the fractions `4/1`, `33/8`, `1027/249`.
The first is the Julian calendar. For a period that is a multiple of four years Euler takes
`400/97`, the Gregorian calendar, and says that no shorter period gives a closer correction. With
one leap year less in 21600 years the agreement is complete.

**What this file proves.** The continued fraction and the fractions drawn from it (`fraction`). The
Gregorian rule has one leap year too many in 21600 years (`gregorian`). Euler's remark on the
shorter periods is false: `8` leap years in `33`, his own third fraction, or `32` in `132`, come
nearer (`nearer`), and nothing up to 400 years comes nearer than these (`best`). The remark is true
of the fractions that are too great (`best_above`).

**Limits.** The length of the year is Euler's.
-/

namespace Euler.E071

/-- The part of a day by which Euler's year exceeds 365 days. -/
def excess : ℚ := (5 * 3600 + 49 * 60 + 8) / 86400

theorem excess_eq : excess = 5237 / 21600 := by norm_num [excess]

/-- § 17. The continued fraction with the quotients `4, 8, 31, 21`, and the fractions that come from
it. -/
@[euler "E71, 114"]
theorem fraction : excess⁻¹ = 4 + 1 / (8 + 1 / (31 + 1 / 21)) ∧
    (4 + 1 / 8 : ℚ) = 33 / 8 ∧ (4 + 1 / (8 + 1 / 31) : ℚ) = 1027 / 249 := by
  norm_num [excess_eq]

/-- § 17. The Gregorian rule makes one leap year too many in 21600 years. -/
@[euler "E71, 115"]
theorem gregorian : (97 / 400 : ℚ) * 21600 = excess * 21600 + 1 := by
  norm_num [excess_eq]

/-- § 17. `8` leap years in `33`, or `32` in `132`, come nearer than `97` in `400`. -/
@[euler "E71, 115"]
theorem nearer : |(8 / 33 : ℚ) - excess| < |97 / 400 - excess| ∧ (32 / 132 : ℚ) = 8 / 33 := by
  rw [excess_eq]
  norm_num [abs_of_pos, abs_of_neg]

/-- No rule with a period of at most 400 years comes nearer than `8` leap years in `33`. -/
@[euler "E71, 115"]
theorem best {p q : ℕ} (hq : 0 < q) (hq' : q ≤ 400) :
    |(8 / 33 : ℚ) - excess| ≤ |(p : ℚ) / q - excess| := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have key : ∀ q ∈ Finset.Icc 1 400, 7 * q ≤ 11 * (5237 * q % 21600) ∧
      7 * q ≤ 11 * (21600 - 5237 * q % 21600) := by decide +kernel
  obtain ⟨h1, h2⟩ := key q (Finset.mem_Icc.2 ⟨hq, hq'⟩)
  have hs := lt_or_ge (5237 * q / 21600) p
  have e : (7 * q : ℤ) ≤ 11 * |(21600 * p - 5237 * q : ℤ)| := by
    rcases le_total (21600 * p : ℤ) (5237 * q) with h | h
    · rw [abs_of_nonpos (by linarith)]
      rcases hs with hs | hs <;> omega
    · rw [abs_of_nonneg (by linarith)]
      rcases hs with hs | hs <;> omega
  have e' : (7 * q : ℚ) ≤ 11 * |(21600 * p - 5237 * q : ℚ)| := by exact_mod_cast e
  rw [excess_eq, show (8 / 33 : ℚ) - 5237 / 21600 = -(7 / 237600) by norm_num, abs_neg,
    abs_of_pos (by norm_num : (0 : ℚ) < 7 / 237600),
    show (p : ℚ) / q - 5237 / 21600 = (21600 * p - 5237 * q) / (21600 * q) by field_simp,
    abs_div, abs_of_pos (by positivity : (0 : ℚ) < 21600 * q), le_div_iff₀ (by positivity)]
  linarith

/-- Among the rules that are too great, with a period of at most 400 years, none comes nearer than
`97` leap years in `400`. -/
@[euler "E71, 115"]
theorem best_above {p q : ℕ} (hq : 0 < q) (hq' : q ≤ 400) (h : excess ≤ p / q) :
    (97 / 400 : ℚ) ≤ p / q := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  rw [excess_eq, div_le_div_iff₀ (by norm_num) hq0] at h
  rw [div_le_div_iff₀ (by norm_num) hq0]
  have h' : 5237 * q ≤ p * 21600 := by exact_mod_cast h
  have key : ∀ q ∈ Finset.Icc 1 400, 97 * q ≤ 400 * ((5237 * q + 21599) / 21600) := by
    decide +kernel
  have h1 := key q (Finset.mem_Icc.2 ⟨hq, hq'⟩)
  have h2 : (5237 * q + 21599) / 21600 ≤ p := by omega
  have : 97 * q ≤ p * 400 := by omega
  exact_mod_cast this

end Euler.E071
