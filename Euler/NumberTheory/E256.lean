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
# Euler, E256: a warning against induction (§ 56, pp. 222–223)

Leonhard Euler, « Specimen de usu observationum in mathesi pura », Novi Commentarii academiae
scientiarum Petropolitanae 6 (1756/57, printed 1761), pp. 185–230.

**What the pages state.** If one prime `p` is of the form `faa + gbb`, it does not follow that every
prime `4fgn + p` is of this form: `67 = 5·9 + 22·1`, but `947 = 4·5·22·2 + 67` is a prime that is
not of the form `5aa + 22bb`.

**What this file proves.** The example is right (`example_947`), so the general statement is false
(`induction_false`). Euler nevertheless proposed it to Lagrange as a theorem in January 1770, for
`mxx + nyy` (E822, p. 573).

**Two slips.** Theorem 10, p. 215: a number that is `2aa + bb` in one way only, `a` and `b` prime to
each other, is said to be prime; it fails for `6`, `22` and `34` (`theorem_ten_fails`), and needs
the number to be odd. Theorem 12, p. 223, for the numbers `8n + 1` and `8n + 3`, leaves out that
`a` and `b` are prime to each other, and fails for `25` and `75` (`theorem_twelve_fails`).
-/

namespace Euler.E256

/-- **pp. 222–223**: `67 = 5·3² + 22·1²` and `947 = 4·5·22·2 + 67` are primes, and `947` is not of
the form `5aa + 22bb`. -/
@[euler "E256, 222–223"]
theorem example_947 : (67 : ℕ).Prime ∧ (947 : ℕ).Prime ∧ 67 = 5 * 3 ^ 2 + 22 * 1 ^ 2 ∧
    947 = 4 * 5 * 22 * 2 + 67 ∧ ∀ a b : ℤ, 5 * a ^ 2 + 22 * b ^ 2 ≠ 947 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun a b h ↦ ?_⟩
  have h1 : b < 7 := by nlinarith [sq_nonneg a]
  have h2 : -7 < b := by nlinarith [sq_nonneg a]
  have h3 : a < 14 := by nlinarith [sq_nonneg b]
  have h4 : -14 < a := by nlinarith [sq_nonneg b]
  interval_cases b <;> interval_cases a <;> norm_num at h

/-- **p. 222**: it is false that, when a prime `p` is of the form `faa + gbb`, every prime
`4fgn + p` is of the same form. -/
@[euler "E256, 222–223", euler "E822, 573"]
theorem induction_false : ¬ ∀ f g p n q : ℕ, p.Prime → q.Prime → q = 4 * f * g * n + p →
    (∃ a b : ℤ, (p : ℤ) = f * a ^ 2 + g * b ^ 2) →
      ∃ a b : ℤ, (q : ℤ) = f * a ^ 2 + g * b ^ 2 := by
  intro H
  obtain ⟨a, b, h⟩ := H 5 22 67 2 947 example_947.1 example_947.2.1 (by norm_num)
    ⟨3, 1, by norm_num⟩
  exact example_947.2.2.2.2 a b (by exact_mod_cast h.symm)

/-- **p. 215, theorem 10**: `6 = 2·1² + 2²`, `22 = 2·3² + 2²` and `34 = 2·3² + 4²` in one way only,
the two roots being prime to each other. -/
@[euler "E256, 215"]
theorem theorem_ten_fails : ∀ x ∈ [(6, 1, 2), (22, 3, 2), (34, 3, 4)],
    x.1 = 2 * x.2.1 ^ 2 + x.2.2 ^ 2 ∧ Nat.gcd x.2.1 x.2.2 = 1 ∧
      (∀ a < x.1, ∀ b < x.1, x.1 = 2 * a ^ 2 + b ^ 2 → a = x.2.1 ∧ b = x.2.2) ∧
      2 ∣ x.1 ∧ 2 < x.1 := by
  decide +kernel

/-- **p. 223, theorem 12**: `25 = 2·0² + 5²` is `8·3 + 1`, `75 = 2·5² + 5²` is `8·9 + 3`; each is of
the form in one way only, and is not prime. -/
@[euler "E256, 223"]
theorem theorem_twelve_fails : (25 = 8 * 3 + 1 ∧ 75 = 8 * 9 + 3) ∧
    (∀ a b : ℕ, 25 = 2 * a ^ 2 + b ^ 2 ↔ a = 0 ∧ b = 5) ∧
    (∀ a b : ℕ, 75 = 2 * a ^ 2 + b ^ 2 ↔ a = 5 ∧ b = 5) ∧ ¬ (25 : ℕ).Prime ∧ ¬ (75 : ℕ).Prime := by
  refine ⟨by norm_num, fun a b => ⟨fun h => ?_, ?_⟩, fun a b => ⟨fun h => ?_, ?_⟩, by norm_num,
    by norm_num⟩
  · have ha : a < 4 := by nlinarith
    have hb : b < 6 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · rintro ⟨rfl, rfl⟩
    norm_num
  · have ha : a < 7 := by nlinarith
    have hb : b < 9 := by nlinarith
    interval_cases a <;> interval_cases b <;> omega
  · rintro ⟨rfl, rfl⟩
    norm_num

end Euler.E256
