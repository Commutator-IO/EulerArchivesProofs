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
# Euler, E485: the apogee of the Moon (§ XI, p. 41)

Leonhard Euler, « Réponse à la question proposée par l'Académie royale des sciences de Paris, pour
l'année 1770 », Recueil des pièces qui ont remporté les prix 9 (Paris 1777), pp. 1–94.

**What the page states.** The equation for `n` is
`(nn + 537,6147782)(nn + 0,3657538) = (26,7377948n − 0,0333415)(26,7377948n − 0,0333360)`, and
Euler finds `n = 13,28473`.

**What this file proves.** Between `13` and `13,3` the only root is near `13,2543` (`page_41`).
-/

namespace Euler.E485

/-- The equation of § XI. -/
def eqn (n : ℝ) : ℝ := (n ^ 2 + 537.6147782) * (n ^ 2 + 0.3657538) -
  (26.7377948 * n - 0.0333415) * (26.7377948 * n - 0.0333360)

/-- **§ XI, p. 41**: the root is between `13,254` and `13,255`. -/
@[euler "E485, 41"]
theorem page_41 : (∃ n ∈ Set.Ioo (13.254 : ℝ) 13.255, eqn n = 0) ∧
    ∀ n ∈ Set.Icc (13 : ℝ) 13.3, eqn n = 0 → n ∈ Set.Ioo (13.254 : ℝ) 13.255 := by
  have hc : ContinuousOn eqn (Set.Icc 13.254 13.255) := by unfold eqn; fun_prop
  refine ⟨intermediate_value_Ioo (by norm_num) hc
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num [eqn]), fun n hn h ↦ ?_⟩
  have key : ∀ a b : ℝ, 13 ≤ a → a < b → b ≤ 13.3 → eqn a < eqn b := by
    intro a b ha hab hb
    have e : eqn b - eqn a = (b - a) * ((b + a) * (b ^ 2 + a ^ 2) +
        (537.6147782 + 0.3657538 - 26.7377948 ^ 2) * (b + a) +
        26.7377948 * (0.0333415 + 0.0333360)) := by unfold eqn; ring
    have p1 : 338 ≤ b ^ 2 + a ^ 2 := by nlinarith
    have p2 : 0 < (b + a) * (b ^ 2 + a ^ 2 - 176.95) := mul_pos (by linarith) (by linarith)
    have : 0 < (b - a) * ((b + a) * (b ^ 2 + a ^ 2) +
        (537.6147782 + 0.3657538 - 26.7377948 ^ 2) * (b + a) +
        26.7377948 * (0.0333415 + 0.0333360)) := by
      refine mul_pos (by linarith) ?_
      norm_num
      nlinarith
    linarith
  have l : eqn 13.254 < 0 := by norm_num [eqn]
  have u : 0 < eqn 13.255 := by norm_num [eqn]
  constructor
  · by_contra h1
    rcases (not_lt.1 h1).lt_or_eq with h2 | h2
    · linarith [key n 13.254 hn.1 h2 (by norm_num)]
    · rw [h2] at h; linarith
  · by_contra h1
    rcases (not_lt.1 h1).lt_or_eq with h2 | h2
    · linarith [key 13.255 n (by norm_num) h2 hn.2]
    · rw [← h2] at h; linarith

end Euler.E485
