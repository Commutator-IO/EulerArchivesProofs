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
# Euler, E443: the fourth sound of a vibrating bar (§§ XVI–XVIII, pp. 461–463, and § XXI, p. 465)

Leonhard Euler, « De motu vibratorio laminarum elasticarum, ubi plures novae vibrationum species
hactenus non pertractatae evolvuntur », Novi commentarii academiae scientiarum Petropolitanae 17
(1772, publ. 1773), pp. 449–487.

**What the pages state.** The sounds of a bar fixed at one end are as `Φ²/π`, where `Φ` runs
through the positive roots of `2 = −cos Φ (e^Φ + e^{−Φ})`. The table of p. 463 gives `Φ = 10,99553`
for the fourth, with the sound `40,1107`. In § XXI the sounds after the first are said to increase
as the squares of the natural numbers.

**What this file proves.** The fourth root lies between `10,995` and `10,996`, and its sound
between `38,48` and `38,49`, not `40,1107` (`fourth_sound`). Every root between `kπ` and `(k+1)π`
differs from `(2k+1)π/2` by at most `π/(2 cosh kπ)` (`near`): the sounds after the first are nearly
as the squares of the odd numbers.

**Limits.** The equation for `Φ` is taken from § XV; the motion of the bar is not treated.
-/

namespace Euler.E443

open Real

/-- The equation of § XV: `2 = −cos Φ (e^Φ + e^{−Φ})`. -/
def Root (Φ : ℝ) : Prop := 2 = -cos Φ * (exp Φ + exp (-Φ))

/-- Every root between `kπ` and `(k+1)π` is near `(2k+1)π/2`. -/
@[euler "E443, 465"]
theorem near (k : ℕ) (Φ : ℝ) (h : Root Φ) (h1 : k * π ≤ Φ) (h2 : Φ ≤ (k + 1) * π) :
    |Φ - (2 * k + 1) * π / 2| ≤ π / (2 * cosh (k * π)) := by
  have hπ := pi_pos
  have hk : 0 ≤ k * π := by positivity
  have hc : cosh (k * π) ≤ cosh Φ := by
    rw [cosh_le_cosh, abs_of_nonneg hk, abs_of_nonneg (hk.trans h1)]
    exact h1
  have e : |cos Φ| * cosh Φ = 1 := by
    have : -cos Φ * cosh Φ = 1 := by
      unfold Root at h
      rw [cosh_eq]
      linarith
    rw [← abs_of_pos (cosh_pos Φ), ← abs_mul, ← abs_neg, ← neg_mul, this, abs_one]
  have hs : |sin (Φ - (2 * k + 1) * π / 2)| = |cos Φ| := by
    rw [show Φ - (2 * k + 1) * π / 2 = Φ - π / 2 - k * π by ring, sin_sub_nat_mul_pi,
      sin_sub_pi_div_two, abs_mul, abs_pow, abs_neg, abs_neg, abs_one, one_pow, one_mul]
  have hb := mul_abs_le_abs_sin (x := Φ - (2 * k + 1) * π / 2)
    (by rw [abs_le]; constructor <;> linarith)
  rw [hs] at hb
  have hp := cosh_pos (k * π)
  rw [le_div_iff₀ (by positivity)]
  generalize |Φ - (2 * k + 1) * π / 2| = d at *
  have hd : 2 * d ≤ π * |cos Φ| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at hb
    linarith
  nlinarith [abs_nonneg (cos Φ), mul_le_mul_of_nonneg_left hc (abs_nonneg (cos Φ))]

/-- The fourth root, which lies between `3π` and `4π`, exists; its sound `Φ²/π` is between `38,48`
and `38,49`. The table has `Φ = 10,99553` and the sound `40,1107`. -/
@[euler "E443, 463"]
theorem fourth_sound : (∃ Φ ∈ Set.Icc (3 * π) (4 * π), Root Φ) ∧
    ∀ Φ ∈ Set.Icc (3 * π) (4 * π), Root Φ →
      Φ ∈ Set.Ioo 10.995 10.996 ∧ Φ ^ 2 / π ∈ Set.Ioo 38.48 38.49 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  constructor
  · have hc : ContinuousOn (fun Φ ↦ -cos Φ * (exp Φ + exp (-Φ))) (Set.Icc (3 * π) (4 * π)) := by
      fun_prop
    have h3 : cos (3 * π) = -1 := by
      rw [show 3 * π = π + 2 * π by ring, cos_add_two_pi, cos_pi]
    have h4 : cos (4 * π) = 1 := by
      rw [show 4 * π = 2 * π + 2 * π by ring, cos_add_two_pi, cos_two_pi]
    have hm : (2 : ℝ) ∈ Set.Icc (-cos (4 * π) * (exp (4 * π) + exp (-(4 * π))))
        (-cos (3 * π) * (exp (3 * π) + exp (-(3 * π)))) := by
      rw [h3, h4]
      constructor
      · linarith [exp_pos (4 * π), exp_pos (-(4 * π))]
      · linarith [add_one_le_exp (3 * π), exp_pos (-(3 * π))]
    obtain ⟨Φ, hΦ, h⟩ := intermediate_value_Icc' (by linarith) hc hm
    exact ⟨Φ, hΦ, h.symm⟩
  · rintro Φ ⟨h1, h2⟩ h
    have hn := near 3 Φ h (by push_cast; exact h1) (by push_cast; linarith)
    have hc : 3800 ≤ cosh ((3 : ℕ) * π) := by
      have e1 : (2.7 : ℝ) ^ 9 ≤ exp ((3 : ℕ) * π) := by
        calc (2.7 : ℝ) ^ 9 ≤ exp 1 ^ 9 := by gcongr; linarith [exp_one_gt_d9]
          _ = exp 9 := by rw [← exp_natCast_mul]; norm_num
          _ ≤ _ := by apply exp_le_exp.2; push_cast; linarith
      rw [cosh_eq]
      have := exp_pos (-((3 : ℕ) * π))
      rw [le_div_iff₀ two_pos]
      refine le_trans ?_ (add_le_add e1 this.le)
      norm_num
    have hd : π / (2 * cosh ((3 : ℕ) * π)) ≤ 0.00042 := by
      rw [div_le_iff₀ (by positivity)]
      generalize cosh ((3 : ℕ) * π) = C at *
      norm_num
      linarith
    have hn := abs_le.1 (hn.trans hd)
    push_cast at hn
    have a1 : 10.9951 < Φ := by linarith [hn.1]
    have a2 : Φ < 10.996 := by linarith [hn.2]
    refine ⟨⟨by linarith, a2⟩, ?_, ?_⟩
    · rw [lt_div_iff₀ pi_pos]
      nlinarith
    · rw [div_lt_iff₀ pi_pos]
      nlinarith

end Euler.E443
