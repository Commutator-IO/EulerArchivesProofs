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
# Euler, E384: the eccentricities of Jupiter and Saturn (p. 55)

Leonhard Euler, « Recherches sur les inégalités de Jupiter et de Saturne », Recueil des pièces qui
ont remporté les prix de l'académie royale des sciences 7 (Paris 1769), pp. 1–84.

**What the page states.** With `μ = 1/1067` and `ν = 1/3021` the equation
`0,22603bbμ = 0,39264bμ − 0,53199bν − 0,22416ν` gives imaginary values for `b`.

**What this file proves.** With the printed numbers this is right (`printed`). But `0,55683`, from
which `0,22416` comes, has a term twice; it is `0,12211`, and the last number becomes `0,04916`. The
equation has then two real roots, near `0,095` and `0,811` (`page_55`).

**Limits.** That the term is there twice is taken from the note of the transcription.
-/

namespace Euler.E384

/-- The equation of p. 55, multiplied by `1067·3021`, with `k` for the last number. -/
def eqn (k b : ℝ) : ℝ := 0.22603 * 3021 * b ^ 2 - 0.39264 * 3021 * b + 0.53199 * 1067 * b + k * 1067

/-- **p. 55**: the printed equation has no real root. -/
@[euler "E384, 55"]
theorem printed (b : ℝ) : eqn 0.22416 b ≠ 0 := by
  have : 0 < eqn 0.22416 b := by
    unfold eqn
    nlinarith [sq_nonneg (b - 0.453)]
  exact this.ne'

/-- **p. 55**: with the right number there are two real roots, and no others. -/
@[euler "E384, 55"]
theorem page_55 : ∃ b₁ ∈ Set.Ioo (0.09 : ℝ) 0.1, ∃ b₂ ∈ Set.Ioo (0.8 : ℝ) 0.82,
    ∀ b, eqn 0.04916 b = 0 ↔ b = b₁ ∨ b = b₂ := by
  have hc : ∀ s, ContinuousOn (eqn 0.04916) s := fun s ↦ by unfold eqn; fun_prop
  obtain ⟨b₁, h1, e1⟩ := intermediate_value_Ioo' (by norm_num) (hc (Set.Icc 0.09 0.1))
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num [eqn])
  obtain ⟨b₂, h2, e2⟩ := intermediate_value_Ioo (by norm_num) (hc (Set.Icc 0.8 0.82))
    (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num [eqn])
  refine ⟨b₁, h1, b₂, h2, fun b ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have hne : b₁ - b₂ ≠ 0 := by linarith [h1.2, h2.1]
    have key : (b₁ - b₂) * ((b - b₁) * (b - b₂)) = 0 := by
      unfold eqn at h e1 e2
      have k : (0.22603 * 3021 : ℝ) * ((b₁ - b₂) * ((b - b₁) * (b - b₂))) = 0 := by
        linear_combination (b₁ - b₂) * h + (b₂ - b) * e1 + (b - b₁) * e2
      exact (mul_eq_zero.1 k).resolve_left (by norm_num)
    rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne) with h3 | h3
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · rintro (rfl | rfl)
    · exact e1
    · exact e2

end Euler.E384
