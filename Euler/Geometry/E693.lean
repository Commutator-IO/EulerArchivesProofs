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
# Euler, E693: the centre of similitude in space (§ 14, p. 160)

Leonhard Euler, « De centro similitudinis », Nova Acta academiae scientiarum imperialis
Petropolitanae 9 (1795), pp. 154–165.

**What the page states.** Two similar solids being given, `a` is the image of a point `A`, and `b`
that of a point `B` of the line `Aa`. The centre of similitude lies in the plane of `A`, `a` and
`b`.

**What this file proves.** This is not so in general. The map `(x, y, z) ↦ (−y/2, x/2, z/2)` halves
all distances (`halves`) and has the origin as its only fixed point (`centre`). For `A = (4, 0, 4)`
and `B = a = (0, 2, 2)` one has `b = (−1, 0, 1)`, and no plane goes through `A`, `a`, `b` and the
origin (`page_160`).

**Already known.** The fault was pointed out by Homer S. White, « Leonard Euler on the Center of
Similitude », with another example, as the note of the transcription says.
-/

namespace Euler.E693

/-- Halving, and a quarter turn around the third axis. -/
noncomputable def f (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-p.2.1 / 2, p.1 / 2, p.2.2 / 2)

/-- The square of the distance. -/
def d2 (p q : ℝ × ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

/-- The map halves all distances. -/
@[euler "E693, 160"]
theorem halves (p q : ℝ × ℝ × ℝ) : d2 (f p) (f q) = (1 / 2) ^ 2 * d2 p q := by
  simp only [d2, f]
  ring

/-- The origin is the centre of similitude, the only point that is its own image. -/
@[euler "E693, 160"]
theorem centre (p : ℝ × ℝ × ℝ) : f p = p ↔ p = (0, 0, 0) := by
  obtain ⟨x, y, z⟩ := p
  simp only [f, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **p. 160, § 14**: no plane `px + qy + rz = s` contains `A`, `a`, `b` and the centre. -/
@[euler "E693, 160"]
theorem page_160 : f (4, 0, 4) = (0, 2, 2) ∧ f (0, 2, 2) = (-1, 0, 1) ∧
    ∀ p q r s : ℝ, p * 4 + q * 0 + r * 4 = s → p * 0 + q * 2 + r * 2 = s →
      p * -1 + q * 0 + r * 1 = s → p * 0 + q * 0 + r * 0 = s → p = 0 ∧ q = 0 ∧ r = 0 := by
  refine ⟨by norm_num [f], by norm_num [f], fun p q r s h1 h2 h3 h4 ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Euler.E693
