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
# Euler, E344: the forms of syllogism (p. 108)

Leonhard Euler, « Lettres à une princesse d'Allemagne sur divers sujets de physique et de
philosophie », vol. 2, St. Petersburg 1768.

**What the page states.** When the first premise is « Every A is B », a list of forms is given, and
no other is said to be possible.

**What this file proves.** Two more are valid: « Every A is B; some A is C (or some C is A); so some
C is B » (`page_108`) and « Every A is B; every A is C; so some C is B » (`second`). The second
supposes that there is an A, as is usual in these letters.

**Already known.** Both are in Euler's own table on p. 117, as nos. XVII and XX.
-/

namespace Euler.E344

variable {α : Type*} {A B C : Set α}

/-- **p. 108**: the third figure with a particular second premise. -/
@[euler "E344, 108"]
theorem page_108 (h1 : A ⊆ B) (h2 : (A ∩ C).Nonempty) : (C ∩ B).Nonempty :=
  let ⟨x, hA, hC⟩ := h2
  ⟨x, hC, h1 hA⟩

/-- **p. 108**: the third figure with two universal premises. -/
@[euler "E344, 108"]
theorem second (h0 : A.Nonempty) (h1 : A ⊆ B) (h2 : A ⊆ C) : (C ∩ B).Nonempty :=
  let ⟨x, hA⟩ := h0
  ⟨x, h2 hA, h1 hA⟩

end Euler.E344
