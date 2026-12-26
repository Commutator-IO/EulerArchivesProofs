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
# Euler, E788: primes of four quadratic forms at once (letter to Goldbach, p. 664)

Leonhard Euler and Christian Goldbach, letters, in P. H. Fuss (ed.), « Correspondance mathématique
et physique de quelques célèbres géomètres du XVIIIème siècle » 1 (1843), p. 664.

**What the page states.** The primes that are at the same time of the forms `aa + bb`, `cc + 2dd`,
`ee + 3ff` and `gg + 5hh` are only those of the form `120x + 1`.

**What this file proves.** This is false: `409 = 120·3 + 49` is a prime of the four forms
(`four_forms`).
-/

namespace Euler.E788

/-- **p. 664**: `409` is a prime of the four forms `aa + bb`, `cc + 2dd`, `ee + 3ff`, `gg + 5hh`,
and it is not of the form `120x + 1`. -/
@[euler "E788, 664"]
theorem four_forms : (409 : ℕ).Prime ∧ 409 = 20 ^ 2 + 3 ^ 2 ∧ 409 = 11 ^ 2 + 2 * 12 ^ 2 ∧
    409 = 19 ^ 2 + 3 * 4 ^ 2 ∧ 409 = 2 ^ 2 + 5 * 9 ^ 2 ∧ 409 % 120 = 49 := by
  norm_num

end Euler.E788
