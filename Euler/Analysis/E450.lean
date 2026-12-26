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
# Euler, E450: fractions for logarithms, and how far they can be trusted (§§ 44–47)

Leonhard Euler, « Nova ratio quantitates irrationales proxime exprimendi », Novi Commentarii
academiae scientiarum Petropolitanae 18 (1774), pp. 136–170.

**What the pages state.** Four fractions for `l(1 + m/n)`; the fourth is
`(420mn³ + 630mmnn + 260m³n + 25m⁴)/(420n⁴ + 840mn³ + 540mmnn + 120m³n + 6m⁴)`. For `l 2` it gives
`445/642`, turned into `0,69314635`, which falls short of the truth by `83/100000000` (§ 45). If
`m/n` is less than one half, the error does not show before the tenth decimal (§ 47).

**What this file proves.** The fourth fraction is less than the logarithm for all positive `m/n`,
by at most `x⁹/44100` where `x = m/n` (`lower`, `upper`). `445/642` is `0,69314641…`, and the
defect is `76`, not `83`, of those parts (`section_45`). § 47 holds as far as `m/n = 1/4`
(`section_47_true`) and is false from `1/3` on: the error is there more than two units of the tenth
decimal, for `m/n = 1/2` more than sixty (`section_47_false`).

**Limits.** The place between `1/4` and `1/3` where § 47 begins to fail is not found.

**Already known.** These are the diagonal Padé approximants of the logarithm.
-/

namespace Euler.E450

open Real

/-- The fourth fraction, with `x = m/n`. -/
noncomputable def R (x : ℝ) : ℝ :=
  (420 * x + 630 * x ^ 2 + 260 * x ^ 3 + 25 * x ^ 4) /
    (420 + 840 * x + 540 * x ^ 2 + 120 * x ^ 3 + 6 * x ^ 4)

/-- The next fraction of the same kind, which Euler does not give. -/
noncomputable def R5 (x : ℝ) : ℝ :=
  (252 * x + 504 * x ^ 2 + 329 * x ^ 3 + 77 * x ^ 4 + 137 / 30 * x ^ 5) /
    (252 + 630 * x + 560 * x ^ 2 + 210 * x ^ 3 + 30 * x ^ 4 + x ^ 5)

/-- The fraction as Euler writes it, with `m` and `n`. -/
@[euler "E450, 166"]
theorem fourth {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    R (m / n) = (420 * m * n ^ 3 + 630 * m ^ 2 * n ^ 2 + 260 * m ^ 3 * n + 25 * m ^ 4) /
      (420 * n ^ 4 + 840 * m * n ^ 3 + 540 * m ^ 2 * n ^ 2 + 120 * m ^ 3 * n + 6 * m ^ 4) := by
  rw [R]
  field_simp

theorem hasDerivAt_error {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (fun x ↦ log (1 + x) - R x)
    (x ^ 8 / ((1 + x) * (x ^ 4 + 20 * x ^ 3 + 90 * x ^ 2 + 140 * x + 70) ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ log (1 + x)) (1 / (1 + x)) x :=
    ((hasDerivAt_id' x).const_add 1).log (by positivity)
  have hN : HasDerivAt (fun x : ℝ ↦ 420 * x + 630 * x ^ 2 + 260 * x ^ 3 + 25 * x ^ 4)
      (420 + 1260 * x + 780 * x ^ 2 + 100 * x ^ 3) x := by
    have := ((((hasDerivAt_id' x).const_mul 420).add ((hasDerivAt_pow 2 x).const_mul 630)).add
      ((hasDerivAt_pow 3 x).const_mul 260)).add ((hasDerivAt_pow 4 x).const_mul 25)
    convert this using 1
    push_cast
    ring
  have hD : HasDerivAt (fun x : ℝ ↦ 420 + 840 * x + 540 * x ^ 2 + 120 * x ^ 3 + 6 * x ^ 4)
      (840 + 1080 * x + 360 * x ^ 2 + 24 * x ^ 3) x := by
    have := ((((hasDerivAt_id' x).const_mul 840).const_add 420).add
      ((hasDerivAt_pow 2 x).const_mul 540)).add ((hasDerivAt_pow 3 x).const_mul 120) |>.add
      ((hasDerivAt_pow 4 x).const_mul 6)
    convert this using 1
    push_cast
    ring
  refine HasDerivAt.congr_deriv (f := fun x ↦ log (1 + x) - R x)
    (h1.sub (hN.div hD (by positivity))) ?_
  field_simp
  ring

theorem hasDerivAt_error5 {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (fun x ↦ log (1 + x) - R5 x)
    (x ^ 10 / ((1 + x) * ((x + 2) * (x ^ 4 + 28 * x ^ 3 + 154 * x ^ 2 + 252 * x + 126)) ^ 2))
    x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ log (1 + x)) (1 / (1 + x)) x :=
    ((hasDerivAt_id' x).const_add 1).log (by positivity)
  have hN : HasDerivAt
      (fun x : ℝ ↦ 252 * x + 504 * x ^ 2 + 329 * x ^ 3 + 77 * x ^ 4 + 137 / 30 * x ^ 5)
      (252 + 1008 * x + 987 * x ^ 2 + 308 * x ^ 3 + 137 / 6 * x ^ 4) x := by
    have := (((((hasDerivAt_id' x).const_mul 252).add ((hasDerivAt_pow 2 x).const_mul 504)).add
      ((hasDerivAt_pow 3 x).const_mul 329)).add ((hasDerivAt_pow 4 x).const_mul 77)).add
      ((hasDerivAt_pow 5 x).const_mul (137 / 30))
    convert this using 1
    push_cast
    ring
  have hD : HasDerivAt
      (fun x : ℝ ↦ 252 + 630 * x + 560 * x ^ 2 + 210 * x ^ 3 + 30 * x ^ 4 + x ^ 5)
      (630 + 1120 * x + 630 * x ^ 2 + 120 * x ^ 3 + 5 * x ^ 4) x := by
    have := (((((hasDerivAt_id' x).const_mul 630).const_add 252).add
      ((hasDerivAt_pow 2 x).const_mul 560)).add ((hasDerivAt_pow 3 x).const_mul 210)).add
      ((hasDerivAt_pow 4 x).const_mul 30) |>.add (hasDerivAt_pow 5 x)
    convert this using 1
    push_cast
    ring
  refine HasDerivAt.congr_deriv (f := fun x ↦ log (1 + x) - R5 x)
    (h1.sub (hN.div hD (by positivity))) ?_
  have e : 252 + 630 * x + 560 * x ^ 2 + 210 * x ^ 3 + 30 * x ^ 4 + x ^ 5 =
      (x + 2) * (x ^ 4 + 28 * x ^ 3 + 154 * x ^ 2 + 252 * x + 126) := by ring
  rw [e]
  field_simp
  ring

/-- A function nought at `0`, with a positive differential, is positive and increasing. -/
theorem strictMonoOn_of {g g' : ℝ → ℝ} (h : ∀ x, 0 ≤ x → HasDerivAt g (g' x) x)
    (h' : ∀ x, 0 < x → 0 < g' x) : StrictMonoOn g (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(h x hx.le).deriv]
  exact h' x hx

theorem error_mono : StrictMonoOn (fun x ↦ log (1 + x) - R x) (Set.Ici 0) :=
  strictMonoOn_of (fun _ hx ↦ hasDerivAt_error hx) fun _ hx ↦ by positivity

/-- § 44. The fourth fraction is less than the logarithm. -/
@[euler "E450, 166"]
theorem lower {x : ℝ} (hx : 0 < x) : R x < log (1 + x) := by
  have h := error_mono (Set.self_mem_Ici) hx.le hx
  norm_num [R] at h
  rw [R]
  linarith

theorem lower5 {x : ℝ} (hx : 0 < x) : R5 x < log (1 + x) := by
  have h := strictMonoOn_of (fun _ hx ↦ hasDerivAt_error5 hx) (fun _ hx ↦ by positivity)
    (Set.self_mem_Ici) hx.le hx
  norm_num [R5] at h
  rw [R5]
  linarith

/-- The error is at most `x⁹/44100`. -/
@[euler "E450, 167"]
theorem upper {x : ℝ} (hx : 0 < x) : log (1 + x) - R x ≤ x ^ 9 / 44100 := by
  have hd (y : ℝ) (hy : 0 ≤ y) : HasDerivAt (fun y ↦ y ^ 9 / 44100 - (log (1 + y) - R y))
      (y ^ 8 / 4900 -
        y ^ 8 / ((1 + y) * (y ^ 4 + 20 * y ^ 3 + 90 * y ^ 2 + 140 * y + 70) ^ 2)) y := by
    have h1 := ((hasDerivAt_pow 9 y).div_const 44100).sub (hasDerivAt_error hy)
    convert h1 using 1
    push_cast
    ring
  have hm : MonotoneOn (fun y ↦ y ^ 9 / 44100 - (log (1 + y) - R y)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ ?_) fun y hy ↦ ?_
    · rw [interior_Ici] at hy
      exact (hd y hy.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hy
      have hy : 0 < y := hy
      rw [(hd y hy.le).deriv, sub_nonneg]
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
      have h2 : (70 : ℝ) ≤ y ^ 4 + 20 * y ^ 3 + 90 * y ^ 2 + 140 * y + 70 := by
        linarith [(by positivity : 0 ≤ y ^ 4 + 20 * y ^ 3 + 90 * y ^ 2 + 140 * y)]
      nlinarith [pow_le_pow_left₀ (by norm_num) h2 2, sq_nonneg
        (y ^ 4 + 20 * y ^ 3 + 90 * y ^ 2 + 140 * y + 70)]
  have h := hm (Set.self_mem_Ici) hx.le hx.le
  norm_num [R] at h
  rw [R]
  linarith

/-- § 45. The fourth fraction for `l 2` is `445/642`, which begins `0,69314641`, and its defect is
between `76` and `77` parts in a hundred million; so it is neither `0,69314635` nor `83`. -/
@[euler "E450, 166–167"]
theorem section_45 : R 1 = 445 / 642 ∧ (0.69314641 : ℝ) < 445 / 642 ∧ (445 : ℝ) / 642 < 0.69314642 ∧
    76 / 100000000 < log 2 - 445 / 642 ∧ log 2 - 445 / 642 < 77 / 100000000 := by
  have h1 := log_two_gt_d9
  have h2 := log_two_lt_d9
  refine ⟨by norm_num [R], by norm_num, by norm_num, ?_, ?_⟩
  · linarith [(by norm_num : (76 : ℝ) / 100000000 < 0.6931471803 - 445 / 642)]
  · linarith [(by norm_num : (0.6931471808 : ℝ) - 445 / 642 < 77 / 100000000)]

/-- § 47. As far as `m/n = 1/4` the error is less than a unit of the tenth decimal. -/
@[euler "E450, 167"]
theorem section_47_true {x : ℝ} (hx : 0 < x) (h : x ≤ 1 / 4) :
    0 < log (1 + x) - R x ∧ log (1 + x) - R x < 1 / 10 ^ 10 := by
  refine ⟨sub_pos.2 (lower hx), (upper hx).trans_lt ?_⟩
  have h1 := pow_le_pow_left₀ hx.le h 9
  have h2 : ((1 : ℝ) / 4) ^ 9 / 44100 < 1 / 10 ^ 10 := by norm_num
  linarith

/-- § 47. From `m/n = 1/3` on, below one half too, the error is more than two units of the tenth
decimal; at `1/2` it is more than sixty. -/
@[euler "E450, 167"]
theorem section_47_false : (∀ x : ℝ, 1 / 3 ≤ x → 2 / 10 ^ 10 < log (1 + x) - R x) ∧
    60 / 10 ^ 10 < log (1 + 1 / 2) - R (1 / 2) := by
  constructor
  · intro x hx
    have h1 := lower5 (x := 1 / 3) (by norm_num)
    have h2 : (2 : ℝ) / 10 ^ 10 < R5 (1 / 3) - R (1 / 3) := by norm_num [R, R5]
    have h3 := error_mono.monotoneOn (Set.mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (Set.mem_Ici.2 (by linarith)) hx
    linarith
  · have h1 := lower5 (x := 1 / 2) (by norm_num)
    have h2 : (60 : ℝ) / 10 ^ 10 < R5 (1 / 2) - R (1 / 2) := by norm_num [R, R5]
    linarith

end Euler.E450
