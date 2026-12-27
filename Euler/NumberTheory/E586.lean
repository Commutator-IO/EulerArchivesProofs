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
# Euler, E586: sums of polygonal numbers and divisibility (§ 19, p. 14)

Leonhard Euler, « Considerationes super theoremate Fermatiano de resolutione numerorum in numeros
polygonales », Opuscula analytica 2 (1785), pp. 3–15.

**What the page states.** Let `[n]` be the number of ways in which `n` is a sum of `π` terms of
the series `0, α, β, γ, …`. From `n([n] + [n − α] + …) = (π + 1)(α[n − α] + β[n − β] + …)`
Euler concludes that `α[n − α] + β[n − β] + …` is always divisible by `n`, unless `π + 1` is, and
that `[n] + [n − α] + …` is always divisible by `π + 1`, unless `n` is.

**What this file proves.** For three triangular numbers and `n = 6` the equation holds, but the
first sum is `21`, not divisible by `6`, though `6` does not divide `4`; the second is `14`, not
divisible by `4`, though `4` does not divide `6` (`fails`). Both rules follow from the equation when
`n` and `π + 1` have no common factor (`first_rule`, `second_rule`).

The equation itself is right for every series and every `π` (`equation`): in all the ways of making
`n` of `π + 1` terms, each of the `π + 1` places has the same sum of its terms, and together they
make `n` each time.
-/

namespace Euler.E586

/-- The number of ways in which `n` is a sum of three of the numbers `0, 1, 3, 6`, the order
counting; up to `9` these are all the triangular numbers that matter. -/
def ways (n : ℕ) : ℕ :=
  (([0, 1, 3, 6] ×ˢ [0, 1, 3, 6] ×ˢ [0, 1, 3, 6]).filter fun x => x.1 + x.2.1 + x.2.2 = n).length

/-- **p. 14, § 19**: triangular numbers, `π = 3`, `n = 6`. The equation holds and both rules fail.
-/
@[euler "E586, 14"]
theorem fails :
    6 * (ways 6 + ways 5 + ways 3 + ways 0) =
      (3 + 1) * (1 * ways 5 + 3 * ways 3 + 6 * ways 0) ∧
    1 * ways 5 + 3 * ways 3 + 6 * ways 0 = 21 ∧ ¬ 6 ∣ 21 ∧ ¬ 6 ∣ 3 + 1 ∧
    ways 6 + ways 5 + ways 3 + ways 0 = 14 ∧ ¬ 3 + 1 ∣ 14 ∧ ¬ 3 + 1 ∣ 6 := by
  decide +kernel

/-- **p. 14, § 19**, corrected: the first rule, for `n` prime to `π + 1`. -/
@[euler "E586, 14"]
theorem first_rule {n π S T : ℕ} (h : n * S = (π + 1) * T) (hc : n.Coprime (π + 1)) : n ∣ T :=
  hc.dvd_of_dvd_mul_left ⟨S, h.symm⟩

/-- **p. 14, § 19**, corrected: the second rule, for `n` prime to `π + 1`. -/
@[euler "E586, 14"]
theorem second_rule {n π S T : ℕ} (h : n * S = (π + 1) * T) (hc : n.Coprime (π + 1)) :
    π + 1 ∣ S :=
  hc.symm.dvd_of_dvd_mul_left ⟨T, h⟩

open Finset in
/-- The ways in which `n` is a sum of `k` terms of the series `A`, the order counting. -/
def waysOf (A : ℕ → Prop) [DecidablePred A] (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.Nat.antidiagonalTuple k n).filter fun x ↦ ∀ i, A (x i)

theorem mem_waysOf {A : ℕ → Prop} [DecidablePred A] {k n : ℕ} {x : Fin k → ℕ} :
    x ∈ waysOf A k n ↔ ∑ i, x i = n ∧ ∀ i, A (x i) := by
  rw [waysOf, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]

/-- To take the first term apart. -/
theorem sum_first {A : ℕ → Prop} [DecidablePred A] (F : ℕ → ℕ) (k n : ℕ) :
    ∑ x ∈ waysOf A (k + 1) n, F (x 0) =
      ∑ a ∈ (Finset.range (n + 1)).filter A, F a * (waysOf A k (n - a)).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin (k + 1) → ℕ ↦ x 0)
    (t := (Finset.range (n + 1)).filter A)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.sum_congr rfl (g := fun _ ↦ F a) fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2],
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    refine Finset.card_nbij' (fun x ↦ Fin.tail x) (fun y ↦ Fin.cons a y) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      obtain ⟨h3, h4⟩ := mem_waysOf.1 h1
      rw [Fin.sum_univ_succ, h2] at h3
      exact mem_waysOf.2 ⟨by simp only [Fin.tail]; omega, fun i ↦ h4 i.succ⟩
    · intro y hy
      obtain ⟨h3, h4⟩ := mem_waysOf.1 hy
      refine Finset.mem_filter.2 ⟨mem_waysOf.2 ⟨?_, Fin.cases ha.2 h4⟩, rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro x hx
      obtain ⟨-, h2⟩ := Finset.mem_filter.1 hx
      rw [← h2]
      exact Fin.cons_self_tail x
    · intro y _
      ext i
      simp [Fin.tail]
  · intro x hx
    obtain ⟨h3, h4⟩ := mem_waysOf.1 hx
    have := Finset.single_le_sum (f := x) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h4 0⟩

/-- **p. 14, § 19**: `n([n] + [n − α] + …) = (π + 1)(α[n − α] + β[n − β] + …)`, for any series `A`
and any `π`. The term `0` of the series gives `[n]` on the left. -/
@[euler "E586, 14"]
theorem equation (A : ℕ → Prop) [DecidablePred A] (π n : ℕ) :
    n * ∑ a ∈ (Finset.range (n + 1)).filter A, (waysOf A π (n - a)).card =
      (π + 1) * ∑ a ∈ (Finset.range (n + 1)).filter A, a * (waysOf A π (n - a)).card := by
  have h1 := sum_first (A := A) (fun _ ↦ 1) π n
  have h2 := sum_first (A := A) (fun a ↦ a) π n
  simp only [one_mul] at h1
  rw [← h1, ← h2, Finset.mul_sum]
  have h3 : ∀ i : Fin (π + 1), ∑ x ∈ waysOf A (π + 1) n, x i = ∑ x ∈ waysOf A (π + 1) n, x 0 := by
    intro i
    have hm : ∀ x ∈ waysOf A (π + 1) n, (x ∘ Equiv.swap 0 i) ∈ waysOf A (π + 1) n := by
      intro x hx
      obtain ⟨h3, h4⟩ := mem_waysOf.1 hx
      exact mem_waysOf.2 ⟨by rw [← h3]; exact Equiv.sum_comp (Equiv.swap 0 i) x, fun j ↦ h4 _⟩
    refine Finset.sum_nbij' (fun x ↦ x ∘ Equiv.swap 0 i) (fun x ↦ x ∘ Equiv.swap 0 i) hm hm ?_ ?_ ?_
    · intro x _
      ext j
      simp
    · intro x _
      ext j
      simp
    · intro x _
      simp
  calc ∑ x ∈ waysOf A (π + 1) n, n * 1 = ∑ x ∈ waysOf A (π + 1) n, ∑ i, x i :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(mem_waysOf.1 hx).1, mul_one]
    _ = ∑ i : Fin (π + 1), ∑ x ∈ waysOf A (π + 1) n, x i := Finset.sum_comm
    _ = (π + 1) * ∑ x ∈ waysOf A (π + 1) n, x 0 := by
        rw [Finset.sum_congr rfl fun i _ ↦ h3 i]
        simp

end Euler.E586
