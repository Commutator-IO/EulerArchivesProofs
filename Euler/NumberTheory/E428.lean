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
# Euler, E428: two sums of two fourth powers that are equal (§§ 7 and 8, p. 69)

Leonhard Euler, « Observationes circa bina biquadrata, quorum summam in duo alia biquadrata
resolvere liceat », Novi Commentarii academiae scientiarum Petropolitanae 17 (1773), pp. 64–69.

**What the page states.** `2219449⁴ + 555617⁴ = 1584749⁴ + 2061283⁴`. A second solution is `477069`,
`8497`, `310319`, `428397`, and these seem to be the least numbers that satisfy.

**What this file proves.** The first solution is right (`first`). The second is false
(`second_false`): in `8·169² + 200·2447` the last product was added twice (`slip`). The method gives
`12231⁴ + 2903⁴ = 10381⁴ + 10203⁴` (`second_corrected`). These are not the least either, for
`133⁴ + 134⁴ = 59⁴ + 158⁴` (`smaller`).

**Already known.** Euler corrected himself in E776, where the numbers `59`, `158`, `133`, `134`
appear.

They are the least: no number below `635318657 = 59⁴ + 158⁴` is a sum of two fourth powers in two
ways (`least`), which is checked over all pairs.
-/

namespace Euler.E428

/-- **p. 69, § 7**: the first solution. -/
@[euler "E428, 69"]
theorem first : 2219449 ^ 4 + 555617 ^ 4 = 1584749 ^ 4 + 2061283 ^ 4 := by norm_num

/-- **p. 69, § 8**: the second is false. -/
@[euler "E428, 69"]
theorem second_false : 477069 ^ 4 + 8497 ^ 4 ≠ 310319 ^ 4 + 428397 ^ 4 := by norm_num

/-- **p. 69, § 8**: where the number `150911` comes from, and the right one, `89736`. -/
@[euler "E428, 69"]
theorem slip : 8 * 169 ^ 2 + 200 * 2447 = 8 * 89736 ∧
    8 * 169 ^ 2 + 2 * (200 * 2447) = 8 * 150911 := by norm_num

/-- **p. 69, § 8**, corrected. -/
@[euler "E428, 69"]
theorem second_corrected : 12231 ^ 4 + 2903 ^ 4 = 10381 ^ 4 + 10203 ^ 4 := by norm_num

/-- **p. 69, § 8**: much smaller numbers. -/
@[euler "E428, 69"]
theorem smaller : 133 ^ 4 + 134 ^ 4 = 59 ^ 4 + 158 ^ 4 := by norm_num

/-! ### The least -/

/-- `59⁴ + 158⁴`. -/
def N : ℕ := 635318657

/-- The pairs `a ≤ b` with `a⁴ + b⁴ < N`. -/
def pairs : List (ℕ × ℕ) := (List.range 159).flatMap fun a =>
  ((List.range 159).filter fun b => a ≤ b ∧ a ^ 4 + b ^ 4 < N).map fun b => (a, b)

/-- Their sums. -/
def keys : List ℕ := pairs.map fun p => p.1 ^ 4 + p.2 ^ 4

/-- A list is strictly increasing. -/
def strictAsc : List ℕ → Bool
  | a :: b :: l => a < b && strictAsc (b :: l)
  | _ => true

theorem nodup_of_strictAsc : ∀ l : List ℕ, strictAsc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: l, h => by
    simp only [strictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := nodup_of_strictAsc (b :: l) h.2
    refine List.nodup_cons.2 ⟨fun ha => ?_, ih⟩
    have key : ∀ l : List ℕ, ∀ b, strictAsc (b :: l) = true → ∀ x ∈ b :: l, b ≤ x := by
      intro l
      induction l with
      | nil => simp
      | cons c l ihl =>
        intro b hb x hx
        simp only [strictAsc, Bool.and_eq_true, decide_eq_true_eq] at hb
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact hb.1.le.trans (ihl c hb.2 x hx)
    have := key l b h.2 a ha
    omega

/-- Merging, with a bound on the number of steps; past the bound the lists are put end to end. -/
def merge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l₁, l₂ => l₁ ++ l₂
  | _ + 1, [], l => l
  | _ + 1, l, [] => l
  | n + 1, a :: l₁, b :: l₂ =>
    if a ≤ b then a :: merge n l₁ (b :: l₂) else b :: merge n (a :: l₁) l₂

theorem merge_perm : ∀ n l₁ l₂, (merge n l₁ l₂).Perm (l₁ ++ l₂)
  | 0, _, _ => by simp [merge]
  | _ + 1, [], _ => by simp [merge]
  | _ + 1, _ :: _, [] => by simp [merge]
  | n + 1, a :: l₁, b :: l₂ => by
    simp only [merge]
    split_ifs
    · exact (merge_perm n l₁ (b :: l₂)).cons a
    · exact ((merge_perm n (a :: l₁) l₂).cons b).trans List.perm_middle.symm

def mergePairs : List (List ℕ) → List (List ℕ)
  | l₁ :: l₂ :: r => merge 20000 l₁ l₂ :: mergePairs r
  | r => r

theorem mergePairs_perm : ∀ r, (mergePairs r).flatten.Perm r.flatten
  | l₁ :: l₂ :: r => by
    simp only [mergePairs, List.flatten_cons, ← List.append_assoc]
    exact (merge_perm _ _ _).append (mergePairs_perm r)
  | [] => by simp [mergePairs]
  | [_] => by simp [mergePairs]

def sortK : ℕ → List (List ℕ) → List (List ℕ)
  | 0, r => r
  | k + 1, r => sortK k (mergePairs r)

theorem sortK_perm : ∀ k r, (sortK k r).flatten.Perm r.flatten
  | 0, _ => List.Perm.refl _
  | k + 1, r => (sortK_perm k _).trans (mergePairs_perm r)

set_option maxRecDepth 100000 in
theorem sorted : strictAsc (sortK 15 (keys.map fun x => [x])).flatten = true := by decide +kernel

theorem keys_nodup : keys.Nodup := by
  have h := (sortK_perm 15 (keys.map fun x => [x])).nodup_iff.1 (nodup_of_strictAsc _ sorted)
  have e : ∀ l : List ℕ, (l.map fun x => [x]).flatten = l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  rwa [e] at h

theorem lt_159 {a b : ℕ} (h : a ^ 4 + b ^ 4 < N) : a < 159 := by
  by_contra h'
  push Not at h'
  have : 159 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left h' 4
  simp only [N] at h
  omega

theorem mem_pairs {a b : ℕ} (hab : a ≤ b) (h : a ^ 4 + b ^ 4 < N) : (a, b) ∈ pairs := by
  have hb : b < 159 := lt_159 (a := b) (b := a) (by omega)
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨a, lt_159 h, b, ⟨hb, hab, h⟩, rfl, rfl⟩

/-- **p. 69**: no number below `59⁴ + 158⁴` is a sum of two fourth powers in two ways; so
`133⁴ + 134⁴ = 59⁴ + 158⁴` is the least of all. -/
@[euler "E428, 69"]
theorem least {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (h : a ^ 4 + b ^ 4 = c ^ 4 + d ^ 4)
    (hN : a ^ 4 + b ^ 4 < 59 ^ 4 + 158 ^ 4) : a = c ∧ b = d := by
  have hN' : a ^ 4 + b ^ 4 < N := by simpa [N] using hN
  have := List.inj_on_of_nodup_map keys_nodup (mem_pairs hab hN')
    (mem_pairs hcd (h ▸ hN')) h
  simpa using this

end Euler.E428
