/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import PaperLib.Combinatorics.LatinSquare.EulerConjecture
import Euler.Attr

@[expose] public section

/-!
# Euler, E530: the thirty-six officers (§§ 10, 16, 19, 20, 144)

Leonhard Euler, « Recherches sur une nouvelle espèce de quarrés magiques », Verhandelingen
uitgegeven door het Zeeuwsch Genootschap der Wetenschappen te Vlissingen 9 (1782), pp. 85–239.

**What the pages state.** Can one arrange `n²` officers, of `n` ranks and of `n` regiments, in a
square, so that each row and each column has one of each rank and one of each regiment? Such a
« quarré complet » is made of two « quarrés latins ». To complete a given Latin square one looks for
its « formules directrices »: `n` cells, one in each row and in each column, whose numbers are all
different.

* § 20 (pp. 103–104): when `n` is even, the Latin square « à simple marche », whose rows are the
  numbers `1, 2, …, n` moved by one place each time, has no directrice, and so gives no solution.
* § 19 (p. 103): of the four squares of the order `4` on p. 99 only the one « à simple marche »
  refuses to be completed.
* § 144 (p. 226): Euler, having found no complete square of the order `6`, concludes that there is
  none, nor for `n = 10`, `n = 14`, « et en général à tous les nombres impairement pairs ».

**What this file proves.**

* `exists_directrice`: a Latin square which can be completed has a directrice through each cell;
* `simple_marche`, `simple_marche_not_complete`: § 20 is right, for every even `n`;
* `square_one`, `square_two`, `square_four`: § 19 is not right. Of the four squares only the first
  can be completed; the second and the fourth have no directrice either;
* `order_ten`: § 144 is not right for `n = 10`: a complete square of 100 cells;
* `thirty_six_officers`: Euler is right for `n = 6`: there is no complete square of 36 cells;
* `oddly_even`: he is wrong for every greater `n = 4k + 2`;
* `exists_complete_iff`: complete squares exist for all orders but `2` and `6`.

**Already known.** The order `6` is G. Tarry's theorem (1900); the other orders are the theorem of
Bose, Shrikhande and Parker (1959–1960).

**Limits.** The last three theorems are not proved in this library: they are translations, into
Euler's terms, of `LatinSquare.exists_orthogonal_fin_iff` of google-deepmind/formal-papers, copied
under `Vendored/` (`PaperLib.Combinatorics.LatinSquare.EulerConjecture`).
-/

open Finset Function
namespace Euler.E530

variable {n : ℕ}

/-- A « quarré latin »: each number once in each row and once in each column. -/
def IsLatin (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, Injective (L i)) ∧ ∀ j, Injective fun i => L i j

/-- Two Latin squares make a « quarré complet »: no pair of numbers comes twice. -/
def IsComplete (L M : Fin n → Fin n → Fin n) : Prop :=
  IsLatin L ∧ IsLatin M ∧ Injective fun p : Fin n × Fin n => (L p.1 p.2, M p.1 p.2)

/-- A « formule directrice »: `σ i` is the column of the cell taken in the row `i`. -/
def IsDirectrice (L : Fin n → Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : Prop :=
  Injective fun i => L i (σ i)

/-- The cells of a complete square with the same second number make a directrice of the first
square; there is one through each cell. -/
@[euler "E530, 93"]
theorem exists_directrice {L M : Fin n → Fin n → Fin n} (h : IsComplete L M) (i j : Fin n) :
    ∃ σ, IsDirectrice L σ ∧ σ i = j := by
  obtain ⟨-, hM, hLM⟩ := h
  have hb (a : Fin n) : Bijective (M a) := Finite.injective_iff_bijective.1 (hM.1 a)
  choose f hf using fun a => (hb a).2 (M i j)
  have hinj : Injective f := fun a b hab => hM.2 (f a) (by
    change M a (f a) = M b (f a)
    rw [hf a, hab, hf b])
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun a b hab => ?_, ?_⟩
  · have : ((a, f a) : Fin n × Fin n) = (b, f b) := hLM (by
      simp only [Equiv.ofBijective_apply] at hab
      simp only [hab, hf])
    exact congrArg Prod.fst this
  · exact (hb i).1 (hf i)

/-- The square « à simple marche ». -/
def simple (n : ℕ) (i j : Fin n) : Fin n := ⟨(i + j) % n, Nat.mod_lt _ i.pos⟩

/-- For an even `n` the square « à simple marche » has no directrice. -/
@[euler "E530, 103-104"]
theorem simple_marche (hn : Even n) (h0 : n ≠ 0) (σ : Equiv.Perm (Fin n)) :
    ¬ IsDirectrice (simple n) σ := by
  intro h
  have hb := Finite.injective_iff_bijective.1 h
  have h1 : ∑ i, ((simple n i (σ i) : Fin n) : ℕ) = ∑ i : Fin n, (i : ℕ) :=
    hb.sum_comp fun i : Fin n => (i : ℕ)
  have h2 : ∑ i, ((σ i : Fin n) : ℕ) = ∑ i : Fin n, (i : ℕ) :=
    Equiv.sum_comp σ fun i : Fin n => (i : ℕ)
  have h3 : ∑ i : Fin n, ((i : ℕ) + (σ i : ℕ)) ≡ ∑ i : Fin n, (i : ℕ) [MOD n] := by
    rw [← h1, Nat.ModEq, Finset.sum_nat_mod]; rfl
  rw [sum_add_distrib, h2] at h3
  have h4 : n ∣ ∑ i : Fin n, (i : ℕ) := (Nat.modEq_zero_iff_dvd).1
    (Nat.ModEq.add_left_cancel' (∑ i : Fin n, (i : ℕ)) (by simpa using h3))
  obtain ⟨q, hq⟩ := h4
  have h5 := Finset.sum_range_id_mul_two n
  rw [← Fin.sum_univ_eq_sum_range (fun i => i), hq, mul_assoc] at h5
  have h6 : q * 2 = n - 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) h5
  obtain ⟨k, hk⟩ := hn
  omega

/-- So it cannot be completed. -/
@[euler "E530, 103-104"]
theorem simple_marche_not_complete (hn : Even n) (h0 : n ≠ 0) (M : Fin n → Fin n → Fin n) :
    ¬ IsComplete (simple n) M := fun h =>
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero h0⟩
  let ⟨σ, hσ, _⟩ := exists_directrice h i i
  simple_marche hn h0 σ hσ

/-! ### The four squares of the order 4 on p. 99, with the numbers `0, 1, 2, 3` for `1, 2, 3, 4` -/

/-- The square I of p. 99. -/
def I : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- The square II of p. 99. -/
def II : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]]

/-- The square IV of p. 99. -/
def IV : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 3, 0, 2], ![2, 0, 3, 1], ![3, 2, 1, 0]]

/-- The first square can be completed. -/
@[euler "E530, 103"]
theorem square_one :
    IsComplete I ![![0, 1, 2, 3], ![2, 3, 0, 1], ![3, 2, 1, 0], ![1, 0, 3, 2]] := by
  unfold IsComplete IsLatin; decide

/-- The second square is Latin and has no directrice. -/
@[euler "E530, 103"]
theorem square_two : IsLatin II ∧ ∀ σ, ¬ IsDirectrice II σ := by
  unfold IsLatin IsDirectrice; decide +kernel

/-- The fourth square is Latin and has no directrice. -/
@[euler "E530, 103"]
theorem square_four : IsLatin IV ∧ ∀ σ, ¬ IsDirectrice IV σ := by
  unfold IsLatin IsDirectrice; decide +kernel

/-! ### The order 10 -/

/-- The ranks. -/
def ranks : Fin 10 → Fin 10 → Fin 10 := ![
  ![0, 6, 5, 4, 9, 8, 7, 1, 2, 3],
  ![7, 1, 0, 6, 5, 9, 8, 2, 3, 4],
  ![8, 7, 2, 1, 0, 6, 9, 3, 4, 5],
  ![9, 8, 7, 3, 2, 1, 0, 4, 5, 6],
  ![1, 9, 8, 7, 4, 3, 2, 5, 6, 0],
  ![3, 2, 9, 8, 7, 5, 4, 6, 0, 1],
  ![5, 4, 3, 9, 8, 7, 6, 0, 1, 2],
  ![2, 3, 4, 5, 6, 0, 1, 7, 8, 9],
  ![4, 5, 6, 0, 1, 2, 3, 8, 9, 7],
  ![6, 0, 1, 2, 3, 4, 5, 9, 7, 8]]

/-- The regiments. -/
def regiments : Fin 10 → Fin 10 → Fin 10 := ![
  ![0, 7, 8, 9, 1, 3, 5, 2, 4, 6],
  ![6, 1, 7, 8, 9, 2, 4, 3, 5, 0],
  ![5, 0, 2, 7, 8, 9, 3, 4, 6, 1],
  ![4, 6, 1, 3, 7, 8, 9, 5, 0, 2],
  ![9, 5, 0, 2, 4, 7, 8, 6, 1, 3],
  ![8, 9, 6, 1, 3, 5, 7, 0, 2, 4],
  ![7, 8, 9, 0, 2, 4, 6, 1, 3, 5],
  ![1, 2, 3, 4, 5, 6, 0, 7, 9, 8],
  ![2, 3, 4, 5, 6, 0, 1, 8, 7, 9],
  ![3, 4, 5, 6, 0, 1, 2, 9, 8, 7]]

/-- A hundred officers can be arranged as Euler asks: the conjecture of § 144 is false. -/
@[euler "E530, 226"]
theorem order_ten : IsComplete ranks regiments := by
  unfold IsComplete IsLatin; decide +kernel

/-! ### All orders -/

/-- A « quarré complet » is a pair of orthogonal Latin squares, in the sense of formal-papers. -/
theorem exists_complete_iff_orthogonal (n : ℕ) : (∃ L M : Fin n → Fin n → Fin n, IsComplete L M) ↔
    ∃ L M : LatinSquare (Fin n), L.Orthogonal M := by
  have hb {f : Fin n → Fin n} (hf : Injective f) : Bijective f :=
    Finite.injective_iff_bijective.1 hf
  constructor
  · rintro ⟨L, M, hL, hM, hLM⟩
    let A : LatinSquare (Fin n) := ⟨L, fun i => hb (hL.1 i), fun j => hb (hL.2 j)⟩
    let B : LatinSquare (Fin n) := ⟨M, fun i => hb (hM.1 i), fun j => hb (hM.2 j)⟩
    exact ⟨A, B, LatinSquare.orthogonal_iff_injective.2 hLM⟩
  · rintro ⟨L, M, h⟩
    exact ⟨L, M, ⟨fun i => (L.row_bijective i).injective, fun j => (L.col_bijective j).injective⟩,
      ⟨fun i => (M.row_bijective i).injective, fun j => (M.col_bijective j).injective⟩,
      LatinSquare.orthogonal_iff_injective.1 h⟩

/-- **§ 144, corrected**: there are complete squares of every order but `2` and `6`. -/
@[euler "E530, 226"]
theorem exists_complete_iff (n : ℕ) :
    (∃ L M : Fin n → Fin n → Fin n, IsComplete L M) ↔ n ≠ 2 ∧ n ≠ 6 :=
  (exists_complete_iff_orthogonal n).trans (LatinSquare.exists_orthogonal_fin_iff n)

/-- **§ 144**, the thirty-six officers: Euler is right, they cannot be arranged. -/
@[euler "E530, 226"]
theorem thirty_six_officers : ¬ ∃ L M : Fin 6 → Fin 6 → Fin 6, IsComplete L M :=
  fun h => ((exists_complete_iff 6).1 h).2 rfl

/-- **§ 144**, the numbers « impairement pairs »: Euler is wrong for all of them after `6`. -/
@[euler "E530, 226"]
theorem oddly_even {k : ℕ} (hk : 2 ≤ k) :
    ∃ L M : Fin (4 * k + 2) → Fin (4 * k + 2) → Fin (4 * k + 2), IsComplete L M :=
  (exists_complete_iff _).2 ⟨by omega, by omega⟩

end Euler.E530
