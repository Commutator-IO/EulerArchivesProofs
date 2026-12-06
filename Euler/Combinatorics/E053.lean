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
# Euler, E53: the bridges of Königsberg (pp. 128–140)

Leonhard Euler, « Solutio problematis ad geometriam situs pertinentis », Commentarii academiae
scientiarum Petropolitanae 8 (1741), pp. 128–140.

**What the pages state.** Pages 129–131 (§§. 2–6): can one walk across the seven bridges of
Königsberg (Fig. 1: regions `A, B, C, D`; bridges `a, b` between `A` and `B`, `c, d` between `A`
and `C`, `e` between `A` and `D`, `f` between `B` and `D`, `g` between `C` and `D`), crossing each
exactly once? A walk is written as the series of the regions it passes through; a walk across `n`
bridges takes `n + 1` letters, and two regions joined by several bridges must follow each other as
many times. Pages 132–134 (§§. 8–12): if an odd number `k` of bridges lead to `A`, the letter `A`
occurs `(k + 1) / 2` times; if an even number, `k / 2` times, or `k / 2 + 1` when the walk starts
in `A`. Page 133 (§. 9): in Königsberg `A` must occur `3` times and `B, C, D` twice each, `9`
letters in all, which is impossible with `8`. Pages 134–136 (§§. 13–14): the rule: write against
each region the number of bridges leading to it, take the halves (of the odd numbers plus one); if
their sum is the number of bridges plus one, the walk is possible starting in a region with an odd
number; if one less, starting in a region with an even number; if more, it is impossible
(Königsberg: `5, 3, 3, 3`, halves `3, 2, 2, 2`, sum `9 > 8`). Pages 136–137 (§. 15): Fig. 3, two
islands and four rivers, six regions and fifteen bridges, numbers `8, 4, 4, 3, 5, 6`, halves summing
to `16`: possible, starting in `D` or `E`, e.g. by the route `EaFbBcFdAeFfCgAhCiDkAmEnApBoElD`.
Pages 137–139 (§§. 16–19): the numbers of bridges add up to twice the number of bridges, so the
odd ones are even in number; if all are even the halves sum to the number of bridges, and one can
cross every bridge of Königsberg twice; with `2, 4, 6, …` odd numbers the halves exceed the number
of bridges by `1, 2, 3, …`. Page 139 (§. 20): more than two regions with an odd number of bridges,
no walk; two, a walk starting in one of them; none, a walk starting anywhere. Page 140 (§. 21): how
to find the walk.

**What this file proves.** The figure is a list `edges` of bridges, each a pair of regions; several
bridges may join the same two regions (a multigraph). A walk from `s` is a list of steps, each a
bridge (its index in `edges`) and the region reached (`Valid`); a route crosses each bridge exactly
once (`IsRoute`). Euler's series of letters is `letters s steps`. The counting of §§. 8–12 is one
identity (`two_mul_count`): twice the number of times a letter occurs is the number of bridges
leading to its region, plus one if the walk starts there, plus one if it ends there; hence the odd
case (`count_of_odd`), the even case (`count_of_even`), and with `n + 1` letters in all
(`sum_count_letters`) the criterion: the halves sum to at most `n + 1` (`sum_halves_le`), exactly
`n + 1` when the walk starts in an odd region and `n` when it starts in an even one
(`sum_halves_of_odd`, `sum_halves_of_even`), a walk must start in an odd region if there is one
(`odd_start`), and there are `0` or `2` odd regions (`odd_count_eq_zero_or_two`). The handshake of
§. 16 (`sum_bridgesTo`) and the sum of the halves of §§. 18–19 (`two_mul_sum_halves`) hold for any
figure. For Königsberg: the numbers `5, 3, 3, 3`, the halves summing to `9`, and no route
(`konigsberg_no_route`); a route crossing every bridge twice (`konigsberg_twice`, §. 18). For
Fig. 3: the numbers `8, 4, 4, 3, 5, 6`, the halves summing to `16`, Euler's route crossing each
bridge exactly once (`fig3_route`), and every route starting in `D` or `E` (`fig3_start`). The
concrete facts are checked by `decide`.

**Where they differ.** Euler proves only that his condition is necessary; the sufficiency he asserts
(§§. 13, 18–20: « tum transitus fieri potest ») is not proved in the paper (§. 21 only sketches how
to find the walk) and is not formalised here (it is Hierholzer's theorem, 1873). As stated it also
needs the figure to be connected: two pairs of regions each joined by two bridges, and not to each
other, have every number even and no route (`twoIslands_no_route`). Mathlib's Eulerian walks
(`SimpleGraph.Walk.IsEulerian`, `IsEulerian.card_odd_degree`) are for simple graphs, where two
regions are joined by at most one edge, and do not apply to Königsberg; the proofs here are on
lists. Fig. 2 (one region with six bridges) is not formalised. The misprints of the transcription
(ABDG for ABDC, p. 130; asteristico, p. 135) do not touch the statements.
-/

namespace Euler.E053

/-! ### Pages 129–131: walks and Euler's series of letters -/

section Walks

variable {R : Type*}

/-- The bridge `e` joins the regions `x` and `y`, in one direction or the other. -/
abbrev Joins (e : R × R) (x y : R) : Prop := (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x)

/-- A walk from a region: each step is a bridge, by its index in `edges`, and the region it leads
to; `Valid edges s steps` says that each bridge joins the region left and the region reached. -/
def Valid (edges : List (R × R)) : R → List (Fin edges.length × R) → Prop
  | _, [] => True
  | x, (b, y) :: rest => Joins (edges.get b) x y ∧ Valid edges y rest

theorem valid_cons {edges : List (R × R)} {x y : R} {b : Fin edges.length}
    {rest : List (Fin edges.length × R)} :
    Valid edges x ((b, y) :: rest) ↔ Joins (edges.get b) x y ∧ Valid edges y rest := Iff.rfl

instance decValid [DecidableEq R] (edges : List (R × R)) :
    ∀ x steps, Decidable (Valid edges x steps)
  | _, [] => isTrue trivial
  | _, (_, y) :: rest =>
    haveI := decValid edges y rest
    decidable_of_iff _ valid_cons.symm

/-- The region where a walk ends. -/
def finish {n : ℕ} : R → List (Fin n × R) → R
  | x, [] => x
  | _, (_, y) :: rest => finish y rest

/-- Euler's series of letters (§§. 4–5): the region of departure, then each region reached. -/
def letters {n : ℕ} (s : R) (steps : List (Fin n × R)) : List R := s :: steps.map Prod.snd

/-- A route crossing every bridge exactly once: a walk whose bridges are all different and as
many as the bridges of the figure. -/
def IsRoute (edges : List (R × R)) (s : R) (steps : List (Fin edges.length × R)) : Prop :=
  Valid edges s steps ∧ (steps.map Prod.fst).Nodup ∧ steps.length = edges.length

instance [DecidableEq R] (edges : List (R × R)) (s : R) (steps : List (Fin edges.length × R)) :
    Decidable (IsRoute edges s steps) :=
  inferInstanceAs (Decidable (Valid edges s steps ∧ (steps.map Prod.fst).Nodup ∧
    steps.length = edges.length))

/-- **pp. 130–131, §. 5.** A route across `n` bridges is written with `n + 1` letters. -/
@[euler "E53, 130–131"]
theorem length_letters {edges : List (R × R)} {s : R} {steps : List (Fin edges.length × R)}
    (hr : IsRoute edges s steps) : (letters s steps).length = edges.length + 1 := by
  show (s :: steps.map Prod.snd).length = edges.length + 1
  rw [List.length_cons, List.length_map, hr.2.2]

end Walks

/-! ### Pages 132–135: how often a letter occurs -/

section Counting

variable {R : Type*} [DecidableEq R]

/-- The number of ends of the bridge `e` in the region `X`. -/
def ends (X : R) (e : R × R) : ℕ := (if e.1 = X then 1 else 0) + (if e.2 = X then 1 else 0)

/-- Euler's « numerus pontium, qui in regionem `X` conducunt ». -/
def bridgesTo (edges : List (R × R)) (X : R) : ℕ := (edges.map (ends X)).sum

theorem ends_of_joins (X : R) {e : R × R} {x y : R} (h : Joins e x y) :
    ends X e = (if x = X then 1 else 0) + (if y = X then 1 else 0) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ends, h1, h2]
  · rw [ends, h1, h2]
    omega

theorem count_cons_eq (x X : R) (l : List R) :
    (x :: l).count X = l.count X + if x = X then 1 else 0 := by
  by_cases h : x = X
  · subst h
    rw [List.count_cons_self, ite_eq_left rfl]
  · rw [List.count_cons_of_ne h, ite_eq_right h, Nat.add_zero]

theorem two_mul_count_aux (edges : List (R × R)) (X : R) :
    ∀ (s : R) (steps : List (Fin edges.length × R)), Valid edges s steps →
      2 * (letters s steps).count X = (steps.map fun st => ends X (edges.get st.1)).sum +
        (if s = X then 1 else 0) + (if finish s steps = X then 1 else 0)
  | s, [], _ => by
    show 2 * List.count X [s] = 0 + (if s = X then 1 else 0) + (if s = X then 1 else 0)
    rw [count_cons_eq, List.count_nil]
    omega
  | s, (b, y) :: rest, h => by
    have ih := two_mul_count_aux edges X y rest (valid_cons.1 h).2
    have he := ends_of_joins X (valid_cons.1 h).1
    show 2 * List.count X (s :: letters y rest) =
      ends X (edges.get b) + (rest.map fun st => ends X (edges.get st.1)).sum +
        (if s = X then 1 else 0) + (if finish y rest = X then 1 else 0)
    rw [count_cons_eq, he]
    omega

/-- On a route, the bridges leading to `X` are counted along the route. -/
theorem bridgesTo_eq_sum {edges : List (R × R)} {steps : List (Fin edges.length × R)}
    (hnd : (steps.map Prod.fst).Nodup) (hl : steps.length = edges.length) (X : R) :
    bridgesTo edges X = (steps.map fun st => ends X (edges.get st.1)).sum := by
  have hp : List.Perm (steps.map Prod.fst) (List.finRange edges.length) :=
    (hnd.subperm fun x _ => List.mem_finRange x).perm_of_length_le (by simp [hl])
  have h := (hp.map fun b => ends X (edges.get b)).sum_eq
  rw [List.map_map] at h
  unfold bridgesTo
  conv_lhs => rw [← List.map_get_finRange edges, List.map_map]
  exact h.symm

variable {edges : List (R × R)} {s : R} {steps : List (Fin edges.length × R)}

/-- **pp. 131–134, §§. 8–12.** Twice the number of times the letter `X` occurs is the number of
bridges leading to `X`, plus one if the route starts in `X`, plus one if it ends there. -/
@[euler "E53, 131–134"]
theorem two_mul_count (hr : IsRoute edges s steps) (X : R) :
    2 * (letters s steps).count X =
      bridgesTo edges X + (if s = X then 1 else 0) + (if finish s steps = X then 1 else 0) := by
  rw [bridgesTo_eq_sum hr.2.1 hr.2.2]
  exact two_mul_count_aux edges X s steps hr.1

/-- **p. 132, §. 8.** If an odd number of bridges lead to `X`, the letter `X` occurs half that
number plus one half times. -/
@[euler "E53, 132"]
theorem count_of_odd (hr : IsRoute edges s steps) {X : R} (hX : Odd (bridgesTo edges X)) :
    (letters s steps).count X = (bridgesTo edges X + 1) / 2 := by
  have h := two_mul_count hr X
  have hA : (if s = X then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hF : (if finish s steps = X then 1 else 0) ≤ 1 := by split_ifs <;> omega
  obtain ⟨k, hk⟩ := hX
  omega

/-- **pp. 133–134, §§. 11–12.** If an even number of bridges lead to `X`, the letter `X` occurs half
that number of times, plus one if the route starts in `X`. -/
@[euler "E53, 133–134"]
theorem count_of_even (hr : IsRoute edges s steps) {X : R} (hX : Even (bridgesTo edges X)) :
    (letters s steps).count X = bridgesTo edges X / 2 + (if s = X then 1 else 0) := by
  have h := two_mul_count hr X
  have hA : (if s = X then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hF : (if finish s steps = X then 1 else 0) ≤ 1 := by split_ifs <;> omega
  obtain ⟨k, hk⟩ := hX
  omega

/-- **pp. 134–135, §. 13.** If some region has an odd number of bridges, a route starts in a region
with an odd number of bridges. -/
@[euler "E53, 134–135"]
theorem odd_start (hr : IsRoute edges s steps) {X : R} (hX : Odd (bridgesTo edges X)) :
    Odd (bridgesTo edges s) := by
  by_contra h
  rw [Nat.not_odd_iff_even] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hj⟩ := hX
  have hs := two_mul_count hr s
  have hx := two_mul_count hr X
  rw [ite_eq_left rfl] at hs
  by_cases hf : finish s steps = s
  · rw [hf] at hx
    omega
  · rw [ite_eq_right hf] at hs
    omega

theorem sum_count_eq_length [Fintype R] (l : List R) : ∑ X, l.count X = l.length := by
  rw [← List.sum_toFinset_count_eq_length l]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro X _ hX
  exact List.count_eq_zero.2 fun h => hX (List.mem_toFinset.2 h)

/-- **pp. 130–131, §. 5.** The letters of a route, counted region by region, are `n + 1`. -/
@[euler "E53, 130–131"]
theorem sum_count_letters [Fintype R] (hr : IsRoute edges s steps) :
    ∑ X, (letters s steps).count X = edges.length + 1 := by
  rw [sum_count_eq_length, length_letters hr]

/-- **pp. 134–136, §§. 13–14, the rule.** On a route, the halves (`k / 2` for an even number `k`
of bridges, `(k + 1) / 2` for an odd one) sum to at most the number of bridges plus one. -/
@[euler "E53, 134–136"]
theorem sum_halves_le [Fintype R] (hr : IsRoute edges s steps) :
    ∑ X, (bridgesTo edges X + 1) / 2 ≤ edges.length + 1 := by
  calc ∑ X, (bridgesTo edges X + 1) / 2 ≤ ∑ X, (letters s steps).count X :=
        Finset.sum_le_sum fun X _ => by
          have := two_mul_count hr X
          omega
    _ = edges.length + 1 := sum_count_letters hr

end Counting

/-! ### Pages 137–139: the numbers of bridges add up to twice the number of bridges -/

section Handshake

variable {R : Type*} [DecidableEq R] [Fintype R]

theorem sum_ends (e : R × R) : ∑ X, ends X e = 2 := by
  unfold ends
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

/-- **p. 137, §. 16.** The numbers of bridges leading to the regions add up to twice the number of
bridges: each bridge is counted at both its ends. -/
@[euler "E53, 137"]
theorem sum_bridgesTo (edges : List (R × R)) : ∑ X, bridgesTo edges X = 2 * edges.length := by
  induction edges with
  | nil => simp [bridgesTo]
  | cons e es ih =>
    have h : ∀ X, bridgesTo (e :: es) X = ends X e + bridgesTo es X := fun X => rfl
    simp only [h, Finset.sum_add_distrib, ih, sum_ends, List.length_cons]
    ring

omit [DecidableEq R] in
theorem card_odd_eq_sum (f : R → ℕ) :
    (Finset.univ.filter fun X => Odd (f X)).card = ∑ X, f X % 2 := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  split_ifs with h
  · rw [Nat.odd_iff] at h
    omega
  · rw [Nat.odd_iff] at h
    omega

/-- **pp. 138–139, §§. 17–19.** Twice the sum of the halves is twice the number of bridges plus the
number of regions with an odd number of bridges, which is therefore even: the halves exceed the
number of bridges by `0, 1, 2, …` for `0, 2, 4, …` odd regions. -/
@[euler "E53, 138–139"]
theorem two_mul_sum_halves (edges : List (R × R)) :
    2 * ∑ X, (bridgesTo edges X + 1) / 2 =
      2 * edges.length + (Finset.univ.filter fun X => Odd (bridgesTo edges X)).card := by
  rw [card_odd_eq_sum, Finset.mul_sum, ← sum_bridgesTo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  omega

/-- **p. 138, §. 17.** The regions with an odd number of bridges are even in number. -/
@[euler "E53, 138"]
theorem even_card_odd (edges : List (R × R)) :
    Even (Finset.univ.filter fun X => Odd (bridgesTo edges X)).card := by
  have h := two_mul_sum_halves edges
  exact ⟨∑ X, (bridgesTo edges X + 1) / 2 - edges.length, by omega⟩

variable {edges : List (R × R)} {s : R} {steps : List (Fin edges.length × R)}

/-- **p. 139, §§. 19–20.** If there is a route, the regions with an odd number of bridges are none
or two. -/
@[euler "E53, 139"]
theorem odd_count_eq_zero_or_two (hr : IsRoute edges s steps) :
    (Finset.univ.filter fun X => Odd (bridgesTo edges X)).card = 0 ∨
      (Finset.univ.filter fun X => Odd (bridgesTo edges X)).card = 2 := by
  have h1 := two_mul_sum_halves edges
  have h2 := sum_halves_le hr
  omega

/-- **pp. 134–135, §. 13.** A route starting in a region with an odd number of bridges has its
halves summing to the number of bridges plus one. -/
@[euler "E53, 134–135"]
theorem sum_halves_of_odd (hr : IsRoute edges s steps) (hs : Odd (bridgesTo edges s)) :
    ∑ X, (bridgesTo edges X + 1) / 2 = edges.length + 1 := by
  have h1 := two_mul_sum_halves edges
  have h2 := sum_halves_le hr
  rw [card_odd_eq_sum] at h1
  have h3 : bridgesTo edges s % 2 ≤ ∑ X, bridgesTo edges X % 2 :=
    Finset.single_le_sum (f := fun X => bridgesTo edges X % 2) (fun X _ => Nat.zero_le _)
      (Finset.mem_univ s)
  rw [Nat.odd_iff] at hs
  omega

/-- **pp. 134–135, §. 13.** A route starting in a region with an even number of bridges has its
halves summing to the number of bridges: then every number is even. -/
@[euler "E53, 134–135"]
theorem sum_halves_of_even (hr : IsRoute edges s steps) (hs : Even (bridgesTo edges s)) :
    ∑ X, (bridgesTo edges X + 1) / 2 = edges.length := by
  have h1 := two_mul_sum_halves edges
  rw [card_odd_eq_sum] at h1
  have h3 : ∑ X, bridgesTo edges X % 2 = 0 := Finset.sum_eq_zero fun X _ => by
    have h : ¬ Odd (bridgesTo edges X) := fun hX => Nat.not_odd_iff_even.2 hs (odd_start hr hX)
    rw [Nat.odd_iff] at h
    omega
  omega

end Handshake

/-! ### Pages 129–136: Königsberg (Fig. 1) -/

/-- The regions of Fig. 1: `A` the island (der Kneiphof), `B` and `C` the two banks, `D` the land
between the branches. -/
inductive Fig1
  | A | B | C | D
  deriving DecidableEq, Fintype

/-- The seven bridges of Fig. 1: `a, b` (`A`–`B`), `c, d` (`A`–`C`), `e` (`A`–`D`), `f` (`B`–`D`),
`g` (`C`–`D`). -/
def konigsberg : List (Fig1 × Fig1) :=
  [(.A, .B), (.A, .B), (.A, .C), (.A, .C), (.A, .D), (.B, .D), (.C, .D)]

/-- **pp. 132–133, §. 9.** Five bridges lead to `A`, three to each of `B`, `C`, `D`. -/
@[euler "E53, 132–133"]
theorem konigsberg_bridgesTo : bridgesTo konigsberg .A = 5 ∧ bridgesTo konigsberg .B = 3 ∧
    bridgesTo konigsberg .C = 3 ∧ bridgesTo konigsberg .D = 3 := by
  decide

/-- **p. 136, §. 14.** The halves `3, 2, 2, 2` sum to `9`, more than `7 + 1`. -/
@[euler "E53, 136"]
theorem konigsberg_halves : ∑ X : Fig1, (bridgesTo konigsberg X + 1) / 2 = 9 := by
  decide

/-- **p. 133, §. 9 and p. 136, §. 14.** No route crosses each bridge of Königsberg exactly once. -/
@[euler "E53, 133"]
theorem konigsberg_no_route (s : Fig1) (steps : List (Fin konigsberg.length × Fig1)) :
    ¬ IsRoute konigsberg s steps := by
  intro hr
  have h := sum_halves_le hr
  rw [konigsberg_halves] at h
  have h7 : konigsberg.length = 7 := rfl
  omega

/-- **p. 138, §. 17.** In Königsberg four regions have an odd number of bridges. -/
@[euler "E53, 138"]
theorem konigsberg_odd : (Finset.univ.filter fun X => Odd (bridgesTo konigsberg X)).card = 4 := by
  decide

/-- Each bridge of Königsberg taken twice (§. 18). -/
def konigsbergTwice : List (Fig1 × Fig1) := konigsberg ++ konigsberg

instance : NeZero konigsbergTwice.length := ⟨by decide⟩

/-- **p. 138, §. 18.** One can cross every bridge of Königsberg twice: a route on the bridges
counted twice (the index `7 + i` is the second crossing of the bridge `i`). -/
@[euler "E53, 138"]
theorem konigsberg_twice : IsRoute konigsbergTwice .A
    [(11, .D), (13, .C), (10, .A), (9, .C), (6, .D), (12, .B), (8, .A), (7, .B), (5, .D),
      (4, .A), (3, .C), (2, .A), (1, .B), (0, .A)] := by
  decide

/-! ### Pages 136–137: Fig. 3 -/

/-- The regions of Fig. 3: the islands `A` and `B`, and `C, D, E, F` around them. -/
inductive Fig3
  | A | B | C | D | E | F
  deriving DecidableEq, Fintype

/-- The fifteen bridges of Fig. 3, in the order `a, b, c, d, e, f, g, h, i, k, l, m, n, o, p`
(indices `0` to `14`). -/
def fig3Bridges : List (Fig3 × Fig3) :=
  [(.E, .F), (.B, .F), (.B, .F), (.A, .F), (.A, .F), (.C, .F), (.A, .C), (.A, .C), (.C, .D),
    (.A, .D), (.D, .E), (.A, .E), (.A, .E), (.B, .E), (.A, .B)]

instance : NeZero fig3Bridges.length := ⟨by decide⟩

/-- **pp. 136–137, §. 15.** Eight bridges lead to `A`, four to `B`, four to `C`, three to `D`, five
to `E`, six to `F`; the halves sum to `16`, the number of bridges plus one. -/
@[euler "E53, 136–137"]
theorem fig3_bridgesTo : bridgesTo fig3Bridges .A = 8 ∧ bridgesTo fig3Bridges .B = 4 ∧
    bridgesTo fig3Bridges .C = 4 ∧ bridgesTo fig3Bridges .D = 3 ∧
    bridgesTo fig3Bridges .E = 5 ∧ bridgesTo fig3Bridges .F = 6 ∧
    ∑ X : Fig3, (bridgesTo fig3Bridges X + 1) / 2 = 16 := by
  decide

/-- Euler's route `EaFbBcFdAeFfCgAhCiDkAmEnApBoElD`, from `E`. -/
def fig3Route : List (Fin fig3Bridges.length × Fig3) :=
  [(0, .F), (1, .B), (2, .F), (3, .A), (4, .F), (5, .C), (6, .A), (7, .C), (8, .D), (9, .A),
    (11, .E), (12, .A), (14, .B), (13, .E), (10, .D)]

/-- **p. 137, §. 15.** Euler's route crosses each of the fifteen bridges exactly once. -/
@[euler "E53, 137"]
theorem fig3_route : IsRoute fig3Bridges .E fig3Route := by
  decide

/-- **p. 137, §. 15.** Every such route starts in `D` or `E`. -/
@[euler "E53, 137"]
theorem fig3_start {s : Fig3} {steps : List (Fin fig3Bridges.length × Fig3)}
    (hr : IsRoute fig3Bridges s steps) : s = .D ∨ s = .E := by
  have h := odd_start hr (X := .D) (by decide)
  revert h
  cases s <;> decide

/-! ### Page 139: the sufficiency needs a connected figure -/

/-- `A` and `B` joined by two bridges, `C` and `D` joined by two bridges. -/
def twoIslands : List (Fig1 × Fig1) := [(.A, .B), (.A, .B), (.C, .D), (.C, .D)]

/-- The two sides of `twoIslands`. -/
def side : Fig1 → Bool
  | .A => true
  | .B => true
  | .C => false
  | .D => false

theorem side_step : ∀ (b : Fin twoIslands.length) (x y : Fig1),
    Joins (twoIslands.get b) x y → side y = side x := by
  decide

theorem side_letters : ∀ (x : Fig1) (steps : List (Fin twoIslands.length × Fig1)),
    Valid twoIslands x steps → ∀ y ∈ letters x steps, side y = side x
  | x, [], _, y, hy => by
    rw [letters, List.map_nil, List.mem_singleton] at hy
    rw [hy]
  | x, (b, z) :: rest, h, y, hy => by
    have hz : side z = side x := side_step b x z (valid_cons.1 h).1
    have ih := side_letters z rest (valid_cons.1 h).2
    rw [letters, List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rfl
    · rw [← hz]
      exact ih y hy

/-- **p. 139, §. 20, needing a hypothesis.** Every region of `twoIslands` has an even number of
bridges, yet no route crosses each bridge exactly once: Euler's « in quacunque regione ambulandi
initium ponatur » needs the figure to be connected. -/
@[euler "E53, 139"]
theorem twoIslands_no_route : (∀ X, Even (bridgesTo twoIslands X)) ∧
    ∀ (s : Fig1) (steps : List (Fin twoIslands.length × Fig1)), ¬ IsRoute twoIslands s steps := by
  refine ⟨by decide, fun s steps hr => ?_⟩
  obtain ⟨X, hX, hd⟩ : ∃ X, side X ≠ side s ∧ bridgesTo twoIslands X = 2 := by
    cases s <;> decide
  have h0 : (letters s steps).count X = 0 :=
    List.count_eq_zero.2 fun h => hX (side_letters s steps hr.1 X h)
  have h1 := count_of_even hr (X := X) ⟨1, by omega⟩
  omega

end Euler.E053
