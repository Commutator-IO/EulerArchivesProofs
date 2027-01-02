/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Root
import TauCeti.Data.ZMod.Thue
import Euler.Attr

@[expose] public section

/-!
# Euler, E796: three squares of which any two, less the third, make a square (pp. 105–118)

Leonhard Euler, « Recherches sur le problème de trois nombres carrés tels, que la somme de deux
quelconques, moins le troisième, fasse un nombre carré », Opera postuma 1 (1862), pp. 105–118.

**What the pages state.** P. 106: the like question for four squares is impossible. P. 107:
`149, 241, 269` « seem to be the smallest » roots. P. 112: a table of the simplest results, of which
the roots do not exceed a thousand: five triples. P. 115: a rule for as many solutions as one
wants, from `ss = tt + 2uu`. P. 117: another one.

**What this file proves.** The impossibility for four squares (`page_106`); that the three roots
are odd when they have no common divisor (`page_105`); that the table is complete below a thousand
(`table_complete`, `table_right`), so that `149, 241, 269` are the smallest (`page_107`); the
rules of pp. 115 and 117 (`page_115`, `page_117`).

The first attempts and the first two methods: the formulas of §§ 4–6 and the roots
`149, 269, 241` (`section_4`, `section_5`, `section_6`); the uniqueness identity of § 9
(`section_9`); the residues `1` and `3` modulo `8` (`section_11`) and the table of § 12
(`section_12`); Euler's proof, by Fermat's theorem, that a prime `8n + 1` divides some `c⁴ⁿ + 1`
and a prime `8n + 3` divides `2⁴ⁿ⁺¹ + 1` (`section_13`, `section_14`); the first method
(`section_14_product`, `section_16`, `section_17`, `section_18`, `sections_19_20`) with its
examples (`section_21`) and table, where the last `r` is `17`, printed `289` (`section_22`); the
second method (`section_23`, `section_24`) with its examples, where `g = −51` is printed `51`
(`section_25`).

That every prime `8n + 1` or `8n + 3` is `aa + 2bb`, which Euler says can be proved rigorously,
is proved by Thue's lemma from Tau Ceti (`section_13_prime`).

**Limits.** Euler does not say that his table is complete.
-/

namespace Euler.E796

/-- **§ 1, p. 105**: the three conditions. -/
def Good (x y z : ℤ) : Prop :=
  IsSquare (y ^ 2 + z ^ 2 - x ^ 2) ∧ IsSquare (x ^ 2 + z ^ 2 - y ^ 2) ∧
    IsSquare (x ^ 2 + y ^ 2 - z ^ 2)

/-- Squares modulo four. -/
theorem mod_four {p e : ℤ} (h : IsSquare e) (hp : e = p) :
    ∃ r : ZMod 4, (p : ZMod 4) = r * r := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r, by rw [← hp]; push_cast; ring⟩

/-- **§ 2, pp. 105–106**: the three roots are all even or all odd. -/
@[euler "E796, 105"]
theorem page_105 {x y z : ℤ} (h : Good x y z) :
    (Even x ∧ Even y ∧ Even z) ∨ (Odd x ∧ Odd y ∧ Odd z) := by
  obtain ⟨a, ha⟩ := mod_four h.1 rfl
  obtain ⟨b, hb⟩ := mod_four h.2.1 rfl
  obtain ⟨c, hc⟩ := mod_four h.2.2 rfl
  push_cast at ha hb hc
  have key : ∀ x y z a b c : ZMod 4, y ^ 2 + z ^ 2 - x ^ 2 = a * a →
      x ^ 2 + z ^ 2 - y ^ 2 = b * b → x ^ 2 + y ^ 2 - z ^ 2 = c * c →
      (2 * x = 0 ∧ 2 * y = 0 ∧ 2 * z = 0) ∨ (2 * x = 2 ∧ 2 * y = 2 ∧ 2 * z = 2) := by
    decide +kernel
  have e0 (n : ℤ) (hn : 2 * (n : ZMod 4) = 0) : Even n := by
    have : ((2 * n : ℤ) : ZMod 4) = 0 := by push_cast; exact hn
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact Int.even_iff.2 (by omega)
  have e1 (n : ℤ) (hn : 2 * (n : ZMod 4) = 2) : Odd n := by
    have : ((2 * n - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hn]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact Int.odd_iff.2 (by omega)
  rcases key _ _ _ _ _ _ ha hb hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨e0 _ h1, e0 _ h2, e0 _ h3⟩
  · exact .inr ⟨e1 _ h1, e1 _ h2, e1 _ h3⟩

/-- **§ 3, p. 106**: four squares of which any three, less the fourth, make a square have even
roots; so there are none with roots that have no common divisor. -/
@[euler "E796, 106"]
theorem page_106 {x y z v : ℤ} (h1 : IsSquare (y ^ 2 + z ^ 2 + v ^ 2 - x ^ 2))
    (h2 : IsSquare (x ^ 2 + z ^ 2 + v ^ 2 - y ^ 2))
    (h3 : IsSquare (x ^ 2 + y ^ 2 + v ^ 2 - z ^ 2))
    (h4 : IsSquare (x ^ 2 + y ^ 2 + z ^ 2 - v ^ 2)) :
    Even x ∧ Even y ∧ Even z ∧ Even v := by
  have sq4 (e : ℤ) (h : IsSquare e) : e % 4 = 0 ∨ e % 4 = 1 := by
    obtain ⟨r, rfl⟩ := h
    rcases Int.even_or_odd' r with ⟨k, rfl | rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  have par (n : ℤ) : (n % 2 = 0 ∧ n ^ 2 % 4 = 0) ∨ (n % 2 = 1 ∧ n ^ 2 % 4 = 1) := by
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  have g1 := sq4 _ h1
  have g2 := sq4 _ h2
  have g3 := sq4 _ h3
  have g4 := sq4 _ h4
  simp only [Int.even_iff]
  rcases par x with p1 | p1 <;> rcases par y with p2 | p2 <;> rcases par z with p3 | p3 <;>
    rcases par v with p4 | p4 <;> omega

/-- **§ 29, p. 115**: the rule, from `ss = tt + 2uu`, with the three roots `p`, `q`, `r`. -/
@[euler "E796, 115"]
theorem page_115 (s t u x y z : ℤ) (h : s ^ 2 = t ^ 2 + 2 * u ^ 2)
    (hx : x = s * (s + u) * (3 * s + 4 * u) - 2 * t ^ 2 * (s + 2 * u))
    (hy : y = s * (s + u) * (3 * s + 4 * u) + 2 * t ^ 2 * (s + 2 * u))
    (hz : z = s * t * (3 * s + 4 * u) + 2 * t * (s + 2 * u) ^ 2) :
    y ^ 2 + z ^ 2 - x ^ 2 = (s * t * (3 * s + 4 * u) + 4 * t * (s + u) * (s + 2 * u)) ^ 2 ∧
    x ^ 2 + z ^ 2 - y ^ 2 = (s * t * (3 * s + 4 * u) - 4 * t * (s + u) * (s + 2 * u)) ^ 2 ∧
    x ^ 2 + y ^ 2 - z ^ 2 =
      (s * (s + 2 * u) * (3 * s + 4 * u) - 4 * t ^ 2 * (s + 2 * u)) ^ 2 := by
  subst hx hy hz
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (9 * s ^ 4 + 24 * s ^ 3 * u + 8 * s ^ 2 * t ^ 2 + 16 * s ^ 2 * u ^ 2 +
    32 * s * t ^ 2 * u + 32 * t ^ 2 * u ^ 2) * h

/-- **§§ 34–38, p. 117**: the fourth method, from two arbitrary numbers `a`, `b`. -/
@[euler "E796, 117"]
theorem page_117 (a b A B f g m n x y z : ℤ) (hA : A = a ^ 2 + a * b) (hB : B = a * b - b ^ 2)
    (hf : f = A ^ 2 - B ^ 2) (hg : g = -2 * A * B) (hm : m = f + g) (hn : n = f - g)
    (hx : x = m ^ 2 * A - n ^ 2 * B) (hy : y = m ^ 2 * A + n ^ 2 * B) (hz : z = m * n * (A - B)) :
    y ^ 2 + z ^ 2 - x ^ 2 = (m * n * (a ^ 2 + 2 * a * b - b ^ 2)) ^ 2 ∧
    x ^ 2 + z ^ 2 - y ^ 2 = (m * n * (a ^ 2 - 2 * a * b - b ^ 2)) ^ 2 ∧
    x ^ 2 + y ^ 2 - z ^ 2 = (m * n * (A + B) + (m ^ 2 - n ^ 2) * (A - B)) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, hy, hz, hA, hB]; ring
  · rw [hx, hy, hz, hA, hB]; ring
  · rw [hx, hy, hz, hm, hn, hf, hg]; ring

/-- The odd numbers `x < 1000` and `P < x` for which `2xx − PP` is a square. -/
def pairs : List (ℕ × ℕ) :=
  [(5, 1), (13, 7), (15, 3), (17, 7), (25, 5), (25, 17), (29, 1), (35, 7), (37, 23), (39, 21),
   (41, 31), (45, 9), (51, 21), (53, 17), (55, 11), (61, 49), (65, 13), (65, 23), (65, 35), (65,
   47), (73, 7), (75, 15), (75, 51), (85, 17), (85, 35), (85, 41), (85, 71), (87, 3), (89, 41),
   (91, 49), (95, 19), (97, 7), (101, 79), (105, 21), (109, 31), (111, 69), (113, 97), (115,
   23), (117, 63), (119, 49), (123, 93), (125, 25), (125, 73), (125, 85), (135, 27), (137, 17),
   (143, 77), (145, 5), (145, 29), (145, 119), (145, 127), (149, 89), (153, 63), (155, 31),
   (157, 47), (159, 51), (165, 33), (169, 1), (169, 91), (173, 113), (175, 35), (175, 119),
   (181, 161), (183, 147), (185, 37), (185, 49), (185, 115), (185, 119), (187, 77), (193, 73),
   (195, 39), (195, 69), (195, 105), (195, 141), (197, 167), (203, 7), (205, 23), (205, 41),
   (205, 103), (205, 155), (215, 43), (219, 21), (221, 31), (221, 91), (221, 119), (221, 199),
   (225, 45), (225, 153), (229, 161), (233, 103), (235, 47), (241, 89), (245, 49), (247, 133),
   (255, 51), (255, 105), (255, 123), (255, 213), (257, 223), (259, 161), (261, 9), (265, 53),
   (265, 85), (265, 151), (265, 241), (267, 123), (269, 191), (273, 147), (275, 55), (275, 187),
   (277, 137), (281, 71), (285, 57), (287, 217), (289, 79), (289, 119), (291, 21), (293, 217),
   (295, 59), (299, 161), (303, 237), (305, 17), (305, 61), (305, 137), (305, 245), (313, 287),
   (315, 63), (317, 233), (319, 11), (323, 133), (325, 49), (325, 65), (325, 115), (325, 175),
   (325, 221), (325, 235), (325, 287), (327, 93), (333, 207), (335, 67), (337, 113), (339, 291),
   (345, 69), (349, 119), (351, 189), (353, 47), (355, 71), (357, 147), (365, 35), (365, 73),
   (365, 281), (365, 337), (369, 279), (371, 119), (373, 23), (375, 75), (375, 219), (375, 255),
   (377, 13), (377, 193), (377, 203), (377, 217), (385, 77), (389, 151), (391, 161), (395, 79),
   (397, 97), (401, 359), (403, 217), (405, 81), (407, 253), (409, 271), (411, 51), (415, 83),
   (421, 391), (425, 7), (425, 85), (425, 175), (425, 205), (425, 289), (425, 329), (425, 355),
   (427, 343), (429, 231), (433, 263), (435, 15), (435, 87), (435, 357), (435, 381), (445, 89),
   (445, 193), (445, 205), (445, 353), (447, 267), (449, 71), (451, 341), (455, 91), (455, 161),
   (455, 245), (455, 329), (457, 257), (459, 189), (461, 119), (465, 93), (471, 141), (475, 95),
   (475, 323), (477, 153), (481, 41), (481, 259), (481, 299), (481, 449), (485, 35), (485, 97),
   (485, 383), (485, 439), (493, 17), (493, 203), (493, 313), (493, 343), (495, 99), (505, 41),
   (505, 101), (505, 239), (505, 395), (507, 3), (507, 273), (509, 239), (511, 49), (515, 103),
   (519, 339), (521, 161), (525, 105), (525, 357), (527, 217), (533, 127), (533, 287), (533,
   403), (533, 433), (535, 107), (541, 79), (543, 483), (545, 109), (545, 155), (545, 329),
   (545, 511), (549, 441), (551, 19), (555, 111), (555, 147), (555, 345), (555, 357), (557,
   367), (559, 301), (561, 231), (565, 7), (565, 113), (565, 217), (565, 485), (569, 289), (575,
   115), (575, 391), (577, 527), (579, 219), (583, 187), (585, 117), (585, 207), (585, 315),
   (585, 423), (591, 501), (593, 97), (595, 119), (595, 245), (595, 287), (595, 497), (601,
   311), (605, 121), (609, 21), (611, 329), (613, 577), (615, 69), (615, 123), (615, 309), (615,
   465), (617, 503), (623, 287), (625, 125), (625, 191), (625, 365), (625, 425), (629, 31),
   (629, 259), (629, 391), (629, 521), (635, 127), (637, 343), (641, 409), (645, 129), (653,
   257), (655, 131), (657, 63), (661, 289), (663, 93), (663, 273), (663, 357), (663, 597), (665,
   133), (667, 23), (671, 539), (673, 167), (675, 135), (675, 459), (677, 623), (679, 49), (685,
   85), (685, 137), (685, 511), (685, 647), (687, 483), (689, 161), (689, 221), (689, 371),
   (689, 569), (695, 139), (697, 73), (697, 287), (697, 487), (697, 527), (699, 309), (701,
   391), (703, 437), (705, 141), (707, 553), (709, 401), (715, 143), (715, 253), (715, 385),
   (715, 517), (723, 267), (725, 25), (725, 145), (725, 263), (725, 311), (725, 493), (725,
   595), (725, 635), (731, 301), (733, 617), (735, 147), (741, 399), (745, 149), (745, 217),
   (745, 445), (745, 497), (755, 151), (757, 127), (761, 721), (763, 217), (765, 153), (765,
   315), (765, 369), (765, 639), (767, 413), (769, 119), (771, 669), (773, 553), (775, 155),
   (775, 527), (777, 483), (779, 589), (783, 27), (785, 157), (785, 235), (785, 463), (785,
   727), (791, 679), (793, 233), (793, 427), (793, 607), (793, 637), (795, 159), (795, 255),
   (795, 453), (795, 723), (797, 17), (799, 329), (801, 369), (803, 77), (805, 161), (807, 573),
   (809, 479), (815, 163), (819, 441), (821, 271), (825, 165), (825, 561), (829, 89), (831,
   411), (833, 343), (835, 167), (841, 29), (841, 799), (843, 213), (845, 5), (845, 169), (845,
   299), (845, 455), (845, 611), (845, 713), (845, 721), (851, 529), (853, 623), (855, 171),
   (857, 593), (861, 651), (865, 173), (865, 199), (865, 529), (865, 565), (867, 237), (867,
   357), (871, 469), (873, 63), (875, 175), (875, 511), (875, 595), (877, 457), (879, 651),
   (881, 431), (885, 177), (895, 179), (897, 483), (899, 31), (901, 289), (901, 329), (901,
   371), (901, 839), (905, 47), (905, 181), (905, 313), (905, 805), (909, 711), (915, 51), (915,
   183), (915, 411), (915, 735), (923, 497), (925, 185), (925, 223), (925, 245), (925, 575),
   (925, 595), (925, 629), (925, 881), (929, 791), (935, 187), (935, 385), (935, 451), (935,
   781), (937, 697), (939, 861), (941, 161), (943, 713), (945, 189), (949, 91), (949, 431),
   (949, 511), (949, 599), (951, 699), (953, 113), (955, 191), (957, 33), (959, 119), (965,
   193), (965, 365), (965, 497), (965, 833), (969, 399), (975, 147), (975, 195), (975, 345),
   (975, 525), (975, 663), (975, 705), (975, 861), (977, 697), (979, 451), (981, 279), (985, 1),
   (985, 197), (985, 391), (985, 835), (995, 199), (997, 553), (999, 621)]

/-- The test for the list `pairs`, with the numbers `2a + 1` and `2b + 1`. -/
def inPairs (a b : ℕ) : Bool :=
  (force (2 * (2 * a + 1) ^ 2 - (2 * b + 1) ^ 2) fun n ↦ !isSq n) ||
    pairs.contains (2 * a + 1, 2 * b + 1)

/-- The list `pairs` is complete. -/
theorem pairs_complete : (below 500 fun a ↦ below a fun b ↦ inPairs a b) = true := by
  decide +kernel

/-- **§ 22, p. 112**: the table. -/
def table : List (ℕ × ℕ × ℕ) :=
  [(149, 241, 269), (205, 373, 425), (397, 593, 707), (595, 769, 965), (493, 797, 937)]

/-- The test for two pairs that share the root `P`. -/
def inTable (u v : ℕ × ℕ) : Bool :=
  !Nat.beq u.2 v.2 || Nat.ble v.1 u.1 ||
    !Nat.beq (rootFrom 11 0 ((2 * u.1 ^ 2 - u.2 ^ 2 + (2 * v.1 ^ 2 - v.2 ^ 2)) / 2) *
        rootFrom 11 0 ((2 * u.1 ^ 2 - u.2 ^ 2 + (2 * v.1 ^ 2 - v.2 ^ 2)) / 2))
      ((2 * u.1 ^ 2 - u.2 ^ 2 + (2 * v.1 ^ 2 - v.2 ^ 2)) / 2) ||
    Nat.ble 1000 (rootFrom 11 0 ((2 * u.1 ^ 2 - u.2 ^ 2 + (2 * v.1 ^ 2 - v.2 ^ 2)) / 2)) ||
    !Nat.beq (Nat.gcd (Nat.gcd u.1 v.1)
      (rootFrom 11 0 ((2 * u.1 ^ 2 - u.2 ^ 2 + (2 * v.1 ^ 2 - v.2 ^ 2)) / 2))) 1 ||
    table.contains
      (u.1, v.1, rootFrom 11 0 ((2 * u.1 ^ 2 - u.2 ^ 2 + (2 * v.1 ^ 2 - v.2 ^ 2)) / 2))

/-- The search among the pairs. -/
theorem search : (pairs.all fun u ↦ pairs.all fun v ↦ inTable u v) = true := by
  decide +kernel

/-- A pair of the problem lies in the list. -/
theorem mem_pairs {x P Q : ℕ} (hx : Odd x) (hP : Odd P) (h : P < x) (hl : x < 1000)
    (e : P ^ 2 + Q ^ 2 = 2 * x ^ 2) : (x, P) ∈ pairs := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hP
  have hQ : Q < 0 + 2 ^ 11 := by nlinarith
  have key := of_below (of_below pairs_complete a (by omega)) b (by omega)
  rw [inPairs, show 2 * (2 * a + 1) ^ 2 - (2 * b + 1) ^ 2 = Q * Q by rw [← sq]; omega,
    force_eq, isSq_sq (by omega), Bool.not_true, Bool.false_or] at key
  exact List.contains_iff_mem.1 key

/-- **§ 22, p. 112**: the five triples of the table satisfy the problem. -/
@[euler "E796, 112"]
theorem table_right : ∀ t ∈ table, Good t.1 t.2.1 t.2.2 := by
  unfold Good
  decide +kernel

/-- **§ 22, p. 112**: the table has all the solutions below a thousand with roots that differ and
have no common divisor. -/
@[euler "E796, 112"]
theorem table_complete {x y z : ℕ} (hxy : x < y) (hyz : y < z) (hz : z < 1000)
    (hg : Nat.gcd (Nat.gcd x y) z = 1) (h : Good x y z) : (x, y, z) ∈ table := by
  have hodd : Odd x ∧ Odd y ∧ Odd z := by
    rcases page_105 h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exfalso
      have h1' : 2 ∣ x := by exact_mod_cast h1.two_dvd
      have h2' : 2 ∣ y := by exact_mod_cast h2.two_dvd
      have h3' : 2 ∣ z := by exact_mod_cast h3.two_dvd
      have := Nat.dvd_gcd (Nat.dvd_gcd h1' h2') h3'
      omega
    · exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  have root {e : ℤ} (he : IsSquare e) : ∃ n : ℕ, (n : ℤ) ^ 2 = e := by
    obtain ⟨r, rfl⟩ := he
    exact ⟨r.natAbs, by rw [Int.natCast_natAbs, sq_abs, sq]⟩
  obtain ⟨R, hR⟩ := root h.1
  obtain ⟨Q, hQ⟩ := root h.2.1
  obtain ⟨P, hP⟩ := root h.2.2
  have e1 : P ^ 2 + Q ^ 2 = 2 * x ^ 2 := by zify; linarith
  have e2 : P ^ 2 + R ^ 2 = 2 * y ^ 2 := by zify; linarith
  have e3 : P ^ 2 + z ^ 2 = x ^ 2 + y ^ 2 := by zify; linarith
  have hPx : P < x := by
    have : y ^ 2 < z ^ 2 := Nat.pow_lt_pow_left hyz (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by omega) (by omega)
  have hPo : Odd P := by
    have h1 : Odd (x ^ 2) := hodd.1.pow
    have h2 : Odd (y ^ 2) := hodd.2.1.pow
    have h3 : Odd (z ^ 2) := hodd.2.2.pow
    have h4 : Odd (P ^ 2) := by
      rw [Nat.odd_iff] at h1 h2 h3 ⊢
      omega
    rw [sq] at h4
    exact Nat.Odd.of_mul_left h4
  have hz2 : (2 * x ^ 2 - P ^ 2 + (2 * y ^ 2 - P ^ 2)) / 2 = z ^ 2 := by omega
  have key := List.all_eq_true.1 (List.all_eq_true.1 search _
    (mem_pairs hodd.1 hPo hPx (by omega) e1)) _ (mem_pairs hodd.2.1 hPo (by omega) (by omega) e2)
  simp only [inTable] at key
  rw [hz2, sq z, rootFrom_eq rfl 11 0 (by omega) (by omega), hg] at key
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_false, Nat.ble_eq,
    ne_eq, not_true_eq_false, List.contains_iff_mem, false_or, or_false] at key
  rcases key with (h1 | h1) | h1
  · omega
  · omega
  · exact h1

/-- **§ 5, p. 107**: `149, 241, 269` are the smallest: every other solution has a root above
`269`. -/
@[euler "E796, 107"]
theorem page_107 {x y z : ℕ} (hxy : x < y) (hyz : y < z) (hz : z ≤ 269)
    (hg : Nat.gcd (Nat.gcd x y) z = 1) (h : Good x y z) : x = 149 ∧ y = 241 ∧ z = 269 := by
  have := table_complete hxy hyz (by omega) hg h
  simp only [table, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  omega

/-! ### The first attempts and the first two methods (§§ 4–25) -/

/-- The three conditions with their roots `p`, `q`, `r`. -/
def Roots (x y z p q r : ℤ) : Prop :=
  y ^ 2 + z ^ 2 - x ^ 2 = p ^ 2 ∧ x ^ 2 + z ^ 2 - y ^ 2 = q ^ 2 ∧ x ^ 2 + y ^ 2 - z ^ 2 = r ^ 2

/-- **§ 4, pp. 106–107**: `x = bb + ab − aa`, `y = aa + ab − bb`, `z = aa + bb` satisfy the first
two conditions, and the third becomes `a⁴ + b⁴ − 4aabb`. -/
@[euler "E796, 106"]
theorem section_4 {R : Type*} [CommRing R] (a b : R) :
    let x := b ^ 2 + a * b - a ^ 2
    let y := a ^ 2 + a * b - b ^ 2
    let z := a ^ 2 + b ^ 2
    y ^ 2 + z ^ 2 - x ^ 2 = (a ^ 2 - b ^ 2 + 2 * a * b) ^ 2 ∧
    x ^ 2 + z ^ 2 - y ^ 2 = (a ^ 2 - b ^ 2 - 2 * a * b) ^ 2 ∧
    x ^ 2 + y ^ 2 - z ^ 2 = a ^ 4 + b ^ 4 - 4 * a ^ 2 * b ^ 2 := by
  intro x y z
  refine ⟨by ring, by ring, by ring⟩

/-- **§ 5, p. 107**: with `a = b(z + 2)`, `a⁴ + b⁴ − 4aabb = b⁴(z⁴ + 8z³ + 20zz + 16z + 1)`, which
differs from `(zz + 8z + 1)²` by `8z³ + 46zz`; so `z = −23/4`, `a = 15`, `b = 4`, and the roots
`149, 269, 241` with `329, 89, 191`. -/
@[euler "E796, 107"]
theorem section_5 {R : Type*} [CommRing R] (b z : R) :
    (b * (z + 2)) ^ 4 + b ^ 4 - 4 * (b * (z + 2)) ^ 2 * b ^ 2 =
        b ^ 4 * (z ^ 4 + 8 * z ^ 3 + 20 * z ^ 2 + 16 * z + 1) ∧
      (z ^ 2 + 8 * z + 1) ^ 2 - (z ^ 4 + 8 * z ^ 3 + 20 * z ^ 2 + 16 * z + 1) =
        8 * z ^ 3 + 46 * z ^ 2 ∧
      ((8 : ℚ) * (-23 / 4) ^ 3 + 46 * (-23 / 4) ^ 2 = 0 ∧
      ((4 : ℤ) ^ 2 + 15 * 4 - 15 ^ 2, 15 ^ 2 + 15 * 4 - 4 ^ 2, 15 ^ 2 + 4 ^ 2) = (-149, 269, 241) ∧
      (15 : ℤ) ^ 4 + 4 ^ 4 - 4 * 15 ^ 2 * 4 ^ 2 = 191 ^ 2 ∧ Roots 149 269 241 329 89 191) := by
  refine ⟨by ring, by ring, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold Roots
  norm_num

/-- **§ 6, p. 107**: `y + x = 2a(a + b)` and `y − x = 2b(a − b)` make the third condition the square
of `aa + 2ab − bb`, but `x = z`. -/
@[euler "E796, 107"]
theorem section_6 {R : Type*} [CommRing R] (a b : R) :
    let x := a ^ 2 + b ^ 2
    let y := a ^ 2 + 2 * a * b - b ^ 2
    y + x = 2 * a * (a + b) ∧ y - x = 2 * b * (a - b) ∧
      x ^ 2 + y ^ 2 - (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 + 2 * a * b - b ^ 2) ^ 2 := by
  intro x y
  refine ⟨by ring, by ring, by ring⟩

/-- **§ 9, p. 108**: from `2a = mf + 2ng` and `2b = nf − mg`,
`4(aa + 2bb) = (ff + 2gg)(mm + 2nn)`. -/
@[euler "E796, 108"]
theorem section_9 {R : Type*} [CommRing R] (m n f g : R) :
    (m * f + 2 * n * g) ^ 2 + 2 * (n * f - m * g) ^ 2 =
      (f ^ 2 + 2 * g ^ 2) * (m ^ 2 + 2 * n ^ 2) := by
  ring

/-- **§ 11, p. 108**: an odd number `aa + 2bb` is `8n + 1` or `8n + 3`. -/
@[euler "E796, 108"]
theorem section_11 {a b : ℤ} (ha : Odd a) :
    (a ^ 2 + 2 * b ^ 2) % 8 = 1 ∨ (a ^ 2 + 2 * b ^ 2) % 8 = 3 := by
  obtain ⟨k, rfl⟩ := ha
  rcases Int.even_or_odd' b with ⟨j, rfl | rfl⟩ <;>
    rcases Int.even_or_odd' k with ⟨i, rfl | rfl⟩ <;>
    ring_nf <;> omega

/-- **§ 12, p. 108**: the decompositions of the table are right. -/
@[euler "E796, 108"]
theorem section_12 : [(17, 3, 2), (41, 3, 4), (73, 1, 6), (89, 9, 2), (97, 5, 6), (113, 9, 4),
    (137, 3, 8), (3, 1, 1), (11, 3, 1), (19, 1, 3), (43, 5, 3), (59, 3, 5), (67, 7, 3),
    (83, 9, 1), (107, 3, 7), (131, 9, 5), (139, 11, 3)].all
      (fun t : ℕ × ℕ × ℕ ↦ t.1 == t.2.1 ^ 2 + 2 * t.2.2 ^ 2 && t.1.Prime) = true := by
  decide +kernel

/-- **§ 13, p. 109**: a prime `8n + 1` divides some `c⁴ⁿ + 1`, which is
`(c²ⁿ − 1)² + 2c²ⁿ`, of the form `aa + 2bb`. -/
@[euler "E796, 109"]
theorem section_13 {p n : ℕ} [Fact p.Prime] (h : p = 8 * n + 1) :
    ∃ c : ℤ, (p : ℤ) ∣ c ^ (4 * n) + 1 ∧
      c ^ (4 * n) + 1 = (c ^ (2 * n) - 1) ^ 2 + 2 * c ^ (2 * n) := by
  have hp2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hp2
  have a0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hd : p / 2 = 4 * n := by omega
  have key : a ^ (4 * n) = -1 := by
    rw [← hd]
    rcases ZMod.pow_div_two_eq_neg_one_or_one p a0 with h1 | h1
    · exact absurd ((ZMod.euler_criterion p a0).2 h1) ha
    · exact h1
  refine ⟨(a.val : ℤ), ?_, by ring⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, key]
  ring

/-- **§§ 12–13, pp. 108–109**: every prime `8n + 1` or `8n + 3` is a square plus twice a square,
« ce qu'on peut même démontrer rigoureusement ». The proof is not Euler's: `−2` is a square modulo
`p`, and Thue's lemma (from Tau Ceti) gives the representation. -/
@[euler "E796, 108-109"]
theorem section_13_prime {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).2 h8
  obtain ⟨a, b, hab, ha1, hb1, hmod⟩ := ZMod.exists_abs_le_sqrt_and_intCast_add_mul_eq_zero p t
  have hk : ((p.sqrt : ℤ)) ^ 2 < p := by
    have hk' : p.sqrt ^ 2 < p := by
      refine lt_of_le_of_ne (Nat.sqrt_le' p) fun hsq ↦ ?_
      exact Nat.Prime.not_prime_pow (le_refl 2) (hsq ▸ hp)
    exact_mod_cast hk'
  have hdvd : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination ((a : ZMod p) - t * b) * hmod - (b : ZMod p) ^ 2 * ht
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases hab with h | h <;> positivity
  have hlt : a ^ 2 + 2 * b ^ 2 < 3 * p := by
    have h1 : a ^ 2 ≤ (p.sqrt : ℤ) ^ 2 := sq_le_sq' (abs_le.1 ha1).1 (abs_le.1 ha1).2
    have h2 : b ^ 2 ≤ (p.sqrt : ℤ) ^ 2 := sq_le_sq' (abs_le.1 hb1).1 (abs_le.1 hb1).2
    linarith
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hc0 : 0 < c := by
    by_contra hc0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0.le (not_lt.1 hc0)]
  have hc3 : c < 3 := by
    by_contra hc3
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc3) hp0.le]
  interval_cases c
  · exact ⟨a, b, by rw [hc, mul_one]⟩
  · have he : Even (a ^ 2) := ⟨p - b ^ 2, by linarith⟩
    obtain ⟨a', rfl⟩ := (Int.even_pow' two_ne_zero).1 he
    exact ⟨b, a', by ring_nf at hc ⊢; linarith⟩

/-- **§ 14, p. 109**: a prime `8n + 3` divides `2⁴ⁿ⁺¹ + 1`, which is `1 + 2(2²ⁿ)²`. -/
@[euler "E796, 109"]
theorem section_14 {p n : ℕ} [Fact p.Prime] (h : p = 8 * n + 3) :
    (p : ℤ) ∣ 2 ^ (4 * n + 1) + 1 ∧ (2 : ℤ) ^ (4 * n + 1) + 1 = 1 ^ 2 + 2 * (2 ^ (2 * n)) ^ 2 := by
  refine ⟨?_, by ring⟩
  have hp2 : p ≠ 2 := by omega
  have ha : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have a0 : (2 : ZMod p) ≠ 0 := by rintro h0; exact ha (by rw [h0]; exact ⟨0, by simp⟩)
  have hd : p / 2 = 4 * n + 1 := by omega
  have key : (2 : ZMod p) ^ (4 * n + 1) = -1 := by
    rw [← hd]
    rcases ZMod.pow_div_two_eq_neg_one_or_one p a0 with h1 | h1
    · exact absurd ((ZMod.euler_criterion p a0).2 h1) ha
    · exact h1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [key]
  ring

/-- **§ 14, p. 109**: `(aa + 2bb)(cc + 2dd) = mm + 2nn` with `m = ac ± 2bd`, `n = bc ∓ ad`. -/
@[euler "E796, 109"]
theorem section_14_product {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + 2 * b ^ 2) * (c ^ 2 + 2 * d ^ 2) = (a * c + 2 * b * d) ^ 2 + 2 * (b * c - a * d) ^ 2 ∧
    (a ^ 2 + 2 * b ^ 2) * (c ^ 2 + 2 * d ^ 2) = (a * c - 2 * b * d) ^ 2 + 2 * (b * c + a * d) ^ 2 :=
  ⟨by ring, by ring⟩

section First

variable {R : Type*} [CommRing R] (a b c d f g : R)

/-- The numbers of § 16. -/
def px : R := f * (a * c + 2 * b * d) + 2 * g * (b * c - a * d)
/-- The numbers of § 16. -/
def qy : R := f * (a * c + 2 * b * d) - 2 * g * (b * c - a * d)
/-- The numbers of § 16. -/
def rz : R := f * (a * c - 2 * b * d) + 2 * g * (b * c + a * d)
/-- The numbers of § 16. -/
def xx : R := f * (b * c - a * d) - g * (a * c + 2 * b * d)
/-- The numbers of § 16. -/
def yy : R := f * (b * c - a * d) + g * (a * c + 2 * b * d)
/-- The numbers of § 16. -/
def zz : R := f * (b * c + a * d) - g * (a * c - 2 * b * d)

/-- `F` of § 17. -/
def bigF : R :=
  b ^ 2 * c ^ 2 - 2 * a * b * c * d + a ^ 2 * d ^ 2 - a ^ 2 * c ^ 2 - 4 * b ^ 2 * d ^ 2
/-- `G` of § 17. -/
def bigG : R := a ^ 2 * c ^ 2 + 4 * a * b * c * d + 4 * b ^ 2 * d ^ 2 - 4 * b ^ 2 * c ^ 2 -
  4 * a ^ 2 * d ^ 2
/-- `C` of § 17. -/
def bigC : R := -(b * c + a * d) * (a * c - 2 * b * d)

/-- **§§ 15–16, pp. 109–110**: with `s = (aa + 2bb)(cc + 2dd)(ff + 2gg)`, `s = pp + 2xx`,
`s = qq + 2yy` and `s = rr + 2zz`. -/
@[euler "E796, 110"]
theorem section_16 :
    let s := (a ^ 2 + 2 * b ^ 2) * (c ^ 2 + 2 * d ^ 2) * (f ^ 2 + 2 * g ^ 2)
    s = px a b c d f g ^ 2 + 2 * xx a b c d f g ^ 2 ∧
      s = qy a b c d f g ^ 2 + 2 * yy a b c d f g ^ 2 ∧
      s = rz a b c d f g ^ 2 + 2 * zz a b c d f g ^ 2 := by
  intro s
  simp only [s, px, qy, rz, xx, yy, zz]
  refine ⟨by ring, by ring, by ring⟩

/-- **§ 17, p. 110**: `xx + yy + zz = Aff + Bgg + 2Cfg`, and its difference from `s` is
`Fff + Ggg + 2Cfg`. -/
@[euler "E796, 110"]
theorem section_17 :
    xx a b c d f g ^ 2 + yy a b c d f g ^ 2 + zz a b c d f g ^ 2 =
        (3 * b ^ 2 * c ^ 2 - 2 * a * b * c * d + 3 * a ^ 2 * d ^ 2) * f ^ 2 +
          (3 * a ^ 2 * c ^ 2 + 4 * a * b * c * d + 12 * b ^ 2 * d ^ 2) * g ^ 2 +
          2 * bigC a b c d * f * g ∧
    xx a b c d f g ^ 2 + yy a b c d f g ^ 2 + zz a b c d f g ^ 2 -
        (a ^ 2 + 2 * b ^ 2) * (c ^ 2 + 2 * d ^ 2) * (f ^ 2 + 2 * g ^ 2) =
      bigF a b c d * f ^ 2 + bigG a b c d * g ^ 2 + 2 * bigC a b c d * f * g := by
  simp only [xx, yy, zz, bigF, bigG, bigC]
  refine ⟨by ring, by ring⟩

/-- **§§ 19–20, pp. 110–111**: the two factorisations of `F` and `G`. -/
@[euler "E796, 110-111"]
theorem sections_19_20 :
    bigF a b c d = ((b + a) * c + (a + 2 * b) * d) * ((b - a) * c + (a - 2 * b) * d) ∧
    bigG a b c d =
      ((a + 2 * b) * c - (2 * b + 2 * a) * d) * ((a - 2 * b) * c - (2 * b - 2 * a) * d) := by
  simp only [bigF, bigG]
  refine ⟨by ring, by ring⟩

end First

/-- **§§ 17–18**: when `Fff + Ggg + 2Cfg = 0`, the six numbers solve the problem. -/
@[euler "E796, 110"]
theorem section_18 {a b c d f g : ℤ}
    (h : bigF a b c d * f ^ 2 + bigG a b c d * g ^ 2 + 2 * bigC a b c d * f * g = 0) :
    Roots (xx a b c d f g) (yy a b c d f g) (zz a b c d f g) (px a b c d f g) (qy a b c d f g)
      (rz a b c d f g) := by
  have e := (section_17 a b c d f g).2
  have s := section_16 a b c d f g
  simp only at s
  unfold Roots
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e + h + s.1
  · linear_combination e + h + s.2.1
  · linear_combination e + h + s.2.2

/-- **§ 21, pp. 111–112**, the examples: `F = 0`, and the numbers and sums `s` are right, up to
the signs, which change nothing. -/
@[euler "E796, 111-112"]
theorem section_21 :
    bigF (1 : ℤ) 1 3 (-2) = 0 ∧ (xx (1 : ℤ) 1 3 (-2) 51 (-14), yy (1 : ℤ) 1 3 (-2) 51 (-14),
      zz (1 : ℤ) 1 3 (-2) 51 (-14), px (1 : ℤ) 1 3 (-2) 51 (-14), qy (1 : ℤ) 1 3 (-2) 51 (-14),
      rz (1 : ℤ) 1 3 (-2) 51 (-14)) = (241, 269, 149, -191, 89, 329) ∧
    bigF (1 : ℤ) 2 3 1 = 0 ∧ (xx (1 : ℤ) 2 3 1 99 14, yy (1 : ℤ) 2 3 1 99 14,
      zz (1 : ℤ) 2 3 1 99 14, px (1 : ℤ) 2 3 1 99 14, qy (1 : ℤ) 2 3 1 99 14,
      rz (1 : ℤ) 2 3 1 99 14) = (397, 593, 707, 833, 553, 97) ∧
    bigF (1 : ℤ) 2 5 (-3) = 0 ∧ (xx (1 : ℤ) 2 5 (-3) 387 (-238), yy (1 : ℤ) 2 5 (-3) 387 (-238),
      zz (1 : ℤ) 2 5 (-3) 387 (-238), px (1 : ℤ) 2 5 (-3) 387 (-238),
      qy (1 : ℤ) 2 5 (-3) 387 (-238), rz (1 : ℤ) 2 5 (-3) 387 (-238)) =
      (3365, 6697, 6755, -8897, 3479, 3247) ∧
    bigF (3 : ℤ) 1 5 (-4) = 0 ∧ (xx (3 : ℤ) 1 5 (-4) 627 322, yy (3 : ℤ) 1 5 (-4) 627 322,
      zz (3 : ℤ) 1 5 (-4) 627 322, px (3 : ℤ) 1 5 (-4) 627 322, qy (3 : ℤ) 1 5 (-4) 627 322,
      rz (3 : ℤ) 1 5 (-4) 627 322) = (8405, 12913, -11795, 15337, -6559, 9913) ∧
    (3 * 17 * 2993 : ℤ) = 3 * 17 * 41 * 73 ∧
    ((1 : ℤ) + 2) * (9 + 2 * 4) * (51 ^ 2 + 2 * 14 ^ 2) = 3 * 17 * 2993 ∧
    ((1 : ℤ) + 2 * 4) * (9 + 2) * (99 ^ 2 + 2 * 14 ^ 2) = 9 * 11 * 10193 ∧
    ((1 : ℤ) + 2 * 4) * (25 + 2 * 9) * (387 ^ 2 + 2 * 238 ^ 2) = 9 * 43 * 263057 ∧
    ((9 : ℤ) + 2) * (25 + 2 * 16) * (627 ^ 2 + 2 * 322 ^ 2) = 11 * 57 * 600497 := by
  simp only [bigF, xx, yy, zz, px, qy, rz]
  norm_num

/-- **§ 22, p. 112**: the five columns of the table are right, with `r = 17` in the last, where
the print has its square `289`. -/
@[euler "E796, 112"]
theorem section_22 : Roots 241 269 149 191 89 329 ∧ Roots 397 593 707 833 553 97 ∧
    Roots 425 373 205 23 289 527 ∧ Roots 595 769 965 1081 833 119 ∧
    Roots 493 797 937 1127 697 17 ∧ ¬ Roots 493 797 937 1127 697 289 := by
  unfold Roots
  norm_num

/-- **§ 23, p. 113**: `CC − FG`, and, with `m = ab/(aa − 2bb)`, the quartic of § 23. -/
@[euler "E796, 113"]
theorem section_23 {R : Type*} [CommRing R] (a b c d : R) :
    bigC a b c d ^ 2 - bigF a b c d * bigG a b c d =
      (a ^ 2 - 2 * b ^ 2) ^ 2 * c ^ 4 + 8 * (a ^ 2 - 2 * b ^ 2) * a * b * c ^ 3 * d -
        4 * (a ^ 2 - 2 * b ^ 2) ^ 2 * c ^ 2 * d ^ 2 - 16 * (a ^ 2 - 2 * b ^ 2) * a * b * c * d ^ 3 +
        4 * (a ^ 2 - 2 * b ^ 2) ^ 2 * d ^ 4 := by
  simp only [bigC, bigF, bigG]
  ring

/-- **§ 24, p. 113**: with `c = 2mm + 1` and `d = 2m`, `c⁴ + 8mc³d − 4ccdd − 16mcd³ + 4d⁴` is the
square of `cc − 4mcd + 2dd = 4mm + 1 − 12m⁴`. -/
@[euler "E796, 113"]
theorem section_24 {R : Type*} [CommRing R] (m : R) :
    let c := 2 * m ^ 2 + 1
    let d := 2 * m
    c ^ 4 + 8 * m * c ^ 3 * d - 4 * c ^ 2 * d ^ 2 - 16 * m * c * d ^ 3 + 4 * d ^ 4 =
        (c ^ 2 - 4 * m * c * d + 2 * d ^ 2) ^ 2 ∧
      c ^ 2 - 4 * m * c * d + 2 * d ^ 2 = 4 * m ^ 2 + 1 - 12 * m ^ 4 := by
  intro c d
  refine ⟨by ring, by ring⟩

/-- **§ 25, p. 113**, the examples of the second method: `a = 2`, `b = 1`, `c = 3`, `d = 2` with
`f = 28`, `g = −51`, where the print has `51`; and `a = 3`, `b = 2`, `c = 73`, `d = 12` with
`f = −7`, `g = 17`. The numbers are those printed, up to the signs. -/
@[euler "E796, 113"]
theorem section_25 :
    bigF (2 : ℤ) 1 3 2 * 28 ^ 2 + bigG (2 : ℤ) 1 3 2 * 51 ^ 2 +
      2 * bigC (2 : ℤ) 1 3 2 * 28 * (-51) = 0 ∧
    (xx (2 : ℤ) 1 3 2 28 (-51), yy (2 : ℤ) 1 3 2 28 (-51), zz (2 : ℤ) 1 3 2 28 (-51),
      px (2 : ℤ) 1 3 2 28 (-51), qy (2 : ℤ) 1 3 2 28 (-51), rz (2 : ℤ) 1 3 2 28 (-51)) =
      (482, -538, 298, 382, 178, -658) ∧
    bigF (2 : ℤ) 1 3 2 * 28 ^ 2 + bigG (2 : ℤ) 1 3 2 * 51 ^ 2 +
      2 * bigC (2 : ℤ) 1 3 2 * 28 * 51 ≠ 0 ∧
    bigF (3 : ℤ) 2 73 12 * 7 ^ 2 + bigG (3 : ℤ) 2 73 12 * 17 ^ 2 +
      2 * bigC (3 : ℤ) 2 73 12 * (-7) * 17 = 0 ∧
    (xx (3 : ℤ) 2 73 12 (-7) 17, yy (3 : ℤ) 2 73 12 (-7) 17, zz (3 : ℤ) 2 73 12 (-7) 17,
      px (3 : ℤ) 2 73 12 (-7) 17, qy (3 : ℤ) 2 73 12 (-7) 17, rz (3 : ℤ) 2 73 12 (-7) 17) =
      (-5309, 3769, -4181, 1871, -5609, 4991) ∧
    Roots 482 538 298 382 178 658 ∧ Roots 5309 3769 4181 1871 5609 4991 := by
  simp only [bigF, bigG, bigC, xx, yy, zz, px, qy, rz, Roots]
  norm_num

end Euler.E796
