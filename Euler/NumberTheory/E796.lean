/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Euler.Root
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

**Limits.** The first two methods (§§ 8–25) are not formalised. Euler does not say that his table
is complete.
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

end Euler.E796
