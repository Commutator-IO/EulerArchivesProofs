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
# Euler, E191: the partition of numbers

Leonhard Euler, « De partitione numerorum », Novi Commentarii academiae scientiarum
Petropolitanae 3 (1750/51), printed 1753, pp. 125–169.

**What the pages state.** Euler writes `n^(m)` for the number of ways `n` is a sum of the numbers
`1, 2, …, m` (§ 27), finds from the series `1/((1 − x)(1 − xx)⋯(1 − x^m))` the rule
`n^(m) = n^(m−1) + (n − m)^(m)` (§§ 30–33), and builds by it the table of pp. 165–169, `n` from `0`
to `59`, `m` from `1` to `20` and `m = ∞`; so `10` is a sum in `42` ways and `59` in `831820`
(§ 44). The number of ways `N` is cut into `m` unequal parts is `(N − m(m + 1)/2)^(m)`
(§§ 18–19), into `m` parts equal or not `(N − m)^(m)` (§ 27); §§ 2–3 give examples. Odd
parts and unequal parts give the same count (§ 47). Each number is one sum of distinct terms of
`1, 2, 4, 8, …`, because `(1 − x)(1 + x)(1 + xx)(1 + x⁴)⋯ = 1` (§§ 48–49). With repetitions
allowed (§ 50) the counts obey `α = 1`, `β = α + α`, `γ = β`, `δ = γ + β`, …, which
gives the series of § 51 to `x³⁷`. The coefficients of `(1 − x)(1 − xx)(1 − x⁴)⋯` are all `±1`,
the sign of `x^(2n+1)` opposite to that of `x^(2n)`, and that one the sign of `x^n`; so the sign
of `x¹⁷⁴⁵` is `+` (§§ 51–52).

**What this file proves.**
- `upTo n m`, Euler's `n^(m)`, is the number of partitions of `n` into parts at most `m`, and
  satisfies Euler's rule (`section_33`), proved on the partitions themselves.
- §§ 18–19 and § 27 (`section_19`, `section_27`), by the same recurrence: a part `1` is taken
  away, or one is taken from each part; and the examples of §§ 2–3 (`section_2_3`).
- The whole table of pp. 165–169, all 1260 numbers, against `n^(m)` (`table`, `table_infinity`):
  it is right but for ten misprints, which are the cells the transcription marks
  (`printed_ne`); hence `section_44`.
- § 46: the partitions into unequal parts are `(n − 1)^(1) + (n − 3)^(2) + (n − 6)^(3) + ⋯`
  (`section_46`), and the same sum with alternate signs is `0`, or `±1` when `n` is `(3zz ± z)/2`
  (`section_46_alternating`, `section_46_zero`, `section_46_pentagonal`), from Mathlib's
  pentagonal theorem; hence § 45: the series of `(1 + x)(1 + xx)⋯` as printed to `x²²`
  (`section_45`), and its odd coefficients are those of the exponents `(3nn ± n)/2`
  (`section_45_odd`).
- § 47 is Mathlib's `Nat.Partition.card_odds_eq_card_distincts`, restated (`section_47`).
- § 49 as the finite identity `(1 − x)(1 + x)⋯(1 + x^(2^(K−1))) = 1 − x^(2^K)` (`section_49`).
- The rule of § 50 on the binary partitions themselves (`section_50_odd`, `section_50_even`),
  and the series of § 51, where the last coefficient, printed `285`, is `284`
  (`section_51`).
- § 52: `(1 − x)(1 − xx)⋯(1 − x^(2^(K−1)))` is `∑ ±xᵐ`, `m < 2^K`, with the sign `(−1)` to the
  number of binary ones of `m`, which obeys Euler's rule (`section_52`, `sgn_two_mul`,
  `sgn_two_mul_add_one`); the 45 printed signs and the sign of `x¹⁷⁴⁵` (`section_52_printed`,
  `section_52_1745`).

**Already known.** Euler's partition theorem (§ 47) and the pentagonal theorem behind § 45–46 are
in Mathlib (`Nat.Partition.card_odds_eq_card_distincts`, `Pentagonal`); the uniqueness of the
binary expansion (§ 48) is Mathlib's `Nat.bitIndices`.

**Limits.** The formulas of §§ 42–43, which give `n^(∞)` from `n^(20)`, and the quotient of § 45
are not proved here.
-/

open Finset Nat.Partition

namespace Euler.E191

/-- The partitions of `n` with parts in `P` and one part `a`, less that part, are those of
`n − a`. -/
theorem card_filter_mem {P : ℕ → Prop} [DecidablePred P] {n a : ℕ} (hP : P a) (h1 : 1 ≤ a)
    (ha : a ≤ n) :
    #((restricted n P).filter (a ∈ ·.parts)) = #(restricted (n - a) P) := by
  refine card_bij' (fun p hp => partitionWithPartEquiv h1 ha ⟨p, (mem_filter.1 hp).2⟩)
    (fun q _ => ((partitionWithPartEquiv h1 ha).symm q).1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [restricted, mem_filter, mem_univ, true_and] at hp ⊢
    intro i hi
    rw [partitionWithPartEquiv_apply_parts] at hi
    exact hp.1 i (Multiset.mem_of_mem_erase hi)
  · intro q hq
    simp only [restricted, mem_filter, mem_univ, true_and] at hq ⊢
    rw [partitionWithPartEquiv_symm_apply_parts]
    refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
    rcases Multiset.mem_cons.1 hi with h | h
    · exact h ▸ hP
    · exact hq i h
  · intro p hp
    simp
  · intro q hq
    simp

/-- Euler's `n^(m)`: in how many ways `n` is a sum of the numbers `1, 2, …, m`. -/
def upTo (n m : ℕ) : ℕ := #(restricted n (· ≤ m))

theorem upTo_zero (n : ℕ) : upTo n 0 = if n = 0 then 1 else 0 := by
  unfold upTo
  split_ifs with h
  · subst h
    rw [card_eq_one]
    refine ⟨default, ?_⟩
    ext p
    simp only [restricted, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _ i hi
      have := Nat.Partition.le_of_mem_parts hi
      omega
  · rw [card_eq_zero, restricted, filter_eq_empty_iff]
    intro p _ hp
    have hne : p.parts ≠ 0 := by
      intro h0
      have := p.parts_sum
      rw [h0, Multiset.sum_zero] at this
      omega
    obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
    have := p.parts_pos hi
    have := hp i hi
    omega

/-- **§§ 30–33, p. 148**: `n^(m+1) = n^(m) + (n − m − 1)^(m+1)`, the « Lemma » of § 38. -/
@[euler "E191, 148"]
theorem section_33 (n m : ℕ) :
    upTo n (m + 1) = upTo n m + if m + 1 ≤ n then upTo (n - (m + 1)) (m + 1) else 0 := by
  unfold upTo
  rw [← card_filter_add_card_filter_not (s := restricted n (· ≤ m + 1))
    (fun p : n.Partition => m + 1 ∈ p.parts), add_comm]
  congr 1
  · congr 1
    ext p
    simp only [restricted, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩ i hi
      have := h i hi
      have : i ≠ m + 1 := fun e => h' (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => by have := h i hi; omega, fun hm => by have := h _ hm; omega⟩
  · split_ifs with hn
    · exact card_filter_mem (P := (· ≤ m + 1)) le_rfl (by omega) hn
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro p _ hp
      have := Nat.Partition.le_of_mem_parts hp
      omega

/-- One cell of a new row, put in front of the row so far (read backwards). -/
def push (m k : ℕ) (prev r : List ℕ) : List ℕ :=
  (prev.getD k 0 + if m ≤ k then r.getD (m - 1) 0 else 0) :: r

/-- The first `k` cells of the row `m`, backwards, from the row `prev` above it. -/
def go (m : ℕ) (prev : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => push m k prev (go m prev k)

theorem go_spec {m : ℕ} (hm : 1 ≤ m) (prev : List ℕ) (F : ℕ → ℕ) (K : ℕ)
    (hF : ∀ j < K, F j = prev.getD j 0 + if m ≤ j then F (j - m) else 0) :
    ∀ k ≤ K, (go m prev k).length = k ∧ ∀ i < k, (go m prev k).getD i 0 = F (k - 1 - i) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨hl, hg⟩ := ih (by omega)
    refine ⟨by simp [go, push, hl], fun i hi => ?_⟩
    rcases i with _ | i
    · simp only [go, push, List.getD_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [hF k (by omega)]
      split_ifs with h
      · rw [hg (m - 1) (by omega)]
        congr 2
        omega
      · rfl
    · simp only [go, push, List.getD_cons_succ]
      rw [hg i (by omega)]
      congr 1
      omega

/-- Euler's table, row by row: `tab m` lists `n^(m)` for `n = 0, …, 59`. -/
def tab : ℕ → List ℕ
  | 0 => 1 :: List.replicate 59 0
  | m + 1 => (go (m + 1) (tab m) 60).reverse

theorem getD_reverse {l : List ℕ} {n : ℕ} (h : n < l.length) :
    l.reverse.getD n 0 = l.getD (l.length - 1 - n) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_reverse h]

theorem tab_spec (m : ℕ) : (tab m).length = 60 ∧ ∀ n < 60, (tab m).getD n 0 = upTo n m := by
  induction m with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    rw [upTo_zero]
    rcases n with _ | n
    · rfl
    · simp only [Nat.add_one_ne_zero, ite_false]
      have : n < 59 := by omega
      interval_cases n <;> rfl
  | succ m ih =>
    obtain ⟨hl, hv⟩ := ih
    have hs := go_spec (m := m + 1) (by omega) (tab m) (fun j => upTo j (m + 1)) 60
      (fun j hj => by rw [hv j hj, section_33])
      60 le_rfl
    refine ⟨by simp [tab, hs.1], fun n hn => ?_⟩
    simp only [tab]
    rw [getD_reverse (by rw [hs.1]; exact hn), hs.1, hs.2 _ (by omega)]
    congr 1
    omega

theorem upTo_self {n m : ℕ} (h : n ≤ m) : upTo n m = Fintype.card n.Partition := by
  unfold upTo restricted
  rw [filter_true_of_mem, card_univ]
  intro p _ i hi
  exact (Nat.Partition.le_of_mem_parts hi).trans h

/-- **pp. 165–169**: the table as printed, rows `m = 1, …, 20` and `m = ∞`, columns
`n = 0, …, 59`. -/
def printed : List (List ℕ) := [
    -- m = 1
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
     1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    -- m = 2
    [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14,
     15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26,
     26, 27, 27, 28, 28, 29, 29, 30, 30],
    -- m = 3
    [1, 1, 2, 3, 4, 5, 7, 8, 10, 12, 14, 16, 19, 21, 24, 27, 30, 33, 37, 40, 44, 48, 52, 56, 61,
     65, 70, 75, 80, 85, 91, 96, 102, 108, 114, 120, 127, 133, 140, 147, 154, 161, 169, 176, 184,
     192, 200, 208, 217, 225, 234, 243, 252, 261, 271, 280, 290, 300, 310, 320],
    -- m = 4
    [1, 1, 2, 3, 5, 6, 9, 11, 15, 18, 23, 27, 34, 39, 47, 54, 64, 72, 84, 94, 108, 120, 136, 150,
     169, 185, 206, 225, 249, 270, 297, 321, 351, 378, 411, 441, 478, 511, 551, 588, 632, 672,
     720, 764, 816, 864, 920, 972, 1033, 1089, 1154, 1215, 1285, 1350, 1425, 1495, 1575, 1650,
     1735, 1815],
    -- m = 5
    [1, 1, 2, 3, 5, 7, 10, 13, 18, 23, 30, 37, 47, 57, 70, 84, 101, 119, 141, 164, 192, 221, 255,
     291, 333, 377, 427, 480, 540, 603, 674, 748, 831, 918, 1014, 1115, 1226, 1342, 1469, 1602,
     1747, 1898, 2062, 2233, 2418, 2611, 2818, 3034, 3266, 3507, 3765, 4033, 4319, 4616, 4932,
     5260, 5608, 5969, 6351, 6747],
    -- m = 6
    [1, 1, 2, 3, 5, 7, 11, 14, 20, 26, 35, 44, 58, 71, 90, 110, 136, 163, 199, 235, 282, 331, 391,
     454, 532, 612, 709, 811, 931, 1057, 1206, 1360, 1540, 1729, 1945, 2172, 2432, 2702, 3009,
     3331, 3692, 4070, 4494, 4935, 5427, 5942, 6510, 7104, 7760, 8442, 9192, 9975, 10829, 11720,
     12692, 13702, 14800, 15944, 17180, 18467],
    -- m = 7
    [1, 1, 2, 3, 5, 7, 11, 15, 21, 28, 38, 49, 65, 82, 105, 131, 164, 201, 248, 300, 364, 436,
     522, 618, 733, 860, 1009, 1175, 1367, 1579, 1824, 2093, 2400, 2738, 3120, 3539, 4011, 4526,
     5102, 5731, 6430, 7190, 8033, 8946, 9953, 11044, 12241, 13434, 14950, 16475, 18134, 19928,
     21873, 23961, 26226, 28652, 31275, 34082, 37108, 40340],
    -- m = 8
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 29, 40, 52, 70, 89, 116, 146, 186, 230, 288, 352, 434, 525,
     638, 764, 919, 1090, 1297, 1527, 1801, 2104, 2462, 2857, 3319, 3828, 4417, 5066, 5812, 6630,
     7564, 8588, 9749, 1108, 12450, 14012, 15765, 17670, 19805, 22122, 24699, 27493, 30588, 33640,
     37638, 41635, 46031, 50774, 55974, 61575, 67696, 74280],
    -- m = 9
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 41, 54, 73, 94, 123, 157, 201, 252, 318, 393, 488, 598,
     732, 887, 1076, 1291, 1549, 1845, 2194, 2592, 3060, 3589, 4206, 4904, 5708, 6615, 7657, 8824,
     10156, 11648, 13338, 15224, 17354, 19720, 22380, 25331, 28629, 32278, 36347, 40831, 45812,
     51294, 57358, 64015, 71362, 79403, 88252, 97922, 108527, 120092],
    -- m = 10
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 55, 75, 97, 128, 164, 212, 267, 340, 423, 530, 653,
     807, 984, 1204, 1455, 1761, 2112, 2534, 3015, 3590, 4242, 5013, 5888, 6912, 8070, 9418,
     10936, 12690, 14663, 16928, 19466, 22367, 25608, 29292, 33401, 38047, 43214, 49037, 55494,
     62740, 70760, 79725, 89623, 100654, 112804, 126299, 141136, 157564, 175586],
    -- m = 11
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 76, 99, 131, 169, 219, 278, 355, 445, 560, 695,
     863, 1060, 1303, 1586, 1930, 2331, 2812, 3370, 4035, 4802, 5708, 6751, 7972, 9373, 11004,
     12866, 15021, 17475, 20298, 23501, 27169, 31316, 36043, 41373, 47420, 54218, 61903, 70515,
     80215, 91058, 103226, 116792, 131970, 148847, 167672, 188556, 211782, 237489],
    -- m = 12
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 100, 133, 172, 224, 285, 366, 460, 582, 725,
     905, 1116, 1380, 1686, 2063, 2503, 3036, 3655, 4401, 5262, 6290, 7476, 8877, 10489, 12384,
     14552, 17084, 19978, 23334, 27156, 31570, 36578, 42333, 48849, 56297, 64707, 74287, 85067,
     97299, 111036, 126560, 143948, 163540, 185425, 210005, 237405, 268079, 302196],
    -- m = 13
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 134, 174, 227, 290, 373, 471, 597, 747,
     935, 1158, 1436, 1763, 2164, 2637, 3210, 3882, 4691, 5635, 6761, 8073, 9624, 11424, 13542,
     15988, 18847, 22142, 25971, 30366, 35452, 41269, 47968, 55610, 64370, 74331, 85711, 98609,
     113287, 129883, 148702, 169919, 193906, 220877, 251274, 285373, 323689, 366566],
    -- m = 14
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 175, 229, 293, 378, 478, 608, 762,
     957, 1188, 1478, 1819, 2241, 2738, 3345, 4057, 4920, 5928, 7139, 8551, 10232, 12186, 14499,
     17176, 20325, 23961, 28212, 33104, 38797, 45326, 52888, 61538, 71509, 82882, 95943, 110795,
     127786, 147059, 169027, 193880, 222118, 253981, 290071, 330699, 376577, 428104],
    -- m = 15
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 230, 295, 381, 483, 615, 773,
     972, 1210, 1508, 1861, 2297, 2815, 3446, 4192, 5096, 6158, 7434, 8932, 10715, 12801, 15272,
     18148, 21535, 25469, 30073, 35401, 41612, 48772, 57080, 66634, 77667, 90316, 104875, 121510,
     140587, 162331, 187175, 215415, 247587, 284054, 325472, 372311, 425349, 485184],
    -- m = 16
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 296, 383, 486, 620, 780,
     983, 1225, 1530, 1891, 2339, 2871, 3523, 4293, 5231, 6334, 7665, 9228, 11098, 13287, 15892,
     18928, 22518, 26694, 31603, 37292, 43951, 51643, 60603, 70927, 82898, 96650, 112540, 130738,
     151685, 175618, 203067, 234343, 270105, 310748, 357075, 409603, 469300, 536827],
    -- m = 17
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 384, 488, 623, 785,
     990, 1236, 1545, 1913, 2369, 2913, 3579, 4370, 5332, 6469, 7841, 9459, 11395, 13671, 16380,
     19551, 23303, 27684, 32839, 38837, 45464, 54012, 63516, 74506, 87268, 101982, 119009, 138579,
     161144, 187013, 216738, 250723, 289656, 334051, 384759, 442442, 508137, 582691],
    -- m = 18
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 489, 625, 788,
     995, 1243, 1556, 1928, 2391, 2943, 3621, 4426, 5409, 6570, 7976, 9635, 11626, 13968, 16765,
     20040, 23928, 28472, 33834, 40080, 47420, 55940, 65907, 77449, 90889, 106408, 124418, 145149,
     169120, 196648, 228364, 264691, 306421, 354091, 408687, 470914, 541971, 622771],
    -- m = 19
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 626, 790,
     998, 1248, 1563, 1939, 2406, 2965, 3651, 4468, 5465, 6647, 8077, 9770, 11802, 14199, 17062,
     20425, 24412, 29092, 34624, 41078, 48668, 57503, 67846, 79855, 93854, 110059, 128886, 150614,
     175767, 204725, 238134, 276493, 320620, 371153, 429112, 495332, 571069, 657395],
    -- m = 20
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 791,
     1000, 1251, 1568, 1946, 2417, 2980, 3673, 4498, 5507, 6703, 8154, 9871, 11937, 14375, 17293,
     20722, 24803, 29588, 35251, 41869, 49668, 58754, 69414, 81801, 96271, 113039, 132559, 155112,
     181274, 211528, 246288, 286364, 332557, 385528, 446405, 516054, 595872, 686983],
    -- m = ∞
    [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792,
     1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977,
     21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273,
     173525, 204226, 239943, 281589, 320931, 386155, 451276, 526823, 614154, 715220, 831820]]

/-- The ten numbers that the table misprints: row (`0` for `m = 1`, `20` for `m = ∞`), `n`, and the
right value. -/
def misprints : List (ℕ × ℕ × ℕ) :=
  [(6, 47, 13534), (6, 50, 18138), (7, 41, 11018), (7, 45, 17674), (7, 51, 33940),
    (16, 42, 45864), (18, 38, 24418), (18, 39, 29098), (19, 51, 211428), (20, 53, 329931)]

/-- The table with the misprints put right. -/
def corrected : List (List ℕ) :=
  misprints.foldl (fun t c => t.set c.1 ((t.getD c.1 []).set c.2.1 c.2.2)) printed

theorem corrected_eq : corrected = (List.range 20).map (fun m => tab (m + 1)) ++ [tab 59] := by
  decide +kernel

/-- The cells where the printed table and the right one differ are the ten misprints. -/
theorem printed_ne :
    ((List.range 21).flatMap fun r => (List.range 60).filterMap fun n =>
      if (printed.getD r []).getD n 0 = (corrected.getD r []).getD n 0 then none else some (r, n)) =
      misprints.map (fun c => (c.1, c.2.1)) := by
  decide +kernel


theorem getD_tabs {r : ℕ} (hr : r < 20) :
    (((List.range 20).map (fun m => tab (m + 1)) ++ [tab 59]).getD r []) = tab (r + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hr)]
  simp [hr]

/-- **pp. 165–169**: once the misprints are put right, the row `m` of the table gives `n^(m)`. -/
@[euler "E191, 165"]
theorem table {m : ℕ} (h1 : 1 ≤ m) (h20 : m ≤ 20) {n : ℕ} (hn : n < 60) :
    (corrected.getD (m - 1) []).getD n 0 = upTo n m := by
  rw [corrected_eq, getD_tabs (by omega), Nat.sub_add_cancel h1]
  exact (tab_spec m).2 n hn

/-- **pp. 165–169**: and the row `∞` gives the number of all partitions of `n`. -/
@[euler "E191, 165"]
theorem table_infinity {n : ℕ} (hn : n < 60) :
    (corrected.getD 20 []).getD n 0 = Fintype.card n.Partition := by
  have h : (((List.range 20).map (fun m => tab (m + 1)) ++ [tab 59]).getD 20 []) = tab 59 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp
  rw [corrected_eq, h, (tab_spec 59).2 n hn, upTo_self (by omega)]

/-- **§ 44, p. 158**: `10` is a sum in `42` ways, `59` in `831820`. -/
@[euler "E191, 158"]
theorem section_44 :
    Fintype.card (Nat.Partition 10) = 42 ∧ Fintype.card (Nat.Partition 59) = 831820 := by
  rw [← table_infinity (by norm_num), ← table_infinity (by norm_num)]
  decide +kernel

/-- The partitions of `n` into `m` parts, unequal if `b`. -/
def cuts (b : Bool) (n m : ℕ) : Finset n.Partition :=
  univ.filter fun p => Multiset.card p.parts = m ∧ (b = true → p.parts.Nodup)

theorem card_le_of_mem {n : ℕ} (p : n.Partition) : Multiset.card p.parts ≤ n := by
  have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx => p.parts_pos hx
  rw [p.parts_sum, smul_eq_mul, mul_one] at h
  exact h

theorem cuts_eq_zero {b : Bool} {n m : ℕ} (h : n < m) : #(cuts b n m) = 0 := by
  rw [card_eq_zero, cuts, filter_eq_empty_iff]
  intro p _ hp
  have := card_le_of_mem p
  omega

theorem cuts_zero_right (b : Bool) (n : ℕ) : #(cuts b n 0) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [card_eq_one]
    refine ⟨default, ?_⟩
    ext p
    simp only [cuts, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · rintro rfl
      simp
  · rw [card_eq_zero, cuts, filter_eq_empty_iff]
    intro p _ hp
    have h0 := Multiset.card_eq_zero.1 hp.1
    have := p.parts_sum
    rw [h0, Multiset.sum_zero] at this
    omega

/-- Take one from each part: the partitions of `n` into `m` parts none of which is `1` are those
of `n − m` into `m` parts. -/
theorem card_shift (b : Bool) {n m : ℕ} (hm : m ≤ n) :
    #((cuts b n m).filter (1 ∉ ·.parts)) = #(cuts b (n - m) m) := by
  have key : ∀ (p : n.Partition), p ∈ (cuts b n m).filter (1 ∉ ·.parts) →
      ∀ i ∈ p.parts, 2 ≤ i := by
    intro p hp i hi
    have := p.parts_pos hi
    have : i ≠ 1 := fun e => (mem_filter.1 hp).2 (e ▸ hi)
    omega
  refine card_bij'
    (fun p hp => ⟨p.parts.map (· - 1), ?_, ?_⟩)
    (fun q hq => ⟨q.parts.map (· + 1), ?_, ?_⟩) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    have := key p hp j hj
    omega
  · have hm' : p.parts.map (fun i => i - 1 + 1) = p.parts := by
      conv_rhs => rw [← Multiset.map_id p.parts]
      exact Multiset.map_congr rfl fun i hi => by have := p.parts_pos hi; simp; omega
    have h2 := congrArg Multiset.sum hm'
    rw [Multiset.sum_map_add, p.parts_sum] at h2
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at h2
    have hc := (mem_filter.1 (mem_filter.1 hp).1).2.1
    omega
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hi
    omega
  · rw [Multiset.sum_map_add]
    simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      mul_one, q.parts_sum]
    have hc := (mem_filter.1 hq).2.1
    omega
  · intro p hp
    have hp' := mem_filter.1 (mem_filter.1 hp).1
    simp only [cuts, mem_filter, mem_univ, true_and, Multiset.card_map]
    refine ⟨hp'.2.1, fun hb => (hp'.2.2 hb).map_on fun x hx y hy hxy => ?_⟩
    have := key p hp x hx
    have := key p hp y hy
    omega
  · intro q hq
    have hq' := mem_filter.1 hq
    simp only [cuts, mem_filter, mem_univ, true_and, Multiset.card_map]
    refine ⟨⟨hq'.2.1, fun hb => (hq'.2.2 hb).map (add_left_injective 1)⟩, fun h => ?_⟩
    obtain ⟨j, hj, hj1⟩ := Multiset.mem_map.1 h
    have := q.parts_pos hj
    omega
  · intro p hp
    apply Nat.Partition.ext
    simp only [Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id p.parts]
    exact Multiset.map_congr rfl fun i hi => by have := p.parts_pos hi; simp; omega
  · intro q hq
    apply Nat.Partition.ext
    simp [Multiset.map_map]

/-- Take away a part `1`: what is left is a partition of `n − 1` into `m − 1` parts, without a
part `1` if the parts are unequal. -/
theorem card_remove_one (b : Bool) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    #((cuts b n m).filter (1 ∈ ·.parts)) =
      #((cuts b (n - 1) (m - 1)).filter fun q => b = true → 1 ∉ q.parts) := by
  refine card_bij' (fun p hp => partitionWithPartEquiv le_rfl hn ⟨p, (mem_filter.1 hp).2⟩)
    (fun q _ => ((partitionWithPartEquiv le_rfl hn).symm q).1) ?_ ?_ ?_ ?_
  · intro p hp
    have h1 := (mem_filter.1 hp).2
    have hp' := mem_filter.1 (mem_filter.1 hp).1
    simp only [cuts, mem_filter, mem_univ, true_and, partitionWithPartEquiv_apply_parts]
    refine ⟨⟨by rw [Multiset.card_erase_of_mem h1, hp'.2.1]; rfl,
      fun hb => (hp'.2.2 hb).erase 1⟩, fun hb => (hp'.2.2 hb).notMem_erase⟩
  · intro q hq
    have hq' := mem_filter.1 hq
    have hq'' := mem_filter.1 hq'.1
    simp only [cuts, mem_filter, mem_univ, true_and, partitionWithPartEquiv_symm_apply_parts]
    refine ⟨⟨by rw [Multiset.card_cons, hq''.2.1]; omega,
      fun hb => Multiset.nodup_cons.2 ⟨hq'.2 hb, hq''.2.2 hb⟩⟩, Multiset.mem_cons_self _ _⟩
  · intro p hp
    simp
  · intro q hq
    simp

theorem card_split (b : Bool) (n m : ℕ) :
    #(cuts b n m) = #((cuts b n m).filter (1 ∈ ·.parts)) +
      #((cuts b n m).filter (1 ∉ ·.parts)) :=
  (card_filter_add_card_filter_not _).symm

/-- **§ 27, p. 145**: `N` is cut into `m` parts, equal or not, in `(N − m)^(m)` ways. -/
@[euler "E191, 145"]
theorem section_27 (n m : ℕ) : #(cuts false n m) = if m ≤ n then upTo (n - m) m else 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [cuts_zero_right, upTo_zero]
      simp
    rcases lt_or_ge n m with h | h
    · rw [cuts_eq_zero h]
      simp only [show ¬ m ≤ n by omega, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [card_split, card_remove_one false (by omega) hm,
      filter_true_of_mem (fun _ _ h => absurd h (by simp)), card_shift false h,
      ih _ (by omega), ih _ (by omega), Nat.add_sub_cancel]
    simp only [h, show k ≤ n - 1 by omega, ↓reduceIte]
    conv_rhs => rw [section_33]
    rw [show n - 1 - k = n - (k + 1) by omega]

/-- The triangular number `m(m + 1)/2`. -/
def tri (m : ℕ) : ℕ := m * (m + 1) / 2

theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

theorem le_tri (m : ℕ) : m ≤ tri m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ k _ => rw [tri_succ]; omega

/-- **§§ 18–19, p. 139**: `N` is cut into `m` unequal parts in `(N − m(m + 1)/2)^(m)` ways. -/
@[euler "E191, 139"]
theorem section_19 (n m : ℕ) :
    #(cuts true n m) = if tri m ≤ n then upTo (n - tri m) m else 0 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [cuts_zero_right, upTo_zero]
      simp [tri]
    rcases lt_or_ge n m with h | h
    · rw [cuts_eq_zero h]
      simp only [show ¬ tri m ≤ n by have := le_tri m; omega, ↓reduceIte]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hf : ((cuts true (n - 1) (k + 1 - 1)).filter fun q => true = true → 1 ∉ q.parts) =
        (cuts true (n - 1) k).filter (1 ∉ ·.parts) := by
      simp
    rw [card_split, card_remove_one true (by omega) hm, hf, card_shift true (by omega),
      card_shift true h, ih _ (by omega), ih _ (by omega), tri_succ]
    by_cases ht : tri k + (k + 1) ≤ n
    · simp only [ht, show tri k ≤ n - 1 - k by omega, ↓reduceIte]
      conv_rhs => rw [section_33]
      rw [show n - 1 - k - tri k = n - (tri k + (k + 1)) by omega]
      congr 1
      by_cases h2 : tri k + (k + 1) ≤ n - (k + 1)
      · simp only [h2, show k + 1 ≤ n - (tri k + (k + 1)) by omega, ↓reduceIte]
        congr 1
        omega
      · simp only [h2, show ¬ k + 1 ≤ n - (tri k + (k + 1)) by omega, ↓reduceIte]
    · simp only [ht, show ¬ tri k ≤ n - 1 - k by omega,
        show ¬ tri k + (k + 1) ≤ n - (k + 1) by omega, ↓reduceIte]

theorem upTo_eq_tab {n : ℕ} (m : ℕ) (hn : n < 60) : upTo n m = (tab m).getD n 0 :=
  ((tab_spec m).2 n hn).symm

/-- **§§ 2–3, pp. 126–127**: `6` in two parts in `3` ways, `2` of them unequal; `9` in four;
`12` in three parts in `12` ways, `7` unequal; `50` in seven parts in `8946` ways, `522`
unequal; `42` in twenty parts in `1000` ways; `125` in twelve unequal parts in `64707` ways. -/
@[euler "E191, 126"]
theorem section_2_3 :
    #(cuts false 6 2) = 3 ∧ #(cuts true 6 2) = 2 ∧ #(cuts false 9 2) = 4 ∧
      #(cuts true 9 2) = 4 ∧ #(cuts false 12 3) = 12 ∧ #(cuts true 12 3) = 7 ∧
      #(cuts false 50 7) = 8946 ∧ #(cuts true 50 7) = 522 ∧ #(cuts false 42 20) = 1000 ∧
      #(cuts true 125 12) = 64707 := by
  simp only [section_27, section_19, tri]
  norm_num
  simp only [upTo_eq_tab _ (by norm_num : (4 : ℕ) < 60), upTo_eq_tab _ (by norm_num : (3 : ℕ) < 60),
    upTo_eq_tab _ (by norm_num : (7 : ℕ) < 60), upTo_eq_tab _ (by norm_num : (9 : ℕ) < 60),
    upTo_eq_tab _ (by norm_num : (6 : ℕ) < 60), upTo_eq_tab _ (by norm_num : (43 : ℕ) < 60),
    upTo_eq_tab _ (by norm_num : (22 : ℕ) < 60), upTo_eq_tab _ (by norm_num : (47 : ℕ) < 60)]
  decide +kernel

section Distinct

open PowerSeries
open scoped PowerSeries.WithPiTopology

theorem card_parts_le_self {n : ℕ} (p : n.Partition) : Multiset.card p.parts ≤ n := by
  have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun x hx => p.parts_pos hx
  rw [p.parts_sum, smul_eq_mul, mul_one] at h
  exact h

/-- A sum over the partitions of `n`, taken by their number of parts. -/
theorem sum_by_card {M : Type*} [AddCommMonoid M] (n : ℕ) (g : n.Partition → M) :
    ∑ p : n.Partition, g p =
      ∑ m ∈ range (n + 1), ∑ p ∈ univ.filter (fun p : n.Partition => Multiset.card p.parts = m),
        g p :=
  (sum_fiberwise_of_maps_to
    (fun p _ => mem_range.2 (Nat.lt_succ_of_le (card_parts_le_self p))) g).symm

theorem cuts_true_eq (n m : ℕ) :
    cuts true n m =
      univ.filter fun p : n.Partition => Multiset.card p.parts = m ∧ p.parts.Nodup := by
  ext; simp [cuts]

/-- **§ 46, p. 159**: the number of partitions of `n` into unequal parts is
`(n − 1)^(1) + (n − 3)^(2) + (n − 6)^(3) + ⋯`. -/
@[euler "E191, 159"]
theorem section_46 (n : ℕ) :
    #(distincts n) = ∑ m ∈ range (n + 1), if tri m ≤ n then upTo (n - tri m) m else 0 := by
  rw [← sum_congr rfl fun m _ => section_19 n m, card_eq_sum_card_fiberwise
    (f := fun p : n.Partition => Multiset.card p.parts) (t := range (n + 1))
    fun p _ => mem_range.2 (Nat.lt_succ_of_le (card_parts_le_self p))]
  refine sum_congr rfl fun m _ => congrArg card ?_
  ext p
  simp [cuts, distincts, and_comm]

/-- The weight of a part: `−1` if it occurs once, `0` if more often. -/
def signWeight : ℕ → ℕ → ℤ := fun _ c => if c = 1 then -1 else 0

theorem genFun_signWeight : genFun signWeight = pentagonalSeries ℤ := by
  have h1 : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (i + 1)) (genFun signWeight) := by
    convert hasProd_genFun signWeight using 2 with i
    rw [tsum_eq_single 0 fun j hj => by simp [signWeight, hj, smul_eq_C_mul]]
    simp [signWeight, sub_eq_add_neg, smul_eq_C_mul]
  exact h1.unique (WithPiTopology.hasProd_one_sub_X_pow ℤ)

theorem prod_signWeight {n : ℕ} (p : n.Partition) :
    p.parts.toFinsupp.prod signWeight =
      if p.parts.Nodup then (-1) ^ Multiset.card p.parts else 0 := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  split_ifs with h
  · rw [prod_congr rfl fun a ha => show signWeight a (p.parts.toFinsupp a) = -1 by
      rw [Multiset.toFinsupp_apply, signWeight,
        Multiset.count_eq_one_of_mem h (Multiset.mem_toFinset.1 ha)]
      rfl,
      prod_const, Multiset.toFinset_card_of_nodup h]
  · obtain ⟨a, ha⟩ : ∃ a, 1 < p.parts.count a := by
      by_contra hc
      push Not at hc
      exact h (Multiset.nodup_iff_count_le_one.2 hc)
    refine prod_eq_zero (i := a) (Multiset.mem_toFinset.2 (Multiset.count_pos.1 (by omega))) ?_
    rw [Multiset.toFinsupp_apply, signWeight]
    simp only [show p.parts.count a ≠ 1 by omega, ↓reduceIte]

/-- **§ 46, p. 159**: `(n − 1)^(1) − (n − 3)^(2) + (n − 6)^(3) − ⋯` is minus the coefficient of
`xⁿ` in `(1 − x)(1 − xx)(1 − x³)⋯`. -/
@[euler "E191, 159"]
theorem section_46_alternating (n : ℕ) :
    ∑ m ∈ range (n + 1), (-1) ^ (m + 1) * (if tri m ≤ n then (upTo (n - tri m) m : ℤ) else 0) =
      -(pentagonalSeries ℤ).coeff n := by
  rw [← genFun_signWeight, coeff_genFun, sum_by_card, ← sum_neg_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hc : (if tri m ≤ n then (upTo (n - tri m) m : ℤ) else 0) = #(cuts true n m) := by
    rw [section_19]
    split_ifs <;> simp
  rw [hc, cuts_true_eq, card_filter, Nat.cast_sum, sum_filter, ← sum_neg_distrib, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_signWeight]
  by_cases h1 : Multiset.card p.parts = m <;> by_cases h2 : p.parts.Nodup <;>
    simp [h1, h2, pow_succ]

/-- **§ 46, p. 159**: the expression is `0` unless `n` is `(3zz ± z)/2`. -/
@[euler "E191, 159"]
theorem section_46_zero {n : ℕ} (h : n ∉ Set.range pentagonal) :
    ∑ m ∈ range (n + 1), (-1) ^ (m + 1) * (if tri m ≤ n then (upTo (n - tri m) m : ℤ) else 0) =
      0 := by
  rw [section_46_alternating, coeff_pentagonalSeries_eq_zero _ h, neg_zero]

/-- **§ 46, p. 159**: for `n = (3zz ± z)/2` it is `+1` if `z` is odd and `−1` if `z` is even. -/
@[euler "E191, 159"]
theorem section_46_pentagonal (k : ℤ) :
    ∑ m ∈ range (pentagonal k + 1), (-1) ^ (m + 1) *
        (if tri m ≤ pentagonal k then (upTo (pentagonal k - tri m) m : ℤ) else 0) =
      if Odd k then 1 else -1 := by
  rw [section_46_alternating, coeff_pentagonalSeries_pentagonal]
  rcases Int.even_or_odd k with hk | hk
  · simp only [Int.negOnePow_even k hk, Int.not_odd_iff_even.2 hk, ↓reduceIte]
    rfl
  · simp only [Int.negOnePow_odd k hk, hk, ↓reduceIte]
    rfl

/-- **§ 45, p. 158**: the series of `(1 + x)(1 + xx)(1 + x³)⋯` as printed, to `x²²`. -/
def printedDistinct : List ℕ :=
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89]

/-- **§ 45, p. 158**: the printed coefficients are the numbers of partitions into unequal parts. -/
@[euler "E191, 158"]
theorem section_45 : ∀ n < 23, #(distincts n) = printedDistinct.getD n 0 := by
  intro n hn
  rw [section_46, sum_congr rfl fun m _ => show
      (if tri m ≤ n then upTo (n - tri m) m else 0) =
        if tri m ≤ n then (tab m).getD (n - tri m) 0 else 0 by
    split_ifs
    · exact upTo_eq_tab m (by omega)
    · rfl]
  revert n
  decide +kernel

/-- **§ 45, p. 158**: a coefficient is odd exactly when its exponent is `(3nn ± n)/2`. -/
@[euler "E191, 158"]
theorem section_45_odd (n : ℕ) : Odd #(distincts n) ↔ n ∈ Set.range pentagonal := by
  set a : ℕ → ℤ := fun m => if tri m ≤ n then (upTo (n - tri m) m : ℤ) else 0
  have hd : (#(distincts n) : ℤ) = ∑ m ∈ range (n + 1), a m := by
    rw [section_46]
    push_cast
    rfl
  have he : Even ((#(distincts n) : ℤ) - ∑ m ∈ range (n + 1), (-1) ^ (m + 1) * a m) := by
    rw [hd, ← sum_sub_distrib]
    refine Finset.even_sum _ fun m _ => ?_
    rcases Nat.even_or_odd m with hm | hm
    · rw [(hm.add_one).neg_one_pow]
      exact ⟨a m, by ring⟩
    · rw [(hm.add_one).neg_one_pow]
      exact ⟨0, by ring⟩
  rw [section_46_alternating] at he
  rw [← Int.odd_natCast]
  constructor
  · intro ho
    by_contra hp
    rw [coeff_pentagonalSeries_eq_zero _ hp, neg_zero, sub_zero] at he
    exact (Int.not_even_iff_odd.2 ho) he
  · rintro ⟨k, rfl⟩
    have h1 : Odd (-(pentagonalSeries ℤ).coeff (pentagonal k)) := by
      rw [coeff_pentagonalSeries_pentagonal]
      rcases Int.even_or_odd k with hk | hk
      · simp only [Int.negOnePow_even k hk]
        decide
      · simp only [Int.negOnePow_odd k hk]
        decide
    have := he.add_odd h1
    rwa [sub_add_cancel] at this

end Distinct

/-- **§ 47, p. 160**: as many partitions into odd parts as into unequal parts. -/
@[euler "E191, 160"]
theorem section_47 (n : ℕ) : #(odds n) = #(distincts n) := card_odds_eq_card_distincts n

/-- **§ 49, p. 162**: `(1 − x)(1 + x)(1 + xx)(1 + x⁴)⋯(1 + x^(2^(K−1))) = 1 − x^(2^K)`. -/
@[euler "E191, 162"]
theorem section_49 {R : Type*} [CommRing R] (x : R) (K : ℕ) :
    (1 - x) * ∏ k ∈ range K, (1 + x ^ 2 ^ k) = 1 - x ^ 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]
    ring

/-- A power of two: `1, 2, 4, 8, …`. -/
def IsPow2 (i : ℕ) : Prop := 2 ^ Nat.log 2 i = i

instance : DecidablePred IsPow2 := fun i => inferInstanceAs (Decidable (2 ^ Nat.log 2 i = i))

theorem isPow2_iff {i : ℕ} : IsPow2 i ↔ ∃ e, i = 2 ^ e := by
  constructor
  · intro h
    exact ⟨_, h.symm⟩
  · rintro ⟨e, rfl⟩
    unfold IsPow2
    rw [Nat.log_pow (by norm_num)]

/-- **§ 50**: in how many ways `n` is a sum of the numbers `1, 2, 4, 8, …`. -/
def bin (n : ℕ) : ℕ := #(restricted n IsPow2)

theorem even_of_mem {n : ℕ} {p : n.Partition} (hp : p ∈ restricted n IsPow2)
    (h1 : 1 ∉ p.parts) {i : ℕ} (hi : i ∈ p.parts) : ∃ j, i = 2 * j ∧ IsPow2 j := by
  simp only [restricted, mem_filter, mem_univ, true_and] at hp
  obtain ⟨e, he⟩ := isPow2_iff.1 (hp i hi)
  rcases e with _ | e
  · exact absurd (he ▸ hi) (by simpa using h1)
  · exact ⟨2 ^ e, by rw [he, pow_succ, mul_comm], isPow2_iff.2 ⟨e, rfl⟩⟩

/-- The binary partitions of `2k` without a part `1`, halved, are those of `k`. -/
theorem card_halve (k : ℕ) :
    #((restricted (2 * k) IsPow2).filter (1 ∉ ·.parts)) = #(restricted k IsPow2) := by
  refine card_bij'
    (fun p hp => ⟨p.parts.map (· / 2), ?_, ?_⟩)
    (fun q _ => ⟨q.parts.map (2 * ·), ?_, ?_⟩) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    obtain ⟨l, rfl, hl⟩ := even_of_mem (mem_filter.1 hp).1 (mem_filter.1 hp).2 hj
    have := p.parts_pos hj
    omega
  · have hm : p.parts.map (fun i => 2 * (i / 2)) = p.parts := by
      conv_rhs => rw [← Multiset.map_id p.parts]
      refine Multiset.map_congr rfl fun i hi => ?_
      obtain ⟨l, rfl, _⟩ := even_of_mem (mem_filter.1 hp).1 (mem_filter.1 hp).2 hi
      simp
    have h2 := congrArg Multiset.sum hm
    rw [Multiset.sum_map_mul_left, p.parts_sum] at h2
    omega
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    have := q.parts_pos hj
    omega
  · rw [Multiset.sum_map_mul_left, Multiset.map_id', q.parts_sum]
  · intro p hp
    simp only [restricted, mem_filter, mem_univ, true_and]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
    obtain ⟨l, rfl, hl⟩ := even_of_mem (mem_filter.1 hp).1 (mem_filter.1 hp).2 hj
    simpa using hl
  · intro q hq
    simp only [restricted, mem_filter, mem_univ, true_and] at hq ⊢
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hi
      obtain ⟨e, rfl⟩ := isPow2_iff.1 (hq j hj)
      exact isPow2_iff.2 ⟨e + 1, by rw [pow_succ, mul_comm]⟩
    · obtain ⟨j, _, hj⟩ := Multiset.mem_map.1 h
      omega
  · intro p hp
    apply Nat.Partition.ext
    simp only [Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id p.parts]
    refine Multiset.map_congr rfl fun i hi => ?_
    obtain ⟨l, rfl, _⟩ := even_of_mem (mem_filter.1 hp).1 (mem_filter.1 hp).2 hi
    simp
  · intro q hq
    apply Nat.Partition.ext
    simp [Multiset.map_map]


theorem bin_split {N : ℕ} (hN : 1 ≤ N) :
    bin N = bin (N - 1) + #((restricted N IsPow2).filter (1 ∉ ·.parts)) := by
  unfold bin
  rw [← card_filter_add_card_filter_not (s := restricted N IsPow2) (fun p => 1 ∈ p.parts),
    card_filter_mem (by decide) le_rfl hN]

theorem no_one_odd (n : ℕ) : #((restricted (2 * n + 1) IsPow2).filter (1 ∉ ·.parts)) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp h1
  have : 2 ∣ p.parts.sum := Multiset.dvd_sum fun i hi => by
    obtain ⟨j, rfl, _⟩ := even_of_mem hp h1 hi
    exact dvd_mul_right 2 j
  rw [p.parts_sum] at this
  omega

theorem bin_zero : bin 0 = 1 := by
  unfold bin
  rw [card_eq_one]
  refine ⟨default, ?_⟩
  ext p
  simp only [restricted, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _; exact Subsingleton.elim _ _
  · intro _ i hi
    have := Nat.Partition.le_of_mem_parts hi
    have := p.parts_pos hi
    omega

/-- **§ 50, p. 163**: an odd number has as many binary partitions as the even number before it. -/
@[euler "E191, 163"]
theorem section_50_odd (n : ℕ) : bin (2 * n + 1) = bin (2 * n) := by
  rw [bin_split (by omega), no_one_odd, Nat.add_sub_cancel, add_zero]

/-- **§ 50, p. 163**: `bin (2n + 2) = bin (2n + 1) + bin (n + 1)`. -/
@[euler "E191, 163"]
theorem section_50_even (n : ℕ) : bin (2 * n + 2) = bin (2 * n + 1) + bin (n + 1) := by
  rw [bin_split (by omega), show 2 * n + 2 = 2 * (n + 1) by ring, card_halve]
  rfl

theorem bin_succ (k : ℕ) :
    bin (k + 1) = bin k + if (k + 1) % 2 = 0 then bin ((k + 1) / 2) else 0 := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [section_50_odd]
    simp [show (2 * n + 1) % 2 = 1 by omega]
  · rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, section_50_even]
    simp [show (2 * n + 2) % 2 = 0 by omega, show (2 * n + 2) / 2 = n + 1 by omega]

/-- One more number of the series, put in front of the series so far (read backwards). -/
def bstep (k : ℕ) (r : List ℕ) : List ℕ :=
  (r.getD 0 0 + if (k + 1) % 2 = 0 then r.getD (k - (k + 1) / 2) 0 else 0) :: r

/-- The series of § 51 up to `x^k`, backwards. -/
def binRev : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => bstep k (binRev k)

theorem binRev_spec (k : ℕ) :
    (binRev k).length = k + 1 ∧ ∀ i ≤ k, (binRev k).getD i 0 = bin (k - i) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact bin_zero.symm
  | succ k ih =>
    obtain ⟨hl, hg⟩ := ih
    refine ⟨by simp [binRev, bstep, hl], fun i hi => ?_⟩
    rcases i with _ | i
    · simp only [binRev, bstep, List.getD_cons_zero, Nat.sub_zero]
      rw [bin_succ, hg 0 (by omega), Nat.sub_zero]
      split_ifs
      · rw [hg _ (by omega)]
        congr 2
        omega
      · rfl
    · simp only [binRev, bstep, List.getD_cons_succ]
      rw [hg i (by omega)]
      congr 1
      omega

/-- **§ 51, p. 163**: the series as printed, to `x³⁷`. -/
def printedBin : List ℕ :=
  [1, 1, 2, 2, 4, 4, 6, 6, 10, 10, 14, 14, 20, 20, 26, 26, 36, 36, 46, 46, 60, 60, 74, 74, 94,
    94, 114, 114, 140, 140, 166, 166, 202, 202, 238, 238, 284, 285]

/-- **§ 51, p. 163**: the series is right but for its last coefficient, `284` and not `285`. -/
@[euler "E191, 163"]
theorem section_51 :
    (∀ n ≤ 36, bin n = printedBin.getD n 0) ∧ bin 37 = 284 ∧ printedBin.getD 37 0 = 285 := by
  have h : ∀ n ≤ 37, bin n = (binRev 37).getD (37 - n) 0 := fun n hn => by
    rw [(binRev_spec 37).2 _ (by omega)]
    congr 1
    omega
  refine ⟨fun n hn => ?_, ?_, rfl⟩
  · rw [h n (by omega)]
    revert n
    decide +kernel
  · rw [h 37 le_rfl]
    decide +kernel

/-- **§ 52**: the sign of `xᵐ`, `−1` to the number of ones in the binary expansion of `m`. -/
def sgn (m : ℕ) : ℤ := (-1) ^ (Nat.digits 2 m).sum

/-- **§ 52, p. 164**: the sign of `x^(2n)` is that of `xⁿ`. -/
@[euler "E191, 164"]
theorem sgn_two_mul (n : ℕ) : sgn (2 * n) = sgn n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · unfold sgn
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_div_cancel_left n two_pos]

/-- **§ 52, p. 164**: the sign of `x^(2n+1)` is opposite to that of `x^(2n)`. -/
@[euler "E191, 164"]
theorem sgn_two_mul_add_one (n : ℕ) : sgn (2 * n + 1) = -sgn (2 * n) := by
  rw [sgn_two_mul]
  unfold sgn
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, List.sum_cons, pow_add]
  ring

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ m ∈ range (2 * N), f m = ∑ n ∈ range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- **§§ 51–52, p. 163**: `(1 − x)(1 − xx)(1 − x⁴)⋯(1 − x^(2^(K−1))) = ∑ sgn m · xᵐ`, `m < 2^K`. -/
@[euler "E191, 163"]
theorem section_52 {R : Type*} [CommRing R] (K : ℕ) (x : R) :
    ∏ k ∈ range K, (1 - x ^ 2 ^ k) = ∑ m ∈ range (2 ^ K), (sgn m : R) * x ^ m := by
  induction K generalizing x with
  | zero => simp [sgn]
  | succ K ih =>
    have e : ∏ k ∈ range K, (1 - x ^ 2 ^ (k + 1)) = ∏ k ∈ range K, (1 - (x ^ 2) ^ 2 ^ k) :=
      prod_congr rfl fun k _ => by rw [pow_succ, mul_comm, pow_mul]
    rw [prod_range_succ', e, ih, Nat.pow_succ, Nat.mul_comm (2 ^ K) 2, sum_range_two_mul,
      sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [sgn_two_mul_add_one, sgn_two_mul]
    push_cast
    ring

/-- **§ 52, p. 164**: the signs printed, from `x⁰` to `x⁴⁴`. -/
@[euler "E191, 164"]
theorem section_52_printed :
    (List.range 45).map sgn =
      [1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1,
        1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1] := by
  decide +kernel

/-- **§ 52, p. 164**: Euler's chain for the sign of `x¹⁷⁴⁵`, which is `+`. -/
@[euler "E191, 164"]
theorem section_52_1745 :
    sgn 1745 = -sgn 1744 ∧ sgn 1744 = sgn 872 ∧ sgn 872 = sgn 436 ∧ sgn 436 = sgn 218 ∧
      sgn 218 = sgn 109 ∧ sgn 109 = -sgn 108 ∧ sgn 108 = sgn 54 ∧ sgn 54 = sgn 27 ∧
      sgn 27 = -sgn 26 ∧ sgn 26 = sgn 13 ∧ sgn 13 = -sgn 12 ∧ sgn 12 = sgn 6 ∧ sgn 6 = sgn 3 ∧
      sgn 3 = -sgn 2 ∧ sgn 2 = sgn 1 ∧ sgn 1 = -1 ∧
      sgn 1745 = 1 := by
  refine ⟨sgn_two_mul_add_one 872, sgn_two_mul 872, sgn_two_mul 436, sgn_two_mul 218,
    sgn_two_mul 109, sgn_two_mul_add_one 54, sgn_two_mul 54, sgn_two_mul 27,
    sgn_two_mul_add_one 13, sgn_two_mul 13, sgn_two_mul_add_one 6, sgn_two_mul 6, sgn_two_mul 3,
    sgn_two_mul_add_one 1, sgn_two_mul 1, ?_, ?_⟩ <;> decide +kernel

end Euler.E191
