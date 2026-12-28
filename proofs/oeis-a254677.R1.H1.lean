import OMAReductions.R_oeis_a254677_R1
-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)

open Finset OMA.S_oeis_a254677

private def tri (x : ℕ) := x * (x + 1) / 2

private lemma tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro x
  unfold tri
  have : (x + 1) * (x + 1 + 1) = x * (x + 1) + 2 * (x + 1) := by ring
  omega

-- Bit i records whether i occurs among the first k triangular numbers.
private def mask : ℕ → ℕ
  | 0 => 0
  | k + 1 => mask k ||| (2 ^ tri k)

private lemma mask_spec (k i : ℕ) :
    (mask k).testBit i = true ↔ ∃ x < k, tri x = i := by
  induction k with
  | zero => simp [mask]
  | succ k ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨x, hx, he⟩ | he)
      · exact ⟨x, by omega, he⟩
      · exact ⟨k, by omega, he⟩
    · rintro ⟨x, hx, he⟩
      obtain h | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx)
      · exact Or.inl ⟨x, h, he⟩
      · exact Or.inr he

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total f n + f n

private lemma total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]

private def base (y z : ℕ) := (2 * y) ^ 2 + z * (3 * z - 1) / 2

private def good (bits m u v : ℕ) : Prop :=
  base u v ≤ m ∧ bits.testBit (m - base u v) = true

private instance (bits m u v : ℕ) : Decidable (good bits m u v) := by
  unfold good
  infer_instance

private def countPairs (bits m b c : ℕ) :=
  total (fun u => total (fun v => if good bits m u v then 1 else 0) c) b

private lemma count_eq (bits m b c : ℕ) :
    countPairs bits m b c =
      (((range b) ×ˢ (range c)).filter (fun p => good bits m p.1 p.2)).card := by
  simp only [countPairs, total_eq, card_filter, sum_product]

private lemma certify (m b c k n : ℕ) 
    (hb : m < (2 * b) ^ 2 := by decide) (hc : m < c * (3 * c - 1) / 2 := by decide)
    (hk : m < tri k := by decide) (hcount : countPairs (mask k) m b c = n := by decide +kernel) (hm : 0 < m := by decide) :
    ∃ m : ℕ, 0 < m ∧ r m = n := by
  refine ⟨m, hm, ?_⟩
  rw [← hcount, count_eq]
  unfold r
  apply card_bij (fun p _ => p.2)
  · rintro ⟨x, y, z⟩ hp
    simp only [mem_filter, mem_product, mem_range] at hp ⊢
    change _ ∧ tri x + (2 * y) ^ 2 + z * (3 * z - 1) / 2 = m at hp
    have hy : y < b := by
      by_contra! h
      have : (2 * b) ^ 2 ≤ (2 * y) ^ 2 := by gcongr
      omega
    have hz : z < c := by
      by_contra! h
      have : c * (3 * c - 1) / 2 ≤ z * (3 * z - 1) / 2 := by gcongr
      omega
    have hx : x < k := by
      by_contra! h
      have := tri_strict.monotone h
      omega
    refine ⟨⟨hy, hz⟩, ?_⟩
    exact ⟨by unfold base; omega, (mask_spec ..).2 ⟨x, hx, by unfold base; omega⟩⟩
  · rintro ⟨x, y, z⟩ hp ⟨x', y', z'⟩ hq e
    change (y, z) = (y', z') at e
    cases e
    have h := (mem_filter.1 hp).2
    have h' := (mem_filter.1 hq).2
    change tri x + _ + _ = m at h
    change tri x' + _ + _ = m at h'
    dsimp only at h h'
    congr 1
    exact tri_strict.injective (by omega)
  · rintro ⟨y, z⟩ hp
    obtain ⟨_, hs, hit⟩ := mem_filter.1 hp
    obtain ⟨x, _, hx⟩ := (mask_spec ..).1 hit
    refine ⟨(x, y, z), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_range]
    change _ ∧ tri x + (2 * y) ^ 2 + z * (3 * z - 1) / 2 = m
    have bx : x ≤ tri x := tri_strict.id_le x
    have by' : y ≤ (2 * y) ^ 2 := by nlinarith [Nat.le_mul_self y]
    have bz : z ≤ z * (3 * z - 1) / 2 := by
      cases z with
      | zero => decide
      | succ z =>
        have : 3 * (z + 1) - 1 = 3 * z + 2 := by omega
        rw [this]
        exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.2 (by nlinarith)
    dsimp only at hs hx ⊢
    unfold base at hs hx
    omega

private lemma case1 : ∃ m : ℕ, 0 < m ∧ r m = 1 :=
  certify 2 1 2 2 1

private lemma case2 : ∃ m : ℕ, 0 < m ∧ r m = 2 :=
  certify 1 1 2 2 2

private lemma case3 : ∃ m : ℕ, 0 < m ∧ r m = 3 :=
  certify 5 2 3 3 3

private lemma case4 : ∃ m : ℕ, 0 < m ∧ r m = 4 :=
  certify 19 3 4 6 4

private lemma case5 : ∃ m : ℕ, 0 < m ∧ r m = 5 :=
  certify 15 2 4 6 5

private lemma case6 : ∃ m : ℕ, 0 < m ∧ r m = 6 :=
  certify 22 3 5 7 6

private lemma case7 : ∃ m : ℕ, 0 < m ∧ r m = 7 :=
  certify 37 4 6 9 7

private lemma case8 : ∃ m : ℕ, 0 < m ∧ r m = 8 :=
  certify 92 5 9 14 8

private lemma case9 : ∃ m : ℕ, 0 < m ∧ r m = 9 :=
  certify 71 5 8 12 9

private lemma case10 : ∃ m : ℕ, 0 < m ∧ r m = 10 :=
  certify 156 7 11 18 10

private lemma case11 : ∃ m : ℕ, 0 < m ∧ r m = 11 :=
  certify 136 6 10 17 11

private lemma case12 : ∃ m : ℕ, 0 < m ∧ r m = 12 :=
  certify 222 8 13 21 12

private lemma case13 : ∃ m : ℕ, 0 < m ∧ r m = 13 :=
  certify 206 8 12 20 13

private lemma case14 : ∃ m : ℕ, 0 < m ∧ r m = 14 :=
  certify 211 8 13 21 14

private lemma case15 : ∃ m : ℕ, 0 < m ∧ r m = 15 :=
  certify 257 9 14 23 15

private lemma case16 : ∃ m : ℕ, 0 < m ∧ r m = 16 :=
  certify 292 9 15 24 16

private lemma case17 : ∃ m : ℕ, 0 < m ∧ r m = 17 :=
  certify 506 12 19 32 17

private lemma case18 : ∃ m : ℕ, 0 < m ∧ r m = 18 :=
  certify 402 11 17 28 18

private lemma case19 : ∃ m : ℕ, 0 < m ∧ r m = 19 :=
  certify 577 13 20 34 19

private lemma case20 : ∃ m : ℕ, 0 < m ∧ r m = 20 :=
  certify 521 12 19 32 20

private lemma case21 : ∃ m : ℕ, 0 < m ∧ r m = 21 :=
  certify 632 13 21 36 21

private lemma case22 : ∃ m : ℕ, 0 < m ∧ r m = 22 :=
  certify 789 15 24 40 22

private lemma case23 : ∃ m : ℕ, 0 < m ∧ r m = 23 :=
  certify 682 14 22 37 23

private lemma case24 : ∃ m : ℕ, 0 < m ∧ r m = 24 :=
  certify 796 15 24 40 24

private lemma case25 : ∃ m : ℕ, 0 < m ∧ r m = 25 :=
  certify 742 14 23 39 25

private lemma case26 : ∃ m : ℕ, 0 < m ∧ r m = 26 :=
  certify 1006 16 27 45 26

private lemma case27 : ∃ m : ℕ, 0 < m ∧ r m = 27 :=
  certify 1046 17 27 46 27

private lemma case28 : ∃ m : ℕ, 0 < m ∧ r m = 28 :=
  certify 1192 18 29 49 28

private lemma case29 : ∃ m : ℕ, 0 < m ∧ r m = 29 :=
  certify 1346 19 31 52 29

private lemma case30 : ∃ m : ℕ, 0 < m ∧ r m = 30 :=
  certify 1482 20 32 54 30

private lemma case31 : ∃ m : ℕ, 0 < m ∧ r m = 31 :=
  certify 1312 19 30 51 31

private lemma case32 : ∃ m : ℕ, 0 < m ∧ r m = 32 :=
  certify 1507 20 32 55 32

private lemma case33 : ∃ m : ℕ, 0 < m ∧ r m = 33 :=
  certify 2021 23 37 64 33

private lemma case34 : ∃ m : ℕ, 0 < m ∧ r m = 34 :=
  certify 1522 20 33 55 34

private lemma case35 : ∃ m : ℕ, 0 < m ∧ r m = 35 :=
  certify 2172 24 39 66 35

private lemma case36 : ∃ m : ℕ, 0 < m ∧ r m = 36 :=
  certify 1977 23 37 63 36

private lemma case37 : ∃ m : ℕ, 0 < m ∧ r m = 37 :=
  certify 1962 23 37 63 37

private lemma case38 : ∃ m : ℕ, 0 < m ∧ r m = 38 :=
  certify 2007 23 37 63 38

private lemma case39 : ∃ m : ℕ, 0 < m ∧ r m = 39 :=
  certify 2161 24 39 66 39

private lemma case40 : ∃ m : ℕ, 0 < m ∧ r m = 40 :=
  certify 2479 25 41 70 40

private lemma case41 : ∃ m : ℕ, 0 < m ∧ r m = 41 :=
  certify 2502 26 42 71 41

private lemma case42 : ∃ m : ℕ, 0 < m ∧ r m = 42 :=
  certify 3047 28 46 78 42

private lemma case43 : ∃ m : ℕ, 0 < m ∧ r m = 43 :=
  certify 2761 27 44 74 43

private lemma case44 : ∃ m : ℕ, 0 < m ∧ r m = 44 :=
  certify 2326 25 40 68 44

private lemma case45 : ∃ m : ℕ, 0 < m ∧ r m = 45 :=
  certify 3097 28 46 79 45

private lemma case46 : ∃ m : ℕ, 0 < m ∧ r m = 46 :=
  certify 2876 27 44 76 46

private lemma case47 : ∃ m : ℕ, 0 < m ∧ r m = 47 :=
  certify 3316 29 48 81 47

private lemma case48 : ∃ m : ℕ, 0 < m ∧ r m = 48 :=
  certify 3216 29 47 80 48

private lemma case49 : ∃ m : ℕ, 0 < m ∧ r m = 49 :=
  certify 3421 30 48 83 49

private lemma case50 : ∃ m : ℕ, 0 < m ∧ r m = 50 :=
  certify 3386 30 48 82 50

private lemma case51 : ∃ m : ℕ, 0 < m ∧ r m = 51 :=
  certify 3902 32 52 88 51

private lemma case52 : ∃ m : ℕ, 0 < m ∧ r m = 52 :=
  certify 3652 31 50 85 52

private lemma case53 : ∃ m : ℕ, 0 < m ∧ r m = 53 :=
  certify 4406 34 55 94 53

private lemma case54 : ∃ m : ℕ, 0 < m ∧ r m = 54 :=
  certify 4356 34 55 93 54

private lemma case55 : ∃ m : ℕ, 0 < m ∧ r m = 55 :=
  certify 4587 34 56 96 55

private lemma case56 : ∃ m : ℕ, 0 < m ∧ r m = 56 :=
  certify 4492 34 55 95 56

private lemma case57 : ∃ m : ℕ, 0 < m ∧ r m = 57 :=
  certify 4342 33 54 93 57

private lemma case58 : ∃ m : ℕ, 0 < m ∧ r m = 58 :=
  certify 4917 36 58 99 58

private lemma case59 : ∃ m : ℕ, 0 < m ∧ r m = 59 :=
  certify 4811 35 57 98 59

private lemma case60 : ∃ m : ℕ, 0 < m ∧ r m = 60 :=
  certify 5472 37 61 105 60

private lemma case61 : ∃ m : ℕ, 0 < m ∧ r m = 61 :=
  certify 5406 37 61 104 61

private lemma case62 : ∃ m : ℕ, 0 < m ∧ r m = 62 :=
  certify 5966 39 64 109 62

private lemma case63 : ∃ m : ℕ, 0 < m ∧ r m = 63 :=
  certify 5812 39 63 108 63

private lemma case64 : ∃ m : ℕ, 0 < m ∧ r m = 64 :=
  certify 5329 37 60 103 64

private lemma case65 : ∃ m : ℕ, 0 < m ∧ r m = 65 :=
  certify 5346 37 60 103 65

private lemma case66 : ∃ m : ℕ, 0 < m ∧ r m = 66 :=
  certify 6212 40 65 111 66

private lemma case67 : ∃ m : ℕ, 0 < m ∧ r m = 67 :=
  certify 6947 42 69 118 67

private lemma case68 : ∃ m : ℕ, 0 < m ∧ r m = 68 :=
  certify 6681 41 67 116 68

private lemma case69 : ∃ m : ℕ, 0 < m ∧ r m = 69 :=
  certify 5757 38 63 107 69

private lemma case70 : ∃ m : ℕ, 0 < m ∧ r m = 70 :=
  certify 7946 45 73 126 70

private lemma case71 : ∃ m : ℕ, 0 < m ∧ r m = 71 :=
  certify 6792 42 68 117 71

private lemma case72 : ∃ m : ℕ, 0 < m ∧ r m = 72 :=
  certify 7177 43 70 120 72

private lemma case73 : ∃ m : ℕ, 0 < m ∧ r m = 73 :=
  certify 6641 41 67 115 73

private lemma case74 : ∃ m : ℕ, 0 < m ∧ r m = 74 :=
  certify 7297 43 70 121 74

private lemma case75 : ∃ m : ℕ, 0 < m ∧ r m = 75 :=
  certify 8661 47 77 132 75

private lemma case76 : ∃ m : ℕ, 0 < m ∧ r m = 76 :=
  certify 8871 48 78 133 76

private lemma case77 : ∃ m : ℕ, 0 < m ∧ r m = 77 :=
  certify 8321 46 75 129 77

private lemma case78 : ∃ m : ℕ, 0 < m ∧ r m = 78 :=
  certify 8332 46 75 129 78

private lemma case79 : ∃ m : ℕ, 0 < m ∧ r m = 79 :=
  certify 8937 48 78 134 79

private lemma case80 : ∃ m : ℕ, 0 < m ∧ r m = 80 :=
  certify 7607 44 72 123 80

private lemma case81 : ∃ m : ℕ, 0 < m ∧ r m = 81 :=
  certify 8507 47 76 130 81

private lemma case82 : ∃ m : ℕ, 0 < m ∧ r m = 82 :=
  certify 10146 51 83 142 82

private lemma case83 : ∃ m : ℕ, 0 < m ∧ r m = 83 :=
  certify 9336 49 80 137 83

private lemma case84 : ∃ m : ℕ, 0 < m ∧ r m = 84 :=
  certify 9662 50 81 139 84

private lemma case85 : ∃ m : ℕ, 0 < m ∧ r m = 85 :=
  certify 11756 55 89 153 85

private lemma case86 : ∃ m : ℕ, 0 < m ∧ r m = 86 :=
  certify 9816 50 82 140 86

private lemma case87 : ∃ m : ℕ, 0 < m ∧ r m = 87 :=
  certify 10271 51 83 143 87

private lemma case88 : ∃ m : ℕ, 0 < m ∧ r m = 88 :=
  certify 11027 53 86 149 88

private lemma case89 : ∃ m : ℕ, 0 < m ∧ r m = 89 :=
  certify 9376 49 80 137 89

private lemma case90 : ∃ m : ℕ, 0 < m ∧ r m = 90 :=
  certify 10687 52 85 146 90

private lemma case91 : ∃ m : ℕ, 0 < m ∧ r m = 91 :=
  certify 13162 58 94 162 91

private lemma case92 : ∃ m : ℕ, 0 < m ∧ r m = 92 :=
  certify 13002 58 94 161 92

private lemma case93 : ∃ m : ℕ, 0 < m ∧ r m = 93 :=
  certify 11237 54 87 150 93

private lemma case94 : ∃ m : ℕ, 0 < m ∧ r m = 94 :=
  certify 10652 52 85 146 94

private lemma case95 : ∃ m : ℕ, 0 < m ∧ r m = 95 :=
  certify 10887 53 86 148 95

private lemma case96 : ∃ m : ℕ, 0 < m ∧ r m = 96 :=
  certify 14117 60 98 168 96

private lemma case97 : ∃ m : ℕ, 0 < m ∧ r m = 97 :=
  certify 12512 56 92 158 97

private lemma case98 : ∃ m : ℕ, 0 < m ∧ r m = 98 :=
  certify 14691 61 100 171 98

private lemma case99 : ∃ m : ℕ, 0 < m ∧ r m = 99 :=
  certify 13057 58 94 162 99

private lemma case100 : ∃ m : ℕ, 0 < m ∧ r m = 100 :=
  certify 11737 55 89 153 100

theorem OMA.solution : OMA.R_oeis_a254677_R1.H1 := by
  intro n hn hp
  interval_cases n
  exacts [case1, case2, case3, case4, case5, case6, case7, case8, case9, case10, case11, case12, case13, case14, case15, case16, case17, case18, case19, case20, case21, case22, case23, case24, case25, case26, case27, case28, case29, case30, case31, case32, case33, case34, case35, case36, case37, case38, case39, case40, case41, case42, case43, case44, case45, case46, case47, case48, case49, case50, case51, case52, case53, case54, case55, case56, case57, case58, case59, case60, case61, case62, case63, case64, case65, case66, case67, case68, case69, case70, case71, case72, case73, case74, case75, case76, case77, case78, case79, case80, case81, case82, case83, case84, case85, case86, case87, case88, case89, case90, case91, case92, case93, case94, case95, case96, case97, case98, case99, case100]
