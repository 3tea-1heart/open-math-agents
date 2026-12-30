import OMAReductions.R_oeis_a386482_R1_H1_R1_H1_R1
-- Credit: @Zac0dev

open OMA.S_oeis_a386482

namespace A386482H2

/- Bit k of used records whether k has already appeared. -/
def eligible (used p k : ℕ) : Bool :=
  decide (used.testBit k ≠ true ∧ 1 < Nat.gcd k p)

/- For a downward step only the gap above x matters. For an upward step
   every positive number below x must be ruled out, including the used p. -/
def checkStep (used p x : ℕ) : Bool :=
  let lo := if x < p then x + 1 else 1
  decide (0 < x ∧ x ≠ p) && eligible used p x &&
    (List.range' lo (max p x - lo)).all (fun k => !eligible used p k)

def checkChain (finalUsed last used p : ℕ) : List ℕ → Bool
  | [] => used == finalUsed && p == last
  | x :: xs => checkStep used p x && checkChain finalUsed last (used ||| 2 ^ x) x xs

def Records (used : ℕ) (L : List ℕ) : Prop :=
  ∀ k, used.testBit k = true ↔ k ∈ L

theorem Records.append {used : ℕ} {L : List ℕ} (h : Records used L) (x : ℕ) :
    Records (used ||| 2 ^ x) (L ++ [x]) := by
  intro k
  simp [Nat.testBit_two_pow, h k, eq_comm (a := x)]

theorem step_sound {used x : ℕ} {L : List ℕ} (h : Records used L)
    (step : checkStep used (L.getLastD 0) x = true) :
    OMA.S_oeis_a386482.next L = x := by
  let p := L.getLastD 0
  have good (k : ℕ) : eligible used p k = true ↔ k ∉ L ∧ 1 < Nat.gcd k p := by
    simp only [eligible, decide_eq_true_eq, Ne, h k]
  change checkStep used p x = true at step
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at step
  obtain ⟨⟨⟨hx, hne⟩, he⟩, gap⟩ := step
  have hxgood := (good x).mp he
  have ruleOut (k : ℕ) (hk : k ∉ L ∧ 1 < Nat.gcd k p)
      (hl : (if x < p then x + 1 else 1) ≤ k) (hu : k < max p x) : False := by
    have hg := gap k (List.mem_range'_1.mpr ⟨hl, by omega⟩)
    simp [(good k).mpr hk] at hg
  have mem (k : ℕ) : k ∈ below L ↔ k < p ∧ 0 < k ∧ k ∉ L ∧ 1 < Nat.gcd k p := by
    simp [below, p]
  unfold OMA.S_oeis_a386482.next
  by_cases hlt : x < p
  · have hmem := (mem x).mpr ⟨hlt, hx, hxgood⟩
    rw [if_pos (show (below L).Nonempty from ⟨x, hmem⟩)]
    apply le_antisymm _ (Finset.le_sup (f := id) hmem)
    refine Finset.sup_le fun k hk => ?_
    obtain ⟨hkp, _, hgood⟩ := (mem k).mp hk
    change k ≤ x
    by_contra! hgt
    exact ruleOut k hgood (by rw [if_pos hlt]; omega) (by omega)
  · have empty : ¬ (below L).Nonempty := by
      rintro ⟨k, hk⟩
      obtain ⟨hkp, hkpos, hgood⟩ := (mem k).mp hk
      exact ruleOut k hgood (by rw [if_neg hlt]; omega) (by omega)
    rw [if_neg empty]
    let S := {k : ℕ | p < k ∧ k ∉ L ∧ 1 < Nat.gcd k p}
    have hxS : x ∈ S := ⟨by omega, hxgood⟩
    change sInf S = x
    apply le_antisymm (Nat.sInf_le hxS)
    obtain ⟨hp, hs⟩ := Nat.sInf_mem (show S.Nonempty from ⟨x, hxS⟩)
    by_contra! hsmall
    exact ruleOut (sInf S) hs (by rw [if_neg hlt]; omega) (by omega)

theorem terms_length (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem a_next (n : ℕ) : a (n + 3) = OMA.S_oeis_a386482.next (terms n) := by
  change (terms (n + 2)).getD (n + 2) 0 = _
  rw [List.getD_eq_getElem?_getD, terms, List.getElem?_append_left (by
    rw [terms_length]; omega), terms, List.getElem?_append_right (by rw [terms_length])]
  simp [terms_length]

/- A checkpoint only needs the membership mask and the last term. -/
def Reached (used p : ℕ) : Prop :=
  ∃ n, Records used (terms n) ∧ (terms n).getLastD 0 = p

theorem chain_sound_used {xs : List ℕ} {used p finalUsed last : ℕ}
    (h : Reached used p) (hc : checkChain finalUsed last used p xs = true) :
    Reached finalUsed last := by
  induction xs generalizing used p with
  | nil =>
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact h
  | cons x xs ih =>
    obtain ⟨n, hn, rfl⟩ := h
    rw [checkChain, Bool.and_eq_true] at hc
    have ht : terms (n + 1) = terms n ++ [x] := by rw [terms, step_sound hn hc.1]
    refine ih ⟨n + 1, ?_, ?_⟩ hc.2
    · rw [ht]
      exact hn.append x
    · rw [ht, List.getLastD_concat]

theorem occurs {n k : ℕ} (hk : k ∈ terms n) : ∃ i : ℕ, 1 ≤ i ∧ a i = k := by
  induction n with
  | zero =>
    simp [terms] at hk
    rcases hk with rfl | rfl
    · exact ⟨1, le_rfl, rfl⟩
    · exact ⟨2, by decide, rfl⟩
  | succ n ih =>
    rw [terms, List.mem_append, List.mem_singleton] at hk
    exact hk.elim ih fun hx => ⟨n + 3, by omega, (a_next n).trans hx.symm⟩

theorem reached2 : Reached 6 2 := by
  have h0 : Records 0 [] := by intro i; simp
  exact ⟨0, (h0.append 1).append 2, rfl⟩

/- Check each block independently. The shorter blocks near term 675
   account for the many upward steps there. -/
def entries3to122 : List ℕ :=
  [4, 6, 3, 9, 12, 10, 8, 14, 7, 21, 18, 16, 20, 15, 5,
   25, 30, 28, 26, 24, 22, 11, 33, 27, 36, 34, 32, 38, 19, 57,
   54, 52, 50, 48, 46, 44, 42, 40, 35, 45, 39, 13, 65, 60, 58,
   56, 49, 63, 51, 17, 68, 66, 64, 62, 31, 93, 90, 88, 86, 84,
   82, 80, 78, 76, 74, 72, 70, 55, 75, 69, 23, 92, 94, 47, 141,
   138, 136, 134, 132, 130, 128, 126, 124, 122, 120, 118, 116, 114, 112, 110,
   108, 106, 104, 102, 100, 98, 96, 87, 81, 99, 77, 91, 105, 95, 85,
   115, 125, 135, 129, 123, 117, 111, 37, 148, 146, 144, 142, 140, 133, 119]

def used122 : ℕ :=
  0x1575f77dfdd75dfdf77d77d7dff5ffdffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached122 : Reached used122 119 := by
  apply chain_sound_used (xs := entries3to122) reached2
  decide +kernel

def entries123to202 : List ℕ :=
  [147, 150, 145, 29, 174, 172, 170, 168, 166, 164, 162, 160, 158, 156, 154,
   152, 171, 165, 159, 153, 177, 59, 236, 234, 232, 230, 228, 226, 224, 222,
   220, 218, 216, 214, 212, 210, 208, 206, 204, 202, 200, 198, 196, 194, 192,
   190, 188, 186, 184, 182, 180, 178, 176, 143, 121, 187, 209, 231, 225, 219,
   213, 207, 201, 195, 189, 183, 61, 244, 242, 240, 238, 221, 169, 247, 260,
   258, 256, 254, 252, 250]

def used202 : ℕ :=
  0x15549555d77d77d75d7dd75f75d75ff5f77ffdd75dfdf77d77ffdff5fffffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached202 : Reached used202 250 := by
  apply chain_sound_used (xs := entries123to202) reached122
  decide +kernel

def entries203to322 : List ℕ :=
  [248, 246, 243, 237, 79, 316, 314, 312, 310, 308, 306, 304, 302, 300, 298,
   296, 294, 292, 290, 288, 286, 284, 282, 280, 278, 276, 274, 272, 270, 268,
   266, 264, 262, 131, 393, 390, 388, 386, 384, 382, 380, 378, 376, 374, 372,
   370, 368, 366, 364, 362, 360, 358, 356, 354, 352, 350, 348, 346, 344, 342,
   340, 338, 336, 334, 332, 330, 328, 326, 324, 322, 320, 318, 315, 309, 303,
   297, 291, 285, 279, 273, 267, 261, 255, 249, 83, 415, 410, 408, 406, 404,
   402, 400, 398, 396, 394, 392, 385, 375, 369, 363, 357, 351, 345, 339, 333,
   327, 321, 107, 428, 426, 424, 422, 420, 418, 416, 414, 412, 103, 515, 510]

def used322 : ℕ :=
  0x8400000000000000000001555d555575755d75d75d75d75d75d75d75d75d75d75d7dd75d77d77d75d7dd75f75d75ff5ff7ffddfddfdfffd77ffdff5fffffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached322 : Reached used322 510 := by
  apply chain_sound_used (xs := entries203to322) reached202
  decide +kernel

def entries323to442 : List ℕ :=
  [508, 506, 504, 502, 500, 498, 496, 494, 492, 490, 488, 486, 484, 482, 480,
   478, 476, 474, 472, 470, 468, 466, 464, 462, 460, 458, 456, 454, 452, 450,
   448, 446, 444, 442, 440, 438, 436, 434, 432, 430, 425, 405, 399, 387, 381,
   127, 635, 630, 628, 626, 624, 622, 620, 618, 616, 614, 612, 610, 608, 606,
   604, 602, 600, 598, 596, 594, 592, 590, 588, 586, 584, 582, 580, 578, 576,
   574, 572, 570, 568, 566, 564, 562, 560, 558, 556, 554, 552, 550, 548, 546,
   544, 542, 540, 538, 536, 534, 532, 530, 528, 526, 524, 522, 520, 518, 516,
   514, 512, 632, 553, 539, 525, 519, 513, 507, 501, 495, 489, 483, 477, 471]

def used442 : ℕ :=
  0x955555555555555555557555d5575df5d75d75d75d5555555555755d575d75f75d75d75d75d75d75d75d75d75d75d75d7dd75d77d77d75d7dd75f75d75ff5fffffddfddfdfffd77ffdff5fffffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached442 : Reached used442 471 := by
  apply chain_sound_used (xs := entries323to442) reached322
  decide +kernel

def entries443to542 : List ℕ :=
  [465, 459, 453, 447, 441, 435, 429, 423, 417, 411, 137, 685, 680, 678, 676,
   674, 672, 670, 668, 666, 664, 662, 660, 658, 656, 654, 652, 650, 648, 646,
   644, 642, 640, 638, 636, 634, 317, 951, 948, 946, 944, 942, 940, 938, 936,
   934, 932, 930, 928, 926, 924, 922, 920, 918, 916, 914, 912, 910, 908, 906,
   904, 902, 900, 898, 896, 894, 892, 890, 888, 886, 884, 882, 880, 878, 876,
   874, 872, 870, 868, 866, 864, 862, 860, 858, 856, 854, 852, 850, 848, 846,
   844, 842, 840, 838, 836, 834, 832, 830, 828, 826]

def used542 : ℕ :=
  0x9555555555555555555555555555555400000000000000000000000000000000002155555555555d55555555555555555557555d5575df5d75d75d75d75d75d75d77d7dd75d75f75d75d75d75d75d77d75d75d75d75d75d7dd75d77d77d75d7dd75f75d75ff7fffffddfddfdfffd77ffdff5fffffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached542 : Reached used542 826 := by
  apply chain_sound_used (xs := entries443to542) reached442
  decide +kernel

def entries543to647 : List ℕ :=
  [824, 822, 820, 818, 816, 814, 812, 810, 808, 806, 804, 802, 800, 798, 796,
   794, 792, 790, 788, 786, 784, 782, 780, 778, 776, 774, 772, 770, 768, 766,
   764, 762, 760, 758, 756, 754, 752, 750, 748, 746, 744, 742, 740, 738, 736,
   734, 732, 730, 728, 726, 724, 722, 720, 718, 716, 714, 712, 710, 708, 706,
   704, 702, 700, 698, 696, 694, 692, 690, 688, 686, 684, 682, 671, 649, 627,
   621, 615, 609, 603, 597, 591, 585, 579, 573, 567, 561, 555, 549, 543, 537,
   531, 413, 371, 343, 329, 301, 287, 259, 245, 235, 215, 205, 185, 175, 161]

def used647 : ℕ :=
  0x9555555555555555555555555555555555555555555555555555555555555555557555d55557555d5d75d75d75d75d75d75f75df5d75df5d75d75d75d75d75d75d77d7fd75d75f75df5d75d7dd77d77d75f75df5d75d7dd7fd7dd77df7f75d7fd7df77d75ff7fffffddfddfdfffd77ffdff5fffffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached647 : Reached used647 161 := by
  apply chain_sound_used (xs := entries543to647) reached542
  decide +kernel

def entries648to675 : List ℕ :=
  [203, 217, 155, 265, 53, 583, 517, 473, 451, 407, 341, 319, 275, 253, 299,
   325, 305, 295, 335, 67, 469, 455, 445, 395, 365, 355, 71, 497]

def used675 : ℕ :=
  0x9555555555555555555555555555555555555555555555555555555555555555557555d55557555d5d75d75d75d7dd75d75f75df5d75ff5d77d75d77f75dfdf75d77d7fdf5df5f75df7d7dd7fdf7f7fd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff7fffffddfddfdfffdfffffff5fffffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached675 : Reached used675 497 := by
  apply chain_sound_used (xs := entries648to675) reached647
  decide +kernel

def entries676to703 : List ℕ :=
  [427, 511, 73, 657, 651, 645, 639, 633, 211, 1055, 1050, 1048, 1046, 1044, 1042,
   1040, 1038, 1036, 1034, 1032, 1030, 1028, 1026, 1024, 1022, 1020, 1018, 1016]

def used703 : ℕ :=
  0x855555555500000000000000009555555555555555555555555555555555555555555555555555555555555555557555d5575f75df5d75d75d75d7dd75d75f75df5d75ffdd77d75d77f75dfdf75d7fd7fdf5df5f75df7d7dd7fdf7f7fd77ffddf5df5f7df7fd7dd77fffff5d7fd7df77df5ff7fffffddfddfdfffffffffff5fffffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached703 : Reached used703 1016 := by
  apply chain_sound_used (xs := entries676to703) reached675
  decide +kernel

def entries704to803 : List ℕ :=
  [1014, 1012, 1010, 1008, 1006, 1004, 1002, 1000, 998, 996, 994, 992, 990, 988, 986,
   984, 982, 980, 978, 976, 974, 972, 970, 968, 966, 964, 962, 960, 958, 956,
   954, 952, 950, 945, 939, 933, 927, 921, 915, 909, 903, 897, 891, 885, 879,
   873, 867, 861, 855, 849, 843, 837, 831, 825, 819, 813, 807, 801, 795, 789,
   783, 777, 771, 765, 759, 753, 747, 741, 735, 729, 723, 717, 711, 705, 699,
   693, 687, 681, 675, 669, 663, 637, 623, 595, 581, 665, 655, 625, 605, 575,
   565, 545, 535, 505, 485, 475, 437, 391, 323, 289]

def finalUsed : ℕ :=
  0x85555555555555555555555555d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75d75f75df7d7df75ff5ff5d77d7dd7fdf5f75f77dfdd75ffdf77d77d7ff75dfdf77d7fd7fdf5dfdf75df7d7dd7fdf7fffd77ffdff5df5f7df7fd7dd77fffff5d7fd7df77df5ff7fffffddfddfdfffffffffff5fffffffffe

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem reached803 : Reached finalUsed 289 := by
  apply chain_sound_used (xs := entries704to803) reached703
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem covers : ∀ k : Fin 301, 150 < k.val → k.val % 2 = 1 → ¬ k.val.Prime →
    finalUsed.testBit k.val = true := by
  decide +kernel

end A386482H2

open A386482H2

theorem OMA.solution : OMA.R_oeis_a386482_R1_H1_R1_H1_R1.H2 := by
  intro k hlo hhi hodd _ hcomp
  obtain ⟨n, hn, _⟩ := reached803
  exact occurs ((hn k).mp (covers ⟨k, by omega⟩ hlo (Nat.odd_iff.mp hodd) hcomp))
