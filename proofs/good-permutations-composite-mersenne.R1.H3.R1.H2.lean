import OMAReductions.R_good_permutations_composite_mersenne_R1_H3_R1

open OMA.R_good_permutations_composite_mersenne_R1_H3_R1

namespace GoodPermH2

private def t8 (b0 b1 b2 b3 : Bool) (r : ℕ) : ℕ :=
  match r with
  | 1 => if b0 then 8 - (if b1 then 5 else 1) else (if b1 then 5 else 1)
  | 2 => if b2 then 6 else 2
  | 3 => if b0 then 8 - (if b3 then 7 else 3) else (if b3 then 7 else 3)
  | 4 => 4
  | 5 => if b0 then 8 - (if b1 then 1 else 5) else (if b1 then 1 else 5)
  | 6 => if b2 then 2 else 6
  | 7 => if b0 then 8 - (if b3 then 3 else 7) else (if b3 then 3 else 7)
  | _ => 0

private def val (tr : ℕ) (x : Bool) : ℕ := if x then tr + 8 else tr
private def valHi (tr : ℕ) (x : Bool) : ℕ := if x then tr else tr + 8

private def lookup15 (a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 : ℕ) (i : ℕ) : ℕ :=
  match i with
  | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => 8 | 9 => a9 | 10 => a10
  | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14 | 15 => a15 | _ => 0

private def noBadBlock (a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15 : ℕ) : Bool :=
  let f := lookup15 a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15
  (List.range 13).all fun s0 =>
    let s := s0 + 2
    (List.range (14 - s)).all fun d0 =>
      let e := s + 1 + d0
      let len := e - s + 1
      let sum := ((List.range len).map fun k => f (s + k)).sum
      sum % len != 0

private def isAllowed (b0 b1 b2 b3 x1 x2 x3 x4 x5 x6 x7 : Bool) : Bool :=
  (!b0 && !b1 && b2 && b3 && !x1 && x2 && x3 && x4 && x5 && x6 && x7) ||
  (!b0 && b1 && b2 && !b3 && x1 && x2 && x3 && x4 && x5 && x6 && !x7) ||
  (b0 && !b1 && !b2 && b3 && x1 && !x2 && !x3 && !x4 && !x5 && !x6 && !x7) ||
  (b0 && b1 && !b2 && !b3 && !x1 && !x2 && !x3 && !x4 && !x5 && !x6 && x7)

private def checkBits (b0 b1 b2 b3 : Bool) : Bool :=
  let t1 := t8 b0 b1 b2 b3 1
  let t2 := t8 b0 b1 b2 b3 2
  let t3 := t8 b0 b1 b2 b3 3
  let t4 := t8 b0 b1 b2 b3 4
  let t5 := t8 b0 b1 b2 b3 5
  let t6 := t8 b0 b1 b2 b3 6
  let t7 := t8 b0 b1 b2 b3 7
  [false, true].all fun x2 =>
    let a2 := val t2 x2; let a10 := valHi t2 x2
    [false, true].all fun x3 =>
      let a3 := val t3 x3; let a11 := valHi t3 x3
      [false, true].all fun x4 =>
        let a4 := val t4 x4; let a12 := valHi t4 x4
        if (a2 + a3 + a4) % 3 == 0 || (a10 + a11 + a12) % 3 == 0 then true else
        [false, true].all fun x5 =>
          let a5 := val t5 x5; let a13 := valHi t5 x5
          if (a3 + a4 + a5) % 3 == 0 || (a11 + a12 + a13) % 3 == 0 then true else
          [false, true].all fun x6 =>
            let a6 := val t6 x6; let a14 := valHi t6 x6
            if (a4 + a5 + a6) % 3 == 0 || (a12 + a13 + a14) % 3 == 0 then true else
            [false, true].all fun x7 =>
              let a7 := val t7 x7; let a15 := valHi t7 x7
              if (a5 + a6 + a7) % 3 == 0 || (a6 + a7 + 8) % 3 == 0 then true else
              [false, true].all fun x1 =>
                let a1 := val t1 x1; let a9 := valHi t1 x1
                if (a7 + 8 + a9) % 3 == 0 || (8 + a9 + a10) % 3 == 0 || (a9 + a10 + a11) % 3 == 0
                then true else
                if noBadBlock a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12 a13 a14 a15
                then isAllowed b0 b1 b2 b3 x1 x2 x3 x4 x5 x6 x7
                else true

private def checkAll : Bool :=
  [false, true].all fun b0 =>
  [false, true].all fun b1 =>
  [false, true].all fun b2 =>
  [false, true].all fun b3 =>
    checkBits b0 b1 b2 b3

private theorem checkAll_true : checkAll = true := by decide

private theorem list_range_map_sum_eq_Icc (f : ℕ → ℕ) (s len : ℕ) (hlen : 0 < len) :
    ((List.range len).map fun k => f (s + k)).sum = ∑ i ∈ Finset.Icc s (s + len - 1), f i := by
  induction len with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp [List.range_succ]
    | succ m =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih (by omega)]
      have h1 : s + (m + 1) - 1 = s + m := by omega
      have h2 : s + (m + 1 + 1) - 1 = s + m + 1 := by omega
      rw [h1, h2, sum_Icc_last f (by omega), Nat.add_assoc]

private theorem all_bool_elim {p : Bool → Bool} (h : [false, true].all p = true) (b : Bool) :
    p b = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem check_implies_allowed (b0 b1 b2 b3 x1 x2 x3 x4 x5 x6 x7 : Bool)
    (hnb : noBadBlock
      (val (t8 b0 b1 b2 b3 1) x1) (val (t8 b0 b1 b2 b3 2) x2)
      (val (t8 b0 b1 b2 b3 3) x3) (val (t8 b0 b1 b2 b3 4) x4)
      (val (t8 b0 b1 b2 b3 5) x5) (val (t8 b0 b1 b2 b3 6) x6)
      (val (t8 b0 b1 b2 b3 7) x7)
      (valHi (t8 b0 b1 b2 b3 1) x1) (valHi (t8 b0 b1 b2 b3 2) x2)
      (valHi (t8 b0 b1 b2 b3 3) x3) (valHi (t8 b0 b1 b2 b3 4) x4)
      (valHi (t8 b0 b1 b2 b3 5) x5) (valHi (t8 b0 b1 b2 b3 6) x6)
      (valHi (t8 b0 b1 b2 b3 7) x7) = true) :
    isAllowed b0 b1 b2 b3 x1 x2 x3 x4 x5 x6 x7 = true := by
  have hnb3 : ∀ s0 : ℕ, s0 < 11 →
      (lookup15
        (val (t8 b0 b1 b2 b3 1) x1) (val (t8 b0 b1 b2 b3 2) x2)
        (val (t8 b0 b1 b2 b3 3) x3) (val (t8 b0 b1 b2 b3 4) x4)
        (val (t8 b0 b1 b2 b3 5) x5) (val (t8 b0 b1 b2 b3 6) x6)
        (val (t8 b0 b1 b2 b3 7) x7)
        (valHi (t8 b0 b1 b2 b3 1) x1) (valHi (t8 b0 b1 b2 b3 2) x2)
        (valHi (t8 b0 b1 b2 b3 3) x3) (valHi (t8 b0 b1 b2 b3 4) x4)
        (valHi (t8 b0 b1 b2 b3 5) x5) (valHi (t8 b0 b1 b2 b3 6) x6)
        (valHi (t8 b0 b1 b2 b3 7) x7) (s0 + 2) +
       lookup15
        (val (t8 b0 b1 b2 b3 1) x1) (val (t8 b0 b1 b2 b3 2) x2)
        (val (t8 b0 b1 b2 b3 3) x3) (val (t8 b0 b1 b2 b3 4) x4)
        (val (t8 b0 b1 b2 b3 5) x5) (val (t8 b0 b1 b2 b3 6) x6)
        (val (t8 b0 b1 b2 b3 7) x7)
        (valHi (t8 b0 b1 b2 b3 1) x1) (valHi (t8 b0 b1 b2 b3 2) x2)
        (valHi (t8 b0 b1 b2 b3 3) x3) (valHi (t8 b0 b1 b2 b3 4) x4)
        (valHi (t8 b0 b1 b2 b3 5) x5) (valHi (t8 b0 b1 b2 b3 6) x6)
        (valHi (t8 b0 b1 b2 b3 7) x7) (s0 + 3) +
       lookup15
        (val (t8 b0 b1 b2 b3 1) x1) (val (t8 b0 b1 b2 b3 2) x2)
        (val (t8 b0 b1 b2 b3 3) x3) (val (t8 b0 b1 b2 b3 4) x4)
        (val (t8 b0 b1 b2 b3 5) x5) (val (t8 b0 b1 b2 b3 6) x6)
        (val (t8 b0 b1 b2 b3 7) x7)
        (valHi (t8 b0 b1 b2 b3 1) x1) (valHi (t8 b0 b1 b2 b3 2) x2)
        (valHi (t8 b0 b1 b2 b3 3) x3) (valHi (t8 b0 b1 b2 b3 4) x4)
        (valHi (t8 b0 b1 b2 b3 5) x5) (valHi (t8 b0 b1 b2 b3 6) x6)
        (valHi (t8 b0 b1 b2 b3 7) x7) (s0 + 4)) % 3 ≠ 0 := by
    intro s0 hs0
    unfold noBadBlock at hnb
    rw [List.all_eq_true] at hnb
    have h1 := hnb s0 (by simp [List.mem_range]; omega)
    rw [List.all_eq_true] at h1
    have h2 := h1 1 (by simp [List.mem_range]; omega)
    have hlen : (s0 + 2 + 1 + 1) - (s0 + 2) + 1 = 3 := by omega
    dsimp only at h2
    rw [hlen] at h2
    have hr3 : List.range 3 = [0, 1, 2] := by decide
    rw [hr3] at h2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      bne_iff_ne, ne_eq] at h2
    have e2 : s0 + 2 + 0 = s0 + 2 := by omega
    have e3 : s0 + 2 + 1 = s0 + 3 := by omega
    have e4 : s0 + 2 + 2 = s0 + 4 := by omega
    rw [e2, e3, e4] at h2
    simpa [Nat.add_assoc] using h2
  have g0 := hnb3 0 (by omega)
  have g1 := hnb3 1 (by omega)
  have g2 := hnb3 2 (by omega)
  have g3 := hnb3 3 (by omega)
  have g4 := hnb3 4 (by omega)
  have g5 := hnb3 5 (by omega)
  have g6 := hnb3 6 (by omega)
  have g7 := hnb3 7 (by omega)
  have g8 := hnb3 8 (by omega)
  have g9 := hnb3 9 (by omega)
  have g10 := hnb3 10 (by omega)
  dsimp only [lookup15] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  have hc := all_bool_elim (all_bool_elim (all_bool_elim (all_bool_elim checkAll_true b0) b1) b2) b3
  unfold checkBits at hc
  have hc2 := all_bool_elim hc x2
  have hc3 := all_bool_elim hc2 x3
  have hc4 := all_bool_elim hc3 x4
  have hg4 : ((val (t8 b0 b1 b2 b3 2) x2 + val (t8 b0 b1 b2 b3 3) x3 + val (t8 b0 b1 b2 b3 4) x4) % 3 == 0 ||
      (valHi (t8 b0 b1 b2 b3 2) x2 + valHi (t8 b0 b1 b2 b3 3) x3 + valHi (t8 b0 b1 b2 b3 4) x4) % 3 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨g0, g8⟩
  simp only [hg4, Bool.false_eq_true, ↓reduceIte] at hc4
  have hc5 := all_bool_elim hc4 x5
  have hg5 : ((val (t8 b0 b1 b2 b3 3) x3 + val (t8 b0 b1 b2 b3 4) x4 + val (t8 b0 b1 b2 b3 5) x5) % 3 == 0 ||
      (valHi (t8 b0 b1 b2 b3 3) x3 + valHi (t8 b0 b1 b2 b3 4) x4 + valHi (t8 b0 b1 b2 b3 5) x5) % 3 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨g1, g9⟩
  simp only [hg5, Bool.false_eq_true, ↓reduceIte] at hc5
  have hc6 := all_bool_elim hc5 x6
  have hg6 : ((val (t8 b0 b1 b2 b3 4) x4 + val (t8 b0 b1 b2 b3 5) x5 + val (t8 b0 b1 b2 b3 6) x6) % 3 == 0 ||
      (valHi (t8 b0 b1 b2 b3 4) x4 + valHi (t8 b0 b1 b2 b3 5) x5 + valHi (t8 b0 b1 b2 b3 6) x6) % 3 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨g2, g10⟩
  simp only [hg6, Bool.false_eq_true, ↓reduceIte] at hc6
  have hc7 := all_bool_elim hc6 x7
  have hg7 : ((val (t8 b0 b1 b2 b3 5) x5 + val (t8 b0 b1 b2 b3 6) x6 + val (t8 b0 b1 b2 b3 7) x7) % 3 == 0 ||
      (val (t8 b0 b1 b2 b3 6) x6 + val (t8 b0 b1 b2 b3 7) x7 + 8) % 3 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨g3, g4⟩
  simp only [hg7, Bool.false_eq_true, ↓reduceIte] at hc7
  have hc1 := all_bool_elim hc7 x1
  have hg1 : ((val (t8 b0 b1 b2 b3 7) x7 + 8 + valHi (t8 b0 b1 b2 b3 1) x1) % 3 == 0 ||
      (8 + valHi (t8 b0 b1 b2 b3 1) x1 + valHi (t8 b0 b1 b2 b3 2) x2) % 3 == 0 ||
      (valHi (t8 b0 b1 b2 b3 1) x1 + valHi (t8 b0 b1 b2 b3 2) x2 + valHi (t8 b0 b1 b2 b3 3) x3) % 3 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨g5, g6⟩, g7⟩
  simp only [hg1, Bool.false_eq_true, ↓reduceIte, hnb] at hc1
  exact hc1

private theorem pair_choice {x y r : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ 15) (hy1 : 1 ≤ y) (hy2 : y ≤ 15)
    (hne : x ≠ y) (hxm : x % 8 = r) (hym : y % 8 = r) :
    ∃ b : Bool, x = val r b ∧ y = valHi r b := by
  by_cases h : x = r
  · exact ⟨false, h, by simp [valHi]; omega⟩
  · exact ⟨true, by simp [val]; omega, by simp [valHi]; omega⟩

private theorem card_image_le_of_maps (a : ℕ → ℕ) (S T : Finset ℕ)
    (hinj : ∀ s ∈ S, ∀ t ∈ S, a s = a t → s = t)
    (hmap : ∀ s ∈ S, a s ∈ T) :
    S.card ≤ T.card := by
  have h1 : (S.image a).card = S.card := Finset.card_image_of_injOn hinj
  rw [← h1]
  exact Finset.card_le_card (Finset.image_subset_iff.mpr hmap)

end GoodPermH2

theorem OMA.solution : OMA.R_good_permutations_composite_mersenne_R1_H3_R1.H2 := by
  intro a hbij hiso hblk
  have hlo : ∀ t, 1 ≤ t → t ≤ 15 → 1 ≤ a t ∧ a t ≤ 15 := fun t h1 h2 =>
    Set.mem_Icc.mp (hbij.mapsTo (Set.mem_Icc.mpr ⟨h1, h2⟩))
  have hinj : ∀ s t, 1 ≤ s → s ≤ 15 → 1 ≤ t → t ≤ 15 → a s = a t → s = t :=
    fun s t hs1 hs2 ht1 ht2 heq =>
      hbij.injOn (Set.mem_Icc.mpr ⟨hs1, hs2⟩) (Set.mem_Icc.mpr ⟨ht1, ht2⟩) heq
  have hm2 : ∀ s t, 1 ≤ s → s ≤ 15 → 1 ≤ t → t ≤ 15 → s % 2 = t % 2 → a s % 2 = a t % 2 :=
    fun s t hs1 hs2 ht1 ht2 h => hiso 1 (by omega) (by omega) s t hs1 hs2 ht1 ht2 h
  have hm4 : ∀ s t, 1 ≤ s → s ≤ 15 → 1 ≤ t → t ≤ 15 → s % 4 = t % 4 → a s % 4 = a t % 4 :=
    fun s t hs1 hs2 ht1 ht2 h => hiso 2 (by omega) (by omega) s t hs1 hs2 ht1 ht2 h
  have hm8 : ∀ s t, 1 ≤ s → s ≤ 15 → 1 ≤ t → t ≤ 15 → s % 8 = t % 8 → a s % 8 = a t % 8 :=
    fun s t hs1 hs2 ht1 ht2 h => hiso 3 (by omega) (by omega) s t hs1 hs2 ht1 ht2 h
  -- Step 1: mod 2 is preserved
  have ha1_m2 : a 1 % 2 = 1 := by
    by_contra h
    have h0 : a 1 % 2 = 0 := by omega
    have hle := GoodPermH2.card_image_le_of_maps a
      ({1, 3, 5, 7, 9, 11, 13, 15} : Finset ℕ) ({2, 4, 6, 8, 10, 12, 14} : Finset ℕ)
      (fun s hs t ht heq => hinj s t (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        (by fin_cases ht <;> omega) (by fin_cases ht <;> omega) heq)
      (fun s hs => by
        have hb := hlo s (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        have hm := hm2 s 1 (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
          (by omega) (by omega) (by fin_cases hs <;> omega)
        rw [h0] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
    norm_num at hle
  have ha2_m2 : a 2 % 2 = 0 := by
    by_contra h
    have h1 : a 2 % 2 = 1 := by omega
    have hle := GoodPermH2.card_image_le_of_maps a
      ({1, 2, 3, 5, 7, 9, 11, 13, 15} : Finset ℕ) ({1, 3, 5, 7, 9, 11, 13, 15} : Finset ℕ)
      (fun s hs t ht heq => hinj s t (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        (by fin_cases ht <;> omega) (by fin_cases ht <;> omega) heq)
      (fun s hs => by
        have hb := hlo s (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        have hsm : a s % 2 = 1 := by
          fin_cases hs
          · exact ha1_m2
          · exact h1
          · exact (hm2 3 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha1_m2
          · exact (hm2 5 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha1_m2
          · exact (hm2 7 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha1_m2
          · exact (hm2 9 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha1_m2
          · exact (hm2 11 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha1_m2
          · exact (hm2 13 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha1_m2
          · exact (hm2 15 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha1_m2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
    norm_num at hle
  -- Step 2: mod 4 for evens is fixed, and for odds is a single swap bit b0
  have ha2_m4 : a 2 % 4 = 2 := by
    by_contra h
    have h0 : a 2 % 4 = 0 := by omega
    have hle := GoodPermH2.card_image_le_of_maps a
      ({2, 6, 10, 14} : Finset ℕ) ({4, 8, 12} : Finset ℕ)
      (fun s hs t ht heq => hinj s t (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        (by fin_cases ht <;> omega) (by fin_cases ht <;> omega) heq)
      (fun s hs => by
        have hb := hlo s (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        have hm := hm4 s 2 (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
          (by omega) (by omega) (by fin_cases hs <;> omega)
        rw [h0] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
    norm_num at hle
  have ha4_m4 : a 4 % 4 = 0 := by
    have hev : a 4 % 2 = 0 :=
      (hm2 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha2_m2
    by_contra h
    have h2 : a 4 % 4 = 2 := by omega
    have hle := GoodPermH2.card_image_le_of_maps a
      ({2, 4, 6, 8, 10, 12, 14} : Finset ℕ) ({2, 6, 10, 14} : Finset ℕ)
      (fun s hs t ht heq => hinj s t (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        (by fin_cases ht <;> omega) (by fin_cases ht <;> omega) heq)
      (fun s hs => by
        have hb := hlo s (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        have hsm : a s % 4 = 2 := by
          fin_cases hs
          · exact ha2_m4
          · exact h2
          · exact (hm4 6 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha2_m4
          · exact (hm4 8 4 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h2
          · exact (hm4 10 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha2_m4
          · exact (hm4 12 4 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h2
          · exact (hm4 14 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha2_m4
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
    norm_num at hle
  have ha3_m4_ne : a 3 % 4 ≠ a 1 % 4 := by
    intro heq
    have hle := GoodPermH2.card_image_le_of_maps a
      ({1, 3, 5, 7, 9, 11, 13, 15} : Finset ℕ)
      (if a 1 % 4 = 1 then ({1, 5, 9, 13} : Finset ℕ) else {3, 7, 11, 15})
      (fun s hs t ht h => hinj s t (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        (by fin_cases ht <;> omega) (by fin_cases ht <;> omega) h)
      (fun s hs => by
        have hb := hlo s (by fin_cases hs <;> omega) (by fin_cases hs <;> omega)
        have hsm : a s % 4 = a 1 % 4 := by
          fin_cases hs
          · rfl
          · exact heq
          · exact hm4 5 1 (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact (hm4 7 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans heq
          · exact hm4 9 1 (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact (hm4 11 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans heq
          · exact hm4 13 1 (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact (hm4 15 3 (by omega) (by omega) (by omega) (by omega) (by omega)).trans heq
        split_ifs with h1 <;> (simp only [Finset.mem_insert, Finset.mem_singleton]; omega))
    split_ifs at hle <;> norm_num at hle
  -- Step 3: a 8 = 8, a 4 % 8 = 4
  have ha4_m8 : a 4 % 8 = 4 := by
    have h4 := hlo 4 (by omega) (by omega)
    have h12 := hlo 12 (by omega) (by omega)
    have h12m := hm8 12 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hne : a 4 ≠ a 12 := fun h => by
      have := hinj 4 12 (by omega) (by omega) (by omega) (by omega) h; omega
    omega
  have ha8 : a 8 = 8 := by
    have h8 := hlo 8 (by omega) (by omega)
    have h8m4 : a 8 % 4 = 0 :=
      (hm4 8 4 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha4_m4
    have h4 := hlo 4 (by omega) (by omega)
    have h12 := hlo 12 (by omega) (by omega)
    have h12m := hm8 12 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hne1 : a 4 ≠ a 12 := fun h => by
      have := hinj 4 12 (by omega) (by omega) (by omega) (by omega) h; omega
    have hne2 : a 8 ≠ a 4 := fun h => by
      have := hinj 8 4 (by omega) (by omega) (by omega) (by omega) h; omega
    have hne3 : a 8 ≠ a 12 := fun h => by
      have := hinj 8 12 (by omega) (by omega) (by omega) (by omega) h; omega
    omega
  -- Helper for size-4 class mod 4 splitting into 2 distinct mod-8 classes
  have split4 : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → a (r + 4) % 8 ≠ a r % 8 := by
    intro r hr1 hr2 heq
    have hrm := hm8 (r + 8) r (by omega) (by omega) (by omega) (by omega) (by omega)
    have hrm' := (hm8 (r + 12) (r + 4) (by omega) (by omega) (by omega) (by omega) (by omega)).trans heq
    have hb0 := hlo r (by omega) (by omega)
    have hb1 := hlo (r + 4) (by omega) (by omega)
    have hb2 := hlo (r + 8) (by omega) (by omega)
    have hb3 := hlo (r + 12) (by omega) (by omega)
    have hne : ∀ u v, 1 ≤ u → u ≤ 15 → 1 ≤ v → v ≤ 15 → u ≠ v → a u ≠ a v :=
      fun u v hu1 hu2 hv1 hv2 hne h => hne (hinj u v hu1 hu2 hv1 hv2 h)
    have h01 := hne r (r + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h02 := hne r (r + 8) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h03 := hne r (r + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h12 := hne (r + 4) (r + 8) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h13 := hne (r + 4) (r + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h23 := hne (r + 8) (r + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  -- Extract the 4 booleans (b0, b1, b2, b3)
  have h1m4 : a 1 % 4 = 1 ∨ a 1 % 4 = 3 := by omega
  have h3m2 : a 3 % 2 = 1 :=
    (hm2 3 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha1_m2
  have h5m4 : a 5 % 4 = a 1 % 4 := hm4 5 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h6m4 : a 6 % 4 = 2 :=
    (hm4 6 2 (by omega) (by omega) (by omega) (by omega) (by omega)).trans ha2_m4
  have h7m4 : a 7 % 4 = a 3 % 4 := hm4 7 3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs1 : a 5 % 8 ≠ a 1 % 8 := split4 1 (by omega) (by omega)
  have hs2 : a 6 % 8 ≠ a 2 % 8 := split4 2 (by omega) (by omega)
  have hs3 : a 7 % 8 ≠ a 3 % 8 := split4 3 (by omega) (by omega)
  have hb0_ex : ∃ b0 : Bool,
      a 1 % 4 = (if b0 then 3 else 1) ∧ a 3 % 4 = (if b0 then 1 else 3) := by
    rcases h1m4 with h | h
    · exact ⟨false, h, by simp; omega⟩
    · exact ⟨true, h, by simp; omega⟩
  obtain ⟨b0, hb0_1, hb0_3⟩ := hb0_ex
  have hb1_ex : ∃ b1 : Bool,
      a 1 % 8 = GoodPermH2.t8 b0 b1 false false 1 ∧
      a 5 % 8 = GoodPermH2.t8 b0 b1 false false 5 := by
    cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb0_1
      by_cases h : a 1 % 8 = 1
      · exact ⟨false, by simp [GoodPermH2.t8, h], by simp [GoodPermH2.t8]; omega⟩
      · exact ⟨true, by simp [GoodPermH2.t8]; omega, by simp [GoodPermH2.t8]; omega⟩
    · simp only [↓reduceIte] at hb0_1
      by_cases h : a 1 % 8 = 7
      · exact ⟨false, by simp [GoodPermH2.t8, h], by simp [GoodPermH2.t8]; omega⟩
      · exact ⟨true, by simp [GoodPermH2.t8]; omega, by simp [GoodPermH2.t8]; omega⟩
  obtain ⟨b1, hb1_1, hb1_5⟩ := hb1_ex
  have hb2_ex : ∃ b2 : Bool,
      a 2 % 8 = GoodPermH2.t8 b0 b1 b2 false 2 ∧
      a 6 % 8 = GoodPermH2.t8 b0 b1 b2 false 6 := by
    by_cases h : a 2 % 8 = 2
    · exact ⟨false, by simp [GoodPermH2.t8, h], by simp [GoodPermH2.t8]; omega⟩
    · exact ⟨true, by simp [GoodPermH2.t8]; omega, by simp [GoodPermH2.t8]; omega⟩
  obtain ⟨b2, hb2_2, hb2_6⟩ := hb2_ex
  have hb3_ex : ∃ b3 : Bool,
      a 3 % 8 = GoodPermH2.t8 b0 b1 b2 b3 3 ∧
      a 7 % 8 = GoodPermH2.t8 b0 b1 b2 b3 7 := by
    cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb0_3
      by_cases h : a 3 % 8 = 3
      · exact ⟨false, by simp [GoodPermH2.t8, h], by simp [GoodPermH2.t8]; omega⟩
      · exact ⟨true, by simp [GoodPermH2.t8]; omega, by simp [GoodPermH2.t8]; omega⟩
    · simp only [↓reduceIte] at hb0_3
      by_cases h : a 3 % 8 = 5
      · exact ⟨false, by simp [GoodPermH2.t8, h], by simp [GoodPermH2.t8]; omega⟩
      · exact ⟨true, by simp [GoodPermH2.t8]; omega, by simp [GoodPermH2.t8]; omega⟩
  obtain ⟨b3, hb3_3, hb3_7⟩ := hb3_ex
  -- Align t8 references
  have ht1 : a 1 % 8 = GoodPermH2.t8 b0 b1 b2 b3 1 := hb1_1
  have ht2 : a 2 % 8 = GoodPermH2.t8 b0 b1 b2 b3 2 := hb2_2
  have ht3 : a 3 % 8 = GoodPermH2.t8 b0 b1 b2 b3 3 := hb3_3
  have ht4 : a 4 % 8 = GoodPermH2.t8 b0 b1 b2 b3 4 := ha4_m8
  have ht5 : a 5 % 8 = GoodPermH2.t8 b0 b1 b2 b3 5 := hb1_5
  have ht6 : a 6 % 8 = GoodPermH2.t8 b0 b1 b2 b3 6 := hb2_6
  have ht7 : a 7 % 8 = GoodPermH2.t8 b0 b1 b2 b3 7 := hb3_7
  have mkPair : ∀ r, 1 ≤ r → r ≤ 7 → a r % 8 = GoodPermH2.t8 b0 b1 b2 b3 r →
      ∃ x : Bool, a r = GoodPermH2.val (GoodPermH2.t8 b0 b1 b2 b3 r) x ∧
                  a (r + 8) = GoodPermH2.valHi (GoodPermH2.t8 b0 b1 b2 b3 r) x := by
    intro r hr1 hr2 hm
    have h1 := hlo r (by omega) (by omega)
    have h2 := hlo (r + 8) (by omega) (by omega)
    have hne : a r ≠ a (r + 8) := fun h => by
      have := hinj r (r + 8) (by omega) (by omega) (by omega) (by omega) h; omega
    have hm' := (hm8 (r + 8) r (by omega) (by omega) (by omega) (by omega) (by omega)).trans hm
    exact GoodPermH2.pair_choice h1.1 h1.2 h2.1 h2.2 hne hm hm'
  obtain ⟨x1, ha1, ha9⟩ := mkPair 1 (by omega) (by omega) ht1
  obtain ⟨x2, ha2, ha10⟩ := mkPair 2 (by omega) (by omega) ht2
  obtain ⟨x3, ha3, ha11⟩ := mkPair 3 (by omega) (by omega) ht3
  obtain ⟨x4, ha4, ha12⟩ := mkPair 4 (by omega) (by omega) ht4
  obtain ⟨x5, ha5, ha13⟩ := mkPair 5 (by omega) (by omega) ht5
  obtain ⟨x6, ha6, ha14⟩ := mkPair 6 (by omega) (by omega) ht6
  obtain ⟨x7, ha7, ha15⟩ := mkPair 7 (by omega) (by omega) ht7
  -- Show noBadBlock holds for a
  have hnb : GoodPermH2.noBadBlock
      (GoodPermH2.val (GoodPermH2.t8 b0 b1 b2 b3 1) x1)
      (GoodPermH2.val (GoodPermH2.t8 b0 b1 b2 b3 2) x2)
      (GoodPermH2.val (GoodPermH2.t8 b0 b1 b2 b3 3) x3)
      (GoodPermH2.val (GoodPermH2.t8 b0 b1 b2 b3 4) x4)
      (GoodPermH2.val (GoodPermH2.t8 b0 b1 b2 b3 5) x5)
      (GoodPermH2.val (GoodPermH2.t8 b0 b1 b2 b3 6) x6)
      (GoodPermH2.val (GoodPermH2.t8 b0 b1 b2 b3 7) x7)
      (GoodPermH2.valHi (GoodPermH2.t8 b0 b1 b2 b3 1) x1)
      (GoodPermH2.valHi (GoodPermH2.t8 b0 b1 b2 b3 2) x2)
      (GoodPermH2.valHi (GoodPermH2.t8 b0 b1 b2 b3 3) x3)
      (GoodPermH2.valHi (GoodPermH2.t8 b0 b1 b2 b3 4) x4)
      (GoodPermH2.valHi (GoodPermH2.t8 b0 b1 b2 b3 5) x5)
      (GoodPermH2.valHi (GoodPermH2.t8 b0 b1 b2 b3 6) x6)
      (GoodPermH2.valHi (GoodPermH2.t8 b0 b1 b2 b3 7) x7) = true := by
    rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7,
        ← ha9, ← ha10, ← ha11, ← ha12, ← ha13, ← ha14, ← ha15]
    unfold GoodPermH2.noBadBlock
    rw [List.all_eq_true]
    intro s0 hs0
    simp only [List.mem_range] at hs0
    rw [List.all_eq_true]
    intro d0 hd0
    simp only [List.mem_range] at hd0
    have hfl : ∀ i, 1 ≤ i → i ≤ 15 →
        GoodPermH2.lookup15 (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
          (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) i = a i := by
      intro i hi1 hi2
      interval_cases i <;> simp [GoodPermH2.lookup15, ha8]
    have hsum_eq : ((List.range ((s0 + 2 + 1 + d0) - (s0 + 2) + 1)).map fun k =>
        GoodPermH2.lookup15 (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)
          (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (s0 + 2 + k)).sum =
        ∑ i ∈ Finset.Icc (s0 + 2) (s0 + 2 + 1 + d0), a i := by
      have h1 := GoodPermH2.list_range_map_sum_eq_Icc a (s0 + 2)
        ((s0 + 2 + 1 + d0) - (s0 + 2) + 1) (by omega)
      have h2 : s0 + 2 + ((s0 + 2 + 1 + d0) - (s0 + 2) + 1) - 1 = s0 + 2 + 1 + d0 := by omega
      rw [h2] at h1
      rw [← h1]
      congr 1
      apply List.map_congr_left
      intro k hk
      simp only [List.mem_range] at hk
      exact hfl (s0 + 2 + k) (by omega) (by omega)
    rw [bne_iff_ne, ne_eq, hsum_eq]
    intro hmod0
    exact hblk (s0 + 2) (s0 + 2 + 1 + d0) (by omega) (by omega) (by omega)
      (Nat.dvd_of_mod_eq_zero hmod0)
  have hall := GoodPermH2.check_implies_allowed b0 b1 b2 b3 x1 x2 x3 x4 x5 x6 x7 hnb
  unfold GoodPermH2.isAllowed at hall
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hall
  rcases hall with (((⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hx1⟩, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩ |
                    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hx1⟩, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩) |
                    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hx1⟩, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩) |
                    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hx1⟩, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩)
  · refine ⟨-1, 1, Or.inr rfl, Or.inl rfl, fun t ht1 ht2 => ?_⟩
    subst hb0 hb1 hb2 hb3 hx1 hx2 hx3 hx4 hx5 hx6 hx7
    interval_cases t <;> simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15,
      GoodPermH2.t8, GoodPermH2.val, GoodPermH2.valHi] <;> decide
  · refine ⟨-1, -1, Or.inr rfl, Or.inr rfl, fun t ht1 ht2 => ?_⟩
    subst hb0 hb1 hb2 hb3 hx1 hx2 hx3 hx4 hx5 hx6 hx7
    interval_cases t <;> simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15,
      GoodPermH2.t8, GoodPermH2.val, GoodPermH2.valHi] <;> decide
  · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, fun t ht1 ht2 => ?_⟩
    subst hb0 hb1 hb2 hb3 hx1 hx2 hx3 hx4 hx5 hx6 hx7
    interval_cases t <;> simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15,
      GoodPermH2.t8, GoodPermH2.val, GoodPermH2.valHi] <;> decide
  · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, fun t ht1 ht2 => ?_⟩
    subst hb0 hb1 hb2 hb3 hx1 hx2 hx3 hx4 hx5 hx6 hx7
    interval_cases t <;> simp only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15,
      GoodPermH2.t8, GoodPermH2.val, GoodPermH2.valHi] <;> decide
