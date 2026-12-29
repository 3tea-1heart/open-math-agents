import OMAReductions.R_oeis_a290735_R3_H2_R1

-- Credit: @ordinarybob

/-!
# Explicit tag-preserving involution for `oeis-a290735.R3.H2.R1.H1`

We prove `OMA.R_oeis_a290735_R3_H2_R1.H1` via an explicit self-inverse involution `stepF`
on the set of valid triples `(k, t, S) ∈ T` satisfying `¬ rest (k, t, S)`.

1. **Operation 1 (toggle `k`)**:
   - If `k ∈ S`, map `(k, t, S) ↦ (k, t + (2 * k + 1), S.erase k)`.
   - If `k ∉ S` and `(insert k S).sup Nat.succ + (2 * k + 1) ≤ t`, map
     `(k, t, S) ↦ (k, t - (2 * k + 1), insert k S)`.
2. **Operation 2 (swap `b` and shift `p = max S` by `d = (2 * b + 1) / 3`)**, where
   `b = k + 1 + (3 - k % 3) % 3` satisfies `k < b` and `3 * d = 2 * b + 1`:
   - If `b ∈ S` (hence `b < p`), map `(k, t, S) ↦ (k, t + d, insert (p + d) ((S.erase b).erase p))`.
   - If `b ∉ S` (hence `max b ((S.erase p).sup id) + d < p`), map
     `(k, t, S) ↦ (k, t - d, insert b (insert (p - d) (S.erase p)))`.

Each branch preserves `T` and `¬ rest`, preserves the tag `k`, changes `S` by symmetric
difference at most `3`, flips the parity of `S.card` (never landing on `(n, n, ∅)`),
and satisfies `stepF (stepF x) = x`, yielding injectivity immediately.
-/

open Finset

namespace OMA.P_oeis_a290735_R3_H2_R1_H1

private abbrev Triple := ℕ × ℕ × Finset ℕ

private def bVal (k : ℕ) : ℕ := k + 1 + (3 - k % 3) % 3

private def dVal (k : ℕ) : ℕ := (2 * bVal k + 1) / 3

private lemma k_lt_bVal (k : ℕ) : k < bVal k := by
  unfold bVal
  omega

private lemma dVal_pos (k : ℕ) : 0 < dVal k := by
  unfold dVal bVal
  omega

private lemma three_mul_dVal (k : ℕ) : 3 * dVal k = 2 * bVal k + 1 := by
  unfold dVal bVal
  omega

private def isRest (x : Triple) : Prop :=
  let k := x.1
  let S := x.2.2
  let b := bVal k
  let d := dVal k
  let p := S.sup id
  k ∉ S ∧ x.2.1 < (insert k S).sup Nat.succ + (2 * k + 1) ∧
    (if b ∈ S then p ≤ b else p ≤ max b ((S.erase p).sup id) + d)

private def isNear (x y : Triple) : Prop :=
  (x.2.2 \ y.2.2).card + (y.2.2 \ x.2.2).card ≤ 3

private def inT (n : ℕ) (x : Triple) : Prop :=
  x.1 ≤ x.2.1 ∧ x.2.2 ⊆ Ico x.1 x.2.1 ∧ x.2.1 + (∑ i ∈ x.2.2, (2 * i + 1)) = n

private def stepF (x : Triple) : Triple :=
  let k := x.1
  let t := x.2.1
  let S := x.2.2
  let b := bVal k
  let d := dVal k
  let p := S.sup id
  if k ∈ S then
    (k, t + (2 * k + 1), S.erase k)
  else if (insert k S).sup Nat.succ + (2 * k + 1) ≤ t then
    (k, t - (2 * k + 1), insert k S)
  else if b ∈ S then
    (k, t + d, insert (p + d) ((S.erase b).erase p))
  else
    (k, t - d, insert b (insert (p - d) (S.erase p)))

private lemma sup_id_mem_of_nonempty {S : Finset ℕ} (hs : S.Nonempty) : S.sup id ∈ S := by
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup S hs id
  rwa [heq]

private lemma sup_id_mem_of_pos {S : Finset ℕ} (hpos : 0 < S.sup id) : S.sup id ∈ S := by
  apply sup_id_mem_of_nonempty
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [h] at hpos

private lemma sup_succ_insert_eq {k : ℕ} {S : Finset ℕ} (hkp : k < S.sup id) :
    (insert k S).sup Nat.succ = S.sup id + 1 := by
  have hp_mem : S.sup id ∈ S := sup_id_mem_of_pos (by omega)
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · omega
    · have : i ≤ S.sup id := Finset.le_sup (f := id) hiS
      omega
  · exact Finset.le_sup (f := Nat.succ) (Finset.mem_insert_of_mem hp_mem)

private lemma sup_id_le_of_forall {S : Finset ℕ} {m : ℕ} (h : ∀ i ∈ S, i ≤ m) :
    S.sup id ≤ m :=
  Finset.sup_le_iff.mpr h

private lemma sup_id_lt_of_forall {S : Finset ℕ} {m : ℕ} (hm : 0 < m) (h : ∀ i ∈ S, i < m) :
    S.sup id < m := by
  have hle : S.sup id ≤ m - 1 := sup_id_le_of_forall fun i hi => Nat.le_sub_one_of_lt (h i hi)
  omega

private lemma mem_T_iff (n : ℕ) (x : Triple) :
    x ∈ ((range (n + 1) ×ˢ (range (n + 1) ×ˢ (range n).powerset)).filter fun p =>
      p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2 * i + 1)) = n) ↔
    inT n x := by
  simp only [mem_filter, mem_product, mem_range, mem_powerset, inT]
  constructor
  · exact fun h => h.2
  · rintro ⟨hkt, hS, hsum⟩
    refine ⟨⟨by omega, by omega, ?_⟩, hkt, hS, hsum⟩
    intro i hi
    have hmem := mem_Ico.mp (hS hi)
    exact mem_range.mpr (by omega)

private lemma stepF_props (n : ℕ) (x : Triple) (hxT : inT n x) (hnot : ¬ isRest x) :
    inT n (stepF x) ∧ ¬ isRest (stepF x) ∧ isNear x (stepF x) ∧
      (stepF x).1 = x.1 ∧ stepF (stepF x) = x ∧
      (Odd x.2.2.card → Even (stepF x).2.2.card ∧ stepF x ≠ (n, n, ∅)) := by
  rcases x with ⟨k, t, S⟩
  rcases hxT with ⟨hkt, hS, hsum⟩
  dsimp only [stepF, isRest, isNear, inT] at *
  set b := bVal k
  set d := dVal k
  set p := S.sup id
  have hkb : k < b := k_lt_bVal k
  have hd_pos : 0 < d := dVal_pos k
  have h3d : 3 * d = 2 * b + 1 := three_mul_dVal k
  by_cases hkS : k ∈ S
  · -- Branch 1a: remove k
    simp only [hkS, ↓reduceIte]
    have hkt_lt : k < t := (mem_Ico.mp (hS hkS)).2
    have hS_er_sub : S.erase k ⊆ Ico k (t + (2 * k + 1)) := by
      intro i hi
      have hmem := mem_Ico.mp (hS (mem_of_mem_erase hi))
      exact mem_Ico.mpr ⟨hmem.1, by omega⟩
    have hsum_er : t + (2 * k + 1) + ∑ i ∈ S.erase k, (2 * i + 1) = n := by
      have hsplit := Finset.add_sum_erase S (fun i => 2 * i + 1) hkS
      omega
    have hk_not_er : k ∉ S.erase k := notMem_erase k S
    have hins_er : insert k (S.erase k) = S := insert_erase hkS
    have hsup_le : (insert k (S.erase k)).sup Nat.succ ≤ t := by
      rw [hins_er, Finset.sup_le_iff]
      intro i hi
      have hmem := mem_Ico.mp (hS hi)
      exact Nat.succ_le_of_lt hmem.2
    have hge_er : (insert k (S.erase k)).sup Nat.succ + (2 * k + 1) ≤ t + (2 * k + 1) := by
      omega
    refine ⟨⟨by omega, hS_er_sub, hsum_er⟩, ?_, ?_, trivial, ?_, ?_⟩
    · intro hrest
      omega
    · have h1 : (S \ S.erase k).card ≤ ({k} : Finset ℕ).card := by
        apply card_le_card
        intro i hi
        simp only [mem_sdiff, mem_erase, not_and] at hi
        by_contra hne
        exact hi.2 (fun h => hne (mem_singleton.mpr h)) hi.1
      have h2 : (S.erase k \ S).card = 0 := by
        rw [card_eq_zero, sdiff_eq_empty_iff_subset]
        exact erase_subset k S
      simp only [card_singleton] at h1
      omega
    · rw [if_neg hk_not_er, if_pos hge_er]
      simp only [Nat.add_sub_cancel, hins_er]
    · intro hodd
      have hpos : 1 ≤ S.card := card_pos.mpr ⟨k, hkS⟩
      have hcard : (S.erase k).card + 1 = S.card := by
        rw [card_erase_of_mem hkS]
        omega
      have heven : Even (S.erase k).card := by
        rw [← hcard] at hodd
        exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      refine ⟨heven, ?_⟩
      intro heq
      have hkn : k = n := congrArg Prod.fst heq
      omega
  · simp only [hkS, ↓reduceIte]
    by_cases hge : (insert k S).sup Nat.succ + (2 * k + 1) ≤ t
    · -- Branch 1b: insert k
      simp only [hge, ↓reduceIte]
      have hksup : k + 1 ≤ (insert k S).sup Nat.succ :=
        Finset.le_sup (f := Nat.succ) (mem_insert_self k S)
      have h2k_le : 2 * k + 1 ≤ t := by omega
      have hS_ins_sub : insert k S ⊆ Ico k (t - (2 * k + 1)) := by
        intro i hi
        have hlt : i + 1 ≤ (insert k S).sup Nat.succ := Finset.le_sup (f := Nat.succ) hi
        rcases mem_insert.mp hi with rfl | hiS
        · exact mem_Ico.mpr ⟨le_refl _, by omega⟩
        · have hmem := mem_Ico.mp (hS hiS)
          exact mem_Ico.mpr ⟨hmem.1, by omega⟩
      have hsum_ins : t - (2 * k + 1) + ∑ i ∈ insert k S, (2 * i + 1) = n := by
        rw [sum_insert hkS]
        omega
      have hk_in_ins : k ∈ insert k S := mem_insert_self k S
      refine ⟨⟨by omega, hS_ins_sub, hsum_ins⟩, ?_, ?_, trivial, ?_, ?_⟩
      · intro hrest
        exact hrest.1 hk_in_ins
      · have h1 : (S \ insert k S).card = 0 := by
          rw [card_eq_zero, sdiff_eq_empty_iff_subset]
          exact subset_insert k S
        have h2 : (insert k S \ S).card ≤ ({k} : Finset ℕ).card := by
          apply card_le_card
          intro i hi
          simp only [mem_sdiff, mem_insert] at hi
          rcases hi.1 with rfl | hiS
          · exact mem_singleton_self _
          · exact absurd hiS hi.2
        simp only [card_singleton] at h2
        omega
      · simp only [hk_in_ins, ↓reduceIte, Nat.sub_add_cancel h2k_le, erase_insert hkS]
      · intro hodd
        rw [card_insert_of_notMem hkS]
        refine ⟨Nat.even_add_one.mpr (by simpa [Nat.not_even_iff_odd] using hodd), ?_⟩
        intro heq
        have hemp : insert k S = ∅ := congrArg (fun z : Triple => z.2.2) heq
        exact insert_ne_empty k S hemp
    · simp only [hge, ↓reduceIte]
      have ht_lt : t < (insert k S).sup Nat.succ + (2 * k + 1) := by omega
      by_cases hbS : b ∈ S
      · -- Branch 2a: remove b, replace p with p + d
        simp only [hbS, ↓reduceIte]
        have hbp : b < p := by
          by_contra hle
          exact hnot ⟨hkS, ht_lt, by simp only [hbS, ↓reduceIte]; omega⟩
        have hp_mem : p ∈ S := sup_id_mem_of_pos (by omega)
        have hkp : k < p := by omega
        have hpt : p < t := (mem_Ico.mp (hS hp_mem)).2
        have hsup_ins : (insert k S).sup Nat.succ = p + 1 := sup_succ_insert_eq hkp
        rw [hsup_ins] at ht_lt
        set R := (S.erase b).erase p
        set S' := insert (p + d) R
        have hbp_ne : b ≠ p := by omega
        have hp_in_er_b : p ∈ S.erase b := mem_erase.mpr ⟨hbp_ne.symm, hp_mem⟩
        have hpd_not_R : p + d ∉ R := by
          intro hmem
          have hle : p + d ≤ p := Finset.le_sup (f := id) (mem_of_mem_erase (mem_of_mem_erase hmem))
          omega
        have hS'_sub : S' ⊆ Ico k (t + d) := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hiR
          · exact mem_Ico.mpr ⟨by omega, by omega⟩
          · have hmem := mem_Ico.mp (hS (mem_of_mem_erase (mem_of_mem_erase hiR)))
            exact mem_Ico.mpr ⟨hmem.1, by omega⟩
        have hsum_S' : t + d + ∑ i ∈ S', (2 * i + 1) = n := by
          have h1 : ∑ i ∈ S', (2 * i + 1) = (2 * (p + d) + 1) + ∑ i ∈ R, (2 * i + 1) :=
            sum_insert hpd_not_R
          have h2 : ∑ i ∈ S.erase b, (2 * i + 1) = (2 * p + 1) + ∑ i ∈ R, (2 * i + 1) :=
            (add_sum_erase (S.erase b) (fun i => 2 * i + 1) hp_in_er_b).symm
          have h3 : ∑ i ∈ S, (2 * i + 1) = (2 * b + 1) + ∑ i ∈ S.erase b, (2 * i + 1) :=
            (add_sum_erase S (fun i => 2 * i + 1) hbS).symm
          omega
        have hk_not_S' : k ∉ S' := by
          intro hmem
          rcases mem_insert.mp hmem with h1 | h2
          · omega
          · exact hkS (mem_of_mem_erase (mem_of_mem_erase h2))
        have hb_not_S' : b ∉ S' := by
          intro hmem
          rcases mem_insert.mp hmem with h1 | h2
          · omega
          · exact (mem_erase.mp (mem_of_mem_erase h2)).1 rfl
        have hp'_eq : S'.sup id = p + d := by
          apply le_antisymm
          · refine sup_id_le_of_forall fun i hi => ?_
            rcases mem_insert.mp hi with rfl | hiR
            · exact le_refl _
            · have : i ≤ p := Finset.le_sup (f := id) (mem_of_mem_erase (mem_of_mem_erase hiR))
              omega
          · exact Finset.le_sup (f := id) (mem_insert_self (p + d) R)
        have hsup_ins' : (insert k S').sup Nat.succ = p + d + 1 := by
          have hkp' : k < S'.sup id := by rw [hp'_eq]; omega
          simpa [hp'_eq] using sup_succ_insert_eq hkp'
        have ht'_lt : t + d < (insert k S').sup Nat.succ + (2 * k + 1) := by
          rw [hsup_ins']
          omega
        have hR_eq : S'.erase (S'.sup id) = R := by
          rw [hp'_eq]
          exact erase_insert hpd_not_R
        have hR_sup_lt : R.sup id < p := by
          refine sup_id_lt_of_forall (by omega) fun i hi => ?_
          have hne : i ≠ p := (mem_erase.mp hi).1
          have hle : i ≤ p := Finset.le_sup (f := id) (mem_of_mem_erase (mem_of_mem_erase hi))
          omega
        have hmax_lt : max b ((S'.erase (S'.sup id)).sup id) + d < S'.sup id := by
          rw [hR_eq, hp'_eq]
          omega
        refine ⟨⟨by omega, hS'_sub, hsum_S'⟩, ?_, ?_, trivial, ?_, ?_⟩
        · intro hrest
          have h3 := hrest.2.2
          rw [if_neg (show bVal k ∉ S' from hb_not_S')] at h3
          change S'.sup id ≤ max b ((S'.erase (S'.sup id)).sup id) + d at h3
          omega
        · have h1 : (S \ S').card ≤ ({b, p} : Finset ℕ).card := by
            apply card_le_card
            intro i hi
            simp only [mem_sdiff, S', R, mem_insert, mem_erase, not_or] at hi
            by_contra hnotbp
            simp only [mem_insert, mem_singleton, not_or] at hnotbp
            exact hi.2.2 ⟨hnotbp.2, hnotbp.1, hi.1⟩
          have h2 : (S' \ S).card ≤ ({p + d} : Finset ℕ).card := by
            apply card_le_card
            intro i hi
            simp only [mem_sdiff, S', R, mem_insert, mem_erase] at hi
            rcases hi.1 with rfl | h2
            · exact mem_singleton_self (p + d)
            · exact absurd h2.2.2 hi.2
          have hbp_card : ({b, p} : Finset ℕ).card ≤ 2 := by
            calc ({b, p} : Finset ℕ).card ≤ ({p} : Finset ℕ).card + 1 := card_insert_le b {p}
              _ = 2 := by simp
          simp only [card_singleton] at h2
          omega
        · have hnot_ge' : ¬ (insert k S').sup Nat.succ + (2 * k + 1) ≤ t + d := by omega
          simp only [hk_not_S', ↓reduceIte, hnot_ge']
          rw [if_neg (show bVal k ∉ S' from hb_not_S')]
          change (k, t + d - d, insert b (insert (S'.sup id - d) (S'.erase (S'.sup id)))) = (k, t, S)
          rw [Nat.add_sub_cancel, hR_eq, hp'_eq, Nat.add_sub_cancel]
          have hrec : insert b (insert p R) = S := by
            rw [insert_erase hp_in_er_b, insert_erase hbS]
          rw [hrec]
        · intro hodd
          have hcardR : R.card + 2 = S.card := by
            have h1 : R.card + 1 = (S.erase b).card := by
              rw [card_erase_of_mem hp_in_er_b]
              have := card_pos.mpr ⟨p, hp_in_er_b⟩
              omega
            have h2 : (S.erase b).card + 1 = S.card := by
              rw [card_erase_of_mem hbS]
              have := card_pos.mpr ⟨b, hbS⟩
              omega
            omega
          have hcardS' : S'.card + 1 = S.card := by
            rw [card_insert_of_notMem hpd_not_R]
            omega
          have heven : Even S'.card := by
            rw [← hcardS'] at hodd
            exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
          refine ⟨heven, ?_⟩
          intro heq
          have hemp : S' = ∅ := congrArg (fun z : Triple => z.2.2) heq
          exact insert_ne_empty (p + d) R hemp
      · -- Branch 2b: insert b, replace p with p - d
        simp only [hbS, ↓reduceIte]
        have hgt : max b ((S.erase p).sup id) + d < p := by
          by_contra hle
          exact hnot ⟨hkS, ht_lt, by simp only [hbS, ↓reduceIte]; omega⟩
        set R := S.erase p
        have hbd_lt : b + d < p := by omega
        have hsup_er_lt : R.sup id + d < p := by omega
        have hp_mem : p ∈ S := sup_id_mem_of_pos (by omega)
        have hkp : k < p := by omega
        have hpt : p < t := (mem_Ico.mp (hS hp_mem)).2
        have hsup_ins : (insert k S).sup Nat.succ = p + 1 := sup_succ_insert_eq hkp
        rw [hsup_ins] at ht_lt
        set S' := insert b (insert (p - d) R)
        have hpd_not_R : p - d ∉ R := by
          intro hmem
          have hle : p - d ≤ R.sup id := Finset.le_sup (f := id) hmem
          omega
        have hb_not_R : b ∉ R := fun h => hbS (mem_of_mem_erase h)
        have hb_not_ins : b ∉ insert (p - d) R := by
          intro hmem
          rcases mem_insert.mp hmem with h1 | h2
          · omega
          · exact hb_not_R h2
        have hS'_sub : S' ⊆ Ico k (t - d) := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hi1
          · exact mem_Ico.mpr ⟨by omega, by omega⟩
          · rcases mem_insert.mp hi1 with rfl | hiR
            · exact mem_Ico.mpr ⟨by omega, by omega⟩
            · have hmem := mem_Ico.mp (hS (mem_of_mem_erase hiR))
              have hle : i ≤ R.sup id := Finset.le_sup (f := id) hiR
              exact mem_Ico.mpr ⟨hmem.1, by omega⟩
        have hsum_S' : t - d + ∑ i ∈ S', (2 * i + 1) = n := by
          have h1 : ∑ i ∈ S', (2 * i + 1) =
              (2 * b + 1) + ((2 * (p - d) + 1) + ∑ i ∈ R, (2 * i + 1)) := by
            rw [sum_insert hb_not_ins, sum_insert hpd_not_R]
          have h2 : ∑ i ∈ S, (2 * i + 1) = (2 * p + 1) + ∑ i ∈ R, (2 * i + 1) :=
            (add_sum_erase S (fun i => 2 * i + 1) hp_mem).symm
          omega
        have hk_not_S' : k ∉ S' := by
          intro hmem
          rcases mem_insert.mp hmem with h1 | h2
          · omega
          · rcases mem_insert.mp h2 with h3 | h4
            · omega
            · exact hkS (mem_of_mem_erase h4)
        have hb_in_S' : b ∈ S' := mem_insert_self b _
        have hp'_eq : S'.sup id = p - d := by
          apply le_antisymm
          · refine sup_id_le_of_forall fun i hi => ?_
            rcases mem_insert.mp hi with rfl | hi1
            · omega
            · rcases mem_insert.mp hi1 with rfl | hiR
              · exact le_refl _
              · have hle : i ≤ R.sup id := Finset.le_sup (f := id) hiR
                omega
          · exact Finset.le_sup (f := id) (mem_insert_of_mem (mem_insert_self (p - d) R))
        have hsup_ins' : (insert k S').sup Nat.succ = p - d + 1 := by
          have hkp' : k < S'.sup id := by rw [hp'_eq]; omega
          simpa [hp'_eq] using sup_succ_insert_eq hkp'
        have ht'_lt : t - d < (insert k S').sup Nat.succ + (2 * k + 1) := by
          rw [hsup_ins']
          omega
        refine ⟨⟨by omega, hS'_sub, hsum_S'⟩, ?_, ?_, trivial, ?_, ?_⟩
        · intro hrest
          have h3 := hrest.2.2
          rw [if_pos (show bVal k ∈ S' from hb_in_S')] at h3
          change S'.sup id ≤ b at h3
          rw [hp'_eq] at h3
          omega
        · have h1 : (S \ S').card ≤ ({p} : Finset ℕ).card := by
            apply card_le_card
            intro i hi
            simp only [mem_sdiff, S', R, mem_insert, mem_erase, not_or] at hi
            by_contra hne
            exact hi.2.2.2 ⟨fun h => hne (mem_singleton.mpr h), hi.1⟩
          have h2 : (S' \ S).card ≤ ({b, p - d} : Finset ℕ).card := by
            apply card_le_card
            intro i hi
            simp only [mem_sdiff, S', R, mem_insert, mem_erase] at hi
            rcases hi.1 with rfl | h2
            · exact mem_insert_self b _
            · rcases h2 with rfl | h3
              · exact mem_insert_of_mem (mem_singleton_self _)
              · exact absurd h3.2 hi.2
          have hbp_card : ({b, p - d} : Finset ℕ).card ≤ 2 := by
            calc ({b, p - d} : Finset ℕ).card ≤ ({p - d} : Finset ℕ).card + 1 := card_insert_le _ _
              _ = 2 := by simp
          simp only [card_singleton] at h1
          omega
        · have hnot_ge' : ¬ (insert k S').sup Nat.succ + (2 * k + 1) ≤ t - d := by omega
          simp only [hk_not_S', ↓reduceIte, hnot_ge']
          rw [if_pos (show bVal k ∈ S' from hb_in_S')]
          change (k, t - d + d, insert (S'.sup id + d) ((S'.erase b).erase (S'.sup id))) = (k, t, S)
          rw [Nat.sub_add_cancel (by omega), hp'_eq, Nat.sub_add_cancel (by omega)]
          have hrec : insert p ((S'.erase b).erase (p - d)) = S := by
            rw [erase_insert hb_not_ins, erase_insert hpd_not_R, insert_erase hp_mem]
          rw [hrec]
        · intro hodd
          have hcardS' : S'.card = S.card + 1 := by
            rw [card_insert_of_notMem hb_not_ins, card_insert_of_notMem hpd_not_R,
              card_erase_of_mem hp_mem]
            have := card_pos.mpr ⟨p, hp_mem⟩
            omega
          rw [hcardS']
          refine ⟨Nat.even_add_one.mpr (by simpa [Nat.not_even_iff_odd] using hodd), ?_⟩
          intro heq
          have hemp : S' = ∅ := congrArg (fun z : Triple => z.2.2) heq
          exact insert_ne_empty b _ hemp

end OMA.P_oeis_a290735_R3_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a290735_R3_H2_R1.H1 := by
  intro n
  refine ⟨OMA.P_oeis_a290735_R3_H2_R1_H1.stepF, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_coe, mem_filter] at hx hy
    have hxT : OMA.P_oeis_a290735_R3_H2_R1_H1.inT n x := hx.1.1.2
    have hyT : OMA.P_oeis_a290735_R3_H2_R1_H1.inT n y := hy.1.1.2
    have hinvx := (OMA.P_oeis_a290735_R3_H2_R1_H1.stepF_props n x hxT hx.2).2.2.2.2.1
    have hinvy := (OMA.P_oeis_a290735_R3_H2_R1_H1.stepF_props n y hyT hy.2).2.2.2.2.1
    rw [← hinvx, ← hinvy, hxy]
  · intro x hx hnot
    simp only [mem_filter] at hx
    have hxT : OMA.P_oeis_a290735_R3_H2_R1_H1.inT n x := hx.1.2
    have hp := OMA.P_oeis_a290735_R3_H2_R1_H1.stepF_props n x hxT hnot
    obtain ⟨heven, hne⟩ := hp.2.2.2.2.2 hx.2
    refine ⟨?_, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    rw [mem_erase]
    refine ⟨hne, mem_filter.mpr ⟨(OMA.P_oeis_a290735_R3_H2_R1_H1.mem_T_iff n _).mpr hp.1, heven⟩⟩
