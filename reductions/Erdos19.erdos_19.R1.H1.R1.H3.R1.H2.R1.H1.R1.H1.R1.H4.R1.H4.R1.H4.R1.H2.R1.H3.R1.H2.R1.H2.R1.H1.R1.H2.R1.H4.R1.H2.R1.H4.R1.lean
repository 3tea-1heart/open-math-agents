import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Finite n=13 reduction for Erdos #19. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
open Finset
open scoped Classical

private abbrev B13 := Finset (Fin 13)

private def cSupp {L3 : Finset B13} (c3 : ↑L3 → Fin 7) (c : Fin 7) : B13 :=
  (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id

private lemma mem_cSupp {L3 : Finset B13} {c3 : ↑L3 → Fin 7} {c : Fin 7} {v : Fin 13} :
    v ∈ cSupp c3 c ↔ ∃ B : ↑L3, c3 B = c ∧ v ∈ B.1 := by
  simp only [cSupp, mem_biUnion, mem_filter, id_eq]
  exact ⟨fun ⟨b, ⟨hb, _, hc⟩, hv⟩ => ⟨⟨b, hb⟩, hc, hv⟩, fun ⟨B, hc, hv⟩ => ⟨B.1, ⟨B.2, B.2, hc⟩, hv⟩⟩

private lemma non6col_ne {L3 : Finset B13}
    (c3 : ↑L3 → Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hno6 : ¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c : Fin 7) : ∃ B : ↑L3, c3 B = c := by
  by_contra hnone; push Not at hnone
  let e : Fin 7 → Fin 6 := fun x => if h : x.1 < c.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩
  have he_inj : ∀ x y : Fin 7, x ≠ c → y ≠ c → e x = e y → x = y := fun x y hx hy heq => by
    have hxv : x.1 ≠ c.1 := fun h => hx (Fin.ext h)
    have hyv : y.1 ≠ c.1 := fun h => hy (Fin.ext h)
    dsimp only [e] at heq; split_ifs at heq with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; exact this)
    · have := congrArg Fin.val heq; dsimp at this; omega
    · have := congrArg Fin.val heq; dsimp at this; omega
    · have := congrArg Fin.val heq; dsimp at this; omega
  exact hno6 ⟨fun A => e (c3 A), fun A B hAB hint heq => hc3 A B hAB hint (he_inj _ _ (hnone A) (hnone B) heq)⟩

private lemma cSupp_card_sum {L3 : Finset B13}
    (c3 : ↑L3 → Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 7) :
    (cSupp c3 c).card = ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c), B.1.card := by
  let cls := univ.filter fun B : ↑L3 => c3 B = c
  have hdisj : (cls : Set ↑L3).PairwiseDisjoint (fun B => B.1) := fun B₁ h1 B₂ h2 hne => by
    show Disjoint B₁.1 B₂.1; rw [disjoint_iff_inter_eq_empty]; by_contra hne_i
    exact hc3 B₁ B₂ hne (nonempty_iff_ne_empty.mpr hne_i) ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have heq : cSupp c3 c = cls.biUnion fun B => B.1 := by ext v; simp [mem_cSupp, cls]
  rw [heq, card_biUnion hdisj]

private theorem canonical_order (L : Finset B13) {L3 : Finset B13}
    (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (b₁ b₂ : B13) (hb₁L : b₁ ∈ L) (hb₂L : b₂ ∈ L) (hne12 : b₁ ≠ b₂)
    (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hrest3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hL3_le13 : L3.card ≤ 13)
    (hno6 : ¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑L3 → Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle3 : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c).card ≤ 3)
    (hex3 : ∃ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c).card = 3) :
    let sz (c : Fin 7) := (univ.filter fun B : ↑L3 => c3 B = c).card
    let wc (c : Fin 7) := (cSupp c3 c).card
    ∃ (c7 : Fin 7 → Fin 7) (b₁' b₂' : B13) (cb1 cb2 : Fin 7),
      Function.Injective c7 ∧ (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) ∧
      b₁' ∈ L ∧ b₂' ∈ L ∧ b₁' ≠ b₂' ∧ b₁'.card = 4 ∧ b₂'.card = 4 ∧
      (∀ b ∈ L, b ≠ b₁' → b ≠ b₂' → b.card ≤ 3) ∧
      (∀ h : b₁' ∈ L3, c3 ⟨b₁', h⟩ = c7 cb1) ∧ (∀ h : b₂' ∈ L3, c3 ⟨b₂', h⟩ = c7 cb2) ∧
      cb1.1 ≤ cb2.1 ∧ (cb1 = cb2 → 2 ≤ sz (c7 cb1)) ∧
      (∀ i j : Fin 7, i.1 ≤ j.1 → sz (c7 j) ≤ sz (c7 i) ∧ (sz (c7 j) = sz (c7 i) → wc (c7 j) ≤ wc (c7 i))) ∧
      (∀ i : Fin 7, 1 ≤ sz (c7 i) ∧ sz (c7 i) ≤ 3 ∧
        wc (c7 i) = 3 * sz (c7 i) + (if cb1 = i then 1 else 0) + (if cb2 = i then 1 else 0)) ∧
      sz (c7 0) = 3 ∧ sz (c7 6) = 1 ∧ (∑ i : Fin 7, sz (c7 i)) = L3.card := by
  intro sz wc
  have hne_all := non6col_ne c3 hc3 hno6
  have hsz_pos : ∀ c : Fin 7, 1 ≤ sz c := fun c => by obtain ⟨B, hB⟩ := hne_all c; exact card_pos.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩⟩
  have hwc_le13 : ∀ c : Fin 7, wc c ≤ 13 := fun c => (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  let key (c : Fin 7) : ℕ := 20 * sz c + wc c
  let leKey (a b : Fin 7) : Bool := decide (key b ≤ key a)
  let l : List (Fin 7) := (List.finRange 7).mergeSort leKey
  have hperm : l.Perm (List.finRange 7) := List.mergeSort_perm (List.finRange 7) leKey
  have hlen : l.length = 7 := by rw [hperm.length_eq, List.length_finRange]
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange 7)
  have hpair : l.Pairwise (fun a b => leKey a b = true) := by
    refine List.pairwise_mergeSort (le := leKey) ?_ ?_ (List.finRange 7)
    · intro a b c hab hbc; simp only [leKey, decide_eq_true_eq] at hab hbc ⊢; omega
    · intro a b; simp only [leKey]; by_cases h : key b ≤ key a <;> simp [h] <;> omega
  let c7 : Fin 7 → Fin 7 := fun i => l.get ⟨i.1, by omega⟩
  have hc7_inj : Function.Injective c7 := fun i j heq => by
    have hidx := (List.Nodup.get_inj_iff hnodup).mp heq
    exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; exact this)
  have hc7_bij : Function.Bijective c7 := Finite.injective_iff_bijective.mp hc7_inj
  have hmono : ∀ i j : Fin 7, i.1 ≤ j.1 → sz (c7 j) ≤ sz (c7 i) ∧ (sz (c7 j) = sz (c7 i) → wc (c7 j) ≤ wc (c7 i)) := by
    intro i j hij; rcases Nat.eq_or_lt_of_le hij with heq | hlt
    · have : i = j := Fin.ext heq; subst this; exact ⟨le_refl _, fun _ => le_refl _⟩
    · have hrel := List.pairwise_iff_get.mp hpair ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hlt
      simp only [leKey, decide_eq_true_eq, key] at hrel
      have hwi := hwc_le13 (c7 i); have hwj := hwc_le13 (c7 j)
      change 20 * sz (c7 j) + wc (c7 j) ≤ 20 * sz (c7 i) + wc (c7 i) at hrel
      exact ⟨by omega, fun _ => by omega⟩
  have hb₁3 : b₁ ∈ L3 := hL3_def ▸ mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₂3 : b₂ ∈ L3 := hL3_def ▸ mem_filter.mpr ⟨hb₂L, by omega⟩
  obtain ⟨i1, hi1⟩ := hc7_bij.2 (c3 ⟨b₁, hb₁3⟩)
  obtain ⟨i2, hi2⟩ := hc7_bij.2 (c3 ⟨b₂, hb₂3⟩)
  have hsum_sz : ∑ i : Fin 7, sz (c7 i) = L3.card := by
    rw [Fintype.sum_bijective c7 hc7_bij _ _ (fun _ => rfl)]
    have hpart : (univ : Finset ↑L3).card = ∑ c : Fin 7, sz c := by
      rw [← card_biUnion]; congr 1; ext X; simp
      intro a _ b _ hab; exact disjoint_left.mpr fun X h1' h2' => hab ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2').2)
    rw [← hpart, card_univ, Fintype.card_coe]
  have hsz0 : sz (c7 0) = 3 := by
    obtain ⟨c3big, hc3big⟩ := hex3; obtain ⟨i3, hi3⟩ := hc7_bij.2 c3big
    have hge := (hmono 0 i3 (Nat.zero_le _)).1; have hle := hle3 (c7 0)
    change sz c3big = 3 at hc3big; rw [hi3, hc3big] at hge; change sz (c7 0) ≤ 3 at hle; omega
  have hsz6 : sz (c7 6) = 1 := by
    by_contra hne1; have hge2 : 2 ≤ sz (c7 6) := by have := hsz_pos (c7 6); omega
    have hall2 : ∀ i : Fin 7, 2 ≤ sz (c7 i) := fun i => hge2.trans (hmono i 6 (by omega)).1
    have hsum_ge : 15 ≤ ∑ i : Fin 7, sz (c7 i) := by
      rw [Fin.sum_univ_seven]
      have h0 := hsz0; have h1 := hall2 1; have h2 := hall2 2; have h3 := hall2 3
      have h4 := hall2 4; have h5 := hall2 5; have h6 := hall2 6; omega
    omega
  have hwc_form : ∀ (b₁' b₂' : B13) (cb1 cb2 : Fin 7),
      b₁' ∈ L → b₂' ∈ L → b₁' ≠ b₂' → b₁'.card = 4 → b₂'.card = 4 →
      (∀ b ∈ L, b ≠ b₁' → b ≠ b₂' → b.card ≤ 3) →
      (hb1' : b₁' ∈ L3) → (hb2' : b₂' ∈ L3) → c3 ⟨b₁', hb1'⟩ = c7 cb1 → c3 ⟨b₂', hb2'⟩ = c7 cb2 →
      ∀ i : Fin 7, wc (c7 i) = 3 * sz (c7 i) + (if cb1 = i then 1 else 0) + (if cb2 = i then 1 else 0) := by
    intro b₁' b₂' cb1 cb2 hb1L' hb2L' hne' hb14' hb24' hrest' hb13' hb23' hc1' hc2' i
    rw [show wc (c7 i) = ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 i), B.1.card from cSupp_card_sum c3 hc3 (c7 i)]
    have hpt : ∀ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 i),
        B.1.card = 3 + (if B = ⟨b₁', hb13'⟩ then 1 else 0) + (if B = ⟨b₂', hb23'⟩ then 1 else 0) := fun B _ => by
      by_cases e1 : B = ⟨b₁', hb13'⟩
      · subst e1; have hne12' : (⟨b₁', hb13'⟩ : ↑L3) ≠ ⟨b₂', hb23'⟩ := fun h => hne' (congrArg Subtype.val h)
        rw [if_pos rfl, if_neg hne12', hb14']
      · by_cases e2 : B = ⟨b₂', hb23'⟩
        · subst e2; rw [if_neg e1, if_pos rfl, hb24']
        · have hBL : B.1 ∈ L ∧ 3 ≤ B.1.card := mem_filter.mp (by rw [← hL3_def]; exact B.2)
          have hle := hrest' B.1 hBL.1 (fun h => e1 (Subtype.ext h)) (fun h => e2 (Subtype.ext h))
          rw [if_neg e1, if_neg e2]; omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have h1 : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 i), (if B = ⟨b₁', hb13'⟩ then 1 else 0) = if cb1 = i then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hci : cb1 = i
      · subst hci; simp [hc1']
      · rw [if_neg hci, if_neg]; intro hm; exact hci (hc7_inj (hc1'.symm.trans (mem_filter.mp hm).2))
    have h2 : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 i), (if B = ⟨b₂', hb23'⟩ then 1 else 0) = if cb2 = i then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hci : cb2 = i
      · subst hci; simp [hc2']
      · rw [if_neg hci, if_neg]; intro hm; exact hci (hc7_inj (hc2'.symm.trans (mem_filter.mp hm).2))
    rw [h1, h2]
  have h2eq : ∀ (b₁' b₂' : B13) (cb1 cb2 : Fin 7) (hb1' : b₁' ∈ L3) (hb2' : b₂' ∈ L3),
      b₁' ≠ b₂' → c3 ⟨b₁', hb1'⟩ = c7 cb1 → c3 ⟨b₂', hb2'⟩ = c7 cb2 → cb1 = cb2 → 2 ≤ sz (c7 cb1) := by
    intro b₁' b₂' cb1 cb2 hb1' hb2' hne' hc1' hc2' heq
    have hneS : (⟨b₁', hb1'⟩ : ↑L3) ≠ ⟨b₂', hb2'⟩ := fun h => hne' (congrArg Subtype.val h)
    have hsub : ({⟨b₁', hb1'⟩, ⟨b₂', hb2'⟩} : Finset ↑L3) ⊆ univ.filter (fun B : ↑L3 => c3 B = c7 cb1) := by
      intro B hB; rcases mem_insert.mp hB with rfl | hB2
      · exact mem_filter.mpr ⟨mem_univ _, hc1'⟩
      · rw [mem_singleton.mp hB2]; exact mem_filter.mpr ⟨mem_univ _, heq ▸ hc2'⟩
    exact (card_pair hneS).symm ▸ card_le_card hsub
  by_cases hord : i1.1 ≤ i2.1
  · have hwf := hwc_form b₁ b₂ i1 i2 hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hb₁3 hb₂3 hi1.symm hi2.symm
    exact ⟨c7, b₁, b₂, i1, i2, hc7_inj, hne_all, hb₁L, hb₂L, hne12, hb₁4, hb₂4, hrest3,
      fun _ => hi1.symm, fun _ => hi2.symm, hord, h2eq b₁ b₂ i1 i2 hb₁3 hb₂3 hne12 hi1.symm hi2.symm,
      hmono, fun i => ⟨hsz_pos (c7 i), hle3 (c7 i), hwf i⟩, hsz0, hsz6, hsum_sz⟩
  · have hrest21 : ∀ b ∈ L, b ≠ b₂ → b ≠ b₁ → b.card ≤ 3 := fun b hb h2 h1 => hrest3 b hb h1 h2
    have hwf := hwc_form b₂ b₁ i2 i1 hb₂L hb₁L hne12.symm hb₂4 hb₁4 hrest21 hb₂3 hb₁3 hi2.symm hi1.symm
    exact ⟨c7, b₂, b₁, i2, i1, hc7_inj, hne_all, hb₂L, hb₁L, hne12.symm, hb₂4, hb₁4, hrest21,
      fun _ => hi2.symm, fun _ => hi1.symm, by omega, h2eq b₂ b₁ i2 i1 hb₂3 hb₁3 hne12.symm hi2.symm hi1.symm,
      hmono, fun i => ⟨hsz_pos (c7 i), hle3 (c7 i), hwf i⟩, hsz0, hsz6, hsum_sz⟩

private lemma cb_mem_of_mono (s : ℕ → ℕ) (cb1 cb2 : Fin 7)
    (hord : cb1.1 ≤ cb2.1) (h2eq : cb1 = cb2 → 2 ≤ s cb1.1)
    (hmw : ∀ i j : Fin 7, i.1 ≤ j.1 → s j.1 = s i.1 →
      3 * s j.1 + (if cb1 = j then 1 else 0) + (if cb2 = j then 1 else 0) ≤
      3 * s i.1 + (if cb1 = i then 1 else 0) + (if cb2 = i then 1 else 0))
    (ps : List (ℕ × ℕ)) (hcheck : (List.range 7).all (fun a => (List.range 7).all (fun b =>
      !(Nat.ble a b && (!(Nat.beq a b) || Nat.ble 2 (s a)) &&
        (List.range 6).all (fun k =>
          !(Nat.beq (s (k + 1)) (s k)) ||
          Nat.ble (3 * s (k + 1) + (if Nat.beq a (k + 1) then 1 else 0) + (if Nat.beq b (k + 1) then 1 else 0))
            (3 * s k + (if Nat.beq a k then 1 else 0) + (if Nat.beq b k then 1 else 0)))) ||
      ps.any (fun p => Nat.beq p.1 a && Nat.beq p.2 b))) = true) :
    (cb1.1, cb2.1) ∈ ps := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hcheck
  have h1 := hcheck cb1.1 cb1.2 cb2.1 cb2.2
  rcases h1 with hbad | hok
  · exfalso
    have htrue : (Nat.ble cb1.1 cb2.1 && (!(Nat.beq cb1.1 cb2.1) || Nat.ble 2 (s cb1.1)) &&
        (List.range 6).all (fun k =>
          !(Nat.beq (s (k + 1)) (s k)) ||
          Nat.ble (3 * s (k + 1) + (if Nat.beq cb1.1 (k + 1) then 1 else 0) + (if Nat.beq cb2.1 (k + 1) then 1 else 0))
            (3 * s k + (if Nat.beq cb1.1 k then 1 else 0) + (if Nat.beq cb2.1 k then 1 else 0)))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
        Nat.ble_eq, Nat.beq_eq]
      refine ⟨⟨hord, by by_cases he : cb1.1 = cb2.1; exact Or.inr (h2eq (Fin.ext he)); exact Or.inl (by cases hh : Nat.beq cb1.1 cb2.1; rfl; exact absurd (Nat.beq_eq.mp hh) he)⟩, fun k hk => ?_⟩
      by_cases heq : s (k + 1) = s k
      · right
        have h := hmw ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp) heq
        simpa [Fin.ext_iff, Nat.beq_eq] using h
      · left; cases hh : Nat.beq (s (k + 1)) (s k); rfl; exact absurd (Nat.beq_eq.mp hh) heq
    rw [htrue] at hbad; exact absurd hbad (by decide)
  · simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hok
    obtain ⟨⟨p1, p2⟩, hpm, hp1, hp2⟩ := hok; rw [← hp1, ← hp2]; exact hpm

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,2,2,2,2,1,1].getD c.1 0) →
(∃ cb1 cb2 : Fin 7, (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 cb1) ∧ (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 cb2) ∧ (cb1.1, cb2.1) ∈ [(0,0),(0,1),(0,5),(1,1),(1,2),(1,5),(5,6)]) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,3,2,2,1,1,1].getD c.1 0) →
(∃ cb1 cb2 : Fin 7, (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 cb1) ∧ (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 cb2) ∧ (cb1.1, cb2.1) ∈ [(0,0),(0,1),(0,2),(0,4),(2,2),(2,3),(2,4),(4,5)]) → False

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b;
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
(∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧ (∀ a ∈ M, 13 ≤ #((M.erase a).filter fun b => (a ∩ b).Nonempty)) ∧
  ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧ (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧ (∀ v, k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) ≤ 13) ∧
    ∀ B ⊆ univ.filter (fun v => k + #((M.filter fun e => #e = 2 ∧ v ∈ e) \ univ.biUnion N) = 13), B.Nonempty →
      ∃ x ∈ B, #(((M.filter fun e => #e = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
12 ≤ #(L3.biUnion id) → (∀ v : Fin 13, #(L3.filter fun b => v ∈ b) ≤ 5) →
∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7), Function.Injective c7 →
(∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) → (∀ c : Fin 7, ∃ B : ↑L3, c3 B = c) →
(∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → ∀ A : ↑L3, c3 A = c₁ →
  #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₁).biUnion id) ≤ #((L3.filter fun b => ∃ hb, c3 ⟨b, hb⟩ = c₂).biUnion id) + #A.1 - 1 →
  ∃ B : ↑L3, c3 B = c₂ ∧ (A.1 ∩ B.1).Nonempty) →
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,3,3,1,1,1,1].getD c.1 0) →
(∃ cb1 cb2 : Fin 7, (∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 cb1) ∧ (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 cb2) ∧ (cb1.1, cb2.1) ∈ [(0,0),(0,1),(0,3),(3,4)]) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hL3 hW12 hex4 hd3 hno6 hc3ex
  dsimp only [L3] at hL3
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hne12, hb₁4, hb₂4, hrest3⟩ := hex4
  obtain ⟨c3, hc3, hwsq, hle3, hex3⟩ := hc3ex
  have hle13 : L3.card ≤ 13 := by change (L.filter fun b => 3 ≤ b.card).card ≤ 13; omega
  obtain ⟨c7, b₁', b₂', cb1, cb2, hc7_inj, hne_all, hb₁L', hb₂L', hne12', hb₁4', hb₂4', hrest3', hcb1, hcb2, hord, h2eq, hmono, hwc, hsz0, hsz6, hsum_sz⟩ :=
    canonical_order L rfl b₁ b₂ hb₁L hb₂L hne12 hb₁4 hb₂4 hrest3 hle13 hno6 c3 hc3 hle3 hex3
  let s (i : Fin 7) := (univ.filter fun B : ↑L3 => c3 B = c7 i).card
  have hsum : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 = L3.card := by simpa [s, Fin.sum_univ_seven] using hsum_sz
  have hm01 : s 1 ≤ s 0 := (hmono 0 1 (by decide)).1; have hm12 : s 2 ≤ s 1 := (hmono 1 2 (by decide)).1; have hm23 : s 3 ≤ s 2 := (hmono 2 3 (by decide)).1
  have hm34 : s 4 ≤ s 3 := (hmono 3 4 (by decide)).1; have hm45 : s 5 ≤ s 4 := (hmono 4 5 (by decide)).1; have hm56 : s 6 ≤ s 5 := (hmono 5 6 (by decide)).1
  have h0e : s 0 = 3 := hsz0; have h6e : s 6 = 1 := hsz6
  have hp1 : 1 ≤ s 1 := (hwc 1).1; have hp2 : 1 ≤ s 2 := (hwc 2).1; have hp3 : 1 ≤ s 3 := (hwc 3).1; have hp4 : 1 ≤ s 4 := (hwc 4).1; have hp5 : 1 ≤ s 5 := (hwc 5).1
  have hcases_nat : ∀ a1 a2 a3 a4 a5 n : ℕ, 3 + a1 + a2 + a3 + a4 + a5 + 1 = n → (n = 13) → a1 ≤ 3 → a2 ≤ a1 → a3 ≤ a2 → a4 ≤ a3 → a5 ≤ a4 → 1 ≤ a5 → (a1 = 2 ∧ a2 = 2 ∧ a3 = 2 ∧ a4 = 2 ∧ a5 = 1) ∨ (a1 = 3 ∧ a2 = 2 ∧ a3 = 2 ∧ a4 = 1 ∧ a5 = 1) ∨ (a1 = 3 ∧ a2 = 3 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) := by intro a1 a2 a3 a4 a5 n; omega
  have hcases := hcases_nat (s 1) (s 2) (s 3) (s 4) (s 5) L3.card (by rw [← h0e, ← h6e]; exact hsum) hL3 (h0e ▸ hm01) hm12 hm23 hm34 hm45 (h6e ▸ hm56)
  rcases hcases with ⟨hs0_1, hs0_2, hs0_3, hs0_4, hs0_5⟩ | ⟨hs1_1, hs1_2, hs1_3, hs1_4, hs1_5⟩ | ⟨hs2_1, hs2_2, hs2_3, hs2_4, hs2_5⟩
  · have hsz_eq : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = [3,2,2,2,2,1,1].getD c.1 0 := fun c => by
      fin_cases c <;> dsimp [List.getD] <;> first | exact h0e | exact hs0_1 | exact hs0_2 | exact hs0_3 | exact hs0_4 | exact hs0_5 | exact h6e
    have hcb_mem : (cb1.1, cb2.1) ∈ [(0,0),(0,1),(0,5),(1,1),(1,2),(1,5),(5,6)] := by
      refine cb_mem_of_mono (fun c : ℕ => [3,2,2,2,2,1,1].getD c 0) cb1 cb2 hord (by rw [← hsz_eq cb1]; exact h2eq) (fun i j hij heq => ?_) [(0,0),(0,1),(0,5),(1,1),(1,2),(1,5),(5,6)] rfl
      rw [← hsz_eq j, ← hsz_eq i] at heq ⊢; have h1 := (hmono i j hij).2 heq; rw [(hwc j).2.2, (hwc i).2.2] at h1; exact h1
    exact h1 L hsize hlin hcov hMcore hW12 hd3 b₁' hb₁L' b₂' hb₂L' hne12' hb₁4' hb₂4' hrest3' c3 c7 hc7_inj hc3 hne_all hwsq hsz_eq ⟨cb1, cb2, hcb1, hcb2, hcb_mem⟩
  · have hsz_eq : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = [3,3,2,2,1,1,1].getD c.1 0 := fun c => by
      fin_cases c <;> dsimp [List.getD] <;> first | exact h0e | exact hs1_1 | exact hs1_2 | exact hs1_3 | exact hs1_4 | exact hs1_5 | exact h6e
    have hcb_mem : (cb1.1, cb2.1) ∈ [(0,0),(0,1),(0,2),(0,4),(2,2),(2,3),(2,4),(4,5)] := by
      refine cb_mem_of_mono (fun c : ℕ => [3,3,2,2,1,1,1].getD c 0) cb1 cb2 hord (by rw [← hsz_eq cb1]; exact h2eq) (fun i j hij heq => ?_) [(0,0),(0,1),(0,2),(0,4),(2,2),(2,3),(2,4),(4,5)] rfl
      rw [← hsz_eq j, ← hsz_eq i] at heq ⊢; have h1 := (hmono i j hij).2 heq; rw [(hwc j).2.2, (hwc i).2.2] at h1; exact h1
    exact h2 L hsize hlin hcov hMcore hW12 hd3 b₁' hb₁L' b₂' hb₂L' hne12' hb₁4' hb₂4' hrest3' c3 c7 hc7_inj hc3 hne_all hwsq hsz_eq ⟨cb1, cb2, hcb1, hcb2, hcb_mem⟩
  · have hsz_eq : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 c).card = [3,3,3,1,1,1,1].getD c.1 0 := fun c => by
      fin_cases c <;> dsimp [List.getD] <;> first | exact h0e | exact hs2_1 | exact hs2_2 | exact hs2_3 | exact hs2_4 | exact hs2_5 | exact h6e
    have hcb_mem : (cb1.1, cb2.1) ∈ [(0,0),(0,1),(0,3),(3,4)] := by
      refine cb_mem_of_mono (fun c : ℕ => [3,3,3,1,1,1,1].getD c 0) cb1 cb2 hord (by rw [← hsz_eq cb1]; exact h2eq) (fun i j hij heq => ?_) [(0,0),(0,1),(0,3),(3,4)] rfl
      rw [← hsz_eq j, ← hsz_eq i] at heq ⊢; have h1 := (hmono i j hij).2 heq; rw [(hwc j).2.2, (hwc i).2.2] at h1; exact h1
    exact h3 L hsize hlin hcov hMcore hW12 hd3 b₁' hb₁L' b₂' hb₂L' hne12' hb₁4' hb₂4' hrest3' c3 c7 hc7_inj hc3 hne_all hwsq hsz_eq ⟨cb1, cb2, hcb1, hcb2, hcb_mem⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
