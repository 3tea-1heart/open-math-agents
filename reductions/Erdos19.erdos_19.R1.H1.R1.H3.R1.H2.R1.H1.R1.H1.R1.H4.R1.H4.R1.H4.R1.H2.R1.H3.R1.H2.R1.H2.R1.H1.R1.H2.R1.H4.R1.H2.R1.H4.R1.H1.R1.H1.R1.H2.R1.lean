import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Finite n=13 reduction for Erdos #19. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
open Finset
open scoped Classical

private abbrev B13 := Finset (Fin 13)

private def cSupp {L3 : Finset B13} (c3 : ↑L3 → Fin 7) (c : Fin 7) : B13 :=
  (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id

private lemma mem_cSupp {L3 : Finset B13} {c3 : ↑L3 → Fin 7} {c : Fin 7} {v : Fin 13} :
    v ∈ cSupp c3 c ↔ ∃ B : ↑L3, c3 B = c ∧ v ∈ B.1 := by
  simp only [cSupp, mem_biUnion, mem_filter, id_eq]
  exact ⟨fun ⟨b, ⟨hb, _, hc⟩, hv⟩ => ⟨⟨b, hb⟩, hc, hv⟩, fun ⟨B, hc, hv⟩ => ⟨B.1, ⟨B.2, B.2, hc⟩, hv⟩⟩

private lemma cSupp_card_sum {L3 : Finset B13}
    (c3 : ↑L3 → Fin 7) (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 7) :
    (cSupp c3 c).card = ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c), B.1.card := by
  let cls := univ.filter fun B : ↑L3 => c3 B = c
  have hdisj : (cls : Set ↑L3).PairwiseDisjoint (fun B => B.1) := fun B₁ h1 B₂ h2 hne => by
    show Disjoint B₁.1 B₂.1; rw [disjoint_iff_inter_eq_empty]; by_contra hne_i
    exact hc3 B₁ B₂ hne (nonempty_iff_ne_empty.mpr hne_i) ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have heq : cSupp c3 c = cls.biUnion fun B => B.1 := by ext v; simp [mem_cSupp, cls]
  rw [heq, card_biUnion hdisj]

private lemma u01_swap_of_le2 (L : Finset B13) {L3 : Finset B13} (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c3 : ↑L3 → Fin 7) (c7 : Fin 7 → Fin 7) (hc7_inj : Function.Injective c7)
    (hsz5 : (univ.filter fun B : ↑L3 => c3 B = c7 5).card = 1)
    (hsz6 : (univ.filter fun B : ↑L3 => c3 B = c7 6).card = 1)
    (hU_le2 : ((univ \ cSupp c3 (c7 0)) ∩ (univ \ cSupp c3 (c7 1))).card ≤ 2) :
    (cSupp c3 (c7 6) ∩ ((univ \ cSupp c3 (c7 0)) ∩ (univ \ cSupp c3 (c7 1)))).card ≤ 1 ∨
    (cSupp c3 (c7 5) ∩ ((univ \ cSupp c3 (c7 0)) ∩ (univ \ cSupp c3 (c7 1)))).card ≤ 1 := by
  set U := (univ \ cSupp c3 (c7 0)) ∩ (univ \ cSupp c3 (c7 1))
  obtain ⟨A5, hA5⟩ := card_eq_one.mp hsz5
  obtain ⟨A6, hA6⟩ := card_eq_one.mp hsz6
  have hc5 : c3 A5 = c7 5 := by
    have hmem : A5 ∈ univ.filter fun B : ↑L3 => c3 B = c7 5 := by rw [hA5]; exact mem_singleton_self A5
    exact (mem_filter.mp hmem).2
  have hc6 : c3 A6 = c7 6 := by
    have hmem : A6 ∈ univ.filter fun B : ↑L3 => c3 B = c7 6 := by rw [hA6]; exact mem_singleton_self A6
    exact (mem_filter.mp hmem).2
  have hS5 : cSupp c3 (c7 5) = A5.1 := by
    ext v; simp only [mem_cSupp]; constructor
    · rintro ⟨B, hB, hv⟩; have : B ∈ univ.filter fun X : ↑L3 => c3 X = c7 5 := mem_filter.mpr ⟨mem_univ _, hB⟩
      rw [hA5, mem_singleton] at this; exact this ▸ hv
    · intro hv; exact ⟨A5, hc5, hv⟩
  have hS6 : cSupp c3 (c7 6) = A6.1 := by
    ext v; simp only [mem_cSupp]; constructor
    · rintro ⟨B, hB, hv⟩; have : B ∈ univ.filter fun X : ↑L3 => c3 X = c7 6 := mem_filter.mpr ⟨mem_univ _, hB⟩
      rw [hA6, mem_singleton] at this; exact this ▸ hv
    · intro hv; exact ⟨A6, hc6, hv⟩
  have hne56 : A6.1 ≠ A5.1 := fun h => absurd (hc7_inj (hc6.symm.trans ((congrArg c3 (Subtype.ext h)).trans hc5))) (by decide)
  have hL3_sub : ∀ b ∈ L3, b ∈ L := fun b hb => by rw [hL3_def, mem_filter] at hb; exact hb.1
  rw [hS6, hS5]
  by_contra hboth; push Not at hboth
  have h1 : A6.1 ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
  have h2 : A5.1 ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hsub : U ⊆ A6.1 ∩ A5.1 := subset_inter (h1 ▸ inter_subset_left) (h2 ▸ inter_subset_left)
  have hlin' := hlin A6.1 (hL3_sub A6.1 A6.2) A5.1 (hL3_sub A5.1 A5.2) hne56
  have hle1 : (A6.1 ∩ U).card ≤ U.card := card_le_card inter_subset_right
  have := card_le_card hsub; omega

private lemma inter_cSupp_le_mul (L : Finset B13) {L3 : Finset B13} (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c3 : ↑L3 → Fin 7) (c₁ c₂ : Fin 7) (hne : c₁ ≠ c₂) :
    (cSupp c3 c₁ ∩ cSupp c3 c₂).card ≤
      (univ.filter fun B : ↑L3 => c3 B = c₁).card * (univ.filter fun B : ↑L3 => c3 B = c₂).card := by
  let C1 := univ.filter fun B : ↑L3 => c3 B = c₁
  let C2 := univ.filter fun B : ↑L3 => c3 B = c₂
  have hcov : cSupp c3 c₁ ∩ cSupp c3 c₂ ⊆ (C1 ×ˢ C2).biUnion fun p => p.1.1 ∩ p.2.1 := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_cSupp.mp h1
    obtain ⟨B, hB, hvB⟩ := mem_cSupp.mp h2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hA⟩, mem_filter.mpr ⟨mem_univ _, hB⟩⟩, mem_inter.mpr ⟨hvA, hvB⟩⟩
  subst hL3_def
  calc (cSupp c3 c₁ ∩ cSupp c3 c₂).card
      ≤ ((C1 ×ˢ C2).biUnion fun p => p.1.1 ∩ p.2.1).card := card_le_card hcov
    _ ≤ ∑ p ∈ C1 ×ˢ C2, (p.1.1 ∩ p.2.1).card := card_biUnion_le
    _ ≤ ∑ _p ∈ C1 ×ˢ C2, 1 := sum_le_sum fun p hp => by
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have hneAB : p.1.1 ≠ p.2.1 := fun h => hne ((mem_filter.mp h1).2.symm.trans ((congrArg c3 (Subtype.ext h)).trans (mem_filter.mp h2).2))
        exact hlin p.1.1 (mem_filter.mp p.1.2).1 p.2.1 (mem_filter.mp p.2.2).1 hneAB
    _ = C1.card * C2.card := by simp [card_product]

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
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 0) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 1) → #(b₁ ∩ b₂) = 0 → let S := fun k : Fin 7 => (L3.filter fun b => ∃ h, c3 ⟨b, h⟩ = c7 k).biUnion id;
#(S 6 ∩ ((univ \ S 0) ∩ (univ \ S 1))) ≤ 1 → False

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
(∀ c : Fin 7, #(univ.filter fun B : ↑L3 => c3 B = c7 c) = [3,2,2,2,2,1,1].getD c.1 0) →
(∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 0) → (∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 1) → #(b₁ ∩ b₂) = 1 → let S := fun k : Fin 7 => (L3.filter fun b => ∃ h, c3 ⟨b, h⟩ = c7 k).biUnion id;
#(S 6 ∩ ((univ \ S 0) ∩ (univ \ S 1))) ≤ 1 → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩; have hb₂3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
  have hwc : ∀ i : Fin 7, (cSupp c3 (c7 i)).card = 3 * (univ.filter fun B : ↑L3 => c3 B = c7 i).card + (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) := fun i => by
    rw [cSupp_card_sum c3 hc3 (c7 i)]
    have hpt : ∀ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 i), B.1.card = 3 + (if B = ⟨b₁, hb₁3⟩ then 1 else 0) + (if B = ⟨b₂, hb₂3⟩ then 1 else 0) := fun B _ => by
      by_cases e1 : B = ⟨b₁, hb₁3⟩
      · subst e1; rw [if_pos rfl, if_neg (fun h => hne12 (congrArg Subtype.val h)), hb₁4]
      · by_cases e2 : B = ⟨b₂, hb₂3⟩
        · subst e2; rw [if_neg e1, if_pos rfl, hb₂4]
        · have hBL := mem_filter.mp B.2; have := hrest3 B.1 hBL.1 (fun h => e1 (Subtype.ext h)) (fun h => e2 (Subtype.ext h)); rw [if_neg e1, if_neg e2]; omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have ha : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 i), (if B = ⟨b₁, hb₁3⟩ then 1 else 0) = if i = 0 then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hi : i = 0
      · subst hi; simp [hcb1 hb₁3]
      · rw [if_neg hi, if_neg]; intro hm; exact hi (hc7_inj ((mem_filter.mp hm).2.symm.trans (hcb1 hb₁3)))
    have hb : ∑ B ∈ univ.filter (fun B : ↑L3 => c3 B = c7 i), (if B = ⟨b₂, hb₂3⟩ then 1 else 0) = if i = 1 then 1 else 0 := by
      rw [sum_ite_eq']; by_cases hi : i = 1
      · subst hi; simp [hcb2 hb₂3]
      · rw [if_neg hi, if_neg]; intro hm; exact hi (hc7_inj ((mem_filter.mp hm).2.symm.trans (hcb2 hb₂3)))
    rw [ha, hb]
  have hw0 : (cSupp c3 (c7 0)).card = 10 := by rw [hwc 0, hsz 0]; decide
  have hw1 : (cSupp c3 (c7 1)).card = 7 := by rw [hwc 1, hsz 1]; decide
  have hint : (cSupp c3 (c7 0) ∩ cSupp c3 (c7 1)).card ≤ 6 := by
    have h1' := inter_cSupp_le_mul L rfl hlin c3 (c7 0) (c7 1) (fun h => absurd (hc7_inj h) (by decide))
    rw [hsz 0, hsz 1] at h1'; exact h1'
  have hU_le2 : ((univ \ cSupp c3 (c7 0)) ∩ (univ \ cSupp c3 (c7 1))).card ≤ 2 := by
    have heq : (univ \ cSupp c3 (c7 0)) ∩ (univ \ cSupp c3 (c7 1)) = univ \ (cSupp c3 (c7 0) ∪ cSupp c3 (c7 1)) := by ext x; simp
    rw [heq, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hu := card_union_add_card_inter (cSupp c3 (c7 0)) (cSupp c3 (c7 1)); omega
  have hle := hlin b₁ hb₁L b₂ hb₂L hne12
  rcases u01_swap_of_le2 L rfl hlin c3 c7 hc7_inj (by rw [hsz 5]; decide) (by rw [hsz 6]; decide) hU_le2 with h6ok | h5ok
  · by_cases h0 : (b₁ ∩ b₂).card = 0
    · exact h1 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2 h0 h6ok
    · exact h2 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 c7 hc7_inj hc3 hne_all hwsq hsz hcb1 hcb2 (by omega) h6ok
  · let σ : Fin 7 ≃ Fin 7 := Equiv.swap (5 : Fin 7) 6
    have hsz' : ∀ c : Fin 7, (univ.filter fun B : ↑L3 => c3 B = c7 (σ c)).card = [3,2,2,2,2,1,1].getD c.1 0 := fun c => by rw [hsz (σ c)]; fin_cases c <;> decide
    have hcb1' : ∀ h : b₁ ∈ L3, c3 ⟨b₁, h⟩ = c7 (σ 0) := fun h => by rw [hcb1 h]; exact congrArg c7 (by decide)
    have hcb2' : ∀ h : b₂ ∈ L3, c3 ⟨b₂, h⟩ = c7 (σ 1) := fun h => by rw [hcb2 h]; exact congrArg c7 (by decide)
    have h6ok' : (cSupp c3 (c7 (σ 6)) ∩ ((univ \ cSupp c3 (c7 (σ 0))) ∩ (univ \ cSupp c3 (c7 (σ 1))))).card ≤ 1 := by
      have hσ6 : σ 6 = 5 := by decide
      have hσ0 : σ 0 = 0 := by decide
      have hσ1 : σ 1 = 1 := by decide
      rw [hσ6, hσ0, hσ1]; exact h5ok
    by_cases h0 : (b₁ ∩ b₂).card = 0
    · exact h1 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 (fun i => c7 (σ i)) (hc7_inj.comp σ.injective) hc3 hne_all hwsq hsz' hcb1' hcb2' h0 h6ok'
    · exact h2 L hsize hlin hcov hMcore hW12 hd3 b₁ hb₁L b₂ hb₂L hne12 hb₁4 hb₂4 hrest3 c3 (fun i => c7 (σ i)) (hc7_inj.comp σ.injective) hc3 hne_all hwsq hsz' hcb1' hcb2' (by omega) h6ok'

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
