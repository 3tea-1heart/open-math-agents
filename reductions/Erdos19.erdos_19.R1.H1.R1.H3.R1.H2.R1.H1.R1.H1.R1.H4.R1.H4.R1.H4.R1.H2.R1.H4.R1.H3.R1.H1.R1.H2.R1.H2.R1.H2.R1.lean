import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1` (`n = 13`, `n_4 = 6`, `|W_0| != 2`, `L_4 != K_6`).
Any linear family of six 4-blocks on 13 vertices satisfies `|W_0| <= 2`, so `|W_0| != 2` forces
`|W_0| = 1` or `|W_0| = 0`. Splits into three balanced leaves:
- `H1`: `|W_0| = 1` (6 isomorphism classes);
- `H2`: `|W_0| = 0` and `|W_1| = 4` (9 isomorphism classes);
- `H3`: `|W_0| = 0` and `|W_1| != 4` (13 isomorphism classes).
-/

section

open Finset
open scoped Classical

private lemma w0_le_two_of_n4_eq_6 {L : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 6) :
    (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≤ 2 := by
  let L4 := L.filter fun b => b.card = 4
  let W0 := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0
  let S := Finset.univ \ W0
  have hS_card : S.card + W0.card = 13 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W0)
    rw [Finset.card_univ, Fintype.card_fin] at h1; exact h1
  change W0.card ≤ 2
  by_contra hgt
  have hSle10 : S.card ≤ 10 := by omega
  have hsubS : ∀ b ∈ L4, b ⊆ S := by
    intro b hb v hv
    refine mem_sdiff.mpr ⟨mem_univ v, fun hw => ?_⟩
    have h0 := (mem_filter.mp hw).2
    have hmem : b ∈ L.filter fun b => b.card = 4 ∧ v ∈ b :=
      mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hv⟩
    have hpos := Finset.card_pos.mpr ⟨b, hmem⟩
    omega
  have hdeg_le2 : ∀ v ∈ S, (L4.filter fun b => v ∈ b).card ≤ 2 := by
    intro v _
    by_contra hge3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (L4.filter fun b => v ∈ b).card by omega)
    obtain ⟨A0, A1, A2, h01, h02, h12, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have hA0 := mem_filter.mp (hTsub (hTeq ▸ mem_insert_self _ _))
    have hA1 := mem_filter.mp (hTsub (hTeq ▸ mem_insert_of_mem (mem_insert_self _ _)))
    have hA2 := mem_filter.mp (hTsub (hTeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    let R0 := A0.erase v; let R1 := A1.erase v; let R2 := A2.erase v
    have hc0 : R0.card = 3 := by rw [Finset.card_erase_of_mem hA0.2, (mem_filter.mp hA0.1).2]
    have hc1 : R1.card = 3 := by rw [Finset.card_erase_of_mem hA1.2, (mem_filter.mp hA1.1).2]
    have hc2 : R2.card = 3 := by rw [Finset.card_erase_of_mem hA2.2, (mem_filter.mp hA2.1).2]
    have hdisj_er : ∀ {X Y : Finset (Fin 13)}, X ∈ L4 → Y ∈ L4 → X ≠ Y → v ∈ X → v ∈ Y → Disjoint (X.erase v) (Y.erase v) := by
      intro X Y hX hY hne hvX hvY
      refine Finset.disjoint_left.mpr fun w hwX hwY => ?_
      have hle := hlin X (mem_filter.mp hX).1 Y (mem_filter.mp hY).1 hne
      have hsub2 : ({v, w} : Finset (Fin 13)) ⊆ X ∩ Y := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hvX, hvY⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_erase.mp hwX).2, (mem_erase.mp hwY).2⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair (mem_erase.mp hwX).1.symm] at h2; omega
    have hD01 := hdisj_er hA0.1 hA1.1 h01 hA0.2 hA1.2
    have hD02 := hdisj_er hA0.1 hA2.1 h02 hA0.2 hA2.2
    have hD12 := hdisj_er hA1.1 hA2.1 h12 hA1.2 hA2.2
    let U := insert v (R0 ∪ R1 ∪ R2)
    have hUsubS : U ⊆ S := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact hsubS A0 hA0.1 hA0.2
      · simp only [mem_union] at hw'
        rcases hw' with (h | h) | h
        · exact hsubS A0 hA0.1 (mem_erase.mp h).2
        · exact hsubS A1 hA1.1 (mem_erase.mp h).2
        · exact hsubS A2 hA2.1 (mem_erase.mp h).2
    have hUcard : U.card = 10 := by
      have hv_not : v ∉ R0 ∪ R1 ∪ R2 := by simp [R0, R1, R2]
      rw [Finset.card_insert_of_notMem hv_not,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩),
          Finset.card_union_of_disjoint hD01, hc0, hc1, hc2]
    have hUS : U = S := Finset.eq_of_subset_of_card_le hUsubS (by omega)
    have hrem : (L4 \ T).card = 3 := by
      rw [Finset.card_sdiff_of_subset (fun x hx => (mem_filter.mp (hTsub hx)).1), hn4, hTcard]
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < (L4 \ T).card)
    have hB4 := (mem_sdiff.mp hB).1
    have hBnotT := (mem_sdiff.mp hB).2
    have hB_ne0 : B ≠ A0 := fun h => hBnotT (h ▸ hTeq ▸ mem_insert_self _ _)
    have hB_ne1 : B ≠ A1 := fun h => hBnotT (h ▸ hTeq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hB_ne2 : B ≠ A2 := fun h => hBnotT (h ▸ hTeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hBsubU : B ⊆ U := hUS ▸ hsubS B hB4
    by_cases hvB : v ∈ B
    · have hBe3 : (B.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvB, (mem_filter.mp hB4).2]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B.erase v).card)
      have hwU := hBsubU (mem_erase.mp hw).2
      rcases mem_insert.mp hwU with hEq | hw'
      · exact (mem_erase.mp hw).1 hEq
      · simp only [mem_union] at hw'
        rcases hw' with (h | h) | h
        · exact Finset.disjoint_left.mp (hdisj_er hB4 hA0.1 hB_ne0 hvB hA0.2) hw h
        · exact Finset.disjoint_left.mp (hdisj_er hB4 hA1.1 hB_ne1 hvB hA1.2) hw h
        · exact Finset.disjoint_left.mp (hdisj_er hB4 hA2.1 hB_ne2 hvB hA2.2) hw h
    · have hBsubR : B ⊆ (B ∩ R0) ∪ (B ∩ R1) ∪ (B ∩ R2) := by
        intro w hw
        have hwU := hBsubU hw
        rcases mem_insert.mp hwU with rfl | hw'
        · exact absurd hw hvB
        · simp only [mem_union] at hw' ⊢
          rcases hw' with (h | h) | h
          · exact Or.inl (Or.inl (mem_inter.mpr ⟨hw, h⟩))
          · exact Or.inl (Or.inr (mem_inter.mpr ⟨hw, h⟩))
          · exact Or.inr (mem_inter.mpr ⟨hw, h⟩)
      have h0 : (B ∩ R0).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset v A0)))
        (hlin B (mem_filter.mp hB4).1 A0 (mem_filter.mp hA0.1).1 hB_ne0)
      have h1 : (B ∩ R1).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset v A1)))
        (hlin B (mem_filter.mp hB4).1 A1 (mem_filter.mp hA1.1).1 hB_ne1)
      have h2 : (B ∩ R2).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset v A2)))
        (hlin B (mem_filter.mp hB4).1 A2 (mem_filter.mp hA2.1).1 hB_ne2)
      have hBcard := Finset.card_le_card hBsubR
      have hu1 := Finset.card_union_le ((B ∩ R0) ∪ (B ∩ R1)) (B ∩ R2)
      have hu2 := Finset.card_union_le (B ∩ R0) (B ∩ R1)
      have hBc4 := (mem_filter.mp hB4).2
      omega
  have hsum : ∑ b ∈ L4, b.card = ∑ v ∈ S, (L4.filter fun b => v ∈ b).card := by
    have h1 : ∑ b ∈ L4, b.card = ∑ b ∈ L4, ∑ v ∈ S, if v ∈ b then 1 else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.card_filter]
      congr 1; ext v; simp only [mem_filter]
      exact ⟨fun h => ⟨hsubS b hb h, h⟩, fun h => h.2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.card_filter]
  have hLHS : ∑ b ∈ L4, b.card = 24 := by
    calc ∑ b ∈ L4, b.card = ∑ _b ∈ L4, 4 := Finset.sum_congr rfl fun b hb => (mem_filter.mp hb).2
      _ = L4.card * 4 := by simp
      _ = 24 := by rw [hn4]
  have hRHS : ∑ v ∈ S, (L4.filter fun b => v ∈ b).card ≤ 20 := by
    calc ∑ v ∈ S, (L4.filter fun b => v ∈ b).card
        ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum hdeg_le2
      _ = S.card * 2 := by simp
      _ ≤ 20 := by omega
  omega

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- H1: non-clique `L_4` with `|W_0| = 1` (6 isomorphism classes). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  8 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 44 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 6 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≠ 2 →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: non-clique `L_4` with `|W_0| = 0` and `|W_1| = 4` (9 isomorphism classes). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  8 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 44 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 6 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≠ 2 →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 4 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: non-clique `L_4` with `|W_0| = 0` and `|W_1| ≠ 4` (13 isomorphism classes). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  8 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 44 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 6 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≠ 2 →
  (¬ ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b) →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 →
  (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≠ 4 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hW hno7 hdisj
  have hle2 := w0_le_two_of_n4_eq_6 hlin hn4
  have h01 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 ∨
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 := by omega
  rcases h01 with hW1 | hW0
  · exact h1 L hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hW hno7 hdisj hW1
  · by_cases hW1_4 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 4
    · exact h2 L hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hW hno7 hdisj hW0 hW1_4
    · exact h3 L hsize hlin hcov hMcore hlo hhi hLlo hLhi hW12 hb4 hn4 hno3 hW hno7 hdisj hW0 hW1_4

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

end
