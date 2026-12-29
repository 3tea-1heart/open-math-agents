import OMAReductions.R_mo_93972_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_93972_R1_H2_R1_H1
open Finset OMA.R_mo_93972_R1_H2_R1

private abbrev Cell (ℓ : ℕ) := Fin ℓ × Fin 8

private def Balanced {ℓ : ℕ} (A : Finset (Cell ℓ)) : Prop :=
  ∀ b, (A.filter (fun p => p.1 = b)).card = 4

private def Safe {ℓ : ℕ} (T A : Finset (Cell ℓ)) : Prop :=
  (T ∩ A).card ≤ 3 ∨ (T \ A).card ≤ 3

private def Exchange {ℓ : ℕ} (A : Finset (Cell ℓ)) (p q : Cell ℓ) : Finset (Cell ℓ) :=
  A.map (Equiv.swap p q).toEmbedding

private def Toggle {ℓ : ℕ} (A : Finset (Cell ℓ)) (p : Cell ℓ) : Finset (Cell ℓ) :=
  if p ∈ A then A.erase p else insert p A

theorem exchange_obstruction : H1 := by
  classical
  intro ℓ ι S tr i p A hp repair bad
  obtain ⟨bal, smaller, others⟩ := repair
  change Safe ((S i).erase p) A at smaller
  change ∀ j, j ≠ i → Safe (S j) A at others
  have fail : ¬ Safe (S i) A := by
    intro ha
    apply bad
    refine ⟨A, bal, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact ha
    · exact others j hj
  have failLeft : ¬ (S i ∩ A).card ≤ 3 := fun h => fail (Or.inl h)
  have failRight : ¬ (S i \ A).card ≤ 3 := fun h => fail (Or.inr h)
  have low : (p ∈ A ∧ ((S i).erase p ∩ A).card ≤ 3) ∨
      (p ∉ A ∧ ((S i).erase p \ A).card ≤ 3) := by
    rcases smaller with h | h
    · left
      refine ⟨?_, h⟩
      by_contra hpa
      rw [erase_inter, erase_eq_of_notMem (fun hm => hpa (mem_inter.mp hm).2)] at h
      exact failLeft h
    · right
      refine ⟨?_, h⟩
      intro hpa
      rw [erase_sdiff_comm, erase_eq_of_notMem (fun hm => (mem_sdiff.mp hm).2 hpa)] at h
      exact failRight h
  refine ⟨⟨bal, smaller, others⟩, ?_, ?_⟩
  · rcases low with ⟨pa, small⟩ | ⟨pa, small⟩
    · left
      refine ⟨pa, ?_⟩
      rw [erase_inter, card_erase_of_mem (mem_inter.mpr ⟨hp, pa⟩)] at small
      omega
    · right
      refine ⟨pa, ?_⟩
      rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.mpr ⟨hp, pa⟩)] at small
      omega
  by_cases shared : ∃ j, j ≠ i ∧ p ∈ S j ∧ ¬ Safe (S j) (Toggle A p)
  · exact Or.inl shared
  right
  intro q block opposite
  have ne : p ≠ q := by
    intro eq
    subst q
    tauto
  let B := Exchange A p q
  have balance : Balanced B := by
    intro b
    have preserve (x : Cell ℓ) : (Equiv.swap p q x).1 = x.1 := by
      rw [Equiv.swap_apply_def]
      split
      · rename_i h
        simpa [h] using block
      · split
        · rename_i h
          simpa [h] using block.symm
        · rfl
    have filters : B.filter (fun x => x.1 = b) =
        (A.filter (fun x => x.1 = b)).map (Equiv.swap p q).toEmbedding := by
      unfold B Exchange
      rw [filter_map]
      congr 1
      ext x
      simp [preserve]
    rw [filters, card_map]
    exact bal b
  have mp : p ∈ B ↔ q ∈ A := by simp [B, Exchange, mem_map_equiv]
  have same (x : Cell ℓ) (xp : x ≠ p) (xq : x ≠ q) : x ∈ B ↔ x ∈ A := by
    simp [B, Exchange, mem_map_equiv, Equiv.swap_apply_def, xp, xq]
  have qout : q ∉ S i := by
    intro h
    exact ne (tr i p hp q h block.symm)
  have good : Safe (S i) B := by
    rcases low with ⟨pa, small⟩ | ⟨pa, small⟩
    · left
      have sub : S i ∩ B ⊆ (S i).erase p ∩ A := by
        intro x hx
        obtain ⟨hs, hb⟩ := mem_inter.mp hx
        have xp : x ≠ p := by
          rintro rfl
          exact (opposite.mp (mp.mp hb)) pa
        have xq : x ≠ q := by
          rintro rfl
          exact qout hs
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨xp, hs⟩, (same x xp xq).mp hb⟩
      exact (card_le_card sub).trans small
    · right
      have sub : S i \ B ⊆ (S i).erase p \ A := by
        intro x hx
        obtain ⟨hs, hb⟩ := mem_sdiff.mp hx
        have xp : x ≠ p := by
          rintro rfl
          exact hb (mp.mpr (opposite.mpr pa))
        have xq : x ≠ q := by
          rintro rfl
          exact qout hs
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨xp, hs⟩, fun ha => hb ((same x xp xq).mpr ha)⟩
      exact (card_le_card sub).trans small
  by_contra! unblocked
  apply bad
  refine ⟨B, balance, fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    exact good
  by_cases hq : q ∈ S j
  · exact unblocked j hj hq
  have toggleGood : Safe (S j) (Toggle A p) := by
    by_cases px : p ∈ S j
    · by_contra h
      exact shared ⟨j, hj, px, h⟩
    · have leftEq : S j ∩ Toggle A p = S j ∩ A := by
        ext x
        by_cases hx : x ∈ S j
        · have xp : x ≠ p := fun e => px (e ▸ hx)
          by_cases hpA : p ∈ A <;> simp [hx, Toggle, hpA, xp]
        · simp [hx]
      have rightEq : S j \ Toggle A p = S j \ A := by
        ext x
        by_cases hx : x ∈ S j
        · have xp : x ≠ p := fun e => px (e ▸ hx)
          by_cases hpA : p ∈ A <;> simp [hx, Toggle, hpA, xp]
        · simp [hx]
      simpa only [Safe, leftEq, rightEq] using others j hj
  have fixed (x : Cell ℓ) (hx : x ∈ S j) : x ∈ B ↔ x ∈ Toggle A p := by
    by_cases hpA : p ∈ A
    · by_cases xp : x = p
      · subst x
        simp [Toggle, hpA, mp, opposite]
      · rw [same x xp (fun e => hq (e ▸ hx))]
        simp [Toggle, hpA, xp]
    · by_cases xp : x = p
      · subst x
        simp [Toggle, hpA, mp, opposite]
      · rw [same x xp (fun e => hq (e ▸ hx))]
        simp [Toggle, hpA, xp]
  have leftEq : S j ∩ B = S j ∩ Toggle A p := by
    ext x
    by_cases h : x ∈ S j
    · simp [h, fixed x h]
    · simp [h]
  have rightEq : S j \ B = S j \ Toggle A p := by
    ext x
    by_cases h : x ∈ S j
    · simp [h, fixed x h]
    · simp [h]
  change Safe (S j) B
  simpa only [Safe, leftEq, rightEq] using toggleGood

end OMA.P_mo_93972_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_93972_R1_H2_R1.H1 :=
  OMA.P_mo_93972_R1_H2_R1_H1.exchange_obstruction
