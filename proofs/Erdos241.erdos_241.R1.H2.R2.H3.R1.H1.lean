import OMAReductions.R_Erdos241_erdos_241_R1_H2_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset Filter OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1

private def Distinct3 (A : Finset ℕ) : Prop :=
  ∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v

private def grid (A : Finset ℕ) (q j k : ℕ) : ℕ :=
  (A.filter fun a => q * a ≤ j * k ^ 3).card

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1.H1 := by
  classical
  intro k q j A ha hka hda
  let S := ((Icc 1 (k^3)).powerset).filter fun B =>
    B.card = k ∧ Distinct3 B ∧ grid A q j k ≤ grid B q j k
  have hA : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr ha, hka, hda, le_rfl⟩
  obtain ⟨B, hb, hmin⟩ := S.exists_min_image (fun B => ∑ x ∈ B, x) ⟨A, hA⟩
  obtain ⟨hsub, hkb, hdb, hg⟩ := mem_filter.mp hb
  have hs := mem_powerset.mp hsub
  refine ⟨B, hs, hkb, hdb, ?_, hg⟩
  intro x hx y hy hlt hny hd
  have hn : y ∉ B.erase x := fun h => hny (mem_of_mem_erase h)
  have hc : insert y (B.erase x) ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, hd, hg.trans ?_⟩
    · exact insert_subset (mem_Icc.mpr ⟨hy, hlt.le.trans (mem_Icc.mp (hs hx)).2⟩)
        ((erase_subset _ _).trans hs)
    · rw [card_insert_of_notMem hn, card_erase_add_one hx, hkb]
    · unfold grid
      nth_rw 1 [← insert_erase hx]
      rw [filter_insert, filter_insert]
      have hnx : x ∉ (B.erase x).filter (fun a => q*a ≤ j*k^3) :=
        fun h => notMem_erase _ _ (mem_filter.mp h).1
      have hny' : y ∉ (B.erase x).filter (fun a => q*a ≤ j*k^3) :=
        fun h => hn (mem_filter.mp h).1
      split_ifs with h₁ h₂ h₃
      · simp only [card_insert_of_notMem hnx, card_insert_of_notMem hny', le_refl]
      · exact False.elim (h₂ ((Nat.mul_le_mul_left q hlt.le).trans h₁))
      · rw [card_insert_of_notMem hny']
        omega
      · exact le_rfl
  have hm := hmin _ hc
  rw [sum_insert hn] at hm
  have he := sum_erase_add _ (fun z : ℕ => z) hx
  omega
