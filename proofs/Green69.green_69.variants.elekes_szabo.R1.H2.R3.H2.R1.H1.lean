import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @benfavre
-- Averaging over all 3-colourings of the finite union: each index is satisfied by at least
-- a 3^-12 fraction of them (at most 12 constrained points), so some colouring satisfies
-- at least a 3^-12 fraction of the indices.

namespace OMA.COL3

open Finset
open scoped Classical

theorem thm : ∀ (α ι : Type) (I : Finset ι) (X Y Z : ι → Finset α),
    (∀ i ∈ I, #(X i) ≤ 4 ∧ #(Y i) ≤ 4 ∧ #(Z i) ≤ 4 ∧
      Disjoint (X i) (Y i) ∧ Disjoint (X i) (Z i) ∧ Disjoint (Y i) (Z i)) →
    ∃ f : α → Fin 3, #I ≤ 3 ^ 12 * #(I.filter fun i =>
      (∀ a ∈ X i, f a = 0) ∧ (∀ a ∈ Y i, f a = 1) ∧ (∀ a ∈ Z i, f a = 2)) := by
  intro α ι I X Y Z hI
  let S : Finset α := I.biUnion (fun i => X i ∪ Y i ∪ Z i)
  let ext : (S → Fin 3) → α → Fin 3 := fun f a => if h : a ∈ S then f ⟨a, h⟩ else 0
  let sat : ι → (S → Fin 3) → Prop := fun i f =>
    (∀ a ∈ X i, ext f a = 0) ∧ (∀ a ∈ Y i, ext f a = 1) ∧ (∀ a ∈ Z i, ext f a = 2)
  have hS : ∀ i ∈ I, ∀ a, a ∈ X i ∪ Y i ∪ Z i → a ∈ S := by
    intro i hi a ha
    exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
  -- each index is satisfied by many colourings
  have each : ∀ i ∈ I, 3 ^ #S ≤ 3 ^ 12 * #(univ.filter (fun f : S → Fin 3 => sat i f)) := by
    intro i hi
    obtain ⟨hX, hY, hZ, dXY, dXZ, dYZ⟩ := hI i hi
    let T : Finset α := X i ∪ Y i ∪ Z i
    have hT : #T ≤ 12 := by
      have h1 := Finset.card_union_le (X i ∪ Y i) (Z i)
      have h2 := Finset.card_union_le (X i) (Y i)
      show #(X i ∪ Y i ∪ Z i) ≤ 12
      omega
    let col : α → Fin 3 := fun x => if x ∈ X i then 0 else if x ∈ Y i then 1 else 2
    let φ : ({a : S // a.1 ∉ T} → Fin 3) → (S → Fin 3) := fun h a =>
      if hT : a.1 ∈ T then col a.1 else h ⟨a, hT⟩
    have φinj : Function.Injective φ := by
      intro h h' e
      funext b
      have := congrFun e b.1
      simp only [φ, dif_neg b.2] at this
      exact this
    have φsat : ∀ h, sat i (φ h) := by
      intro h
      have key : ∀ a (ha : a ∈ T), ext (φ h) a = col a := by
        intro a ha
        have haS : a ∈ S := hS i hi a ha
        simp only [ext, dif_pos haS, φ, dif_pos ha]
      refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · rw [key a (by simp [T, ha])]; simp [col, ha]
      · have hnX : a ∉ X i := Finset.disjoint_right.mp dXY ha
        rw [key a (by simp [T, ha])]; simp [col, ha, hnX]
      · have hnX : a ∉ X i := Finset.disjoint_right.mp dXZ ha
        have hnY : a ∉ Y i := Finset.disjoint_right.mp dYZ ha
        rw [key a (by simp [T, ha])]; simp [col, hnX, hnY]
    have hcard : Fintype.card ({a : S // a.1 ∉ T} → Fin 3) ≤
        #(univ.filter (fun f : S → Fin 3 => sat i f)) := by
      rw [← Finset.card_univ]
      apply Finset.card_le_card_of_injOn φ
      · intro h _
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact φsat h
      · intro h _ h' _ e; exact φinj e
    have hsplit : Fintype.card S ≤ Fintype.card {a : S // a.1 ∉ T} + 12 := by
      have e := Fintype.card_subtype_compl (fun a : S => a.1 ∈ T)
      have hle : Fintype.card {a : S // a.1 ∈ T} ≤ #T := by
        rw [← Fintype.card_coe T]
        apply Fintype.card_le_of_injective (fun a => (⟨a.1.1, a.2⟩ : T))
        intro a b hab
        apply Subtype.ext; apply Subtype.ext
        simpa using congrArg Subtype.val hab
      have hle2 : Fintype.card {a : S // a.1 ∈ T} ≤ Fintype.card S :=
        Fintype.card_subtype_le _
      omega
    rw [Fintype.card_fun, Fintype.card_fin] at hcard
    have hSc : Fintype.card S = #S := Fintype.card_coe S
    calc 3 ^ #S ≤ 3 ^ (Fintype.card {a : S // a.1 ∉ T} + 12) := by
          rw [← hSc]; exact Nat.pow_le_pow_right (by norm_num) hsplit
      _ = 3 ^ 12 * 3 ^ Fintype.card {a : S // a.1 ∉ T} := by ring
      _ ≤ 3 ^ 12 * #(univ.filter (fun f : S → Fin 3 => sat i f)) :=
          Nat.mul_le_mul_left _ hcard
  -- double counting
  have dc : ∑ f : S → Fin 3, #(I.filter (fun i => sat i f)) =
      ∑ i ∈ I, #(univ.filter (fun f : S → Fin 3 => sat i f)) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  by_contra hne
  push Not at hne
  have hlt : ∀ f : S → Fin 3, 3 ^ 12 * #(I.filter (fun i => sat i f)) < #I := by
    intro f
    exact hne (ext f)
  have h1 : ∑ f : S → Fin 3, 3 ^ 12 * #(I.filter (fun i => sat i f)) <
      ∑ _f : S → Fin 3, #I :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hlt f)
  rw [← Finset.mul_sum, dc, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, smul_eq_mul, Finset.mul_sum] at h1
  have h2 : ∑ _i ∈ I, 3 ^ #S ≤ ∑ i ∈ I, 3 ^ 12 * #(univ.filter (fun f : S → Fin 3 => sat i f)) :=
    Finset.sum_le_sum each
  rw [Finset.sum_const, smul_eq_mul] at h2
  linarith

end OMA.COL3

theorem OMA.solution : OMA.R_Green69_green_69_variants_elekes_szabo_R1_H2_R3_H2_R1.H1 := OMA.COL3.thm
