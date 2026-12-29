import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Compute the quota endpoints for pools from two small finsets. -/

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ _ A P
  dsimp only
  intro hA hP
  let n := Fintype.card V
  let B := P \ A
  let C := (univ : Finset V) \ (A ∪ B)
  let t : ℤ := (n / 2 : ℕ) - (#A : ℤ)
  change max 0 (t - #C) = 0 ∧ 0 ≤ min (#B : ℤ) t ∧
    (A ⊆ P → min (#B : ℤ) t = #B)
  have hAB : Disjoint A B := disjoint_sdiff
  have hPart : #C + (#A + #B) = n := by
    rw [← card_union_of_disjoint hAB, card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have hB : #B ≤ #P := card_le_card sdiff_subset
  have hn : #P ≤ n / 2 := hP
  have ha : #A ≤ n / 2 := hA
  have ht : 0 ≤ t := by omega
  have hC : t ≤ (#C : ℤ) := by omega
  refine ⟨max_eq_left (by omega), le_min (by omega) ht, ?_⟩
  intro hAP
  have hCard : #B = #P - #A := card_sdiff_of_subset hAP
  have hLe : (#B : ℤ) ≤ t := by
    have := card_le_card hAP
    omega
  exact min_eq_left hLe
