import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1

/-! The two nonedge unions bound each outside vertex's degree and its outside degree together. -/

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro hTF hEdge hUnion u v huv
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  have hDisj : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb =>
    not_adj_of_cliqueFree_three hTF ha hb.symm huv
  have hSize : R.ncard + (A.ncard + B.ncard) = Fintype.card V := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (A ∪ B))
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_union_eq hDisj] at h
  have unionCard (S T : Set V) :
      (S ∪ T).ncard = S.ncard + (T \ S).ncard := by
    have hEq : S ∪ (T \ S) = S ∪ T := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    rw [← hEq, Set.ncard_union_eq Set.disjoint_sdiff_right]
  have outside (x : V) (hx : x ∈ R) :
      (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard + (2 - Fintype.card V % 2) ≤ R.ncard := by
    let X := G.neighborSet x
    have hxu : ¬ G.Adj u x := fun h => hx.2 (Or.inl h)
    have hxv : ¬ G.Adj v x := fun h => hx.2 (Or.inr h)
    have hA := hUnion u x hxu
    have hB := hUnion v x hxv
    change 2 * (A ∪ X).ncard < Fintype.card V at hA
    change 2 * (B ∪ X).ncard < Fintype.card V at hB
    rw [unionCard] at hA hB
    have hCover : (X \ A) ∪ (X \ B) = X := by
      ext w
      constructor
      · rintro (hw | hw) <;> exact hw.1
      · intro hw
        by_cases ha : w ∈ A
        · exact Or.inr ⟨hw, fun hb => Set.disjoint_left.mp hDisj ha hb⟩
        · exact Or.inl ⟨hw, ha⟩
    have hInter : (X \ A) ∩ (X \ B) = X ∩ R := by
      ext w
      simp only [R, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_union, true_and]
      tauto
    have hAdd := Set.ncard_union_add_ncard_inter (X \ A) (X \ B)
    rw [hCover, hInter] at hAdd
    change X.ncard + (X ∩ R).ncard + (2 - Fintype.card V % 2) ≤ R.ncard
    omega
  refine ⟨outside, ?_⟩
  intro x hx y hy hxy
  have hX := outside x hx
  have hY := outside y hy
  have hXY := hEdge x y hxy
  change Fintype.card V ≤ 2 * ((G.neighborSet x).ncard + (G.neighborSet y).ncard) at hXY
  change (Fintype.card V + 1) / 2 + (G.neighborSet x ∩ R).ncard + (G.neighborSet y ∩ R).ncard +
    2 * (2 - Fintype.card V % 2) ≤ 2 * R.ncard
  omega
