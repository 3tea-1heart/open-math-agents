import OMAReductions.R_arxiv_1812_06288_R1

-- Step H2 of reduction arxiv-1812.06288.R1 (reductions/arxiv-1812.06288.R1.lean)

/-!
Double counting. Every ordered pair `(x, y)` of distinct points lies on its own line
`line x y`, so the ordered pairs sent to a fixed line `L` are ordered pairs of distinct points
of `L`; there are at most `|L| (|L| - 1) ≤ r` of them. Summing over the lines gives
`n (n - 1) ≤ |lines| · r`.
-/

namespace OMA_arxiv_1812_06288_R1_H2

open OMA.S_arxiv_1812_06288

theorem h2_proof : OMA.R_arxiv_1812_06288_R1.H2 := by
  intro V _ _ r hr
  classical
  have hx : ∀ x y : V, x ∈ line x y := fun x y => Or.inl (by simp)
  have hy : ∀ x y : V, y ∈ line x y := fun x y => Or.inr (Or.inr (by simp))
  let P : Finset (V × V) := (Finset.univ : Finset V).offDiag
  let g : V × V → Set V := fun p => line p.1 p.2
  have hlines : lines V = ↑(P.image g) := by
    ext L
    simp only [lines, Finset.coe_image, Set.mem_image, Finset.mem_coe, P,
      Finset.mem_offDiag, Finset.mem_univ, true_and, g, Prod.exists]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      exact ⟨x, y, hxy, rfl⟩
    · rintro ⟨x, y, hxy, rfl⟩
      exact ⟨x, y, hxy, rfl⟩
  have hP : P.card = Fintype.card V * (Fintype.card V - 1) := by
    simp only [P, Finset.offDiag_card, Finset.card_univ]
    rw [Nat.mul_sub_one]
  have hfib : ∀ L ∈ P.image g, (P.filter fun p => g p = L).card ≤ r := by
    intro L hL
    obtain ⟨⟨x0, y0⟩, hp0, rfl⟩ := Finset.mem_image.mp hL
    have hne : x0 ≠ y0 := (Finset.mem_offDiag.mp hp0).2.2
    let T : Finset V := Finset.univ.filter (· ∈ line x0 y0)
    have hT : (line x0 y0).ncard = T.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext z
      simp [T]
    have hsub : (P.filter fun p => g p = g (x0, y0)) ⊆ T.offDiag := by
      intro p hp
      obtain ⟨hpP, hpg⟩ := Finset.mem_filter.mp hp
      have hne' : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hpP).2.2
      have h1 : p.1 ∈ line x0 y0 := by
        have := hx p.1 p.2
        simp only [g] at hpg
        rwa [hpg] at this
      have h2 : p.2 ∈ line x0 y0 := by
        have := hy p.1 p.2
        simp only [g] at hpg
        rwa [hpg] at this
      simp [T, Finset.mem_offDiag, h1, h2, hne']
    calc (P.filter fun p => g p = g (x0, y0)).card ≤ T.offDiag.card := Finset.card_le_card hsub
      _ = T.card * (T.card - 1) := by rw [Finset.offDiag_card, Nat.mul_sub_one]
      _ ≤ r := by rw [← hT]; exact hr x0 y0 hne
  have key := Finset.card_le_mul_card_image P r hfib
  rw [hlines, Set.ncard_coe_finset, ← hP, mul_comm]
  exact key

end OMA_arxiv_1812_06288_R1_H2

theorem OMA.solution : OMA.R_arxiv_1812_06288_R1.H2 :=
  OMA_arxiv_1812_06288_R1_H2.h2_proof
