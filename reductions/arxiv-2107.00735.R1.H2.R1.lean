import OMAReductions.R_arxiv_2107_00735_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_arxiv_2107_00735_R1_H2_R1

open CategoryTheory

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → (∃ n : ℕ, derivedSeries G n = ⊥) →
    3 ≤ OMA.S_arxiv_2107_00735.dl G →
    OMA.S_arxiv_2107_00735.dl G ≤ (OMA.S_arxiv_2107_00735.codegrees G).ncard

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → (∃ n : ℕ, derivedSeries G n = ⊥) →
    3 ≤ OMA.S_arxiv_2107_00735.dl G →
    OMA.S_arxiv_2107_00735.dl G ≤ (OMA.S_arxiv_2107_00735.codegrees G).ncard

theorem main : H1 → H2 → OMA.R_arxiv_2107_00735_R1.H2 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2107_00735_R1_H2_R1
