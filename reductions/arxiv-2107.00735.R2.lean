import OMAStatements.S_arxiv_2107_00735

-- Reduction arxiv-2107.00735.R2 of A note on codegrees and Taketa's inequality
-- Credit: @adavidzh

namespace OMA.R_arxiv_2107_00735_R2
open OMA.S_arxiv_2107_00735

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nonempty G → (∃ n : ℕ, derivedSeries G n = ⊥) →
    dl G ≤ (codegrees G).ncard

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Nonempty G → (∃ n : ℕ, derivedSeries G n = ⊥) →
    dl G ≤ (codegrees G).ncard

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2107_00735.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 _inst2
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 _inst2 hc
  · exact @h2 G _inst1 _inst2 hc

end OMA.R_arxiv_2107_00735_R2
