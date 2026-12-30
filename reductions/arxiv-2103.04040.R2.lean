import OMAStatements.S_arxiv_2103_04040

-- Reduction arxiv-2103.04040.R2 of Generalized bases of finite groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_2103_04040_R2
open OMA.S_arxiv_2103_04040

/-- Even residues. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p % 2 = 0 → p.Prime →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsPBase p Δ

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p % 2 ≠ 0 → p.Prime →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ IsPBase p Δ

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2103_04040.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 _inst2 p
  by_cases hc : p % 2 = 0
  · exact @h1 G _inst1 _inst2 p hc
  · exact @h2 G _inst1 _inst2 p hc

end OMA.R_arxiv_2103_04040_R2
