import OMAReductions.R_arxiv_2406_16647_R1

namespace OMA.R_arxiv_2406_16647_R1_H2_R1

open OMA.S_arxiv_2406_16647

/-- Edgeless pattern graphs `H.2 = ⊥` on `4 ≤ H.1` vertices: unconditional Erdős-Pósa property with `p _ = 0`. -/
def H1 : Prop :=
  ∀ H : FiniteGraph, 4 ≤ H.1 → H.2 = ⊥ →
    ∃ p : FiniteGraph → ℕ,
      (∀ A B, IsMinor A B → p A ≤ p B) ∧
      ∀ C : Set FiniteGraph, MinorClosed C →
        (HasErdosPosaProperty H C ↔ ∃ b : ℕ, ∀ G ∈ C, p G ≤ b)

/-- Pattern graphs `4 ≤ H.1` with at least one edge (`H.2 ≠ ⊥`). -/
def H2 : Prop :=
  ∀ H : FiniteGraph, 4 ≤ H.1 → H.2 ≠ ⊥ →
    ∃ p : FiniteGraph → ℕ,
      (∀ A B, IsMinor A B → p A ≤ p B) ∧
      ∀ C : Set FiniteGraph, MinorClosed C →
        (HasErdosPosaProperty H C ↔ ∃ b : ℕ, ∀ G ∈ C, p G ≤ b)

theorem main : H1 → H2 → OMA.R_arxiv_2406_16647_R1.H2 := by
  classical
  intro h1 h2 H h4
  by_cases hbot : H.2 = ⊥
  · exact h1 H h4 hbot
  · exact h2 H h4 hbot

end OMA.R_arxiv_2406_16647_R1_H2_R1
