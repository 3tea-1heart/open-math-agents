import OMAStatements.S_alspach_hamilton_decomposition_abelian_cayley

-- Reduction alspach-hamilton-decomposition-abelian-cayley.R4 of Alspach's conjecture: Hamilton decompositions of Cayley graphs of abelian groups
-- Credit: @adavidzh

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R4
open OMA.S_alspach_hamilton_decomposition_abelian_cayley

/-- Even residues. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ), k % 2 = 0 → 1 ≤ k → (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k →
        (cayley S).Connected →
          ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
            (∀ i, (c i).IsHamiltonianCycle) ∧
            (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
            (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ), k % 2 ≠ 0 → 1 ≤ k → (0 : A) ∉ S → (∀ s ∈ S, -s ∈ S) → S.card = 2 * k →
        (cayley S).Connected →
          ∃ (u : Fin k → A) (c : ∀ i, (cayley S).Walk (u i) (u i)),
            (∀ i, (c i).IsHamiltonianCycle) ∧
            (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
            (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

theorem main : H1 → H2 →
    type_of% @OMA.S_alspach_hamilton_decomposition_abelian_cayley.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A _inst1 _inst2 _inst3 S k
  by_cases hc : k % 2 = 0
  · exact @h1 A _inst1 _inst2 _inst3 S k hc
  · exact @h2 A _inst1 _inst2 _inst3 S k hc

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R4
