import OMAStatements.S_gillibert_fair_traversal

-- Reduction gillibert-fair-traversal.R2 of Fair traversal conjecture (Hamiltonian paths in vertex-transitive graphs)
-- Credit: @adavidzh

namespace OMA.R_gillibert_fair_traversal_R2
open OMA.S_gillibert_fair_traversal

/-- First half. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V), Nonempty V → G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- Second half. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V), ¬ Nonempty V → G.Connected → IsVertexTransitive G → 2 ≤ Fintype.card V →
      ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
        ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, (P i).IsHamiltonian) ∧
          ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

theorem main : H1 → H2 →
    type_of% @OMA.S_gillibert_fair_traversal.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G hc
  · exact @h2 V _inst1 _inst2 G hc

end OMA.R_gillibert_fair_traversal_R2
