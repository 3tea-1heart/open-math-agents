import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

open SimpleGraph TuzaConjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (¬ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      ∃ f : Fin m ⊕ Fin n ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → 5 ≤ trianglePackingNumber G →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (¬ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      ∃ f : Fin m ⊕ Fin n ≃ V, ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
