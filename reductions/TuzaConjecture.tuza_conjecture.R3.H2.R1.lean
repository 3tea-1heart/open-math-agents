import OMAReductions.R_TuzaConjecture_tuza_conjecture_R3

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R3_H2_R1

open TuzaConjecture Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V ≤ 10 → (∀ F : SimpleGraph V, F < G → triangleCoverNumber F ≤ 2 * trianglePackingNumber F) →
    (∀ (P S : Finset (Finset V)) (B X : Finset V → Finset V),
      IsTrianglePacking G (P : Set (Finset V)) → P.card = trianglePackingNumber G →
      S ⊆ P → (∀ t ∈ S, B t ⊆ t ∧ (B t).card = 2 ∧ 3 ≤ (X t).card ∧
        ∀ x ∈ X t, x ∉ t ∧ G.IsNClique 3 (insert x (B t)) ∧
          ∀ a ∈ B t, ∀ s ∈ P, a ∈ s → x ∉ s) →
      2 * S.card < P.card) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → (∀ F : SimpleGraph V, F < G → triangleCoverNumber F ≤ 2 * trianglePackingNumber F) →
    (∀ (P S : Finset (Finset V)) (B X : Finset V → Finset V),
      IsTrianglePacking G (P : Set (Finset V)) → P.card = trianglePackingNumber G →
      S ⊆ P → (∀ t ∈ S, B t ⊆ t ∧ (B t).card = 2 ∧ 3 ≤ (X t).card ∧
        ∀ x ∈ X t, x ∉ t ∧ G.IsNClique 3 (insert x (B t)) ∧
          ∀ a ∈ B t, ∀ s ∈ P, a ∈ s → x ∉ s) →
      2 * S.card < P.card) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R3.H2 := by
  intro h1 h2 V _ _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_TuzaConjecture_tuza_conjecture_R3_H2_R1
