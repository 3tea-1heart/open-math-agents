import OMAReductions.R_RingelConjecture_ringel_conjecture_R2_H2_R1

/-!
Split H1 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), Nat.card V ≤ 10 → T.IsTree →
    (¬ ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    ∀ n : ℕ, 6 ≤ n → T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), 10 < Nat.card V → T.IsTree →
    (¬ ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    ∀ n : ℕ, 6 ≤ n → T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

theorem main : H1 → H2 → OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 V _ T
  by_cases h : Nat.card V ≤ 10
  · exact h1 T h
  · exact h2 T (Nat.lt_of_not_ge h)

end OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1_H1_R1
