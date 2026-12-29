import OMAReductions.R_wpc_list_edge_colouring_conjecture_R1_H1_R1

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_wpc_list_edge_colouring_conjecture_R1_H1_R1_H2_R1

open OMA.S_wpc_list_edge_colouring_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V), Fintype.card V ≤ 10 → (∀ e, ¬ (ends e).IsDiag) → (∃ e f, e ≠ f ∧ ends e = ends f) →
    (∀ e f, Relation.ReflTransGen (Adj ends) e f) →
    (∃ label : E → Fin 3, ∀ v k, ∃! e, v ∈ ends e ∧ label e = k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = 3) →
      (Finset.univ.biUnion L).card < Fintype.card E →
      3 < (Finset.univ.biUnion L).card →
      (∀ a b, (∃ e, a ∈ L e) → (∃ e, b ∈ L e) → ∃ e, a ∈ L e ∧ b ∈ L e) →
      ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V), 10 < Fintype.card V → (∀ e, ¬ (ends e).IsDiag) → (∃ e f, e ≠ f ∧ ends e = ends f) →
    (∀ e f, Relation.ReflTransGen (Adj ends) e f) →
    (∃ label : E → Fin 3, ∀ v k, ∃! e, v ∈ ends e ∧ label e = k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = 3) →
      (Finset.univ.biUnion L).card < Fintype.card E →
      3 < (Finset.univ.biUnion L).card →
      (∀ a b, (∃ e, a ∈ L e) → (∃ e, b ∈ L e) → ∃ e, a ∈ L e ∧ b ∈ L e) →
      ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

theorem main : H1 → H2 → OMA.R_wpc_list_edge_colouring_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 V E _ _ ends
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E ends h
  · exact h2 V E ends (Nat.lt_of_not_ge h)

end OMA.R_wpc_list_edge_colouring_conjecture_R1_H1_R1_H2_R1
