import OMAReductions.R_Erdos910_erdos_910_parts_i_R4

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R4_H1_R1

open Set Topology

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K : Set X, IsCompact K → K.Countable) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K : Set X, IsCompact K → K.Countable) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R4.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos910_erdos_910_parts_i_R4_H1_R1
