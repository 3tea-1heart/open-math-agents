import OMAReductions.R_Erdos910_erdos_910_parts_i_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R2_H2_R1

open Set Topology Filter

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ C ⊆ X, IsCompact C → IsConnected C → C.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ∀ p ∈ Z, ¬ IsTotallyDisconnected (Z \ {p})) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ C ⊆ X, IsCompact C → IsConnected C → C.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ∀ p ∈ Z, ¬ IsTotallyDisconnected (Z \ {p})) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos910_erdos_910_parts_i_R2_H2_R1
