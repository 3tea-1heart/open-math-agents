import OMAReductions.R_Erdos910_erdos_910_parts_i_R3_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R1_H2_R1

open Set Function
open scoped Topology Classical
open Set Function
open scoped Topology Classical
open Set Function
open scoped Classical
open Set Function
open scoped Topology Classical
open Set

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∀ f : Z → ℝ, Continuous f → ¬ Injective f) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ({p : Z | IsPreconnected ({p}ᶜ : Set Z)} : Set Z).Infinite) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial → ∀ f : Z → ℝ, Continuous f → ¬ Injective f) →
    (∀ Z ⊆ X, IsConnected Z → Z.Nontrivial →
      ({p : Z | IsPreconnected ({p}ᶜ : Set Z)} : Set Z).Infinite) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos910_erdos_910_parts_i_R3_H2_R1_H2_R1
