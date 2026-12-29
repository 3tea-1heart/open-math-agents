import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H1_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H3_R1

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1
open OMA.R_wp_hodge_conjecture_R1_H3_R1 (projAlg_linSection)
open Set
open scoped BigOperators

def H1 : Prop :=
  ∀ (n d : ℕ), n ≤ 300 → ∀ (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    ∀ (j : ℕ) (L : Chain j (HSpace n) →ₗ[ℚ] ℚ),
      (∀ b, ChainIn X b → L (boundary j b) = 0) →
      (∀ a, ChainIn T a → L a = 0) →
      ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ u, ChainIn (X ∩ V) u → IsCycle u → L u = 0

def H2 : Prop :=
  ∀ (n d : ℕ), 300 < n → ∀ (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    ∀ (j : ℕ) (L : Chain j (HSpace n) →ₗ[ℚ] ℚ),
      (∀ b, ChainIn X b → L (boundary j b) = 0) →
      (∀ a, ChainIn T a → L a = 0) →
      ∃ V, IsOpen V ∧ T ⊆ V ∧ ∀ u, ChainIn (X ∩ V) u → IsCycle u → L u = 0

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 n d
  by_cases h : n ≤ 300
  · exact h1 n d h
  · exact h2 n d (Nat.lt_of_not_ge h)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H1_R1_H3_R1
