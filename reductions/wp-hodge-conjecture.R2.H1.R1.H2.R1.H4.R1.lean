import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H4_R1

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped ENNReal BigOperators
open MvPolynomial Cardinal
open Topology Filter
open MvPolynomial

def H1 : Prop :=
  ∀ (n d : ℕ), n ≤ 300 → ∀ (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    IsClosed T ∧ ∃ V, IsOpen V ∧ T ⊆ V ∧
      ∀ (j : ℕ) (a : Chain j (HSpace n)), ChainIn (X ∩ V) a → IsCycle a →
        ∃ u, ChainIn T u ∧ IsCycle u ∧
          ∃ b, ChainIn X b ∧ boundary j b = a-u

def H2 : Prop :=
  ∀ (n d : ℕ), 300 < n → ∀ (X : Set (HSpace n)), SmoothProj n d X →
    ∀ T : Set (HSpace n), T ⊆ X → ProjAlg n T →
    IsClosed T ∧ ∃ V, IsOpen V ∧ T ⊆ V ∧
      ∀ (j : ℕ) (a : Chain j (HSpace n)), ChainIn (X ∩ V) a → IsCycle a →
        ∃ u, ChainIn T u ∧ IsCycle u ∧
          ∃ b, ChainIn X b ∧ boundary j b = a-u

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1.H4 := by
  intro h1 h2 n d
  by_cases h : n ≤ 300
  · exact h1 n d h
  · exact h2 n d (Nat.lt_of_not_ge h)

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1_H4_R1
