import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1

/-!
Split H1 at Nat.card L = 100.
-/

namespace OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wp_dade_s_conjecture

def H1 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (p : ℕ), Nat.card L ≤ 100 → p.Prime →
    padicValNat p (Nat.card L) = 1 →
    ∀ (A : Subgroup L), A.Normal → Nat.card A = p →
    ∀ φ : IrreducibleCharacter L, ¬ p ∣ φ.degree

def H2 : Prop :=
  ∀ (L : Type) [Group L] [Finite L] (p : ℕ), 100 < Nat.card L → p.Prime →
    padicValNat p (Nat.card L) = 1 →
    ∀ (A : Subgroup L), A.Normal → Nat.card A = p →
    ∀ φ : IrreducibleCharacter L, ¬ p ∣ φ.degree

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L _ _ p
  by_cases h : Nat.card L ≤ 100
  · exact h1 L p h
  · exact h2 L p (Nat.lt_of_not_ge h)

end OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H1_R1
