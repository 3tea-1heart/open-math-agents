import OMAReductions.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_dade_s_conjecture

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → padicValNat p (Nat.card G) = 1 → TrivialPCore (G := G) p →
    ∀ (S : Sylow p G) (P : Ideal AlgebraicIntegers),
      P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ χ : IrreducibleCharacter G, ¬ p ∣ χ.degree →
      Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ} =
        Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S.toSubgroup : Set G)) //
          InducesToBlock P (Subgroup.normalizer (S.toSubgroup : Set G)) φ χ}

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → ¬ Group.IsSolvable G → ∀ (p : ℕ),
    p.Prime → padicValNat p (Nat.card G) = 1 → TrivialPCore (G := G) p →
    ∀ (S : Sylow p G) (P : Ideal AlgebraicIntegers),
      P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ χ : IrreducibleCharacter G, ¬ p ∣ χ.degree →
      Nat.card {θ : IrreducibleCharacter G // SameBlock P θ χ} =
        Nat.card {φ : IrreducibleCharacter (Subgroup.normalizer (S.toSubgroup : Set G)) //
          InducesToBlock P (Subgroup.normalizer (S.toSubgroup : Set G)) φ χ}

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_wp_dade_s_conjecture_R1_H2_R1_H2_R1_H2_R1
