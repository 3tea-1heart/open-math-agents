import OMAReductions.R_wp_dade_s_conjecture_R1_H1_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_wp_dade_s_conjecture_R1_H1_R1_H2_R1

open OMA.S_wp_dade_s_conjecture

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → Group.IsSolvable G → ¬ Group.IsNilpotent G → ∀ (p : ℕ),
    p.Prime → padicValNat p (Nat.card G) = 1 → TrivialPCore (G := G) p →
    (∀ C : List (Subgroup G), IsPChain p C → C.length ≤ 1) →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ 1 → alternatingCount p d P χ = 0

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → Group.IsSolvable G → ¬ Group.IsNilpotent G → ∀ (p : ℕ),
    p.Prime → padicValNat p (Nat.card G) = 1 → TrivialPCore (G := G) p →
    (∀ C : List (Subgroup G), IsPChain p C → C.length ≤ 1) →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ 1 → alternatingCount p d P χ = 0

theorem main : H1 → H2 → OMA.R_wp_dade_s_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_wp_dade_s_conjecture_R1_H1_R1_H2_R1
