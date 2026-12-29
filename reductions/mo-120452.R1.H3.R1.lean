import OMAReductions.R_mo_120452_R1

/-!
Split H3 at Fintype.card I = 10.
-/

namespace OMA.R_mo_120452_R1_H3_R1

open OMA.S_mo_120452

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ), Fintype.card I ≤ 10 → IsFiniteTypeCartan A d → (∃ i j : I, i ≠ j) → q ≠ 0 →
    (∀ n : ℕ, 0 < n → q ^ n ≠ 1) →
    ∃ ρ : BraidGroup A →* (Uq A d q ≃ₐ[ℂ] Uq A d q),
      IsLusztigAction A d q ρ ∧ Function.Injective ρ

def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (d : I → ℕ) (q : ℂ), 10 < Fintype.card I → IsFiniteTypeCartan A d → (∃ i j : I, i ≠ j) → q ≠ 0 →
    (∀ n : ℕ, 0 < n → q ^ n ≠ 1) →
    ∃ ρ : BraidGroup A →* (Uq A d q ≃ₐ[ℂ] Uq A d q),
      IsLusztigAction A d q ρ ∧ Function.Injective ρ

theorem main : H1 → H2 → OMA.R_mo_120452_R1.H3 := by
  intro h1 h2 I _ _ A d q
  by_cases h : Fintype.card I ≤ 10
  · exact h1 I A d q h
  · exact h2 I A d q (Nat.lt_of_not_ge h)

end OMA.R_mo_120452_R1_H3_R1
