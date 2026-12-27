import OMAReductions.R_InverseGalois_inverse_galois_problem_R3

/-!
Split H1 at Nat.card G = 100.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R3_H1_R1

open InverseGalois

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℚ) L) (_ : Algebra ℚ L)
      (_ : IsScalarTower ℚ (RatFunc ℚ) L)
      (_ : FiniteDimensional (RatFunc ℚ) L) (_ : IsGalois (RatFunc ℚ) L),
      Nonempty (G ≃* (L ≃ₐ[RatFunc ℚ] L)) ∧
      ∀ x : L, IsAlgebraic ℚ x → ∃ q : ℚ, algebraMap ℚ L q = x

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → ∃ (L : Type) (_ : Field L) (_ : Algebra (RatFunc ℚ) L) (_ : Algebra ℚ L)
      (_ : IsScalarTower ℚ (RatFunc ℚ) L)
      (_ : FiniteDimensional (RatFunc ℚ) L) (_ : IsGalois (RatFunc ℚ) L),
      Nonempty (G ≃* (L ≃ₐ[RatFunc ℚ] L)) ∧
      ∀ x : L, IsAlgebraic ℚ x → ∃ q : ℚ, algebraMap ℚ L q = x

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R3.H1 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_InverseGalois_inverse_galois_problem_R3_H1_R1
