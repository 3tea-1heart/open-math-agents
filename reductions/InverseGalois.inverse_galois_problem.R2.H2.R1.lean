import OMAReductions.R_InverseGalois_inverse_galois_problem_R2

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R2_H2_R1

open InverseGalois IntermediateField

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → ¬ IsCyclic G →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
      Minimal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) N →
      IsMulCommutative N → (∃ p : ℕ, p.Prime ∧ ∀ x : N, x ^ p = 1) →
      IsRealizable ℚ (G ⧸ N) →
      ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
        (_ : IsGalois ℚ L) (π : (L ≃ₐ[ℚ] L) →* G), Function.Surjective π

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → ¬ IsCyclic G →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
      Minimal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) N →
      IsMulCommutative N → (∃ p : ℕ, p.Prime ∧ ∀ x : N, x ^ p = 1) →
      IsRealizable ℚ (G ⧸ N) →
      ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
        (_ : IsGalois ℚ L) (π : (L ≃ₐ[ℚ] L) →* G), Function.Surjective π

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R2.H2 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_InverseGalois_inverse_galois_problem_R2_H2_R1
