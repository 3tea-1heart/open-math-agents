import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3_H2_R1

open Polynomial IntermediateField

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal], Nat.card G ≤ 100 → N ≠ ⊥ → (∀ a b : N, a * b = b * a) →
    (∀ J : Subgroup G, J.Normal → J ≠ ⊥ → J ≤ N → J = N) →
    (∀ M : Subgroup G, N ⊔ M = ⊤ → M = ⊤) →
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* (G ⧸ N)), Function.Surjective π) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (f : Gal(L/ℚ) →* G),
      Function.Surjective ((QuotientGroup.mk' N).comp f)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal], 100 < Nat.card G → N ≠ ⊥ → (∀ a b : N, a * b = b * a) →
    (∀ J : Subgroup G, J.Normal → J ≠ ⊥ → J ≤ N → J = N) →
    (∀ M : Subgroup G, N ⊔ M = ⊤ → M = ⊤) →
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* (G ⧸ N)), Function.Surjective π) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (f : Gal(L/ℚ) →* G),
      Function.Surjective ((QuotientGroup.mk' N).comp f)

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 G _ _ N _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G N h
  · exact h2 G N (Nat.lt_of_not_ge h)

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3_H2_R1
