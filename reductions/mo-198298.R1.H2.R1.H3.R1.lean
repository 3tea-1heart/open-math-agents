import OMAReductions.R_mo_198298_R1_H2_R1

/-!
Split H3 by Nat.card K ≤ 10 vs 10 < Nat.card K.
-/

namespace OMA.R_mo_198298_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (α : Type) (x : MonoidAlgebra K (FreeGroup α)), Nat.card K ≤ 10 → 3 ≤ x.coeff.support.card →
    (∃ T : Finset (FreeGroup α), T ⊂ x.coeff.support ∧ T.Nonempty ∧
      (∑ u ∈ T, x.coeff u) = 0) →
    (∀ H : FreeGroup α → ℤ,
      (∀ a b, ∃ t : ℤ, ∀ u ∈ x.coeff.support, H (a*u*b) = H u + t) →
      ∃! j : ℤ, (∑ u ∈ x.coeff.support.filter (fun u => H u = j), x.coeff u) ≠ 0) →
    ∀ (n : ℕ) (y z : Fin n → MonoidAlgebra K (FreeGroup α)), ∑ i, y i * x * z i ≠ 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (α : Type) (x : MonoidAlgebra K (FreeGroup α)), 10 < Nat.card K → 3 ≤ x.coeff.support.card →
    (∃ T : Finset (FreeGroup α), T ⊂ x.coeff.support ∧ T.Nonempty ∧
      (∑ u ∈ T, x.coeff u) = 0) →
    (∀ H : FreeGroup α → ℤ,
      (∀ a b, ∃ t : ℤ, ∀ u ∈ x.coeff.support, H (a*u*b) = H u + t) →
      ∃! j : ℤ, (∑ u ∈ x.coeff.support.filter (fun u => H u = j), x.coeff u) ≠ 0) →
    ∀ (n : ℕ) (y z : Fin n → MonoidAlgebra K (FreeGroup α)), ∑ i, y i * x * z i ≠ 1

theorem main : H1 → H2 → OMA.R_mo_198298_R1_H2_R1.H3 := by
  intro h1 h2 K _ _ α x
  by_cases h : Nat.card K ≤ 10
  · exact h1 K α x h
  · exact h2 K α x (Nat.lt_of_not_ge h)

end OMA.R_mo_198298_R1_H2_R1_H3_R1
