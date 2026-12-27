import OMAReductions.R_mo_458162_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_458162_R1_H2_R1_H2_R1

open OMA.S_mo_458162 (invariants)
open MvPolynomial (C X)

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : Subgroup (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)),
    2 ≤ n → Finite G → G ≠ ⊥ → Algebra.Smooth ℂ (invariants n G) →
    (¬ ∃ (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
         (d : Fin n → ℕ) (ζ : Fin n → ℂ),
      (∀ i, 0 < d i ∧ IsPrimitiveRoot (ζ i) (d i)) ∧
      (∀ g ∈ G, ∃ a : Fin n → ℕ, ∀ i,
        g (e (X i)) = C (ζ i ^ a i) * e (X i)) ∧
      (∀ i, ∃ g ∈ G, ∀ j,
        g (e (X j)) = C (if j = i then ζ i else 1) * e (X j))) →
    Nonempty (invariants n G ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : Subgroup (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)),
    2 ≤ n → Finite G → G ≠ ⊥ → Algebra.Smooth ℂ (invariants n G) →
    (¬ ∃ (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
         (d : Fin n → ℕ) (ζ : Fin n → ℂ),
      (∀ i, 0 < d i ∧ IsPrimitiveRoot (ζ i) (d i)) ∧
      (∀ g ∈ G, ∃ a : Fin n → ℕ, ∀ i,
        g (e (X i)) = C (ζ i ^ a i) * e (X i)) ∧
      (∀ i, ∃ g ∈ G, ∀ j,
        g (e (X j)) = C (if j = i then ζ i else 1) * e (X j))) →
    Nonempty (invariants n G ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)

theorem main : H1 → H2 → OMA.R_mo_458162_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_458162_R1_H2_R1_H2_R1
