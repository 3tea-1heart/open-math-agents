import OMAReductions.R_mo_149560_R1

/-!
Split H2 by P.natDegree ≤ 3 vs 3 < P.natDegree.
-/

namespace OMA.R_mo_149560_R1_H2_R1

open Polynomial OMA.S_mo_149560

def H1 : Prop :=
  ∀ (P : ℤ[X]), P.natDegree ≤ 3 → P.coeff 0 ≠ 0 → 1 < P.leadingCoeff → Irreducible (P.map (Int.castRingHom ℚ)) →
    (∀ p : ℕ, p.Prime → ¬ IsUnit (P.map (Int.castRingHom (ZMod p)))) →
    ∀ a : ℕ → ℕ,
      (∀ j, 1 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) →
      (∀ N, ∃ j ≥ N, ¬ (partialPolynomial P a j + X ^ (P.natDegree + j + 1)).IsRoot
        (1 - (a j : ℚ))) →
      ∃ N k : ℕ, 0 < k ∧ ∀ j ≥ N, a (j + k) = a j

def H2 : Prop :=
  ∀ (P : ℤ[X]), 3 < P.natDegree → P.coeff 0 ≠ 0 → 1 < P.leadingCoeff → Irreducible (P.map (Int.castRingHom ℚ)) →
    (∀ p : ℕ, p.Prime → ¬ IsUnit (P.map (Int.castRingHom (ZMod p)))) →
    ∀ a : ℕ → ℕ,
      (∀ j, 1 < a j ∧ Irreducible (partialPolynomial P a (j + 1)) ∧
        ∀ b : ℕ, 0 < b → b < a j →
          ¬ Irreducible (partialPolynomial P a j + C (b : ℚ) * X ^ (P.natDegree + j + 1))) →
      (∀ N, ∃ j ≥ N, ¬ (partialPolynomial P a j + X ^ (P.natDegree + j + 1)).IsRoot
        (1 - (a j : ℚ))) →
      ∃ N k : ℕ, 0 < k ∧ ∀ j ≥ N, a (j + k) = a j

theorem main : H1 → H2 → OMA.R_mo_149560_R1.H2 := by
  intro h1 h2 P
  by_cases h : P.natDegree ≤ 3
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_mo_149560_R1_H2_R1
