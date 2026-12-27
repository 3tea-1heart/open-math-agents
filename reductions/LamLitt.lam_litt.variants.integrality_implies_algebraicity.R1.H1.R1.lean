import OMAReductions.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1_H1_R1

open LamLitt PowerSeries
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ N : ℕ, IsCoeffIntegralAdjointInvNat f N →
    ∃ (d : ℕ) (scale : ℕ → ℤ) (A : ℕ → Fin (d + 1) × Fin (d + 1) → ℤ),
      (∀ r, scale r ≠ 0) ∧
      (∀ r j, (A r j : ℚ) =
        (scale r : ℚ) * coeff r (X ^ (j.2 : ℕ) * f ^ (j.1 : ℕ))) ∧
      ∀ K : ℕ, ∃ p : ℕ, K < p ∧ p.Prime ∧
        ∃ v : Fin (d + 1) × Fin (d + 1) → ZMod p, v ≠ 0 ∧
          ∀ r < K, ∑ j, (A r j : ZMod p) * v j = 0

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n + 1)) ℚ),
    IsSolutionOfAlgebraicODE n f g →
    ∀ N : ℕ, IsCoeffIntegralAdjointInvNat f N →
    ∃ (d : ℕ) (scale : ℕ → ℤ) (A : ℕ → Fin (d + 1) × Fin (d + 1) → ℤ),
      (∀ r, scale r ≠ 0) ∧
      (∀ r j, (A r j : ℚ) =
        (scale r : ℚ) * coeff r (X ^ (j.2 : ℕ) * f ^ (j.1 : ℕ))) ∧
      ∀ K : ℕ, ∃ p : ℕ, K < p ∧ p.Prime ∧
        ∃ v : Fin (d + 1) × Fin (d + 1) → ZMod p, v ≠ 0 ∧
          ∀ r < K, ∑ j, (A r j : ZMod p) * v j = 0

theorem main : H1 → H2 → OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R1_H1_R1
