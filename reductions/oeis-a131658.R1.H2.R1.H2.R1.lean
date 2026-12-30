import OMAReductions.R_oeis_a131658_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a131658_R1_H2_R1_H2_R1

open PowerSeries OMA.S_oeis_a131658
open OMA.S_oeis_a131658 MirrorPrimeExtensions

def H1 : Prop :=
  ∀ n u : ℕ, 300 < n → n ≤ 600 → 2≤n → 0<u → (u : ℚ) = (n.factorial : ℚ)*omegaFactor n →
    ∀ p : ℕ, p.Prime →
      (∃ d : ℕ, (n.factorial : ℚ)*(harmonic n-1) = ((u*p*d : ℕ) : ℚ)) →
        ∃ j : ℕ, 2≤j ∧ ∀ z : ℤ, expCoeff n (u*p) j ≠ (z : ℚ)

def H2 : Prop :=
  ∀ n u : ℕ, 600 < n → 2≤n → 0<u → (u : ℚ) = (n.factorial : ℚ)*omegaFactor n →
    ∀ p : ℕ, p.Prime →
      (∃ d : ℕ, (n.factorial : ℚ)*(harmonic n-1) = ((u*p*d : ℕ) : ℚ)) →
        ∃ j : ℕ, 2≤j ∧ ∀ z : ℤ, expCoeff n (u*p) j ≠ (z : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a131658_R1_H2_R1.H2 := by
  intro h1 h2 n u hlo
  by_cases h : n ≤ 600
  · exact h1 n u hlo h
  · exact h2 n u (Nat.lt_of_not_ge h)

end OMA.R_oeis_a131658_R1_H2_R1_H2_R1
