import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H1_R1

/-!
Refine H2 at a = 600.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H1_R1_H2_R1

open Finset Real
open ArithmeticFunction (sigma sigma_one_apply isMultiplicative_sigma sigma_one_apply_prime_pow)

def H1 : Prop :=
  ∀ a s : ℕ, 300 < a → a ≤ 600 → 20 ∣ a+1 → Nat.Coprime (2*3*5*7*11*13*19*23*29*37*41) ((a+1)/20) →
    Nat.Coprime 2 s → Nat.Coprime 209715 s → 10^80 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ 185*s^2+10 → sigma 1 (2^a*s^2) ≠ 185*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a s : ℕ, 600 < a → 20 ∣ a+1 → Nat.Coprime (2*3*5*7*11*13*19*23*29*37*41) ((a+1)/20) →
    Nat.Coprime 2 s → Nat.Coprime 209715 s → 10^80 ≤ s.primeFactors.card →
    2^(a+1)-1 ∣ 185*s^2+10 → sigma 1 (2^a*s^2) ≠ 185*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H1_R1.H2 := by
  intro h1 h2 a s hlo
  by_cases h : a ≤ 600
  · exact h1 a s hlo h
  · exact h2 a s (Nat.lt_of_not_ge h)

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H4_R1_H1_R1_H2_R1
