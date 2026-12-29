import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H1_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a t s : ℕ, a ≤ 150 → a+1 = 2*t → t.Prime → t%4 = 3 → Nat.Coprime 2 s →
    ¬3 ∣ s → 2 ≤ s.primeFactors.card → (∀ p ∈ s.primeFactors, 2^(a+1)-1 < p) →
    2^(a+1)-1 ∣ 2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*(2^a*s^2)+5

def H2 : Prop :=
  ∀ a t s : ℕ, 150 < a → a ≤ 300 → a+1 = 2*t → t.Prime → t%4 = 3 → Nat.Coprime 2 s →
    ¬3 ∣ s → 2 ≤ s.primeFactors.card → (∀ p ∈ s.primeFactors, 2^(a+1)-1 < p) →
    2^(a+1)-1 ∣ 2*s^2+10 → sigma 1 (2^a*s^2) ≠ 2*(2^a*s^2)+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 a t s hhi
  by_cases h : a ≤ 150
  · exact h1 a t s h
  · exact h2 a t s (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H2_R1_H1_R1_H1_R1
