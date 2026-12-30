import OMAReductions.R_oeis_a066435_R1_H1_R1_H3_R1

/-!
Refine H2 at e = 600.
-/

namespace OMA.R_oeis_a066435_R1_H1_R1_H3_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ e o : ℕ, 300 < e → e ≤ 600 → 3000<e → 3000<o → 2∣e → o%2=1 → (¬3∣e) →
    3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →
    (∀ a : ℕ, e≠2^a) → (sigma 1 e)%2=0 → (sigma 1 o)%2=0 →
    ¬ ((e=o+15 ∧ sigma 1 e=sigma 1 o+sigma 1 15) ∨
       (o=e+15 ∧ sigma 1 o=sigma 1 e+sigma 1 15))

def H2 : Prop :=
  ∀ e o : ℕ, 600 < e → 3000<e → 3000<o → 2∣e → o%2=1 → (¬3∣e) →
    3/2 < (sigma 1 o : ℚ)/(o : ℚ) → 3≤o.primeFactors.card →
    (∀ a : ℕ, e≠2^a) → (sigma 1 e)%2=0 → (sigma 1 o)%2=0 →
    ¬ ((e=o+15 ∧ sigma 1 e=sigma 1 o+sigma 1 15) ∨
       (o=e+15 ∧ sigma 1 o=sigma 1 e+sigma 1 15))

theorem main : H1 → H2 → OMA.R_oeis_a066435_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 e o hlo
  by_cases h : e ≤ 600
  · exact h1 e o hlo h
  · exact h2 e o (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066435_R1_H1_R1_H3_R1_H2_R1
