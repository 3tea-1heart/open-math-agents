import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H2_R1

open OMA.S_oeis_a376338

def H1 : Prop :=
  ∀ p a : ℕ, 300 < p → p ≤ 600 → p.Prime → p%8=7 → 3 ≤ a → 4 ∣ a →
    Squarefree ((p^a+1)/2) →
    (∀ b d e : ℕ, 0 < b → 1 < d → Odd d → Odd e → a = b*d*e →
      2 ≤ ((p^(b*d)+1)/(p^b+1)).primeFactors.card) →
    ¬ IsTerm (p^a)

def H2 : Prop :=
  ∀ p a : ℕ, 600 < p → p.Prime → p%8=7 → 3 ≤ a → 4 ∣ a →
    Squarefree ((p^a+1)/2) →
    (∀ b d e : ℕ, 0 < b → 1 < d → Odd d → Odd e → a = b*d*e →
      2 ≤ ((p^(b*d)+1)/(p^b+1)).primeFactors.card) →
    ¬ IsTerm (p^a)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1.H2 := by
  intro h1 h2 p a hlo
  by_cases h : p ≤ 600
  · exact h1 p a hlo h
  · exact h2 p a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R4_H2_R1_H2_R1
