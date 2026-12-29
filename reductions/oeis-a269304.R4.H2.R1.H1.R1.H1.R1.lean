import OMAReductions.R_oeis_a269304_R4_H2_R1_H1_R1

/-!
Bisect H1 band (3, 303] at p = 153.
-/

namespace OMA.R_oeis_a269304_R4_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a269304

def H1 : Prop :=
  ∀ p : ℕ, 3 < p → p ≤ 153 → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1

def H2 : Prop :=
  ∀ p : ℕ, 153 < p → p ≤ 303 → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1

theorem main : H1 → H2 → OMA.R_oeis_a269304_R4_H2_R1_H1_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 153
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a269304_R4_H2_R1_H1_R1_H1_R1
