import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p c : ℕ, 300 < p → p ≤ 600 → p.Prime → 4 ≤ c → Squarefree (p - 2) → 3 ∣ p - 2 →
    Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 →
    p - 1 ≠ Nat.totient (p - 2) * c

def H2 : Prop :=
  ∀ p c : ℕ, 600 < p → p.Prime → 4 ≤ c → Squarefree (p - 2) → 3 ∣ p - 2 →
    Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 →
    p - 1 ≠ Nat.totient (p - 2) * c

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p c hlo
  by_cases h : p ≤ 600
  · exact h1 p c hlo h
  · exact h2 p c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1_H2_R1
