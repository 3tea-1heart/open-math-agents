import OMAReductions.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a224274

def H1 : Prop :=
  ∀ p e : ℕ, 300 < p → p ≤ 600 → p.Prime → 5 ≤ p → 2 ≤ e →
    ¬ (OMA.S_oeis_a224274.a (p ^ e) ≡ 1 [MOD (p ^ e) ^ 3])

def H2 : Prop :=
  ∀ p e : ℕ, 600 < p → p.Prime → 5 ≤ p → 2 ≤ e →
    ¬ (OMA.S_oeis_a224274.a (p ^ e) ≡ 1 [MOD (p ^ e) ^ 3])

theorem main : H1 → H2 → OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p e hlo
  by_cases h : p ≤ 600
  · exact h1 p e hlo h
  · exact h2 p e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a224274_R1_H2_R1_H2_R1_H1_R1_H2_R1
