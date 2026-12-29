import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1

open OMA.S_oeis_a363381 Finset Polynomial
open Matrix

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → Odd p → ∀ P : Finset Cell, IsPattern p P →
    (∀ a ∈ P, ∀ b ∈ P, a.1-b.1 < (p:ℤ)-1 ∧ a.2-b.2 < (p:ℤ)-1) →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      (p:ℤ) ≤ (a.1-b.1) + (c.2-d.2)

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → Odd p → ∀ P : Finset Cell, IsPattern p P →
    (∀ a ∈ P, ∀ b ∈ P, a.1-b.1 < (p:ℤ)-1 ∧ a.2-b.2 < (p:ℤ)-1) →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      (p:ℤ) ≤ (a.1-b.1) + (c.2-d.2)

theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1
