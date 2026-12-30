import OMAReductions.R_oeis_a177356_R1_H1_R3_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a177356_R1_H1_R3_H1_R1_H2_R1

open OMA.S_oeis_a177356 (rumorSeq)

def H1 : Prop :=
  ∀ n x : ℕ, 300 < n → n ≤ 600 → 32 ≤ n → n%4=0 → n%32 ≠ 12 → n%32 ≠ 20 →
    x<n → x%2=1 →
    (∀ k<n, ∀ z<k, ∃ t, rumorSeq 2 k z t=0) →
    ∃ t, rumorSeq 2 n x t=0

def H2 : Prop :=
  ∀ n x : ℕ, 600 < n → 32 ≤ n → n%4=0 → n%32 ≠ 12 → n%32 ≠ 20 →
    x<n → x%2=1 →
    (∀ k<n, ∀ z<k, ∃ t, rumorSeq 2 k z t=0) →
    ∃ t, rumorSeq 2 n x t=0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2 n x hlo
  by_cases h : n ≤ 600
  · exact h1 n x hlo h
  · exact h2 n x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R1_H1_R3_H1_R1_H2_R1
