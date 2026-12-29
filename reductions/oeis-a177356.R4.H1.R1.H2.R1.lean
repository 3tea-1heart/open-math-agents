import OMAReductions.R_oeis_a177356_R4_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a177356_R4_H1_R1_H2_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ n z : ℕ, 300 < n → n ≤ 600 → 2 ≤ n → n % 2 = 0 → z < n → z % 2 = 1 →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

def H2 : Prop :=
  ∀ n z : ℕ, 600 < n → 2 ≤ n → n % 2 = 0 → z < n → z % 2 = 1 →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq 2 k x m = 0) →
    ∃ m : ℕ, rumorSeq 2 n z m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R4_H1_R1.H2 := by
  intro h1 h2 n z hlo
  by_cases h : n ≤ 600
  · exact h1 n z hlo h
  · exact h2 n z (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R4_H1_R1_H2_R1
