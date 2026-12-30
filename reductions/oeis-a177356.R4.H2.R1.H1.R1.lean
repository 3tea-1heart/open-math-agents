import OMAReductions.R_oeis_a177356_R4_H2_R1

/-!
Bisect H1 at b = 150.
-/

namespace OMA.R_oeis_a177356_R4_H2_R1_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b n z : ℕ, b ≤ 150 → 3 ≤ b → b ≤ n → 1 < Nat.gcd b n → Nat.gcd b (n + 1) ≤ Nat.gcd b n → z < n →
    (∀ y < n - 1, (b * y) % n ≠ z) →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) →
    ∃ m : ℕ, rumorSeq b n z m = 0

def H2 : Prop :=
  ∀ b n z : ℕ, 150 < b → b ≤ 300 → 3 ≤ b → b ≤ n → 1 < Nat.gcd b n → Nat.gcd b (n + 1) ≤ Nat.gcd b n → z < n →
    (∀ y < n - 1, (b * y) % n ≠ z) →
    (∀ k < n, ∀ x < k, ∃ m : ℕ, rumorSeq b k x m = 0) →
    ∃ m : ℕ, rumorSeq b n z m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R4_H2_R1.H1 := by
  intro h1 h2 b n z hhi
  by_cases h : b ≤ 150
  · exact h1 b n z h
  · exact h2 b n z (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a177356_R4_H2_R1_H1_R1
