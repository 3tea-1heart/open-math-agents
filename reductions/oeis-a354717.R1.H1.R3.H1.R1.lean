import OMAReductions.R_oeis_a354717_R1_H1_R3

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H1_R3_H1_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧
    ∀ R : ℕ, ∃ N ≥ R, ∃ S : Finset ℕ, S.card ^ d ≤ N ∧
      ∀ q : ℕ, Nat.Prime q → (∃ I : Finset ℕ, k ≤ I.card ∧ ∀ i ∈ I,
        4 ≤ i ∧ i < N ∧ i%4 ≠ 0 ∧
        Nat.gcd (a (if i%4 = 1 then i-2 else i-1)) (a i) = q ∧
        Nat.gcd (a i) (a (if i%4 = 3 then i+2 else i+1)) = q) → q ∈ S

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧
    ∀ R : ℕ, ∃ N ≥ R, ∃ S : Finset ℕ, S.card ^ d ≤ N ∧
      ∀ q : ℕ, Nat.Prime q → (∃ I : Finset ℕ, k ≤ I.card ∧ ∀ i ∈ I,
        4 ≤ i ∧ i < N ∧ i%4 ≠ 0 ∧
        Nat.gcd (a (if i%4 = 1 then i-2 else i-1)) (a i) = q ∧
        Nat.gcd (a i) (a (if i%4 = 3 then i+2 else i+1)) = q) → q ∈ S

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H1_R3.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H1_R3_H1_R1
