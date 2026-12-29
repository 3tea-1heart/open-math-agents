import OMAReductions.R_oeis_a354717_R3

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R3_H1_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ m : ℕ, 1 < m → ∀ S : Set ℕ,
    (∀ p ∈ S, Nat.Prime p) →
    (∀ C : ℕ, ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ S) ∧
      (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p) →
    ∃ p ∈ S, ∃ q ∈ S, ∀ N : ℕ, ∃ k ≥ N, (a (4*k)).Coprime m ∧
      p ∣ a (4*k+1) ∧ q ∣ a (4*k+2)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ m : ℕ, 1 < m → ∀ S : Set ℕ,
    (∀ p ∈ S, Nat.Prime p) →
    (∀ C : ℕ, ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ S) ∧
      (C : ℝ) < ∑ p ∈ P, (1 : ℝ) / p) →
    ∃ p ∈ S, ∃ q ∈ S, ∀ N : ℕ, ∃ k ≥ N, (a (4*k)).Coprime m ∧
      p ∣ a (4*k+1) ∧ q ∣ a (4*k+2)

theorem main : H1 → H2 → OMA.R_oeis_a354717_R3.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R3_H1_R1
