import OMAReductions.R_oeis_a354717_R1_H2_R1_H1_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ D : ℕ, 0 < D →
    ∃ C : ℕ, 0 < C ∧ ∃ L : ℕ, ∀ N ≥ L, ∃ E : Finset ℕ, D * E.card ≤ N ∧
      ∀ k : ℕ, 4*k+3 < N → k ∉ E → a (4*k+1) < C*N ∧ a (4*k+2) < C*N

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ D : ℕ, 0 < D →
    ∃ C : ℕ, 0 < C ∧ ∃ L : ℕ, ∀ N ≥ L, ∃ E : Finset ℕ, D * E.card ≤ N ∧
      ∀ k : ℕ, 4*k+3 < N → k ∉ E → a (4*k+1) < C*N ∧ a (4*k+2) < C*N

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H2_R1_H1_R1_H2_R1
