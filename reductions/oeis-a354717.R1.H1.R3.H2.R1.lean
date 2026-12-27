import OMAReductions.R_oeis_a354717_R1_H1_R3

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H1_R3_H2_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∃ d : ℕ, 0 < d ∧
    ∀ D : ℕ, 0 < D → ∃ L : ℕ, ∀ N ≥ L, ∀ S : Finset ℕ, S.card ^ d ≤ N →
      ∃ E : Finset ℕ, 32*E.card ≤ N ∧ ∀ j < N, j ∉ E →
        ∃ q > D, Nat.Prime q ∧ q ∣ a j ∧ D*q ≤ N ∧ q ∉ S

variable {a : ℕ → ℕ} {i j n m q K k N : ℕ}

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∃ d : ℕ, 0 < d ∧
    ∀ D : ℕ, 0 < D → ∃ L : ℕ, ∀ N ≥ L, ∀ S : Finset ℕ, S.card ^ d ≤ N →
      ∃ E : Finset ℕ, 32*E.card ≤ N ∧ ∀ j < N, j ∉ E →
        ∃ q > D, Nat.Prime q ∧ q ∣ a j ∧ D*q ≤ N ∧ q ∉ S

variable {a : ℕ → ℕ} {i j n m q K k N : ℕ}

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H1_R3.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H1_R3_H2_R1
