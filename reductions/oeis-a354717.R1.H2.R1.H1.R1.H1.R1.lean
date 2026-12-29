import OMAReductions.R_oeis_a354717_R1_H2_R1_H1_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ D : ℕ, 0 < D → ∃ A : ℕ, 0 < A ∧
    ∀ R : ℕ, ∃ N ≥ R, ∃ M ≤ N, D * (N-M) ≤ N ∧
      ∃ I : Finset ℕ, N ≤ A * I.card ∧
        ∀ k ∈ I, 0 < k ∧ 4*k+3 < N ∧ M ≤ a (4*k+3) ∧
          ∀ t : ℕ, D * ((Icc 1 t).filter fun j => ¬ (a (4*k)).Coprime j).card ≤ t

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ D : ℕ, 0 < D → ∃ A : ℕ, 0 < A ∧
    ∀ R : ℕ, ∃ N ≥ R, ∃ M ≤ N, D * (N-M) ≤ N ∧
      ∃ I : Finset ℕ, N ≤ A * I.card ∧
        ∀ k ∈ I, 0 < k ∧ 4*k+3 < N ∧ M ≤ a (4*k+3) ∧
          ∀ t : ℕ, D * ((Icc 1 t).filter fun j => ¬ (a (4*k)).Coprime j).card ≤ t

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H2_R1_H1_R1_H1_R1
