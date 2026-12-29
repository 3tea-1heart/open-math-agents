import OMAReductions.R_oeis_a354717_R1_H2_R3

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H2_R3_H2_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ K : ℕ, ∃ C : ℕ, ∀ R L : ℕ, ∃ N ≥ L,
    ∃ E : ℕ → Finset ℕ, (∑ r ∈ range R, (E r).card) ≤ C*N ∧
      ∀ r < R, ∀ i < N, 4 ≤ i → i%4 ≠ 0 → i ∉ E r →
        ∃ d : ℕ, 1 < d ∧ d ≤ K + 2^r ∧ d ∣ a i ∧
          d ∣ a (if i%4 = 1 then i-2 else i-1)

variable {a : ℕ → ℕ} {m K i d N R : ℕ}

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ K : ℕ, ∃ C : ℕ, ∀ R L : ℕ, ∃ N ≥ L,
    ∃ E : ℕ → Finset ℕ, (∑ r ∈ range R, (E r).card) ≤ C*N ∧
      ∀ r < R, ∀ i < N, 4 ≤ i → i%4 ≠ 0 → i ∉ E r →
        ∃ d : ℕ, 1 < d ∧ d ≤ K + 2^r ∧ d ∣ a i ∧
          d ∣ a (if i%4 = 1 then i-2 else i-1)

variable {a : ℕ → ℕ} {m K i d N R : ℕ}

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R3.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H2_R3_H2_R1
