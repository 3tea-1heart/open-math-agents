import OMAReductions.R_oeis_a338347_R1

/-!
Split H3 at s 0 = 300.
-/

namespace OMA.R_oeis_a338347_R1_H3_R1

open OMA.S_oeis_a338347

def H1 : Prop :=
  ∀ s : ℕ → ℕ, s 0 ≤ 300 → IsLexEarliest s → ∀ m : ℕ, 1 < m → ¬ m.Prime →
    (∀ k : ℕ, k < m → 0 < k → ∃ i : ℕ, s i = k) → ∃ i : ℕ, s i = m

def H2 : Prop :=
  ∀ s : ℕ → ℕ, 300 < s 0 → IsLexEarliest s → ∀ m : ℕ, 1 < m → ¬ m.Prime →
    (∀ k : ℕ, k < m → 0 < k → ∃ i : ℕ, s i = k) → ∃ i : ℕ, s i = m

theorem main : H1 → H2 → OMA.R_oeis_a338347_R1.H3 := by
  intro h1 h2 s
  by_cases h : s 0 ≤ 300
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338347_R1_H3_R1
