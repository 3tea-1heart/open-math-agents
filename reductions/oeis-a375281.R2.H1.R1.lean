import OMAReductions.R_oeis_a375281_R2

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a375281_R2_H1_R1

open OMA.S_oeis_a375281 Nat Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsLexEarliest a → ∀ B : ℕ, ∃ b n r : ℕ, B ≤ b ∧
    r ∈ (a n).primeFactors ∧ (a n).primeFactors ⊆ primesLE r ∧
    (primesLE r).card < 2 * (primesLE b).card ∧
    (primesLE b ⊆ (a n).primeFactors ∨ Disjoint (primesLE b) (a n).primeFactors)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsLexEarliest a → ∀ B : ℕ, ∃ b n r : ℕ, B ≤ b ∧
    r ∈ (a n).primeFactors ∧ (a n).primeFactors ⊆ primesLE r ∧
    (primesLE r).card < 2 * (primesLE b).card ∧
    (primesLE b ⊆ (a n).primeFactors ∨ Disjoint (primesLE b) (a n).primeFactors)

theorem main : H1 → H2 → OMA.R_oeis_a375281_R2.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a375281_R2_H1_R1
