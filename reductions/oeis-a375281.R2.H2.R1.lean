import OMAReductions.R_oeis_a375281_R2

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a375281_R2_H2_R1

open OMA.S_oeis_a375281 Nat Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsLexEarliest a → ∀ n : ℕ, (a (n+3)).Prime → 7 ≤ a (n+3) →
    ∀ j ∈ ({n, n+1} : Finset ℕ), ∃ b, (a j).primeFactors ∪ primesLE (a (n+3)) = primesLE b

variable {a : ℕ → ℕ} {n p q b r : ℕ}

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsLexEarliest a → ∀ n : ℕ, (a (n+3)).Prime → 7 ≤ a (n+3) →
    ∀ j ∈ ({n, n+1} : Finset ℕ), ∃ b, (a j).primeFactors ∪ primesLE (a (n+3)) = primesLE b

variable {a : ℕ → ℕ} {n p q b r : ℕ}

theorem main : H1 → H2 → OMA.R_oeis_a375281_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a375281_R2_H2_R1
