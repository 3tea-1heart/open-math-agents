import OMAReductions.R_oeis_a284785_R1

/-!
Split H4 at f 0 = 300.
-/

namespace OMA.R_oeis_a284785_R1_H4_R1

open OMA.S_oeis_a284785

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → IsLexLeast f → ∀ m : ℕ, Squarefree m → Odd m → 1 < m →
    (∀ x : ℕ, 0 < x → x.primeFactors ≠ m.primeFactors → x ∈ Set.range f) →
    ∀ B : ℕ, ∃ k : ℕ, B < k ∧ m^k ∈ Set.range f

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → IsLexLeast f → ∀ m : ℕ, Squarefree m → Odd m → 1 < m →
    (∀ x : ℕ, 0 < x → x.primeFactors ≠ m.primeFactors → x ∈ Set.range f) →
    ∀ B : ℕ, ∃ k : ℕ, B < k ∧ m^k ∈ Set.range f

theorem main : H1 → H2 → OMA.R_oeis_a284785_R1.H4 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a284785_R1_H4_R1
