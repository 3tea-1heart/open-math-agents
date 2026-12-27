import OMAReductions.R_oeis_a387385_R1

/-!
Split H2 at xs.length = 10.
-/

namespace OMA.R_oeis_a387385_R1_H2_R1

open OMA.S_oeis_a387385

def H1 : Prop :=
  ∀ xs : List ℕ, xs.length ≤ 10 → 40 < xs.sum → (∀ x ∈ xs, 0 < x) → Admissible (cumSums xs) →
    ∃ p : ℕ, p.Prime ∧ ∀ s ∈ cumSums xs, (p+s).Prime

def H2 : Prop :=
  ∀ xs : List ℕ, 10 < xs.length → 40 < xs.sum → (∀ x ∈ xs, 0 < x) → Admissible (cumSums xs) →
    ∃ p : ℕ, p.Prime ∧ ∀ s ∈ cumSums xs, (p+s).Prime

theorem main : H1 → H2 → OMA.R_oeis_a387385_R1.H2 := by
  intro h1 h2 xs
  by_cases h : xs.length ≤ 10
  · exact h1 xs h
  · exact h2 xs (Nat.lt_of_not_ge h)

end OMA.R_oeis_a387385_R1_H2_R1
