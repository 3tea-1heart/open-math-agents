import OMAReductions.R_oeis_a362373_R1

/-!
Split H1 at f 0 = 300.
-/

namespace OMA.R_oeis_a362373_R1_H1_R1

open Finset OMA.S_oeis_a362373

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → IsA362373 f → ∀ k : ℕ, 8 ≤ k → Even k → ∃ n : ℕ, f n = k

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → IsA362373 f → ∀ k : ℕ, 8 ≤ k → Even k → ∃ n : ℕ, f n = k

theorem main : H1 → H2 → OMA.R_oeis_a362373_R1.H1 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a362373_R1_H1_R1
