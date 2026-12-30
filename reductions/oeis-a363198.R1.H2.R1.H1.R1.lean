import OMAReductions.R_oeis_a363198_R1_H2_R1

/-!
Split H1 at f 0 = 300.
-/

namespace OMA.R_oeis_a363198_R1_H2_R1_H1_R1

open OMA.S_oeis_a363198

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → IsA363198 f → ∀ N : ℕ,
    ∃ n, N ≤ n ∧ 3 ∣ f (n - 1) + f (n - 2) + f (n - 3)

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → IsA363198 f → ∀ N : ℕ,
    ∃ n, N ≤ n ∧ 3 ∣ f (n - 1) + f (n - 2) + f (n - 3)

theorem main : H1 → H2 → OMA.R_oeis_a363198_R1_H2_R1.H1 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a363198_R1_H2_R1_H1_R1
