import OMAReductions.R_oeis_a383730_R2

/-!
Split H1 at N = 300.
-/

namespace OMA.R_oeis_a383730_R2_H1_R1

open OMA.S_oeis_a383730

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ n ≥ N, (a n < 0 ∧ 0 < a (n+1)) ∨ (0 < a n ∧ a (n+1) < 0)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ n ≥ N, (a n < 0 ∧ 0 < a (n+1)) ∨ (0 < a n ∧ a (n+1) < 0)

theorem main : H1 → H2 → OMA.R_oeis_a383730_R2.H1 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_oeis_a383730_R2_H1_R1
