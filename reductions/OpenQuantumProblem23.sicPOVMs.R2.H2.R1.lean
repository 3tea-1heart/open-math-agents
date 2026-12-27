import OMAReductions.R_OpenQuantumProblem23_sicPOVMs_R2

/-!
Split H2 at d = 304.
-/

namespace OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1

open OpenQuantumProblem23
open scoped BigOperators

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 304 → d ≠ 8 → HasSICPOVM d

def H2 : Prop :=
  ∀ d : ℕ, 304 < d → d ≠ 8 → HasSICPOVM d

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem23_sicPOVMs_R2.H2 := by
  intro h1 h2 d hn
  by_cases h : d ≤ 304
  · exact h1 d hn h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_OpenQuantumProblem23_sicPOVMs_R2_H2_R1
