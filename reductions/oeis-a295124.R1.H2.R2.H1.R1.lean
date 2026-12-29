import OMAReductions.R_oeis_a295124_R1_H2_R2

/-!
Bisect H1 at k = 52.
-/

namespace OMA.R_oeis_a295124_R1_H2_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 52 → Odd k → Squarefree k →
    ∃ q : ℕ, q.Prime ∧ k < q ∧ ∀ d e : ℕ, k = d * e →
      (2 * d + e * q).Prime ∧ (2 * d * q + e).Prime

def H2 : Prop :=
  ∀ k : ℕ, 52 < k → k ≤ 104 → Odd k → Squarefree k →
    ∃ q : ℕ, q.Prime ∧ k < q ∧ ∀ d e : ℕ, k = d * e →
      (2 * d + e * q).Prime ∧ (2 * d * q + e).Prime

theorem main : H1 → H2 → OMA.R_oeis_a295124_R1_H2_R2.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 52
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a295124_R1_H2_R2_H1_R1
