import OMAReductions.R_oeis_a241206_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a241206_R2_H2_R1

open OMA.S_oeis_a241206

def H1 : Prop :=
  ∀ k d p : ℕ, k ≤ 300 → 2 ≤ k → ¬ 3 ∣ k → (d = 1 ∨ d = 7) → p.Prime →
    Nat.digits 10 p = List.replicate k d ++ [9] →
    ∃ q, p < q ∧ IsCandidate (k + 1) q

def H2 : Prop :=
  ∀ k d p : ℕ, 300 < k → 2 ≤ k → ¬ 3 ∣ k → (d = 1 ∨ d = 7) → p.Prime →
    Nat.digits 10 p = List.replicate k d ++ [9] →
    ∃ q, p < q ∧ IsCandidate (k + 1) q

theorem main : H1 → H2 → OMA.R_oeis_a241206_R2.H2 := by
  intro h1 h2 k d p
  by_cases h : k ≤ 300
  · exact h1 k d p h
  · exact h2 k d p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a241206_R2_H2_R1
