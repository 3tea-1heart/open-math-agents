import OMAReductions.R_oeis_a092938_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a092938_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → 2 * 10^18 < 6*k+1 → (6*k+1).Prime → ¬ (12*k-1).Prime →
    ∃ d : ℕ, 0 < d ∧ d < k ∧ (6*(k-d)+1).Prime ∧ (6*(k+d)+1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → 2 * 10^18 < 6*k+1 → (6*k+1).Prime → ¬ (12*k-1).Prime →
    ∃ d : ℕ, 0 < d ∧ d < k ∧ (6*(k-d)+1).Prime ∧ (6*(k+d)+1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1_H1_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a092938_R1_H1_R1_H2_R1
