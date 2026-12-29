import OMAReductions.R_oeis_a176268_R1

namespace OMA.R_oeis_a176268_R1_H1_R1

/-- Empty chain length `L = 0`: certified at `t = T` by the singleton `S = {0}`. -/
def H1 : Prop :=
  ∀ L : ℕ, L = 0 →
    (∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i < L, ¬ q ∣ 2^i*(x+13)-13) →
    ∀ T : ℕ, ∃ t ≥ T, ∃ S : Finset ℕ, L*t^2 < S.card ∧
      ∀ x ∈ S, x ≤ t^3 ∧ ∀ i < L, ∃ p k : ℕ,
        p.Prime ∧ 0 < k ∧ 2^i*(x+13)-13 = p^k

/-- Positive chain lengths `1 ≤ L`. -/
def H2 : Prop :=
  ∀ L : ℕ, 1 ≤ L →
    (∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i < L, ¬ q ∣ 2^i*(x+13)-13) →
    ∀ T : ℕ, ∃ t ≥ T, ∃ S : Finset ℕ, L*t^2 < S.card ∧
      ∀ x ∈ S, x ≤ t^3 ∧ ∀ i < L, ∃ p k : ℕ,
        p.Prime ∧ 0 < k ∧ 2^i*(x+13)-13 = p^k

theorem main : H1 → H2 → OMA.R_oeis_a176268_R1.H1 := by
  intro h1 h2 L hadm T
  by_cases h0 : L = 0
  · exact h1 L h0 hadm T
  · exact h2 L (by omega) hadm T

end OMA.R_oeis_a176268_R1_H1_R1
