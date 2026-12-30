import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1

-- Reduction Erdos61.erdos_61.R1.H2.R1.H2.R1.H2.R1 of step Erdos61.erdos_61.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1

/-- The boundary case of the prime-graph step: forbidden graphs on exactly six vertices. -/
def H1 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

/-- The remaining prime-graph step: forbidden graphs on at least seven vertices. -/
def H2 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    7 ≤ m →
    (∀ S : Finset (Fin m), 2 ≤ S.card → S.card < m →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m H hm hprime
  by_cases hm6 : m = 6
  · subst m
    exact h1 H hprime
  · exact h2 m H (by omega) hprime

end OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1
