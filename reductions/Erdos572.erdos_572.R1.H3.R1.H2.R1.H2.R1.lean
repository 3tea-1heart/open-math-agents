import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1_H2_R1

-- Reduction Erdos572.erdos_572.R1.H3.R1.H2.R1.H2.R1 of step Erdos572.erdos_572.R1.H3.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1_H2_R1

open SimpleGraph
open OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 6 ≤ k → ∃ C J : ℕ, 1 ≤ C ∧ ∀ j ≥ J,
    ∃ G : SimpleGraph (Fin (2 ^ j)), ∃ _ : DecidableRel G.Adj,
      (cycleGraph (2 * k)).Free G ∧ (2 ^ j) ^ (k + 1) ≤ C * G.edgeFinset.card ^ k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57b5b5a49077ae96f6364a991846805196b1184a/reductions/Erdos713.erdos_713.parts.i.R3.H3.R1.lean#L106-L135 (via LTS Wiki)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 6 ≤ k → ∃ C J : ℕ, 1 ≤ C ∧ ∀ j ≥ J,
    ∃ G : SimpleGraph (Fin (2 ^ j)), ∃ _ : DecidableRel G.Adj,
      (cycleGraph (2 * k)).Free G ∧ (2 ^ j) ^ (k + 1) ≤ C * G.edgeFinset.card ^ k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57b5b5a49077ae96f6364a991846805196b1184a/reductions/Erdos713.erdos_713.parts.i.R3.H3.R1.lean#L106-L135 (via LTS Wiki)

theorem main : H1 → H2 →
    OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1_H2_R1
