import OMAStatements.S_wp_woodall_s_conjecture

-- Reduction wp-woodall-s-conjecture.R3 of Woodall's conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_woodall_s_conjecture_R3
open OMA.S_wp_woodall_s_conjecture

/-- Even residues. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ), k % 2 = 0 → (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
        ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
          ∀ i j, i ≠ j → Disjoint (J i) (J j)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (k : ℕ), k % 2 ≠ 0 → (∀ S : Finset V, IsDicutSet E S → k ≤ (dicutEdges E S).card) →
        ∃ J : Fin k → Finset (V × V), (∀ i, IsDijoin E (J i)) ∧
          ∀ i j, i ≠ j → Disjoint (J i) (J j)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_woodall_s_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 E k
  by_cases hc : k % 2 = 0
  · exact @h1 V _inst1 _inst2 E k hc
  · exact @h2 V _inst1 _inst2 E k hc

end OMA.R_wp_woodall_s_conjecture_R3
