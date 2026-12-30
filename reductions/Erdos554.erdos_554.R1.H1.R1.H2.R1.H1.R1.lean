import OMAReductions.R_Erdos554_erdos_554_R1_H1_R1_H2_R1

/-!
Bisect H1 band (0, 10] at m = 5.
-/

namespace OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H1_R1

open Filter SimpleGraph
open scoped Topology

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 5 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * multicolourGraphRamsey k (cycleGraph 7) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

def H2 : Prop :=
  ∀ m : ℕ, 5 < m → m ≤ 10 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * multicolourGraphRamsey k (cycleGraph 7) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 5
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1_H1_R1
