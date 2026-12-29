import OMAReductions.R_Erdos545_erdos_545_R1_H2_R1

-- Reduction Erdos545.erdos_545.R1.H2.R1.H2.R1 of step Erdos545.erdos_545.R1.H2.R1.H2
-- Credit: @adavidzh

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos545_erdos_545_R1_H2_R1_H2_R1

open Filter

/-- Even vertex count. -/
def H1 : Prop := ∀ᶠ edges : ℕ in atTop, ∀ n t : ℕ, t < n → edges = n.choose 2 + t →
  ∀ vertices : ℕ, vertices % 2 = 0 → n + 1 < vertices → vertices ≤ 2 * edges →
    ∀ graph : SimpleGraph (Fin vertices),
      (∀ vertex, 0 < graph.degree vertex) → graph.edgeSet.ncard = edges →
      diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)

/-- Odd vertex count. -/
def H2 : Prop := ∀ᶠ edges : ℕ in atTop, ∀ n t : ℕ, t < n → edges = n.choose 2 + t →
  ∀ vertices : ℕ, vertices % 2 ≠ 0 → n + 1 < vertices → vertices ≤ 2 * edges →
    ∀ graph : SimpleGraph (Fin vertices),
      (∀ vertex, 0 < graph.degree vertex) → graph.edgeSet.ncard = edges →
      diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)

theorem main : H1 → H2 → OMA.R_Erdos545_erdos_545_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with edges he1 he2
  intro n t htn heq vertices hgt hle graph hdeg hedge
  by_cases h : vertices % 2 = 0
  · exact he1 n t htn heq vertices h hgt hle graph hdeg hedge
  · exact he2 n t htn heq vertices h hgt hle graph hdeg hedge

end OMA.R_Erdos545_erdos_545_R1_H2_R1_H2_R1
