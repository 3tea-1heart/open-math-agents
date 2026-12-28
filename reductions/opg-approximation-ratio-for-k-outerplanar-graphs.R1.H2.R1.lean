import OMAReductions.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1

/-!
# Split of `opg-approximation-ratio-for-k-outerplanar-graphs.R1.H2` into Treewidth `r = 2` vs `3 ≤ r`

Separates constant-factor polynomial-time edge-disjoint-path approximation for bounded-treewidth
instances (`2 ≤ r`) into series-parallel / treewidth-2 graphs (`r = 2`) and higher bounded
treewidth (`3 ≤ r`).
-/

open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

namespace OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1_H2_R1

/-- Constant-factor polynomial-time routing approximation for treewidth-2 (non-forest) instances. -/
def H1 : Prop :=
  ∃ (C : ℕ) (route : RoutingInput → List (List ℕ)),
    0 < C ∧ Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths route) ∧
      ∀ I : RoutingInput, HasTreewidthAtMost I 2 → ¬ HasTreewidthAtMost I 1 →
        Feasible I (route I) ∧
          ∀ paths : List (List ℕ), Feasible I paths →
            paths.length ≤ C * (route I).length

/-- Constant-factor polynomial-time routing approximation for bounded treewidth `3 ≤ r`. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ (C : ℕ) (route : RoutingInput → List (List ℕ)),
    0 < C ∧ Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodePaths route) ∧
      ∀ I : RoutingInput, HasTreewidthAtMost I r → ¬ HasTreewidthAtMost I 1 →
        Feasible I (route I) ∧
          ∀ paths : List (List ℕ), Feasible I paths →
            paths.length ≤ C * (route I).length

theorem main : H1 → H2 → OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H2 := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2; exact h1
  · exact h2 r (by omega)

end OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1_H2_R1
