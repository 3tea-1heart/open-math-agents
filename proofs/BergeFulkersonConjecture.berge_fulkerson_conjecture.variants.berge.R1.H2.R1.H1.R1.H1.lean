import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1_H1_R1
import Mathlib

open SimpleGraph BergeFulkersonConjecture

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ hcard hcub _ hncol
  by_cases hne : Nonempty V
  · rcases hne with ⟨v⟩
    have hdeg : G.degree v = 3 := hcub v
    have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
    omega
  · haveI : IsEmpty V := not_nonempty_iff.mp hne
    haveI : IsEmpty G.edgeSet := ⟨fun ⟨e, _⟩ => Sym2.ind (fun u _ => isEmptyElim u) e⟩
    exact absurd (SimpleGraph.Colorable.of_isEmpty (G := G.lineGraph) 3) hncol
