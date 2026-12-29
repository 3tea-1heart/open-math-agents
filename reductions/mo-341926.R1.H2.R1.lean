import OMAReductions.R_mo_341926_R1

/-!
Split H2 on adjacency of vertices 0 and 1 in G.
-/

namespace OMA.R_mo_341926_R1_H2_R1

def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 47), G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → ¬ G.Colorable 11 → ¬ Gᶜ.Colorable 11 →
    G.CliqueFree 5 → ∃ s : Finset (Fin 47), Gᶜ.IsNClique 5 s

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 47), ¬ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ → ¬ G.Colorable 11 → ¬ Gᶜ.Colorable 11 →
    G.CliqueFree 5 → ∃ s : Finset (Fin 47), Gᶜ.IsNClique 5 s

theorem main : H1 → H2 → OMA.R_mo_341926_R1.H2 := by
  intro h1 h2 G
  by_cases h : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩
  · exact h1 G h
  · exact h2 G h

end OMA.R_mo_341926_R1_H2_R1
