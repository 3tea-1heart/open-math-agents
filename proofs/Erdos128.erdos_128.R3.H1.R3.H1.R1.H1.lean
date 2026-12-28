import OMAReductions.R_Erdos128_erdos_128_R3_H1_R3_H1_R1

/-!
Step Erdos128.erdos_128.R3.H1.R3.H1.R1.H1:
The equivalence Fin 3 x Fin k -> V forces Fintype.card V = 3 * k. Combined with
4 | Fintype.card V and Fintype.card V <= 10, this forces Fintype.card V = 0, so
the empty set S witnesses the required cardinality and induced-edge bounds.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R3_H1_R1.H1 := by
  intro V _ G hle _ h4 _ _ _ _ _ heq
  rcases heq with ⟨k, e, _⟩
  have hcard : Fintype.card V = 3 * k := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hzero : Fintype.card V = 0 := by
    rcases h4 with ⟨m, hm⟩
    omega
  refine ⟨∅, by omega, ?_⟩
  have hempty : (G.induce (∅ : Set V)).edgeSet = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro _
    induction x using Sym2.ind with
    | _ a b => exact a.2
  rw [hempty, Set.ncard_empty]
  omega
