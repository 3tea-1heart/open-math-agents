import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R1_H2_R1
import Mathlib

-- Credit: @jacksundaynature
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/39484

open SimpleGraph in
theorem OMA.sumner_acyc {W : Type} (D : Digraph W) (T : SimpleGraph W) (hT : T.IsAcyclic)
    (hO : D.IsOrientation T) (u v : W) (huv : D.Adj u v) :
    ¬ Relation.ReflTransGen D.Adj v u := by
  intro hR
  have hb : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT (hO.1 u v huv)
  rw [isBridge_iff] at hb
  have key : ∀ x, Relation.ReflTransGen D.Adj v x →
      (T.deleteEdges {s(u, v)}).Reachable v x ∨ (T.deleteEdges {s(u, v)}).Reachable v u := by
    intro x hx
    induction hx with
    | refl => exact Or.inl (Reachable.refl _)
    | @tail b c _ hxy ih =>
      rcases ih with ih | ih
      · by_cases he : s(b, c) = s(u, v)
        · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (h1 ▸ ih)
          · rw [h1, h2] at hxy
            exact absurd hxy ((hO.2 _ _ (hO.1 _ _ huv)).mp huv)
        · refine Or.inl (ih.trans (Adj.reachable ?_))
          rw [deleteEdges_adj]
          exact ⟨hO.1 _ _ hxy, by simpa using he⟩
      · exact Or.inr ih
  rcases key u hR with h | h <;> exact hb h.symm

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R1_H2_R1.H2 := by
  intro n W _ _ D hcard hD
  obtain ⟨T, hT, hO⟩ := hD
  classical
  -- Reachability is antisymmetric because a directed edge cannot be reversed by a path.
  haveI : IsPartialOrder W (Relation.ReflTransGen D.Adj) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ => Relation.ReflTransGen.trans
      antisymm := by
        intro a b hab hba
        rcases hab.cases_head with h | ⟨c, hac, hcb⟩
        · exact h
        · exact (OMA.sumner_acyc D T hT.IsAcyclic hO a c hac (hcb.trans hba)).elim }
  obtain ⟨s, hs, hle⟩ := extend_partialOrder (Relation.ReflTransGen D.Adj)
  -- The increasing enumeration of a linear extension gives the topological numbering.
  letI : LinearOrder W :=
    { le := s
      le_refl := hs.refl
      le_trans := hs.trans
      le_antisymm := hs.antisymm
      le_total := hs.total
      toDecidableLE := Classical.decRel _ }
  let e := (Fintype.orderIsoFinOfCardEq W hcard).symm
  refine ⟨fun w => (e w).val, Fin.val_injective.comp e.injective, fun w => (e w).isLt, ?_⟩
  intro u v huv
  have h : u ≤ v := hle _ _ (Relation.ReflTransGen.single huv)
  exact e.strictMono (lt_of_le_of_ne h (hO.1 u v huv).ne)
