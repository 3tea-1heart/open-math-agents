import OMAReductions.R_arxiv_2007_06066_R3

/-! Descend on edges, keeping all isolated vertices and all proper spanning subgraphs. -/
namespace OMA.R_arxiv_2007_06066_R3_H2_R1
open OMA.S_arxiv_2007_06066 SimpleGraph Finset

/-- Extend across a pendant edge. No degeneracy assumption is needed here. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n),
    G.maxDegree ≤ 4 → G.degree x = 1 →
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring (G.deleteIncidenceSet x) c) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

/-- In the remaining critical case all nonisolated vertices have degree at least two. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n),
    IsDegenerate G 2 → G.maxDegree ≤ 4 →
    (∀ u v a b, G.Adj u v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b) →
    (∀ s : Finset (Fin n), 4 ≤ s.card →
      ∑ u ∈ s, (s.filter (G.Adj u)).card ≤ 4 * s.card - 8) →
    (∀ v, G.degree v ≠ 1) → G.degree x = 2 →
    (∀ K : SimpleGraph (Fin n), K < G → ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring K c) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

theorem main : H1 → H2 → OMA.R_arxiv_2007_06066_R3.H2 := by
  classical
  intro leaf core n
  suffices go : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = m → IsDegenerate G 2 → G.maxDegree ≤ 4 →
      (∀ u v a b, G.Adj u v → G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → a = b) →
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c by
    intro G _ hd hm ht _
    exact go _ G rfl hd hm ht
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ size hd hm ht
    have smaller (K : SimpleGraph (Fin n)) (lt : K < G) :
        ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring K c := by
      let : DecidableRel K.Adj := Classical.decRel _
      have step : K.edgeFinset.card < m := by
        rw [← size]
        exact card_lt_card (edgeFinset_strict_mono lt)
      refine ih _ step K rfl ?_ ?_ ?_
      · intro s hs
        obtain ⟨v, hv, h⟩ := hd s hs
        refine ⟨v, hv, le_trans (card_le_card ?_) h⟩
        intro w hw
        exact mem_filter.mpr ⟨(mem_filter.mp hw).1, lt.le (mem_filter.mp hw).2⟩
      · exact K.maxDegree_le_of_forall_degree_le 4 fun v =>
          (degree_le_of_le lt.le).trans ((G.degree_le_maxDegree v).trans hm)
      · intro u v a b uv ua va ub vb
        exact ht u v a b (lt.le uv) (lt.le ua) (lt.le va) (lt.le ub) (lt.le vb)
    by_cases hleaf : ∃ x, G.degree x = 1
    · obtain ⟨x, hx⟩ := hleaf
      apply leaf n G x hm hx
      apply smaller
      refine lt_of_le_not_ge (G.deleteIncidenceSet_le x) ?_
      intro rev
      obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
      exact (deleteIncidenceSet_adj.mp (rev hy)).2.1 rfl
    let S := univ.filter fun x => 0 < G.degree x
    by_cases active : S.Nonempty
    · obtain ⟨x, hx, low⟩ := hd S active
      have pos := (mem_filter.mp hx).2
      have le : G.degree x ≤ 2 := by
        rw [← card_neighborFinset_eq_degree]
        refine le_trans (card_le_card ?_) low
        intro y hy
        rw [mem_neighborFinset] at hy
        have adj := hy
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (G.degree_pos_iff_exists_adj y).mpr ⟨x, adj.symm⟩⟩, adj⟩
      have no : ∀ v, G.degree v ≠ 1 := fun v hv => hleaf ⟨v, hv⟩
      exact core n G x hd hm ht (OMA.R_arxiv_2007_06066_R3.sparse hd ht)
        no (by have := no x; omega) smaller
    · have no (x y) : ¬ G.Adj x y := fun h => active ⟨x, mem_filter.mpr
        ⟨mem_univ _, (G.degree_pos_iff_exists_adj x).mpr ⟨y, h⟩⟩⟩
      refine ⟨fun _ => 0, fun i => ?_⟩
      have empty : colorClass G (fun _ => 0) i = ⊥ := by
        ext x y
        simp [colorClass, fromEdgeSet_adj, no]
      rw [empty]
      exact ⟨isAcyclic_bot, fun v => by simp⟩

end OMA.R_arxiv_2007_06066_R3_H2_R1

