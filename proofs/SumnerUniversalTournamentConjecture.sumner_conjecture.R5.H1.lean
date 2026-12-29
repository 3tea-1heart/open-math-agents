import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/221056
-- Step SumnerUniversalTournamentConjecture.sumner_conjecture.R5.H1: hypothesis H1 of reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R5
-- Credit: @longvvy

/-!
# Local median orders of finite tournaments (Havet–Thomassé, property (M2))

Every finite nonempty tournament `G` on `n` vertices admits a vertex ordering
`σ 0, σ 1, …, σ (n - 1)` such that for every `0 ≤ i < j < n`:
1. `σ i` beats at least half of `{σ (i + 1), …, σ j}`, and
2. `σ j` is beaten by at least half of `{σ i, …, σ (j - 1)}`.

Proof: choose a list of all vertices maximizing the number of forward arcs. Moving a vertex `v`
from one end of a block `B` to the other only reverses the arcs between `v` and `B`, so maximality
says that the first vertex of a block beats at least half of the rest of it, and that the last
vertex is beaten by at least half of the rest.
-/

namespace OMA.SumnerR5H1

open Finset

/-- Number of forward arcs of `G` in a list of vertices. -/
private def score {V : Type} (G : Digraph V) [DecidableRel G.Adj] : List V → ℕ
  | [] => 0
  | a :: l => l.countP (G.Adj a ·) + score G l

/-- Moving `v` across the block `B` only exchanges the arcs between `v` and `B`. -/
private lemma score_move {V : Type} (G : Digraph V) [DecidableRel G.Adj] (v : V) (A B C : List V) :
    score G (A ++ (v :: B ++ C)) + B.countP (G.Adj · v) =
      score G (A ++ (B ++ [v] ++ C)) + B.countP (G.Adj v ·) := by
  induction A
  · induction B <;> simp_all [score, List.countP_cons]
    omega
  · simp_all [score, List.countP_cons]; omega

theorem main : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5.H1 := by
  intro V _ _ G _ hcard hG
  obtain ⟨l, hl, hmax⟩ := (univ : Finset V).toList.permutations.toFinset.exists_max_image
    (score G) ⟨univ.toList, by simp⟩
  simp only [List.mem_toFinset, List.mem_permutations] at hl hmax
  let σ : ℕ → V := fun k => l.getD k (Fintype.card_pos_iff.1 hcard).some
  have hσ : (List.range (Fintype.card V)).map σ = l :=
    List.ext_getElem (by simp [hl.length_eq]) fun k _ h => by simp [σ, h]
  have hnd : l.Nodup := hl.nodup_iff.2 (nodup_toList _)
  refine ⟨σ, fun a ha b hb => List.inj_on_of_nodup_map (hσ ▸ hnd) (List.mem_range.2 ha)
    (List.mem_range.2 hb), fun i j hij hj => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hj
  obtain ⟨A, C, hsplit⟩ : ∃ A C, l = A ++ ((List.range' i (d+1)).map σ ++ C) := by
    refine ⟨(List.range i).map σ, (List.range' (i+(d+1)) e).map σ, ?_⟩
    rw [← List.map_append, ← List.map_append, List.range'_append_1, List.range'_eq_map_range,
      ← List.range_add, ← hσ, he]
    congr 2
    omega
  have hseg : ∀ X, X.Perm ((List.range' i (d+1)).map σ) → score G (A ++ (X ++ C)) ≤ score G l :=
    fun X p => hmax _ (((p.append_right C).append_left A).trans (hsplit ▸ hl))
  have half : ∀ v B, (v :: B).Perm ((List.range' i (d+1)).map σ) →
      B.countP (G.Adj v ·) + B.countP (G.Adj · v) = B.length := by
    intro v B p
    have hv := (List.nodup_cons.1 (p.nodup_iff.2 (hsplit ▸ hnd).of_append_right.of_append_left)).1
    rw [B.length_eq_countP_add_countP (G.Adj v ·)]
    congr 1
    exact List.countP_congr fun u hu => by simp [hG.2 u v (ne_of_mem_of_not_mem hu hv)]
  have h1 := hseg _ (List.perm_append_singleton (σ i) ((List.range' (i+1) d).map σ))
  have h2 := score_move G (σ i) A ((List.range' (i+1) d).map σ) C
  have h3 := half (σ i) ((List.range' (i+1) d).map σ) .rfl
  rw [← (show l = A ++ (σ i :: (List.range' (i+1) d).map σ ++ C) from hsplit)] at h2
  have p := (List.perm_append_singleton (σ (i+d)) ((List.range' i d).map σ)).symm
  rw [show (List.range' i (d+1)).map σ = (List.range' i d).map σ ++ [σ (i+d)] by
    simp [List.range'_1_concat]] at hsplit hseg half
  have h4 := hseg _ p
  have h5 := score_move G (σ (i+d)) A ((List.range' i d).map σ) C
  have h6 := half _ _ p
  rw [← hsplit] at h5
  simp [Nat.Ioc_eq_range', Nat.Ico_eq_range', card_def, List.countP_eq_length_filter,
    List.filter_map, Function.comp_def] at h1 h2 h3 h4 h5 h6 ⊢
  omega

end OMA.SumnerR5H1

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R5.H1 :=
  OMA.SumnerR5H1.main
