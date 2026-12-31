import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1_H2_R2

namespace OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2_H2_R1
open SimpleGraph Finset OMA.S_opg_intersecting_two_perfect_matchings
open scoped Classical

/-- Seek a scaled fractional matching with a zero in each prescribed cut.
No deletion graph or component conditions occur in this feasibility problem. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ∀ M : G.Subgraph, M.IsPerfectMatching →
    ∀ B : Finset (Finset (Sym2 V)),
      (∀ C ∈ B, ((↑C : Set (Sym2 V)) ⊆ M.edgeSet ∧ Odd C.card ∧
      ∃ S : Set V, (↑C : Set (Sym2 V)) = edgeCut G S)) →
      (∀ C ∈ B, ∀ D ∈ B, C ⊆ D → C = D) →
      (∀ C ∈ B, ∃ N : G.Subgraph, N.IsPerfectMatching ∧
        ∀ D ∈ B, ((↑D : Set (Sym2 V)) ⊆ N.edgeSet ↔ D = C)) →
      1 ≤ ∑ C ∈ B, (((C.card : ℚ) - 3) / (3 * (C.card - 1 : ℚ))) →
      ∃ (d : ℕ) (w : Sym2 V → ℕ), 0 < d ∧
        (∀ e, w e ≠ 0 → e ∈ G.edgeSet) ∧
        (∀ y, (∑ x, w s(x,y)) ≤ d) ∧
        (∀ S : Finset V, Odd S.card →
          d ≤ ∑ x ∈ S, ∑ y, if y ∈ S then 0 else w s(x,y)) ∧
        ∀ C ∈ B, ∃ e ∈ C, w e = 0

/-- Extract disjoint odd shores in the original vertex type from a Tutte obstruction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (U : Set V), H.IsTutteViolator U →
    ∃ F : Finset (Finset V), U.toFinset.card < F.card ∧
      Set.PairwiseDisjoint (↑F : Set (Finset V)) (fun S => S) ∧
      ∀ S ∈ F, Odd S.card ∧ ∀ x ∈ S, ∀ y, y ∉ S → H.Adj x y → y ∈ U

private lemma charge {V : Type} [Fintype V] (F : Finset (Finset V))
    (dis : Set.PairwiseDisjoint (↑F : Set (Finset V)) (fun S => S)) (U : Finset V) (w : Sym2 V → ℕ)
    (d : ℕ) (cap : ∀ y, (∑ x, w s(x,y)) ≤ d)
    (demand : ∀ S ∈ F, d ≤ ∑ x ∈ S, ∑ y ∈ U, w s(x,y)) :
    F.card * d ≤ U.card * d := by
  calc
    F.card * d = ∑ _S ∈ F, d := by simp
    _ ≤ ∑ S ∈ F, ∑ x ∈ S, ∑ y ∈ U, w s(x,y) := sum_le_sum demand
    _ = ∑ x ∈ F.biUnion id, ∑ y ∈ U, w s(x,y) := (sum_biUnion dis).symm
    _ = ∑ y ∈ U, ∑ x ∈ F.biUnion id, w s(x,y) := sum_comm
    _ ≤ ∑ _y ∈ U, d := by
      apply sum_le_sum
      intro y _
      exact (sum_le_sum_of_subset (subset_univ _)).trans (cap y)
    _ = U.card * d := by simp

theorem main : H1 → H2 → OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2.H2 := by
  intro weights shores V _ G _ reg br M hm B cuts anti witnesses heavy
  obtain ⟨d,w,pos,supp,cap,odd,zero⟩ :=
    weights V G reg br M hm B cuts anti witnesses heavy
  let T := {e | e ∈ M.edgeSet ∧ w e = 0}
  refine ⟨T,fun _ h => h.1,?_,?_⟩
  · intro C hc
    obtain ⟨e,he,hz⟩ := zero C hc
    exact ⟨e,he,(cuts C hc).1 he,hz⟩
  intro U bad
  obtain ⟨F,many,dis,boundary⟩ := shores V (G.deleteEdges T) U bad
  apply (Nat.mul_lt_mul_of_pos_right many pos).not_ge
  apply charge F dis U.toFinset w d cap
  intro S hs
  apply (odd S (boundary S hs).1).trans
  apply sum_le_sum
  intro x hx
  let f := fun y => if y ∈ S then 0 else w s(x,y)
  have confine : ∑ y ∈ U.toFinset, f y = ∑ y, f y := by
    apply Finset.sum_subset (subset_univ _)
    intro y _ hy
    by_cases ys : y ∈ S
    · exact if_pos ys
    rw [show f y = w s(x,y) from if_neg ys]
    by_contra nz
    apply hy
    apply Set.mem_toFinset.mpr
    apply (boundary S hs).2 x hx y ys
    exact deleteEdges_adj.mpr ⟨supp _ nz,fun h => nz h.2⟩
  change (∑ y, f y) ≤ _
  rw [← confine]
  exact sum_le_sum fun y _ => by dsimp [f]; split <;> simp

end OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2_H2_R1


