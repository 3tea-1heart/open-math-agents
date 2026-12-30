import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1

/-!
Fix a first matching and regard each odd cut it contains as a forbidden
set for the second matching. In a balanced family of perfect matchings
a cut of size k occurs in full in at most (k-3)/(3(k-1)) of the rows.
Indeed every row spends at least one edge on this cut, and a row
containing it spends k. Thus 3-cuts cost nothing and five 5-cuts
together still cost less than one.

We reduce to a balanced family and a deletion problem only for heavy
antichains. Each cut of the antichain must have a perfect matching
containing it but no other member. The deletion problem asks to hit
every cut while retaining the odd-component inequalities.
-/

namespace OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2

open SimpleGraph Finset OMA.S_opg_intersecting_two_perfect_matchings
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

/-- Internal pairs contribute twice, crossing pairs once. -/
private theorem count_pairs [Fintype V] (M : G.Subgraph) (hm : M.IsPerfectMatching)
    (S : Set V) :
    ∃ a : ℕ, S.ncard = 2 * a + (edgeCut G S ∩ M.edgeSet).ncard := by
  let A := M.spanningCoe.induce S
  let inside := (univ : Finset (V × V)).filter fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ M.Adj p.1 p.2
  let outside := (univ : Finset (V × V)).filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ M.Adj p.1 p.2
  let allPairs := (univ : Finset (V × V)).filter fun p => p.1 ∈ S ∧ M.Adj p.1 p.2
  have hall : allPairs.card = S.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    apply card_bij (fun p _ => p.1)
    · exact fun p hp => Set.mem_toFinset.mpr (mem_filter.mp hp).2.1
    · rintro ⟨x,y⟩ h ⟨z,w⟩ h' (rfl : x = z)
      exact Prod.ext rfl ((hm.1 (hm.2 x)).unique (mem_filter.mp h).2.2 (mem_filter.mp h').2.2)
    · intro x hx
      obtain ⟨y,hy,_⟩ := hm.1 (hm.2 x)
      exact ⟨(x,y), mem_filter.mpr ⟨mem_univ _, Set.mem_toFinset.mp hx,hy⟩,rfl⟩
  have hi : 2 * A.edgeFinset.card = inside.card := by
    rw [A.two_mul_card_edgeFinset]
    apply card_bij (fun p _ => (p.1.val, p.2.val))
    · rintro ⟨x,y⟩ h
      exact mem_filter.mpr ⟨mem_univ _,x.property,y.property,(mem_filter.mp h).2⟩
    · intro p _ q _ he
      exact Prod.ext (Subtype.ext (Prod.mk.inj he).1) (Subtype.ext (Prod.mk.inj he).2)
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,hxy⟩ := (mem_filter.mp h).2
      exact ⟨(⟨x,hx⟩,⟨y,hy⟩), mem_filter.mpr ⟨mem_univ _,hxy⟩,rfl⟩
  have ho : outside.card = (edgeCut G S ∩ M.edgeSet).ncard := by
    rw [Set.ncard_eq_toFinset_card']
    apply card_bij (fun p _ => s(p.1,p.2))
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy,hxy⟩ := (mem_filter.mp h).2
      exact Set.mem_toFinset.mpr ⟨⟨M.adj_sub hxy,x,y,rfl,hx,hy⟩,hxy⟩
    · rintro ⟨x,y⟩ h ⟨z,w⟩ h' he
      rcases Sym2.rel_iff.mp (Sym2.eq.mp he) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact ((mem_filter.mp h).2.2.1 (mem_filter.mp h').2.1).elim
    · intro e he
      obtain ⟨⟨_,x,y,rfl,hx,hy⟩,hmxy⟩ := Set.mem_toFinset.mp he
      exact ⟨(x,y), mem_filter.mpr ⟨mem_univ _,hx,hy,hmxy⟩, rfl⟩
  refine ⟨A.edgeFinset.card, ?_⟩
  rw [← hall, hi, ← ho]
  have h := allPairs.card_filter_add_card_filter_not (fun p => p.2 ∈ S)
  simpa only [allPairs, inside, outside, filter_filter, and_assoc, and_left_comm, and_comm] using h.symm

private theorem hit [Fintype V] {M N : G.Subgraph} (hm : M.IsPerfectMatching)
    (hn : N.IsPerfectMatching) {C : Finset (Sym2 V)} (hc : ((↑C : Set (Sym2 V)) ⊆ M.edgeSet ∧ Odd C.card ∧
      ∃ S : Set V, (↑C : Set (Sym2 V)) = edgeCut G S)) :
    1 ≤ (C.filter fun e => e ∈ N.edgeSet).card := by
  obtain ⟨hsub,⟨k,hk⟩,S,hs⟩ := hc
  obtain ⟨a,ha⟩ := count_pairs M hm S
  obtain ⟨b,hb⟩ := count_pairs N hn S
  rw [← hs, Set.inter_eq_self_of_subset_left hsub, Set.ncard_coe_finset] at ha
  have hf : ((C.filter fun e => e ∈ N.edgeSet) : Set (Sym2 V)) =
      (↑C : Set (Sym2 V)) ∩ N.edgeSet := by ext; simp
  rw [← hs, ← hf, Set.ncard_coe_finset] at hb
  omega

private theorem cost_bound [Fintype V] {M : G.Subgraph} (hm : M.IsPerfectMatching)
    {n : ℕ} (hn : 0 < n) (P : Fin n → G.Subgraph)
    (hp : ∀ i, (P i).IsPerfectMatching)
    (he : ∀ e ∈ M.edgeSet, 3 * (univ.filter fun i => e ∈ (P i).edgeSet).card ≤ n)
    (C : Finset (Sym2 V)) (hc : ((↑C : Set (Sym2 V)) ⊆ M.edgeSet ∧ Odd C.card ∧
      ∃ S : Set V, (↑C : Set (Sym2 V)) = edgeCut G S)) :
    ((univ.filter fun i => (↑C : Set (Sym2 V)) ⊆ (P i).edgeSet).card : ℚ) ≤
      n * (((C.card : ℚ) - 3) / (3 * (C.card - 1 : ℚ))) := by
  let rows := univ.filter fun i => (↑C : Set (Sym2 V)) ⊆ (P i).edgeSet
  let a (i : Fin n) := (C.filter fun e => e ∈ (P i).edgeSet).card
  have upper : 3 * ∑ i, a i ≤ C.card * n := by
    have swap : ∑ i, a i = ∑ e ∈ C, (univ.filter fun i => e ∈ (P i).edgeSet).card := by
      simp only [a, card_filter]
      rw [sum_comm]
    rw [swap, mul_sum]
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := C) (fun e h => he e (hc.1 h)))
  have lower : n + rows.card * (C.card - 1) ≤ ∑ i, a i := by
    have point (i : Fin n) (_ : i ∈ univ) :
        1 + (if (↑C : Set (Sym2 V)) ⊆ (P i).edgeSet then C.card - 1 else 0) ≤ a i := by
      have hi : 1 ≤ a i := hit hm (hp i) hc
      split
      · next h =>
        have hall : a i = C.card := congrArg Finset.card
          (filter_true_of_mem (fun e he' => (show e ∈ (P i).edgeSet from h he')))
        omega
      · omega
    have hl := sum_le_sum point
    rw [sum_add_distrib, ← sum_filter] at hl
    simpa [rows] using hl
  have hmain : 3 * (n + rows.card * (C.card - 1)) ≤ C.card * n :=
    (Nat.mul_le_mul_left 3 lower).trans upper
  have hk : 3 ≤ C.card := by
    by_contra! h
    have := Nat.mul_le_mul_right n (show C.card ≤ 2 by omega)
    omega
  have cast : 3 * ((n : ℚ) + rows.card * ((C.card : ℚ) - 1)) ≤ (C.card : ℚ) * n := by
    have hd : ((C.card - 1 : ℕ) : ℚ) = (C.card : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ C.card), Nat.cast_one]
    rw [← hd]
    exact_mod_cast hmain
  change (rows.card : ℚ) ≤ _
  rw [← mul_div_assoc]
  have hk' : (3 : ℚ) ≤ C.card := by exact_mod_cast hk
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < 3 * ((C.card : ℚ) - 1))).mpr
  linarith only [cast]

private theorem heavy [Fintype V] {M : G.Subgraph} (hm : M.IsPerfectMatching)
    {n : ℕ} (hn : 0 < n) (P : Fin n → G.Subgraph)
    (hp : ∀ i, (P i).IsPerfectMatching)
    (he : ∀ e ∈ M.edgeSet, 3 * (univ.filter fun i => e ∈ (P i).edgeSet).card ≤ n)
    (B : Finset (Finset (Sym2 V))) (hb : ∀ C ∈ B, ((↑C : Set (Sym2 V)) ⊆ M.edgeSet ∧ Odd C.card ∧
      ∃ S : Set V, (↑C : Set (Sym2 V)) = edgeCut G S))
    (cover : ∀ N : G.Subgraph, N.IsPerfectMatching →
      ∃ C ∈ B, (↑C : Set (Sym2 V)) ⊆ N.edgeSet) :
    1 ≤ ∑ C ∈ B, (((C.card : ℚ) - 3) / (3 * (C.card - 1 : ℚ))) := by
  let rows (C : Finset (Sym2 V)) :=
    univ.filter fun i => (↑C : Set (Sym2 V)) ⊆ (P i).edgeSet
  have all : univ ⊆ B.biUnion rows := by
    intro i _
    obtain ⟨C,hC,h⟩ := cover (P i) (hp i)
    exact mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hle : n ≤ ∑ C ∈ B, (rows C).card := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_le_card all).trans (card_biUnion_le)
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℚ) by exact_mod_cast hn)
  rw [mul_one, mul_sum]
  calc
    (n : ℚ) ≤ ∑ C ∈ B, ((rows C).card : ℚ) := by exact_mod_cast hle
    _ ≤ _ := sum_le_sum fun C hC => cost_bound hm hn P hp he C (hb C hC)

private theorem lift_matching [Fintype V] (T : Set (Sym2 V))
    (ht : ∀ U : Set V, ¬ (G.deleteEdges T).IsTutteViolator U) :
    ∃ N : G.Subgraph, N.IsPerfectMatching ∧ ∀ e ∈ N.edgeSet, e ∉ T := by
  obtain ⟨N,hN⟩ := SimpleGraph.tutte.mpr ht
  let L : G.Subgraph :=
    { verts := N.verts
      Adj := N.Adj
      adj_sub := fun h => G.deleteEdges_le T (N.adj_sub h)
      edge_vert := fun h => N.edge_vert h
      symm := N.symm }
  refine ⟨L, ⟨hN.1,hN.2⟩, ?_⟩
  intro e he
  have hm : e ∈ (G.deleteEdges T).edgeSet := N.edgeSet_subset he
  rw [edgeSet_deleteEdges] at hm
  exact hm.2

/-- A finite family with edge frequencies at most one third on the prescribed matching. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ∀ M : G.Subgraph, M.IsPerfectMatching →
    ∃ n : ℕ, 0 < n ∧ ∃ P : Fin n → G.Subgraph,
      (∀ i, (P i).IsPerfectMatching) ∧
      ∀ e ∈ M.edgeSet, 3 * (univ.filter fun i => e ∈ (P i).edgeSet).card ≤ n

/-- A transversal with feasible deletion for irredundant heavy families. -/
def H2 : Prop :=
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
      ∃ T : Set (Sym2 V), T ⊆ M.edgeSet ∧ (∀ C ∈ B, ∃ e ∈ C, e ∈ T) ∧
        ∀ U : Set V, ¬ (G.deleteEdges T).IsTutteViolator U

theorem main : H1 → H2 → OMA.R_opg_intersecting_two_perfect_matchings_R1.H2 := by
  intro family deletion V _ G _ hr hg M hm
  obtain ⟨n,hn,P,hp,he⟩ := family V G hr hg M hm
  by_contra fail
  let covers (B : Finset (Finset (Sym2 V))) : Prop :=
    (∀ C ∈ B, ((↑C : Set (Sym2 V)) ⊆ M.edgeSet ∧ Odd C.card ∧
      ∃ S : Set V, (↑C : Set (Sym2 V)) = edgeCut G S)) ∧
    ∀ N : G.Subgraph, N.IsPerfectMatching → ∃ C ∈ B, (↑C : Set (Sym2 V)) ⊆ N.edgeSet
  have initial : covers (univ.filter (fun C => ((↑C : Set (Sym2 V)) ⊆ M.edgeSet ∧ Odd C.card ∧
      ∃ S : Set V, (↑C : Set (Sym2 V)) = edgeCut G S))) := by
    refine ⟨fun _ h => (mem_filter.mp h).2, ?_⟩
    intro N hN
    have bad : ContainsOddEdgeCut G (M.edgeSet ∩ N.edgeSet) :=
      Classical.byContradiction fun h => fail ⟨N,hN,h⟩
    obtain ⟨S,hs,ho⟩ := bad
    let C := (edgeCut G S).toFinset
    have hC : (↑C : Set (Sym2 V)) = edgeCut G S := Set.coe_toFinset _
    have hsub : (↑C : Set (Sym2 V)) ⊆ M.edgeSet ∩ N.edgeSet := hC.symm ▸ hs
    have hod : Odd C.card := by rwa [← hC, Set.ncard_coe_finset] at ho
    exact ⟨C,mem_filter.mpr ⟨mem_univ _,fun _ h => (hsub h).1,hod,S,hC⟩,
      fun _ h => (hsub h).2⟩
  obtain ⟨B,hB,hmin⟩ := (Set.toFinite {B | covers B}).exists_minimal
    ⟨_, initial⟩
  change covers B at hB
  have witness (C) (hC : C ∈ B) : ∃ N : G.Subgraph, N.IsPerfectMatching ∧
      ∀ D ∈ B, ((↑D : Set (Sym2 V)) ⊆ N.edgeSet ↔ D = C) := by
    have hncover : ¬ covers (B.erase C) := by
      intro hc
      exact (notMem_erase C B) (hmin hc (erase_subset C B) hC)
    have hex : ∃ N : G.Subgraph, N.IsPerfectMatching ∧
        ∀ D ∈ B.erase C, ¬ (↑D : Set (Sym2 V)) ⊆ N.edgeSet := by
      by_contra! h
      exact hncover ⟨fun D hd => hB.1 D (mem_of_mem_erase hd),h⟩
    obtain ⟨N,hN,avoid⟩ := hex
    have onlyC (D) (hd : D ∈ B) (h : (↑D : Set (Sym2 V)) ⊆ N.edgeSet) : D = C :=
      Classical.byContradiction fun hne => avoid D (mem_erase.mpr ⟨hne,hd⟩) h
    obtain ⟨D,hd,hs⟩ := hB.2 N hN
    have := onlyC D hd hs
    subst D
    exact ⟨N,hN,fun E hE => ⟨onlyC E hE, fun eq => eq.symm ▸ hs⟩⟩
  have antichain : ∀ C ∈ B, ∀ D ∈ B, C ⊆ D → C = D := by
    intro C hc D hd hcd
    obtain ⟨N,_,hw⟩ := witness D hd
    exact (hw C hc).mp (Set.Subset.trans (Finset.coe_subset.mpr hcd) ((hw D hd).mpr rfl))
  have hmass := heavy hm hn P hp he B hB.1 hB.2
  obtain ⟨T,_,hT,hU⟩ := deletion V G hr hg M hm B hB.1 antichain witness hmass
  obtain ⟨N,hN,avoid⟩ := lift_matching T hU
  obtain ⟨C,hC,hsub⟩ := hB.2 N hN
  obtain ⟨e,heC,heT⟩ := hT C hC
  exact avoid e (hsub heC) heT

end OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2

