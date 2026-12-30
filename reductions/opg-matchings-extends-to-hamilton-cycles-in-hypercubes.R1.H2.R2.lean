import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1

-- Reduction opg-matchings-extends-to-hamilton-cycles-in-hypercubes.R1.H2.R2 of step opg-matchings-extends-to-hamilton-cycles-in-hypercubes.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R2

open SimpleGraph Finset OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes

/-
A spanning 2-factor will mean a subgraph on the full vertex type
with exactly two neighbours at every vertex. A square is useful
when two opposite sides are unprescribed factor edges on different
components. Inserting the other sides then merges components.

H1 is the maximal nonperfect case of J. Fink, Matchings Extend into
2-Factors in Hypercubes, Combinatorica 39 (2019), 77–84.

H2 is a proposed exchange principle. Minimize the component count
among disconnected factors containing the maximal matching. If the
chosen factor has no useful square, seek another factor at the same
count exposing one. The minimum in H2 compares only disconnected
factors. The conclusion there still asks for a disconnected factor.

The freedom to change the factor matters. In Q4, label vertices by
their binary expansions of 0 through 15. Take the matching
13, 26, 45, 89, AB, CD, EF with endpoints written in hexadecimal.
One compatible pair of cycles with no useful square is
0-1-3-2-6-7-5-4-0 and 8-9-D-C-E-F-B-A-8.
Replacing just the first cycle by 0-1-3-7-5-4-6-2-0 exposes
37 and BF. Their replacements 3B and 7F join the cycles.

We prove the effect of the switch on degrees, prescribed edges and
components, extract the required walk in the connected case, and
apply these lemmas to a factor minimizing over all component counts.
-/

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph,
    Maximal Subgraph.IsMatching M → ¬ M.IsPerfectMatching →
    ∃ F : SimpleGraph (Fin d → Bool), F ≤ hypercube d ∧
      (∀ v, (F.neighborSet v).ncard = 2) ∧ M.spanningCoe ≤ F

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph,
    Maximal Subgraph.IsMatching M → ¬ M.IsPerfectMatching →
    ∀ F : SimpleGraph (Fin d → Bool), F ≤ hypercube d →
    (∀ v, (F.neighborSet v).ncard = 2) → M.spanningCoe ≤ F →
    (∃ x y, ¬ F.Reachable x y) →
    (∀ K : SimpleGraph (Fin d → Bool), K ≤ hypercube d →
      (∀ v, (K.neighborSet v).ncard = 2) → M.spanningCoe ≤ K →
      (∃ x y, ¬ K.Reachable x y) →
      Nat.card F.ConnectedComponent ≤ Nat.card K.ConnectedComponent) →
    (¬ ∃ a b c e, F.Adj a b ∧ F.Adj c e ∧ ¬ M.Adj a b ∧ ¬ M.Adj c e ∧
        (hypercube d).Adj a c ∧ (hypercube d).Adj b e ∧ ¬ F.Reachable a c) →
    ∃ H : SimpleGraph (Fin d → Bool), H ≤ hypercube d ∧
      (∀ v, (H.neighborSet v).ncard = 2) ∧ M.spanningCoe ≤ H ∧
      Nat.card H.ConnectedComponent = Nat.card F.ConnectedComponent ∧
      ∃ a b c e, H.Adj a b ∧ H.Adj c e ∧ ¬ M.Adj a b ∧ ¬ M.Adj c e ∧
        (hypercube d).Adj a c ∧ (hypercube d).Adj b e ∧ ¬ H.Reachable a c

lemma tour {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {F G : SimpleGraph V} (sub : F ≤ G)
    (two : ∀ v, (F.neighborSet v).ncard = 2)
    (one : ∀ x y, F.Reachable x y) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ ∀ e ∈ F.edgeSet, e ∈ p.edges := by
  classical
  obtain ⟨a⟩ := ‹Nonempty V›
  have cy : F.IsCycles := fun {v} _ => two v
  have live : (F.neighborSet a).Nonempty := by
    by_contra! empty
    have ha := two a
    simp [empty] at ha
  obtain ⟨c,hc,verts⟩ := cy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    ((F.connectedComponentMk a).mem_supp_iff a |>.mpr rfl) live
  have allV (x : V) : x ∈ c.toSubgraph.verts := by
    rw [verts,ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (one x a)
  have allS (x : V) : x ∈ c.support.tail := by
    have h := c.mem_verts_toSubgraph.mp (allV x)
    by_cases eq : x = a
    · subst x
      cases c with
      | nil => exact False.elim (hc.not_nil (by simp))
      | cons _ p => exact p.end_mem_support
    rw [← c.cons_tail_support,List.mem_cons] at h
    exact h.resolve_left eq
  have carry : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
    intro e he
    exact edgeSet_mono sub (c.edges_subset_edgeSet he)
  refine ⟨a,c.transfer G carry,?_,?_⟩
  · refine Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mpr
      ⟨hc.transfer carry,?_⟩
    intro v
    rw [Walk.support_transfer]
    exact List.count_eq_one_of_mem ((Walk.isCycle_def _).mp hc).2.2 (allS v)
  · intro e he
    rw [Walk.edges_transfer,← Walk.mem_edgeSet,← Walk.edgeSet_toSubgraph]
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact Subgraph.mem_edgeSet.mpr
        ((hc.adj_toSubgraph_iff_of_isCycles cy (allV u) v).mpr he)

lemma reroute {V : Type} {F H : SimpleGraph V} (u : V)
    (step : ∀ x y, F.Reachable u x → F.Adj x y → H.Reachable x y)
    (v : V) (h : F.Reachable u v) : H.Reachable u v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .rfl
  | tail p e ih =>
    exact ih.trans (step _ _ ((reachable_iff_reflTransGen _ _).mpr p) e)

lemma fewer {V : Type} [Finite V] {F H : SimpleGraph V} {a b : V}
    (old : ∀ x y, F.Adj x y → H.Reachable x y)
    (split : ¬ F.Reachable a b) (joined : H.Reachable a b) :
    Nat.card H.ConnectedComponent < Nat.card F.ConnectedComponent := by
  classical
  let f : F.ConnectedComponent → H.ConnectedComponent :=
    ConnectedComponent.lift H.connectedComponentMk fun u v p _ =>
      ConnectedComponent.sound (reroute u (fun x y _ => old x y) v p.reachable)
  have on : Function.Surjective f := by
    intro c
    induction c using ConnectedComponent.ind with
    | h v => exact ⟨F.connectedComponentMk v,rfl⟩
  have strict : ¬ Function.Injective f := by
    intro inj
    apply split
    exact ConnectedComponent.exact (inj (a₁ := F.connectedComponentMk a)
      (a₂ := F.connectedComponentMk b) (ConnectedComponent.sound joined))
  let fF := Fintype.ofFinite F.ConnectedComponent
  let fH := Fintype.ofFinite H.ConnectedComponent
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective f on strict

lemma preserveEdge {V : Type} [Finite V] {F H : SimpleGraph V}
    (cy : F.IsCycles) {a b c d : V}
    (ab : F.Adj a b) (cd : F.Adj c d) (diff : ¬ F.Reachable a c)
    (keep : ∀ x y, F.Adj x y → s(x,y) ≠ s(a,b) → s(x,y) ≠ s(c,d) → H.Adj x y) :
    H.Reachable a b := by
  refine reroute a ?_ b (cy.reachable_deleteEdges ab)
  intro x y ax xy
  obtain ⟨adj,ne⟩ := deleteEdges_adj.mp xy
  apply Adj.reachable
  apply keep x y adj ne
  intro eq
  have here := ax.mono (F.deleteEdges_le _)
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact diff here
  · exact diff (here.trans adj.reachable)

lemma preserveAll {V : Type} [Finite V] {F H : SimpleGraph V}
    (cy : F.IsCycles) {a b c d : V}
    (ab : F.Adj a b) (cd : F.Adj c d) (diff : ¬ F.Reachable a c)
    (keep : ∀ x y, F.Adj x y → s(x,y) ≠ s(a,b) → s(x,y) ≠ s(c,d) → H.Adj x y) :
    ∀ x y, F.Adj x y → H.Reachable x y := by
  have pab := preserveEdge cy ab cd diff keep
  have pcd := preserveEdge cy cd ab (fun p => diff p.symm)
    (fun x y e f g => keep x y e g f)
  intro x y e
  by_cases l : s(x,y) = s(a,b)
  · rcases Sym2.eq_iff.mp l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pab
    · exact pab.symm
  by_cases r : s(x,y) = s(c,d)
  · rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pcd
    · exact pcd.symm
  exact (keep x y e l r).reachable

lemma replaceOne {V : Type} [Finite V] {F H : SimpleGraph V} {x y z : V}
    (old : F.Adj x y) (fresh : ¬ F.Adj x z)
    (row : ∀ t, H.Adj x t ↔ (F.Adj x t ∧ t ≠ y) ∨ t = z) :
    (H.neighborSet x).ncard = (F.neighborSet x).ncard := by
  have eq : H.neighborSet x = insert z (F.neighborSet x \ {y}) := by
    ext t
    exact (row t).trans or_comm
  rw [eq,Set.ncard_insert_of_notMem (fun h => fresh h.1),
    Set.ncard_sdiff_singleton_add_one (show y ∈ F.neighborSet x from old)]

lemma switchedDegrees {V : Type} [Finite V] {F : SimpleGraph V} {a b c d : V}
    (ab : F.Adj a b) (cd : F.Adj c d) (diff : ¬ F.Reachable a c) :
    ∀ v, ((F.deleteEdges {s(a,b),s(c,d)} ⊔ edge a c ⊔ edge b d).neighborSet v).ncard =
      (F.neighborSet v).ncard := by
  let H := F.deleteEdges {s(a,b),s(c,d)} ⊔ edge a c ⊔ edge b d
  have ac : ¬ F.Adj a c := fun h => diff h.reachable
  have bd : ¬ F.Adj b d := fun h => diff (ab.reachable.trans (h.reachable.trans cd.symm.reachable))
  have ab' := ab.ne
  have cd' := cd.ne
  have ac' : a ≠ c := fun e => diff (e ▸ Reachable.rfl)
  have ad' : a ≠ d := fun e => diff (e.symm ▸ cd.symm.reachable)
  have bc' : b ≠ c := fun e => diff (e ▸ ab.reachable)
  have bd' : b ≠ d := fun e => diff (ab.reachable.trans (e.symm ▸ cd.symm.reachable))
  have ca : ¬ F.Adj c a := fun h => ac h.symm
  have db : ¬ F.Adj d b := fun h => bd h.symm
  have rule (x t) : H.Adj x t ↔
      (F.Adj x t ∧ ¬ (x = a ∧ t = b ∨ x = b ∧ t = a) ∧ ¬ (x = c ∧ t = d ∨ x = d ∧ t = c)) ∨
      (x = a ∧ t = c ∨ x = c ∧ t = a) ∨ (x = b ∧ t = d ∨ x = d ∧ t = b) := by
    simp only [H,sup_adj,deleteEdges_adj,Set.mem_insert_iff,Set.mem_singleton_iff,Sym2.eq_iff,edge_adj]
    grind
  intro v
  change (H.neighborSet v).ncard = _
  by_cases va : v = a
  · subst v
    exact replaceOne ab ac (by intro t; rw [rule]; grind)
  by_cases vb : v = b
  · subst v
    exact replaceOne ab.symm bd (by intro t; rw [rule]; grind)
  by_cases vc : v = c
  · subst v
    exact replaceOne cd ca (by intro t; rw [rule]; grind)
  by_cases vd : v = d
  · subst v
    exact replaceOne cd.symm db (by intro t; rw [rule]; grind)
  have eq : H.neighborSet v = F.neighborSet v := by
    ext t
    rw [mem_neighborSet,mem_neighborSet,rule]
    grind
  rw [eq]

lemma splice {V : Type} [Finite V] {G F : SimpleGraph V} (M : G.Subgraph)
    (sub : F ≤ G) (two : ∀ v, (F.neighborSet v).ncard = 2)
    (covers : M.spanningCoe ≤ F)
    {a b c d : V} (ab : F.Adj a b) (cd : F.Adj c d)
    (free : ¬ M.Adj a b) (free' : ¬ M.Adj c d)
    (ac : G.Adj a c) (bd : G.Adj b d) (diff : ¬ F.Reachable a c) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, (H.neighborSet v).ncard = 2) ∧
      M.spanningCoe ≤ H ∧ Nat.card H.ConnectedComponent < Nat.card F.ConnectedComponent := by
  let D := F.deleteEdges {s(a,b),s(c,d)}
  let H := D ⊔ edge a c ⊔ edge b d
  have inH : D ≤ H := le_sup_left.trans le_sup_left
  have keep (x y : V) (xy : F.Adj x y) (l : s(x,y) ≠ s(a,b)) (r : s(x,y) ≠ s(c,d)) :
      H.Adj x y := inH (deleteEdges_adj.mpr ⟨xy,by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,not_or]; exact ⟨l,r⟩⟩)
  refine ⟨H,?_,fun v => (switchedDegrees ab cd diff v).trans (two v),?_,?_⟩
  · exact sup_le (sup_le ((F.deleteEdges_le _).trans sub) ((G.edge_le_iff).mpr (.inr ac)))
      ((G.edge_le_iff).mpr (.inr bd))
  · intro x y e
    have mem : s(x,y) ∈ M.edgeSet := Subgraph.mem_edgeSet.mpr e
    exact keep x y (covers e)
      (fun eq => free (Subgraph.mem_edgeSet.mp (eq ▸ mem)))
      (fun eq => free' (Subgraph.mem_edgeSet.mp (eq ▸ mem)))
  · have cy : F.IsCycles := fun {v} _ => two v
    have inc : edge a c ≤ H := le_sup_right.trans le_sup_left
    have jump : H.Adj a c := inc ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ac.ne⟩)
    exact fewer (preserveAll cy ab cd diff keep) diff jump.reachable

lemma extend {V : Type} [Finite V] {G : SimpleGraph V} (M : G.Subgraph) (hm : M.IsMatching)
    (no : ¬ ∃ P : G.Subgraph, P.IsPerfectMatching ∧ M ≤ P) :
    ∃ N : G.Subgraph, M ≤ N ∧ Maximal Subgraph.IsMatching N ∧ ¬ N.IsPerfectMatching := by
  let S : Set G.Subgraph := {N | M ≤ N ∧ N.IsMatching}
  obtain ⟨N,⟨inc,matchN⟩,top⟩ := S.toFinite.exists_maximal ⟨M,le_rfl,hm⟩
  exact ⟨N,inc,⟨matchN,fun K hk nk => top ⟨inc.trans nk,hk⟩ nk⟩,fun h => no ⟨N,h,inc⟩⟩

theorem main : H1 → H2 → OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1.H2 := by
  intro seed move d hd N matching noPerfect
  classical
  obtain ⟨M,nm,mx,no⟩ := extend N matching noPerfect
  let level := fun k : ℕ => ∃ F : SimpleGraph (Fin d → Bool), F ≤ hypercube d ∧
      (∀ v, (F.neighborSet v).ncard = 2) ∧ M.spanningCoe ≤ F ∧
        Nat.card F.ConnectedComponent = k
  have existsLevel : ∃ k, level k := by
    obtain ⟨F,h1,h2,h3⟩ := seed d hd M mx no
    exact ⟨_,F,h1,h2,h3,rfl⟩
  obtain ⟨F,sub,two,cov,small⟩ := Nat.find_spec existsLevel
  have stuck (K : SimpleGraph (Fin d → Bool)) (kg : K ≤ hypercube d)
      (dk : ∀ v, (K.neighborSet v).ncard = 2) (mk : M.spanningCoe ≤ K)
      (kk : Nat.card K.ConnectedComponent = Nat.find existsLevel) :
      ¬ ∃ a b c e, K.Adj a b ∧ K.Adj c e ∧ ¬ M.Adj a b ∧ ¬ M.Adj c e ∧
        (hypercube d).Adj a c ∧ (hypercube d).Adj b e ∧ ¬ K.Reachable a c := by
    rintro ⟨a,b,c,e,ab,ce,f,g,ac,be,sep⟩
    obtain ⟨H,h1,h2,h3,lt⟩ := splice M kg dk mk ab ce f g ac be sep
    exact Nat.find_min existsLevel (lt.trans_eq kk) ⟨H,h1,h2,h3,rfl⟩
  have conn : ∀ x y, F.Reachable x y := by
    by_contra! disconnected
    obtain ⟨K,kg,dk,mk,kk,ok⟩ := move d hd M mx no F sub two cov disconnected
      (fun K kg dk mk _ => small.le.trans
        (Nat.find_min' existsLevel ⟨K,kg,dk,mk,rfl⟩)) (stuck F sub two cov small)
    exact stuck K kg dk mk (kk.trans small) ok
  obtain ⟨a,p,hp,allE⟩ := tour sub two conn
  refine ⟨a,p,hp,fun e he => allE e ((edgeSet_mono cov) ?_)⟩
  rw [Subgraph.edgeSet_spanningCoe]
  exact Subgraph.edgeSet_mono nm he

end OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R2
