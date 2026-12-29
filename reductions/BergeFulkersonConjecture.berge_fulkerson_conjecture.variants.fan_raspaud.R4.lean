import FormalConjectures.Wikipedia.BergeFulkersonConjecture

/-
# Fan–Raspaud: reduction to connected snarks via component decomposition and triangle contraction

We prove three classical structural reductions for the Fan–Raspaud conjecture:
1. **Connected components** (`fan_raspaud_of_connected`): a finite bridgeless cubic graph has three
   perfect matchings with empty triple intersection if every connected component does.
2. **Class 1 cubic graphs** (`class_one`): every 3-edge-colourable cubic graph satisfies
   Fan–Raspaud via its three colour classes.
3. **Triangle contraction** (`triangle_contraction`): if a connected bridgeless cubic graph contains
   a triangle whose three external neighbours are pairwise distinct, contracting the triangle yields
   a smaller connected bridgeless cubic graph whose Fan–Raspaud triple lifts to the original graph.

By strong induction on the number of vertices, the conjecture reduces to connected, bridgeless,
non-3-edge-colourable cubic graphs (snarks), split into:
- `H1`: snarks containing a diamond (`K₄ - e`, two triangles sharing an edge),
- `H2`: triangle-free snarks (girth at least 4).
-/

open SimpleGraph BergeFulkersonConjecture
open scoped Classical

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R4

/-- Fan–Raspaud for connected bridgeless snarks containing a diamond (`K₄ - e`). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    (∃ u v w x : V, w ≠ x ∧ G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧ G.Adj u x ∧ G.Adj v x) →
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

/-- Fan–Raspaud for connected bridgeless triangle-free snarks (girth at least 4). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    (∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) →
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

/- ### 1. Class 1 (3-edge-colourable) cubic graphs -/

lemma same_colour_eq {V : Type} {G : SimpleGraph V} (c : G.lineGraph.Coloring (Fin 3))
    {v w w' : V} (h : G.Adj v w) (h' : G.Adj v w')
    (hc : c ⟨s(v, w), h⟩ = c ⟨s(v, w'), h'⟩) : w = w' := by
  by_contra hne
  have hadj : G.lineGraph.Adj ⟨s(v, w), h⟩ ⟨s(v, w'), h'⟩ := by
    rw [lineGraph_adj_iff_exists]
    refine ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    intro heq
    exact hne (Sym2.congr_right.mp (congrArg Subtype.val heq))
  exact c.valid hadj hc

private lemma colour_hit {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcub : IsCubic G) (c : G.lineGraph.Coloring (Fin 3)) (v : V)
    (i : Fin 3) : ∃ w, ∃ h : G.Adj v w, c ⟨s(v, w), h⟩ = i := by
  have hst : (Finset.univ : Finset (Fin 3)).card ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hcub v]
    simp
  obtain ⟨w, hw, hwi⟩ := Finset.surj_on_of_inj_on_of_card_le
    (fun w hw => c ⟨s(v, w), (G.mem_neighborFinset v w).mp hw⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => same_colour_eq c _ _ h) hst i (Finset.mem_univ _)
  exact ⟨w, (G.mem_neighborFinset v w).mp hw, hwi.symm⟩

theorem class_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcub : IsCubic G) (hcol : G.lineGraph.Colorable 3) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  obtain ⟨c⟩ := hcol
  refine ⟨fun i =>
    { verts := Set.univ
      Adj := fun u v => ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = i
      adj_sub := fun ⟨h, _⟩ => h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v ⟨h, hc⟩ => ⟨h.symm, by
        rw [show (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ from Subtype.ext Sym2.eq_swap]
        exact hc⟩⟩ }, fun i => ?_, ?_⟩
  · rw [Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨w, hw, hwi⟩ := colour_hit hcub c v i
    refine ⟨w, ⟨hw, hwi⟩, ?_⟩
    rintro w' ⟨h', hc'⟩
    exact same_colour_eq c h' hw (hc'.trans hwi.symm)
  · intro e
    induction e using Sym2.ind with
    | h u v =>
      rintro ⟨h0, h1, -⟩
      rw [Subgraph.mem_edgeSet] at h0 h1
      obtain ⟨_, c0⟩ := h0
      obtain ⟨_, c1⟩ := h1
      exact absurd (c0.symm.trans c1) (by decide)

/- ### 2. Connected-component decomposition -/

private lemma walk_lift_comp {V : Type} {G : SimpleGraph V} (c : G.ConnectedComponent)
    {x y : V} (p : G.Walk x y) (hx : x ∈ c.supp) :
    ∃ hy : y ∈ c.supp, (G.induce c.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | nil => exact ⟨hx, Reachable.refl _⟩
  | @cons u v w huv p ih =>
    have hv : v ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      exact (ConnectedComponent.eq.mpr huv.reachable).symm.trans hx
    obtain ⟨hw, hr⟩ := ih hv
    exact ⟨hw, (SimpleGraph.Adj.reachable (show (G.induce c.supp).Adj ⟨u, hx⟩ ⟨v, hv⟩ from huv)).trans hr⟩

private lemma induce_comp_connected {V : Type} {G : SimpleGraph V} (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  have : Nonempty c.supp := by
    obtain ⟨v, hv⟩ := c.exists_rep
    exact ⟨⟨v, (ConnectedComponent.mem_supp_iff c v).mpr hv⟩⟩
  refine ⟨fun x y => ?_⟩
  have hxy : G.Reachable x.1 y.1 := by
    have hx := (ConnectedComponent.mem_supp_iff c x.1).mp x.2
    have hy := (ConnectedComponent.mem_supp_iff c y.1).mp y.2
    exact ConnectedComponent.exact (hx.trans hy.symm)
  obtain ⟨p⟩ := hxy
  obtain ⟨_, hr⟩ := walk_lift_comp c p x.2
  exact hr

private lemma induce_comp_cubic {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcub : IsCubic G) (c : G.ConnectedComponent) :
    IsCubic (G.induce c.supp) := by
  intro x
  rw [← card_neighborFinset_eq_degree]
  have hbij : ((G.induce c.supp).neighborFinset x).card = (G.neighborFinset x.1).card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro w hw
      rw [mem_neighborFinset] at hw
      have hwc : w ∈ c.supp := by
        have hx := (ConnectedComponent.mem_supp_iff c x.1).mp x.2
        rw [ConnectedComponent.mem_supp_iff]
        exact (ConnectedComponent.eq.mpr hw.reachable).symm.trans hx
      exact ⟨⟨w, hwc⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩
  rw [hbij, card_neighborFinset_eq_degree]
  exact hcub x.1

private lemma induce_comp_bridgeless {V : Type} {G : SimpleGraph V} (hbr : G.IsBridgeless)
    (c : G.ConnectedComponent) : (G.induce c.supp).IsBridgeless := by
  intro e hmem he
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_edgeSet] at hmem
    rw [isBridge_iff] at he
    have hGnb : ¬ G.IsBridge s(x.1, y.1) := hbr s(x.1, y.1) hmem
    rw [isBridge_iff] at hGnb
    obtain ⟨p⟩ := not_not.mp hGnb
    have hlift : ∀ {a b : V} (q : (G.deleteEdges {s(x.1, y.1)}).Walk a b) (ha : a ∈ c.supp),
        ∃ hb : b ∈ c.supp, ((G.induce c.supp).deleteEdges {s(x, y)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q ha
      induction q with
      | nil => exact ⟨ha, Reachable.refl _⟩
      | @cons u v w huv q ih =>
        rw [deleteEdges_adj] at huv
        have hv : v ∈ c.supp := by
          rw [ConnectedComponent.mem_supp_iff] at ha ⊢
          exact (ConnectedComponent.eq.mpr huv.1.reachable).symm.trans ha
        obtain ⟨hw, hr⟩ := ih hv
        have hadj : ((G.induce c.supp).deleteEdges {s(x, y)}).Adj ⟨u, ha⟩ ⟨v, hv⟩ := by
          rw [deleteEdges_adj]
          refine ⟨huv.1, fun h => huv.2 ?_⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at h ⊢
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        exact ⟨hw, hadj.reachable.trans hr⟩
    obtain ⟨_, hr⟩ := hlift p x.2
    exact he hr

theorem fan_raspaud_of_connected
    (hconn : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsCubic G → G.IsBridgeless →
      ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcub : IsCubic G) (hbr : G.IsBridgeless) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  have hcomp : ∀ c : G.ConnectedComponent,
      ∃ M : Fin 3 → (G.induce c.supp).Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := fun c =>
    hconn (G.induce c.supp) (induce_comp_connected c) (induce_comp_cubic hcub c)
      (induce_comp_bridgeless hbr c)
  choose M hM_pm hM_disj using hcomp
  refine ⟨fun i =>
    { verts := Set.univ
      Adj := fun u v => ∃ (c : G.ConnectedComponent) (hu : u ∈ c.supp) (hv : v ∈ c.supp),
        (M c i).Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨c, hu, hv, hadj⟩ => (M c i).adj_sub hadj
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v ⟨c, hu, hv, hadj⟩ => ⟨c, hv, hu, ((M c i).adj_comm _ _).mp hadj⟩⟩ },
    fun i => ?_, ?_⟩
  · rw [Subgraph.isPerfectMatching_iff]
    intro v
    set c := G.connectedComponentMk v
    have hv : v ∈ c.supp := (ConnectedComponent.mem_supp_iff c v).mpr rfl
    obtain ⟨⟨w, hw⟩, hvw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp (hM_pm c i)) ⟨v, hv⟩
    refine ⟨w, ⟨c, hv, hw, hvw⟩, ?_⟩
    rintro w' ⟨c', hv', hw', hvw'⟩
    have hcc : c' = c := by
      have := (ConnectedComponent.mem_supp_iff c' v).mp hv'
      exact this.symm
    subst hcc
    exact congrArg Subtype.val (huniq ⟨w', hw'⟩ hvw')
  · intro e
    induction e using Sym2.ind with
    | h u v =>
      rintro ⟨h0, h1, h2⟩
      rw [Subgraph.mem_edgeSet] at h0 h1 h2
      obtain ⟨c0, hu0, hv0, ha0⟩ := h0
      obtain ⟨c1, hu1, hv1, ha1⟩ := h1
      obtain ⟨c2, hu2, hv2, ha2⟩ := h2
      have h01 : c0 = c1 := ((ConnectedComponent.mem_supp_iff c0 u).mp hu0).symm.trans
        ((ConnectedComponent.mem_supp_iff c1 u).mp hu1)
      have h02 : c0 = c2 := ((ConnectedComponent.mem_supp_iff c0 u).mp hu0).symm.trans
        ((ConnectedComponent.mem_supp_iff c2 u).mp hu2)
      rcases h01 with rfl; rcases h02 with rfl
      exact hM_disj c0 s(⟨u, hu0⟩, ⟨v, hv0⟩) ⟨ha0, ha1, ha2⟩

/- ### 3. Triangle contraction -/

/-- The unique neighbour of `u` outside `{u, v, w}` in a cubic graph where `{u, v, w}` is a
triangle. -/
private lemma exists_unique_ext_neighbor {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : IsCubic G)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    ∃! x : V, G.Adj u x ∧ x ≠ v ∧ x ≠ w := by
  have hvw_ne : v ≠ w := hvw.ne
  have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact huv
    · exact huw
  have hcard : (G.neighborFinset u \ {v, w}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree, hcub u,
      Finset.card_pair hvw_ne]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  refine ⟨x, ?_, ?_⟩
  · have hmem : x ∈ G.neighborFinset u \ {v, w} := by rw [hx]; simp
    simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
  · intro y ⟨huy, hyv, hyw⟩
    have hmem : y ∈ G.neighborFinset u \ {v, w} := by
      simp [mem_neighborFinset, huy, hyv, hyw]
    rw [hx, Finset.mem_singleton] at hmem
    exact hmem

/-- Push reachability forward along a map that sends every edge either to an edge or to a fixed vertex. -/
private lemma mapWalkContract {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (π : V → W) (hπ : ∀ a b, G.Adj a b → π a = π b ∨ H.Adj (π a) (π b))
    {x y : V} (p : G.Walk x y) : H.Reachable (π x) (π y) := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases hπ a b hab with heq | hadj
    · rw [heq]; exact ih
    · exact hadj.reachable.trans ih

set_option maxHeartbeats 800000 in
/-- Contract a triangle `{u, v, w}` with three pairwise distinct external neighbours `u', v', w'`
into a single vertex `none` in `Option {x : V // x ≠ u ∧ x ≠ v ∧ x ≠ w}`. -/
theorem triangle_contraction {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : IsCubic G) (hbr : G.IsBridgeless)
    {u v w u' v' w' : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (huu' : G.Adj u u') (hu'_ne_v : u' ≠ v) (hu'_ne_w : u' ≠ w)
    (hvv' : G.Adj v v') (hv'_ne_u : v' ≠ u) (hv'_ne_w : v' ≠ w)
    (hww' : G.Adj w w') (hw'_ne_u : w' ≠ u) (hw'_ne_v : w' ≠ v)
    (huv' : u' ≠ v') (hvw' : v' ≠ w') (huw' : u' ≠ w')
    (hIH : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → H.Connected → IsCubic H → H.IsBridgeless →
      ∃ M : Fin 3 → H.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  have hu'_out : u' ≠ u ∧ u' ≠ v ∧ u' ≠ w := ⟨huu'.ne.symm, hu'_ne_v, hu'_ne_w⟩
  have hv'_out : v' ≠ u ∧ v' ≠ v ∧ v' ≠ w := ⟨hv'_ne_u, hvv'.ne.symm, hv'_ne_w⟩
  have hw'_out : w' ≠ u ∧ w' ≠ v ∧ w' ≠ w := ⟨hw'_ne_u, hw'_ne_v, hww'.ne.symm⟩
  -- Uniqueness of external neighbours of u, v, w
  have hu_uniq : ∀ z, G.Adj u z → z = v ∨ z = w ∨ z = u' := by
    obtain ⟨x, _, huniq⟩ := exists_unique_ext_neighbor hcub huv hvw huw
    have hxu' : u' = x := huniq u' ⟨huu', hu'_ne_v, hu'_ne_w⟩
    intro z huz
    by_cases hzv : z = v
    · exact Or.inl hzv
    by_cases hzw : z = w
    · exact Or.inr (Or.inl hzw)
    exact Or.inr (Or.inr ((huniq z ⟨huz, hzv, hzw⟩).trans hxu'.symm))
  have hv_uniq : ∀ z, G.Adj v z → z = u ∨ z = w ∨ z = v' := by
    obtain ⟨x, _, huniq⟩ := exists_unique_ext_neighbor hcub huv.symm huw hvw
    have hxv' : v' = x := huniq v' ⟨hvv', hv'_ne_u, hv'_ne_w⟩
    intro z hvz
    by_cases hzu : z = u
    · exact Or.inl hzu
    by_cases hzw : z = w
    · exact Or.inr (Or.inl hzw)
    exact Or.inr (Or.inr ((huniq z ⟨hvz, hzu, hzw⟩).trans hxv'.symm))
  have hw_uniq : ∀ z, G.Adj w z → z = u ∨ z = v ∨ z = w' := by
    obtain ⟨x, _, huniq⟩ := exists_unique_ext_neighbor hcub huw.symm huv hvw.symm
    have hxw' : w' = x := huniq w' ⟨hww', hw'_ne_u, hw'_ne_v⟩
    intro z hwz
    by_cases hzu : z = u
    · exact Or.inl hzu
    by_cases hzv : z = v
    · exact Or.inr (Or.inl hzv)
    exact Or.inr (Or.inr ((huniq z ⟨hwz, hzu, hzv⟩).trans hxw'.symm))
  -- Contracted vertex type V'
  let Out := {x : V // x ≠ u ∧ x ≠ v ∧ x ≠ w}
  let V' := Option Out
  let u's : Out := ⟨u', hu'_out⟩
  let v's : Out := ⟨v', hv'_out⟩
  let w's : Out := ⟨w', hw'_out⟩
  let π : V → V' := fun x =>
    if h : x ≠ u ∧ x ≠ v ∧ x ≠ w then some ⟨x, h⟩ else none
  let G' : SimpleGraph V' :=
    { Adj := fun a b => match a, b with
        | none, none => False
        | none, some y => y.1 = u' ∨ y.1 = v' ∨ y.1 = w'
        | some x, none => x.1 = u' ∨ x.1 = v' ∨ x.1 = w'
        | some x, some y => G.Adj x.1 y.1
      symm := ⟨by
        rintro (x | x) (y | y) h
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨by
        rintro (x | x) h
        · exact h
        · exact G.ne_of_adj h rfl⟩ }
  -- Card bound: |V'| = |V| - 2 < |V|
  have hcard_lt : Fintype.card V' < Fintype.card V := by
    have hT : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hvw.ne]
      simp [huv.ne, huw.ne]
    have hOut : Fintype.card Out + 3 = Fintype.card V := by
      have h1 : Fintype.card Out = (Finset.univ \ ({u, v, w} : Finset V)).card := by
        rw [Fintype.card_subtype]
        congr 1; ext x; simp [not_or]
      rw [h1, Finset.card_sdiff, Finset.inter_univ, hT, Finset.card_univ]
      have h3 : 3 ≤ Fintype.card V := by
        calc 3 = ({u, v, w} : Finset V).card := hT.symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
          _ = Fintype.card V := Finset.card_univ
      omega
    have hV' : Fintype.card V' = Fintype.card Out + 1 := Fintype.card_option
    omega
  -- Contraction map sends edges to equal vertices or G'-edges
  have hπ_adj : ∀ a b, G.Adj a b → π a = π b ∨ G'.Adj (π a) (π b) := by
    intro a b hab
    by_cases ha : a ≠ u ∧ a ≠ v ∧ a ≠ w
    · by_cases hb : b ≠ u ∧ b ≠ v ∧ b ≠ w
      · right; simp [π, ha, hb, G', hab]
      · right
        dsimp only [π]
        rw [dif_pos ha, dif_neg hb]
        dsimp only [G']
        push Not at hb
        by_cases hbu : b = u
        · subst hbu
          rcases hu_uniq a hab.symm with rfl | rfl | rfl
          · exact absurd rfl ha.2.1
          · exact absurd rfl ha.2.2
          · exact Or.inl rfl
        by_cases hbv : b = v
        · subst hbv
          rcases hv_uniq a hab.symm with rfl | rfl | rfl
          · exact absurd rfl ha.1
          · exact absurd rfl ha.2.2
          · exact Or.inr (Or.inl rfl)
        have hbw : b = w := hb hbu hbv
        subst hbw
        rcases hw_uniq a hab.symm with rfl | rfl | rfl
        · exact absurd rfl ha.1
        · exact absurd rfl ha.2.1
        · exact Or.inr (Or.inr rfl)
    · by_cases hb : b ≠ u ∧ b ≠ v ∧ b ≠ w
      · right
        dsimp only [π]
        rw [dif_neg ha, dif_pos hb]
        dsimp only [G']
        push Not at ha
        by_cases hau : a = u
        · subst hau
          rcases hu_uniq b hab with rfl | rfl | rfl
          · exact absurd rfl hb.2.1
          · exact absurd rfl hb.2.2
          · exact Or.inl rfl
        by_cases hav : a = v
        · subst hav
          rcases hv_uniq b hab with rfl | rfl | rfl
          · exact absurd rfl hb.1
          · exact absurd rfl hb.2.2
          · exact Or.inr (Or.inl rfl)
        have haw : a = w := ha hau hav
        subst haw
        rcases hw_uniq b hab with rfl | rfl | rfl
        · exact absurd rfl hb.1
        · exact absurd rfl hb.2.1
        · exact Or.inr (Or.inr rfl)
      · left; simp [π, ha, hb]
  -- G' is connected
  have hG'_conn : G'.Connected := by
    refine ⟨fun a b => ?_⟩
    have ha : ∃ x : V, π x = a := by
      cases a with
      | none => exact ⟨u, by simp [π]⟩
      | some x => exact ⟨x.1, by simp [π, x.2]⟩
    have hb : ∃ y : V, π y = b := by
      cases b with
      | none => exact ⟨u, by simp [π]⟩
      | some y => exact ⟨y.1, by simp [π, y.2]⟩
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    obtain ⟨p⟩ := hconn x y
    exact mapWalkContract π hπ_adj p
  -- G' is cubic
  have hG'_cub : IsCubic G' := by
    intro a
    rw [← card_neighborFinset_eq_degree]
    cases a with
    | none =>
      have hset : G'.neighborFinset none = {some u's, some v's, some w's} := by
        ext b
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        cases b with
        | none => simp [G']
        | some y =>
          change (y.1 = u' ∨ y.1 = v' ∨ y.1 = w') ↔
            some y = some u's ∨ some y = some v's ∨ some y = some w's
          constructor
          · rintro (h | h | h)
            · exact Or.inl (congrArg some (Subtype.ext h))
            · exact Or.inr (Or.inl (congrArg some (Subtype.ext h)))
            · exact Or.inr (Or.inr (congrArg some (Subtype.ext h)))
          · rintro (h | h | h)
            · exact Or.inl (congrArg Subtype.val (Option.some.inj h))
            · exact Or.inr (Or.inl (congrArg Subtype.val (Option.some.inj h)))
            · exact Or.inr (Or.inr (congrArg Subtype.val (Option.some.inj h)))
      rw [hset, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; exact hvw' (congrArg (fun z : Option Out => z.map Subtype.val) h |> Option.some.inj)
      · simp [u's, v's, w's]
        exact ⟨fun h => huv' (congrArg Subtype.val (Option.some.inj h)),
               fun h => huw' (congrArg Subtype.val (Option.some.inj h))⟩
    | some x =>
      have hbij : (G'.neighborFinset (some x)).card = (G.neighborFinset x.1).card := by
        -- Map each G-neighbour z of x.1 to π z
        refine Finset.card_bij (fun (b : V') _ =>
          match b with
          | some y => y.1
          | none => if x.1 = u' then u else if x.1 = v' then v else w) ?_ ?_ ?_
        · intro b hb
          rw [mem_neighborFinset] at hb ⊢
          cases b with
          | some y => exact hb
          | none =>
            rcases hb with h1 | h2 | h3
            · simp [h1, huu'.symm]
            · simp [h2, huv'.symm, hvv'.symm]
            · simp [h3, huw'.symm, hvw'.symm, hww'.symm]
        · intro b₁ hb₁ b₂ hb₂ heq
          cases b₁ with
          | none =>
            cases b₂ with
            | none => rfl
            | some y₂ =>
              exfalso
              rw [mem_neighborFinset] at hb₁
              rcases hb₁ with h1 | h2 | h3
              · simp [h1] at heq; exact y₂.2.1 heq.symm
              · simp [h2, huv'.symm] at heq; exact y₂.2.2.1 heq.symm
              · simp [h3, huw'.symm, hvw'.symm] at heq; exact y₂.2.2.2 heq.symm
          | some y₁ =>
            cases b₂ with
            | none =>
              exfalso
              rw [mem_neighborFinset] at hb₂
              rcases hb₂ with h1 | h2 | h3
              · simp [h1] at heq; exact y₁.2.1 heq
              · simp [h2, huv'.symm] at heq; exact y₁.2.2.1 heq
              · simp [h3, huw'.symm, hvw'.symm] at heq; exact y₁.2.2.2 heq
            | some y₂ =>
              exact congrArg some (Subtype.ext heq)
        · intro z hz
          rw [mem_neighborFinset] at hz
          by_cases hzo : z ≠ u ∧ z ≠ v ∧ z ≠ w
          · exact ⟨some ⟨z, hzo⟩, (mem_neighborFinset _ _ _).mpr hz, rfl⟩
          · push Not at hzo
            by_cases hzu : z = u
            · subst hzu
              have hxu' : x.1 = u' := by
                rcases hu_uniq x.1 hz.symm with h | h | h
                · exact absurd h x.2.2.1
                · exact absurd h x.2.2.2
                · exact h
              exact ⟨none, (mem_neighborFinset _ _ _).mpr (Or.inl hxu'), by simp [hxu']⟩
            by_cases hzv : z = v
            · subst hzv
              have hxv' : x.1 = v' := by
                rcases hv_uniq x.1 hz.symm with h | h | h
                · exact absurd h x.2.1
                · exact absurd h x.2.2.2
                · exact h
              exact ⟨none, (mem_neighborFinset _ _ _).mpr (Or.inr (Or.inl hxv')),
                by simp [hxv', huv'.symm]⟩
            have hzw : z = w := hzo hzu hzv
            subst hzw
            have hxw' : x.1 = w' := by
              rcases hw_uniq x.1 hz.symm with h | h | h
              · exact absurd h x.2.1
              · exact absurd h x.2.2.1
              · exact h
            exact ⟨none, (mem_neighborFinset _ _ _).mpr (Or.inr (Or.inr hxw')),
              by simp [hxw', huw'.symm, hvw'.symm]⟩
      rw [hbij, card_neighborFinset_eq_degree]
      exact hcub x.1
  -- G' is bridgeless (via isBridge_iff: a walk avoiding the edge pushes forward cleanly)
  have hG'_br : G'.IsBridgeless := by
    intro e' hab' he'
    induction e' using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at hab'
      rw [isBridge_iff] at he'
      have hπ_some : ∀ p (z : Out), π p = some z → p = z.1 := by
        intro p z hp
        by_cases hpo : p ≠ u ∧ p ≠ v ∧ p ≠ w
        · simp [π, hpo] at hp; exact congrArg Subtype.val (Option.some.inj hp)
        · simp [π, hpo] at hp
      have hπ_none_adj : ∀ p q, G.Adj p q → π p = none →
          (q = u' → p = u) ∧ (q = v' → p = v) ∧ (q = w' → p = w) := by
        intro p q hpq hp
        have hpo : ¬ (p ≠ u ∧ p ≠ v ∧ p ≠ w) := by
          intro h; simp [π, h] at hp
        push Not at hpo
        refine ⟨?_, ?_, ?_⟩
        · intro hqu'
          rw [hqu'] at hpq
          by_cases hpu : p = u
          · exact hpu
          by_cases hpv : p = v
          · rw [hpv] at hpq
            rcases hv_uniq u' hpq with h | h | h
            · exact absurd h hu'_out.1
            · exact absurd h hu'_out.2.2
            · exact absurd h huv'
          have hpw : p = w := hpo hpu hpv
          rw [hpw] at hpq
          rcases hw_uniq u' hpq with h | h | h
          · exact absurd h hu'_out.1
          · exact absurd h hu'_out.2.1
          · exact absurd h huw'
        · intro hqv'
          rw [hqv'] at hpq
          by_cases hpu : p = u
          · rw [hpu] at hpq
            rcases hu_uniq v' hpq with h | h | h
            · exact absurd h hv'_out.2.1
            · exact absurd h hv'_out.2.2
            · exact absurd h huv'.symm
          by_cases hpv : p = v
          · exact hpv
          have hpw : p = w := hpo hpu hpv
          rw [hpw] at hpq
          rcases hw_uniq v' hpq with h | h | h
          · exact absurd h hv'_out.1
          · exact absurd h hv'_out.2.1
          · exact absurd h hvw'
        · intro hqw'
          rw [hqw'] at hpq
          by_cases hpu : p = u
          · rw [hpu] at hpq
            rcases hu_uniq w' hpq with h | h | h
            · exact absurd h hw'_out.2.1
            · exact absurd h hw'_out.2.2
            · exact absurd h huw'.symm
          by_cases hpv : p = v
          · rw [hpv] at hpq
            rcases hv_uniq w' hpq with h | h | h
            · exact absurd h hw'_out.1
            · exact absurd h hw'_out.2.2
            · exact absurd h hvw'.symm
          exact hpo hpu hpv
      -- Pick a G-edge (x, y) mapping to (a, b) that is the UNIQUE G-edge mapping to s(a, b)
      have hex : ∃ x y : V, G.Adj x y ∧ π x = a ∧ π y = b ∧
          ∀ p q : V, G.Adj p q → s(π p, π q) = s(a, b) → s(p, q) = s(x, y) := by
        cases a with
        | some x =>
          cases b with
          | some y =>
            refine ⟨x.1, y.1, hab', by simp [π, x.2], by simp [π, y.2], ?_⟩
            intro p q _ hspq
            simp only [Sym2.eq_iff] at hspq ⊢
            rcases hspq with ⟨hp, hq⟩ | ⟨hp, hq⟩
            · exact Or.inl ⟨hπ_some p x hp, hπ_some q y hq⟩
            · exact Or.inr ⟨hπ_some p y hp, hπ_some q x hq⟩
          | none =>
            rcases hab' with h1 | h2 | h3
            · refine ⟨x.1, u, h1 ▸ huu'.symm, by simp [π, x.2], by simp [π], ?_⟩
              intro p q hpq hspq
              simp only [Sym2.eq_iff] at hspq ⊢
              rcases hspq with ⟨hp, hq⟩ | ⟨hp, hq⟩
              · have hp' := hπ_some p x hp
                exact Or.inl ⟨hp', (hπ_none_adj q p hpq.symm hq).1 (hp'.trans h1)⟩
              · have hq' := hπ_some q x hq
                exact Or.inr ⟨(hπ_none_adj p q hpq hp).1 (hq'.trans h1), hq'⟩
            · refine ⟨x.1, v, h2 ▸ hvv'.symm, by simp [π, x.2], by simp [π], ?_⟩
              intro p q hpq hspq
              simp only [Sym2.eq_iff] at hspq ⊢
              rcases hspq with ⟨hp, hq⟩ | ⟨hp, hq⟩
              · have hp' := hπ_some p x hp
                exact Or.inl ⟨hp', (hπ_none_adj q p hpq.symm hq).2.1 (hp'.trans h2)⟩
              · have hq' := hπ_some q x hq
                exact Or.inr ⟨(hπ_none_adj p q hpq hp).2.1 (hq'.trans h2), hq'⟩
            · refine ⟨x.1, w, h3 ▸ hww'.symm, by simp [π, x.2], by simp [π], ?_⟩
              intro p q hpq hspq
              simp only [Sym2.eq_iff] at hspq ⊢
              rcases hspq with ⟨hp, hq⟩ | ⟨hp, hq⟩
              · have hp' := hπ_some p x hp
                exact Or.inl ⟨hp', (hπ_none_adj q p hpq.symm hq).2.2 (hp'.trans h3)⟩
              · have hq' := hπ_some q x hq
                exact Or.inr ⟨(hπ_none_adj p q hpq hp).2.2 (hq'.trans h3), hq'⟩
        | none =>
          cases b with
          | none => exact False.elim hab'
          | some y =>
            rcases hab' with h1 | h2 | h3
            · refine ⟨u, y.1, h1 ▸ huu', by simp [π], by simp [π, y.2], ?_⟩
              intro p q hpq hspq
              simp only [Sym2.eq_iff] at hspq ⊢
              rcases hspq with ⟨hp, hq⟩ | ⟨hp, hq⟩
              · have hq' := hπ_some q y hq
                exact Or.inl ⟨(hπ_none_adj p q hpq hp).1 (hq'.trans h1), hq'⟩
              · have hp' := hπ_some p y hp
                exact Or.inr ⟨hp', (hπ_none_adj q p hpq.symm hq).1 (hp'.trans h1)⟩
            · refine ⟨v, y.1, h2 ▸ hvv', by simp [π], by simp [π, y.2], ?_⟩
              intro p q hpq hspq
              simp only [Sym2.eq_iff] at hspq ⊢
              rcases hspq with ⟨hp, hq⟩ | ⟨hp, hq⟩
              · have hq' := hπ_some q y hq
                exact Or.inl ⟨(hπ_none_adj p q hpq hp).2.1 (hq'.trans h2), hq'⟩
              · have hp' := hπ_some p y hp
                exact Or.inr ⟨hp', (hπ_none_adj q p hpq.symm hq).2.1 (hp'.trans h2)⟩
            · refine ⟨w, y.1, h3 ▸ hww', by simp [π], by simp [π, y.2], ?_⟩
              intro p q hpq hspq
              simp only [Sym2.eq_iff] at hspq ⊢
              rcases hspq with ⟨hp, hq⟩ | ⟨hp, hq⟩
              · have hq' := hπ_some q y hq
                exact Or.inl ⟨(hπ_none_adj p q hpq hp).2.2 (hq'.trans h3), hq'⟩
              · have hp' := hπ_some p y hp
                exact Or.inr ⟨hp', (hπ_none_adj q p hpq.symm hq).2.2 (hp'.trans h3)⟩
      obtain ⟨x, y, hxy, rfl, rfl, huniq_e⟩ := hex
      have hGnb : ¬ G.IsBridge s(x, y) := hbr s(x, y) hxy
      rw [isBridge_iff] at hGnb
      obtain ⟨p⟩ := not_not.mp hGnb
      have hπ_del : ∀ c d, (G.deleteEdges {s(x, y)}).Adj c d →
          π c = π d ∨ (G'.deleteEdges {s(π x, π y)}).Adj (π c) (π d) := by
        intro c d hcd
        rw [deleteEdges_adj] at hcd
        rcases hπ_adj c d hcd.1 with heq | hadj
        · exact Or.inl heq
        · right
          rw [deleteEdges_adj]
          refine ⟨hadj, fun hmem => hcd.2 ?_⟩
          rw [Set.mem_singleton_iff] at hmem ⊢
          exact huniq_e c d hcd.1 hmem
      exact he' (mapWalkContract π hπ_del p)
  -- Apply strong induction hypothesis to G'
  obtain ⟨M', hM'_pm, hM'_disj⟩ := hIH G' hcard_lt hG'_conn hG'_cub hG'_br
  -- Lift M' : Fin 3 → G'.Subgraph back to G
  let liftAdj (i : Fin 3) (x y : V) : Prop :=
    (∃ (hx : x ≠ u ∧ x ≠ v ∧ x ≠ w) (hy : y ≠ u ∧ y ≠ v ∧ y ≠ w),
      (M' i).Adj (some ⟨x, hx⟩) (some ⟨y, hy⟩)) ∨
    ((M' i).Adj none (some u's) ∧
      ((x = u ∧ y = u') ∨ (x = u' ∧ y = u) ∨ (x = v ∧ y = w) ∨ (x = w ∧ y = v))) ∨
    ((M' i).Adj none (some v's) ∧
      ((x = v ∧ y = v') ∨ (x = v' ∧ y = v) ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u))) ∨
    ((M' i).Adj none (some w's) ∧
      ((x = w ∧ y = w') ∨ (x = w' ∧ y = w) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)))
  -- Helper: in M' i, none is matched to a unique vertex among some u's, some v's, some w's
  have hnone_match : ∀ i : Fin 3,
      ((M' i).Adj none (some u's) ∧ ¬ (M' i).Adj none (some v's) ∧ ¬ (M' i).Adj none (some w's)) ∨
      ((M' i).Adj none (some v's) ∧ ¬ (M' i).Adj none (some u's) ∧ ¬ (M' i).Adj none (some w's)) ∨
      ((M' i).Adj none (some w's) ∧ ¬ (M' i).Adj none (some u's) ∧ ¬ (M' i).Adj none (some v's)) := by
    intro i
    obtain ⟨t, ht, ht_uniq⟩ := (Subgraph.isPerfectMatching_iff.mp (hM'_pm i)) none
    have hadj : G'.Adj none t := (M' i).adj_sub ht
    cases t with
    | none => exact False.elim hadj
    | some z =>
      rcases hadj with hz | hz | hz
      · have hze : z = u's := Subtype.ext hz
        subst hze
        left
        refine ⟨ht, fun hv => ?_, fun hw => ?_⟩
        · exact huv' (congrArg (fun a : Option Out => a.map Subtype.val) (ht_uniq _ hv) |> Option.some.inj).symm
        · exact huw' (congrArg (fun a : Option Out => a.map Subtype.val) (ht_uniq _ hw) |> Option.some.inj).symm
      · have hze : z = v's := Subtype.ext hz
        subst hze
        right; left
        refine ⟨ht, fun hu => ?_, fun hw => ?_⟩
        · exact huv' (congrArg (fun a : Option Out => a.map Subtype.val) (ht_uniq _ hu) |> Option.some.inj)
        · exact hvw' (congrArg (fun a : Option Out => a.map Subtype.val) (ht_uniq _ hw) |> Option.some.inj).symm
      · have hze : z = w's := Subtype.ext hz
        subst hze
        right; right
        refine ⟨ht, fun hu => ?_, fun hv => ?_⟩
        · exact huw' (congrArg (fun a : Option Out => a.map Subtype.val) (ht_uniq _ hu) |> Option.some.inj)
        · exact hvw' (congrArg (fun a : Option Out => a.map Subtype.val) (ht_uniq _ hv) |> Option.some.inj)
  refine ⟨fun i =>
    { verts := Set.univ
      Adj := liftAdj i
      adj_sub := by
        intro x y h
        rcases h with ⟨hx, hy, hm⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact (M' i).adj_sub hm
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huu'
          · exact huu'.symm
          · exact hvw
          · exact hvw.symm
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvv'
          · exact hvv'.symm
          · exact huw
          · exact huw.symm
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hww'
          · exact hww'.symm
          · exact huv
          · exact huv.symm
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun x y h => by
        rcases h with ⟨hx, hy, hm⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩
        · exact Or.inl ⟨hy, hx, ((M' i).adj_comm _ _).mp hm⟩
        · exact Or.inr (Or.inl ⟨hm, by tauto⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hm, by tauto⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hm, by tauto⟩))⟩ },
    fun i => ?_, ?_⟩
  · -- Each lifted M i is a perfect matching of G
    rw [Subgraph.isPerfectMatching_iff]
    intro x
    by_cases hxu : x = u
    · subst hxu
      rcases hnone_match i with ⟨hu1, hv0, hw0⟩ | ⟨hv1, hu0, hw0⟩ | ⟨hw1, hu0, hv0⟩
      · refine ⟨u', Or.inr (Or.inl ⟨hu1, Or.inl ⟨rfl, rfl⟩⟩), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨_, h⟩ | ⟨hv1', _⟩ | ⟨hw1', _⟩
        · exact absurd rfl hx.1
        · rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · rfl
          · exact absurd h1.symm hu'_out.1
          · exact absurd h1 huv.ne
          · exact absurd h1 huw.ne
        · exact absurd hv1' hv0
        · exact absurd hw1' hw0
      · refine ⟨w, Or.inr (Or.inr (Or.inl ⟨hv1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨hu1', _⟩ | ⟨_, h⟩ | ⟨hw1', _⟩
        · exact absurd rfl hx.1
        · exact absurd hu1' hu0
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact absurd h1 huv.ne
          · exact absurd h1.symm hv'_out.1
          · rfl
          · exact absurd h1 huw.ne
        · exact absurd hw1' hw0
      · refine ⟨v, Or.inr (Or.inr (Or.inr ⟨hw1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨hu1', _⟩ | ⟨hv1', _⟩ | ⟨_, h⟩
        · exact absurd rfl hx.1
        · exact absurd hu1' hu0
        · exact absurd hv1' hv0
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact absurd h1 huw.ne
          · exact absurd h1.symm hw'_out.1
          · rfl
          · exact absurd h1 huv.ne
    by_cases hxv : x = v
    · subst hxv
      rcases hnone_match i with ⟨hu1, hv0, hw0⟩ | ⟨hv1, hu0, hw0⟩ | ⟨hw1, hu0, hv0⟩
      · refine ⟨w, Or.inr (Or.inl ⟨hu1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨_, h⟩ | ⟨hv1', _⟩ | ⟨hw1', _⟩
        · exact absurd rfl hx.2.1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact absurd h1 huv.ne.symm
          · exact absurd h1.symm hu'_out.2.1
          · rfl
          · exact absurd h1 hvw.ne
        · exact absurd hv1' hv0
        · exact absurd hw1' hw0
      · refine ⟨v', Or.inr (Or.inr (Or.inl ⟨hv1, Or.inl ⟨rfl, rfl⟩⟩)), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨hu1', _⟩ | ⟨_, h⟩ | ⟨hw1', _⟩
        · exact absurd rfl hx.2.1
        · exact absurd hu1' hu0
        · rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · rfl
          · exact absurd h1.symm hv'_out.2.1
          · exact absurd h1 huv.ne.symm
          · exact absurd h1 hvw.ne
        · exact absurd hw1' hw0
      · refine ⟨u, Or.inr (Or.inr (Or.inr ⟨hw1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨hu1', _⟩ | ⟨hv1', _⟩ | ⟨_, h⟩
        · exact absurd rfl hx.2.1
        · exact absurd hu1' hu0
        · exact absurd hv1' hv0
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact absurd h1 hvw.ne
          · exact absurd h1.symm hw'_out.2.1
          · exact absurd h1 huv.ne.symm
          · rfl
    by_cases hxw : x = w
    · subst hxw
      rcases hnone_match i with ⟨hu1, hv0, hw0⟩ | ⟨hv1, hu0, hw0⟩ | ⟨hw1, hu0, hv0⟩
      · refine ⟨v, Or.inr (Or.inl ⟨hu1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨_, h⟩ | ⟨hv1', _⟩ | ⟨hw1', _⟩
        · exact absurd rfl hx.2.2
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact absurd h1 huw.ne.symm
          · exact absurd h1.symm hu'_out.2.2
          · exact absurd h1 hvw.ne.symm
          · rfl
        · exact absurd hv1' hv0
        · exact absurd hw1' hw0
      · refine ⟨u, Or.inr (Or.inr (Or.inl ⟨hv1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨hu1', _⟩ | ⟨_, h⟩ | ⟨hw1', _⟩
        · exact absurd rfl hx.2.2
        · exact absurd hu1' hu0
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact absurd h1 hvw.ne.symm
          · exact absurd h1.symm hv'_out.2.2
          · exact absurd h1 huw.ne.symm
          · rfl
        · exact absurd hw1' hw0
      · refine ⟨w', Or.inr (Or.inr (Or.inr ⟨hw1, Or.inl ⟨rfl, rfl⟩⟩)), ?_⟩
        intro y hy
        rcases hy with ⟨hx, _, _⟩ | ⟨hu1', _⟩ | ⟨hv1', _⟩ | ⟨_, h⟩
        · exact absurd rfl hx.2.2
        · exact absurd hu1' hu0
        · exact absurd hv1' hv0
        · rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · rfl
          · exact absurd h1.symm hw'_out.2.2
          · exact absurd h1 huw.ne.symm
          · exact absurd h1 hvw.ne.symm
    -- Now x is outside {u, v, w}
    have hx_out : x ≠ u ∧ x ≠ v ∧ x ≠ w := ⟨hxu, hxv, hxw⟩
    obtain ⟨t, ht, ht_uniq⟩ := (Subgraph.isPerfectMatching_iff.mp (hM'_pm i)) (some ⟨x, hx_out⟩)
    cases t with
    | some y =>
      refine ⟨y.1, Or.inl ⟨hx_out, y.2, ht⟩, ?_⟩
      intro z hz
      rcases hz with ⟨_, hz_out, hmz⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩
      · exact congrArg (fun a : Option Out => a.map Subtype.val) (ht_uniq (some ⟨z, hz_out⟩) hmz)
          |> Option.some.inj
      · rcases h with ⟨h1, _⟩ | ⟨rfl, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hxu
        · exfalso
          exact Option.some_ne_none _ (ht_uniq none (((M' i).adj_comm _ _).mp hm)).symm
        · exact absurd h1 hxv
        · exact absurd h1 hxw
      · rcases h with ⟨h1, _⟩ | ⟨rfl, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hxv
        · exfalso
          exact Option.some_ne_none _ (ht_uniq none (((M' i).adj_comm _ _).mp hm)).symm
        · exact absurd h1 hxu
        · exact absurd h1 hxw
      · rcases h with ⟨h1, _⟩ | ⟨rfl, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hxw
        · exfalso
          exact Option.some_ne_none _ (ht_uniq none (((M' i).adj_comm _ _).mp hm)).symm
        · exact absurd h1 hxu
        · exact absurd h1 hxv
    | none =>
      have hadj : G'.Adj (some ⟨x, hx_out⟩) none := (M' i).adj_sub ht
      rcases hadj with h1 | h2 | h3
      · have hx_eq : x = u' := h1
        subst hx_eq
        have hmu : (M' i).Adj none (some u's) := ((M' i).adj_comm _ _).mp ht
        refine ⟨u, Or.inr (Or.inl ⟨hmu, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩), ?_⟩
        intro z hz
        rcases hz with ⟨_, hz_out, hmz⟩ | ⟨_, h⟩ | ⟨hmv, h⟩ | ⟨hmw, h⟩
        · exact absurd (ht_uniq (some ⟨z, hz_out⟩) hmz) (Option.some_ne_none _)
        · rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxu
          · rfl
          · exact absurd h1 hxv
          · exact absurd h1 hxw
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxv
          · exact absurd h1 huv'
          · exact absurd h1 hxu
          · exact absurd h1 hxw
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxw
          · exact absurd h1 huw'
          · exact absurd h1 hxu
          · exact absurd h1 hxv
      · have hx_eq : x = v' := h2
        subst hx_eq
        have hmv : (M' i).Adj none (some v's) := ((M' i).adj_comm _ _).mp ht
        refine ⟨v, Or.inr (Or.inr (Or.inl ⟨hmv, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)), ?_⟩
        intro z hz
        rcases hz with ⟨_, hz_out, hmz⟩ | ⟨hmu, h⟩ | ⟨_, h⟩ | ⟨hmw, h⟩
        · exact absurd (ht_uniq (some ⟨z, hz_out⟩) hmz) (Option.some_ne_none _)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxu
          · exact absurd h1 huv'.symm
          · exact absurd h1 hxv
          · exact absurd h1 hxw
        · rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxv
          · rfl
          · exact absurd h1 hxu
          · exact absurd h1 hxw
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxw
          · exact absurd h1 hvw'
          · exact absurd h1 hxu
          · exact absurd h1 hxv
      · have hx_eq : x = w' := h3
        subst hx_eq
        have hmw : (M' i).Adj none (some w's) := ((M' i).adj_comm _ _).mp ht
        refine ⟨w, Or.inr (Or.inr (Or.inr ⟨hmw, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)), ?_⟩
        intro z hz
        rcases hz with ⟨_, hz_out, hmz⟩ | ⟨hmu, h⟩ | ⟨hmv, h⟩ | ⟨_, h⟩
        · exact absurd (ht_uniq (some ⟨z, hz_out⟩) hmz) (Option.some_ne_none _)
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxu
          · exact absurd h1 huw'.symm
          · exact absurd h1 hxv
          · exact absurd h1 hxw
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxv
          · exact absurd h1 hvw'.symm
          · exact absurd h1 hxu
          · exact absurd h1 hxw
        · rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd h1 hxw
          · rfl
          · exact absurd h1 hxu
          · exact absurd h1 hxv
  · -- Empty triple intersection
    intro e
    induction e using Sym2.ind with
    | h x y =>
      rintro ⟨h0, h1, h2⟩
      rw [Subgraph.mem_edgeSet] at h0 h1 h2
      have h_out : ∀ {hx hy}, (∀ i, liftAdj i x y → (M' i).Adj (some ⟨x, hx⟩) (some ⟨y, hy⟩)) := by
        intro hx hy i hi
        rcases hi with ⟨_, _, hm⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact hm
        · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hx.1
          · exact absurd rfl hy.1
          · exact absurd rfl hx.2.1
          · exact absurd rfl hx.2.2
        · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hx.2.1
          · exact absurd rfl hy.2.1
          · exact absurd rfl hx.1
          · exact absurd rfl hx.2.2
        · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hx.2.2
          · exact absurd rfl hy.2.2
          · exact absurd rfl hx.1
          · exact absurd rfl hx.2.1
      have hU_sym : ∀ {p q : V},
          ((p = u ∧ q = u') ∨ (p = u' ∧ q = u) ∨ (p = v ∧ q = w) ∨ (p = w ∧ q = v)) →
          s(p, q) = s(u, u') ∨ s(p, q) = s(v, w) := by
        rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl (Sym2.eq_swap)
        · exact Or.inr rfl
        · exact Or.inr (Sym2.eq_swap)
      have hV_sym : ∀ {p q : V},
          ((p = v ∧ q = v') ∨ (p = v' ∧ q = v) ∨ (p = u ∧ q = w) ∨ (p = w ∧ q = u)) →
          s(p, q) = s(v, v') ∨ s(p, q) = s(u, w) := by
        rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl (Sym2.eq_swap)
        · exact Or.inr rfl
        · exact Or.inr (Sym2.eq_swap)
      have hW_sym : ∀ {p q : V},
          ((p = w ∧ q = w') ∨ (p = w' ∧ q = w) ∨ (p = u ∧ q = v) ∨ (p = v ∧ q = u)) →
          s(p, q) = s(w, w') ∨ s(p, q) = s(u, v) := by
        rintro p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl (Sym2.eq_swap)
        · exact Or.inr rfl
        · exact Or.inr (Sym2.eq_swap)
      have hne_uv : ∀ {e : Sym2 V},
          (e = s(u, u') ∨ e = s(v, w)) → (e = s(v, v') ∨ e = s(u, w)) → False := by
        intro e he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
          simp only [Sym2.eq_iff] at h
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact huv.ne h1
          · exact hv'_out.1 h1.symm
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu'_out.2.2 h2
          · exact huw.ne h1
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hv'_out.2.2 h2.symm
          · exact hv'_out.2.1 h1.symm
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact huv.ne.symm h1
          · exact hvw.ne h1
      have hne_uw : ∀ {e : Sym2 V},
          (e = s(u, u') ∨ e = s(v, w)) → (e = s(w, w') ∨ e = s(u, v)) → False := by
        intro e he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
          simp only [Sym2.eq_iff] at h
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact huw.ne h1
          · exact hw'_out.1 h1.symm
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hu'_out.2.1 h2
          · exact huv.ne h1
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvw.ne h1
          · exact hw'_out.2.1 h1.symm
        · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv.ne.symm h1
          · exact huw.ne.symm h2
      have hne_vw : ∀ {e : Sym2 V},
          (e = s(v, v') ∨ e = s(u, w)) → (e = s(w, w') ∨ e = s(u, v)) → False := by
        intro e he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with h | h <;>
          simp only [Sym2.eq_iff] at h
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hvw.ne h1
          · exact hw'_out.2.1 h1.symm
        · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv.ne.symm h1
          · exact hv'_out.1 h2
        · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact huw.ne h1
          · exact hw'_out.1 h1.symm
        · rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hvw.ne.symm h2
          · exact huv.ne h1
      have h_u : ∀ (p q : V),
          ((p = u ∧ q = u') ∨ (p = u' ∧ q = u) ∨ (p = v ∧ q = w) ∨ (p = w ∧ q = v)) →
          ∀ i, liftAdj i p q → (M' i).Adj none (some u's) := by
        intro p q hpq i hi
        rcases hi with ⟨hp, hq, _⟩ | ⟨hm, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · rcases hpq with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hp.1
          · exact absurd rfl hq.1
          · exact absurd rfl hp.2.1
          · exact absurd rfl hp.2.2
        · exact hm
        · exact False.elim (hne_uv (hU_sym hpq) (hV_sym h))
        · exact False.elim (hne_uw (hU_sym hpq) (hW_sym h))
      have h_v : ∀ (p q : V),
          ((p = v ∧ q = v') ∨ (p = v' ∧ q = v) ∨ (p = u ∧ q = w) ∨ (p = w ∧ q = u)) →
          ∀ i, liftAdj i p q → (M' i).Adj none (some v's) := by
        intro p q hpq i hi
        rcases hi with ⟨hp, hq, _⟩ | ⟨_, h⟩ | ⟨hm, _⟩ | ⟨_, h⟩
        · rcases hpq with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hp.2.1
          · exact absurd rfl hq.2.1
          · exact absurd rfl hp.1
          · exact absurd rfl hp.2.2
        · exact False.elim (hne_uv (hU_sym h) (hV_sym hpq))
        · exact hm
        · exact False.elim (hne_vw (hV_sym hpq) (hW_sym h))
      have h_w : ∀ (p q : V),
          ((p = w ∧ q = w') ∨ (p = w' ∧ q = w) ∨ (p = u ∧ q = v) ∨ (p = v ∧ q = u)) →
          ∀ i, liftAdj i p q → (M' i).Adj none (some w's) := by
        intro p q hpq i hi
        rcases hi with ⟨hp, hq, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hm, _⟩
        · rcases hpq with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact absurd rfl hp.2.2
          · exact absurd rfl hq.2.2
          · exact absurd rfl hp.1
          · exact absurd rfl hp.2.1
        · exact False.elim (hne_uw (hU_sym h) (hW_sym hpq))
        · exact False.elim (hne_vw (hV_sym h) (hW_sym hpq))
        · exact hm
      rcases h0 with ⟨hx, hy, hm0⟩ | ⟨hm0, hpq⟩ | ⟨hm0, hpq⟩ | ⟨hm0, hpq⟩
      · exact hM'_disj s(some ⟨x, hx⟩, some ⟨y, hy⟩) ⟨hm0, h_out 1 h1, h_out 2 h2⟩
      · exact hM'_disj s(none, some u's) ⟨hm0, h_u x y hpq 1 h1, h_u x y hpq 2 h2⟩
      · exact hM'_disj s(none, some v's) ⟨hm0, h_v x y hpq 1 h1, h_v x y hpq 2 h2⟩
      · exact hM'_disj s(none, some w's) ⟨hm0, h_w x y hpq 1 h1, h_w x y hpq 2 h2⟩

/- ### 4. Main reduction -/

theorem connected_strong_ind (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected → IsCubic G → G.IsBridgeless →
      ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hconn hcub hbr
    by_cases hcol : G.lineGraph.Colorable 3
    · exact class_one G hcub hcol
    by_cases htf : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w
    · exact h2 G hconn hcub hbr hcol htf
    push Not at htf
    obtain ⟨u, v, w, huv, hvw, huw⟩ := htf
    obtain ⟨u', ⟨huu', hu'_ne_v, hu'_ne_w⟩, _⟩ := exists_unique_ext_neighbor hcub huv hvw huw
    obtain ⟨v', ⟨hvv', hv'_ne_u, hv'_ne_w⟩, _⟩ := exists_unique_ext_neighbor hcub huv.symm huw hvw
    obtain ⟨w', ⟨hww', hw'_ne_u, hw'_ne_v⟩, _⟩ := exists_unique_ext_neighbor hcub huw.symm huv hvw.symm
    by_cases huv' : u' = v'
    · subst huv'
      exact h1 G hconn hcub hbr hcol ⟨u, v, w, u', hu'_ne_w.symm, huv, huw, hvw, huu', hvv'⟩
    by_cases hvw' : v' = w'
    · subst hvw'
      exact h1 G hconn hcub hbr hcol ⟨v, w, u, v', hv'_ne_u.symm, hvw, huv.symm, huw.symm, hvv', hww'⟩
    by_cases huw' : u' = w'
    · subst huw'
      exact h1 G hconn hcub hbr hcol ⟨u, w, v, u', hu'_ne_v.symm, huw, huv, hvw.symm, huu', hww'⟩
    exact triangle_contraction hconn hcub hbr huv hvw huw huu' hu'_ne_v hu'_ne_w
      hvv' hv'_ne_u hv'_ne_w hww' hw'_ne_u hw'_ne_v huv' hvw' huw'
      (fun H _ hlt => ih _ (hcard ▸ hlt) H rfl)

theorem main : H1 → H2 →
    type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud := by
  intro h1 h2 V _ _ G _ hcub hbr
  exact fan_raspaud_of_connected (fun H => connected_strong_ind h1 h2 _ H rfl) G hcub hbr

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R4
