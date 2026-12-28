import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2

-- Reduction opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2.R3 of step opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3

open SimpleGraph Finset
open scoped Classical

private lemma peel {V : Type} [Fintype V] (G : SimpleGraph V) (T : ℕ)
    (hd : ((2*T+1 : ℕ) : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ x ∈ S, T < (S.filter (G.Adj x)).card := by
  have n : 0 < (Fintype.card V : ℝ) := by
    by_contra! he
    have h0 : (Fintype.card V : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    rw [h0, div_zero] at hd
    norm_cast at hd
  have e : (2*T+1)*Fintype.card V ≤ 2*G.edgeSet.ncard := by
    exact_mod_cast (le_div_iff₀ n).mp hd
  have hn : 0 < Fintype.card V := by exact_mod_cast n
  let P : Set (Finset V) := {S | 2*T*S.card < ∑ x ∈ S, (S.filter (G.Adj x)).card}
  have hp : univ ∈ P := by
    change 2*T*univ.card < ∑ x : V, (univ.filter (G.Adj x)).card
    rw [card_univ]
    have eq : (∑ x : V, (univ.filter (G.Adj x)).card) = 2*G.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_edgeSet,← sum_degrees_eq_twice_card_edges]
      exact sum_congr rfl fun x _ => by rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    rw [eq]
    nlinarith
  obtain ⟨S,hS,hmin⟩ := P.toFinite.exists_minimal ⟨_,hp⟩
  change 2*T*S.card < ∑ x ∈ S, (S.filter (G.Adj x)).card at hS
  refine ⟨S, ?_, ?_⟩
  · by_contra! h
    simp [h] at hS
  intro x hx
  have e' : ∑ y ∈ S.erase x, ((S.erase x).filter (G.Adj y)).card ≤ 2*T*(S.erase x).card := by
    by_contra! he
    exact notMem_erase x S (hmin (show S.erase x ∈ P from he) (erase_subset _ _) hx)
  have total : (∑ y ∈ S, (S.filter (G.Adj y)).card) =
      (∑ y ∈ S.erase x, ((S.erase x).filter (G.Adj y)).card) + 2 * (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]
    rw [← sum_erase_add S _ hx, sum_comm (s := S.erase x) (t := S),
      ← sum_erase_add S (fun z => ∑ y ∈ S.erase x, if G.Adj y z then 1 else 0) hx]
    have swap : (∑ y ∈ S.erase x, if G.Adj y x then 1 else 0 : ℕ) =
        ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
      rw [← sum_erase_add S (fun y => if G.Adj x y then 1 else 0) hx, if_neg (G.loopless.irrefl x),add_zero]
      exact sum_congr rfl fun y _ => by rw [adj_comm]
    rw [swap, sum_comm (s := S.erase x) (t := S.erase x)]
    omega
  have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  have sz : S.card = (S.erase x).card + 1 := by rw [card_erase_of_mem hx];omega
  rw [total,sz,mul_add,mul_one] at hS
  omega

private lemma close_path {V : Type} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (h : G.Adj y x) (hl : 1 < p.length) :
    (p.append h.toWalk).IsCycle := by
  have h1 : h.toWalk.IsPath := by
    change (Walk.cons h Walk.nil).IsPath
    exact Walk.IsPath.cons (by simp) (by simp [h.ne])
  apply hp.isCycle_append h1 _ (Or.inl hl)
  have nx : x ∉ p.support.tail := by
    cases p with
    | nil => simp
    | cons e q => exact (List.nodup_cons.mp hp.support_nodup).1
  intro z hz hz'
  change z ∈ [x] at hz'
  simp only [List.mem_singleton] at hz'
  exact nx (hz' ▸ hz)

private lemma long_cycle {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℕ) (hg : 3 < g)
    (S : Finset V) (hs : S.Nonempty) (large : ∀ x ∈ S, g < (S.filter (G.Adj x)).card) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ g < p.length := by
  let A := (range (Fintype.card V)).filter fun n =>
    ∃ x ∈ S, ∃ y : V, ∃ p : G.Walk x y, p.IsPath ∧ p.length = n
  obtain ⟨u,hu⟩ := hs
  have an : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Fintype.card_pos_iff.mpr ⟨u⟩),
    u,hu,u,Walk.nil,by simp⟩⟩
  obtain ⟨x,hx,y,p,hp,pl⟩ := (mem_filter.mp (max'_mem A an)).2
  have outside : ¬ S.filter (G.Adj x) ⊆ (p.support.take g).toFinset := by
    intro h
    have b := (card_le_card h).trans (List.toFinset_card_le _)
    rw [List.length_take] at b
    exact (large x hx).not_ge (b.trans (min_le_left _ _))
  obtain ⟨z,hz,far⟩ := not_subset.mp outside
  obtain ⟨zs,ez⟩ := mem_filter.mp hz
  have zm : z ∈ p.support := by
    by_contra nz
    have ext : (Walk.cons ez.symm p).IsPath := hp.cons nz
    have em : (Walk.cons ez.symm p).length ∈ A := mem_filter.mpr
      ⟨mem_range.mpr ext.length_lt,z,zs,y,_,ext,rfl⟩
    have b : p.length+1 ≤ A.max' an := le_max' A _ em
    omega
  have ql : g ≤ (p.takeUntil z zm).length := by
    rw [Walk.length_takeUntil]
    by_contra! a
    have l := List.idxOf_lt_length_of_mem zm
    exact far (List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr
      ⟨_,lt_min a l,List.getElem_idxOf l⟩))
  refine ⟨x,_,close_path _ (hp.takeUntil zm) ez.symm (by omega),?_⟩
  rw [Walk.length_append]
  change g < (p.takeUntil z zm).length + 1
  omega

private lemma cycle_counts {V : Type} {G : SimpleGraph V} {x : V} {p : G.Walk x x}
    (hp : p.IsCycle) :
    p.toSubgraph.verts.ncard = p.length ∧ p.toSubgraph.edgeSet.ncard = p.length := by
  have verts : p.toSubgraph.verts = (p.support.tail.toFinset : Set V) := by
    ext v
    rw [Walk.mem_verts_toSubgraph,mem_coe,List.mem_toFinset]
    have hh := p.tail.end_mem_support
    rw [p.support_tail_of_not_nil hp.not_nil] at hh
    cases p with
    | nil => exact (hp.not_nil (by simp)).elim
    | cons _ q =>
      simp only [Walk.support_cons,List.tail_cons,List.mem_cons] at *
      grind
  have edges : p.toSubgraph.edgeSet = (p.edges.toFinset : Set (Sym2 V)) := by
    ext e
    rw [Walk.mem_edges_toSubgraph,mem_coe,List.mem_toFinset]
  rw [verts,edges,Set.ncard_coe_finset,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.support_nodup,
    List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup,
    List.length_tail,Walk.length_support,Walk.length_edges]
  simp

private lemma spanning_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    (hc : G.Connected) (hr : G.IsCycles) {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    p.toSubgraph.verts = Set.univ := by
  have along : ∀ {v w : V}, G.Walk v w → v ∈ p.toSubgraph.verts → w ∈ p.toSubgraph.verts := by
    intro v w q
    induction q with
    | nil => exact id
    | cons e _ ih =>
      intro h
      apply ih
      exact ((hp.adj_toSubgraph_iff_of_isCycles hr h _).mpr e).snd_mem
  apply Set.eq_univ_of_forall
  intro w
  obtain ⟨q⟩ := hc.preconnected x w
  exact along q ((p.mem_verts_toSubgraph).mpr p.start_mem_support)

private lemma girth_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    (p.length : ℕ∞) ≤ p.toSubgraph.coe.egirth := by
  have hr : p.toSubgraph.coe.IsCycles := by
    intro v _
    have h : p.toSubgraph.neighborSet v.val =
        Subtype.val '' (p.toSubgraph.coe.neighborSet v) := by
      ext y
      constructor
      · intro hy
        change p.toSubgraph.Adj v.val y at hy
        exact ⟨⟨y,hy.snd_mem⟩,hy,rfl⟩
      · rintro ⟨w,hw,rfl⟩
        exact hw
    have hv := hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.property)
    rw [h,Set.ncard_image_of_injective _ Subtype.val_injective] at hv
    exact hv
  apply le_egirth.mpr
  intro v q hq
  have h := (cycle_counts hq).1
  rw [spanning_cycle p.toSubgraph_connected.coe hr hq,Set.ncard_univ,
      Nat.card_coe_set_eq,(cycle_counts hp).1] at h
  exact le_of_eq (congrArg Nat.cast h)

-- The range k ≤ 2 needs no hypothesis. A cycle suffices, including
-- the strict girth inequality, with host threshold 2g+1.
private lemma two_case (g k : ℕ) (hg : 3 < g) (hk : k ≤ 2)
    (V : Type) [Fintype V] (G : SimpleGraph V)
    (hd : ((2*g+1 : ℕ) : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ)) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth := by
  obtain ⟨S,hs,hl⟩ := peel G g hd
  obtain ⟨v,p,hp,len⟩ := long_cycle G g hg S hs hl
  refine ⟨p.toSubgraph,⟨v,p.mem_verts_toSubgraph.mpr p.start_mem_support⟩,?_,?_⟩
  · obtain ⟨hv,he⟩ := cycle_counts hp
    rw [hv,he]
    have pos : (0:ℝ) < p.length := by exact_mod_cast (show 0 < p.length by omega)
    exact (le_div_iff₀ pos).mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) pos.le)
  · exact lt_of_lt_of_le (by exact_mod_cast len) (girth_cycle hp)

-- Map the final subgraph of a spanning subgraph back without changing
-- its counts or extended girth. Adapted from send_back by @bravehon8690.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/opg-subgraph-of-large-average-degree-and-large-average-degree.R2.H2.R2.lean (via LTS Wiki)
private lemma lift_witness {V : Type} {G F : SimpleGraph V} (le : F ≤ G) {k g : ℕ}
    (h : ∃ H : F.Subgraph, H.verts.Nonempty ∧
      (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth) :
    ∃ H : G.Subgraph, H.verts.Nonempty ∧
      (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth := by
  obtain ⟨H,hn,hd,hg⟩ := h
  let f := Copy.ofLE F G le
  refine ⟨H.map f.toHom,hn.image _,?_,?_⟩
  · rw [Subgraph.edgeSet_map,Set.ncard_image_of_injective _ (Sym2.map.injective f.injective),
      Subgraph.map_verts,Set.ncard_image_of_injective _ f.injective]
    exact hd
  · rw [← (f.isoSubgraphMap H).egirth_eq]
    exact hg

private lemma saturate {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (D : ℕ) :
    ∃ F : SimpleGraph V, F ≤ G ∧ (∀ v ∈ S, (S.filter (F.Adj v)).card ≤ D) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
        (S.filter (F.Adj x)).card < D → (S.filter (F.Adj y)).card < D → F.Adj x y := by
  let P : Set (SimpleGraph V) := {F | F ≤ G ∧ ∀ v ∈ S, (S.filter (F.Adj v)).card ≤ D}
  obtain ⟨F,⟨hF,cap⟩,hmax⟩ := P.toFinite.exists_maximal
    (show P.Nonempty from ⟨⊥,bot_le,by simp⟩)
  refine ⟨F,hF,cap,?_⟩
  intro x _hx y _hy e dx dy
  have hadj : F ⊔ edge x y ∈ P := by
    refine ⟨sup_le hF ((G.edge_le_iff).mpr (Or.inr e)),?_⟩
    intro v hv
    by_cases h : v = x
    · subst v
      refine le_trans (card_le_card (t := insert y (S.filter (F.Adj x))) ?_)
        ((card_insert_le _ _).trans dx)
      intro w hw
      simp only [mem_filter,sup_adj,edge_adj,mem_insert] at hw ⊢
      grind
    by_cases h' : v = y
    · subst v
      refine le_trans (card_le_card (t := insert x (S.filter (F.Adj y))) ?_)
        ((card_insert_le _ _).trans dy)
      intro w hw
      simp only [mem_filter,sup_adj,edge_adj,mem_insert] at hw ⊢
      grind
    · refine le_trans (card_le_card ?_) (cap v hv)
      intro w hw
      simp only [mem_filter,sup_adj,edge_adj] at hw ⊢
      grind
  have le := hmax hadj le_sup_left
  exact le ((sup_adj _ _ x y).mpr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,e.ne⟩)))

-- If the capped graph is too sparse, its saturated vertices take
-- at least t neighbours of every unsaturated vertex of the core.
private lemma concentrate {V : Type} [Fintype V] {G F : SimpleGraph V}
    {b m t D : ℕ} (hb : 0 < b) (hD : D = (m+1)*b)
    {S : Finset V} (large : ∀ x ∈ S, D+t < (S.filter (G.Adj x)).card)
    (maximal : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      (S.filter (F.Adj x)).card < D → (S.filter (F.Adj y)).card < D → F.Adj x y)
    (sparse : (∑ x ∈ S, (S.filter (F.Adj x)).card) < b*S.card) :
    ∃ L R : Finset V, Disjoint L R ∧ R.Nonempty ∧ m*R.card ≤ L.card ∧
      ∀ x ∈ L, t ≤ (R.filter (G.Adj x)).card := by
  let R := S.filter fun x => D ≤ (S.filter (F.Adj x)).card
  let L := S \ R
  have rs : R ⊆ S := filter_subset _ _
  have mass : D*R.card < b*S.card := calc
    _ = ∑ _x ∈ R, D := by simp [mul_comm]
    _ ≤ ∑ x ∈ R, (S.filter (F.Adj x)).card :=
      sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ x ∈ S, (S.filter (F.Adj x)).card :=
      sum_le_sum_of_subset_of_nonneg rs (by intros;omega)
    _ < _ := sparse
  have low : (m+1)*R.card < S.card := by
    apply lt_of_mul_lt_mul_left _ hb.le
    rw [hD] at mass
    nlinarith only [mass]
  have sz : L.card + R.card = S.card := card_sdiff_add_card_eq_card rs
  rw [add_mul,one_mul] at low
  have many : ∀ x ∈ L, t < (R.filter (G.Adj x)).card := by
    intro x hx
    obtain ⟨xs,xr⟩ := mem_sdiff.mp hx
    have xl : (S.filter (F.Adj x)).card < D :=
      lt_of_not_ge fun e => xr (mem_filter.mpr ⟨xs,e⟩)
    have sub : S.filter (G.Adj x) ⊆ (R.filter (G.Adj x)) ∪ (S.filter (F.Adj x)) := by
      intro y hy
      obtain ⟨ys,e⟩ := mem_filter.mp hy
      by_cases z : D ≤ (S.filter (F.Adj y)).card
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ys,z⟩,e⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ys,maximal x xs y ys e xl (lt_of_not_ge z)⟩)
    have := le_trans (card_le_card sub) (card_union_le _ _)
    specialize large x xs
    omega
  refine ⟨L,R,sdiff_disjoint,?_,by omega,fun x hx => (many x hx).le⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
  exact card_pos.mp (lt_of_lt_of_le (Nat.zero_le t |>.trans_lt (many x hx)) (card_filter_le _ _))

-- A minimal nonempty column set with at least m rows per column.
private lemma tighten {V : Type} [Fintype V] (L R : Finset V) (m t : ℕ)
    (hR : R.Nonempty) (hs : m*R.card ≤ L.card)
    (G : SimpleGraph V) (h : ∀ x ∈ L, t ≤ (R.filter (G.Adj x)).card) :
    ∃ A ⊆ L, ∃ B ⊆ R, B.Nonempty ∧ A.card = m*B.card ∧ ∃ f : V → Finset V,
      (∀ x ∈ A, f x ⊆ B ∧ (f x).card = t ∧ ∀ y ∈ f x, G.Adj x y) ∧
      ∀ U ⊂ B, U.Nonempty → (A.filter fun x => f x ⊆ U).card < m*U.card := by
  have choose_row : ∀ x : V, ∃ s : Finset V, x ∈ L →
      s ⊆ R.filter (G.Adj x) ∧ s.card = t := by
    intro x
    by_cases hx : x ∈ L
    · obtain ⟨s,hs',ht⟩ := exists_subset_card_eq (h x hx)
      exact ⟨s,fun _ => ⟨hs',ht⟩⟩
    · exact ⟨∅,by simp [hx]⟩
  choose f hf using choose_row
  let P : Set (Finset V) := {U | U ⊆ R ∧ U.Nonempty ∧ m*U.card ≤ (L.filter fun x => f x ⊆ U).card}
  have h0 : R ∈ P := by
    refine ⟨Subset.rfl,hR,hs.trans (card_le_card ?_)⟩
    exact fun x hx => mem_filter.mpr ⟨hx,(hf x hx).1.trans (filter_subset _ _)⟩
  obtain ⟨B,⟨br,bn,bm⟩,hmin⟩ := P.toFinite.exists_minimal ⟨_,h0⟩
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq bm
  have al := sub.trans (filter_subset _ _)
  refine ⟨A,al,B,br,bn,sz,f,?_,?_⟩
  · intro x hx
    exact ⟨(mem_filter.mp (sub hx)).2,(hf x (al hx)).2,
      fun y hy => (mem_filter.mp ((hf x (al hx)).1 hy)).2⟩
  intro U hu hn
  by_contra! he
  have hu' : U ∈ P := by
    refine ⟨hu.1.trans br,hn,he.trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨ha,hf'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨al ha,hf'⟩
  exact hu.2 (hmin hu' hu.1)

-- The bounded maximum degree regime on the induced graph on S.
-- This is the almost regular case in the introduction of Kühn and Osthus,
-- Every graph of sufficiently large average degree contains a C4-free
-- subgraph of large average degree. Only its statement is assumed here.
def H1 : Prop :=
  ∀ g k M : ℕ, 3 < g → 2 < k → 0 < M → ∃ b : ℕ, 0 < b ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V), S.Nonempty →
      b*S.card ≤ (∑ x ∈ S, (S.filter (G.Adj x)).card) →
      (∀ x ∈ S, (S.filter (G.Adj x)).card ≤ M*b) →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

-- The critical incidence case. Each row has t entries, repeated rows are
-- allowed, and the ratio of rows to columns is exactly m. No smaller
-- nonempty column set contains m complete rows per column.
def H2 : Prop :=
  ∀ g k : ℕ, 3 < g → 2 < k → ∃ m t : ℕ, 0 < m ∧ 0 < t ∧
    ∀ (V : Type) [Fintype V] (A B : Finset V) (f : V → Finset V),
      Disjoint A B → B.Nonempty → A.card = m*B.card →
      (∀ x ∈ A, f x ⊆ B ∧ (f x).card = t) →
      (∀ U ⊂ B, U.Nonempty → (A.filter fun x => f x ⊆ U).card < m*U.card) →
      let F := fromRel (fun x y => x ∈ A ∧ y ∈ f x)
      ∃ H : F.Subgraph, H.verts.Nonempty ∧
        (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

theorem main : H1 → H2 → OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2.H2 := by
  intro regular incidence g k hg _hk
  by_cases small : k ≤ 2
  · exact ⟨2*g+1,two_case g k hg small⟩
  have hk := lt_of_not_ge small
  obtain ⟨m,t,_hm,_ht,sys⟩ := incidence g k hg hk
  obtain ⟨b,hb,reg⟩ := regular g k (m+1) hg hk (by omega)
  let D := (m+1)*b
  refine ⟨2*(D+t)+1,?_⟩
  intro V inst G hd
  obtain ⟨S,hs,large⟩ := peel G (D+t) hd
  obtain ⟨F,le,cap,maximal⟩ := saturate G S D
  by_cases dense : b*S.card ≤ (∑ x ∈ S, (S.filter (F.Adj x)).card)
  · exact lift_witness le (reg V F S hs dense cap)
  obtain ⟨L,R,sep,hn,sz,many⟩ := concentrate (m := m) hb rfl large maximal (lt_of_not_ge dense)
  obtain ⟨A,al,B,br,bn,ab,f,rows,crit⟩ := tighten L R m t hn sz G (fun x hx => (many x hx))
  have sub : fromRel (fun x y => x ∈ A ∧ y ∈ f x) ≤ G := by
    intro x y e
    rcases ((fromRel_adj _ x y).mp e).2 with ⟨h,a⟩|⟨h,a⟩
    · exact (rows x h).2.2 y a
    · exact ((rows y h).2.2 x a).symm
  exact lift_witness sub (sys V A B f (sep.mono al br) bn ab
    (fun x hx => ⟨(rows x hx).1,(rows x hx).2.1⟩) crit)

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R2_H2_R3
