import OMAReductions.R_opg_forcing_a_k_6_minor_R1

-- Reduction opg-forcing-a-k-6-minor.R1.H1.R2 of step opg-forcing-a-k-6-minor.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_forcing_a_k_6_minor_R1_H1_R2

open SimpleGraph OMA.S_opg_forcing_a_k_6_minor
open scoped Classical

/-!
We induct on the number of vertices, allowing a clique of at most four
exceptional vertices. The empty clique gives the original minimum-degree
problem. Thinning first ensures that a vertex of degree at least eight
has only neighbors of degree seven.

* Contracting disjoint connected pieces preserves complete minors. An
  injection of seven neighbors per nonexceptional vertex suffices.
* A smallest counterexample is 4-connected. The difficult three-cut
  case uses a connected bipartition separating two pairs of vertices.
  Each four-cut has exactly two components and contains no triangle.
  This also rules out any five-clique.
* Choose a smallest separated side avoiding the exceptional clique.
  Completing its four terminals makes it 5-connected. Induction gives a
  K6 minor there. If the boundary edges used lie in a star, one outside
  component supplies all of them.
* The small-order and contraction arguments constrain the two remaining
  questions below. Both are hypotheses. Neither is asserted as proved.
-/

/-- The 5-connected case with no edge admitting the small
exceptional clique described in edge_obstruction. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Set V), R.ncard ≤ 4 → G.IsClique R → (∀ v, v ∈ R ↔ G.degree v < 7) →
    (∀ x y, G.Adj x y → 8 ≤ G.degree x → G.degree y = 7) →
    (∀ K : Set V, K.ncard = 5 → ¬ G.IsClique K) →
    10 ≤ Fintype.card V → (∀ T : Set V, T.ncard < 5 → (G.induce Tᶜ).Connected) →
    (∀ x y, G.Adj x y → ∀ Q : Set V, Q.ncard ≤ 3 → G.IsClique Q →
      (∀ q ∈ Q, G.Adj x q ∨ G.Adj y q) →
      (∀ r ∈ R, r ≠ x → r ≠ y → r ∈ Q) →
      (∀ v, G.degree v = 7 → G.Adj x v → G.Adj y v → v ∈ Q) → False) →
    HasCompleteMinor G 6

/-- Extend through a four-cut. Its 5-connected completed side already
contains a K6 minor. The case left here is when no boundary star
retains one and at most one terminal has six interior neighbors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Set V), R.ncard ≤ 4 → G.IsClique R → (∀ v, v ∈ R ↔ G.degree v < 7) →
    (∀ x y, G.Adj x y → 8 ≤ G.degree x → G.degree y = 7) →
    (∀ K : Set V, K.ncard = 5 → ¬ G.IsClique K) →
    (∀ T : Set V, T.ncard < 4 → (G.induce Tᶜ).Connected) →
    (∀ x y, G.Adj x y → ∀ Q : Set V, Q.ncard ≤ 3 → G.IsClique Q →
      (∀ q ∈ Q, G.Adj x q ∨ G.Adj y q) →
      (∀ r ∈ R, r ≠ x → r ≠ y → r ∈ Q) →
      (∀ v, G.degree v = 7 → G.Adj x v → G.Adj y v → v ∈ Q) → False) →
    ∀ S C : Set V, S.ncard = 4 →
    Nat.card (G.induce Sᶜ).ConnectedComponent = 2 →
    (∀ Q ⊆ S, G.IsClique Q → Q.ncard ≤ 2) →
    Disjoint C R → Disjoint C S → (G.induce C).Connected →
    (∃ w, w ∉ C ∧ w ∉ S) →
    (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S) →
    (∀ s ∈ S, ∃ x ∈ C, G.Adj s x) →
    ∀ (H : SimpleGraph ↥(C ∪ S)) (B : Set ↥(C ∪ S)),
    (∀ i, i ∈ B ↔ i.val ∈ S) →
    (∀ i j, H.Adj i j ↔ G.Adj i.val j.val ∨ (i ∈ B ∧ j ∈ B ∧ i ≠ j)) →
    10 ≤ Fintype.card ↥(C ∪ S) →
    (∀ T : Set ↥(C ∪ S), T.ncard < 5 → (H.induce Tᶜ).Connected) →
    {i ∈ B | 6 ≤ (H.neighborSet i \ B).ncard}.ncard ≤ 1 →
    HasCompleteMinor H 6 →
    (∀ t ∈ B, ∀ L : SimpleGraph ↥(C ∪ S),
      (∀ i j, L.Adj i j → H.Adj i j) →
      (∀ i ∈ B, ∀ j ∈ B, L.Adj i j → i = t ∨ j = t) → ¬ HasCompleteMinor L 6) →
    HasCompleteMinor G 6

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Lift connectivity through disjoint or overlapping connected pieces
which meet along the prescribed edges. -/
lemma expand_connected (A : W → Set V)
    (conn : ∀ i, (G.induce (A i)).Connected)
    (edge : ∀ i j, H.Adj i j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y)
    {T : Set W} (hT : (H.induce T).Connected) :
    (G.induce (⋃ i ∈ T, A i)).Connected := by
  let U := ⋃ i ∈ T, A i
  have inside (i : T) {x y : U} (hx : x.val ∈ A i) (hy : y.val ∈ A i) :
      (G.induce U).Reachable x y := by
    have sub : A i ⊆ U := fun _ h => Set.mem_iUnion₂.mpr ⟨i.val,i.property,h⟩
    exact ((conn i) ⟨x,hx⟩ ⟨y,hy⟩).map (G.induceHomOfLE sub).toHom
  have follow {i j : T} (p : (H.induce T).Walk i j)
      {x y : U} (hx : x.val ∈ A i) (hy : y.val ∈ A j) :
      (G.induce U).Reachable x y := by
    induction p generalizing x with
    | nil => exact inside _ hx hy
    | @cons a b c hab _ ih =>
      obtain ⟨u,hu,v,hv,uv⟩ := edge a b hab
      let s : U := ⟨u,Set.mem_iUnion₂.mpr ⟨_,a.property,hu⟩⟩
      let t : U := ⟨v,Set.mem_iUnion₂.mpr ⟨_,b.property,hv⟩⟩
      have st : (G.induce U).Adj s t := uv
      exact (inside a hx (x := x) (y := s) hu).trans (st.reachable.trans (ih hv hy))
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp x.property
    obtain ⟨j,hj,hy⟩ := Set.mem_iUnion₂.mp y.property
    obtain ⟨p⟩ := hT ⟨i,hi⟩ ⟨j,hj⟩
    exact follow p hx hy
  · obtain ⟨i⟩ := hT.nonempty
    obtain ⟨x⟩ := (conn i.val).nonempty
    exact ⟨⟨x.val,Set.mem_iUnion₂.mpr ⟨i.val,i.property,x.property⟩⟩⟩

lemma lift_model (A : W → Set V)
    (conn : ∀ i, (G.induce (A i)).Connected) (dis : Pairwise fun i j => Disjoint (A i) (A j))
    (edge : ∀ i j, H.Adj i j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y)
    {k : ℕ} (minor : HasCompleteMinor H k) : HasCompleteMinor G k := by
  obtain ⟨B,bconn,bdis,be⟩ := minor
  refine ⟨fun i => ⋃ w ∈ B i, A w,fun i => expand_connected A conn edge (bconn i),?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t,ht,hxt⟩ := Set.mem_iUnion₂.mp hy
    have st : s ≠ t := fun e => Set.disjoint_left.mp (bdis ne) hs (e.symm ▸ ht)
    exact Set.disjoint_left.mp (dis st) hxs hxt
  · intro i j ne
    obtain ⟨s,hs,t,ht,h⟩ := be i j ne
    obtain ⟨x,hx,y,hy,xy⟩ := edge s t h
    exact ⟨x,Set.mem_iUnion₂.mpr ⟨_,hs,hx⟩,y,Set.mem_iUnion₂.mpr ⟨_,ht,hy⟩,xy⟩

lemma singleton_connected (G : SimpleGraph V) (v : V) :
    (G.induce {v}).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨⟨v,rfl⟩⟩⟩
  intro x y
  have he : x = y := Subtype.ext
    ((show x.val = v from x.property).trans (show y.val = v from y.property).symm)
  rw [he]

lemma attach_connected {A : Set V} (h : (G.induce A).Connected)
    {v : V} (adj : ∃ x ∈ A, G.Adj v x) : (G.induce (insert v A)).Connected := by
  obtain ⟨x,hx,vx⟩ := adj
  have same : {v,x} ∪ A = insert v A := by
    ext y
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  rw [← same]
  exact induce_union_connected (induce_pair_connected_of_adj vx).preconnected
    h.preconnected ⟨x,Or.inr rfl,hx⟩

lemma card_neighbors [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,card_neighborSet_eq_degree]

/-- Compress a separation while retaining seven neighbors per nonroot.
Some vertices can afford to lose one old neighbor during contraction. -/
lemma cannot_shrink_subset [Fintype V]
    (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (S U : Set V) (bound : S.ncard ≤ 4) (proper : ∃ x, x ∉ U)
    (remain : ∃ x ∈ U, x ∉ S)
    (A : U → Set V) (owns : ∀ i : U, i.val ∈ A i)
    (conn : ∀ i, (G.induce (A i)).Connected)
    (dis : Pairwise fun i j => Disjoint (A i) (A j))
    (retain : ∀ i : U, i.val ∉ S →
      ∃ D ⊆ G.neighborSet i.val, 7 ≤ D.ncard ∧
      ∃ f : ↥D → U, Function.Injective f ∧
        ∀ y, i ≠ f y ∧ y.val ∈ A (f y))
    (fill : ∀ i j : U, i.val ∈ S → j.val ∈ S → i ≠ j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y) :
    False := by
  let H : SimpleGraph U :=
    { Adj := fun i j => i ≠ j ∧ ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y
      symm := by
        constructor
        rintro i j ⟨ne,x,hx,y,hy,h⟩
        exact ⟨ne.symm,y,hy,x,hx,h.symm⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let B := {i : U | i.val ∈ S}
  obtain ⟨z,hz⟩ := proper
  have size : Fintype.card U < Fintype.card V := Fintype.card_subtype_lt (x := z) hz
  have cnt : B.ncard ≤ 4 := by
    have sub : Subtype.val '' B ⊆ S := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    rw [← Set.ncard_image_of_injective B Subtype.val_injective]
    exact (Set.ncard_le_ncard sub).trans bound
  have cl : H.IsClique B := fun i hi j hj ne => ⟨ne,fill i j hi hj ne⟩
  obtain ⟨w,hw,ws⟩ := remain
  apply bad
  refine lift_model (H := H) A conn dis (fun i j h => h.2)
    (small _ H B size cnt cl ⟨⟨w,hw⟩,ws⟩ ?_)
  intro i hi
  obtain ⟨D,sub,le,f,inj,mem⟩ := retain i hi
  rw [← card_neighbors]
  apply le.trans
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  let g (y : D) : H.neighborSet i :=
    ⟨f y,show H.Adj i (f y) from
      ⟨(mem y).1,i.val,owns i,y.val,(mem y).2,sub y.property⟩⟩
  exact Fintype.card_le_of_injective g (fun _ _ h =>
    inj (congrArg (fun y : H.neighborSet i => y.val) h))

lemma cannot_shrink_with [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (S U : Set V) (bound : S.ncard ≤ 4) (proper : ∃ x, x ∉ U)
    (remain : ∃ x ∈ U, x ∉ S) (clean : ∀ x ∈ U, x ∉ S → x ∉ R)
    (A : U → Set V) (owns : ∀ i : U, i.val ∈ A i)
    (conn : ∀ i, (G.induce (A i)).Connected)
    (dis : Pairwise fun i j => Disjoint (A i) (A j))
    (retain : ∀ i : U, i.val ∉ S →
      ∃ f : G.neighborSet i.val → U, Function.Injective f ∧
        ∀ y, i ≠ f y ∧ y.val ∈ A (f y))
    (fill : ∀ i j : U, i.val ∈ S → j.val ∈ S → i ≠ j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y) :
    False := by
  apply cannot_shrink_subset bad small S U bound proper remain A owns conn dis _ fill
  intro i hi
  refine ⟨G.neighborSet i.val,Set.Subset.rfl,?_,retain i hi⟩
  rw [card_neighbors]
  exact degree _ (clean i.val i.property hi)

lemma cannot_shrink [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (S U : Set V) (bound : S.ncard ≤ 4) (proper : ∃ x, x ∉ U)
    (remain : ∃ x ∈ U, x ∉ S) (clean : ∀ x ∈ U, x ∉ S → x ∉ R)
    (closed : ∀ x ∈ U, x ∉ S → ∀ y, G.Adj x y → y ∈ U)
    (A : U → Set V) (owns : ∀ i : U, i.val ∈ A i)
    (conn : ∀ i, (G.induce (A i)).Connected)
    (dis : Pairwise fun i j => Disjoint (A i) (A j))
    (fill : ∀ i j : U, i.val ∈ S → j.val ∈ S → i ≠ j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y) :
    False := by
  apply cannot_shrink_with degree bad small S U bound proper remain clean A owns conn dis _ fill
  intro i hi
  let f (y : G.neighborSet i.val) : U := ⟨y.val,closed i.val i.property hi y.val y.property⟩
  refine ⟨f,fun _ _ h => Subtype.ext (congrArg (fun u : U => u.val) h),?_⟩
  intro y
  exact ⟨fun h => (show G.Adj i.val y.val from y.property).ne (congrArg Subtype.val h),owns _⟩

/-! Completing a separator with full components -/

/-- Allocate connected pieces to terminals outside a clique Q.
A piece need only see its own terminal and the terminals not already
adjacent to it. -/
lemma place_pieces (S U : Set V)
    (Q : Set V) (cl : G.IsClique Q) (C : ↥(S \ Q) → Set V)
    (outside : ∀ i, Disjoint U (C i)) (conn : ∀ i, (G.induce (C i)).Connected)
    (dis : Pairwise fun i j => Disjoint (C i) (C j))
    (full : ∀ i, ∀ s ∈ S, ¬ G.Adj i.val s → ∃ x ∈ C i, G.Adj s x) :
    ∃ A : U → Set V, (∀ i : U, i.val ∈ A i) ∧ (∀ i, (G.induce (A i)).Connected) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ i j : U, i.val ∈ S → j.val ∈ S → i ≠ j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y := by
  let A (i : U) : Set V :=
    if hi : i.val ∈ S \ Q then insert i.val (C ⟨i.val,hi⟩) else {i.val}
  have owns (i : U) : i.val ∈ A i := by unfold A; split <;> simp
  have con (i : U) : (G.induce (A i)).Connected := by
    by_cases hi : i.val ∈ S \ Q
    · have eq : A i = insert i.val (C ⟨i.val,hi⟩) := dif_pos hi
      rw [eq]
      exact attach_connected (conn _) (full _ _ hi.1 (fun h => h.ne rfl))
    · have eq : A i = {i.val} := dif_neg hi
      rw [eq]
      exact singleton_connected _ _
  have casesA (i : U) (x : V) (h : x ∈ A i) :
      x = i.val ∨ ∃ hi : i.val ∈ S \ Q, x ∈ C ⟨i.val,hi⟩ := by
    unfold A at h
    split at h
    · rename_i hi
      exact h.imp_right fun hc => ⟨hi,hc⟩
    · exact Or.inl h
  have apart : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases casesA i x hx with rfl|⟨hi,hxi⟩
    · rcases casesA j _ hy with eq|⟨hj,hxj⟩
      · exact ne (Subtype.ext eq)
      · exact Set.disjoint_left.mp (outside _) i.property hxj
    · rcases casesA j _ hy with rfl|⟨hj,hxj⟩
      · exact Set.disjoint_left.mp (outside _) j.property hxi
      · have neq : (⟨i.val,hi⟩ : ↥(S \ Q)) ≠ ⟨j.val,hj⟩ :=
          fun h => ne (Subtype.ext (congrArg (fun x : ↥(S \ Q) => x.val) h))
        exact Set.disjoint_left.mp (dis neq) hxi hxj
  refine ⟨A,owns,con,apart,?_⟩
  intro i j hi hj ne
  by_cases edge : G.Adj i.val j.val
  · exact ⟨_,owns i,_,owns j,edge⟩
  by_cases iq : i.val ∈ Q
  · by_cases jq : j.val ∈ Q
    · exact ⟨_,owns i,_,owns j,cl iq jq (fun e => ne (Subtype.ext e))⟩
    · have hj' : j.val ∈ S \ Q := ⟨hj,jq⟩
      obtain ⟨x,hx,h⟩ := full ⟨_,hj'⟩ _ hi (fun h => edge h.symm)
      exact ⟨_,owns i,x,by unfold A; rw [dif_pos hj']; exact Or.inr hx,h⟩
  · have hi' : i.val ∈ S \ Q := ⟨hi,iq⟩
    obtain ⟨x,hx,h⟩ := full ⟨_,hi'⟩ _ hj edge
    exact ⟨x,by unfold A; rw [dif_pos hi']; exact Or.inr hx,_,owns j,h.symm⟩

/-- One disjoint full piece per vertex outside a surviving clique
makes the entire boundary a clique in the minor. -/
lemma use_pieces [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (S U : Set V) (bound : S.ncard ≤ 4) (proper : ∃ x, x ∉ U)
    (remain : ∃ x ∈ U, x ∉ S) (clean : ∀ x ∈ U, x ∉ S → x ∉ R)
    (closed : ∀ x ∈ U, x ∉ S → ∀ y, G.Adj x y → y ∈ U)
    (Q : Set V) (cl : G.IsClique Q) (C : ↥(S \ Q) → Set V)
    (outside : ∀ i, Disjoint U (C i)) (conn : ∀ i, (G.induce (C i)).Connected)
    (dis : Pairwise fun i j => Disjoint (C i) (C j))
    (full : ∀ i, ∀ s ∈ S, ∃ x ∈ C i, G.Adj s x) : False := by
  obtain ⟨A,owns,con,apart,fill⟩ :=
    place_pieces S U Q cl C outside conn dis (fun i s hs _ => full i s hs)
  exact cannot_shrink degree bad small S U bound proper remain clean closed A owns con apart fill

/-- A walk connecting opposite sides of a cut must cross it. -/
lemma cross {D : Set V} {a b : V} (r : G.Reachable a b)
    (ha : a ∈ D) (hb : b ∉ D) : ∃ x ∈ D, ∃ y ∉ D, G.Adj x y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z h _ ih =>
    by_cases hy : y ∈ D
    · exact ih hy hb
    · exact ⟨x,ha,y,hy,h⟩

lemma piece_connected {S : Set V} (G : SimpleGraph V)
    (i : (G.induce Sᶜ).ConnectedComponent) :
    (G.induce (Subtype.val '' i.supp)).Connected := by
  let f : (G.induce Sᶜ).induce i.supp →g G.induce (Subtype.val '' i.supp) :=
    ⟨fun x => ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩,fun h => h⟩
  apply i.maximal_connected_induce_supp.1.map f
  rintro ⟨x,⟨y,hy,rfl⟩⟩
  exact ⟨⟨y,hy⟩,rfl⟩

lemma piece_closed {S : Set V} (G : SimpleGraph V)
    (i : (G.induce Sᶜ).ConnectedComponent)
    {x y : V} (hx : x ∈ Subtype.val '' i.supp) (adj : G.Adj x y) (hy : y ∉ S) :
    y ∈ Subtype.val '' i.supp := by
  obtain ⟨z,hz,rfl⟩ := hx
  let w : ↥(Sᶜ) := ⟨y,hy⟩
  have h : (G.induce Sᶜ).Adj z w := adj
  exact ⟨w,(i.mem_supp_iff _).mpr
    ((ConnectedComponent.sound h.reachable).symm.trans ((i.mem_supp_iff _).mp hz)),rfl⟩

lemma piece_apart {S : Set V} (G : SimpleGraph V) :
    Pairwise fun i j : (G.induce Sᶜ).ConnectedComponent =>
      Disjoint (Subtype.val '' i.supp) (Subtype.val '' j.supp) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hxy : y = x := Subtype.ext he
  subst y
  exact hij (((i.mem_supp_iff _).mp hx).symm.trans ((j.mem_supp_iff _).mp hy))

lemma piece_off {S : Set V} {G : SimpleGraph V}
    {i : (G.induce Sᶜ).ConnectedComponent} {x : V} (hx : x ∈ Subtype.val '' i.supp) :
    x ∉ S := by
  obtain ⟨y,_,rfl⟩ := hx
  exact y.property

/-- For a minimum separator, every component sees every terminal.
It suffices to restore that terminal alone. -/
lemma touches_all [Fintype V] (G : SimpleGraph V) (S : Set V)
    (mincut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected)
    (i : (G.induce Sᶜ).ConnectedComponent) (s : V) (hs : s ∈ S) :
    ∃ x ∈ Subtype.val '' i.supp, G.Adj s x := by
  let T := S \ {s}
  have size : T.ncard < S.ncard := Set.ncard_lt_ncard
    ⟨Set.sdiff_subset,fun h => (h hs).2 rfl⟩
  let A := Subtype.val '' i.supp
  let D := {x : ↥(Tᶜ) | x.val ∈ A}
  obtain ⟨z,hz⟩ := i.nonempty_supp
  let a : ↥(Tᶜ) := ⟨z.val,fun h => z.property h.1⟩
  let b : ↥(Tᶜ) := ⟨s,fun h => h.2 rfl⟩
  have ain : a ∈ D := ⟨z,hz,rfl⟩
  have bout : b ∉ D := fun h => piece_off (i := i) h hs
  obtain ⟨x,hx,y,hy,h⟩ := cross (mincut T size a b) ain bout
  have ys : y.val ∈ S := by
    by_contra hn
    exact hy (piece_closed G i hx h hn)
  have eq : y.val = s := by
    by_contra hn
    exact y.property ⟨ys,hn⟩
  refine ⟨x.val,hx,?_⟩
  rw [← eq]
  exact h.symm

lemma one_piece_avoids (G : SimpleGraph V) (R S : Set V) (cl : G.IsClique R)
    (notcon : ¬ (G.induce Sᶜ).Connected) (someV : ∃ x, x ∉ S) :
    ∃ i : (G.induce Sᶜ).ConnectedComponent, Disjoint (Subtype.val '' i.supp) R := by
  by_contra! bad
  obtain ⟨w,hw⟩ := someV
  apply notcon
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨⟨w,hw⟩⟩⟩
  intro x y
  let H := G.induce Sᶜ
  obtain ⟨_,⟨a,ha,rfl⟩,ar⟩ := Set.not_disjoint_iff.mp (bad (H.connectedComponentMk x))
  obtain ⟨_,⟨b,hb,rfl⟩,br⟩ := Set.not_disjoint_iff.mp (bad (H.connectedComponentMk y))
  have ax : H.Reachable a x := ConnectedComponent.exact (((H.connectedComponentMk x).mem_supp_iff _).mp ha)
  have byy : H.Reachable b y := ConnectedComponent.exact (((H.connectedComponentMk y).mem_supp_iff _).mp hb)
  refine ax.symm.trans (Reachable.trans ?_ byy)
  by_cases eq : a = b
  · rw [eq]
  · exact (show H.Adj a b from cl ar br (fun h => eq (Subtype.ext h))).reachable

lemma two_pieces [Fintype V] (G : SimpleGraph V) (S : Set V)
    (notcon : ¬ (G.induce Sᶜ).Connected) (someV : ∃ x, x ∉ S) :
    2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
  let H := G.induce Sᶜ
  by_contra! h
  have le : (Set.univ : Set H.ConnectedComponent).ncard ≤ 1 := by
    rw [Set.ncard_univ]
    exact Nat.le_of_lt_succ h
  obtain ⟨z,hz⟩ := someV
  apply notcon
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ConnectedComponent.exact ?_,⟨⟨z,hz⟩⟩⟩
  exact (Set.ncard_le_one_iff_subsingleton.mp le) (Set.mem_univ _) (Set.mem_univ _)

/-- In a minimal bad graph there are strictly too few other components
to absorb all the missing clique vertices of a minimum separator. -/
lemma count_at_cut [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (cl : G.IsClique R) (S : Set V) (bound : S.ncard ≤ 4) (someV : ∃ x, x ∉ S)
    (notcon : ¬ (G.induce Sᶜ).Connected)
    (mincut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected)
    (Q : Set V) (sub : Q ⊆ S) (cq : G.IsClique Q) :
    Nat.card (G.induce Sᶜ).ConnectedComponent ≤ S.ncard - Q.ncard := by
  let H := G.induce Sᶜ
  let C (i : H.ConnectedComponent) := Subtype.val '' i.supp
  obtain ⟨a,away⟩ := one_piece_avoids G R S cl notcon someV
  let B := (Set.univ : Set H.ConnectedComponent) \ {a}
  have bc : B.ncard = Nat.card H.ConnectedComponent - 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ]
  have bn : B.Nonempty := by
    have two : 2 ≤ Nat.card H.ConnectedComponent := two_pieces G S notcon someV
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty] at bc
    omega
  by_contra! gt
  have size : Fintype.card ↥(S \ Q) ≤ Fintype.card B := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
      Nat.card_coe_set_eq,Set.ncard_sdiff sub,bc]
    exact Nat.le_sub_one_of_lt gt
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let U := S ∪ C a
  have apart (b : B) : Disjoint U (C b.val) := by
    refine Set.disjoint_left.mpr ?_
    intro x hu hx
    rcases hu with h|h
    · exact piece_off (i := b.val) hx h
    · have ne : a ≠ b.val := fun e => b.property.2 e.symm
      exact Set.disjoint_left.mp (piece_apart G ne) h hx
  obtain ⟨b,hb⟩ := bn
  obtain ⟨x,hx⟩ := b.nonempty_supp
  obtain ⟨y,hy⟩ := a.nonempty_supp
  refine use_pieces degree bad small S U bound
    ⟨x.val,fun h => Set.disjoint_left.mp (apart ⟨b,hb⟩) h ⟨x,hx,rfl⟩⟩
    ⟨y.val,Or.inr ⟨y,hy,rfl⟩,y.property⟩ ?_ ?_
    Q cq (fun i => C (f i)) (fun i => apart (f i))
    (fun i => piece_connected G _) ?_ (fun i => touches_all G S mincut _)
  · exact fun _ h hs => Set.disjoint_left.mp away (h.resolve_left hs)
  · intro u hu hs v huv
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · exact Or.inr (piece_closed G a (hu.resolve_left hs) huv hv)
  · intro i j ne
    exact piece_apart G (fun e => ne (f.injective (Subtype.ext e)))

lemma spare [Fintype V] (big : 8 ≤ Fintype.card V) (S : Set V) (size : S.ncard ≤ 4) :
    ∃ x, x ∉ S := by
  by_contra! h
  rw [Set.eq_univ_of_forall h,Set.ncard_univ,Nat.card_eq_fintype_card] at size
  omega

lemma at_least_three [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (cl : G.IsClique R) (big : 8 ≤ Fintype.card V) (S : Set V) (size : S.ncard ≤ 4)
    (notcon : ¬ (G.induce Sᶜ).Connected)
    (mincut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected) :
    3 ≤ S.ncard := by
  have v := spare big S size
  have cnt := count_at_cut degree bad small cl S size v notcon mincut
  have two := two_pieces G S notcon v
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · have h := cnt ∅ (Set.empty_subset _) isClique_empty
    have zero : S.ncard = 0 := by simp [e]
    omega
  · have h := cnt {x} (Set.singleton_subset_iff.mpr hx) (isClique_singleton x)
    rw [Set.ncard_singleton] at h
    omega

lemma three_connected [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (cl : G.IsClique R) (big : 8 ≤ Fintype.card V) :
    ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected := by
  have aux (r : ℕ) : ∀ S : Set V, S.ncard = r → r < 3 → (G.induce Sᶜ).Connected := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro S hr r3
      by_contra h
      have ge := at_least_three degree bad small cl big S (by omega) h
        (fun T ht => ih T.ncard (by omega) T rfl (by omega))
      omega
  exact fun S => aux _ S rfl

lemma three_structure [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (cl : G.IsClique R) (big : 8 ≤ Fintype.card V) {S : Set V} (size : S.ncard = 3)
    (notcon : ¬ (G.induce Sᶜ).Connected) :
    Nat.card (G.induce Sᶜ).ConnectedComponent = 2 ∧ G.IsIndepSet S := by
  have v := spare big S (by omega)
  have cnt := count_at_cut degree bad small cl S (by omega) v notcon (by
    rw [size]
    exact three_connected degree bad small cl big)
  have two := two_pieces G S notcon v
  obtain ⟨x,hx⟩ : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by simp [h] at size
  have h := cnt {x} (Set.singleton_subset_iff.mpr hx) (isClique_singleton x)
  rw [Set.ncard_singleton] at h
  refine ⟨by omega,?_⟩
  rw [isIndepSet_iff]
  intro a ha b hb ne adj
  have h' := cnt {a,b} (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
    (isClique_pair.mpr fun _ => adj)
  rw [Set.ncard_pair ne] at h'
  omega

/-! Connected bipartitions with prescribed contacts -/

/-- A connected component through x, written as a set of the original vertices. -/
lemma block (G : SimpleGraph V) {U : Set V} {x : V} (hx : x ∈ U) :
    ∃ D ⊆ U, x ∈ D ∧ (G.induce D).Connected ∧
      ∀ a ∈ D, ∀ b ∈ U, G.Adj a b → b ∈ D := by
  obtain ⟨S,rfl⟩ : ∃ S : Set V, U = Sᶜ := ⟨Uᶜ,(compl_compl U).symm⟩
  let i := (G.induce Sᶜ).connectedComponentMk ⟨x,hx⟩
  exact ⟨Subtype.val '' i.supp,fun _ h => piece_off (i := i) h,
    ⟨⟨x,hx⟩,(i.mem_supp_iff _).mpr rfl,rfl⟩,piece_connected G i,
    fun _ ha _ hb h => piece_closed G i ha h hb⟩

lemma frontier {U X : Set V} (conn : (G.induce U).Connected)
    {a b : V} (ha : a ∈ U) (ax : a ∈ X) (hb : b ∈ U) (bx : b ∉ X) :
    ∃ x ∈ U, x ∈ X ∧ ∃ y ∈ U, y ∉ X ∧ G.Adj x y := by
  obtain ⟨x,hx,y,hy,xy⟩ := cross (D := {v : U | v.val ∈ X})
    (conn ⟨a,ha⟩ ⟨b,hb⟩) ax bx
  exact ⟨x,x.property,hx,y,y.property,hy,xy⟩

lemma saturate {U X : Set V} (conn : (G.induce U).Connected) {a : V}
    (ha : a ∈ U) (ax : a ∈ X)
    (closed : ∀ x ∈ X, ∀ y ∈ U, G.Adj x y → y ∈ X) : U ⊆ X := by
  intro b hb
  by_contra bn
  obtain ⟨x,_,hx,y,hy,hn,h⟩ := frontier conn ha ax hb bn
  exact hn (closed _ hx _ hy h)

/-- A set which can only be left through z may be removed without
disconnecting the vertices on the z side. -/
lemma gate {U X : Set V} (conn : (G.induce U).Connected)
    {z : V} (hz : z ∈ U) (zx : z ∉ X)
    (closed : ∀ x ∈ X, ∀ y ∈ U, G.Adj x y → y ∈ X ∨ y = z) :
    (G.induce (U \ X)).Connected := by
  obtain ⟨D,sub,zd,dc,stay⟩ := block G (show z ∈ U \ X from ⟨hz,zx⟩)
  have inc : U ⊆ X ∪ D := by
    apply saturate conn hz (Or.inr zd)
    intro x hx y hy h
    rcases hx with hx|hx
    · rcases closed _ hx _ hy h with m|rfl
      · exact Or.inl m
      · exact Or.inr zd
    · by_cases h' : y ∈ X
      · exact Or.inl h'
      · exact Or.inr (stay _ hx _ ⟨hy,h'⟩ h)
  have eq : U \ X = D := Set.Subset.antisymm (fun _ h => (inc h.1).resolve_left h.2) sub
  rwa [eq]

/-- In a side that stays connected upon every single vertex deletion,
one may advance the boundary of a connected bipartition by one vertex
while keeping a prescribed member of each part. -/
lemma exposed [Finite V] {C X : Set V} (sub : X ⊆ C)
    (two : ∀ z ∈ C, (G.induce (C \ {z})).Connected) (conn : (G.induce X).Connected)
    {x y z : V} (hx : x ∈ X) (hy : y ∈ C \ X) (hz : z ∈ X) (ne : z ≠ x) :
    ∃ v ∈ X, v ≠ x ∧ (G.induce (X \ {v})).Connected ∧ ∃ u ∈ C \ X, G.Adj v u := by
  let E (v : V) := ∃ u ∈ C \ X, G.Adj v u
  let F := {D : Set V | D ⊆ X ∧ x ∈ D ∧ (G.induce D).Connected ∧ ∃ v ∈ X, v ∉ D ∧ E v}
  have feasible : F.Nonempty := by
    have yx : y ≠ x := fun e => hy.2 (e.symm ▸ hx)
    obtain ⟨v,vc,vx,u,uc,un,h⟩ := frontier (two x (sub hx))
      (show z ∈ C \ {x} from ⟨sub hz,ne⟩) hz (show y ∈ C \ {x} from ⟨hy.1,yx⟩) hy.2
    exact ⟨{x},Set.singleton_subset_iff.mpr hx,rfl,singleton_connected _ _,
      v,vx,vc.2,u,⟨uc.1,un⟩,h⟩
  obtain ⟨D,hD,mx⟩ := (Set.toFinite F).exists_maximal feasible
  obtain ⟨dx,xd,dc,v,vx,vn,ve⟩ := hD
  have grow (w : V) (hw : w ∈ X) (nw : w ∉ D) (edge : ∃ a ∈ D, G.Adj w a)
      (t : V) (ht : t ∈ X) (nt : t ∉ D) (et : E t) : w = t := by
    by_contra ne
    have ok : insert w D ∈ F :=
      ⟨Set.insert_subset hw dx,Or.inr xd,attach_connected dc edge,
       t,ht,fun h => h.elim (fun e => ne e.symm) nt,et⟩
    exact nw (mx ok (Set.subset_insert w D) (Set.mem_insert w _))
  obtain ⟨a,_,ad,b,bx,bn,ab⟩ := frontier conn hx xd vx vn
  have bv := grow _ bx bn ⟨a,ad,ab.symm⟩ _ vx vn ve
  subst b
  have eq : X \ {v} = D := by
    apply Set.Subset.antisymm
    · intro t ht
      by_contra nt
      have yv : y ≠ v := fun e => hy.2 (e.symm ▸ vx)
      obtain ⟨w,wc,wx,u,uc,un,wu⟩ := frontier (two v (sub vx))
        (show t ∈ C \ {v} from ⟨sub ht.1,ht.2⟩) (show t ∈ X \ D from ⟨ht.1,nt⟩)
        (show y ∈ C \ {v} from ⟨hy.1,yv⟩) (fun h => hy.2 h.1)
      have ev : E w := by
        refine ⟨u,⟨uc.1,?_⟩,wu⟩
        intro ux
        have ud : u ∈ D := Classical.byContradiction fun nd => un ⟨ux,nd⟩
        exact wc.2 (grow w wx.1 wx.2 ⟨u,ud,wu⟩ v vx vn ve)
      exact wc.2 (grow v vx vn ⟨a,ad,ab.symm⟩ w wx.1 wx.2 ev).symm
    · exact fun t ht => ⟨dx ht,fun h => vn ((show t = v from h) ▸ ht)⟩
  exact ⟨v,vx,fun e => vn (e.symm ▸ xd),eq.symm ▸ dc,ve⟩

lemma move_out {C X : Set V} (sub : X ⊆ C) {v : V} (vx : v ∈ X) :
    C \ (X \ {v}) = insert v (C \ X) := by
  ext t
  simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
  have vc := sub vx
  grind

/-- A two-pair version of the connected bipartition lemma. The pairs
may overlap. Each pair is separated, in either relative order. -/
lemma split_pairs [Finite V] {C : Set V}
    (two : ∀ z ∈ C, (G.induce (C \ {z})).Connected)
    {x y a b : V} (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y)
    (ha : a ∈ C) (hb : b ∈ C) (ab : a ≠ b) :
    ∃ X ⊆ C, x ∈ X ∧ y ∉ X ∧ (G.induce X).Connected ∧ (G.induce (C \ X)).Connected ∧
      ((a ∈ X ∧ b ∉ X) ∨ (a ∉ X ∧ b ∈ X)) := by
  have last : C \ (C \ {y}) = {y} := by
    ext
    simp only [Set.mem_sdiff,Set.mem_singleton_iff]
    grind
  have fin : (G.induce (C \ (C \ {y}))).Connected := by
    rw [last]
    exact singleton_connected _ _
  have sub : C \ {y} ⊆ C := Set.sdiff_subset
  have miss : y ∉ C \ {y} := fun h => h.2 rfl
  by_cases ay : a = y
  · subst a
    exact ⟨_,sub,⟨hx,xy⟩,miss,two y hy,fin,Or.inr ⟨miss,hb,ab.symm⟩⟩
  by_cases by' : b = y
  · subst b
    exact ⟨_,sub,⟨hx,xy⟩,miss,two y hy,fin,Or.inl ⟨⟨ha,ab⟩,miss⟩⟩
  let F := {X : Set V | X ⊆ C ∧ x ∈ X ∧ y ∉ X ∧ (G.induce X).Connected ∧
    (G.induce (C \ X)).Connected ∧ a ∈ X ∧ b ∈ X}
  have non : F.Nonempty :=
    ⟨_,sub,⟨hx,xy⟩,miss,two y hy,fin,⟨ha,ay⟩,hb,by'⟩
  obtain ⟨X,ok,mn⟩ := (Set.toFinite F).exists_minimal non
  obtain ⟨xc,xx,ny,cx,cy,ax,bx⟩ := ok
  obtain ⟨z,zx,ne⟩ : ∃ z ∈ X, z ≠ x := by
    by_cases h : a = x
    · exact ⟨b,bx,fun e => ab (h.trans e.symm)⟩
    · exact ⟨a,ax,h⟩
  obtain ⟨v,vx,vn,cc,front⟩ := exposed xc two cx xx (show y ∈ C \ X from ⟨hy,ny⟩) zx ne
  have comp : (G.induce (C \ (X \ {v}))).Connected := by
    rw [move_out xc vx]
    exact attach_connected cy front
  have keep : x ∈ X \ {v} := ⟨xx,vn.symm⟩
  have away : y ∉ X \ {v} := fun h => ny h.1
  have sub' : X \ {v} ⊆ C := Set.sdiff_subset.trans xc
  refine ⟨_,sub',keep,away,cc,comp,?_⟩
  have notboth : ¬ (a ∈ X \ {v} ∧ b ∈ X \ {v}) := by
    intro h
    have smaller : X \ {v} ∈ F := ⟨sub',keep,away,cc,comp,h⟩
    exact (mn smaller Set.sdiff_subset vx).2 rfl
  simp only [Set.mem_sdiff,Set.mem_singleton_iff] at notboth ⊢
  grind

/-! Contractions and repeated contacts -/

/-- Merge C into t. Any other terminal with only one contact in C
that was not already adjacent to t loses no neighbors. -/
lemma contract_side [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    {S C : Set V} (off : ∀ x ∈ C, x ∉ S) (conn : (G.induce C).Connected)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (sees : ∀ s ∈ S, ∃ x ∈ C, G.Adj s x)
    (other : ∃ w, w ∉ C ∧ w ∉ S) (roots : ∀ x ∈ R, x ∈ C ∨ x ∈ S)
    (bound : S.ncard ≤ 4) {t : V} (ht : t ∈ S)
    (Q : Set V) (qs : Q ⊆ S) (cq : G.IsClique Q) (rq : ∀ s ∈ R, s ∈ S → s ∈ Q)
    (single : ∀ s ∈ S, s ≠ t → s ∉ Q →
      ¬ G.Adj s t ∧ (G.neighborSet s ∩ C).Subsingleton) : False := by
  let U := Cᶜ
  let B := insert t Q
  have bs : B ⊆ S := Set.insert_subset ht qs
  have tu : t ∈ U := fun hc => off t hc ht
  let A (i : U) : Set V := if i.val = t then insert t C else {i.val}
  have owns (i : U) : i.val ∈ A i := by
    unfold A
    split
    · exact Or.inl (by assumption)
    · exact rfl
  have into (i : U) (h : i.val = t) : C ⊆ A i := by
    unfold A
    rw [if_pos h]
    exact Set.subset_insert _ _
  have con (i : U) : (G.induce (A i)).Connected := by
    unfold A
    by_cases h : i.val = t
    · rw [if_pos h]
      exact attach_connected conn (sees _ ht)
    · rw [if_neg h]
      exact singleton_connected _ _
  have casesA (i : U) (x : V) (h : x ∈ A i) : x = i.val ∨ i.val = t ∧ x ∈ C := by
    unfold A at h
    split at h
    · rename_i e
      rw [e]
      exact h.imp_right (fun h => ⟨rfl,h⟩)
    · exact Or.inl h
  have dis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j ne
    refine Set.disjoint_left.mpr ?_
    intro x h k
    rcases casesA i x h with rfl | ⟨eq,hx⟩
    · rcases casesA j _ k with e|⟨_,e⟩
      · exact ne (Subtype.ext e)
      · exact i.property e
    · rcases casesA j _ k with rfl|⟨e,_⟩
      · exact j.property hx
      · exact ne (Subtype.ext (eq.trans e.symm))
  obtain ⟨w,hw,ws⟩ := other
  obtain ⟨x,hx,_⟩ := sees _ ht
  refine cannot_shrink_with degree bad small B U ((Set.ncard_le_ncard bs).trans bound)
    ⟨x,fun h => h hx⟩ ⟨w,hw,fun h => ws (bs h)⟩ ?_ A owns con dis ?_ ?_
  · intro i hi ib ir
    exact ib (Or.inr (rq i ir ((roots _ ir).resolve_left hi)))
  · intro i ib
    have it : i.val ≠ t := fun e => ib (Or.inl e)
    have iq : i.val ∉ Q := fun e => ib (Or.inr e)
    have ok (y : G.neighborSet i.val) (hy : y.val ∈ C) :
        ¬ G.Adj i.val t ∧ (G.neighborSet i.val ∩ C).Subsingleton :=
      single _ ((closed _ hy _ (show G.Adj i.val y.val from y.property).symm).resolve_left
        i.property) it iq
    let f (y : G.neighborSet i.val) : U := if hy : y.val ∈ C then ⟨t,tu⟩ else ⟨y.val,hy⟩
    have fin (y : G.neighborSet i.val) (hy : y.val ∈ C) : (f y).val = t := by
      simp [f,hy]
    have fout (y : G.neighborSet i.val) (hy : y.val ∉ C) : (f y).val = y.val := by
      simp [f,hy]
    have diff (y z : G.neighborSet i.val) (hy : y.val ∈ C) (hz : z.val ∉ C)
        (e : (f y).val = (f z).val) : False := by
      rw [fin _ hy,fout _ hz] at e
      apply (ok y hy).1
      rw [e]
      exact z.property
    refine ⟨f,?_,?_⟩
    · intro y z e
      have eq := congrArg (fun u : U => u.val) e
      by_cases hy : y.val ∈ C
      · by_cases hz : z.val ∈ C
        · exact Subtype.ext ((ok _ hy).2 ⟨y.property,hy⟩ ⟨z.property,hz⟩)
        · exact (diff y z hy hz eq).elim
      · by_cases hz : z.val ∈ C
        · exact (diff z y hz hy eq.symm).elim
        · exact Subtype.ext ((fout _ hy).symm.trans (eq.trans (fout _ hz)))
    · intro y
      by_cases hy : y.val ∈ C
      · exact ⟨fun h => it ((congrArg Subtype.val h).trans (fin _ hy)),into _ (fin _ hy) hy⟩
      · have e := fout _ hy
        exact ⟨fun h => (show G.Adj i.val y.val from y.property).ne
          ((congrArg Subtype.val h).trans e),e ▸ owns (f y)⟩
  · intro i j hi hj ne
    rcases hi with hi|hi
    · obtain ⟨y,hy,h⟩ := sees _ (bs hj)
      exact ⟨_,into _ hi hy,_,owns _,h.symm⟩
    rcases hj with hj|hj
    · obtain ⟨y,hy,h⟩ := sees _ (qs hi)
      exact ⟨_,owns _,_,into _ hj hy,h⟩
    · exact ⟨_,owns _,_,owns _,cq hi hj (fun e => ne (Subtype.ext e))⟩

lemma repeated_contact [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    {S C : Set V} (off : ∀ x ∈ C, x ∉ S) (conn : (G.induce C).Connected)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (sees : ∀ s ∈ S, ∃ x ∈ C, G.Adj s x)
    (other : ∃ w, w ∉ C ∧ w ∉ S) (roots : ∀ x ∈ R, x ∈ C ∨ x ∈ S)
    (cl : G.IsClique R) (bound : S.ncard ≤ 4) (ind : G.IsIndepSet S) {t : V} (ht : t ∈ S) :
    ∃ s ∈ S, s ≠ t ∧ ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ G.Adj s x ∧ G.Adj s y := by
  by_contra h
  apply contract_side degree bad small off conn closed sees other roots bound ht
    (R ∩ S) Set.inter_subset_right (fun _ a _ b => cl a.1 b.1) (fun _ a b => ⟨a,b⟩)
  intro s hs ne _
  rw [isIndepSet_iff] at ind
  refine ⟨ind hs ht ne,?_⟩
  intro x hx y hy
  by_contra n
  exact h ⟨s,hs,ne,x,hx.2,y,hy.2,n,hx.1,hy.1⟩

/-- Select the side containing all old roots that are not on the cut.
The old roots on the cut need no special choice of side. -/
lemma root_side [Fintype V] {R S : Set V} (cl : G.IsClique R)
    (non : ∃ x, x ∉ S) (notcon : ¬ (G.induce Sᶜ).Connected)
    (mincut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected) :
    ∃ i : (G.induce Sᶜ).ConnectedComponent,
      (∀ x ∈ (Subtype.val '' i.supp), x ∉ S) ∧ (G.induce (Subtype.val '' i.supp)).Connected ∧
      (∀ x ∈ (Subtype.val '' i.supp), ∀ y, G.Adj x y → y ∈ (Subtype.val '' i.supp) ∨ y ∈ S) ∧
      (∀ s ∈ S, ∃ x ∈ (Subtype.val '' i.supp), G.Adj s x) ∧
      (∃ w, w ∉ (Subtype.val '' i.supp) ∧ w ∉ S) ∧ (∀ x ∈ R, x ∈ (Subtype.val '' i.supp) ∨ x ∈ S) := by
  obtain ⟨a,ha,ra⟩ : ∃ a, a ∉ S ∧ (∀ v ∈ R, v ∉ S → a ∈ R) := by
    by_cases h : ∃ a ∈ R, a ∉ S
    · obtain ⟨a,ar,as'⟩ := h
      exact ⟨a,as',fun _ _ _ => ar⟩
    obtain ⟨x,hx⟩ := non
    exact ⟨x,hx,fun v vr vs => (h ⟨v,vr,vs⟩).elim⟩
  let i := (G.induce Sᶜ).connectedComponentMk ⟨a,ha⟩
  let C := Subtype.val '' i.supp
  have ac : a ∈ C := ⟨⟨a,ha⟩,(i.mem_supp_iff _).mpr rfl,rfl⟩
  have off (x) (hx : x ∈ C) := piece_off (i := i) hx
  refine ⟨i,off,piece_connected G i,?_,touches_all G S mincut i,?_,?_⟩
  · exact fun _ hx _ h => or_iff_not_imp_right.mpr (piece_closed G i hx h)
  · by_contra! h
    have eq : C = Sᶜ := Set.Subset.antisymm (fun x => off x)
      (fun x hx => Classical.byContradiction fun hn => hx (h x hn))
    apply notcon
    rw [← eq]
    exact piece_connected G i
  · intro x hx
    apply or_iff_not_imp_right.mpr
    intro xs
    by_cases h : a = x
    · exact h ▸ ac
    exact piece_closed G i ac (cl (ra x hx xs) hx h) xs

/-- In any component of C minus a vertex, all but at most one
of the terminals are still seen. Otherwise there is a smaller cut. -/
lemma many_contacts [Fintype V] {S C D : Set V}
    (cut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected)
    (off : ∀ x ∈ C, x ∉ S)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (other : ∃ w, w ∉ C ∧ w ∉ S)
    {v : V} (vc : v ∈ C) (sub : D ⊆ C \ {v}) (non : D.Nonempty)
    (stay : ∀ a ∈ D, ∀ b ∈ C \ {v}, G.Adj a b → b ∈ D) :
    S.ncard ≤ {s ∈ S | ∃ x ∈ D, G.Adj s x}.ncard + 1 := by
  let P := {s ∈ S | ∃ x ∈ D, G.Adj s x}
  by_contra! h
  have lt : (insert v P).ncard < S.ncard := lt_of_le_of_lt (Set.ncard_insert_le _ _) h
  obtain ⟨w,wc,ws⟩ := other
  obtain ⟨x,hx⟩ := non
  have dx : x ∉ P := fun h => off _ (sub hx).1 h.1
  have wout : w ∉ insert v P := by
    rintro (rfl|h')
    · exact wc vc
    · exact ws h'.1
  have xout : x ∉ insert v P := by
    rintro (e|e)
    · exact (sub hx).2 e
    · exact dx e
  have all : (insert v P)ᶜ ⊆ D := by
    apply saturate (cut _ lt) xout hx
    intro a ha b hb ab
    rcases closed _ (sub ha).1 _ ab with bc|bs
    · exact stay _ ha _ ⟨bc,fun e => hb (Or.inl e)⟩ ab
    · exact (hb (Or.inr ⟨bs,a,ha,ab.symm⟩)).elim
  exact wc (sub (all wout)).1

lemma split_cut_vertex [Fintype V] {S C : Set V} (off : ∀ x ∈ C, x ∉ S) (conn : (G.induce C).Connected)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (other : ∃ w, w ∉ C ∧ w ∉ S)
    (cut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected)
    {v : V} (vc : v ∈ C) (non : (C \ {v}).Nonempty)
    (sep : ¬ (G.induce (C \ {v})).Connected) :
    ∃ X ⊆ C, (G.induce X).Connected ∧ (G.induce (C \ X)).Connected ∧
      S.ncard ≤ {s ∈ S | ∃ x ∈ X, G.Adj s x}.ncard + 1 ∧
      S.ncard ≤ {s ∈ S | ∃ x ∈ C \ X, G.Adj s x}.ncard + 1 := by
  obtain ⟨x,hx⟩ := non
  obtain ⟨X,sub,xx,cx,stay⟩ := block G hx
  have vx : v ∉ X := fun h => (sub h).2 rfl
  have cy : (G.induce (C \ X)).Connected := by
    apply gate conn vc vx
    intro a ha b hb h
    exact or_iff_not_imp_right.mpr (fun ne => stay _ ha _ ⟨hb,ne⟩ h)
  obtain ⟨y,hy,ny⟩ : ∃ y ∈ C \ {v}, y ∉ X := by
    by_contra! h
    have e : C \ {v} = X := Set.Subset.antisymm (fun y => h y) sub
    exact sep (by rw [e]; exact cx)
  obtain ⟨Y,sub',yy,cy',stay'⟩ := block G hy
  have inc : Y ⊆ C \ X := by
    intro z hz
    refine ⟨(sub' hz).1,fun h => ny (saturate cy' hz h (fun _ ha _ hb =>
      stay _ ha _ (sub' hb)) yy)⟩
  have le : {s ∈ S | ∃ x ∈ Y, G.Adj s x} ⊆ {s ∈ S | ∃ x ∈ C \ X, G.Adj s x} := by
    rintro s ⟨hs,x,hx,h⟩
    exact ⟨hs,x,inc hx,h⟩
  exact ⟨X,fun _ h => (sub h).1,cx,cy,
    many_contacts cut off closed other vc sub ⟨x,xx⟩ stay,
    (many_contacts cut off closed other vc sub' ⟨y,yy⟩ stay').trans
      (Nat.add_le_add_right (Set.ncard_le_ncard le) 1)⟩

lemma third_member [Finite V] {S : Set V} (size : S.ncard = 3) (a b : V) :
    ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have sub : S ⊆ {a,b} := fun x hx => or_iff_not_imp_left.mpr (h x hx)
  have le := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le a {b})
  rw [Set.ncard_singleton] at le
  omega

/-- Orient three terminals so that r sees both parts and s, t see
their assigned parts. -/
lemma label_three [Finite V] {S P Q : Set V} (size : S.ncard = 3)
    (cover : P ∪ Q = S) (p : S.ncard ≤ P.ncard + 1) (q : S.ncard ≤ Q.ncard + 1) :
    ∃ s r t, s ≠ r ∧ s ≠ t ∧ r ≠ t ∧ S = {s,r,t} ∧ s ∈ P ∧ r ∈ P ∧ r ∈ Q ∧ t ∈ Q := by
  have cnt := Set.ncard_union_add_ncard_inter P Q
  rw [cover] at cnt
  obtain ⟨r,rp,rq⟩ := (Set.ncard_pos (s := P ∩ Q)).mp (by omega)
  obtain ⟨s,sp,sr⟩ := ((Set.one_lt_ncard_iff_nontrivial (s := P)).mp (by omega)).exists_ne r
  obtain ⟨t,tq,tr⟩ := ((Set.one_lt_ncard_iff_nontrivial (s := Q)).mp (by omega)).exists_ne r
  have good (a b : V) (ap : a ∈ P) (bq : b ∈ Q) (ar : a ≠ r) (br : b ≠ r)
      (ab : a ≠ b) : S = {a,r,b} := by
    have sub : ({a,r,b} : Set V) ⊆ S := by
      rw [← cover]
      exact Set.insert_subset (Or.inl ap)
        (Set.insert_subset (Or.inl rp) (Set.singleton_subset_iff.mpr (Or.inr bq)))
    have card : ({a,r,b} : Set V).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨a,r,b,ar,ab,br.symm,rfl⟩
    exact (Set.eq_of_subset_of_ncard_le sub (by omega)).symm
  by_cases ne : s = t
  · subst t
    obtain ⟨u,hu,us,ur⟩ := third_member size s r
    rw [← cover] at hu
    rcases hu with h|h
    · exact ⟨u,r,s,ur,us,sr.symm,good u s h tq ur sr us,h,rp,rq,tq⟩
    · exact ⟨s,r,u,sr,us.symm,ur.symm,good s u sp h sr ur us.symm,sp,rp,rq,h⟩
  exact ⟨s,r,t,sr,ne,tr.symm,good s t sp tq sr tr ne,sp,rp,rq,tq⟩

lemma restrict_count [Finite V] {S T : Set V} (sub : T ⊆ S) (A : Set V)
    (many : S.ncard ≤ {s ∈ S | ∃ x ∈ A, G.Adj s x}.ncard + 1) :
    T.ncard ≤ {s ∈ T | ∃ x ∈ A, G.Adj s x}.ncard + 1 := by
  let P := {s ∈ S | ∃ x ∈ A, G.Adj s x}
  have le : S.ncard ≤ P.ncard + 1 := many
  have e : P ∩ T = {s ∈ T | ∃ x ∈ A, G.Adj s x} := by
    exact Set.Subset.antisymm (fun _ h => ⟨h.2,h.1.2⟩) (fun _ h => ⟨⟨sub h.1,h.2⟩,h.1⟩)
  have cnt := Set.ncard_union_add_ncard_inter P T
  rw [e] at cnt
  have bound := Set.ncard_le_ncard (show P ∪ T ⊆ S from
    Set.union_subset (fun _ h => h.1) sub)
  omega

/-- Two terminals with multiple contacts permit a split into
connected parts each seeing at least two of the three terminals. -/
lemma split_three [Fintype V] {S C : Set V} (off : ∀ x ∈ C, x ∉ S) (conn : (G.induce C).Connected)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (other : ∃ w, w ∉ C ∧ w ∉ S)
    (cut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected)
    {T : Set V} (subT : T ⊆ S)
    (sees : ∀ s ∈ T, ∃ x ∈ C, G.Adj s x) (size : T.ncard = 3)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (xy : x ≠ y)
    {a b : V} (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) (bx : G.Adj b x) (by' : G.Adj b y)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (uv : u ≠ v) (au : G.Adj a u) (av : G.Adj a v) :
    ∃ X ⊆ C, (G.induce X).Connected ∧ (G.induce (C \ X)).Connected ∧
      T.ncard ≤ {s ∈ T | ∃ x ∈ X, G.Adj s x}.ncard + 1 ∧
      T.ncard ≤ {s ∈ T | ∃ x ∈ C \ X, G.Adj s x}.ncard + 1 := by
  by_cases two : ∀ z ∈ C, (G.induce (C \ {z})).Connected
  · obtain ⟨c,hc,_,cb⟩ := third_member size a b
    obtain ⟨q,hq,cq⟩ := sees c hc
    obtain ⟨p,hp,pq,ap⟩ : ∃ p ∈ C, p ≠ q ∧ G.Adj a p := by
      by_cases e : u = q
      · exact ⟨v,hv,fun e' => uv (e.trans e'.symm),av⟩
      exact ⟨u,hu,e,au⟩
    obtain ⟨X,sub,xx,ny,cx,cy,h⟩ := split_pairs two hx hy xy hp hq pq
    have cnt {Y : Set V} {t : V} (ht : t ∈ T) (tb : t ≠ b)
        (yb : ∃ z ∈ Y, G.Adj b z) (yt : ∃ z ∈ Y, G.Adj t z) :
        T.ncard ≤ {s ∈ T | ∃ z ∈ Y, G.Adj s z}.ncard + 1 := by
      have sub' : ({t,b} : Set V) ⊆ {s ∈ T | ∃ z ∈ Y, G.Adj s z} :=
        Set.insert_subset ⟨ht,yt⟩ (Set.singleton_subset_iff.mpr ⟨hb,yb⟩)
      have le := Set.ncard_le_ncard sub'
      rw [Set.ncard_pair tb] at le
      omega
    have left : ∃ z ∈ X, G.Adj b z := ⟨x,xx,bx⟩
    have right : ∃ z ∈ C \ X, G.Adj b z := ⟨y,⟨hy,ny⟩,by'⟩
    rcases h with ⟨px,nq⟩|⟨np,qx⟩
    · exact ⟨X,sub,cx,cy,cnt ha ab left ⟨p,px,ap⟩,cnt hc cb right ⟨q,⟨hq,nq⟩,cq⟩⟩
    · exact ⟨X,sub,cx,cy,cnt hc cb left ⟨q,qx,cq⟩,cnt ha ab right ⟨p,⟨hp,np⟩,ap⟩⟩
  push Not at two
  obtain ⟨z,hz,sep⟩ := two
  have non : (C \ {z}).Nonempty := by
    by_cases h : x = z
    · exact ⟨y,hy,fun e => xy (h.trans (show y = z from e).symm)⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨X,hx',cx,cy,p,q⟩ := split_cut_vertex off conn closed other cut hz non sep
  exact ⟨X,hx',cx,cy,restrict_count (G := G) subT _ p,restrict_count (G := G) subT _ q⟩

/-! Filling three terminals and controlling four-cuts -/

/-- Fill a separator by assigning disjoint connected pieces of a
discarded side to some of its vertices. -/
lemma fill_side [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    {S C : Set V}
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (other : ∃ w, w ∉ C ∧ w ∉ S) (roots : ∀ x ∈ R, x ∈ C ∨ x ∈ S)
    (non : C.Nonempty) (bound : S.ncard ≤ 4) (D : V → Set V)
    (sub : ∀ i, D i ⊆ C) (con : ∀ i, (G.induce (insert i (D i))).Connected)
    (apart : Pairwise fun i j => Disjoint (D i) (D j))
    (fill : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∃ x ∈ insert i (D i), ∃ y ∈ insert j (D j), G.Adj x y) : False := by
  obtain ⟨w,hw,ws⟩ := other
  obtain ⟨x,hx⟩ := non
  refine cannot_shrink degree bad small S Cᶜ bound ⟨x,fun h => h hx⟩ ⟨w,hw,ws⟩
    (fun i hi is' ir => hi ((roots _ ir).resolve_right is')) ?_
    (fun i => insert i.val (D i.val)) (fun _ => Or.inl rfl) (fun i => con i.val) ?_
    (fun i j hi hj ne => fill _ hi _ hj (fun h => ne (Subtype.ext h)))
  · intro i hi is' y h hy
    exact hi ((closed y hy i h.symm).resolve_right is')
  · intro i j ne
    have diff : i.val ≠ j.val := fun h => ne (Subtype.ext h)
    apply Set.disjoint_left.mpr
    rintro z (rfl|hi) (e|hj)
    · exact diff e
    · exact i.property (sub _ hj)
    · rw [e] at hi
      exact j.property (sub _ hi)
    · exact Set.disjoint_left.mp (apart diff) hi hj

/-- Two adjacent pieces suffice when the remaining terminals form
a clique and each of them sees both pieces. -/
lemma two_hubs {S C : Set V} {s t : V} (st : s ≠ t) {X Y : Set V}
    (xc : X ⊆ C) (yc : Y ⊆ C) (xy : Disjoint X Y)
    (cx : (G.induce X).Connected) (cy : (G.induce Y).Connected)
    (sx : ∃ x ∈ X, G.Adj s x) (ty : ∃ y ∈ Y, G.Adj t y)
    (edge : ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (rest : G.IsClique (S \ {s,t}))
    (both : ∀ i ∈ S \ {s,t}, (∃ x ∈ X, G.Adj i x) ∧ ∃ y ∈ Y, G.Adj i y) :
    ∃ D : V → Set V, (∀ i, D i ⊆ C) ∧ (∀ i, (G.induce (insert i (D i))).Connected) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ x ∈ insert i (D i), ∃ y ∈ insert j (D j), G.Adj x y := by
  let D (i : V) := if i = s then X else if i = t then Y else ∅
  have ds : D s = X := if_pos rfl
  have dt : D t = Y := by simp [D,st.symm]
  have none {i : V} (a : i ≠ s) (b : i ≠ t) : D i = ∅ := by simp [D,a,b]
  have sub (i : V) : D i ⊆ C := by
    unfold D
    split
    · exact xc
    split
    · exact yc
    · exact Set.empty_subset _
  have con (i : V) : (G.induce (insert i (D i))).Connected := by
    by_cases a : i = s
    · rw [a,ds]
      exact attach_connected cx sx
    by_cases b : i = t
    · rw [b,dt]
      exact attach_connected cy ty
    have e : insert i (∅ : Set V) = {i} := by ext z; simp
    rw [none a b,e]
    exact singleton_connected _ _
  have apart : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j ne
    by_cases a : i = s
    · subst i
      rw [ds]
      by_cases b : j = t
      · rw [b,dt]; exact xy
      rw [none ne.symm b]
      exact disjoint_bot_right
    by_cases b : i = t
    · subst i
      rw [dt]
      by_cases c : j = s
      · rw [c,ds]; exact xy.symm
      rw [none c ne.symm]
      exact disjoint_bot_right
    rw [none a b]
    exact disjoint_bot_left
  obtain ⟨x,hx,y,hy,h⟩ := edge
  have hitS (j : V) (hj : j ∈ S) (ne : j ≠ s) :
      ∃ a ∈ insert s (D s), ∃ b ∈ insert j (D j), G.Adj a b := by
    rw [ds]
    by_cases jt : j = t
    · rw [jt,dt]
      exact ⟨_,Or.inr hx,_,Or.inr hy,h⟩
    obtain ⟨u,hu,ju⟩ := (both j ⟨hj,fun e => e.elim ne jt⟩).1
    exact ⟨_,Or.inr hu,_,Or.inl rfl,ju.symm⟩
  refine ⟨D,sub,con,apart,?_⟩
  intro i hi j hj ne
  by_cases is' : i = s
  · subst i
    exact hitS j hj ne.symm
  by_cases js : j = s
  · subst j
    obtain ⟨a,ha,b,hb,ab⟩ := hitS i hi ne
    exact ⟨_,hb,_,ha,ab.symm⟩
  by_cases it : i = t
  · subst i
    obtain ⟨u,hu,ju⟩ := (both j ⟨hj,fun e => e.elim js ne.symm⟩).2
    rw [dt]
    exact ⟨_,Or.inr hu,_,Or.inl rfl,ju.symm⟩
  have irest : i ∈ S \ {s,t} := ⟨hi,fun e => e.elim is' it⟩
  by_cases jt : j = t
  · subst j
    obtain ⟨u,hu,iu⟩ := (both i irest).2
    rw [dt]
    exact ⟨_,Or.inl rfl,_,Or.inr hu,iu⟩
  exact ⟨_,Or.inl rfl,_,Or.inl rfl,rest irest ⟨hj,fun e => e.elim js jt⟩ ne⟩

lemma fill_three [Fintype V] {S C : Set V} (conn : (G.induce C).Connected)
    (sees : ∀ s ∈ S, ∃ x ∈ C, G.Adj s x)
    (size : S.ncard = 3) (split : ∃ X ⊆ C, (G.induce X).Connected ∧ (G.induce (C \ X)).Connected ∧
      S.ncard ≤ {s ∈ S | ∃ x ∈ X, G.Adj s x}.ncard + 1 ∧
      S.ncard ≤ {s ∈ S | ∃ x ∈ C \ X, G.Adj s x}.ncard + 1) :
    ∃ D : V → Set V, (∀ i, D i ⊆ C) ∧ (∀ i, (G.induce (insert i (D i))).Connected) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ x ∈ insert i (D i), ∃ y ∈ insert j (D j), G.Adj x y := by
  obtain ⟨X,sub,cx,cy,p,q⟩ := split
  let P := {i ∈ S | ∃ x ∈ X, G.Adj i x}
  let Q := {i ∈ S | ∃ x ∈ C \ X, G.Adj i x}
  have cover : P ∪ Q = S := by
    refine Set.Subset.antisymm (fun _ h => h.elim (fun h => h.1) (fun h => h.1)) ?_
    intro i hi
    obtain ⟨x,hx,h⟩ := sees i hi
    by_cases h' : x ∈ X
    · exact Or.inl ⟨hi,x,h',h⟩
    · exact Or.inr ⟨hi,x,⟨hx,h'⟩,h⟩
  obtain ⟨s,r,t,_,st,_,eq,sp,rp,rq,tq⟩ := label_three size cover p q
  have rem {i : V} (hi : i ∈ S \ {s,t}) : i = r := by
    obtain ⟨h,n⟩ := hi
    rw [eq] at h
    rcases h with e|e|e
    · exact (n (Or.inl e)).elim
    · exact e
    · exact (n (Or.inr e)).elim
  have rest : G.IsClique (S \ {s,t}) := by
    intro i hi j hj ne
    exact (ne ((rem hi).trans (rem hj).symm)).elim
  refine two_hubs st sub Set.sdiff_subset
    (Set.disjoint_left.mpr (fun _ h h' => h'.2 h)) cx cy sp.2 tq.2 ?_ rest ?_
  · obtain ⟨x,hx,_⟩ := sp.2
    obtain ⟨y,hy,_⟩ := tq.2
    obtain ⟨a,_,ax,b,bc,bx,h⟩ := frontier conn (sub hx) hx hy.1 hy.2
    exact ⟨a,ax,b,⟨bc,bx⟩,h⟩
  · intro i hi
    rw [rem hi]
    exact ⟨rp.2,rq.2⟩

/-- A smallest counterexample with a clique boundary stays connected
after deleting any three vertices. -/
lemma four_connected [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (cl : G.IsClique R) (big : 8 ≤ Fintype.card V) :
    ∀ S : Set V, S.ncard < 4 → (G.induce Sᶜ).Connected := by
  intro S h
  have prev := three_connected degree bad small cl big
  by_cases lt : S.ncard < 3
  · exact prev S lt
  have size : S.ncard = 3 := by omega
  by_contra sep
  have cut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected := by
    rw [size]
    exact prev
  obtain ⟨i,off,conn,closed,sees,other,roots⟩ :=
    root_side cl (spare big S (by omega)) sep cut
  have ind := (three_structure degree bad small cl big size sep).2
  have again := fun (t : V) (ht : t ∈ S) => repeated_contact degree bad small off conn
    closed sees other roots cl (by omega) ind ht
  obtain ⟨t,ht⟩ := (Set.ncard_pos (s := S)).mp (by omega)
  obtain ⟨b,hb,_,x,hx,y,hy,xy,bx,by'⟩ := again t ht
  obtain ⟨a,ha,ab,u,hu,v,hv,uv,au,av⟩ := again b hb
  obtain ⟨D,sub,con,apart,fill⟩ := fill_three conn sees size
    (split_three off conn closed other cut (Set.Subset.rfl) sees size
      hx hy xy ha hb ab bx by' hu hv uv au av)
  exact fill_side degree bad small closed other roots ⟨x,hx⟩ (by omega) D sub con apart fill

/-- Add one further terminal to a rooted clique model by spending
one more disjoint full component. -/
lemma add_terminal {C B S : Set V} (apart : Disjoint C B)
    (conn : (G.induce B).Connected) (full : ∀ s ∈ S, ∃ x ∈ B, G.Adj s x)
    {t : V} (ht : t ∈ S)
    (pack : ∃ D : V → Set V, (∀ i, D i ⊆ C) ∧ (∀ i, (G.induce (insert i (D i))).Connected) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ∀ i ∈ S \ {t}, ∀ j ∈ S \ {t}, i ≠ j → ∃ x ∈ insert i (D i), ∃ y ∈ insert j (D j), G.Adj x y) :
    ∃ D : V → Set V, (∀ i, D i ⊆ C ∪ B) ∧ (∀ i, (G.induce (insert i (D i))).Connected) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ x ∈ insert i (D i), ∃ y ∈ insert j (D j), G.Adj x y := by
  obtain ⟨D,sub,con,dis,fill⟩ := pack
  let E (i : V) := if i = t then B else D i
  have et : E t = B := if_pos rfl
  have out (i : V) (hi : i ≠ t) : E i = D i := if_neg hi
  refine ⟨E,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i = t
    · rw [h,et]
      exact Set.subset_union_right
    rw [out i h]
    exact (sub i).trans Set.subset_union_left
  · intro i
    by_cases h : i = t
    · rw [h,et]
      exact attach_connected conn (full t ht)
    rw [out i h]
    exact con _
  · intro i j ne
    by_cases h : i = t
    · subst i
      rw [et,out j ne.symm]
      exact apart.symm.mono_right (sub j)
    by_cases k : j = t
    · subst j
      rw [out i h,et]
      exact apart.mono_left (sub i)
    rw [out i h,out j k]
    exact dis ne
  · intro i hi j hj ne
    by_cases h : i = t
    · obtain ⟨x,hx,xj⟩ := full j hj
      rw [h,et]
      exact ⟨_,Or.inr hx,j,Or.inl rfl,xj.symm⟩
    by_cases k : j = t
    · obtain ⟨x,hx,xi⟩ := full i hi
      rw [k,et]
      exact ⟨i,Or.inl rfl,_,Or.inr hx,xi⟩
    rw [out i h,out j k]
    exact fill i ⟨hi,h⟩ j ⟨hj,k⟩ ne

/-- A minimum four-cut cannot have three or more sides. If it did, it
would be independent. Two of its terminals have multiple contacts
with the root side. Form a triangle there, then spend a second side
on the last terminal, retaining the third side for induction. -/
lemma four_cut [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (cl : G.IsClique R) (big : 8 ≤ Fintype.card V) {S : Set V} (size : S.ncard = 4)
    (sep : ¬ (G.induce Sᶜ).Connected) :
    Nat.card (G.induce Sᶜ).ConnectedComponent = 2 ∧
      ∀ Q ⊆ S, G.IsClique Q → Q.ncard ≤ 2 := by
  have cut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected := by
    rw [size]
    exact four_connected degree bad small cl big
  have left := spare big S (by omega)
  have two := two_pieces G S sep left
  have cnt := count_at_cut degree bad small cl S (by omega) left sep cut
  refine ⟨?_,fun q hq c => by have le := cnt q hq c; omega⟩
  by_contra ne
  have ind : G.IsIndepSet S := by
    rw [isIndepSet_iff]
    intro a ha b hb h adj
    have le := cnt {a,b} (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
      (isClique_pair.mpr fun _ => adj)
    rw [Set.ncard_pair h] at le
    omega
  obtain ⟨i,off,conn,closed,sees,other,roots⟩ := root_side cl left sep cut
  let A := (Set.univ : Set (G.induce Sᶜ).ConnectedComponent) \ {i}
  have large : 1 < A.ncard := by
    unfold A
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),Set.ncard_univ]
    omega
  obtain ⟨j,hj,k,hk,jk⟩ := Set.one_lt_ncard_iff_nontrivial.mp large
  have ij : i ≠ j := fun e => hj.2 e.symm
  have ik : i ≠ k := fun e => hk.2 e.symm
  have again := fun (t : V) (ht : t ∈ S) => repeated_contact degree bad small off conn
    closed sees other roots cl (by omega) ind ht
  obtain ⟨z,hz⟩ := (Set.ncard_pos (s := S)).mp (by omega)
  obtain ⟨b,hb,_,x,hx,y,hy,xy,bx,by'⟩ := again z hz
  obtain ⟨a,ha,ab,u,hu,v,hv,uv,au,av⟩ := again b hb
  obtain ⟨t,ht,ta,tb⟩ := third_member (S := S \ {z}) (by
    rw [Set.ncard_sdiff_singleton_of_mem hz,size]) a b
  let T := S \ {t}
  have sz : T.ncard = 3 := by unfold T; rw [Set.ncard_sdiff_singleton_of_mem ht.1,size]
  have full (s : V) (hs : s ∈ T) := sees s hs.1
  have triple := fill_three conn full sz
    (split_three off conn closed other cut Set.sdiff_subset full sz
      hx hy xy ⟨ha,ta.symm⟩ ⟨hb,tb.symm⟩ ab bx by' hu hv uv au av)
  obtain ⟨D,sub,con,apart,fill⟩ := add_terminal (piece_apart G ij)
    (piece_connected G j) (touches_all G S cut j) ht.1 triple
  obtain ⟨w,hw⟩ := k.nonempty_supp
  have wk : w.val ∈ Subtype.val '' k.supp := ⟨w,hw,rfl⟩
  refine fill_side degree bad small ?_ ⟨w.val,?_,w.property⟩ ?_
    ⟨x,Or.inl hx⟩ (by omega) D sub con apart fill
  · intro p hp q h
    apply or_iff_not_imp_right.mpr
    intro qn
    rcases hp with p1|p2
    · exact Or.inl (piece_closed G i p1 h qn)
    · exact Or.inr (piece_closed G j p2 h qn)
  · rintro (h|h)
    · exact Set.disjoint_left.mp (piece_apart G ik) h wk
    · exact Set.disjoint_left.mp (piece_apart G jk) h wk
  · intro p hp
    exact (roots _ hp).imp_left Or.inl

/-! Contraction of an arbitrary edge -/

/-- Contracting xy may make its image exceptional. Its other
exceptions are the remaining roots and the degree-seven common
neighbors. They cannot fit in a clique of at most three vertices
each adjacent to at least one of x, y. -/
lemma edge_obstruction [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (big : 8 ≤ Fintype.card V) :
    ∀ x y, G.Adj x y → ∀ Q : Set V, Q.ncard ≤ 3 → G.IsClique Q →
      (∀ q ∈ Q, G.Adj x q ∨ G.Adj y q) →
      (∀ r ∈ R, r ≠ x → r ≠ y → r ∈ Q) →
      (∀ v, G.degree v = 7 → G.Adj x v → G.Adj y v → v ∈ Q) → False := by
  intro x y xy Q bound cl touch roots low
  let U := ({y} : Set V)ᶜ
  let S := insert x Q
  have size : S.ncard ≤ 4 := (Set.ncard_insert_le _ _).trans (by omega)
  have remain : ∃ z ∈ U, z ∉ S := by
    by_contra! h
    have eq : insert y S = Set.univ := Set.eq_univ_of_forall fun z =>
      or_iff_not_imp_left.mpr (fun zy => h z zy)
    have le := Set.ncard_insert_le y S
    rw [eq,Set.ncard_univ,Nat.card_eq_fintype_card] at le
    omega
  let A (i : U) : Set V := if i.val = x then {x,y} else {i.val}
  have atx (i : U) (h : i.val = x) : A i = {x,y} := if_pos h
  have away (i : U) (h : i.val ≠ x) : A i = {i.val} := if_neg h
  have owns (i : U) : i.val ∈ A i := by
    by_cases h : i.val = x
    · rw [atx i h]; exact Or.inl h
    rw [away i h]; exact rfl
  have con (i : U) : (G.induce (A i)).Connected := by
    by_cases h : i.val = x
    · rw [atx i h]; exact induce_pair_connected_of_adj xy
    rw [away i h]; exact singleton_connected _ _
  have member (i : U) {z : V} (h : z ∈ A i) : z = i.val ∨ z = y ∧ i.val = x := by
    by_cases k : i.val = x
    · rw [atx i k] at h
      exact h.imp (fun e => e.trans k.symm) (fun e => ⟨e,k⟩)
    rw [away i k] at h
    exact Or.inl h
  have dis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases member _ hi with rfl|⟨rfl,h⟩
    · rcases member _ hj with e|⟨e,_⟩
      · exact ne (Subtype.ext e)
      · exact i.property e
    · rcases member _ hj with e|⟨_,k⟩
      · exact j.property e.symm
      · exact ne (Subtype.ext (h.trans k.symm))
  refine cannot_shrink_subset bad small S U size ⟨y,fun h => h rfl⟩ remain A owns con dis ?_ ?_
  · intro i hi
    have ix : i.val ≠ x := fun h => hi (Or.inl h)
    have iy : i.val ≠ y := i.property
    have nr : i.val ∉ R := fun h => hi (Or.inr (roots i.val h ix iy))
    have le := degree _ nr
    by_cases both : G.Adj x i.val ∧ G.Adj y i.val
    · have gt : 7 < G.degree i.val :=
        lt_of_le_of_ne le (fun e => hi (Or.inr (low _ e.symm both.1 both.2)))
      let D := G.neighborSet i.val \ {y}
      have many : 7 ≤ D.ncard := by
        have hy : y ∈ G.neighborSet i.val := both.2.symm
        unfold D
        rw [Set.ncard_sdiff_singleton_of_mem hy,card_neighbors]
        omega
      let f (z : D) : U := ⟨z.val,z.property.2⟩
      refine ⟨D,Set.sdiff_subset,many,f,fun _ _ e =>
        Subtype.ext (congrArg (fun u : U => u.val) e),?_⟩
      intro z
      exact ⟨fun e => (show G.Adj i.val z.val from z.property.1).ne
        (congrArg Subtype.val e),owns _⟩
    · let f (z : G.neighborSet i.val) : U :=
        if h : z.val = y then ⟨x,xy.ne⟩ else ⟨z.val,h⟩
      have val (z : G.neighborSet i.val) : (f z).val = if z.val = y then x else z.val := by
        by_cases e : z.val = y <;> simp [f,e]
      have unique (a b : G.neighborSet i.val) (ay : a.val = y) (bx : b.val = x) : False :=
        both ⟨bx ▸ (show G.Adj i.val b.val from b.property).symm,
          ay ▸ (show G.Adj i.val a.val from a.property).symm⟩
      refine ⟨_,Set.Subset.rfl,by rw [card_neighbors]; exact le,f,?_,?_⟩
      · intro a b h
        have e := congrArg (fun z : U => z.val) h
        change (f a).val = (f b).val at e
        rw [val,val] at e
        split at e <;> split at e
        · exact Subtype.ext (by grind)
        · exact (unique a b (by assumption) e.symm).elim
        · exact (unique b a (by assumption) e).elim
        · exact Subtype.ext e
      · intro z
        by_cases zy : z.val = y
        · have h : (f z).val = x := by rw [val,if_pos zy]
          refine ⟨fun e => ix ((congrArg Subtype.val e).trans h),?_⟩
          rw [atx _ h]
          exact Or.inr zy
        have h : (f z).val = z.val := by rw [val,if_neg zy]
        exact ⟨fun e => (show G.Adj i.val z.val from z.property).ne
          ((congrArg Subtype.val e).trans h),h ▸ owns (f z)⟩
  · intro i j hi hj ne
    have hit (i j : U) (a : i.val = x) (b : j.val ∈ Q) :
        ∃ u ∈ A i, ∃ v ∈ A j, G.Adj u v := by
      rw [atx _ a]
      rcases touch _ b with h|h
      · exact ⟨x,Or.inl rfl,_,owns _,h⟩
      · exact ⟨y,Or.inr rfl,_,owns _,h⟩
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact (ne (Subtype.ext (hi.trans hj.symm))).elim
    · exact hit i j hi hj
    · obtain ⟨u,hu,v,hv,h⟩ := hit j i hj hi
      exact ⟨_,hv,_,hu,h.symm⟩
    · exact ⟨_,owns _,_,owns _,cl hi hj (fun h => ne (Subtype.ext h))⟩

/-! Minimum clean sides and their completions -/

lemma fragment_cut {C S : Set V} (non : C.Nonempty) (off : Disjoint C S)
    (other : ∃ w, w ∉ C ∧ w ∉ S) (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S) :
    ¬ (G.induce Sᶜ).Connected := by
  obtain ⟨x,hx⟩ := non
  obtain ⟨w,hw,ws⟩ := other
  intro h
  exact hw (saturate h (show x ∈ Sᶜ from Set.disjoint_left.mp off hx) hx
    (fun a ha b hb e => (closed _ ha _ e).resolve_right hb) ws)

lemma enough_outside [Fintype V] {C S : Set V} (off : Disjoint C S)
    (size : S.ncard = 4) (other : ∃ w, w ∉ C ∧ w ∉ S) :
    4 < Cᶜ.ncard := by
  obtain ⟨w,hw,ws⟩ := other
  rw [← size]
  exact Set.ncard_lt_ncard ⟨fun _ h => Set.disjoint_left.mp off.symm h,
    fun h => ws (h hw)⟩

lemma outside_vertex [Fintype V] {C S : Set V} (big : 4 < Cᶜ.ncard) (size : S.ncard ≤ 4) :
    ∃ w, w ∉ C ∧ w ∉ S := by
  by_contra! h
  have sub : Cᶜ ⊆ S := fun x hx => h x hx
  exact big.not_ge ((Set.ncard_le_ncard sub).trans size)

/-- Minimize the clean side, not the separator. Every proper
nonempty subpiece must have at least five external neighbors. -/
lemma end_piece [Fintype V] {R S : Set V} (cl : G.IsClique R)
    (conn4 : ∀ T : Set V, T.ncard < 4 → (G.induce Tᶜ).Connected)
    (someV : ∃ x, x ∉ S) (size : S.ncard = 4) (sep : ¬ (G.induce Sᶜ).Connected) :
    ∃ C S : Set V, C.Nonempty ∧ Disjoint C R ∧ Disjoint C S ∧ S.ncard = 4 ∧
      (∃ w, w ∉ C ∧ w ∉ S) ∧ (G.induce C).Connected ∧
      (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S) ∧
      (∀ s ∈ S, ∃ x ∈ C, G.Adj s x) ∧
      (∀ X ⊆ C, X.Nonempty → X ≠ C → ∀ T : Set V, T.ncard ≤ 4 → Disjoint X T →
        (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ T) → False) := by
  let F := {C : Set V | C.Nonempty ∧ Disjoint C R ∧ 4 < Cᶜ.ncard ∧
    ∃ T : Set V, T.ncard ≤ 4 ∧ Disjoint C T ∧ (∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ T)}
  have existsC : F.Nonempty := by
    obtain ⟨i,clean⟩ := one_piece_avoids G R S cl sep someV
    let A := Subtype.val '' i.supp
    have off : Disjoint A S := Set.disjoint_left.mpr (fun _ h => piece_off (i := i) h)
    have other : ∃ w, w ∉ A ∧ w ∉ S := by
      by_contra! h
      have eq : A = Sᶜ := Set.Subset.antisymm (fun _ ha => Set.disjoint_left.mp off ha)
        (fun x hx => Classical.byContradiction (fun hn => hx (h x hn)))
      exact sep (by rw [← eq]; exact piece_connected G i)
    obtain ⟨a,ha⟩ := i.nonempty_supp
    exact ⟨A,⟨_,a,ha,rfl⟩,clean,enough_outside off size other,S,size.le,off,
      fun _ hx _ h => or_iff_not_imp_right.mpr (piece_closed G i hx h)⟩
  obtain ⟨C,ok,mn⟩ := (Set.toFinite F).exists_minimal existsC
  obtain ⟨non,clean,big,T,le,off,closed⟩ := ok
  have other := outside_vertex big le
  have cut := fragment_cut non off other closed
  have sz : T.ncard = 4 := le.antisymm (le_of_not_gt (fun h => cut (conn4 T h)))
  have inside : (∀ X ⊆ C, X.Nonempty → X ≠ C → ∀ T : Set V, T.ncard ≤ 4 → Disjoint X T →
        (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ T) → False) := by
    intro X sub nx ne U bound apart stay
    have large : 4 < Xᶜ.ncard :=
      big.trans_le (Set.ncard_le_ncard (Set.compl_subset_compl.mpr sub))
    have ok' : X ∈ F := ⟨nx,clean.mono_left sub,large,U,bound,apart,stay⟩
    exact ne (Set.Subset.antisymm sub (mn ok' sub))
  refine ⟨C,T,non,clean,off,sz,other,?_,closed,?_,inside⟩
  · obtain ⟨x,hx⟩ := non
    obtain ⟨D,sub,dx,conn,stay⟩ := block G hx
    have eq : D = C := by
      by_contra ne
      apply inside D sub ⟨x,dx⟩ ne T le (off.mono_left sub)
      intro a ha b h
      exact (closed a (sub ha) b h).imp_left (fun hb => stay _ ha _ hb h)
    rwa [← eq]
  · intro s hs
    by_contra h
    have lt : (T \ {s}).ncard < 4 := by rw [Set.ncard_sdiff_singleton_of_mem hs,sz]; decide
    obtain ⟨w,wc,wt⟩ := other
    refine fragment_cut non (off.mono_right Set.sdiff_subset) ⟨w,wc,fun z => wt z.1⟩
      ?_ (conn4 _ lt)
    intro a ha b ab
    refine (closed a ha b ab).imp_right (fun hb => ⟨hb,?_⟩)
    intro e
    exact h ⟨a,ha,(show b = s from e) ▸ ab.symm⟩

/-- No proper fragment can be separated from the four roots by at
most four vertices. Thus completing the roots produces a 5-connected
graph on the fragment and its boundary. -/
lemma completed_connectivity [Fintype V] (H : SimpleGraph V) {B : Set V}
    (cl : H.IsClique B) (big : 8 ≤ Fintype.card V)
    (sees : ∀ b ∈ B, ∃ x ∉ B, H.Adj b x)
    (endpiece : ∀ X ⊆ Bᶜ, X.Nonempty → X ≠ Bᶜ → ∀ T : Set V, T.ncard ≤ 4 →
      Disjoint X T → (∀ x ∈ X, ∀ y, H.Adj x y → y ∈ X ∨ y ∈ T) → False) :
    ∀ T : Set V, T.ncard < 5 → (H.induce Tᶜ).Connected := by
  intro T lt
  obtain ⟨a,ha⟩ : ∃ x, x ∉ T := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ,Nat.card_eq_fintype_card] at lt
    omega
  by_contra sep
  obtain ⟨i,h⟩ := one_piece_avoids H B T cl sep ⟨a,ha⟩
  let X := Subtype.val '' i.supp
  have sub : X ⊆ Bᶜ := fun _ hx => Set.disjoint_left.mp h hx
  have off : X ⊆ Tᶜ := fun _ hx => piece_off (i := i) hx
  obtain ⟨p,hp⟩ := i.nonempty_supp
  have eq : X = Bᶜ := by
    by_contra ne
    exact endpiece X sub ⟨_,p,hp,rfl⟩ ne T (by omega) (Set.disjoint_left.mpr off)
      (fun _ hx _ e => or_iff_not_imp_right.mpr (piece_closed H i hx e))
  have reverse : Tᶜ ⊆ X := by
    intro v hv
    by_cases vb : v ∈ B
    · obtain ⟨x,hx,e⟩ := sees _ vb
      exact piece_closed H i (show x ∈ X by rw [eq]; exact hx) e.symm hv
    rw [eq]
    exact vb
  have same := Set.Subset.antisymm reverse off
  exact sep (by rw [same]; exact piece_connected H i)

/-- Express the fragment condition in the smaller graph itself. -/
lemma transfer_end [Fintype V] {C S : Set V} (off : Disjoint C S)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (sees : ∀ s ∈ S, ∃ x ∈ C, G.Adj s x)
    (inside : (∀ X ⊆ C, X.Nonempty → X ≠ C → ∀ T : Set V, T.ncard ≤ 4 → Disjoint X T →
        (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ T) → False))
    (H : SimpleGraph ↥(C ∪ S)) (edges : ∀ i j : ↥(C ∪ S), G.Adj i.val j.val → H.Adj i j)
    (B : Set ↥(C ∪ S)) (root : ∀ i, i ∈ B ↔ i.val ∈ S) (cl : H.IsClique B)
    (big : 8 ≤ Fintype.card ↥(C ∪ S)) :
    ∀ T : Set ↥(C ∪ S), T.ncard < 5 → (H.induce Tᶜ).Connected := by
  refine completed_connectivity H cl big ?_ ?_
  · intro i hi
    obtain ⟨x,hx,h⟩ := sees _ ((root i).mp hi)
    exact ⟨⟨x,Or.inl hx⟩,fun e => Set.disjoint_left.mp off hx ((root _).mp e),edges _ _ h⟩
  intro X sub non ne T le dis stay
  let A := Subtype.val '' X
  have inc : A ⊆ C := by
    rintro _ ⟨a,ha,rfl⟩
    exact a.property.resolve_right (fun h => sub ha ((root a).mpr h))
  have diff : A ≠ C := by
    intro eq
    apply ne
    refine Set.Subset.antisymm sub ?_
    intro i hi
    have ic := i.property.resolve_right (fun h => hi ((root i).mpr h))
    obtain ⟨a,ha,e⟩ := eq.symm.subset ic
    exact (show a = i from Subtype.ext e) ▸ ha
  refine inside A inc (non.image _) diff (Subtype.val '' T) ?_ ?_ ?_
  · rwa [Set.ncard_image_of_injective T Subtype.val_injective]
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨t,ht,e⟩
    exact Set.disjoint_left.mp dis hx ((show t = x from Subtype.ext e) ▸ ht)
  · rintro _ ⟨x,hx,rfl⟩ y h
    let b : ↥(C ∪ S) := ⟨y,closed _ (inc ⟨x,hx,rfl⟩) _ h⟩
    exact (stay _ hx b (edges _ _ h)).imp (fun k => ⟨b,k,rfl⟩) (fun k => ⟨b,k,rfl⟩)

lemma size_by_degree [Fintype V] [DecidableRel G.Adj] {B : Set V}
    (non : ∃ x, x ∉ B) (degree : ∀ x ∉ B, 7 ≤ G.degree x) :
    8 ≤ Fintype.card V := by
  obtain ⟨x,hx⟩ := non
  exact lt_of_le_of_lt (degree _ hx) (G.degree_lt_card_verts x)

lemma transfer_degree [Fintype V] [DecidableRel G.Adj] {C S : Set V}
    (deg : ∀ x ∈ C, 7 ≤ G.degree x)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (H : SimpleGraph ↥(C ∪ S)) [DecidableRel H.Adj]
    (edges : ∀ i j : ↥(C ∪ S), G.Adj i.val j.val → H.Adj i j)
    (i : ↥(C ∪ S)) (hi : i.val ∉ S) : 7 ≤ H.degree i := by
  have ic := i.property.resolve_right hi
  apply (deg _ ic).trans
  rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
  let f (y : G.neighborSet i.val) : H.neighborSet i :=
    ⟨⟨y.val,closed _ ic y.val y.property⟩,edges _ _ y.property⟩
  exact Fintype.card_le_of_injective f (fun _ _ h =>
    Subtype.ext (congrArg (fun y : H.neighborSet i => y.val.val) h))

/-! Which models lift across the cut -/

/-- A component on the other side can supply all boundary edges
incident with one terminal. No other missing edges are needed here. -/
lemma lift_star {C S : Set V}
    (other : ∃ w, w ∉ C ∧ w ∉ S)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    [Fintype V] (cut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected)
    {t : ↥(C ∪ S)} (ht : t.val ∈ S) (L : SimpleGraph ↥(C ∪ S))
    (use : ∀ i j : ↥(C ∪ S), L.Adj i j →
      G.Adj i.val j.val ∨ (i = t ∧ j.val ∈ S) ∨ (i.val ∈ S ∧ j = t))
    (minor : HasCompleteMinor L 6) : HasCompleteMinor G 6 := by
  obtain ⟨w,hw,ws⟩ := other
  let k := (G.induce Sᶜ).connectedComponentMk ⟨w,ws⟩
  let Y := Subtype.val '' k.supp
  have wy : w ∈ Y := ⟨⟨w,ws⟩,(k.mem_supp_iff _).mpr rfl,rfl⟩
  have conn : (G.induce Y).Connected := piece_connected G k
  have apart (i : ↥(C ∪ S)) (h : i.val ∈ Y) : False := by
    have ic := i.property.resolve_right (piece_off (i := k) h)
    exact hw (saturate conn h ic (fun x hx y hy e =>
      (closed x hx y e).resolve_right (piece_off (i := k) hy)) wy)
  have full := touches_all G S cut k
  let A (i : ↥(C ∪ S)) : Set V := if i = t then insert i.val Y else {i.val}
  have owns (i : ↥(C ∪ S)) : i.val ∈ A i := by unfold A; split <;> simp
  have atT : Y ⊆ A t := by unfold A; rw [if_pos rfl]; exact Set.subset_insert _ _
  have con (i : ↥(C ∪ S)) : (G.induce (A i)).Connected := by
    unfold A
    by_cases e : i = t
    · rw [e,if_pos rfl]
      exact attach_connected conn (full _ ht)
    rw [if_neg e]
    exact singleton_connected _ _
  have form (i : ↥(C ∪ S)) {x : V} (h : x ∈ A i) : x = i.val ∨ i = t ∧ x ∈ Y := by
    unfold A at h
    split at h
    · exact h.imp_right (fun h => ⟨by assumption,h⟩)
    · exact Or.inl h
  refine lift_model A con ?_ ?_ minor
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases form i hx with rfl|⟨e,h⟩
    · rcases form j hy with he|⟨_,h'⟩
      · exact ne (Subtype.ext he)
      · exact apart _ h'
    · rcases form j hy with rfl|⟨e',_⟩
      · exact apart _ h
      · exact ne (e.trans e'.symm)
  · intro i j h
    rcases use i j h with e|⟨rfl,hj⟩|⟨hi,rfl⟩
    · exact ⟨_,owns _,_,owns _,e⟩
    · obtain ⟨x,hx,h'⟩ := full _ hj
      exact ⟨_,atT hx,_,owns _,h'.symm⟩
    · obtain ⟨x,hx,h'⟩ := full _ hi
      exact ⟨_,owns _,_,atT hx,h'⟩

/-- A minimum clean side gives a strictly smaller 5-connected graph
with a boundary clique of order four. It contains a K6 minor, but
every such model requires more boundary edges than a star. -/
lemma complete_end [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    {C S : Set V} (off : Disjoint C S)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y ∈ S)
    (sees : ∀ s ∈ S, ∃ x ∈ C, G.Adj s x)
    (inside : (∀ X ⊆ C, X.Nonempty → X ≠ C → ∀ T : Set V, T.ncard ≤ 4 → Disjoint X T →
        (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ T) → False))
    (cut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected)
    (sz : S.ncard = 4) (non : C.Nonempty) (clean : Disjoint C R)
    (other : ∃ w, w ∉ C ∧ w ∉ S) :
    ∃ (H : SimpleGraph ↥(C ∪ S)) (B : Set ↥(C ∪ S)),
      (∀ i, i ∈ B ↔ i.val ∈ S) ∧
      (∀ i j, H.Adj i j ↔ G.Adj i.val j.val ∨ (i ∈ B ∧ j ∈ B ∧ i ≠ j)) ∧
      B.ncard = 4 ∧ H.IsClique B ∧ 8 ≤ Fintype.card ↥(C ∪ S) ∧
      (∀ i ∉ B, 7 ≤ H.degree i) ∧
      (∀ T : Set ↥(C ∪ S), T.ncard < 5 → (H.induce Tᶜ).Connected) ∧
      HasCompleteMinor H 6 ∧
      (∀ t ∈ B, ∀ L : SimpleGraph ↥(C ∪ S),
      (∀ i j, L.Adj i j → H.Adj i j) →
      (∀ i ∈ B, ∀ j ∈ B, L.Adj i j → i = t ∨ j = t) → ¬ HasCompleteMinor L 6) := by
  let U := C ∪ S
  let B := {i : U | i.val ∈ S}
  let H : SimpleGraph U :=
    { Adj := fun i j => G.Adj i.val j.val ∨ i ∈ B ∧ j ∈ B ∧ i ≠ j
      symm := by
        constructor
        rintro i j (h|⟨hi,hj,ne⟩)
        · exact Or.inl h.symm
        · exact Or.inr ⟨hj,hi,ne.symm⟩
      loopless := by
        constructor
        rintro i (h|⟨_,_,ne⟩)
        · exact h.ne rfl
        · exact ne rfl }
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  have edge (i j : U) (h : G.Adj i.val j.val) : H.Adj i j := Or.inl h
  have cnt : B.ncard = 4 := by
    have eq : Subtype.val '' B = S :=
      Set.Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx)
        (fun x hx => ⟨⟨x,Or.inr hx⟩,hx,rfl⟩)
    rw [← Set.ncard_image_of_injective B Subtype.val_injective,eq,sz]
  have cl : H.IsClique B := fun _ hi _ hj ne => Or.inr ⟨hi,hj,ne⟩
  have dc : ∀ x ∈ C, 7 ≤ G.degree x := fun _ h => degree _ (Set.disjoint_left.mp clean h)
  have dh : ∀ i ∉ B, 7 ≤ H.degree i := transfer_degree dc closed H edge
  obtain ⟨x,hx⟩ := non
  have w : ∃ i, i ∉ B := ⟨⟨x,Or.inl hx⟩,Set.disjoint_left.mp off hx⟩
  have big := size_by_degree w dh
  obtain ⟨y,yc,ys⟩ := other
  have lt : Fintype.card U < Fintype.card V :=
    Fintype.card_subtype_lt (x := y) (fun h => h.elim yc ys)
  refine ⟨H,B,fun _ => Iff.rfl,fun _ _ => Iff.rfl,cnt,cl,big,dh,
    transfer_end off closed sees inside H edge B (fun _ => Iff.rfl) cl big,
    small _ H B lt cnt.le cl w dh,?_⟩
  intro t ht L le star minor
  refine bad (lift_star ⟨y,yc,ys⟩ closed cut (t := t) ht L ?_ minor)
  intro i j h
  rcases le _ _ h with adj|⟨hi,hj,_⟩
  · exact Or.inl adj
  exact Or.inr ((star i hi j hj h).imp (fun e => ⟨e,hj⟩) (fun e => ⟨hi,e⟩))

/-- If two terminals each have six interior neighbors then a star
suffices. Its center and the remaining exceptional terminal form
the new, smaller boundary clique. -/
lemma few_rich [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] {B : Set V}
    (size : B.ncard = 4) (cl : H.IsClique B) (deg : ∀ i ∉ B, 7 ≤ H.degree i)
    (small : ∀ (L : SimpleGraph V) [DecidableRel L.Adj] (D : Set V),
      D.ncard ≤ 4 → L.IsClique D → (∃ x, x ∉ D) → (∀ i ∉ D, 7 ≤ L.degree i) →
        HasCompleteMinor L 6)
    (noStar : (∀ t ∈ B, ∀ L : SimpleGraph V,
      (∀ i j, L.Adj i j → H.Adj i j) →
      (∀ i ∈ B, ∀ j ∈ B, L.Adj i j → i = t ∨ j = t) → ¬ HasCompleteMinor L 6)) :
    {i ∈ B | 6 ≤ (H.neighborSet i \ B).ncard}.ncard ≤ 1 := by
  by_contra! h
  obtain ⟨x,⟨xb,hx⟩,y,⟨yb,hy⟩,ne⟩ := Set.one_lt_ncard_iff_nontrivial.mp h
  let D := B \ {x,y}
  have two : D.ncard = 2 := by
    have sub : ({x,y} : Set V) ⊆ B := Set.insert_subset xb (Set.singleton_subset_iff.mpr yb)
    unfold D
    rw [Set.ncard_sdiff sub,size,Set.ncard_pair ne]
  obtain ⟨t,r,tr,eq⟩ := Set.ncard_eq_two.mp two
  have td : t ∈ D := by rw [eq]; exact Or.inl rfl
  have tb := td.1
  let L : SimpleGraph V :=
    { Adj := fun i j => H.Adj i j ∧ (i ∈ B → j ∈ B → i = t ∨ j = t)
      symm := by
        constructor
        rintro i j ⟨e,p⟩
        exact ⟨e.symm,fun h k => (p k h).symm⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have clique : L.IsClique D := by
    intro i hi j hj ne'
    refine ⟨cl hi.1 hj.1 ne',fun _ _ => ?_⟩
    rw [eq] at hi hj
    rcases hi with h|h
    · exact Or.inl h
    rcases hj with k|k
    · exact Or.inr k
    exact (ne' ((show i = r from h).trans (show j = r from k).symm)).elim
  apply noStar t tb L (fun _ _ h => h.1) (fun _ a _ b h => h.2 a b)
  apply small L D (by omega) clique ⟨x,fun h => h.2 (Or.inl rfl)⟩
  intro i out
  rw [← card_neighbors]
  by_cases ib : i ∈ B
  · have rich : 6 ≤ (H.neighborSet i \ B).ncard := by
      have e : i ∈ ({x,y} : Set V) := Classical.byContradiction (fun hn => out ⟨ib,hn⟩)
      rcases e with h|h
      · exact h.symm ▸ hx
      · exact (show i = y from h).symm ▸ hy
    have add : insert t (H.neighborSet i \ B) ⊆ L.neighborSet i := by
      rintro v (rfl|⟨h,k⟩)
      · exact ⟨cl ib tb (fun e => out (e.symm ▸ td)),fun _ _ => Or.inr rfl⟩
      · exact ⟨h,fun _ hv => (k hv).elim⟩
    have le := Set.ncard_le_ncard add
    rw [Set.ncard_insert_of_notMem (fun h => h.2 tb)] at le
    omega
  · have le : H.neighborSet i ⊆ L.neighborSet i := fun _ h => ⟨h,fun a => (ib a).elim⟩
    have ht := deg i ib
    rw [← card_neighbors] at ht
    exact ht.trans (Set.ncard_le_ncard le)

/-! The small-order cases -/

lemma patch_six [Fintype V] {S Q : Set V} (size : S.ncard = 6) (cl : G.IsClique Q)
    (enough : (S \ Q).ncard ≤ Sᶜ.ncard)
    (full : ∀ i ∈ S \ Q, ∀ j ∈ S, ¬ G.Adj i j → ∀ w ∉ S, G.Adj j w) :
    HasCompleteMinor G 6 := by
  have le : Fintype.card ↥(S \ Q) ≤ Fintype.card ↥(Sᶜ) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
    exact enough
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let C (i : ↥(S \ Q)) := ({(f i).val} : Set V)
  have outside (i) : Disjoint S (C i) := by
    apply Set.disjoint_left.mpr
    rintro w hw (e : w = (f i).val)
    exact (f i).property (e ▸ hw)
  have dis : Pairwise fun i j => Disjoint (C i) (C j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro w h k
    exact ne (f.injective (Subtype.ext ((show w = (f i).val from h).symm.trans k)))
  obtain ⟨A,_,con,apart,edge⟩ := place_pieces S S Q cl C outside
    (fun i => singleton_connected _ _) dis (fun i j hj h =>
      ⟨_,rfl,full i.val i.property j hj h (f i).val (f i).property⟩)
  have card : Fintype.card S = 6 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
  let k := (Fintype.equivFinOfCardEq card).symm
  exact ⟨fun i => A (k i),fun i => con _,
    fun i j ne => apart (k.injective.ne ne),
    fun i j ne => edge _ _ (k i).property (k j).property (k.injective.ne ne)⟩

lemma few_missing [Fintype V] [DecidableRel G.Adj] {v : V} (deg : 7 ≤ G.degree v) :
    (insert v (G.neighborSet v))ᶜ.ncard ≤ Fintype.card V - 8 := by
  have h : v ∉ G.neighborSet v := fun e => (show G.Adj v v from e).ne rfl
  rw [Set.ncard_compl,Set.ncard_insert_of_notMem h,card_neighbors,Nat.card_eq_fintype_card]
  omega

/-- For five vertices each missing at most one other neighbor,
any maximal clique contains at least three vertices. -/
lemma almost_clique [Fintype V] [DecidableRel G.Adj] (nine : Fintype.card V = 9)
    {C : Set V} (size : C.ncard = 5) (deg : ∀ i ∈ C, 7 ≤ G.degree i) :
    ∃ Q ⊆ C, G.IsClique Q ∧ 3 ≤ Q.ncard ∧
      (∀ i ∈ C \ Q, ∃ q ∈ Q, ¬ G.Adj i q) := by
  let F := {Q : Set V | Q ⊆ C ∧ G.IsClique Q}
  obtain ⟨Q,⟨sub,cl⟩,mx⟩ := (Set.toFinite F).exists_maximal
    ⟨∅,Set.empty_subset _,isClique_empty⟩
  have gap (i : V) (h : i ∈ C \ Q) : ∃ q ∈ Q, ¬ G.Adj i q := by
    by_contra! all
    have ok : insert i Q ∈ F :=
      ⟨Set.insert_subset h.1 sub,cl.insert (fun b hb _ => all b hb)⟩
    exact h.2 (mx ok (Set.subset_insert _ _) (Set.mem_insert _ _))
  refine ⟨Q,sub,cl,?_,gap⟩
  choose f hq hf using fun i : ↥(C \ Q) => gap i.val i.property
  let g (i : ↥(C \ Q)) : Q := ⟨f i,hq i⟩
  have miss (i : ↥(C \ Q)) : i.val ∈ (insert (f i) (G.neighborSet (f i)))ᶜ := by
    rintro (h|h)
    · exact i.property.2 (h.symm ▸ hq i)
    exact hf i (show G.Adj (f i) i.val from h).symm
  have inj : Function.Injective g := by
    intro i j h
    have e : f j = f i := congrArg Subtype.val h.symm
    have le := few_missing (deg _ (sub (hq i)))
    rw [nine] at le
    have m := miss j
    rw [e] at m
    exact Subtype.ext ((Set.ncard_le_one_iff_subsingleton.mp le) (miss i) m)
  have le := Fintype.card_le_of_injective g inj
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,
    Nat.card_coe_set_eq,Set.ncard_sdiff sub,size] at le
  omega

/-- Four exceptional vertices with a spanning star suffice at orders
eight and nine. At order nine use the five other vertices and the
star center as labels. The three remaining vertices supply all gaps. -/
lemma small_star [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {B : Set V}
    (size : B.ncard = 4) (deg : ∀ i ∉ B, 7 ≤ G.degree i)
    {t : V} (tb : t ∈ B) (star : ∀ i ∈ B, t ≠ i → G.Adj t i)
    (big : 8 ≤ Fintype.card V) (le : Fintype.card V < 10) :
    HasCompleteMinor G 6 := by
  let C := Bᶜ
  have count : C.ncard = Fintype.card V - 4 := by
    rw [Set.ncard_compl,size,Nat.card_eq_fintype_card]
  have tc : t ∉ C := fun h => h tb
  by_cases eight : Fintype.card V = 8
  · have all (i : V) (hi : i ∈ C) (j : V) (ne : i ≠ j) : G.Adj i j := by
      have zero := few_missing (deg i hi)
      rw [eight] at zero
      by_contra h
      have pos : (insert i (G.neighborSet i))ᶜ.Nonempty :=
        ⟨j,fun hj => hj.elim ne.symm h⟩
      have p := (Set.ncard_pos).mpr pos
      omega
    obtain ⟨r,rb,rt⟩ := (Set.one_lt_ncard_iff_nontrivial.mp
      (show 1 < B.ncard by omega)).exists_ne t
    let S := insert t (insert r C)
    have sz : S.ncard = 6 := by
      have a : t ∉ insert r C := fun h => h.elim rt.symm tc
      have b : r ∉ C := fun h => h rb
      unfold S
      rw [Set.ncard_insert_of_notMem a,Set.ncard_insert_of_notMem b,count,eight]
    have cl : G.IsClique S := by
      have cli : G.IsClique C := fun i hi j _ h => all _ hi _ h
      have cr : G.IsClique (insert r C) := cli.insert (fun _ hi h => (all _ hi _ h.symm).symm)
      apply cr.insert
      rintro i (rfl|hi) h
      · exact star _ rb h
      · exact (all _ hi _ h.symm).symm
    apply patch_six sz cl
    · simp
    · exact fun _ h => (h.2 h.1).elim
  have nine : Fintype.card V = 9 := by omega
  obtain ⟨Q,sub,cl,qsize,gap⟩ :=
    almost_clique nine (show C.ncard = 5 by omega) deg
  let S := insert t C
  have sz : S.ncard = 6 := by
    unfold S
    rw [Set.ncard_insert_of_notMem tc,count,nine]
  have spare : (S \ Q).ncard ≤ Sᶜ.ncard := by
    rw [Set.ncard_sdiff (sub.trans (Set.subset_insert t C)),Set.ncard_compl,sz,
      Nat.card_eq_fintype_card,nine]
    omega
  apply patch_six sz cl spare
  intro i hi j hj miss w nw
  rcases hj with e|jc
  · subst j
    have wb : w ∈ B := Classical.byContradiction (fun h => nw (Or.inr h))
    exact star _ wb (fun h => nw (Or.inl h.symm))
  obtain ⟨z,zs,zj,missing⟩ : ∃ z ∈ S, z ≠ j ∧ ¬ G.Adj j z := by
    by_cases ne : i = j
    · subst i
      obtain ⟨q,qq,h⟩ := gap j ⟨jc,hi.2⟩
      exact ⟨q,Or.inr (sub qq),fun e => hi.2 (e ▸ qq),h⟩
    exact ⟨i,hi.1,ne,fun h => miss h.symm⟩
  have atmost := few_missing (deg j jc)
  rw [nine] at atmost
  by_contra h
  have wz : w = z := (Set.ncard_le_one_iff_subsingleton.mp atmost)
    (show w ∉ insert j (G.neighborSet j) from fun e =>
      e.elim (fun eq => nw (eq.symm ▸ (show j ∈ S from Or.inr jc))) h)
    (fun e => e.elim zj missing)
  exact nw (wz.symm ▸ zs)

lemma large_whole [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Set V)
    (sz : R.ncard ≤ 4) (cl : G.IsClique R) (big : 8 ≤ Fintype.card V)
    (dc : ∀ v ∉ R, 7 ≤ G.degree v)
    (conn : ∀ S : Set V, S.ncard < 4 → (G.induce Sᶜ).Connected)
    (bad : ¬ HasCompleteMinor G 6) :
    10 ≤ Fintype.card V := by
  have ge (v : V) : 4 ≤ G.degree v := by
    by_contra! h
    rw [← card_neighbors] at h
    have diff : 4 < ({v} : Set V)ᶜ.ncard := by
      rw [Set.ncard_compl,Set.ncard_singleton,Nat.card_eq_fintype_card]
      omega
    apply fragment_cut (G := G) (Set.singleton_nonempty v) _ (outside_vertex diff h.le) _
      (conn _ h)
    · exact Set.disjoint_left.mpr (by
        rintro x (rfl : x = v) e
        exact (show G.Adj x x from e).ne rfl)
    · rintro x (rfl : x = v) y e
      exact Or.inr e
  obtain ⟨t,inc,bound⟩ : ∃ t : V, R ⊆ insert t (G.neighborSet t) ∧
      (insert t R).ncard ≤ 4 := by
    rcases R.eq_empty_or_nonempty with eq|⟨t,ht⟩
    · have pos : 0 < Fintype.card V := by omega
      obtain ⟨t⟩ := Fintype.card_pos_iff.mp pos
      refine ⟨t,by rw [eq]; exact Set.empty_subset _,?_⟩
      have le := Set.ncard_insert_le t R
      rw [eq,Set.ncard_empty] at le
      rw [eq]
      omega
    · refine ⟨t,?_,by rwa [Set.insert_eq_of_mem ht]⟩
      intro i hi
      by_cases h : i = t
      · exact Or.inl h
      exact Or.inr (cl ht hi (Ne.symm h))
  have le : 4 ≤ (insert t (G.neighborSet t)).ncard :=
    (ge t).trans (by rw [← card_neighbors]; exact Set.ncard_le_ncard (Set.subset_insert _ _))
  obtain ⟨B,low,high,size⟩ := Set.exists_subsuperset_card_eq
    (Set.insert_subset (Set.mem_insert _ _) inc) bound le
  by_contra! lt
  refine bad (small_star G size (fun _ h => dc _ (fun k => h (low (Or.inr k))))
    (low (Or.inl rfl)) ?_ big lt)
  intro i hi ne
  exact (high hi).resolve_left ne.symm

lemma large_end [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] {B : Set V}
    (size : B.ncard = 4) (cl : H.IsClique B) (deg : ∀ i ∉ B, 7 ≤ H.degree i)
    (big : 8 ≤ Fintype.card V) (noStar : (∀ t ∈ B, ∀ L : SimpleGraph V,
      (∀ i j, L.Adj i j → H.Adj i j) →
      (∀ i ∈ B, ∀ j ∈ B, L.Adj i j → i = t ∨ j = t) → ¬ HasCompleteMinor L 6)) :
    10 ≤ Fintype.card V := by
  obtain ⟨t,tb⟩ := (Set.ncard_pos (s := B)).mp (by omega)
  let L : SimpleGraph V :=
    { Adj := fun i j => H.Adj i j ∧ (i ∈ B → j ∈ B → i = t ∨ j = t)
      symm := by
        constructor
        rintro i j ⟨e,p⟩
        exact ⟨e.symm,fun h k => (p k h).symm⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  by_contra! lt
  apply noStar t tb L (fun _ _ h => h.1) (fun _ a _ b h => h.2 a b)
  refine small_star L size ?_ tb (fun _ h n => ⟨cl tb h n,fun _ _ => Or.inl rfl⟩) big lt
  intro i hi
  have le : H.neighborSet i ⊆ L.neighborSet i := fun _ h => ⟨h,fun a => (hi a).elim⟩
  rw [← card_neighbors]
  apply le_trans _ (Set.ncard_le_ncard le)
  rw [card_neighbors]
  exact deg i hi

/-! Thinning and final induction -/

/-- Thin the graph on the same vertex set first. If one endpoint of
an edge has degree at least eight, deleting the edge can fail only
when the other endpoint has degree exactly seven. -/
lemma thin_core [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (X : Set V)
    (size : X.ncard ≤ 4) (cl : G.IsClique X) (non : ∃ v, v ∉ X)
    (deg : ∀ v ∉ X, 7 ≤ G.degree v) :
    ∃ (H : SimpleGraph V) (R : Set V), H ≤ G ∧ R.ncard ≤ 4 ∧ H.IsClique R ∧
      (∀ v, v ∈ R ↔ H.degree v < 7) ∧ (∀ v ∉ R, 7 ≤ H.degree v) ∧
      (∃ v, v ∉ R) ∧ (∀ x y, H.Adj x y → 8 ≤ H.degree x → H.degree y = 7) := by
  let F := {H : SimpleGraph V | H ≤ G ∧
    ∃ Y : Set V, Y.ncard ≤ 4 ∧ H.IsClique Y ∧ (∃ v, v ∉ Y) ∧
      ∀ v ∉ Y, 7 ≤ (H.neighborSet v).ncard}
  have good : G ∈ F := ⟨le_rfl,X,size,cl,non,fun i h => by rw [card_neighbors]; exact deg i h⟩
  obtain ⟨H,⟨sub,Y,ys,yc,⟨w,wy⟩,yd⟩,mn⟩ := (Set.toFinite F).exists_minimal ⟨G,good⟩
  let R := {v | H.degree v < 7}
  have inc : R ⊆ Y := by
    intro v hv
    by_contra h
    have ge := yd v h
    rw [card_neighbors] at ge
    exact ge.not_gt hv
  have rs := (Set.ncard_le_ncard inc).trans ys
  have rc : H.IsClique R := fun _ h _ k => yc (inc h) (inc k)
  have wr : w ∉ R := fun h => wy (inc h)
  refine ⟨H,R,sub,rs,rc,fun _ => Iff.rfl,fun _ h => le_of_not_gt h,⟨w,wr⟩,?_⟩
  intro x y xy high
  by_contra ne
  let L := H.deleteEdges {s(x,y)}
  have xr : x ∉ R := fun h => (show H.degree x < 7 from h).not_ge (by omega)
  have keep {a b : V} (ab : H.Adj a b) (p : a = x → b ≠ y) (q : a = y → b ≠ x) :
      L.Adj a b := by
    apply deleteEdges_adj.mpr
    refine ⟨ab,?_⟩
    intro h
    exact (Sym2.eq_iff.mp (show s(a,b) = s(x,y) from h)).elim
      (fun e => p e.1 e.2) (fun e => q e.1 e.2)
  have newcl : L.IsClique R := by
    intro a ha b hb n
    exact keep (rc ha hb n) (fun e => (xr (e ▸ ha)).elim)
      (fun _ e => xr (e ▸ hb))
  have count (a b : V) (ge : 8 ≤ H.degree a)
      (h : ∀ c, H.Adj a c → c ≠ b → L.Adj a c) : 7 ≤ (L.neighborSet a).ncard := by
    have hp : H.neighborSet a ⊆ insert b (L.neighborSet a) :=
      fun c hc => or_iff_not_imp_left.mpr (h c hc)
    have le := (Set.ncard_le_ncard hp).trans (Set.ncard_insert_le _ _)
    rw [card_neighbors] at le
    omega
  have ok : L ∈ F := by
    refine ⟨(deleteEdges_le _).trans sub,R,rs,newcl,⟨w,wr⟩,?_⟩
    intro v vr
    have ge : 7 ≤ H.degree v := le_of_not_gt vr
    by_cases vx : v = x
    · subst v
      exact count _ y high (fun _ e n => keep e (fun _ => n) (fun h => (xy.ne h).elim))
    by_cases vy : v = y
    · subst v
      exact count y x (by omega) (fun _ e n => keep e (fun h => (vx h).elim) (fun _ => n))
    have inc' : H.neighborSet v ⊆ L.neighborSet v :=
      fun _ h => keep h (fun e => (vx e).elim) (fun e => (vy e).elim)
    rw [← card_neighbors] at ge
    exact ge.trans (Set.ncard_le_ncard inc')
  have gone : L.Adj x y := mn ok (deleteEdges_le _) xy
  exact (deleteEdges_adj.mp gone).2 rfl

lemma lift_subgraph {G L : SimpleGraph V} (sub : L ≤ G) (h : HasCompleteMinor L 6) :
    HasCompleteMinor G 6 := by
  refine lift_model (fun i : V => {i}) (singleton_connected G) ?_
    (fun _ _ e => ⟨_,rfl,_,rfl,sub e⟩) h
  intro i j ne
  exact Set.disjoint_left.mpr (fun x a b => ne ((show x = i from a).symm.trans b))

/-- Any five-clique with no separating four-subclique gives a K6
minor. Use a single component off the clique as the sixth branch. -/
lemma fifth_clique [Fintype V] (big : 8 ≤ Fintype.card V) (K : Set V)
    (size : K.ncard = 5) (cl : G.IsClique K)
    (all : ∀ T ⊆ K, T.ncard = 4 → (G.induce Tᶜ).Connected) : HasCompleteMinor G 6 := by
  obtain ⟨x,hx⟩ : ∃ x, x ∉ K := by
    by_contra! h
    rw [Set.eq_univ_of_forall h,Set.ncard_univ,Nat.card_eq_fintype_card] at size
    omega
  obtain ⟨D,sub,xd,conn,stay⟩ := block G (show x ∈ Kᶜ from hx)
  have see (v : K) : ∃ a ∈ D, G.Adj a v.val := by
    let T := K \ {v.val}
    have sz : T.ncard = 4 := by
      rw [Set.ncard_sdiff_singleton_of_mem v.property,size]
    obtain ⟨a,_,ha,b,hb,bn,ab⟩ :=
      frontier (all T Set.sdiff_subset sz) (show x ∉ T from fun h => hx h.1) xd
        (show v.val ∉ T from fun h => h.2 rfl)
        (show v.val ∉ D from fun h => sub h v.property)
    have bk : b ∈ K := Classical.byContradiction (fun h => bn (stay _ ha _ h ab))
    have eq : b = v.val := Classical.byContradiction (fun h => hb ⟨bk,h⟩)
    exact ⟨a,ha,eq ▸ ab⟩
  let A : Option K → Set V
    | none => D
    | some v => {v.val}
  have con (i : Option K) : (G.induce (A i)).Connected := by
    cases i with
    | none => exact conn
    | some v => exact singleton_connected G v.val
  have dis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro a hi hj
    cases i <;> cases j
    · exact ne rfl
    · rename_i j
      exact sub hi ((show a = j.val from hj).symm ▸ j.property)
    · rename_i i
      exact sub hj ((show a = i.val from hi).symm ▸ i.property)
    · rename_i i j
      exact ne (congrArg some (Subtype.ext ((show a = i.val from hi).symm.trans hj)))
  have edge (i j : Option K) (ne : i ≠ j) : ∃ a ∈ A i, ∃ b ∈ A j, G.Adj a b := by
    cases i <;> cases j
    · exact (ne rfl).elim
    · rename_i j
      obtain ⟨a,ha,h⟩ := see j
      exact ⟨a,ha,j.val,rfl,h⟩
    · rename_i i
      obtain ⟨a,ha,h⟩ := see i
      exact ⟨i.val,rfl,a,ha,h.symm⟩
    · rename_i i j
      exact ⟨i.val,rfl,j.val,rfl,cl i.property j.property
        (fun h => ne (congrArg some (Subtype.ext h)))⟩
  have card : Fintype.card (Option K) = 6 := by
    rw [Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
  let f := (Fintype.equivFinOfCardEq card).symm
  exact ⟨fun i => A (f i),fun _ => con _,fun _ _ ne => dis (f.injective.ne ne),
    fun _ _ ne => edge _ _ (f.injective.ne ne)⟩

lemma finish_rooted (five : H1) (extend : H2)
    [Fintype V] [DecidableRel G.Adj] {R : Set V}
    (degree : ∀ v ∉ R, 7 ≤ G.degree v) (bad : ¬ HasCompleteMinor G 6)
    (small : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (B : Set W), Fintype.card W < Fintype.card V → B.ncard ≤ 4 → H.IsClique B →
      (∃ w, w ∉ B) → (∀ w ∉ B, 7 ≤ H.degree w) → HasCompleteMinor H 6)
    (sz : R.ncard ≤ 4) (cl : G.IsClique R) (big : 8 ≤ Fintype.card V)
    (low : ∀ v, v ∈ R ↔ G.degree v < 7)
    (thin : ∀ x y, G.Adj x y → 8 ≤ G.degree x → G.degree y = 7) : False := by
  have conn := four_connected degree bad small cl big
  have edges := edge_obstruction degree bad small big
  have free : ∀ K : Set V, K.ncard = 5 → ¬ G.IsClique K := by
    intro K hK clique
    apply bad
    apply fifth_clique big K hK clique
    intro T sub ht
    by_contra sep
    have tc : G.IsClique T := fun _ h _ k => clique (sub h) (sub k)
    have le := (four_cut degree bad small cl big ht sep).2 T Set.Subset.rfl tc
    omega
  by_cases higher : ∀ T : Set V, T.ncard < 5 → (G.induce Tᶜ).Connected
  · exact bad (five V G R sz cl low thin free (large_whole G R sz cl big degree conn bad) higher edges)
  push Not at higher
  obtain ⟨T,lt,sep⟩ := higher
  have size : T.ncard = 4 := by
    have ge : ¬ T.ncard < 4 := fun h => sep (conn _ h)
    omega
  obtain ⟨C,S,non,clean,off,cnt,other,cc,closed,sees,inside⟩ :=
    end_piece cl conn (spare big T (by omega)) size sep
  have cut : ∀ T : Set V, T.ncard < S.ncard → (G.induce Tᶜ).Connected := by
    rw [cnt]
    exact conn
  obtain ⟨two,tri⟩ := four_cut degree bad small cl big cnt (fragment_cut non off other closed)
  obtain ⟨H,B,roots,adj,b4,bcl,large,dh,hcon,minor,rigid⟩ :=
    complete_end degree bad small off closed sees inside cut cnt non clean other
  have smaller : Fintype.card ↥(C ∪ S) < Fintype.card V := by
    obtain ⟨w,h,k⟩ := other
    exact Fintype.card_subtype_lt (x := w) (fun e => e.elim h k)
  have sparse := few_rich H b4 bcl dh (fun L _ D => small _ L D smaller) rigid
  have ten := large_end H b4 bcl dh large rigid
  exact bad (extend V G R sz cl low thin free conn edges S C cnt two tri clean off cc other closed sees
    H B roots adj ten hcon sparse minor rigid)

lemma anchored (five : H1) (extend : H2) (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (X : Set V), Fintype.card V = n → X.ncard ≤ 4 → G.IsClique X →
      (∃ v, v ∉ X) → (∀ v ∉ X, 7 ≤ G.degree v) → HasCompleteMinor G 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G _ X eq size cl non deg
    obtain ⟨L,R,sub,sz,roots,low,degree,other,thin⟩ := thin_core G X size cl non deg
    apply lift_subgraph sub
    by_contra bad
    refine finish_rooted five extend degree bad ?_ sz roots (size_by_degree other degree) low thin
    intro W _ H _ B lt
    exact ih (Fintype.card W) (by omega) W H B rfl

theorem main : H1 → H2 → OMA.R_opg_forcing_a_k_6_minor_R1.H1 := by
  intro five extend V _ ne G _ degree
  obtain ⟨v⟩ := ne
  exact anchored five extend _ V G ∅ rfl (by simp) isClique_empty ⟨v,by simp⟩
    (fun i _ => degree i)

end OMA.R_opg_forcing_a_k_6_minor_R1_H1_R2
