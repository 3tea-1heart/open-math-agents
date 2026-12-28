import OMAReductions.R_opg_seagull_problem_R1_H2_R1

/-!
# Edge deletion and forced singletons in odd order

A model in an induced subgraph can be lifted without changing its branch
sets. In a least counterexample, deleting two adjacent vertices therefore
gives a model one branch short of the target. The deleted edge must miss
an entire branch. When it misses only one vertex in the graph, this forces
a particular singleton in every such model.
-/

namespace OMA.R_opg_seagull_problem_R1_H2_R1_H1_R1

open SimpleGraph OMA.S_opg_seagull_problem
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private def Model (G : SimpleGraph V) (B : Fin k → Set V) : Prop :=
  (∀ i, (B i).Nonempty) ∧
  (∀ i, (G.induce (B i)).Connected) ∧
  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

private theorem inherit_indep (h : G.IndepSetFree 3) (S : Set V) :
    (G.induce S).IndepSetFree 3 := by
  intro T ht
  obtain ⟨hi,hc⟩ := ((G.induce S).isNIndepSet_iff 3 T).mp ht
  apply h (T.image Subtype.val)
  rw [G.isNIndepSet_iff, Finset.card_image_of_injective _ Subtype.val_injective, hc]
  refine ⟨?_, rfl⟩
  intro x hx y hy hxy hadj
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  exact hi hu hv (fun e => hxy (congrArg Subtype.val e)) hadj

private theorem lift_model (S : Set V) (h : HasCompleteMinor (G.induce S) k) :
    ∃ B : Fin k → Set V, Model G B ∧ ∀ i, B i ⊆ S := by
  obtain ⟨A, ha, hc, hd, he⟩ := h
  let B : Fin k → Set V := fun i => Subtype.val '' A i
  have ne (i) : (B i).Nonempty := (ha i).image _
  refine ⟨B, ⟨ne, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    let f : (G.induce S).induce (A i) →g G.induce (B i) :=
      ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun {_ _} e => e⟩
    refine { preconnected := ?_, nonempty := (ne i).to_subtype }
    rintro ⟨_,x,hx,rfl⟩ ⟨_,y,hy,rfl⟩
    exact ((hc i).preconnected ⟨x,hx⟩ ⟨y,hy⟩).map f
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact Set.disjoint_left.mp (hd i j hij) hx ((Subtype.ext eq : y = x) ▸ hy)
  · intro i j hij
    obtain ⟨x,hx,y,hy,hxy⟩ := he i j hij
    exact ⟨x.val,⟨x,hx,rfl⟩,y.val,⟨y,hy,rfl⟩,hxy⟩
  · rintro i _ ⟨x,_,rfl⟩
    exact x.property

private theorem pair_connected {u v : V} (e : G.Adj u v) :
    (G.induce ({u,v} : Set V)).Connected := by
  let T : Set V := {u,v}
  let a : T := ⟨u, by simp [T]⟩
  let b : T := ⟨v, by simp [T]⟩
  have ab : (G.induce T).Adj a b := e
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨a, ?_⟩
  intro x
  rcases (show x.val = u ∨ x.val = v from x.property) with h | h
  · rw [show x = a from Subtype.ext h]
  · rw [show x = b from Subtype.ext h]
    exact ab.reachable

private theorem append_edge {B : Fin k → Set V} (hb : Model G B)
    {u v : V} (e : G.Adj u v) (avoid : ∀ i, u ∉ B i ∧ v ∉ B i)
    (touch : ∀ i, ∃ w ∈ B i, G.Adj u w ∨ G.Adj v w) :
    ∃ C : Fin (k+1) → Set V, Model G C ∧ ∀ j, C j = {u,v} ∨ ∃ i, C j = B i := by
  let A : Option (Fin k) → Set V := fun o => o.elim {u,v} B
  have ne : ∀ j, (A j).Nonempty := by
    rintro (_ | j)
    · exact ⟨u, Set.mem_insert _ _⟩
    · exact hb.1 j
  have conn : ∀ j, (G.induce (A j)).Connected := by
    rintro (_ | j)
    · exact pair_connected e
    · exact hb.2.1 j
  have sep (i) : Disjoint (A none) (A (some i)) := by
    change Disjoint ({u,v} : Set V) (B i)
    simp [Set.disjoint_left, (avoid i).1, (avoid i).2]
  have dj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact sep j
    · exact (sep i).symm
    · exact hb.2.2.1 i j (fun eq => h (congrArg some eq))
  have link (i) : ∃ x ∈ A none, ∃ y ∈ A (some i), G.Adj x y := by
    obtain ⟨w,hw,hu | hv⟩ := touch i
    · exact ⟨u, Set.mem_insert _ _, w, hw, hu⟩
    · exact ⟨v, by simp [A], w, hw, hv⟩
  have adj : ∀ i j, i ≠ j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact link j
    · obtain ⟨x,hx,y,hy,he⟩ := link i
      exact ⟨y,hy,x,hx,he.symm⟩
    · exact hb.2.2.2 i j (fun eq => h (congrArg some eq))
  let f := (Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin k)) = k+1 by simp)).symm
  refine ⟨fun j => A (f j), ⟨fun j => ne _, fun j => conn _,
    fun i j h => dj _ _ (f.injective.ne h), fun i j h => adj _ _ (f.injective.ne h)⟩, ?_⟩
  intro j
  dsimp only
  cases f j with
  | none => exact .inl rfl
  | some i => exact .inr ⟨i,rfl⟩

private def Miss (G : SimpleGraph V) (u v w : V) : Prop :=
  ¬ G.Adj u w ∧ ¬ G.Adj v w

private def UniqueMiss (G : SimpleGraph V) (u v w : V) : Prop :=
  G.Adj u v ∧ Miss G u v w ∧ ∀ x, Miss G u v x → x = w

private def Away (G : SimpleGraph V) (u v : V) (B : Fin k → Set V) : Prop :=
  Model G B ∧ ∀ i, u ∉ B i ∧ v ∉ B i

private def Forced (G : SimpleGraph V) (k : ℕ) (u v w : V) : Prop :=
  ∀ B : Fin k → Set V, Away G u v B → ∃ i, B i = {w}

private theorem forced_of_failure (bad : ¬ HasCompleteMinor G (k+1))
    {u v w : V} (h : UniqueMiss G u v w) : Forced G k u v w := by
  intro B hb
  by_contra no
  have touch : ∀ i, ∃ x ∈ B i, G.Adj u x ∨ G.Adj v x := by
    intro i
    by_contra! hn
    have only : ∀ x ∈ B i, x = w := fun x hx => h.2.2 x (hn x hx)
    obtain ⟨x,hx⟩ := hb.1.1 i
    apply no
    refine ⟨i, Set.ext fun y => ?_⟩
    rw [Set.mem_singleton_iff]
    exact ⟨only y, fun hy => (hy.trans (only x hx).symm).symm ▸ hx⟩
  obtain ⟨C,hc,_⟩ := append_edge hb.1 h.1 hb.2 touch
  exact bad ⟨C,hc⟩

private theorem avoid_finset [Fintype V] (hind : G.IndepSetFree 3)
    (smaller : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      H.IndepSetFree 3 → HasCompleteMinor H ((Fintype.card W + 1) / 2))
    (T : Finset V) (ht : 0 < T.card) (hk : (Fintype.card V - T.card + 1) / 2 = k) :
    ∃ B : Fin k → Set V, Model G B ∧ ∀ i, ∀ x ∈ B i, x ∉ T := by
  let S : Set V := (↑T : Set V)ᶜ
  have size : Fintype.card S = Fintype.card V - T.card := by
    dsimp [S]
    rw [Fintype.card_compl_set]
    exact congrArg (Fintype.card V - ·) (Fintype.card_coe T)
  have h := smaller S (G.induce S) (by rw [size]; have := Finset.card_le_univ T; omega)
    (inherit_indep hind S)
  rw [size,hk] at h
  obtain ⟨B,hb,hs⟩ := lift_model S h
  exact ⟨B,hb,fun i _ hx => hs i hx⟩

/-- If the second edge only misses the first endpoint, put it back first.
This yields a model avoiding the first edge with no singleton at the third vertex. -/
private theorem no_return {u v w t : V} (h : UniqueMiss G u v w)
    (force : Forced G (k+1) u v w) (rev : UniqueMiss G w t u)
    {B : Fin k → Set V} (hb : Model G B)
    (out : ∀ i, ∀ x ∈ B i, x ∉ ({u,v,w,t} : Finset V)) : False := by
  have ex (i) : u ∉ B i ∧ v ∉ B i ∧ w ∉ B i ∧ t ∉ B i := by
    exact ⟨fun h' => out i _ h' (by simp), fun h' => out i _ h' (by simp),
      fun h' => out i _ h' (by simp), fun h' => out i _ h' (by simp)⟩
  have touch (i) : ∃ x ∈ B i, G.Adj w x ∨ G.Adj t x := by
    obtain ⟨x,hx⟩ := hb.1 i
    refine ⟨x,hx,?_⟩
    by_contra! hn
    exact (ex i).1 (rev.2.2 x hn ▸ hx)
  obtain ⟨C,hc,form⟩ := append_edge hb rev.1 (fun i => (ex i).2.2) touch
  have hu : u ≠ w := fun eq => h.2.1.2 (eq ▸ h.1.symm)
  have hv : v ≠ w := fun eq => h.2.1.1 (eq ▸ h.1)
  have hut : u ≠ t := fun eq => rev.2.1.1 (eq.symm ▸ rev.1)
  have hvt : v ≠ t := fun eq => h.2.1.2 (eq.symm ▸ rev.1.symm)
  have away : Away G u v C := by
    refine ⟨hc, fun j => ?_⟩
    rcases form j with e | ⟨i,e⟩
    · simp [e,hu,hv,hut,hvt]
    · rw [e]
      exact ⟨(ex i).1, (ex i).2.1⟩
  obtain ⟨j,hj⟩ := force C away
  rcases form j with e | ⟨i,e⟩
  · exact rev.1.ne (Set.mem_singleton_iff.mp (show t ∈ ({w} : Set V) by rw [← hj,e]; simp)).symm
  · exact (ex i).2.2.1 (by rw [← e,hj]; simp)

private def Core [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  Fintype.card V = 2*k + 1 ∧ 2 ≤ k ∧ G.IndepSetFree 3 ∧ G.Connected ∧
  (∀ u v : V, u ≠ v → ∃ B : Fin k → Set V, Away G u v B) ∧
  ∀ u v : V, G.Adj u v → ∃ w, Miss G u v w

private def Fails (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧
    G.IndepSetFree 3 ∧ ¬ HasCompleteMinor G ((Fintype.card V + 1) / 2)

/-- Some edge has a unique common nonneighbor. For every such edge its
exception is forced as a singleton, and the relation from an endpoint to
the exception has no directed cycle of length two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), Core G k →
    (∃ u v w, UniqueMiss G u v w) →
    (∀ u v w, UniqueMiss G u v w → Forced G k u v w) →
    (∀ u v w t, UniqueMiss G u v w → ¬ UniqueMiss G w t u) →
    HasCompleteMinor G (k+1)

/-- Every edge has at least two distinct common nonneighbors, with a
complete minor of order k surviving the removal of any two vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), Core G k →
    (∀ u v, G.Adj u v → ∃ w z, w ≠ z ∧ Miss G u v w ∧ Miss G u v z) →
    HasCompleteMinor G (k+1)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_opg_seagull_problem_R1_H2_R1.H1 := by
  intro h1 h2 U iu A coreA _
  by_contra fail
  have hex : ∃ n, Fails n := ⟨Fintype.card U,U,iu,A,rfl,coreA.1,fail⟩
  obtain ⟨V,inst,G,size,hind,bad⟩ := Nat.find_spec hex
  have smaller : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V →
      H.IndepSetFree 3 → HasCompleteMinor H ((Fintype.card W + 1) / 2) := by
    intro W iw H hlt hi
    by_contra h
    exact Nat.find_min hex (hlt.trans_eq size) ⟨W,iw,H,rfl,hi,h⟩
  have large : 5 ≤ Fintype.card V := by
    by_contra! hs
    exact bad (OMA.R_opg_seagull_problem_R1.small_card_seagull G hind (by omega))
  have conn : G.Connected := by
    by_contra hn
    exact bad (OMA.R_opg_seagull_problem_R1.disconnected_seagull G hind hn)
  let k := Fintype.card V / 2
  have hk : 2 ≤ k := by unfold k; omega
  have odd : Fintype.card V = 2*k + 1 := by
    by_contra hn
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    have ht : ({v} : Finset V).card = 1 := Finset.card_singleton _
    obtain ⟨B,hb,_⟩ := avoid_finset (k := (Fintype.card V + 1) / 2) hind smaller
      {v} (by omega) (by unfold k at hn; omega)
    exact bad ⟨B,hb⟩
  rw [show (Fintype.card V + 1) / 2 = k+1 by omega] at bad
  have pairs (u v : V) (huv : u ≠ v) : ∃ B : Fin k → Set V, Away G u v B := by
    have ht := Finset.card_pair huv
    obtain ⟨B,hb,hout⟩ := avoid_finset (k := k) hind smaller {u,v} (by omega) (by omega)
    exact ⟨B,hb,fun i => ⟨fun h => hout i u h (by simp), fun h => hout i v h (by simp)⟩⟩
  have missed (u v : V) (e : G.Adj u v) : ∃ w, Miss G u v w := by
    obtain ⟨B,hb,ha⟩ := pairs u v e.ne
    by_contra hn
    have touch (i) : ∃ w ∈ B i, G.Adj u w ∨ G.Adj v w := by
      obtain ⟨w,hw⟩ := hb.1 i
      refine ⟨w,hw,?_⟩
      by_contra! h
      exact hn ⟨w,h⟩
    obtain ⟨C,hc,_⟩ := append_edge hb e ha touch
    exact bad ⟨C,hc⟩
  have core : Core G k := ⟨odd,hk,hind,conn,pairs,missed⟩
  by_cases single : ∃ u v w, UniqueMiss G u v w
  · apply bad
    refine h1 V G k core single (fun _ _ _ h => forced_of_failure bad h) ?_
    intro u v w t h rev
    have hu : u ≠ w := fun eq => h.2.1.2 (eq ▸ h.1.symm)
    have hv : v ≠ w := fun eq => h.2.1.1 (eq ▸ h.1)
    have hut : u ≠ t := fun eq => rev.2.1.1 (eq.symm ▸ rev.1)
    have hvt : v ≠ t := fun eq => h.2.1.2 (eq.symm ▸ rev.1.symm)
    have ht : ({u,v,w,t} : Finset V).card = 4 := by
      simp [hu,hv,hut,hvt,h.1.ne,rev.1.ne]
    obtain ⟨B,hb,hout⟩ := avoid_finset (k := k-1) hind smaller {u,v,w,t} (by omega) (by omega)
    have hf := forced_of_failure bad h
    rw [show k = k-1+1 by omega] at hf
    exact no_return h hf rev hb hout
  · apply bad
    apply h2 V G k core
    intro u v e
    obtain ⟨w,hw⟩ := missed u v e
    by_contra! hn
    exact single ⟨u,v,w,e,hw,fun x hx => by
      by_contra hne
      exact hn x w hne hx hw⟩

end OMA.R_opg_seagull_problem_R1_H2_R1_H1_R1
