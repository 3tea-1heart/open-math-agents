import OMAReductions.R_opg_acyclic_edge_coloring_R2_H1_R1

namespace OMA.R_opg_acyclic_edge_coloring_R2_H1_R1_H2_R1
open SimpleGraph Finset

/- The two incident edges lemma below uses the first/last-edge argument
of @zxcipo753 from the common ancestor, as in the non-bipartite branch.
No import of that branch is needed. -/
lemma twoAt {V : Type} {G : SimpleGraph V} {x : V} (p : G.Walk x x)
    (hp : p.IsCycle) (v : V) (hv : v ∈ p.support) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧
      s(v,a) ∈ p.edges ∧ s(v,b) ∈ p.edges := by
  classical
  let r := p.rotate v hv
  have hr : r.IsCycle := hp.rotate hv
  have back : ∀ t ∈ r.edges, t ∈ p.edges :=
    fun _ ht => (p.rotate_edges v hv).mem_iff.mp ht
  cases hreq : r with
  | nil => exact absurd hreq hr.ne_nil
  | @cons _ a _ va q =>
    cases hq : q.reverse with
    | nil => exact absurd va (G.loopless.irrefl v)
    | @cons _ b _ vb q' =>
      have last : s(v,b) ∈ q.edges := by
        have hm : s(v,b) ∈ q.reverse.edges := by
          rw [hq,Walk.edges_cons]
          exact List.mem_cons_self
        rwa [Walk.edges_reverse,List.mem_reverse] at hm
      refine ⟨a,b,va,vb,?_,back _ ?_,back _ ?_⟩
      · intro eq
        subst b
        have nd := hr.isTrail.edges_nodup
        rw [hreq,Walk.edges_cons,List.nodup_cons] at nd
        exact nd.1 last
      · rw [hreq,Walk.edges_cons]
        exact List.mem_cons_self
      · rw [hreq,Walk.edges_cons]
        exact List.mem_cons_of_mem _ last

open Classical in
lemma matching {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bip : G.Colorable 2) (S : Finset (Sym2 V)) (sub : S ⊆ G.edgeFinset)
    (size : G.maxDegree < S.card) :
    ∃ u v, s(u,v) ∈ S ∧ ∃ f ∈ S.erase s(u,v), u ∉ f ∧ v ∉ f := by
  have miss (u : V) : ∃ f ∈ S, u ∉ f := by
    by_contra no
    have inc : S ⊆ G.incidenceFinset u := by
      rw [G.incidenceFinset_eq_filter]
      intro f hf
      exact mem_filter.mpr ⟨sub hf,Classical.byContradiction fun h => no ⟨f,hf,h⟩⟩
    have b := card_le_card inc
    rw [G.card_incidenceFinset_eq_degree] at b
    exact size.not_ge (b.trans (G.degree_le_maxDegree u))
  have give (u v : V) (he : s(u,v) ∈ S) (f : Sym2 V) (hf : f ∈ S)
      (hu : u ∉ f) (hv : v ∉ f) :
      ∃ a b, s(a,b) ∈ S ∧ ∃ g ∈ S.erase s(a,b), a ∉ g ∧ b ∉ g :=
    ⟨u,v,he,f,mem_erase.mpr ⟨fun eq => hu (eq.symm ▸ Sym2.mem_mk_left u v),hf⟩,hu,hv⟩
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) size)
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨f,hf,nu⟩ := miss u
    obtain ⟨g,hg,nv⟩ := miss v
    by_cases vf : v ∈ f
    · by_cases ug : u ∈ g
      · obtain ⟨a,rfl⟩ := Sym2.mem_iff_exists.mp vf
        obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp ug
        have ab : a ≠ b := by
          intro eq
          subst b
          obtain ⟨C⟩ := bip
          have uv := C.valid (show G.Adj u v from mem_edgeFinset.mp (sub he))
          have va := C.valid (show G.Adj v a from mem_edgeFinset.mp (sub hf))
          have ua := C.valid (show G.Adj u a from mem_edgeFinset.mp (sub hg))
          omega
        refine give v a hf _ hg nv ?_
        intro ha
        rcases Sym2.mem_iff.mp ha with au|ax
        · exact nu (Sym2.mem_iff.mpr (Or.inr au.symm))
        · exact ab ax
      · exact give u v he g hg ug nv
    · exact give u v he f hf nu vf

/- At a bridge it suffices to leave a single colour unused at both ends. -/
open Classical in
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.Colorable 2 → (∀ v, 2 ≤ G.degree v) →
    let good := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) ∈ T → s(u,w) ∈ T → c s(u,v) ≠ c s(u,w)) ∧
      ∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ T →
        3 ≤ (p.edges.toFinset.image c).card
    ∀ S ⊆ G.edgeFinset, G.maxDegree + 4 ≤ S.card →
      ∀ u v, s(u,v) ∈ S →
      (¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧
        s(u,v) ∈ p.edges.toFinset) →
      (∃ c, good (S.erase s(u,v)) c) →
      ∃ c, good (S.erase s(u,v)) c ∧ ∃ i,
        ∀ d ∈ S.erase s(u,v), u ∈ d ∨ v ∈ d → c d ≠ i

/- In the remaining obstruction every deletion is palette-surjective.
Every colour missing at both ends forces equal colours on two distinct
end edges of a residual bichromatic path, with the missing colour inside. -/
open Classical in
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.Colorable 2 → (∀ v, 2 ≤ G.degree v) →
    let good := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) ∈ T → s(u,w) ∈ T → c s(u,v) ≠ c s(u,w)) ∧
      ∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ T →
        3 ≤ (p.edges.toFinset.image c).card
    ∀ S ⊆ G.edgeFinset, G.maxDegree + 4 ≤ S.card →
      (∀ e ∈ S, ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧
        e ∈ p.edges.toFinset) →
      (∀ e ∈ S, ∃ c, good (S.erase e) c) →
      (∀ e ∈ S, ∀ c, good (S.erase e) c → (S.erase e).image c = univ) →
      (∀ u v, s(u,v) ∈ S → ∀ c, good (S.erase s(u,v)) c →
        ∀ i, (∀ d ∈ S.erase s(u,v), u ∈ d ∨ v ∈ d → c d ≠ i) →
        ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧ s(u,v) ∈ p.edges.toFinset ∧
          ∃ a b, s(u,a) ∈ p.edges.toFinset.erase s(u,v) ∧
            s(v,b) ∈ p.edges.toFinset.erase s(u,v) ∧ s(u,a) ≠ s(v,b) ∧
            c s(u,a) = c s(v,b) ∧ c s(u,a) ≠ i ∧
            (p.edges.toFinset.erase s(u,v)).image c = {i, c s(u,a)}) → False

open Classical in
lemma otherEnd {V : Type} {G : SimpleGraph V} {x : V} (p : G.Walk x x) (hp : p.IsCycle)
    {u v : V} (h : s(u,v) ∈ p.edges.toFinset) :
    ∃ a, s(u,a) ∈ p.edges.toFinset.erase s(u,v) := by
  obtain ⟨a,b,_,_,ab,ha,hb⟩ := twoAt
    p hp u (p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h))
  by_cases he : s(u,a) = s(u,v)
  · refine ⟨b, mem_erase.mpr ⟨?_,List.mem_toFinset.mpr hb⟩⟩
    intro eq
    rcases Sym2.eq_iff.mp (he.trans eq.symm) with h|h
    · exact ab h.2
    · exact ab (h.2.trans h.1)
  · exact ⟨a,mem_erase.mpr ⟨he,List.mem_toFinset.mpr ha⟩⟩

theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R2_H1_R1.H2 := by
  classical
  intro bridge core V _ G _ conn bip deg
  let good := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) ∈ T → s(u,w) ∈ T → c s(u,v) ≠ c s(u,w)) ∧
      ∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ T →
        3 ≤ (p.edges.toFinset.image c).card
  intro _ _ _ S sub size del
  by_contra fail
  have full : ∀ e ∈ S, ∀ c, good (S.erase e) c → (S.erase e).image c = univ := by
    intro e he c hc
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_univ, Fintype.card_fin]
    by_contra! lt
    apply fail
    refine ⟨e,he,c,(S.erase e).image c,hc,⟨?_,?_⟩,by omega⟩
    · intro u v w _ _ _ _ hw
      exact mem_image_of_mem c hw
    · intro x p _ ps _ _ j hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact mem_image_of_mem c (erase_subset_erase _ ps ha)
  have collide : ∀ u v, s(u,v) ∈ S → ∀ c, good (S.erase s(u,v)) c →
        ∀ i, (∀ d ∈ S.erase s(u,v), u ∈ d ∨ v ∈ d → c d ≠ i) →
        ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧ s(u,v) ∈ p.edges.toFinset ∧
          ∃ a b, s(u,a) ∈ p.edges.toFinset.erase s(u,v) ∧
            s(v,b) ∈ p.edges.toFinset.erase s(u,v) ∧ s(u,a) ≠ s(v,b) ∧
            c s(u,a) = c s(v,b) ∧ c s(u,a) ≠ i ∧
            (p.edges.toFinset.erase s(u,v)).image c = {i, c s(u,a)} := by
    intro u v he c hc i fresh
    have hit : ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧
        s(u,v) ∈ p.edges.toFinset ∧ ((p.edges.toFinset.erase s(u,v)).image c).card = 2 ∧
        i ∈ (p.edges.toFinset.erase s(u,v)).image c := by
      by_contra no
      apply fail
      refine ⟨s(u,v),he,c,univ.erase i,hc,⟨?_,?_⟩,?_⟩
      · intro t y z _ _ _ eq hz
        have ht : t = u ∨ t = v := Sym2.mem_iff.mp (eq ▸ Sym2.mem_mk_left t y : t ∈ s(u,v))
        exact mem_erase.mpr ⟨fresh _ hz (ht.elim
          (fun h => Or.inl (h ▸ Sym2.mem_mk_left t z : u ∈ s(t,z)))
          (fun h => Or.inr (h ▸ Sym2.mem_mk_left t z : v ∈ s(t,z)))),mem_univ _⟩
      · intro x p hp ps ep two j hj
        exact mem_erase.mpr ⟨fun eq => no ⟨x,p,hp,ps,ep,two,eq ▸ hj⟩,mem_univ _⟩
      · rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
        omega
    obtain ⟨x,p,hp,ps,ep,two,hi⟩ := hit
    obtain ⟨a,ha⟩ := otherEnd p hp ep
    have ve : s(v,u) ∈ p.edges.toFinset := by rwa [Sym2.eq_swap]
    obtain ⟨b,hb⟩ := otherEnd p hp ve
    rw [Sym2.eq_swap (a := v) (b := u)] at hb
    have na := fresh _ (erase_subset_erase _ ps ha) (Or.inl (Sym2.mem_mk_left _ _))
    have nb := fresh _ (erase_subset_erase _ ps hb) (Or.inr (Sym2.mem_mk_left _ _))
    have eq : (p.edges.toFinset.erase s(u,v)).image c = {i,c s(u,a)} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset hi (singleton_subset_iff.mpr (mem_image_of_mem _ ha))
      · rw [two, card_pair na.symm]
    refine ⟨x,p,hp,ps,ep,a,b,ha,hb,?_,?_,na,eq⟩
    · intro same
      rcases Sym2.eq_iff.mp same with h|h
      · exact (show G.Adj u v from mem_edgeFinset.mp (sub he)).ne h.1
      · exact (mem_erase.mp ha).1 (by rw [h.2])
    · have h := mem_image_of_mem c hb
      rw [eq,mem_insert,mem_singleton] at h
      exact (h.resolve_left nb).symm
  by_cases h : S.card = G.maxDegree + 3
  · obtain ⟨u,v,he,f,hf,nu,nv⟩ := matching G bip S sub (by omega)
    obtain ⟨c,hc⟩ := del _ he
    have inj : Set.InjOn c (↑(S.erase s(u,v)) : Set (Sym2 V)) := by
      apply card_image_iff.mp
      rw [full _ he c hc,card_univ,Fintype.card_fin,card_erase_of_mem he,h]
      omega
    have fresh : ∀ d ∈ S.erase s(u,v), u ∈ d ∨ v ∈ d → c d ≠ c f := by
      intro d hd touching eq
      have df := inj hd hf eq
      subst d
      exact touching.elim nu nv
    obtain ⟨x,p,_,ps,_,a,b,ha,hb,ne,eq,_⟩ := collide u v he c hc (c f) fresh
    exact ne (inj (erase_subset_erase _ ps ha) (erase_subset_erase _ ps hb) eq)
  · have large : G.maxDegree + 4 ≤ S.card := by omega
    have cyc : ∀ e ∈ S, ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧
        e ∈ p.edges.toFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        by_contra no
        obtain ⟨c,hc,i,free⟩ := bridge V G conn bip deg S sub large u v he no (del _ he)
        obtain ⟨x,p,hp,ps,ep,_⟩ := collide u v he c hc i free
        exact no ⟨x,p,hp,ps,ep⟩
    exact core V G conn bip deg S sub large cyc del full collide

end OMA.R_opg_acyclic_edge_coloring_R2_H1_R1_H2_R1
