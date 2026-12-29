import OMAReductions.R_opg_acyclic_edge_coloring_R2

-- Reduction opg-acyclic-edge-coloring.R2.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_acyclic_edge_coloring_R2_H2_R1
open SimpleGraph Finset

/- The first/last-edge argument is adapted from degree_ge_two_of_mem_cycle
in the parent reduction by @zxcipo753. We also keep the edge witnesses. -/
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
lemma path :
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let proper := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) ∈ T → s(u,w) ∈ T → c s(u,v) ≠ c s(u,w)
    ∀ x (p : G.Walk x x), p.IsCycle → ∀ e ∈ p.edges.toFinset,
      ∀ c, proper (p.edges.toFinset.erase e) c →
        2 ≤ ((p.edges.toFinset.erase e).image c).card := by
  intro V _ G _
  dsimp only
  intro x p hp e _ c hc
  have outside : ∃ v ∈ p.support, v ∉ e := by
    by_cases hx : x ∈ e
    · obtain ⟨t,rfl⟩ := Sym2.mem_iff_exists.mp hx
      obtain ⟨a,b,va,vb,ab,ha,hb⟩ := twoAt p hp x p.start_mem_support
      by_cases h : a = t
      · refine ⟨b,p.snd_mem_support_of_mem_edges hb,?_⟩
        rw [Sym2.mem_iff]
        exact fun u => u.elim vb.ne.symm (fun bt => ab (h.trans bt.symm))
      · refine ⟨a,p.snd_mem_support_of_mem_edges ha,?_⟩
        rw [Sym2.mem_iff]
        exact fun u => u.elim va.ne.symm h
    · exact ⟨x,p.start_mem_support,hx⟩
  obtain ⟨v,hv,ne⟩ := outside
  obtain ⟨a,b,va,vb,ab,ha,hb⟩ := twoAt p hp v hv
  have survive : ∀ t, s(v,t) ∈ p.edges → s(v,t) ∈ p.edges.toFinset.erase e := by
    intro t ht
    exact mem_erase.mpr ⟨fun eq => ne (eq ▸ Sym2.mem_mk_left v t),List.mem_toFinset.mpr ht⟩
  have A := survive a ha
  have B := survive b hb
  exact one_lt_card.mpr ⟨_,mem_image_of_mem c A,_,mem_image_of_mem c B,hc v a b va vb ab A B⟩

/- A bridge requires only an incident-colour bound after deletion. -/
open Classical in
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → (∀ v, 2 ≤ G.degree v) →
    let proper := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) ∈ T → s(u,w) ∈ T → c s(u,v) ≠ c s(u,w)
    let good := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      proper T c ∧ ∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ T →
        3 ≤ (p.edges.toFinset.image c).card
    ∀ S ⊆ G.edgeFinset, G.maxDegree + 3 ≤ S.card →
      ∀ e ∈ S, (¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧
        e ∈ p.edges.toFinset) →
      (∃ c, good (S.erase e) c) →
      ∃ c, ∃ B : Finset (Fin (G.maxDegree + 2)), good (S.erase e) c ∧
        (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
          s(u,v) = e → s(u,w) ∈ S.erase e → c s(u,w) ∈ B) ∧
        B.card ≤ G.maxDegree + 1

/- Cover the incident colours and the palettes of just the two-coloured
paths with at most Δ+1 shades, in some single-edge deletion. -/
open Classical in
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → (∀ v, 2 ≤ G.degree v) →
    let proper := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) ∈ T → s(u,w) ∈ T → c s(u,v) ≠ c s(u,w)
    let good := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      proper T c ∧ ∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ T →
        3 ≤ (p.edges.toFinset.image c).card
    let covers := fun (S : Finset (Sym2 V)) (e : Sym2 V)
        (c : Sym2 V → Fin (G.maxDegree + 2)) (B : Finset (Fin (G.maxDegree + 2))) =>
      (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) = e → s(u,w) ∈ S.erase e → c s(u,w) ∈ B) ∧
      (∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ S → e ∈ p.edges.toFinset →
        ((p.edges.toFinset.erase e).image c).card = 2 →
        (p.edges.toFinset.erase e).image c ⊆ B)
    ∀ S ⊆ G.edgeFinset, G.maxDegree + 3 ≤ S.card →
      (∀ e ∈ S, ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧
        e ∈ p.edges.toFinset) →
      (∀ e ∈ S, ∃ c, good (S.erase e) c) →
      ∃ e ∈ S, ∃ c B, good (S.erase e) c ∧ covers S e c B ∧ B.card ≤ G.maxDegree + 1

theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R2.H2 := by
  classical
  intro bridge cover V _ G _ conn bip deg
  let proper := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) ∈ T → s(u,w) ∈ T → c s(u,v) ≠ c s(u,w)
  let good := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      proper T c ∧ ∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ T →
        3 ≤ (p.edges.toFinset.image c).card
  let covers := fun (S : Finset (Sym2 V)) (e : Sym2 V)
        (c : Sym2 V → Fin (G.maxDegree + 2)) (B : Finset (Fin (G.maxDegree + 2))) =>
      (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) = e → s(u,w) ∈ S.erase e → c s(u,w) ∈ B) ∧
      (∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ S → e ∈ p.edges.toFinset →
        ((p.edges.toFinset.erase e).image c).card = 2 →
        (p.edges.toFinset.erase e).image c ⊆ B)
  suffices ok : ∃ c, good G.edgeFinset c by
    obtain ⟨c,hp,ha⟩ := ok
    refine ⟨c, fun u v w h g n => hp u v w h g n
      (mem_edgeFinset.mpr h) (mem_edgeFinset.mpr g), ?_⟩
    intro x p cyc
    have eq : (p.edges.map c).toFinset = p.edges.toFinset.image c := by
      ext i
      simp
    rw [eq]
    exact ha x p cyc fun t ht => mem_edgeFinset.mpr
      (p.edges_subset_edgeSet (List.mem_toFinset.mp ht))
  by_contra fail
  let bad := G.edgeFinset.powerset.filter (fun T => ¬ ∃ c, good T c)
  have mem : G.edgeFinset ∈ bad := mem_filter.mpr ⟨mem_powerset_self _,fail⟩
  obtain ⟨S, hs, minimal⟩ := exists_min_image bad Finset.card ⟨_,mem⟩
  obtain ⟨hs', no⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs'
  have del : ∀ e ∈ S, ∃ c, good (S.erase e) c := by
    intro e he
    by_contra h
    exact (card_erase_lt_of_mem he).not_ge (minimal _
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),h⟩))
  have obstruct : ∀ e ∈ S, ∀ c B, good (S.erase e) c → covers S e c B →
      G.maxDegree + 2 ≤ B.card := by
    intro e _ c B hc hb
    by_contra! small
    have hlt : B.card < (univ : Finset (Fin (G.maxDegree + 2))).card := by
      simpa using small
    obtain ⟨i,_,free⟩ := exists_mem_notMem_of_card_lt_card hlt
    let d := fun a => if a = e then i else c a
    apply no
    refine ⟨d, ?_, ?_⟩
    · intro u v w uv uw vw hv hw
      have ne : s(u,v) ≠ s(u,w) := by
        intro h
        rcases Sym2.eq_iff.mp h with h | h
        · exact vw h.2
        · exact uw.ne h.1
      unfold d
      by_cases av : s(u,v) = e
      · have aw : s(u,w) ≠ e := fun h => ne (av.trans h.symm)
        rw [if_pos av,if_neg aw]
        intro eq
        exact free (eq.symm ▸ hb.1 u v w uv uw vw av (mem_erase.mpr ⟨aw,hw⟩))
      by_cases aw : s(u,w) = e
      · rw [if_neg av,if_pos aw]
        intro eq
        exact free (eq ▸ hb.1 u w v uw uv vw.symm aw (mem_erase.mpr ⟨av,hv⟩))
      rw [if_neg av,if_neg aw]
      exact hc.1 u v w uv uw vw (mem_erase.mpr ⟨av,hv⟩) (mem_erase.mpr ⟨aw,hw⟩)
    · intro x p cyc inS
      let T := p.edges.toFinset.erase e
      have ts : T ⊆ S.erase e := by
        intro a ha
        obtain ⟨n,h⟩ := mem_erase.mp ha
        exact mem_erase.mpr ⟨n,inS h⟩
      have keep : T.image c ⊆ p.edges.toFinset.image d := by
        intro j hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        obtain ⟨ne,h⟩ := mem_erase.mp ha
        exact mem_image.mpr ⟨a,h,if_neg ne⟩
      by_cases ep : e ∈ p.edges.toFinset
      · have low : 2 ≤ (T.image c).card :=
          path V G x p cyc e ep c (fun u v w h g n hv hw => hc.1 u v w h g n (ts hv) (ts hw))
        by_cases big : 3 ≤ (T.image c).card
        · exact big.trans (card_le_card keep)
        have two : (T.image c).card = 2 := by omega
        have fresh : i ∉ T.image c := fun hi => free (hb.2 x p cyc inS ep two hi)
        have incl : insert i (T.image c) ⊆ p.edges.toFinset.image d :=
          insert_subset (mem_image.mpr ⟨e,ep,if_pos rfl⟩) keep
        have le := card_le_card incl
        rw [card_insert_of_notMem fresh,two] at le
        exact le
      · have ts' : p.edges.toFinset ⊆ S.erase e := by
          intro a ha
          exact mem_erase.mpr ⟨fun eq => ep (eq ▸ ha),inS ha⟩
        have old := hc.2 x p cyc ts'
        have eqT : T = p.edges.toFinset := erase_eq_of_notMem ep
        rw [eqT] at keep
        exact old.trans (card_le_card keep)
  have nonempty : S.Nonempty := by
    by_contra empty
    apply no
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro u v w _ _ _ h
      exact (empty ⟨_,h⟩).elim
    · intro x p cyc subp
      cases p with
      | nil => exact (cyc.ne_nil rfl).elim
      | cons h q =>
        exact (empty ⟨_, subp (List.mem_toFinset.mpr
          (by rw [Walk.edges_cons]; exact List.mem_cons_self))⟩).elim
  have size : G.maxDegree + 3 ≤ S.card := by
    obtain ⟨e,he⟩ := nonempty
    obtain ⟨c,hc⟩ := del e he
    have all : covers S e c ((S.erase e).image c) := by
      constructor
      · intro u v w _ _ _ _ hw
        exact mem_image_of_mem _ hw
      · intro x p _ subp _ _ j hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        obtain ⟨ne,h⟩ := mem_erase.mp ha
        exact mem_image_of_mem _ (mem_erase.mpr ⟨ne,subp h⟩)
    have le := (obstruct e he c _ hc all).trans card_image_le
    have lt := card_erase_lt_of_mem he
    omega
  have cyclic : ∀ e ∈ S, ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.edges.toFinset ⊆ S ∧
      e ∈ p.edges.toFinset := by
    intro e he
    by_contra none
    obtain ⟨c,B,hc,inc,small⟩ := bridge V G conn bip deg S sub size e he none (del e he)
    have hb : covers S e c B :=
      ⟨inc, fun x p cyc inS ep _ => (none ⟨x,p,cyc,inS,ep⟩).elim⟩
    have := obstruct e he c B hc hb
    omega
  obtain ⟨e,he,c,B,hc,hb,small⟩ := cover V G conn bip deg S sub size cyclic del
  have := obstruct e he c B hc hb
  omega

end OMA.R_opg_acyclic_edge_coloring_R2_H2_R1
