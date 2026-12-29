import OMAReductions.R_opg_acyclic_edge_coloring_R2_H2_R1

namespace OMA.R_opg_acyclic_edge_coloring_R2_H2_R1_H2_R1
open SimpleGraph Finset

/- The boundary problem is purely uncoloured. -/
open Classical in
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ∀ S ⊆ G.edgeFinset, S.card = G.maxDegree + 3 →
      ∃ u v, s(u,v) ∈ S ∧ ∃ f ∈ S.erase s(u,v), u ∉ f ∧ v ∉ f

/- In the remaining obstruction every deletion is palette-surjective.
Every colour missing at both ends forces equal colours on two distinct
end edges of a residual bichromatic path, with the missing colour inside. -/
open Classical in
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → (∀ v, 2 ≤ G.degree v) →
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
  obtain ⟨a,b,_,_,ab,ha,hb⟩ := OMA.R_opg_acyclic_edge_coloring_R2_H2_R1.twoAt
    p hp u (p.fst_mem_support_of_mem_edges (List.mem_toFinset.mp h))
  by_cases he : s(u,a) = s(u,v)
  · refine ⟨b, mem_erase.mpr ⟨?_,List.mem_toFinset.mpr hb⟩⟩
    intro eq
    rcases Sym2.eq_iff.mp (he.trans eq.symm) with h|h
    · exact ab h.2
    · exact ab (h.2.trans h.1)
  · exact ⟨a,mem_erase.mpr ⟨he,List.mem_toFinset.mpr ha⟩⟩

theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R2_H2_R1.H2 := by
  classical
  intro pair core V _ G _ conn bip deg
  let good := fun (T : Finset (Sym2 V)) (c : Sym2 V → Fin (G.maxDegree + 2)) =>
      (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
        s(u,v) ∈ T → s(u,w) ∈ T → c s(u,v) ≠ c s(u,w)) ∧
      ∀ x (p : G.Walk x x), p.IsCycle → p.edges.toFinset ⊆ T →
        3 ≤ (p.edges.toFinset.image c).card
  intro _ _ _ S sub size cyc del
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
  · obtain ⟨u,v,he,f,hf,nu,nv⟩ := pair V G S sub h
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
  · exact core V G conn bip deg S sub (by omega) cyc del full collide

end OMA.R_opg_acyclic_edge_coloring_R2_H2_R1_H2_R1
