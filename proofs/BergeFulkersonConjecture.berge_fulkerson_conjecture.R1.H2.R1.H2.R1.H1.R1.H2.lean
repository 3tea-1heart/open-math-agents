import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H2
open SimpleGraph BergeFulkersonConjecture

variable {V : Type} {G : SimpleGraph V} {S : Set V} {a b c : V}

structure Region (G : SimpleGraph V) (S : Set V) where
  p : Fin 3 → V
  q : Fin 3 → V
  R : Fin 3 → V → V → Prop
  big : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  inj : Function.Injective q
  pin : ∀ i, p i ∈ S
  out : ∀ i, q i ∉ S
  sub : ∀ i x y, R i x y → G.Adj x y
  rev : ∀ i x y, R i x y → R i y x
  one : ∀ i x, x ∈ S → ∃! y, R i x y
  away : ∀ i x y, x ∉ S → (R i x y ↔ x = q i ∧ y = p i)
  covers : ∀ x y, x ∈ S → G.Adj x y → ∃ i, R i x y

abbrev W (S : Set V) := Option {x // x ∉ S}

open Classical in
noncomputable def collapse (S : Set V) (x : V) : W S :=
  if h : x ∉ S then some ⟨x,h⟩ else none

lemma inner {x : V} (h : x ∈ S) : collapse S x = none := by simp [collapse,h]

lemma outer {x : V} (h : x ∉ S) : collapse S x = some ⟨x,h⟩ := by simp [collapse,h]

lemma eq_none {x : V} (e : collapse S x = none) : x ∈ S := by
  by_contra h
  rw [outer h] at e
  contradiction

lemma eq_some {x : V} {y : {v // v ∉ S}} (e : collapse S x = some y) : x = y.val := by
  by_cases h : x ∈ S
  · rw [inner h] at e
    contradiction
  rw [outer h] at e
  exact congrArg Subtype.val (Option.some.inj e)

lemma eq_out {x y : V} (hx : x ∉ S) (e : collapse S x = collapse S y) : x = y :=
  (eq_some (e.symm.trans (outer hx))).symm

def K (G : SimpleGraph V) (S : Set V) : SimpleGraph (W S) where
  Adj u v := u ≠ v ∧ ∃ x y, collapse S x = u ∧ collapse S y = v ∧ G.Adj x y
  symm := ⟨by
    rintro u v ⟨ne,x,y,hx,hy,e⟩
    exact ⟨ne.symm,y,x,hy,hx,e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace Region

variable (D : Region G S)

def tip (i : Fin 3) : W S := some ⟨D.q i,D.out i⟩

lemma tip_inj : Function.Injective D.tip := by
  intro i j h
  exact D.inj (congrArg Subtype.val (Option.some.inj h))

lemma exit (i : Fin 3) : (K G S).Adj none (D.tip i) := by
  refine ⟨by simp [tip],D.p i,D.q i,inner (D.pin i),outer (D.out i),?_⟩
  exact (D.sub i _ _ ((D.away i _ _ (D.out i)).mpr ⟨rfl,rfl⟩)).symm

lemma cut {x y : V} (hx : x ∉ S) (hy : y ∈ S) (h : G.Adj x y) :
    ∃ i, x = D.q i ∧ y = D.p i := by
  obtain ⟨i,e⟩ := D.covers y x hy h.symm
  exact ⟨i,(D.away i _ _ hx).mp (D.rev i _ _ e)⟩

lemma exits {v : W S} (e : (K G S).Adj none v) : ∃ i, D.tip i = v := by
  obtain ⟨ne,x,y,hx,hy,h⟩ := e
  have ho : y ∉ S := fun h => ne ((inner h).symm.trans hy)
  obtain ⟨i,rfl,_⟩ := D.cut ho (eq_none hx) h.symm
  exact ⟨i,(outer (D.out i)).symm.trans hy⟩

include D in
lemma local_inj {x y z : V} (hx : x ∉ S) (hy : G.Adj x y) (hz : G.Adj x z)
    (h : collapse S y = collapse S z) : y = z := by
  by_cases yo : y ∈ S
  · have zo := eq_none (h.symm.trans (inner yo))
    obtain ⟨i,hi,yi⟩ := D.cut hx yo hy
    obtain ⟨j,hj,zj⟩ := D.cut hx zo hz
    have ij := D.inj (hi.symm.trans hj)
    exact yi.trans ((congrArg D.p ij).trans zj.symm)
  · exact eq_out yo h

include D in
lemma edge_inj {x y z w : V} (h : G.Adj x y) (e : G.Adj z w)
    (ne : collapse S x ≠ collapse S y)
    (a : collapse S x = collapse S z) (b : collapse S y = collapse S w) :
    x = z ∧ y = w := by
  by_cases hx : x ∈ S
  · have hy : y ∉ S := fun hy => ne ((inner hx).trans (inner hy).symm)
    have := eq_out hy b
    subst w
    exact ⟨D.local_inj hy h.symm e.symm a,rfl⟩
  · have := eq_out hx a
    subst z
    exact ⟨rfl,D.local_inj hx h e b⟩

include D in
lemma onto : Function.Surjective (collapse S) := by
  rintro (_ | x)
  · exact ⟨D.p 0,inner (D.pin 0)⟩
  · exact ⟨x.val,outer x.property⟩

include D in
lemma smaller [Fintype V] [Fintype (W S)] : Fintype.card (W S) < Fintype.card V := by
  apply Fintype.card_lt_of_surjective_not_injective _ D.onto
  obtain ⟨x,hx,y,hy,ne⟩ := D.big
  exact fun inj => ne (inj ((inner hx).trans (inner hy).symm))

lemma project {L : SimpleGraph V} {J : SimpleGraph (W S)}
    (step : ∀ x y, L.Adj x y → collapse S x ≠ collapse S y →
      J.Adj (collapse S x) (collapse S y))
    {x y : V} (r : L.Reachable x y) : J.Reachable (collapse S x) (collapse S y) := by
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact .rfl
  | @tail y z _ h ih =>
    by_cases e : collapse S y = collapse S z
    · rw [← e]
      exact ih
    · exact ih.trans (step y z h e).reachable

include D in
lemma connected (hc : G.Connected) : (K G S).Connected := by
  refine { preconnected := ?_, nonempty := ⟨none⟩ }
  intro u v
  obtain ⟨x,rfl⟩ := D.onto u
  obtain ⟨y,rfl⟩ := D.onto v
  exact project (J := K G S) (fun a b h ne => ⟨ne,a,b,rfl,rfl,h⟩) (hc.preconnected x y)

include D in
lemma bridgeless (hb : G.IsBridgeless) : (K G S).IsBridgeless := by
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    intro he
    obtain ⟨ne,x,y,rfl,rfl,h⟩ := show (K G S).Adj u v from he
    have r : (G.deleteEdges {s(x,y)}).Reachable x y :=
      Classical.byContradiction fun hr => hb s(x,y) h (isBridge_iff.mpr hr)
    rw [isBridge_iff,not_not]
    refine project ?_ r
    intro a b hab nab
    obtain ⟨ab,avoid⟩ := deleteEdges_adj.mp hab
    refine deleteEdges_adj.mpr ⟨⟨nab,a,b,rfl,rfl,ab⟩,?_⟩
    simp only [Set.mem_singleton_iff,Sym2.eq_iff] at avoid ⊢
    rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact avoid (.inl (D.edge_inj ab h nab ha hb))
    · exact avoid (.inr (D.edge_inj ab h.symm nab ha hb))

include D in
lemma cubic [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype (W S)] [DecidableEq (W S)] [DecidableRel (K G S).Adj] (d : IsCubic G) :
    IsCubic (K G S) := by
  intro u
  rw [← card_neighborFinset_eq_degree]
  cases u with
  | none =>
    have eq : (K G S).neighborFinset none = Finset.univ.image D.tip := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_image,Finset.mem_univ,true_and]
      exact ⟨D.exits,by rintro ⟨i,rfl⟩; exact D.exit i⟩
    rw [eq,Finset.card_image_of_injective _ D.tip_inj,Finset.card_univ,Fintype.card_fin]
  | some x =>
    have hx := outer x.property
    have eq : (K G S).neighborFinset (some x) =
        (G.neighborFinset x.val).image (collapse S) := by
      ext v
      simp only [mem_neighborFinset,Finset.mem_image]
      constructor
      · rintro ⟨_,a,b,ha,hb,h⟩
        rw [eq_some ha] at h
        exact ⟨b,h,hb⟩
      · rintro ⟨y,h,rfl⟩
        exact ⟨fun e => h.ne (eq_out x.property (hx.trans e)),x.val,y,hx,rfl,h⟩
    rw [eq,Finset.card_image_iff.mpr ?_,card_neighborFinset_eq_degree,d x.val]
    intro y hy z hz e
    exact D.local_inj x.property ((mem_neighborFinset ..).mp hy) ((mem_neighborFinset ..).mp hz) e

lemma tip_eq {M : (K G S).Subgraph} (pm : M.IsPerfectMatching)
    {i : Fin 3} (hi : M.Adj none (D.tip i)) {x : V} (hx : x ∉ S)
    (h : M.Adj none (collapse S x)) : x = D.q i := by
  have e := (pm.1 (pm.2 none)).unique h hi
  exact eq_out hx (e.trans (outer (D.out i)).symm)

noncomputable def liftM (M : (K G S).Subgraph) (i : Fin 3) : G.Subgraph where
  verts := Set.univ
  Adj x y := D.R i x y ∨ (x ∉ S ∧ y ∉ S ∧ M.Adj (collapse S x) (collapse S y))
  adj_sub := by
    intro x y h
    rcases h with h | ⟨hx,hy,h⟩
    · exact D.sub i x y h
    obtain ⟨_,a,b,ha,hb,e⟩ := M.adj_sub h
    rw [eq_out hx ha.symm,eq_out hy hb.symm]
    exact e
  edge_vert _ := Set.mem_univ _
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨hx,hy,h⟩
    · exact .inl (D.rev i x y h)
    · exact .inr ⟨hy,hx,M.adj_symm h⟩⟩

lemma maps {M : (K G S).Subgraph} {i : Fin 3} (hi : M.Adj none (D.tip i))
    {x y : V} (hx : x ∉ S) (h : (D.liftM M i).Adj x y) :
    M.Adj (collapse S x) (collapse S y) := by
  rcases h with e | e
  · obtain ⟨rfl,rfl⟩ := (D.away i x y hx).mp e
    rw [outer (D.out i),inner (D.pin i)]
    exact M.adj_symm hi
  · exact e.2.2

lemma perfect {M : (K G S).Subgraph} (pm : M.IsPerfectMatching)
    {i : Fin 3} (hi : M.Adj none (D.tip i)) : (D.liftM M i).IsPerfectMatching := by
  refine ⟨?_,fun _ => Set.mem_univ _⟩
  intro x _
  by_cases hx : x ∈ S
  · obtain ⟨y,h,u⟩ := D.one i x hx
    refine ⟨y,.inl h,fun z hz => ?_⟩
    rcases hz with e | e
    · exact u z e
    · exact (e.1 hx).elim
  have hpm := pm.1 (pm.2 (collapse S x))
  have ex : ∃ y, (D.liftM M i).Adj x y := by
    obtain ⟨v,hv,_⟩ := hpm
    cases v with
    | none =>
      have he := D.tip_eq pm hi hx (M.adj_symm hv)
      exact ⟨D.p i,.inl ((D.away _ _ _ hx).mpr ⟨he,rfl⟩)⟩
    | some z =>
      exact ⟨z.val,.inr ⟨hx,z.property,by rw [outer z.property]; exact hv⟩⟩
  obtain ⟨y,hy⟩ := ex
  exact ⟨y,hy,fun z hz => D.local_inj hx ((D.liftM M i).adj_sub hz)
    ((D.liftM M i).adj_sub hy) (hpm.unique (D.maps hi hx hz) (D.maps hi hx hy))⟩

include D in
lemma liftCover (M : Fin 5 → (K G S).Subgraph) (pm : ∀ j, (M j).IsPerfectMatching)
    (cov : ∀ e ∈ (K G S).edgeSet, ∃ j, e ∈ (M j).edgeSet) :
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet := by
  have choices : ∀ j, ∃ i, (M j).Adj none (D.tip i) := by
    intro j
    obtain ⟨v,hv,_⟩ := (pm j).1 ((pm j).2 none)
    obtain ⟨i,rfl⟩ := D.exits ((M j).adj_sub hv)
    exact ⟨i,hv⟩
  choose f hf using choices
  have ontoF : Function.Surjective f := by
    intro i
    obtain ⟨j,hj⟩ := cov s(none,D.tip i) (D.exit i)
    exact ⟨j,D.tip_inj (((pm j).1 ((pm j).2 none)).unique (hf j) hj)⟩
  refine ⟨fun j => D.liftM (M j) (f j),fun j => D.perfect (pm j) (hf j),?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have h : G.Adj x y := he
    by_cases hx : x ∈ S
    · obtain ⟨i,hi⟩ := D.covers x y hx h
      obtain ⟨j,rfl⟩ := ontoF i
      exact ⟨j,.inl hi⟩
    by_cases hy : y ∈ S
    · obtain ⟨i,hi⟩ := D.covers y x hy h.symm
      obtain ⟨j,rfl⟩ := ontoF i
      exact ⟨j,.inl (D.rev _ _ _ hi)⟩
    have hk : (K G S).Adj (collapse S x) (collapse S y) :=
      ⟨fun e => h.ne (eq_out hx e),x,y,rfl,rfl,h⟩
    obtain ⟨j,hj⟩ := cov s(collapse S x,collapse S y) hk
    exact ⟨j,.inr ⟨hx,hy,hj⟩⟩

end Region
end OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H2

open OMA.P_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro V _ _ G _ conn cub br h ih
  obtain ⟨S,p,q,R,big,inj,pin,out,sub,rev,one,away,covers⟩ := h
  let D : Region G S := ⟨p,q,R,big,inj,pin,out,sub,rev,one,away,covers⟩
  obtain ⟨M,pm,cov⟩ := ih (K G S) D.smaller (D.connected conn) (D.cubic cub) (D.bridgeless br)
  exact D.liftCover M pm cov
