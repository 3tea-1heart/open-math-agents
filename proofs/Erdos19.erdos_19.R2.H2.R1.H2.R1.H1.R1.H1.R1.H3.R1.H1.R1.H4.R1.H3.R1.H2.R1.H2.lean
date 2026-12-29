import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @minimumnz
-- Source: https://lefttosolve.com/r/171336
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/283609

/-!
# Ten-block classification with at most twelve active points

Work with the disjointness graph. A proper five-coloring of the intersection
graph is a partition into at most five cliques of the disjointness graph.
Every vertex deletion admits such a partition. The degree bound is four and
degree one is impossible. There is a further obstruction to perfect matchings.
If there are no isolated vertices, every independent set has strictly more
neighbors than vertices, by Hall and a recoloring argument. Tutte then forces
two odd pieces of size five, or three of size three after deleting a vertex.
In particular either the maximum degree is at most three or all but one
vertex have degree at most two.

Order the ten blocks by increasing disjointness degree, breaking ties by a
maximal binary-weighted adjacency sum as in the eight- and nine-block case.
Use symmetry to enumerate just the strict upper triangle. At each stage a
four-bit digit per remaining vertex counts the neighbors it still needs.
For tied degrees, while two adjacent columns are indistinguishable, a swap
inequality constrains both the next column bits and the next row. The
resulting integer records ten bits per row, with bit 10*i + (9-j) denoting
disjointness for i < j. Each screening certificate tests either a mask for
six pairwise intersecting blocks, a mask for a five-coloring, or membership
in a short list of graph codes. The remaining graphs are grouped by
explicit isomorphisms. These permit choosing any convenient order for
the rows at the incidence stage, because point columns can be sorted
after relabeling the blocks.

The charge bound allows at most one additional incidence beyond the thirty
required. Sort point columns by membership in these ordered rows. Check the
incidence matrices compatible with each listed graph. Each final witness
specifies the rows, a permutation of the thirteen points, a subfamily and
one of the forty-seven target integers in the parent reduction. Every check
is by kernel reduction, including the coverage of the certificate lists.
-/

/- Expansion for the independent sets of a critical graph -/


namespace SparseCut
open Finset SimpleGraph
open scoped Classical
abbrev Pt := Fin 10
noncomputable def neighbors (G : SimpleGraph Pt) (s : Finset Pt) := univ.filter (fun y => ∃ x ∈ s, G.Adj x y)

structure Minimal (G : SimpleGraph Pt) : Prop where
  bad : ∀ c : Pt → Fin 5, ∃ x y, x ≠ y ∧ c x = c y ∧ ¬ G.Adj x y
  erase : ∀ v, ∃ c : Pt → Fin 5, ∀ x ≠ v, ∀ y ≠ v, x ≠ y → c x = c y → G.Adj x y

variable {G : SimpleGraph Pt}

set_option maxHeartbeats 1800000 in
theorem mem_N {s : Finset Pt} {y : Pt} : y ∈ neighbors G s ↔ ∃ x ∈ s, G.Adj x y := by
  simp [neighbors]

set_option maxHeartbeats 1800000 in
theorem sep (h : Minimal G) (x y : Pt) (hxy : G.Adj x y) :
    ∃ z, z ≠ y ∧ G.Adj x z ∧ ¬ G.Adj y z := by
  obtain ⟨c,hc⟩ := h.erase y
  obtain ⟨u,v,huv,he,hne⟩ := h.bad (fun a => if a=y then c x else c a)
  by_cases hu : u=y
  · subst u
    rw [if_pos rfl,if_neg huv.symm] at he
    refine ⟨v,huv.symm,hc x hxy.ne v huv.symm ?_ he,hne⟩
    intro hh;subst v;exact hne hxy.symm
  by_cases hv : v=y
  · subst v
    rw [if_neg hu,if_pos rfl] at he
    refine ⟨u,hu,hc x hxy.ne u hu ?_ he.symm,fun h => hne h.symm⟩
    intro hh;subst u;exact hne hxy
  rw [if_neg hu,if_neg hv] at he
  exact (hne (hc u hu v hv huv he)).elim

set_option maxHeartbeats 1800000 in
theorem avoid (h : Minimal G) (s : Finset Pt) (hi : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y)
    (hn : s.Nonempty) (he : s.card = (neighbors G s).card)
    (hl : ∀ t ⊆ s, t.card ≤ (neighbors G t).card) : False := by
  have hh : ∀ A : Finset s, A.card ≤ (univ.filter (fun b => ∃ a ∈ A, G.Adj a.val b)).card := by
    intro A
    have ha := hl (A.image Subtype.val) (by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact u.property)
    rw [card_image_of_injective _ Subtype.val_injective] at ha
    simpa [neighbors] using ha
  obtain ⟨f,hf,hadj⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective (fun x : s => fun y => G.Adj x.val y)).mp hh
  have hsub : (univ.image f) ⊆ neighbors G s := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact mem_N.mpr ⟨u,u.property,hadj u⟩
  have him : univ.image f = neighbors G s := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_coe,he])
  have hp (x : Pt) (hx : x ∈ neighbors G s) : ∃ y : s, x = f y := by
    rw [← him] at hx
    obtain ⟨a,_,ha⟩ := mem_image.mp hx
    exact ⟨a,ha.symm⟩
  let g (x : Pt) := if hx : x ∈ neighbors G s then (hp x hx).choose.val else x
  have gs (x : Pt) (hx : x ∈ neighbors G s) : g x ∈ s := by
    rw [show g x = (hp x hx).choose.val by simp [g,hx]]
    exact Subtype.property _
  have gg (x : Pt) (hx : x ∈ neighbors G s) : x = f ⟨g x,gs x hx⟩ := by
    have e : (⟨g x,gs x hx⟩ : s) = (hp x hx).choose := Subtype.ext (by simp [g,hx])
    rw [e]
    exact (hp x hx).choose_spec
  have g0 (x : Pt) (hx : x ∉ neighbors G s) : g x = x := by simp [g,hx]
  have hno (x : Pt) : g x ∉ neighbors G s := by
    by_cases hx : x ∈ neighbors G s
    · intro hy
      obtain ⟨y,hy,ha⟩ := mem_N.mp hy
      exact hi y hy (g x) (gs x hx) ha
    · rwa [g0 x hx]
  have ha (x : Pt) (hx : x ∈ neighbors G s) : G.Adj (g x) x := by
    have t := hadj (⟨g x,gs x hx⟩ : s)
    rw [← gg x hx] at t
    exact t
  obtain ⟨v,hv⟩ := hn
  let y := f ⟨v,hv⟩
  have hy : y ∈ neighbors G s := mem_N.mpr ⟨v,hv,hadj ⟨v,hv⟩⟩
  obtain ⟨c,hc⟩ := h.erase y
  obtain ⟨i,j,hnij,heq,hne⟩ := h.bad (fun a => c (g a))
  by_cases hij : g i = g j
  · by_cases hi' : i ∈ neighbors G s
    · by_cases hj' : j ∈ neighbors G s
      · exact hnij ((gg i hi').trans ((congrArg f (Subtype.ext hij)).trans (gg j hj').symm))
      · have t := ha i hi'
        rw [hij,g0 j hj'] at t
        exact hne t.symm
    · rw [g0 i hi'] at hij
      by_cases hj' : j ∈ neighbors G s
      · have t := ha j hj'
        rw [← hij] at t
        exact hne t
      · exact hnij (hij.trans (g0 j hj'))
  have t := hc (g i) (fun e => hno i (e.symm ▸ hy)) (g j) (fun e => hno j (e.symm ▸ hy)) hij heq
  have hi' : i ∉ neighbors G s := fun hx => hno j (mem_N.mpr ⟨_,gs i hx,t⟩)
  have hj' : j ∉ neighbors G s := fun hx => hno i (mem_N.mpr ⟨_,gs j hx,t.symm⟩)
  rw [g0 i hi',g0 j hj'] at t
  exact hne t

set_option maxHeartbeats 1800000 in
theorem expand (h : Minimal G) (ha : ∀ x, ∃ y, G.Adj x y)
    (s : Finset Pt) (hi : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y)
    (hn : s.Nonempty) : s.card < (neighbors G s).card := by
  by_contra! hsmall
  let F := s.powerset.filter fun t => t.Nonempty ∧ (neighbors G t).card ≤ t.card
  have hF : F.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hn,hsmall⟩⟩
  obtain ⟨u,hu,hm⟩ := exists_min_image F Finset.card hF
  obtain ⟨hu',hne,hc⟩ := mem_filter.mp hu
  have hus := mem_powerset.mp hu'
  have ih (t : Finset Pt) (ht : t ⊂ u) (hnt : t.Nonempty) :
      t.card < (neighbors G t).card := by
    by_contra! hx
    exact (card_lt_card ht).not_ge (hm t (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans ht.1 hus),hnt,hx⟩))
  obtain ⟨x,hx⟩ := hne
  have eq : u.card = (neighbors G u).card := by
    by_cases hu : (u.erase x).Nonempty
    · have ht := ih _ (erase_ssubset hx) hu
      have hle : (neighbors G (u.erase x)).card ≤ (neighbors G u).card := by
        refine card_le_card fun v hv => ?_
        obtain ⟨w,hw,hv⟩ := mem_N.mp hv
        exact mem_N.mpr ⟨w,mem_of_mem_erase hw,hv⟩
      rw [card_erase_of_mem hx] at ht
      omega
    · obtain ⟨y,hy⟩ := ha x
      have := card_pos.mpr (show (neighbors G u).Nonempty from ⟨y,mem_N.mpr ⟨x,hx,hy⟩⟩)
      have he := card_erase_of_mem hx
      rw [not_nonempty_iff_eq_empty.mp hu,card_empty] at he
      omega
  refine avoid h u (fun i hi' j hj => hi i (hus hi') j (hus hj)) ⟨x,hx⟩ eq ?_
  intro t htu
  by_cases htu' : u ⊆ t
  · rw [Subset.antisymm htu htu']; exact eq.le
  by_cases ht : t.Nonempty
  · exact (ih _ ⟨htu,htu'⟩ ht).le
  · simp [not_nonempty_iff_eq_empty.mp ht]

end SparseCut

/- A perfect matching obstruction and the odd pieces of a Tutte cut -/

namespace SparseCut
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph Pt}

set_option maxHeartbeats 1800000 in
theorem no_pairing (h : Minimal G) (M : G.Subgraph) (hm : M.IsPerfectMatching) : False := by
  choose f hf hu using (Subgraph.isPerfectMatching_iff.mp hm)
  have inv (x) : f (f x) = x := (hu _ x (hf x).symm).symm
  have inj : Function.Injective f := Function.LeftInverse.injective inv
  have ne (x) : x ≠ f x := (M.adj_sub (hf x)).ne
  let S := univ.filter fun x => x < f x
  have hs (x) : x ∈ S ↔ x < f x := by simp [S]
  have hfs (x) : f x ∈ S ↔ f x < x := by rw [hs,inv]
  have hs' (x) : x ∈ S.image f ↔ f x < x := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      rw [inv]
      exact (hs y).mp hy
    · intro hx
      exact mem_image.mpr ⟨f x,(hfs x).mpr hx,inv x⟩
  have hdis : Disjoint S (S.image f) := Finset.disjoint_left.mpr fun x hx hy =>
    (hs x).mp hx |>.not_ge ((hs' x).mp hy).le
  have hfull : S ∪ S.image f = univ := by
    ext x
    rw [mem_union,hs,hs',iff_true_intro (mem_univ _),iff_true]
    exact lt_or_gt_of_ne (ne x)
  have hsize : S.card = 5 := by
    have hq := card_union_of_disjoint hdis
    rw [hfull,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at hq
    omega
  let rep (x : Pt) := if x < f x then x else f x
  have hrep (x) : rep x ∈ S := by
    unfold rep
    split
    · exact (hs x).mpr (by assumption)
    · exact (hfs x).mpr (by rename_i hh;exact lt_of_le_of_ne (le_of_not_gt hh) (ne x).symm)
  let e := Fintype.equivFinOfCardEq (show Fintype.card S = 5 by simpa using hsize)
  obtain ⟨x,y,hxy,heq,had⟩ := h.bad (fun x => e ⟨rep x,hrep x⟩)
  have ee : rep x = rep y := congrArg Subtype.val (e.injective heq)
  unfold rep at ee
  split at ee <;> split at ee
  · exact hxy ee
  · exact had (by rw [ee];exact (M.adj_sub (hf y)).symm)
  · exact had (by rw [← ee];exact M.adj_sub (hf x))
  · exact hxy (inj ee)

structure Pieces (G : SimpleGraph Pt) (U : Finset Pt) (P : Finset (Finset Pt)) : Prop where
  many : U.card + 2 ≤ P.card
  odd : ∀ A ∈ P, Odd A.card
  sep : ∀ A ∈ P, Disjoint A U
  closed : ∀ A ∈ P, ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ U ∨ y ∈ A
  pair : (↑P : Set (Finset Pt)).PairwiseDisjoint id

set_option maxHeartbeats 1800000 in
theorem build (h : Minimal G) : ∃ U P, Pieces G U P := by
  obtain ⟨u,hu⟩ := exists_isTutteViolator (fun M hm => no_pairing h M hm)
    (by simp [Pt, Nat.card_eq_fintype_card];exact ⟨5,rfl⟩)
  let T := (⊤ : G.Subgraph).deleteVerts u
  let J := T.coe
  let F (c : J.ConnectedComponent) := c.supp.toFinset.image (fun x => x.val)
  have hv : T.verts = uᶜ := by ext;simp [T]
  have hc : u.ncard < J.oddComponents.ncard := hu
  have hpar : Odd J.oddComponents.ncard ↔ Odd u.ncard := by
    rw [J.odd_ncard_oddComponents]
    rw [Nat.card_coe_set_eq,hv]
    exact Set.odd_ncard_compl_iff (by simp [Pt,Nat.card_eq_fintype_card];exact ⟨5,rfl⟩) u
  have he : u.ncard + 2 ≤ J.oddComponents.ncard := by
    simp only [Nat.odd_iff] at hpar
    omega
  have hm (c : J.ConnectedComponent) (x : Pt) :
      x ∈ F c ↔ ∃ v : T.verts, v ∈ c.supp ∧ v.val = x := by
    simp [F]
  have diff {a b : J.ConnectedComponent} {v} (ha : v ∈ F a) (hb : v ∈ F b) : a=b := by
    obtain ⟨x,hx,rfl⟩ := (hm a _).mp ha
    obtain ⟨y,hy,hyx⟩ := (hm b _).mp hb
    have hh : y=x := Subtype.ext hyx
    subst y
    exact ((a.mem_supp_iff _).mp hx).symm.trans ((b.mem_supp_iff _).mp hy)
  have hsize (a : J.ConnectedComponent) : (F a).card = a.supp.ncard := by
    unfold F
    rw [card_image_of_injective _ Subtype.val_injective,← Set.ncard_eq_toFinset_card']
  let B := J.oddComponents.toFinset
  have hodd (a) (ha : a ∈ B) : Odd (F a).card := by
    rw [hsize]
    have he : a ∈ J.oddComponents := Set.mem_toFinset.mp ha
    exact he
  refine ⟨u.toFinset,B.image F,?_,?_,?_,?_,?_⟩
  · have hinj : Set.InjOn F (↑B : Set J.ConnectedComponent) := by
      intro a ha b _ hab
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (F a).card by obtain ⟨t,ht⟩ := hodd a ha;omega)
      exact diff hv (hab ▸ hv)
    rw [card_image_of_injOn hinj,← Set.ncard_eq_toFinset_card']
    unfold B
    rw [← Set.ncard_eq_toFinset_card']
    exact he
  · intro A hA
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    exact hodd a ha
  · intro A hA
    obtain ⟨a,_,rfl⟩ := mem_image.mp hA
    apply Finset.disjoint_left.mpr
    intro v h'
    obtain ⟨x,hx,rfl⟩ := (hm a _).mp h'
    have ht : x.val ∈ uᶜ := Set.ext_iff.mp hv x.val |>.mp x.property
    exact fun hxu => ht (Set.mem_toFinset.mp hxu)
  · intro A hA v h' y hadj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hA
    obtain ⟨x,hx,rfl⟩ := (hm a _).mp h'
    by_cases hy : y ∈ u
    · exact Or.inl (Set.mem_toFinset.mpr hy)
    let z : T.verts := ⟨y,by rw [hv]; exact hy⟩
    have hj : J.Adj x z := by
      change T.Adj x.val y
      have hx : x.val ∈ uᶜ := Set.ext_iff.mp hv x.val |>.mp x.property
      simp [T,hadj,hy,show x.val ∉ u from hx]
    exact Or.inr ((hm a _).mpr ⟨z,(a.mem_supp_congr_adj hj).mp hx,rfl⟩)
  · intro A hA B hB hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hA
    obtain ⟨b,_,rfl⟩ := mem_image.mp hB
    exact Finset.disjoint_left.mpr fun _ ha hb => hne (congrArg F (diff ha hb))

end SparseCut

/- The two possible shapes of the cut -/

namespace SparseCut
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph Pt} {P : Finset (Finset Pt)} {U : Finset Pt}

noncomputable def deg (G : SimpleGraph Pt) (x : Pt) := (univ.filter (G.Adj x)).card

set_option maxHeartbeats 1800000 in
theorem small_removed (h : Minimal G) (ha : ∀ x, ∃ y, G.Adj x y) (cut : Pieces G U P)
    (hsize : U.card + (∑ a ∈ P, a.card) ≤ 10) :
    U.card ≤ 1 ∧ ∀ a ∈ P, a.card ≠ 1 := by
  let S := P.filter fun a => a.card=1
  let I := S.biUnion id
  have he : I.card=S.card := by
    have hs : (↑S : Set (Finset Pt)).PairwiseDisjoint id :=
      fun _ hx _ hy => cut.pair (mem_filter.mp hx).1 (mem_filter.mp hy).1
    unfold I
    rw [card_biUnion hs]
    calc
      _ = ∑ _a ∈ S, 1 := sum_congr rfl fun a ha => (mem_filter.mp ha).2
      _ = _ := by simp
  have hNU : neighbors G I ⊆ U := by
    intro y hy
    obtain ⟨x,hx,had⟩ := mem_N.mp hy
    obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp hx
    obtain ⟨hp,hc⟩ := mem_filter.mp ha
    rcases cut.closed a hp x hxa y had with hu|hm
    · exact hu
    · exact (had.ne (Finset.card_le_one.mp hc.le x hxa y hm)).elim
  have hIU : Disjoint I U := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (cut.sep a (mem_filter.mp ha).1) hxa hu
  have hs : S.card=0 ∨ S.card < U.card := by
    by_cases h0 : I.Nonempty
    · have ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y :=
        fun x hx y hy had => Finset.disjoint_left.mp hIU hy (hNU (mem_N.mpr ⟨x,hx,had⟩))
      exact Or.inr (he ▸ (expand h ha I ind h0).trans_le (card_le_card hNU))
    · left
      rw [← he,not_nonempty_iff_eq_empty.mp h0,card_empty]
  have low : (∑ _a ∈ P, (3:Nat)) ≤ ∑ a ∈ P, (a.card + if a.card=1 then 2 else 0) := by
    refine sum_le_sum fun a hA => ?_
    obtain ⟨j,hj⟩ := cut.odd a hA
    split <;> omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const] at low
  simp only [smul_eq_mul] at low
  change P.card * 3 ≤ _ + S.card * 2 at low
  have := cut.many
  refine ⟨by omega,?_⟩
  intro a ha' heq
  have : 0 < S.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha',heq⟩⟩
  omega

set_option maxHeartbeats 1800000 in
theorem internal_bound (h : Minimal G) (ha : ∀ x, ∃ y, G.Adj x y)
    (cut : Pieces G U P) (A) (hA : A ∈ P) (x : Pt) (hx : x ∈ A) (hn : A.card ≠ 1) :
    2 ≤ deg G x ∧ deg G x + 2 ≤ A.card + U.card := by
  let N := univ.filter (G.Adj x)
  have hN (v : Pt) : v ∈ N ↔ G.Adj x v := by simp [N]
  obtain ⟨y,hy⟩ := ha x
  obtain ⟨t,ht,hxt,_⟩ := sep h x y hy
  have hlow : 2 ≤ N.card := by
    have hsub : ({t,y} : Finset Pt) ⊆ N := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact (hN _).mpr hxt
      · exact (hN _).mpr hy
    simpa [ht] using card_le_card hsub
  have hsub : N ⊆ A ∪ U := by
    intro v hv
    exact mem_union.mpr (cut.closed A hA x hx v ((hN v).mp hv)).symm
  have h2 : 2 < A.card := by obtain ⟨j,hj⟩ := cut.odd A hA; omega
  obtain ⟨z,hz,hxz⟩ : ∃ z ∈ A, x ≠ z := by
    by_contra! hh
    have hle : A ⊆ {x} := fun z hza => mem_singleton.mpr (hh z hza).symm
    have := card_le_card hle
    rw [card_singleton] at this
    omega
  obtain ⟨b,hb,hbx,hbn⟩ : ∃ b ∈ A ∪ U, b ≠ x ∧ b ∉ N := by
    by_cases had : G.Adj x z
    · obtain ⟨b,hb,had',hnot⟩ := sep h z x had.symm
      exact ⟨b,mem_union.mpr (cut.closed A hA z hz b had').symm,hb,fun v => hnot ((hN _).mp v)⟩
    · exact ⟨z,mem_union_left _ hz,hxz.symm,fun v => had ((hN _).mp v)⟩
  have sub : insert b (insert x N) ⊆ A ∪ U :=
    insert_subset hb (insert_subset (mem_union_left _ hx) hsub)
  have hh := (card_le_card sub).trans (card_union_le A U)
  rw [card_insert_of_notMem (by simp [hbx,hbn]),card_insert_of_notMem
    (show x ∉ N by rw [hN];simp)] at hh
  exact ⟨hlow,hh⟩

set_option maxHeartbeats 1800000 in
theorem shape (h : Minimal G) (ha : ∀ x, ∃ y, G.Adj x y) :
    (∀ x, deg G x ≤ 3) ∨ ∃ u, ∀ x ≠ u, deg G x ≤ 2 := by
  obtain ⟨U,P,cut⟩ := build h
  let B := P.biUnion id
  have he : B.card = ∑ A ∈ P, A.card := card_biUnion cut.pair
  have hd : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    obtain ⟨A,hA,hx'⟩ := mem_biUnion.mp hh
    exact Finset.disjoint_left.mp (cut.sep A hA) hx' hx
  have hsize := card_le_univ (U ∪ B)
  rw [card_union_of_disjoint hd,he,Fintype.card_fin] at hsize
  obtain ⟨hu,hn⟩ := small_removed h ha cut hsize
  let k := if U.card=0 then 5 else 3
  have low (A) (hA : A ∈ P) : k ≤ A.card := by
    obtain ⟨j,hj⟩ := cut.odd A hA
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨h1,h2⟩ := internal_bound h ha cut A hA x hx (hn _ hA)
    unfold k;split <;> omega
  have lo : (∑ _A ∈ P, k) ≤ ∑ A ∈ P, A.card := sum_le_sum low
  rw [sum_const,smul_eq_mul] at lo
  have l : U.card + P.card*k = 10 := by
    have := cut.many
    unfold k at *
    split at lo <;> simp_all only [ite_true,ite_false] <;> omega
  have full : U ∪ B = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_union_of_disjoint hd,he,card_univ,Fintype.card_fin];omega)
  have high (x) (hx : x ∉ U) : deg G x + 2 ≤ k + U.card := by
    obtain ⟨A,hA,hx'⟩ := mem_biUnion.mp
      (show x ∈ B from (mem_union.mp (show x ∈ U ∪ B by rw [full];simp)).resolve_left hx)
    have hle : A.card ≤ k := by
      by_contra! hb
      have hlt : (∑ _a ∈ P, k) < ∑ a ∈ P, a.card := sum_lt_sum low ⟨A,hA,hb⟩
      rw [sum_const,smul_eq_mul] at hlt
      omega
    have := (internal_bound h ha cut A hA _ hx' (hn _ hA)).2
    omega
  by_cases h0 : U.card=0
  · left
    intro x
    have := high x (by rw [card_eq_zero.mp h0];simp)
    simp only [k,h0,ite_true] at this
    omega
  · obtain ⟨u,hU⟩ := card_eq_one.mp (show U.card = 1 by omega)
    right
    refine ⟨u,fun x hx => ?_⟩
    have := high x (by simp [hU,hx])
    simp only [k,if_neg h0] at this
    omega

end SparseCut

/- Packed residual degree computation and graph enumeration -/

namespace GSearch

def pc : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => pc n (x >>> 1) + (x &&& 1)

def sel : Nat → Nat → List Nat
  | 0, d => if d == 0 then [0] else []
  | t+1,d => sel t d ++ if d == 0 then [] else (sel t (d-1)).map (· + 2^t)

def follow (x e : Nat) := e ^^^ (e &&& (x ^^^ (x >>> 1)))

def ordered (x e : Nat) := (x &&& e &&& (x >>> 1)) == (x &&& e)


def spread : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m => (spread k (m>>>1) <<< 4)+(m &&& 1)

def lit {α : Type} (n : Nat) (f : Nat → α) : α := Nat.casesOn n (f 0) (fun k => f (Nat.succ k))

def enumS : Nat → Nat → Nat → Nat → List Nat
  | 0,_,_,_ => [0]
  | k+1,r,e,b =>
    let E := e % 2^(k-1)
    let d := r >>> (4*k)
    let t := r % 2^(4*k)
    (sel k d).flatMap fun m =>
      if decide (m ≤ b) && ordered m E then
        let b' := if e.testBit (k-1) then m % 2^(k-1) else 2^k
        let R := t-spread k m
        (if spread k m ≤ t then
          (lit R fun a => lit (follow m E) fun c => lit b' fun t => enumS k a c t).map fun y => m + (y <<< 10)
         else [])
      else []
end GSearch

namespace GSearch

def before (X : Nat → Nat) (k : Nat) : List Nat := (List.range k).reverse.map X
def rest (X : Nat → Nat) (i l : Nat) : List Nat := (List.range' i l).map X

@[simp] theorem before_zero (X : Nat → Nat) : before X 0 = [] := rfl

@[simp] theorem before_succ (X : Nat → Nat) (k : Nat) :
    before X (k+1) = X k :: before X k := by
  simp [before, List.range_succ]

@[simp] theorem before_len (X : Nat → Nat) (k : Nat) : (before X k).length = k := by
  simp [before]

@[simp] theorem rest_zero (X : Nat → Nat) (i : Nat) : rest X i 0 = [] := rfl

@[simp] theorem rest_succ (X : Nat → Nat) (i l : Nat) :
    rest X i (l+1) = X i :: rest X (i+1) l := by
  simp [rest,List.range']

@[simp] theorem rest_len (X : Nat → Nat) (i l : Nat) : (rest X i l).length = l := by
  simp [rest]

set_option maxHeartbeats 1800000 in
theorem before_rev (X : Nat → Nat) (n : Nat) : (before X n).reverse = rest X 0 n := by
  simp [before,rest,List.range_eq_range']

set_option maxHeartbeats 1800000 in
theorem rest_get (X : Nat → Nat) {i n : Nat} (hi : i < n) :
    (rest X 0 n)[i]? = some (X i) := by
  simp [rest,hi]

set_option maxHeartbeats 1800000 in
theorem bit0 (x : Nat) :
    (x &&& 1) = if x.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_zero, Nat.div_one, decide_eq_true_eq]
  split <;> omega

set_option maxHeartbeats 1800000 in
theorem bitdbl (x y : Nat) (h : y < 2) (j : Nat) :
    (2 * x + y).testBit (j+1) = x.testBit j := by
  rw [show j+1=1+j by omega, ← Nat.testBit_shiftRight]
  simp [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by decide : 0 < 2) x y,
    Nat.div_eq_of_lt h]

set_option maxHeartbeats 1800000 in
theorem pc_add (s t x : Nat) : pc (s+t) x = pc s x + pc t (x >>> s) := by
  induction s generalizing x with
  | zero => simp [pc]
  | succ s ih =>
    rw [Nat.succ_add,pc,pc,ih, ← Nat.shiftRight_add]
    rw [show 1+s=s+1 by omega]
    omega

set_option maxHeartbeats 1800000 in
theorem pc_mod (s x : Nat) : pc s (x % 2^s) = pc s x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    rw [pc,pc, bit0, bit0, Nat.testBit_mod_two_pow]
    have he : (x % 2^(s+1)) >>> 1 = (x >>> 1) % 2^s := by
      simp only [Nat.shiftRight_eq_div_pow, pow_one, pow_succ 2 s]
      rw [Nat.mod_mul_left_div_self]
    rw [he,ih]
    simp

set_option maxHeartbeats 1800000 in
theorem sel_mem {x k : Nat} (hx : x < 2^k) : x ∈ sel k (pc k x) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this,sel,pc]
  | succ k ih =>
    rw [pc_add, pc, pc, Nat.and_one_is_mod, zero_add,
      Nat.shiftRight_eq_div_pow,sel,List.mem_append]
    by_cases he : x < 2^k
    · left; simpa [Nat.div_eq_of_lt he] using ih he
    · right
      rw [pow_succ] at hx
      have hx' : x / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod : x % 2^k = x-2^k := by
        have h := Nat.mod_add_div x (2^k)
        rw [hx'] at h
        omega
      have hm := ih (Nat.mod_lt x (Nat.pow_pos (by decide) : 0 < 2^k))
      rw [pc_mod,hmod] at hm
      simp only [hx', show (1:Nat)%2=1 by decide, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, beq_iff_eq, if_false, Nat.add_sub_cancel, List.mem_map]
      exact ⟨_,hm,by omega⟩

def Keeps (X : Nat → Nat) (i e : Nat) : Prop :=
  ∀ j, e.testBit j → ∀ l < i, (X l).testBit j = (X l).testBit (j+1)

set_option maxHeartbeats 1800000 in
theorem keeps_next {X : Nat → Nat} {i e : Nat} (h : Keeps X i e) :
    Keeps X (i+1) (follow (X i) e) := by
  intro j hj l hl
  simp only [follow, Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
    show 1+j=j+1 by omega] at hj
  have he : e.testBit j := by
    cases ha : e.testBit j <;> simp_all only [Bool.false_and, Bool.false_xor, Bool.false_eq_true]
  by_cases hil : l = i
  · subst l
    cases ha : (X i).testBit j <;> cases hb : (X i).testBit (j+1) <;>
      simp_all
  · exact h j he l (by omega)

set_option maxHeartbeats 1800000 in
theorem ordered_of {x e : Nat} (h : ∀ j, e.testBit j → x.testBit j → x.testBit (j+1)) :
    ordered x e = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,show 1+j=j+1 by omega]
  cases hx : x.testBit j <;> cases he : e.testBit j <;> simp [*]

set_option maxHeartbeats 1800000 in
theorem mono_bit {x y i : Nat} (h : x ≤ y)
    (hh : ∀ j > i, x.testBit j = y.testBit j) (hx : x.testBit i) : y.testBit i := by
  have e : x >>> (i+1) = y >>> (i+1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact hh _ (by omega)
  rw [Nat.shiftRight_add,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at e
  have hm : x / 2^i ≤ y / 2^i := Nat.div_le_div_right h
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hx ⊢
  omega

end GSearch

/- Degree order and comparison of adjacent columns -/

namespace GSearch

def opts (n : Nat) := if n == 10 then [0,2,3,4] else []

def degrees (n : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | l+1, d => (opts n).flatMap fun x =>
    if d ≤ x then (degrees n l x).map (x :: ·) else []

def same (d : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let v := d.length-1-k
    let u := if d[v-1]? == d[v]? then 2^k else 0
    u ||| same d k

structure OrderedGraph (n : Nat) (X D : Nat → Nat) : Prop where
  optsD : ∀ i < n, D i ∈ opts n
  sorted : ∀ i, i+1 < n → D i ≤ D (i+1)
  bound : ∀ i < n, X i < 2^n
  diag : ∀ i < n, (X i).testBit (n-1-i) = false
  symm : ∀ i < n, ∀ j < n, (X i).testBit (n-1-j) = (X j).testBit (n-1-i)
  pop : ∀ i < n, pc n (X i) = D i
  pair : ∀ i, i+1 < n → D i = D (i+1) →
    X (i+1) ≤ X i + 2^(n-2-i) * (if (X i).testBit (n-2-i) then 1 else 0)

variable {n : Nat} {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem degree_mem (g : OrderedGraph n X D) (l i d : Nat)
    (h : i+l=n) (hd : i < n → d ≤ D i) : rest D i l ∈ degrees n l d := by
  induction l generalizing i d with
  | zero => simp [rest,degrees]
  | succ l ih =>
    rw [rest_succ,degrees,List.mem_flatMap]
    refine ⟨D i,g.optsD i (by omega),?_⟩
    rw [if_pos (hd (by omega)), List.mem_map]
    exact ⟨_,ih (i+1) (D i) (by omega) (g.sorted i),rfl⟩

set_option maxHeartbeats 1800000 in
theorem same_test (d : List Nat) (j k : Nat) (h : (same d k).testBit j) :
    d[d.length-1-j-1]? = d[d.length-1-j]? := by
  induction k with
  | zero => simp [same] at h
  | succ k ih =>
    rw [same,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i he
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        subst k
        exact beq_iff_eq.mp he
      · simp at h
    · exact ih h

set_option maxHeartbeats 1800000 in
theorem split_word (x k i : Nat) (h : x.testBit k = false) :
    ((x >>> (k+1)) <<< (k+1)) + x % 2^k = x ∧
    pc (i+(k+1)) x = pc i (x >>> (k+1)) + pc k (x % 2^k) := by
  have h0 : (x >>> k) % 2 = 0 := by
    rw [← Nat.and_one_is_mod,bit0,Nat.testBit_shiftRight,Nat.add_zero,h]
    rfl
  constructor
  · rw [Nat.shiftLeft_eq, Nat.shiftRight_add,Nat.shiftRight_eq_div_pow, pow_one]
    have e : (x >>> k)/2*2=x>>>k := by omega
    rw [pow_succ,Nat.mul_comm (2^k), ← Nat.mul_assoc, e,Nat.shiftRight_eq_div_pow,
      Nat.mul_comm,Nat.div_add_mod]
  · rw [Nat.add_comm i,pc_add,pc_add,pc,pc,Nat.and_one_is_mod,h0,pc_mod]
    omega

set_option maxHeartbeats 1800000 in
theorem mark_bit (x i j : Nat) (hx : x.testBit i = false) (hne : j ≠ i) :
    (x+2^i).testBit j = x.testBit j := by
  let a := x >>> (i+1)
  let b := x % 2^i
  have hb : b < 2^i := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hp : 2^(i+1) * a + b = x := by
    rw [Nat.mul_comm, ← Nat.shiftLeft_eq]
    exact (split_word x i 0 hx).1
  rw [← hp, Nat.add_assoc, Nat.testBit_two_pow_mul_add _ (by rw [pow_succ];omega),
    Nat.testBit_two_pow_mul_add _ (by rw [pow_succ];omega), ← Nat.or_two_pow_eq_add_of_lt hb,
    Nat.testBit_or,Nat.testBit_two_pow]
  simp [Ne.symm hne]

def EqualD (D : Nat → Nat) (n e : Nat) :=
  ∀ j < n-1, e.testBit j → D (n-2-j) = D (n-1-j)

set_option maxHeartbeats 1800000 in
theorem desc (g : OrderedGraph n X D) (i k e : Nat) (hi : n=i+(k+1))
    (hd : EqualD D n e) (he : Keeps X i e) :
    ordered (X i) (e % 2^(k-1)) = true := by
  apply ordered_of
  intro j hj hx
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hj
  let a := n-2-j
  let b := n-1-j
  have hab : a+1=b := by unfold a b; omega
  have hi' : i < a := by unfold a; omega
  have hb : b < n := by unfold b; omega
  have ht : n-1-b = j := by unfold b; omega
  have hu : n-1-a = j+1 := by unfold a; omega
  have hs : (X b + 2^j) ≤ (X a + 2^(j+1)) := by
    have heq : D a = D (a+1) := by rw [hab];exact hd j (by omega) hj.2
    have hp := g.pair a (by omega) heq
    rw [hab,show n-2-a=j by omega] at hp
    rw [pow_succ]
    split at hp <;> omega
  have hma : (X a).testBit (j+1)=false := hu ▸ g.diag a (by omega)
  have hmb : (X b).testBit j=false := ht ▸ g.diag b (by omega)
  rw [← hu,g.symm _ (by omega) _ (by omega)]
  rw [← ht,g.symm _ (by omega) _ (by omega)] at hx
  rw [← mark_bit _ _ _ hma (by omega)]
  refine mono_bit hs ?_ ?_
  · intro r hr
    rw [mark_bit _ _ _ hmb (by omega), mark_bit _ _ _ hma (by omega)]
    by_cases hn : r < n
    · let l := n-1-r
      have hl : l < i := by unfold l; omega
      have hh := he j hj.2 l hl
      rw [← hu,← ht,g.symm _ (by omega) _ (by omega)] at hh
      rw [g.symm l (by omega) _ (by omega),show n-1-l=r by unfold l; omega] at hh
      exact hh
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (g.bound b hb)
            (Nat.pow_le_pow_right (by decide) (show n ≤ r by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (g.bound a (by omega))
            (Nat.pow_le_pow_right (by decide) (show n ≤ r by omega)))]
  · rw [mark_bit _ _ _ hmb (by omega)]; exact hx

end GSearch

namespace GSearch
variable {n : Nat} {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem same_start (D : Nat → Nat) (n : Nat) :
    EqualD D n (same (rest D 0 n) (n-1)) := by
  intro j hj he
  have hs := same_test _ _ _ he
  rw [rest_len, rest_get D (by omega), rest_get D (by omega)] at hs
  rw [show n-2-j=n-1-j-1 by omega]
  exact Option.some.inj hs

set_option maxHeartbeats 1800000 in
theorem follow_eqD {e x : Nat} (h : EqualD D n e) : EqualD D n (follow x e) := by
  intro j hj he
  apply h j hj
  cases hn : e.testBit j
  · simp [follow,hn] at he
  · rfl

end GSearch

/- Updating the residual degrees by the selected bits -/

namespace GSearch

set_option maxHeartbeats 1800000 in
theorem lit_apply {α : Type} (n : Nat) (f : Nat → α) : lit n f = f n := by cases n <;> rfl

def pile : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | k+1,f => (pile k (fun j => f (j+1)) <<< 4) + f 0

set_option maxHeartbeats 1800000 in
theorem pile_top (k : Nat) (f : Nat → Nat) :
    pile (k+1) f = 2^(4*k)*f k + pile k f := by
  induction k generalizing f with
  | zero => simp [pile]
  | succ k ih =>
    rw [pile,ih, pile, Nat.shiftLeft_eq,Nat.shiftLeft_eq, Nat.mul_succ 4 k, pow_add]
    simp only [Nat.add_mul, Nat.add_assoc]
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm _ (2^4)]

set_option maxHeartbeats 1800000 in
theorem pile_lt (k : Nat) (f : Nat → Nat) (h : ∀ j < k, f j < 16) : pile k f < 2^(4*k) := by
  induction k generalizing f with
  | zero => simp [pile]
  | succ k ih =>
    have ht := ih (fun j => f (j+1)) (fun j hj => h _ (by omega))
    have h0 := h 0 (by omega)
    rw [pile,Nat.shiftLeft_eq, Nat.mul_succ 4 k,pow_add]
    omega

set_option maxHeartbeats 1800000 in
theorem pile_eq {f g : Nat → Nat} {k : Nat} (h : ∀ j < k, f j = g j) : pile k f = pile k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pile_top,pile_top,h k (by omega),ih (fun j hj => h _ (by omega))]

set_option maxHeartbeats 1800000 in
theorem plus_mask {f g : Nat → Nat} {k m : Nat}
    (h : ∀ j < k, f j = g j + if m.testBit j then 1 else 0) :
    pile k f = pile k g + spread k m := by
  induction k generalizing f g m with
  | zero => rfl
  | succ k ih =>
    have hh : pile k (fun j => f (j+1)) = pile k (fun j => g (j+1)) + spread k (m>>>1) := by
      apply ih
      intro j hj
      rw [Nat.testBit_shiftRight, Nat.add_comm 1, h _ (by omega)]
    rw [pile,pile,spread, bit0,hh, h 0 (by omega)]
    simp only [Nat.shiftLeft_eq]
    omega

def residual (X : Nat → Nat) (n k : Nat) :=
  pile k fun j => pc k (X (n-1-j))

def packD (d : List Nat) :=
  pile d.length fun j => d[d.length-1-j]?.getD 0

def upper (X : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (X (n-1-k) % 2^k) + (upper X n k <<< 10)

variable {n : Nat} {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem self_packed (g : OrderedGraph n X D) :
    residual X n n = packD (rest D 0 n) := by
  unfold packD residual
  rw [rest_len]
  apply pile_eq
  intro j hj
  rw [g.pop _ (by omega),rest_get _ (by omega), Option.getD_some]

set_option maxHeartbeats 1800000 in
theorem pc_le (k x) : pc k x ≤ k := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [pc,Nat.and_one_is_mod]
    have := ih (x >>> 1)
    omega

set_option maxHeartbeats 1800000 in
theorem update (g : OrderedGraph n X D) (hn : n ≤ 10) (i k : Nat) (hi : n=i+(k+1)) :
    let r := residual X n (k+1)
    let m := X i % 2^k
    r >>> (4*k) = pc k m ∧ r % 2^(4*k) = residual X n k + spread k m := by
  let f j := pc (k+1) (X (n-1-j))
  have htop : residual X n (k+1) = 2^(4*k) * pc k (X i) + pile k f := by
    have hz := g.diag i (by omega)
    rw [show n-1-i=k by omega] at hz
    rw [residual,pile_top, show n-1-k=i by omega]
    have hpc : pc (k+1) (X i) = pc k (X i) := by
      rw [pc_add,pc,pc,bit0,Nat.testBit_shiftRight, Nat.add_zero,hz];simp
    rw [hpc]
  have hlt : pile k f < 2^(4*k) := pile_lt _ _ (fun j hj => Nat.lt_of_le_of_lt (pc_le (k+1) _) (by omega))
  dsimp only
  rw [htop, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hlt, Nat.add_zero, pc_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  refine ⟨rfl,plus_mask ?_⟩
  intro j hj
  unfold f
  rw [pc_add,pc,pc,bit0,Nat.testBit_shiftRight,Nat.add_zero,
    Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
    ← show n-1-i=k by omega,g.symm (n-1-j) (by omega) i (by omega),
    show n-1-(n-1-j)=j by omega,zero_add]

end GSearch

/- Coverage of every admissible ordered graph -/

namespace GSearch
variable {n : Nat} {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem top_mod (x k : Nat) :
    x % 2^(k+1) = x % 2^k + 2^k * (if x.testBit k then 1 else 0) := by
  have h := Nat.mod_add_div (x % 2^(k+1)) (2^k)
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : k ≤ k+1)),pow_succ,
    Nat.mul_comm (2^k) 2,Nat.mod_mul_left_div_self, ← Nat.and_one_is_mod,bit0] at h
  simpa only [pow_succ, Nat.mul_comm 2 (2^k),← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_zero] using h.symm

set_option maxHeartbeats 1800000 in
theorem suffix_bound (g : OrderedGraph n X D) (i k e : Nat) (hi : n=i+(k+2))
    (hd : EqualD D n e) (he : Keeps X i e) (h : e.testBit k) :
    X (i+1) % 2^k ≤ X i % 2^k := by
  have hs : n-1-i=k+1 := by omega
  have ht : n-1-(i+1)=k := by omega
  have hpre : X i >>> (k+2) = X (i+1) >>> (k+2) := by
    apply Nat.eq_of_testBit_eq;intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    by_cases hj : k+2+j<n
    · let l := n-1-(k+2+j)
      have hl : l < i := by unfold l;omega
      have hz := he k h l hl
      rw [← hs,← ht,g.symm _ (by omega) _ (by omega),g.symm l (by omega) i (by omega),
        show n-1-l=k+2+j by unfold l;omega] at hz
      exact hz.symm
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (g.bound _ (by omega))
            (Nat.pow_le_pow_right (by decide) (show n≤k+2+j by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (g.bound (i+1) (by omega))
            (Nat.pow_le_pow_right (by decide) (show n≤k+2+j by omega)))]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at hpre
  have hd' := hd k (by omega) h
  rw [show n-2-k=i by omega,show n-1-k=i+1 by omega] at hd'
  have hp := g.pair i (by omega) hd'
  rw [show n-2-i=k by omega] at hp
  have hm : (X (i+1)).testBit (k+1) = (X i).testBit k := by
    rw [← hs,g.symm _ (by omega) _ (by omega),ht]
  have hx := Nat.mod_add_div (X i) (2^(k+2))
  have hy := Nat.mod_add_div (X (i+1)) (2^(k+2))
  have dx := g.diag i (by omega)
  have dy := g.diag (i+1) (by omega)
  rw [hs] at dx
  rw [ht] at dy
  rw [top_mod,top_mod,dx,hpre] at hx
  rw [top_mod,top_mod,hm,dy] at hy
  cases hh : (X i).testBit k <;>
    simp only [hh, Bool.false_eq_true, if_false,if_true,Nat.mul_zero,Nat.mul_one,
      pow_succ 2 k] at hx hy hp <;> omega

set_option maxHeartbeats 1800000 in
theorem lower_e (x k e : Nat) :
    follow (x % 2^k) (e % 2^(k-1)) = follow x (e % 2^(k-1)) ∧
    ordered (x % 2^k) (e % 2^(k-1)) = ordered x (e % 2^(k-1)) := by
  have he : ∀ j, (e % 2^(k-1)).testBit j → j+1 < k := by
    intro j hj
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hj;omega
  constructor
  · apply Nat.eq_of_testBit_eq;intro j
    simp only [follow,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow x]
    by_cases hj : (e % 2^(k-1)).testBit j
    · have := he j hj
      rw [decide_eq_true (show j<k by omega),decide_eq_true (show 1+j<k by omega)]
      simp
    · simp [hj]
  · unfold ordered
    have hm : (x % 2^k) &&& (e % 2^(k-1)) = x &&& (e % 2^(k-1)) := by
      apply Nat.eq_of_testBit_eq;intro j
      rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_mod_two_pow]
      by_cases hj : (e % 2^(k-1)).testBit j
      · have := he j hj
        simp [show j<k by omega]
      · simp [hj]
    rw [hm]
    have h : (x &&& (e % 2^(k-1))) &&& ((x % 2^k)>>>1) =
        (x &&& (e % 2^(k-1))) &&& (x>>>1) := by
      apply Nat.eq_of_testBit_eq;intro j
      simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow x]
      by_cases hj : (e % 2^(k-1)).testBit j
      · have := he j hj
        simp [show 1+j<k by omega]
      · simp [hj]
    rw [h]

set_option maxHeartbeats 1800000 in
theorem packed_mem (g : OrderedGraph n X D) (hn : n ≤ 10) (i l e b : Nat)
    (hi : n=i+l) (hd : EqualD D n e) (he : Keeps X i e)
    (hb : 0 < l → X i % 2^(l-1) ≤ b) :
    upper X n l ∈ enumS l (residual X n l) e b := by
  induction l generalizing i e b with
  | zero => simp [upper,enumS]
  | succ k ih =>
    obtain ⟨hdg,hs⟩ := update g hn i k hi
    rw [upper,enumS,hdg,List.mem_flatMap]
    let m := X i % 2^k
    let E := e % 2^(k-1)
    refine ⟨m,sel_mem (Nat.mod_lt _ (Nat.pow_pos (by decide))),?_⟩
    have hor : ordered m E = true := (lower_e (X i) k e).2.trans (desc g _ _ _ hi hd he)
    have hle : m ≤ b := hb (by omega)
    have hd' : EqualD D n E := by
      intro j hj hv
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hv
      exact hd j hj hv.2
    have he' : Keeps X i E := by
      intro j hv
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hv
      exact he j hv.2
    let b' := if e.testBit (k-1) then m % 2^(k-1) else 2^k
    have hb' (hk : 0<k) : X (i+1) % 2^(k-1) ≤ b' := by
      unfold b' m
      split
      · rename_i hv
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : k-1 ≤ k))]
        exact suffix_bound g _ _ _ (by omega) hd he hv
      · exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide) : 0<2^(k-1))))
          (Nat.pow_le_pow_right (by decide) (by omega))
    have hpass : upper X n k ∈ enumS k (residual X n k) (follow m E) b' := by
      rw [(lower_e _ _ _).1]
      exact ih (i+1) _ _ (by omega) (follow_eqD hd') (keeps_next he') hb'
    rw [show n-1-k=i by omega]
    unfold E at hor
    change _ = residual X n k + spread k m at hs
    simp only [hor,decide_eq_true hle,Bool.and_true,ite_true,hs,
      Nat.le_add_left,Nat.add_sub_cancel,lit_apply,List.mem_map]
    exact ⟨_,hpass,rfl⟩

end GSearch

/- Incidence rows with prescribed intersections -/

namespace GSearch

def matchCell (x h b : Nat) : Bool :=
    let q := x &&& h
    if b == 1 then q == 0 else q != 0 && (q &&& (q-1)) == 0

def candidates (d : Nat) : Nat → List Nat → List Nat
  | _, [] => sel 12 d
  | p, h::xs => (lit (p >>> 1) fun p' => candidates d p' xs).filter (fun x => matchCell x h (p &&& 1))

def checkI (f : List Nat → Bool) : List Nat → List Nat → Nat → Nat → Bool
  | [], xs, _, _ => f xs
  | g::gs, xs, budget, e =>
    let p := g >>> (gs.length+1)
    (List.range (budget+1)).all fun q =>
      (lit p fun u => candidates (q+3) u xs).all fun x =>
        if ordered x e then
          checkI f gs (x::xs) (budget-q) (follow x e)
        else true

end GSearch

namespace GSearch

def charge3 (R : Nat → Nat) (i : Nat) := pc 12 (R i) - 3

structure OrderedRows (n : Nat) (X R : Nat → Nat) : Prop where
  bound : ∀ i < n, R i < 2^12
  sz : ∀ i < n, 3 ≤ pc 12 (R i)
  budget : (rest (charge3 R) 0 n).sum ≤ 1
  fits : ∀ i < n, ∀ j < i,
    matchCell (R i) (R j) (if (X i).testBit (n-1-j) then 1 else 0) = true
  cols : ∀ i < n, ∀ j < 11, (∀ l < i, (R l).testBit j = (R l).testBit (j+1)) →
    (R i).testBit j → (R i).testBit (j+1)

variable {n : Nat} {X R : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem good_row (h : OrderedRows n X R) (i : Nat) (hi : i < n) (l : Nat) (hl : l ≤ i) :
    R i ∈ candidates (pc 12 (R i)) (X i >>> (n-l)) (before R l) := by
  induction l with
  | zero => rw [before_zero, candidates]; exact sel_mem (h.bound _ hi)
  | succ l ih =>
    rw [before_succ, candidates,lit_apply, List.mem_filter, ← Nat.shiftRight_add,
      show n-(l+1)+1=n-l by omega,bit0,Nat.testBit_shiftRight,Nat.add_zero,
      show n-(l+1)=n-1-l by omega]
    exact ⟨ih (by omega),h.fits i hi l hl⟩

set_option maxHeartbeats 1800000 in
theorem rows_transfer (h : OrderedRows n X R) (f : List Nat → Bool)
    (i l b e : Nat) (hi : n=i+l) (he : Keeps R i e)
    (he' : ∀ j, e.testBit j → j<11) (hb : (rest (charge3 R) i l).sum ≤ b)
    (hc : checkI f (rest X i l) (before R i) b e = true) : f (before R n) = true := by
  induction l generalizing i b e with
  | zero =>
    rw [hi,Nat.add_zero];simpa [checkI] using hc
  | succ k ih =>
    rw [rest_succ,List.sum_cons] at hb
    rw [rest_succ,checkI] at hc
    simp only [rest_len] at hc
    have hq := List.all_eq_true.mp hc (charge3 R i) (List.mem_range.mpr (by omega))
    have hri := good_row h i (by omega) i (Nat.le_refl _)
    rw [show n-i=k+1 by omega] at hri
    have hd : charge3 R i + 3 = pc 12 (R i) := Nat.sub_add_cancel (h.sz i (by omega))
    rw [hd,lit_apply] at hq
    have hq' := List.all_eq_true.mp hq _ hri
    have ord : ordered (R i) e = true :=
      ordered_of (fun j hj => h.cols i (by omega) j (he' j hj) (he j hj))
    refine ih (i+1) (b-charge3 R i) (follow (R i) e) (by omega) (keeps_next he) ?_ (by omega) ?_
    · intro j hj
      apply he' j
      cases hn : e.testBit j
      · simp [follow,hn] at hj
      · rfl
    · rw [before_succ]
      simpa only [ord,if_true] using hq'

set_option maxHeartbeats 1800000 in
theorem reduce_rows (h : OrderedRows n X R) (f : List Nat → Bool)
    (hc : checkI (fun xs => f xs.reverse) (rest X 0 n) [] (1) 2047 = true) :
    f (rest R 0 n) = true := by
  have he : ∀ j, (2047:Nat).testBit j → j < 11 := by
    intro j hj
    rw [show (2047:Nat)=2^11-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hj
    exact hj
  have h := rows_transfer h (fun xs => f xs.reverse) 0 n _ _ (by omega)
    (by intro j hj l hl; omega) he h.budget hc
  simpa only [before_rev] using h

end GSearch

/- Finite set masks and binary words -/

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e761725bb7931d359f92eb5ad2a2397f61c2f67/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.lean (via LTS Wiki)

namespace SmallCritical

open Finset
open scoped Classical

abbrev V := Fin 13
abbrev Block := Finset V
abbrev Space := Finset Block
abbrev Mask := BitVec 12
abbrev Rows (n : ℕ) := Fin n → Mask

def code (A : Finset (Fin 13)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode12 (mask : Nat) : Finset (Fin 13) :=
  univ.filter (fun i => mask.testBit i.val)

set_option maxHeartbeats 1800000 in
theorem testBit_code_nat (A : Finset (Fin 13)) (j : Nat) :
    (code A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [code]
  | @insert a A ha ih =>
    rw [show code (insert a A) = 2 ^ a.val ||| code A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

set_option maxHeartbeats 1800000 in
theorem testBit_code (A : Finset (Fin 13)) (i : Fin 13) :
    (code A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_code_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

set_option maxHeartbeats 1800000 in
theorem code_lt_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 12) :
    code A < 4096 := by
  change code A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => simp [code]
  | @insert a A ha ih =>
    rw [show code (insert a A) = 2 ^ a.val ||| code A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

set_option maxHeartbeats 1800000 in
theorem decode12_code (A : Finset (Fin 13)) : decode12 (code A) = A := by
  ext i; simp [decode12, testBit_code]

set_option maxHeartbeats 1800000 in
theorem code_injective : Function.Injective code := by
  intro A B eq; simpa only [decode12_code] using congrArg decode12 eq

set_option maxHeartbeats 1800000 in
theorem code_inter (A B : Finset (Fin 13)) : code (A ∩ B) = code A &&& code B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_code_nat, testBit_code_nat, testBit_code_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

set_option maxHeartbeats 1800000 in
theorem code_eq_zero (A : Finset (Fin 13)) : code A = 0 ↔ A = ∅ := by
  have zero : code (∅ : Finset (Fin 13)) = 0 := rfl
  rw [← zero, code_injective.eq_iff]

set_option maxHeartbeats 1800000 in
theorem inter12_nonzero_iff (A B : Finset (Fin 13)) :
    (code A &&& code B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← code_inter, ne_eq, code_eq_zero, nonempty_iff_ne_empty]


def mask (A : Block) : Mask := BitVec.ofNat 12 (code A)
def Small (A : Block) : Prop := ∀ x ∈ A, x.val < 12

set_option maxHeartbeats 1800000 in
theorem nat_mask {A : Block} (h : Small A) : (mask A).toNat = code A :=
  Nat.mod_eq_of_lt (code_lt_of_dom h)

set_option maxHeartbeats 1800000 in
theorem bit_number (n j : ℕ) :
    (if n.testBit j then 1 else 0 : ℕ) = n / 2^j % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split <;> omega

set_option maxHeartbeats 1800000 in
theorem expand_bits (n x : ℕ) (h : x < 2 ^ n) :
    ∑ i ∈ range n, (if x.testBit i then 2^i else 0 : ℕ) = x := by
  induction n generalizing x with
  | zero => simp at h; simp [h]
  | succ n ih =>
    have h' : x / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    rw [sum_range_succ']
    have hsum :
        (∑ i ∈ range n, (if x.testBit (i + 1) then 2^(i + 1) else 0 : ℕ)) =
          (x / 2) * 2 := by
      conv => rhs; lhs; rw [← ih _ h']
      rw [sum_mul]
      simp [Nat.testBit_succ, pow_succ, ite_mul]
    rw [hsum]
    have hlow := bit_number x 0
    simp only [pow_zero, Nat.div_one] at hlow ⊢
    omega

set_option maxHeartbeats 1800000 in
theorem weight_eq (A : Block) :
    code A = ∑ i : V, (if i ∈ A then 2^i.val else 0 : ℕ) := by
  have h : code A < 2 ^ 13 := by
    induction A using Finset.induction_on with
    | empty => simp [code]
    | @insert a A ha ih =>
      rw [show code (insert a A) = 2 ^ a.val ||| code A from fold_insert ha]
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt) ih
  conv => lhs; rw [← expand_bits 13 _ h, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp only [testBit_code]

set_option maxHeartbeats 1800000 in
theorem sum_cpop (x : Mask) (k : ℕ) :
    x.cpopNatRec k 0 =
      ∑ i ∈ range k, (if x.getLsbD i then 1 else 0 : ℕ) := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [sum_range_succ, BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq,
      ih, zero_add]
    cases x.getLsbD k <;> simp

set_option maxHeartbeats 1800000 in
theorem pop_mask {A : Block} (h : Small A) :
    (mask A).cpop.toNat = A.card := by
  rw [BitVec.toNat_cpop, sum_cpop]
  have h12 : (mask A).getLsbD 12 = false := by simp
  have hr :
      (∑ i ∈ range 13, (if (mask A).getLsbD i then 1 else 0 : ℕ)) = A.card := by
    rw [← Fin.sum_univ_eq_sum_range]
    have he (i : V) : (mask A).getLsbD i.val = true ↔ i ∈ A := by
      change (mask A).toNat.testBit i.val = true ↔ i ∈ A
      rw [nat_mask h, testBit_code]
    simp only [he, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  rw [show 13 = 12 + 1 by rfl, sum_range_succ, h12] at hr
  simpa using hr

set_option maxHeartbeats 1800000 in
theorem inter_mask {A B : Block} (hA : Small A) (hB : Small B) :
    (mask A &&& mask B).toNat = code (A ∩ B) := by
  rw [BitVec.toNat_and, nat_mask hA, nat_mask hB, code_inter]

set_option maxHeartbeats 1800000 in
theorem inter_nonempty {A B : Block} (hA : Small A) (hB : Small B) :
    (mask A &&& mask B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [ne_eq, ← BitVec.toNat_inj, inter_mask hA hB, show (0:Mask).toNat = 0 by rfl, code_eq_zero, nonempty_iff_ne_empty]

def weight {n : ℕ} (i : Fin n) : ℕ := 2 ^ (n-1-i.val)

def word {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, weight i * (if b i then 1 else 0 : ℕ)

open GSearch

set_option maxHeartbeats 1800000 in
theorem word_succ {n : ℕ} (b : Fin (n+1) → Bool) :
    word b = 2 * word (fun i : Fin n => b i.castSucc) + (if b (Fin.last n) then 1 else 0) := by
  unfold word
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    have he : weight i.castSucc = weight i * 2 := by
      unfold weight
      rw [Fin.val_castSucc, show n + 1 - 1 - i.val = n - 1 - i.val + 1 by omega, pow_succ]
    rw [he];ring
  · simp [weight]

set_option maxHeartbeats 1800000 in
theorem word_bound {n : ℕ} (b : Fin n → Bool) : word b < 2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have := ih (fun i => b i.castSucc)
    rw [word_succ,pow_succ];split <;> omega

set_option maxHeartbeats 1800000 in
theorem word_bit {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    (word b).testBit (n-1-i.val) = b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [word_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last,show n+1-1-n=0 by omega,Nat.testBit_zero]
      cases b (Fin.last n) <;> simp
    · rw [Fin.val_castSucc,show n+1-1-j.val=n-1-j.val+1 by omega,bitdbl _ _ (by split <;> omega)]
      exact ih _ j

set_option maxHeartbeats 1800000 in
theorem word_pc {n : ℕ} (b : Fin n → Bool) :
    pc n (word b) = ∑ i, (if b i then 1 else 0 : ℕ) := by
  induction n with
  | zero => simp [pc]
  | succ n ih =>
    rw [word_succ,pc,Fin.sum_univ_castSucc,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,pow_one]
    have h : (if b (Fin.last n) then 1 else 0 : Nat) < 2 := by split <;> omega
    have e := ih (fun i => b i.castSucc)
    rw [Nat.mul_add_div (by decide : 0 < 2),Nat.div_eq_of_lt h, Nat.add_zero,e]
    congr 1;omega

set_option maxHeartbeats 1800000 in
theorem pc_mask (A : Block) (h : Small A) : pc 12 (code A) = A.card := by
  have eq (x k : Nat) : pc k x = ∑ i ∈ range k, (if x.testBit i then 1 else 0 : ℕ) := by
    induction k generalizing x with
    | zero => simp [pc]
    | succ k ih =>
      rw [pc,ih,bit0,sum_range_succ']
      simp only [Nat.testBit_shiftRight,Nat.add_comm 1]
  rw [eq,← pop_mask h, BitVec.toNat_cpop,sum_cpop]
  apply sum_congr rfl
  intro i _
  change _ = if (mask A).toNat.testBit i then 1 else 0
  rw [nat_mask h]

def natExt {n : Nat} (a : Fin n → Nat) (i : Nat) := if h : i<n then a ⟨i,h⟩ else 0

@[simp] theorem ext_val {n : Nat} (a : Fin n → Nat) (i : Fin n) : natExt a i.val = a i := by
  simp [natExt]

set_option maxHeartbeats 1800000 in
theorem ext_bound {n : Nat} (a : Fin n → Nat) {i : Nat} (hi : i<n) :
    natExt a i = a ⟨i,hi⟩ := by simp [natExt,hi]

end SmallCritical

/- Relabeling equal-degree vertices -/

namespace SmallCritical

open Finset
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem swap_terms {n : ℕ} (w f : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) :
    (∑ a, w a * f (Equiv.swap i j a)) + w i * f i + w j * f j =
      (∑ a, w a * f a) + w i * f j + w j * f i := by
  have hji : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have hep : (∑ a ∈ ((univ : Finset (Fin n)).erase i).erase j, w a * f (Equiv.swap i j a)) =
      ∑ a ∈ ((univ : Finset (Fin n)).erase i).erase j, w a * f a := by
    refine sum_congr rfl fun a ha => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hji,
      ← add_sum_erase _ (fun a => w a * f a) (mem_univ i),
      ← add_sum_erase _ (fun a => w a * f a) hji,
      hep, Equiv.swap_apply_left, Equiv.swap_apply_right]
  omega

set_option maxHeartbeats 1800000 in
theorem sym_swap {n : ℕ} (w : Fin n → ℕ) (R : Fin n → Fin n → ℕ)
    (hs : ∀ i j, R i j = R j i) (hd : ∀ i, R i i = 0)
    (i j : Fin n) (hw : w i = 2 * w j) (hp : 0 < w j)
    (hb : (∑ u, w u * ∑ v, w v * R (Equiv.swap i j u) (Equiv.swap i j v)) ≤
      ∑ u, w u * ∑ v, w v * R u v) :
    (∑ v, w v * R j v) ≤ (∑ v, w v * R i v) + w j * R i j := by
  let a := fun u => ∑ v, w v * R u v
  let b := fun u => ∑ v, w v * R u (Equiv.swap i j v)
  have hne : i ≠ j := fun he => by have := congrArg w he; omega
  have h1 := swap_terms w a hne
  have h2 := swap_terms w b hne
  have cb : (∑ u, w u * b u) = ∑ u, w u * a (Equiv.swap i j u) := by
    simp only [b,a,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hs v, Nat.mul_left_comm]
  change (∑ u, w u * b (Equiv.swap i j u)) ≤ ∑ u, w u * a u at hb
  rw [cb] at h2
  have h3 : w i * a j + w j * a i + w i * b j + w j * b i ≤
      w i * a i + w j * a j + w i * b i + w j * b j := by omega
  have h4 : a j + b j ≤ a i + b i := by
    rw [hw] at h3
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith
  have hi := swap_terms w (R i) hne
  have hj := swap_terms w (R j) hne
  change b i + w i * R i i + w j * R i j = a i + w i * R i j + w j * R i i at hi
  change b j + w i * R j i + w j * R j j = a j + w i * R j j + w j * R j i at hj
  rw [hd,hw,Nat.mul_assoc] at hi
  rw [hd,hs j i,hw,Nat.mul_assoc] at hj
  simp only [Nat.mul_zero, Nat.add_zero,Nat.mul_assoc] at hi hj
  change a j ≤ a i + w j * R i j
  omega

def miss (A B : Block) := decide (A ≠ B ∧ ¬ (A ∩ B).Nonempty)

set_option maxHeartbeats 1800000 in
theorem miss_comm (A B : Block) : miss A B = miss B A := by
  simp [miss,inter_comm,ne_comm]

set_option maxHeartbeats 1800000 in
theorem miss_self (A : Block) : miss A A = false := by simp [miss]

def noNbr (C : Space) (x : C) : ℕ := ∑ y : C, (if miss x.val y.val then 1 else 0 : ℕ)

def graph {n : ℕ} {C : Space} (a : Fin n ≃ C) (i : Fin n) :=
  word (fun j => miss (a i).val (a j).val)

set_option maxHeartbeats 1800000 in
theorem ordered_labels {n : ℕ} {C : Space} (hc : C.card = n) :
    ∃ a : Fin n ≃ C, Monotone (fun i => noNbr C (a i)) ∧
      ∀ i j : Fin n, j.val = i.val+1 → noNbr C (a i) = noNbr C (a j) →
        graph a j ≤ graph a i + weight j * (if miss (a i).val (a j).val then 1 else 0) := by
  let a₀ := (Fintype.equivFinOfCardEq (show Fintype.card C = n by simpa using hc)).symm
  let cmp := fun i => noNbr C (a₀ i)
  let ok := fun a : Fin n ≃ C => Monotone (fun i => noNbr C (a i))
  let pool := (univ : Finset (Fin n ≃ C)).filter ok
  have hne : pool.Nonempty := by
    exact ⟨(Tuple.sort cmp).trans a₀,mem_filter.mpr ⟨mem_univ _,Tuple.monotone_sort cmp⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image pool (fun a => ∑ i, weight i * graph a i) hne
  have hok := (mem_filter.mp ha).2
  refine ⟨a,hok,?_⟩
  intro i j hij he
  have hperm : ok ((Equiv.swap i j).trans a) := by
    have heq : (fun t => noNbr C (a (Equiv.swap i j t))) = (fun t => noNbr C (a t)) := by
      ext t
      by_cases hi : t = i
      · simpa [hi] using he.symm
      by_cases hj : t = j
      · simpa [hj] using he
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    change Monotone (fun t => noNbr C (a (Equiv.swap i j t)))
    rw [heq]
    exact hok
  let R := fun u v => if miss (a u).val (a v).val then 1 else 0
  refine sym_swap weight R ?_ ?_ i j ?_ ?_
    (hmax ((Equiv.swap i j).trans a) (mem_filter.mpr ⟨mem_univ _,hperm⟩))
  · intro u v;unfold R;rw [miss_comm]
  · intro u;simp [R,miss_self]
  · unfold weight
    rw [show n-1-i.val=n-1-j.val+1 by omega,pow_succ,Nat.mul_comm]
  · exact Nat.pow_pos (by decide)

end SmallCritical

namespace SmallCritical
open Finset

abbrev Edge (n : ℕ) := Fin n × Fin n
open GSearch

def meet {n : Nat} (X : List Nat) (p : Edge n) :=
  !((X[p.1.val]?.getD 0).testBit (n-1-p.2.val))

structure Rules (n : Nat) (X : List Nat) : Prop where
  impossible : ∀ c : Fin n → Fin 5, ∃ i j, i < j ∧ c i = c j ∧ meet X (i,j)
  clique : ∀ U : Finset (Fin n), U.card = 6 →
    ∃ i ∈ U, ∃ j ∈ U, i < j ∧ meet X (i,j) = false

end SmallCritical

/- Ordering point columns -/

namespace SmallCritical
open Finset
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem exchange {α : Type} [DecidableEq α] [Fintype α] (w f : α → ℕ)
    (i j : α) (h : w j < w i)
    (hm : (∑ a, w a * f (Equiv.swap i j a)) ≤ ∑ a, w a * f a) : f j ≤ f i := by
  have hij : i ≠ j := fun he => h.ne (congrArg w he.symm)
  have hji : j ∈ (univ : Finset α).erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hep : (∑ a ∈ ((univ : Finset α).erase i).erase j, w a * f (Equiv.swap i j a)) =
      ∑ a ∈ ((univ : Finset α).erase i).erase j, w a * f a := by
    refine sum_congr rfl fun a ha => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hji,
      ← add_sum_erase _ (fun a => w a * f a) (mem_univ i),
      ← add_sum_erase _ (fun a => w a * f a) hji,
      hep, Equiv.swap_apply_left, Equiv.swap_apply_right] at hm
  by_contra! hf
  have p : (0:ℤ) < ((w i:ℤ) - w j) * ((f j:ℤ) - f i) :=
    mul_pos (by omega) (by omega)
  have hm' : w i * f j + w j * f i ≤ w i * f i + w j * f j := by omega
  zify at hm'
  linarith

def labelled {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) (i : Fin n) : Block :=
  (a i).val.map e.toEmbedding

def total {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) : ℕ :=
  ∑ i, weight i * code (labelled a e i)

def contribution {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) (j : V) : ℕ :=
  ∑ i, weight i * (if j ∈ labelled a e i then 1 else 0 : ℕ)

set_option maxHeartbeats 1800000 in
theorem col_total {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) :
    total a e = ∑ j : V, 2^j.val * contribution a e j := by
  simp only [total, contribution, weight_eq, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp [Nat.mul_comm]

open GSearch

set_option maxHeartbeats 1800000 in
theorem canonical {n : ℕ} {C : Space} (a : Fin n ≃ C) (hs : (C.biUnion id).card ≤ 12) :
    ∃ e : Equiv.Perm V, (∀ i, Small (labelled a e i)) ∧
      ∀ j k : Fin 12, j < k →
        contribution a e j.castSucc ≤ contribution a e k.castSucc := by
  classical
  have hx : ∃ x : V, x ∉ C.biUnion id := by
    by_contra! h
    have := card_le_card (s := univ) (t := C.biUnion id) (fun x _ => h x)
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨x,hx⟩ := hx
  let pool := (univ : Finset (Equiv.Perm V)).filter (fun e => e x = 12)
  have hne : pool.Nonempty := by
    exact ⟨Equiv.swap x 12,mem_filter.mpr ⟨mem_univ _,Equiv.swap_apply_left _ _⟩⟩
  obtain ⟨e,hgood,hbest⟩ := exists_max_image pool (total a) hne
  have he : e x = 12 := (mem_filter.mp hgood).2
  have hsmall : ∀ i, Small (labelled a e i) := by
    intro i v hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    change (e y).val < 12
    have hne : e y ≠ 12 := by
      intro h
      have heq := e.injective (h.trans he.symm)
      exact hx (mem_biUnion.mpr ⟨(a i).val,(a i).property, heq ▸ hy⟩)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e y).isLt) (fun hz => hne (Fin.ext hz))
  refine ⟨e,hsmall,?_⟩
  · intro j k hjk
    let p := Equiv.swap k.castSucc j.castSucc
    have hpx : (e.trans p) x = 12 := by
      simp only [Equiv.trans_apply, he, p]
      rw [Equiv.swap_apply_of_ne_of_ne (fun hz => k.isLt.ne (congrArg Fin.val hz.symm)) (fun hz => j.isLt.ne (congrArg Fin.val hz.symm))]
    have h := hbest (e.trans p) (mem_filter.mpr ⟨mem_univ _,hpx⟩)
    change total a (e.trans p) ≤ total a e at h
    rw [col_total, col_total] at h
    have hperm : ∀ z, contribution a (e.trans p) z = contribution a e (p z) := by
      intro z
      simp only [contribution, labelled, mem_map_equiv, Equiv.symm_trans_apply, p, Equiv.symm_swap]
    simp only [hperm] at h
    exact exchange (fun y : V => 2 ^ y.val) (contribution a e) k.castSucc j.castSucc
      (Nat.pow_lt_pow_right (by decide) hjk) h

def paint (C : Space) : Prop :=
  ∃ c : Block → Fin 5, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

structure Critical (C : Space) : Prop where
  sz : ∀ b ∈ C, 3 ≤ b.card ∧ b.card ≤ 5
  linear : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1
  support : (C.biUnion id).card ≤ 12
  cost : (∑ b ∈ C, (b.card * (b.card - 1) / 2 - 1)) ≤ 23
  noSix : ¬ ∃ K ⊆ C, K.card = 6 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty
  bad : ¬ paint C
  minimal : ∀ D ⊂ C, paint D

set_option maxHeartbeats 1800000 in
theorem card_normal {n : ℕ} {C : Space} (hc : Critical C) (a : Fin n ≃ C) :
    3 * (∑ i, (a i).val.card) ≤ 23 + 7 * n := by
  have h := hc.cost
  rw [← sum_attach] at h
  change (∑ b : C, (b.1.card * (b.1.card - 1) / 2 - 1)) ≤ 23 at h
  rw [← a.sum_comp] at h
  have hle : (∑ i, 3 * (a i).val.card) ≤
      ∑ i, ((a i).val.card * ((a i).val.card-1) / 2 - 1 + 7) := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨h1,h2⟩ := hc.sz (a i).val (a i).property
    generalize (a i).val.card = q at *
    have hq : q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl | rfl | rfl <;> decide
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hle
  omega

set_option maxHeartbeats 1800000 in
theorem label_inter (A B : Block) (e : Equiv.Perm V) :
    A.map e.toEmbedding ∩ B.map e.toEmbedding = (A ∩ B).map e.toEmbedding := by
  ext x
  simp only [mem_inter, mem_map_equiv]


set_option maxHeartbeats 1800000 in
theorem graph_bit {n : ℕ} {C : Space} (a : Fin n ≃ C) (i j : Fin n) :
    (graph a i).testBit (n-1-j.val) = miss (a i).val (a j).val :=
  word_bit _ j

set_option maxHeartbeats 1800000 in
theorem graph_pc {n : ℕ} {C : Space} (a : Fin n ≃ C) (i : Fin n) :
    pc n (graph a i) = noNbr C (a i) := by
  unfold graph noNbr
  rw [word_pc,← a.sum_comp]

set_option maxHeartbeats 1800000 in
theorem graph_meet {n : ℕ} {C : Space} (a : Fin n ≃ C) (i j : Fin n) (hne : i ≠ j) :
    meet (rest (natExt (graph a)) 0 n) (i,j) = true ↔ ((a i).val ∩ (a j).val).Nonempty := by
  have hx : (a i).val ≠ (a j).val := fun he => hne (a.injective (Subtype.ext he))
  simp only [meet,rest_get _ i.isLt, Option.getD_some, ext_val,graph_bit]
  simp [miss,hx,nonempty_iff_ne_empty]

set_option maxHeartbeats 1800000 in
theorem col_word {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) (j : Fin 12) :
    word (fun i => (code (labelled a e i)).testBit j.val) = contribution a e j.castSucc := by
  unfold word contribution
  exact sum_congr rfl fun i _ => by
    rw [← show j.castSucc.val = j.val from rfl]
    simp only [testBit_code]

set_option maxHeartbeats 1800000 in
theorem col_order {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V)
    (h : ∀ j k : Fin 12, j < k → contribution a e j.castSucc ≤ contribution a e k.castSucc)
    (i j : Nat) (hi : i<n) (hj : j<11)
    (he : ∀ l < i, (natExt (fun u => code (labelled a e u)) l).testBit j =
      (natExt (fun u => code (labelled a e u)) l).testBit (j+1)) :
      (natExt (fun u => code (labelled a e u)) i).testBit j →
      (natExt (fun u => code (labelled a e u)) i).testBit (j+1) := by
  let J : Fin 12 := ⟨j,by omega⟩
  let K : Fin 12 := ⟨j+1,by omega⟩
  let b := fun (d : Fin 12) (u : Fin n) => (code (labelled a e u)).testBit d.val
  have hl : word (b J) ≤ word (b K) := by
    unfold b
    rw [col_word,col_word]
    exact h J K (by show j<j+1;omega)
  have ht : ∀ t > n-1-i, (word (b J)).testBit t = (word (b K)).testBit t := by
    intro t hti
    by_cases hn : t < n
    · let v : Fin n := ⟨n-1-t,by omega⟩
      rw [show t=n-1-v.val by unfold v;simp;omega,word_bit,word_bit]
      have hx := he v.val (by unfold v;simp;omega)
      rw [ext_val] at hx
      exact hx
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_bound _)
          (Nat.pow_le_pow_right (by decide) (show n ≤ t by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_bound _)
          (Nat.pow_le_pow_right (by decide) (show n ≤ t by omega)))]
  have he' := mono_bit hl ht
  let I : Fin n := ⟨i,hi⟩
  change (word (b J)).testBit (n-1-I.val) → (word (b K)).testBit (n-1-I.val) at he'
  rw [word_bit,word_bit] at he'
  rw [ext_bound _ hi]
  exact he'

end SmallCritical

/- The degree bound and the forbidden degree -/

namespace SmallCritical
open GSearch Finset
open scoped Classical

variable {C : Space} {n : Nat}

set_option maxHeartbeats 1800000 in
theorem restrictions (hc : Critical C) (a : Fin n ≃ C) (hn : n = 10) :
    Rules n (rest (natExt (graph a)) 0 n) ∧ ∀ i, noNbr C (a i) ∈ opts n := by
  let A (i : Fin n) : Block := (a i).val
  have hA (i : Fin n) : A i ∈ C := (a i).property
  have hinj : Function.Injective A := fun _ _ he => a.injective (Subtype.ext he)
  have hbad : ∀ c : Fin n → Fin 5, ∃ i j, i < j ∧ c i = c j ∧ (A i ∩ A j).Nonempty := by
    intro c
    by_contra! h
    apply hc.bad
    refine ⟨fun b => if hb : b ∈ C then c (a.symm ⟨b,hb⟩) else 0, ?_⟩
    intro x hx y hy hxy hmeet
    simp only [dif_pos hx,dif_pos hy]
    let i := a.symm ⟨x,hx⟩
    let j := a.symm ⟨y,hy⟩
    have hi : A i = x := by simp [A,i]
    have hj : A j = y := by simp [A,j]
    have hne : i ≠ j := fun he => hxy (hi.symm.trans ((congrArg A he).trans hj))
    intro he
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hh := h i j hlt he
      rw [hi,hj] at hh
      exact hmeet.ne_empty hh
    · have hh := h j i hgt he.symm
      rw [hj,hi,inter_comm] at hh
      exact hmeet.ne_empty hh
  have force (v : Fin n) : ∃ c : Fin n → Fin 5,
      (∀ j ≠ v, ∀ k ≠ v, j ≠ k → (A j ∩ A k).Nonempty → c j ≠ c k) ∧
      ∀ t, ∃ j ≠ v, (A v ∩ A j).Nonempty ∧ c j = t := by
    obtain ⟨c,hc'⟩ := hc.minimal (C.erase (A v)) (erase_ssubset (hA v))
    have pro (j) (hj : j ≠ v) (k) (hk : k ≠ v) (hne : j ≠ k) (hm : (A j ∩ A k).Nonempty) :
        c (A j) ≠ c (A k) :=
      hc' _ (mem_erase.mpr ⟨hinj.ne hj,hA _⟩) _ (mem_erase.mpr ⟨hinj.ne hk,hA _⟩) (hinj.ne hne) hm
    refine ⟨fun x => c (A x),pro,?_⟩
    intro t
    obtain ⟨j,k,hjk,heq,hadj⟩ := hbad (fun x => if x = v then t else c (A x))
    by_cases hjv : j = v
    · subst j
      rw [if_pos rfl, if_neg hjk.ne'] at heq
      exact ⟨k,hjk.ne',hadj,heq.symm⟩
    by_cases hkv : k = v
    · subst k
      rw [if_neg hjv,if_pos rfl] at heq
      rw [inter_comm] at hadj
      exact ⟨j,hjk.ne,hadj,heq⟩
    rw [if_neg hjv,if_neg hkv] at heq
    exact (pro j hjv k hkv hjk.ne hadj heq).elim
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c
    obtain ⟨i,j,hij,hc',hh⟩ := hbad c
    exact ⟨i,j,hij,hc',(graph_meet a i j hij.ne).mpr hh⟩
  · intro U hU
    by_contra! h
    apply hc.noSix
    refine ⟨U.image A, image_subset_iff.mpr (fun i _ => hA i), ?_, ?_⟩
    · rw [card_image_of_injective U hinj,hU]
    · intro x hx y hy hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne (congrArg A e)) with hlt|hgt
      · exact (graph_meet a _ _ hlt.ne).mp (by simpa using h i hi j hj hlt)
      · rw [inter_comm]
        exact (graph_meet a _ _ hgt.ne).mp (by simpa using h j hj i hi hgt)
  · intro i
    let B := univ.filter (fun j => miss (A i) (A j) = true)
    have eq : noNbr C (a i) = B.card := by
      unfold noNbr
      rw [← a.sum_comp]
      simp [B,A]
    have hB (j : Fin n) : j ∈ B ↔ i ≠ j ∧ ¬ (A i ∩ A j).Nonempty := by
      simp [B,miss,hinj.eq_iff]
    have hi : i ∉ B := fun h => (hB i).mp h |>.1 <| rfl
    let N := (univ : Finset (Fin n)) \ insert i B
    have hN : 5 ≤ N.card := by
      obtain ⟨c,_,hf⟩ := force i
      have h : (univ : Finset (Fin 5)) ⊆ N.image c := by
        intro t _
        obtain ⟨j,hji,hm,hc'⟩ := hf t
        have hj : j ∉ B := fun h => ((hB j).mp h).2 hm
        exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,by simp [hji,hj]⟩,hc'⟩
      simpa using (card_le_card h).trans card_image_le
    have hle : B.card + 6 ≤ n := by
      unfold N at hN
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_insert_of_notMem hi] at hN
      omega
    have hne : B.card ≠ 1 := by
      intro h
      obtain ⟨j,hj⟩ := card_eq_one.mp h
      have hij := (hB j).mp (by rw [hj];simp)
      obtain ⟨c,hc',hf⟩ := force j
      obtain ⟨k,hkj,hm,he⟩ := hf (c i)
      have hik : i ≠ k := by
        intro he'
        subst k
        exact hij.2 (by rw [inter_comm];exact hm)
      have hki : (A i ∩ A k).Nonempty := by
        by_contra hh
        exact hkj (mem_singleton.mp (hj ▸ (hB k).mpr ⟨hik,hh⟩))
      exact hc' i hij.1 k hkj hik hki he.symm
    rw [eq]
    subst n
    have h : B.card = 0 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide

set_option maxHeartbeats 1800000 in
theorem graph_normal (hc : Critical C) (hn : n = 10) (hc' : C.card = n) :
    ∃ a : Fin n ≃ C, ∃ D, OrderedGraph n (natExt (graph a)) D ∧
      Rules n (rest (natExt (graph a)) 0 n) := by
  obtain ⟨a,ha,hp⟩ := ordered_labels hc'
  obtain ⟨hr,ho⟩ := restrictions hc a hn
  let d : Fin n → Nat := fun i => noNbr C (a i)
  refine ⟨a,natExt d,?_,hr⟩
  constructor
  · intro i hi;rw [ext_bound _ hi];exact ho _
  · intro i hi;rw [ext_bound _ (by omega : i<n),ext_bound _ hi];exact ha (by show i ≤ i+1;omega)
  · intro i hi;rw [ext_bound _ hi];exact word_bound _
  · intro i hi
    rw [ext_bound _ hi,graph_bit a _ ⟨i,hi⟩,miss_self]
  · intro i hi j hj
    rw [ext_bound _ hi,ext_bound _ hj,graph_bit a _ ⟨j,hj⟩,graph_bit a _ ⟨i,hi⟩,miss_comm]
  · intro i hi;rw [ext_bound _ hi,ext_bound _ hi]; exact graph_pc a _
  · intro i hi hh
    let j : Fin n := ⟨i+1,hi⟩
    let I : Fin n := ⟨i,by omega⟩
    rw [ext_bound _ (by omega : i<n),ext_bound _ hi] at hh
    have h := hp I j rfl hh
    rw [ext_bound _ hi,ext_bound _ (by omega : i<n),show n-2-i=n-1-j.val by unfold j;simp;omega,
      graph_bit _ _ j]
    exact h

end SmallCritical

namespace SmallCritical
open GSearch Finset
open scoped Classical

variable {C : Space} {n : Nat}

set_option maxHeartbeats 1800000 in
theorem rest_sum (X : Nat → Nat) (n : Nat) :
    (rest X 0 n).sum = ∑ i : Fin n, X i.val := by
  rw [← before_rev,List.sum_reverse]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [before_succ,List.sum_cons,Fin.sum_univ_castSucc,ih]
    simp [Nat.add_comm]

set_option maxHeartbeats 1800000 in
theorem cell_ok (hc : Critical C) (a : Fin n ≃ C) (e : Equiv.Perm V)
    (i j : Fin n) (hne : i ≠ j) :
    matchCell (code (labelled a e i)) (code (labelled a e j))
      (if miss (a i).val (a j).val then 1 else 0) = true := by
  have hd : (a i).val ≠ (a j).val := fun he => hne (a.injective (Subtype.ext he))
  unfold matchCell
  rw [← code_inter,labelled,labelled,label_inter]
  by_cases h : ((a i).val ∩ (a j).val).Nonempty
  · have ht : ((a i).val ∩ (a j).val).card ≤ 1 :=
      hc.linear _ (a i).property _ (a j).property hd
    have he : (((a i).val ∩ (a j).val).map e.toEmbedding).card = 1 := by
      rw [card_map]
      have := card_pos.mpr h
      omega
    obtain ⟨x,hx⟩ := card_eq_one.mp he
    have hm : miss (a i).val (a j).val = false := by unfold miss; simp [h,hd]
    have pow : 2^x.val &&& (2^x.val - 1) = (0:Nat) := by
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
    simp [hm,hx,code,pow]
  · have hm : miss (a i).val (a j).val = true := by
      exact decide_eq_true ⟨hd,h⟩
    rw [not_nonempty_iff_eq_empty] at h
    simp [hm,h,code]

set_option maxHeartbeats 1800000 in
theorem matrix_normal (hc : Critical C) (hn : n = 10)
    (a : Fin n ≃ C) : ∃ e : Equiv.Perm V, (∀ i, Small (labelled a e i)) ∧
    OrderedRows n (natExt (graph a)) (natExt (fun i => code (labelled a e i))) := by
  obtain ⟨e,hs,hc'⟩ := canonical a hc.support
  let R := natExt (fun i => code (labelled a e i))
  have he (i : Fin n) : pc 12 (R i.val) = (a i).val.card := by
    unfold R
    rw [ext_val,pc_mask _ (hs i)]
    exact card_map _
  refine ⟨e,hs,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [ext_bound _ hi]
    exact code_lt_of_dom (hs _)
  · intro i hi
    rw [ext_bound _ hi,pc_mask _ (hs _),labelled,card_map]
    exact (hc.sz _ (a ⟨i,hi⟩).property).1
  · rw [rest_sum]
    have h :
        (∑ i : Fin n, charge3 R i.val) + 3*n = ∑ i, (a i).val.card := by
      have hx : 3*n = ∑ _i : Fin n, (3:Nat) := by simp [Nat.mul_comm]
      rw [hx,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold charge3
      rw [he]
      exact Nat.sub_add_cancel (hc.sz _ (a i).property).1
    change (∑ i : Fin n, charge3 R i.val) ≤ 1
    have := card_normal hc a
    omega
  · intro i hi j hj
    let I : Fin n := ⟨i,hi⟩
    let J : Fin n := ⟨j,by omega⟩
    rw [ext_bound _ hi,ext_bound _ (by omega : j<n),ext_bound _ hi,graph_bit _ _ J]
    exact cell_ok hc a e I J (fun h => (show i ≠ j by omega) (congrArg Fin.val h))
  · intro i hi j hj
    exact col_order a e hc' i j hi hj

end SmallCritical

/- The Tutte obstruction and the degree-sum formula on blocks -/

namespace SmallCritical
open GSearch SparseCut Finset
open scoped Classical
variable {C : Space}

def disjointGraph (a : Fin 10 ≃ C) : SimpleGraph Pt where
  Adj i j := miss (a i).val (a j).val = true
  symm := by constructor;intro i j h;rw [miss_comm]; exact h
  loopless := ⟨fun i => by rw [miss_self];simp⟩

set_option maxHeartbeats 1800000 in
theorem min_graph (hc : Critical C) (a : Fin 10 ≃ C)
    (hr : Rules 10 (rest (natExt (graph a)) 0 10)) :
    Minimal (disjointGraph a) := by
  constructor
  · intro c
    obtain ⟨i,j,hij,he,hm⟩ := hr.impossible c
    refine ⟨i,j,hij.ne,he,?_⟩
    unfold meet at hm
    rw [rest_get _ i.isLt,Option.getD_some,ext_val,graph_bit _ _ j] at hm
    change ¬ miss (a i).val (a j).val = true
    simpa using hm
  · intro v
    obtain ⟨c,h⟩ := hc.minimal _ (erase_ssubset (a v).property)
    have hne (i j) (h : i ≠ j) : (a i).val ≠ (a j).val :=
      fun he => h (a.injective (Subtype.ext he))
    refine ⟨fun i => c (a i).val,?_⟩
    intro i hi j hj hij he
    change miss (a i).val (a j).val = true
    refine decide_eq_true ⟨hne _ _ hij,fun hm => ?_⟩
    exact h _ (mem_erase.mpr ⟨hne _ _ hi,(a i).property⟩) _
      (mem_erase.mpr ⟨hne _ _ hj,(a j).property⟩) (hne _ _ hij) hm he

def allowed (d : List Nat) : Bool :=
  d.sum % 2 == 0 && (d[0]? == some 0 || decide (d[9]?.getD 0 ≤ 3) || decide (d[8]?.getD 0 ≤ 2))

def profiles := (degrees 10 10 0).filter allowed

set_option maxHeartbeats 1800000 in
theorem profile_ok (hc : Critical C) (a : Fin 10 ≃ C) {D : Nat → Nat}
    (g : OrderedGraph 10 (natExt (graph a)) D)
    (hr : Rules 10 (rest (natExt (graph a)) 0 10)) : rest D 0 10 ∈ profiles := by
  let G := disjointGraph a
  have hh := min_graph hc a hr
  have hg (i : Fin 10) : D i.val = deg G i := by
    rw [← g.pop _ i.isLt,ext_val,graph_pc]
    unfold noNbr
    rw [← a.sum_comp]
    simp [G,disjointGraph,deg]
  have hatt : (rest D 0 10).sum % 2 = 0 := by
    have hs : (rest D 0 10).sum = ∑ i, G.degree i := by
      rw [rest_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [hg,deg, SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
    rw [hs,G.sum_degrees_eq_twice_card_edges]
    omega
  have hshape : D 0 = 0 ∨ D 9 ≤ 3 ∨ D 8 ≤ 2 := by
    by_cases ha : ∀ x, ∃ y, G.Adj x y
    · rcases shape hh ha with hb|⟨u,hu⟩
      · right;left
        exact (hg 9).trans_le (hb 9)
      · right;right
        by_cases he : (8 : Pt) = u
        · exact (g.sorted 8 (by decide)).trans
            ((hg 9).trans_le (hu 9 (by subst u;decide)))
        · exact (hg 8).trans_le (hu 8 he)
    · push Not at ha
      obtain ⟨x,hx⟩ := ha
      have hz : D x.val=0 := by rw [hg];simp [deg,hx]
      have hs (i) (hi : i<10) : D 0 ≤ D i := by
        induction i with
        | zero => exact le_rfl
        | succ i ih => exact (ih (by omega)).trans (g.sorted i hi)
      left
      have := hs x.val x.isLt
      omega
  apply List.mem_filter.mpr
  refine ⟨degree_mem g 10 0 0 (by decide) (by intro;omega),?_⟩
  simpa only [allowed, hatt,rest_get D (by decide : 0<10), rest_get D (by decide : 9<10),
    rest_get D (by decide : 8<10),Option.getD_some,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,true_and,Option.some.injEq,or_assoc] using hshape

end SmallCritical

/- Screening graphs using verified masks -/

namespace SmallCritical
open GSearch Finset

abbrev Pair := Nat × Nat
abbrev Ten := Fin 10

def idx (i j : Ten) := 10 * i.val + (9-j.val)
def color (z : Nat) (i : Ten) : Fin 5 := Fin.ofNat 5 ((z >>> (3*i.val)) &&& 7)
def six (z : Nat) := univ.filter (fun i : Ten => z.testBit i.val)

def cgood (q : Pair) : Bool := decide
  (∀ i j : Ten, i<j → color q.2 i = color q.2 j → q.1.testBit (idx i j))
def kgood (q : Pair) : Bool := decide
  ((six q.2).card = 6 ∧ ∀ i j : Ten, i<j → i ∈ six q.2 → j ∈ six q.2 → q.1.testBit (idx i j))

structure Screen where
  ds : List (List Nat)
  kc : List Pair
  cc : List Pair
  cases : List Nat

def scan (s : Screen) (x : Nat) : Bool :=
  s.kc.any (fun p => (x &&& p.1) == 0) ||
  s.cc.any (fun p => (x &&& p.1) == p.1) || s.cases.contains x

def Screen.good (s : Screen) : Bool :=
  s.kc.all kgood && s.cc.all cgood &&
  s.ds.all (fun d => (enumS 10 (packD d) (same d 9) 1024).all (scan s))

variable {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem upper_lookup (n l i j : Nat) (hn : n ≤ 10) (hl : l≤n) (hi : i<l)
    (hj : n-l+i < j) (hj' : j<n) :
    (upper X n l).testBit (10*i+(n-1-j)) = (X (n-l+i)).testBit (n-1-j) := by
  induction l generalizing i with
  | zero => omega
  | succ k ih =>
    have ht : X (n-1-k) % 2^k < 2^10 := Nat.lt_of_lt_of_le
      (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [upper, Nat.add_comm, Nat.shiftLeft_eq,Nat.mul_comm,Nat.testBit_two_pow_mul_add _ ht]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,show n-1-j<10 by omega,
        decide_true,Bool.true_and, ite_true,Nat.testBit_mod_two_pow,
        show n-1-j<k by omega,show n-(k+1)=n-1-k by omega]
    | succ i =>
      have hv' : n-(k+1)+(i+1)=n-k+i := by omega
      simp only [show ¬ 10*(i+1)+(n-1-j)<10 by omega,ite_false, hv',
        show 10*(i+1)+(n-1-j)-10=10*i+(n-1-j) by omega]
      exact ih i (by omega) (by omega) (by omega)

set_option maxHeartbeats 1800000 in
theorem upper_idx (i j : Ten) (hij : i<j) :
    (upper X 10 10).testBit (idx i j) = (X i.val).testBit (9-j.val) :=
  by simpa [idx] using upper_lookup (X:=X) 10 10 i.val j.val (by decide) (by decide) i.isLt (by simp; exact (show i.val < j.val from hij)) j.isLt

set_option maxHeartbeats 1800000 in
theorem meet_idx (i j : Ten) (hij : i<j) :
    meet (rest X 0 10) (i,j) = !((upper X 10 10).testBit (idx i j)) := by
  rw [upper_idx _ _ hij,meet,rest_get _ i.isLt]
  rfl

set_option maxHeartbeats 1800000 in
theorem selected (g : OrderedGraph 10 X D) (hr : Rules 10 (rest X 0 10))
    {s : Screen} (h : s.good) (hD : rest D 0 10 ∈ s.ds) : upper X 10 10 ∈ s.cases := by
  obtain ⟨hab,hc⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
  have hm := packed_mem g (by decide) 0 10 _ 1024 rfl (same_start D 10)
    (by intro j hj l hl;omega) (by intro;omega)
  rw [self_packed g] at hm
  have hv : scan s (upper X 10 10) :=
    List.all_eq_true.mp (List.all_eq_true.mp hc _ hD) _ hm
  simp only [scan,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,beq_iff_eq] at hv
  rcases hv with ((⟨q,hq,he⟩ | ⟨q,hq,he⟩) | hh)
  · have hq' := List.all_eq_true.mp ha _ hq
    unfold kgood at hq'
    obtain ⟨hc',hmask⟩ := of_decide_eq_true hq'
    obtain ⟨i,hi,j,hj,hij,hm⟩ := hr.clique _ hc'
    rw [meet_idx i j hij] at hm
    have hh := congrArg (fun y : Nat => y.testBit (idx i j)) he
    simp [hmask _ _ hij hi hj] at hh
    simp [hh] at hm
  · have hq' := List.all_eq_true.mp hb _ hq
    unfold cgood at hq'
    obtain ⟨i,j,hij,hc',hm⟩ := hr.impossible (color q.2)
    rw [meet_idx i j hij] at hm
    have hh := congrArg (fun y : Nat => y.testBit (idx i j)) he
    simp [of_decide_eq_true hq' i j hij hc'] at hh
    simp [hh] at hm
  · exact hh

def lower (g i : Nat) := word (fun j : Ten => g.testBit (10*j.val+(9-i)))


def relabel (z : Nat) (i : Ten) : Ten :=
  Fin.ofNat 10 ((z >>> (4*i.val)) &&& 15)

def readPair (x : Nat) (i j : Ten) :=
  if i < j then x.testBit (idx i j) else x.testBit (idx j i)

def transition (y : Nat) (q : Pair) := decide (
  (∀ i j, relabel q.2 i = relabel q.2 j → i = j) ∧
  ∀ i j, i < j → y.testBit (idx i j) = readPair q.1 (relabel q.2 i) (relabel q.2 j))

set_option maxHeartbeats 1800000 in
theorem readPair_eq {C : Space} (a : Fin 10 ≃ C) (i j : Ten) (hne : i ≠ j) :
    readPair (upper (natExt (graph a)) 10 10) i j = miss (a i).val (a j).val := by
  unfold readPair
  split
  · rename_i h
    rw [upper_idx i j h,ext_val,graph_bit _ _ j]
  · rename_i h
    rw [upper_idx j i (lt_of_le_of_ne (le_of_not_gt h) hne.symm),ext_val,graph_bit _ _ i,miss_comm]

set_option maxHeartbeats 1800000 in
theorem moved {C : Space} (a : Fin 10 ≃ C) {y z : Nat}
    (hq : transition y (upper (natExt (graph a)) 10 10,z)) :
    ∃ b : Fin 10 ≃ C, ∀ R, OrderedRows 10 (natExt (graph b)) R →
      OrderedRows 10 (lower y) R := by
  unfold transition at hq
  obtain ⟨hi,he⟩ := of_decide_eq_true hq
  have h : Function.Injective (relabel z) := fun i j hij => hi i j hij
  let b := (Equiv.ofBijective (relabel z) (Finite.injective_iff_bijective.mp h)).trans a
  refine ⟨b,?_⟩
  intro R hh
  refine ⟨hh.bound,hh.sz,hh.budget,?_,hh.cols⟩
  intro i hi' j hj
  let I : Fin 10 := ⟨i,hi'⟩
  let J : Fin 10 := ⟨j,by omega⟩
  have hu : y.testBit (idx J I) = readPair (upper (natExt (graph a)) 10 10) (relabel z J) (relabel z I) :=
    he J I hj
  rw [readPair_eq a _ _ (h.ne (show J ≠ I from (show J < I from hj).ne)),miss_comm] at hu
  simp only [idx,I,J] at hu
  rw [lower,word_bit _ (⟨j,by omega⟩ : Ten),hu]
  have hf := hh.fits _ hi' _ hj
  rw [ext_bound _ hi',graph_bit _ _ J] at hf
  exact hf

end SmallCritical

/- Transport of configuration witnesses -/

namespace SmallCritical
open Finset

def patterns : List ℕ := [49635042731721260035,86510513106980989955,247964563122999547395,98047049877229417990,381726881606142032899,58858977715303757318,49671071536319059459,61189027580198090246,449835069582656695319,49743176480228130311,61163131882843765015,49662627275306448390,247964563121891268935,243354003013074254851,208775365071974448391,49635054899661125191,238751324180540609687,58908853843435481163,449832831798596364871,51974677105337988871,208764106073910044951,88823114890423069767,88824235217606169347,61152998774587618391,171862736617142515843,449933106726074351110,310222324375056905991,51895837711429821973,349431788630851016755,51905419906803850499,381726864958544443671,162647242647770772359,208770298523397679383,386338515792158882071,95774420909964678221,61144551293205001367,61152994992751473751,243354003003338422807,449832817778816477699,319443444603541338179,162670901943576393350,169715733553825872967,86529656779343738183,240927220283137995339270,212604544966024378348359,1842326097445253346781719,203300490942807332369167]
def target (z : ℕ) : Finset ℕ :=
  ([7,25,97] ++ (List.range 7).map fun j => ((z >>> (12*j)) &&& 4095) ^^^ 7).toFinset

def Covered (C : Space) : Prop :=
  ∃ (e : Equiv.Perm V) (S : Space), S ⊆ C ∧
    20 ≤ ∑ b ∈ S, (b.card * (b.card - 1) / 2 - 1) ∧
    ∃ z ∈ patterns, S.image (fun b => code (b.map e.toEmbedding)) = target z

structure Witness (n : ℕ) where
  rows : Rows n
  perm : V → V
  ids : Finset (Fin n)
  z : ℕ

def Witness.Valid {n : ℕ} (w : Witness n) : Prop :=
  (∀ i j, w.perm i = w.perm j → i = j) ∧
  w.z ∈ patterns ∧
  20 ≤ ∑ i ∈ w.ids, ((w.rows i).cpop.toNat * ((w.rows i).cpop.toNat - 1) / 2 - 1) ∧
  w.ids.image (fun i => code ((decode12 (w.rows i).toNat).image w.perm)) = target w.z

instance witnessDecidable {n : ℕ} (w : Witness n) : Decidable w.Valid := by
  unfold Witness.Valid
  infer_instance

def checkWitness {n : ℕ} (w : Witness n) : Bool := decide w.Valid

def Found {n : ℕ} (r : Rows n) : Prop := ∃ w : Witness n, w.Valid ∧ r = w.rows

set_option maxHeartbeats 1800000 in
theorem Witness.lift {n : ℕ} {C : Space} {a : Fin n ≃ C} {e : Equiv.Perm V}
    (hs : ∀ i, Small (labelled a e i))
    (h : Found (fun i => mask (labelled a e i))) : Covered C := by
  obtain ⟨w,⟨hinj,hz,hq,he⟩,hr⟩ := h
  let p : Equiv.Perm V := Equiv.ofBijective w.perm
    (Finite.injective_iff_bijective.mp (fun i j hij => hinj i j hij))
  let A (i : Fin n) : Block := (a i).val
  have hA : Function.Injective A := fun i j h => a.injective (Subtype.ext h)
  refine ⟨e.trans p, w.ids.image A, image_subset_iff.mpr (fun i _ => (a i).property), ?_,
    w.z, hz, ?_⟩
  · rw [sum_image hA.injOn]
    have heq (i : Fin n) : (w.rows i).cpop.toNat = (A i).card := by
      rw [← hr, pop_mask (hs i)]
      exact card_map _
    simpa only [heq] using hq
  · rw [image_image, ← he]
    apply image_congr
    intro i _
    have heq : decode12 (w.rows i).toNat = labelled a e i := by
      rw [← hr, nat_mask (hs i), decode12_code]
    simp only [heq]
    change code ((a i).val.map (e.trans p).toEmbedding) =
      code (((a i).val.map e.toEmbedding).image w.perm)
    rw [map_eq_image, map_eq_image, image_image]
    rfl

open GSearch

def hit {n : ℕ} (W : List (Witness n)) (S : List Nat) :=
  W.any (fun w => S == (List.ofFn (fun i => (w.rows i).toNat)))

set_option maxHeartbeats 1800000 in
theorem found_of_hit {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V)
    (hs : ∀ i, Small (labelled a e i)) (W : List (Witness n)) (hw : W.all checkWitness)
    (h : hit W (rest (natExt (fun i => code (labelled a e i))) 0 n)) : Covered C := by
  apply Witness.lift hs
  unfold hit at h
  obtain ⟨w,hw',heq⟩ := List.any_eq_true.mp h
  have hw' := List.all_eq_true.mp hw w hw'
  unfold checkWitness at hw'
  refine ⟨w,of_decide_eq_true hw',?_⟩
  funext i
  apply BitVec.eq_of_toNat_eq
  rw [nat_mask (hs i)]
  have he := congrArg (fun l : List Nat => l[i.val]?) (beq_iff_eq.mp heq)
  simp only [rest_get _ i.isLt,ext_val,List.getElem?_ofFn] at he
  simpa using he



structure Packet where
  groups : List (Nat × List Pair)
  ws : List (Witness 10)

def Packet.cases (p : Packet) := p.groups.flatMap (fun g => g.2.map Prod.fst)

def Packet.good (p : Packet) : Bool :=
  p.ws.all checkWitness && p.groups.all (fun g =>
    g.2.all (transition g.1) &&
    checkI (fun xs => hit p.ws xs.reverse) (rest (lower g.1) 0 10) [] 1 2047)

set_option maxHeartbeats 1800000 in
theorem deliver {C : Space} (hc : Critical C) (a : Fin 10 ≃ C)
    {p : Packet} (hp : p.good)
    (hg : upper (natExt (graph a)) 10 10 ∈ p.cases) : Covered C := by
  obtain ⟨hw,hp'⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨⟨y,l⟩,hm,hg'⟩ := List.mem_flatMap.mp hg
  obtain ⟨⟨x,z⟩,hx,he⟩ := List.mem_map.mp hg'
  change x = upper (natExt (graph a)) 10 10 at he
  subst x
  obtain ⟨hq,hc'⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp' _ hm)
  obtain ⟨b,ht⟩ := moved a (List.all_eq_true.mp hq _ hx)
  obtain ⟨e,hs,hR⟩ := matrix_normal hc rfl b
  exact found_of_hit b e hs p.ws hw (reduce_rows (ht _ hR) _ hc')

end SmallCritical

/- Graph certificates grouped by degree profile -/

namespace SmallCritical.Cert
open GSearch

def s0 : Screen :=
  ⟨[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,2],[0,0,0,0,0,0,0,0,0,4],[0,0,0,0,0,0,0,0,2,2],[0,0,0,0,0,0,0,0,2,4],[0,0,0,0,0,0,0,0,3,3],[0,0,0,0,0,0,0,0,4,4],[0,0,0,0,0,0,0,2,2,2],[0,0,0,0,0,0,0,2,2,4],[0,0,0,0,0,0,0,2,3,3],[0,0,0,0,0,0,0,2,4,4],[0,0,0,0,0,0,0,3,3,4],[0,0,0,0,0,0,0,4,4,4],[0,0,0,0,0,0,2,2,2,2],[0,0,0,0,0,0,2,2,2,4],[0,0,0,0,0,0,2,2,3,3],[0,0,0,0,0,0,2,2,4,4],[0,0,0,0,0,0,2,3,3,4],[0,0,0,0,0,0,2,4,4,4],[0,0,0,0,0,0,3,3,3,3],[0,0,0,0,0,0,3,3,4,4],[0,0,0,0,0,0,4,4,4,4],[0,0,0,0,0,2,2,2,2,2],[0,0,0,0,0,2,2,2,2,4],[0,0,0,0,0,2,2,2,3,3],[0,0,0,0,0,2,2,2,4,4],[0,0,0,0,0,2,2,3,3,4],[0,0,0,0,0,2,2,4,4,4],[0,0,0,0,0,2,3,3,3,3],[0,0,0,0,0,2,3,3,4,4],[0,0,0,0,0,2,4,4,4,4],[0,0,0,0,0,3,3,3,3,4],[0,0,0,0,0,3,3,4,4,4],[0,0,0,0,0,4,4,4,4,4],[0,0,0,0,2,2,2,2,2,2],[0,0,0,0,2,2,2,2,2,4],[0,0,0,0,2,2,2,2,3,3],[0,0,0,0,2,2,2,2,4,4],[0,0,0,0,2,2,2,3,3,4],[0,0,0,0,2,2,2,4,4,4],[0,0,0,0,2,2,3,3,3,3],[0,0,0,0,2,2,3,3,4,4],[0,0,0,0,2,2,4,4,4,4],[0,0,0,0,2,3,3,3,3,4],[0,0,0,0,2,3,3,4,4,4],[0,0,0,0,2,4,4,4,4,4],[0,0,0,0,3,3,3,3,3,3],[0,0,0,0,3,3,3,3,4,4],[0,0,0,0,3,3,4,4,4,4],[0,0,0,0,4,4,4,4,4,4],[0,0,0,2,2,2,2,2,2,2],[0,0,0,2,2,2,2,2,2,4],[0,0,0,2,2,2,2,2,3,3],[0,0,0,2,2,2,2,2,4,4],[0,0,0,2,2,2,2,3,3,4],[0,0,0,2,2,2,2,4,4,4],[0,0,0,2,2,2,3,3,3,3],[0,0,0,2,2,2,3,3,4,4],[0,0,0,2,2,2,4,4,4,4],[0,0,0,2,2,3,3,3,3,4],[0,0,0,2,2,3,3,4,4,4],[0,0,0,2,2,4,4,4,4,4],[0,0,0,2,3,3,3,3,3,3],[0,0,0,2,3,3,3,3,4,4],[0,0,0,2,3,3,4,4,4,4],[0,0,0,2,4,4,4,4,4,4],[0,0,0,3,3,3,3,3,3,4],[0,0,0,3,3,3,3,4,4,4],[0,0,0,3,3,4,4,4,4,4],[0,0,0,4,4,4,4,4,4,4],[0,0,2,2,2,2,2,2,2,2],[0,0,2,2,2,2,2,2,2,4],[0,0,2,2,2,2,2,2,3,3],[0,0,2,2,2,2,2,2,4,4],[0,0,2,2,2,2,2,3,3,4],[0,0,2,2,2,2,2,4,4,4]],
   [(9033587592716728,119),(1135047050721,543),(4611686031392190924,207),(4625196817339019676,231),(4436806308324,159),(4611699259811672428,219),(4525589914636724,183),(4503621190504916,175),(2361183241441338661318,399),(2317102008309541274,359),(9033647663473016,123),(17643843338736,63),(2361183248072694667622,411),(4625196847374365020,235),(1125918245602769,559),(1208925819614632466386371,783),(4611699212613235116,215),(1152931400254662057,599),(2271591075596722,311),(2305854004374186410,343),(2251819227236818,303),(2305843020028914122,335),(1180591626215008408997,663),(2361189996834286885270,423),(2305854049427237226,347)],
   [(1212475664944957382197248,613529224),(2368101915054135312384,479310984),(1186358499831535632384,596751496),(1208929278396739547561984,609334408),(1212467603510369009532928,613266568),(1212467603484015123759104,613262472),(4612830612248592384,445756552),(1186356245834848272384,579974280),(1208929290768478671732736,611464840),(1212467602366919799209984,613299848),(2368100788055791632384,345093256),(2310368600215519232,342996104),(1182903093260619612160,477209736)],
   [1210113331038165415231488,1210113329908968050393088,3545246017103390048256,1210109884643197067460608,1212467603492794036912128,1210108730589189142216704,1210107568686841315983360,1210112178096885737717760,1212474513132825748701184,1212474513150460783755264,1212469904849779670646784,1212468757533588595933184,1212473370364224296976384,1212471058881845714223104,1212471058899446490202112,1212471067884651217420288,1212475668318259056214016,1212475672817460637073408]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s0 : s0.good = true := by decide +kernel

def s1 : Screen :=
  ⟨[[0,0,2,2,2,2,3,3,3,3],[0,0,2,2,2,2,3,3,4,4],[0,0,2,2,2,2,4,4,4,4],[0,0,2,2,2,3,3,3,3,4]],
   [(17643843338736,63),(2235633469922,287),(9033647663473016,123),(4525589914636724,183),(2271644710193522,315),(1144644217980273,571),(2361183241441338661318,399),(4525645694620020,187),(1135047050721,543),(2361183248072694667622,411),(4625196847374365020,235),(4611699212613235116,215),(1180591626215008408997,663),(1144591656076721,567),(4625196817339019676,231),(4611699259811672428,219),(2305854004374186410,343),(2271591075596722,311),(1208925819614632466386371,783),(2361189996834286885270,423)],
   [(2362342928234542268416,479081608),(1182903104221342597120,596522120),(1212475664944905909698560,613528712),(2361184373940464648192,594162824),(1208930434691541529264128,611202184),(1157435002055557120,445527176),(2368101915054135312384,479310984),(4612814130260213760,342705800),(1208925828625131284463616,610879112),(1212467594485594765393920,613233800),(1212467603484015123759104,613262472),(1180597259015255228416,579744904),(2361184373940406976512,344802952),(1186358499831535632384,596751496),(1180597252424634204160,596259976),(1208925822996735607177216,610940040),(1212467594494382260092928,613004424),(1212475664927330869968896,613525128),(1163059004031631360,577909896),(1186356245834848272384,579974280),(1208930434678381783023616,462529672),(2362336169546179674112,479020680),(1208930431303959038656512,611141256),(2306979908549607424,342967944),(1180600630121083174912,476661384),(2361192249740056592384,594101896),(1180600633416396832768,596199048),(2361184373950061215744,478791304),(2361192255232246022144,478758536),(1208925824121548820185088,610911880),(2368100788055791632384,345093256),(2361190005631498584064,344863880),(2361192275023498313728,344831112),(2362346302635727912960,594687112)],
   [3545234772361541058560,1212467604620888589205504,1210112178097989468815360,3542931172364580290560,1211288161418076157378560,1211292768592806973276160,1210113329893594168819712,1212468753038782888935424,1212471057771284293222400,1212474521031701159739392,1212474513158098378555392,1212473361362493678551040,1212473360229997781975040,3549846458376740929536,1212468750789188549345280,1212471054389194042376192,1210113332146480684728320,1210113332147580179578880,1210109876760766079565824,1212474513158098393235456,1210109875635965684350976,3545237009872006938624,1210108720469254030229504,1210109872273654823256064,1212468749676478478680064,1212468758670480381050880,1212471057753708230082560,1212474522140025003442176,1212471058879608136925184,1212471057771284278542336,1212471054386990715764736,1212471058873002477223936,1212471056632193459683328,1212475668309420114182144]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s1 : s1.good = true := by decide +kernel

def s2 : Screen :=
  ⟨[[0,0,2,2,2,3,3,4,4,4],[0,0,2,2,2,4,4,4,4,4],[0,0,2,2,3,3,3,3,3,3],[0,0,2,2,3,3,3,3,4,4]],
   [(8839151985128,95),(4611686031392190924,207),(1135047050721,543),(9033647663473016,123),(4525645694620020,187),(1208925819614632466386371,783),(4503621190504916,175),(4611699259811672428,219),(4625196817339019676,231),(1180591620722852566469,655),(9007225117041112,111),(1152921514347275721,591),(2305854004374186410,343),(2361183241441338661318,399),(1163054603794802073,615),(2271591075596722,311),(4611699212613235116,215),(2368100770462478514574,455),(1125918245602769,559),(1180591626215008408997,663)],
   [(1186356230456684314624,579970696),(1182897469234937331712,596461192),(1212467594494382234927104,613230216),(1208925824121535947866112,609044104),(2368101915054135312384,479310984),(1212475664927330869968896,613525128),(1208929282882777083019264,611427464),(4625199017442148352,445785736),(4612814135646748672,445752968),(2310347719111081984,592266888),(2361192249740056592384,594101896),(1208925824121548820185088,610911880),(1208930444814745086197760,462566536),(1163056807157956608,592589960),(1182903104221342597120,596522120),(1212475664944905909698560,613528712),(2368101896380657696768,479307400),(1186358480059620130816,596747912),(1212467603484006466715648,613262984),(1186356245834829398016,596715144),(1157435002055557120,445527176),(1157435002007322624,592529032),(1208930431303959038656512,611141256),(1182908728223318671360,477246600),(1208929278396739547561984,609334408),(2362346302635727912960,594687112),(1208929278383558305513472,611398792),(1208930431318252723372032,611133064),(1180597252424594358272,579741320),(1182903093236930183168,596518536),(2362342928234542268416,479081608),(1212467603510369009532928,613266568),(1155183219356729344,592561800),(1180600633416396832768,596199048),(2317103112160018432,475149448),(1208929290768440084135936,611464328),(1186358499831535632384,596751496),(1208925828625131284463616,610879112),(1212467602366876916645888,613299336),(1208930434691541529264128,611202184),(1208930434678360241078272,611198600),(1212467594485620468088832,613234312),(1208930444811449738985472,462562952),(4612825130729472000,445761160),(4625197952256704512,445789832),(1186370867138293399552,580003464),(1208930431313844979630080,462505608),(1186356230475992793088,596719240),(1180597259015255228416,579744904)],
   [1211288161418076189884416,1212473361354821759664128,1212468753038791453704192,3549847583194282459136,3549846457295449358336,3549848693700017782784,1212468750786993787502592,1211292774228900366516224,1210108722718863385427968,1210113334404872149139456,1210112182609267449135104,1210109876760783211200512,1210112179227177198288896,1210109884643158484058112,1210114488459972191453184,1210114487335171796238336,1210114485085571005808640,1210114489573783925424128,1212468758661726130405376,1212472217431712798343168,1212467604620888621711360,1210108720469262594998272,1212473368110214758268928,1212473360236611991764992,1212473361339424291422208,1212473370344439580459008,3549848691520271548416,1212468758670496503955456,1211292773104084953595904,1212474513150426459668480,1212468754163591848919040,1212468758660596524646400,1212474521031718291374080,1212473361362510824865792,1212473370361997457096704,1212473370346619326693376,1212473362473016560189440,1212473370346606425014272,1212473362464246186639360,1212471058873036786630656,1212473369237197061881856,1212473369237197032521728,1212471063396386842083328,1212473362473003658510336,1212471057771300416126976,1212471057763612359655424,1212468750789190663274496,1212473362470836813955072,1212471058897185290584064,1212471058897185261223936,1212471058877400506957824,1212471067880197436997632,1212471056623435996200960,1212471056632193468071936]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s2 : s2.good = true := by decide +kernel

def s3 : Screen :=
  ⟨[[0,0,2,2,3,3,4,4,4,4],[0,0,2,2,4,4,4,4,4,4],[0,0,2,3,3,3,3,3,3,4],[0,0,2,3,3,3,3,4,4,4],[0,0,2,3,3,4,4,4,4,4],[0,0,2,4,4,4,4,4,4,4],[0,0,3,3,3,3,3,3,3,3]],
   [(17643843338736,63),(9033587592716728,119),(1135047050721,543),(1208925819614632466386371,783),(1125918245602769,559),(4625196817339019676,231),(9033647663473016,123),(2271591075596722,311),(1144591656076721,567),(1208925819617927746456995,791),(2251819227236818,303),(2361183248031932389798,407),(1163054603794802073,615),(1152921514347275721,591),(4525589914636724,183),(2361183241441338661318,399),(2317102008309541274,359),(2305854004374186410,343),(4611699212613235116,215),(2368100770462478514574,455)],
   [(1182903104221342597120,596522120),(1186358499831535632384,596751496),(1212475664927330869968896,613525128),(1208929282882777083019264,611427464),(1208925823001129325166592,610936456),(1208930434678360241078272,611198600),(1208925824121548820185088,610911880),(2362346302635727912960,594687112),(1208929278383579713241088,611399304),(2362346296045067042816,594683528),(1208929278396739547561984,609334408),(1208930431318243021946880,457852552),(1212475664927348033060864,613496456),(2361184376149082374144,441566856),(1208925828625131284463616,610879112),(1180593878034118868992,596231816),(4612830612191969280,592070280),(1208929282882764131008512,611427976),(2368101915054135312384,479310984),(2362336172852220264448,575784584),(1208929278396786725093376,609334920),(1163056839303102464,592590472),(2306987611559821312,592332424),(2361184386032877961216,594167432),(1212467602358089380003840,613295752),(1208929290768478671732736,611464840),(1212467594494382234927104,613230216),(2362342928234542268416,479081608),(1180597252424634204160,596259976),(1212467603510369009532928,613266568),(2362346296072957067264,575813256),(1182908728223318671360,477246600),(2361192249740056592384,594101896),(1208929278383558305513472,611398792),(2361184376137306865664,594159240),(1208929282904732922281984,611431560),(1208930434691541529264128,611202184),(1208930431303959038656512,611141256),(1212467594485620468088832,613234312),(1212467603484015123759104,613262472),(2317103143231422464,475149960),(1163059040471744512,577910408),(2317103112160018432,475149448),(2362336172841493331968,594626184),(4613957610536697856,474629768),(1208925828648219933933568,458376840),(1208930434699238056132608,608847496),(1212475664944905909698560,613528712),(1208930434678381783023616,462529672),(2368100788055791632384,345093256),(2361190005631498584064,344863880),(2368100788106190389248,345093768),(2368101896380657696768,479307400),(1212467603484006466715648,613262984),(1208930444811480944607232,611165320),(4625197952256704512,445789832),(4612825130729472000,445761160),(1157435021315801088,577881736),(2361184386035023347712,575555208),(2306987605184479232,475116680),(1208930444814745086197760,462566536)],
   [3542931172364679905280,1211288161418076256993280,3545239284756124794880,3549848693704312750080,1210109873390810107478016,1210113341154777244893184,1210112179231620297916416,1210109875640410897907712,1210109875635982880997376,1210109884643162808385536,1210109884643162749665280,1210109877887769751060480,1210114488460006551191552,1210114487335206155976704,1210114485085605365547008,1210114485085575271415808,1210114485070197199732736,1210114489569415901741056,1212473371471441138024448,1210114489573783942201344,1210114489573818285162496,1210114489573801122070528,1212469913840503463346176,1212469910466102277701632,1210109876760783276212224,1212474521031718356385792,1187512530756310138880,1212467604620888688820224,1210108720469262662107136,3545237008806888603648,1212468758670530831187968,1212468758670497577697280,1211290467255600780673024,1212468759789794987343872,1212468759798591088754688,1212471057763612424667136,1212473370346623621660672,1212473370346623562940416,1210114485070197141012480,1212473362473050890567680,1212473362473020855156736,1212473362473055139397632,1212471057771334743359488,1212471066770822387466240,1212471063396421201821696,1212471063381012977287168,1212471058897219620962304,1212471058881845739388928,1212471058881802814881792,1212471058877417703604224,1212471058877417644883968,1212471058877451987845120,1212471067884634087882752,1212471056640998109085696,1212471056632240700129280,1212471056632202024452096,1212471056649785645727744,1212471056649794244050944,1212475668322644259766272]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s3 : s3.good = true := by decide +kernel

def s4 : Screen :=
  ⟨[[0,0,3,3,3,3,3,3,4,4],[0,0,3,3,3,3,4,4,4,4],[0,0,3,3,4,4,4,4,4,4],[0,0,4,4,4,4,4,4,4,4],[0,2,2,2,2,2,2,2,2,2],[0,2,2,2,2,2,2,2,2,4],[0,2,2,2,2,2,2,2,3,3],[0,2,2,2,2,2,2,2,4,4]],
   [(4625196847470739676,237),(4625227603635138876,243),(17643843338736,63),(4625196817339019676,231),(4525645694620020,187),(9033647663473016,123),(4611699259811672428,219),(1163054603794802073,615),(1144591656076721,567),(1208925819617927746456995,791),(1208925819614632466386371,783),(2317102036293779674,365),(2361183248072801517798,413),(2361189996857976160470,429),(2361190021023519529270,435)],
   [(1208929282882777083019264,611427464),(1182903104221342597120,596522120),(1186358480074719625216,596747400),(1180597252424634204160,596259976),(1208929278396739526590464,611395208),(1208925822996735607177216,610940040),(1212467603483980696977408,613261960),(1186356230456684314624,579970696),(1186358499831535632384,596751496),(1208929278383579713241088,611399304),(1212467594485594681638912,613233736),(1180600627951028013056,562930760),(2361184386035092553728,478786696),(2362346296045067042816,594683528),(1182897481318878347264,596451912),(1186356230456648794112,596718664),(2362342928234542268416,479081608),(1208930434691541529264128,611202184),(1157435002055557120,445527176),(2362346302635727912960,594687112),(1208930434678360241078272,611198600),(1212467594485594723450880,613000840),(2361192249769022586880,344826952),(1182897481370350780416,596452424),(4612830610034065408,445756040),(1186356245832633745408,579973768),(4612814135646748672,445752968),(1182908722760153825280,596485256),(1212467603510369009532928,613266568),(2368101896396730400768,479306824),(1180600630152196653056,579707976),(4612811952696199168,428975176),(1186356245834848272384,579974280),(1180600654307161800704,579712136),(4625199017442148352,445785736),(2368101896380657696768,479307400),(1180597252424594358272,579741320),(1212467603484006466715648,613262984),(2362346296073051439104,479044744),(1182897469234937331712,596461192),(1182903093236930183168,596518536),(2368101896396830932992,479306888),(1180593892317099720704,596227208),(1182908728223318671360,477246600),(1208929282882764131008512,611427976),(2362336180538108280832,594617992),(1212467594494373661966336,613229128),(1212467603510368942555136,613266504),(2361183250248096678912,210580552),(1208930444811480844075008,611165256),(1180591629530686425088,562902088),(1186358480059620130816,596747912),(1180597259015255228416,579744904),(1163059004031631360,577909896),(2368101915054135312384,479310984),(1208930444811480944607232,611165320),(1212475664927330869968896,613525128),(1208930431318243021946880,457852552),(1208925824121536002392064,462042248),(1208925823001129354526720,609105032),(2361192249740056592384,594101896),(2310346643201983488,208774216),(1208930431318291327877120,611132488),(2368100788055723606016,345093192),(2362346296038624657408,479044232),(1186356245834779197440,579974216)],
   [3542939043791929214976,1210108730590255300935680,1210108721590768733716480,1210108730590290701846528,1210113329892524697978880,1210113329910066419269632,3544081839908988258304,3542930044304288253952,3542939043757602045952,2366953507047984857088,3549847583194349568000,3549848693704321138688,3549848693695739592704,1212471056632202091560960,1182910975661527140352,1187510277895523272704,1187510295437244563456,1210107568686841249071104,1210107577669851279458304,1211288160307557586632704,1210108721608344782176256,1210108730590256374677504,1210113328781983626756096,1210108730589189075304448,1211291615676829965355008,1210111025182012460894208,1211288160290015865341952,1210108721590803060885504,1210113329907868501213184,1210113329892490370809856,1210109884643162816774144,1212474521031718358482944,1211292773096410973208576,1212473361354821826772992,1211290467255585765064704,1212468753038791520813056,1212472217431712865452032,1212469913840503465443328,1212468758670497579794432,1211290467255600782770176,1211292770846795165073408,1212468760920098370224128,1212469910466102279798784,1212472216305814032351232,1210109876760783278309376,1210112179227177265397760,1212473370346623630049280,1210114485070197208121344,1212471053258904628822016,1212471057763612426764288,1212468750786993854611456,1212471058877452021399552,1212471056623436063309824]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s4 : s4.good = true := by decide +kernel

def s5 : Screen :=
  ⟨[[0,2,2,2,2,2,2,3,3,4],[0,2,2,2,2,2,2,4,4,4],[0,2,2,2,2,2,3,3,3,3]],
   [(9033647789179128,125),(17643843338736,63),(4625227603697991868,245),(2317130595584502074,371),(4625196847470739676,237),(4525645694620020,187),(1144644336353521,573),(2305854049538277610,349),(2317102036293779674,365),(4625227603635138876,243)],
   [(1208929282882776982487040,611427400),(1208929282882742656237568,611426952),(2310347743786303488,342991944),(2362346296072950906880,479044680),(1155173338784600064,590455880),(1128103233593344,591803464),(2310346643201983488,208774216),(1157427339764826112,577872968),(1208929278396735185551360,609333896),(2306973307234353152,475112008),(1208929278383558221758464,611398728),(1208925822996735531810816,610939976),(1182908722760053293056,596485192),(1155177741121880064,592553032),(1212467603483980696977408,613261960),(1212467594485594681638912,613233736),(1186358480074619092992,596747336),(2306987600822468608,475116168),(1130300109365248,577123400),(4613937852601992192,194094152),(2368101896396730400768,479306824),(1182897481370350780416,596452424),(1182903093260519079936,477209672),(2306968943484604416,473015368),(1212467603484015023226880,613262408),(1208925823001129283354624,609104968),(1208925822992363259174912,608581256),(1180593872551593254912,595960904),(4613938953186312192,328311880),(2361192248668438266880,210609224),(2361192249769022586880,344826952),(1180600630152196653056,579707976),(1186356230456648794112,596718664),(2368100788055723606016,345093192),(1186358499831468654592,596751432),(1186356245834779197440,579974216),(1208929278396739476389888,609334344),(2362342918338904129536,594649736),(1182897481318878347264,596451912),(2306973317904596992,577385544),(1180597252424558837760,596259912),(1212467594494373603115008,613003912),(2305847424441254912,208745544),(1163056807086784512,592589896),(2368100771579155316736,479278152),(2310368600147492864,342996040),(4612830612179517440,445756488),(1155177702534348800,592552520),(1208930431303959022010368,457847880),(1208925822996726950199296,610939528),(2306979908531912704,592327752),(2361184373940389281792,594162760),(1212475664927330836545536,613495880)],
   [1181747926529550196736,1211292768591737502437376,3545234772358248726528,2364647636584197394432,2362339546147449872384,1210113329891425187401728,1210113331038165348319232,1184057141766692933632,1208931590978687670030336,1184053769532325691392,3542931172355981115392,1210113329892524697980928,1210113329910066421366784,1182900844737769644032,2366951227793600552960,1187512528580796096512,1211288169289503509454848,1210108730590290704998400,3542939043791929217024,1211288169289503506305024,1211288167037705840103424,2364647636584200544256,1184057141766696083456,3544090839396632371200,3542939043791932366848,1187512530747611348992,3545234754816528490496,3545234772361474146304,1208929284015243902779392,1212467604620879990030336,1210109873381962502307840,1184053765168634667008,1210108727213692643581952,3542931163598538547200,1211288161409310115635200,1210107575418087943577600,1210107570914492611174400,1211288161418067558203392,1208926978172241127284736,1211287008495469877927936,1210106418000652373467136,3545237008772445175808,1208932742774292373184512,1208931590978687673180160,1211291624676317609467904,1210111034181500105007104,1210108730590290701848576,1210107575418087940427776,1210107577668786096050176,1210107575416988429848576,1210113335520874287267840,1211292768591737505587200,1210113329892524701130752,1211292768609282451243008,1210113329910069646786560,1212471056623397324914688,1212469904849779603734528,1212468748550576353247232,1212468749676475186348032]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s5 : s5.good = true := by decide +kernel

def s6 : Screen :=
  ⟨[[0,2,2,2,2,2,3,3,4,4]],
   [(17643843338736,63),(9033647789179128,125),(4525645816135924,189),(4525645694620020,187),(4625227603697991868,245),(2271644829614322,317),(1144644217980273,571),(2271644710193522,315),(4625196847470739676,237),(4625227603635138876,243)],
   [(1212467603484015023226880,613262408),(1208925822996735531810816,610939976),(4504707731163136,428487752),(1180597252424558837760,596259912),(2368101896396730400768,479306824),(1186358480074619092992,596747336),(1208929282882776982487040,611427400),(2361189997942365356032,478819400),(1180597259015186153472,579744840),(1155177712130850816,342504520),(1208930434678381682491392,462529608),(1208925822992333198729216,608580680),(1180593878023373193216,476722248),(4613938930637733888,474625096),(1208930444811480844075008,611165256),(1182903093260519079936,477209672),(1208925822996726950199296,610939528),(2362342918373230379008,594650184),(1157434999841030144,445526664),(1186356245832633745408,579973768),(1212467594494373603115008,613003912),(1186358480040292843520,596746888),(1157427312921280512,327824456),(2306973317904596992,577385544),(1208925823001129283354624,609104968),(1182903104221275619328,596522056),(1212475664944905842720768,613528648),(1212467603483980696977408,613261960),(2361192249769022586880,344826952),(2362346296072950906880,479044680),(1157427339764826112,577872968),(1186356230456648794112,596718664),(1134700297062400,558773320),(1208925822992363259174912,608581256),(1208930434691541462286336,611202120),(4612814117424791552,445751880),(1157435001986482176,445527112),(4613938953186312192,328311880),(2361184376173772275712,478782536),(1212467594485594681638912,613233736),(1208925822996765596581888,458335304),(1208929278383558221758464,611398728),(2361183242540785213440,440808520),(2368100788055723606016,345093192),(1163059003962556416,577909832),(1180593878014791581696,476721800),(1180597252415977226240,596259464),(1208925823001125055561728,462004808)],
   [1187512534051507537920,2366951232165874108416,1210113335520916130629632,1211292773095328539871232,1211292773094222586847232,1210113335529670348832768,1211292773104082758074368,3545237008806772344832,3545237005501798162432,2368104153669407213568,1186359612547974432768,3545247138600956594176,1208932742779763084625920,1208931589858259551520768,1211291620181488302163968,1210111029686670797703168,1212471054369445703196672,1212471057771284211630080,1210108723843663731492864,1211288161418076140734464,1210113332145376786055168,3544084092769658865664,3542931172364563646464,1211288161412576436166656,1212469910466084999462912,1212468758670480299458560,1211290467255577066274816,1210108720459366944350208,1211293926024487853293568,1210112182609265253613568,1212467604620888572561408]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s6 : s6.good = true := by decide +kernel

def s7 : Screen :=
  ⟨[[0,2,2,2,2,2,4,4,4,4]],
   [(17643843338736,63),(9033647789179128,125),(4525645694620020,187)],
   [(1208925822996735531810816,610939976),(1186358480074619092992,596747336),(1208929282882776982487040,611427400),(1130300109365248,577123400),(2306973317904596992,577385544),(1208925823001129283354624,609104968),(1212467603484015023226880,613262408),(1180597252424558837760,596259912),(1208930431303959022010368,457847880),(2310347719090241536,445264968),(2361189997942365356032,478819400),(2368101896396730400768,479306824),(1208925822992333198729216,608580680),(1208925822996726950199296,610939528),(2306979908531912704,592327752),(1208929278396739476389888,609334344),(4613951012447911936,592028232)],
   [3549848693687040802816,3545237007677199097856]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s7 : s7.good = true := by decide +kernel

def s8 : Screen :=
  ⟨[[0,2,2,2,2,3,3,3,3,4]],
   [(2235633469922,287),(2361183241441338661318,399),(9033647789179128,125),(2271644829614322,317),(1135047050721,543),(2305854049427237226,347),(2361183248072801517798,413),(4611699259811672428,219),(4611699212613235116,215)],
   [(1208925819617932012961792,610846344),(1212467594485594681638912,613233736),(1128107524244480,206358152),(1208925819617932021342208,610616968),(2361183248040483373056,344770184),(1180593878023373193216,476722248),(2368100771579155316736,479278152),(2305847424441254912,208745544),(9009399355957248,474269320),(2361183242542941093888,478721096),(1130300109243392,193513096),(1212467603484015023226880,613262408),(1208925819617936303734784,609011336),(4611688230336610304,342673032),(1208929278383558221758464,611398728),(1208925822996735531810816,610939976),(2361189997942365356032,478819400),(1180591626217125330944,596166280),(1208929282882776982487040,611427400),(1180591622925041418240,596161608),(1212467594485577518481408,613233288),(2361183248032974520320,478725768),(1152923713297989632,474793608),(1128103242899456,342181512),(1180591626217133711360,595936904),(1180591622921811673088,476628616),(1182897469241363136512,477181000),(2310347743786303488,342991944),(1152925904810295296,327730824),(4611687120099098624,591971976),(2305854008626003968,342935176),(1180591622921820053504,476399240),(2361183242540793470976,593839752),(1208925819617944893661184,608552584),(2361183250248096678912,210580552),(2361184373940389281792,594162760),(1212467594494382184726528,613004360),(1208930434678381682491392,462529608),(2368100788055723606016,345093192),(1182897481318878347264,596451912),(1134698151560192,189843080),(9008303063457792,577029768),(4504701307461632,591742600),(2361190005631430557696,344863816),(2306973325420789760,342963272),(4613951013454479360,342766664),(2256206451311616,208286792),(2362342918373230379008,594650184),(1155177712130850816,342504520),(1208925823001129283354624,609104968),(1180597252424558837760,596259912),(2368100770496824492032,345028232),(1182903093260519079936,477209672),(1163059003962556416,577909832),(1212467603483980696977408,613261960),(9009402574036992,342148744),(1130300118671360,327501448),(2361183248032982900736,478496392),(1152931402363191296,592496264),(2317106407402504192,343028808),(9011623072236544,208221256),(2310346643201983488,208774216),(1208925828625131259428864,458372168),(1212475664927330836545536,613495880),(1208929278396739476389888,609334344),(1208925822996765596581888,458335304),(1208925819619035828076544,610841672),(2361192275023430287360,344831048),(2368100771561992159232,479277704),(1182897469224199979008,477180552),(1208929278383541058600960,611398280),(1208930444811446517825536,611164808)],
   [1208930442565150680564736,1208928138973941280556032,1182904222434277213184,3541786124459513496576,2366950104061591969792,2364646512852191961088,2366951229961489498112,2364647638752089489408,6924287730995184640,2365806189756231468032,2363502598546831459328,2364645389151299059712,1208932743904563479855104,1211291625806588716138496,3542931164667989606400,3545234755885979549696,1211292769720910174371840,1210106418000652381733888,3545233629982863941632,1210108723843663731507200,1208932742779763084640256,3544090841572030169088,2368104153669407227904,1210108730595761416454144,3542939045967330164736,1208929279510546923675648,1212467595612587678523392,1210109870006475750924288,1212468747409299406348288,3542930046464673465344,1211288160292176250553344,2366948978159540789248,1187510278946736332800,3545237017561005228032,1208931586479456041066496,1210106422500952400479232,1181751300930744108032,1208926979297041530766336,3542930038768092078080,2364643135152474578944,3544081834369574002688,1210107570923258636288000,3542931172364563660800,1211288161418076140748800,3544084092769658880000,3545235891678262476800,1210113329896896974700544,1210113335520916130643968,1210107566415260979060736,1184051514436137017344,1210108718210862460985344,3542928912866040897536,1211288156908976827555840,3545237008806772359168,3545237005503949848576,1208931587605355938594816,1208929284014146538586112,1212467603494988682380288,1186358483342036328448,1212467605745688967790592,1212467604620888572575744,1208932740526859471699968,1208929285140045371686912,1208929282888246641057792]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s8 : s8.good = true := by decide +kernel

def s9 : Screen :=
  ⟨[[0,2,2,2,2,3,3,4,4,4]],
   [(8839151985128,95),(9033647789179128,125),(1135047050721,543),(4525645816135924,189),(2305854049427237226,347),(1152931400254662057,599),(4611699259924807916,221),(4611699259811672428,219)],
   [(1186356230456648794112,596718664),(1208929278383558221758464,611398728),(4504707731050496,573359752),(1208925819617936303734784,609011336),(1212467594485594681638912,613233736),(1163056807086784512,592589896),(4505799732776960,472434312),(2368100771579155316736,479278152),(1208929282882776982487040,611427400),(2305844125909520384,472986696),(1208925819617932012961792,610846344),(1180591626217125330944,596166280),(2305844119466950656,592234120),(1152931417393467392,573687432),(1163059003962556416,577909832),(1180591626223561490432,579651208),(1208925828625131259428864,458372168),(2305844113030791168,577291912),(4625197918968741888,445789256),(1186356245834779197440,579974216),(1152925912319148032,445433480),(9008303063457792,577029768),(1186358480074619092992,596747336),(1208929278379147307139072,609268808),(1208925819617932021342208,610616968),(1134714255577088,439469704),(1208925823001129283354624,609104968),(1208925819617936316305408,606946952),(2317103112088846336,475149384),(1208930431303963316977664,462500936),(1182897469241363136512,477181000),(1208929278396739476389888,609334344),(1208925822996735531810816,610939976),(2361183242540785090560,594069128),(2362346302635660935168,594687048),(1180597259015186153472,579744840),(1182908722760053293056,596485192),(2252907934126080,573392520),(1152931402363191296,592496264),(1180591626217133711360,595936904),(1180600633416371798016,443692104),(1180597252424558837760,596259912),(2361192249759358910464,478753864),(1212467594494382184726528,613004360),(2368101896396730400768,479306824),(2362346296072950906880,479044680),(1186356230439485636608,596718216),(4611687120099098624,591971976),(4504701307461632,591742600),(2361183242540793470976,593839752),(1182903104221275619328,596522056),(4612830612179517440,445756488),(1208930444811480844075008,611165256),(1208925822996727009050624,458334792),(1180591622921811673088,476628616),(2361183248032974520320,478725768),(1208930431303959021895680,611108488),(9009399355957248,474269320),(1208925819617944893661184,608552584),(4612814135611228160,328283208),(2362336172852214104064,479016008),(1208930431313858921627648,611136584),(1208925822996765596581888,458335304),(1208929290764046265614336,609367112),(9008300918181888,439497800),(1163056802795945984,592589448),(1208929278396735185551360,609333896),(1182903093226192830464,477209224)],
   [2366951229961491468288,1208929281762346728968192,1211288159160776632848384,3547540598884466184192,1211290462751988186632192,1211291617925289377550336,1210111026305671477874688,3548693520387999289344,1211293921516498785947648,1212472209550405902942208,3542939045957677895680,1184053766235942309888,3542931164665846190080,1211292768594995252842496,3545234755877399973888,1210113335529687528640512,3547550731976097021952,3545237007677199106048,1210109875635963461517312,3547541724776858935296,1212472207298606103810048,1212469901455599037599744,1186359609245153906688,1208931587605355940564992,3547542850684265316352,1212467597864387483815936,1212474512015722926854144,1212473359095317831634944,1212471053254507641196544]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s9 : s9.good = true := by decide +kernel

def s10 : Screen :=
  ⟨[[0,2,2,2,2,4,4,4,4,4],[0,2,2,2,3,3,3,3,3,3]],
   [(1135047050721,543),(1208925819614632466386371,783),(9033647789179128,125)],
   [(9008300918071296,591709832),(1180591638311753269248,596153992),(4504701307461632,591742600),(1212467594476790015361024,613226120),(1208925822996735531810816,610939976),(2361183242540785090560,594069128),(1208925819617932012961792,610846344),(1208929278383558221758464,611398728),(1208929282882776982487040,611427400),(4612811920494329856,592057992),(1208925822992333198622720,610932360),(1208930431300660503805952,611128968),(9008303063457792,577029768),(1208925819617932021342208,610616968),(1180597252424558837760,596259912),(1212467594485594681638912,613233736),(1208925819632225664155648,610834056),(1208925819623429604655104,610838152),(1180591626217133711360,595936904),(1212467594476815776759808,612939400),(1180591622925041418240,596161608),(1208929278379147323785216,611362440),(1180591626217125330944,596166280),(1212475664944905842720768,613528648),(2362336162956643041280,479007816),(2362336180531682803712,479011400),(1180597250219101421568,596252296),(1212467594476790032121856,613197448),(2305844119466950656,592234120),(1152931402363191296,592496264),(1163059003962556416,577909832),(4612814130242519040,592065608),(1208925824121535927025664,462042184),(2361184373940389281792,594162760),(1186356230456648794112,596718664),(1212475664927348016300032,613463688),(1208930431313858921627648,611136584),(1208925819623428493164544,458278536),(1152939098944618496,592483976),(1208925822992337489395712,609097352),(2361184367341180321792,594155144),(1212467594476798596907008,612996744)],
   [1210107570914462584061952,1210113329892494674018304,1210106418000652381765632,1184053767335483326464,3542939045967345909760,3542931172364579405824,1210108722710067284066304,1210112178096889974013952,2362339546147458170880,1210108730590260677885952,2362341803437313802240,1208933897951964779659264,1181751308619809341440,3541785006249745629184,1182900854623718916096,1211288161409280088522752,1211292768591707478474752,1181747926529558495232,1208926978172241135583232,1208932742774262346072064,1208931590978657646067712,1210107570923258652033024,3541778249758309138432,1211287008495469886226432,1210108727215859492241408,1210107575420254792237056,3545237017577128132608,1210113329896896990445568,3545237008806788104192,3545234772370072436736,1211288161418076156493824,1188665452254378090496,3547542850684281970688,1211292770846795068628992,1208933893448365164748800,1212472209550405919596544,3549846441902271913984,1211295074438013058572288,1212474513141623909539840,1212475664946024702566400]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s10 : s10.good = true := by decide +kernel

def s11 : Screen :=
  ⟨[[0,2,2,2,3,3,3,3,4,4]],
   [(4611686031392190924,207),(1180591620722852566469,655),(4503621190504916,175),(4525645816135924,189),(4611699259924807916,221),(9007225117041112,111),(4625196847374365020,235),(4625196817339019676,231),(4625196847470739676,237)],
   [(1180591622925041305600,562894472),(1186356228242609831936,596711048),(1186356228257627537408,579966600),(1212467594476790015361024,613226120),(4611688218541197312,428938888),(1212467594476790032121856,613197448),(1212467594485594681638912,613233736),(1208925824118232031723520,462034568),(2361184367343337242624,344790664),(1212467594476798596907008,612996744),(1186356245834779197440,579974216),(1180597250225537581056,579737224),(1152923707941881856,561059464),(1180591638311753269248,596153992),(1152925912333813760,428689032),(2306968913426022400,577377928),(4625196818385371136,445781640),(1208930431300650840129536,462493320),(1186358480074619092992,596747336),(2368100770463554240512,479270536),(1182897463737379225600,596448904),(2361184367341180321792,594155144),(1186356228242626592768,596682376),(1180593872525833830400,579671688),(4612811936589971456,445748872),(1180593872522602119168,476714632),(1186356228257658963968,563193480),(2368101896396730400768,479306824),(1182903093260519079936,477209672),(1157425113900023808,445519496),(1208925822992333198622720,610932360),(1180591626223576156160,562906760),(2368100770479644639232,345085576),(1180597250219101421568,596252296),(1208929278379147307024384,611391112),(1212467603484006433193984,613258888),(2361190005631430557696,344863816),(1180600654307092725760,579712072),(1157425138596186112,561095752),(1180600627918847246336,579703880),(2361189996842854678528,344856200),(1180600627918838726656,596186760),(4611703611689320448,445683336),(2368100770463571001344,479241864),(1208930431300650856890368,462464648),(1180597259015186153472,579744840),(1180591626232157702144,562677384),(4625196818416797696,429008520),(2305847408344449024,445171336),(1208925822992337489395712,609097352),(1208930444811480844075008,611165256),(4612811920499572736,328275592),(1180591622933622851584,562665096),(1208925819619030450847744,461948552),(1152925912319148032,445433480),(1212467603484015023226880,613262408),(4612830612179517440,445756488),(2368100771579155316736,479278152),(1208929278383558221758464,611398728),(1208930431300660503805952,611128968),(9008303086503936,560547464),(2361189996835345825792,478811784),(1208925824127028116455424,311309384),(2317103143227359232,328049736),(2362336172852214104064,479016008),(1182903104221275619328,596522056),(1212467603483980696977408,613261960),(4505807241644032,294524552),(1208930434678360207556608,611194504),(4611699229747841024,294766216),(4611687135153489920,294758024),(4611699213642776576,445695624),(1180591626217125330944,596166280),(4612811920494329856,592057992),(1186358499831468654592,596751432),(1208925824121535927025664,462042184),(1208930444842232809786368,160581256),(1130306561116160,294471304),(1152931404523243520,561071752),(1144595907872768,560613000),(1186370864939236622336,579999368),(1180591622921811673088,476628616),(1152931404508577792,577816200),(2361183242540785090560,594069128),(1208925819623428493164544,458278536),(4611688218560053248,445687432),(1208929278379147323785216,611362440),(1212475664927330869968896,613525128),(1186356228274807390208,579909256),(2361192275023430287360,344831048),(1208925828626229697314816,309474376),(4625197918968741888,445789256),(2362346296072950906880,479044680),(2361184376149076213760,344798280),(1180597252424558837760,596259912),(1182897469241363136512,477181000),(1212467594494382184726528,613004360),(2310347719090241536,445264968),(1208925822996735531810816,610939976),(2362346296038624657408,479044232),(1182897481318878347264,596451912)],
   [3546396691168667666432,2366953489455731752960,1210108723846959061829632,1210113331038173954869248,1211288169293875799689216,1211292771985889111869440,1211291624680688827009024,1211291620181487246149632,3545238148960625920000,3542931174553932578816,3542931172354911420416,1210113333277887731632128,1210113335528588049418240,1211292773101902020773888,1211292769720902682183680,1210113335520882879152128,1210113335529687528669184,3542931164665846218752,3545237005478207209472,2366954614256141633536,1187514790242927296512,1184057146131477465088,1186359612540467593216,3545247157291580524544,3545247156193142638592,3545237017611455301632,2366953488356235839488,1187514789143431383040,1208932743904563496519680,1208931590983059963414528,1208932742778663590725632,1186362994638227292160,3546397817068573460480,1211290467254501203019776,1210109876759683698558976,1211291617925289377579008,1210111026305671477903360,1211291625806588732803072,1211289322215379332794368,1210111029686670814382080,1210107570925455528724480,1210113333286675234719744,1210113329912274049075200,3545235897170468571136,2364645389151315724288,2366951229961491496960,3545237007677211705344,1187515932635506542592,2366953507047915784192,1210113335547262534877184,1211292773121674944118784,1210108723843663748171776,1211292769734083936815104,1211288161418068633894912,3545237008767084707840,2364647640948981925888,2366951232158367268864,1187515915043337177088,1210113335546197381875712,1211292773119511353231360,1210113335529720813586432,1211292773104133222828032,1211290466129693282174976,1210113332146481693507584,1211292771977100536088576,1211292774227800853874688,1210113334402689216317440,1212472215179912967915520,1212472217430613285701632,1212472216304714452600832,3545234771270562777088,1184053768434978162688,1186359609245153935360,1212471057762512847013888,1212467597867684942888960]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s11 : s11.good = true := by decide +kernel

def s12 : Screen :=
  ⟨[[0,2,2,2,3,3,4,4,4,4]],
   [(17643843338736,63),(1125918245602769,559),(1135047050721,543),(9033647789179128,125),(1208925819614632466386371,783),(4525645694620020,187)],
   [(1208925822992333198622720,610932360),(1134698151583744,591795848),(1163054605920141312,592582280),(1144593756200960,591808136),(1208925819632224586178560,457590408),(1208925822992363259174912,608581256),(1208925822992337489395712,609097352),(1208925823001129283354624,609104968),(4611703611689283584,438716040),(1208929278379147307024384,611391112),(2260596984684544,474355336),(1180597250219101421568,596252296),(1208925822996735531810816,610939976),(1182903093260519079936,477209672),(1186356228242609831936,596711048),(1180591638314968162304,442910344),(1144593760391168,589973128),(1208929278396739476389888,609334344),(2306968919862181888,592320136),(1208925828621831654899712,458364552),(1208929278379160179343360,609326728),(2361184367341180321792,594155144),(4525590935773184,445007496),(2361192248635157413888,441587336),(1180597259015186153472,579744840),(4612811920494329856,592057992),(1212467594476790015361024,613226120),(1212467594476798596907008,612996744),(1212467603484015023226880,613262408),(1180597252424558837760,596259912),(2252903628808192,474362952),(2317102009360089088,475141768),(1186358480074619092992,596747336),(1157425106402705408,592516744),(1208930434691541462286336,611202120),(1163059003962556416,577909832),(1163056807086784512,592589896),(2305860602483970048,438978184),(2271592100929536,474367624),(2362336162945888714752,594613896),(1208925822992333223763968,610674312),(1208925819623428493164544,458278536),(1208929278379147323785216,611362440),(2306987605113307136,475116616),(2362342928234475290624,479081544),(1186356230456648794112,596718664),(9033588609650688,439502472),(1163054608065527808,577902216),(4625196818385371136,445781640),(1134700296970240,577115784),(1155173323752112128,592549512),(1208925828625131259428864,458372168),(1180600633416371798016,443692104),(2271592105119744,472532616),(1144595901587456,577128072),(1208925823013219620364288,608585352),(2361189996835345825792,478811784),(1208925819617932021342208,610616968),(1180597250219126562816,595994248),(1208925824118232056864768,461776520),(1212467594476798622048256,612738696),(1212467594494373603098624,612931208),(1152931402363191296,592496264),(1182903104221275619328,596522056),(1208925824127028116455424,311309384),(4612814130242519040,592065608),(1157427339764826112,577872968),(1208925822996726950199296,610939528)],
   [1208933893464856750759936,3542931192146118586368,1211288161435660819902464,3542934566547304230912,1211288162560461215117312,3545237017563148369920,3545237035155326115840,3542933441746909016064,1211288159186060029472768,3545237026359241383936,3549848707979647426560,1208933896839257936404480,1208933895714457541189632,1212467601259678314541056,1212467600134877919326208,1212467597885277128896512]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s12 : s12.good = true := by decide +kernel

def s13 : Screen :=
  ⟨[[0,2,2,2,4,4,4,4,4,4]],
   [(1208925819614632466386371,783)],
   [(1208929278379147323785216,611362440),(1180591638311753269248,596153992),(1208925822992333198622720,610932360),(1212467594476790015361024,613226120),(1180597250219101421568,596252296),(1208929278383558221758464,611398728),(4612811920494329856,592057992),(1212467594476790032121856,613197448),(1180597252424558837760,596259912),(1180591626217125330944,596166280),(1182903093260519079936,477209672),(1163054605920141312,592582280),(1208925828621831654899712,458364552),(1152939098944618496,592483976),(1208925822992337489395712,609097352),(1208925819617932012961792,610846344),(2362336162945905475584,594585224),(1182903104221275619328,596522056),(4612814130242519040,592065608)],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s13 : s13.good = true := by decide +kernel

def s14 : Screen :=
  ⟨[[0,2,2,3,3,3,3,3,3,4]],
   [(4625196817339019676,231),(2368100770462478514574,455),(2361183248031932389798,407)],
   [(1212467594485577518481408,613233288),(1208929278383541058600960,611398280),(1212467603483980696977408,613261960),(2368100771561992159232,479277704),(1182897463761001611264,596447880),(2368100788054650847232,345092744),(1182897469224199979008,477180552),(4613937819348435968,194093704),(2361184367343337242624,344790664),(2368101896362404151296,479306376),(1208929282882742656237568,611426952),(1208925828621832749613056,610866824),(2361190005630357798912,344863368),(2305847424441254912,208745544),(2362336169536516063232,594621064),(1212467603483980730499072,613258376),(2362342918338904129536,594649736),(2305847408350790656,208745096),(1208930434678347356241920,462529160),(1208930431303946153820160,462500488),(1212467603484015023226880,613262408),(1182908722725727043584,596484744),(2306973307184939008,342962824),(2362336162973806067712,479007368),(4613937852601992192,194094152),(2362336180531682803712,479011400),(2310347708387360768,342991496),(4613951012381720576,342766216),(1208930431318239838535680,611132040),(2361192275022357528576,344830600),(1182897474721758117888,596456072),(4612814117375377408,328282760),(1212467594476790015361024,613226120),(1180593872522602119168,476714632),(1208929278379147307024384,611391112),(1208930434678347389763584,462525576),(1182897481370350780416,596452424),(2310346609948427264,208773768),(2361192248659880707072,210609800),(2361183259035648918528,210577032),(4613937831159530496,208545416),(2362336172835050946560,479015560),(2362336162949109940224,479008392),(2368100770479644639232,345085576),(4625196851670384640,342725256),(2310346609982996480,342987912),(1208929282882742689759232,611423368),(2368100771579155316736,479278152),(2361184376149076213760,344798280),(1208929278383558221758464,611398728),(1182897469241363136512,477181000),(1208930431318239855443968,611131976)],
   [2364647638752106217472,1208931590984174524236800,1211292769737402882262016,1210113331038190077805568,1210108723843663780709376,1211288161418076189950976,1210108730595761433182208,3542939045967346892800,2364647642071051600896,1210108730595777556055040,3542931172364612862976,1210108723843663748235264,3545237008806821561344,1211292769720910191099904,3544084092769708082176,1208932743904563496583168,1211291625806588732866560,1210113335520916179846144,3545235891678279204864,1210113335546197381939200,1210113335529686520922112,1210113335529670430523392,3545237017561072238592,1211292769720902682247168,3545234755885996277760,1210113329896889482575872,1211289314338481285170176,1211289322215379332857856,1210113335528621335446528,2364645389151315787776,1210113335529720813649920,3545237017611455365120,1210113335529687560159232,1212469904849804333220864,1210108720469262595064832,1208931590984158401363968,1210108730592466119524352]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s14 : s14.good = true := by decide +kernel

def s15 : Screen :=
  ⟨[[0,2,2,3,3,3,3,4,4,4]],
   [(9033587592716728,119),(1163054603794802073,615),(9033647789179128,125),(1144591656076721,567),(1152921514347275721,591),(1152931400254662057,599)],
   [(1208929282882742656237568,611426952),(1208929278396735185551360,609333896),(1186358480040292843520,596746888),(1163054638130270208,573716104),(1152939101090025472,573682312),(1208929278379160179343360,609326728),(1163056802795945984,592589448),(1212467603483980696977408,613261960),(1186356245832633745408,579973768),(2306968913449127936,473014920),(1134714255577088,439469704),(2317103107798007808,475148936),(1186356230439485636608,596718216),(1152931417393467392,573687432),(2361183250248096552960,288474760),(4625197916823289856,445788808),(2306968943484604416,473015368),(1208929278383541058600960,611398280),(2368101915054068269056,479310472),(1208925823001124992516096,609104520),(1180591629530689439744,290571912),(1186358480074619092992,596747336),(1163059001817104384,577909384),(1208929282882776982487040,611427400),(1152939148336695296,559003272),(1180597259013040701440,579744392),(1208925828625126968590336,458371720),(1212467594485577518481408,613233288),(2361192249733595332608,441594504),(1157447094468935680,577876616),(1182908722725727043584,596484744),(2368101896362404151296,479306376),(2306968943484567552,475107976),(1208925824127024898310144,311308936),(1157434999841030144,445526664),(2310347708373729280,475083400),(2306987600822468608,475116168),(1152923720845627392,573679240),(1182897469224199979008,477180552),(1152939148334600192,573683336),(2361184376130828828672,575550088),(4613938953186312192,328311880),(1212467594485594681638912,613233736),(2317102042642911232,338835080),(1180600654304947273728,579711624),(1182903104221275553792,596521608),(1208925828621862792335360,305280648),(1208930434678347356241920,462529160),(1208929282882742689759232,611423368),(1155183219352539136,590464648),(1186358499831468589056,596750984),(1208929278379160208674816,607233672),(2362336162956615647232,575772296),(1186358480040326365184,596743304),(1208925823001129283354624,609104968),(9009434786271232,322057864),(2317103143227232256,473052808),(1134714257672192,424789640),(2305860652940398592,338802312),(4512417196279808,292669064),(1144600196550656,573458056),(1180600633414226345984,443691656),(1208925828621831684231168,456271496),(1208930431303946153820160,462500488),(1208929278379147307024384,611391112),(2362336162945888714752,594613896),(1180597259015186153472,579744840),(4611699229747841024,294766216),(1208930431313841744838656,309211784),(1212467603510368942489600,613266056),(4612814117393203200,445751944),(1208925819623428505735168,456214152),(1208929278396735248404480,607237256),(2306968927378374656,475109000),(1186356228257627537408,579966600),(1155173338784563200,592548488),(1212467594476790015361024,613226120),(1208925822992337489395712,609097352),(1155177741121880064,592553032),(1182897469241363136512,477181000),(1208930431318243009495040,311538760),(1208925822996727009050624,458334792)],
   [1208932743909004480092160,1208931589862700551772160,3545247156193144672256,3545237030757313089536,3545237007690117484544,3545237017563186139136,3545237007677215834112,3545237035155326173184,1211292773119478101774336,3545237009889138642944,3547542858421647773696,8078335133389754368,8078337332410912768,1208931590988599384872960,1208932742783105646991360,3545247156159891181568,1211292778728101947445248,1184053793720505536512,1211292773121675011100672,3545237035153243574272,3545237017611457335296,2366953507047917817856,1208929281770092695132160,1208929285147789194434560,1208929284021890361333760,1208932740531307980789760,1208931587610902885570560,1208931589880242273062912]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s15 : s15.good = true := by decide +kernel

def s16 : Screen :=
  ⟨[[0,2,2,3,3,4,4,4,4,4]],
   [(1135047050721,543),(1208925819614632466386371,783),(1208925819617927746456995,791)],
   [(1208925819617936303734784,609011336),(1208925819617932012961792,610846344),(1208929278379177359196160,609269384),(1208929278383541058600960,611398280),(1212467594494373603115008,613003912),(2361183242551520403456,574998152),(1208925822996726950199296,610939528),(1152931402363191296,592496264),(9009399355957248,474269320),(1180591626217125330944,596166280),(1180597252415977226240,596259464),(1212467594476815776759808,612939400),(1152923740141535232,592492168),(1180591626217133711360,595936904),(1208929278383558221758464,611398728),(1186356230439485636608,596718216),(1128117187911680,474334856),(1212467594476790015475712,612938824),(1208925819617944893661184,608552584),(2361183242540785090560,594069128),(1180591622933622898688,596161160),(1180591626232151416832,579192456),(1208925822992363259174912,608581256),(4611687120099098624,591971976),(1212467594485577518481408,613233288),(2361192248668443402240,574928520),(1208925819623428493164544,458278536),(1208929282882742656237568,611426952),(1180597252424558837760,596259912),(1180593878014791581696,476721800),(1208929278383579696480256,611366536),(1180593892308442742784,596226696),(1180593878023373193216,476722248),(1186358480074619092992,596747336),(9008300918071296,591709832),(1130316209070080,444974728),(4504720615940096,577095304),(2305844144163012608,475051656),(2305844119466950656,592234120),(2362336169553679220736,594621512),(1144595901587456,577128072),(2271592100929536,474367624),(1152923713297989632,474793608),(1186356228274807390208,579909256),(1212467594476815785140224,612710024),(1208925828625131284463616,610879112),(2361184373931807670272,594162312),(1208930434678347356241920,462529160),(1208925828625131259428864,458372168)],
   [3545247158358891380736,8073835936087040000,3546389937976841887744,8078339535701950464,1208933892340073535397888,3549845333595624857600]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s16 : s16.good = true := by decide +kernel

def s17 : Screen :=
  ⟨[[0,2,2,4,4,4,4,4,4,4],[0,2,3,3,3,3,3,3,3,3]],
   [(1212467594476781416095111,903)],
   [(1208929278383541058600960,611398280),(1212467594485577518481408,613233288),(1208929282882742656237568,611426952),(1208930431303946153820160,462500488),(1180593878014791581696,476721800),(1212475664944905842655232,613528200),(1186358499831468589056,596750984),(1208929278379147307024384,611391112),(1182903104221275553792,596521608),(1208930434678347356241920,462529160),(1212467603483980696977408,613261960),(4612814130242519040,592065608),(1208925822996735531810816,610939976),(2362336162945888714752,594613896),(2368100771561992159232,479277704),(2361184376130889777152,478782024),(1182897481318861438976,596451976)],
   [1211288161418076190081024,3542931172364612993024,3545237008806821691392,1210107570923258685620224]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s17 : s17.good = true := by decide +kernel

def s18 : Screen :=
  ⟨[[0,2,3,3,3,3,3,3,4,4]],
   [(4625196817339019676,231),(4525645694620020,187),(4611699259811672428,219),(4625227603635138876,243)],
   [(1212467594485594681638912,613233736),(1186356228257658963968,563193480),(1186358480040292843520,596746888),(4612811952696199168,428975176),(1208925824118237425568768,160310920),(1186356245834779197440,579974216),(1180600627951126448128,562930824),(1182903093226192830464,477209224),(1212467603483980696977408,613261960),(1157425138596186112,561095752),(4612811936621398016,428975752),(1157434999905978368,428749960),(4611703611755333632,294761608),(1186356230456648794112,596718664),(4625197916888238080,429012104),(1212467594494382184726528,613004360),(2362336180531682803712,479011400),(1180597259013105649664,562967688),(1180600627942469404672,562931336),(1180600654305012221952,562934920),(2361184376149076213760,344798280),(1180593878023373193216,476722248),(1212467594485577518481408,613233288),(1208930431300664815520768,160540296),(1180597250225569007616,562964104),(1180591629530686425088,562902088),(2368100771579155316736,479278152),(1208930444811446517825536,611164808),(1208930434678347356241920,462529160),(1208925824127024962210816,160314504),(4613937852701475840,194094216),(1208925819623429579475968,158418568),(2362336172852214104064,479016008),(1208925824127028116455424,311309384),(2368100770479677113344,210871944),(2305847418014401536,193808008),(2362342918373230379008,594650184),(1186356228274807506944,563192904),(2368101915054068334592,479310920),(1208929278383558221758464,611398728),(1208930431303963316977664,462500936),(1208929278383541058600960,611398280),(1180593881313385316352,596222536),(9011599517942784,175256712),(4611688234666165248,177317512),(4612825112540874752,560870536),(4612811931252688896,560866952),(1152925919835457536,561067080),(1180600654307092725760,579712072),(1180600630115725017088,579707528)],
   [3546397817083690748928,3544094225874290740224,3542939055868405091328,2364647640971608067072,2366951232165990370304,3545238148983252061184,3542931172364679908352,1187515915058454465536,3545247157291647633408,3545247156193209747456,3545247156159891308544,3545237017611522410496,3545237017563186266112,3542941305469195521024,3544090851473105095680,3546396691184857648128,1184057146154103606272,1186359612548090694656,3545237008806888606720,2366953507047917944832,1210113335529687627204608,1210113335529687562256384,1210113335529720880695296,1211292773104133289936896,1211292773119511420340224]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s18 : s18.good = true := by decide +kernel

def s19 : Screen :=
  ⟨[[0,2,3,3,3,3,4,4,4,4]],
   [(17643843338736,63),(2271644710193522,315),(4525645694620020,187)],
   [(1208925822996727008862208,610677896),(1180597252416035889152,595997832),(1208925822992363259174912,608581256),(4613938917819822080,472265864),(1212467594476798622048256,612738696),(2361184386026494238720,478524552),(1208925823001129283354624,609104968),(2361189997933842407424,478557320),(1180597252424558837760,596259912),(2361184367369095487488,575026824),(1208925822996726950199296,610939528),(1130300170051584,577123464),(1180593892308501405696,595965064),(1208929282882776982487040,611427400),(2252934762995712,474363528),(1208929278396739476389888,609334344),(1208925824121527404077056,461780104),(1180593878014850244608,476460168),(1208925828625131259428864,458372168),(1212467594494373661777920,612742280),(1180597259015186153472,579744840),(4612814117424607232,589706376),(4504701355696128,445002888),(1163059003962556416,577909832),(1186358480040292843520,596746888),(2361184386026435575808,478786184),(1208925824140219101749248,610645128),(1208925822992333223763968,610674312),(2362342928234475290624,479081544),(2361184367369097715712,478520392),(1208925824127028116455424,311309384),(4505799760027648,444999304),(1208925828621862889852928,606971016),(4504701295009792,445002824),(4612814117370134528,592065160),(2256199002103808,342242440),(1163056802858799104,590492808),(1163056807086784512,592589896),(1186358480074619092992,596747336),(1208929282882742656237568,611426952),(2306968919891513344,590227080),(2361184367353016623104,478520968),(1208929278379160208674816,607233672),(1155177712130850816,342504520),(2305860602483970048,438978184),(1208925819632224590368768,455755400),(1208925828648219933933568,458376840),(1180593881318686851072,340669512),(1212467603484015023226880,613262408),(2368100771579155316736,479278152)],
   [3545237035155393224704,3545237035155334561792,3545237007685893763072,1211288161435660887011328,3541787259149138014208,8078339531469889536,3545237007677312217088,3466653515196149760,3541787259151283400704]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s19 : s19.good = true := by decide +kernel

def s20 : Screen :=
  ⟨[[0,2,3,3,4,4,4,4,4,4]],
   [(1208925819614632466386371,783)],
   [(1180591638311753269248,596153992),(1208929278379147307024384,611391112),(1208925822992333198622720,610932360),(1180597250219101421568,596252296),(1212467594476798596907008,612996744),(1212467594476790015361024,613226120),(4612811920494329856,592057992),(2361184367341180321792,594155144),(1208929282882742689759232,611423368),(1180593872522602119168,476714632),(1208925824118232031723520,462034568),(1208925823001129283354624,609104968),(1182903093226192830464,477209224),(1152925904838606848,592488072),(2361183250231995678720,441501320),(1186358480040326365184,596743304),(2362342918338937651200,594646152),(1186358480040292843520,596746888),(1208925822992337489395712,609097352),(1208925819617936303734784,609011336),(1208925828621832749613056,610866824),(2368100771579155316736,479278152),(2361189996835345825792,478811784),(1182897463732004225024,443160200),(4613937819327430656,474617480),(1163054605920141312,592582280),(1212467594476790032121856,613197448),(2362336180531682656256,478975112),(2362336169553679220736,594621512)],
   [8078339535718744064,3545247140783918727168]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s20 : s20.good = true := by decide +kernel

def s21 : Screen :=
  ⟨[[0,2,4,4,4,4,4,4,4,4],[0,3,3,3,3,3,3,3,3,4]],
   [],
   [(1212467594485577518481408,613233288),(1208929278383541058600960,611398280),(2368100771561992159232,479277704),(2305847424441254912,208745544),(1182897481318861438976,596451976),(1182897469224199979008,477180552),(2310346609948427264,208773768),(2361184367343337242624,344790664),(2310347708419997696,342991432),(1208925828621832749613056,610866824),(2361189997942365356032,478819400),(1208925824127024962404352,610902600),(1208925822996735531810816,610939976),(1212467603483980696977408,613261960),(2362336169536516063232,594621064),(1208930431303946153820160,462500488),(4612814130242519040,592065608),(4613937819348435968,194093704),(1180593881313385316352,596222536),(2361183259035599766528,210351176),(1208930431318239838535680,611132040),(2306979908531912704,592327752),(1208930431313858921627648,611136584),(1180593878023373193216,476722248),(4505807241741312,193606728),(1155177712130850816,342504520),(1180593872522602119168,476714632),(1208929278379147307024384,611391112),(1208930434678347356241920,462529160),(2368101896362404151296,479306376),(1208925824121535927025664,462042184),(2306973325420789760,342963272),(2305847408350790656,208745096),(2306973307184939008,342962824)],
   [1210108723843663780840448,1211288161418076190082048,1210108730595761433313280,3542939045967347023872,2364647638752106348544,1210113335520916179977216,3545235891678279335936,2364645389151315918848,8078339535752331264,3544084092769708213248,1211289314338481285301248,3542931172364612994048,1210107570923258685621248,3545237008806821692416,1208932743904563496714240,1211291625806588732997632,1211289322215379332988928,1210108723843663748366336,1210107570923258653147136,1211292769720902682378240,3545234755885996408832]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s21 : s21.good = true := by decide +kernel

def s22 : Screen :=
  ⟨[[0,3,3,3,3,3,3,4,4,4]],
   [(9033647789179128,125)],
   [(1208929282882742656237568,611426952),(2306968943484604416,473015368),(1186358480040292843520,596746888),(2306968913449127936,473014920),(1212467603483980696977408,613261960),(1208925819623442451927040,606942280),(1152939098944704512,573682760),(1186356230439485636608,596718216),(4612814117393203200,445751944),(1208929278383541058600960,611398280),(1182897481318878347264,596451912),(1163059003962556416,577909832),(1208925828625126968590336,458371720),(1212467594485577518481408,613233288),(1182908722725727043584,596484744),(2368101896362404151296,479306376),(1208930431318239855443968,611131976),(1155173338784600064,590455880),(1152939101090025472,573682312),(1208930444811446517825536,611164808),(1182903093226192830464,477209224),(1208930434678347356241920,462529160),(2310347708419997696,342991432),(1152923720814301184,590427208),(1180593878023373193216,476722248),(1157427303278510080,592523912),(2317103112088846336,475149384),(2362336172852214104064,479016008),(1186356245834779197440,579974216),(2310368600147492864,342996040),(1208930431318243009495040,311538760),(1163056807086784512,592589896),(1180600633416371798016,443692104),(2306973325420789760,342963272),(2361192275023430287360,344831048),(1208930431303946153820160,462500488),(1208929278383558221758464,611398728),(1152939148336828416,472720456),(2368101915054068334592,479310920),(2310347729827659776,475083848),(1208925824127028116455424,311309384),(1157427303293190144,577872520),(1208925822996735531810816,610939976),(1182897469224199979008,477180552)],
   [3545247156159891312640,1211292778728101947576320,1210113335529687562260480,3545237017563186270208,3545237007677215965184,8078337332411043840,8078335133389885440,2366953507047917948928]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s22 : s22.good = true := by decide +kernel

def s23 : Screen :=
  ⟨[[0,3,3,3,3,4,4,4,4,4]],
   [(1135047050721,543)],
   [(1152925904817766400,577811528),(1180591622925041418240,596161608),(9008303063457792,577029768),(1208925819617932012961792,610846344),(1180591626217125330944,596166280),(1208929278383558221758464,611398728),(2361183242551520403456,574998152),(1212467594494373603115008,613003912),(1208925819617944893661184,608552584),(1180597252415977226240,596259464),(1130316209070080,444974728),(4611687120103424000,445690952),(1208925822996726950199296,610939528),(4611687120103288832,589645448),(1186356230456648794112,596718664),(1152931404508577792,577816200),(1180591626232151416832,579192456),(1180591629515668733952,579646536),(1208929278383541058600960,611398280),(4611687120099098624,591971976),(9011598377115648,444909192),(1208929282882742656237568,611426952),(1208925819619030450847744,461948552),(1163056807086784512,592589896),(1134698165178368,321996424),(2305844113030791168,577291912),(1157435001986482176,445527112),(1208929278379177359196160,609269384),(1180593892308442742784,596226696),(2361183248032974520320,478725768),(2310347743786303488,342991944),(1208925824121527345414144,462041736),(4611688218541174784,472204936),(4512396796252160,439404168),(1180591629518875148288,443598472),(1208925823001129283354624,609104968),(2361192249740031557632,441594952),(1208925828621862793404416,608482952),(1152931402375761920,590431880),(1208930431300650835918848,457754248),(2361184386035017187328,478786632),(1212467594494382184726528,613004360)],
   [3545247158358891511808,3545237035155334578176,3545233647577205862400]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s23 : s23.good = true := by decide +kernel

def s24 : Screen :=
  ⟨[[0,3,3,4,4,4,4,4,4,4],[0,4,4,4,4,4,4,4,4,4],[2,2,2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,4]],
   [],
   [(1208925822996726950199296,610939528),(1180597252415977226240,596259464),(1186358480040326365184,596743304),(2361184367369097674752,478777992),(1212467603483980730499072,613258376),(1208929278379147307024384,611391112),(2362336180531682656256,478975112),(4613938917765349376,474624648),(1180593878014791581696,476721800),(2361183242542930477056,575456904),(1212467603483980663423104,613261832),(1182903093226226352128,477205640),(1208925828621832749613056,610866824),(1182897481318811107456,596451848),(1212467594485594681508096,613233728),(1180593872551593213952,596218504),(2362346296038658179072,479040648),(1182897463743838421248,596448320),(1182897463760984867200,596447744),(2361183241452036031745,76354624),(2310346608908174593,74555968),(2310346643201851648,208774208),(1208925828621831654899712,458364552),(1186356230439485636608,596718216),(2361183250248096547072,210580544),(2362336180531615563904,479011336),(2368101915054068269056,479310472),(1208930431318291327746304,611132480),(2310346609948360960,342987840),(2368100771579155185920,479278144)],
   [8078339535718809600,1210108730589189075173760]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s24 : s24.good = true := by decide +kernel

def s25 : Screen :=
  ⟨[[2,2,2,2,2,2,2,2,3,3]],
   [],
   [(1182897463743838421248,596448320),(1182897481318811107456,596451848),(1180600627918847082752,579703872),(1208930431300664815517952,611128384),(1180591629530684196992,562902024),(2362336162956642877696,479007808),(1180600627951027880192,562930752),(4512395787502594,143537288),(1186356230456648663296,596718656),(4512395787503874,543793728),(1186356245832631648384,476914184),(2362336162973789323648,479007232),(1180600627951126446336,476648000),(4612811952693971072,428975112),(2362336180531615563904,479011336),(2361192275023430156544,344831040),(1180591638361136957568,562897928),(2310347708419801344,342991424),(4625197916888236288,342729280),(1212467603483980696912128,613258304),(2310346643201851648,208774208),(1208930444811480843944192,611165248),(1180600630152196522240,579707968),(1182897463760984867200,596447744),(4611703611689271552,294761536),(2368100771562042425600,345088576),(4613938917819810048,328311360),(1157425138593958016,561095688),(1208925824127024895164544,610902536)],
   [3545237004400168337792]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s25 : s25.good = true := by decide +kernel

def s26 : Screen :=
  ⟨[[2,2,2,2,2,2,3,3,3,3]],
   [(17643843338736,63)],
   [(1128098997211144,589444232),(1128103233454336,591803456),(2252899392425992,472003720),(1208925819632221427863560,606188680),(1125902058529032,572666944),(1180593872551584735360,595960840),(1180593881313385120000,596222528),(1128107524227328,589968448),(1125902123536392,572667016),(1128103225073928,591541312),(1180593872525815054720,595960320),(1130300109226240,577123392),(2306968943484469504,473015360),(1155177702467108992,592552456),(1155177702534152448,592552512),(4504701286490240,445002760),(1180593881313318076544,596222472),(2361184376130889580800,478782016),(1208929282882742656172288,611423296),(1180593872517292105992,595698240),(2361184367369089196160,478520328),(2252907919442176,472527936),(2310347708419801344,342991424),(2256198942327040,342242368),(2306973307234156800,475112000),(1180600630115756409088,579707456),(2306987600885317888,328016448),(2361192249733656084736,344826432),(1180593872551685390592,579670592),(2306973307167113344,475111944),(1182897481318811107456,596451848),(1128107520164224,444965376),(1186356230439535902976,579969600),(1128103225073792,591803400),(1208925824118263161823360,610640904),(1208929278396786720899328,462234688),(1130306545385728,560608320),(4611687120099082496,438711360),(1157427303324582144,577872448),(4613951012447715584,592028224),(1186358499831468523776,596751424),(1212467594485594681508096,613233728),(2251800891629832,337785920),(2252903620288640,474362888),(1208925828621862793380096,606970944),(1157427303257538688,577872392)],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s26 : s26.good = true := by decide +kernel

def s27 : Screen :=
  ⟨[[2,2,2,2,3,3,3,3,3,3]],
   [],
   [(1208925819614633478078496,610829960),(1152921506758557712,592451208),(1180591620719567192096,596149896),(1125902058528800,591791752),(1125904203915296,577111688),(1180591622925041271040,596161600),(17593261891632,444860040),(1152921508918624544,474776640),(1208925819614633478094864,610801288),(1212467594476790015328512,612938816),(2251800891629600,474351240),(2362336162939496579104,478971016),(4503600703217696,444991112),(1208925819614637768851488,608994952),(2362336162956642877696,479007808),(1180591620719575572512,595920520),(1182897463726641807648,596411456),(4399122358288,444876424),(1208925819614637768867856,608966280),(1182897463726692122656,596411528),(1182897463761001513216,596419648),(1180591638311744839728,595854984),(1212467594476789998567456,613189256),(1180591629530684326272,476619264),(1208925824118232031690784,462030472),(1152921506758541344,592479880),(1155177702534152448,592552512),(1125902062719008,589956744),(2361184367341180289056,594151048),(1208929278379142999474192,609228424),(1208930434691541462155520,611202112),(1128103233454336,591803456),(1152923707941847296,592491584),(1208925819619035827929344,610841664),(1208929282882742656172288,611423296),(1208925824118232023310368,461768328),(1208925822992333190209568,610666120),(2306968913449058560,475108416)],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s27 : s27.good = true := by decide +kernel

def s28 : Screen :=
  ⟨[[2,2,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,3,3,3]],
   [],
   [(1180593872525814956160,596218888),(2361184367334737870912,478777480),(1180593872517233410112,596217992),(1182897463726658568256,596418696),(2362336180531615629376,479010888),(1208925824118228810498112,610898056),(1180591622925041271040,596161600),(1180591638309605785664,476614792),(1180593881313318076544,596222472),(2362336162956609355904,479007752),(1208930434678347322654848,462525448),(1182897463761001513216,596419648),(1208925824118237392044160,610898952),(1180591629530684326272,476619264),(1180591629515651825792,579646472),(1212467603484015023095936,613262344),(1182897463726641807424,596447368),(1208925824127024895164544,610902536),(1212467603483980663390336,613258248)],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s28 : s28.good = true := by decide +kernel

def screens := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 32000000 in
theorem valid_screens : screens.all Screen.good = true := by
  simp only [screens,List.all_nil,List.all_cons,ok_s0,ok_s1,ok_s2,ok_s3,ok_s4,ok_s5,ok_s6,ok_s7,ok_s8,ok_s9,ok_s10,ok_s11,ok_s12,ok_s13,ok_s14,ok_s15,ok_s16,ok_s17,ok_s18,ok_s19,ok_s20,ok_s21,ok_s22,ok_s23,ok_s24,ok_s25,ok_s26,ok_s27,ok_s28,Bool.and_true]

end SmallCritical.Cert

/- Incidence and permutation certificates -/

namespace SmallCritical.Cert
open GSearch

noncomputable def p39 : Packet :=
  ⟨[(1210108730589189075173760,[(1210108730589189075173760,654820258320)])],
   [⟨![3584,448,304,2088,1156,672,1288,2308,2192,1120],![10,11,5,4,9,8,7,6,3,1,0,2,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,672,1288,2308,2192,1122],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,672,1288,2308,2194,1120],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,672,1288,2310,2192,1120],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,672,2308,1288,1120,2192],![10,11,4,5,7,6,9,8,3,1,2,0,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,672,2308,1288,1120,2194],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,672,2308,1288,1122,2192],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,672,2308,1290,1120,2192],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,672,1290,2308,2192,1120],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,672,2310,1288,1120,2192],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1120,2192,2308,1288,672],![10,11,4,5,7,6,9,8,3,1,2,0,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,1120,2192,2308,1288,674],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1120,2192,2308,1290,672],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1120,2192,2310,1288,672],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1120,2308,2192,672,1288],![10,11,4,5,7,6,9,8,3,1,2,0,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,1120,2308,2192,672,1290],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1120,2308,2192,674,1288],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1120,2308,2194,672,1288],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1120,2194,2308,1288,672],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1120,2310,2192,672,1288],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1288,672,2192,2308,1120],![10,11,5,4,9,8,7,6,3,1,0,2,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,1288,672,2192,2308,1122],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1288,672,2192,2310,1120],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1288,672,2194,2308,1120],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1288,2192,672,1120,2308],![10,11,5,4,9,8,7,6,3,1,0,2,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,1288,2192,672,1120,2310],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1288,2192,672,1122,2308],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1288,2192,674,1120,2308],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1288,674,2192,2308,1120],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1288,2194,672,1120,2308],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2192,1120,1288,2308,672],![10,11,5,4,9,8,7,6,3,1,0,2,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,2192,1120,1288,2308,674],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2192,1120,1288,2310,672],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2192,1120,1290,2308,672],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2192,1288,1120,672,2308],![10,11,5,4,9,8,7,6,3,1,0,2,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,2192,1288,1120,672,2310],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2192,1288,1120,674,2308],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2192,1288,1122,672,2308],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2192,1122,1288,2308,672],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2192,1290,1120,672,2308],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2308,672,1120,1288,2192],![10,11,4,5,7,6,9,8,3,1,2,0,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,2308,672,1120,1288,2194],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2308,672,1120,1290,2192],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2308,672,1122,1288,2192],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2308,1120,672,2192,1288],![10,11,4,5,7,6,9,8,3,1,2,0,12],{0,1,2,3,4,5,6,7,8,9},203300490942807332369167⟩,⟨![3584,448,304,2088,1156,2308,1120,672,2192,1290],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2308,1120,672,2194,1288],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2308,1120,674,2192,1288],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2308,674,1120,1288,2192],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2308,1122,672,2192,1288],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,674,1288,2308,2192,1120],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,674,2308,1288,1120,2192],![11,9,5,3,7,4,10,8,6,1,2,0,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1122,2192,2308,1288,672],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1122,2308,2192,672,1288],![11,9,5,7,3,4,1,2,0,10,8,6,12],{0,1,2,3,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1290,672,2192,2308,1120],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,1290,2192,672,1120,2308],![11,9,7,1,5,2,10,6,8,3,4,0,12],{0,1,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2194,1120,1288,2308,672],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2194,1288,1120,672,2308],![11,9,7,5,1,2,3,4,0,10,6,8,12],{0,1,2,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2310,672,1120,1288,2192],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1156,2310,1120,672,2192,1288],![11,9,1,7,10,6,5,2,8,3,0,4,12],{0,2,3,4,5,6,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1158,672,1288,2308,2192,1120],![11,9,1,3,5,6,7,8,0,10,4,2,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3584,448,304,2088,1158,672,2308,1288,1120,2192],![11,9,1,3,5,6,7,8,0,10,4,2,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,304,2088,1158,1120,2192,2308,1288,672],![11,9,1,5,3,6,10,4,2,7,8,0,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3584,448,304,2088,1158,1120,2308,2192,672,1288],![11,9,1,5,3,6,10,4,2,7,8,0,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,304,2088,1158,1288,672,2192,2308,1120],![11,9,1,3,5,6,7,8,0,10,4,2,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1158,1288,2192,672,1120,2308],![11,9,1,3,5,6,7,8,0,10,4,2,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1158,2192,1120,1288,2308,672],![11,9,1,5,3,6,10,4,2,7,8,0,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1158,2192,1288,1120,672,2308],![11,9,1,5,3,6,10,4,2,7,8,0,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2088,1158,2308,672,1120,1288,2192],![11,9,1,3,5,6,7,8,0,10,4,2,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,304,2088,1158,2308,1120,672,2192,1288],![11,9,1,5,3,6,10,4,2,7,8,0,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,304,2092,1154,672,1288,2306,2192,1120],![11,3,9,1,7,8,5,6,0,10,2,4,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,304,2092,1154,672,2306,1288,1120,2192],![11,3,9,1,7,8,5,6,0,10,2,4,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3584,448,304,2092,1154,1120,2192,2306,1288,672],![11,5,9,1,10,4,3,6,2,7,0,8,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3584,448,304,2092,1154,1120,2306,2192,672,1288],![11,5,9,1,10,4,3,6,2,7,0,8,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3584,448,304,2092,1154,1288,672,2192,2306,1120],![11,3,9,1,7,8,5,6,0,10,2,4,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,304,2092,1154,1288,2192,672,1120,2306],![11,5,9,1,10,4,3,6,2,7,0,8,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,304,2092,1154,2192,1120,1288,2306,672],![11,5,9,1,10,4,3,6,2,7,0,8,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3584,448,304,2092,1154,2192,1288,1120,672,2306],![11,5,9,1,10,4,3,6,2,7,0,8,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,304,2092,1154,2306,672,1120,1288,2192],![11,3,9,1,7,8,5,6,0,10,2,4,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3584,448,304,2092,1154,2306,1120,672,2192,1288],![11,3,9,1,7,8,5,6,0,10,2,4,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3584,448,312,2084,1154,672,1284,2306,2192,1120],![11,5,10,9,1,4,7,0,8,3,6,2,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3584,448,312,2084,1154,672,2306,1284,1120,2192],![11,5,10,9,1,4,7,0,8,3,6,2,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3584,448,312,2084,1154,1120,2192,2306,1284,672],![11,3,7,9,1,8,10,2,4,5,6,0,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,312,2084,1154,1120,2306,2192,672,1284],![11,3,7,9,1,8,10,2,4,5,6,0,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3584,448,312,2084,1154,1284,672,2192,2306,1120],![11,5,10,9,1,4,7,0,8,3,6,2,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3584,448,312,2084,1154,1284,2192,672,1120,2306],![11,5,10,9,1,4,7,0,8,3,6,2,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,312,2084,1154,2192,1120,1284,2306,672],![11,3,7,9,1,8,10,2,4,5,6,0,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,312,2084,1154,2192,1284,1120,672,2306],![11,5,10,9,1,4,7,0,8,3,6,2,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,448,312,2084,1154,2306,672,1120,1284,2192],![11,3,7,9,1,8,10,2,4,5,6,0,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3584,448,312,2084,1154,2306,1120,672,2192,1284],![11,3,7,9,1,8,10,2,4,5,6,0,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3584,480,280,2068,1154,656,1284,2306,2184,1104],![11,10,5,7,0,9,1,4,8,3,2,6,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3584,480,280,2068,1154,656,2306,1284,1104,2184],![11,10,5,7,0,9,1,4,8,3,2,6,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3584,480,280,2068,1154,1104,2184,2306,1284,656],![11,7,3,10,2,9,1,8,4,5,0,6,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,480,280,2068,1154,1104,2306,2184,656,1284],![11,10,5,7,0,9,1,4,8,3,2,6,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,480,280,2068,1154,1284,656,2184,2306,1104],![11,7,3,10,2,9,1,8,4,5,0,6,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3584,480,280,2068,1154,1284,2184,656,1104,2306],![11,7,3,10,2,9,1,8,4,5,0,6,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3584,480,280,2068,1154,2184,1104,1284,2306,656],![11,7,3,10,2,9,1,8,4,5,0,6,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3584,480,280,2068,1154,2184,1284,1104,656,2306],![11,7,3,10,2,9,1,8,4,5,0,6,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3584,480,280,2068,1154,2306,656,1104,1284,2184],![11,10,5,7,0,9,1,4,8,3,2,6,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3584,480,280,2068,1154,2306,1104,656,2184,1284],![11,10,5,7,0,9,1,4,8,3,2,6,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3840,224,152,2068,1090,592,1156,2178,2120,1072],![11,7,10,3,2,5,0,6,9,1,8,4,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3840,224,152,2068,1090,592,2178,1156,1072,2120],![11,10,7,5,0,3,2,6,9,1,4,8,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3840,224,152,2068,1090,1072,2120,2178,1156,592],![11,10,7,5,0,3,2,6,9,1,4,8,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3840,224,152,2068,1090,1072,2178,2120,592,1156],![11,10,7,5,0,3,2,6,9,1,4,8,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3840,224,152,2068,1090,1156,592,2120,2178,1072],![11,7,10,3,2,5,0,6,9,1,8,4,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3840,224,152,2068,1090,1156,2120,592,1072,2178],![11,7,10,3,2,5,0,6,9,1,8,4,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩,⟨![3840,224,152,2068,1090,2120,1072,1156,2178,592],![11,7,10,3,2,5,0,6,9,1,8,4,12],{0,1,2,3,4,5,7,8,9},86529656779343738183⟩,⟨![3840,224,152,2068,1090,2120,1156,1072,592,2178],![11,7,10,3,2,5,0,6,9,1,8,4,12],{0,1,2,3,4,5,6,8,9},86529656779343738183⟩,⟨![3840,224,152,2068,1090,2178,592,1072,1156,2120],![11,10,7,5,0,3,2,6,9,1,4,8,12],{0,1,2,3,4,5,6,7,8},86529656779343738183⟩,⟨![3840,224,152,2068,1090,2178,1072,592,2120,1156],![11,10,7,5,0,3,2,6,9,1,4,8,12],{0,1,2,3,4,5,6,7,9},86529656779343738183⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p39 : p39.good = true := by decide +kernel

noncomputable def p34 : Packet :=
  ⟨[(6926545074597839300,[(3549845333595624857600,8946685830)]),(1211291624697208401691648,[(1211288161418076190081024,234435920400)]),(1211292776490599071220736,[(3542931172364612993024,234470265360)]),(2363502599649571864800,[(3545237008806821691392,5138438040)]),(2365803956651396596048,[(1210107570923258685620224,5227565640)]),(1211288169299414214672384,[(3546397817083690748928,151740053520),(3544094225874290740224,156285630480),(3542939055868405091328,357124634640),(2364647640971608067072,498840725520),(2366951232165990370304,507681265680)]),(1210113333294397653155840,[(3545238148983252061184,216165607440),(3542931172364679908352,155532744720)]),(4616198431428417690,[(1187515915058454465536,6280196760)]),(2365803952279084288204,[(3545247157291647633408,4886722185)]),(2365803952279084280020,[(3545247156193209747456,4886722185)]),(2363493605670243217624,[(3545247156159891308544,4886722185)]),(2365803943465794636004,[(3545237017611522410496,4886722185)])],
   [⟨![3584,2432,1120,784,2120,676,2066,1284,2081,1048],![9,11,5,7,8,2,1,10,6,3,0,4,12],{0,1,2,3,5,6,7,8,9},386338515792158882071⟩,⟨![3584,2432,1120,2072,1284,2114,784,2081,708,1041],![7,9,5,11,8,1,2,10,6,3,0,4,12],{0,1,2,3,4,5,6,8,9},386338515792158882071⟩,⟨![3584,2432,1120,2072,1284,2114,660,2081,832,1041],![9,7,10,1,2,11,8,5,6,3,4,0,12],{0,1,2,3,4,5,6,8,9},386338515792158882071⟩,⟨![3584,2432,1120,792,2116,672,2066,1160,2081,1044],![7,1,9,10,2,8,11,6,5,3,4,0,12],{0,1,2,3,5,6,7,8,9},386338515792158882071⟩,⟨![3840,2240,1072,648,1092,416,578,2088,336,1034],![9,1,5,10,7,11,0,4,8,2,6,3,12],{0,1,2,3,4,5,6,8,9},381726864958544443671⟩,⟨![3840,2240,1072,648,2084,400,580,1154,352,1036],![9,5,10,1,7,11,4,0,8,2,6,3,12],{0,1,2,3,5,6,7,8,9},381726864958544443671⟩,⟨![3584,2432,1120,784,648,2116,1168,2090,1284,578],![11,2,10,5,8,9,1,6,7,0,4,3,12],{0,1,3,4,5,6,7,8,9},238751324180540609687⟩,⟨![3584,2432,1120,784,648,2118,1168,2088,1284,546],![11,9,5,10,8,1,2,7,6,4,0,3,12],{0,1,2,3,4,5,6,7,8},238751324180540609687⟩,⟨![3584,2432,112,76,42,2057,1312,788,2114,2084],![9,7,6,10,11,5,8,1,2,3,4,0,12],{0,1,3,4,5,6,7,8,9},58908853843435481163⟩,⟨![3584,2432,112,76,42,2057,1312,1172,2114,2084],![9,7,6,10,11,5,8,3,4,1,2,0,12],{0,1,3,4,5,6,7,8,9},58908853843435481163⟩,⟨![3584,2432,112,76,42,2057,1298,832,2084,2114],![9,6,7,10,11,8,5,1,2,4,3,0,12],{0,1,3,4,5,6,7,8,9},58908853843435481163⟩,⟨![3584,2432,112,76,42,2057,1298,1216,2084,2114],![9,6,7,10,11,8,5,4,3,1,2,0,12],{0,1,3,4,5,6,7,8,9},58908853843435481163⟩,⟨![3584,2432,112,76,1282,553,194,280,1089,832],![7,9,4,3,1,2,0,10,6,5,8,11,12],{1,2,3,4,5,6,7,8,9},88823114890423069767⟩,⟨![3584,2432,112,76,1282,553,194,292,1089,832],![7,9,1,2,4,3,0,10,6,5,8,11,12],{1,2,3,4,5,6,7,8,9},88823114890423069767⟩,⟨![3584,2432,112,76,42,1282,2068,194,1048,1188],![11,4,2,0,5,3,1,8,9,7,6,10,12],{0,1,2,3,4,5,6,8,9},51974677105337988871⟩,⟨![3584,2432,112,76,42,1282,2068,194,1060,1176],![11,4,5,3,2,0,1,8,9,7,6,10,12],{0,1,2,3,4,5,6,8,9},51974677105337988871⟩,⟨![3584,2432,112,76,42,1282,2113,280,578,2070],![7,2,3,4,6,5,0,9,11,1,10,8,12],{0,1,2,3,5,6,7,8,9},381726881606142032899⟩,⟨![3584,2432,112,76,42,1282,2113,292,578,2070],![7,2,6,5,3,4,0,9,11,1,10,8,12],{0,1,2,3,5,6,7,8,9},381726881606142032899⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p34 : p34.good = true := by decide +kernel

noncomputable def p24 : Packet :=
  ⟨[(2319353859704783116,[(1181751308619809341440,13292960100),(3541785006249745629184,8964511620),(1182900854623718916096,4906521990)])],
   [⟨![3584,448,2096,1288,548,656,104,290,769,1185],![7,1,9,5,10,2,3,4,0,8,6,11,12],{0,1,2,3,4,6,7,8,9},49635042731721260035⟩,⟨![3584,448,2096,1288,548,2180,290,104,648,1184],![11,9,3,7,1,0,8,6,10,4,5,2,12],{0,1,2,3,4,5,6,7,8,9},240927220283137995339270⟩,⟨![3584,448,2096,1288,548,2180,290,104,648,1185],![9,7,3,5,1,0,6,11,8,4,10,2,12],{0,1,2,4,5,6,7,8,9},449933106726074351110⟩,⟨![3584,448,2096,1288,548,2180,290,104,1092,1184],![11,9,4,8,1,0,7,5,10,3,6,2,12],{0,1,2,3,4,5,6,7,8,9},240927220283137995339270⟩,⟨![3584,448,2096,1288,548,2180,290,104,1092,1185],![9,1,5,3,7,0,4,10,2,6,11,8,12],{0,1,2,3,4,6,7,8,9},449933106726074351110⟩,⟨![3584,448,2096,1288,548,2180,290,104,649,1184],![11,9,6,2,7,0,1,4,10,5,3,8,12],{0,1,2,3,4,5,7,8,9},349431788630851016755⟩,⟨![3584,448,2096,1288,548,2180,290,104,1093,1184],![11,9,5,1,7,0,2,3,10,6,4,8,12],{0,1,2,3,4,5,7,8,9},349431788630851016755⟩,⟨![3584,448,2096,1288,548,2180,290,105,648,1184],![9,10,1,3,11,7,5,0,6,4,8,2,12],{0,1,2,4,5,6,7,8,9},171862736617142515843⟩,⟨![3584,448,2096,1288,548,2180,290,105,1092,1184],![9,10,4,5,11,7,3,8,6,1,0,2,12],{0,2,3,4,5,6,7,8,9},171862736617142515843⟩,⟨![3584,448,2096,1288,548,2180,291,104,648,1184],![9,10,7,5,11,4,2,0,1,6,3,8,12],{0,1,3,4,5,6,7,8,9},51895837711429821973⟩,⟨![3584,448,2096,1288,548,2180,291,104,1092,1184],![9,10,6,2,11,4,5,3,1,7,0,8,12],{0,1,3,4,5,6,7,8,9},51895837711429821973⟩,⟨![3584,448,2096,1288,548,2182,289,104,648,1184],![9,11,3,7,1,0,8,6,10,4,5,2,12],{0,1,2,3,4,5,6,7,9},58908853843435481163⟩,⟨![3584,448,2096,1288,548,2182,289,104,1092,1184],![9,11,3,7,1,0,8,6,10,4,5,2,12],{0,1,2,3,4,5,6,7,9},58908853843435481163⟩,⟨![3584,448,2096,1288,550,2180,289,104,648,1184],![11,9,5,4,10,7,1,0,2,3,8,6,12],{1,2,3,4,5,6,7,8,9},171862736617142515843⟩,⟨![3584,448,2096,1288,550,2180,289,104,1092,1184],![11,9,3,1,10,7,4,8,2,5,0,6,12],{0,1,2,3,4,6,7,8,9},171862736617142515843⟩,⟨![3584,448,2096,1292,546,2178,289,104,648,1184],![1,7,11,3,9,0,4,5,2,8,6,10,12],{0,1,2,3,4,5,6,7,9},58908853843435481163⟩,⟨![3584,448,2096,1292,546,2178,289,104,1090,1184],![1,7,11,3,9,0,4,5,2,8,6,10,12],{0,1,2,3,4,5,6,7,9},58908853843435481163⟩,⟨![3584,448,2104,1284,546,2178,289,100,644,1184],![11,2,6,9,10,4,7,0,8,5,3,1,12],{0,1,2,3,4,5,7,8,9},51895837711429821973⟩,⟨![3584,448,2104,1284,546,2178,289,100,1090,1184],![11,5,7,9,10,4,6,3,8,2,0,1,12],{0,1,2,3,4,5,7,8,9},51895837711429821973⟩,⟨![3584,480,2072,1284,530,2178,273,84,644,1168],![1,8,4,9,0,11,3,6,2,7,5,10,12],{0,1,2,3,4,5,6,7,9},58908853843435481163⟩,⟨![3584,480,2072,1284,530,2178,273,84,1090,1168],![1,8,4,9,0,11,3,6,2,7,5,10,12],{0,1,2,3,4,5,6,7,9},58908853843435481163⟩,⟨![3840,224,2072,1156,530,2114,145,52,580,1104],![9,4,8,1,0,7,5,10,11,3,6,2,12],{0,1,2,3,4,5,6,7,9},58908853843435481163⟩,⟨![3840,224,2072,1156,530,2114,145,52,1058,1104],![9,4,8,1,0,7,5,10,11,3,6,2,12],{0,1,2,3,4,5,6,7,9},58908853843435481163⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p24 : p24.good = true := by decide +kernel

noncomputable def p22 : Packet :=
  ⟨[(6917529079222831508,[(1212472207298606103810048,4919159160),(1212469901455599037599744,8945691015)]),(30822837144008,[(1186359609245153906688,4902639225),(1208931587605355940564992,8929109385)]),(2361183243693992354244,[(3547542850684265316352,4902454935)]),(6926536261339613636,[(1212467597864387483815936,9500187000),(1212474512015722926854144,13239609495),(1212473359095317831634944,8945691015),(1212471053254507641196544,4919159160)]),(1210113331033801685630976,[(1210107570914462584061952,451902973200),(1210113329892494674018304,383183492640)]),(1211291623567992805265408,[(1210106418000652381765632,87569045280),(1184053767335483326464,237337351440)]),(1211291623571273086552064,[(3542939045967345909760,160582669440),(3542931172364579405824,87568229760)]),(1212472208440989086547968,[(1210108722710067284066304,384190256160),(1210112178096889974013952,452909671440)]),(1211288169305996255199232,[(2362339546147458170880,164140258320),(1210108730590260677885952,86526957360)])],
   [⟨![3584,448,56,292,2192,1059,266,769,530,1296],![10,5,9,1,0,2,11,8,4,6,3,7,12],{0,1,2,4,5,6,7,8,9},61163131882843765015⟩,⟨![3584,448,56,292,2066,1154,1041,148,1120,2209],![7,5,3,1,0,2,9,4,11,10,8,6,12],{0,1,2,4,5,6,7,8,9},243354003003338422807⟩,⟨![3584,448,56,292,2067,1154,1033,266,1120,1296],![4,5,11,3,1,9,10,6,2,7,0,8,12],{0,1,2,4,5,6,7,8,9},49662627275306448390⟩,⟨![3584,448,56,262,2081,2180,1312,147,2058,2320],![7,5,3,6,9,8,11,4,10,1,2,0,12],{0,1,2,4,5,6,7,8,9},449835069582656695319⟩,⟨![3584,448,56,262,2081,1157,2320,162,548,1312],![7,3,5,1,2,0,11,4,10,6,9,8,12],{0,1,2,4,5,6,7,8,9},449835069582656695319⟩,⟨![3840,2240,1072,648,580,2082,1096,530,352,1154],![11,10,7,1,9,6,0,3,5,8,2,4,12],{0,1,3,4,5,6,7,8,9},310222324375056905991⟩,⟨![3840,2240,1072,648,580,2082,1096,530,352,2072],![11,9,7,3,10,6,0,1,5,8,4,2,12],{0,1,2,3,4,6,7,8,9},310222324375056905991⟩,⟨![3840,2240,1072,648,580,2082,1156,545,1090,416],![10,11,7,3,9,1,6,0,2,4,8,5,12],{0,1,2,3,4,6,7,8,9},247964563121891268935⟩,⟨![3840,2240,1072,648,580,2082,1156,545,2068,416],![10,9,6,3,11,1,7,0,2,4,5,8,12],{0,1,3,4,5,6,7,8,9},247964563121891268935⟩,⟨![3584,2496,1072,776,644,1034,608,1281,530,1092],![11,9,4,8,10,2,1,3,7,0,6,5,12],{0,1,2,3,4,5,6,8,9},98047049877229417990⟩,⟨![3840,2240,1072,2060,648,292,1096,2082,280,608],![11,9,1,0,7,10,5,3,8,4,6,2,12],{0,1,2,3,4,5,6,7,8},49671071536319059459⟩,⟨![3840,2240,1072,648,1030,416,580,1096,2084,1153],![1,10,11,3,9,8,5,0,7,4,2,6,12],{0,1,2,3,4,5,7,8,9},49635042731721260035⟩,⟨![3840,2240,1072,648,1030,416,2060,1096,2082,1153],![1,11,10,3,9,8,5,0,7,4,2,6,12],{0,1,2,3,4,5,7,8,9},49635042731721260035⟩,⟨![3840,2240,1072,648,1030,608,388,1153,2084,1096],![1,9,8,3,10,11,5,0,7,4,2,6,12],{0,1,2,3,4,6,7,8,9},49635042731721260035⟩,⟨![3840,2240,1072,648,1030,2088,388,1153,2068,1096],![1,7,8,4,6,5,3,2,9,10,0,11,12],{0,1,2,3,4,5,7,8,9},449933106726074351110⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p22 : p22.good = true := by decide +kernel

noncomputable def p25 : Packet :=
  ⟨[(2365797196883988447528,[(1211288161409280088522752,14536971540),(1211292768591707478474752,14251759140)]),(6917531278279577904,[(1181747926529558495232,13524031860),(1208926978172241135583232,9497434500),(1208932742774262346072064,8929053015),(1208931590978657646067712,4902455655)]),(2361192268442567315784,[(1210107570923258652033024,8916408390)]),(6922052418561802568,[(3541778249758309138432,9504757140),(1211287008495469886226432,13530305940),(1210108727215859492241408,4905580695),(1210107575420254792237056,8931129495)]),(2365803952279119888720,[(3545237017577128132608,13191583110)]),(2361196769828139049312,[(1210113329896896990445568,4888021095),(3545237008806788104192,8913377640)]),(2363502595251609157984,[(3545234772370072436736,8946685830)]),(2365797188100746707336,[(1211288161418076156493824,8931277110)]),(26429156905378,[(1188665452254378090496,4902639990),(3547542850684281970688,8929171815),(1211292770846795068628992,13223029080)])],
   [⟨![3584,448,2096,1288,164,146,1153,554,2306,2184],![9,5,11,3,1,2,10,4,6,7,8,0,12],{0,1,2,3,5,6,7,8,9},61152994992751473751⟩,⟨![3584,448,2104,1284,162,145,644,1057,1104,1160],![4,11,9,5,1,3,2,6,10,8,0,7,12],{0,1,2,3,5,6,7,8,9},98047049877229417990⟩,⟨![3584,448,2096,268,1064,646,100,1296,2306,800],![11,7,1,2,9,6,4,3,0,5,10,8,12],{1,2,3,4,5,6,7,8,9},98047049877229417990⟩,⟨![3584,448,304,2088,1156,580,88,672,1288,1120],![10,11,3,7,9,6,5,4,8,1,0,2,12],{0,1,2,3,4,5,6,7,8,9},212604544966024378348359⟩,⟨![3584,448,304,2088,1156,580,88,672,1288,1122],![11,7,8,5,3,4,2,1,0,10,6,9,12],{0,1,2,3,5,6,7,8,9},49635054899661125191⟩,⟨![3584,448,304,2088,1156,580,88,672,1290,1120],![11,10,7,3,4,2,0,5,6,8,1,9,12],{0,1,2,3,5,6,7,8,9},95774420909964678221⟩,⟨![3584,448,304,2088,1156,580,88,674,1288,1120],![11,10,4,8,7,1,0,6,5,3,2,9,12],{0,1,3,4,5,6,7,8,9},95774420909964678221⟩,⟨![3584,448,304,2088,1156,580,90,672,1288,1120],![11,9,10,5,2,0,3,7,1,8,4,6,12],{0,1,2,3,4,6,7,8,9},61144551293205001367⟩,⟨![3584,448,304,2088,1156,582,88,672,1288,1120],![11,9,2,8,10,4,3,1,7,5,0,6,12],{0,1,2,3,4,5,7,8,9},61144551293205001367⟩,⟨![3584,448,304,2088,1158,580,88,672,1288,1120],![11,9,2,7,8,4,0,5,6,1,3,10,12],{0,1,2,3,4,5,6,8,9},238751324180540609687⟩,⟨![3584,448,304,2092,1154,578,88,672,1288,1120],![11,8,9,1,2,4,0,6,5,7,3,10,12],{1,2,3,4,5,6,7,8,9},51895837711429821973⟩,⟨![3584,448,312,2084,1154,578,84,672,1284,1120],![11,8,1,9,2,3,0,6,5,7,4,10,12],{0,1,2,3,4,5,6,7,9},238751324180540609687⟩,⟨![3584,480,280,2068,1154,578,76,656,1284,1104],![9,6,1,10,3,11,4,5,2,8,0,7,12],{0,1,2,4,5,6,7,8,9},349431788630851016755⟩,⟨![3840,224,152,2068,1090,546,44,592,1156,1072],![11,2,7,8,3,0,5,6,9,1,4,10,12],{0,1,2,4,5,6,7,8,9},51895837711429821973⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p25 : p25.good = true := by decide +kernel

noncomputable def p20 : Packet :=
  ⟨[(2361194500451171664268,[(3545235891678262476800,4887709545)]),(2361194500442581729684,[(1210113329896896974700544,4887701625)]),(4613942218535829912,[(1210113335520916130643968,5169895545)]),(6917555416004102564,[(1210107566415260979060736,4920457065),(1184051514436137017344,14094312825),(1210108718210862460985344,5205665625),(3542928912866040897536,14095422825),(1211288156908976827555840,9784792665)]),(2361192250867531727272,[(3545237008806772359168,18020271705),(3545237005503949848576,8929052025)]),(2361183267840352881096,[(1208931587605355938594816,8929117545),(1208929284014146538586112,4902585945)]),(6657203636632,[(1212467603494988682380288,13993662585),(1186358483342036328448,4902455145)]),(2361183243693983957396,[(1212467605745688967790592,4886718345)]),(2361183243693983941028,[(1212467604620888572575744,4902447225)]),(2361183267859613286808,[(1208932740526859471699968,8929109385),(1208929285140045371686912,4902573705)]),(6917555450282131908,[(1208929282888246641057792,14077470825)]),(3546397825870122336256,[(2366951229961491468288,156860028720)])],
   [⟨![3584,448,304,2060,1034,168,1281,89,2306,776],![3,1,11,9,7,8,5,6,0,10,4,2,12],{0,1,2,3,5,6,7,8,9},449832817778816477699⟩,⟨![3584,448,304,2060,162,1064,148,648,1284,612],![11,3,8,1,7,4,5,0,6,2,9,10,12],{0,1,2,3,4,6,7,8,9},247964563122999547395⟩,⟨![3584,448,304,2060,162,1064,262,1156,776,612],![11,7,8,1,3,4,5,6,0,2,9,10,12],{0,1,2,3,4,6,7,8,9},247964563122999547395⟩,⟨![3584,448,304,140,2088,1282,86,2178,1060,2308],![11,5,3,9,7,8,2,1,0,10,6,4,12],{0,1,2,3,4,5,6,7,9},61152998774587618391⟩,⟨![3584,448,304,140,2088,1283,146,2177,1048,1184],![8,2,9,10,1,4,6,0,5,11,3,7,12],{1,2,3,4,5,6,7,8,9},61189027580198090246⟩,⟨![3584,480,280,134,2068,1096,42,2114,524,2184],![11,1,9,0,8,2,5,3,7,10,6,4,12],{0,1,2,3,4,5,6,7,9},61152998774587618391⟩,⟨![3584,448,56,2336,1044,146,644,102,2184,1184],![11,4,5,9,3,1,8,0,7,6,2,10,12],{0,1,2,4,5,6,7,8,9},49662627275306448390⟩,⟨![3584,448,56,2336,1044,146,1153,273,2184,1290],![5,7,3,2,0,1,10,8,6,11,4,9,12],{0,1,2,4,5,6,7,8,9},243354003003338422807⟩,⟨![3584,448,56,2336,1044,142,1090,274,2120,1288],![9,5,10,3,6,7,1,2,0,11,4,8,12],{0,1,2,3,4,5,6,7,9},61163131882843765015⟩,⟨![3584,448,56,2336,148,1042,1153,162,1288,1124],![1,5,4,9,3,6,7,0,8,10,2,11,12],{0,1,3,4,5,6,7,8,9},49635042731721260035⟩,⟨![3584,448,56,2336,148,1042,1153,273,1120,1292],![3,1,10,9,2,6,5,4,11,7,0,8,12],{0,1,3,4,5,6,7,8,9},449933106726074351110⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p20 : p20.good = true := by decide +kernel

noncomputable def p13 : Packet :=
  ⟨[(4616198452878164432,[(1212473370346623630049280,69311227785),(1210114485070197208121344,69563872905)]),(2363493614431942934976,[(1212471053258904628822016,22601103000)]),(4620715212243419592,[(1212471057763612426764288,69562886040),(1212468750786993854611456,69329967000)]),(13524005957091808,[(1212471058877452021399552,69564975495)]),(4625201223962952160,[(1212471056623436063309824,69846132120)]),(1210106421381650628872192,[(1181747926529550196736,646263878160)]),(1211288169308193122566144,[(1211292768591737502437376,100438393680),(3545234772358248726528,310942048560)]),(1211288169305994101407744,[(2364647636584197394432,242205464400)]),(1211288164806792520548352,[(2362339546147449872384,168601147440)]),(1210111034199090206507008,[(1210113329891425187401728,576087216960),(1210113331038165348319232,576942846240)]),(1211289309851400118894592,[(1184057141766692933632,241965822240),(1208931590978687670030336,100229808960)]),(1210111031946193037066240,[(1184053769532325691392,78236903760),(3542931172355981115392,82246662480)])],
   [⟨![3584,2432,1120,2128,840,2088,1156,2054,548,1296],![11,9,10,2,6,1,5,7,8,3,4,0,12],{0,1,2,3,4,5,6,7,8},61189027580198090246⟩,⟨![3584,2432,1120,848,1288,1168,2084,644,1030,2120],![11,9,10,6,2,7,8,1,5,3,0,4,12],{0,1,2,3,4,5,6,7,8},61189027580198090246⟩,⟨![3584,2432,1120,792,2116,1042,2088,1160,2065,1284],![3,11,9,1,4,2,10,6,5,7,8,0,12],{0,1,2,3,4,5,6,7,8},208770298523397679383⟩,⟨![3840,2240,1072,648,352,532,1096,1156,578,400],![11,8,3,1,5,9,10,0,6,2,4,7,12],{0,2,3,4,5,6,7,8,9},49635054899661125191⟩,⟨![3840,2240,1072,648,352,532,1096,2072,578,400],![11,7,9,3,10,6,0,1,5,8,4,2,12],{0,1,2,3,4,5,6,7,8},310222324375056905991⟩,⟨![3840,2240,1072,648,2084,530,1156,400,580,2072],![11,8,5,1,10,9,3,0,7,2,6,4,12],{0,1,2,3,4,5,6,8,9},49635054899661125191⟩,⟨![3584,2432,1120,2072,1030,2113,848,1281,2084,1168],![6,9,10,11,4,2,1,3,5,7,0,8,12],{0,1,2,3,4,6,7,8,9},208764106073910044951⟩,⟨![3584,2432,1120,2072,1030,848,2053,1168,1281,2114],![9,8,10,3,4,11,7,5,6,1,2,0,12],{0,1,3,4,5,6,7,8,9},58858977715303757318⟩,⟨![3840,2240,1072,648,292,1096,386,608,336,1156],![11,8,1,9,3,0,5,10,2,6,4,7,12],{0,2,3,4,5,6,7,8,9},49635054899661125191⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p13 : p13.good = true := by decide +kernel

noncomputable def p31 : Packet :=
  ⟨[(2363498113633624408396,[(3544084092769708082176,9756349305),(1208932743904563496583168,5425800585),(1211291625806588732866560,5175125385)]),(2319356041562849612,[(1210113335520916179846144,8928986745),(3545235891678279204864,4887705705)]),(2365803952279134568778,[(1210113335546197381939200,8913323385)]),(6926553853513075024,[(1210113335529686520922112,8914494615)]),(2365797196883980091728,[(1210113335529670430523392,9417823335),(3545237017561072238592,5138519430)]),(4622949432822991208,[(1211292769720902682247168,8914241385),(3545234755885996277760,4919294025)]),(2365797205692949500296,[(1210113329896889482575872,10340610420)]),(2365803956642838028690,[(1211289314338481285170176,5209793865),(1211289322215379332857856,10041627705)]),(2319362621469458822,[(1210113335528621335446528,8929040505)]),(2363502595260199043468,[(2364645389151315787776,10292917305)]),(2365803943465878389138,[(1210113335529720813649920,8913250425),(3545237017611455365120,8914241385)]),(2363493596857037324696,[(1210113335529687560159232,8929040505)])],
   [⟨![3584,448,2104,262,1057,148,800,1154,1036,1296],![4,9,8,7,5,3,11,10,6,1,0,2,12],{0,1,2,3,4,6,7,8,9},88823114890423069767⟩,⟨![3584,448,2104,262,1057,148,2305,1154,1036,1296],![1,9,8,7,5,2,11,10,6,4,0,3,12],{0,1,2,3,4,6,7,8,9},88823114890423069767⟩,⟨![3584,448,304,2060,1034,770,2208,104,265,664],![7,1,9,8,3,4,5,6,0,2,10,11,12],{0,1,2,3,4,5,6,8,9},381726881606142032899⟩,⟨![3584,448,304,2060,1034,770,2208,152,265,616],![7,1,9,8,5,6,3,4,0,2,10,11,12],{0,1,2,3,4,5,6,8,9},381726881606142032899⟩,⟨![3584,448,304,2060,1034,1184,772,265,104,664],![7,9,1,8,3,4,5,6,0,2,11,10,12],{0,1,2,3,4,5,6,7,9},381726881606142032899⟩,⟨![3584,448,304,2060,1034,1184,772,265,152,616],![7,9,1,8,5,6,3,4,0,2,11,10,12],{0,1,2,3,4,5,6,7,9},381726881606142032899⟩,⟨![3584,448,304,2060,1034,1281,168,88,2306,776],![11,3,1,0,8,6,7,5,9,10,4,2,12],{0,1,2,3,4,5,6,7,8,9},1842326097445253346781719⟩,⟨![3840,224,152,2054,1029,641,84,44,1154,388],![7,9,0,6,4,5,3,1,2,11,8,10,12],{0,1,2,3,4,5,6,7,9},51905419906803850499⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p31 : p31.good = true := by decide +kernel

noncomputable def p30 : Packet :=
  ⟨[(13528425514078506,[(3542933441746909016064,5142501270),(1211288159186060029472768,9419643030)]),(4521234849243462,[(3545237026359241383936,8913262470)]),(2365799433294967865712,[(3549848707979647426560,9686182200)]),(4521236952715666,[(1208933896839257936404480,13191444585),(1208933895714457541189632,8913254760)]),(15780225313049032,[(1212467601259678314541056,13445126295),(1212467600134877919326208,9418594695),(1212467597885277128896512,5140404600)]),(1211292768615911800311808,[(2364647638752106217472,447903789840)]),(1211292768615911796146176,[(1208931590984174524236800,306421785360)]),(1211292768611513753829376,[(1211292769737402882262016,307176760080),(1210113331038190077805568,234161271840)]),(1211288169301598217076736,[(1210108723843663780709376,161135293200),(1211288161418076189950976,156858147600),(1210108730595761433182208,88104072480),(3542939045967346892800,83559540000)]),(1212472207315124613185536,[(2364647642071051600896,580934783760),(1210108730595777556055040,434622788640)]),(1211292769741813863055360,[(3542931172364612862976,156857103120),(1210108723843663748235264,83290064160)]),(2319358214749257954,[(3545237008806821561344,4886718345),(1211292769720910191099904,8945698425)])],
   [⟨![3584,448,56,2084,1283,148,642,545,137,1184],![3,5,1,4,2,10,8,0,7,6,9,11,12],{0,1,2,4,5,6,7,8,9},449832831798596364871⟩,⟨![3584,2432,1120,2072,580,1298,656,2082,1156,2113],![9,1,10,3,4,2,11,6,5,8,7,0,12],{0,1,2,3,4,5,6,7,8},208775365071974448391⟩,⟨![3584,2496,1072,776,1030,2060,672,592,2082,1096],![9,11,10,6,3,2,4,1,5,0,8,7,12],{0,1,3,4,5,6,7,8,9},208775365071974448391⟩,⟨![3840,2240,1072,648,292,386,2072,1096,2082,1156],![11,7,1,3,9,10,5,0,8,4,2,6,12],{0,1,2,3,4,5,7,8,9},49671071536319059459⟩,⟨![3584,2432,112,76,42,1288,2081,2068,152,1188],![7,9,2,11,1,8,10,3,4,5,6,0,12],{0,1,2,3,4,5,6,7,9},381726881606142032899⟩,⟨![3584,2432,112,76,42,2054,1312,832,194,676],![7,5,4,3,1,2,0,6,8,9,11,10,12],{0,1,2,3,4,5,6,8,9},49743176480228130311⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p30 : p30.good = true := by decide +kernel

noncomputable def p32 : Packet :=
  ⟨[(4620713051908358534,[(1212469904849804333220864,4904413305)]),(4620713051843346884,[(1210108720469262595064832,8915285385),(1208931590984158401363968,4923360105),(1210108730592466119524352,4922242185)]),(1212472207315124617379840,[(1208932743909004480092160,290219055120),(1208931589862700551772160,289933842720)]),(1211291624697214854660096,[(3545247156193144672256,82769963040)]),(2310364218213507304,[(3545237030757313089536,4886779800),(3545237007690117484544,8929040280)]),(2310351024086556904,[(3545237017563186139136,4886718360),(3545237007677215834112,8945690520)]),(2363489102053423423720,[(3545237035155326173184,4886779800)]),(4620702016040276274,[(1211292773119478101774336,4905580935),(3545237009889138642944,8915339640)]),(2365794953875991716164,[(3547542858421647773696,5186873220)]),(4613964240972316998,[(8078335133389754368,4902709335)]),(4613964240968122698,[(8078337332410912768,4902709335)]),(6926553853517269332,[(1208931590988599384872960,8981268120),(1208932742783105646991360,8982377880)])],
   [⟨![3584,448,56,2308,1184,2067,1096,290,265,1296],![5,7,3,6,9,8,1,2,0,11,10,4,12],{0,1,2,3,4,5,7,8,9},449835069582656695319⟩,⟨![3584,448,56,2310,1184,2065,1096,148,82,1296],![3,5,7,1,0,2,6,8,9,11,10,4,12],{0,1,2,3,4,5,7,8,9},449835069582656695319⟩,⟨![3584,448,56,292,2192,1058,592,161,1093,2144],![7,3,5,1,2,0,9,8,6,11,4,10,12],{0,1,2,3,4,5,7,8,9},449835069582656695319⟩,⟨![3584,448,56,292,2192,1058,592,142,770,672],![11,5,2,7,8,0,9,3,1,4,6,10,12],{0,1,2,3,5,6,7,8,9},61152998774587618391⟩,⟨![3584,448,2096,1036,266,137,1120,536,83,2120],![7,5,1,0,3,11,9,8,6,4,2,10,12],{0,1,3,4,5,6,7,8,9},449832817778816477699⟩,⟨![3584,448,2096,268,1154,552,2057,164,1096,1313],![4,9,7,0,11,6,1,10,8,5,2,3,12],{0,1,3,4,5,6,7,8,9},49671071536319059459⟩,⟨![3840,224,2072,134,1089,532,268,82,1060,2116],![11,2,0,6,8,3,10,1,5,7,4,9,12],{0,2,3,4,5,6,7,8,9},449835069582656695319⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p32 : p32.good = true := by decide +kernel

noncomputable def p29 : Packet :=
  ⟨[(2361192257447451003284,[(1210113335529720813586432,8914237080),(1211292773104133222828032,8913250200)]),(2365794945084174770594,[(1211290466129693282174976,14261975145),(1210113332146481693507584,9684023640)]),(2365794953880219615632,[(1211292771977100536088576,14262237540),(1211292774227800853874688,5406025845),(1210113334402689216317440,9684150645)]),(6917537875307465108,[(1212472215179912967915520,13507119000),(1212472217430613285701632,4902508425),(1212472216304714452600832,8929040280)]),(2282622655009232,[(3545234771270562777088,13194782025),(1184053768434978162688,8915539785),(1186359609245153935360,4887955305)]),(13530592272654788,[(1212471057762512847013888,13191440280),(1212467597867684942888960,4888745880)]),(1208932747298782834728960,[(1208933893464856750759936,86828996640)]),(3546397825904465313792,[(3542931192146118586368,152565073680),(1211288161435660819902464,83577161760)]),(17615844192472,[(3542934566547304230912,13444090215),(1211288162560461215117312,13192427880)]),(2254020332986600,[(3545237017563148369920,5139372150)]),(2361183259046357213416,[(3545237035155326115840,8913254040)])],
   [⟨![3584,448,56,2310,161,1092,548,1168,98,1312],![9,10,5,11,8,4,6,7,3,1,0,2,12],{0,1,2,3,5,6,7,8,9},61163131882843765015⟩,⟨![3584,448,56,2084,1282,147,2184,289,546,1184],![5,3,1,8,7,0,11,9,6,4,10,2,12],{0,1,2,3,4,5,7,8,9},449832831798596364871⟩,⟨![3584,448,56,292,2192,98,1092,1057,1160,1298],![3,7,5,1,2,0,8,10,6,9,4,11,12],{0,1,2,3,4,5,6,7,9},243354003013074254851⟩,⟨![3584,448,56,292,2192,98,1282,1057,1160,1108],![3,5,7,1,2,0,6,10,8,9,4,11,12],{0,1,2,3,4,5,6,7,9},243354003013074254851⟩,⟨![3584,448,56,292,2192,266,1281,1036,1104,1186],![3,7,5,8,10,6,1,2,0,9,4,11,12],{0,1,2,3,4,5,6,7,9},243354003013074254851⟩,⟨![3584,448,56,292,2192,266,1281,1058,1104,1164],![3,5,7,6,10,8,1,2,0,9,4,11,12],{0,1,2,3,4,5,6,7,9},243354003013074254851⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p29 : p29.good = true := by decide +kernel

noncomputable def p18 : Packet :=
  ⟨[(2361183241477860532562,[(3545237007677199097856,4919170950)]),(1211288169306002691342336,[(1208930442565150680564736,237440685600),(1208928138973941280556032,237440754960),(1182904222434277213184,164141029440),(3541786124459513496576,164141237520),(2366950104061591969792,90841512000),(2364646512852191961088,90841581360)]),(1210108730606789888983040,[(2366951229961489498112,143438153520),(2364647638752089489408,78761985840)]),(3546387700478275358720,[(6924287730995184640,152813729040),(2365806189756231468032,217239282960),(2363502598546831459328,285942965520)]),(1211291624697206254239744,[(2364645389151299059712,79060092720)]),(1210111031948394207805440,[(1208932743904563479855104,78773847600),(1211291625806588716138496,78756022080)]),(1210111031950591091965952,[(3542931164667989606400,143402817600),(3545234755885979549696,78709876800)]),(1211291615694407201882112,[(1211292769720910174371840,227942172480)]),(1211289309851400135671808,[(1210106418000652381733888,232541222160),(3545233629982863941632,159240513600)]),(1211289322228606757437440,[(1210108723843663731507200,233146110480)]),(1211292771993611478958080,[(1208932742779763084640256,306691265040),(3544090841572030169088,234197963280)])],
   [⟨![3584,2432,1120,784,2120,1044,2082,680,2065,1288],![11,9,7,5,8,2,1,10,6,3,0,4,12],{0,1,2,3,5,6,7,8,9},386338515792158882071⟩,⟨![3840,2240,1072,648,1092,546,2068,388,1154,592],![10,2,3,11,7,9,6,0,4,8,1,5,12],{0,1,2,4,5,6,7,8,9},88824235217606169347⟩,⟨![3840,2240,1072,2060,672,1034,352,580,1156,2082],![10,2,7,9,11,0,3,6,4,5,8,1,12],{0,1,3,4,5,6,7,8,9},88824235217606169347⟩,⟨![3584,2432,1120,792,1030,2065,2120,1281,2084,1160],![1,11,10,7,2,9,8,4,3,5,6,0,12],{0,1,2,3,4,5,6,7,8},88823114890423069767⟩,⟨![3584,2432,1120,1048,832,2068,674,1282,2120,1156],![11,3,2,9,10,7,8,1,4,5,0,6,12],{0,1,2,3,5,6,7,8,9},98047049877229417990⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p18 : p18.good = true := by decide +kernel

noncomputable def p21 : Packet :=
  ⟨[(3546395574115401601024,[(1208929281762346728968192,289682326800)]),(1211287016385597629677568,[(1211288159160776632848384,232489769280),(3547540598884466184192,90790390080),(1211290462751988186632192,159240448320)]),(1211287014133802108862464,[(1211291617925289377550336,164089074960),(1210111026305671477874688,232540177680),(3548693520387999289344,90808223280),(1211293921516498785947648,159259326000)]),(1208928138987189165002752,[(1212472209550405902942208,142901478240)]),(1211291624697206264725504,[(3542939045957677895680,91846428720)]),(8072728759080484864,[(1184053766235942309888,215141144640)]),(1211287016385599758303232,[(3542931164665846190080,164090058000),(1211292768594995252842496,159257237040),(3545234755877399973888,90807178800)]),(1208930442569598160273408,[(1210113335529687528640512,78492702000)]),(2361183243668277092568,[(3547550731976097021952,4902446985)]),(2361183259031412820328,[(3545237007677199106048,8929040760)]),(2361183243638199640544,[(1210109875635963461517312,8929040505)]),(2365794949477926347138,[(3547541724776858935296,5675432310)])],
   [⟨![3584,2432,1120,2072,772,1042,705,1281,2116,1160],![5,1,11,4,2,8,7,3,6,9,0,10,12],{0,1,2,3,4,5,6,7,9},449832831798596364871⟩,⟨![3840,2240,1072,648,292,2058,336,608,2068,1096],![7,1,11,0,8,10,5,3,9,4,6,2,12],{0,1,2,3,4,5,7,8,9},49743176480228130311⟩,⟨![3840,2240,1072,552,388,322,2072,1092,1160,592],![11,3,7,9,1,10,0,6,4,2,8,5,12],{0,1,2,3,4,5,7,8,9},247964563122999547395⟩,⟨![3840,2240,1072,552,388,322,2072,1092,2084,592],![11,3,6,10,1,9,0,7,4,2,5,8,12],{0,1,3,4,5,6,7,8,9},247964563122999547395⟩,⟨![3840,2240,1072,552,388,322,2072,1154,656,1096],![11,7,3,9,1,10,6,0,4,2,8,5,12],{0,1,2,3,4,5,7,8,9},247964563122999547395⟩,⟨![3840,2240,1072,552,388,322,2072,1154,656,2082],![11,6,3,10,1,9,7,0,4,2,5,8,12],{0,1,3,4,5,6,7,8,9},247964563122999547395⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p21 : p21.good = true := by decide +kernel

noncomputable def p35 : Packet :=
  ⟨[(2363493592458907066600,[(3545237017563186266112,4886722200)]),(2363502615038523547920,[(3542941305469195521024,23212540545),(3544090851473105095680,18916463505),(3546396691184857648128,27239133825),(1184057146154103606272,14336291985),(1186359612548090694656,9756178065)]),(2368100772665899491696,[(3545237008806888606720,18020264280)]),(2363502612852385087884,[(2366953507047917944832,5143680840)]),(2365799439866251020696,[(1210113335529687627204608,4902508425)]),(2363493596857037328792,[(1210113335529687562256384,5139363480)]),(2365797205641426708900,[(1210113335529720880695296,23457960585),(1211292773104133289936896,18911400585)]),(2365806186486747451816,[(1211292773119511420340224,18913239960)]),(2365794945064784601320,[(3545237035155393224704,4886718360)]),(2363489102057718391016,[(3545237035155334561792,5139372150)]),(4616207229677345128,[(3545237007685893763072,4902451560)]),(6926553823486038370,[(1211288161435660887011328,5223229590)])],
   [⟨![3584,448,2096,1036,776,164,2058,2305,1168,1314],![3,7,10,8,1,2,9,11,4,5,6,0,12],{0,1,2,3,4,5,6,7,9},243354003013074254851⟩,⟨![3584,448,2096,1036,1282,168,1041,784,2180,2313],![7,3,1,2,8,10,9,11,4,5,0,6,12],{0,1,2,3,4,5,6,7,9},243354003013074254851⟩,⟨![3584,448,304,2060,266,1156,548,152,2082,1128],![7,1,5,6,8,2,9,10,11,3,4,0,12],{0,1,2,3,5,6,7,8,9},49743176480228130311⟩,⟨![3584,448,2096,268,138,1120,70,536,546,1298],![11,6,7,4,3,5,10,9,8,0,2,1,12],{0,1,2,4,5,6,7,8,9},51974677105337988871⟩,⟨![3584,448,2096,268,138,1120,70,536,1042,802],![11,6,7,4,0,2,10,9,8,3,5,1,12],{0,1,2,4,5,6,7,8,9},51974677105337988871⟩,⟨![3584,448,2096,268,138,1060,584,1042,148,2118],![11,10,0,6,3,1,9,4,5,8,2,7,12],{0,1,2,3,4,5,6,8,9},162670901943576393350⟩,⟨![3584,448,2096,268,138,1060,584,1042,290,2118],![11,0,10,6,1,3,9,5,4,8,2,7,12],{0,1,2,3,4,6,7,8,9},162670901943576393350⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p35 : p35.good = true := by decide +kernel

noncomputable def p36 : Packet :=
  ⟨[(4618448040808833376,[(3541787259149138014208,4889941380)]),(2365794949469355270496,[(8078339531469889536,4887910020)]),(2365799450863523176832,[(3545237007677312217088,22066857825)]),(6926545078827794882,[(3466653515196149760,5223256710),(3541787259151283400704,4938040215)]),(2361192270667345731924,[(8078339535718744064,4892034165)]),(6917555454660927908,[(3545247140783918727168,4902712710)]),(1211288169307072169658368,[(1210108723843663780840448,427224748560),(1211288161418076190082048,495675851280),(1210108730595761433313280,435814613280),(3542939045967347023872,572968415520),(2364647638752106348544,581273133360)]),(2363502612869533565260,[(1210113335520916179977216,23746265625),(3545235891678279335936,19168309545),(2364645389151315918848,10293297465)]),(2365799457479903578456,[(8078339535752331264,5260080420)])],
   [⟨![3584,448,304,2060,1035,672,518,2305,592,776],![11,10,9,2,6,4,5,3,1,0,8,7,12],{0,1,2,4,5,6,7,8,9},51905419906803850499⟩,⟨![3584,448,304,2062,1033,672,517,1282,592,776],![9,11,10,2,6,4,5,3,1,0,7,8,12],{0,1,2,3,5,6,7,8,9},51905419906803850499⟩,⟨![3584,448,56,292,2066,1041,672,1090,84,2145],![7,5,3,1,0,2,4,11,9,10,8,6,12],{0,1,2,4,5,6,7,8,9},243354003013074254851⟩,⟨![3584,448,56,292,2066,1041,672,2113,84,1122],![5,7,3,1,0,2,4,11,9,10,6,8,12],{0,1,2,4,5,6,7,8,9},243354003013074254851⟩,⟨![3584,448,2096,268,1058,784,168,100,1281,1112],![7,9,5,6,2,11,3,4,0,1,8,10,12],{0,1,2,3,4,5,6,8,9},381726881606142032899⟩,⟨![3584,448,2096,268,1058,784,168,100,1281,1172],![7,9,3,4,2,11,5,6,0,1,8,10,12],{0,1,2,3,4,5,6,8,9},381726881606142032899⟩,⟨![3584,448,2096,268,1058,2305,168,100,770,2122],![7,2,5,6,9,11,3,4,0,1,10,8,12],{0,1,2,3,4,5,6,8,9},381726881606142032899⟩,⟨![3584,448,2096,268,1058,2305,168,100,770,2182],![7,2,3,4,9,11,5,6,0,1,10,8,12],{0,1,2,3,4,5,6,8,9},381726881606142032899⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p36 : p36.good = true := by decide +kernel

noncomputable def p14 : Packet :=
  ⟨[(1211291623559228890972160,[(1210113329892524697980928,357697155360),(1210113329910066421366784,211114624080)]),(1211291624677415053328384,[(1182900844737769644032,236783753280)]),(1211291624692810313302016,[(2366951227793600552960,383385035280),(1187512528580796096512,378839458320),(1211288169289503509454848,374222718000),(1210108730590290704998400,369677141040)]),(1211291615694407151583232,[(3542939043791929217024,241965822480),(1211288169289503506305024,100229809200),(1211288167037705840103424,99659384400)]),(2361192248636262785136,[(2364647636584200544256,13977880935),(1184057141766696083456,18004416615),(3544090839396632371200,13993609590),(3542939043791932366848,18020145270)]),(2363489084448406880432,[(1187512530747611348992,5139363480)]),(2361192257432322261216,[(3545234754816528490496,8914237080),(3545234772361474146304,22568671350)]),(2363489084448390070624,[(1208929284015243902779392,4887701400),(1212467604620879990030336,5139363480)]),(2365794945079913351432,[(1210109873381962502307840,17740355955)])],
   [⟨![3840,2240,1072,648,292,2068,1096,400,2088,592],![10,11,9,0,7,2,3,6,8,5,4,1,12],{0,1,3,4,5,6,7,8,9},88824235217606169347⟩,⟨![3840,2240,1072,552,2054,416,656,2081,1156,2072],![1,10,11,3,5,0,9,8,7,4,6,2,12],{0,1,2,3,4,5,7,8,9},49635042731721260035⟩,⟨![3840,2240,1072,552,2054,656,416,2072,1156,2081],![1,10,11,3,5,0,9,8,7,4,6,2,12],{0,1,2,3,4,6,7,8,9},49635042731721260035⟩,⟨![3584,448,2336,56,148,1038,648,2178,1296,1184],![11,8,2,5,1,4,9,0,10,6,3,7,12],{1,2,3,4,5,6,7,8,9},61189027580198090246⟩,⟨![3584,448,2336,56,150,1036,1104,1282,2184,1184],![11,8,2,1,5,4,6,3,7,9,0,10,12],{0,2,3,4,5,6,7,8,9},61189027580198090246⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p14 : p14.good = true := by decide +kernel

noncomputable def p27 : Packet :=
  ⟨[(1211291624686228292698112,[(3542931164665846218752,232591545360),(3545237005478207209472,154980152880)]),(2256215140903004,[(2366954614256141633536,8914237080)]),(2254016117567660,[(1187514790242927296512,5139363480)]),(2256200058106088,[(1184057146131477465088,8914233225),(1186359612540467593216,4886779785)]),(2361192266260656900300,[(3545247157291580524544,4886722185),(3545247156193142638592,8913254040)]),(2361192257447367248100,[(3545237017611455301632,8913254040)]),(2260651842093326,[(2366953488356235839488,9417561720),(1187514789143431383040,5138388840)]),(2365794953863106797888,[(1208932743904563496519680,5489727570),(1208931590983059963414528,10053126465),(1208932742778663590725632,14615415105)]),(2363498113633641169228,[(1186362994638227292160,5460343080)]),(4620713008996434250,[(3546397817068573460480,4922292600)]),(2365799457477764448592,[(1211290467254501203019776,9688356405),(1210109876759683698558976,5410227765),(1211291617925289377579008,14536971540),(1210111026305671477903360,10258842900)])],
   [⟨![3584,2432,1120,280,532,196,82,321,1041,1286],![5,7,2,10,8,3,0,1,6,9,4,11,12],{0,2,3,4,5,6,7,8,9},243354003003338422807⟩,⟨![3584,2432,1120,280,532,196,46,322,1042,1284],![9,5,3,10,6,2,1,11,4,7,0,8,12],{0,1,2,3,4,6,7,8,9},61163131882843765015⟩,⟨![3584,2432,352,88,148,1042,49,1064,672,1217],![7,3,1,5,0,8,6,2,10,9,4,11,12],{0,1,2,3,4,5,6,7,9},243354003013074254851⟩,⟨![3584,2432,352,88,148,1042,49,579,672,784],![5,1,9,3,0,6,4,10,8,7,2,11,12],{0,1,2,3,5,6,7,8,9},208775365071974448391⟩,⟨![3584,448,2096,268,1154,289,784,2184,610,2306],![6,7,9,10,3,5,1,2,0,4,11,8,12],{0,1,2,3,5,6,7,8,9},208764106073910044951⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p27 : p27.good = true := by decide +kernel

noncomputable def p37 : Packet :=
  ⟨[(2365803954478157730186,[(3544084092769708213248,17809422105),(1211289314338481285301248,4923287625),(3542931172364612994048,26701210905),(1210107570923258685621248,5223106665),(3545237008806821692416,32316334425),(1208932743904563496714240,17505409065),(1211291625806588732997632,13228202025),(1211289322215379332988928,8933173305),(1210108723843663748366336,31547659305),(1210107570923258653147136,10070603385),(1211292769720902682378240,27788448585),(3545234755885996408832,19448014185)]),(1211292778744611850067968,[(3545247156159891312640,298122223920),(1211292778728101947576320,229403726400),(1210113335529687562260480,156373554000)]),(2363493592458909163752,[(3545237017563186270208,17818793880),(3545237007677215965184,13256382360)]),(2365806204061787234660,[(8078337332411043840,13195696455)]),(2365801700462166149480,[(8078335133389885440,4906703160)]),(2363502612869548159394,[(2366953507047917948928,5143676295)]),(2363489104273938276568,[(3545247158358891511808,4886722200),(3545237035155334578176,5138389110)]),(2365799457477756094788,[(3545233647577205862400,10002987105)])],
   [⟨![3584,448,304,2060,1184,2114,152,2081,84,616],![5,7,1,2,10,6,8,11,9,3,4,0,12],{0,1,3,4,5,6,7,8,9},381726881606142032899⟩,⟨![3584,448,304,2060,1184,2114,152,2081,266,616],![5,1,7,8,9,6,2,11,10,3,4,0,12],{0,1,3,4,5,6,7,8,9},381726881606142032899⟩,⟨![3840,2240,1072,648,292,578,280,1154,2088,1092],![11,5,3,8,2,1,4,6,7,9,0,10,12],{0,1,2,3,4,5,6,7,9},162670901943576393350⟩,⟨![3840,2240,1072,2060,546,392,532,1096,2066,352],![7,11,1,0,8,10,5,3,4,9,6,2,12],{0,1,2,3,4,5,7,8,9},49743176480228130311⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p37 : p37.good = true := by decide +kernel

noncomputable def p16 : Packet :=
  ⟨[(2361192250850356040096,[(1211292768591737505587200,14261970840),(1210113329892524701130752,14246246040),(1211292768609282451243008,5188520310),(1210113329910069646786560,5172795510)]),(2365803934671932981632,[(1212471056623397324914688,17737087365)]),(2363489102070586417616,[(1212469904849779603734528,18877589625),(1212468748550576353247232,5140404345)]),(2363489102053406573000,[(1212468749676475186348032,18623903865)]),(1208932746156405243936768,[(1187512534051507537920,143215130160),(2366951232165874108416,78807332400)]),(1208930438082470839746560,[(1210113335520916130629632,223901935440),(1211292773095328539871232,223649294160),(1211292773094222586847232,78190831440)]),(1210106424765979711143936,[(1210113335529670348832768,82234144320),(1211292773104082758074368,78208595520)]),(1211288169306006933929984,[(3545237008806772344832,225327809040),(3545237005501798162432,79298921520)]),(2361183241452078033124,[(2368104153669407213568,8913254040),(1186359612547974432768,4886722185)]),(4613937852634587334,[(3545247138600956594176,5169837720)])],
   [⟨![3584,448,56,292,2082,1168,86,1282,672,1120],![11,5,4,7,8,0,1,9,3,10,2,6,12],{0,1,2,3,4,6,7,8,9},49662627275306448390⟩,⟨![3584,448,56,294,2068,1160,146,644,2312,2208],![11,4,5,9,3,1,7,0,8,6,10,2,12],{0,1,2,3,4,5,6,7,9},49662627275306448390⟩,⟨![3840,2240,1072,1036,672,2058,352,400,2084,1154],![11,1,9,10,3,6,7,0,4,5,2,8,12],{0,1,3,4,5,6,7,8,9},247964563122999547395⟩,⟨![3840,2240,1072,1036,672,2058,400,352,1154,2084],![11,1,9,10,3,6,7,0,4,5,2,8,12],{0,1,3,4,5,6,7,8,9},247964563122999547395⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p16 : p16.good = true := by decide +kernel

noncomputable def p19 : Packet :=
  ⟨[(1212468749676512796672000,[(2368104153669407227904,509024490000)]),(1210111031948398465056768,[(1210108730595761416454144,78756022080),(3542939045967330164736,78790620720)]),(6922050279651281184,[(1208929279510546923675648,8949109875),(1212467595612587678523392,4923626595),(1210109870006475750924288,9789936465),(1212468747409299406348288,5478257490)]),(6917529079250030904,[(3542930046464673465344,18088024185),(1211288160292176250553344,14061492105),(2366948978159540789248,8946681705),(1187510278946736332800,4920149625)]),(2365794936266623697250,[(3545237017561005228032,13191444585)]),(6917529079249936788,[(1208931586479456041066496,14078269545)]),(6917529070674661794,[(1210106422500952400479232,13526718585),(1181751300930744108032,18121578345),(1208926979297041530766336,17837414505),(3542930038768092078080,8945698665),(2364643135152474578944,13540558425),(3544081834369574002688,13256394585)]),(2361183250269595582882,[(1210107570923258636288000,8929171065)]),(2365803954478161920384,[(3542931172364563660800,18848700690),(1211288161418076140748800,14571493650)]),(2365794945082027221380,[(3544084092769658880000,18842031480)])],
   [⟨![3840,224,2072,1156,82,552,2082,400,532,1072],![11,9,3,5,0,2,10,8,7,4,1,6,12],{0,1,2,4,5,6,7,8,9},58858977715303757318⟩,⟨![3584,448,304,2184,262,1036,1281,2084,148,1186],![9,2,0,7,3,5,10,4,1,11,8,6,12],{0,1,3,4,5,6,7,8,9},247964563121891268935⟩,⟨![3584,448,304,2060,1184,586,2192,1092,2306,2144],![11,5,1,2,8,4,3,7,6,9,10,0,12],{1,2,3,4,5,6,7,8,9},238751324180540609687⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p19 : p19.good = true := by decide +kernel

noncomputable def p28 : Packet :=
  ⟨[(4613964206604194122,[(1211291625806588732803072,13227206025),(1211289322215379332794368,8931194505),(1210111029686670814382080,13512414360),(1210107570925455528724480,4920391320),(1210113333286675234719744,9501611160),(1210113329912274049075200,5205599640)]),(2319353842541691212,[(3545235897170468571136,8946678120),(2364645389151315724288,13275130200),(2366951229961491496960,13545593160)]),(2363493614466394915136,[(3545237007677211705344,8947071075)]),(2361196769860334551370,[(1187515932635506542592,4892091480),(2366953507047915784192,4892030280)]),(2365794945079879829848,[(1210113335547262534877184,13193663640),(1211292773121674944118784,13194642840)]),(4622945019744113000,[(1210108723843663748171776,13513090200),(1211292769734083936815104,9519060120),(1211288161418068633894912,5223106200)]),(6917531231076884848,[(3545237008767084707840,8929040760)]),(9024832318509458,[(2364647640948981925888,13192627785),(2366951232158367268864,13443237225)]),(4532221365010822,[(1187515915043337177088,13191705960)]),(2361192266243544025484,[(1210113335546197381875712,4886779785),(1211292773119511353231360,8913311640)])],
   [⟨![3584,448,2096,268,138,1064,274,2057,2114,600],![7,5,1,2,6,8,4,3,0,9,11,10,12],{0,1,2,3,4,5,6,8,9},49743176480228130311⟩,⟨![3584,448,2096,268,138,2057,164,1048,656,616],![1,7,8,2,5,6,9,10,11,4,3,0,12],{0,1,2,3,5,6,7,8,9},49743176480228130311⟩,⟨![3584,448,2096,268,138,2057,290,1048,1184,616],![1,6,7,0,3,11,9,5,8,10,4,2,12],{0,2,3,4,5,6,7,8,9},449933106726074351110⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p28 : p28.good = true := by decide +kernel

noncomputable def p15 : Packet :=
  ⟨[(2361192248685688422666,[(1184053765168634667008,8913258135),(1210108727213692643581952,13993601175),(3542931163598538547200,4886726550),(1211288161409310115635200,13977876630)]),(2365797196879647408392,[(1210107575418087943577600,14802245985),(1210107570914492611174400,14517033330)]),(2365794947244560105800,[(1211288161418067558203392,13192611990)]),(6926540625043130704,[(1208926978172241127284736,22133421720),(1211287008495469877927936,13258348425),(1210106418000652373467136,17552267160)]),(2365803934686948524354,[(3545237008772445175808,13191452550)]),(2365794947261739835780,[(1208932742774292373184512,23392237590),(1208931590978687673180160,23391127830),(1211291624676317609467904,23107024935),(1210111034181500105007104,23105915175)]),(2361192248668521009546,[(1210108730590290701848576,8928979065),(1210107575418087940427776,8964491385),(1210107577668786096050176,27182311545),(1210107575416988429848576,18091157625)]),(2365803934652605497746,[(1210113335520874287267840,17737078905)])],
   [⟨![3584,448,2096,1288,548,2182,104,648,290,1184],![11,8,2,10,6,0,9,3,7,1,4,5,12],{0,2,3,4,5,6,7,8,9},61189027580198090246⟩,⟨![3584,448,2096,1288,548,2182,104,1092,290,1184],![11,7,6,10,3,0,9,1,8,5,2,4,12],{0,2,3,4,5,6,7,8,9},58858977715303757318⟩,⟨![3584,448,304,2184,2116,1282,2082,268,1185,2305],![7,3,10,9,6,5,2,1,0,11,4,8,12],{0,1,2,4,5,6,7,8,9},208764106073910044951⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p15 : p15.good = true := by decide +kernel

noncomputable def p26 : Packet :=
  ⟨[(15762650311102882,[(1208933893448365164748800,9469782405),(1212472209550405919596544,5173836165),(3549846441902271913984,13192435560),(1211295074438013058572288,8914245735),(1212474513141623909539840,4887713910)]),(32987567825360,[(1212475664946024702566400,18020145270)]),(1211288169308201729263616,[(3546396691168667666432,172697805840)]),(1211291624697206256336896,[(2366953489455731752960,87633246240)]),(1211291620198006829252608,[(1210108723846959061829632,87569298720),(1210113331038173954869248,87284086320),(1211288169293875799689216,160584725520),(1211292771985889111869440,160014300720),(1211291624680688827009024,233313956880),(1211291620181487246149632,233028744480)]),(1211291615694407206076416,[(3545238148960625920000,160011155760),(3542931174553932578816,87549311280)]),(1211291615690015599919104,[(3542931172354911420416,87549376560)]),(1211289322228606824513536,[(1210113333277887731632128,159846523920),(1210113335528588049418240,154996929840),(1211292773101902020773888,86546871600)]),(1211288169308201729294336,[(1211292769720902682183680,159829750800),(1210113335520882879152128,86529111600)]),(1211291624697214852562944,[(1210113335529687528669184,142917334320)])],
   [⟨![3840,2240,1072,648,292,578,1154,328,2082,400],![11,7,9,3,1,10,5,0,2,4,8,6,12],{0,1,2,3,4,6,7,8,9},49671071536319059459⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p26 : p26.good = true := by decide +kernel

noncomputable def p11 : Packet :=
  ⟨[(1211288169305994049028096,[(1210108730590255300935680,371641819920)]),(1210108721590768733716480,[(1210108721590768733716480,654820258320)]),(1210106420262384328441856,[(1210108730590290701846528,375327916560),(1210113329892524697978880,228815634960),(1210113329910066419269632,82249876800)]),(2361192257447350438052,[(3544081839908988258304,8929040280),(3542930044304288253952,8913250200),(3542939043757602045952,27131070360)]),(4620715207982031060,[(2366953507047984857088,70703723160),(3549847583194349568000,70131087000)]),(4616198418518491376,[(3549848693704321138688,69563872920)]),(4616194024766947568,[(3549848693695739592704,69312214680),(1212471056632202091560960,69344663670)]),(2365797196879685091600,[(1182910975661527140352,27238025505),(1187510277895523272704,18077874465),(1187510295437244563456,8917514580)]),(2365803934686931747090,[(1210107568686841249071104,31480550025),(1210107577669851279458304,17737143960)]),(2365794953858776170786,[(1211288160307557586632704,8915600760),(1210108721608344782176256,8916653160),(1210108730590256374677504,27234214200)]),(2363493614432009912704,[(1210113328781983626756096,22601111670),(1210108730589189075304448,40926266145)])],
   [⟨![3584,2432,120,1092,322,800,1168,276,1058,1288],![11,3,5,1,6,7,4,9,0,8,2,10,12],{0,1,2,3,4,5,6,7,9},58858977715303757318⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p11 : p11.good = true := by decide +kernel

noncomputable def p10 : Packet :=
  ⟨[(4508023485841888,[(1212471058881802814881792,69312214680)]),(4616198422788260320,[(1212471058877417703604224,69311289465)]),(4512408655839712,[(1212471058877417644883968,69563869080)]),(9020406329721312,[(1212471058877451987845120,69311289465)]),(13515239928840672,[(1212471067884634087882752,69562947705)]),(4521204723712480,[(1212471056640998109085696,69311227800)]),(4620702030976221664,[(1212471056632240700129280,69311227800)]),(4508023469081056,[(1212471056632202024452096,69311231640)]),(4611703632113664480,[(1212471056649785645727744,69562889880)]),(4611708034455142880,[(1212471056649794244050944,69311231640)]),(13528395438850528,[(1212475668322644259766272,69562889880)]),(3546388826394221219840,[(3542939043791929214976,229905089040)])],
   [⟨![3584,448,56,38,261,2051,2192,1296,2336,1185],![5,11,6,10,4,2,7,8,0,9,3,1,12],{0,1,2,3,4,6,7,8,9},319443444603541338179⟩,⟨![3584,448,56,38,261,2051,2192,1296,1185,2336],![5,11,6,10,4,2,7,8,0,9,3,1,12],{0,1,2,3,4,6,7,8,9},319443444603541338179⟩,⟨![3584,2432,1120,1296,2060,1154,720,1033,2096,2114],![9,5,11,10,4,7,8,6,3,1,0,2,12],{0,1,2,3,4,5,6,7,8},86510513106980989955⟩,⟨![3584,2432,1120,1296,2060,1154,834,1033,2128,2082],![9,8,11,10,3,5,6,7,4,1,0,2,12],{0,1,2,3,4,5,6,7,8},86510513106980989955⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p10 : p10.good = true := by decide +kernel

noncomputable def p1 : Packet :=
  ⟨[(9016012628525536,[(1212475672817460637073408,141804591495)]),(1211288169307067874541568,[(3545234772361541058560,641150104080)]),(1211291624701606473236480,[(1212467604620888589205504,233144144400),(1210112178097989468815360,159843451920)]),(1211291624695015845920768,[(3542931172364580290560,233144144400),(1211288161418076157378560,301579457040),(1211292768592806973276160,159843451920),(1210113329893594168819712,228278764560)]),(1210111034202405954650112,[(1212468753038782888935424,152010585360)]),(2365803939102191716352,[(1212471057771284293222400,87278721120)]),(2361196763263281610752,[(1212474521031701159739392,82214225760)]),(2361192261830482034688,[(1212474513158098378555392,87294568560),(1212473361362493678551040,87278774640),(1212473360229997781975040,78187620720)]),(4611703610680758504,[(3549846458376740929536,70132070040)]),(4616207270471139592,[(1212468750789188549345280,69901784355),(1212471054389194042376192,69885007410)]),(4620693234962825540,[(1210113332146480684728320,69562890630)]),(4611690425147818416,[(1210113332147580179578880,69311227785),(1210109876760766079565824,69562947465)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p1 : p1.good = true := by decide +kernel

noncomputable def p17 : Packet :=
  ⟨[(2361183241443530066220,[(1208932742779763084625920,4886718345),(1208931589858259551520768,8914233240),(1211291620181488302163968,4919162505),(1210111029686670797703168,8946677400)]),(2361187771459353837832,[(1212471054369445703196672,4923680835),(1212471057771284211630080,18580334625)]),(2365794947287425913152,[(1210108723843663731492864,23405814420),(1211288161418076140734464,23406928260)]),(2365794927455473156464,[(1210113332145376786055168,8914233240)]),(6922032687465136530,[(3544084092769658865664,18093278505),(3542931172364563646464,18093348120)]),(2365797205680064627104,[(1211288161412576436166656,5958571335)]),(2363489084495592886696,[(1212469910466084999462912,4886718345),(1212468758670480299458560,5138376600)]),(2365794927504798190000,[(1211290467255577066274816,13192427145)]),(2365803954443814900096,[(1210108720459366944350208,14514870660)]),(2365794927513413239234,[(1211293926024487853293568,8913262440),(1210112182609265253613568,13191448425)]),(6926536261272506818,[(1212467604620888572561408,18625992600)]),(2363489084448407011568,[(3549848693687040802816,5139363480)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p17 : p17.good = true := by decide +kernel

noncomputable def p33 : Packet :=
  ⟨[(2310355439379976536,[(3545247156159891181568,8928979065),(1211292778728101947445248,4886718345)]),(6926553823486034274,[(1184053793720505536512,8980412760)]),(6917546637109907816,[(1211292773121675011100672,4886779785),(3545237035153243574272,8913311865)]),(2365794953878128628128,[(3545237017611457335296,5186877510)]),(2319371434725552546,[(2366953507047917817856,4892018055)]),(13539437791289734,[(1208929281770092695132160,4925711415)]),(6926553862098815380,[(1208929285147789194434560,8981268120),(1208929284021890361333760,4954736265),(1208932740531307980789760,8982377880),(1208931587610902885570560,4955846025)]),(6926553862033805776,[(1208931589880242273062912,4955853705)]),(2305862839115669720,[(3545247158358891380736,4886722200)]),(6917555450372329810,[(8073835936087040000,8947054695),(3546389937976841887744,4920522870)]),(2361183267848974393700,[(8078339535701950464,8929248885)]),(11276638520254914,[(1208933892340073535397888,4904417430)])],
   [⟨![3584,448,2096,268,1058,138,148,548,770,2118],![11,0,9,5,8,2,10,6,4,3,1,7,12],{0,1,2,3,4,5,6,8,9},162670901943576393350⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p33 : p33.good = true := by decide +kernel

noncomputable def p23 : Packet :=
  ⟨[(1211291623568012050890752,[(2362341803437313802240,165683876880)]),(2361183243638266765680,[(1208933897951964779659264,8929040280)])],
   [⟨![3840,2240,1072,552,400,580,2072,1156,328,2084],![10,11,7,6,0,2,8,3,4,9,1,5,12],{0,1,2,3,4,5,6,7,8},162647242647770772359⟩,⟨![3840,2240,1072,552,1156,328,2084,400,580,2072],![10,11,7,6,0,2,8,3,4,9,1,5,12],{0,1,2,3,4,5,7,8,9},162647242647770772359⟩,⟨![3840,2240,1072,552,1156,2058,416,2068,642,2081],![9,7,1,11,10,4,5,0,3,8,2,6,12],{0,1,2,3,4,5,6,7,8},381726864958544443671⟩,⟨![3840,2240,1072,552,2068,642,2081,1156,2058,416],![9,1,7,10,11,4,5,0,3,2,8,6,12],{0,1,2,3,4,5,7,8,9},381726864958544443671⟩,⟨![3840,2240,1072,1036,672,328,1154,592,388,1089],![9,5,7,11,10,1,4,0,8,2,6,3,12],{0,1,2,3,4,5,6,7,8},381726864958544443671⟩,⟨![3840,2240,1072,1036,672,328,2084,400,580,2072],![10,11,3,7,2,0,8,6,9,5,1,4,12],{0,1,2,3,4,5,6,7,8},162647242647770772359⟩,⟨![3840,2240,1072,1036,672,328,2084,592,388,2072],![10,11,6,8,3,0,7,2,9,1,4,5,12],{0,2,3,4,5,6,7,8,9},162647242647770772359⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p23 : p23.good = true := by decide +kernel

noncomputable def p12 : Packet :=
  ⟨[(2365803952244757957024,[(1211291615676829965355008,22354010520),(1210111025182012460894208,31745974680),(1211288160290015865341952,26899587480),(1210108721590803060885504,31461876120),(1210113329907868501213184,22583408280),(1210113329892490370809856,22299309720)]),(4616189656768274912,[(1210109884643162816774144,69326956425)]),(4620715212276973992,[(1212474521031718358482944,70131083145),(1211292773096410973208576,69633123465),(1212473361354821826772992,69613021080),(1211290467255585765064704,69347849865),(1212468753038791520813056,69329967000)]),(4616207253207425476,[(1212472217431712865452032,70118549400),(1212469913840503465443328,70402647960),(1212468758670497579794432,69311289240),(1211290467255600782770176,69326960280),(1211292770846795165073408,69627835800)]),(4616207253207421384,[(1212468760920098370224128,70402647960),(1212469910466102279798784,70418315145),(1212472216305814032351232,70118549400),(1210109876760783278309376,70182389385),(1210112179227177265397760,69912978825)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p12 : p12.good = true := by decide +kernel

noncomputable def p8 : Packet :=
  ⟨[(13510803286245856,[(1210114489569415901741056,69311227785),(1212473371471441138024448,69562889865)]),(4616189626762248672,[(1210114489573783942201344,69311228025)]),(4620697624436130272,[(1210114489573818285162496,69311228025)]),(4616198422855270880,[(1210114489573801122070528,69327156825)]),(4616198465721139608,[(1212469913840503463346176,69327018105)]),(4616198465704362408,[(1212469910466102277701632,69311227785),(1210109876760783276212224,69327083145)]),(4616216040760869272,[(1212474521031718356385792,69326956665)]),(4620715250881270208,[(1187512530756310138880,70960555875),(1212467604620888688820224,69899270535),(1210108720469262662107136,70404745605),(3545237008806888603648,70488970290)]),(4620702065331700164,[(1212468758670530831187968,69312211065)]),(4616198465704329672,[(1212468758670497577697280,69311227785),(1211290467255600780673024,69327083145)]),(4503646897357280,[(1212468759789794987343872,69311227785)]),(4508057828770272,[(1212468759798591088754688,69565105560)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p8 : p8.good = true := by decide +kernel

noncomputable def p5 : Packet :=
  ⟨[(4616207253190648272,[(1211292773104084953595904,69344850840)]),(4508023477412304,[(1212474513150426459668480,69563991945),(1212468754163591848919040,69311227785)]),(4620710848606896584,[(1212468758660596524646400,69346752840)]),(4530005153583560,[(1212474521031718291374080,69563869080),(1212473361362510824865792,69311227785)]),(4616207244667822544,[(1212473370361997457096704,69311227785)]),(4616198448574808528,[(1212473370346619326693376,69311227785),(1212473362473016560189440,69563869065)]),(4611690450909315536,[(1212473370346606425014272,69311227785)]),(4620697650164023776,[(1212473362464246186639360,69594413145),(1212471058873036786630656,69326960745)]),(4620710844295172576,[(1212473369237197061881856,69562886025)]),(4611703645044629984,[(1212473369237197032521728,69311227785),(1212471063396386842083328,69562886265)]),(4611690433729446368,[(1212473362473003658510336,69311227785)]),(4616216023547445696,[(1212471057771300416126976,69563872920)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p5 : p5.good = true := by decide +kernel

noncomputable def p0 : Packet :=
  ⟨[(1210111034202388774780928,[(1210113331038165415231488,363033342480),(1210113329908968050393088,217004463120)]),(9007233639882992,[(3545246017103390048256,141804591000),(1210109884643197067460608,141840103815)]),(4616198465687519616,[(1212467603492794036912128,70418377095),(1210108730589189142216704,71277368370)]),(4620710848590119296,[(1210107568686841315983360,70687037490),(1210112178096885737717760,70114380150)]),(4620710809935479204,[(1212474513132825748701184,70114371705)]),(9033596191048112,[(1212474513150460783755264,141843445065)]),(4620693252046209504,[(1212469904849779670646784,70402648185),(1212468757533588595933184,69830334585)]),(26431304417744,[(1212473370364224296976384,141804538215)]),(9016012569788896,[(1212471058881845714223104,141804591225)]),(9033613345767904,[(1212471058899446490202112,141893788995)]),(9016038347981280,[(1212471067884651217420288,141804729945)]),(9016012611748320,[(1212475668318259056214016,141789796470)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p0 : p0.good = true := by decide +kernel

noncomputable def p4 : Packet :=
  ⟨[(4611686052841742816,[(1210109884643158484058112,69562947705)]),(4611703610718396880,[(1210114488459972191453184,69562886265)]),(4611703610718380512,[(1210114487335171796238336,69311227785),(1210114485085571005808640,69562886265)]),(4611690425181389280,[(1210114489573783925424128,69562947705)]),(4620710848590127504,[(1212468758661726130405376,69630838680)]),(4512447327277464,[(1212472217431712798343168,69563869080)]),(9029232441360784,[(1212467604620888621711360,69562947480),(1210108720469262594998272,69313263000)]),(4620710848598573456,[(1212473368110214758268928,69328931190),(1212473360236611991764992,69613029750)]),(4620693260732666256,[(1212473361339424291422208,69611063670)]),(4620710848590193056,[(1212473370344439580459008,69594351510)]),(13519646582047140,[(3549848691520271548416,69562898280)]),(4616198465704329664,[(1212468758670496503955456,69563869305)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p4 : p4.good = true := by decide +kernel

noncomputable def p2 : Packet :=
  ⟨[(4611703645073859012,[(1212474513158098393235456,69562959705)]),(4611690425114247648,[(1210109875635965684350976,69562947705)]),(4616207253274493344,[(3545237009872006938624,69565176135)]),(4620710848531464576,[(1210108720469254030229504,69913962885)]),(4611703649285112200,[(1210109872273654823256064,69563873430),(1212468749676478478680064,69312211095)]),(4620710844244885924,[(1212468758670480381050880,69563992185)]),(4620710814230446496,[(1212471057753708230082560,70114376070)]),(4620710844295217572,[(1212474522140025003442176,69830273145)]),(4620710844295156192,[(1212471058879608136925184,69562959705)]),(4611703627827057096,[(1212471057771284278542336,69563872920),(1212471054386990715764736,70132070040)]),(4620693234895782340,[(1212471058873002477223936,69830272920)]),(4611686039927620064,[(1212471056632193459683328,69562889880)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p2 : p2.good = true := by decide +kernel

noncomputable def p3 : Packet :=
  ⟨[(4616189626728808928,[(1212475668309420114182144,69326960280)]),(1211291624686228313473024,[(1211288161418076189884416,237723206160)]),(2361196765479484721152,[(1212473361354821759664128,82984867680),(1212468753038791453704192,78440339280)]),(2319367021663584256,[(3549847583194282459136,78187693920)]),(4529987973755120,[(3549846457295449358336,69563872905)]),(4616198414215135472,[(3549848693700017782784,69563872920)]),(4620719657568059684,[(1212468750786993787502592,69350224740)]),(4512413001093464,[(1211292774228900366516224,69563872920)]),(4508023485710752,[(1210108722718863385427968,69566092440)]),(4508014954504616,[(1210113334404872149139456,69312214680)]),(4508014954471880,[(1210112182609267449135104,69312214665)]),(4512404360761808,[(1210109876760783211200512,69311227785),(1210112179227177198288896,69564913545)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p3 : p3.good = true := by decide +kernel

noncomputable def p6 : Packet :=
  ⟨[(9029193816023504,[(1212471057763612359655424,69562886025),(1212468750789190663274496,69313255305)]),(13528425436484064,[(1212473362470836813955072,69562955145)]),(4620710844244890080,[(1212471058897185290584064,69562889865)]),(4611703627831255520,[(1212471058897185261223936,69562947705)]),(4611690425114378720,[(1212471058877400506957824,69562947705)]),(4616189652456653280,[(1212471067880197436997632,69327018105)]),(13515205535564256,[(1212471056623435996200960,69562947480)]),(4611690433679163872,[(1212471056632193468071936,69311227800)]),(3542931172364679905280,[(3542931172364679905280,654820258320),(1211288161418076256993280,650793665040)]),(17613698851048,[(3545239284756124794880,69563881590)]),(4616198414223524080,[(3549848693704312750080,69311227800)]),(9024825880420660,[(1210109873390810107478016,69361424535)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p6 : p6.good = true := by decide +kernel

noncomputable def p38 : Packet :=
  ⟨[(2365803954465298073960,[(8078339535718809600,4942223415)])],
   [⟨![3584,448,2096,268,138,1057,70,672,1044,2181],![8,3,7,4,10,6,1,0,2,5,9,11,12],{0,1,2,3,4,5,7,8,9},169715733553825872967⟩,⟨![3584,448,2096,268,138,1057,70,672,2053,1172],![10,3,7,4,8,6,1,0,2,5,11,9,12],{0,1,2,3,4,5,7,8,9},169715733553825872967⟩,⟨![3584,448,2096,268,138,1057,70,1168,548,2181],![8,3,7,4,5,9,1,0,2,10,6,11,12],{0,1,2,3,4,5,7,8,9},169715733553825872967⟩,⟨![3584,448,2096,268,138,1057,70,1168,2053,676],![10,3,7,4,5,11,1,0,2,8,6,9,12],{0,1,2,3,4,5,7,8,9},169715733553825872967⟩,⟨![3584,448,2096,268,138,1057,70,2177,548,1172],![5,3,7,4,8,9,1,0,2,10,11,6,12],{0,1,2,3,4,5,7,8,9},169715733553825872967⟩,⟨![3584,448,2096,268,138,1057,70,2177,1044,676],![5,3,7,4,10,11,1,0,2,8,9,6,12],{0,1,2,3,4,5,7,8,9},169715733553825872967⟩]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p38 : p38.good = true := by decide +kernel

noncomputable def p9 : Packet :=
  ⟨[(4620715225161826760,[(1212471057763612424667136,69328926825)]),(4616198448583197136,[(1212473370346623621660672,69311227785)]),(4512434450776528,[(1212473370346623562940416,69311227785),(1210114485070197141012480,69563872905)]),(4620702031026504160,[(1212473362473050890567680,69311227785)]),(4616198431403327968,[(1212473362473020855156736,69327018105)]),(9020414944788960,[(1212473362473055139397632,69327018105)]),(4620719623174816196,[(1212471057771334743359488,69312214665)]),(4620710844265865680,[(1212471066770822387466240,69311227785)]),(4620710844249088480,[(1212471063396421201821696,69311227785)]),(4512434400477664,[(1212471063381012977287168,69563872920)]),(4620710827085996512,[(1212471058897219620962304,69311227785)]),(9020414911267296,[(1212471058881845739388928,69327018105)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p9 : p9.good = true := by decide +kernel

noncomputable def p7 : Packet :=
  ⟨[(4503638374457776,[(1210113341154777244893184,69311227785)]),(9016012607377888,[(1210112179231620297916416,69327018105)]),(9016012573856224,[(1210109875640410897907712,69327018105)]),(4616198422788129248,[(1210109875635982880997376,69327156825)]),(4616189652473307616,[(1210109884643162808385536,69327018105)]),(4503638340887008,[(1210109884643162749665280,69311227785)]),(4503612571107808,[(1210109877887769751060480,69311227785)]),(4620710809973137872,[(1210114488460006551191552,69311227785)]),(4620710809973121504,[(1210114487335206155976704,69311227785)]),(4620710809956360672,[(1210114485085605365547008,69311227785)]),(4521196200763872,[(1210114485085575271415808,69311227785)]),(4616198414240170464,[(1210114485070197199732736,69311227785)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p7 : p7.good = true := by decide +kernel

noncomputable def p40 : Packet :=
  ⟨[(1210108730589154682044640,[(3545237004400168337792,288316941720)])],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p40 : p40.good = true := by decide +kernel

noncomputable def packets := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 32000000 in
theorem valid_packets : packets.all Packet.good = true := by
  simp only [packets,List.all_nil,List.all_cons,ok_p0,ok_p1,ok_p2,ok_p3,ok_p4,ok_p5,ok_p6,ok_p7,ok_p8,ok_p9,ok_p10,ok_p11,ok_p12,ok_p13,ok_p14,ok_p15,ok_p16,ok_p17,ok_p18,ok_p19,ok_p20,ok_p21,ok_p22,ok_p23,ok_p24,ok_p25,ok_p26,ok_p27,ok_p28,ok_p29,ok_p30,ok_p31,ok_p32,ok_p33,ok_p34,ok_p35,ok_p36,ok_p37,ok_p38,ok_p39,ok_p40,Bool.and_true]

end SmallCritical.Cert

/- Assembling the two checks -/

namespace SmallCritical.Cert
open GSearch

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
theorem covers : screens.flatMap Screen.ds = profiles := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
theorem listed : screens.flatMap Screen.cases = packets.flatMap Packet.cases := by decide +kernel

theorem finish {C : Space} (hc : Critical C) (h : C.card = 10) : Covered C := by
  obtain ⟨a,D,g,hr⟩ := graph_normal hc rfl h
  have hD := profile_ok hc a g hr
  rw [← covers] at hD
  obtain ⟨s,hs,hds⟩ := List.mem_flatMap.mp hD
  have hu : upper (natExt (graph a)) 10 10 ∈ screens.flatMap Screen.cases :=
    List.mem_flatMap.mpr ⟨s,hs,selected g hr (List.all_eq_true.mp valid_screens _ hs) hds⟩
  rw [listed] at hu
  obtain ⟨p,hp,hc'⟩ := List.mem_flatMap.mp hu
  exact deliver hc a (List.all_eq_true.mp valid_packets _ hp) hc'

end SmallCritical.Cert

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro C h hs hl hu hq hk _paint hb hm
  have hc : SmallCritical.Critical C := ⟨hs,hl,hu,hq,hk,hb,hm⟩
  exact SmallCritical.Cert.finish hc h
