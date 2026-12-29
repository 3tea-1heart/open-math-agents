import OMAReductions.R_arxiv_2007_06066_R1

/-!
# Linear arboricity via even obstructions

This reduction uses parity completion before taking a minimal obstruction.
Each removal of a twin square leaves a pair of marks. We retain the
previous pairs, so that the descent runs until no two unmarked bivalent
vertices share a neighbour. The residual graph itself has a linear
colouring. The open steps concern simultaneous choices of colours there.

The local edge calculus, slide, twins and lock lemmas below are adapted
from arxiv-2007.06066.R1.H2.R3 by @COBOL0825 and @Qwert-ly,
building on @7fff-zip and @guozichaolh. The input reduction is R1.
-/

namespace OMA.R_arxiv_2007_06066_R1_H2_R4
open SimpleGraph OMA.S_arxiv_2007_06066
open OMA.R_arxiv_2007_06066_R1 (degree_eq_ncard colorClass_le)

variable {n : ℕ}

private noncomputable abbrev d (G : SimpleGraph (Fin n)) (x : Fin n) := (G.neighborSet x).ncard

private abbrev Fits (G : SimpleGraph (Fin n)) := ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c

private lemma paint_adj {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} {i : Fin 2} {x y : Fin n} :
    (colorClass G c i).Adj x y ↔ G.Adj x y ∧ c s(x,y) = i := by
  rw [colorClass, fromEdgeSet_adj]
  exact ⟨And.left, fun h => ⟨h,h.1.ne⟩⟩

private lemma d_mono {G H : SimpleGraph (Fin n)} (sub : G ≤ H) (x : Fin n) : d G x ≤ d H x :=
  Set.ncard_le_ncard (show G.neighborSet x ⊆ H.neighborSet x from fun _ h => sub h)

private lemma split_d (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2) (v : Fin n) :
    d (colorClass G c 0) v + d (colorClass G c 1) v = d G v := by
  let A := (colorClass G c 0).neighborSet v
  let B := (colorClass G c 1).neighborSet v
  have dj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact (by decide : (0 : Fin 2) ≠ 1) ((paint_adj.mp hw).2.symm.trans (paint_adj.mp hw').2)
  have un : A ∪ B = G.neighborSet v := by
    ext w
    change (colorClass G c 0).Adj v w ∨ (colorClass G c 1).Adj v w ↔ G.Adj v w
    rw [paint_adj, paint_adj, ← and_or_left]
    exact ⟨And.left, fun h => ⟨h,by omega⟩⟩
  exact (Set.ncard_union_eq dj).symm.trans (congrArg Set.ncard un)

private lemma d_pos {G : SimpleGraph (Fin n)} {x y : Fin n} (ne : x ≠ y) (r : G.Reachable x y) :
    0 < d G x := (Set.ncard_pos (Set.toFinite _)).mpr (r.nonempty_neighborSet_left ne)

private lemma adjacent {x y : Fin n} (ne : x ≠ y) : (edge x y).Adj x y :=
  (edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩, ne⟩

private lemma off_edge (G : SimpleGraph (Fin n)) {x y z : Fin n} (zx : z ≠ x) (zy : z ≠ y) :
    d (G ⊔ edge x y) z = d G z := by
  unfold d
  congr 1
  ext w
  simp [edge_adj, zx, zy]

private lemma d_one (G : SimpleGraph (Fin n)) {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) :
    d (G ⊔ edge x y) x = d G x + 1 := by
  have h : (G ⊔ edge x y).neighborSet x = insert y (G.neighborSet x) := by
    ext w
    simp [edge_adj, or_comm]
    grind
  unfold d
  rw [h, Set.ncard_insert_of_notMem (show y ∉ G.neighborSet x from fresh)]

private lemma d_two (G : SimpleGraph (Fin n)) {x y : Fin n} (ne : x ≠ y) (fresh : ¬ G.Adj x y) :
    d (G ⊔ edge x y) y = d G y + 1 := by
  rw [edge_comm]
  exact d_one G ne.symm (fun h => fresh h.symm)

private lemma paint_update {G : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2) {x y : Fin n} (fresh : ¬ G.Adj x y)
    (j i : Fin 2) :
    colorClass (G ⊔ edge x y) (Function.update c s(x,y) j) i =
      if i = j then colorClass G c i ⊔ edge x y else colorClass G c i := by
  ext p q
  have h : (edge x y).Adj p q ↔ s(p,q) = s(x,y) ∧ p ≠ q := by
    rw [edge_adj, Sym2.eq_iff]
  by_cases pair : s(p,q) = s(x,y)
  · have old : ¬ G.Adj p q := fun a =>
      fresh ((mem_edgeSet G).mp (pair ▸ (mem_edgeSet G).mpr a))
    by_cases e : i = j
    · simp [paint_adj, h, pair, old, e]
    · simp [paint_adj, h, pair, old, e, Ne.symm e]
  · by_cases e : i = j <;> simp [paint_adj, h, pair, e, Function.update_of_ne]

private lemma extend {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {x y : Fin n} (fresh : ¬ G.Adj x y) {i : Fin 2}
    (capx : d (colorClass G c i) x < 2) (capy : d (colorClass G c i) y < 2)
    (sep : ¬ (colorClass G c i).Reachable x y) :
    IsLinearColoring (G ⊔ edge x y) (Function.update c s(x,y) i) := by
  have ne : x ≠ y := by rintro rfl; exact sep .rfl
  have no : ¬ (colorClass G c i).Adj x y := fun h => fresh (paint_adj.mp h).1
  intro j
  rw [paint_update c fresh]
  split_ifs with h
  · subst j
    refine ⟨(hc i).1.sup_edge_of_not_reachable sep, fun v => ?_⟩
    change d _ v ≤ 2
    by_cases vx : v = x
    · rw [vx, d_one _ ne no]
      omega
    by_cases vy : v = y
    · rw [vy, d_two _ ne no]
      omega
    rw [off_edge _ vx vy]
    exact (hc i).2 v
  · exact hc j

/-- A path cannot cross a cut with no crossing edge. -/
private lemma keep_cut {G : SimpleGraph (Fin n)} (P : Fin n → Prop)
    (cl : ∀ {v w}, G.Adj v w → P v → P w) {a b : Fin n}
    (r : G.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact ha
  | cons h _ ih => exact ih (cl h ha)

private lemma keep_sep {G : SimpleGraph (Fin n)} {x y z : Fin n}
    (xy : ¬ G.Reachable x y) (xz : ¬ G.Reachable x z) :
    ¬ (G ⊔ edge y z).Reachable x y := by
  intro r
  apply xy
  refine keep_cut (G.Reachable x) ?_ r .rfl
  intro v w e h
  rcases (sup_adj ..).mp e with a|a
  · exact h.trans a.reachable
  · rcases ((edge_adj ..).mp a).1 with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (xy h).elim
    · exact (xz h).elim


private abbrev Lifts (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    (J : SimpleGraph (Fin n)) :=
  ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring J f ∧ ∀ i, colorClass G c i ≤ colorClass J f i

private lemma compose {G H K : SimpleGraph (Fin n)} {c f : Sym2 (Fin n) → Fin 2}
    (h : ∀ i, colorClass G c i ≤ colorClass H f i) (t : Lifts H f K) : Lifts G c K := by
  obtain ⟨g,a,b⟩ := t
  exact ⟨g,a,fun i => (h i).trans (b i)⟩

private lemma grow {H : SimpleGraph (Fin n)} (c : Sym2 (Fin n) → Fin 2) {x y : Fin n}
    (f : ¬ H.Adj x y) (i j : Fin 2) :
    colorClass H c i ≤ colorClass (H ⊔ edge x y) (Function.update c s(x,y) j) i := by
  rw [paint_update c f]
  split_ifs
  · exact le_sup_left
  · exact le_rfl

private lemma arms {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {u x y : Fin n} (ux : u ≠ x) (uy : u ≠ y) (xy : x ≠ y)
    (fx : ¬ G.Adj u x) (fy : ¬ G.Adj u y)
    (hx : d G x ≤ 1) (hy : d G y ≤ 1)
    {i j : Fin 2} (iok : d (colorClass G c i) u < 2) (jok : d (colorClass G c j) u < 2)
    (both : i = j → d (colorClass G c i) u = 0 ∧ ¬ (colorClass G c i).Reachable x y)
    (r : ¬ (colorClass G c i).Reachable u x) (s : ¬ (colorClass G c j).Reachable u y) :
    Lifts G c (G ⊔ edge u x ⊔ edge u y) := by
  have iy := (d_mono (colorClass_le G c j) y).trans hy
  have onex := (d_mono (colorClass_le G c i) x).trans hx
  have step := extend hc fx iok (by omega) r
  have fresh : ¬ (G ⊔ edge u x).Adj u y := by
    simp [edge_adj, fy, xy.symm, ux]
  refine ⟨_,extend step fresh (i := j) ?_ ?_ ?_,
    fun k => (grow c fx k i).trans (grow _ fresh k j)⟩ <;> rw [paint_update c fx]
  · split_ifs with h
    · subst j
      have no : ¬ (colorClass G c i).Adj u x := fun h => fx (paint_adj.mp h).1
      rw [d_one _ ux no, (both rfl).1]
      decide
    · exact jok
  · split_ifs
    · rw [off_edge _ uy.symm xy.symm]
      omega
    · omega
  · split_ifs with h
    · subst j
      intro hr
      exact keep_sep (G := colorClass G c i) (x := y) (y := u) (z := x)
        (fun h => s h.symm) (fun h => (both rfl).2 h.symm) hr.symm
    · exact s
/-- Two leaves in distinct components of both colors can be joined to a
common pivot of degree at most two. -/
private lemma join_arms {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring G c)
    {u x y : Fin n} (ux : u ≠ x) (uy : u ≠ y) (xy : x ≠ y)
    (fx : ¬ G.Adj u x) (fy : ¬ G.Adj u y)
    (hu : d G u ≤ 2) (hx : d G x ≤ 1) (hy : d G y ≤ 1)
    (sep : ∀ i, ¬ (colorClass G c i).Reachable x y) :
    Lifts G c (G ⊔ edge u x ⊔ edge u y) := by
  by_cases emp : ∃ i, d (colorClass G c i) u = 0
  · obtain ⟨i,hi⟩ := emp
    refine arms hc ux uy xy fx fy hx hy (i := i) (j := i)
      (by omega) (by omega) (fun _ => ⟨hi,sep i⟩) ?_ ?_
    · exact fun h => (d_pos ux h).ne' hi
    · exact fun h => (d_pos uy h).ne' hi
  have h0 : d (colorClass G c 0) u ≠ 0 := fun h => emp ⟨0,h⟩
  have h1 : d (colorClass G c 1) u ≠ 0 := fun h => emp ⟨1,h⟩
  have hsum := split_d G c u
  have ok0 : d (colorClass G c 0) u < 2 := by omega
  have ok1 : d (colorClass G c 1) u < 2 := by omega
  have bad0 (i : Fin 2) (hx : (colorClass G c i).Reachable u x)
      (hy : (colorClass G c i).Reachable u y) : False := sep i (hx.symm.trans hy)
  have bad1 (v : Fin n) (ne : u ≠ v) (s : d G v ≤ 1)
      (r : (colorClass G c 0).Reachable u v) (t : (colorClass G c 1).Reachable u v) :
      False := by
    have := split_d G c v
    have := d_pos ne.symm r.symm
    have := d_pos ne.symm t.symm
    omega
  by_cases h : ¬ (colorClass G c 0).Reachable u x ∧ ¬ (colorClass G c 1).Reachable u y
  · exact arms hc ux uy xy fx fy hx hy ok0 ok1 (by simp) h.1 h.2
  rw [sup_assoc, sup_comm (edge u x), ← sup_assoc]
  refine arms hc uy ux xy.symm fy fx hy hx ok0 ok1 (by simp) ?_ ?_
  · intro hy'
    exact h ⟨fun hx' => bad0 0 hx' hy', bad1 y uy hy hy'⟩
  · intro hx'
    exact h ⟨fun r => bad1 x ux hx r hx', bad0 1 hx'⟩
private lemma restrict {G H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (le : G ≤ H) (hc : IsLinearColoring H c) :
    IsLinearColoring G c := by
  intro i
  have sub : colorClass G c i ≤ colorClass H c i := by
    intro x y ha
    rw [paint_adj] at ha ⊢
    exact ⟨le ha.1,ha.2⟩
  exact ⟨(hc i).1.anti sub, fun v => (d_mono sub v).trans ((hc i).2 v)⟩

/-- Move the endpoint x of the edge xb to an isolated vertex y. Any
monochromatic x-y path afterward would have closed a cycle beforehand. -/
private lemma unpin {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} {x y b : Fin n}
    (hc : IsLinearColoring (G ⊔ edge x b) c)
    (xb : x ≠ b) (yb : y ≠ b) (xy : x ≠ y)
    (fresh : ¬ G.Adj x b) (iso : d G y = 0) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoring (G ⊔ edge y b) c' ∧
      ∀ i, ¬ (colorClass (G ⊔ edge y b) c' i).Reachable x y := by
  let j := c s(x,b)
  let H := colorClass G c j
  have he : colorClass (G ⊔ edge x b) c j = H ⊔ edge x b := by
    ext v w
    rw [paint_adj, sup_adj, sup_adj, paint_adj]
    have same (a : (edge x b).Adj v w) : c s(v,w) = j :=
      congrArg c (Sym2.eq_iff.mpr ((edge_adj ..).mp a).1)
    constructor
    · rintro ⟨e,eq⟩
      exact e.imp_left (fun h => ⟨h,eq⟩)
    · rintro (⟨h,eq⟩|h)
      · exact ⟨Or.inl h,eq⟩
      · exact ⟨Or.inr h,same h⟩
  have no : ¬ H.Adj x b := fun h => fresh (paint_adj.mp h).1
  have sep : ¬ H.Reachable x b := by
    have ac := (hc j).1
    rw [he] at ac
    intro r
    exact ((isAcyclic_sup_fromEdgeSet_iff.mp ac).2 r).elim xb no
  have cap : d H b < 2 := by
    have h : d (colorClass (G ⊔ edge x b) c j) b ≤ 2 := (hc j).2 b
    rw [he, d_two _ xb no] at h
    omega
  have gy : ¬ G.Adj y b := fun h => (d_pos yb h.reachable).ne' iso
  have dy (i : Fin 2) : d (colorClass G c i) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le G c i) y).trans iso.le)
  have rs (i : Fin 2) : ¬ (colorClass G c i).Reachable x y :=
    fun h => (d_pos xy.symm h.symm).ne' (dy i)
  have yr : ¬ (colorClass G c j).Reachable y b :=
    fun h => (d_pos yb h).ne' (dy j)
  refine ⟨_,extend (restrict le_sup_left hc) gy (i := j) (by rw [dy]; decide) cap yr, ?_⟩
  intro i
  rw [paint_update c gy]
  split_ifs with h
  · subst i
    exact keep_sep (rs j) sep
  · exact rs i
private lemma pop {G : SimpleGraph (Fin n)} {a b : Fin n} (ab : G.Adj a b) :
    ∃ H : SimpleGraph (Fin n), ¬ H.Adj a b ∧ H ⊔ edge a b = G := by
  refine ⟨G.deleteEdges {s(a,b)}, by simp [deleteEdges_adj], ?_⟩
  refine le_antisymm (sup_le (G.deleteEdges_le _) ((edge_le_iff (G := G)).mpr (Or.inr ab))) ?_
  intro v w e
  rw [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]
  by_cases h : s(v,w) = s(a,b)
  · exact Or.inr ⟨Sym2.eq_iff.mp h,e.ne⟩
  · exact Or.inl ⟨e,h⟩

private lemma count_edge (G : SimpleGraph (Fin n)) {a b : Fin n} (ab : a ≠ b) (f : ¬ G.Adj a b) :
    (G ⊔ edge a b).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [edgeSet_sup, edgeSet_edge_of_ne ab, Set.union_comm, Set.singleton_union]
  exact Set.ncard_insert_of_notMem (show s(a,b) ∉ G.edgeSet from fun h => f ((mem_edgeSet G).mp h))

private lemma deg_sub {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (deg : IsDegenerate G 2) : IsDegenerate H 2 := by
  intro s ne
  obtain ⟨v,vs,hv⟩ := deg s ne
  refine ⟨v,vs,(Finset.card_le_card ?_).trans hv⟩
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1,sub hw.2⟩

private lemma deg_promote {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {x : Fin n} (deg : IsDegenerate G 2) (dx : d H x ≤ 2)
    (sub : ∀ {v w}, v ≠ x → w ≠ x → H.Adj v w → G.Adj v w) :
    IsDegenerate H 2 := by
  intro s ne
  by_cases hx : x ∈ s
  · refine ⟨x,hx,?_⟩
    have sub' : s.filter (H.Adj x) ⊆ H.neighborFinset x := by
      intro w hw
      exact (H.mem_neighborFinset x w).mpr (Finset.mem_filter.mp hw).2
    refine (Finset.card_le_card sub').trans ?_
    rw [card_neighborFinset_eq_degree,degree_eq_ncard]
    exact dx
  obtain ⟨v,vs,hv⟩ := deg s ne
  refine ⟨v,vs,(Finset.card_le_card ?_).trans hv⟩
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1,sub (fun h => hx (h ▸ vs)) (fun h => hx (h ▸ hw.1)) hw.2⟩


-- Even completion. Each application strictly decreases the number of odd vertices.
private abbrev AllEven (G : SimpleGraph (Fin n)) := ∀ v, Even (d G v)

private lemma complete (solve : ∀ (k : ℕ) (J : SimpleGraph (Fin k)) [DecidableRel J.Adj],
    IsDegenerate J 2 → J.maxDegree ≤ 4 → AllEven J → Fits J)
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4) : Fits G := by
  classical
  by_cases ev : ∀ v, Even (G.degree v)
  · exact solve n G deg mx fun v => by rw [d,← degree_eq_ncard]; exact ev v
  push Not at ev
  obtain ⟨u,hu⟩ := ev
  have ou := Nat.not_even_iff_odd.mp hu
  obtain ⟨v,vu,ov⟩ := G.exists_ne_odd_degree_of_exists_odd_degree u ou
  let f : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
  let t := Fin.last n
  have nt (a : Fin n) : f a ≠ t := Fin.castSucc_ne_last a
  let K := G.map f
  let H := K ⊔ edge t (f u) ⊔ edge t (f v)
  let _ : DecidableRel H.Adj := Classical.decRel _
  obtain ⟨p,hp⟩ := ou
  obtain ⟨q,hq⟩ := ov
  have dm (a : Fin n) : d K (f a) = G.degree a := by
    rw [degree_eq_ncard, d, show K = _ from (rfl : K = G.map f), neighborSet_map,
      Set.ncard_image_of_injective _ f.injective]
  have no (y : Fin (n+1)) : ¬ K.Adj t y := by
    rw [show K = _ from (rfl : K = G.map f), map_adj]
    rintro ⟨a,b,_,ha,_⟩
    exact nt a ha
  have iso : d K t = 0 := by
    have h : K.neighborSet t = ∅ := Set.eq_empty_of_forall_notMem no
    rw [d,h,Set.ncard_empty]
  have uv := f.injective.ne vu
  have fresh : ¬ (K ⊔ edge t (f u)).Adj t (f v) := by
    simp [edge_adj,no,uv,nt]
  have dt : d H t = 2 := by
    rw [show H = _ from (rfl : H = K ⊔ edge t (f u) ⊔ edge t (f v)),
      d_one _ (nt v).symm fresh,d_one _ (nt u).symm (no _),iso]
  have du : d H (f u) = G.degree u + 1 := by
    unfold H
    rw [off_edge _ (nt u) uv.symm,d_two _ (nt u).symm (no _),dm]
  have dv : d H (f v) = G.degree v + 1 := by
    unfold H
    rw [d_two _ (nt v).symm fresh,off_edge _ (nt v) uv,dm]
  have same (a : Fin n) (au : a ≠ u) (av : a ≠ v) : d H (f a) = G.degree a := by
    unfold H
    rw [off_edge _ (nt a) (f.injective.ne av),off_edge _ (nt a) (f.injective.ne au),dm]
  have cases (y : Fin (n+1)) : y = t ∨ ∃ a, y = f a := by
    induction y using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast a => exact Or.inr ⟨a,rfl⟩
  have mh : H.maxDegree ≤ 4 := by
    apply maxDegree_le_of_forall_degree_le
    intro y
    rw [degree_eq_ncard]
    change d _ _ ≤ 4
    rcases cases y with rfl|⟨a,rfl⟩
    · exact dt.le.trans (by decide)
    have bd := (G.degree_le_maxDegree a).trans mx
    by_cases au : a = u
    · subst a; rw [du]; omega
    by_cases av : a = v
    · subst a; rw [dv]; omega
    rw [same a au av]
    exact bd
  have dh : IsDegenerate H 2 := by
    intro s ne
    by_cases ht : t ∈ s
    · refine ⟨t,ht, (Finset.card_le_card (show s.filter (H.Adj t) ⊆ H.neighborFinset t from
        fun w h => (H.mem_neighborFinset t w).mpr (Finset.mem_filter.mp h).2)).trans ?_⟩
      rw [card_neighborFinset_eq_degree,degree_eq_ncard]
      exact dt.le
    let r := Finset.univ.filter fun a => f a ∈ s
    have rn : r.Nonempty := by
      obtain ⟨y,hy⟩ := ne
      obtain ⟨a,rfl⟩ := (cases y).resolve_left (by rintro rfl; contradiction)
      exact ⟨a, by simp [r,hy]⟩
    obtain ⟨a,ha,h⟩ := deg r rn
    refine ⟨f a,(Finset.mem_filter.mp ha).2,?_⟩
    have sub : s.filter (H.Adj (f a)) ⊆ (r.filter (G.Adj a)).map f := by
      intro y hy
      obtain ⟨ys,ay⟩ := Finset.mem_filter.mp hy
      obtain ⟨b,rfl⟩ := (cases y).resolve_left (by rintro rfl; contradiction)
      have ab : G.Adj a b := by
        simpa [H,K,edge_adj,nt] using ay
      exact Finset.mem_map.mpr ⟨b,Finset.mem_filter.mpr ⟨by simp [r,ys],ab⟩,rfl⟩
    exact (Finset.card_le_card sub).trans (by rw [Finset.card_map]; exact h)
  have less : (Finset.univ.filter fun a => Odd (H.degree a)).card <
      (Finset.univ.filter fun a => Odd (G.degree a)).card := by
    let S := Finset.univ.filter fun a => Odd (G.degree a)
    have sub : (Finset.univ.filter fun a => Odd (H.degree a)) ⊆ (S.erase u).map f := by
      intro y hy
      have odd := (Finset.mem_filter.mp hy).2
      rw [degree_eq_ncard] at odd
      change Odd (d H y) at odd
      rcases cases y with rfl|⟨a,rfl⟩
      · rw [dt] at odd; obtain ⟨j,hj⟩ := odd; omega
      have au : a ≠ u := by rintro rfl; rw [du] at odd; obtain ⟨j,hj⟩ := odd; omega
      have av : a ≠ v := by rintro rfl; rw [dv] at odd; obtain ⟨j,hj⟩ := odd; omega
      rw [same a au av] at odd
      exact Finset.mem_map.mpr ⟨a,Finset.mem_erase.mpr ⟨au, by simp [S,odd]⟩,rfl⟩
    exact lt_of_le_of_lt (Finset.card_le_card sub) (by
      rw [Finset.card_map]; exact Finset.card_erase_lt_of_mem (show u ∈ S by simp [S,show Odd (G.degree u) from ⟨p,hp⟩]))
  obtain ⟨c,hc⟩ := complete solve (n+1) H dh mh
  let col := fun e => c (Sym2.map (⇑f) e)
  have sub : K ≤ H := le_sup_left.trans le_sup_left
  refine ⟨col,fun i => ?_⟩
  have cc : (colorClass G col i).map f ≤ colorClass H c i := by
    intro a b e
    obtain ⟨x,y,hx,rfl,rfl⟩ := (map_adj ..).mp e
    exact paint_adj.mpr ⟨sub (map_adj_apply.mpr (paint_adj.mp hx).1), (paint_adj.mp hx).2⟩
  refine ⟨IsAcyclic.of_map f ((hc i).1.anti cc),fun a => ?_⟩
  have h := (d_mono cc (f a)).trans ((hc i).2 (f a))
  rwa [d, neighborSet_map,Set.ncard_image_of_injective _ f.injective] at h
termination_by (Finset.univ.filter fun a => Odd (G.degree a)).card
decreasing_by exact less
private abbrev Smaller (m : ℕ) :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.edgeSet.ncard < m → IsDegenerate G 2 → G.maxDegree ≤ 4 → AllEven G → Fits G

private lemma slide {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {x y b : Fin n}
    (deg : IsDegenerate H 2) (hmax : ∀ w, d H w ≤ 4) (ih : Smaller (H.edgeSet.ncard + 1))
    (other : ∀ v, v ≠ x → v ≠ y → Even (d H v))
    (xy : x ≠ y) (hx : d H x = 1) (hy : d H y = 1)
    (yb : H.Adj y b) (xb : ¬ H.Adj x b) (ne : x ≠ b) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c ∧ ∀ i, ¬ (colorClass H c i).Reachable x y := by
  classical
  obtain ⟨K,f,eq⟩ := pop yb
  have hsub : K ≤ H := eq ▸ (show K ≤ K ⊔ edge y b from le_sup_left)
  have fresh : ¬ K.Adj x b := fun e => xb (hsub e)
  have iso : d K y = 0 := by
    rw [← eq, d_one _ yb.ne f] at hy
    omega
  have sm : d (K ⊔ edge x b) x ≤ 2 := by
    rw [d_one _ ne fresh]
    have := d_mono hsub x
    omega
  have de : IsDegenerate (K ⊔ edge x b) 2 := by
    refine deg_promote deg sm ?_
    intro v w vx wx e
    rcases (sup_adj ..).mp e with h | h
    · exact hsub h
    · rcases ((edge_adj ..).mp h).1 with h|h
      · exact (vx h.1).elim
      · exact (wx h.2).elim
  have mx : (K ⊔ edge x b).maxDegree ≤ 4 := by
    apply maxDegree_le_of_forall_degree_le
    intro w
    rw [degree_eq_ncard]
    change d _ w ≤ 4
    by_cases wx : w = x
    · subst w
      exact sm.trans (by decide)
    by_cases wb : w = b
    · subst w
      rw [d_two _ ne fresh, ← d_two K yb.ne f, eq]
      exact hmax b
    rw [off_edge _ wx wb]
    exact (d_mono hsub w).trans (hmax w)
  have lt : (K ⊔ edge x b).edgeSet.ncard < H.edgeSet.ncard + 1 := by
    rw [← eq,count_edge _ ne fresh,count_edge _ yb.ne f]
    omega
  have even : AllEven (K ⊔ edge x b) := by
    intro z
    by_cases zx : z = x
    · subst z
      rw [d_one _ ne fresh]
      rw [← eq, off_edge _ xy ne] at hx
      rw [hx]; exact ⟨1,rfl⟩
    by_cases zy : z = y
    · subst z
      rw [off_edge _ xy.symm yb.ne,iso]; exact ⟨0,rfl⟩
    have h := other z zx zy
    rw [← eq] at h
    by_cases zb : z = b
    · subst z
      rwa [d_two _ ne fresh, ← d_two _ yb.ne f]
    rw [off_edge _ zx zb, ← off_edge K zy zb]
    exact h
  obtain ⟨c,hc⟩ := ih n _ lt de mx even
  rw [← eq]
  exact unpin hc ne yb.ne xy fresh iso

private lemma two_low (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (deg : IsDegenerate G 2)
    (nonempty : ∃ v w, G.Adj v w)
    (critical : ∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4) :
    ∃ u x y, G.Adj u x ∧ G.Adj u y ∧ x ≠ y ∧ G.degree x = 2 ∧ G.degree y = 2 := by
  let S := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  have mem (v : Fin n) : v ∈ S ↔ 3 ≤ G.degree v := by simp [S]
  have ne : S.Nonempty := by
    obtain ⟨v,w,a⟩ := nonempty
    by_cases h : G.degree v ≤ 2
    · exact ⟨w,(mem w).mpr (by rw [(critical v w a h).2]; decide)⟩
    · exact ⟨v,(mem v).mpr (by omega)⟩
  obtain ⟨u,hu,bound⟩ := deg S ne
  have uu := (mem u).mp hu
  let A := G.neighborFinset u
  let T := S.filter (G.Adj u)
  have s : T ⊆ A := fun v h => (G.mem_neighborFinset u v).mpr (Finset.mem_filter.mp h).2
  have eq : (A \ T).card = G.degree u - T.card := by
    rw [Finset.card_sdiff_of_subset s,G.card_neighborFinset_eq_degree]
  have low (x : Fin n) (hx : x ∈ A \ T) : G.Adj u x ∧ G.degree x = 2 ∧ G.degree u = 4 := by
    obtain ⟨ax,nx⟩ := Finset.mem_sdiff.mp hx
    have a := (G.mem_neighborFinset u x).mp ax
    have ns : ¬ 3 ≤ G.degree x := fun h => nx (Finset.mem_filter.mpr ⟨(mem x).mpr h,a⟩)
    exact ⟨a,critical x u a.symm (by omega)⟩
  change T.card ≤ 2 at bound
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (A \ T).card by omega)
  obtain ⟨ux,dx,du⟩ := low x hx
  have c := Finset.card_erase_of_mem hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < ((A \ T).erase x).card by omega)
  obtain ⟨yx,hy'⟩ := Finset.mem_erase.mp hy
  exact ⟨u,x,y,ux,(low y hy').1,yx.symm,dx,(low y hy').2.1⟩
private lemma strip {G : SimpleGraph (Fin n)} {u x y : Fin n}
    (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y) :
    ∃ H : SimpleGraph (Fin n), ¬ H.Adj u x ∧ ¬ H.Adj u y ∧ H ⊔ edge u x ⊔ edge u y = G ∧
      d H u + 2 = d G u ∧ d H x + 1 = d G x ∧ d H y + 1 = d G y ∧
      H.edgeSet.ncard + 2 = G.edgeSet.ncard ∧ H ≤ G := by
  obtain ⟨M,fy,eqy⟩ := pop uy
  have mx : M.Adj u x := by
    have e : (M ⊔ edge u y).Adj u x := by rw [eqy]; exact ux
    rcases (sup_adj ..).mp e with h|h
    · exact h
    · rcases ((edge_adj ..).mp h).1 with h|h
      · exact (xy h.2).elim
      · exact (uy.ne h.1).elim
  obtain ⟨H,fx,eqx⟩ := pop mx
  have one : H ≤ M := by rw [← eqx]; exact le_sup_left
  have two : M ≤ G := by rw [← eqy]; exact le_sup_left
  refine ⟨H,fx,fun h => fy (one h), by rw [eqx,eqy],?_,?_,?_,?_,one.trans two⟩
  · rw [← eqy,d_one _ uy.ne fy,← eqx,d_one _ ux.ne fx]
  · rw [← eqy,off_edge _ ux.ne.symm xy,← eqx,d_two _ ux.ne fx]
  · rw [← eqy,d_two _ uy.ne fy,← eqx,off_edge _ uy.ne.symm xy.symm]
  · rw [← eqy,count_edge _ uy.ne fy,← eqx,count_edge _ ux.ne fx]

private lemma bound_d (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (mx : G.maxDegree ≤ 4) (v : Fin n) :
    d G v ≤ 4 := by
  rw [d,← degree_eq_ncard]
  exact (G.degree_le_maxDegree v).trans mx

/-- Removing just the two pivot edges, a minimal obstruction leaves one
common neighbor of the two leaves. -/
private lemma force_twin {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (critical : ∀ v w, G.Adj v w → G.degree v ≤ 2 → G.degree v = 2 ∧ G.degree w = 4)
    (ev : AllEven G) (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G)
    {u x y : Fin n} (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y)
    (dx : G.degree x = 2) (dy : G.degree y = 2) :
    ∃ H : SimpleGraph (Fin n), ∃ b, ¬ H.Adj u x ∧ ¬ H.Adj u y ∧ H ⊔ edge u x ⊔ edge u y = G ∧
      H.Adj b x ∧ H.Adj b y ∧ b ≠ u ∧ d H u = 2 ∧ d H b = 4 ∧ d H x = 1 ∧ d H y = 1 ∧
      H.edgeSet.ncard + 2 = G.edgeSet.ncard ∧ H ≤ G := by
  classical
  obtain ⟨H,fx,fy,eq,du',dx',dy',sz,sub⟩ := strip ux uy xy
  have du : d H u = 2 := by
    rw [show d G u = G.degree u from (degree_eq_ncard G u).symm,(critical x u ux.symm dx.le).2] at du'
    omega
  have hx : d H x = 1 := by
    rw [show d G x = G.degree x from (degree_eq_ncard G x).symm,dx] at dx'
    omega
  have hy : d H y = 1 := by
    rw [show d G y = G.degree y from (degree_eq_ncard G y).symm,dy] at dy'
    omega
  obtain ⟨b,yb⟩ := (Set.ncard_pos (Set.toFinite (H.neighborSet y))).mp
    (show 0 < d H y by omega)
  change H.Adj y b at yb
  have bu : b ≠ u := by rintro rfl; exact fy yb.symm
  have db := (critical y b (sub yb) dy.le).2
  have xb : x ≠ b := fun h => by rw [h] at dx; omega
  have hb : d H b = 4 := by
    have t : d G b = 4 := (degree_eq_ncard G b).symm.trans db
    rwa [← eq,off_edge _ bu yb.ne.symm,off_edge _ bu xb.symm] at t
  by_cases edgeX : H.Adj x b
  · exact ⟨H,b,fx,fy,eq,edgeX.symm,yb.symm,bu,du,hb,hx,hy,sz,sub⟩
  exfalso
  have sh : Smaller (H.edgeSet.ncard + 1) := by
    intro k J _ lt
    exact ih k J (by omega)
  have oth (w : Fin n) (wx : w ≠ x) (wy : w ≠ y) : Even (d H w) := by
    by_cases wu : w = u
    · subst w; rw [du]; exact ⟨1,rfl⟩
    have h := ev w
    rwa [← eq,off_edge _ wu wy, off_edge _ wu wx] at h
  have mh (w : Fin n) : d H w ≤ 4 := (d_mono sub w).trans (bound_d G mx w)
  obtain ⟨c,hc,sep⟩ := slide (deg_sub sub deg) mh sh oth xy hx hy yb edgeX xb
  apply bad
  rw [← eq]
  exact (join_arms hc ux.ne uy.ne xy fx fy du.le hx.le hy.le sep).imp fun _ h => h.1
private lemma no_nbr {G : SimpleGraph (Fin n)} {x : Fin n} (dx : d G x = 0) (w : Fin n) : ¬ G.Adj w x :=
  fun e => (d_pos e.ne.symm e.symm.reachable).ne' dx

/-- Add two leaves with prescribed colors, using only the available
capacity at their common vertex. -/
private lemma sprout {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (hx : d H x = 0) (hy : d H y = 0)
    {i j : Fin 2} (ok : d (colorClass H c i) b < 2) (ok' : d (colorClass H c j) b < 2)
    (same : i = j → d (colorClass H c i) b = 0) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoring (H ⊔ edge b x ⊔ edge b y) c' ∧
      (∀ k, colorClass H c k ≤ colorClass (H ⊔ edge b x ⊔ edge b y) c' k) ∧
      (∀ k, k ≠ i → d (colorClass (H ⊔ edge b x ⊔ edge b y) c' k) x = 0) ∧
      (∀ k, k ≠ j → d (colorClass (H ⊔ edge b x ⊔ edge b y) c' k) y = 0) ∧
      (∀ k, k ≠ i → k ≠ j → colorClass (H ⊔ edge b x ⊔ edge b y) c' k = colorClass H c k) := by
  let M := H ⊔ edge b x
  let f := Function.update c s(b,x) i
  have nx := no_nbr hx b
  have dy : d M y = 0 := (off_edge H by'.symm xy.symm).trans hy
  have ny := no_nbr dy b
  have iso (k : Fin 2) : d (colorClass H c k) x = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le H c k) x).trans hx.le)
  have iy (k : Fin 2) : d (colorClass M f k) y = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (colorClass_le M f k) y).trans dy.le)
  have step : IsLinearColoring M f := extend hc nx ok (by rw [iso]; decide)
    (fun h => (d_pos bx.symm h.symm).ne' (iso i))
  have cap : d (colorClass M f j) b < 2 := by
    unfold M f
    rw [paint_update c nx]
    split_ifs with e
    · subst j
      have fresh : ¬ (colorClass H c i).Adj b x := fun h => nx (paint_adj.mp h).1
      rw [d_one _ bx fresh, same rfl]
      decide
    · exact ok'
  refine ⟨_,extend step ny cap (by rw [iy]; decide)
    (fun h => (d_pos by'.symm h.symm).ne' (iy j)),fun k => (grow c nx k i).trans (grow _ ny k j),?_,?_,?_⟩
  · intro k ki
    rw [paint_update f ny]
    have t : d (colorClass M f k) x = 0 := by
      unfold M f
      rw [paint_update c nx,if_neg ki,iso]
    split_ifs
    · rw [off_edge _ bx.symm xy]
      exact t
    · exact t
  · intro k kj
    rw [paint_update f ny,if_neg kj]
    exact iy k
  · intro k ki kj
    rw [paint_update f ny,if_neg kj,paint_update c nx,if_neg ki]
private lemma twin_first {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b u x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (ux : u ≠ x) (uy : u ≠ y) (ub : u ≠ b)
    (hx : d H x = 0) (hy : d H y = 0) (hu : d H u = 2)
    (choice : (∀ i, d (colorClass H c i) b < 2) ∨
      ∃ i j, i ≠ j ∧ d (colorClass H c i) b = 0 ∧ d (colorClass H c j) u = 0) :
    Lifts H c (H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y) := by
  let M := H ⊔ edge b x ⊔ edge b y
  have dx : d M x = 1 := by
    unfold M
    rw [off_edge _ bx.symm xy,d_two _ bx (no_nbr hx b),hx]
  have dy : d M y = 1 := by
    have tt : d (H ⊔ edge b x) y = 0 := (off_edge H by'.symm xy.symm).trans hy
    unfold M
    rw [d_two _ by' (no_nbr tt b),tt]
  have du : d M u = 2 := by
    unfold M
    rw [off_edge _ ub uy,off_edge _ ub ux,hu]
  have nx : ¬ M.Adj u x := by
    simp [M,edge_adj,no_nbr hx u,ub,ux,uy]
  have ny : ¬ M.Adj u y := by
    simp [M,edge_adj,no_nbr hy u,ub,ux,uy]
  rcases choice with split | ⟨i,j,ne,ci,cj⟩
  · obtain ⟨f,hf,up,ix,iy,_⟩ := sprout hc bx by' xy hx hy (split 0) (split 1) (by simp)
    refine compose up (join_arms hf ux uy xy nx ny du.le dx.le dy.le ?_)
    intro k r
    by_cases kz : k = 0
    · exact (d_pos xy.symm r.symm).ne' (iy k (by omega))
    · exact (d_pos xy r).ne' (ix k kz)
  · obtain ⟨f,hf,up,ix,_,off⟩ := sprout hc bx by' xy hx hy (i := i) (j := i)
      (by omega) (by omega) (fun _ => ci)
    have uu : d (colorClass M f j) u = 0 := by
      rw [off j ne.symm ne.symm]
      exact cj
    have rs : ¬ (colorClass M f j).Reachable x y :=
      fun h => (d_pos xy h).ne' (ix j ne.symm)
    exact compose up <| arms hf ux uy xy nx ny dx.le dy.le (i := j) (j := j)
      (uu.le.trans_lt (by decide)) (uu.le.trans_lt (by decide)) (fun _ => ⟨uu,rs⟩)
      (fun h => (d_pos ux h).ne' uu) (fun h => (d_pos uy h).ne' uu)
private lemma restore_twins {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {b u x y : Fin n} (bx : b ≠ x) (by' : b ≠ y) (xy : x ≠ y)
    (ux : u ≠ x) (uy : u ≠ y) (ub : u ≠ b)
    (hx : d H x = 0) (hy : d H y = 0) (hu : d H u = 2) (hb : d H b = 2)
    (choice : ∀ i, d (colorClass H c i) b ≠ 0 ∨ d (colorClass H c i) u ≠ 0) :
    Lifts H c (H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y) := by
  have either (v : Fin n) (h : d H v = 2) :
      (∀ i, d (colorClass H c i) v < 2) ∨ ∃ i, d (colorClass H c i) v = 0 := by
    have s := split_d H c v
    by_cases h0 : d (colorClass H c 0) v = 0
    · exact Or.inr ⟨0,h0⟩
    by_cases h1 : d (colorClass H c 1) v = 0
    · exact Or.inr ⟨1,h1⟩
    left
    intro i
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> omega
  rcases either b hb with hs|⟨i,hi⟩
  · exact twin_first hc bx by' xy ux uy ub hx hy hu (Or.inl hs)
  rcases either u hu with hs|⟨j,hj⟩
  · have eq : H ⊔ edge b x ⊔ edge b y ⊔ edge u x ⊔ edge u y =
        H ⊔ edge u x ⊔ edge u y ⊔ edge b x ⊔ edge b y := by ac_rfl
    rw [eq]
    exact twin_first hc ux uy xy bx by' ub.symm hx hy hb (Or.inl hs)
  have ne : i ≠ j := by
    rintro rfl
    exact (choice i).elim (fun h => h hi) (fun h => h hj)
  exact twin_first hc bx by' xy ux uy ub hx hy hu (Or.inr ⟨i,j,ne,hi,hj⟩)
/-- A monochromatic degree-two mark can be made bichromatic by recoloring
one incident edge whenever its other endpoint has room in the missing color. -/
private lemma locked {H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring H c)
    {u : Fin n} (du : d H u = 2)
    (forced : ∀ f : Sym2 (Fin n) → Fin 2, IsLinearColoring H f → ∃ i, d (colorClass H f i) u = 0)
    {i : Fin 2} (empty : d (colorClass H c i) u = 0)
    {w : Fin n} (uw : H.Adj u w) :
    d (colorClass H c i) w = 2 ∧ 3 ≤ d H w := by
  obtain ⟨K,fresh,eq⟩ := pop uw
  have sub : K ≤ H := by rw [← eq]; exact le_sup_left
  have hsub (k : Fin 2) : colorClass K c k ≤ colorClass H c k := by
    intro a b e
    rw [paint_adj] at e ⊢
    exact ⟨sub e.1,e.2⟩
  have ku : d (colorClass K c i) u = 0 :=
    Nat.eq_zero_of_le_zero ((d_mono (hsub i) u).trans empty.le)
  have dk : d K u = 1 := by
    rw [← eq,d_one _ uw.ne fresh] at du
    omega
  have sat : 2 ≤ d (colorClass K c i) w := by
    by_contra! cap
    have sep : ¬ (colorClass K c i).Reachable u w :=
      fun r => (d_pos uw.ne r).ne' ku
    have hf := extend (restrict sub hc) fresh (ku.le.trans_lt (by decide)) cap sep
    have hh : IsLinearColoring H (Function.update c s(u,w) i) := by rw [← eq]; exact hf
    obtain ⟨j,hj⟩ := forced _ hh
    rw [← eq,paint_update c fresh] at hj
    split_ifs at hj with ji
    · subst j
      have no : ¬ (colorClass K c i).Adj u w := fun h => fresh (paint_adj.mp h).1
      rw [d_one _ uw.ne no] at hj
      omega
    · have s := split_d K c u
      rcases show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  refine ⟨le_antisymm ((hc i).2 w) (sat.trans (d_mono (hsub i) w)),?_⟩
  rw [← eq,d_two _ uw.ne fresh]
  have := sat.trans (d_mono (colorClass_le K c i) w)
  omega

/-- A compatible coloring of a graph with two marked degree-two vertices
is one in which they are not both monochromatic in the same color. -/
private abbrev Compatible (G : SimpleGraph (Fin n)) (u v : Fin n) :=
  ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c ∧
    ∀ i, d (colorClass G c i) u ≠ 0 ∨ d (colorClass G c i) v ≠ 0

/-- Necessary structure of a counterexample to compatibility. -/
private lemma stuck {G : SimpleGraph (Fin n)} {u v : Fin n} (du : d G u = 2) (dv : d G v = 2)
    (fit : Fits G) (bad : ¬ Compatible G u v) :
    ¬ G.Adj u v ∧ (∀ w, G.Adj u w ∨ G.Adj v w → 3 ≤ d G w) ∧
    ∀ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c →
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 ∧
        ∀ w, G.Adj u w ∨ G.Adj v w → d (colorClass G c i) w = 2 := by
  have fail (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoring G c) :
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 := by
    by_contra! h
    refine bad ⟨c,hc,fun i => ?_⟩
    by_cases f : d (colorClass G c i) u = 0
    · exact Or.inr (h i f)
    · exact Or.inl f
  have all (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoring G c) :
      ∃ i, d (colorClass G c i) u = 0 ∧ d (colorClass G c i) v = 0 ∧
        ∀ w, G.Adj u w ∨ G.Adj v w → d (colorClass G c i) w = 2 ∧ 3 ≤ d G w := by
    obtain ⟨i,hu,hv⟩ := fail c hc
    refine ⟨i,hu,hv,fun w hw => ?_⟩
    rcases hw with h|h
    · exact locked hc du (fun f hf => (fail f hf).imp (fun _ a => a.1)) hu h
    · exact locked hc dv (fun f hf => (fail f hf).imp (fun _ a => a.2)) hv h
  obtain ⟨c,hc⟩ := fit
  obtain ⟨_,_,_,sat⟩ := all c hc
  refine ⟨fun e => ?_,fun w h => (sat w h).2, ?_⟩
  · have := (sat v (Or.inl e)).2
    omega
  · intro f hf
    obtain ⟨i,hu,hv,t⟩ := all f hf
    exact ⟨i,hu,hv,fun w h => (t w h).1⟩
-- In an even obstruction two adjacent bivalent vertices either shorten
-- to one or form a triangle attached at a single vertex.
private lemma not_adjacent (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (ev : AllEven G) (ih : Smaller G.edgeSet.ncard)
    {x y : Fin n} (e : G.Adj x y) (dx : d G x = 2) (dy : d G y = 2) :
    Fits G := by
  classical
  obtain ⟨H,f,eq⟩ := pop e
  have sub : H ≤ G := by rw [← eq]; exact le_sup_left
  have hx : d H x = 1 := by rw [← eq,d_one _ e.ne f] at dx; omega
  have hy : d H y = 1 := by rw [← eq,d_two _ e.ne f] at dy; omega
  have mh (w : Fin n) := (d_mono sub w).trans (bound_d G mx w)
  have oth (w : Fin n) (wx : w ≠ x) (wy : w ≠ y) : Even (d H w) := by
    have h := ev w
    rwa [← eq,off_edge _ wx wy] at h
  have sh : Smaller (H.edgeSet.ncard + 1) := by rw [← count_edge H e.ne f,eq]; exact ih
  obtain ⟨b,by'⟩ := (Set.ncard_pos (Set.toFinite (H.neighborSet y))).mp
    (show 0 < d H y by omega)
  change H.Adj y b at by'
  have xb : x ≠ b := by rintro rfl; exact f by'.symm
  rw [← eq]
  by_cases xb' : H.Adj x b
  · obtain ⟨J,jx,jy,ej,db,jdx,jdy,sz,le⟩ := strip xb'.symm by'.symm e.ne
    have iz : d J x = 0 := by omega
    have iy : d J y = 0 := by omega
    have lm : J.maxDegree ≤ 4 := by
      apply maxDegree_le_of_forall_degree_le
      intro w
      rw [degree_eq_ncard]
      exact (d_mono le w).trans (mh w)
    have je : AllEven J := by
      intro w
      by_cases wx : w = x
      · subst w; rw [iz]; exact ⟨0,rfl⟩
      by_cases wy : w = y
      · subst w; rw [iy]; exact ⟨0,rfl⟩
      obtain ⟨k,h⟩ := oth w wx wy
      by_cases wb : w = b
      · subst w; exact ⟨k-1,by omega⟩
      exact ⟨k, by rwa [← ej,off_edge _ wb wy,off_edge _ wb wx] at h⟩
    obtain ⟨c,hc⟩ := sh n J (by omega) (deg_sub (le.trans sub) deg) lm je
    have cap := mh b
    have sp := split_d J c b
    have choice : ∃ i j : Fin 2, d (colorClass J c i) b < 2 ∧ d (colorClass J c j) b < 2 ∧
        (i = j → d (colorClass J c i) b = 0) := by
      by_cases h : d (colorClass J c 0) b = 0
      · exact ⟨0,0,by omega,by omega,fun _ => h⟩
      by_cases k : d (colorClass J c 1) b = 0
      · exact ⟨1,1,by omega,by omega,fun _ => k⟩
      exact ⟨0,1,by omega,by omega,fun e => (by decide : (0 : Fin 2) ≠ 1) e |>.elim⟩
    obtain ⟨i,j,ai,aj,hij⟩ := choice
    obtain ⟨c',hc',_,free,_,_⟩ := sprout hc xb.symm by'.ne.symm e.ne iz iy ai aj hij
    rw [ej] at hc' free
    let k : Fin 2 := 1-i
    have z := free k (by unfold k; omega)
    have q := (d_mono (colorClass_le H c' k) y).trans hy.le
    exact ⟨_,extend hc' f (i := k) (by omega) (by omega) (fun r => (d_pos e.ne r).ne' z)⟩
  obtain ⟨c,hc,sep⟩ := slide (deg_sub sub deg) mh sh oth e.ne hx hy by' xb' xb
  have q := (d_mono (colorClass_le H c 0) y).trans hy.le
  have p := (d_mono (colorClass_le H c 0) x).trans hx.le
  exact ⟨_,extend hc f (i := 0) (by omega) (by omega) (sep 0)⟩

/-- Endpoints of a partial matching, represented by a symmetric relation. -/
private def Marked (P : Fin n → Fin n → Prop) (v : Fin n) : Prop := ∃ w, P v w

/-- Every vertex of degree two outside the matching has quartic neighbours.
No two such vertices share a neighbour. -/
private def Terminal (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (P : Fin n → Fin n → Prop) : Prop :=
  IsDegenerate H 2 ∧ H.maxDegree ≤ 4 ∧ (∀ v, Even (H.degree v)) ∧
  (∀ u v, P u v → P v u ∧ u ≠ v ∧ ¬ H.Adj u v ∧ H.degree u = 2) ∧
  (∀ u v w, P u v → P u w → v = w) ∧
  (∀ x a, H.degree x = 2 → ¬ Marked P x → H.Adj x a → H.degree a = 4) ∧
  (∀ a x y, H.Adj a x → H.Adj a y → H.degree x = 2 → H.degree y = 2 →
    ¬ Marked P x → ¬ Marked P y → x = y)

/-- In each pair and each colour, at least one end sees that colour. -/
private def Covers (H : SimpleGraph (Fin n)) (P : Fin n → Fin n → Prop)
    (c : Sym2 (Fin n) → Fin 2) : Prop :=
  ∀ u v, P u v → ∀ i, ((colorClass H c i).neighborSet u).ncard ≠ 0 ∨
    ((colorClass H c i).neighborSet v).ncard ≠ 0

private abbrev Good (H : SimpleGraph (Fin n)) (P : Fin n → Fin n → Prop) :=
  ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring H c ∧ Covers H P c

private abbrev Kernel (G : SimpleGraph (Fin n)) :=
  ∀ v w, G.Adj v w → d G v ≤ 2 → d G v = 2 ∧ d G w = 4

private lemma kernel_of_bad (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (ev : AllEven G) (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G) :
    Kernel G := by
  intro v w e dv
  obtain ⟨a,ha⟩ := ev v
  obtain ⟨b,hb⟩ := ev w
  have hv := d_pos e.ne e.reachable
  have hw := d_pos e.ne.symm e.symm.reachable
  have hi := bound_d G mx w
  have t : d G v = 2 := by omega
  exact ⟨t, by by_contra h; exact bad (not_adjacent G deg mx ev ih e t (by omega))⟩

-- A record of deleting a whole square. Retaining the isolated vertices
-- lets the rest of the proof stay on one finite type.
private structure Square (H J : SimpleGraph (Fin n)) (u v x y : Fin n) : Prop where
  uv : u ≠ v
  xy : x ≠ y
  ux : H.Adj u x
  uy : H.Adj u y
  vx : H.Adj v x
  vy : H.Adj v y
  eq : J ⊔ edge v x ⊔ edge v y ⊔ edge u x ⊔ edge u y = H
  sub : J ≤ H
  hu : d J u = 2
  hv : d J v = 2
  hx : d J x = 0
  hy : d J y = 0
  sz : J.edgeSet.ncard + 4 = H.edgeSet.ncard

private lemma cut_square {H : SimpleGraph (Fin n)}
    {u v x y : Fin n} (uv : u ≠ v) (xy : x ≠ y)
    (ux : H.Adj u x) (uy : H.Adj u y) (vx : H.Adj v x) (vy : H.Adj v y)
    (du : d H u = 4) (dv : d H v = 4) (dx : d H x = 2) (dy : d H y = 2) :
    ∃ J, Square H J u v x y := by
  obtain ⟨M,_,_,g,mu,mx,my,sz,le⟩ := strip ux uy xy
  have keep (w : Fin n) (h : H.Adj v w) : M.Adj v w := by
    rw [← g] at h
    simpa [edge_adj,uv.symm,vx.ne,vy.ne] using h
  obtain ⟨J,_,_,m,hv,hx,hy,ss,s⟩ := strip (keep x vx) (keep y vy) xy
  rw [← m,off_edge _ uv uy.ne,off_edge _ uv ux.ne] at mu
  rw [← g,off_edge _ uv.symm vy.ne,off_edge _ uv.symm vx.ne] at dv
  exact ⟨J,uv,xy,ux,uy,vx,vy,by rw [m,g],s.trans le,by omega,by omega,by omega,by omega,by omega⟩

private lemma Square.same {H J : SimpleGraph (Fin n)} {u v x y : Fin n}
    (s : Square H J u v x y) {w : Fin n} (wu : w ≠ u) (wv : w ≠ v)
    (wx : w ≠ x) (wy : w ≠ y) : d J w = d H w := by
  rw [← s.eq,off_edge _ wu wy,off_edge _ wu wx,off_edge _ wv wy,off_edge _ wv wx]

private lemma Square.even {H J : SimpleGraph (Fin n)} {u v x y : Fin n}
    (s : Square H J u v x y) (ev : AllEven H) : AllEven J := by
  intro w
  by_cases wu : w = u
  · subst w; rw [s.hu]; exact ⟨1,rfl⟩
  by_cases wv : w = v
  · subst w; rw [s.hv]; exact ⟨1,rfl⟩
  by_cases wx : w = x
  · subst w; rw [s.hx]; exact ⟨0,rfl⟩
  by_cases wy : w = y
  · subst w; rw [s.hy]; exact ⟨0,rfl⟩
  rw [s.same wu wv wx wy]
  exact ev w

private lemma max_sub {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (s : H ≤ G) (mx : G.maxDegree ≤ 4) : H.maxDegree ≤ 4 := by
  apply maxDegree_le_of_forall_degree_le
  intro w
  rw [degree_eq_ncard]
  exact (d_mono s w).trans (bound_d G mx w)

-- The pivot has a partner in the original graph. Neither has a third
-- bivalent contact, since both are locked after deleting the two twins.
private lemma block {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (ev : AllEven G) (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G)
    (ker : Kernel G) {u x y : Fin n} (ux : G.Adj u x) (uy : G.Adj u y) (xy : x ≠ y)
    (dx : d G x = 2) (dy : d G y = 2) :
    ∃ v, u ≠ v ∧ G.Adj v x ∧ G.Adj v y ∧ ¬ G.Adj u v ∧
      ∀ w, w ≠ x → w ≠ y → G.Adj u w ∨ G.Adj v w → d G w = 4 := by
  classical
  have cr : ∀ a b, G.Adj a b → G.degree a ≤ 2 → G.degree a = 2 ∧ G.degree b = 4 := by
    simp_rw [degree_eq_ncard]; exact ker
  obtain ⟨M,v,_,_,_,vx,vy,vu,_,_,_,_,_,le⟩ :=
    force_twin deg mx cr ev ih bad ux uy xy ((degree_eq_ncard G x).trans dx)
      ((degree_eq_ncard G y).trans dy)
  have vx' := le vx
  have vy' := le vy
  have du := (ker x u ux.symm dx.le).2
  have dv := (ker x v vx'.symm dx.le).2
  obtain ⟨J,s⟩ := cut_square vu.symm xy ux uy vx' vy' du dv dx dy
  have fit := ih n J (by have := s.sz; omega) (deg_sub s.sub deg) (max_sub s.sub mx) (s.even ev)
  have fail : ¬ Compatible J u v := by
    rintro ⟨c,hc,h⟩
    apply bad
    rw [← s.eq]
    exact (restore_twins hc vx.ne vy.ne xy ux.ne uy.ne vu.symm s.hx s.hy s.hu s.hv
      (fun i => (h i).symm)).imp fun _ a => a.1
  obtain ⟨na,high,_⟩ := stuck s.hu s.hv fit fail
  have keep (w : Fin n) (wx : w ≠ x) (wy : w ≠ y) (h : G.Adj u w ∨ G.Adj v w) :
      J.Adj u w ∨ J.Adj v w := by
    rw [← s.eq] at h
    simpa [edge_adj,wx,wy,ux.ne,uy.ne,vx.ne,vy.ne] using h
  refine ⟨v,vu.symm,vx',vy',fun a => ?_,fun w wx wy h => ?_⟩
  · exact (keep v vx.ne vy.ne (Or.inl a)).elim na (fun e => e.ne rfl)
  have b := (high w (keep w wx wy h)).trans (d_mono s.sub w)
  obtain ⟨k,hk⟩ := ev w
  have := bound_d G mx w
  omega

private structure Stage (G J : SimpleGraph (Fin n)) (P : Fin n → Fin n → Prop) : Prop where
  sub : J ≤ G
  ev : AllEven J
  bad : ¬ Good J P
  pairs : ∀ a b, P a b → P b a ∧ a ≠ b ∧ ¬ J.Adj a b ∧ d J a = 2
  uniq : ∀ a b c, P a b → P a c → b = c
  free : ∀ a, d J a = 2 → ¬ Marked P a → d G a = 2 ∧ ∀ b, J.Adj a b → d J b = 4

private def addPair (P : Fin n → Fin n → Prop) (u v a b : Fin n) :=
  P a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)

private lemma advance {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {P : Fin n → Fin n → Prop} (stage : Stage G H P)
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (ev : AllEven G) (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G)
    (ker : Kernel G) {u x y : Fin n} (ux : H.Adj u x) (uy : H.Adj u y) (xy : x ≠ y)
    (dx : d H x = 2) (dy : d H y = 2) (nx : ¬ Marked P x) (ny : ¬ Marked P y) :
    ∃ J Q, Stage G J Q ∧ J.edgeSet.ncard < H.edgeSet.ncard := by
  obtain ⟨gx,hx⟩ := stage.free x dx nx
  obtain ⟨gy,hy⟩ := stage.free y dy ny
  obtain ⟨v,uv,gxv,gyv,na,high⟩ :=
    block deg mx ev ih bad ker (stage.sub ux) (stage.sub uy) xy gx gy
  have keep (a : Fin n) (ha : d H a = 2) (ga : d G a = 2) : H.neighborSet a = G.neighborSet a :=
    Set.eq_of_subset_of_ncard_le (fun _ h => stage.sub h) (ga.trans ha.symm).le
  have vx : H.Adj v x := (show H.Adj x v from
    show v ∈ H.neighborSet x by rw [keep x dx gx]; exact gxv.symm).symm
  have vy : H.Adj v y := (show H.Adj y v from
    show v ∈ H.neighborSet y by rw [keep y dy gy]; exact gyv.symm).symm
  have du := hx _ ux.symm
  have dv := hx _ vx.symm
  obtain ⟨J,s⟩ := cut_square uv xy ux uy vx vy du dv dx dy
  have nu : ¬ Marked P u := by
    rintro ⟨a,h⟩
    have := (stage.pairs _ _ h).2.2.2
    omega
  have nv : ¬ Marked P v := by
    rintro ⟨a,h⟩
    have := (stage.pairs _ _ h).2.2.2
    omega
  have ju : Marked (addPair P u v) u := ⟨v,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have jv : Marked (addPair P u v) v := ⟨u,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  refine ⟨J,addPair P u v,⟨s.sub.trans stage.sub,s.even stage.ev,?_,?_,?_,?_⟩,
    by have := s.sz; omega⟩
  · rintro ⟨c,hc,cover⟩
    obtain ⟨f,hf,up⟩ := restore_twins hc vx.ne vy.ne xy ux.ne uy.ne uv
      s.hx s.hy s.hu s.hv (cover v u (Or.inr (Or.inr ⟨rfl,rfl⟩)))
    rw [s.eq] at hf up
    apply stage.bad
    refine ⟨f,hf,fun a b p i => ?_⟩
    exact (cover a b (Or.inl p) i).imp
      (fun t => (Nat.pos_of_ne_zero t |>.trans_le (d_mono (up i) a)).ne')
      (fun t => (Nat.pos_of_ne_zero t |>.trans_le (d_mono (up i) b)).ne')
  · intro a b p
    have nn : ¬ J.Adj u v := fun e => na (stage.sub (s.sub e))
    rcases p with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨q,ab,f,da⟩ := stage.pairs _ _ h
      have ma : Marked P a := ⟨b,h⟩
      refine ⟨Or.inl q,ab,fun e => f (s.sub e),?_⟩
      exact (s.same (by rintro rfl; contradiction) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (by rintro rfl; contradiction)).trans da
    · exact ⟨Or.inr (Or.inr ⟨rfl,rfl⟩),uv,nn,s.hu⟩
    · exact ⟨Or.inr (Or.inl ⟨rfl,rfl⟩),uv.symm,fun e => nn e.symm,s.hv⟩
  · intro a b c h k
    unfold addPair at h k
    have un (b) (h : P u b) : False := nu ⟨b,h⟩
    have vn (b) (h : P v b) : False := nv ⟨b,h⟩
    rcases h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases k with k | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> try subst_vars
    all_goals first
        | rfl
        | contradiction
        | exact stage.uniq _ _ _ h k
        | exact (un _ h).elim
        | exact (un _ k).elim
        | exact (vn _ h).elim
        | exact (vn _ k).elim
  · intro a da fa
    have au : a ≠ u := by rintro rfl; contradiction
    have av : a ≠ v := by rintro rfl; contradiction
    have ax : a ≠ x := fun e => by rw [e,s.hx] at da; contradiction
    have ay : a ≠ y := fun e => by rw [e,s.hy] at da; contradiction
    have old : ¬ Marked P a := fun ⟨b,h⟩ => fa ⟨b,Or.inl h⟩
    obtain ⟨ga,hh⟩ := stage.free a ((s.same au av ax ay).symm.trans da) old
    refine ⟨ga,fun b ab => ?_⟩
    have gb := stage.sub (s.sub ab)
    have bu : b ≠ u := by
      rintro rfl
      have := high a ax ay (Or.inl gb.symm)
      omega
    have bv : b ≠ v := by
      rintro rfl
      have := high a ax ay (Or.inr gb.symm)
      omega
    have bx : b ≠ x := by rintro rfl; exact no_nbr s.hx a ab
    have by' : b ≠ y := by rintro rfl; exact no_nbr s.hy a ab
    exact (s.same bu bv bx by').trans (hh b (s.sub ab))

-- Every step of the descent is strict. The terminal graph is colourable
-- if one forgets the matching, even though the original graph was not.
private lemma terminal_bad {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4)
    (ev : AllEven G) (ih : Smaller G.edgeSet.ncard) (bad : ¬ Fits G)
    (ker : Kernel G) (m : ℕ) (H : SimpleGraph (Fin n)) (P : Fin n → Fin n → Prop)
    (stage : Stage G H P) (size : H.edgeSet.ncard = m) (lt : m < G.edgeSet.ncard) :
    ∃ J : SimpleGraph (Fin n), ∃ _ : DecidableRel J.Adj, ∃ Q,
      Terminal J Q ∧ Fits J ∧ ¬ Good J Q := by
  classical
  induction m using Nat.strong_induction_on generalizing H P with
  | _ m rec =>
  have dh := deg_sub stage.sub deg
  have mh := max_sub stage.sub mx
  by_cases done : ∀ a x y, H.Adj a x → H.Adj a y → H.degree x = 2 → H.degree y = 2 →
      ¬ Marked P x → ¬ Marked P y → x = y
  · refine ⟨H,inferInstance,P,⟨dh,mh,?_,?_,stage.uniq,?_,done⟩,ih n H (by omega) dh mh stage.ev,
      stage.bad⟩
    · simp_rw [degree_eq_ncard]; exact stage.ev
    · simp_rw [degree_eq_ncard]; exact stage.pairs
    · simp_rw [degree_eq_ncard]
      exact fun a b da ma ab => (stage.free a da ma).2 b ab
  push Not at done
  obtain ⟨a,x,y,ax,ay,dx,dy,nx,ny,xy⟩ := done
  obtain ⟨K,Q,st,sm⟩ := advance stage deg mx ev ih bad ker ax ay xy
    ((degree_eq_ncard H x).symm.trans dx) ((degree_eq_ncard H y).symm.trans dy) nx ny
  exact rec _ (by rw [← size]; exact sm) K Q st rfl (by omega)

/-- One pair. The only two-edge paths through another degree-two
vertex at a common pivot must involve a mark. -/
def H1 : Prop :=
  ∀ (n : ℕ) (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (P : Fin n → Fin n → Prop),
    (IsDegenerate J 2 ∧ J.maxDegree ≤ 4 ∧ (∀ v, Even (J.degree v)) ∧
     (∀ u v, P u v → P v u ∧ u ≠ v ∧ ¬ J.Adj u v ∧ J.degree u = 2) ∧
     (∀ u v w, P u v → P u w → v = w) ∧
     (∀ x a, J.degree x = 2 → ¬ (∃ y, P x y) → J.Adj x a → J.degree a = 4) ∧
     (∀ a x y, J.Adj a x → J.Adj a y → J.degree x = 2 → J.degree y = 2 →
       ¬ (∃ y, P x y) → ¬ (∃ x, P y x) → x = y)) →
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring J c) →
    ∀ u v, P u v → (∀ a b, P a b → a = u ∨ a = v) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring J c ∧
      ∀ i, ((colorClass J c i).neighborSet u).ncard ≠ 0 ∨
        ((colorClass J c i).neighborSet v).ncard ≠ 0

/-- Simultaneous choice for at least two disjoint pairs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (P : Fin n → Fin n → Prop),
    (IsDegenerate J 2 ∧ J.maxDegree ≤ 4 ∧ (∀ v, Even (J.degree v)) ∧
     (∀ u v, P u v → P v u ∧ u ≠ v ∧ ¬ J.Adj u v ∧ J.degree u = 2) ∧
     (∀ u v w, P u v → P u w → v = w) ∧
     (∀ x a, J.degree x = 2 → ¬ (∃ y, P x y) → J.Adj x a → J.degree a = 4) ∧
     (∀ a x y, J.Adj a x → J.Adj a y → J.degree x = 2 → J.degree y = 2 →
       ¬ (∃ y, P x y) → ¬ (∃ x, P y x) → x = y)) →
    (∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring J c) →
    (∃ u v a b, P u v ∧ P a b ∧ a ≠ u ∧ a ≠ v) →
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring J c ∧
      (∀ u v, P u v → ∀ i, ((colorClass J c i).neighborSet u).ncard ≠ 0 ∨
        ((colorClass J c i).neighborSet v).ncard ≠ 0)

lemma all_even (one : H1) (many : H2) (m : ℕ)
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (size : G.edgeSet.ncard = m)
    (deg : IsDegenerate G 2) (mx : G.maxDegree ≤ 4) (ev : AllEven G) : Fits G := by
  classical
  induction m using Nat.strong_induction_on generalizing n with
  | _ m rec =>
  have ih : Smaller G.edgeSet.ncard := by
    intro k J _ lt
    exact rec _ (lt.trans_eq size) k J rfl
  by_contra bad
  have ker := kernel_of_bad G deg mx ev ih bad
  have cr : ∀ a b, G.Adj a b → G.degree a ≤ 2 → G.degree a = 2 ∧ G.degree b = 4 := by
    simp_rw [degree_eq_ncard]; exact ker
  have ne : ∃ x y, G.Adj x y := by
    by_contra! h
    exact bad (OMA.R_arxiv_2007_06066_R1.exists_isLinearColoring_of_edgeless G h)
  obtain ⟨a,x,y,ax,ay,xy,dx,dy⟩ := two_low G deg ne cr
  have start : Stage G G (fun _ _ => False) := by
    refine ⟨le_rfl,ev,fun h => bad (h.imp fun _ t => t.1),
      fun _ _ h => h.elim,fun _ _ _ h => h.elim,?_⟩
    exact fun b db _ => ⟨db,fun c bc => (ker b c bc db.le).2⟩
  obtain ⟨H,P,st,lt⟩ := advance start deg mx ev ih bad ker ax ay xy
    ((degree_eq_ncard G x).symm.trans dx) ((degree_eq_ncard G y).symm.trans dy)
    (fun ⟨_,h⟩ => h) (fun ⟨_,h⟩ => h)
  obtain ⟨J,dec,Q,t,fit,fail⟩ := terminal_bad deg mx ev ih bad ker _ H P st rfl lt
  let _ := dec
  by_cases has : ∃ u v, Q u v
  · obtain ⟨u,v,p⟩ := has
    by_cases h : ∀ a b, Q a b → a = u ∨ a = v
    · obtain ⟨c,hc,hp⟩ := one n J Q t fit u v p h
      apply fail
      refine ⟨c,hc,fun r s q i => ?_⟩
      have uniq := t.2.2.2.2.1
      rcases h r s q with rfl|rfl
      · rw [uniq _ _ _ q p]; exact hp i
      · rw [uniq _ _ _ q (t.2.2.2.1 _ _ p).1]; exact (hp i).symm
    push Not at h
    obtain ⟨r,s,q,ru,rv⟩ := h
    exact fail (many n J Q t fit ⟨u,v,r,s,p,q,ru,rv⟩)
  exact fail (fit.imp (fun _ h => ⟨h,fun u v q => (has ⟨u,v,q⟩).elim⟩))

theorem main : H1 → H2 → OMA.R_arxiv_2007_06066_R1.H2 := by
  intro one many n G _ deg mx _ _
  exact complete (fun k J _ => all_even one many _ k J rfl) n G deg mx
end OMA.R_arxiv_2007_06066_R1_H2_R4
