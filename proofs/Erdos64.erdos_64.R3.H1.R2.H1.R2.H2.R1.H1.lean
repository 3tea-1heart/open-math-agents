import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Take a triangle and an extra neighbor of each of its vertices. With no
square these six vertices are distinct. Each extra neighbor needs two
neighbors in the at most four remaining vertices. A two-step link between
two extra neighbors and a different link to the third give an octagon.
The last case is when all three share one neighbor.
-/

open SimpleGraph Finset

namespace TriangleBound

variable {V : Type} {G : SimpleGraph V}

private def HasCycle (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

private lemma square (hn : ¬ HasCycle G) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra! h
  apply hn
  refine ⟨2, a, .cons ab (.cons bc (.cons cd (.cons da .nil))), le_rfl, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp [Walk.isPath_def, ab.ne.symm, bc.ne, cd.ne, da.ne, h.1.symm, h.2]

private lemma octagon (hn : ¬ HasCycle G) {a b c d e f g h : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (gh : G.Adj g h) (ha : G.Adj h a)
    (hd : [a, b, c, d, e, f, g, h].Nodup) : False := by
  apply hn
  refine ⟨3, a, .cons ab (.cons bc (.cons cd (.cons de (.cons ef (.cons fg
    (.cons gh (.cons ha .nil))))))), by decide, ?_, rfl⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp [Walk.isPath_def, List.nodup_cons] at hd ⊢
  grind

section
variable [Fintype V] [DecidableRel G.Adj]

private lemma spare (hm : 3 ≤ G.minDegree) (a b c : V) :
    ∃ x, G.Adj a x ∧ x ≠ b ∧ x ≠ c := by
  classical
  by_contra! h
  have ss : G.neighborFinset a ⊆ {b,c} := by
    simp only [subset_iff, mem_neighborFinset, mem_insert, mem_singleton]
    grind
  have h1 := card_le_card ss
  have h2 := hm.trans (G.minDegree_le_degree a)
  rw [card_neighborFinset_eq_degree] at h1
  have := card_insert_le b ({c} : Finset V)
  rw [card_singleton] at this
  omega

end

private lemma touches {X Y Z R : Finset V} (r : R.card ≤ 4)
    (sx : X ⊆ R) (sy : Y ⊆ R) (sz : Z ⊆ R)
    (x : 1 < X.card) (y : 1 < Y.card) (z : 1 < Z.card)
    (uniq : ∀ p ∈ Y, p ∈ Z → ∀ q ∈ Y, q ∈ Z → p = q) :
    ∃ p ∈ X, p ∈ Y ∨ p ∈ Z := by
  classical
  have u : (Y ∩ Z).card ≤ 1 := by
    apply card_le_one.mpr
    simp only [mem_inter]
    exact fun p hp q hq => uniq p hp.1 hp.2 q hq.1 hq.2
  have := card_le_card (union_subset sx (union_subset sy sz))
  have l := card_union_add_card_inter Y Z
  have m := card_union_add_card_inter X (Y ∪ Z)
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (X ∩ (Y ∪ Z)).card by omega)
  exact ⟨p, (mem_inter.mp hp).1, mem_union.mp (mem_inter.mp hp).2⟩

private lemma shared {X Y Z : Finset V}
    (tx : ∃ p ∈ X, p ∈ Y ∨ p ∈ Z)
    (ty : ∃ p ∈ Y, p ∈ Z ∨ p ∈ X)
    (tz : ∃ p ∈ Z, p ∈ X ∨ p ∈ Y)
    (ux : ∀ p ∈ X, p ∈ Y → ∀ q ∈ X, q ∈ Z → p = q)
    (uy : ∀ p ∈ Y, p ∈ Z → ∀ q ∈ Y, q ∈ X → p = q)
    (uz : ∀ p ∈ Z, p ∈ X → ∀ q ∈ Z, q ∈ Y → p = q) :
    ∃ p ∈ X, p ∈ Y ∧ p ∈ Z := by
  grind

private lemma unique {x y : V} (hn : ¬ HasCycle G) (ne : x ≠ y)
    {X Y : Finset V} (ax : ∀ p ∈ X, G.Adj x p) (ay : ∀ p ∈ Y, G.Adj y p) :
    ∀ p ∈ X, p ∈ Y → ∀ q ∈ X, q ∈ Y → p = q := by
  intro p hp kp q hq kq
  exact (square hn (ax p hp) (ay p kp).symm (ay q kq) (ax q hq).symm).resolve_left ne

private lemma link (hn : ¬ HasCycle G) {a b c x y z : V}
    (six : [a,b,c,x,y,z].Nodup)
    (ab : G.Adj a b) (ca : G.Adj c a) (by' : G.Adj b y) (cz : G.Adj c z)
    {X Y Z : Finset V}
    (out : ∀ p ∈ X, p ∉ [a,b,c,x,y,z])
    (ax : ∀ p ∈ X, G.Adj x p) (ay : ∀ p ∈ Y, G.Adj y p) (az : ∀ p ∈ Z, G.Adj z p) :
    ∀ p ∈ X, p ∈ Y → ∀ q ∈ X, q ∈ Z → p = q := by
  intro p hp kp q hq kq
  by_contra h
  apply octagon hn (ax p hp) (ay p kp).symm by'.symm ab.symm ca.symm cz (az q kq) (ax q hq).symm
  have op := out p hp
  have oq := out q hq
  simp at six op oq ⊢
  grind

variable [Fintype V] [DecidableRel G.Adj]

private lemma outside (hn : ¬ HasCycle G) (hm : 3 ≤ G.minDegree)
    {a b c x y z : V} (six : [a,b,c,x,y,z].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (ax : G.Adj a x) (by' : G.Adj b y) (cz : G.Adj c z) :
    ∃ X : Finset V, 1 < X.card ∧ (∀ p ∈ X, G.Adj x p) ∧ (∀ p ∈ X, p ∉ [a,b,c,x,y,z]) := by
  classical
  refine ⟨(G.neighborFinset x).erase a, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem ((G.mem_neighborFinset x a).mpr ax.symm), card_neighborFinset_eq_degree]
    have := hm.trans (G.minDegree_le_degree x)
    omega
  · exact fun p hp => (G.mem_neighborFinset x p).mp (mem_erase.mp hp).2
  intro p hp
  rw [mem_erase, mem_neighborFinset] at hp
  have xp := hp.2
  have px := xp.ne.symm
  have nb : p ≠ b := by
    rintro rfl
    have := square hn xp bc ca ax
    simp at six
    grind
  have nc : p ≠ c := by
    rintro rfl
    have := square hn xp bc.symm ab.symm ax
    simp at six
    grind
  have ny : p ≠ y := by
    rintro rfl
    have := square hn xp by'.symm ab.symm ax
    simp at six
    grind
  have nz : p ≠ z := by
    rintro rfl
    have := square hn xp cz.symm ca ax
    simp at six
    grind
  simp [hp.1, nb, nc, px, ny, nz]

/-- With a common neighbor u there are only three more vertices.
An edge between two of these makes an octagon using u via the third arm. -/
private lemma last (hn : ¬ HasCycle G) (hm : 3 ≤ G.minDegree) (small : Fintype.card V ≤ 10)
    {a b c x y z u v w t : V} (ten : [a,b,c,x,y,z,u,v,w,t].Nodup)
    (ab : G.Adj a b) (ca : G.Adj c a) (ax : G.Adj a x) (by' : G.Adj b y) (cz : G.Adj c z)
    (xu : G.Adj x u) (yu : G.Adj y u) (zu : G.Adj z u)
    (xv : G.Adj x v) (yw : G.Adj y w) (zt : G.Adj z t) : False := by
  classical
  have full : [a,b,c,x,y,z,u,v,w,t].toFinset = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, List.toFinset_card_of_nodup ten]
    exact small
  simp at ten
  have nw : ¬ G.Adj v w := by
    intro vw
    apply octagon hn xv vw yw.symm yu zu.symm cz.symm ca ax
    simp
    grind
  have nt : ¬ G.Adj v t := by
    intro vt
    apply octagon hn xv vt zt.symm zu yu.symm by'.symm ab.symm ax
    simp
    grind
  have only (p) (vp : G.Adj v p) : p = x ∨ p = a ∨ p = u := by
    have hp : p ∈ [a,b,c,x,y,z,u,v,w,t].toFinset := full.symm ▸ mem_univ p
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    have vp' := vp.ne
    have nb : p ≠ b := fun e => by
      have := square hn xv (show G.Adj v b from e ▸ vp) ab.symm ax
      grind
    have nc : p ≠ c := fun e => by
      have := square hn xv (show G.Adj v c from e ▸ vp) ca ax
      grind
    have ny : p ≠ y := fun e => by
      have := square hn xv (show G.Adj v y from e ▸ vp) yu xu.symm
      grind
    have nz : p ≠ z := fun e => by
      have := square hn xv (show G.Adj v z from e ▸ vp) zu xu.symm
      grind
    grind
  obtain ⟨p, hp, px, pu⟩ := spare hm v x u
  obtain ⟨q, hq, qx, qa⟩ := spare hm v x a
  have va : G.Adj v a := ((only p hp).resolve_left px |>.resolve_right pu) ▸ hp
  have vu : G.Adj v u := ((only q hq).resolve_left qx |>.resolve_left qa) ▸ hq
  have := square hn ax xu vu.symm va
  grind

private lemma forced (small : Fintype.card V ≤ 10) (hm : 3 ≤ G.minDegree)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    HasCycle G := by
  classical
  by_contra hn
  obtain ⟨x, ax, xb, xc⟩ := spare hm a b c
  obtain ⟨y, by', yc, ya⟩ := spare hm b c a
  obtain ⟨z, cz, za, zb⟩ := spare hm c a b
  have six : [a,b,c,x,y,z].Nodup := by
    have bf := ab.ne
    have cf := bc.ne
    have af := ca.ne
    have xa := ax.ne
    have yb := by'.ne
    have zc := cz.ne
    have xy : x ≠ y := fun e => by
      have := square hn ax (show G.Adj x b from e.symm ▸ by'.symm) bc ca
      grind
    have yz : y ≠ z := fun e => by
      have := square hn by' (show G.Adj y c from e.symm ▸ cz.symm) ca ab
      grind
    have zx : z ≠ x := fun e => by
      have := square hn cz (show G.Adj z a from e.symm ▸ ax.symm) ab bc
      grind
    simp
    grind
  have sy : [b,c,a,y,z,x].Nodup := by simp at six ⊢; grind
  have sz : [c,a,b,z,x,y].Nodup := by simp at six ⊢; grind
  obtain ⟨X,hX,Xa,Xo⟩ := outside hn hm six ab bc ca ax by' cz
  obtain ⟨Y,hY,Ya,Yo⟩ := outside hn hm sy bc ca ab by' cz ax
  obtain ⟨Z,hZ,Za,Zo⟩ := outside hn hm sz ca ab bc cz ax by'
  let R := [a,b,c,x,y,z].toFinsetᶜ
  have r : R.card ≤ 4 := by
    unfold R
    rw [card_compl, List.toFinset_card_of_nodup six]
    simp only [List.length_cons, List.length_nil]
    omega
  have rx : X ⊆ R := by
    intro p hp
    simpa only [R, mem_compl, List.mem_toFinset] using Xo p hp
  have ry : Y ⊆ R := by
    intro p hp
    have := Yo p hp
    simp [R] at this ⊢
    grind
  have rz : Z ⊆ R := by
    intro p hp
    have := Zo p hp
    simp [R] at this ⊢
    grind
  have xy := unique hn (show x ≠ y by simp at six; grind) Xa Ya
  have yz := unique hn (show y ≠ z by simp at six; grind) Ya Za
  have zx := unique hn (show z ≠ x by simp at six; grind) Za Xa
  obtain ⟨u,ux,uy,uz⟩ := shared
    (touches r rx ry rz hX hY hZ yz)
    (touches r ry rz rx hY hZ hX zx)
    (touches r rz rx ry hZ hX hY xy)
    (link hn six ab ca by' cz Xo Xa Ya Za)
    (link hn sy bc ab cz ax Yo Ya Za Xa)
    (link hn sz ca bc ax by' Zo Za Xa Ya)
  obtain ⟨v,hv,vu⟩ := exists_mem_ne hX u
  obtain ⟨w,hw,wu⟩ := exists_mem_ne hY u
  obtain ⟨t,ht,tu⟩ := exists_mem_ne hZ u
  have vw : v ≠ w := fun e => vu (xy v hv (e.symm ▸ hw) u ux uy)
  have wt : w ≠ t := fun e => wu (yz w hw (e.symm ▸ ht) u uy uz)
  have tv : t ≠ v := fun e => tu (zx t ht (e.symm ▸ hv) u uz ux)
  refine last hn hm small ?_ ab ca ax by' cz (Xa u ux) (Ya u uy) (Za u uz)
    (Xa v hv) (Ya w hw) (Za t ht)
  have ou := Xo u ux
  have ov := Xo v hv
  have ow := Yo w hw
  have ot := Zo t ht
  simp at six ou ov ow ot ⊢
  grind

end TriangleBound

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R2_H2_R1.H1 := by
  intro V G T _ _ small hm _ triangle h _ _ _ _
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨ab,c,ac,bc⟩ := (triangle a b).mp hab
  exact TriangleBound.forced small hm ab bc ac.symm
