import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
In the absence of triangles and squares, a vertex and the first two
layers around it give ten distinct vertices. Thus any nonadjacent
pair has a common neighbour. Moving among the three branches using
this property constructs an eight-cycle.

The short cycle constructors are adapted from my proofs in #389218
and #389258.
-/

open SimpleGraph Finset

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem two (deg : ∀ v, G.degree v = 3) {a b : V} (ab : G.Adj a b) :
    ∃ u v, G.Adj a u ∧ G.Adj a v ∧ u ≠ b ∧ v ≠ b ∧ u ≠ v := by
  classical
  have hs : ((G.neighborFinset a).erase b).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr ab), G.card_neighborFinset_eq_degree, deg]
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp hs
  have hu : u ∈ (G.neighborFinset a).erase b := by rw [eq]; simp
  have hv : v ∈ (G.neighborFinset a).erase b := by rw [eq]; simp
  simp at hu hv
  exact ⟨u,v,hu.2,hv.2,hu.1,hv.1,uv⟩

private def Goal (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

omit [Fintype V] [DecidableRel G.Adj] in
private theorem eight {a b c d e f g h : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (gh : G.Adj g h) (ha : G.Adj h a)
    (nd : [a,b,c,d,e,f,g,h].Nodup) : Goal G := by
  refine ⟨3,a,.cons ab (.cons bc (.cons cd (.cons de (.cons ef
    (.cons fg (.cons gh (.cons ha .nil))))))),by decide,?_,rfl⟩
  simp at nd
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp
  grind

private theorem squareOrGoal {V : Type} (G : SimpleGraph V) (none : ¬ Goal G)
    (a b c d : V) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra! h
  apply none
  refine ⟨2,a,.cons ab (.cons bc (.cons cd (.cons da .nil))),by decide,?_,rfl⟩
  have := ab.ne
  have := bc.ne
  have := cd.ne
  have := da.ne
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp
  grind

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H1_R1.H1 := by
  intro V G _ _ small nonempty deg _ tri _
  classical
  change Goal G
  by_cases yes : Goal G
  · exact yes
  have sq := squareOrGoal G yes
  have noTri {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c)
      (cd : G.Adj c d) : a ≠ d := by
    rintro rfl
    exact tri ⟨a,b,c,ab,bc,cd⟩
  have noSq {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c)
      (cd : G.Adj c d) (de : G.Adj d e) (ac : a ≠ c) (bd : b ≠ d) : a ≠ e := by
    rintro rfl
    exact ac ((sq a b c d ab bc cd de).resolve_right bd)
  have fork (o : V) : ∃ a b c, G.Adj o a ∧ G.Adj o b ∧ G.Adj o c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a,oa⟩ := (G.degree_pos_iff_exists_adj o).mp (by rw [deg]; decide)
    obtain ⟨b,c,ob,oc,ba,ca,bc⟩ := two deg oa
    exact ⟨a,b,c,oa,ob,oc,ba.symm,ca.symm,bc⟩
  have common (o t : V) (ot : o ≠ t) (miss : ¬ G.Adj o t) :
      ∃ s, G.Adj o s ∧ G.Adj s t := by
    obtain ⟨a,b,c,oa,ob,oc,ab,ac,bc⟩ := fork o
    obtain ⟨x,u,ax,au,xo,uo,xu⟩ := two deg oa.symm
    obtain ⟨y,v,bY,bv,yo,vo,yv⟩ := two deg ob.symm
    obtain ⟨z,w,cz,cw,zo,wo,zw⟩ := two deg oc.symm
    let L := [o,a,b,c,x,u,y,v,z,w]
    have nd : L.Nodup := by
      unfold L
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
        List.nodup_nil, and_true]
      exact ⟨⟨oa.ne, ob.ne, oc.ne, xo.symm, uo.symm, yo.symm, vo.symm, zo.symm, wo.symm⟩,
        ⟨ab, ac, ax.ne, au.ne, noTri oa.symm ob bY, noTri oa.symm ob bv, noTri oa.symm oc cz, noTri oa.symm oc cw⟩,
        ⟨bc, noTri ob.symm oa ax, noTri ob.symm oa au, bY.ne, bv.ne, noTri ob.symm oc cz, noTri ob.symm oc cw⟩,
        ⟨noTri oc.symm oa ax, noTri oc.symm oa au, noTri oc.symm ob bY, noTri oc.symm ob bv, cz.ne, cw.ne⟩,
        ⟨xu, noSq ax.symm oa.symm ob bY xo ab, noSq ax.symm oa.symm ob bv xo ab, noSq ax.symm oa.symm oc cz xo ac, noSq ax.symm oa.symm oc cw xo ac⟩,
        ⟨noSq au.symm oa.symm ob bY uo ab, noSq au.symm oa.symm ob bv uo ab, noSq au.symm oa.symm oc cz uo ac, noSq au.symm oa.symm oc cw uo ac⟩,
        ⟨yv, noSq bY.symm ob.symm oc cz yo bc, noSq bY.symm ob.symm oc cw yo bc⟩,
        ⟨noSq bv.symm ob.symm oc cz vo bc, noSq bv.symm ob.symm oc cw vo bc⟩,
        zw⟩
    have cover : L.toFinset = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ, List.toFinset_card_of_nodup nd]
      exact small
    have ht : t ∈ L.toFinset := by rw [cover]; simp
    simp [L] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact ⟨a,oa,ax⟩
    · exact ⟨a,oa,au⟩
    · exact ⟨b,ob,bY⟩
    · exact ⟨b,ob,bv⟩
    · exact ⟨c,oc,cz⟩
    · exact ⟨c,oc,cw⟩
  obtain ⟨o⟩ := nonempty
  obtain ⟨a,b,c,oa,ob,oc,ab,ac,bc⟩ := fork o
  have cross {i j x : V} (oi : G.Adj o i) (oj : G.Adj o j)
      (ij : i ≠ j) (ix : G.Adj i x) (xo : x ≠ o) :
      ∃ y, G.Adj j y ∧ G.Adj x y ∧ y ≠ o := by
    obtain ⟨y,jy,yx⟩ := common j x (noTri oj.symm oi ix)
      (fun e => xo ((sq x i o j ix.symm oi.symm oj e).resolve_right ij))
    exact ⟨y,jy,yx.symm,noTri yx ix.symm oi.symm⟩
  obtain ⟨x,_,ax,_,xo,_,_⟩ := two deg oa.symm
  obtain ⟨y,bY,xy,yo⟩ := cross oa ob ab ax xo
  obtain ⟨z,cz,yz,zo⟩ := cross ob oc bc bY yo
  obtain ⟨u,au,zu,uo⟩ := cross oc oa ac.symm cz zo
  obtain ⟨v,bv,uv,vo⟩ := cross oa ob ab au uo
  have xu := noTri xy yz zu
  have yv := noTri yz zu uv
  apply eight oa ax xy yz zu uv bv.symm ob.symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  exact ⟨⟨oa.ne, xo.symm, yo.symm, zo.symm, uo.symm, vo.symm, ob.ne⟩,
    ⟨ax.ne, noTri oa.symm ob bY, noTri oa.symm oc cz, au.ne, noTri oa.symm ob bv, ab⟩,
    ⟨noSq ax.symm oa.symm ob bY xo ab, noSq ax.symm oa.symm oc cz xo ac, xu, noSq ax.symm oa.symm ob bv xo ab, noTri ax.symm oa.symm ob⟩,
    ⟨noSq bY.symm ob.symm oc cz yo bc, noSq bY.symm ob.symm oa au yo ab.symm, yv, bY.symm.ne⟩,
    ⟨noSq cz.symm oc.symm oa au zo ac.symm, noSq cz.symm oc.symm ob bv zo bc.symm, noTri cz.symm oc.symm ob⟩,
    ⟨noSq au.symm oa.symm ob bv uo ab, noTri au.symm oa.symm ob⟩,
    bv.symm.ne⟩
