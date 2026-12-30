import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
In a cubic graph of order at most ten with no triangles or squares,
every three-edge path b-o-a-x extends to an eight-cycle.

The two-layer count in my #390219 now holds with equality, giving
a common neighbour for each nonadjacent pair. The extension below
uses the branch crossings from my #389269, this time fixing the
first three edges in advance.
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

private theorem extendThree (small : Fintype.card V ≤ 10)
    (deg : ∀ v, G.degree v = 3)
    (tri : ¬ ∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j))
    (noSquare : ¬ cycleGraph 4 ⊑ G)
    {o a b x : V} (oa : G.Adj o a) (ob : G.Adj o b) (ab : a ≠ b)
    (ax : G.Adj a x) (xo : x ≠ o) :
    ∃ p : G.Walk o o, p.IsCycle ∧ p.length = 8 ∧
      p.support.take 3 = [o,a,x] ∧ p.support[7]? = some b := by
  classical
  have sq (a b c d : V) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
      (da : G.Adj d a) : a = c ∨ b = d := by
    by_contra! h
    apply noSquare
    apply (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr
    refine ⟨a,.cons ab (.cons bc (.cons cd (.cons da .nil))),?_,rfl⟩
    have := ab.ne
    have := bc.ne
    have := cd.ne
    have := da.ne
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    simp
    grind
  have noTri {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c)
      (cd : G.Adj c d) : a ≠ d := by
    rintro rfl
    apply tri
    let f : Fin 3 → V := ![a,b,c]
    have inj : Function.Injective f := by
      have := ab.ne
      have := bc.ne
      have := cd.ne
      intro i j
      fin_cases i <;> fin_cases j <;> simp [f] <;> grind
    refine ⟨⟨f,inj⟩,?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
    · exact ab
    · exact cd.symm
    · exact ab.symm
    · exact bc
    · exact cd
    · exact bc.symm
  have noSq {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c)
      (cd : G.Adj c d) (de : G.Adj d e) (ac : a ≠ c) (bd : b ≠ d) : a ≠ e := by
    rintro rfl
    exact ac ((sq a b c d ab bc cd de).resolve_right bd)
  have common (v t : V) (vt : v ≠ t) (miss : ¬ G.Adj v t) :
      ∃ s, G.Adj v s ∧ G.Adj s t := by
    have independent {i j : V} (vi : G.Adj v i) (vj : G.Adj v j) (ij : G.Adj i j) :
        False := noTri vi ij vj.symm rfl
    let A := G.neighborFinset v
    let L (x : V) := insert x ((G.neighborFinset x).erase v)
    have dis : (A : Set V).PairwiseDisjoint L := by
      intro x hx y hy hxy
      have ox := (G.mem_neighborFinset v x).mp hx
      have oy := (G.mem_neighborFinset v y).mp hy
      apply Finset.disjoint_left.mpr
      intro t ht hu
      simp only [L, mem_insert, mem_erase, mem_neighborFinset] at ht hu
      rcases ht with rfl | ht
      · exact hu.elim hxy fun h => independent oy ox h.2
      rcases hu with rfl | hu
      · exact independent ox oy ht.2
      exact ht.1 ((sq t x v y ht.2.symm ox.symm oy hu.2).resolve_right hxy)
    have count : (A.biUnion L).card = 3 * 3 := by
      rw [card_biUnion dis]
      calc
        _ = ∑ _ ∈ A, 3 := by
          refine sum_congr rfl fun x hx => ?_
          have ox := (G.mem_neighborFinset v x).mp hx
          have pos := ox.degree_pos_right
          unfold L
          rw [card_insert_of_notMem (by simp), card_erase_of_mem
            ((G.mem_neighborFinset x v).mpr ox.symm), G.card_neighborFinset_eq_degree]
          rw [Nat.sub_add_cancel pos, deg]
        _ = 3 * 3 := by simp [A,deg]
    have outside : v ∉ A.biUnion L := by
      intro h
      obtain ⟨x,hx,ho⟩ := mem_biUnion.mp h
      exact ((G.mem_neighborFinset v x).mp hx).ne (by simpa [L] using ho)
    have cover : insert v (A.biUnion L) = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ, card_insert_of_notMem outside, count]
      exact small
    have ht : t ∈ insert v (A.biUnion L) := by rw [cover]; simp
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp ((mem_insert.mp ht).resolve_left vt.symm)
    have vs := (G.mem_neighborFinset v s).mp hs
    exact ⟨s,vs,(G.mem_neighborFinset s t).mp (mem_erase.mp
      ((mem_insert.mp h).resolve_left fun eq => miss (eq.symm ▸ vs))).2⟩
  obtain ⟨c,oc,ac,bc⟩ : ∃ c, G.Adj o c ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨u,v,ou,ov,ua,va,uv⟩ := two deg oa
    by_cases bu : b = u
    · exact ⟨v,ov,va.symm,bu.symm ▸ uv⟩
    · exact ⟨u,ou,ua.symm,bu⟩
  have cross {i j x : V} (oi : G.Adj o i) (oj : G.Adj o j)
      (ij : i ≠ j) (ix : G.Adj i x) (xo : x ≠ o) :
      ∃ y, G.Adj j y ∧ G.Adj x y ∧ y ≠ o := by
    obtain ⟨y,jy,yx⟩ := common j x (noTri oj.symm oi ix)
      (fun e => xo ((sq x i o j ix.symm oi.symm oj e).resolve_right ij))
    exact ⟨y,jy,yx.symm,noTri yx ix.symm oi.symm⟩
  obtain ⟨y,bY,xy,yo⟩ := cross oa ob ab ax xo
  obtain ⟨z,cz,yz,zo⟩ := cross ob oc bc bY yo
  obtain ⟨u,au,zu,uo⟩ := cross oc oa ac.symm cz zo
  obtain ⟨v,bv,uv,vo⟩ := cross oa ob ab au uo
  have xu := noTri xy yz zu
  have yv := noTri yz zu uv
  have nd : [o,a,x,y,z,u,v,b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨oa.ne, xo.symm, yo.symm, zo.symm, uo.symm, vo.symm, ob.ne⟩,
      ⟨ax.ne, noTri oa.symm ob bY, noTri oa.symm oc cz, au.ne, noTri oa.symm ob bv, ab⟩,
      ⟨noSq ax.symm oa.symm ob bY xo ab, noSq ax.symm oa.symm oc cz xo ac, xu, noSq ax.symm oa.symm ob bv xo ab, noTri ax.symm oa.symm ob⟩,
      ⟨noSq bY.symm ob.symm oc cz yo bc, noSq bY.symm ob.symm oa au yo ab.symm, yv, bY.symm.ne⟩,
      ⟨noSq cz.symm oc.symm oa au zo ac.symm, noSq cz.symm oc.symm ob bv zo bc.symm, noTri cz.symm oc.symm ob⟩,
      ⟨noSq au.symm oa.symm ob bv uo ab, noTri au.symm oa.symm ob⟩,
      bv.symm.ne⟩
  refine ⟨.cons oa (.cons ax (.cons xy (.cons yz (.cons zu (.cons uv
    (.cons bv.symm (.cons ob.symm .nil))))))),?_,rfl,rfl,rfl⟩
  simp at nd
  rw [Walk.cons_isCycle_iff, Walk.isPath_def]
  simp
  grind

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro V G _ _ small conn deg _ tri noSquare _ _ _
  obtain ⟨o⟩ := conn.nonempty
  obtain ⟨a,oa⟩ := (G.degree_pos_iff_exists_adj o).mp (by rw [deg]; decide)
  obtain ⟨b,_,ob,_,ba,_,_⟩ := two deg oa
  obtain ⟨x,_,ax,_,xo,_,_⟩ := two deg oa.symm
  obtain ⟨p,hp,len,_,_⟩ := extendThree small deg tri noSquare oa ob ba.symm ax xo
  exact ⟨3,by decide,(cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨o,p,hp,len⟩⟩
