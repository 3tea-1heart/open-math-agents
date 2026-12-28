import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
With one degree-two vertex and all other degrees three, an odd
order at most ten forces a vertex outside the first two layers of
the exceptional vertex. Counting again forces a triangle through
it. Its vertices and the three outward neighbours all have degree
three. This local version of the argument from my #389218 needs
only three further vertices and no degree information on them.
The cycle constructors also appeared in my #389258.
-/

open SimpleGraph Finset

namespace TriangleCase

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
private theorem full {S : Finset V} {a b c : V} (n : S.card = 3)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {x : V} (hx : x ∈ S) : x = a ∨ x = b ∨ x = c := by
  classical
  have eq : ({a,b,c} : Finset V) = S :=
    eq_of_subset_of_card_le (by intro y hy; simp at hy; grind) (by simp [ab,ac,bc,n])
  rw [← eq] at hx
  simpa using hx

private theorem exhaust {a b c d x : V} (deg : G.degree a = 3)
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (ax : G.Adj a x) :
    x = b ∨ x = c ∨ x = d := by
  apply full (S := G.neighborFinset a) _ _ _ _ bc bd cd
  all_goals simp [deg, ab, ac, ad, ax]

private theorem two {a b : V} (deg : G.degree a = 3) (ab : G.Adj a b) :
    ∃ u v, G.Adj a u ∧ G.Adj a v ∧ u ≠ b ∧ v ≠ b ∧ u ≠ v := by
  classical
  have hs : ((G.neighborFinset a).erase b).card = 2 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr ab), G.card_neighborFinset_eq_degree, deg]
  obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp hs
  have hu : u ∈ (G.neighborFinset a).erase b := by rw [eq]; simp
  have hv : v ∈ (G.neighborFinset a).erase b := by rw [eq]; simp
  simp at hu hv
  exact ⟨u,v,hu.2,hv.2,hu.1,hv.1,uv⟩

private theorem third {a b c : V} (deg : G.degree a = 3) (ab : G.Adj a b)
    (_ac : G.Adj a c) : ∃ x, G.Adj a x ∧ x ≠ b ∧ x ≠ c := by
  obtain ⟨u,v,hu,hv,ub,vb,uv⟩ := two deg ab
  by_cases e : u = c
  · exact ⟨v,hv,vb,by grind⟩
  exact ⟨u,hu,ub,e⟩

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

private def Link (G : SimpleGraph V) (A : Finset V) (x y : V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c y

private def PrivateAt (G : SimpleGraph V) (T : Finset V) (x u : V) : Prop :=
  G.Adj x u ∧ ∀ y ∈ T, G.Adj y u → y = x

omit [Fintype V] in
private theorem privateNeighbour [DecidableEq V] (T D : Finset V)
    (sq : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (ban : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ i ∈ D, ∀ j ∈ T ∪ D, ∀ k ∈ D,
       G.Adj x i → G.Adj i j → G.Adj j k → G.Adj k y → i ≠ k → j ≠ x → j ≠ y → False)
    {x : V} (hx : x ∈ T)
    (arms : ∃ u ∈ D, ∃ v ∈ D, G.Adj x u ∧ G.Adj x v ∧ u ≠ v) :
    ∃ u ∈ D, ∃ v ∈ D, PrivateAt G T x u ∧ G.Adj x v ∧ u ≠ v := by
  obtain ⟨u,hu,v,hv,xu,xv,uv⟩ := arms
  by_cases h : ∀ y ∈ T, G.Adj y u → y = x
  · exact ⟨u,hu,v,hv,⟨xu,h⟩,xv,uv⟩
  push Not at h
  obtain ⟨y,hy,yu,yx⟩ := h
  refine ⟨v,hv,u,hu,⟨xv,?_⟩,xu,uv.symm⟩
  intro z hz zv
  by_contra zx
  have yz : y ≠ z := by
    rintro rfl
    exact uv ((sq x u y v xu yu.symm zv xv.symm).resolve_left yx.symm)
  exact ban y hy z hz yz u hu x (mem_union_left _ hx) v hv
    yu xu.symm xv zv.symm uv yx.symm (Ne.symm zx)

set_option maxHeartbeats 480000 in
omit [Fintype V] in
private theorem finish [DecidableEq V]
    (sq : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (A T D : Finset V) (size : D.card ≤ 3)
    (notA : ∀ i ∈ T ∪ D, i ∉ A) (dis : ∀ x ∈ T, x ∉ D)
    (link : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Link G A x y)
    (arms : ∀ x ∈ T, ∃ u ∈ D, ∃ v ∈ D, G.Adj x u ∧ G.Adj x v ∧ u ≠ v)
    {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Goal G := by
  by_contra h
  have ban : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ i ∈ D, ∀ j ∈ T ∪ D, ∀ k ∈ D,
       G.Adj x i → G.Adj i j → G.Adj j k → G.Adj k y → i ≠ k → j ≠ x → j ≠ y → False := by
    intro r hr s hs rs i hi j hj k hk ri ij jk ks ik jr js
    obtain ⟨a,ha,b,hb,c,hc,ab,bc,ac,sa,ab',bc',cr⟩ := link s hs r hr rs.symm
    have rn := notA r (mem_union_left _ hr)
    have sn := notA s (mem_union_left _ hs)
    have jn := notA j hj
    have it := notA i (mem_union_right _ hi)
    have kn := notA k (mem_union_right _ hk)
    have rd := dis r hr
    have sd := dis s hs
    have ine := ij.ne
    have jne := jk.ne
    apply h
    apply eight ri ij jk ks sa ab' bc' cr
    clear sq arms link notA dis
    simp
    grind (splits := 48)
  obtain ⟨u,hu,t,ht,pu,xt,ut⟩ := privateNeighbour T D sq ban hx (arms x hx)
  obtain ⟨v,hv,t',ht',pv,yt,vt⟩ := privateNeighbour T D sq ban hy (arms y hy)
  obtain ⟨w,hw,t'',ht'',pw,zt,wt⟩ := privateNeighbour T D sq ban hz (arms z hz)
  have uv : u ≠ v := by rintro rfl; exact xy (pv.2 _ hx pu.1)
  have uw : u ≠ w := by rintro rfl; exact xz (pw.2 _ hx pu.1)
  have vw : v ≠ w := by rintro rfl; exact yz (pw.2 _ hy pv.1)
  have vt₀ : v ≠ t := by rintro rfl; exact xy (pv.2 _ hx xt)
  have wt₀ : w ≠ t := by rintro rfl; exact xz (pw.2 _ hx xt)
  have sub : ({u,v,w,t} : Finset V) ⊆ D := by
    intro j hj
    simp at hj
    grind only
  have le := card_le_card sub
  simp [uv,uw,ut,vw,vt₀,wt₀] at le
  omega

end TriangleCase
open TriangleCase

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

set_option maxHeartbeats 600000 in
private theorem localTriangle {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r a b c : V}
    (n : Fintype.card V ≤ 9) (deg : ∀ v, v ≠ r → G.degree v = 3)
    (sq : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (ar : a ≠ r) (br : b ≠ r) (cr : c ≠ r)
    (ra : ¬ G.Adj r a) (rb : ¬ G.Adj r b) (rc : ¬ G.Adj r c) : Goal G := by
  classical
  have da := deg a ar
  have db := deg b br
  have dc := deg c cr
  obtain ⟨x,ax,xb,xc⟩ := third da ab ca.symm
  obtain ⟨y,by',yc,ya⟩ := third db bc ab.symm
  obtain ⟨z,cz,za,zb⟩ := third dc ca bc.symm
  have nab := ab.ne
  have nbc := bc.ne
  have nca := ca.ne
  have nax := ax.ne
  have nby := by'.ne
  have ncz := cz.ne
  have xy : x ≠ y := by
    rintro rfl
    exact xc ((sq x a c b ax.symm ca.symm bc.symm by').resolve_right nab)
  have yz : y ≠ z := by
    rintro rfl
    exact ya ((sq y b a c by'.symm ab.symm ca.symm cz).resolve_right nbc)
  have xz : x ≠ z := by
    rintro rfl
    exact xb ((sq x a b c ax.symm ab bc cz).resolve_right nca.symm)
  have noxy : ¬G.Adj x y := by
    intro e
    exact xb ((sq x a b y ax.symm ab by' e.symm).resolve_right ya.symm)
  have noyz : ¬G.Adj y z := by
    intro e
    exact yc ((sq y b c z by'.symm bc cz e.symm).resolve_right zb.symm)
  have noxz : ¬G.Adj x z := by
    intro e
    exact xc ((sq x a c z ax.symm ca.symm cz e.symm).resolve_right za.symm)
  let A : Finset V := {a,b,c}
  let T : Finset V := {x,y,z}
  let D : Finset V := univ \ (A ∪ T)
  have ha (s : V) := exhaust (x := s) da ab ca.symm ax nbc xb.symm xc.symm
  have hb (s : V) := exhaust (x := s) db bc ab.symm by' nca yc.symm ya.symm
  have hc (s : V) := exhaust (x := s) dc ca bc.symm cz nab za.symm zb.symm
  have size : D.card ≤ 3 := by
    have sz : (A ∪ T).card = 6 := by
      have nd : [a,b,c,x,y,z].Nodup := by simp; grind (splits := 24)
      have eq : A ∪ T = [a,b,c,x,y,z].toFinset := by
        ext i
        simp [A,T]
        tauto
      rw [eq,List.toFinset_card_of_nodup nd]
      rfl
    rw [show D = univ \ (A ∪ T) from rfl, card_sdiff_of_subset (subset_univ _), sz, card_univ]
    omega
  have apart (i : V) (hi : i ∈ T ∪ D) : i ∉ A := by
    simp [D,T,A] at hi ⊢
    grind
  have dis (i : V) (hi : i ∈ T) : i ∉ D := by simp [D,hi]
  have link (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ T) (ij : i ≠ j) :
      Link G A i j := by
    simp [T] at hi hj
    have ma : a ∈ A := by simp [A]
    have mb : b ∈ A := by simp [A]
    have mc : c ∈ A := by simp [A]
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> try contradiction
    · exact ⟨a,ma,c,mc,b,mb,nca.symm,nbc.symm,nab,ax.symm,ca.symm,bc.symm,by'⟩
    · exact ⟨a,ma,b,mb,c,mc,nab,nbc,nca.symm,ax.symm,ab,bc,cz⟩
    · exact ⟨b,mb,c,mc,a,ma,nbc,nca,nab.symm,by'.symm,bc,ca,ax⟩
    · exact ⟨b,mb,a,ma,c,mc,nab.symm,nca.symm,nbc,by'.symm,ab.symm,ca.symm,cz⟩
    · exact ⟨c,mc,b,mb,a,ma,nbc.symm,nab.symm,nca,cz.symm,bc.symm,ab.symm,ax⟩
    · exact ⟨c,mc,a,ma,b,mb,nca,nab,nbc.symm,cz.symm,ca,ab,by'⟩
  have arms (i : V) (hi : i ∈ T) : ∃ u ∈ D, ∃ v ∈ D, G.Adj i u ∧ G.Adj i v ∧ u ≠ v := by
    have one : ∃ j, G.Adj i j ∧ ∀ k, G.Adj i k → k ≠ j → k ∈ D := by
      clear sq apart dis deg link
      simp [T] at hi
      rcases hi with rfl|rfl|rfl
      · refine ⟨a,ax.symm,?_⟩
        intro k e ne
        have rev := e.symm
        have h1 := hb i
        have h2 := hc i
        have h3 := e.ne
        simp [D,A,T]
        clear size ha hb hc
        grind only
      · refine ⟨b,by'.symm,?_⟩
        intro k e ne
        have rev := e.symm
        have h1 := ha i
        have h2 := hc i
        have h3 := e.ne
        simp [D,A,T]
        clear size ha hb hc
        grind only
      · refine ⟨c,cz.symm,?_⟩
        intro k e ne
        have rev := e.symm
        have h1 := ha i
        have h2 := hb i
        have h3 := e.ne
        simp [D,A,T]
        clear size ha hb hc
        grind only
    obtain ⟨j,ij,rest⟩ := one
    have ir : i ≠ r := by
      have xr : x ≠ r := by rintro rfl; exact ra ax.symm
      have yr : y ≠ r := by rintro rfl; exact rb by'.symm
      have zr : z ≠ r := by rintro rfl; exact rc cz.symm
      simp [T] at hi
      grind only
    obtain ⟨u,v,iu,iv,uj,vj,uv⟩ := two (deg i ir) ij
    exact ⟨u,rest u iu uj,v,rest v iv vj,iu,iv,uv⟩
  exact finish sq A T D size apart dis link arms
    (by simp [T]) (by simp [T]) (by simp [T]) xy xz yz

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem layerSize [DecidableEq V] (sq : ∀ a b c d, G.Adj a b →
    G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (x : V) (reg : ∀ t, G.Adj x t → G.degree t = 3) :
    ((G.neighborFinset x).biUnion (fun t => (G.neighborFinset t).erase x)).card =
      G.degree x * 2 := by
  rw [card_biUnion]
  · have val (t : V) (ht : t ∈ G.neighborFinset x) :
        ((G.neighborFinset t).erase x).card = 2 := by
      have e := (G.mem_neighborFinset x t).mp ht
      rw [card_erase_of_mem ((G.mem_neighborFinset t x).mpr e.symm),
        G.card_neighborFinset_eq_degree, reg t e]
    rw [sum_congr rfl val]
    simp
  · intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro y hy hz
    simp at hy hz
    simp only [mem_coe, mem_neighborFinset] at hi hj
    exact hy.1 ((sq y i x j hy.2.symm hi.symm hj hz.2).resolve_right ne)

private theorem far (sq : ∀ a b c d, G.Adj a b →
    G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (x : V) (deg : G.degree x = 3) (reg : ∀ t, G.Adj x t → G.degree t = 3)
    (n : Fintype.card V ≤ 9) :
    8 ≤ Fintype.card V ∧ ∃ i j, G.Adj x i ∧ G.Adj i j ∧ G.Adj j x := by
  classical
  let A := G.neighborFinset x
  let U := A.biUnion (fun i => (G.neighborFinset i).erase x)
  have ca : A.card = 3 := (G.card_neighborFinset_eq_degree x).trans deg
  have cu : U.card = 6 := by rw [show U.card = _ from layerSize sq x reg, deg]
  have notx : x ∉ U := by simp [U]
  have xa : x ∉ A := by simp [A]
  have sub (i : V) (hi : i ∈ U) : ∃ j ∈ A, G.Adj i j := by
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    exact ⟨j,hj,((G.mem_neighborFinset j i).mp (mem_erase.mp hij).2).symm⟩
  constructor
  · have unpaired : ¬ A ⊆ U := by
      intro h
      obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp ca
      have pair (i : V) (hi : i = a ∨ i = b ∨ i = c) :
          G.Adj i a ∨ G.Adj i b ∨ G.Adj i c := by
        obtain ⟨j,hj,ij⟩ := sub i (h (by rw [e]; simpa using hi))
        rw [e] at hj
        simp at hj
        grind only
      have ax : G.Adj a x := ((G.mem_neighborFinset x a).mp (by change a ∈ A; rw [e]; simp)).symm
      have bx : G.Adj b x := ((G.mem_neighborFinset x b).mp (by change b ∈ A; rw [e]; simp)).symm
      have cx : G.Adj c x := ((G.mem_neighborFinset x c).mp (by change c ∈ A; rw [e]; simp)).symm
      have p := pair a (by simp)
      have q := pair b (by simp)
      have r := pair c (by simp)
      have imp (a b c : V) (ax : G.Adj a x) (bx : G.Adj b x) (cx : G.Adj c x)
          (ne : a ≠ c) (u : G.Adj a b) (v : G.Adj c b) : False :=
        (sq a b c x u v.symm cx ax.symm).elim ne bx.ne
      have := imp a b c ax bx cx ac
      have := imp a c b ax cx bx ab
      have := imp b a c bx ax cx bc
      have na := G.loopless.irrefl a
      have nb := G.loopless.irrefl b
      have nc := G.loopless.irrefl c
      grind only [SimpleGraph.adj_comm]
    obtain ⟨i,hi,mi⟩ := not_subset.mp unpaired
    have ix : i ≠ x := by rintro rfl; contradiction
    have size := card_le_univ (insert i (insert x U))
    rw [card_insert_of_notMem (by simp [ix,mi]),card_insert_of_notMem notx,cu] at size
    exact size
  · have size := card_le_univ (insert x (A ∪ U))
    rw [card_insert_of_notMem (by simp [notx,xa])] at size
    have s := card_union_add_card_inter A U
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A ∩ U).card by omega)
    obtain ⟨ia,iu⟩ := mem_inter.mp hi
    obtain ⟨j,ja,ij⟩ := sub i iu
    exact ⟨i,j,(G.mem_neighborFinset x i).mp ia,ij,((G.mem_neighborFinset x j).mp ja).symm⟩

end

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro V G _ _ r size rdeg _ _ _ _ _ deg odd
  classical
  change Goal G
  by_cases h : Goal G
  · exact h
  have sq := squareOrGoal G h
  have n : Fintype.card V ≤ 9 := by obtain ⟨k,hk⟩ := odd; omega
  have reg (i : V) (ri : G.Adj r i) := deg i ri.ne.symm
  have farAt (x : V) (xr : x ≠ r) (miss : ¬ G.Adj r x) :=
    far sq x (deg x xr) (fun t xt => deg t (by rintro rfl; exact miss xt.symm)) n
  let A := insert r (G.neighborFinset r)
  have ca : A.card = 3 := by
    unfold A
    rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, rdeg]
  obtain ⟨p,rp⟩ := (G.degree_pos_iff_exists_adj r).mp (by omega)
  have cp := G.degree_lt_card_verts p
  rw [reg p rp] at cp
  obtain ⟨s,_,hs⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (univ : Finset V).card by rw [card_univ,ca]; exact cp)
  simp [A] at hs
  have lb := (farAt s hs.1 hs.2).1
  let B := (G.neighborFinset r).biUnion (fun i => (G.neighborFinset i).erase r)
  have cb : B.card = 4 := by rw [show B.card = _ from layerSize sq r reg,rdeg]
  have sizeAB := card_union_le A B
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (A ∪ B).card < (univ : Finset V).card by rw [card_univ]; omega)
  rw [mem_union,not_or] at hx
  have ha := hx.1
  simp [A] at ha
  obtain ⟨a,b,xa,ab,bx⟩ := (farAt x ha.1 ha.2).2
  have avoid (i : V) (ix : G.Adj i x) : ¬G.Adj r i := by
    intro ri
    exact hx.2 (mem_biUnion.mpr ⟨i,(G.mem_neighborFinset r i).mpr ri,
      mem_erase.mpr ⟨ha.1,(G.mem_neighborFinset i x).mpr ix⟩⟩)
  exact localTriangle n deg sq xa ab bx ha.1
    (by rintro rfl; exact ha.2 xa.symm) (by rintro rfl; exact ha.2 bx)
    ha.2 (avoid a xa.symm) (avoid b bx)
