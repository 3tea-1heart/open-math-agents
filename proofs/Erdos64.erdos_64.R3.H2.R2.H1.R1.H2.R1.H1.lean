import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
A quadrilateral directly supplies a cycle of length four. For the
remaining case, we adapt the eight-cycle argument from my PR #389218
on the other reduction of Erdős 64. The size and degree conditions
suffice, so this also covers graphs with the stated vertex-cut property.

Write x,y,z for the neighbours just outside a triangle. Without a
square these are distinct and independent. A four-edge path between
two of them outside the triangle would close to an eight-cycle.

If there is no such path, each of x,y,z has a private neighbour.
With at most four vertices left, all three other neighbours then
coincide. The private neighbours must form a triangle, which gives
the missing path.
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

private theorem exhaust (deg : ∀ v, G.degree v = 3) {a b c d x : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (ax : G.Adj a x) :
    x = b ∨ x = c ∨ x = d := by
  apply full (S := G.neighborFinset a) _ _ _ _ bc bd cd
  all_goals simp [deg, ab, ac, ad, ax]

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

private theorem third (deg : ∀ v, G.degree v = 3) {a b c : V} (ab : G.Adj a b)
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

private theorem finish [DecidableEq V] (deg : ∀ v, G.degree v = 3)
    (sq : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (A T D : Finset V) (size : D.card ≤ 4)
    (notA : ∀ i ∈ T ∪ D, i ∉ A) (dis : ∀ x ∈ T, x ∉ D)
    (closed : ∀ i ∈ D, ∀ j, G.Adj i j → j ∈ T ∪ D)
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
    clear sq arms link closed notA dis deg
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
  have eq : ({u,v,w,t} : Finset V) = D := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp at hi
      grind
    · simpa [uv,uw,ut,vw,vt₀,wt₀] using size
  have yt' : t' = t := by
    have n1 : u ≠ t' := by rintro rfl; exact xy.symm (pu.2 _ hy yt)
    have n2 : w ≠ t' := by rintro rfl; exact yz (pw.2 _ hy yt)
    rw [← eq] at ht'
    simp at ht'
    grind
  have zt' : t'' = t := by
    have n1 : u ≠ t'' := by rintro rfl; exact xz.symm (pu.2 _ hz zt)
    have n2 : v ≠ t'' := by rintro rfl; exact yz.symm (pv.2 _ hz zt)
    rw [← eq] at ht''
    simp at ht''
    grind
  subst t'
  subst t''
  have idle : ¬ G.Adj v t := by
    intro e
    have alt := exhaust deg xt.symm yt.symm zt.symm xy xz yz e.symm
    have nx := dis x hx
    have ny := dis y hy
    have nz := dis z hz
    grind
  have rest (j : V) (hj : G.Adj v j) (ne : j ≠ y) : j = u ∨ j = w := by
    rcases mem_union.mp (closed v hv j hj) with a | a
    · exact (ne (pv.2 _ a hj.symm)).elim
    rw [← eq] at a
    simp at a
    have := hj.ne
    grind
  obtain ⟨i,j,vi,vj,iy,jy,ij⟩ := two deg pv.1.symm
  have vu : G.Adj v u := by have := rest i vi iy; have := rest j vj jy; grind
  have vwt : G.Adj v w := by have := rest i vi iy; have := rest j vj jy; grind
  exact ban x hx z hz xz u hu v (mem_union_right _ hv) w hw pu.1 vu.symm vwt pw.1.symm
    uw (by have := dis x hx; grind) (by have := dis z hz; grind)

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
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1_H2_R1.H1 := by
  intro V G _ _ n _ deg _ tri _
  classical
  change Goal G
  by_cases h : Goal G
  · exact h
  have sq := squareOrGoal G h
  obtain ⟨a,b,c,ab,bc,ca⟩ := tri
  obtain ⟨x,ax,xb,xc⟩ := third deg ab ca.symm
  obtain ⟨y,by',yc,ya⟩ := third deg bc ab.symm
  obtain ⟨z,cz,za,zb⟩ := third deg ca bc.symm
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
  have ha (s : V) := exhaust (x := s) deg ab ca.symm ax nbc xb.symm xc.symm
  have hb (s : V) := exhaust (x := s) deg bc ab.symm by' nca yc.symm ya.symm
  have hc (s : V) := exhaust (x := s) deg ca bc.symm cz nab za.symm zb.symm
  have size : D.card ≤ 4 := by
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
  have closed (i : V) (hi : i ∈ D) (j : V) (e : G.Adj i j) : j ∈ T ∪ D := by
    have notin : j ∉ A := by
      clear sq apart dis deg
      have rev := e.symm
      simp [A,T,D] at hi
      simp only [A, mem_insert, mem_singleton]
      rintro (rfl|rfl|rfl)
      · have := ha i rev
        grind only
      · have := hb i rev
        grind only
      · have := hc i rev
        grind only
    by_cases ht : j ∈ T
    · exact mem_union_left _ ht
    exact mem_union_right _ (by simp [D,notin,ht])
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
      clear sq apart dis deg link closed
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
    obtain ⟨u,v,iu,iv,uj,vj,uv⟩ := two deg ij
    exact ⟨u,rest u iu uj,v,rest v iv vj,iu,iv,uv⟩
  exact finish deg sq A T D size apart dis closed link arms
    (by simp [T]) (by simp [T]) (by simp [T]) xy xz yz
