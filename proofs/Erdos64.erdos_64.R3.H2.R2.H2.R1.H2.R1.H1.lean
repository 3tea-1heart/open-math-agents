import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
At a vertex of degree at least four, the sets of onward neighbours
are disjoint if there is no square. Counting forces degree four and
two matched pairs of neighbours. Take one further vertex on each
branch. A common neighbour across pairs gives an eight-cycle, and
without one there is too little room for the required degrees.

The four- and eight-cycle constructors adapt my proofs in #389218
and #389258.
-/

open SimpleGraph Finset

namespace HighVertex
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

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

private def NoSq (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

private theorem layers [DecidableEq V] (n : Fintype.card V ≤ 10) (sq : NoSq G)
    {o : V} (large : 4 ≤ G.degree o) (deg : ∀ x, G.Adj o x → 3 ≤ G.degree x) :
    G.degree o = 4 ∧
    ∀ x y, G.Adj o x → G.Adj o y → x ≠ y →
      (∃ z, G.Adj o z ∧ G.Adj x z) ∨ (∃ z, G.Adj o z ∧ G.Adj y z) := by
  let A := G.neighborFinset o
  let L (i : V) := (G.neighborFinset i).erase o
  let U := A.biUnion L
  have mem (x : V) : x ∈ A ↔ G.Adj o x := by simp [A]
  have dis : (A : Set V).PairwiseDisjoint L := by
    intro i hi j hj ij
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    simp only [L, mem_erase, mem_neighborFinset] at ht ht'
    exact ht.1 ((sq t i o j ht.2.symm ((mem i).mp hi).symm ((mem j).mp hj)
      ht'.2).resolve_right ij)
  have lb : 2 * G.degree o ≤ U.card := by
    unfold U
    rw [card_biUnion dis]
    calc
      _ = ∑ _ ∈ A, 2 := by simp [A, mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have e := (mem i).mp hi
        have h := deg i e
        unfold L
        rw [card_erase_of_mem ((G.mem_neighborFinset i o).mpr e.symm),
          G.card_neighborFinset_eq_degree]
        omega
  have no : o ∉ U := by simp [U,L]
  have up := card_le_univ (insert o U)
  rw [card_insert_of_notMem no] at up
  refine ⟨by omega, ?_⟩
  intro x y ox oy xy
  by_contra! h
  have miss (i : V) (hi : ∀ z, G.Adj o z → ¬G.Adj i z) : i ∉ U := by
    intro hmem
    obtain ⟨z,hz,iz⟩ := mem_biUnion.mp hmem
    exact hi z ((mem z).mp hz) (((G.mem_neighborFinset z i).mp (mem_erase.mp iz).2).symm)
  have mx := miss x h.1
  have my := miss y h.2
  have hi := card_le_univ (insert x (insert y (insert o U)))
  rw [card_insert_of_notMem (by simp [xy,ox.ne.symm,mx]),
      card_insert_of_notMem (by simp [oy.ne.symm,my]),card_insert_of_notMem no] at hi
  omega

private theorem paired (n : Fintype.card V ≤ 10) (sq : NoSq G)
    {o : V} (large : 4 ≤ G.degree o) (deg : ∀ x, G.Adj o x → 3 ≤ G.degree x) :
    ∃ a b c d, G.Adj o a ∧ G.Adj o b ∧ G.Adj o c ∧ G.Adj o d ∧
      G.Adj a b ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  classical
  obtain ⟨size,match2⟩ := layers n sq large deg
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,eq⟩ := card_eq_four.mp
    ((G.card_neighborFinset_eq_degree o).trans size)
  have all (t : V) : G.Adj o t ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
    rw [← G.mem_neighborFinset, eq]
    simp
  have edge (i j : V) (oi : G.Adj o i) (oj : G.Adj o j) (ij : i ≠ j) :
      (G.Adj i a ∨ G.Adj i b ∨ G.Adj i c ∨ G.Adj i d) ∨
      (G.Adj j a ∨ G.Adj j b ∨ G.Adj j c ∨ G.Adj j d) := by
    rcases match2 i j oi oj ij with ⟨z,hz,e⟩|⟨z,hz,e⟩
    · left
      rcases (all z).mp hz with rfl|rfl|rfl|rfl <;> simp [e]
    · right
      rcases (all z).mp hz with rfl|rfl|rfl|rfl <;> simp [e]
  have oa := (all a).mpr (by simp)
  have ob := (all b).mpr (by simp)
  have oc := (all c).mpr (by simp)
  have od := (all d).mpr (by simp)
  have force {i j k l : V} (oi : G.Adj o i) (oj : G.Adj o j)
      (ok : G.Adj o k) (ol : G.Adj o l) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (e : G.Adj i j)
      (cover : ∀ t, G.Adj o t → t = i ∨ t = j ∨ t = k ∨ t = l) : G.Adj k l := by
    have unique (s t : V) (os : G.Adj o s) (_ot : G.Adj o t)
        (st : G.Adj s t) (is : i ≠ s) (js : j ≠ s) : t ≠ i ∧ t ≠ j := by
      constructor
      · rintro rfl
        exact js ((sq j t s o e.symm st.symm os.symm oj).resolve_right oi.ne.symm)
      · rintro rfl
        exact is ((sq i t s o e st.symm os.symm oi).resolve_right oj.ne.symm)
    rcases match2 k l ok ol kl with ⟨t,ot,kt⟩|⟨t,ot,lt⟩
    · have := unique k t ok ot kt ik jk
      have nt := kt.ne
      have := cover t ot
      grind only
    · have := unique l t ol ot lt il jl
      have nt := lt.ne
      have := cover t ot
      exact SimpleGraph.Adj.symm (by grind only)
  have choose {i j k l : V} (oi : G.Adj o i) (oj : G.Adj o j)
      (ok : G.Adj o k) (ol : G.Adj o l) (ik : i ≠ k) (il : i ≠ l)
      (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (e : G.Adj i j)
      (cover : ∀ t, G.Adj o t → t = i ∨ t = j ∨ t = k ∨ t = l) :
      ∃ a b c d, G.Adj o a ∧ G.Adj o b ∧ G.Adj o c ∧ G.Adj o d ∧
        G.Adj a b ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d :=
    ⟨i,j,k,l,oi,oj,ok,ol,e,force oi oj ok ol ik il jk jl kl e cover,ik,il,jk,jl⟩
  rcases edge a b oa ob ab with (h|h|h|h)|(h|h|h|h)
  · exact (h.ne rfl).elim
  · exact choose oa ob oc od ac ad bc bd cd h (fun t => (all t).mp)
  · exact choose oa oc ob od ab ad bc.symm cd bd h (by intro t ht; apply (all t).mp at ht; tauto)
  · exact choose oa od ob oc ab ac bd.symm cd.symm bc h (by intro t ht; apply (all t).mp at ht; tauto)
  · exact choose oa ob oc od ac ad bc bd cd h.symm (fun t => (all t).mp)
  · exact (h.ne rfl).elim
  · exact choose ob oc oa od ab.symm bd ac.symm cd ad h (by intro t ht; apply (all t).mp at ht; tauto)
  · exact choose ob od oa oc ab.symm bc ad.symm cd.symm ac h (by intro t ht; apply (all t).mp at ht; tauto)

private theorem outside (sq : NoSq G) {x o : V} (xo : x ≠ o) (deg : 3 ≤ G.degree x) :
    ∃ u v, u ≠ v ∧ G.Adj x u ∧ G.Adj x v ∧ ¬ G.Adj o u ∧ ¬ G.Adj o v := by
  classical
  let f := G.neighborFinset x
  let g := G.neighborFinset o
  have le : (f ∩ g).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro i j hi hj
    simp [f,g] at hi hj
    exact (sq i x j o hi.1.symm hj.1 hj.2.symm hi.2).resolve_right xo
  have ct := card_sdiff_add_card_inter f g
  have sz : 3 ≤ f.card := by simpa [f] using deg
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < (f \ g).card by omega)
  simp [f,g] at hu hv
  exact ⟨u,v,uv,hu.1,hv.1,hu.2,hv.2⟩

private def Rich (G : SimpleGraph V) (D : Finset V) (r : V) : Prop :=
  ∀ x ∈ D, x ≠ r → ∃ i ∈ D, ∃ j ∈ D, i ≠ j ∧ G.Adj x i ∧ G.Adj x j

omit [Fintype V] [DecidableRel G.Adj] in
private theorem fill {D : Finset V} {r x a b : V} (rich : Rich G D r) (hx : x ∈ D)
    (xr : x ≠ r) (opts : ∀ i ∈ D, G.Adj x i → i = a ∨ i = b) :
    G.Adj x a ∧ G.Adj x b := by
  obtain ⟨i,hi,j,hj,ne,xi,xj⟩ := rich x hx xr
  have := opts i hi xi
  have := opts j hj xj
  grind only

omit [Fintype V] [DecidableRel G.Adj] in
private theorem link {D : Finset V} {r u v w z : V} (sq : NoSq G) (size : D.card ≤ 5)
    (rich : Rich G D r) (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D) (hz : z ∈ D)
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z) (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z)
    (nuv : ¬ G.Adj u v) (nwz : ¬ G.Adj w z) (wr : w ≠ r) (zr : z ≠ r) :
    ∃ i j t, (i = u ∨ i = v) ∧ (j = w ∨ j = z) ∧ t ∈ D ∧ G.Adj i t ∧ G.Adj j t := by
  classical
  have extra : ∃ t ∈ D, t ≠ u ∧ t ≠ v ∧ (G.Adj w t ∨ G.Adj z t) := by
    by_contra! no
    have pn (b : V) (h : b = w ∨ b = z) (hb : b ∈ D) (br : b ≠ r) :
        G.Adj b u ∧ G.Adj b v := by
      apply fill rich hb br
      intro i hi bi
      by_contra! ne
      have := no i hi ne.1 ne.2
      grind only
    obtain ⟨wu,wv⟩ := pn w (.inl rfl) hw wr
    obtain ⟨zu,zv⟩ := pn z (.inr rfl) hz zr
    exact uv ((sq u w v z wu.symm wv zv.symm zu).resolve_right wz)
  obtain ⟨t,ht,tu,tv,et⟩ := extra
  by_contra h
  have left (i : V) (hi : i = u ∨ i = v) : ¬ G.Adj i t := by
    intro e
    rcases et with we|ze
    · exact h ⟨i,w,t,hi,.inl rfl,ht,e,we⟩
    · exact h ⟨i,z,t,hi,.inr rfl,ht,e,ze⟩
  have ut := left u (.inl rfl)
  have vt := left v (.inr rfl)
  have tw : t ≠ w := by
    rintro rfl
    exact et.elim (fun e => e.ne rfl) (fun e => nwz e.symm)
  have tz : t ≠ z := by
    rintro rfl
    exact et.elim nwz (fun e => e.ne rfl)
  have small : ({u,v,w,z,t} : Finset V) = D := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp at hi
      grind only
    · simpa [uv,uw,uz,vw,vz,wz,tu.symm,tv.symm,tw.symm,tz.symm] using size
  have forced (i : V) (hi : i = u ∨ i = v ∨ i = t) (ir : i ≠ r) :
      G.Adj i w ∧ G.Adj i z := by
    apply fill rich (show i ∈ D by grind only) ir
    intro j hj ij
    have ji := ij.symm
    have ne := ij.ne
    rw [← small] at hj
    simp at hj
    grind only
  have unique (i j : V) (hi : i = u ∨ i = v ∨ i = t) (hj : j = u ∨ j = v ∨ j = t)
      (ir : i ≠ r) (jr : j ≠ r) : i = j := by
    obtain ⟨iw,iz⟩ := forced i hi ir
    obtain ⟨jw,jz⟩ := forced j hj jr
    exact (sq i w j z iw jw.symm jz iz.symm).resolve_right wz
  have c1 := unique u v (by simp) (by simp)
  have c2 := unique u t (by simp) (by simp)
  have c3 := unique v t (by simp) (by simp)
  by_cases ur : u = r
  · exact tv ((c3 (by grind only) (by grind only)).symm)
  by_cases vr : v = r
  · exact tu ((c2 ur (by grind only)).symm)
  exact uv (c1 ur vr)

private theorem high (n : Fintype.card V ≤ 10) (r : V)
    (low : ∀ i, i ≠ r → 3 ≤ G.degree i)
    {o : V} (large : 4 ≤ G.degree o) (deg : ∀ i, G.Adj o i → 3 ≤ G.degree i) :
    Goal G := by
  classical
  by_contra none
  have sq : NoSq G := squareOrGoal G none
  obtain ⟨a,b,c,d,oa,ob,oc,od,ab,cd,ac,ad,bc,bd⟩ := paired n sq large deg
  let D := univ \ insert o (G.neighborFinset o)
  have ext (i : V) : i ∈ D ↔ i ≠ o ∧ ¬ G.Adj o i := by simp [D]
  have size : D.card ≤ 5 := by
    unfold D
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem (by simp),
      G.card_neighborFinset_eq_degree]
    omega
  have rich : Rich G D r := by
    intro i hi ir
    obtain ⟨ne,miss⟩ := (ext i).mp hi
    obtain ⟨j,k,jk,ij,ik,nj,nk⟩ := outside sq ne (low i ir)
    have jo : j ≠ o := by rintro rfl; exact miss ij.symm
    have ko : k ≠ o := by rintro rfl; exact miss ik.symm
    exact ⟨j,(ext j).mpr ⟨jo,nj⟩,k,(ext k).mpr ⟨ko,nk⟩,jk,ij,ik⟩
  have arm (i : V) (hi : G.Adj o i) : ∃ j ∈ D, G.Adj i j := by
    obtain ⟨j,k,jk,ij,ik,nj,nk⟩ := outside sq hi.ne.symm (deg i hi)
    by_cases jo : j = o
    · exact ⟨k,(ext k).mpr ⟨by grind only,nk⟩,ik⟩
    exact ⟨j,(ext j).mpr ⟨jo,nj⟩,ij⟩
  obtain ⟨u,hu,au⟩ := arm a oa
  obtain ⟨v,hv,bv⟩ := arm b ob
  obtain ⟨w,hw,cw⟩ := arm c oc
  obtain ⟨z,hz,dz⟩ := arm d od
  have diff {i j s t : V} (oi : G.Adj o i) (oj : G.Adj o j) (ij : i ≠ j)
      (si : G.Adj i s) (tj : G.Adj j t) (hs : s ∈ D) : s ≠ t := by
    rintro rfl
    exact ((ext s).mp hs).1 ((sq s i o j si.symm oi.symm oj tj).resolve_right ij)
  have uv := diff oa ob ab.ne au bv hu
  have uw := diff oa oc ac au cw hu
  have uz := diff oa od ad au dz hu
  have vw := diff ob oc bc bv cw hv
  have vz := diff ob od bd bv dz hv
  have wz := diff oc od cd.ne cw dz hw
  have nuv : ¬G.Adj u v := by
    intro e
    have va : v ≠ a := by rintro rfl; exact ((ext v).mp hv).2 oa
    have ub : u ≠ b := by rintro rfl; exact ((ext u).mp hu).2 ob
    exact ub ((sq u a b v au.symm ab bv e.symm).resolve_right va.symm)
  have nwz : ¬G.Adj w z := by
    intro e
    have zc : z ≠ c := by rintro rfl; exact ((ext z).mp hz).2 oc
    have wd : w ≠ d := by rintro rfl; exact ((ext w).mp hw).2 od
    exact wd ((sq w c d z cw.symm cd dz e.symm).resolve_right zc.symm)
  have bridge : ∃ i j t, (i = u ∨ i = v) ∧ (j = w ∨ j = z) ∧
      t ∈ D ∧ G.Adj i t ∧ G.Adj j t := by
    by_cases safe : w ≠ r ∧ z ≠ r
    · exact link sq size rich hu hv hw hz uv uw uz vw vz wz nuv nwz safe.1 safe.2
    obtain ⟨j,i,t,hj,hi,ht,jt,it⟩ :=
      link sq size rich hw hz hu hv wz uw.symm vw.symm uz.symm vz.symm uv nwz nuv
        (by grind only) (by grind only)
    exact ⟨i,j,t,hi,hj,ht,it,jt⟩
  obtain ⟨i,j,t,hi,hj,ht,it,jt⟩ := bridge
  have close {a b c d i j : V} (oa : G.Adj o a) (ob : G.Adj o b)
      (oc : G.Adj o c) (od : G.Adj o d) (ab : G.Adj a b) (cd : G.Adj c d)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
      (ai : G.Adj a i) (cj : G.Adj c j) (it : G.Adj i t) (jt : G.Adj j t)
      (hi : i ∈ D) (hj : j ∈ D) : Goal G := by
    have ij := diff oa oc ac ai cj hi
    obtain ⟨io,no⟩ := (ext i).mp hi
    obtain ⟨jo,nj⟩ := (ext j).mp hj
    obtain ⟨to',nt⟩ := (ext t).mp ht
    have := oa.ne
    have := ob.ne
    have := oc.ne
    have := od.ne
    have := it.ne
    have := jt.ne
    have := ab.ne
    have := cd.ne
    apply eight ob ab.symm ai it jt.symm cj.symm cd od.symm
    simp
    grind only
  apply none
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact close oa ob oc od ab cd ac ad bc bd au cw it jt hu hw
  · exact close oa ob od oc ab cd.symm ad ac bd bc au dz it jt hu hz
  · exact close ob oa oc od ab.symm cd bc bd ac ad bv cw it jt hv hw
  · exact close ob oa od oc ab.symm cd.symm bd bc ad ac bv dz it jt hv hz

end HighVertex

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro V G _ _ r n _ low _ _ near _ heavy
  obtain ⟨o,_,large⟩ := heavy
  apply HighVertex.high n r low large
  intro i oi
  apply low
  rintro rfl
  have := near o oi.symm
  omega
