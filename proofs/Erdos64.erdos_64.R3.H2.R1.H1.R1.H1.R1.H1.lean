import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Every nonempty graph on at most ten vertices with minimum degree
at least three has a cycle of length four or eight. This stronger
conclusion dispenses with the orbit hypotheses and the alternative
involving a marked edge.

This combines my proofs in #389296 (high degree), #389218 (cubic
with a triangle), #389258 (four-cycle) and #389269 (triangle free).
The cases share the cycle constructors below.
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

open HighVertex

/-! A cubic graph with a triangle. If there is no square, an exterior
path of length four between two branches completes an eight-cycle. -/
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

set_option maxHeartbeats 600000 in
private theorem triangle {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (n : Fintype.card V ≤ 10) (deg : ∀ i, G.degree i = 3)
    (sq : NoSq G) (tri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) : Goal G := by
  classical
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

/-! In the triangle-free cubic case, the two layers around every
vertex fill the graph. Route an eight-cycle through the branches. -/
private theorem cubic {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (small : Fintype.card V ≤ 10) (nonempty : Nonempty V)
    (deg : ∀ i, G.degree i = 3) : Goal G := by
  classical
  by_cases yes : Goal G
  · exact yes
  have sq := squareOrGoal G yes
  by_cases tri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact triangle small deg sq tri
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

private theorem smallGraph {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (n : Fintype.card V ≤ 10) (x : V) (degree : 3 ≤ G.minDegree) :
    Goal G := by
  have low (i : V) : 3 ≤ G.degree i := degree.trans (G.minDegree_le_degree i)
  by_cases big : ∃ i, 4 ≤ G.degree i
  · obtain ⟨o,ho⟩ := big
    exact high n x (fun i _ => low i) ho (fun i _ => low i)
  apply cubic n ⟨x⟩
  intro i
  exact le_antisymm (Nat.le_of_not_gt fun hi => big ⟨i,hi⟩) (low i)

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ a b n _ degree _ _ _
  obtain ⟨k,v,c,hk,cyc,len⟩ := smallGraph (G := G) n a degree
  exact ⟨k,v,c,hk,cyc,.inl len⟩
