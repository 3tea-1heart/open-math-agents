import OMAReductions.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H2_R1

-- Credit: @Deldor14
/-!
The small case of the partitioning problem. The planar result of Li and
Mohar (arXiv:1606.06114, Corollary 1.3) provides context. Here we use
only local degree conditions and the order bound, without a drawing.
-/
namespace TenPartition
open Finset OMA.S_opg_partitioning_planar_digraphs
open scoped Classical
variable {V : Type} {G : Digraph V} {A B S : Finset V}

def Clean (G : Digraph V) (A : Finset V) : Prop :=
  ∀ T ⊆ A, T.Nonempty → (∀ x ∈ T, ∃ y ∈ T, G.Adj x y) → False

lemma Clean.sub (h : Clean G A) (s : B ⊆ A) : Clean G B :=
  fun T ht => h T (ht.trans s)

lemma Clean.acyc (h : Clean G A) (X : Set V) (hs : ∀ x ∈ X, x ∈ A) :
    IsAcyclicOn G X := by
  intro v hv cyc
  let r := fun a b => a ∈ X ∧ b ∈ X ∧ G.Adj a b
  let T := A.filter fun x => Relation.TransGen r x v
  apply h T (filter_subset _ _) ⟨v,mem_filter.mpr ⟨hs v hv,cyc⟩⟩
  intro x hx
  have p : Relation.TransGen r x v := (mem_filter.mp hx).2
  clear hx
  induction p using Relation.TransGen.head_induction_on with
  | single e => exact ⟨v,mem_filter.mpr ⟨hs v hv,cyc⟩,e.2.2⟩
  | @head a b e q _ => exact ⟨b,mem_filter.mpr ⟨hs b e.2.1,q⟩,e.2.2⟩

lemma Clean.join (h : Clean G A) (g : Clean G B)
    (sep : ∀ b ∈ B, ∀ a ∈ A, ¬ G.Adj b a) : Clean G (A ∪ B) := by
  intro T ht ne nxt
  by_cases q : (T ∩ B).Nonempty
  · apply g (T ∩ B) inter_subset_right q
    intro x hx
    obtain ⟨xt,xb⟩ := mem_inter.mp hx
    obtain ⟨y,yt,e⟩ := nxt x xt
    have yb := (mem_union.mp (ht yt)).resolve_left (fun ya => sep x xb y ya e)
    exact ⟨y,mem_inter.mpr ⟨yt,yb⟩,e⟩
  · exact h T (fun x hx => (mem_union.mp (ht hx)).resolve_right
      (fun xb => q ⟨x,mem_inter.mpr ⟨hx,xb⟩⟩)) ne nxt

structure ShortFree (G : Digraph V) : Prop where
  orient : IsOriented G
  tri : ∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)

lemma ShortFree.ne (h : ShortFree G) {x y} (e : G.Adj x y) : x ≠ y := by
  rintro rfl
  exact h.orient _ _ e e

lemma ShortFree.skip (h : ShortFree G) {x y z} (e : G.Adj x y) (f : G.Adj y z) :
    x ≠ z := by
  rintro rfl
  exact h.orient _ _ e f

lemma ShortFree.small (h : ShortFree G) (hc : A.card ≤ 3) : Clean G A := by
  rintro T ht ⟨a,ha⟩ nxt
  obtain ⟨b,hb,ab⟩ := nxt a ha
  obtain ⟨c,hc',bc⟩ := nxt b hb
  obtain ⟨d,hd,cd⟩ := nxt c hc'
  have ad : a ≠ d := by
    rintro rfl
    exact h.tri _ _ _ ⟨ab,bc,cd⟩
  exact (not_lt.mpr hc) (three_lt_card.mpr
    ⟨a,ht ha,b,ht hb,c,ht hc',d,ht hd,h.ne ab,h.skip ab bc,ad,h.ne bc,h.skip bc cd,h.ne cd⟩)

lemma put (h : ShortFree G) (ha : Clean G A) {x : V}
    (free : (∀ y ∈ A, ¬ G.Adj x y) ∨ (∀ y ∈ A, ¬ G.Adj y x)) :
    Clean G (insert x A) := by
  have single : Clean G {x} := h.small (by simp)
  have he : insert x A = {x} ∪ A := by simp
  rw [he]
  rcases free with e | e
  · rw [union_comm]
    exact ha.join single (by simpa using e)
  · exact single.join ha (by simpa using e)

structure Tight (G : Digraph V) (B : Finset V) : Prop where
  small : B.card ≤ 4
  pre : ∀ b ∈ B, ∃ x ∈ B, G.Adj x b
  post : ∀ b ∈ B, ∃ x ∈ B, G.Adj b x

lemma tight (h : ShortFree G) (hc : B.card ≤ 4) (bad : ¬ Clean G B) :
    Tight G B := by
  have ex (b : V) (hb : b ∈ B) :
      (∃ x ∈ B, G.Adj x b) ∧ (∃ x ∈ B, G.Adj b x) := by
    have q : Clean G (B.erase b) := h.small (by rw [card_erase_of_mem hb]; omega)
    have k : ¬ Clean G (insert b (B.erase b)) := by rwa [insert_erase hb]
    constructor
    · by_contra! no
      exact k (put h q (.inr fun x hx => no x (mem_of_mem_erase hx)))
    · by_contra! no
      exact k (put h q (.inl fun x hx => no x (mem_of_mem_erase hx)))
  exact ⟨hc,fun b hb => (ex b hb).1,fun b hb => (ex b hb).2⟩

end TenPartition

namespace TenPartition
open Finset OMA.S_opg_partitioning_planar_digraphs
open scoped Classical
variable {V : Type} {G : Digraph V} {A B S : Finset V}

lemma atMostOne (R : V → V → Prop) (ho : ∀ a b, R a b → ¬ R b a)
    (ht : ∀ a b c, ¬ (R a b ∧ R b c ∧ R c a))
    (hB : B.card ≤ 4) (next : ∀ b ∈ B, ∃ z ∈ B, R b z)
    {b x y : V} (hb : b ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (ex : R x b) (ey : R y b) : x = y := by
  obtain ⟨c,hc,bc⟩ := next b hb
  obtain ⟨d,hd,cd⟩ := next c hc
  have ne {i j} (ij : R i j) : i ≠ j := by
    rintro rfl
    exact ho _ _ ij ij
  have skip {i j k} (ij : R i j) (jk : R j k) : i ≠ k := by
    rintro rfl
    exact ho _ _ ij jk
  have last {i} (ib : R i b) : i ≠ d := by
    rintro rfl
    exact ht _ _ _ ⟨ib,bc,cd⟩
  by_contra xy
  have m : 3 < (B.erase b).card := three_lt_card.mpr
    ⟨x,mem_erase.mpr ⟨ne ex,hx⟩,y,mem_erase.mpr ⟨ne ey,hy⟩,
     c,mem_erase.mpr ⟨(ne bc).symm,hc⟩,d,mem_erase.mpr ⟨(skip bc cd).symm,hd⟩,
     xy,skip ex bc,last ex,skip ey bc,last ey,ne cd⟩
  rw [card_erase_of_mem hb] at m
  omega

lemma Tight.outOne (hB : Tight G B) (h : ShortFree G)
    {b x y : V} (hb : b ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (ex : G.Adj b x) (ey : G.Adj b y) : x = y :=
  atMostOne (fun a b => G.Adj b a) (fun _ _ => h.orient _ _)
    (fun _ _ _ e => h.tri _ _ _ ⟨e.2.2,e.2.1,e.1⟩) hB.small hB.pre hb hx hy ex ey

lemma Tight.inOne (hB : Tight G B) (h : ShortFree G)
    {b x y : V} (hb : b ∈ B) (hx : x ∈ B) (hy : y ∈ B)
    (ex : G.Adj x b) (ey : G.Adj y b) : x = y :=
  atMostOne G.Adj h.orient h.tri hB.small hB.post hb hx hy ex ey

def Bad (G : Digraph V) (S : Finset V) : Prop :=
  ∀ A B : Finset V, S ⊆ A ∪ B → Clean G A → Clean G B → False

lemma Bad.bound (bad : Bad G S) (h : ShortFree G) (ten : S.card ≤ 10)
    (ha : A ⊆ S) (clean : Clean G A) : A.card ≤ 6 := by
  by_contra! lg
  exact bad A (S \ A) (by rw [union_sdiff_of_subset ha]) clean
    (h.small (by rw [card_sdiff_of_subset ha]; omega))

/-- The selected predecessors, centre and successors form three layers. -/
lemma Bad.layers (bad : Bad G S) (h : ShortFree G) (ten : S.card ≤ 10)
    {v : V} (hv : v ∈ S) {I O : Finset V}
    (hi : I ⊆ S) (ho : O ⊆ S)
    (i3 : I.card ≤ 3) (o3 : O.card ≤ 3)
    (ei : ∀ x ∈ I, G.Adj x v) (eo : ∀ x ∈ O, G.Adj v x) :
    ∃ U ⊆ S, Clean G U ∧ U.card = I.card + O.card + 1 ∧ U.card ≤ 6 := by
  have dv : v ∉ I ∪ O := by
    intro m
    rcases mem_union.mp m with a | b
    · exact h.ne (ei v a) rfl
    · exact h.ne (eo v b) rfl
  have dis : Disjoint I O := disjoint_left.mpr fun x a b => h.orient _ _ (ei x a) (eo x b)
  have incl : insert v (I ∪ O) ⊆ S := insert_subset hv (union_subset hi ho)
  have c : Clean G (insert v (I ∪ O)) := by
    rw [← insert_union]
    apply Clean.join (put h (h.small i3) (.inl fun x hx => h.orient _ _ (ei x hx))) (h.small o3)
    intro x hx y hy e
    rcases mem_insert.mp hy with rfl | m
    · exact h.orient _ _ (eo x hx) e
    · exact h.tri _ _ _ ⟨eo x hx,e,ei y m⟩
  exact ⟨_,incl,c,by rw [card_insert_of_notMem dv,card_union_of_disjoint dis],
    bad.bound h ten incl c⟩

lemma Bad.limited (bad : Bad G S) (h : ShortFree G) (ten : S.card ≤ 10)
    {b : V} (hb : b ∈ S) :
    (S.filter fun x => G.Adj x b).card ≤ 2 ∨
    (S.filter fun x => G.Adj b x).card ≤ 2 := by
  by_contra! q
  obtain ⟨I,hi,ci⟩ := exists_subset_card_eq q.1
  obtain ⟨O,ho,co⟩ := exists_subset_card_eq q.2
  obtain ⟨U,_,_,e,le⟩ := bad.layers h ten hb
    (hi.trans (filter_subset _ _)) (ho.trans (filter_subset _ _))
    ci.le co.le (fun _ hx => (mem_filter.mp (hi hx)).2)
    (fun _ hx => (mem_filter.mp (ho hx)).2)
  omega

end TenPartition

namespace TenPartition
open Finset OMA.S_opg_partitioning_planar_digraphs
open scoped Classical
variable {V : Type} {G : Digraph V} {A B S : Finset V}

lemma oneOutside {P : V → Prop} [DecidablePred P]
    (ha : A ⊆ S) (few : (S.filter P).card ≤ 2)
    (existsIn : ∃ a ∈ A, P a) (existsOut : ∃ y ∈ S, y ∉ A ∧ P y) :
    ∃ a ∈ A, P a ∧ ∀ x ∈ A, P x → x = a := by
  obtain ⟨a,ma,pa⟩ := existsIn
  obtain ⟨y,my,ny,py⟩ := existsOut
  refine ⟨a,ma,pa,fun x mx px => ?_⟩
  by_contra ne
  exact (not_lt.mpr few) (two_lt_card.mpr
    ⟨x,mem_filter.mpr ⟨ha mx,px⟩,a,mem_filter.mpr ⟨ha ma,pa⟩,y,
      mem_filter.mpr ⟨my,py⟩,ne,fun e => ny (e ▸ mx),fun e => ny (e ▸ ma)⟩)

def Copies (G : Digraph V) (B : Finset V) (b x : V) : Prop :=
  Tight G (insert x (B.erase b))

lemma Copies.prev {b x y : V} (t : Copies G B b x) (h : ShortFree G)
    (q : Tight G B) (hb : b ∈ B) (hy : y ∈ B) (e : G.Adj y b) :
    G.Adj y x := by
  have ty : y ∈ insert x (B.erase b) :=
    mem_insert_of_mem (mem_erase.mpr ⟨h.ne e,hy⟩)
  obtain ⟨z,hz,g⟩ := Tight.post t y ty
  rcases mem_insert.mp hz with rfl | m
  · exact g
  · exact ((mem_erase.mp m).1 (q.outOne h hy (mem_of_mem_erase m) hb g e)).elim

lemma Copies.next {b x y : V} (t : Copies G B b x) (h : ShortFree G)
    (q : Tight G B) (hb : b ∈ B) (hy : y ∈ B) (e : G.Adj b y) :
    G.Adj x y := by
  have ty : y ∈ insert x (B.erase b) :=
    mem_insert_of_mem (mem_erase.mpr ⟨(h.ne e).symm,hy⟩)
  obtain ⟨z,hz,g⟩ := Tight.pre t y ty
  rcases mem_insert.mp hz with rfl | m
  · exact g
  · exact ((mem_erase.mp m).1 (q.inOne h hy (mem_of_mem_erase m) hb g e)).elim

lemma Bad.swap (bad : Bad G S) (h : ShortFree G) (ten : S.card ≤ 10)
    (ha : A ⊆ S) (ca : Clean G A) (six : A.card = 6)
    (eq : B = S \ A) (q : Tight G B) {b : V} (hb : b ∈ B) :
    ∃ x ∈ A, Copies G B b x ∧
       ((G.Adj x b ∧ ∀ z ∈ A, G.Adj z b → z = x) ∨
        (G.Adj b x ∧ ∀ z ∈ A, G.Adj b z → z = x)) := by
  have dist (z) (hz : z ∈ B) : z ∈ S ∧ z ∉ A := mem_sdiff.mp (eq ▸ hz)
  have bs := (dist b hb).1
  have both : (∃ x ∈ A, G.Adj x b) ∧ (∃ x ∈ A, G.Adj b x) := by
    have extbad : ¬ Clean G (insert b A) := by
      intro c
      have l := bad.bound h ten (insert_subset bs ha) c
      rw [card_insert_of_notMem (dist b hb).2,six] at l
      omega
    constructor
    · by_contra! no
      exact extbad (put h ca (.inr no))
    · by_contra! no
      exact extbad (put h ca (.inl no))
  have sw (x : V) (e : (∀ z ∈ A, G.Adj z b → z = x) ∨
      (∀ z ∈ A, G.Adj b z → z = x)) : Copies G B b x := by
    have clean : Clean G (insert b (A.erase x)) := by
      apply put h (ca.sub (erase_subset _ _))
      rcases e with e | e
      · exact .inr fun z hz g => (mem_erase.mp hz).1 (e z (mem_of_mem_erase hz) g)
      · exact .inl fun z hz g => (mem_erase.mp hz).1 (e z (mem_of_mem_erase hz) g)
    apply tight h
    · have l := card_insert_le x (B.erase b)
      rw [card_erase_of_mem hb] at l
      have := q.small
      omega
    · apply bad (insert b (A.erase x)) _ _ clean
      intro z hz
      by_cases xb : z = b
      · exact mem_union_left _ (mem_insert.mpr (.inl xb))
      by_cases xx : z = x
      · exact mem_union_right _ (mem_insert.mpr (.inl xx))
      by_cases ma : z ∈ A
      · exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨xx,ma⟩))
      · have mb : z ∈ B := by rw [eq]; exact mem_sdiff.mpr ⟨hz,ma⟩
        exact mem_union_right _ (mem_insert_of_mem (mem_erase.mpr ⟨xb,mb⟩))
  rcases bad.limited h ten bs with l | l
  · obtain ⟨y,hy,ey⟩ := q.pre b hb
    obtain ⟨x,hx,e,f⟩ := oneOutside ha l both.1 ⟨y,(dist y hy).1,(dist y hy).2,ey⟩
    exact ⟨x,hx,sw x (.inl f),.inl ⟨e,f⟩⟩
  · obtain ⟨y,hy,ey⟩ := q.post b hb
    obtain ⟨x,hx,e,f⟩ := oneOutside ha l both.2 ⟨y,(dist y hy).1,(dist y hy).2,ey⟩
    exact ⟨x,hx,sw x (.inr f),.inr ⟨e,f⟩⟩

end TenPartition

namespace TenPartition
open Finset OMA.S_opg_partitioning_planar_digraphs
open scoped Classical
variable {V : Type} {G : Digraph V} {A S : Finset V}

/-- Exchange the unique external neighbour of b on its sparse side.
The adjacent vertex on the four-cycle would require the same replacement,
forcing two successors or two predecessors in a four-vertex obstruction. -/
lemma Bad.noSix (bad : Bad G S) (h : ShortFree G) (ten : S.card ≤ 10)
    (ha : A ⊆ S) (ca : Clean G A) (six : A.card = 6) : False := by
  let B := S \ A
  have b4 : B.card ≤ 4 := by
    dsimp [B]
    rw [card_sdiff_of_subset ha,six]
    omega
  have nc : ¬ Clean G B := bad A B (by dsimp [B]; rw [union_sdiff_of_subset ha]) ca
  have q := tight h b4 nc
  have ne : B.Nonempty := by
    by_contra em
    exact nc (h.small (by rw [not_nonempty_iff_eq_empty.mp em]; simp))
  obtain ⟨b,hb⟩ := ne
  obtain ⟨y,hy,yb⟩ := q.pre b hb
  obtain ⟨z,hz,bz⟩ := q.post b hb
  have yz := h.skip yb bz
  obtain ⟨x,_,tx,side⟩ := bad.swap h ten ha ca six rfl q hb
  rcases side with ⟨e,uniq⟩ | ⟨e,uniq⟩
  · obtain ⟨w,hw,tw,_⟩ := bad.swap h ten ha ca six rfl q hy
    have wx := uniq w hw (tw.next h q hy hb yb)
    subst w
    have xx : x ∈ insert x (B.erase y) := mem_insert_self _ _
    have bb : b ∈ insert x (B.erase y) := mem_insert_of_mem (mem_erase.mpr ⟨(h.ne yb).symm,hb⟩)
    have zz : z ∈ insert x (B.erase y) := mem_insert_of_mem (mem_erase.mpr ⟨yz.symm,hz⟩)
    exact h.ne bz (Tight.outOne tw h xx bb zz e (tx.next h q hb hz bz))
  · obtain ⟨w,hw,tw,_⟩ := bad.swap h ten ha ca six rfl q hz
    have wx := uniq w hw (tw.prev h q hz hb bz)
    subst w
    have xx : x ∈ insert x (B.erase z) := mem_insert_self _ _
    have bb : b ∈ insert x (B.erase z) := mem_insert_of_mem (mem_erase.mpr ⟨h.ne bz,hb⟩)
    have yy : y ∈ insert x (B.erase z) := mem_insert_of_mem (mem_erase.mpr ⟨yz,hy⟩)
    exact h.ne yb (Tight.inOne tw h xx yy bb (tx.prev h q hb hy yb) e)

lemma Bad.two (bad : Bad G S) (h : ShortFree G) (ten : S.card ≤ 10)
    {v : V} (hv : v ∈ S)
    (ip : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a v ∧ G.Adj b v)
    (op : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    (S.filter fun x => G.Adj x v).card ≤ 2 ∧
    (S.filter fun x => G.Adj v x).card ≤ 2 := by
  let N := S.filter fun x => G.Adj x v
  let M := S.filter fun x => G.Adj v x
  obtain ⟨a,ha,b,hb,ab,av,bv⟩ := ip
  obtain ⟨c,hc,d,hd,cd,vc,vd⟩ := op
  have ni : 2 ≤ N.card := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ha,av⟩,b,mem_filter.mpr ⟨hb,bv⟩,ab⟩
  have mo : 2 ≤ M.card := one_lt_card.mpr
    ⟨c,mem_filter.mpr ⟨hc,vc⟩,d,mem_filter.mpr ⟨hd,vd⟩,cd⟩
  obtain ⟨I,hi,ci⟩ := exists_subset_card_eq (min_le_left N.card 3)
  obtain ⟨O,ho,co⟩ := exists_subset_card_eq (min_le_left M.card 3)
  have i3 : I.card ≤ 3 := by omega
  have o3 : O.card ≤ 3 := by omega
  obtain ⟨U,hu,cu,e,le⟩ := bad.layers h ten hv
    (hi.trans (filter_subset _ _)) (ho.trans (filter_subset _ _))
    i3 o3 (fun _ hx => (mem_filter.mp (hi hx)).2)
    (fun _ hx => (mem_filter.mp (ho hx)).2)
  change N.card ≤ 2 ∧ M.card ≤ 2
  by_contra! large
  apply bad.noSix h ten hu cu
  omega

lemma limited_two {P : V → Prop} [DecidablePred P]
    (few : (S.filter P).card ≤ 2)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) (pa : P a) (pb : P b) :
    ∀ w ∈ S, P w → w = a ∨ w = b := by
  intro w hw pw
  by_contra! no
  exact (not_lt.mpr few) (two_lt_card.mpr
    ⟨w,mem_filter.mpr ⟨hw,pw⟩,a,mem_filter.mpr ⟨ha,pa⟩,b,mem_filter.mpr ⟨hb,pb⟩,
      no.1,no.2,ab⟩)

lemma of_cover (S : Set V) [Fintype V] (ok : ¬ Bad G S.toFinset) :
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S ∧ c w = i} := by
  unfold Bad at ok
  push Not at ok
  obtain ⟨A,B,cov,ca,cb,_⟩ := ok
  refine ⟨fun x => if x ∈ A then 0 else 1, ?_⟩
  intro i
  fin_cases i
  · apply ca.acyc
    intro x hx
    by_contra no
    have k := hx.2
    simp [no] at k
  · apply cb.acyc
    intro x hx
    refine (mem_union.mp (cov (Set.mem_toFinset.mpr hx.1))).resolve_left ?_
    intro yes
    have k := hx.2
    simp [yes] at k

end TenPartition

open TenPartition Finset OMA.S_opg_partitioning_planar_digraphs in
theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V inst G hn ori _ tri S outs ins config force
  apply of_cover
  intro bad
  have h : ShortFree G := ⟨ori,tri⟩
  have ten := (card_le_univ S.toFinset).trans hn
  have deg (v) (hv : v ∈ S) := bad.two h ten (Set.mem_toFinset.mpr hv)
    (by simpa only [Set.mem_toFinset] using ins v hv)
    (by simpa only [Set.mem_toFinset] using outs v hv)
  obtain ⟨x,hx,y,hy,z,hz,xy,yz,xz⟩ := config
  have out := limited_two (deg x hx).2 (Set.mem_toFinset.mpr hy)
    (Set.mem_toFinset.mpr hz) (h.ne yz) xy xz
  have inn := limited_two (deg z hz).1 (Set.mem_toFinset.mpr hx)
    (Set.mem_toFinset.mpr hy) (h.ne xy) xz yz
  obtain ⟨⟨a,ha,b,hb,ab,az,bz,ya,yb⟩,_⟩ := force x hx y hy z hz xy yz xz
    (fun w hw => out w (Set.mem_toFinset.mpr hw))
    (fun w hw => inn w (Set.mem_toFinset.mpr hw))
  exact (not_lt.mpr (deg y hy).2) (two_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨Set.mem_toFinset.mpr ha,ya⟩,
     b,mem_filter.mpr ⟨Set.mem_toFinset.mpr hb,yb⟩,
     z,mem_filter.mpr ⟨Set.mem_toFinset.mpr hz,yz⟩,ab,az,bz⟩)
