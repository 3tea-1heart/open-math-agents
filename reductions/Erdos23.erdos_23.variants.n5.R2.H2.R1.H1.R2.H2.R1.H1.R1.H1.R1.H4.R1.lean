import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib
-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1.H4.R1
-- Credit: @Digital-ZEL
/-!
# Constraints on every edge of a seven-regular graph on 22 vertices

For an edge xy let A and B be the disjoint open neighborhoods and
D the other eight vertices. A failed cut has at most 59 crossings.
For S contained in D try S with x and y, S with A, and S with B.
The last two choices bound the cut of S inside D by ten, or nine
when the size of S is odd, since all full degrees are odd.

Apply this to the independent neighborhoods in D. With internal
degree d, summing gives sum of d squared plus the number of odd
degrees at most 80. Since d squared plus its parity is at least
6d minus 8, there are at most twelve edges. At equality all the
bounds are tight, each degree is between two and four, and a vertex
of degree two would need two neighbors of total degree ten.
Thus D is cubic. The first cut forces at least five edges.

In the cubic case, every independent triple has six links to each
side. The four vertices left after removing a closed neighborhood
split into two independent pairs. Applying the triple counts to both
pairs proves the 3,2,2 degree split for every vertex of D. On either
side six vertices attach to D by four triples and two pairs. Each
pair has identical neighbors on the opposite side.

The twelve-edge case now has a direct cut. Choose a pair row p
and an element i in its support. The four neighbors of i outside D
form an independent set F. Each vertex of D seen from F is seen
on both sides, since two sets of size two in three slots intersect.
The vertices seen by p occur in both opposite rows, and all other
vertices seen from F use the one remaining row on the first side.
Thus the vertices seen in D are independent. Their number k is at
most three. F, x and the unseen part of D give 63-k crossings.

For a row J at p on side A, test J with A minus p and J with B.
Adding the inequalities bounds the sum of one plus the internal
degree over J by thirteen. At eleven edges this implies that every
row has at most four members and p has at least three neighbors in B.

H1 handles at most ten edges in every D. H2 requires eleven edges
in some D. Both retain the subset and row bounds in each orientation.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1
open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 24000000 in
lemma countInside (G : SimpleGraph (Fin 25)) (W A : Finset (Fin 25)) (sub : A ⊆ W) :
    (∑ i ∈ W \ A, (A.filter (G.Adj i)).card) +
      (∑ i ∈ A, (A.filter (G.Adj i)).card) = ∑ i ∈ A, (W.filter (G.Adj i)).card := by
  rw [sum_sdiff sub]
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 24000000 in
lemma twice (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) :
    ∃ m : ℕ, (∑ i ∈ W, (W.filter (G.Adj i)).card) = 2*m := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a W hn ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+(W.filter (G.Adj a)).card,?_⟩
    have other (i : (Fin 25)) (_ : i ∈ W) : ((insert a W).filter (G.Adj i)).card =
        (W.filter (G.Adj i)).card + if G.Adj a i then 1 else 0 := by
      rw [card_filter,sum_insert hn,← card_filter,G.adj_comm i a,add_comm]
    rw [sum_insert hn,sum_congr (show W = W from rfl) other,sum_add_distrib,hm,← card_filter]
    have e : ((insert a W).filter (G.Adj a)).card = (W.filter (G.Adj a)).card := by
      rw [card_filter,sum_insert hn,← card_filter,if_neg (G.loopless.irrefl a),zero_add]
    rw [e]
    change (W.filter (G.Adj a)).card + (2*m+(W.filter (G.Adj a)).card) = _
    omega


set_option maxHeartbeats 24000000 in
lemma swapDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) :
    (∑ i ∈ A, (B.filter (G.Adj i)).card) = ∑ i ∈ B, (A.filter (G.Adj i)).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 24000000 in
lemma addDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) (dis : Disjoint A B) (i : (Fin 25)) :
    ((A ∪ B).filter (G.Adj i)).card = (A.filter (G.Adj i)).card + (B.filter (G.Adj i)).card := by
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) dis)]

set_option maxHeartbeats 24000000 in
lemma soloInd (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (Z : Finset (Fin 25)) (x : (Fin 25)) :
    ∀ i ∈ Z.filter (G.Adj x), ∀ j ∈ Z.filter (G.Adj x), ¬ G.Adj i j :=
  fun _ hi _ hj ij => tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)

set_option maxHeartbeats 24000000 in
lemma soloSwap (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) (w : (Fin 25) → ℕ) :
    (∑ x ∈ A, ∑ i ∈ B.filter (G.Adj x), w i) = ∑ i ∈ B, (A.filter (G.Adj i)).card * w i := by
  simp only [sum_filter,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x i]

set_option maxHeartbeats 24000000 in
lemma volUnion (G : SimpleGraph (Fin 25)) (A C : Finset (Fin 25)) (dis : Disjoint A C) :
    (∑ i ∈ A ∪ C, ((A ∪ C).filter (G.Adj i)).card) =
    (∑ i ∈ A, (A.filter (G.Adj i)).card)+(∑ i ∈ C, (C.filter (G.Adj i)).card)+2*∑ i ∈ C, (A.filter (G.Adj i)).card := by
  rw [sum_union dis]
  simp_rw [addDN G A C dis,sum_add_distrib,swapDN G A C]
  omega

/- Three tests for all subsets outside the two open neighborhoods of an edge. -/

set_option maxHeartbeats 24000000 in
lemma regularTests (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card=22)
    (tri : G.CliqueFree 3) (reg : ∀ i ∈ W, (W.filter (G.Adj i)).card=7)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34)
    (x y : (Fin 25)) (hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y) :
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    let D := W \ (A ∪ B)
    D.card=8 ∧ ∀ S ⊆ D,
      let v := ∑ i ∈ S, (S.filter (G.Adj i)).card
      7*S.card ≤ 47+v ∧
      7*S.card ≤ 10+v+2*(∑ i ∈ S, (A.filter (G.Adj i)).card) ∧
      7*S.card ≤ 10+v+2*(∑ i ∈ S, (B.filter (G.Adj i)).card) ∧
      (∑ i ∈ S, (D.filter (G.Adj i)).card) ≤ 10+v ∧
      (S.card%2=1 → (∑ i ∈ S, (D.filter (G.Adj i)).card) ≤ 9+v) := by
  intro A B D
  have aw : A ⊆ W := filter_subset _ _
  have bw : B ⊆ W := filter_subset _ _
  have na : A.card=7 := reg x hx
  have nb : B.card=7 := reg y hy
  have dis : Disjoint A B := disjoint_left.mpr fun i ia ib =>
    tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp ia).2,(mem_filter.mp ib).2⟩)
  have uw := union_subset aw bw
  have n : D.card+(A ∪ B).card=W.card := card_sdiff_add_card_eq_card uw
  rw [card_union_of_disjoint dis] at n
  refine ⟨by omega,?_⟩
  intro S sd v
  have sw := sd.trans (show D ⊆ W from sdiff_subset)
  have du : Disjoint (A ∪ B) S := Disjoint.mono_right sd sdiff_disjoint.symm
  have bound (P : Finset (Fin 25)) (pw : P ⊆ W) (ps : Disjoint P S) :
      7*P.card+7*S.card ≤ 59+(∑ i ∈ P, (P.filter (G.Adj i)).card)+v+2*(∑ i ∈ S, (P.filter (G.Adj i)).card) := by
    let X := P ∪ S
    have xw := union_subset pw sw
    have a := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W X xw
    let c := fun i => decide (i ∈ X)
    have b : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0 :=
      lt_of_not_ge fun e => hard ⟨c,e⟩
    change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
      2*(∑ i ∈ W \ X, (X.filter (G.Adj i)).card)=∑ i ∈ W, (W.filter (G.Adj i)).card at a
    have u : (∑ i ∈ W \ X, (X.filter (G.Adj i)).card) + (∑ i ∈ X, (X.filter (G.Adj i)).card) = ∑ i ∈ X, (W.filter (G.Adj i)).card := countInside G W X xw
    rw [sum_congr (show W=W from rfl) reg,sum_const,smul_eq_mul] at a
    rw [sum_congr (show X=X from rfl) (fun i hi => reg i (xw hi)),sum_const,smul_eq_mul] at u
    have t : X.card=P.card+S.card := card_union_of_disjoint ps
    have z : (∑ i ∈ X, (X.filter (G.Adj i)).card)=(∑ i ∈ P, (P.filter (G.Adj i)).card)+v+2*(∑ i ∈ S, (P.filter (G.Adj i)).card) := volUnion G P S ps
    omega
  have pr : ({x,y} : Finset (Fin 25)) ⊆ W := insert_subset hx (singleton_subset_iff.mpr hy)
  have un : ({x,y} : Finset (Fin 25)) ⊆ A ∪ B :=
    insert_subset (mem_union.mpr (.inr (mem_filter.mpr ⟨hx,xy.symm⟩)))
      (singleton_subset_iff.mpr (mem_union.mpr (.inl (mem_filter.mpr ⟨hy,xy⟩))))
  have r := bound _ pr (Disjoint.mono_left un du)
  have quiet (i : (Fin 25)) (hi : i ∈ S) : (({x,y} : Finset (Fin 25)).filter (G.Adj i)).card=0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro j hj ij
    have iw := sw hi
    apply (mem_sdiff.mp (sd hi)).2
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨iw,ij.symm⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨iw,ij.symm⟩))
  have sx : (({x,y} : Finset (Fin 25)).filter (G.Adj x)).card=1 := by simp [card_filter,sum_pair xy.ne,xy]
  have sy : (({x,y} : Finset (Fin 25)).filter (G.Adj y)).card=1 := by simp [card_filter,sum_pair xy.ne,xy.symm]
  rw [sum_congr (show S=S from rfl) quiet,sum_const,smul_eq_mul,card_pair xy.ne,sum_pair xy.ne,sx,sy] at r
  have side (P : Finset (Fin 25)) (pw : P ⊆ W) (ps : Disjoint P S) (pc : P.card=7)
      (free : ∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) :
      7*S.card ≤ 10+v+2*(∑ i ∈ S, (P.filter (G.Adj i)).card) := by
    have z : (∑ i ∈ P, (P.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have t := bound P pw ps
    omega
  have a := side A aw (Disjoint.mono_left subset_union_left du) na (soloInd G tri W x)
  have b := side B bw (Disjoint.mono_left subset_union_right du) nb (soloInd G tri W y)
  have e := sum_congr (show S=S from rfl) fun i hi =>
    show (D.filter (G.Adj i)).card+((A.filter (G.Adj i)).card+(B.filter (G.Adj i)).card)=7 by
      rw [← addDN G A B dis,← addDN G D (A ∪ B) sdiff_disjoint,sdiff_union_of_subset uw]
      exact reg i (sw hi)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at e
  obtain ⟨m,hm⟩ := twice G S
  change v=2*m at hm
  exact ⟨by omega,a,b,by omega,by intro h; omega⟩
/- Odd cuts on eight vertices sharpen the degree moment bound and force equality to be cubic. -/

set_option maxHeartbeats 24000000 in
lemma edgeMoment (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (size : D.card=8) (tri : G.CliqueFree 3)
    (test : ∀ S ⊆ D, (∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) →
      (∑ i ∈ S, (D.filter (G.Adj i)).card)+S.card%2 ≤ 10) :
    (∑ i ∈ D, (D.filter (G.Adj i)).card) ≤ 24 ∧ ((∑ i ∈ D, (D.filter (G.Adj i)).card)=24 → ∀ i ∈ D, (D.filter (G.Adj i)).card=3) := by
  let d := fun i => (D.filter (G.Adj i)).card
  let T (i : (Fin 25)) := ∑ j ∈ D.filter (G.Adj i), d j
  have p (i : (Fin 25)) (_ : i ∈ D) : T i + d i%2 ≤ 10 :=
    test _ (filter_subset _ _) (soloInd G tri D i)
  have h (i : (Fin 25)) (hi : i ∈ D) :
      T i + 6*d i ≤ 18+d i*d i ∧
      (T i + 6*d i = 18+d i*d i → 2 ≤ d i ∧ d i ≤ 4) := by
    have u : d i ≤ 8 := (card_filter_le _ _).trans size.le
    have := p i hi
    interval_cases d i <;> simp_all only [Nat.reduceMul,Nat.reduceMod] <;> omega
  have l := sum_le_sum (s := D) (fun i hi => (h i hi).1)
  have e : (∑ i ∈ D, T i)=∑ i ∈ D, d i*d i := soloSwap G D D d
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,e,size] at l
  change (∑ i ∈ D, d i) ≤ 24 ∧ ((∑ i ∈ D, d i)=24 → ∀ i ∈ D, d i=3)
  refine ⟨by omega,?_⟩
  intro eq
  have exacts (i : (Fin 25)) (hi : i ∈ D) : T i+6*d i=18+d i*d i := by
    have a := sum_le_sum (s := D.erase i) (fun j hj => (h j (mem_erase.mp hj).2).1)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_erase_of_mem hi] at a
    have := sum_erase_add D (fun j => T j) hi
    have := sum_erase_add D (fun j => d j*d j) hi
    have := sum_erase_add D (fun j => d j) hi
    have := (h i hi).1
    omega
  have bounds (i : (Fin 25)) (hi : i ∈ D) := (h i hi).2 (exacts i hi)
  have low (i : (Fin 25)) (hi : i ∈ D) : 3 ≤ d i := by
    have a := sum_le_sum (s := D.filter (G.Adj i)) fun j hj =>
      (bounds j (mem_filter.mp hj).1).2
    rw [sum_const,smul_eq_mul] at a
    change T i ≤ d i*4 at a
    have := bounds i hi
    by_contra! small
    have u := exacts i hi
    rw [show d i=2 by omega] at u
    omega
  intro i hi
  have a := sum_le_sum (s := D.erase i) (fun j hj => low j (mem_erase.mp hj).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hi] at a
  have := sum_erase_add D (fun j => d j) hi
  have := low i hi
  omega
/- In the cubic equality case every vertex has two neighbors on each side. -/

set_option maxHeartbeats 24000000 in
lemma splitFour (G : SimpleGraph (Fin 25)) (E : Finset (Fin 25)) (n : E.card=4) (tri : G.CliqueFree 3)
    (alpha : ∀ P ⊆ E, (∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) → P.card ≤ 2) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, ∃ d ∈ E, a ≠ b ∧ c ≠ d ∧ ¬ G.Adj a b ∧ ¬ G.Adj c d ∧
      ∀ w : (Fin 25) → ℕ, (∑ i ∈ E, w i)=w a+w b+w c+w d := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<E.card by omega)
  have u := card_erase_of_mem ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<(E.erase a).card by omega)
  have v := card_erase_of_mem hb
  obtain ⟨c,d,cd,z⟩ := card_eq_two.mp (show ((E.erase a).erase b).card=2 by omega)
  have c0 : c ∈ (E.erase a).erase b := by rw [z]; simp
  have d0 : d ∈ (E.erase a).erase b := by rw [z]; simp
  obtain ⟨ba,be⟩ := mem_erase.mp hb
  obtain ⟨cb,cu⟩ := mem_erase.mp c0
  obtain ⟨db,du⟩ := mem_erase.mp d0
  obtain ⟨ca,ce⟩ := mem_erase.mp cu
  obtain ⟨da,de⟩ := mem_erase.mp du
  have sum (w : (Fin 25) → ℕ) : (∑ i ∈ E, w i)=w a+w b+w c+w d := by
    have s := sum_erase_add E (fun i => w i) ha
    have t := sum_erase_add (E.erase a) (fun i => w i) hb
    rw [z,sum_pair cd] at t
    omega
  have red (x y z : (Fin 25)) : ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :=
    fun h => tri _ (is3Clique_triple_iff.mpr h)
  have blue (x y z : (Fin 25)) (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E) (xy : x ≠ y)
      (xz : x ≠ z) (yz : y ≠ z) : G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
    by_contra! h
    obtain ⟨p,q,r⟩ := h
    have s : ¬ G.Adj y x := fun e => p e.symm
    have t : ¬ G.Adj z x := fun e => q e.symm
    have u : ¬ G.Adj z y := fun e => r e.symm
    have i := alpha {x,y,z} (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
      (by simp [p,q,r,s,t,u])
    simp [xy,xz,yz] at i
  have alt : (¬ G.Adj a b ∧ ¬ G.Adj c d) ∨ (¬ G.Adj a c ∧ ¬ G.Adj b d) ∨
      (¬ G.Adj a d ∧ ¬ G.Adj b c) := by
    have r1 := red a b c
    have r2 := red a b d
    have r3 := red a c d
    have r4 := red b c d
    have b1 := blue a b c ha be ce ba.symm ca.symm cb.symm
    have b2 := blue a b d ha be de ba.symm da.symm db.symm
    have b3 := blue a c d ha ce de ca.symm da.symm cd
    have b4 := blue b c d be ce de cb.symm db.symm cd
    clear red blue alpha
    grind only
  rcases alt with h|h|h
  · exact ⟨a,ha,b,be,c,ce,d,de,ba.symm,cd,h.1,h.2,sum⟩
  · exact ⟨a,ha,c,ce,b,be,d,de,ca.symm,db.symm,h.1,h.2,fun w => by rw [sum w]; omega⟩
  exact ⟨a,ha,d,de,b,be,c,ce,da.symm,cb.symm,h.1,h.2,fun w => by rw [sum w]; omega⟩

set_option maxHeartbeats 24000000 in
lemma cubicBalance (G : SimpleGraph (Fin 25)) (D : Finset (Fin 25)) (n : D.card=8) (tri : G.CliqueFree 3)
    (alpha : ∀ P ⊆ D, (∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) → P.card ≤ 3)
    (reg : ∀ i ∈ D, (D.filter (G.Adj i)).card=3)
    (a : (Fin 25) → ℕ) (eq : (∑ i ∈ D, a i)=16)
    (sum : ∀ S ⊆ D, S.card=3 → (∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) → (∑ i ∈ S, a i)=6) :
    ∀ x ∈ D, a x=2 := by
  intro x hx
  let U := D.filter (G.Adj x)
  let E := D \ insert x U
  have us : U ⊆ D := filter_subset _ _
  have ins := insert_subset hx us
  have xu : x ∉ U := by simp [U]
  have u : U.card=3 := reg x hx
  have e : E.card=4 := by
    have z : E.card+(insert x U).card=D.card := card_sdiff_add_card_eq_card ins
    rw [card_insert_of_notMem xu] at z
    omega
  have ed : E ⊆ D := sdiff_subset
  have extend (P : Finset (Fin 25)) (pe : P ⊆ E) (ind : ∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj i j) :
      P.card ≤ 2 ∧ (P.card=2 → a x+(∑ i ∈ P, a i)=6) := by
    have px : x ∉ P := fun h => (mem_sdiff.mp (pe h)).2 (mem_insert_self _ _)
    have no (i : (Fin 25)) (hi : i ∈ P) : ¬ G.Adj x i :=
      fun h => (mem_sdiff.mp (pe hi)).2 (mem_insert.mpr (.inr (mem_filter.mpr ⟨ed (pe hi),h⟩)))
    have f : ∀ i ∈ insert x P, ∀ j ∈ insert x P, ¬ G.Adj i j := by
      intro i hi j hj ij
      rcases mem_insert.mp hi with rfl|ia <;> rcases mem_insert.mp hj with rfl|ja
      · exact ij.ne rfl
      · exact no j ja ij
      · exact no i ia ij.symm
      · exact ind i ia j ja ij
    have s := insert_subset hx (pe.trans ed)
    have z := alpha _ s f
    rw [card_insert_of_notMem px] at z
    refine ⟨by omega,fun h => ?_⟩
    rw [← sum_insert px]
    exact sum _ s (by rw [card_insert_of_notMem px,h]) f
  have pair (i : (Fin 25)) (hi : i ∈ E) (j : (Fin 25)) (hj : j ∈ E) (ne : i ≠ j) (no : ¬ G.Adj i j) :
      a x+(a i+a j)=6 := by
    have rev : ¬ G.Adj j i := fun h => no h.symm
    have z := (extend {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [no,rev])).2 (card_pair ne)
    rw [sum_pair ne] at z
    exact z
  obtain ⟨i,hi,j,hj,k,hk,l,hl,ij,kl,p,q,z⟩ := splitFour G E e tri (fun P pe ind => (extend P pe ind).1)
  have := pair i hi j hj ij p
  have := pair k hk l hl kl q
  have b : (∑ i ∈ E, a i)+(∑ i ∈ insert x U, a i)=∑ i ∈ D, a i := sum_sdiff ins
  rw [sum_insert xu,sum U us u (soloInd G tri D x),z] at b
  omega
/- At a regular edge the eight remaining vertices span five to twelve edges, with a rigid upper endpoint. -/

set_option maxHeartbeats 24000000 in
lemma regularWindow (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card=22)
    (tri : G.CliqueFree 3) (reg : ∀ i ∈ W, (W.filter (G.Adj i)).card=7)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34)
    (x y : (Fin 25)) (hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y) :
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    let D := W \ (A ∪ B)
    let r := ∑ i ∈ D, (D.filter (G.Adj i)).card
    D.card=8 ∧ 10 ≤ r ∧ r ≤ 24 ∧
    (∀ S ⊆ D, let v := ∑ i ∈ S, (S.filter (G.Adj i)).card
              7*S.card ≤ 47+v ∧
              7*S.card ≤ 10+v+2*(∑ i ∈ S, (A.filter (G.Adj i)).card) ∧
              7*S.card ≤ 10+v+2*(∑ i ∈ S, (B.filter (G.Adj i)).card) ∧
              (∑ i ∈ S, (D.filter (G.Adj i)).card)+S.card%2 ≤ 10+v) ∧
    (r=24 → ∀ i ∈ D, (D.filter (G.Adj i)).card=3 ∧ (A.filter (G.Adj i)).card=2 ∧ (B.filter (G.Adj i)).card=2) := by
  intro A B D r
  obtain ⟨n,t⟩ := regularTests G W size tri reg hard x y hx hy xy
  change D.card=8 at n
  have test (S : Finset (Fin 25)) (sd : S ⊆ D) :
      let v := ∑ i ∈ S, (S.filter (G.Adj i)).card
      7*S.card ≤ 47+v ∧ 7*S.card ≤ 10+v+2*(∑ i ∈ S, (A.filter (G.Adj i)).card) ∧
      7*S.card ≤ 10+v+2*(∑ i ∈ S, (B.filter (G.Adj i)).card) ∧ (∑ i ∈ S, (D.filter (G.Adj i)).card)+S.card%2 ≤ 10+v := by
    intro v
    obtain ⟨u,s,b,g,o⟩ := t S sd
    refine ⟨u,s,b,?_⟩
    change (∑ i ∈ S, (D.filter (G.Adj i)).card) ≤ 10+v at g
    by_cases c : S.card%2=1
    · have l : (∑ i ∈ S, (D.filter (G.Adj i)).card) ≤ 9+v := o c
      omega
    omega
  have zero (S : Finset (Fin 25)) (ind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) : (∑ i ∈ S, (S.filter (G.Adj i)).card)=0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  have testI (S : Finset (Fin 25)) (sd : S ⊆ D) (ind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) :
      (∑ i ∈ S, (D.filter (G.Adj i)).card)+S.card%2 ≤ 10 := by
    have a := (test S sd).2.2.2
    rw [zero S ind] at a
    exact a
  have bot : 10 ≤ r := by
    have b : 7*D.card ≤ 47+r := (test D (Subset.refl _)).1
    obtain ⟨m,hm⟩ := twice G D
    change r=2*m at hm
    omega
  obtain ⟨ub,sharp⟩ := edgeMoment G D n tri testI
  refine ⟨n,bot,ub,test,?_⟩
  intro full
  have cubic := sharp full
  have aw : A ⊆ W := filter_subset _ _
  have bw : B ⊆ W := filter_subset _ _
  have na : A.card=7 := reg x hx
  have nb : B.card=7 := reg y hy
  have dis : Disjoint A B := disjoint_left.mpr fun i ia ib =>
    tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp ia).2,(mem_filter.mp ib).2⟩)
  have uw := union_subset aw bw
  have part (i : (Fin 25)) (hi : i ∈ W) : (D.filter (G.Adj i)).card+((A.filter (G.Adj i)).card+(B.filter (G.Adj i)).card)=7 := by
    rw [← addDN G A B dis,← addDN G D (A ∪ B) sdiff_disjoint,sdiff_union_of_subset uw]
    exact reg i hi
  have sum (S : Finset (Fin 25)) (sd : S ⊆ D) :
      (∑ i ∈ S, (A.filter (G.Adj i)).card)+(∑ i ∈ S, (B.filter (G.Adj i)).card)=S.card*4 := by
    rw [← sum_add_distrib]
    have a := sum_congr (show S=S from rfl) (fun i hi =>
      show (A.filter (G.Adj i)).card+(B.filter (G.Adj i)).card=4 by
        have := cubic i (sd hi)
        have := part i (mem_sdiff.mp (sd hi)).1
        omega)
    rw [sum_const,smul_eq_mul] at a
    exact a
  have both : (∑ i ∈ D, (A.filter (G.Adj i)).card)=16 := by
    have u := sum_congr (show A=A from rfl) (fun i hi => part i (aw hi))
    have v := sum_congr (show B=B from rfl) (fun i hi => part i (bw hi))
    rw [sum_add_distrib,sum_add_distrib,zero A (soloInd G tri W x),swapDN G A D,sum_const,smul_eq_mul] at u
    rw [sum_add_distrib,sum_add_distrib,zero B (soloInd G tri W y),swapDN G B D,swapDN G B A,sum_const,smul_eq_mul] at v
    have := sum D (Subset.refl _)
    omega
  have alpha (S : Finset (Fin 25)) (sd : S ⊆ D) (ind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) : S.card ≤ 3 := by
    have a := testI S sd ind
    rw [sum_congr (show S=S from rfl) (fun i hi => cubic i (sd hi)),sum_const,smul_eq_mul] at a
    omega
  have pay (S : Finset (Fin 25)) (sd : S ⊆ D) (c : S.card=3) (ind : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) :
      (∑ i ∈ S, (A.filter (G.Adj i)).card)=6 := by
    obtain ⟨_,a,b,_⟩ := test S sd
    rw [zero S ind] at a b
    have := sum S sd
    omega
  intro i hi
  have p : (A.filter (G.Adj i)).card=2 := cubicBalance G D n tri alpha cubic (fun j => (A.filter (G.Adj j)).card) both pay i hi
  have := cubic i hi
  have := part i (mem_sdiff.mp hi).1
  exact ⟨cubic i hi,p,by omega⟩
/- Each side covers the cubic eight-set with two pairs and four triples. -/

set_option maxHeartbeats 24000000 in
lemma regularTiles (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card=22)
    (tri : G.CliqueFree 3) (reg : ∀ i ∈ W, (W.filter (G.Adj i)).card=7)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34)
    (x y : (Fin 25)) (hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y) :
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    let D := W \ (A ∪ B)
    (∑ i ∈ D, (D.filter (G.Adj i)).card)=24 →
    let U := A.erase y
    (∀ j ∈ U, 2 ≤ (D.filter (G.Adj j)).card ∧ (D.filter (G.Adj j)).card ≤ 3) ∧ (U.filter fun j => (D.filter (G.Adj j)).card=2).card=2 ∧
    (∀ j ∈ U, (D.filter (G.Adj j)).card=2 → ∀ i ∈ D.filter (G.Adj j), B.filter (G.Adj i)=B \ B.filter (G.Adj j)) := by
  intro A B D full U
  obtain ⟨n,_,_,test,endpt⟩ := regularWindow G W size tri reg hard x y hx hy xy
  change D.card=8 at n
  have prop : ∀ i ∈ D, (D.filter (G.Adj i)).card=3 ∧ (A.filter (G.Adj i)).card=2 ∧ (B.filter (G.Adj i)).card=2 := endpt full
  have ya : y ∈ A := mem_filter.mpr ⟨hy,xy⟩
  have na : A.card=7 := reg x hx
  have nb : B.card=7 := reg y hy
  have nu : U.card=6 := by unfold U; rw [card_erase_of_mem ya,na]
  have ua : U ⊆ A := erase_subset _ _
  have aw : A ⊆ W := filter_subset _ _
  have bw : B ⊆ W := filter_subset _ _
  have dis : Disjoint A B := disjoint_left.mpr fun i ia ib =>
    tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp ia).2,(mem_filter.mp ib).2⟩)
  have sum : (∑ j ∈ U, (D.filter (G.Adj j)).card)=16 := by
    have e := sum_erase_add A (fun j => (D.filter (G.Adj j)).card) ya
    rw [swapDN G A D,sum_congr (show D=D from rfl) (fun i hi => (prop i hi).2.1),sum_const,smul_eq_mul] at e
    have z : (D.filter (G.Adj y)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi yi =>
      (mem_sdiff.mp hi).2 (mem_union.mpr (.inr (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,yi⟩))))
    unfold U
    omega
  have ub (j : (Fin 25)) (_ : j ∈ U) : (D.filter (G.Adj j)).card ≤ 3 := by
    let S := D.filter (G.Adj j)
    have sd : S ⊆ D := filter_subset _ _
    have z : (∑ i ∈ S, (S.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr (soloInd G tri D j i hi))
    have t : (∑ i ∈ S, (D.filter (G.Adj i)).card)+S.card%2 ≤ 10+∑ i ∈ S, (S.filter (G.Adj i)).card := (test S sd).2.2.2
    rw [z,sum_congr (show S=S from rfl) (fun i hi => (prop i (sd hi)).1),sum_const,smul_eq_mul] at t
    change S.card ≤ 3
    omega
  have sub (j : (Fin 25)) (hj : j ∈ U) (i : (Fin 25)) (hi : i ∈ D.filter (G.Adj j)) :
      B.filter (G.Adj i) ⊆ B \ B.filter (G.Adj j) ∧ (B \ B.filter (G.Adj j)).card=(D.filter (G.Adj j)).card := by
    have t : (D.filter (G.Adj j)).card+((A.filter (G.Adj j)).card+(B.filter (G.Adj j)).card)=7 := by
      rw [← addDN G A B dis,← addDN G D (A ∪ B) sdiff_disjoint,sdiff_union_of_subset (union_subset aw bw)]
      exact reg j (aw (ua hj))
    have e : (A.filter (G.Adj j)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (soloInd G tri W x j (ua hj)))
    have a : (B \ B.filter (G.Adj j)).card+(B.filter (G.Adj j)).card=B.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    refine ⟨?_,by omega⟩
    intro k hk
    exact mem_sdiff.mpr ⟨(mem_filter.mp hk).1,fun h =>
      tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp h).2,(mem_filter.mp hk).2⟩)⟩
  have lb (j : (Fin 25)) (hj : j ∈ U) : 2 ≤ (D.filter (G.Adj j)).card := by
    have e := sum_le_sum (s := U.erase j) fun l hl => ub l (mem_erase.mp hl).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hj] at e
    have a := sum_erase_add U (fun l => (D.filter (G.Adj l)).card) hj
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (D.filter (G.Adj j)).card by omega)
    obtain ⟨b,c⟩ := sub j hj i hi
    have v : (B.filter (G.Adj i)).card ≤ (B \ B.filter (G.Adj j)).card := card_le_card b
    have := (prop i (mem_filter.mp hi).1).2.2
    omega
  refine ⟨fun j hj => ⟨lb j hj,ub j hj⟩,?_,?_⟩
  · have a := sum_congr (show U=U from rfl) fun j hj =>
      show (D.filter (G.Adj j)).card+(if (D.filter (G.Adj j)).card=2 then 1 else 0)=3 by
        have := ub j hj
        have := lb j hj
        split_ifs <;> omega
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul] at a
    omega
  intro j hj two i hi
  obtain ⟨b,c⟩ := sub j hj i hi
  apply eq_of_subset_of_card_le b
  have t : (B.filter (G.Adj i)).card=2 := (prop i (mem_filter.mp hi).1).2.2
  omega


set_option maxHeartbeats 24000000 in
lemma frameStep (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3)
    (A B D : Finset (Fin 25)) (i : (Fin 25)) (di : (B.filter (G.Adj i)).card=2)
    (two : ∀ z ∈ D, (B.filter (G.Adj z)).card=2)
    (cap : ∀ a ∈ A, (B \ B.filter (G.Adj a)).card ≤ 3)
    (a : (Fin 25)) (ha : a ∈ A.filter (G.Adj i)) (z : (Fin 25)) (hz : z ∈ D)
    (az : G.Adj a z) : ∃ b ∈ B.filter (G.Adj i), G.Adj b z := by
  have sub (v : (Fin 25)) (av : G.Adj a v) : B.filter (G.Adj v) ⊆ B \ B.filter (G.Adj a) := by
    intro j hj
    exact mem_sdiff.mpr ⟨(mem_filter.mp hj).1,fun aj =>
      tri _ (is3Clique_triple_iff.mpr ⟨av,(mem_filter.mp aj).2,(mem_filter.mp hj).2⟩)⟩
  by_contra! bad
  have dis : Disjoint (B.filter (G.Adj i)) (B.filter (G.Adj z)) :=
    disjoint_left.mpr fun b bi bz => bad b bi (mem_filter.mp bz).2.symm
  have k := (card_le_card (union_subset (sub i (mem_filter.mp ha).2.symm) (sub z az))).trans
    (cap a (mem_filter.mp ha).1)
  rw [card_union_of_disjoint dis] at k
  change (B.filter (G.Adj i)).card + (B.filter (G.Adj z)).card ≤ 3 at k
  have := two z hz
  omega

set_option maxHeartbeats 24000000 in
lemma frameSet (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (A B D : Finset (Fin 25))
    (twoA : ∀ z ∈ D, (A.filter (G.Adj z)).card=2) (twoB : ∀ z ∈ D, (B.filter (G.Adj z)).card=2)
    (capA : ∀ a ∈ A, (B \ B.filter (G.Adj a)).card ≤ 3)
    (capB : ∀ b ∈ B, (A \ A.filter (G.Adj b)).card ≤ 3)
    (p : (Fin 25)) (hp : p ∈ A) (short : (B \ B.filter (G.Adj p)).card = 2)
    (i : (Fin 25)) (hi : i ∈ D) (pi : G.Adj p i) :
    ∃ U ⊆ D, (∀ z ∈ U, ∀ w ∈ U, ¬ G.Adj z w) ∧
      ∀ j ∈ A.filter (G.Adj i) ∪ B.filter (G.Adj i), ∀ z ∈ D, G.Adj j z → z ∈ U := by
  let X := A.filter (G.Adj i)
  let Y := B.filter (G.Adj i)
  let U := D.filter fun z => ∃ a ∈ X, G.Adj a z
  have px : p ∈ X := mem_filter.mpr ⟨hp,pi.symm⟩
  have back (z : (Fin 25)) (hz : z ∈ U) : ∃ b ∈ Y, G.Adj b z := by
    obtain ⟨zd,a,ax,az⟩ := mem_filter.mp hz
    exact frameStep G tri A B D i (twoB i hi) twoB capA a ax z zd az
  have forced (z : (Fin 25)) (hz : z ∈ U) (pz : G.Adj p z) (b : (Fin 25)) (by' : b ∈ Y) : G.Adj b z := by
    have all (v : (Fin 25)) (hv : v ∈ D) (pv : G.Adj p v) :
        B.filter (G.Adj v) = B \ B.filter (G.Adj p) := by
      refine eq_of_subset_of_card_le ?_ (by rw [short]; exact (twoB v hv).ge)
      intro k hk
      exact mem_sdiff.mpr ⟨(mem_filter.mp hk).1,fun pk =>
        tri _ (is3Clique_triple_iff.mpr ⟨pv,(mem_filter.mp pk).2,(mem_filter.mp hk).2⟩)⟩
    have e : Y = B.filter (G.Adj z) := (all i hi pi).trans (all z (mem_filter.mp hz).1 pz).symm
    exact (mem_filter.mp (show b ∈ B.filter (G.Adj z) from e ▸ by')).2.symm
  have hit (z : (Fin 25)) (hz : z ∈ U) (pz : G.Adj p z) (w : (Fin 25)) (hw : w ∈ U) : ¬ G.Adj z w := by
    obtain ⟨b,by',bw⟩ := back w hw
    exact fun zw => tri _ (is3Clique_triple_iff.mpr ⟨forced z hz pz b by',bw,zw⟩)
  refine ⟨U,filter_subset _ _,?_,?_⟩
  · intro z hz w hw zw
    by_cases pz : G.Adj p z
    · exact hit z hz pz w hw zw
    by_cases pw : G.Adj p w
    · exact hit w hw pw z hz zw.symm
    obtain ⟨a,ax,az⟩ := (mem_filter.mp hz).2
    obtain ⟨b,bx,bw⟩ := (mem_filter.mp hw).2
    have n : (X.erase p).card=1 := by
      rw [card_erase_of_mem px,show X.card=2 from twoA i hi]
    have ap : a ≠ p := fun e => pz (e ▸ az)
    have bp : b ≠ p := fun e => pw (e ▸ bw)
    have ab : a=b := card_le_one.mp n.le a (mem_erase.mpr ⟨ap,ax⟩) b (mem_erase.mpr ⟨bp,bx⟩)
    subst b
    exact tri _ (is3Clique_triple_iff.mpr ⟨az,bw,zw⟩)
  intro j hj z hz jz
  refine mem_filter.mpr ⟨hz,?_⟩
  rcases mem_union.mp hj with ja|jb
  · exact ⟨j,ja,jz⟩
  exact frameStep G tri B A D i (twoA i hi) twoA capB j jb z hz jz


set_option maxHeartbeats 24000000 in
lemma frameCut (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card=22)
    (reg : ∀ i ∈ W, (W.filter (G.Adj i)).card=7)
    (D F U : Finset (Fin 25)) (dw : D ⊆ W) (fw : F ⊆ W)
    (df : Disjoint D F) (nd : D.card=8) (nf : F.card=4)
    (cube : ∀ i ∈ D, (D.filter (G.Adj i)).card=3)
    (free : ∀ i ∈ F, ∀ j ∈ F, ¬ G.Adj i j)
    (ud : U ⊆ D) (nu : U.card ≤ 3) (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (touch : ∀ i ∈ F, ∀ j ∈ D, G.Adj i j → j ∈ U)
    (x : (Fin 25)) (hx : x ∈ W) (xd : x ∉ D) (xf : x ∉ F)
    (miss : ∀ j ∈ D, ¬ G.Adj x j) (tx : (F.filter (G.Adj x)).card=2) :
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34 := by
  let T := D \ U
  have td : T ⊆ D := sdiff_subset
  have nt : T.card+U.card=8 := (card_sdiff_add_card_eq_card ud).trans nd
  have zu : (∑ i ∈ U, (U.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  have q : (∑ i ∈ T, (U.filter (G.Adj i)).card)+(∑ i ∈ U, (U.filter (G.Adj i)).card)=∑ i ∈ U, (D.filter (G.Adj i)).card := countInside G D U ud
  rw [zu,sum_congr (show U=U from rfl) (fun i hi => cube i (ud hi)),sum_const,smul_eq_mul] at q
  have r := volUnion G T U sdiff_disjoint
  have tu : T ∪ U=D := sdiff_union_of_subset ud
  rw [tu,zu,swapDN G U T,sum_congr (show D=D from rfl) cube,sum_const,smul_eq_mul,nd] at r
  let E := T ∪ F
  have tf := Disjoint.mono_left td df
  have ne : E.card=T.card+F.card := card_union_of_disjoint tf
  have ef : (∑ i ∈ F, (F.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
  have zf : (∑ i ∈ F, (T.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj ij => (mem_sdiff.mp hj).2 (touch i hi j (td hj) ij))
  have f := volUnion G T F tf
  rw [ef,zf] at f
  have xe : x ∉ E := fun h => (mem_union.mp h).elim (fun ht => xd (td ht)) xf
  have xt : (T.filter (G.Adj x)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j h => miss j (td h))
  have xx : (({x} : Finset (Fin 25)).filter (G.Adj x)).card=0 := by simp
  have ex : (E.filter (G.Adj x)).card=2 := by rw [addDN G T F tf,xt,tx]
  have dis : Disjoint E {x} := disjoint_singleton_right.mpr xe
  let S := E ∪ {x}
  have ns : S.card=E.card+1 := by rw [show S=E ∪ {x} from rfl,card_union_of_disjoint dis,card_singleton]
  have m := volUnion G E {x} dis
  rw [sum_singleton,sum_singleton,xx,ex] at m
  change (∑ i ∈ E, (E.filter (G.Adj i)).card)=_ at f
  change (∑ i ∈ S, (S.filter (G.Adj i)).card)=_ at m
  have sw : S ⊆ W := union_subset (union_subset (td.trans dw) fw) (singleton_subset_iff.mpr hx)
  let c : (Fin 25) → Bool := fun i => decide (i ∈ S)
  refine ⟨c,?_⟩
  have a := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W S sw
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
    2*(∑ i ∈ W \ S, (S.filter (G.Adj i)).card)=∑ i ∈ W, (W.filter (G.Adj i)).card at a
  have b : (∑ i ∈ W \ S, (S.filter (G.Adj i)).card) + (∑ i ∈ S, (S.filter (G.Adj i)).card)=∑ i ∈ S, (W.filter (G.Adj i)).card := countInside G W S sw
  rw [sum_congr (show W=W from rfl) reg,sum_const,smul_eq_mul,size] at a
  rw [sum_congr (show S=S from rfl) (fun i hi => reg i (sw hi)),sum_const,smul_eq_mul] at b
  omega


set_option maxHeartbeats 24000000 in
lemma frameMargin (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (tri : G.CliqueFree 3)
    (reg : ∀ i ∈ W, (W.filter (G.Adj i)).card=7) (x y : (Fin 25)) (_hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y) :
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    let D := W \ (A ∪ B)
    ∀ a ∈ A, (B \ B.filter (G.Adj a)).card=(D.filter (G.Adj a)).card := by
  intro A B D a ha
  have dis : Disjoint A B := disjoint_left.mpr fun i ia ib =>
    tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp ia).2,(mem_filter.mp ib).2⟩)
  have uw : A ∪ B ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have s : (D.filter (G.Adj a)).card+((A.filter (G.Adj a)).card+(B.filter (G.Adj a)).card)=7 := by
    rw [← addDN G A B dis,← addDN G D (A ∪ B) sdiff_disjoint,sdiff_union_of_subset uw]
    exact reg a (mem_filter.mp ha).1
  have u : (A.filter (G.Adj a)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (soloInd G tri W x a ha))
  have b : B.card=7 := reg y hy
  have t : (B \ B.filter (G.Adj a)).card+(B.filter (G.Adj a)).card=B.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

set_option maxHeartbeats 24000000 in
lemma cubicCut (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card=22)
    (tri : G.CliqueFree 3) (reg : ∀ i ∈ W, (W.filter (G.Adj i)).card=7)
    (x y : (Fin 25)) (hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y) :
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    let D := W \ (A ∪ B)
    (∑ i ∈ D, (D.filter (G.Adj i)).card)=24 →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34 := by
  intro A B D full
  by_contra hard
  obtain ⟨n,_,_,test,endpt⟩ := regularWindow G W size tri reg hard x y hx hy xy
  have prop : ∀ i ∈ D, (D.filter (G.Adj i)).card=3 ∧ (A.filter (G.Adj i)).card=2 ∧ (B.filter (G.Adj i)).card=2 := endpt full
  have aw : A ⊆ W := filter_subset _ _
  have bw : B ⊆ W := filter_subset _ _
  have dw : D ⊆ W := sdiff_subset
  have xb : x ∈ B := mem_filter.mpr ⟨hx,xy.symm⟩
  have ab : Disjoint A B := disjoint_left.mpr fun i ia ib =>
    tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp ia).2,(mem_filter.mp ib).2⟩)
  have alpha (S : Finset (Fin 25)) (sd : S ⊆ D) (f : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j) : S.card ≤ 3 := by
    have e := (test S sd).2.2.2
    have z : (∑ i ∈ S, (S.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr (f i hi))
    change (∑ i ∈ S, (D.filter (G.Adj i)).card)+S.card%2 ≤ 10+∑ i ∈ S, (S.filter (G.Adj i)).card at e
    rw [z,sum_congr (show S=S from rfl) (fun i hi => (prop i (sd hi)).1),sum_const,smul_eq_mul] at e
    omega
  have ub (i : (Fin 25)) : (D.filter (G.Adj i)).card ≤ 3 := alpha _ (filter_subset _ _) (soloInd G tri D i)
  have ma : ∀ a ∈ A, (B \ B.filter (G.Adj a)).card=(D.filter (G.Adj a)).card := frameMargin G W tri reg x y hx hy xy
  have mb : ∀ b ∈ B, (A \ A.filter (G.Adj b)).card=(D.filter (G.Adj b)).card := by
    have r := frameMargin G W tri reg y x hy hx xy.symm
    change ∀ b ∈ B, (A \ A.filter (G.Adj b)).card=((W \ (B ∪ A)).filter (G.Adj b)).card at r
    rw [union_comm B A] at r
    exact r
  obtain ⟨_,pairs,_⟩ := regularTiles G W size tri reg hard x y hx hy xy full
  obtain ⟨p,hp⟩ := card_pos.mp (pairs.symm ▸ (by decide : 0 < 2) : 0 < ((A.erase y).filter fun j => (D.filter (G.Adj j)).card=2).card)
  obtain ⟨pa,pd⟩ := mem_filter.mp hp
  have ap := (mem_erase.mp pa).2
  change (D.filter (G.Adj p)).card=2 at pd
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (D.filter (G.Adj p)).card by omega)
  obtain ⟨id',pi⟩ := mem_filter.mp hi
  have ia := (prop i id').2.1
  have ib := (prop i id').2.2
  let X := A.filter (G.Adj i)
  let Y := B.filter (G.Adj i)
  let F := X ∪ Y
  obtain ⟨U,ud,ind,touch⟩ := frameSet G tri A B D (fun j hj => (prop j hj).2.1)
    (fun j hj => (prop j hj).2.2) (fun a ha => (ma a ha).trans_le (ub a))
    (fun b hb => (mb b hb).trans_le (ub b)) p ap ((ma p ap).trans pd) i id' pi
  have xa : X ⊆ A := filter_subset _ _
  have yb : Y ⊆ B := filter_subset _ _
  have fsub : F ⊆ A ∪ B := union_subset_union xa yb
  have fw := fsub.trans (union_subset aw bw)
  have dF : Disjoint D F := Disjoint.mono_right fsub sdiff_disjoint
  have dxy := Disjoint.mono xa yb ab
  have nf : F.card=4 := by
    rw [show F=X ∪ Y from rfl,card_union_of_disjoint dxy,show X.card=2 from ia,show Y.card=2 from ib]
  have fi : F ⊆ W.filter (G.Adj i) := by
    intro j hj
    exact mem_filter.mpr ⟨fw hj,(mem_union.mp hj).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)⟩
  have miss (j : (Fin 25)) (hj : j ∈ D) : ¬ G.Adj x j := fun e =>
    (mem_sdiff.mp hj).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨dw hj,e⟩)))
  have xd : x ∉ D := fun h => (mem_sdiff.mp h).2 (mem_union.mpr (.inr xb))
  have xf : x ∉ F := fun h => miss i id' (mem_filter.mp (fi h)).2.symm
  have tx : (F.filter (G.Adj x)).card=2 := by
    have a : X.filter (G.Adj x)=X := filter_true_of_mem fun j hj => (mem_filter.mp (xa hj)).2
    have b : Y.filter (G.Adj x)=∅ := filter_eq_empty_iff.mpr fun j hj => soloInd G tri W y x xb j (yb hj)
    unfold F
    rw [filter_union,a,b,union_empty]
    exact ia
  exact hard (frameCut G W size reg D F U dw fw dF n nf (fun j hj => (prop j hj).1)
    (fun j hj k hk => soloInd G tri W i j (fi hj) k (fi hk)) ud (alpha U ud ind) ind touch x hx xd xf miss tx)

set_option maxHeartbeats 24000000 in
lemma regularEleven (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card=22)
    (tri : G.CliqueFree 3) (reg : ∀ i ∈ W, (W.filter (G.Adj i)).card=7)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34)
    (x y : (Fin 25)) (hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y) :
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    let D := W \ (A ∪ B)
    let r := ∑ i ∈ D, (D.filter (G.Adj i)).card
    D.card=8 ∧ 10 ≤ r ∧ r ≤ 22 ∧
    (∀ S ⊆ D, let v := ∑ i ∈ S, (S.filter (G.Adj i)).card
              7*S.card ≤ 47+v ∧
              7*S.card ≤ 10+v+2*(∑ i ∈ S, (A.filter (G.Adj i)).card) ∧
              7*S.card ≤ 10+v+2*(∑ i ∈ S, (B.filter (G.Adj i)).card) ∧
              (∑ i ∈ S, (D.filter (G.Adj i)).card)+S.card%2 ≤ 10+v) := by
  intro A B D r
  obtain ⟨n,a,b,t,_⟩ := regularWindow G W size tri reg hard x y hx hy xy
  refine ⟨n,a,?_,t⟩
  have ne : r ≠ 24 := fun e => hard (cubicCut G W size tri reg x y hx hy xy e)
  obtain ⟨m,hm⟩ := twice G D
  change r=2*m at hm
  change r ≤ 24 at b
  omega

set_option maxHeartbeats 24000000 in
lemma atMostThree (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (T : Finset (Fin 25)) (n : T.card ≤ 3) :
    (∑ i ∈ T, (T.filter (G.Adj i)).card) ≤ 4 := by
  have cap (i : (Fin 25)) (hi : i ∈ T) : (T.filter (G.Adj i)).card ≤ 2 := by
    have sub : T.filter (G.Adj i) ⊆ T.erase i := fun j hj =>
      mem_erase.mpr ⟨(mem_filter.mp hj).2.ne.symm,(mem_filter.mp hj).1⟩
    have b := card_le_card sub
    rw [card_erase_of_mem hi] at b
    exact b.trans (by omega)
  by_cases e : ∃ i ∈ T, ∃ j ∈ T, G.Adj i j
  · obtain ⟨i,hi,j,hj,ij⟩ := e
    have dis : Disjoint (T.filter (G.Adj i)) (T.filter (G.Adj j)) :=
      disjoint_left.mpr fun k ik jk =>
        tri _ (is3Clique_triple_iff.mpr ⟨ij,(mem_filter.mp ik).2,(mem_filter.mp jk).2⟩)
    have u := card_le_card (union_subset (show T.filter (G.Adj i) ⊆ T from filter_subset _ _)
      (show T.filter (G.Adj j) ⊆ T from filter_subset _ _))
    rw [card_union_of_disjoint dis] at u
    change (T.filter (G.Adj i)).card+(T.filter (G.Adj j)).card ≤ T.card at u
    have jm : j ∈ T.erase i := mem_erase.mpr ⟨ij.ne.symm,hj⟩
    have a := sum_erase_add T (fun j => (T.filter (G.Adj j)).card) hi
    have b := sum_erase_add (T.erase i) (fun j => (T.filter (G.Adj j)).card) jm
    have c := sum_le_sum (s := (T.erase i).erase j) fun k hk =>
      cap k (mem_erase.mp (mem_erase.mp hk).2).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem jm,card_erase_of_mem hi] at c
    obtain ⟨m,hm⟩ := twice G T
    change (∑ i ∈ T, (T.filter (G.Adj i)).card)=2*m at hm
    omega
  have z : (∑ i ∈ T, (T.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj ij => e ⟨i,hi,j,hj,ij⟩)
  omega

set_option maxHeartbeats 24000000 in
lemma rowPeak (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card=22)
    (tri : G.CliqueFree 3) (reg : ∀ i ∈ W, (W.filter (G.Adj i)).card=7)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34)
    (x y : (Fin 25)) (hx : x ∈ W) (hy : y ∈ W) (xy : G.Adj x y) :
    let A := W.filter (G.Adj x)
    let B := W.filter (G.Adj y)
    let D := W \ (A ∪ B)
    ∀ p ∈ A, let J := D.filter (G.Adj p)
             J.card + (∑ i ∈ J, (D.filter (G.Adj i)).card) ≤ 13 ∧
               ((∑ i ∈ D, (D.filter (G.Adj i)).card)=22 → J.card ≤ 4 ∧ 3 ≤ (B.filter (G.Adj p)).card) := by
  intro A B D p hp J
  have aw : A ⊆ W := filter_subset _ _
  have bw : B ⊆ W := filter_subset _ _
  have jd : J ⊆ D := filter_subset _ _
  have dw : D ⊆ W := sdiff_subset
  have ab : Disjoint A B := disjoint_left.mpr fun i ia ib =>
    tri _ (is3Clique_triple_iff.mpr ⟨xy,(mem_filter.mp ia).2,(mem_filter.mp ib).2⟩)
  have uw := union_subset aw bw
  have na : A.card=7 := reg x hx
  have nb : B.card=7 := reg y hy
  have part (i : (Fin 25)) (hi : i ∈ W) : (D.filter (G.Adj i)).card+((A.filter (G.Adj i)).card+(B.filter (G.Adj i)).card)=7 := by
    rw [← addDN G A B ab,← addDN G D (A ∪ B) sdiff_disjoint,sdiff_union_of_subset uw]
    exact reg i hi
  have e := sum_congr (show J=J from rfl) fun i hi => part i (dw (jd hi))
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at e
  obtain ⟨n,_,_,test⟩ := regularEleven G W size tri reg hard x y hx hy xy
  change D.card=8 at n
  have z : (∑ i ∈ J, (J.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr (soloInd G tri D p i hi))
  have b : 7*J.card ≤ 10+(∑ i ∈ J, (J.filter (G.Adj i)).card)+2*(∑ i ∈ J, (B.filter (G.Adj i)).card) := (test J jd).2.2.1
  rw [z] at b
  let L := A.erase p
  have la : L ⊆ A := erase_subset _ _
  have nl : L.card=6 := by unfold L; rw [card_erase_of_mem hp,na]
  have zl : (∑ i ∈ L, (L.filter (G.Adj i)).card)=0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj => soloInd G tri W x i (la hi) j (la hj))
  have lj : Disjoint L J := Disjoint.mono (la.trans subset_union_left) jd sdiff_disjoint.symm
  let S := L ∪ J
  have sw := union_subset (la.trans aw) (jd.trans dw)
  have ns : S.card=L.card+J.card := card_union_of_disjoint lj
  have a := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W S sw
  let c := fun i => decide (i ∈ S)
  have fail : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0 :=
    lt_of_not_ge fun h => hard ⟨c,h⟩
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
    2*(∑ i ∈ W \ S, (S.filter (G.Adj i)).card)=∑ i ∈ W, (W.filter (G.Adj i)).card at a
  have r : (∑ i ∈ W \ S, (S.filter (G.Adj i)).card) + (∑ i ∈ S, (S.filter (G.Adj i)).card)=∑ i ∈ S, (W.filter (G.Adj i)).card := countInside G W S sw
  rw [sum_congr (show W=W from rfl) reg,sum_const,smul_eq_mul,size] at a
  rw [sum_congr (show S=S from rfl) (fun i hi => reg i (sw hi)),sum_const,smul_eq_mul] at r
  have v := volUnion G L J lj
  rw [zl,z,swapDN G J L] at v
  change (∑ i ∈ S, (S.filter (G.Adj i)).card)=_ at v
  have h := sum_erase_add A (fun j => (J.filter (G.Adj j)).card) hp
  rw [swapDN G A J] at h
  have pp : (J.filter (G.Adj p)).card=J.card := congrArg card (filter_true_of_mem fun j hj => (mem_filter.mp hj).2)
  change (∑ i ∈ L, (J.filter (G.Adj i)).card)+(J.filter (G.Adj p)).card=_ at h
  have small : J.card+(∑ i ∈ J, (D.filter (G.Adj i)).card) ≤ 13 := by omega
  refine ⟨small,fun peak => ?_⟩
  have bound : J.card ≤ 4 := by
    by_contra! big
    let T := D \ J
    have nt : T.card+J.card=D.card := card_sdiff_add_card_eq_card jd
    have u := atMostThree G tri T (by omega)
    have q : (∑ i ∈ T, (J.filter (G.Adj i)).card)+(∑ i ∈ J, (J.filter (G.Adj i)).card)=∑ i ∈ J, (D.filter (G.Adj i)).card := countInside G D J jd
    have t := volUnion G T J sdiff_disjoint
    rw [show T ∪ J=D from sdiff_union_of_subset jd,swapDN G J T] at t
    omega
  have pa : (A.filter (G.Adj p)).card=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (soloInd G tri W x p hp))
  have := part p (aw hp)
  change (D.filter (G.Adj p)).card ≤ 4 at bound
  exact ⟨bound,by omega⟩

def H1 : Prop :=
  ∀ (W : Finset (Fin 25)), W.card=22 → ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    let d := fun (S : Finset (Fin 25)) i => (S.filter (G.Adj i)).card
    let N := fun x => W.filter (G.Adj x)
    let R := fun x y => W \ (N x ∪ N y)
    (∀ i j, G.Adj i j → i∈W ∧ j∈W) →
    (∀ K : SimpleGraph (Fin 25), G ≤ K → K.CliqueFree 3 → (∀ i j, K.Adj i j → i∈W ∧ j∈W) → K=G) →
    (∀ i∈W, d W i=7) →
    (∀ S ⊆ W, S.card=9 → 4 ≤ ∑ i∈S, d S i) →
    (∀ x∈W, ∀ y∈W, G.Adj x y →
      let D := R x y
      D.card=8 ∧ 10 ≤ (∑ i∈D, d D i) ∧ (∑ i∈D, d D i) ≤ 20 ∧
      (∀ S ⊆ D, let v := ∑ i∈S, d S i
                7*S.card ≤ 47+v ∧
                7*S.card ≤ 10+v+2*(∑ i∈S, d (N x) i) ∧
                7*S.card ≤ 10+v+2*(∑ i∈S, d (N y) i) ∧
                (∑ i∈S, d D i)+S.card%2 ≤ 10+v) ∧
      (∀ p ∈ N x, let J := D.filter (G.Adj p)
                  J.card + (∑ i ∈ J, d D i) ≤ 13)) →
    ∃ c : Fin 25 → Bool, (∑ i∈W, ∑ j∈W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

def H2 : Prop :=
  ∀ (W : Finset (Fin 25)), W.card=22 → ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    let d := fun (S : Finset (Fin 25)) i => (S.filter (G.Adj i)).card
    let N := fun x => W.filter (G.Adj x)
    let R := fun x y => W \ (N x ∪ N y)
    (∀ i j, G.Adj i j → i∈W ∧ j∈W) →
    (∀ K : SimpleGraph (Fin 25), G ≤ K → K.CliqueFree 3 → (∀ i j, K.Adj i j → i∈W ∧ j∈W) → K=G) →
    (∀ i∈W, d W i=7) →
    (∀ S ⊆ W, S.card=9 → 4 ≤ ∑ i∈S, d S i) →
    (∀ x∈W, ∀ y∈W, G.Adj x y →
      let D := R x y
      D.card=8 ∧ 10 ≤ (∑ i∈D, d D i) ∧ (∑ i∈D, d D i) ≤ 22 ∧
      (∀ S ⊆ D, let v := ∑ i∈S, d S i
                7*S.card ≤ 47+v ∧
                7*S.card ≤ 10+v+2*(∑ i∈S, d (N x) i) ∧
                7*S.card ≤ 10+v+2*(∑ i∈S, d (N y) i) ∧
                (∑ i∈S, d D i)+S.card%2 ≤ 10+v) ∧
      (∀ p ∈ N x, let J := D.filter (G.Adj p)
                  J.card + (∑ i ∈ J, d D i) ≤ 13 ∧
                    ((∑ i ∈ D, d D i)=22 → J.card ≤ 4 ∧ 3 ≤ d (N y) p))) →
    (∃ x∈W, ∃ y∈W, G.Adj x y ∧ (∑ i∈R x y, d (R x y) i)=22) →
    ∃ c : Fin 25 → Bool, (∑ i∈W, ∑ j∈W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.H4 := by
  intro light dense W size G tri support maximal _ _ _ _ _ _ high nine
  let H := W.filter fun i => (W.filter (G.Adj i)).card=7
  have e : H=W := eq_of_subset_of_card_le (filter_subset _ _) (by rw [size]; exact high.ge)
  have reg (i : Fin 25) (hi : i ∈ W) : (W.filter (G.Adj i)).card=7 :=
    (mem_filter.mp (show i ∈ H by rw [e]; exact hi)).2
  by_contra hard
  let N := fun x => W.filter (G.Adj x)
  let R := fun x y => W \ (N x ∪ N y)
  by_cases full : ∃ x∈W, ∃ y∈W, G.Adj x y ∧ (∑ i∈R x y, ((R x y).filter (G.Adj i)).card)=22
  · apply hard
    refine dense W size G tri support maximal reg nine ?_ full
    intro x hx y hy xy
    obtain ⟨n,a,b,t⟩ := regularEleven G W size tri reg hard x y hx hy xy
    exact ⟨n,a,b,t,rowPeak G W size tri reg hard x y hx hy xy⟩
  apply hard
  apply light W size G tri support maximal reg nine
  intro x hx y hy xy
  obtain ⟨n,a,b,t⟩ := regularEleven G W size tri reg hard x y hx hy xy
  refine ⟨n,a,?_,t,fun p hp => (rowPeak G W size tri reg hard x y hx hy xy p hp).1⟩
  have ne : (∑ i∈R x y, ((R x y).filter (G.Adj i)).card)≠22 := fun m => full ⟨x,hx,y,hy,xy,m⟩
  obtain ⟨z,hz⟩ := twice G (R x y)
  change (∑ i∈R x y, ((R x y).filter (G.Adj i)).card) ≤ 22 at b
  change (∑ i∈R x y, ((R x y).filter (G.Adj i)).card) ≤ 20
  omega
end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1
