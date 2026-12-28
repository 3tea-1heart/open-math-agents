import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib
-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
-- Credit: @Digital-ZEL
/-
# Three independent vertices of degree seven on a triangle-free 22-set

Write q for the degree in W and k for the number of high neighbors.
On the nineteen low vertices let E be the sum of 6-q. Each high column
has deficit at least (5+E)/2. Starting with the three high vertices on
one side, add the profitable low neighbors of a low center. They form
an independent set. Summing the gains with several pointwise bounds
restricts the degree types of a graph without a good cut.

A vertex of type (4,3) has just one low neighbor. By maximality that
neighbor meets every other low vertex with no high neighbors. The
resulting star and the required incidences with the remaining vertices
rule out this type. All high columns must then have the same deficit.
In each column the vertices of type (5,2) have even multiplicity,
excluding a unique such vertex and thus excluding 62 edges.

For a vertex of type (5,3), its two remaining neighbors form a
nonadjacent pair dominating the set Z of vertices with k=0. Add
one endpoint to the Z-neighbors of the other, starting with the
high set. The two resulting cut bounds force 3|Z| ≤ B, where
B is the number of edges minus 39. At 61 and 63 edges, local
gain bounds and a cut using Z force a contradiction. At 65 edges
Z partitions into two independent sets. Adding the single-incidence
vertices from one high column at a time yields too many edges into Z.

This proves the full three-high case. The two obligations left by
this reduction concern exactly one and exactly two high vertices.
In the second case let T be their common neighbors. The pivot bounds
force the sum of degrees on the zero set to exceed the degree sum
on T by at least 42. If T contains a degree-four vertex, a weighted
dominating pair gives a lower bound of 50 on the degree sum over
the low vertices with positive high incidence. Thus T has size three
or four. Without such a vertex it has size six or seven.
-/
namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
open Finset SimpleGraph OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
open scoped Classical

set_option maxHeartbeats 18000000 in
lemma reliefThree (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (three : H.card = 3)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (low : ∀ i ∈ W \ H, (W.filter (G.Adj i)).card ≤ 6) (i : (Fin 25)) (hi : i ∈ W \ H) :
    (∑ j ∈ (W \ H).filter (G.Adj i),
      ((W.filter (G.Adj j)).card - 2*(H.filter (G.Adj j)).card)) +
       2*min 2 (3-(H.filter (G.Adj i)).card) ≤ 6*((W \ H).filter (G.Adj i)).card := by
  let X := (W \ H).filter (G.Adj i)
  let Y := H \ H.filter (G.Adj i)
  let k (j : (Fin 25)) := (H.filter (G.Adj j)).card
  let q (j : (Fin 25)) := (W.filter (G.Adj j)).card
  have count : Y.card = 3-k i := by unfold Y k; rw [card_sdiff_of_subset (filter_subset _ _),three]
  have enough : 3-k i ≤ ∑ j ∈ X, k j := by
    have b := sum_le_sum (s := Y) fun y hy =>
      show 1 ≤ (X.filter (G.Adj y)).card by
        obtain ⟨yh,non⟩ := mem_sdiff.mp hy
        obtain ⟨iw,il⟩ := mem_sdiff.mp hi
        obtain ⟨z,hz,iz,yz⟩ := common i iw y (sub yh) (fun e => il (e ▸ yh))
          (fun e => non (mem_filter.mpr ⟨yh,e⟩))
        have zl : z ∈ W \ H := mem_sdiff.mpr ⟨hz,fun zh => free y yh z zh yz⟩
        exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zl,iz⟩,yz⟩⟩
    rw [sum_const,smul_eq_mul,mul_one,count] at b
    refine b.trans ?_
    simp only [k,card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro j hj
    simp_rw [G.adj_comm _ j,← card_filter]
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have cover : min 2 (3-k i) ≤ ∑ j ∈ X, min 2 (k j) := by
    by_cases big : ∃ j ∈ X, 2 ≤ k j
    · obtain ⟨j,hj,large⟩ := big
      have u := single_le_sum (f := fun z => min 2 (k z)) (fun z _ => Nat.zero_le _) hj
      omega
    · have z := sum_congr (show X = X from rfl) fun j hj =>
        show min 2 (k j) = k j from min_eq_right (by
          have : ¬2 ≤ k j := fun b => big ⟨j,hj,b⟩
          omega)
      rw [z]
      exact (min_le_right _ _).trans enough
  have u := sum_le_sum (s := X) fun j hj =>
    show q j - 2*k j + 2*min 2 (k j) ≤ 6 by
      have : q j ≤ 6 := low j (mem_filter.mp hj).1
      omega
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at u
  change (∑ j ∈ X, (q j - 2*k j)) + 2*min 2 (3-k i) ≤ 6*X.card
  omega

set_option maxHeartbeats 18000000 in
lemma swapDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) :
    (∑ i ∈ A, (B.filter (G.Adj i)).card) = ∑ i ∈ B, (A.filter (G.Adj i)).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 18000000 in
lemma addDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) (dis : Disjoint A B) (i : (Fin 25)) :
    ((A ∪ B).filter (G.Adj i)).card = (A.filter (G.Adj i)).card + (B.filter (G.Adj i)).card := by
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) dis)]

set_option maxHeartbeats 18000000 in
lemma eraseDN (G : SimpleGraph (Fin 25)) (A : Finset (Fin 25)) (i x : (Fin 25)) (hx : x ∈ A) (ix : G.Adj i x) :
    ((A.erase x).filter (G.Adj i)).card + 1 = (A.filter (G.Adj i)).card := by
  have eq : (A.erase x).filter (G.Adj i) = (A.filter (G.Adj i)).erase x := by
    ext j
    simp only [mem_filter,mem_erase,and_assoc]
  have p : x ∈ A.filter (G.Adj i) := mem_filter.mpr ⟨hx,ix⟩
  rw [eq,card_erase_of_mem p]
  have := card_pos.mpr (show (A.filter (G.Adj i)).Nonempty from ⟨x,p⟩)
  omega

set_option maxHeartbeats 18000000 in
lemma addFree (G : SimpleGraph (Fin 25)) (W A X : Finset (Fin 25)) (aw : A ⊆ W) (xw : X ⊆ W)
    (dis : Disjoint A X) (ind : ∀ i ∈ X, ∀ j ∈ X, ¬ G.Adj i j) :
    (∑ j ∈ W \ (A ∪ X), ((A ∪ X).filter (G.Adj j)).card) + 2*(∑ i ∈ X, (A.filter (G.Adj i)).card) =
      (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) + ∑ i ∈ X, (W.filter (G.Adj i)).card := by
  have c (B : Finset (Fin 25)) (bw : B ⊆ W) :
      (∑ j ∈ W \ B, (B.filter (G.Adj j)).card) + (∑ i ∈ B, (B.filter (G.Adj i)).card) = ∑ i ∈ B, (W.filter (G.Adj i)).card := countInside G W B bw
  have z := c (A ∪ X) (union_subset aw xw)
  have zero : (∑ i ∈ X, (X.filter (G.Adj i)).card) = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  rw [sum_union dis,sum_union dis] at z
  generalize (∑ j ∈ W \ (A ∪ X), ((A ∪ X).filter (G.Adj j)).card) = total at z ⊢
  simp_rw [addDN G A X dis,sum_add_distrib,zero,swapDN G A X] at z
  have := c A aw
  omega

/- A finite set of pointwise charges for three independent high vertices. -/
set_option maxHeartbeats 18000000 in
lemma trioBudget (L : Finset (Fin 25)) (q k r gain : (Fin 25) → ℕ) (E P B : ℕ)
    (size : L.card = 19) (bot : 5 ≤ E) (budget : 2*B+E=57) (price : 15+3*E ≤ 2*P)
    (qlo : ∀ i ∈ L, 4 ≤ q i) (qhi : ∀ i ∈ L, q i ≤ 6)
    (split : ∀ i, r i + k i = q i) (kh : ∀ i ∈ L, k i ≤ 3)
    (total : (∑ i ∈ L, k i) = 21)
    (deficit : (∑ i ∈ L, (6-q i)) = E)
    (product : (∑ i ∈ L, k i * (6-q i)) = P)
    (balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i)
    (lim : ∀ i ∈ L, gain i ≤ B)
    (reach : ∀ i ∈ L, gain i + 2 * min 2 (3-k i) ≤ 6*r i)
    (absent : ∀ i ∈ L, q i = 4 → k i ≠ 3) :
    let F := (L.filter fun i => q i = 5 ∧ k i = 2).card
    let K := (L.filter fun i => q i = 6 ∧ k i = 2).card
    E ≤ 13 ∧ 2*P = 15+3*E ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i) ∨ (q i = 6 ∧ k i ≤ 2)) ∧
    ((E=5 ∧ K ≤ 2) ∨ (E=7 ∧ 5*F+14*K ≤ 21) ∨
      (E=9 ∧ F+3*K ≤ 3) ∨ (E=11 ∧ F ≤ 1 ∧ K=0) ∨ (E=13 ∧ F=0 ∧ K=0)) := by
  intro F K
  let bad (i : (Fin 25)) := if (q i < 6 ∧ k i < 2) ∨ (q i = 6 ∧ k i = 3) then 1 else (0:ℕ)
  let X := ∑ i ∈ L, bad i
  have use (t a e b w u v : ℕ) (ht : t ≤ B)
      (ok : ∀ i j : Fin 7, let x := i.val; let y := j.val
        4 ≤ x → y ≤ 3 → (x = 4 → y ≠ 3) →
        72 + e*(y*(6-x)) + w*(if (x < 6 ∧ y < 2) ∨ (x=6 ∧ y=3) then 1 else 0) +
          u*(if x=5 ∧ y=2 then 1 else 0) + v*(if x=6 ∧ y=2 then 1 else 0) ≤
          2*((x-y)*(x-2*y)) + 2*(t-(6*(x-y)-2*min 2 (3-y))) + a*y + b*(6-x)) :
      19*72 + e*P + w*X + u*F + v*K ≤ 19*(2*B) + a*21 + b*E := by
    let slack (i : (Fin 25)) := t-(6*r i-2*min 2 (3-k i))
    have pay (i : (Fin 25)) (hi : i ∈ L) :
        72 + e*(k i*(6-q i)) + w*bad i +
          u*(if q i=5 ∧ k i=2 then 1 else 0) + v*(if q i=6 ∧ k i=2 then 1 else 0) ≤
          2*(r i*(q i-2*k i)) + 2*slack i + a*k i + b*(6-q i) := by
      have s := split i
      have d := qhi i hi
      have p := kh i hi
      have z := ok ⟨q i,by omega⟩ ⟨k i,by omega⟩ (qlo i hi) p (absent i hi)
      simp only at z
      rw [show q i - k i = r i by omega] at z
      exact z
    have limit := sum_le_sum (s := L) fun i hi =>
      show 2*gain i + 2*slack i ≤ 2*B by
        have := lim i hi
        have := reach i hi
        unfold slack
        omega
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,size] at limit
    have z := sum_le_sum pay
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,balance,deficit,size] at z
    unfold X F K
    simp only [card_filter]
    omega
  have solve : E ≤ 13 ∧ 2*P = 15+3*E ∧ X=0 ∧
      ((E=5 ∧ K ≤ 2) ∨ (E=7 ∧ 5*F+14*K ≤ 21) ∨
      (E=9 ∧ F+3*K ≤ 3) ∨ (E=11 ∧ F ≤ 1 ∧ K=0) ∨ (E=13 ∧ F=0 ∧ K=0)) := by
    by_cases a : E ≥ 27
    · have := use 0 50 19 24 0 0 0 (by omega) (by decide +kernel)
      omega
    by_cases b : E ≥ 23
    · have := use 15 38 17 27 0 0 0 (by omega) (by decide +kernel)
      omega
    by_cases c : E ≥ 19
    · have := use 18 34 20 34 0 0 0 (by omega) (by decide +kernel)
      omega
    by_cases d : E ≥ 17
    · have := use 20 32 22 38 0 0 0 (by omega) (by decide +kernel)
      omega
    by_cases f : E ≥ 15
    · have := use 21 32 21 35 0 0 0 (by omega) (by decide +kernel)
      omega
    have cases : E=5 ∨ E=7 ∨ E=9 ∨ E=11 ∨ E=13 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · have := use 26 32 45 83 33 0 16 (by omega) (by decide +kernel)
      omega
    · have := use 25 32 39 67 22 5 14 (by omega) (by decide +kernel)
      omega
    · have := use 24 32 38 66 13 4 12 (by omega) (by decide +kernel)
      omega
    · have := use 23 32 37 65 6 3 10 (by omega) (by decide +kernel)
      omega
    · have := use 22 32 36 64 1 2 8 (by omega) (by decide +kernel)
      omega
  obtain ⟨ub,eq,zero,row⟩ := solve
  refine ⟨ub,eq,?_,row⟩
  intro i hi
  have le : bad i ≤ X := single_le_sum (f := bad) (fun j _ => Nat.zero_le _) hi
  have := qlo i hi
  have := qhi i hi
  have := kh i hi
  have := absent i hi
  unfold bad at le
  split at le <;> omega

/- A degree-four common neighbor makes the vertices missing all highs a star. -/
set_option maxHeartbeats 18000000 in
lemma trioCount (L : Finset (Fin 25)) (q k : (Fin 25) → ℕ) (E P : ℕ)
    (size : L.card = 19) (price : 15+3*E ≤ 2*P)
    (lo : ∀ i ∈ L, 4 ≤ q i) (hi : ∀ i ∈ L, q i ≤ 6)
    (kh : ∀ i ∈ L, k i ≤ 3)
    (total : (∑ i ∈ L, k i) = 21)
    (deficit : (∑ i ∈ L, (6-q i)) = E)
    (product : (∑ i ∈ L, k i * (6-q i)) = P) :
    let Z := L.filter fun i => k i = 0
    let T := L.filter fun i => q i = 4 ∧ k i = 3
    let S := L.filter fun i => q i = 6 ∧ k i = 3
    5 ≤ E ∧ 4 ≤ Z.card ∧ 11 + 4*S.card ≤ 2*(Z.card+T.card) := by
  intro Z T S
  have cnt := sum_le_sum (s := L) fun i h =>
    show k i * (6-q i) ≤ 3 * (6-q i) from Nat.mul_le_mul_right _ (kh i h)
  rw [← mul_sum,product,deficit] at cnt
  have z (i : (Fin 25)) (h : i ∈ L) :
      (k i)*(6-q i) + 2 ≤ (6-q i) + 2*k i + 2*(if k i = 0 then 1 else 0) := by
    have := lo i h
    have := hi i h
    have := kh i h
    have t : ∀ x y : Fin 7, 4 ≤ x.val → y.val ≤ 3 →
        y.val*(6-x.val)+2 ≤ (6-x.val)+2*y.val+2*(if y.val=0 then 1 else 0) := by decide +kernel
    exact t ⟨q i,by omega⟩ ⟨k i,by omega⟩ (lo i h) (kh i h)
  have u := sum_le_sum z
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,deficit,size,← card_filter] at u
  have p (i : (Fin 25)) (h : i ∈ L) :
      2*(k i*(6-q i))+2+4*(if q i=6 ∧ k i=3 then 1 else 0) ≤
        3*(6-q i)+2*k i+2*(if k i=0 then 1 else 0)+2*(if q i=4 ∧ k i=3 then 1 else 0) := by
    have := hi i h
    have := kh i h
    have t : ∀ x y : Fin 7, 4 ≤ x.val → y.val ≤ 3 →
        2*(y.val*(6-x.val))+2+4*(if x.val=6 ∧ y.val=3 then 1 else 0) ≤
        3*(6-x.val)+2*y.val+2*(if y.val=0 then 1 else 0)+2*(if x.val=4 ∧ y.val=3 then 1 else 0) := by
      decide +kernel
    exact t ⟨q i,by omega⟩ ⟨k i,by omega⟩ (lo i h) (kh i h)
  have v := sum_le_sum p
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,product,total,deficit,size,← card_filter] at v
  have w := sum_le_sum (s := L) fun i h =>
    show 2*(if q i=4 ∧ k i=3 then 1 else 0) ≤ 6-q i by split <;> omega
  rw [← mul_sum,← card_filter,deficit] at w
  unfold Z T S
  by_cases test : 3 ≤ (L.filter fun i => q i = 4 ∧ k i = 3).card
  · omega
  omega

set_option maxHeartbeats 18000000 in
lemma trioStar (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (three : H.card = 3)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let Z := L.filter fun i => k i = 0
    let T := L.filter fun i => q i = 4 ∧ k i = 3
    let S := L.filter fun i => q i = 6 ∧ k i = 3
    (∀ i ∈ L, 4 ≤ q i) → (∀ i ∈ L, q i ≤ 6) →
    4 ≤ Z.card → 11 + 4*S.card ≤ 2*(Z.card+T.card) → T.Nonempty →
    ∃ v ∈ Z, (∀ u ∈ Z.erase v, G.Adj v u) ∧ (∀ t ∈ T, G.Adj v t) ∧
      (∀ t ∈ L, k t = 3 → t ∈ T) ∧ Z.card+T.card ≤ 7 := by
  intro L q k Z T S lo hi big bound someT
  have zw : Z ⊆ W := (filter_subset _ _).trans sdiff_subset
  have loss (a : (Fin 25)) : (L.filter (G.Adj a)).card + k a = q a := by
    simp only [L,k,q,card_filter]
    exact sum_sdiff hw
  have just (a : (Fin 25)) (ha : a ∈ L) (ka : k a = 3) :
      L.filter (G.Adj a) ⊆ Z := by
    have allH : H.filter (G.Adj a) = H :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change H.card ≤ k a; omega)
    intro y hy
    obtain ⟨yl,ay⟩ := mem_filter.mp hy
    apply mem_filter.mpr
    refine ⟨yl,card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)⟩
    intro h hh yh
    have ah := (mem_filter.mp (show h ∈ H.filter (G.Adj a) by rw [allH]; exact hh)).2
    exact tri _ (is3Clique_triple_iff.mpr ⟨ay,ah,yh⟩)
  have cover (a : (Fin 25)) (ha : a ∈ L) (ka : k a = 3) (y : (Fin 25)) (hy : y ∈ Z)
      (ny : ¬ G.Adj a y) : ∃ u ∈ L.filter (G.Adj a), G.Adj y u := by
    have ky : k y = 0 := (mem_filter.mp hy).2
    obtain ⟨u,uw,au,yu⟩ := common a (mem_sdiff.mp ha).1 y (zw hy)
      (fun e => by rw [e] at ka; omega) ny
    have nu : u ∉ H := fun uh => by
      have pos : 0 < k y := card_pos.mpr ⟨u,mem_filter.mpr ⟨uh,yu⟩⟩
      omega
    exact ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨uw,nu⟩,au⟩,yu⟩
  obtain ⟨a,ha⟩ := someT
  obtain ⟨al,qa,ka⟩ := mem_filter.mp ha
  have card : (L.filter (G.Adj a)).card = 1 := by have := loss a; omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (L.filter (G.Adj a)).card by omega)
  have vz := just a al ka hv
  let U := Z.erase v
  have fan (u : (Fin 25)) (hu : u ∈ U) : G.Adj v u := by
    obtain ⟨ne,uz⟩ := mem_erase.mp hu
    have uniq (y : (Fin 25)) (hy : y ∈ L.filter (G.Adj a)) : y = v :=
      card_le_one.mp card.le y hy v hv
    obtain ⟨y,hy,uy⟩ := cover a al ka u uz
      (fun au => ne (uniq u (mem_filter.mpr ⟨(mem_filter.mp uz).1,au⟩)))
    exact uniq y hy ▸ uy.symm
  have small (t : (Fin 25)) (tl : t ∈ L) (kt : k t = 3) (ub : q t ≤ 5) :
      G.Adj v t ∧ q t = 4 := by
    have vt : G.Adj v t := by
      by_contra no
      have us : U ⊆ L.filter (G.Adj t) := by
        intro u hu
        have uz := (mem_erase.mp hu).2
        refine mem_filter.mpr ⟨(mem_filter.mp uz).1,?_⟩
        by_contra non
        obtain ⟨y,hy,uy⟩ := cover t tl kt u uz non
        have yu : y ∈ U := mem_erase.mpr
          ⟨fun e => no (e ▸ (mem_filter.mp hy).2.symm),just t tl kt hy⟩
        exact tri _ (is3Clique_triple_iff.mpr ⟨fan u hu,fan y yu,uy⟩)
      have a1 := card_le_card us
      have a2 := loss t
      unfold U at a1
      rw [card_erase_of_mem vz] at a1
      omega
    have only : L.filter (G.Adj t) ⊆ {v} := by
      intro y hy
      by_contra no
      have yu : y ∈ U := mem_erase.mpr ⟨fun e => no (mem_singleton.mpr e),just t tl kt hy⟩
      exact tri _ (is3Clique_triple_iff.mpr ⟨vt,fan y yu,(mem_filter.mp hy).2⟩)
    have := card_le_card only
    rw [card_singleton] at this
    have := loss t
    have := lo t tl
    exact ⟨vt,by omega⟩
  have touch (t : (Fin 25)) (ht : t ∈ T) : G.Adj v t := by
    obtain ⟨tl,eq,k3⟩ := mem_filter.mp ht
    exact (small t tl k3 (by omega)).1
  have mon : U ∪ T ⊆ W.filter (G.Adj v) := by
    intro x hx
    rcases mem_union.mp hx with hu|ht
    · exact mem_filter.mpr ⟨zw (mem_erase.mp hu).2,fan x hu⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ht).1).1,touch x ht⟩
  have dis : Disjoint U T := disjoint_left.mpr fun x hu ht => by
    have h0 : k x = 0 := (mem_filter.mp (mem_erase.mp hu).2).2
    have h3 : k x = 3 := (mem_filter.mp ht).2.2
    omega
  have z := card_le_card mon
  change (Z.erase v ∪ T).card ≤ q v at z
  rw [card_union_of_disjoint dis,card_erase_of_mem vz] at z
  have := hi v (mem_filter.mp vz).1
  refine ⟨v,vz,fan,touch,?_,by omega⟩
  intro t tl kt
  have u : q t ≤ 5 := by
    have := hi t tl
    by_contra! no
    have pos : 0 < S.card := card_pos.mpr ⟨t,mem_filter.mpr ⟨tl,by omega,kt⟩⟩
    omega
  exact mem_filter.mpr ⟨tl,(small t tl kt u).2,kt⟩

/- If only two common low vertices remain, their other double incidences
cannot all lie in one high column. -/
set_option maxHeartbeats 18000000 in
lemma noTwo (G : SimpleGraph (Fin 25)) (H R : Finset (Fin 25)) (q k : (Fin 25) → ℕ)
    (three : H.card = 3) (size : R.card = 13)
    (pos : ∀ x ∈ R, 1 ≤ k x) (maxK : ∀ x ∈ R, k x ≤ 2)
    (inc : ∀ x ∈ R, k x = (H.filter (G.Adj x)).card)
    (tot : (∑ x ∈ R, k x) = 15)
    (col : ∀ h ∈ H, 1 + (∑ x ∈ R, (6-q x)) ≤ 2*(∑ x ∈ R.filter (G.Adj h), (6-q x))) :
    False := by
  let X := R.filter fun x => k x = 2
  have eq := sum_congr (show R = R from rfl) fun x hx =>
    show k x = 1+(if k x=2 then 1 else 0) by
      have := pos x hx
      have := maxK x hx
      split <;> omega
  rw [tot,sum_add_distrib,sum_const,smul_eq_mul,size,← card_filter] at eq
  have xx : X.card = 2 := by unfold X; omega
  obtain ⟨a,b,_,ab⟩ := card_eq_two.mp xx
  have neighbors (x : (Fin 25)) (hx : x ∈ X) : (H.filter (G.Adj x)).card = 2 :=
    (inc x (mem_filter.mp hx).1).symm.trans (mem_filter.mp hx).2
  have ca := neighbors a (by rw [ab]; simp)
  have cb := neighbors b (by rw [ab]; simp)
  obtain ⟨h,hh,ah,bh⟩ : ∃ h ∈ H, G.Adj a h ∧ G.Adj b h := by
    by_contra! no
    have dis : Disjoint (H.filter (G.Adj a)) (H.filter (G.Adj b)) :=
      disjoint_left.mpr fun i ha hb => no i (mem_filter.mp ha).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have u := card_le_card (union_subset (filter_subset (G.Adj a) H) (filter_subset (G.Adj b) H))
    rw [card_union_of_disjoint dis,ca,cb,three] at u
    omega
  let M := H.erase h
  have bound (x : (Fin 25)) (hx : x ∈ R) : (M.filter (G.Adj x)).card ≤ 1 := by
    have sub : M ⊆ H := erase_subset _ _
    have size := inc x hx
    by_cases e : k x = 2
    · have hit : G.Adj x h := by
        have xm : x ∈ X := mem_filter.mpr ⟨hx,e⟩
        rw [ab,mem_insert,mem_singleton] at xm
        rcases xm with rfl|rfl
        · exact ah
        · exact bh
      have u : (M.filter (G.Adj x)).card + 1 = (H.filter (G.Adj x)).card :=
        eraseDN G H x h hh hit
      omega
    · have := card_le_card (filter_subset_filter (G.Adj x) sub)
      have := maxK x hx
      omega
  have z := sum_le_sum (s := M) fun i hi => col i (mem_erase.mp hi).2
  have cnt : M.card = 2 := by unfold M; rw [card_erase_of_mem hh,three]
  rw [sum_const,smul_eq_mul,cnt,← mul_sum] at z
  have upper : (∑ i ∈ M, ∑ x ∈ R.filter (G.Adj i), (6-q x)) ≤ ∑ x ∈ R, (6-q x) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    simp_rw [G.adj_comm _ x,← sum_filter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (bound x hx)).trans (by simp)
  omega

set_option maxHeartbeats 18000000 in
lemma noFive (G : SimpleGraph (Fin 25)) (W H R U : Finset (Fin 25)) (q k : (Fin 25) → ℕ) (e F B : ℕ)
    (hw : H ⊆ W) (uw : U ⊆ W \ H) (rw' : R ⊆ W \ H)
    (dis : Disjoint U R) (three : H.card=3) (size : R.card=12)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (none : ∀ u ∈ U, (H.filter (G.Adj u)).card = 0)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (inc : ∀ x ∈ R, k x = (H.filter (G.Adj x)).card)
    (val : ∀ x ∈ R, q x = (W.filter (G.Adj x)).card)
    (hi : ∀ x ∈ R, q x ≤ 6)
    (meet : ∀ x ∈ R, 1 ≤ (U.filter (G.Adj x)).card)
    (tot : (∑ x ∈ R, k x) = 15)
    (pos : ∀ x ∈ R, 1 ≤ k x)
    (eb : e ≤ 1) (budget : 2*B+4+e+F=57)
    (mass : ∑ u ∈ U, (W.filter (G.Adj u)).card = 24-e)
    (fee : ∀ x ∈ R, k x=1 → 3+3*e+2*(6-q x) ≤ F)
    (cap : ∀ A ⊆ W, (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B)
    (upper : ∑ x ∈ R, (U.filter (G.Adj x)).card ≤ 20) : False := by
  let A := H ∪ U
  have hu : Disjoint H U := disjoint_left.mpr fun x hx xu => (mem_sdiff.mp (uw xu)).2 hx
  have us := uw.trans (show W \ H ⊆ W from sdiff_subset)
  have aw : A ⊆ W := union_subset hw us
  have base : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) + e = 45 := by
    have z := addFree G W H U hw us hu ind
    have zero : (∑ i ∈ U, (H.filter (G.Adj i)).card) = 0 := sum_eq_zero none
    have n : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have f := countInside G W H hw
    rw [n,add_zero,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,three] at f
    change (∑ j ∈ W \ H, (H.filter (G.Adj j)).card) = 3*7 at f
    change (∑ i ∈ U, (W.filter (G.Adj i)).card) = 24-e at mass
    rw [zero,f,mass] at z
    unfold A
    omega
  have lower (x : (Fin 25)) (hx : x ∈ R) : 3 ≤ k x + (U.filter (G.Adj x)).card := by
    by_cases one : k x=1
    · have out : Disjoint A {x} := disjoint_left.mpr fun y hy yx => by
        have eq := mem_singleton.mp yx
        subst y
        rcases mem_union.mp hy with h|u
        · exact (mem_sdiff.mp (rw' hx)).2 h
        · exact disjoint_left.mp dis u hx
      have xw : {x} ⊆ W := singleton_subset_iff.mpr (mem_sdiff.mp (rw' hx)).1
      have step := addFree G W A {x} aw xw out (by simp)
      rw [sum_singleton,sum_singleton,addDN G H U hu] at step
      have ub := cap _ (union_subset aw xw)
      have z := fee x hx one
      have := hi x hx
      have vk : (H.filter (G.Adj x)).card = k x := (inc x hx).symm
      have vq : (W.filter (G.Adj x)).card = q x := (val x hx).symm
      rw [vk,vq] at step
      change 3 ≤ k x + (U.filter (G.Adj x)).card
      omega
    · have := meet x hx
      have := pos x hx
      omega
  have z := sum_le_sum lower
  rw [sum_const,smul_eq_mul,size,sum_add_distrib,tot] at z
  omega

/- Three degree-four common neighbors leave twelve single incidences.
A second switch on the three leaves of the star gives a contradiction. -/
set_option maxHeartbeats 18000000 in
lemma noTwelve (G : SimpleGraph (Fin 25)) (W H R U : Finset (Fin 25)) (q : (Fin 25) → ℕ)
    (tri : G.CliqueFree 3)
    (hw : H ⊆ W) (uw : U ⊆ W \ H) (sub : R ⊆ W \ H)
    (dis : Disjoint U R) (three : H.card=3) (size : R.card=12) (un : U.card=3)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (none : ∀ u ∈ U, (H.filter (G.Adj u)).card = 0)
    (ind : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
    (one : ∀ x ∈ R, (H.filter (G.Adj x)).card = 1)
    (val : ∀ x ∈ R, q x = (W.filter (G.Adj x)).card)
    (lo : ∀ x ∈ R, 5 ≤ q x) (hi : ∀ x ∈ R, q x ≤ 6)
    (meet : ∀ x ∈ R, 1 ≤ (U.filter (G.Adj x)).card)
    (links : ∀ u ∈ U, (R.filter (G.Adj u)).card + 1 = q u)
    (other : ∀ x ∈ R, (R.filter (G.Adj x)).card + (U.filter (G.Adj x)).card + 1 = q x)
    (mass : ∑ u ∈ U, (W.filter (G.Adj u)).card = 18)
    (six : ∀ u ∈ U, q u=6)
    (B F : ℕ) (price : 2*B+F=51) (rangeF : F=1 ∨ F=3)
    (eq : ∑ x ∈ R, (6-q x) = F)
    (pay : ∀ u ∈ U, 26 ≤ B + ∑ x ∈ R.filter (G.Adj u), (6-q x))
    (cap : ∀ A ⊆ W, (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B) : False := by
  let X := R.filter fun x => q x = 6 ∧ (U.filter (G.Adj x)).card = 1
  have xr : X ⊆ R := filter_subset _ _
  have dr (x : (Fin 25)) (hx : x ∈ X) : (R.filter (G.Adj x)).card = 4 := by
    obtain ⟨r,a,b⟩ := mem_filter.mp hx
    have := other x r
    omega
  have n : (∑ x ∈ R, (U.filter (G.Adj x)).card) = 15 := by
    rw [swapDN,sum_congr (show U=U from rfl) (show ∀ u ∈ U, (R.filter (G.Adj u)).card = 5 from
      fun u hu => by have := links u hu; have := six u hu; omega),sum_const,smul_eq_mul,un]
  have count : 3*26 ≤ 3*B + ∑ x ∈ R, (U.filter (G.Adj x)).card * (6-q x) := by
    have a := sum_le_sum pay
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,un] at a
    simp_rw [sum_filter] at a
    rw [sum_comm] at a
    refine a.trans (Nat.add_le_add_left ?_ _)
    apply sum_le_sum
    intro x _
    simp_rw [G.adj_comm _ x,← sum_filter,sum_const,smul_eq_mul]
    exact le_rfl
  have wide : 9 ≤ X.card := by
    have z := sum_le_sum (s := R) fun x hx =>
      show 2 + (U.filter (G.Adj x)).card * (6-q x) ≤
        (if q x=6 ∧ (U.filter (G.Adj x)).card=1 then 1 else 0) + 2*(6-q x) + (U.filter (G.Adj x)).card by
          have := lo x hx
          have := hi x hx
          have := meet x hx
          by_cases eq : q x = 6
          · rw [eq,Nat.sub_self,mul_zero]
            split <;> omega
          · rw [show 6-q x=1 by omega,mul_one]
            omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,size,sum_add_distrib,sum_add_distrib,
        ← card_filter,← mul_sum,eq,n] at z
    unfold X
    omega
  let A := H ∪ U
  have hu : Disjoint H U := disjoint_left.mpr fun x hx xu => (mem_sdiff.mp (uw xu)).2 hx
  have aw : A ⊆ W := union_subset hw (uw.trans sdiff_subset)
  have base : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) = 39 := by
    have z := addFree G W H U hw (uw.trans sdiff_subset) hu ind
    have zero : (∑ i ∈ U, (H.filter (G.Adj i)).card) = 0 := sum_eq_zero none
    have hn : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have f := countInside G W H hw
    rw [hn,add_zero,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,three] at f
    change (∑ j ∈ W \ H, (H.filter (G.Adj j)).card) = 3*7 at f
    rw [zero,f,mass] at z
    unfold A
    omega
  have thin (x : (Fin 25)) (_ : x ∈ X) : (X.filter (G.Adj x)).card ≤ 3 := by
    let N := X.filter (G.Adj x)
    have nr : N ⊆ R := (filter_subset _ _).trans xr
    have nw := nr.trans (sub.trans (show W \ H ⊆ W from sdiff_subset))
    have dn' : Disjoint A N := disjoint_left.mpr fun y ha hy => by
      rcases mem_union.mp ha with h|u
      · exact (mem_sdiff.mp (sub (nr hy))).2 h
      · exact disjoint_left.mp dis u (nr hy)
    have step := addFree G W A N aw nw dn' fun i hi j hj ij =>
      tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)
    have ax (y : (Fin 25)) (hy : y ∈ N) : (A.filter (G.Adj y)).card = 2 := by
      have yu : (U.filter (G.Adj y)).card = 1 := (mem_filter.mp (mem_filter.mp hy).1).2.2
      rw [addDN G H U hu,one y (nr hy),yu]
    have wx (y : (Fin 25)) (hy : y ∈ N) : (W.filter (G.Adj y)).card = 6 :=
      (val y (nr hy)).symm.trans (mem_filter.mp (mem_filter.mp hy).1).2.1
    rw [base,sum_congr (show N=N from rfl) ax,sum_congr (show N=N from rfl) wx,
        sum_const,sum_const,smul_eq_mul,smul_eq_mul] at step
    have := cap _ (union_subset aw nw)
    change N.card ≤ 3
    omega
  have localBound := sum_le_sum thin
  rw [sum_const,smul_eq_mul] at localBound
  have rr : (∑ x ∈ R, (R.filter (G.Adj x)).card) + F = 45 := by
    have z := sum_congr (show R=R from rfl) fun x hx =>
      show (R.filter (G.Adj x)).card + (U.filter (G.Adj x)).card + (6-q x) = 5 by have := other x hx; have := hi x hx; omega
    rw [sum_add_distrib,sum_add_distrib,n,eq,sum_const,smul_eq_mul,size] at z
    omega
  have out : (∑ x ∈ R \ X, (X.filter (G.Adj x)).card) ≤ ∑ x ∈ R \ X, (R.filter (G.Adj x)).card :=
    sum_le_sum fun x _ => card_le_card (filter_subset_filter _ xr)
  have split := sum_sdiff xr (f := fun x => (R.filter (G.Adj x)).card)
  have mon := countInside G R X xr
  change (∑ i ∈ R \ X, (X.filter (G.Adj i)).card) + (∑ i ∈ X, (X.filter (G.Adj i)).card) = ∑ i ∈ X, (R.filter (G.Adj i)).card at mon
  rw [sum_congr (show X=X from rfl) dr,sum_const,smul_eq_mul] at mon split
  omega

/- The charge of each column outside the common neighborhood and the star. -/
set_option maxHeartbeats 18000000 in
lemma trioColumn (G : SimpleGraph (Fin 25)) (W H Z T R : Finset (Fin 25)) (q : (Fin 25) → ℕ)
    (three : H.card=3) (ts : T ⊆ W \ H)
    (rs : R = (W \ H) \ (Z ∪ T))
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (none : ∀ z ∈ Z, (H.filter (G.Adj z)).card=0)
    (touch : ∀ t ∈ T, (H.filter (G.Adj t)).card=3) (four : ∀ t ∈ T, q t=4)
    (E : ℕ) (charge : ∀ h ∈ H, 5+E ≤ 2 * ∑ i ∈ W.filter (G.Adj h), (6-q i)) :
    ∀ h ∈ H, 5 + E ≤ 4*T.card + 2 * ∑ i ∈ R.filter (G.Adj h), (6-q i) := by
  intro h hh
  have decomp : W.filter (G.Adj h) = T ∪ R.filter (G.Adj h) := by
    ext i
    constructor
    · intro hi
      obtain ⟨iw,adj⟩ := mem_filter.mp hi
      by_cases it : i ∈ T
      · exact mem_union_left _ it
      have iz : i ∉ Z := fun p => by
        have pos : 0 < (H.filter (G.Adj i)).card := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,adj.symm⟩⟩
        have := none i p
        omega
      have ih : i ∉ H := fun p => free h hh i p adj
      rw [rs]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨iw,ih⟩,fun p => (mem_union.mp p).elim iz it⟩,adj⟩)
    · intro hi
      rcases mem_union.mp hi with it|ir
      · have eq : H.filter (G.Adj i) = H :=
          eq_of_subset_of_card_le (filter_subset _ _) (by rw [three,touch i it])
        exact mem_filter.mpr ⟨(mem_sdiff.mp (ts it)).1,
          (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [eq]; exact hh)).2.symm⟩
      · rw [rs] at ir
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp ir).1).1).1,(mem_filter.mp ir).2⟩
  have d : Disjoint T (R.filter (G.Adj h)) := disjoint_left.mpr fun i it ir => by
    rw [rs] at ir
    exact (mem_sdiff.mp (mem_filter.mp ir).1).2 (mem_union_right _ it)
  have c := charge h hh
  rw [decomp,sum_union d,sum_congr (show T=T from rfl) (show ∀ i ∈ T, 6-q i=2 from
    fun i hi => by rw [four i hi]),sum_const,smul_eq_mul] at c
  omega

set_option maxHeartbeats 18000000 in
lemma trioOneDeficit (G : SimpleGraph (Fin 25)) (H R : Finset (Fin 25)) (q : (Fin 25) → ℕ)
    (three : H.card=3) (one : ∀ x ∈ R, (H.filter (G.Adj x)).card=1)
    (F : ℕ) (small : F=1 ∨ F=3) (eq : ∑ i ∈ R, (6-q i) = F)
    (col : ∀ h ∈ H, 5+6+F ≤ 4*3+2*∑ i ∈ R.filter (G.Adj h), (6-q i)) :
    ∀ x ∈ R, 5 ≤ q x := by
  intro x hx
  have p := single_le_sum (f := fun i => 6-q i) (fun _ _ => Nat.zero_le _) hx
  rcases small with rfl|rfl
  · omega
  let m (h : (Fin 25)) := ∑ i ∈ R.filter (G.Adj h), (6-q i)
  have tot : ∑ h ∈ H, m h = 3 := by
    unfold m
    simp_rw [sum_filter]
    rw [sum_comm,← eq]
    apply sum_congr rfl
    intro i hi
    simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
    change (H.filter (G.Adj i)).card * _ = _
    rw [one i hi,one_mul]
  have pos : 0 < (H.filter (G.Adj x)).card := by rw [one x hx]; decide
  obtain ⟨h,hh⟩ := card_pos.mp pos
  obtain ⟨hm,xh⟩ := mem_filter.mp hh
  have lower := sum_le_sum (s := H.erase h) fun i hi =>
    show 1 ≤ m i by have := col i (mem_erase.mp hi).2; unfold m; omega
  rw [sum_const,smul_eq_mul,card_erase_of_mem hm,three] at lower
  have z := sum_erase_add _ m hm
  have xh' : 6-q x ≤ m h := single_le_sum (f := fun i => 6-q i) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨hx,xh.symm⟩)
  omega

/- Once the center has six forced neighbors, each remaining vertex sees
at least one leaf. Count incidences between the leaves and the remainder. -/
set_option maxHeartbeats 18000000 in
lemma trioFan (G : SimpleGraph (Fin 25)) (W H Z T R : Finset (Fin 25)) (v : (Fin 25))
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (hw : H ⊆ W) (zs : Z ⊆ W \ H) (ts : T ⊆ W \ H)
    (dis : Disjoint Z T) (rs : R = (W \ H) \ (Z ∪ T))
    (zero : ∀ z ∈ Z, (H.filter (G.Adj z)).card=0)
    (touch : ∀ t ∈ T, (H.filter (G.Adj t)).card=3) (four : ∀ t ∈ T, (W.filter (G.Adj t)).card=4)
    (vz : v ∈ Z) (star : ∀ u ∈ Z.erase v, G.Adj v u) (vt : ∀ t ∈ T, G.Adj v t)
    (full : Z.card + T.card = 7) (limit : (W.filter (G.Adj v)).card ≤ 6) :
    let U := Z.erase v
    (W.filter (G.Adj v)).card = 6 ∧ (∀ x ∈ R, 1 ≤ (U.filter (G.Adj x)).card) ∧
    (∀ u ∈ U, (R.filter (G.Adj u)).card + 1 = (W.filter (G.Adj u)).card) ∧
    (∀ x ∈ R, (R.filter (G.Adj x)).card + (U.filter (G.Adj x)).card + (H.filter (G.Adj x)).card = (W.filter (G.Adj x)).card) ∧
    (∀ u ∈ U, (W \ H).filter (G.Adj u) = insert v (R.filter (G.Adj u))) := by
  intro U
  have vw := (mem_sdiff.mp (zs vz)).1
  have us : U ⊆ Z := erase_subset _ _
  have rl : R ⊆ W \ H := by rw [rs]; exact sdiff_subset
  have rZ : Disjoint R Z := disjoint_left.mpr fun x hx xz => by
    rw [rs] at hx
    exact (mem_sdiff.mp hx).2 (mem_union_left _ xz)
  have rv : v ∉ R := fun h => disjoint_left.mp rZ h vz
  have cover : U ∪ T = W.filter (G.Adj v) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      rcases mem_union.mp hi with u|t
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (zs (us u))).1,star i u⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (ts t)).1,vt i t⟩
    · rw [card_union_of_disjoint (Disjoint.mono_left us dis)]
      unfold U
      rw [card_erase_of_mem vz]
      have := card_pos.mpr (show Z.Nonempty from ⟨v,vz⟩)
      omega
  have value : (W.filter (G.Adj v)).card = 6 := by
    rw [← cover,card_union_of_disjoint (Disjoint.mono_left us dis)]
    unfold U
    rw [card_erase_of_mem vz]
    have := card_pos.mpr (show Z.Nonempty from ⟨v,vz⟩)
    omega
  have nv (x : (Fin 25)) (hx : x ∈ R) : ¬ G.Adj v x := by
    intro e
    have h : x ∈ U ∪ T := cover ▸ mem_filter.mpr ⟨(mem_sdiff.mp (rl hx)).1,e⟩
    rw [rs] at hx
    exact (mem_sdiff.mp hx).2 (mem_union.mpr ((mem_union.mp h).imp_left (fun hu => us hu)))
  have nt (x : (Fin 25)) (hx : x ∈ R) (t : (Fin 25)) (ht : t ∈ T) : ¬ G.Adj x t := by
    intro e
    have le : ((W \ H).filter (G.Adj t)).card ≤ 1 := by
      have eq : ((W \ H).filter (G.Adj t)).card + (H.filter (G.Adj t)).card = (W.filter (G.Adj t)).card := by
        simp only [card_filter]
        exact sum_sdiff hw
      rw [four t ht,touch t ht] at eq
      omega
    have same : x = v := card_le_one.mp le x (mem_filter.mpr ⟨rl hx,e.symm⟩)
      v (mem_filter.mpr ⟨zs vz,(vt t ht).symm⟩)
    exact rv (same ▸ hx)
  have meet (x : (Fin 25)) (hx : x ∈ R) : 1 ≤ (U.filter (G.Adj x)).card := by
    obtain ⟨y,yw,vy,xy⟩ := common v vw x (mem_sdiff.mp (rl hx)).1 (fun e => rv (e ▸ hx)) (nv x hx)
    have hy : y ∈ U ∪ T := cover ▸ mem_filter.mpr ⟨yw,vy⟩
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(mem_union.mp hy).resolve_right (fun h => nt x hx y h xy),xy⟩⟩
  have leaves (u : (Fin 25)) (hu : u ∈ U) :
      (W \ H).filter (G.Adj u) = insert v (R.filter (G.Adj u)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨yl,uy⟩ := mem_filter.mp hy
      by_cases eq : y=v
      · exact mem_insert.mpr (Or.inl eq)
      have no : y ∉ Z ∪ T := fun h => by
        have e : G.Adj v y := (mem_union.mp h).elim
          (fun z => star y (mem_erase.mpr ⟨eq,z⟩)) (vt y)
        exact tri _ (is3Clique_triple_iff.mpr ⟨star u hu,e,uy⟩)
      rw [rs]
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨yl,no⟩,uy⟩))
    · intro hy
      rcases mem_insert.mp hy with rfl|h
      · exact mem_filter.mpr ⟨zs vz,(star u hu).symm⟩
      · exact mem_filter.mpr ⟨rl (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have eq (i : (Fin 25)) : ((W \ H).filter (G.Adj i)).card + (H.filter (G.Adj i)).card = (W.filter (G.Adj i)).card := by
    simp only [card_filter]
    exact sum_sdiff hw
  refine ⟨value,meet,?_,?_,leaves⟩
  · intro u hu
    have b := eq u
    rw [zero u (us hu),add_zero] at b
    rw [leaves u hu,card_insert_of_notMem (fun h => rv (mem_filter.mp h).1)] at b
    exact b
  · intro x hx
    have b : (W \ H).filter (G.Adj x) = (R ∪ U).filter (G.Adj x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨yl,xy⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨?_,xy⟩
        by_cases z : y ∈ Z
        · exact mem_union_right _ (mem_erase.mpr ⟨fun e => nv x hx (e ▸ xy.symm),z⟩)
        rw [rs]
        exact mem_union_left _ (mem_sdiff.mpr ⟨yl,fun h => (mem_union.mp h).elim z
          (fun t => nt x hx y t xy)⟩)
      · intro hy
        exact mem_filter.mpr ⟨union_subset rl (us.trans zs) (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    rw [← addDN G R U (Disjoint.mono_right us rZ),← eq x]
    exact congrArg (fun t : Finset (Fin 25) => t.card + (H.filter (G.Adj x)).card) b.symm

/- The high incidence budget restricts a star to three cases. -/
set_option maxHeartbeats 18000000 in
lemma hubScalar (z t n s E F e p B : ℕ)
    (size : n+z+t=19) (sumK : s+3*t=21)
    (big : 4 ≤ z) (thin : z+t ≤ 7) (has : 1 ≤ t)
    (price : 15+3*E ≤ 2*(6*t+p)) (ds : E=e+2*t+F)
    (maxP : p ≤ 2*F) (rest : p+2*n ≤ 2*s+F)
    (gain : 6*(z-1) ≤ B+e) (budget : 2*B+E=57) (bot : 5 ≤ E) :
    e ≤ 1 ∧ ((z=4 ∧ t=2) ∨ (z=5 ∧ t=2) ∨ (z=4 ∧ t=3)) := by
  have h : 15+3*e+F ≤ 6*t+4*(s-n) := by omega
  have eb : 3*e+11 ≤ 2*(z+t) := by omega
  omega

set_option maxHeartbeats 18000000 in
lemma noHub (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (three : H.card = 3)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7) (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (E B : ℕ) (bot : 5 ≤ E) (budget : 2*B+E=57)
    (charge : ∀ h ∈ H, 5+E ≤ 2 * ∑ i ∈ W.filter (G.Adj h), (6-(W.filter (G.Adj i)).card))
    (cap : ∀ A ⊆ W, (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    L.card = 19 → (∀ i ∈ L, 4 ≤ q i) → (∀ i ∈ L, q i ≤ 6) →
    (∑ i ∈ L, k i) = 21 → (∑ i ∈ L, (6-q i)) = E →
    15+3*E ≤ 2*(∑ i ∈ L, k i*(6-q i)) →
    (∀ i ∈ L, (∑ j ∈ L.filter (G.Adj i), (q j-2*k j)) ≤ B) →
    ∀ i ∈ L, q i=4 → k i ≠ 3 := by
  intro L q k size lo hi sumK deficit price gain a al qa ka
  let Z := L.filter fun i => k i = 0
  let T := L.filter fun i => q i = 4 ∧ k i = 3
  let S := L.filter fun i => q i = 6 ∧ k i = 3
  let R := L \ (Z ∪ T)
  have kh (i : (Fin 25)) (_ : i ∈ L) : k i ≤ 3 := (card_filter_le H (G.Adj i)).trans three.le
  obtain ⟨_,big,bound⟩ := trioCount L q k E _ size price lo hi kh sumK deficit rfl
  change 4 ≤ Z.card at big
  have has : T.Nonempty := ⟨a,mem_filter.mpr ⟨al,qa,ka⟩⟩
  obtain ⟨v,vz,star,vt,allT,thin⟩ := trioStar G W H hw three tri common lo hi big bound has
  change Z.card + T.card ≤ 7 at thin
  change v ∈ Z at vz
  let U := Z.erase v
  have zs : Z ⊆ L := filter_subset _ _
  have ts : T ⊆ L := filter_subset _ _
  have us : U ⊆ Z := erase_subset _ _
  have rs : R ⊆ L := sdiff_subset
  have none (z : (Fin 25)) (hz : z ∈ Z) : k z = 0 := (mem_filter.mp hz).2
  have touch (t : (Fin 25)) (ht : t ∈ T) : k t = 3 := (mem_filter.mp ht).2.2
  have four (t : (Fin 25)) (ht : t ∈ T) : q t = 4 := (mem_filter.mp ht).2.1
  have dis : Disjoint Z T := disjoint_left.mpr fun i iz it => by
    have := none i iz
    have := touch i it
    omega
  have ur : Disjoint U R := disjoint_left.mpr fun x xu xr =>
    (mem_sdiff.mp xr).2 (mem_union_left _ (us xu))
  have pos (i : (Fin 25)) (h : i ∈ R) : 1 ≤ k i := by
    by_contra! no
    exact (mem_sdiff.mp h).2 (mem_union_left _ (mem_filter.mpr ⟨rs h,by omega⟩))
  have small (i : (Fin 25)) (h : i ∈ R) : k i ≤ 2 := by
    have := kh i (rs h)
    by_contra! no
    exact (mem_sdiff.mp h).2 (mem_union_right _ (allT i (rs h) (by change k i=3; omega)))
  have ub (i : (Fin 25)) (h : i ∈ R) : q i ≤ 6 := hi i (rs h)
  let e := ∑ i ∈ Z, (6-q i)
  let F := ∑ i ∈ R, (6-q i)
  let p := ∑ i ∈ R, k i*(6-q i)
  let s := ∑ i ∈ R, k i
  have parts (f : (Fin 25) → ℕ) :
      (∑ i ∈ R, f i) + ((∑ i ∈ Z, f i) + ∑ i ∈ T, f i) = ∑ i ∈ L, f i := by
    rw [← sum_union dis]
    exact sum_sdiff (union_subset zs ts)
  have n : R.card+Z.card+T.card=19 := by
    have z := parts (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one,size] at z
    omega
  have sk : s + 3*T.card = 21 := by
    have z := parts k
    rw [sum_eq_zero none,sum_congr (show T=T from rfl) touch,sum_const,smul_eq_mul,sumK] at z
    unfold s
    omega
  have ds : E=e+2*T.card+F := by
    have z := parts (fun i => 6-q i)
    rw [sum_congr (show T=T from rfl) (show ∀ i ∈ T, 6-q i=2 from fun i h => by rw [four i h]),
        sum_const,smul_eq_mul,deficit] at z
    unfold e F
    omega
  have pay : 15+3*E ≤ 2*(6*T.card+p) := by
    have z := parts (fun i => k i*(6-q i))
    rw [sum_eq_zero (show ∀ i ∈ Z, k i*(6-q i) = 0 from fun i h => by rw [none i h,zero_mul]),
        sum_congr (show T=T from rfl) (show ∀ i ∈ T, k i*(6-q i)=6 from fun i h => by
          rw [four i h,touch i h]),sum_const,smul_eq_mul] at z
    unfold p
    omega
  have upper : p ≤ 2*F := by
    unfold p F
    rw [mul_sum]
    exact sum_le_sum fun i h => Nat.mul_le_mul_right _ (small i h)
  have rest : p+2*R.card ≤ 2*s+F := by
    have b := sum_le_sum (s := R) fun i h =>
      show k i*(6-q i)+2 ≤ 2*k i+(6-q i) by
        have := pos i h
        have := small i h
        have := lo i (rs h)
        rcases (show k i=1 ∨ k i=2 by omega) with eq|eq <;> rw [eq] <;> omega
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at b
    unfold p s F
    omega
  have un : U.card+1=Z.card := by unfold U; rw [card_erase_of_mem vz]; omega
  have um : (∑ i ∈ U, q i) + e + q v = 6*Z.card := by
    have z := sum_congr (show Z=Z from rfl) fun i hi' =>
      show q i+(6-q i)=6 by have := hi i (zs hi'); omega
    rw [sum_add_distrib,sum_const,smul_eq_mul] at z
    have b := sum_erase_add Z (fun i => q i) vz
    unfold U e
    omega
  have limit := hi v (zs vz)
  have cheap : 6*(Z.card-1) ≤ B+e := by
    have sub : U ⊆ L.filter (G.Adj v) := fun x hx => mem_filter.mpr ⟨zs (us hx),star x hx⟩
    have z := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le (q i-2*k i))).trans
      (gain v (zs vz))
    rw [sum_congr (show U=U from rfl) (show ∀ i ∈ U, q i-2*k i=q i from
      fun i h => by rw [none i (us h)]; simp)] at z
    change (∑ i ∈ U, q i) ≤ B at z
    omega
  obtain ⟨eb,cases⟩ := hubScalar Z.card T.card R.card s E F e p B n sk big thin
    (card_pos.mpr has) pay ds upper rest cheap budget bot
  have col := trioColumn G W H Z T R q three ts rfl free none touch four E charge
  have rich : Z.card+T.card=7 := by
    rcases cases with ⟨z,t⟩|c
    · exfalso
      apply noTwo G H R q k three (by omega) pos small (fun _ _ => rfl) (by unfold s at sk; omega)
      intro h hh
      have a := col h hh
      change 1+F ≤ _
      omega
    · omega
  obtain ⟨six,meet,links,other,leaves⟩ :=
    trioFan G W H Z T R v tri common hw zs ts dis rfl none touch four vz star vt rich limit
  change q v=6 at six
  have ind (i : (Fin 25)) (ix : i ∈ U) (j : (Fin 25)) (jx : j ∈ U) (ij : G.Adj i j) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨star i ix,star j jx,ij⟩)
  by_cases five : Z.card = 5
  · have mass : ∑ u ∈ U, q u = 24-e := by omega
    have fee (x : (Fin 25)) (hx : x ∈ R) (one : k x=1) : 3+3*e+2*(6-q x) ≤ F := by
      have z := sum_le_sum (s := R) fun i h =>
        show k i*(6-q i) + (if i=x then 6-q i else 0) ≤ 2*(6-q i) by
          split
          next eq => rw [eq,one]; omega
          next => rw [add_zero]; exact Nat.mul_le_mul_right _ (small i h)
      rw [sum_add_distrib,← mul_sum,sum_ite_eq' R x (fun i => 6-q i),if_pos hx] at z
      change p+(6-q x) ≤ 2*F at z
      omega
    have boundU : ∑ x ∈ R, (U.filter (G.Adj x)).card ≤ 20 := by
      rw [swapDN]
      have z := sum_congr (show U=U from rfl) links
      rw [sum_add_distrib,sum_const,smul_eq_mul] at z
      change (∑ u ∈ U, (R.filter (G.Adj u)).card) + U.card*1 = ∑ u ∈ U, q u at z
      omega
    exact noFive G W H R U q k e F B hw (us.trans zs) rs ur three (by omega) full free
      (fun i h => none i (us h)) ind (fun _ _ => rfl) (fun _ _ => rfl) ub meet
      (by unfold s at sk; omega) pos eb (by omega) mass fee cap boundU
  have fourZ : Z.card=4 := by omega
  have threeT : T.card=3 := by omega
  have allOne (x : (Fin 25)) (hx : x ∈ R) : k x=1 := by
    have z := sum_le_sum (s := R.erase x) fun y hy => pos y (mem_erase.mp hy).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at z
    have sum := sum_erase_add _ k hx
    have := pos x hx
    unfold s at sk
    omega
  have exactP : p = F := sum_congr rfl fun x h => by rw [allOne x h,one_mul]
  have enough (u : (Fin 25)) (hu : u ∈ U) (qu : q u=6) :
      26 ≤ B + ∑ i ∈ R.filter (G.Adj u), (6-q i) := by
    have z := gain u (zs (us hu))
    have out : v ∉ R.filter (G.Adj u) := fun h =>
      (mem_sdiff.mp (show v ∈ R from (mem_filter.mp h).1)).2 (mem_union_left _ vz)
    rw [leaves u hu,sum_insert out,six,none v vz] at z
    have b := sum_congr (show R.filter (G.Adj u) = R.filter (G.Adj u) from rfl) fun i h =>
      show (q i-2*k i)+(6-q i)=4 by
        have := ub i (mem_filter.mp h).1
        have := lo i (rs (mem_filter.mp h).1)
        rw [allOne i (mem_filter.mp h).1]
        omega
    have link : (R.filter (G.Adj u)).card + 1 = q u := links u hu
    rw [sum_add_distrib,sum_const,smul_eq_mul] at b
    omega
  have ez : e=0 := by
    by_contra! no
    obtain ⟨u,hu,qu⟩ : ∃ u ∈ U, q u=6 := by
      by_contra! all
      have z := sum_le_sum (s := U) fun u hu =>
        show q u ≤ 5 by have := hi u (zs (us hu)); have := all u hu; omega
      rw [sum_const,smul_eq_mul] at z
      omega
    have z := enough u hu qu
    have smallSum : (∑ i ∈ R.filter (G.Adj u), (6-q i)) ≤ F :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => Nat.zero_le _)
    omega
  have ok (u : (Fin 25)) (hu : u ∈ U) : q u=6 := by
    have z : 6-q u ≤ e := single_le_sum (f := fun i => 6-q i) (fun _ _ => Nat.zero_le _) (us hu)
    have := hi u (zs (us hu))
    omega
  have rangeF : F=1 ∨ F=3 := by omega
  have lb := trioOneDeficit G H R q three allOne F rangeF rfl (by
    intro h hh
    have := col h hh
    omega)
  exact noTwelve G W H R U q tri hw (us.trans zs) rs ur three (by omega) (by omega)
    full free (fun u hu => none u (us hu)) ind allOne (fun _ _ => rfl) lb ub meet links
    (fun x hx => by have z := other x hx; rw [show (H.filter (G.Adj x)).card=1 from allOne x hx] at z; exact z)
    (by change (∑ u ∈ U, q u)=18; omega) ok B F (by omega) rangeF rfl
    (fun u hu => enough u hu (ok u hu)) cap

/- Necessary patterns in the case of three independent high vertices. -/
set_option maxHeartbeats 18000000 in
lemma trioProfile (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 3 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let E := ∑ i ∈ L, (6-q i)
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    let T := (L.filter fun i => k i=3).card
    (∑ i ∈ W, q i) + E = 135 ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i = 6 ∧ k i ≤ 2)) ∧
    2*T + E = 15 ∧
    (∀ h ∈ H, 2 * (∑ i ∈ W.filter (G.Adj h), (6-q i)) = 5+E) ∧
    ((E=5 ∧ K ≤ 2) ∨ (E=7 ∧ 5*F+14*K ≤ 21) ∨
      (E=9 ∧ F+3*K ≤ 3) ∨ (E=11 ∧ F ≤ 1 ∧ K=0) ∨ (E=13 ∧ F=0 ∧ K=0)) := by
  intro H three free
  let q (i : (Fin 25)) := (W.filter (G.Adj i)).card
  let L := W \ H
  let f (i : (Fin 25)) := 7-q i
  let k (i : (Fin 25)) := (H.filter (G.Adj i)).card
  let r (i : (Fin 25)) := (L.filter (G.Adj i)).card
  let D := ∑ i ∈ L, f i
  let P := ∑ i ∈ L, k i * f i
  have sub : H ⊆ W := filter_subset _ _
  have sizes : L.card + H.card = 22 := (card_sdiff_add_card_eq_card sub).trans size
  have full (i : (Fin 25)) (hi : i ∈ H) : q i = 7 := (mem_filter.mp hi).2
  have low (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by
    obtain ⟨hw,h⟩ := mem_sdiff.mp hi
    have ne : q i ≠ 7 := fun h' => h (mem_filter.mpr ⟨hw,h'⟩)
    have ub : q i ≤ 7 := cap i hw
    omega
  have deg (i : (Fin 25)) : r i + k i = q i := by
    simp only [r,k,q,L,card_filter]
    exact sum_sdiff sub
  have floor : L.card ≤ D := by
    have t := sum_le_sum (s := L) fun i hi => show 1 ≤ f i by
      have := low i hi
      unfold f
      omega
    simpa only [sum_const,smul_eq_mul,mul_one] using t
  have ids (U : Finset (Fin 25)) (us : U ⊆ W) :
      (∑ i ∈ U, q i) + (∑ i ∈ U, f i) = U.card*7 := by
    rw [← sum_add_distrib]
    have t := sum_congr (show U = U from rfl) fun i hi =>
      show q i + f i = 7 from Nat.add_sub_of_le (cap i (us hi))
    rw [t,sum_const,smul_eq_mul]
  have whole : (∑ i ∈ W, q i) + D = 154 := by
    have a := ids W (Subset.rfl)
    have b : ∑ i ∈ H, f i = 0 := sum_eq_zero fun i hi => by simp [f,full i hi]
    have z : D = ∑ i ∈ W, f i := by
      have t := sum_sdiff sub (f := f)
      rw [b,add_zero] at t
      exact t
    rw [z,a,size]
  have charge (i : (Fin 25)) (hi : i ∈ H) :
      D ≤ 2 * ∑ j ∈ W.filter (G.Adj i), f j := by
    have a := ids (W.filter (G.Adj i)) (filter_subset _ _)
    have b := score i (sub hi) (full i hi)
    change 56 + 2 * (∑ j ∈ W.filter (G.Adj i), q j) ≤ ∑ j ∈ W, q j at b
    rw [show (W.filter (G.Adj i)).card = 7 from full i hi] at a
    omega
  have exchange : (∑ i ∈ H, ∑ j ∈ W.filter (G.Adj i), f j) = P := by
    have z : ∑ j ∈ H, k j * f j = 0 := sum_eq_zero fun j hj => by simp [f,full j hj]
    have eq : P = ∑ j ∈ W, k j * f j := by
      have t := sum_sdiff sub (f := fun j => k j * f j)
      rw [z,add_zero] at t
      exact t
    rw [eq]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [G.adj_comm _ j, ← sum_filter, sum_const, smul_eq_mul]
    rfl
  have lower := sum_le_sum charge
  rw [sum_const,smul_eq_mul,← mul_sum,exchange] at lower
  have kh (i : (Fin 25)) (_ : i ∈ L) : k i ≤ H.card := card_filter_le _ _
  have cross : (∑ i ∈ L, k i) = 7*H.card := by
    have z : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have u := countInside G W H sub
    change (∑ i ∈ L, k i) + _ = ∑ i ∈ H, q i at u
    rw [z,add_zero,sum_congr (show H = H from rfl) full,sum_const,smul_eq_mul,mul_comm] at u
    exact u
  let gain := fun i => ∑ j ∈ L.filter (G.Adj i), (q j - 2*k j)
  have balance : (∑ i ∈ L, r i * (q i-2*k i)) = ∑ i ∈ L, gain i := by
    unfold gain
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [G.adj_comm _ j,← sum_filter,sum_const,smul_eq_mul]
    rfl
  have little (i : (Fin 25)) (hi : i ∈ L) : 14 * H.card + 2*gain i + D ≤ 119 := by
    have u : 14 * H.card + 2*gain i + 34 < ∑ j ∈ W, q j :=
      move G W H (L.filter (G.Adj i)) sub (filter_subset _ _) full free
        (fun x hx y hy e => tri _ (is3Clique_triple_iff.mpr
          ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,e⟩)) hard
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < L.card by omega)
  have smallGain := little i hi
  let B := (119-14*H.card-D)/2
  have lim (j : (Fin 25)) (hj : j ∈ L) : gain j ≤ B := by
    have := little j hj
    unfold B
    omega
  have hiB : 14*H.card+2*B+D ≤ 119 := by unfold B; omega
  have loB : 118 ≤ 14*H.card+2*B+D := by unfold B; omega
  have reach (i : (Fin 25)) (hi : i ∈ L) : gain i + 2*min 2 (3-k i) ≤ 6*r i :=
    reliefThree G W H sub three free common low i hi
  obtain ⟨m,hm⟩ := twice G W
  change (∑ i ∈ W, q i) = 2*m at hm
  rw [three] at lower cross hiB loB
  have n : L.card = 19 := by omega
  let E := ∑ i ∈ L, (6-q i)
  let C := ∑ i ∈ L, k i*(6-q i)
  have botdef (i : (Fin 25)) (hi : i ∈ L) : f i = 1+(6-q i) := by
    have := low i hi
    unfold f
    omega
  have de : D = 19+E := by
    unfold D E
    rw [sum_congr (show L=L from rfl) botdef,sum_add_distrib,sum_const,smul_eq_mul,n,mul_one]
  have cp : P = 21+C := by
    have z := sum_congr (show L=L from rfl) fun i hi =>
      show k i*f i = k i + k i*(6-q i) by rw [botdef i hi,Nat.mul_add,mul_one]
    rw [sum_add_distrib,cross] at z
    exact z
  have bet : 2*B+E=57 := by omega
  have pay : 15+3*E ≤ 2*C := by omega
  have lb (i : (Fin 25)) (h : i ∈ L) : 4 ≤ q i := minimum i (mem_sdiff.mp h).1
  have kc (i : (Fin 25)) (h : i ∈ L) : k i ≤ 3 := (kh i h).trans three.le
  have bot := (trioCount L q k E C n pay lb low kc cross rfl rfl).1
  have ch (h : (Fin 25)) (hh : h ∈ H) :
      (∑ i ∈ W.filter (G.Adj h), f i) = 7 + ∑ i ∈ W.filter (G.Adj h), (6-q i) := by
    have t := sum_congr (show W.filter (G.Adj h)=W.filter (G.Adj h) from rfl) fun i hi =>
      botdef i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
        fun ih => free h hh i ih (mem_filter.mp hi).2⟩)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,
        show (W.filter (G.Adj h)).card=7 from full h hh] at t
    exact t
  have ch' (h : (Fin 25)) (hh : h ∈ H) :
      5+E ≤ 2*(∑ i ∈ W.filter (G.Adj h), (6-q i)) := by
    have a := charge h hh
    rw [ch h hh] at a
    omega
  have cutlim (A : Finset (Fin 25)) (asub : A ⊆ W) : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B := by
    let c : (Fin 25) → Bool := fun x => decide (x ∈ A)
    have a : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0 :=
      lt_of_not_ge fun h => hard ⟨c,h⟩
    have b := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W A asub
    change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      2*(∑ j ∈ W \ A, (A.filter (G.Adj j)).card) = ∑ i ∈ W, q i at b
    omega
  have absent := noHub G W H sub three tri common full free E B bot bet ch' cutlim n lb low cross rfl pay lim
  obtain ⟨_,eq,types,rows⟩ := trioBudget L q k r gain E C B n bot bet pay lb low deg kc cross
    rfl rfl balance lim reach absent
  let T := (L.filter fun i => k i=3).card
  have td : 2*T + E = 15 := by
    have z := sum_congr (show L=L from rfl) fun i h =>
      show k i*(6-q i) = 2*(6-q i)+(if k i=3 then 1 else 0) by
        have ty := types i h
        have := kc i h
        rcases ty with h1|h2|h3
        · rw [h1.2]; simp
        · rcases (show k i=2 ∨ k i=3 by omega) with u|u <;> rw [h2.1,u] <;> decide
        · rw [h3.1,if_neg (show k i ≠ 3 by omega)]
          simp
    rw [sum_add_distrib,← mul_sum,← card_filter] at z
    change C = 2*E + T at z
    omega
  have bycol (h : (Fin 25)) (hh : h ∈ H) : 2*(∑ i ∈ W.filter (G.Adj h), (6-q i)) = 5+E := by
    let f' (j : (Fin 25)) := ∑ i ∈ W.filter (G.Adj j), f i
    have z := sum_le_sum (s := H.erase h) fun j hj => charge j (mem_erase.mp hj).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hh,three,← mul_sum] at z
    have t := sum_erase_add H f' hh
    unfold f' at t
    rw [exchange,ch h hh] at t
    have := ch' h hh
    omega
  change (∑ i ∈ W, q i) + E = 135 ∧ _
  refine ⟨by omega,?_,td,bycol,rows⟩
  intro i h
  have ty := types i h
  have := kc i h
  change (q i=4 ∧ k i=2) ∨ (q i=5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨ (q i=6 ∧ k i ≤ 2)
  omega

/- The charge in each column forces even incidence of type (5,2).
In particular there cannot be a unique low vertex of this type. -/
set_option maxHeartbeats 18000000 in
lemma tripleRows (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (three : H.card=3)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let E := ∑ i ∈ L, (6-q i)
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    let T := (L.filter fun i => k i=3).card
    let D := (L.filter fun i => q i=4).card
    (∀ i ∈ L, (q i=4 ∧ k i=2) ∨ (q i=5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i=6 ∧ k i ≤ 2)) →
    2*T+E=15 →
    (∀ h ∈ H, 2*(∑ i ∈ W.filter (G.Adj h), (6-q i)) = 5+E) →
    ((E=5 ∧ K ≤ 2) ∨ (E=7 ∧ 5*F+14*K ≤ 21) ∨
      (E=9 ∧ F+3*K ≤ 3) ∨ (E=11 ∧ F ≤ 1 ∧ K=0) ∨ (E=13 ∧ F=0 ∧ K=0)) →
    ((E=5 ∧ T=5 ∧ D=0 ∧ F=0 ∧ K ≤ 2) ∨
     (E=7 ∧ T=4 ∧ D=0 ∧ F=3 ∧ K=0) ∨
     (E=9 ∧ T=3 ∧ D=3 ∧ F=0 ∧ K ≤ 1) ∨
     (E=9 ∧ T=3 ∧ D=2 ∧ F=2 ∧ K=0) ∨
     (E=13 ∧ T=1 ∧ D=6 ∧ F=0 ∧ K=0)) := by
  intro L q k E F K T D types et col cases
  let Y := L.filter fun i => q i=5 ∧ k i=2
  let J := L.filter fun i => k i=3
  have eq (A : Finset (Fin 25)) (sub : A ⊆ L) :
      (∑ i ∈ A, (6-q i)) = 2*(A.filter fun i => q i=4).card +
        (A.filter fun i => q i=5 ∧ k i=2).card + (A.filter fun i => k i=3).card := by
    simp only [card_filter,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := types i (sub hi)
    split_ifs <;> omega
  have sum : E=2*D+F+T := eq L Subset.rfl
  have ne : F ≠ 1 := by
    intro single
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by change 0 < F; omega)
    obtain ⟨xl,qx,kx⟩ := mem_filter.mp hx
    obtain ⟨h,hm⟩ := card_pos.mp (show 0 < (H.filter (G.Adj x)).card by change 0 < k x; omega)
    obtain ⟨hh,xh⟩ := mem_filter.mp hm
    let A := W.filter (G.Adj h)
    have sub : A ⊆ L := fun i hi => mem_sdiff.mpr
      ⟨(mem_filter.mp hi).1,fun ih => free h hh i ih (mem_filter.mp hi).2⟩
    have f : (A.filter fun i => q i=5 ∧ k i=2).card=1 := by
      have le : A.filter (fun i => q i=5 ∧ k i=2) ⊆ Y := filter_subset_filter _ sub
      have hi := card_le_card le
      have p : 0 < (A.filter fun i => q i=5 ∧ k i=2).card := card_pos.mpr
        ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp xl).1,xh.symm⟩,qx,kx⟩⟩
      change Y.card=1 at single
      omega
    have j : A.filter (fun i => k i=3) = J := by
      refine Subset.antisymm (filter_subset_filter _ sub) ?_
      intro i hi
      obtain ⟨il,ki⟩ := mem_filter.mp hi
      have allH : H.filter (G.Adj i) = H := eq_of_subset_of_card_le (filter_subset _ _)
        (by change H.card ≤ k i; omega)
      have adj := (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [allH]; exact hh)).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp il).1,adj.symm⟩,ki⟩
    have c : 2*(∑ i ∈ A, (6-q i))=5+E := col h hh
    rw [eq A sub,f,j] at c
    have jt : J.card = T := rfl
    omega
  rcases cases with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · left
    omega
  · right; left
    have z : F=3 := by
      have : 0 ≤ D := Nat.zero_le _
      by_cases t : F ≤ 1
      · have : F=0 := by omega
        omega
      by_cases u : D=0 <;> omega
    omega
  · right; right
    by_cases t : F=0
    · left; omega
    · right; left; omega
  · have : F=0 := by omega
    omega
  · right; right; right; right
    omega

/- Necessary patterns in the case of three independent high vertices. -/
set_option maxHeartbeats 18000000 in
lemma trioFinal (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 3 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let E := ∑ i ∈ L, (6-q i)
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    let T := (L.filter fun i => k i=3).card
    let D := (L.filter fun i => q i=4).card
    (∑ i ∈ W, q i) + E = 135 ∧
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i = 6 ∧ k i ≤ 2)) ∧
    2*T + E = 15 ∧
    (∀ h ∈ H, 2 * (∑ i ∈ W.filter (G.Adj h), (6-q i)) = 5+E) ∧
    ((E=5 ∧ T=5 ∧ D=0 ∧ F=0 ∧ K ≤ 2) ∨
     (E=7 ∧ T=4 ∧ D=0 ∧ F=3 ∧ K=0) ∨
     (E=9 ∧ T=3 ∧ D=3 ∧ F=0 ∧ K ≤ 1) ∨
     (E=9 ∧ T=3 ∧ D=2 ∧ F=2 ∧ K=0) ∨
     (E=13 ∧ T=1 ∧ D=6 ∧ F=0 ∧ K=0)) := by
  intro H three free
  obtain ⟨total,types,et,col,rows⟩ := trioProfile G W size tri common minimum cap score hard three free
  exact ⟨total,types,et,col,tripleRows G W H three free types et col rows⟩

/- A pair of nonadjacent vertices that dominates the zero set. -/
set_option maxHeartbeats 18000000 in
lemma pairBound (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (B : ℕ) (tri : G.CliqueFree 3)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → 6*A.card+6 ≤ B+2*(A.filter (G.Adj w)).card)
    (x y : (Fin 25)) (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (dom : ∀ i ∈ Z, i ≠ x → i ≠ y → G.Adj x i ∨ G.Adj y i) :
    3*Z.card ≤ B ∧ (Z.card=8 → B≤26 → 3 ≤ (Z.filter (G.Adj x)).card ∧ 3 ≤ (Z.filter (G.Adj y)).card) := by
  let A := Z.filter (G.Adj x)
  let C := Z.filter (G.Adj y)
  have ac : A ∪ C = (Z.erase x).erase y := by
    ext i
    simp only [A,C,mem_union,mem_filter,mem_erase]
    constructor
    · rintro (⟨h,e⟩|⟨h,e⟩)
      · exact ⟨fun t => no (t ▸ e),e.ne',h⟩
      · exact ⟨e.ne',fun t => no (t ▸ e.symm),h⟩
    · rintro ⟨iy,ix,h⟩
      exact (dom i h ix iy).imp (fun v => ⟨h,v⟩) (fun v => ⟨h,v⟩)
  have a := card_union_add_card_inter A C
  rw [ac,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx] at a
  have two := card_pos.mpr (show (Z.erase x).Nonempty from ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩⟩)
  rw [card_erase_of_mem hx] at two
  have cost (i j : (Fin 25)) (hj : j ∈ Z) (ij : ¬ G.Adj i j) :
      6*(Z.filter (G.Adj i)).card + 6 ≤
      B + 2*((Z.filter (G.Adj i)) ∩ (Z.filter (G.Adj j))).card := by
    have t := test (Z.filter (G.Adj i)) (filter_subset _ _)
      (fun u hu v hv uv => tri _ (is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,uv⟩)) j hj (fun h => ij (mem_filter.mp h).2)
    have e : (Z.filter (G.Adj i)).filter (G.Adj j) =
        Z.filter (G.Adj i) ∩ Z.filter (G.Adj j) := by
      ext u
      simp only [mem_inter,mem_filter]
      tauto
    rwa [e] at t
  have u : 6*A.card+6 ≤ B+2*(A ∩ C).card := cost x y hy no
  have v : 6*C.card+6 ≤ B+2*(C ∩ A).card := cost y x hx (fun e => no e.symm)
  rw [inter_comm C A] at v
  change 3*Z.card ≤ B ∧ (Z.card=8 → B≤26 → 3 ≤ A.card ∧ 3 ≤ C.card)
  omega

/- Local switching and a whole-set cut force even degrees. -/
set_option maxHeartbeats 18000000 in
lemma zeroEven (G : SimpleGraph (Fin 25)) (Z S : Finset (Fin 25)) (B : ℕ) (tri : G.CliqueFree 3)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → 6*A.card+6 ≤ B+2*(A.filter (G.Adj w)).card)
    (budget : ∀ i ∈ Z, 6*(Z.filter (G.Adj i)).card + 4*(S.filter (G.Adj i)).card ≤ B)
    (whole : 6*Z.card ≤ B + ∑ i ∈ Z, (Z.filter (G.Adj i)).card)
    (cases : (B=22 ∧ Z.card=6 ∧ 28 ≤ ∑ i ∈ Z, ((Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card)) ∨
      (B=24 ∧ (Z.card=7 ∨ Z.card=8) ∧ 3*Z.card+12 ≤ ∑ i ∈ Z, ((Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card))) :
    False := by
  let d := fun i => (Z.filter (G.Adj i)).card
  let s := fun i => (S.filter (G.Adj i)).card
  have upper := sum_le_sum budget
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul] at upper
  simp only [sum_add_distrib] at cases
  have lim : B=24 ∧ (Z.card=7 ∨ Z.card=8) ∧ (∑ i ∈ Z, d i)+24=6*Z.card ∧
      6*(∑ i ∈ Z, d i)+4*(∑ i ∈ Z, s i) = Z.card*B := by
    unfold d s
    rcases cases with ⟨h,n,u⟩|⟨h,n,u⟩ <;> rw [h] at upper ⊢ <;> omega
  obtain ⟨b,n,tot,tight⟩ := lim
  have even (i : (Fin 25)) (hi : i ∈ Z) : d i ≤ 2 ∨ d i = 4 := by
    have q := sum_le_sum (s := Z.erase i) fun j hj => budget j (mem_erase.mp hj).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem hi,b] at q
    have t := sum_erase_add Z (fun j => 6*d j+4*s j) hi
    rw [sum_add_distrib (s := Z),← mul_sum,← mul_sum,tight,b] at t
    have w : 6*d i+4*s i ≤ B := budget i hi
    change (∑ j ∈ Z.erase i, (6*d j+4*s j)) ≤ _ at q
    omega
  obtain ⟨x,hx,large⟩ : ∃ x ∈ Z, 2 < d x := by
    by_contra! h
    have k := sum_le_sum h
    rw [sum_const,smul_eq_mul] at k
    omega
  let A := Z.filter (G.Adj x)
  have four : A.card = 4 := (even x hx).resolve_left (by omega)
  have sub : A ⊆ Z := filter_subset _ _
  have ind (i : (Fin 25)) (hi : i ∈ A) (j : (Fin 25)) (hj : j ∈ A) (ij : G.Adj i j) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)
  have high (i : (Fin 25)) (hi : i ∈ Z \ A) : 4 ≤ d i ∧ 3 ≤ (A.filter (G.Adj i)).card := by
    obtain ⟨iz,ia⟩ := mem_sdiff.mp hi
    have t := test A sub ind i iz ia
    rw [four] at t
    have le : (A.filter (G.Adj i)).card ≤ d i := card_le_card (filter_subset_filter _ sub)
    have := even i iz
    omega
  have out := sum_le_sum (s := Z \ A) fun i hi => (high i hi).1
  have into := sum_le_sum (s := Z \ A) fun i hi => (high i hi).2
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,four] at out into
  have z : ∑ i ∈ A, (A.filter (G.Adj i)).card = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  have e := countInside G Z A sub
  rw [z,add_zero] at e
  change (∑ i ∈ Z \ A, (A.filter (G.Adj i)).card) = ∑ i ∈ A, d i at e
  have := sum_sdiff sub (f := d)
  omega

/- The top row splits into two independent halves. -/
set_option maxHeartbeats 18000000 in
lemma zeroTop (G : SimpleGraph (Fin 25)) (Z S : Finset (Fin 25)) (tri : G.CliqueFree 3)
    (n : Z.card=8)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → 6*A.card+6 ≤ 26+2*(A.filter (G.Adj w)).card)
    (budget : ∀ i ∈ Z, 6*(Z.filter (G.Adj i)).card + 4*(S.filter (G.Adj i)).card ≤ 26)
    (whole : 6*Z.card ≤ 26 + ∑ i ∈ Z, (Z.filter (G.Adj i)).card)
    (total : (∑ i ∈ Z, ((Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card)) = 38)
    (high : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      18*A.card+24 ≤ 3*26+2*∑ i ∈ A, (S.filter (G.Adj i)).card)
    (partner : ∀ x ∈ Z, (Z.filter (G.Adj x)).card + (S.filter (G.Adj x)).card < 6 →
      ∃ y ∈ Z, x ≠ y ∧ ¬ G.Adj x y ∧
        ∀ i ∈ Z, i ≠ x → i ≠ y → G.Adj x i ∨ G.Adj y i) : False := by
  have low (i : (Fin 25)) (hi : i ∈ Z) (small : (Z.filter (G.Adj i)).card + (S.filter (G.Adj i)).card < 6) :
      3 ≤ (Z.filter (G.Adj i)).card := by
    obtain ⟨j,hj,ne,no,dom⟩ := partner i hi small
    exact ((pairBound G Z 26 tri test i j hi hj ne no dom).2 n le_rfl).1
  obtain ⟨x,hx,small⟩ : ∃ x ∈ Z, (Z.filter (G.Adj x)).card + (S.filter (G.Adj x)).card < 6 := by
    by_contra! h
    have u := sum_le_sum h
    rw [sum_const,smul_eq_mul,n,total] at u
    omega
  obtain ⟨y,hy,ne,no,dom⟩ := partner x hx small
  have clash (u i j : (Fin 25)) (ui : G.Adj u i) (uj : G.Adj u j) (ij : G.Adj i j) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨ui,uj,ij⟩)
  have apart (i : (Fin 25)) (hi : i ∈ Z) (xi : G.Adj x i) (yi : G.Adj y i) : False := by
    have eq : Z.filter (G.Adj i) = {x,y} := by
      ext j
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hj,ij⟩
        by_contra! bad
        rcases dom j hj bad.1 bad.2 with xj|yj
        · exact clash x i j xi xj ij
        · exact clash y i j yi yj ij
      · rintro (rfl|rfl)
        · exact ⟨hx,xi.symm⟩
        · exact ⟨hy,yi.symm⟩
    have two : (Z.filter (G.Adj i)).card = 2 := by rw [eq,card_pair ne]
    have := budget i hi
    have := low i hi (by omega)
    omega
  let A := insert y (Z.filter (G.Adj x))
  have az : A ⊆ Z := insert_subset hy (filter_subset _ _)
  have independent (u v : (Fin 25))
      (ex : ∀ i ∈ Z, G.Adj u i → G.Adj v i → False) :
      ∀ i ∈ insert v (Z.filter (G.Adj u)), ∀ j ∈ insert v (Z.filter (G.Adj u)), ¬ G.Adj i j := by
    intro i im j jm ij
    rcases mem_insert.mp im with rfl|hi <;> rcases mem_insert.mp jm with rfl|hj
    · exact ij.ne rfl
    · exact ex j (mem_filter.mp hj).1 (mem_filter.mp hj).2 ij
    · exact ex i (mem_filter.mp hi).1 (mem_filter.mp hi).2 ij.symm
    · exact clash u i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 ij
  have sub : Z \ A ⊆ insert x (Z.filter (G.Adj y)) := by
    intro i hi
    obtain ⟨iz,ia⟩ := mem_sdiff.mp hi
    by_cases e : i=x
    · exact mem_insert.mpr (.inl e)
    have iy : i≠y := fun h => ia (mem_insert.mpr (.inl h))
    have yi := (dom i iz e iy).resolve_left (fun t => ia (mem_insert.mpr (.inr (mem_filter.mpr ⟨iz,t⟩))))
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨iz,yi⟩))
  have u := high A az (independent x y apart)
  have v := high (Z \ A) sdiff_subset (fun i hi j hj =>
    independent y x (fun w hw yw xw => apart w hw xw yw)
      i (sub hi) j (sub hj))
  have h := card_sdiff_add_card_eq_card az
  have g := sum_sdiff az (f := fun i => (S.filter (G.Adj i)).card)
  rw [sum_add_distrib] at total
  omega

/- Cut inequalities on vertices with no high neighbors. -/
set_option maxHeartbeats 18000000 in
lemma zeroCuts (G : SimpleGraph (Fin 25)) (W H Z S : Finset (Fin 25)) (B : ℕ)
    (hw : H ⊆ W) (three : H.card=3) (tri : G.CliqueFree 3)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (zs : Z ⊆ W \ H) (ss : S ⊆ W \ H)
    (zero : ∀ i ∈ Z, (H.filter (G.Adj i)).card=0) (one : ∀ i ∈ S, (H.filter (G.Adj i)).card=1)
    (zdeg : ∀ i ∈ Z, (W.filter (G.Adj i)).card=6) (sdeg : ∀ i ∈ S, (W.filter (G.Adj i)).card=6)
    (cap : ∀ A ⊆ W, (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B) :
    (∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → 6*A.card+6 ≤ B+2*(A.filter (G.Adj w)).card) ∧
    (∀ i ∈ Z, 6*(Z.filter (G.Adj i)).card + 4*(S.filter (G.Adj i)).card ≤ B) ∧
    6*Z.card ≤ B + (∑ i ∈ Z, (Z.filter (G.Adj i)).card) ∧
    (∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      18*A.card+4*S.card ≤ 3*B+2*∑ i ∈ A, (S.filter (G.Adj i)).card) := by
  have base (A : Finset (Fin 25)) (az : A ⊆ Z) :
      (∑ j ∈ W \ (H ∪ A), ((H ∪ A).filter (G.Adj j)).card) + (∑ i ∈ A, (A.filter (G.Adj i)).card) = 21 + 6*A.card := by
    have dis : Disjoint H A := disjoint_left.mpr fun i ih ia => (mem_sdiff.mp (zs (az ia))).2 ih
    have z : (∑ i ∈ A, (H.filter (G.Adj i)).card) = 0 := sum_eq_zero fun i hi => zero i (az hi)
    have u : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have a : ∀ i ∈ A, (W.filter (G.Adj i)).card = 6 := fun i hi => zdeg i (az hi)
    have e : (∑ j ∈ W \ (H ∪ A), ((H ∪ A).filter (G.Adj j)).card) + (∑ i ∈ H ∪ A, ((H ∪ A).filter (G.Adj i)).card) =
        ∑ i ∈ H ∪ A, (W.filter (G.Adj i)).card := countInside G W _ (union_subset hw (az.trans (zs.trans sdiff_subset)))
    rw [sum_union dis,sum_union dis,sum_congr (show H=H from rfl) full,
      sum_congr (show A=A from rfl) a,sum_const,sum_const,smul_eq_mul,smul_eq_mul,three] at e
    generalize (∑ j ∈ W \ (H ∪ A), ((H ∪ A).filter (G.Adj j)).card) = t at e ⊢
    simp_rw [addDN G H A dis,sum_add_distrib,swapDN G H A,z,u] at e
    omega
  have extend (A : Finset (Fin 25)) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
      (Y : Finset (Fin 25)) (ys : Y ⊆ W \ H) (sep : Disjoint A Y)
      (indY : ∀ i ∈ Y, ∀ j ∈ Y, ¬ G.Adj i j) (k : ℕ)
      (inc : ∀ i ∈ Y, (H.filter (G.Adj i)).card=k) (deg : ∀ i ∈ Y, (W.filter (G.Adj i)).card=6) :
      6*A.card+6*Y.card ≤ B + 2*(Y.card*k + ∑ i ∈ Y, (A.filter (G.Adj i)).card) := by
    have dis : Disjoint H A := disjoint_left.mpr fun i ih ia => (mem_sdiff.mp (zs (az ia))).2 ih
    have dh : Disjoint H Y := disjoint_left.mpr fun i ih iy => (mem_sdiff.mp (ys iy)).2 ih
    have aw := union_subset hw (az.trans (zs.trans sdiff_subset))
    have yw := ys.trans sdiff_subset
    have e := addFree G W (H ∪ A) Y aw yw (disjoint_union_left.mpr ⟨dh,sep⟩) indY
    have a := base A az
    have u : (∑ i ∈ A, (A.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
    have v := cap _ (union_subset aw yw)
    have c := sum_congr (show Y=Y from rfl) (fun i _ => addDN G H A dis i)
    rw [c,sum_add_distrib,sum_congr (show Y=Y from rfl) inc,sum_congr (show Y=Y from rfl) deg,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul] at e
    omega
  have use (A : Finset (Fin 25)) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
      (Y : Finset (Fin 25)) (ys : Y ⊆ S) (indY : ∀ i ∈ Y, ∀ j ∈ Y, ¬ G.Adj i j) :
      6*A.card+4*Y.card ≤ B+2*∑ i ∈ Y, (A.filter (G.Adj i)).card := by
    have dis : Disjoint A Y := disjoint_left.mpr fun i ia iy => by
      have := zero i (az ia)
      have := one i (ys iy)
      omega
    have e := extend A az ind Y (ys.trans ss) dis indY 1 (fun i hi => one i (ys hi))
      (fun i hi => sdeg i (ys hi))
    omega
  have nb (x : (Fin 25)) (X : Finset (Fin 25)) (i : (Fin 25)) (hi : i ∈ X.filter (G.Adj x))
      (j : (Fin 25)) (hj : j ∈ X.filter (G.Adj x)) (ij : G.Adj i j) : False :=
    tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)
  refine ⟨?_,?_,?_,?_⟩
  · intro A az ind w wz wa
    have e := extend A az ind {w} (singleton_subset_iff.mpr (zs wz))
      (disjoint_singleton_right.mpr wa) (by simp) 0 (by simpa using zero w wz) (by simpa using zdeg w wz)
    simpa using e
  · intro i _
    let A := Z.filter (G.Adj i)
    let Y := S.filter (G.Adj i)
    have e := use A (filter_subset _ _) (nb i Z) Y (filter_subset _ _) (nb i S)
    have t : (∑ j ∈ Y, (A.filter (G.Adj j)).card) = 0 := sum_eq_zero fun j hj =>
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun u hu ju =>
        tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hj).2,(mem_filter.mp hu).2,ju⟩))
    rw [t,mul_zero,add_zero] at e
    exact e
  · have := base Z Subset.rfl
    have := cap _ (union_subset hw (zs.trans sdiff_subset))
    omega
  · intro A az ind
    have e := sum_le_sum (s := H) fun h _ =>
      use A az ind (S.filter (G.Adj h)) (filter_subset _ _) (nb h S)
    have count : (∑ h ∈ H, (S.filter (G.Adj h)).card) = S.card := by
      rw [swapDN,sum_congr (show S=S from rfl) one,sum_const,smul_eq_mul,mul_one]
    have links : (∑ h ∈ H, ∑ i ∈ S.filter (G.Adj h), (A.filter (G.Adj i)).card) = ∑ i ∈ A, (S.filter (G.Adj i)).card := by
      rw [swapDN G A S]
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
      rw [show (H.filter (G.Adj i)).card=1 from one i hi,one_mul]
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      three,← mul_sum,← mul_sum,count,links] at e
    omega

/- The two low neighbors of every triple dominate the zero set. -/
set_option maxHeartbeats 18000000 in
lemma zeroLinks (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (three : H.card=3)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let k := fun i => (H.filter (G.Adj i)).card
    let q := fun i => (W.filter (G.Adj i)).card
    let Z := L.filter fun i => k i=0
    (∀ i ∈ L, k i=3 → q i=5) →
    (∀ i ∈ L, k i=2 → (Z.filter (G.Adj i)).card + 3 ≤ q i) ∧
    (∀ i ∈ L, k i=3 → (Z.filter (G.Adj i)).card = 2 ∧
      ∀ x ∈ Z, G.Adj i x → ∃ y ∈ Z, x ≠ y ∧ ¬ G.Adj x y ∧
        ∀ j ∈ Z, j ≠ x → j ≠ y → G.Adj x j ∨ G.Adj y j) := by
  intro L k q Z val
  have part (i : (Fin 25)) : (L.filter (G.Adj i)).card + k i = q i := by
    simp only [k,q,L,card_filter]
    exact sum_sdiff hw
  have none (i : (Fin 25)) (hi : i ∈ Z) (h : (Fin 25)) (hh : h ∈ H) (ih : G.Adj i h) : False := by
    have a : k i = 0 := (mem_filter.mp hi).2
    have b : 0 < k i := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,ih⟩⟩
    omega
  constructor
  · intro i hi two
    have a : H.filter (G.Adj i) ⊂ H := by
      refine ⟨filter_subset _ _,?_⟩
      intro bad
      have u : H.card ≤ k i := card_le_card bad
      omega
    obtain ⟨h,hh,non⟩ := exists_of_ssubset a
    obtain ⟨j,hj,ij,hj'⟩ := common i (mem_sdiff.mp hi).1 h (hw hh)
      (fun e => (mem_sdiff.mp hi).2 (e ▸ hh)) (fun t => non (mem_filter.mpr ⟨hh,t⟩))
    have le : (Z.filter (G.Adj i)).card < (L.filter (G.Adj i)).card := by
      apply card_lt_card
      refine ⟨filter_subset_filter _ (filter_subset _ _),?_⟩
      intro sub
      have jl : j ∈ L := mem_sdiff.mpr ⟨hj,fun jh => free h hh j jh hj'⟩
      exact none j (mem_filter.mp (sub (mem_filter.mpr ⟨jl,ij⟩))).1 h hh hj'.symm
    have := part i
    omega
  · intro i hi three'
    have allH : H.filter (G.Adj i) = H :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change H.card ≤ k i; omega)
    have eq : L.filter (G.Adj i) = Z.filter (G.Adj i) := by
      refine Subset.antisymm ?_ (filter_subset_filter _ (filter_subset _ _))
      intro j hj
      obtain ⟨jl,ij⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨jl,card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)⟩,ij⟩
      intro h hh jh
      have ih := (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [allH]; exact hh)).2
      exact tri _ (is3Clique_triple_iff.mpr ⟨ij,ih,jh⟩)
    have two : (Z.filter (G.Adj i)).card = 2 := by
      have a := part i
      have b := val i hi three'
      have : (L.filter (G.Adj i)).card = (Z.filter (G.Adj i)).card := congrArg card eq
      omega
    refine ⟨two,?_⟩
    intro x hx ix
    let N := Z.filter (G.Adj i)
    have xn : x ∈ N := mem_filter.mpr ⟨hx,ix⟩
    have size : (N.erase x).card=1 := by rw [card_erase_of_mem xn,show N.card=2 from two]
    obtain ⟨y,e⟩ := card_eq_one.mp size
    obtain ⟨yx,yn⟩ := mem_erase.mp (show y ∈ N.erase x by rw [e]; simp)
    obtain ⟨hy,iy⟩ := mem_filter.mp yn
    refine ⟨y,hy,yx.symm,fun xy => tri _ (is3Clique_triple_iff.mpr ⟨ix,iy,xy⟩),?_⟩
    have cases (j : (Fin 25)) (hj : j ∈ N) : j=x ∨ j=y := by
      by_cases t : j=x
      · exact .inl t
      exact .inr (mem_singleton.mp (show j ∈ ({y} : Finset (Fin 25)) by rw [← e]; exact mem_erase.mpr ⟨t,hj⟩))
    intro j hj jx jy
    have ji : j ≠ i := by
      have : k j = 0 := (mem_filter.mp hj).2
      intro u
      rw [u] at this
      omega
    have non : ¬G.Adj i j := fun ij =>
      (cases j (mem_filter.mpr ⟨hj,ij⟩)).elim jx jy
    obtain ⟨w,ww,iw,jw⟩ := common i (mem_sdiff.mp hi).1 j
      (mem_sdiff.mp (mem_filter.mp hj).1).1 ji.symm non
    have wn : w ∈ N := by
      unfold N
      rw [← eq]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ww,fun wh => none j hj w wh jw⟩,iw⟩
    rcases cases w wn with rfl|rfl
    · exact .inl jw.symm
    · exact .inr jw.symm

/- Counts and the incidence budget on the zero set. -/
set_option maxHeartbeats 18000000 in
lemma zeroCount (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (three : H.card=3)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7) (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (size : W.card=22) :
    let L := W \ H
    let k := fun i => (H.filter (G.Adj i)).card
    let q := fun i => (W.filter (G.Adj i)).card
    let Z := L.filter fun i => k i=0
    let S := L.filter fun i => k i=1
    let T := (L.filter fun i => k i=3).card
    let D := (L.filter fun i => q i=4).card
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i = 6 ∧ k i ≤ 2)) →
    (∀ i ∈ L, k i=2 → (Z.filter (G.Adj i)).card + 3 ≤ q i) →
    (∀ i ∈ L, k i=3 → (Z.filter (G.Adj i)).card=2) →
    Z.card+S.card+T+D+F+K=19 ∧ S.card+3*T+2*(D+F+K)=21 ∧
    6*Z.card ≤ (∑ i ∈ Z, ((Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card))+2*T+D+2*F+3*K ∧
    (D+F+K=0 → 6*Z.card = (∑ i ∈ Z, ((Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card))+2*T ∧
      ∀ x ∈ Z, (Z.filter (G.Adj x)).card + (S.filter (G.Adj x)).card < 6 → ∃ i ∈ L, k i = 3 ∧ G.Adj i x) := by
  intro L k q Z S T D F K types two triple
  let U := Z ∪ S
  let R := L \ U
  let A := L.filter (fun i => k i=2)
  let C := L.filter (fun i => k i=3)
  have us : U ⊆ L := union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint Z S := disjoint_left.mpr fun i hz hs => by
    have : k i=0 := (mem_filter.mp hz).2
    have : k i=1 := (mem_filter.mp hs).2
    omega
  have cells (i : (Fin 25)) (hi : i ∈ L) : k i=0 ∨ k i=1 ∨ k i=2 ∨ k i=3 := by
    have := types i hi
    omega
  have r (i : (Fin 25)) (hi : i ∈ R) : k i=2 ∨ k i=3 := by
    obtain ⟨il,iu⟩ := mem_sdiff.mp hi
    have n0 : k i ≠ 0 := fun e => iu (mem_union.mpr (.inl (mem_filter.mpr ⟨il,e⟩)))
    have n1 : k i ≠ 1 := fun e => iu (mem_union.mpr (.inr (mem_filter.mpr ⟨il,e⟩)))
    have := cells i il
    omega
  have rc : R = A ∪ C := by
    ext i
    simp only [R,U,A,C,Z,S,mem_sdiff,mem_union,mem_filter]
    by_cases h : i ∈ L
    · have := cells i h
      simp only [h,true_and]
      omega
    · simp [h]
  have dc : Disjoint A C := disjoint_left.mpr fun i ia ic => by
    have : k i=2 := (mem_filter.mp ia).2
    have : k i=3 := (mem_filter.mp ic).2
    omega
  have dec : A.card=D+F+K := by
    simp only [A,D,F,K,card_filter,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := types i hi
    split_ifs <;> omega
  have cross : ∑ i ∈ L, k i = 21 := by
    have z : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    have t : (∑ i ∈ L, k i) + (∑ i ∈ H, (H.filter (G.Adj i)).card) = ∑ i ∈ H, (W.filter (G.Adj i)).card := countInside G W H hw
    rw [z,add_zero,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,three] at t
    exact t
  have ct : C.card=T := rfl
  have n : L.card=19 := by
    have u : L.card + H.card = 22 := (card_sdiff_add_card_eq_card hw).trans size
    omega
  have inc : S.card+3*T+2*(D+F+K)=21 := by
    have u := sum_sdiff us (f := k)
    change (∑ i ∈ R, k i) + (∑ i ∈ Z ∪ S, k i) = _ at u
    rw [rc,sum_union dc,sum_union dis,cross] at u
    have c (j : ℕ) : (∑ i ∈ L.filter (fun i => k i=j), k i) =
        (L.filter (fun i => k i=j)).card*j := by
      rw [sum_congr (show L.filter (fun i => k i=j) = _ from rfl)
        (show ∀ i ∈ L.filter (fun i => k i=j), k i=j from fun i hi => (mem_filter.mp hi).2),
        sum_const,smul_eq_mul]
    unfold A C Z S at u
    rw [c 0,c 1,c 2,c 3] at u
    unfold A D F K at dec
    unfold S T D F K
    omega
  have card : Z.card+S.card+T+D+F+K=19 := by
    have u : R.card + (Z ∪ S).card = L.card := card_sdiff_add_card_eq_card us
    rw [rc,card_union_of_disjoint dc,card_union_of_disjoint dis] at u
    omega
  have deg (x : (Fin 25)) (hx : x ∈ Z) : (L.filter (G.Adj x)).card = 6 := by
    have a : (L.filter (G.Adj x)).card + k x = q x := by
      simp only [L,k,q,card_filter]
      exact sum_sdiff hw
    have := types x (mem_filter.mp hx).1
    have : k x = 0 := (mem_filter.mp hx).2
    omega
  have col (x : (Fin 25)) (hx : x ∈ Z) : (R.filter (G.Adj x)).card + ((Z.filter (G.Adj x)).card+(S.filter (G.Adj x)).card) = 6 := by
    rw [← addDN G Z S dis,← deg x hx]
    change ((L \ U).filter (G.Adj x)).card + (U.filter (G.Adj x)).card = (L.filter (G.Adj x)).card
    simp only [card_filter]
    exact sum_sdiff us
  have cap : ∑ i ∈ A, (Z.filter (G.Adj i)).card ≤ D+2*F+3*K := by
    simp only [A,D,F,K,sum_filter,card_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have := types i hi
    have t2 := two i hi
    simp only [card_filter] at t2
    split_ifs <;> omega
  have eq := sum_congr (show Z=Z from rfl) col
  rw [sum_add_distrib,swapDN G Z R,rc,sum_union dc,
      sum_congr (show C=C from rfl) (show ∀ i ∈ C, (Z.filter (G.Adj i)).card=2 from
        fun i hi => triple i (mem_filter.mp hi).1 (mem_filter.mp hi).2),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,ct] at eq
  refine ⟨card,inc,by omega,?_⟩
  intro none
  have emp : A=∅ := card_eq_zero.mp (dec.trans none)
  rw [emp,sum_empty] at eq
  refine ⟨by omega,?_⟩
  intro x hx small
  have := col x hx
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (R.filter (G.Adj x)).card by omega)
  obtain ⟨ir,xi⟩ := mem_filter.mp hi
  rw [rc,emp,empty_union] at ir
  exact ⟨i,(mem_filter.mp ir).1,(mem_filter.mp ir).2,xi.symm⟩

/- The remaining patterns all have a good cut. -/
set_option maxHeartbeats 18000000 in
lemma zeroFinish (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 3 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let E := ∑ i ∈ L, (6-q i)
    let F := (L.filter fun i => q i=5 ∧ k i=2).card
    let K := (L.filter fun i => q i=6 ∧ k i=2).card
    let T := (L.filter fun i => k i=3).card
    let D := (L.filter fun i => q i=4).card
    (∑ i ∈ W, q i) + E = 135 →
    (∀ i ∈ L, (q i = 4 ∧ k i = 2) ∨ (q i = 5 ∧ 2 ≤ k i ∧ k i ≤ 3) ∨
      (q i = 6 ∧ k i ≤ 2)) →
    ((E=5 ∧ T=5 ∧ D=0 ∧ F=0 ∧ K ≤ 2) ∨
     (E=7 ∧ T=4 ∧ D=0 ∧ F=3 ∧ K=0) ∨
     (E=9 ∧ T=3 ∧ D=3 ∧ F=0 ∧ K ≤ 1) ∨
     (E=9 ∧ T=3 ∧ D=2 ∧ F=2 ∧ K=0) ∨
     (E=13 ∧ T=1 ∧ D=6 ∧ F=0 ∧ K=0)) → False := by
  intro H three free L q k E F K T D total types rows
  let Z := L.filter (fun i => k i=0)
  let S := L.filter (fun i => k i=1)
  let B := (57-E)/2
  have bet : 2*B+E=57 := by unfold B; omega
  have hw : H ⊆ W := filter_subset _ _
  have full (i : (Fin 25)) (hi : i ∈ H) : (W.filter (G.Adj i)).card=7 := (mem_filter.mp hi).2
  have low (i : (Fin 25)) (hi : i ∈ L) (t : k i ≤ 1) : (W.filter (G.Adj i)).card=6 := by
    change q i=6
    have := types i hi
    omega
  have triple (i : (Fin 25)) (hi : i ∈ L) (t : k i=3) : q i=5 := by
    have := types i hi
    omega
  have cap (A : Finset (Fin 25)) (asub : A ⊆ W) : (∑ j ∈ W \ A, (A.filter (G.Adj j)).card) ≤ 21+B := by
    let c : (Fin 25) → Bool := fun x => decide (x ∈ A)
    have a : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0 :=
      lt_of_not_ge fun h => hard ⟨c,h⟩
    have b := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W A asub
    change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
      2*(∑ j ∈ W \ A, (A.filter (G.Adj j)).card) = ∑ i ∈ W, q i at b
    omega
  obtain ⟨test,budget,whole,high⟩ := zeroCuts G W H Z S B hw three tri full free
    (filter_subset _ _) (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => low i (mem_filter.mp hi).1 (by rw [show k i=0 from (mem_filter.mp hi).2]; decide))
    (fun i hi => low i (mem_filter.mp hi).1 (le_of_eq (mem_filter.mp hi).2)) cap
  obtain ⟨two,links⟩ := zeroLinks G W H hw three free tri common triple
  obtain ⟨a,b,d,special⟩ := zeroCount G W H hw three full free size types two
    (fun i hi t => (links i hi t).1)
  change Z.card+S.card+T+D+F+K=19 at a
  change S.card+3*T+2*(D+F+K)=21 at b
  change 6*Z.card ≤ (∑ i ∈ Z, ((Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card))+2*T+D+2*F+3*K at d
  have bound : 3*Z.card ≤ B := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (L.filter (fun i => k i=3)).card by change 0 < T; omega)
    obtain ⟨il,t⟩ := mem_filter.mp hi
    have h := links i il t
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Z.filter (G.Adj i)).card by
      rw [show (Z.filter (G.Adj i)).card=2 from h.1]
      decide)
    obtain ⟨xz,ix⟩ := mem_filter.mp hx
    obtain ⟨y,yz,ne,no,dom⟩ := h.2 x xz ix
    exact (pairBound G Z B tri test x y xz yz ne no dom).1
  by_cases top : E=5
  · have n : Z.card=8 := by omega
    have six : S.card=6 := by omega
    have eq : B=26 := by omega
    obtain ⟨tot,partner⟩ := special (show D+F+K=0 by omega)
    change 6*Z.card = (∑ i ∈ Z, ((Z.filter (G.Adj i)).card+(S.filter (G.Adj i)).card))+2*T at tot
    rw [eq] at test budget whole high
    rw [six] at high
    refine zeroTop G Z S tri n test budget whole (by omega) high ?_
    intro x xz small
    obtain ⟨i,il,t,ix⟩ := partner x xz small
    exact (links i il t).2 x xz ix
  apply zeroEven G Z S B tri test budget whole
  omega

/- A good cut for three independent high vertices. -/
set_option maxHeartbeats 18000000 in
lemma threeCut (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 3 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) → ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  intro H three free
  by_contra hard
  obtain ⟨total,types,_,_,rows⟩ := trioFinal G W size tri common minimum cap score hard three free
  exact zeroFinish G W size tri common hard three free total types rows

/- A pair of nonadjacent vertices that dominates the zero set. -/
set_option maxHeartbeats 18000000 in
lemma weightedPair (G : SimpleGraph (Fin 25)) (Z : Finset (Fin 25)) (B : ℕ) (q : (Fin 25) → ℕ)
    (lb : ∀ i ∈ Z, 4 ≤ q i) (tri : G.CliqueFree 3)
    (test : ∀ A ⊆ Z, (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) →
      ∀ w ∈ Z, w ∉ A → (∑ i ∈ A, q i)+q w ≤ B+2*(A.filter (G.Adj w)).card)
    (x y : (Fin 25)) (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y) (no : ¬ G.Adj x y)
    (dom : ∀ i ∈ Z, i ≠ x → i ≠ y → G.Adj x i ∨ G.Adj y i) :
    (∑ i ∈ Z, q i) ≤ 2*B := by
  let A := Z.filter (G.Adj x)
  let C := Z.filter (G.Adj y)
  have ac : A ∪ C = (Z.erase x).erase y := by
    ext i
    simp only [A,C,mem_union,mem_filter,mem_erase]
    constructor
    · rintro (⟨h,e⟩|⟨h,e⟩)
      · exact ⟨fun t => no (t ▸ e),e.ne',h⟩
      · exact ⟨e.ne',fun t => no (t ▸ e.symm),h⟩
    · rintro ⟨iy,ix,h⟩
      exact (dom i h ix iy).imp (fun v => ⟨h,v⟩) (fun v => ⟨h,v⟩)
  have cost (i j : (Fin 25)) (hj : j ∈ Z) (ij : ¬ G.Adj i j) :
      (∑ u ∈ Z.filter (G.Adj i), q u) + q j ≤
      B + 2*((Z.filter (G.Adj i)) ∩ (Z.filter (G.Adj j))).card := by
    have t := test (Z.filter (G.Adj i)) (filter_subset _ _)
      (fun u hu v hv uv => tri _ (is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,uv⟩)) j hj (fun h => ij (mem_filter.mp h).2)
    have e : (Z.filter (G.Adj i)).filter (G.Adj j) =
        Z.filter (G.Adj i) ∩ Z.filter (G.Adj j) := by
      ext u
      simp only [mem_inter,mem_filter]
      tauto
    rwa [e] at t
  have u : (∑ i ∈ A, q i) + q y ≤ B+2*(A ∩ C).card := cost x y hy no
  have v : (∑ i ∈ C, q i) + q x ≤ B+2*(C ∩ A).card := cost y x hx (fun e => no e.symm)
  rw [inter_comm C A] at v
  have h : (∑ i ∈ A ∪ C, q i) + (∑ i ∈ A ∩ C, q i) = (∑ i ∈ A, q i)+(∑ i ∈ C, q i) := sum_union_inter
  rw [ac] at h
  have h1 := sum_erase_add Z q hx
  have h2 := sum_erase_add (Z.erase x) q (mem_erase.mpr ⟨ne.symm,hy⟩)
  have z := sum_le_sum (s := A ∩ C) fun i hi => lb i (mem_filter.mp (mem_inter.mp hi).1).1
  rw [sum_const,smul_eq_mul] at z
  omega

set_option maxHeartbeats 18000000 in
lemma doubleLink (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (hw : H ⊆ W) (two : H.card=2)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let L := W \ H
    let k := fun i => (H.filter (G.Adj i)).card
    let q := fun i => (W.filter (G.Adj i)).card
    let Z := L.filter fun i => k i=0
    ∀ i ∈ L, k i=2 → q i=4 →
      ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ ¬ G.Adj x y ∧
        ∀ j ∈ Z, j ≠ x → j ≠ y → G.Adj x j ∨ G.Adj y j := by
  intro L k q Z
  have part (i : (Fin 25)) : (L.filter (G.Adj i)).card + k i = q i := by
    simp only [k,q,L,card_filter]
    exact sum_sdiff hw
  have none (i : (Fin 25)) (hi : i ∈ Z) (h : (Fin 25)) (hh : h ∈ H) (ih : G.Adj i h) : False := by
    have a : k i = 0 := (mem_filter.mp hi).2
    have b : 0 < k i := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,ih⟩⟩
    omega
  intro i hi two' four
  have allH : H.filter (G.Adj i) = H :=
    eq_of_subset_of_card_le (filter_subset _ _) (by change H.card ≤ k i; omega)
  have eq : L.filter (G.Adj i) = Z.filter (G.Adj i) := by
    refine Subset.antisymm ?_ (filter_subset_filter _ (filter_subset _ _))
    intro j hj
    obtain ⟨jl,ij⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨jl,card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)⟩,ij⟩
    intro h hh jh
    have ih := (mem_filter.mp (show h ∈ H.filter (G.Adj i) by rw [allH]; exact hh)).2
    exact tri _ (is3Clique_triple_iff.mpr ⟨ij,ih,jh⟩)
  have two : (Z.filter (G.Adj i)).card = 2 := by
    have a := part i
    have : (L.filter (G.Adj i)).card = (Z.filter (G.Adj i)).card := congrArg card eq
    omega
  obtain ⟨x,hn⟩ := card_pos.mp (show 0 < (Z.filter (G.Adj i)).card by omega)
  obtain ⟨hx,ix⟩ := mem_filter.mp hn
  refine ⟨x,hx,?_⟩
  let N := Z.filter (G.Adj i)
  have xn : x ∈ N := mem_filter.mpr ⟨hx,ix⟩
  have size : (N.erase x).card=1 := by rw [card_erase_of_mem xn,show N.card=2 from two]
  obtain ⟨y,e⟩ := card_eq_one.mp size
  obtain ⟨yx,yn⟩ := mem_erase.mp (show y ∈ N.erase x by rw [e]; simp)
  obtain ⟨hy,iy⟩ := mem_filter.mp yn
  refine ⟨y,hy,yx.symm,fun xy => tri _ (is3Clique_triple_iff.mpr ⟨ix,iy,xy⟩),?_⟩
  have cases (j : (Fin 25)) (hj : j ∈ N) : j=x ∨ j=y := by
    by_cases t : j=x
    · exact .inl t
    exact .inr (mem_singleton.mp (show j ∈ ({y} : Finset (Fin 25)) by rw [← e]; exact mem_erase.mpr ⟨t,hj⟩))
  intro j hj jx jy
  have ji : j ≠ i := by
    have : k j = 0 := (mem_filter.mp hj).2
    intro u
    rw [u] at this
    omega
  have non : ¬G.Adj i j := fun ij =>
    (cases j (mem_filter.mpr ⟨hj,ij⟩)).elim jx jy
  obtain ⟨w,ww,iw,jw⟩ := common i (mem_sdiff.mp hi).1 j
    (mem_sdiff.mp (mem_filter.mp hj).1).1 ji.symm non
  have wn : w ∈ N := by
    unfold N
    rw [← eq]
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ww,fun wh => none j hj w wh jw⟩,iw⟩
  rcases cases w wn with rfl|rfl
  · exact .inl jw.symm
  · exact .inr jw.symm

/- A weighted domination test for two high vertices. -/
set_option maxHeartbeats 18000000 in
lemma weightedTest (G : SimpleGraph (Fin 25)) (W H Z : Finset (Fin 25)) (hw : H ⊆ W) (two : H.card=2)
    (zs : Z ⊆ W \ H) (zero : ∀ i ∈ Z, (H.filter (G.Adj i)).card=0)
    (full : ∀ i ∈ H, (W.filter (G.Adj i)).card=7) (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34)
    (A : Finset (Fin 25)) (az : A ⊆ Z) (ind : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j)
    (w : (Fin 25)) (wz : w ∈ Z) (wa : w ∉ A) :
    (∑ i ∈ A, (W.filter (G.Adj i)).card)+(W.filter (G.Adj w)).card ≤ ((∑ i ∈ W, (W.filter (G.Adj i)).card)-64)/2+2*(A.filter (G.Adj w)).card := by
  have dis : Disjoint H A := disjoint_left.mpr fun i ih ia => (mem_sdiff.mp (zs (az ia))).2 ih
  have aw : A ⊆ W := az.trans (zs.trans sdiff_subset)
  have ww := mem_sdiff.mp (zs wz)
  have first := addFree G W H A hw aw dis ind
  have z : (∑ i ∈ A, (H.filter (G.Adj i)).card) = 0 := sum_eq_zero fun i hi => zero i (az hi)
  have u : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
  have a : (∑ j ∈ W \ H, (H.filter (G.Adj j)).card) + (∑ i ∈ H, (H.filter (G.Adj i)).card) = ∑ i ∈ H, (W.filter (G.Adj i)).card := countInside G W H hw
  rw [u,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two] at a
  have s := union_subset hw aw
  have ws := singleton_subset_iff.mpr ww.1
  have dw : Disjoint (H ∪ A) {w} := disjoint_singleton_right.mpr fun h =>
    (mem_union.mp h).elim ww.2 wa
  have next := addFree G W (H ∪ A) {w} s ws dw (by simp)
  rw [sum_singleton,sum_singleton,addDN G H A dis w,zero w wz] at next
  let U := (H ∪ A) ∪ {w}
  have ct := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W U (union_subset s ws)
  let c := fun i => decide (i ∈ U)
  have bad : 34 < ∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0 :=
    lt_of_not_ge fun h => hard ⟨c,h⟩
  change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) +
      2*(∑ j ∈ W \ ((H ∪ A) ∪ {w}), (((H ∪ A) ∪ {w}).filter (G.Adj j)).card) = ∑ i ∈ W, (W.filter (G.Adj i)).card at ct
  obtain ⟨m,hm⟩ := twice G W
  change (∑ i ∈ W, (W.filter (G.Adj i)).card)=2*m at hm
  omega

/- Necessary patterns in the case of two independent high vertices. -/
set_option maxHeartbeats 18000000 in
lemma twoHighProfile (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (minimum : ∀ i ∈ W, 4 ≤ (W.filter (G.Adj i)).card)
    (cap : ∀ i ∈ W, (W.filter (G.Adj i)).card ≤ 7)
    (score : ∀ i ∈ W, (W.filter (G.Adj i)).card = 7 →
      56 + 2 * (∑ j ∈ W.filter (G.Adj i), (W.filter (G.Adj j)).card) ≤
      ∑ j ∈ W, (W.filter (G.Adj j)).card)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card=2 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let T := L.filter fun i => k i=2
    let S := L.filter fun i => k i=1
    let Z := L.filter fun i => k i=0
    S.card+2*T.card=14 ∧ Z.card=6+T.card ∧
    42 + (∑ i ∈ T, q i) ≤ ∑ i ∈ Z, q i ∧
    (((T.card=3 ∨ T.card=4) ∧ (∃ i ∈ T, q i=4) ∧ 50 ≤ (∑ i ∈ S, q i)+(∑ i ∈ T, q i)) ∨
     ((T.card=6 ∨ T.card=7) ∧ (∀ i ∈ T, 5 ≤ q i))) := by
  intro H two free L q k T S Z
  have hw : H ⊆ W := filter_subset _ _
  have full (i : (Fin 25)) (hi : i ∈ H) : q i=7 := (mem_filter.mp hi).2
  have lo (i : (Fin 25)) (hi : i ∈ L) : 4 ≤ q i := minimum i (mem_sdiff.mp hi).1
  have ub (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by
    have w := mem_sdiff.mp hi
    have u : q i ≤ 7 := cap i w.1
    have ne : q i ≠ 7 := fun e => w.2 (mem_filter.mpr ⟨w.1,e⟩)
    omega
  have ks (i : (Fin 25)) (_ : i ∈ L) : k i ≤ 2 :=
    (card_filter_le H (G.Adj i)).trans two.le
  have zH (i : (Fin 25)) (hi : i ∈ H) : k i=0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
  have n : L.card=20 := by
    have z : L.card+H.card=22 := (card_sdiff_add_card_eq_card hw).trans size
    omega
  have total : (∑ i ∈ L, q i)+14=∑ i ∈ W, q i := by
    have a := sum_sdiff hw (f := q)
    rw [sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two] at a
    exact a
  have cross : ∑ i ∈ L, k i = 14 := by
    have a : (∑ i ∈ L, k i) + (∑ i ∈ H, k i) = ∑ i ∈ H, q i := countInside G W H hw
    rw [sum_eq_zero zH,add_zero,sum_congr (show H=H from rfl) full,sum_const,smul_eq_mul,two] at a
    exact a
  have split (p : (Fin 25) → ℕ) :
      (∑ i ∈ Z, p i)+(∑ i ∈ S, p i)+(∑ i ∈ T, p i) = ∑ i ∈ L, p i := by
    simp only [Z,S,T,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := ks i hi
    split_ifs <;> omega
  have counts := split (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,n] at counts
  have count := split k
  have zero : ∀ i ∈ Z, k i=0 := fun i hi => (mem_filter.mp hi).2
  have one : ∀ i ∈ S, k i=1 := fun i hi => (mem_filter.mp hi).2
  have both : ∀ i ∈ T, k i=2 := fun i hi => (mem_filter.mp hi).2
  rw [sum_eq_zero zero,sum_congr (show S=S from rfl) one,sum_congr (show T=T from rfl) both,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,cross] at count
  have charge := sum_le_sum (s := H) fun h hh => score h (hw hh) (full h hh)
  change (∑ h ∈ H, (56+2*(∑ i ∈ W.filter (G.Adj h), q i))) ≤
    ∑ _ ∈ H, ∑ i ∈ W, q i at charge
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,two,← mul_sum] at charge
  have exchange : (∑ h ∈ H, ∑ i ∈ W.filter (G.Adj h), q i) = ∑ i ∈ L, k i*q i := by
    have u := sum_sdiff hw (f := fun i => k i*q i)
    rw [sum_eq_zero (s := H) (f := fun i => k i*q i) (fun i hi => by rw [zH i hi,zero_mul]),add_zero] at u
    rw [show (∑ i ∈ L, k i*q i) = ∑ i ∈ W, k i*q i from u]
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [G.adj_comm _ i,← sum_filter,sum_const,smul_eq_mul]
    rfl
  rw [exchange] at charge
  have price : 42 + (∑ i ∈ T, q i) ≤ ∑ i ∈ Z, q i := by
    have a := split (fun i => k i*q i)
    rw [sum_eq_zero (s := Z) (f := fun i => k i*q i) (fun i hi => by rw [zero i hi,zero_mul]),
      sum_congr (show S=S from rfl) (fun i hi => show k i*q i=q i by rw [one i hi,one_mul]),
      sum_congr (show T=T from rfl) (fun i hi => show k i*q i=2*q i by rw [both i hi]),← mul_sum] at a
    have b := split q
    change 0 + (∑ i ∈ S, q i) + 2*(∑ i ∈ T, q i) = ∑ i ∈ L, k i*q i at a
    omega
  have upper (X : Finset (Fin 25)) (xs : X ⊆ L) : (∑ i ∈ X, q i) ≤ 6*X.card := by
    have a := sum_le_sum (s := X) fun i hi => ub i (xs hi)
    rw [sum_const,smul_eq_mul,mul_comm] at a
    exact a
  have z := upper Z (filter_subset _ _)
  have s := upper S (filter_subset _ _)
  have t := sum_le_sum (s := T) fun i hi => lo i (mem_filter.mp hi).1
  rw [sum_const,smul_eq_mul] at t
  refine ⟨by omega,by omega,price,?_⟩
  by_cases small : ∃ i ∈ T, q i=4
  · obtain ⟨i,hi,qi⟩ := small
    obtain ⟨il,ki⟩ := mem_filter.mp hi
    obtain ⟨x,xz,y,yz,ne,no,dom⟩ := doubleLink G W H hw two tri common i il ki qi
    have a : (∑ j ∈ Z, q j) ≤ 2*(((∑ j ∈ W, q j)-64)/2) :=
      weightedPair G Z _ q (fun j hj => lo j (mem_filter.mp hj).1) tri
        (weightedTest G W H Z hw two (filter_subset _ _) zero full free hard) x y xz yz ne no dom
    have b := split q
    have v : 50 ≤ (∑ j ∈ S, q j)+(∑ j ∈ T, q j) := by omega
    exact .inl ⟨by omega,⟨i,hi,qi⟩,v⟩
  · have five (i : (Fin 25)) (hi : i ∈ T) : 5 ≤ q i := by
      have a : q i ≠ 4 := fun h => small ⟨i,hi,h⟩
      have b := lo i (mem_filter.mp hi).1
      omega
    have a := sum_le_sum five
    rw [sum_const,smul_eq_mul] at a
    exact .inr ⟨by omega,five⟩

def H1 : Prop :=
  let edges : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ i j, K.Adj i j → i ∈ W ∧ j ∈ W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i ∈ W ∧ j ∈ W) → H = K) →
    (∀ i ∈ W, 4 ≤ (W.filter (K.Adj i)).card) →
    (¬ ∃ f : (Fin 25) → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈edges ∨ (f j,f i)∈edges) →
    (∃ v ∈ W, 7 ≤ (W.filter (K.Adj v)).card) →
    (∀ i ∈ W, (W.filter (K.Adj i)).card ≤ 7) →
    180 ≤ (∑ i ∈ W, (let d := (W.filter (K.Adj i)).card; 5 * (d / 2) + d % 2 - 3)) →
    (∀ v ∈ W, let N := W.filter (K.Adj v)
              let R := W \ N
              let T := R.erase v
              let vol := ∑ z ∈ T, (T.filter (K.Adj z)).card
              36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
              ∀ w ∈ W, let S := R.filter (K.Adj w)
                       34 < (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1:ℕ) else 0) +
                         2 * ∑ i ∈ N, min (R.filter (fun j => K.Adj i j ∧ j ∈ S)).card
                           (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    (∀ v ∈ W, (W.filter (K.Adj v)).card = 7 →
       56 + 2 * (∑ i ∈ W.filter (K.Adj v), (W.filter (K.Adj i)).card) ≤
         ∑ i ∈ W, (W.filter (K.Adj i)).card) →
    (let H := W.filter fun i => (W.filter (K.Adj i)).card = 7
     H.card = 1 ∧ ∀ x ∈ H, ∀ y ∈ H, ¬ K.Adj x y) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

def H2 : Prop :=
  let A : Finset (Fin 9 × Fin 9) := {(2,1),(3,2),(4,1),(5,3),(5,4),(6,0),(6,2),(6,5),(7,0),(7,1),(7,3),(8,0),(8,2),(8,4)}
  ∀ (W : Finset (Fin 25)), W.card = 22 → ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    let q i := (W.filter (K.Adj i)).card
    (∀ i j, K.Adj i j → i∈W ∧ j∈W) →
    (∀ H : SimpleGraph (Fin 25), K ≤ H → H.CliqueFree 3 →
      (∀ i j, H.Adj i j → i∈W ∧ j∈W) → H = K) →
    (∀ i∈W, 4 ≤ q i) →
    (¬ ∃ f : Fin 25 → Fin 9, (∀ z,∃ i∈W,f i=z) ∧
      ∀ i∈W,∀ j∈W,K.Adj i j → (f i,f j)∈A ∨ (f j,f i)∈A) →
    (∃ v∈W, 7 ≤ q v) →
    (∀ i∈W, q i ≤ 7) →
    180 ≤ (∑ i∈W, (let d := q i; 5 * (d / 2) + d % 2 - 3)) →
    (∀ v∈W,
      let N := W.filter (K.Adj v)
      let R := W \ N
      let T := R.erase v
      let vol := ∑ z∈T, (T.filter (K.Adj z)).card
      36 ≤ vol ∧ (8 ≤ N.card → vol < (if N.card = 10 then 54 else if N.card = 9 then 66 else 76)) ∧
      ∀ w∈W,
        let S := R.filter (K.Adj w)
        34 < (∑ i∈R, ∑ j∈R, if K.Adj i j ∧ (i∈S ↔ j∈S) then (1:ℕ) else 0) +
                 2 * ∑ i∈N, min (R.filter (fun j => K.Adj i j ∧ j∈S)).card
                   (R.filter (fun j => K.Adj i j ∧ j ∉ S)).card) →
    (∀ v∈W, q v = 7 →
       56 + 2 * (∑ i∈W.filter (K.Adj v), q i) ≤
         ∑ i∈W, q i) →
    (let H := W.filter fun i => q i = 7
     H.card = 2 ∧ (∀ x∈H, ∀ y∈H, ¬ K.Adj x y) ∧
    let L := W \ H
    let k i := (H.filter (K.Adj i)).card
    let T := L.filter fun i => k i=2
    let S := L.filter fun i => k i=1
    let Z := L.filter fun i => k i=0
    S.card+2*T.card=14 ∧ Z.card=6+T.card ∧
    42 + (∑ i∈T, q i) ≤ ∑ i∈Z, q i ∧
    (((T.card=3 ∨ T.card=4) ∧ (∃ i∈T, q i=4) ∧ 50 ≤ (∑ i∈S, q i)+(∑ i∈T, q i)) ∨
     ((T.card=6 ∨ T.card=7) ∧ (∀ i∈T, 5 ≤ q i)))) →
    ∃ c : Fin 25 → Bool, (∑ i∈W, ∑ j∈W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro one two W n K tri support maximal low avoid high cap mass pivots score prior
  let H := W.filter fun i => (W.filter (K.Adj i)).card = 7
  have pos : 0 < H.card := by
    obtain ⟨v,vw,vh⟩ := high
    exact card_pos.mpr ⟨v,mem_filter.mpr ⟨vw,le_antisymm (cap v vw) vh⟩⟩
  have le : H.card ≤ 3 := prior.1
  rcases (show H.card = 1 ∨ H.card = 2 ∨ H.card = 3 by omega) with h|h|h
  · exact one W n K tri support maximal low avoid high cap mass pivots score ⟨h,prior.2⟩
  · by_cases good : ∃ c : (Fin 25) → Bool,
        (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34
    · exact good
    have result := twoHighProfile K W n tri (saturate K W tri support maximal)
      low cap score good h prior.2
    exact two W n K tri support maximal low avoid high cap mass pivots score ⟨h,prior.2,result⟩
  exact threeCut K W n tri (saturate K W tri support maximal) low cap score h prior.2
end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
