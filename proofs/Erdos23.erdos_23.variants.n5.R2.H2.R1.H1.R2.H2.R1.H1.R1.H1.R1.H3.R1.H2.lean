import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib
-- Proof Erdos23.erdos_23.variants.n5.R2.H2.R1.H1.R2.H2.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @Digital-ZEL
/-
# A cut with at most seventeen losses in the four-high case

Write (q,k) for the degree and number of high neighbors of a low vertex.
Two vertices of type (4,4) meet only the four independent high vertices.
At 65 edges, switch from three high vertices and add profitable neighbors
of the fourth. Every high vertex must then see two vertices of high
incidence two. The two degree-five vertices partition the high set, as
do the two remaining doubles. Both complementary pairs must be edges,
but the twelve single vertices leave room for only one such edge.

At 66 edges, remove the high vertices and both twins. Write T for the
singles and S for the other remaining vertices. Each high vertex h has
a column N of five remaining neighbors, with total high incidence at
least seven. At equality the side formed by the other three high vertices
and N cuts 47 edges. Each outside single must see at least two vertices
in N or its addition cuts 49 edges. We show that for a suitable column
all these counts are tight and some double x in N sees at least three
singles. Drop x, losing four crossings, then add all its single neighbors,
gaining two crossings per neighbor. They form an independent set.
The resulting cut has at least 49 crossings, as required.

The proof uses counting and cut switches throughout.
-/
namespace Order22Four
open Finset SimpleGraph OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1
open scoped Classical

/- Two low vertices each meeting two highs must be adjacent if their
high neighborhoods partition the four high vertices. -/
set_option maxHeartbeats 18000000 in
lemma pairMeet (G : SimpleGraph (Fin 25)) (W H A : Finset (Fin 25))
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (tri : G.CliqueFree 3) (sub : A ⊆ W \ H) (two : A.card = 2)
    (pos : ∀ i ∈ W \ H, 1 ≤ (H.filter (G.Adj i)).card)
    (one : ∀ h ∈ H, (A.filter (G.Adj h)).card = 1) :
    ∀ i ∈ A, ∃ j ∈ A, G.Adj i j := by
  intro i hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A.erase i).card by rw [card_erase_of_mem hi,two]; decide)
  obtain ⟨ne,ja⟩ := mem_erase.mp hj
  have exactPair : A = {i,j} := by
    have le : ({i,j} : Finset (Fin 25)) ⊆ A := insert_subset hi (singleton_subset_iff.mpr ja)
    exact (eq_of_subset_of_card_le le (by rw [two,card_insert_of_notMem (by simpa using ne.symm),card_singleton])).symm
  refine ⟨j,ja,?_⟩
  by_contra ij
  obtain ⟨z,hz,iz,jz⟩ := common i (mem_sdiff.mp (sub hi)).1 j (mem_sdiff.mp (sub ja)).1 ne.symm ij
  by_cases high : z ∈ H
  · exact ne (card_le_one.mp (one z high).le j (mem_filter.mpr ⟨ja,jz.symm⟩)
      i (mem_filter.mpr ⟨hi,iz.symm⟩))
  obtain ⟨h,hh⟩ := card_pos.mp (pos z (mem_sdiff.mpr ⟨hz,high⟩))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.filter (G.Adj h)).card by
    rw [one h (mem_filter.mp hh).1]; decide)
  have yz : G.Adj y z := by
    have ya := (mem_filter.mp hy).1
    rw [exactPair,mem_insert,mem_singleton] at ya
    rcases ya with rfl|rfl <;> assumption
  exact tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hy).2,(mem_filter.mp hh).2.symm,yz⟩)

set_option maxHeartbeats 18000000 in
lemma twoBlocks (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25))
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (tri : G.CliqueFree 3) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let S := L.filter (fun i => k i = 2)
    S.card = 4 → (L.filter (fun i => q i = 5)).card = 2 →
    (∀ i ∈ L, 1 ≤ k i) → (∀ i ∈ L, q i = 5 → k i = 2) →
    (∀ h ∈ H, (S.filter (G.Adj h)).card = 2) →
    (∀ h ∈ H, ((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 1) →
    ∀ i ∈ S, ∃ j ∈ S, G.Adj i j := by
  intro L q k S size fives pos k5 cols one
  let A := L.filter (fun i => q i = 5)
  let C := S \ A
  have asub : A ⊆ S := by
    intro i hi
    obtain ⟨il,qi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨il,k5 i il qi⟩
  have two : C.card = 2 := by
    unfold C
    rw [card_sdiff_of_subset asub,size,show A.card = 2 from fives]
  have ca (h : (Fin 25)) (hh : h ∈ H) : (A.filter (G.Adj h)).card = 1 := by
    unfold A
    rw [filter_comm]
    exact one h hh
  have cc (h : (Fin 25)) (hh : h ∈ H) : (C.filter (G.Adj h)).card = 1 := by
    have eq : C.filter (G.Adj h) = S.filter (G.Adj h) \ A.filter (G.Adj h) := by
      ext i
      simp only [C,mem_sdiff,mem_filter]
      tauto
    rw [eq,card_sdiff_of_subset (filter_subset_filter _ asub),cols h hh,ca h hh]
  have sl : S ⊆ L := filter_subset _ _
  intro i hi
  by_cases ia : i ∈ A
  · obtain ⟨j,hj,e⟩ := pairMeet G W H A common tri (asub.trans sl) fives pos ca i ia
    exact ⟨j,asub hj,e⟩
  · obtain ⟨j,hj,e⟩ := pairMeet G W H C common tri (sdiff_subset.trans sl) two pos cc i (mem_sdiff.mpr ⟨hi,ia⟩)
    exact ⟨j,(mem_sdiff.mp hj).1,e⟩

/- Switch from three high vertices, taking all profitable neighbors
of the omitted fourth. Every high column at 65 edges sees two doubles. -/
set_option maxHeartbeats 18000000 in
lemma otherThree (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let S := L.filter (fun i => k i = 2)
    (∑ i ∈ W, q i) = 130 → S.card = 4 →
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ (k i = 1 ∨ k i = 2))) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (∀ h ∈ H, ((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 1) →
    ∀ h ∈ H, (S.filter (G.Adj h)).card = 2 := by
  intro L q k S mass size types twins one
  have column (h : (Fin 25)) (hh : h ∈ H) : 2 ≤ (S.filter (G.Adj h)).card := by
    let J := H.erase h
    let N := L.filter (G.Adj h)
    let e := fun i => (J.filter (G.Adj i)).card
    have jh : J ⊆ H := erase_subset _ _
    have sz : J.card = 3 := by unfold J; rw [card_erase_of_mem hh,four]
    have ne : W.filter (G.Adj h) = N :=
      Subset.antisymm (fun i hi => mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hi).1,
        fun ih => free h hh i ih (mem_filter.mp hi).2⟩,(mem_filter.mp hi).2⟩)
        (filter_subset_filter _ sdiff_subset)
    have ns : N.card = 7 := ne ▸ full h hh
    have small : N ⊆ W \ J := by
      intro i hi
      obtain ⟨iw,il⟩ := mem_sdiff.mp (mem_filter.mp hi).1
      exact mem_sdiff.mpr ⟨iw,fun p => il (jh p)⟩
    have paid : 14*J.card + 2*(∑ i ∈ N, (q i - 2*e i)) + 34 < ∑ i ∈ W, q i :=
      move G W J N (jh.trans sub) small (fun i hi => full i (jh hi))
        (fun i hi j hj => free i (jh hi) j (jh hj))
        (fun i hi j hj ij => tri _ (is3Clique_triple_iff.mpr
          ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩)) hard
    have point (i : (Fin 25)) (hi : i ∈ N) :
        6 ≤ q i - 2*e i + 6*(if k i = 4 then 1 else 0) +
          2*(if k i = 2 then 1 else 0) + (if q i = 5 then 1 else 0) := by
      have split : e i + 1 = k i := by
        have eq : J.filter (G.Adj i) = (H.filter (G.Adj i)).erase h := by
          ext j
          simp only [J,mem_filter,mem_erase,and_assoc]
        unfold e k
        have p : h ∈ H.filter (G.Adj i) := mem_filter.mpr ⟨hh,(mem_filter.mp hi).2.symm⟩
        rw [eq,card_erase_of_mem p]
        have := card_pos.mpr (show (H.filter (G.Adj i)).Nonempty from ⟨h,p⟩)
        omega
      have := types i (mem_filter.mp hi).1
      split_ifs <;> omega
    have z := sum_le_sum point
    rw [sum_const,smul_eq_mul,ns,sum_add_distrib,sum_add_distrib,sum_add_distrib,
        ← mul_sum,← mul_sum,← card_filter,← card_filter,← card_filter] at z
    have small4 : (N.filter (fun i => k i = 4)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (show N ⊆ L from filter_subset _ _))).trans twins.le
    have small5 : (N.filter (fun i => q i = 5)).card = 1 := one h hh
    have small2 : N.filter (fun i => k i = 2) = S.filter (G.Adj h) := filter_comm _ _ _
    rw [small2] at z
    omega
  have sum : (∑ h ∈ H, (S.filter (G.Adj h)).card) = S.card*2 := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (i : (Fin 25)) (hi : i ∈ S) : (∑ h ∈ H, if G.Adj h i then 1 else (0:ℕ)) = 2 := by
      simp_rw [G.adj_comm _ i,← card_filter]
      exact (mem_filter.mp hi).2
    rw [sum_congr (show S = S from rfl) eq,sum_const,smul_eq_mul]
  have same := (sum_eq_sum_iff_of_le column).mp (by rw [sum,sum_const,smul_eq_mul,four,size])
  exact fun h hh => (same h hh).symm

/- At 65 edges, the two complementary pairs consume at least four
incidences within the four doubles. At most two are available. -/
set_option maxHeartbeats 18000000 in
lemma noPairs (G : SimpleGraph (Fin 25)) (L : Finset (Fin 25)) (q k : (Fin 25) → ℕ)
    (degree : ∀ i, (L.filter (G.Adj i)).card + k i = q i)
    (low : (∑ i ∈ L, (L.filter (G.Adj i)).card) = 74)
    (limit : ∀ i ∈ L, (∑ j ∈ L.filter (G.Adj i), (q j-2*k j)) ≤ 19)
    (types : ∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ (k i = 1 ∨ k i = 2))) :
    let T := L.filter (fun i => k i = 1)
    let S := L.filter (fun i => k i = 2)
    T.card = 12 → S.card = 4 → (∀ i ∈ S, ∃ j ∈ S, G.Adj i j) → False := by
  intro T S single double pairs
  have ts : T ⊆ L := filter_subset _ _
  have base (i : (Fin 25)) (hi : i ∈ T) : q i = 6 ∧ k i = 1 := by
    obtain ⟨il,ki⟩ := mem_filter.mp hi
    have := types i il
    omega
  have point (i : (Fin 25)) (hi : i ∈ L) :
      (T.filter (G.Adj i)).card + (if k i = 1 then 1 else 0) + (if k i = 2 then 1 else 0) ≤
        (L.filter (G.Adj i)).card := by
    have sub : T.filter (G.Adj i) ⊆ L.filter (G.Adj i) := filter_subset_filter _ ts
    by_cases h : k i = 1
    · have a : (∑ _j ∈ T.filter (G.Adj i), (4:ℕ)) =
          ∑ j ∈ T.filter (G.Adj i), (q j-2*k j) := by
        apply sum_congr rfl
        intro j hj
        have := base j (mem_filter.mp hj).1
        omega
      have b := sum_le_sum_of_subset (f := fun j => q j-2*k j) sub
      rw [← a,sum_const,smul_eq_mul] at b
      have := limit i hi
      have := degree i
      have := base i (mem_filter.mpr ⟨hi,h⟩)
      rw [if_pos h,if_neg (by omega)]
      omega
    rw [if_neg h,add_zero]
    by_cases d : k i = 2
    · obtain ⟨j,hj,e⟩ := pairs i (mem_filter.mpr ⟨hi,d⟩)
      have neq : j ∉ T.filter (G.Adj i) := by
        intro p
        have u : k j = 1 := (mem_filter.mp (mem_filter.mp p).1).2
        have v : k j = 2 := (mem_filter.mp hj).2
        omega
      have a := card_le_card (insert_subset (mem_filter.mpr ⟨(mem_filter.mp hj).1,e⟩) sub)
      rw [card_insert_of_notMem neq] at a
      rwa [if_pos d]
    · rw [if_neg d,add_zero]
      exact card_le_card sub
  have swap : (∑ i ∈ L, (T.filter (G.Adj i)).card) = T.card * 5 := by
    simp only [card_filter]
    rw [sum_comm]
    have eq (j : (Fin 25)) (hj : j ∈ T) : (∑ i ∈ L, if G.Adj i j then 1 else (0:ℕ)) = 5 := by
      simp_rw [G.adj_comm _ j,← card_filter]
      change (L.filter (G.Adj j)).card = 5
      have := base j hj
      have := degree j
      omega
    rw [sum_congr (show T = T from rfl) eq,sum_const,smul_eq_mul]
  have z := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,low,swap,← card_filter,← card_filter] at z
  change T.card * 5 + T.card + S.card ≤ 74 at z
  omega

set_option maxHeartbeats 18000000 in
lemma exclude65 (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    let r := fun i => (L.filter (G.Adj i)).card
    L.card = 18 → (∑ i ∈ W, q i) = 130 →
    (∀ i, r i + k i = q i) → (∑ i ∈ L, k i) = 28 → (∑ i ∈ L, (7-q i)) = 24 →
    (∀ i ∈ L, (∑ j ∈ L.filter (G.Adj i), (q j-2*k j)) ≤ 19) →
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (L.filter (fun i => q i = 5)).card = 2 →
    (∀ h ∈ H, 2*((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 2) →
    (L.filter (fun i => k i = 1)).card = 12 → False := by
  intro L q k r size mass deg total deficit lim types twins fives column single
  have pos (i : (Fin 25)) (hi : i ∈ L) : 1 ≤ k i := by have := types i hi; omega
  have hiq (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by have := types i hi; omega
  have eq : (L.filter (fun i => k i = 1)).card =
      12 + (L.filter (fun i => k i = 3)).card :=
    (tripleCount G W H four full free tri common size hiq pos deg total twins).1
  have tighter (i : (Fin 25)) (hi : i ∈ L) : (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ (k i = 1 ∨ k i = 2)) := by
    have ne : k i ≠ 3 := by
      intro e
      have p : 0 < (L.filter (fun j => k j = 3)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
      omega
    have := types i hi
    omega
  have double : (L.filter (fun i => k i = 2)).card = 4 := by
    have cover := sum_congr (show L = L from rfl) fun i hi =>
      show (if k i = 1 then 1 else 0) + (if k i = 2 then 1 else 0) +
        (if k i = 4 then 1 else 0) = 1 by have := tighter i hi; split_ifs <;> omega
    rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,← card_filter,
      single,twins,sum_const,smul_eq_mul,mul_one,size] at cover
    omega
  have one (h : (Fin 25)) (hh : h ∈ H) :
      ((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 1 := by have := column h hh; omega
  have cols := otherThree G W H sub four full free tri hard mass double tighter twins one
  have pairs := twoBlocks G W H common tri double fives pos
    (fun i hi qi => show k i = 2 by have := tighter i hi; change q i = 5 at qi; omega) cols one
  have low : (∑ i ∈ L, r i) = 74 := by
    have z := sum_congr (show L = L from rfl) fun i hi =>
      show r i + k i + (7-q i) = 7 by have := deg i; have := hiq i hi; omega
    rw [sum_add_distrib,sum_add_distrib,total,deficit,sum_const,smul_eq_mul,size] at z
    omega
  exact noPairs G L q k deg low lim tighter single double pairs

/- Addition of an independent set to a cut, including its internal price. -/
noncomputable def dn (G : SimpleGraph (Fin 25)) (S : Finset (Fin 25)) (i : (Fin 25)) := (S.filter (G.Adj i)).card
noncomputable def crossing (G : SimpleGraph (Fin 25)) (W A : Finset (Fin 25)) := ∑ i ∈ W \ A, dn G A i

set_option maxHeartbeats 18000000 in
lemma swapDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) :
    (∑ i ∈ A, dn G B i) = ∑ i ∈ B, dn G A i := by
  simp only [dn,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm j i]

set_option maxHeartbeats 18000000 in
lemma addDN (G : SimpleGraph (Fin 25)) (A B : Finset (Fin 25)) (dis : Disjoint A B) (i : (Fin 25)) :
    dn G (A ∪ B) i = dn G A i + dn G B i := by
  unfold dn
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) dis)]

set_option maxHeartbeats 18000000 in
lemma eraseDN (G : SimpleGraph (Fin 25)) (A : Finset (Fin 25)) (i x : (Fin 25)) (hx : x ∈ A) (ix : G.Adj i x) :
    dn G (A.erase x) i + 1 = dn G A i := by
  have eq : (A.erase x).filter (G.Adj i) = (A.filter (G.Adj i)).erase x := by
    ext j
    simp only [mem_filter,mem_erase,and_assoc]
  unfold dn
  have p : x ∈ A.filter (G.Adj i) := mem_filter.mpr ⟨hx,ix⟩
  rw [eq,card_erase_of_mem p]
  have := card_pos.mpr (show (A.filter (G.Adj i)).Nonempty from ⟨x,p⟩)
  omega

set_option maxHeartbeats 18000000 in
lemma addFree (G : SimpleGraph (Fin 25)) (W A X : Finset (Fin 25)) (aw : A ⊆ W) (xw : X ⊆ W)
    (dis : Disjoint A X) (ind : ∀ i ∈ X, ∀ j ∈ X, ¬ G.Adj i j) :
    crossing G W (A ∪ X) + 2*(∑ i ∈ X, dn G A i) =
      crossing G W A + ∑ i ∈ X, dn G W i := by
  have c (B : Finset (Fin 25)) (bw : B ⊆ W) :
      crossing G W B + (∑ i ∈ B, dn G B i) = ∑ i ∈ B, dn G W i := countInside G W B bw
  have z := c (A ∪ X) (union_subset aw xw)
  have zero : (∑ i ∈ X, dn G X i) = 0 :=
    sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (ind i hi))
  rw [sum_union dis,sum_union dis] at z
  simp_rw [addDN G A X dis,sum_add_distrib,zero,swapDN G A X] at z
  have := c A aw
  omega

set_option maxHeartbeats 18000000 in
lemma charged (G : SimpleGraph (Fin 25)) (W H N : Finset (Fin 25)) (hw : H ⊆ W)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (full : ∀ i ∈ H, dn G W i = 7) (four : H.card = 4)
    (h : (Fin 25)) (hh : h ∈ H) (low : N ⊆ W \ H) (nh : ∀ i ∈ N, G.Adj h i)
    (six : ∀ i ∈ N, dn G W i = 6) (tri : G.CliqueFree 3) :
    crossing G W (H.erase h ∪ N) + 2*(∑ i ∈ N, dn G H i) = 21 + 8*N.card := by
  let J := H.erase h
  have jh : J ⊆ H := erase_subset _ _
  have jw := jh.trans hw
  have n : J.card = 3 := by unfold J; rw [card_erase_of_mem hh,four]
  have z : crossing G W J + (∑ i ∈ J, dn G J i) = ∑ i ∈ J, dn G W i := countInside G W J jw
  have zero : (∑ i ∈ J, dn G J i) = 0 := sum_eq_zero fun i hi =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj => free i (jh hi) j (jh hj))
  rw [zero,sum_congr (show J = J from rfl) (fun i hi => full i (jh hi)),sum_const,smul_eq_mul,n] at z
  have dis : Disjoint J N := disjoint_left.mpr fun i hi ni => (mem_sdiff.mp (low ni)).2 (jh hi)
  have a := addFree G W J N jw (low.trans sdiff_subset) dis fun i hi j hj ij =>
    tri _ (is3Clique_triple_iff.mpr ⟨nh i hi,nh j hj,ij⟩)
  rw [sum_congr (show N = N from rfl) six,sum_const,smul_eq_mul] at a
  have b := sum_congr (show N = N from rfl) fun i hi => eraseDN G H i h hh (nh i hi).symm
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b
  change (∑ i ∈ N, dn G (H.erase h) i) + N.card = ∑ i ∈ N, dn G H i at b
  unfold J at a z
  omega

/- Column switching with three high vertices and five low neighbors. -/
structure Frame (G : SimpleGraph (Fin 25)) (W H R T S : Finset (Fin 25)) : Prop where
  tri : G.CliqueFree 3
  common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z
  hw : H ⊆ W
  sub : R ⊆ W \ H
  four : H.card = 4
  full : ∀ h ∈ H, dn G W h = 7
  free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j
  six : ∀ i ∈ R, dn G W i = 6
  low : ∀ i ∈ R, dn G R i + dn G H i = 6
  single : ∀ i ∈ T, dn G H i = 1
  multi : ∀ i ∈ S, dn G H i = 2 ∨ dn G H i = 3
  meet : ∀ i ∈ W \ H, 1 ≤ dn G H i
  join : T ∪ S = R
  dis : Disjoint T S
  five : ∀ h ∈ H, (R.filter (G.Adj h)).card = 5
  cap : ∀ A ⊆ W, crossing G W A ≤ 48

variable {G : SimpleGraph (Fin 25)} {W H R T S : Finset (Fin 25)}

set_option maxHeartbeats 18000000 in
lemma Frame.tr (f : Frame G W H R T S) : T ⊆ R := f.join ▸ subset_union_left
set_option maxHeartbeats 18000000 in
lemma Frame.sr (f : Frame G W H R T S) : S ⊆ R := f.join ▸ subset_union_right
set_option maxHeartbeats 18000000 in
lemma Frame.rw (f : Frame G W H R T S) : R ⊆ W := f.sub.trans sdiff_subset

set_option maxHeartbeats 18000000 in
lemma Frame.floor (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H) :
    7 ≤ ∑ i ∈ R.filter (G.Adj h), dn G H i := by
  have eq := charged G W H (R.filter (G.Adj h)) f.hw f.free f.full f.four h hh
    ((filter_subset _ _).trans f.sub) (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => f.six i (mem_filter.mp hi).1) f.tri
  have b := f.cap _ (union_subset ((erase_subset h H).trans f.hw)
    ((filter_subset (G.Adj h) R).trans f.rw))
  rw [f.five h hh] at eq
  omega

set_option maxHeartbeats 18000000 in
lemma Frame.base (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (N : Finset (Fin 25)) (en : N = R.filter (G.Adj h))
    (pay : (∑ i ∈ N, dn G H i) = 7) :
    crossing G W (H.erase h ∪ N) = 47 := by
  subst N
  have eq := charged G W H _ f.hw f.free f.full f.four h hh
    ((filter_subset _ _).trans f.sub) (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => f.six i (mem_filter.mp hi).1) f.tri
  rw [pay,f.five h hh] at eq
  omega

set_option maxHeartbeats 18000000 in
lemma Frame.two (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (N : Finset (Fin 25)) (en : N = R.filter (G.Adj h))
    (pay : (∑ i ∈ N, dn G H i) = 7) (t : (Fin 25)) (ht : t ∈ T \ N) : 2 ≤ dn G N t := by
  obtain ⟨tt,tn⟩ := mem_sdiff.mp ht
  have tr := f.tr tt
  have th := (mem_sdiff.mp (f.sub tr)).2
  have out : t ∉ H.erase h ∪ N := fun p =>
    (mem_union.mp p).elim (fun e => th (mem_erase.mp e).2) tn
  have ns : N ⊆ R := by rw [en]; exact filter_subset _ _
  have dis : Disjoint (H.erase h) N := disjoint_left.mpr fun i hi ni =>
    (mem_sdiff.mp (f.sub (ns ni))).2 (mem_erase.mp hi).2
  have aw := union_subset ((erase_subset h H).trans f.hw) (ns.trans f.rw)
  have tw : ({t} : Finset (Fin 25)) ⊆ W := singleton_subset_iff.mpr (f.rw tr)
  have eq := addFree G W _ _ aw tw (disjoint_singleton_right.mpr out) (by simp)
  rw [sum_singleton,sum_singleton,f.base h hh N en pay,f.six t tr,addDN G _ _ dis] at eq
  have lim := f.cap _ (union_subset aw tw)
  have hb : dn G (H.erase h) t ≤ dn G H t :=
    card_le_card (filter_subset_filter _ (erase_subset h H))
  have := f.single t tt
  omega

set_option maxHeartbeats 18000000 in
lemma Frame.improve (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (N : Finset (Fin 25)) (en : N = R.filter (G.Adj h))
    (pay : (∑ i ∈ N, dn G H i) = 7)
    (tight : ∀ i ∈ T \ N, dn G N i = 2)
    (x : (Fin 25)) (hx : x ∈ N) (kx : dn G H x = 2) (many : 3 ≤ dn G T x) : False := by
  have ns : N ⊆ R := by rw [en]; exact filter_subset _ _
  have adj (i : (Fin 25)) (hi : i ∈ N) : G.Adj h i := (mem_filter.mp (en ▸ hi)).2
  let J := H.erase h
  let B := N.erase x
  let Y := T.filter (G.Adj x)
  have bn : B ⊆ N := erase_subset _ _
  have jh : J ⊆ H := erase_subset _ _
  have dis : Disjoint J B := disjoint_left.mpr fun i hi bi =>
    (mem_sdiff.mp (f.sub (ns (bn bi)))).2 (jh hi)
  have aw := union_subset (jh.trans f.hw) (bn.trans (ns.trans f.rw))
  have ys : Y ⊆ T \ N := by
    intro i hi
    obtain ⟨it,xi⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨it,fun ni => f.tri _ (is3Clique_triple_iff.mpr ⟨adj x hx,adj i ni,xi⟩)⟩
  have yr : Y ⊆ R := (filter_subset _ _).trans f.tr
  have dy : Disjoint (J ∪ B) Y := disjoint_left.mpr fun i hi yi =>
    (mem_union.mp hi).elim (fun p => (mem_sdiff.mp (f.sub (yr yi))).2 (jh p))
      (fun p => (mem_sdiff.mp (ys yi)).2 (bn p))
  have cost := charged G W H B f.hw f.free f.full f.four h hh
    (bn.trans (ns.trans f.sub)) (fun i hi => adj i (bn hi)) (fun i hi => f.six i (ns (bn hi))) f.tri
  have n : N.card = 5 := en ▸ f.five h hh
  have card : B.card = 4 := by unfold B; rw [card_erase_of_mem hx,n]
  have s : (∑ i ∈ B, dn G H i) + dn G H x = ∑ i ∈ N, dn G H i :=
    sum_erase_add _ (fun i => dn G H i) hx
  have base : crossing G W (J ∪ B) = 43 := by unfold J; omega
  have eq := addFree G W _ _ aw (yr.trans f.rw) dy (fun i hi j hj ij =>
    f.tri _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,ij⟩))
  have low := sum_le_sum (s := Y) fun i hi => show dn G (J ∪ B) i ≤ 2 by
    rw [addDN G _ _ dis]
    have hi1 : dn G J i ≤ dn G H i := card_le_card (filter_subset_filter _ jh)
    have hi2 : dn G B i + 1 = dn G N i := eraseDN G N i x hx (mem_filter.mp hi).2.symm
    have := f.single i (mem_filter.mp hi).1
    have := tight i (ys hi)
    omega
  rw [sum_const,smul_eq_mul] at low
  rw [base,sum_congr (show Y = Y from rfl) (fun i hi => f.six i (yr hi)),sum_const,smul_eq_mul] at eq
  have b := f.cap _ (union_subset aw (yr.trans f.rw))
  change 3 ≤ Y.card at many
  omega

/- At a column of minimum weight, the outside single vertices must
each send two edges into the column. Count the available incidences. -/
variable {G : SimpleGraph (Fin 25)} {W H R T S : Finset (Fin 25)}

set_option maxHeartbeats 18000000 in
lemma Frame.degrees (f : Frame G W H R T S) (i : (Fin 25)) (hi : i ∈ R) :
    dn G T i + dn G S i + dn G H i = 6 := by
  rw [← addDN G _ _ f.dis,f.join]
  exact f.low i hi

set_option maxHeartbeats 18000000 in
lemma Frame.spent (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (N : Finset (Fin 25)) (en : N = R.filter (G.Adj h))
    (pay : (∑ i ∈ N, dn G H i) = 7)
    (singles : dn G T h = 3)
    (enough : 29 ≤ 2*T.card + ∑ i ∈ N, dn G S i) :
    (2*T.card + (∑ i ∈ N, dn G S i) = 29) ∧
      (∀ i ∈ T \ N, dn G N i = 2) := by
  have ns : N ⊆ R := by rw [en]; exact filter_subset _ _
  have n : N.card = 5 := by rw [en,f.five h hh]
  have sum := sum_congr (show N = N from rfl) fun i hi => f.degrees i (ns hi)
  rw [sum_add_distrib,sum_add_distrib,pay,sum_const,smul_eq_mul,n,swapDN G N T] at sum
  have intEq : T ∩ N = T.filter (G.Adj h) := by
    rw [en]
    ext i
    simp only [mem_inter,mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,f.tr p.1,p.2⟩⟩
  have nc : (T \ N).card + 3 = T.card := by
    have z := card_sdiff_add_card_inter T N
    rw [intEq] at z
    unfold dn at singles
    rwa [singles] at z
  have nd : (∑ i ∈ T \ N, dn G N i) ≤ ∑ i ∈ T, dn G N i :=
    sum_le_sum_of_subset sdiff_subset
  have all := f.two h hh N en pay
  have low := sum_le_sum all
  rw [sum_const,smul_eq_mul] at low
  refine ⟨by omega,?_⟩
  have eq := (sum_eq_sum_iff_of_le all).mp (by rw [sum_const,smul_eq_mul]; omega)
  exact fun i hi => (eq i hi).symm

set_option maxHeartbeats 18000000 in
lemma Frame.splitColumn (f : Frame G W H R T S) (h : (Fin 25)) (hh : h ∈ H)
    (doubles : ∀ i ∈ S, G.Adj h i → dn G H i = 2) :
    (∑ i ∈ R.filter (G.Adj h), dn G H i) = 5 + dn G S h ∧ 2 ≤ dn G S h := by
  let N := R.filter (G.Adj h)
  have t : N.filter (fun i => i ∈ S) = S.filter (G.Adj h) := by
    ext i
    simp only [N,mem_filter]
    exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨f.sr p.1,p.2⟩,p.1⟩⟩
  have one (i : (Fin 25)) (hi : i ∈ N) : dn G H i = 1 + (if i ∈ S then 1 else 0) := by
    obtain ⟨ir,e⟩ := mem_filter.mp hi
    split
    next is => exact doubles i is e
    next no =>
      rw [← f.join] at ir
      exact f.single i ((mem_union.mp ir).resolve_right no)
  have eq := sum_congr (show N = N from rfl) one
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,t,
    show N.card = 5 from f.five h hh] at eq
  have lb : 7 ≤ ∑ i ∈ N, dn G H i := f.floor h hh
  rw [eq] at lb
  exact ⟨eq,show 2 ≤ (S.filter (G.Adj h)).card by omega⟩

set_option maxHeartbeats 18000000 in
lemma Frame.tripled (f : Frame G W H R T S) (nt : T.card = 13) (ns : S.card = 3)
    (a : (Fin 25)) (ha : a ∈ S) (ka : dn G H a = 3) (unique : ∀ i ∈ S, dn G H i = 3 → i = a) :
    False := by
  obtain ⟨h,hh,miss⟩ : ∃ h ∈ H, ¬ G.Adj a h := by
    by_contra! no
    have z : dn G H a = 4 := by unfold dn; rw [filter_true_of_mem no,f.four]
    omega
  have doubles (i : (Fin 25)) (hi : i ∈ S) (e : G.Adj h i) : dn G H i = 2 :=
    (f.multi i hi).resolve_right fun eq => miss ((unique i hi eq) ▸ e.symm)
  obtain ⟨sum,lo⟩ := f.splitColumn h hh doubles
  have no : a ∉ S.filter (G.Adj h) := fun p => miss (mem_filter.mp p).2.symm
  have b := card_le_card (insert_subset ha (filter_subset (G.Adj h) S))
  rw [card_insert_of_notMem no,ns] at b
  have sh : dn G S h = 2 := le_antisymm (show (S.filter (G.Adj h)).card ≤ 2 by omega) lo
  have bh : dn G R h = 5 := f.five h hh
  rw [← f.join,addDN G _ _ f.dis] at bh
  let N := R.filter (G.Adj h)
  have pay : (∑ i ∈ N, dn G H i) = 7 := by rw [sum,sh]
  have an : R.filter (G.Adj a) ⊆ N := by
    intro i hi
    obtain ⟨ir,ai⟩ := mem_filter.mp hi
    obtain ⟨g,gi⟩ := card_pos.mp (show 0 < (H.filter (G.Adj i)).card from f.meet i (f.sub ir))
    obtain ⟨gh,ig⟩ := mem_filter.mp gi
    have eq : (H \ H.filter (G.Adj a)).card = 1 := by
      rw [card_sdiff_of_subset (filter_subset _ _),f.four,show (H.filter (G.Adj a)).card = 3 from ka]
    have gm : g ∈ H \ H.filter (G.Adj a) := mem_sdiff.mpr ⟨gh,fun p =>
      f.tri _ (is3Clique_triple_iff.mpr ⟨ai,(mem_filter.mp p).2,ig⟩)⟩
    have ge := card_le_one.mp eq.le g gm h (mem_sdiff.mpr ⟨hh,fun p => miss (mem_filter.mp p).2⟩)
    exact mem_filter.mpr ⟨ir,ge ▸ ig.symm⟩
  have z : 3 ≤ ∑ i ∈ N, dn G S i := by
    rw [swapDN]
    have e : dn G R a = 3 := by have := f.low a (f.sr ha); omega
    have l : dn G R a ≤ dn G N a := card_le_card fun i hi => mem_filter.mpr ⟨an hi,(mem_filter.mp hi).2⟩
    exact e.ge.trans (l.trans (single_le_sum (f := fun i => dn G N i) (fun _ _ => Nat.zero_le _) ha))
  have tight := (f.spent h hh N rfl pay (by omega) (by omega)).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter (G.Adj h)).card from (show 0 < dn G S h by omega))
  obtain ⟨xs,hx⟩ := mem_filter.mp hx
  have kx := doubles x xs hx
  apply f.improve h hh N rfl pay tight x (mem_filter.mpr ⟨f.sr xs,hx⟩) kx
  have bound : S.filter (G.Adj x) ⊆ S \ S.filter (G.Adj h) := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1,fun p => f.tri _
      (is3Clique_triple_iff.mpr ⟨hx,(mem_filter.mp p).2,(mem_filter.mp hi).2⟩)⟩
  have l := card_le_card bound
  rw [card_sdiff_of_subset (filter_subset _ _),ns] at l
  change dn G S x ≤ 3 - dn G S h at l
  have := f.degrees x (f.sr xs)
  omega

/- When all four multiple incidences are doubles, every residual
vertex meets at least one of the four. -/
variable {G : SimpleGraph (Fin 25)} {W H R T S : Finset (Fin 25)}

set_option maxHeartbeats 18000000 in
lemma Frame.opposite (f : Frame G W H R T S) (ns : S.card = 4)
    (d : ∀ i ∈ S, dn G H i = 2) (bal : ∀ h ∈ H, dn G S h = 2)
    (x : (Fin 25)) (hx : x ∈ S) : 1 ≤ dn G S x := by
  let U := H.filter (G.Adj x)
  have u : U.card = 2 := d x hx
  obtain ⟨y,hy,miss⟩ : ∃ y ∈ S, dn G U y = 0 := by
    by_contra! bad
    have le (y : (Fin 25)) (hy : y ∈ S) : 1 ≤ dn G U y := by have := bad y hy; omega
    have xx : dn G U x = 2 := by
      unfold dn
      rw [filter_true_of_mem (show ∀ i ∈ U, G.Adj x i from fun _ hi => (mem_filter.mp hi).2),u]
    have lt := sum_lt_sum le ⟨x,hx,by omega⟩
    rw [sum_const,smul_eq_mul,ns,swapDN G S U,
      sum_congr (show U = U from rfl) (fun i hi => bal i (mem_filter.mp hi).1),
      sum_const,smul_eq_mul,u] at lt
    omega
  let Y := H.filter (G.Adj y)
  have v : Y.card = 2 := d y hy
  have dis : Disjoint U Y := disjoint_left.mpr fun h hu hv => by
    have p : 0 < (U.filter (G.Adj y)).card :=
      card_pos.mpr ⟨h,mem_filter.mpr ⟨hu,(mem_filter.mp hv).2⟩⟩
    exact (Nat.ne_of_gt p) miss
  have all : U ∪ Y = H := eq_of_subset_of_card_le
    (union_subset (filter_subset _ _) (filter_subset _ _)) (by rw [card_union_of_disjoint dis,u,v,f.four])
  have xy : x ≠ y := by
    intro e
    have eq : U.filter (G.Adj y) = U := filter_true_of_mem fun _ hi => e ▸ (mem_filter.mp hi).2
    unfold dn at miss
    rw [eq,u] at miss
    contradiction
  have edge : G.Adj x y := by
    by_contra ne
    obtain ⟨z,hz,xz,yz⟩ := f.common x (f.rw (f.sr hx)) y (f.rw (f.sr hy)) xy ne
    by_cases zh : z ∈ H
    · exact disjoint_left.mp dis (mem_filter.mpr ⟨zh,xz⟩) (mem_filter.mpr ⟨zh,yz⟩)
    obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (H.filter (G.Adj z)).card from f.meet z (mem_sdiff.mpr ⟨hz,zh⟩))
    obtain ⟨he,zh⟩ := mem_filter.mp hh
    rw [← all] at he
    rcases mem_union.mp he with g|g
    · exact f.tri _ (is3Clique_triple_iff.mpr ⟨xz,(mem_filter.mp g).2,zh⟩)
    · exact f.tri _ (is3Clique_triple_iff.mpr ⟨yz,(mem_filter.mp g).2,zh⟩)
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,edge⟩⟩

set_option maxHeartbeats 18000000 in
lemma Frame.sends (f : Frame G W H R T S)
    (pay : ∀ h ∈ H, (∑ i ∈ R.filter (G.Adj h), dn G H i) = 7)
    (t : (Fin 25)) (ht : t ∈ T) : 1 ≤ dn G S t := by
  by_contra! none
  let X := R.filter (G.Adj t)
  have sub : X ⊆ T := by
    intro i hi
    obtain ⟨ir,ti⟩ := mem_filter.mp hi
    rw [← f.join] at ir
    refine (mem_union.mp ir).resolve_right fun p => ?_
    have : 1 ≤ dn G S t := card_pos.mpr ⟨i,mem_filter.mpr ⟨p,ti⟩⟩
    omega
  have n : X.card = 5 := show dn G R t = 5 by
    have := f.low t (f.tr ht)
    have := f.single t ht
    omega
  let U := H \ H.filter (G.Adj t)
  have u : U.card = 3 := by
    unfold U
    rw [card_sdiff_of_subset (filter_subset _ _),f.four,show (H.filter (G.Adj t)).card = 1 from f.single t ht]
  have two (h : (Fin 25)) (hh : h ∈ U) : 2 ≤ dn G X h := by
    obtain ⟨hh,hm⟩ := mem_sdiff.mp hh
    have miss : t ∉ R.filter (G.Adj h) := fun p => hm (mem_filter.mpr ⟨hh,(mem_filter.mp p).2.symm⟩)
    have b := f.two h hh _ rfl (pay h hh) t (mem_sdiff.mpr ⟨ht,miss⟩)
    unfold dn X
    rw [filter_comm]
    exact b
  have b := sum_le_sum two
  rw [sum_const,smul_eq_mul,u,swapDN G U X] at b
  have c := sum_le_sum (s := X) fun i hi =>
    show dn G U i ≤ 1 from (card_le_card (filter_subset_filter _ (show U ⊆ H from sdiff_subset))).trans
      (f.single i (sub hi)).le
  rw [sum_const,smul_eq_mul,n] at c
  have b' : 3*2 ≤ ∑ i ∈ X, dn G U i := b
  omega

set_option maxHeartbeats 18000000 in
lemma Frame.doubled (f : Frame G W H R T S) (nt : T.card = 12) (ns : S.card = 4)
    (d : ∀ i ∈ S, dn G H i = 2) : False := by
  have col (h : (Fin 25)) (hh : h ∈ H) := f.splitColumn h hh (fun i hi _ => d i hi)
  have le (h : (Fin 25)) (hh : h ∈ H) : 2 ≤ dn G S h := (col h hh).2
  have bal (h : (Fin 25)) (hh : h ∈ H) : dn G S h = 2 := by
    have total := (sum_eq_sum_iff_of_le le).mp (by
      rw [swapDN G H S,sum_congr (show S = S from rfl) d,sum_const,sum_const,
        smul_eq_mul,smul_eq_mul,f.four,ns])
    exact (total h hh).symm
  have pay (h : (Fin 25)) (hh : h ∈ H) : (∑ i ∈ R.filter (G.Adj h), dn G H i) = 7 := by
    rw [(col h hh).1,bal h hh]
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < H.card by rw [f.four]; decide)
  let N := R.filter (G.Adj h)
  have n : N.card = 5 := f.five h hh
  have bh : dn G R h = 5 := f.five h hh
  rw [← f.join,addDN G _ _ f.dis,bal h hh] at bh
  have one (i : (Fin 25)) (hi : i ∈ N) : 1 ≤ dn G S i := by
    have ir := (mem_filter.mp hi).1
    rw [← f.join] at ir
    rcases mem_union.mp ir with t|s
    · exact f.sends pay i t
    · exact f.opposite ns d bal i s
  have z := sum_le_sum one
  rw [sum_const,smul_eq_mul,n] at z
  obtain ⟨eq,tight⟩ := f.spent h hh N rfl (pay h hh) (by omega) (by omega)
  have precise := (sum_eq_sum_iff_of_le one).mp (by rw [sum_const,smul_eq_mul,n]; omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter (G.Adj h)).card from
    (show 0 < dn G S h by rw [bal h hh]; decide))
  obtain ⟨xs,hx⟩ := mem_filter.mp hx
  have xn : x ∈ N := mem_filter.mpr ⟨f.sr xs,hx⟩
  apply f.improve h hh N rfl (pay h hh) tight x xn (d x xs)
  have := precise x xn
  have := f.degrees x (f.sr xs)
  have := d x xs
  omega

/- Delete the high vertices and their two common degree-four neighbors.
The sixteen remaining vertices have degree six in the original graph. -/
set_option maxHeartbeats 18000000 in
lemma exclude66 (G : SimpleGraph (Fin 25)) (W H : Finset (Fin 25)) (sub : H ⊆ W) (four : H.card = 4)
    (full : ∀ h ∈ H, (W.filter (G.Adj h)).card = 7)
    (free : ∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z)
    (hard : ¬ ∃ c : (Fin 25) → Bool,
      (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34) :
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    L.card = 18 → (∑ i ∈ W, q i) = 132 →
    (∀ i, (L.filter (G.Adj i)).card + k i = q i) → (∑ i ∈ L, k i) = 28 →
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (L.filter (fun i => q i = 5)).card = 0 →
    ((L.filter (fun i => k i = 1)).card = 12 ∨ (L.filter (fun i => k i = 1)).card = 13) → False := by
  intro L q k size mass deg total types twins noFive choices
  let F := L.filter (fun i => k i = 4)
  let R := L \ F
  let T := L.filter (fun i => k i = 1)
  let S := R \ T
  let Y := L.filter (fun i => k i = 3)
  have fs : F ⊆ L := filter_subset _ _
  have rl : R ⊆ L := sdiff_subset
  have sr : S ⊆ R := sdiff_subset
  have rn : R.card = 16 := by unfold R; rw [card_sdiff_of_subset fs,size,show F.card = 2 from twins]
  have tr : T ⊆ R := by
    intro i hi
    obtain ⟨il,ki⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨il,fun p => by have u : k i = 4 := (mem_filter.mp p).2; omega⟩
  have split : S.card = 16-T.card := by unfold S; rw [card_sdiff_of_subset tr,rn]
  have pos (i : (Fin 25)) (hi : i ∈ L) : 1 ≤ k i := by have := types i hi; omega
  have hiq (i : (Fin 25)) (hi : i ∈ L) : q i ≤ 6 := by have := types i hi; omega
  have six (i : (Fin 25)) (hi : i ∈ R) : q i = 6 ∧ k i ≤ 3 := by
    have ne : q i ≠ 5 := by
      intro qi
      have p : 0 < (L.filter (fun z => q z = 5)).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨rl hi,qi⟩⟩
      omega
    have m : k i ≠ 4 := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨rl hi,e⟩)
    have := types i (rl hi)
    omega
  have a (i : (Fin 25)) (hi : i ∈ S) : k i = 2 ∨ k i = 3 := by
    have ne : k i ≠ 1 := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨rl (sr hi),e⟩)
    have := pos i (rl (sr hi))
    have := six i (sr hi)
    omega
  have frame : Frame G W H R T S := by
    refine ⟨tri,common,sub,rl,four,full,free,fun i hi => (six i hi).1,?_,
      fun i hi => (mem_filter.mp hi).2,a,pos,union_sdiff_of_subset tr,disjoint_sdiff_self_right,?_,?_⟩
    · intro i hi
      have eq : R.filter (G.Adj i) = L.filter (G.Adj i) := by
        refine Subset.antisymm (filter_subset_filter _ rl) ?_
        intro j hj
        obtain ⟨jl,ij⟩ := mem_filter.mp hj
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨jl,?_⟩,ij⟩
        intro jf
        have kj : k j = 4 := (mem_filter.mp jf).2
        have p : 0 < (L.filter (G.Adj j)).card :=
          card_pos.mpr ⟨i,mem_filter.mpr ⟨rl hi,ij.symm⟩⟩
        have := types j jl
        have := deg j
        omega
      change (R.filter (G.Adj i)).card + k i = 6
      rw [eq,deg,(six i hi).1]
    · intro h hh
      have cover : F ⊆ W.filter (G.Adj h) := by
        intro i fi
        obtain ⟨il,ki⟩ := mem_filter.mp fi
        have eq : H.filter (G.Adj i) = H :=
          eq_of_subset_of_card_le (filter_subset _ _) (four.trans ki.symm).le
        have e : h ∈ H.filter (G.Adj i) := by rw [eq]; exact hh
        exact mem_filter.mpr ⟨(mem_sdiff.mp il).1,(mem_filter.mp e).2.symm⟩
      have eq : R.filter (G.Adj h) = W.filter (G.Adj h) \ F := by
        ext i
        simp only [R,L,mem_filter,mem_sdiff]
        exact ⟨fun p => ⟨⟨p.1.1.1,p.2⟩,p.1.2⟩,
          fun p => ⟨⟨⟨p.1.1,fun ih => free h hh i ih p.1.2⟩,p.2⟩,p.1.2⟩⟩
      rw [eq,card_sdiff_of_subset cover,full h hh,show F.card = 2 from twins]
    · intro A aw
      let c := fun i => decide (i ∈ A)
      have loss : 34 < ∑ i ∈ W, ∑ j ∈ W,
          if G.Adj i j ∧ c i = c j then (1:ℕ) else 0 := lt_of_not_ge fun p => hard ⟨c,p⟩
      have eq := OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.cut G W A aw
      change (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) +
        2*crossing G W A = ∑ i ∈ W, q i at eq
      omega
  have n : T.card = 12 + Y.card := (tripleCount G W H four full free tri common size hiq pos deg total twins).1
  change T.card = 12 ∨ T.card = 13 at choices
  rcases choices with t|t
  · apply frame.doubled t (by omega)
    intro i hi
    have ne : k i ≠ 3 := by
      intro ki
      have : 0 < Y.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨rl (sr hi),ki⟩⟩
      omega
    exact (a i hi).resolve_right ne
  · obtain ⟨i,iy⟩ := card_pos.mp (show 0 < Y.card by omega)
    obtain ⟨il,ki⟩ := mem_filter.mp iy
    have is : i ∈ S := by
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨il,?_⟩,?_⟩
      · intro fi
        have p : k i = 4 := (mem_filter.mp fi).2
        omega
      · intro it
        have p : k i = 1 := (mem_filter.mp it).2
        omega
    apply frame.tripled t (by omega) i is ki
    intro j js kj
    exact card_le_one.mp (show Y.card ≤ 1 by omega) j
      (mem_filter.mpr ⟨rl (sr js),kj⟩) i (mem_filter.mpr ⟨il,ki⟩)

/- Complete the four-high case without a graph catalogue. -/
set_option maxHeartbeats 18000000 in
lemma closeProfile (G : SimpleGraph (Fin 25)) (W : Finset (Fin 25)) (size : W.card = 22)
    (tri : G.CliqueFree 3)
    (common : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y → ∃ z ∈ W, G.Adj x z ∧ G.Adj y z) :
    let H := W.filter fun i => (W.filter (G.Adj i)).card = 7
    H.card = 4 → (∀ i ∈ H, ∀ j ∈ H, ¬ G.Adj i j) →
    let total := ∑ j ∈ W, (W.filter (G.Adj j)).card
    let L := W \ H
    let q := fun i => (W.filter (G.Adj i)).card
    let k := fun i => (H.filter (G.Adj i)).card
    (total = 132 ∨ total = 130) →
    (∀ i ∈ L, (q i = 4 ∧ k i = 4) ∨ (q i = 5 ∧ k i = 2) ∨
      (q i = 6 ∧ 1 ≤ k i ∧ k i ≤ 3)) →
    (L.filter (fun i => k i = 4)).card = 2 →
    (L.filter (fun i => q i = 5)).card = 132-total →
    (∀ h ∈ H, 2*((L.filter (G.Adj h)).filter (fun i => q i = 5)).card = 132-total) →
    ((L.filter (fun i => k i = 1)).card = 12 ∨
      total = 132 ∧ (L.filter (fun i => k i = 1)).card = 13) →
    ∃ c : (Fin 25) → Bool, (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c i = c j then (1:ℕ) else 0) ≤ 34 := by
  intro H four free total L q k mass types twins fives col count
  by_contra hard
  have sub : H ⊆ W := filter_subset _ _
  have full (h : (Fin 25)) (hh : h ∈ H) : q h = 7 := (mem_filter.mp hh).2
  have n : L.card = 18 := by unfold L; rw [card_sdiff_of_subset sub,size,four]
  have deg (i : (Fin 25)) : (L.filter (G.Adj i)).card + k i = q i := by
    simp only [L,k,q,card_filter]
    exact sum_sdiff sub
  have hs : (∑ h ∈ H, q h) = 28 := by
    rw [sum_congr (show H = H from rfl) full,sum_const,smul_eq_mul,four]
  have all : (∑ i ∈ L, k i) = 28 := by
    have e := countInside G W H sub
    have z : (∑ i ∈ H, (H.filter (G.Adj i)).card) = 0 :=
      sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr (free i hi))
    rw [z,add_zero] at e
    exact e.trans hs
  rcases mass with m|m
  · rw [m] at fives
    exact exclude66 G W H sub four full free tri common hard n m deg all types twins fives
      (count.imp_right (fun h => h.2))
  · have rest : (∑ i ∈ L, (7-q i)) = 24 := by
      have eq := sum_congr (show L = L from rfl) fun i hi =>
        show q i + (7-q i) = 7 by have := types i hi; omega
      rw [sum_add_distrib,sum_const,smul_eq_mul,n] at eq
      have sum : (∑ i ∈ L, q i) + (∑ i ∈ H, q i) = total := sum_sdiff sub
      omega
    have lim (i : (Fin 25)) (_ : i ∈ L) :
        (∑ j ∈ L.filter (G.Adj i), (q j - 2*k j)) ≤ 19 := by
      have u : 14*H.card + 2*(∑ j ∈ L.filter (G.Adj i), (q j - 2*k j)) + 34 < total :=
        move G W H (L.filter (G.Adj i)) sub (filter_subset _ _) full free
          (fun x hx y hy e => tri _ (is3Clique_triple_iff.mpr
            ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,e⟩)) hard
      omega
    rw [m] at fives col
    exact exclude65 G W H sub four full free tri common hard n m deg all rest lim types twins fives col
      (count.resolve_right (fun h => by omega))

end Order22Four

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro W size G tri q support maximal _ _ _ _ _ _ _ profile
  obtain ⟨four,free,mass,types,twins,fives,col,count⟩ := profile
  exact Order22Four.closeProfile G W size tri
    (OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1.saturate G W tri support maximal)
    four free mass types twins fives col count
