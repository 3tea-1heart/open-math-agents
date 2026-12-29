import FormalConjectures.ErdosProblems.«827»
import Mathlib

/-!
# Clean extensions of four points in Erdős 827
Credit: @minimumnz

This file proves n(5) ≤ 58 unconditionally in the stated general position
and gives two necessary configurations for an obstruction at 37. The
conclusion at 37 is conditional on H1 and H2.

Call a four bad if two of its triangles have equal radius. Call a five
clean if it contains no bad four. For a good four Q and a triple T in Q,
L(Q,T) consists of outside points z making a clean five and a collision
between T and the triangle through z, the fourth point and one vertex
of T. Count z only once per Q even when there are several witnesses.
A clean five with a collision contributes at least four flags. Each
good four supports at most 24 flags.

Let D count bad fours and N count fives containing one. Double counting
ordered pairs of adjacent bad fours gives
  5 N + 40 D ≤ 5 (n − 4) D + 30 choose(n,3).
If n = 58 and there is no rainbow five, every bound has to be sharp.
Two bad fours inside a five then force all five fours bad. Some triple
has at least six bad extensions, forcing an all-bad nine, impossible
by the chord bound. At n = 37 the distribution of distinct extensions
forces a large upper tail, with a denser alternative if it stops at eight.

Background and attribution
* Martínez and Roldán-Pensado, Theorem 1.2, https://arxiv.org/abs/1402.6276.
  We account separately for triangles sharing an edge in the five-point count.
* Mason Chambers, the earlier 64-point bound, https://github.com/chambersmason/erdos827-n5-le-64.
* Marcus Buffett and @lettucrisp on shadow overlap, @Alex-Bouchet on
  the nine-point refinement (LTS discussion of this problem). The shadow
  proof and its equality propagation below are written here from scratch.
* Chord geometry by @ivillar and @Genbox, source recorded below.
-/

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R5

namespace FiveCount

open Finset
open scoped Classical

/-- Count a finite relation by either coordinate. -/
theorem count_flip {α β : Type} (S : Finset α) (D : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    (∑ a ∈ S, (D.filter fun b => r a b).card) =
    ∑ b ∈ D, (S.filter fun a => r a b).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Two ordered, different neighbors of a common vertex. -/
theorem double_fibers {α β : Type} (S : Finset α) (D : Finset β)
    (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    (∑ a ∈ S, (D.filter (r a)).card * ((D.filter (r a)).card - 1)) =
    ∑ v ∈ D.offDiag, (S.filter fun a => r a v.1 ∧ r a v.2).card := by
  rw [← count_flip S D.offDiag (fun a v => r a v.1 ∧ r a v.2)]
  refine sum_congr rfl fun i _ => ?_
  have h : D.offDiag.filter (fun v => r i v.1 ∧ r i v.2) = (D.filter (r i)).offDiag := by
    ext v
    simp only [mem_filter, mem_offDiag]
    tauto
  rw [h, offDiag_card, Nat.mul_sub, mul_one]

theorem above_one {α : Type} [DecidableEq α] (X Q : Finset α) (k : ℕ)
    (h : Q ⊆ X) (hq : Q.card = k) :
    ((X.powersetCard (k + 1)).filter fun Y => Q ⊆ Y) =
      (X \ Q).image (fun x => insert x Q) := by
  ext Y
  simp only [mem_filter, mem_powersetCard, mem_image, mem_sdiff]
  constructor
  · rintro ⟨⟨hy,cy⟩,hqy⟩
    have pos := card_sdiff_add_card_eq_card hqy
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Y \ Q).card by omega)
    obtain ⟨xi,xo⟩ := mem_sdiff.mp hx
    exact ⟨x,⟨hy xi,xo⟩,eq_of_subset_of_card_le (insert_subset xi hqy)
      (by rw [card_insert_of_notMem xo]; omega)⟩
  · rintro ⟨x,⟨xi,xo⟩,rfl⟩
    exact ⟨⟨insert_subset xi h,by rw [card_insert_of_notMem xo,hq]⟩, subset_insert ..⟩

theorem size_above {α : Type} [DecidableEq α] (X Q : Finset α) (k : ℕ)
    (h : Q ⊆ X) (hq : Q.card = k) :
    ((X.powersetCard (k + 1)).filter fun Y => Q ⊆ Y).card = X.card - k := by
  rw [above_one X Q k h hq, card_image_of_injOn]
  · have := card_sdiff_add_card_eq_card h
    omega
  · intro u hu v hv he
    change insert u Q = insert v Q at he
    have hi : u ∈ insert v Q := he ▸ mem_insert_self u Q
    exact (mem_insert.mp hi).resolve_right (mem_sdiff.mp hu).2

theorem below_inside {α : Type} [DecidableEq α] (X D : Finset α) (k : ℕ)
    (h : D ⊆ X) :
    (X.powersetCard k).filter (fun Y => Y ⊆ D) = D.powersetCard k := by
  ext y
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun hh => ⟨hh.2,hh.1.2⟩, fun hh => ⟨⟨hh.1.trans h,hh.2⟩,hh.1⟩⟩

/-- An ordered pair of different four-sets containing a common triple
has a unique five-set union. Both multiplicities are zero otherwise. -/
theorem same_overlap {α : Type} [DecidableEq α] (X U V : Finset α)
    (hu : U ∈ X.powersetCard 4) (hv : V ∈ X.powersetCard 4) (ne : U ≠ V) :
    ((X.powersetCard 3).filter fun T => T ⊆ U ∧ T ⊆ V).card =
    ((X.powersetCard 5).filter fun Y => U ⊆ Y ∧ V ⊆ Y).card := by
  obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
  obtain ⟨vs,cv⟩ := mem_powersetCard.mp hv
  have s := card_inter_add_card_union U V
  have h4 : 4 < (U ∪ V).card := by
    by_contra! h
    exact ne ((eq_of_subset_of_card_le subset_union_left (by omega : (U ∪ V).card ≤ U.card)).trans
      (eq_of_subset_of_card_le subset_union_right (by omega : (U ∪ V).card ≤ V.card)).symm)
  have e : (X.powersetCard 3).filter (fun T => T ⊆ U ∧ T ⊆ V) = (U ∩ V).powersetCard 3 := by
    rw [← below_inside X (U ∩ V) 3 (inter_subset_left.trans us)]
    exact filter_congr fun _ _ => subset_inter_iff.symm
  rw [e,card_powersetCard]
  by_cases h : (U ∪ V).card = 5
  · rw [show (U ∩ V).card = 3 by omega, Nat.choose_self,eq_comm,card_eq_one]
    refine ⟨U ∪ V, ?_⟩
    ext Y
    simp only [mem_filter,mem_powersetCard,mem_singleton]
    constructor
    · rintro ⟨⟨_,cy⟩,uy,vy⟩
      exact (eq_of_subset_of_card_le (union_subset uy vy) (by omega)).symm
    · rintro rfl
      exact ⟨⟨union_subset us vs,h⟩,subset_union_left,subset_union_right⟩
  · rw [Nat.choose_eq_zero_of_lt (by omega : (U ∩ V).card < 3),eq_comm, card_eq_zero]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨hy,uy,vy⟩ := mem_filter.mp hy
    have cy := (mem_powersetCard.mp hy).2
    have := card_le_card (union_subset uy vy)
    omega

/-- The first and second incidence sums of any family of four-sets. -/
theorem shadows {α : Type} [DecidableEq α] (X : Finset α) (D : Finset (Finset α))
    (hd : D ⊆ X.powersetCard 4) :
    let d := fun T => (D.filter fun Q => T ⊆ Q).card
    let k := fun Y => (D.filter fun Q => Q ⊆ Y).card
    (∑ T ∈ X.powersetCard 3, d T) = 4 * D.card ∧
    (∑ Y ∈ X.powersetCard 5, k Y) = (X.card - 4) * D.card ∧
    (∑ T ∈ X.powersetCard 3, d T * (d T - 1)) =
      ∑ Y ∈ X.powersetCard 5, k Y * (k Y - 1) := by
  intro d k
  refine ⟨?_,?_,?_⟩
  · unfold d
    rw [count_flip _ D (fun T Q => T ⊆ Q)]
    calc
      _ = ∑ _Q ∈ D, 4 := by
        refine sum_congr rfl fun Q hQ => ?_
        obtain ⟨h,c⟩ := mem_powersetCard.mp (hd hQ)
        rw [below_inside _ _ _ h, card_powersetCard, c]
        decide
      _ = _ := by simp [mul_comm]
  · unfold k
    rw [count_flip _ D (fun Y Q => Q ⊆ Y)]
    calc
      _ = ∑ _Q ∈ D, (X.card - 4) := by
        refine sum_congr rfl fun Q hQ => ?_
        obtain ⟨h,c⟩ := mem_powersetCard.mp (hd hQ)
        exact size_above X Q 4 h c
      _ = _ := by simp [mul_comm]
  · unfold d k
    rw [double_fibers _ D (fun T Q => T ⊆ Q),double_fibers _ D (fun Y Q => Q ⊆ Y)]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨a,b,h⟩ := mem_offDiag.mp hv
    exact same_overlap X v.1 v.2 (hd a) (hd b) h

theorem shadow_line (d : ℕ) : 10*d ≤ d * (d-1) + 30 := by
  by_cases h : d ≤ 6
  · interval_cases d <;> decide
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ d by omega)
  rw [show 6+k-1 = 5+k by omega]
  nlinarith

theorem shadow_five (k : ℕ) (h : k ≤ 5) :
    (if k = 0 then 0 else 5) + k * (k-1) ≤ 5*k ∧
    ((if k = 0 then 0 else 5) + k * (k-1) = 5*k → 2 ≤ k → k = 5) := by
  interval_cases k <;> decide

theorem shadow_k {α : Type} [DecidableEq α] (X : Finset α) (D : Finset (Finset α))
    (hd : D ⊆ X.powersetCard 4) (Y : Finset α) (hy : Y ∈ X.powersetCard 5) :
    (D.filter fun Q => Q ⊆ Y).card ≤ 5 := by
  have hs : D.filter (fun Q => Q ⊆ Y) ⊆ Y.powersetCard 4 := by
    intro Q hQ
    obtain ⟨hq,h⟩ := mem_filter.mp hQ
    exact mem_powersetCard.mpr ⟨h,(mem_powersetCard.mp (hd hq)).2⟩
  have := card_le_card hs
  rw [card_powersetCard, (mem_powersetCard.mp hy).2] at this
  exact this

/-- Upper shadow with its equality case. The linear estimate touches
the quadratic at 5 and 6. Equality forbids partially covered pentads
having two, three or four bad faces. -/
theorem shadow_total {α : Type} [DecidableEq α] (X : Finset α) (D : Finset (Finset α))
    (hd : D ⊆ X.powersetCard 4) :
    let k := fun Y => (D.filter fun Q => Q ⊆ Y).card
    let N := ((X.powersetCard 5).filter fun Y => k Y ≠ 0).card
    5*N + 40*D.card ≤ 5*((X.card-4)*D.card) + 30*X.card.choose 3 ∧
    (5*N + 40*D.card = 5*((X.card-4)*D.card) + 30*X.card.choose 3 →
      ∀ Y ∈ X.powersetCard 5, 2 ≤ k Y → Y.powersetCard 4 ⊆ D) := by
  intro k N
  let d := fun T => (D.filter fun Q => T ⊆ Q).card
  let W := X.powersetCard 5
  let cost := fun Y => (if k Y = 0 then 0 else 5) + k Y * (k Y - 1)
  obtain ⟨h3,h5,hs⟩ := shadows X D hd
  have lower := sum_le_sum (s := X.powersetCard 3) (fun T _ => shadow_line (d T))
  rw [← mul_sum,sum_add_distrib,sum_const,card_powersetCard,smul_eq_mul] at lower
  change 10 * (∑ T ∈ X.powersetCard 3, (D.filter (fun Q => T ⊆ Q)).card) ≤
    (∑ T ∈ X.powersetCard 3, d T * (d T - 1)) + _ at lower
  rw [h3] at lower
  have low : 40*D.card ≤ (∑ Y ∈ W, k Y * (k Y - 1)) + 30*X.card.choose 3 := by
    change (∑ T ∈ X.powersetCard 3, d T * (d T - 1)) =
      ∑ Y ∈ W, k Y * (k Y - 1) at hs
    rw [← hs,mul_comm 30]
    omega
  have each (Y) (hy : Y ∈ W) : cost Y ≤ 5*k Y :=
    (shadow_five _ (shadow_k X D hd Y hy)).1
  have upper := sum_le_sum each
  have he : (∑ Y ∈ W, cost Y) = 5*N + ∑ Y ∈ W, k Y * (k Y - 1) := by
    unfold cost
    rw [sum_add_distrib]
    congr 1
    have hn : (∑ _Y ∈ W.filter (fun Y => k Y ≠ 0), (5:ℕ)) = 5*N := by
      rw [sum_const,smul_eq_mul,mul_comm]
    rw [← hn,sum_filter]
    exact sum_congr rfl fun Y _ => by by_cases h : k Y = 0 <;> simp [h]
  have hf : (∑ Y ∈ W, 5*k Y) = 5*((X.card - 4) * D.card) := by
    rw [← mul_sum]
    exact congrArg (5 * ·) h5
  constructor
  · omega
  · intro eq Y hy lo
    have cc : cost Y = 5*k Y := by
      by_contra h
      have strict := sum_lt_sum each ⟨Y,hy,lt_of_le_of_ne (each Y hy) h⟩
      omega
    have h5' := (shadow_five _ (shadow_k X D hd Y hy)).2 cc lo
    have hh : D.filter (fun Q => Q ⊆ Y) = Y.powersetCard 4 := by
      apply eq_of_subset_of_card_le
      · intro Q hQ
        obtain ⟨hq,h⟩ := mem_filter.mp hQ
        exact mem_powersetCard.mpr ⟨h,(mem_powersetCard.mp (hd hq)).2⟩
      · rw [card_powersetCard,(mem_powersetCard.mp hy).2,h5']
        decide
    rw [← hh]
    exact filter_subset ..

/-- If any two covered faces force the whole five-set to be covered,
the completions of a triple, together with that triple, form a clique. -/
theorem shadow_clique {α : Type} [DecidableEq α]
    (X : Finset α) (D : Finset (Finset α))
    (sat : ∀ Y ∈ X.powersetCard 5, 2 ≤ (D.filter fun Q => Q ⊆ Y).card →
      Y.powersetCard 4 ⊆ D)
    (T U : Finset α) (ht : T ⊆ U) (hu : U ⊆ X) (ct : T.card = 3)
    (extend : ∀ z ∈ U \ T, insert z T ∈ D) : U.powersetCard 4 ⊆ D := by
  by_contra failed
  have nonempty : (U.powersetCard 4 \ D).Nonempty := sdiff_nonempty.mpr failed
  obtain ⟨Q,hQ,best⟩ := exists_max_image _ (fun Q => (Q ∩ T).card) nonempty
  obtain ⟨hq,qn⟩ := mem_sdiff.mp hQ
  obtain ⟨qs,cq⟩ := mem_powersetCard.mp hq
  have miss : ¬ T ⊆ Q := by
    intro tq
    have hh := card_sdiff_add_card_eq_card tq
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q \ T).card by omega)
    obtain ⟨xi,xo⟩ := mem_sdiff.mp hx
    have he := eq_of_subset_of_card_le (insert_subset xi tq)
      (by rw [card_insert_of_notMem xo]; omega)
    exact qn (he ▸ extend x (mem_sdiff.mpr ⟨qs xi,xo⟩))
  obtain ⟨t,hmem⟩ := sdiff_nonempty.mpr miss
  obtain ⟨tin,tout⟩ := mem_sdiff.mp hmem
  let Y := insert t Q
  have ys : Y ⊆ U := insert_subset (ht tin) qs
  have hy : Y ∈ X.powersetCard 5 :=
    mem_powersetCard.mpr ⟨ys.trans hu, by unfold Y; rw [card_insert_of_notMem tout,cq]⟩
  have two : 2 ≤ (Q \ T).card := by
    have e := card_sdiff_add_card_inter Q T
    have a := card_sdiff_add_card_inter T Q
    have pos := card_pos.mpr (sdiff_nonempty.mpr miss)
    rw [inter_comm] at a
    omega
  have lower : 2 ≤ (D.filter fun R => R ⊆ Y).card := by
    refine two.trans (card_le_card_of_injOn (fun x => Y.erase x) ?_ ?_)
    · intro x hx
      obtain ⟨xi,xo⟩ := mem_sdiff.mp hx
      have xy : x ∈ Y := mem_insert_of_mem xi
      refine mem_filter.mpr ⟨?_,erase_subset ..⟩
      by_contra bad
      have sub : Y.erase x ∈ U.powersetCard 4 \ D := by
        refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans ys,?_⟩,bad⟩
        rw [card_erase_of_mem xy,(mem_powersetCard.mp hy).2]
      have ht' : Q ∩ T ⊂ Y.erase x ∩ T := by
        constructor
        · intro z hz
          obtain ⟨h1,h2⟩ := mem_inter.mp hz
          exact mem_inter.mpr ⟨mem_erase.mpr ⟨fun e => xo (e ▸ h2),
            mem_insert_of_mem h1⟩,h2⟩
        · intro h
          have tt : t ∈ Y.erase x ∩ T := mem_inter.mpr ⟨mem_erase.mpr
            ⟨fun e => tout (e.symm ▸ xi),mem_insert_self ..⟩,tin⟩
          exact tout (mem_inter.mp (h tt)).1
      exact not_lt_of_ge (best _ sub) (card_lt_card ht')
    · intro x hx y _ h
      exact (erase_inj Y (mem_insert_of_mem (mem_sdiff.mp hx).1)).mp h
  exact qn (sat Y hy lower (mem_powersetCard.mpr ⟨subset_insert ..,cq⟩))

/-- Every three-subset of a four-set misses one point. -/
private theorem chord_erase {α : Type} [DecidableEq α] {Q T : Finset α}
    (hQ : Q.card = 4) (hT : T ∈ Q.powersetCard 3) :
    ∃ a ∈ Q, T = Q.erase a := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
  have strict : T ⊂ Q := ⟨sub,fun h => by have := card_le_card h; omega⟩
  obtain ⟨a,ha,sub'⟩ := ssubset_iff_exists_subset_erase.mp strict
  exact ⟨a,ha,eq_of_subset_of_card_le sub' (by rw [card_erase_of_mem ha]; omega)⟩

/-- For each base pair the double fibers of the completion color are
disjoint. Each bad four-set is the union of some base and a double fiber. -/
theorem chord_count {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (lim : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ,
      ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    ((X.powersetCard 4).filter fun Q =>
      ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))).card ≤
      X.card.choose 2 * ((X.card - 2) / 2) := by
  let F (B : Finset α) (r : ℝ) := (X \ B).filter fun z => c (insert z B) = r
  let M (B : Finset α) := ((X \ B).image fun z => c (insert z B)).filter
    fun r => (F B r).card = 2
  let L (B : Finset α) := (M B).image fun r => B ∪ F B r
  have bound (B : Finset α) (hB : B ∈ X.powersetCard 2) :
      (L B).card ≤ (X.card - 2) / 2 := by
    obtain ⟨sub,hb⟩ := mem_powersetCard.mp hB
    have dis : (↑(M B) : Set ℝ).PairwiseDisjoint (F B) := by
      intro r _ s _ ne
      exact disjoint_left.mpr fun z hz hz' =>
        ne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2)
    have small : (M B).biUnion (F B) ⊆ X \ B :=
      biUnion_subset.mpr (fun r _ => filter_subset _ _)
    apply le_trans (show (L B).card ≤ (M B).card from card_image_le)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have h := card_le_card small
    rw [card_biUnion dis, sum_congr rfl (fun r hr => (mem_filter.mp hr).2),
      sum_const, smul_eq_mul, card_sdiff_of_subset sub, hb] at h
    exact h
  have cover : ((X.powersetCard 4).filter fun Q =>
        ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) ⊆
      (X.powersetCard 2).biUnion L := by
    intro Q hQ
    obtain ⟨hQ,fail⟩ := mem_filter.mp hQ
    obtain ⟨sub,hq⟩ := mem_powersetCard.mp hQ
    by_contra no
    apply fail
    intro T ht U hu col
    by_contra ne
    obtain ⟨a,ha,rfl⟩ := chord_erase hq ht
    obtain ⟨b,hb,rfl⟩ := chord_erase hq hu
    have d : a ≠ b := fun e => ne (e ▸ rfl)
    let B := (Q.erase a).erase b
    have ma : a ∈ Q.erase b := mem_erase.mpr ⟨d,ha⟩
    have mb : b ∈ Q.erase a := mem_erase.mpr ⟨d.symm,hb⟩
    have sz : B.card = 2 := by
      unfold B
      rw [card_erase_of_mem mb,card_erase_of_mem ha,hq]
    have sb : B ⊆ X := (erase_subset _ _).trans ((erase_subset _ _).trans sub)
    have ia : insert a B = Q.erase b := by
      unfold B
      rw [erase_right_comm,insert_erase ma]
    have ib : insert b B = Q.erase a := insert_erase mb
    let r := c (Q.erase a)
    have fa : a ∈ F B r := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sub ha,by simp [B]⟩,by rw [ia]; exact col.symm⟩
    have fb : b ∈ F B r := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sub hb,by simp [B]⟩,by rw [ib]⟩
    have pair : ({a,b} : Finset α) ⊆ F B r := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    have eq : ({a,b} : Finset α) = F B r :=
      eq_of_subset_of_card_le pair (by rw [card_pair d]; exact lim B sb sz r)
    have mr : r ∈ M B := mem_filter.mpr
      ⟨mem_image.mpr ⟨a,(mem_filter.mp fa).1,(mem_filter.mp fa).2⟩,by rw [← eq,card_pair d]⟩
    apply no
    refine mem_biUnion.mpr ⟨B,mem_powersetCard.mpr ⟨sb,sz⟩,
      mem_image.mpr ⟨r,mr,?_⟩⟩
    rw [← eq, union_comm]
    simpa [ib] using (show insert a (insert b B) = Q by rw [ib,insert_erase ha])
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  simpa only [card_powersetCard,smul_eq_mul] using
    sum_le_card_nsmul (X.powersetCard 2) (fun B => (L B).card) ((X.card-2)/2) bound

theorem nine_forced {α : Type} [DecidableEq α]
    (X : Finset α) (D : Finset (Finset α)) (hd : D ⊆ X.powersetCard 4)
    (sat : ∀ Y ∈ X.powersetCard 5, 2 ≤ (D.filter fun Q => Q ⊆ Y).card →
      Y.powersetCard 4 ⊆ D)
    (dense : 5 * X.card.choose 3 < 4 * D.card) :
    ∃ U ⊆ X, U.card = 9 ∧ U.powersetCard 4 ⊆ D := by
  have ex : ∃ T ∈ X.powersetCard 3, 6 ≤ (D.filter fun Q => T ⊆ Q).card := by
    by_contra! h
    have low := sum_le_sum (s := X.powersetCard 3) (fun T hT =>
      Nat.le_of_lt_succ (show (D.filter fun Q => T ⊆ Q).card < 5+1 from h T hT))
    rw [(shadows X D hd).1,sum_const,smul_eq_mul,card_powersetCard,mul_comm _ 5] at low
    exact not_le.mpr dense low
  obtain ⟨T,hT,six⟩ := ex
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp hT
  let Z := (X \ T).filter fun z => insert z T ∈ D
  have cover : D.filter (fun Q => T ⊆ Q) ⊆ Z.image fun z => insert z T := by
    intro Q hQ
    obtain ⟨hq,tq⟩ := mem_filter.mp hQ
    have he : Q ∈ (X.powersetCard (3+1)).filter (fun Q => T ⊆ Q) :=
      mem_filter.mpr ⟨hd hq,tq⟩
    rw [above_one X T 3 ts ct] at he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hq⟩,rfl⟩
  have d6 : 6 ≤ Z.card := six.trans ((card_le_card cover).trans card_image_le)
  obtain ⟨W,ws,cw⟩ := exists_subset_card_eq d6
  have sub : W ⊆ X := fun z hz => (mem_sdiff.mp (mem_filter.mp (ws hz)).1).1
  have dj : Disjoint W T := disjoint_left.mpr fun z hz => (mem_sdiff.mp (mem_filter.mp (ws hz)).1).2
  have us := union_subset sub ts
  refine ⟨W ∪ T,us,by rw [card_union_of_disjoint dj,cw,ct],?_⟩
  apply shadow_clique X D sat T _ subset_union_right us ct
  intro z hz
  obtain ⟨un,ne⟩ := mem_sdiff.mp hz
  exact (mem_filter.mp (ws ((mem_union.mp un).resolve_right ne))).2

theorem chord_nine {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (lim : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ,
      ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (U : Finset α) (us : U ⊆ X) (cu : U.card = 9) :
    ¬ U.powersetCard 4 ⊆ (X.powersetCard 4).filter fun Q =>
      ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)) := by
  intro h
  have hc := chord_count U c (fun B bs cb r => by
    refine le_trans (card_le_card ?_) (lim B (bs.trans us) cb r)
    intro z hz
    obtain ⟨mem,eq⟩ := mem_filter.mp hz
    obtain ⟨zu,ne⟩ := mem_sdiff.mp mem
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨us zu,ne⟩,eq⟩)
  have full : (U.powersetCard 4).filter (fun Q =>
      ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) = U.powersetCard 4 :=
    filter_eq_self.mpr fun Q hQ => (mem_filter.mp (h hQ)).2
  rw [full,card_powersetCard,cu] at hc
  exact (by decide : ¬ Nat.choose 9 4 ≤ Nat.choose 9 2 * ((9-2)/2)) hc

/-- A fixed triangle and pivot use a chord through the remaining point of a four. -/
theorem max_links {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (lim : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ,
      ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (Q : Finset α) (qs : Q ⊆ X) (cq : Q.card = 4) :
    let L := fun Q T : Finset α => (X \ Q).filter fun z =>
      (∀ B ∈ (insert z Q).powersetCard 4, Set.InjOn c (B.powersetCard 3 : Set (Finset α))) ∧
      ∃ a ∈ T, c (insert z (insert a (Q \ T))) = c T
    ((Q.powersetCard 3).biUnion (L Q)).card ≤ 24 := by
  intro L
  have each : ∀ T ∈ Q.powersetCard 3, (L Q T).card ≤ 6 := by
    intro T ht
    obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
    let R := fun a => insert a (Q \ T)
    let P := fun a => (X \ R a).filter fun z => c (insert z (R a)) = c T
    have sub : ∀ a ∈ T, R a ⊆ Q :=
      fun a ha => insert_subset (ts ha) sdiff_subset
    have bound : ∀ a ∈ T, (P a).card ≤ 2 := by
      intro a ha
      apply lim _ ((sub a ha).trans qs)
      have h := card_sdiff_add_card_eq_card ts
      have no : a ∉ Q \ T := fun hu => (mem_sdiff.mp hu).2 ha
      rw [show R a = insert a (Q \ T) from rfl, card_insert_of_notMem no]
      omega
    have cover : L Q T ⊆ T.biUnion P := by
      intro z hz
      obtain ⟨hz0,_,a,ha,he⟩ := mem_filter.mp hz
      obtain ⟨xi,xo⟩ := mem_sdiff.mp hz0
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨xi,fun hv => xo (sub a ha hv)⟩,he⟩⟩
    refine (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum bound).trans ?_))
    rw [sum_const,smul_eq_mul,ct]
  refine card_biUnion_le.trans ((sum_le_sum each).trans ?_)
  rw [sum_const,smul_eq_mul,card_powersetCard,cq]
  decide

theorem pivot_identity {α : Type} [DecidableEq α] (Y T U : Finset α) (a z : α)
    (hu : T ∪ U = Y) (hi : T ∩ U = {a}) (hz : z ∈ Y) (hn : z ∉ T) :
    a ∈ T ∧ insert z (insert a (Y.erase z \ T)) = U := by
  obtain ⟨atT,atU⟩ := mem_inter.mp (show a ∈ T ∩ U by rw [hi]; exact mem_singleton_self _)
  have zu : z ∈ U := (mem_union.mp (hu.symm ▸ hz : z ∈ T ∪ U)).resolve_left hn
  refine ⟨atT,?_⟩
  ext x
  simp only [mem_insert,mem_sdiff,mem_erase]
  constructor
  · rintro (rfl|rfl|⟨⟨_,hx⟩,hn'⟩)
    · exact zu
    · exact atU
    · exact (mem_union.mp (hu.symm ▸ hx : x ∈ T ∪ U)).resolve_left hn'
  · intro hx
    by_cases xt : x ∈ T
    · exact Or.inr (Or.inl (mem_singleton.mp (hi ▸ mem_inter.mpr ⟨xt,hx⟩ : x ∈ ({a} : Finset α))))
    by_cases xz : x = z
    · exact Or.inl xz
    exact Or.inr (Or.inr ⟨⟨xz,hu ▸ (mem_union_right T hx : x ∈ T ∪ U)⟩,xt⟩)

/-- In a five with all four-faces good, any collision has a unique pivot.
Erasing any of the other four vertices gives an incidence. -/
theorem four_flags {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (Y : Finset α) (ys : Y ⊆ X) (cy : Y.card = 5)
    (bad : ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    (clean : ∀ Q ∈ Y.powersetCard 4, Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) :
    let D := (X.powersetCard 4).filter fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    let G := X.powersetCard 4 \ D
    let L := fun Q T : Finset α => (X \ Q).filter fun z =>
      (∀ B ∈ (insert z Q).powersetCard 4, Set.InjOn c (B.powersetCard 3 : Set (Finset α))) ∧
      ∃ a ∈ T, c (insert z (insert a (Q \ T))) = c T
    4 ≤ (G.filter fun Q => Y ∈ ((Q.powersetCard 3).biUnion (L Q)).image
      (fun z => insert z Q)).card := by
  intro D G L
  unfold Set.InjOn at bad
  push Not at bad
  obtain ⟨T,ht,U,hu,eq,ne⟩ := bad
  obtain ⟨ts,ct⟩ := mem_powersetCard.mp ht
  obtain ⟨us,cu⟩ := mem_powersetCard.mp hu
  have full : T ∪ U = Y := by
    apply eq_of_subset_of_card_le (union_subset ts us)
    by_contra! h
    obtain ⟨Q,tq,qs,cq⟩ := exists_subsuperset_card_eq (union_subset ts us)
      (show (T ∪ U).card ≤ 4 by omega) (show 4 ≤ Y.card by omega)
    exact ne (clean Q (mem_powersetCard.mpr ⟨qs,cq⟩)
      (mem_powersetCard.mpr ⟨subset_union_left.trans tq,ct⟩)
      (mem_powersetCard.mpr ⟨subset_union_right.trans tq,cu⟩) eq)
  have sum := card_inter_add_card_union T U
  rw [full] at sum
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (T ∩ U).card = 1 by omega)
  have aya : a ∈ Y := ts (mem_inter.mp
    (show a ∈ T ∩ U by rw [ha]; exact mem_singleton_self _)).1
  let R := (Y.erase a).image fun z => Y.erase z
  have cr : R.card = 4 := by
    dsimp [R]
    rw [card_image_of_injOn,card_erase_of_mem aya,cy]
    · intro x hx y _ he
      exact (erase_inj Y (mem_erase.mp hx).2).mp he
  rw [← cr]
  apply card_le_card
  intro Q hQ
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hQ
  obtain ⟨za,zy⟩ := mem_erase.mp hz
  have qe : Y.erase z ∈ Y.powersetCard 4 :=
    mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem zy,cy]⟩
  have good : Y.erase z ∈ G := mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans ys,(mem_powersetCard.mp qe).2⟩,
    fun h => (mem_filter.mp h).2 (clean _ qe)⟩
  refine mem_filter.mpr ⟨good,mem_image.mpr ⟨z,mem_biUnion.mpr ?_,insert_erase zy⟩⟩
  have zs := mem_sdiff.mpr ⟨ys zy,notMem_erase z Y⟩
  have all : ∀ Q ∈ (insert z (Y.erase z)).powersetCard 4,
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)) := by rw [insert_erase zy]; exact clean
  by_cases zt : z ∈ T
  · have zn : z ∉ U := fun h => za (mem_singleton.mp (show z ∈ ({a} : Finset α) by
      rw [← ha]; exact mem_inter.mpr ⟨zt,h⟩))
    have p := pivot_identity Y U T a z ((union_comm ..).trans full)
      ((inter_comm ..).trans ha) zy zn
    exact ⟨U,mem_powersetCard.mpr ⟨subset_erase.mpr ⟨us,zn⟩,cu⟩,
      mem_filter.mpr ⟨zs,all,a,p.1,(congrArg c p.2).trans eq⟩⟩
  · have p := pivot_identity Y T U a z full ha zy zt
    exact ⟨T,mem_powersetCard.mpr ⟨subset_erase.mpr ⟨ts,zt⟩,ct⟩,
      mem_filter.mpr ⟨zs,all,a,p.1,(congrArg c p.2).trans eq.symm⟩⟩

/-- Counting only *distinct* outside points allows repetitions at several pivots. -/
theorem extension_total {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (no : ∀ Y ∈ X.powersetCard 5, ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    let D := (X.powersetCard 4).filter fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    let G := X.powersetCard 4 \ D
    let W := (X.powersetCard 5).filter fun Y => (D.filter fun Q => Q ⊆ Y).card = 0
    let L := fun Q T : Finset α => (X \ Q).filter fun z =>
      (∀ B ∈ (insert z Q).powersetCard 4, Set.InjOn c (B.powersetCard 3 : Set (Finset α))) ∧
      ∃ a ∈ T, c (insert z (insert a (Q \ T))) = c T
    4 * W.card ≤ ∑ Q ∈ G, ((Q.powersetCard 3).biUnion (L Q)).card := by
  intro D G W L
  let out := fun Q : Finset α => (Q.powersetCard 3).biUnion (L Q)
  let r := fun (Y Q : Finset α) => Y ∈ (out Q).image (fun z => insert z Q)
  have low : ∀ Y ∈ W, 4 ≤ (G.filter fun Q => r Y Q).card := by
    intro Y hy
    obtain ⟨mem,nul⟩ := mem_filter.mp hy
    obtain ⟨sub,cy⟩ := mem_powersetCard.mp mem
    apply four_flags X c Y sub cy (no _ mem)
    intro Q hQ
    obtain ⟨qs,cq⟩ := mem_powersetCard.mp hQ
    by_contra h
    have hd : Q ∈ D := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨qs.trans sub,cq⟩,h⟩
    have pos := card_pos.mpr (show (D.filter fun R => R ⊆ Y).Nonempty from
      ⟨Q,mem_filter.mpr ⟨hd,qs⟩⟩)
    exact Nat.ne_of_gt pos nul
  have hc := sum_le_sum low
  rw [sum_const,smul_eq_mul,mul_comm, count_flip W G r] at hc
  refine hc.trans (sum_le_sum fun Q _ => ?_)
  have sub : W.filter (fun Y => r Y Q) ⊆ (out Q).image (fun z => insert z Q) :=
    fun Y h => (mem_filter.mp h).2
  exact (card_le_card sub).trans card_image_le

/-- Numerical constraints shared by the 58-point theorem and the 37-point reduction. -/
theorem ledger {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (lim : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ,
      ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (no : ∀ Y ∈ X.powersetCard 5, ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    let D := (X.powersetCard 4).filter fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    let G := X.powersetCard 4 \ D
    let W := (X.powersetCard 5).filter fun Y => (D.filter fun Q => Q ⊆ Y).card = 0
    let L := fun Q T : Finset α => (X \ Q).filter fun z =>
      (∀ B ∈ (insert z Q).powersetCard 4, Set.InjOn c (B.powersetCard 3 : Set (Finset α))) ∧
      ∃ a ∈ T, c (insert z (insert a (Q \ T))) = c T
    let S := ∑ Q ∈ G, ((Q.powersetCard 3).biUnion (L Q)).card
    let N := ((X.powersetCard 5).filter fun Y => (D.filter fun Q => Q ⊆ Y).card ≠ 0).card
    D.card ≤ X.card.choose 2 * ((X.card-2)/2) ∧
    G.card + D.card = X.card.choose 4 ∧ W.card + N = X.card.choose 5 ∧
    4 * W.card ≤ S ∧ S ≤ 24 * G.card ∧ N ≤ (X.card-4) * D.card ∧
    5*N + 40*D.card ≤ 5*((X.card-4)*D.card) + 30*X.card.choose 3 ∧
    (5*N + 40*D.card = 5*((X.card-4)*D.card) + 30*X.card.choose 3 →
      4*D.card ≤ 5*X.card.choose 3) := by
  intro D G W L S N
  have hd : D ⊆ X.powersetCard 4 := filter_subset _ _
  have htot := shadow_total X D hd
  refine ⟨chord_count X c lim,?_,?_,extension_total X c no,?_,?_,htot.1,?_⟩
  · exact (card_sdiff_add_card_eq_card hd).trans (card_powersetCard _ _)
  · exact (card_filter_add_card_filter_not (s := X.powersetCard 5)
      (fun Y => (D.filter fun Q => Q ⊆ Y).card = 0)).trans (card_powersetCard _ _)
  · calc
      S ≤ ∑ _Q ∈ G, 24 := by
        refine sum_le_sum fun Q hQ => ?_
        obtain ⟨sub,cq⟩ := mem_powersetCard.mp (mem_sdiff.mp hQ).1
        exact max_links X c lim Q sub cq
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  · rw [← (shadows X D hd).2.1]
    dsimp only [N]
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum fun Y _ => ?_
    split <;> omega
  · intro eq
    by_contra! h
    obtain ⟨U,us,cu,bad⟩ := nine_forced X D hd (htot.2 eq) h
    exact chord_nine X c lim U us cu bad

/-- Two completions per chord and color suffice for a rainbow five on 58 vertices. -/
theorem rainbow_58 {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (cx : X.card = 58)
    (lim : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ,
      ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    ∃ Y ∈ X.powersetCard 5, Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  by_contra! no
  obtain ⟨d,g,w,u,v,_,h,sat⟩ := ledger X c lim no
  have c2 : Nat.choose 58 2 = 1653 := by decide
  have c3 : Nat.choose 58 3 = 30856 := by decide
  have c4 : Nat.choose 58 4 = 424270 := by decide
  have c5 : Nat.choose 58 5 = 4582116 := by decide
  rw [cx,c2] at d
  rw [cx,c4] at g
  rw [cx,c5] at w
  rw [cx,c3] at h sat
  have forcing := sat (by omega)
  omega

/-- Bound a sum by the size of its upper tail. -/
theorem tail_bound {β : Type} (G : Finset β) (e : β → ℕ) (gap : ℕ)
    (cap : ∀ Q ∈ G, e Q ≤ 7 + gap) :
    ∑ Q ∈ G, e Q ≤ 7 * G.card + gap * (G.filter fun Q => 8 ≤ e Q).card := by
  calc
    _ ≤ ∑ Q ∈ G, (7 + if 8 ≤ e Q then gap else 0) := by
        refine sum_le_sum fun Q hQ => ?_
        have := cap Q hQ
        split <;> omega
    _ = _ := by
      rw [sum_add_distrib,← sum_filter, sum_const, sum_const,smul_eq_mul,smul_eq_mul,
        mul_comm _ 7,mul_comm _ gap]

/-- Any 37-point obstruction forces thousands of rich fours. Either a
single triangle at a rich four supports three different completions,
or almost every allowed same-color completion on a chord is used. -/
theorem forced_37 {α : Type} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (cx : X.card = 37)
    (lim : ∀ B ⊆ X, B.card = 2 → ∀ r : ℝ,
      ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (no : ∀ Y ∈ X.powersetCard 5, ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    let D := (X.powersetCard 4).filter fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))
    let G := X.powersetCard 4 \ D
    let L := fun Q T : Finset α => (X \ Q).filter fun z =>
      (∀ B ∈ (insert z Q).powersetCard 4, Set.InjOn c (B.powersetCard 3 : Set (Finset α))) ∧
      ∃ a ∈ T, c (insert z (insert a (Q \ T))) = c T
    let e := fun Q : Finset α => ((Q.powersetCard 3).biUnion (L Q)).card
    1468 ≤ D.card ∧
    2462 ≤ (G.filter fun Q => 8 ≤ e Q).card ∧
    ((∃ Q ∈ G, 9 ≤ e Q ∧ ∃ T ∈ Q.powersetCard 3, 3 ≤ (L Q T).card) ∨
      (11183 ≤ D.card ∧ (∀ Q ∈ G, e Q ≤ 8) ∧ 41847 ≤ (G.filter fun Q => e Q = 8).card)) := by
  intro D G L e
  obtain ⟨d,g,w,u,v,b,h,_⟩ := ledger X c lim no
  have c2 : Nat.choose 37 2 = 666 := by decide
  have c3 : Nat.choose 37 3 = 7770 := by decide
  have c4 : Nat.choose 37 4 = 66045 := by decide
  have c5 : Nat.choose 37 5 = 435897 := by decide
  rw [cx,c2] at d
  rw [cx,c4] at g
  rw [cx,c5] at w
  rw [cx] at b
  rw [cx,c3] at h
  change D.card ≤ _ at d
  change G.card + D.card = 66045 at g
  change _ ≤ ∑ Q ∈ G, e Q at u
  change (∑ Q ∈ G, e Q) ≤ 24 * G.card at v
  change _ ≤ (37 - 4) * D.card at b
  change 5 * _ + 40 * D.card ≤ 5 * ((37-4)*D.card) + 30*7770 at h
  have gap : 41847 + 7*G.card ≤ ∑ Q ∈ G, e Q := by omega
  have small : 1468 ≤ D.card := by omega
  have cap : ∀ Q ∈ G, e Q ≤ 7+17 := by
    intro Q hQ
    obtain ⟨qs,cq⟩ := mem_powersetCard.mp (mem_sdiff.mp hQ).1
    exact max_links X c lim Q qs cq
  have many := tail_bound G e 17 cap
  refine ⟨small,by omega,?_⟩
  by_cases ex : ∃ Q ∈ G, 9 ≤ e Q
  · obtain ⟨Q,hq,nine⟩ := ex
    refine Or.inl ⟨Q,hq,nine,?_⟩
    by_contra! ht
    have two := sum_le_sum (s := Q.powersetCard 3) (fun T hT =>
      Nat.le_of_lt_succ (show (L Q T).card < 2 + 1 from ht T hT))
    rw [sum_const,smul_eq_mul,card_powersetCard,(mem_powersetCard.mp (mem_sdiff.mp hq).1).2] at two
    exact (by decide : ¬ 9 ≤ Nat.choose 4 3 * 2) (nine.trans (card_biUnion_le.trans two))
  · push Not at ex
    have cap8 : ∀ Q ∈ G, e Q ≤ 8 := fun Q hQ => Nat.le_of_lt_succ (ex Q hQ)
    have n8 := tail_bound G e 1 cap8
    have fe : G.filter (fun Q => 8 ≤ e Q) = G.filter (fun Q => e Q = 8) := by
      ext Q
      simp only [mem_filter]
      exact ⟨fun m => ⟨m.1,le_antisymm (cap8 Q m.1) m.2⟩,fun m => ⟨m.1,m.2.ge⟩⟩
    rw [fe] at n8
    have upper := sum_le_sum cap8
    rw [sum_const,smul_eq_mul] at upper
    refine Or.inr ⟨?_,cap8,by omega⟩
    omega

end FiveCount

open Erdos827 EuclideanGeometry Finset
open scoped Classical

-- Geometry adapted from @ivillar, reusing @Genbox's fixed-chord lemmas (PR #1550).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63cccbf61e94649ca4b1eece9101c2a5c094991b/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H1.lean (via LTS Wiki)

namespace FixedChord

private theorem two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private theorem radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  have hax : a ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hbx : b ∈ (insert x {a, b} : Finset ℝ²) := by simp
  have hxx : x ∈ (insert x {a, b} : Finset ℝ²) := by simp
  by_cases he : c = d
  · exact (hc x hxx).symm.trans (he ▸ hd x hxx)
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a hax) (hc b hbx) (hc x hxx)
        (hd a hax) (hd b hbx) (hd x hxx) with h | h <;> simp [h]))

private theorem three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  classical
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, ?_⟩
      intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have ha (w : ℝ²) : a ∈ (insert w {a, b} : Finset ℝ²) := by simp
  have hb (w : ℝ²) : b ∈ (insert w {a, b} : Finset ℝ²) := by simp
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (ha x))) ((dist_comm _ _).trans (hd a (ha y)))
    ((dist_comm _ _).trans (he a (ha z))) ((dist_comm _ _).trans (hc b (hb x)))
    ((dist_comm _ _).trans (hd b (hb y))) ((dist_comm _ _).trans (he b (hb z)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private theorem radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by
    have := Finset.card_erase_add_one hp
    omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private theorem exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

end FixedChord

open Erdos827 EuclideanGeometry Finset FixedChord in
theorem geometry : ∀ X : Finset ℝ², InGeneralPosition (X : Set ℝ²) →
    ∃ c : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) ∧
      ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2 := by
  intro X hX
  obtain ⟨hNT, hNF⟩ := hX
  classical
  let c : Finset ℝ² → ℝ := fun T => if h : ∃ r, OnCircleOfRadius T r then h.choose else 0
  have hc : ∀ T ⊆ X, T.card = 3 → OnCircleOfRadius T (c T) := by
    intro T hT h3
    have h := exists_radius hNT hT h3
    simp only [c, dif_pos h]
    exact h.choose_spec
  refine ⟨c, ?_, ?_⟩
  · intro T hT h3 r
    constructor
    · rintro rfl
      exact hc T hT h3
    · intro hr
      exact radius_unique h3 (hc T hT h3) hr
  · intro B hB h2 r
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx hy hz
    have hins (w : ℝ²) (hw : w ∈ X) (hwB : w ∉ B) :
        OnCircleOfRadius (insert w B) (c (insert w B)) :=
      hc _ (Finset.insert_subset hw hB) (by rw [Finset.card_insert_of_notMem hwB, h2])
    have ox := hins x hx.1.1 hx.1.2
    have oy := hins y hy.1.1 hy.1.2
    have oz := hins z hz.1.1 hz.1.2
    rw [hx.2] at ox
    rw [hy.2] at oy
    rw [hz.2] at oz
    exact three_insert_impossible hNF hB h2 hx.1.1 hy.1.1 hz.1.1 hx.1.2 hy.1.2 hz.1.2
      hxy hxz hyz ox oy oz

theorem distinct_of_inj {X Y : Finset ℝ²} {c : Finset ℝ² → ℝ}
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r)
    (yx : Y ⊆ X) (inj : Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))) :
    HasDistinctCircumradii Y := by
  intro T ty U uy st su ne r hr hs
  apply ne
  exact inj (mem_powersetCard.mpr ⟨ty,st⟩) (mem_powersetCard.mpr ⟨uy,su⟩)
    (((track T (Subset.trans ty yx) st r).mpr hr).trans
      ((track U (Subset.trans uy yx) su r).mpr hs).symm)

/-- Every 58-point set in general position contains five points with
pairwise distinct circumradii among the ten triangles they span. -/
theorem n_five_le_58 : Erdos827.n 5 ≤ 58 := by
  unfold Erdos827.n
  apply Nat.sInf_le
  intro X cx gen
  obtain ⟨c,track,lim⟩ := geometry X gen
  obtain ⟨Y,hy,inj⟩ := FiveCount.rainbow_58 X c cx lim
  obtain ⟨ys,cy⟩ := mem_powersetCard.mp hy
  exact ⟨Y,ys,cy,distinct_of_inj track ys inj⟩

/-- A good four has nine distinct clean extensions, with three of them
coming from the same triangle. There are thousands of rich fours. -/
def H1 : Prop :=
    ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ∀ c : Finset ℝ² → ℝ, (∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) →
    let D := (X.powersetCard 4).filter fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset ℝ²))
    let G := X.powersetCard 4 \ D
    let L := fun Q T : Finset ℝ² => (X \ Q).filter fun z =>
      (∀ B ∈ (insert z Q).powersetCard 4, Set.InjOn c (B.powersetCard 3 : Set (Finset ℝ²))) ∧
      ∃ a ∈ T, c (insert z (insert a (Q \ T))) = c T
    let e := fun Q : Finset ℝ² => ((Q.powersetCard 3).biUnion (L Q)).card
    1468 ≤ D.card → 2462 ≤ (G.filter fun Q => 8 ≤ e Q).card →
    (∃ Q ∈ G, 9 ≤ e Q ∧ ∃ T ∈ Q.powersetCard 3, 3 ≤ (L Q T).card) →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- The near-saturated case. At least 11,183 out of at most 11,322 bad
fours occur. No good four has nine clean extensions and at least 41,847
have exactly eight. -/
def H2 : Prop :=
    ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
    ∀ c : Finset ℝ² → ℝ, (∀ T ⊆ X, T.card = 3 → ∀ r, c T = r ↔ OnCircleOfRadius T r) →
    let D := (X.powersetCard 4).filter fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset ℝ²))
    let G := X.powersetCard 4 \ D
    let L := fun Q T : Finset ℝ² => (X \ Q).filter fun z =>
      (∀ B ∈ (insert z Q).powersetCard 4, Set.InjOn c (B.powersetCard 3 : Set (Finset ℝ²))) ∧
      ∃ a ∈ T, c (insert z (insert a (Q \ T))) = c T
    let e := fun Q : Finset ℝ² => ((Q.powersetCard 3).biUnion (L Q)).card
    11183 ≤ D.card → (∀ Q ∈ G, e Q ≤ 8) → 41847 ≤ (G.filter fun Q => e Q = 8).card →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → type_of% @Erdos827.erdos_827.variants.n_five_le := by
  intro rich dense
  unfold Erdos827.n
  apply Nat.sInf_le
  intro X cx gen
  obtain ⟨c,track,lim⟩ := geometry X gen
  by_cases good : ∃ Y ∈ X.powersetCard 5, Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))
  · obtain ⟨Y,hy,inj⟩ := good
    obtain ⟨ys,cy⟩ := mem_powersetCard.mp hy
    exact ⟨Y,ys,cy,distinct_of_inj track ys inj⟩
  push Not at good
  obtain ⟨lo,many,split⟩ := FiveCount.forced_37 X c cx lim good
  rcases split with ex | ⟨d,cap,eq⟩
  · exact rich X cx gen c track lo many ex
  · exact dense X cx gen c track d cap eq

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R5
