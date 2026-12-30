import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Twelve projected levels by separate extremal counts
Original degree-seven statement by @thatoneguy006.
-/
open Finset
open scoped Classical

lemma disjointFibres (C W : Finset ℚ) (L D : ℚ) (nz : D ≠ 0) :
    (↑C : Set ℚ).PairwiseDisjoint (fun t => W.filter fun x => (x-L)*(t-x)=D) := by
  intro a _ b _ ab
  apply disjoint_left.mpr
  intro x ha hb
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  have m : x-L ≠ 0 := left_ne_zero_of_mul (ea.trans_ne nz)
  exact ab (sub_left_injective (mul_left_cancel₀ m (ea.trans eb.symm)))

lemma oneSide (C W : Finset ℚ) (L D s : ℚ) (sub : C ⊆ W) (pos : 0 < D) (unit : s^2=1)
    (side : ∀ t ∈ C, 0 < s*(t-L))
    (pairs : ∀ t ∈ C, ∃ x ∈ W, ∃ y ∈ W, x+y=t+L ∧ (x-L)*(y-L)=D) :
    C.card * 2 ≤ (W.filter fun x => 0 < s*(x-L)).card := by
  let f := fun t : ℚ => s*(t-L)
  let S := W.filter fun x => 0 < f x
  let F := fun t => S.filter fun x => (x-L)*(t-x)=D
  have relation (t x : ℚ) (ht : t ∈ C) (e : (x-L)*(t-x)=D) : 0 < f x ∧ f x < f t := by
    have h : 0 < f x * (f t - f x) := by
      rw [show f x * (f t - f x) = s^2 * ((x-L)*(t-x)) by unfold f; ring, unit,one_mul,e]
      exact pos
    have p : 0 < f t := side _ ht
    rcases mul_pos_iff.mp h with u|u
    · exact ⟨u.1,sub_pos.mp u.2⟩
    · linarith [u.1,u.2]
  have enough (t) (ht : t ∈ C) :
      2 ≤ (F t).card + if (t-L)^2=4*D then 1 else 0 := by
    obtain ⟨x,hx,y,hy,add,prod⟩ := pairs t ht
    have xp : (x-L)*(t-x)=D := by rw [show t-x=y-L by linarith,prod]
    have yp : (y-L)*(t-y)=D := by rw [show t-y=x-L by linarith,mul_comm,prod]
    have xm : x ∈ F t := mem_filter.mpr ⟨mem_filter.mpr ⟨hx,(relation t x ht xp).1⟩,xp⟩
    have ym : y ∈ F t := mem_filter.mpr ⟨mem_filter.mpr ⟨hy,(relation t y ht yp).1⟩,yp⟩
    by_cases eq : x=y
    · rw [if_pos (show (t-L)^2=4*D by rw [← prod,eq,show t-L = 2*(y-L) by linarith]; ring)]
      have := card_pos.mpr (show (F t).Nonempty from ⟨x,xm⟩)
      omega
    · have ne := one_lt_card.mpr (show ∃ a ∈ F t, ∃ b ∈ F t, a ≠ b from ⟨x,xm,y,ym,eq⟩)
      omega
  have unique : (C.filter fun t => (t-L)^2=4*D).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ca,ea⟩ := mem_filter.mp ha
    obtain ⟨cb,eb⟩ := mem_filter.mp hb
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ea.trans eb.symm) with e|e
    · linarith
    · have h := side a ca
      rw [e,mul_neg] at h
      linarith [side b cb]
  rcases C.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨m,hm,maxi⟩ := exists_max_image C f ne
  have cover : C.biUnion F ⊆ S.erase m := by
    intro x hx
    obtain ⟨t,ht,hf⟩ := mem_biUnion.mp hx
    obtain ⟨hw,eq⟩ := mem_filter.mp hf
    have less := (relation t x ht eq).2.trans_le (maxi t ht)
    exact mem_erase.mpr ⟨fun e => lt_irrefl (f m) (e ▸ less),hw⟩
  have sm : m ∈ S := mem_filter.mpr ⟨sub hm,side m hm⟩
  have ub := card_le_card cover
  rw [card_biUnion (disjointFibres C S L D pos.ne'),card_erase_of_mem sm] at ub
  have h := sum_le_sum enough
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at h
  change C.card*2 ≤ S.card
  change (∑ i ∈ C, (F i).card) ≤ S.card - 1 at ub
  have := card_pos.mpr (show S.Nonempty from ⟨m,sm⟩)
  omega

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro C W L D size sub pos pairs
  let P := fun x : ℚ => 0 < 1*(x-L)
  let N := fun x : ℚ => 0 < (-1)*(x-L)
  have up := oneSide (C.filter P) W L D 1 ((filter_subset _ _).trans sub) pos
    (by norm_num) (fun _ h => (mem_filter.mp h).2) (fun t h => pairs t (mem_filter.mp h).1)
  have down := oneSide (C.filter N) W L D (-1) ((filter_subset _ _).trans sub) pos
    (by norm_num) (fun _ h => (mem_filter.mp h).2) (fun t h => pairs t (mem_filter.mp h).1)
  have subC : C ⊆ C.filter P ∪ C.filter N := by
    intro t ht
    have nt : t ≠ L := by
      intro eq
      obtain ⟨x,_,y,_,add,prod⟩ := pairs t ht
      rw [show x-L = -(y-L) by linarith] at prod
      nlinarith [sq_nonneg (y-L)]
    rcases lt_or_gt_of_ne nt with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,by unfold N;linarith⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,by unfold P;linarith⟩)
  have dis : Disjoint (W.filter P) (W.filter N) := by
    apply disjoint_left.mpr
    intro x a b
    have p := (mem_filter.mp a).2
    have n := (mem_filter.mp b).2
    unfold P at p
    unfold N at n
    linarith
  have w := card_le_card (show W.filter P ∪ W.filter N ⊆ W from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at w
  have c := (card_le_card subC).trans (card_union_le _ _)
  unfold P N at *
  omega
