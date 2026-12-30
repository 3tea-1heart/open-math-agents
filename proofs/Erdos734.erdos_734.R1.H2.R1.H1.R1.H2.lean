import OMAReductions.R_Erdos734_erdos_734_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @ilpoli
-- Diagonal development follows the construction of Malek Zribi.
-- Columns and translated words form a packing; uncovered pairs become two-point blocks.

open Finset in
theorem OMA.solution : OMA.R_Erdos734_erdos_734_R1_H2_R1_H1_R1.H2 := by
  intro q p m J K B hq hqp hJ S w hs pack budget hist
  have : NeZero p := ⟨by omega⟩
  let e : Fin q × ZMod p ≃ Fin (q*p) := Fintype.equivOfCardEq (by simp)
  let raw : Fin q ⊕ Fin m × ZMod p → Finset (Fin q × ZMod p) :=
    Sum.elim (fun a => {a} ×ˢ univ)
      fun it => (S it.1).map ⟨fun a => (a, w it.1 a + it.2), fun _ _ h => congrArg Prod.fst h⟩
  let blk := fun i => (raw i).map e.toEmbedding
  have card_blk : ∀ i, (blk i).card = Sum.elim (fun _ => p) (fun it => (S it.1).card) i := by
    rintro (a | it) <;> simp [blk, raw]
  have uniq : ∀ Q : Finset (Fin (q*p)), Q.card = 2 → ∀ i j, Q ⊆ blk i → Q ⊆ blk j → i = j := by
    intro Q hQ i j hi hj
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.1 hQ
    replace hxy := e.symm.injective.ne hxy
    simp only [blk, insert_subset_iff, singleton_subset_iff, mem_map_equiv] at hi hj
    generalize e.symm x = x, e.symm y = y at hi hj hxy
    rcases i with a | ⟨i,t⟩ <;> rcases j with b | ⟨j,t'⟩ <;>
      simp only [raw, Sum.elim_inl, Sum.elim_inr, mem_product, mem_singleton, mem_univ, and_true, mem_map] at hi hj
    · rw [← hi.1, hj.1]
    · obtain ⟨⟨c,-,rfl⟩,d,-,rfl⟩ := hj
      obtain rfl : c = d := hi.1.trans hi.2.symm
      exact (hxy rfl).elim
    · obtain ⟨⟨c,-,rfl⟩,d,-,rfl⟩ := hi
      obtain rfl : c = d := hj.1.trans hj.2.symm
      exact (hxy rfl).elim
    · obtain ⟨⟨c,hc,rfl⟩,d,hd,rfl⟩ := hi
      obtain ⟨⟨c',hc',f⟩,d',hd',g⟩ := hj
      obtain ⟨rfl,f⟩ := Prod.mk.inj f
      obtain ⟨rfl,g⟩ := Prod.mk.inj g
      obtain rfl : i = j := by
        by_contra hij
        exact hxy (by rw [pack i j hij (mem_inter.2 ⟨hc,hc'⟩) (mem_inter.2 ⟨hd,hd'⟩)
          (by dsimp only; linear_combination g - f)])
      rw [add_left_cancel f]
  let U := univ.biUnion fun i => (blk i).powersetCard 2
  let E := univ.powersetCard 2 \ U
  have mE : ∀ Q, Q ∈ E ↔ Q.card = 2 ∧ ∀ i, ¬ Q ⊆ blk i := fun Q => by
    simp +contextual [E, U, mem_powersetCard]
  have hE : E.card ≤ p*B := by
    have hU : U.card = q * p.choose 2 + p * ∑ i, (S i).card.choose 2 := by
      rw [card_biUnion]
      · simp [card_blk, Fintype.sum_prod_type, mul_sum]
      · intro i _ j _ hij
        refine disjoint_left.2 fun Q hi hj => hij ?_
        rw [mem_powersetCard] at hi hj
        exact uniq Q hi.2 i j hi.1 hj.1
    have split : (q*p).choose 2 = q * p.choose 2 + p*p*q.choose 2 := by
      apply Nat.cast_injective (R := ℚ)
      push_cast [Nat.cast_choose_two]
      ring
    have two : ∀ n : ℕ, n*(n-1) = 2 * n.choose 2 := fun n => by
      rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]
    simp only [two, ← mul_sum] at budget
    have h : E.card + U.card = _ := card_sdiff_add_card_eq_card
      (show U ⊆ univ.powersetCard 2 from biUnion_subset.2 fun _ _ => powersetCard_mono (subset_univ _))
    rw [hU, card_powersetCard, card_univ, Fintype.card_fin, split] at h
    have := Nat.mul_le_mul_left p budget
    linarith
  have bounds : ∀ G ∈ univ.image blk ∪ E, 2 ≤ G.card ∧ G.card < q*p := by
    intro G hG
    have hpq : p < q*p := by nlinarith
    rcases mem_union.1 hG with h | h
    · obtain ⟨i,-,rfl⟩ := mem_image.1 h
      rw [card_blk]
      rcases i with a | ⟨i,t⟩
      · exact ⟨hq.trans hqp, hpq⟩
      · exact ⟨hs i, ((card_le_univ _).trans_eq (Fintype.card_fin q)).trans_lt (hqp.trans_lt hpq)⟩
    · rw [((mE G).1 h).1]
      omega
  have design : (univ.image blk ∪ E).IsPairwiseBalancedDesign := by
    refine ⟨fun G hG => (bounds G hG).1, fun Q hQ => ?_⟩
    have two : ∀ G ∈ E, Q ⊆ G → G = Q := fun G hG h =>
      (eq_of_subset_of_card_le h (by rw [((mE G).1 hG).1, hQ])).symm
    by_cases h : ∃ i, Q ⊆ blk i
    · obtain ⟨i,hi⟩ := h
      refine ⟨blk i, ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)), hi⟩, fun G hG => ?_⟩
      rcases mem_union.1 hG.1 with h | h
      · obtain ⟨j,-,rfl⟩ := mem_image.1 h
        rw [uniq Q hQ j i hG.2 hi]
      · exact (((mE Q).1 (two G h hG.2 ▸ h)).2 i hi).elim
    · refine ⟨Q, ⟨mem_union_right _ ((mE Q).2 ⟨hQ, not_exists.1 h⟩), subset_rfl⟩, fun G hG => ?_⟩
      rcases mem_union.1 hG.1 with h' | h'
      · obtain ⟨j,-,rfl⟩ := mem_image.1 h'
        exact (h ⟨j,hG.2⟩).elim
      · exact two G h' hG.2
  refine ⟨_, design, fun T hT => (bounds T hT).2, fun j => ?_⟩
  let F := univ.filter fun i => j^2 ≤ (S i).card ∧ (S i).card < (j+1)^2
  have hI : (univ.filter fun i => j^2 ≤ (blk i).card ∧ (blk i).card < (j+1)^2) ⊆
      univ.disjSum (F ×ˢ univ) := by
    rintro (a | ⟨i,t⟩) h <;> simp_all [F]
  have hI' := card_le_card hI
  rw [card_disjSum, card_product, card_univ, card_univ, Fintype.card_fin, ZMod.card] at hI'
  have hcount : ((univ.image blk ∪ E).filter fun T => j^2 ≤ T.card ∧ T.card < (j+1)^2).card
      ≤ p*(K+B+1)*(2*j+1) := by
    rw [filter_union, filter_image]
    refine (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans hI')
      ((card_filter_le _ _).trans hE)).trans ?_)
    have := Nat.mul_le_mul_right p (show F.card ≤ K*(2*j+1) from hist j)
    nlinarith
  refine (Nat.pow_le_pow_left hcount 2).trans ?_
  have := Nat.mul_le_mul_right (p*(K+B+1)^2*(2*j+1)^2) hJ
  linarith
