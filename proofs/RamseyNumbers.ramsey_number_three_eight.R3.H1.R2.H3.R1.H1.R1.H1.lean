import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset

section
open Finset SimpleGraph
open scoped Classical

/- A graph whose independent sets inside `V` have at most four vertices has at least
`#V - 4` edges there: delete an endpoint of an edge and induct. -/
private lemma local_four_bound (F : SimpleGraph (Fin 20)) (V : Finset (Fin 20))
    (P : Finset (Σ _ : Fin 20, Fin 20)) (hP : ∀ i ∈ V, ∀ j ∈ V, F.Adj i j → ⟨i, j⟩ ∈ P)
    (h : ∀ S ⊆ V, Fᶜ.IsClique S → #S ≤ 4) : 2 * #V ≤ 8 + #P := by
  induction V using Finset.strongInduction generalizing P with | H V ih => ?_
  by_cases hV : Fᶜ.IsClique V
  · have := h V subset_rfl hV
    omega
  obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ V, ∃ j ∈ V, F.Adj i j := by
    by_contra! hn
    exact hV fun i hi j hj ne => ⟨ne, hn i hi j hj⟩
  have := ih _ (erase_ssubset hi) ((P.erase ⟨i, j⟩).erase ⟨j, i⟩) (by grind)
    fun S hS => h S (hS.trans (erase_subset _ _))
  have := card_erase_add_one (hP i hi j hj hij)
  have := card_erase_add_one (s := P.erase ⟨i, j⟩) (a := ⟨j, i⟩)
    (by simp [hij.ne', hP j hj i hi hij.symm])
  have := card_erase_add_one hi
  omega

theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1.H1 := by
  intro F A _ _ hsz hapart _ hhall hdeg _ _ m _ _ hm1
  have h2 : #{i | #(A i) = 2} = 18 := show m 2 = 18 by omega
  have h23 (i) : #(A i) = 2 ∨ #(A i) = 3 := by
    have := hsz i
    have := filter_eq_empty_iff.mp (card_eq_zero.mp hm1) (mem_univ i)
    omega
  let Q := powersetCard 4 (univ : Finset (Fin 7))
  let E := ({i | #(A i) = 2} : Finset (Fin 20)).sigma fun i => F.neighborFinset i
  have hE : #E = 90 := by
    rw [card_sigma, sum_const_nat (m := 5) fun i hi => ?_, h2]
    have := hdeg i
    simp at hi ⊢
    omega
  have key := sum_le_sum fun L (hL : L ∈ Q) =>
    local_four_bound F {i | A i ⊆ L} {p ∈ E | A p.1 ∪ A p.2 ⊆ L}
    (fun i hi j hj h => by
      simp [E] at hi hj ⊢
      have := card_le_card (union_subset hi hj)
      rw [card_union_of_disjoint (hapart _ _ h), (mem_powersetCard.mp hL).2] at this
      have := h23 i
      have := h23 j
      exact ⟨⟨by omega, h⟩, union_subset hi hj⟩)
    fun S hS hc => (hhall S hc).trans <|
      (card_le_card <| biUnion_subset.2 fun i hi => by simpa using hS hi).trans
        (mem_powersetCard.mp hL).2.le
  have h3 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q) (t := E)
    fun L p => A p.1 ∪ A p.2 ⊆ L
  have h4 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q) (t := univ)
    fun L i => A i ⊆ L
  have h5 := sum_le_card_nsmul E (fun p => #{L ∈ Q | A p.1 ∪ A p.2 ⊆ L}) 1 fun p hp => by
    simp [E] at hp
    refine card_le_one.2 fun a ha b hb => ?_
    simp [Q] at ha hb
    have := card_union_of_disjoint (hapart _ _ hp.2)
    have := h23 p.2
    rw [← eq_of_subset_of_card_le ha.2 (by omega), ← eq_of_subset_of_card_le hb.2 (by omega)]
  have hV (i) : #{L ∈ Q | A i ⊆ L} = 4 + if #(A i) = 2 then 6 else 0 := by
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by have := h23 i; omega)]
    obtain h | h := h23 i <;> simp [h, Nat.choose]
  simp only [bipartiteAbove, bipartiteBelow, hV, sum_add_distrib, sum_ite, sum_const, h2] at h3 h4
  rw [← mul_sum, sum_add_distrib, sum_const, card_powersetCard] at key
  norm_num [Nat.choose] at key h4 h5
  omega
end
