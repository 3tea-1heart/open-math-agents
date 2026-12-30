import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1

-- Source: https://www.erdosproblems.com/64
-- Credit: @thatoneguy006
/-!
After deleting r, each of two color classes must have at least five vertices.
Indeed, two distinct vertices have at most one common neighbor, so the
neighborhoods of two vertices cover at least five vertices, and those of
three cover at least six. For vertices of a single color these unions are
contained in the opposite class together with r.
-/

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro V G _ _ r hn hd _ _ _ h4 hcol _
  classical
  obtain ⟨col,hcol,hf,ht⟩ := hcol
  let S (b : Bool) := univ.filter fun u : V => u ≠ r ∧ col u = b
  let N := G.neighborFinset
  have small (a b : V) (hab : a ≠ b) : (N a ∩ N b).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    simp only [N, mem_inter, mem_neighborFinset] at hu hv
    by_contra ne
    exact h4 a u b v hab ne hu.1 hu.2 hv.1 hv.2
  have large (a : V) : 3 ≤ (N a).card := by
    simpa [N] using hd a
  have init (b : Bool) : 2 ≤ (S b).card := by
    have h : 2 ≤ (univ.filter fun u => G.Adj r u ∧ col u = b).card := by
      cases b
      · exact hf
      · exact ht
    apply h.trans
    apply card_le_card
    intro a ha
    obtain ⟨_, hradj, hca⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_univ _, hradj.ne.symm, hca⟩
  have bound (b : Bool) : 4 ≤ (S (!b)).card ∧ (3 ≤ (S b).card → 5 ≤ (S (!b)).card) := by
    have sub (a : V) (ha : a ∈ S b) : N a ⊆ insert r (S (!b)) := by
      intro y hy
      obtain ⟨_, har, ca⟩ := mem_filter.mp ha
      by_cases hyr : y = r
      · exact mem_insert.mpr (.inl hyr)
      have hne := hcol a y har hyr ((G.mem_neighborFinset a y).mp hy)
      rw [ca] at hne
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, hyr, ?_⟩))
      cases b <;> cases h : col y <;> simp [h] at hne ⊢
    have pair (a c : V) (hac : a ≠ c) : 5 ≤ (N a ∪ N c).card := by
      have := card_union_add_card_inter (N a) (N c)
      have := small a c hac
      have := large a
      have := large c
      omega
    have cup := card_insert_le r (S (!b))
    obtain ⟨a,ha,c,hc,hac⟩ := one_lt_card.mp (init b)
    constructor
    · have le := card_le_card (union_subset (sub a ha) (sub c hc))
      have := pair a c hac
      omega
    intro three
    have er : 1 < ((S b).erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp er
    obtain ⟨hua,hu⟩ := mem_erase.mp hu
    obtain ⟨hva,hv⟩ := mem_erase.mp hv
    have le := card_le_card (union_subset (union_subset (sub u hu) (sub v hv)) (sub a ha))
    have inter : ((N u ∪ N v) ∩ N a).card ≤ 2 := by
      have sub' : (N u ∪ N v) ∩ N a ⊆ (N u ∩ N a) ∪ (N v ∩ N a) := by
        intro x hx
        simp only [mem_inter, mem_union] at hx ⊢
        rcases hx with ⟨h|h, ha'⟩
        · exact .inl ⟨h,ha'⟩
        · exact .inr ⟨h,ha'⟩
      exact (card_le_card sub').trans ((card_union_le _ _).trans
        (Nat.add_le_add (small u a hua) (small v a hva)))
    have eq := card_union_add_card_inter (N u ∪ N v) (N a)
    have := pair u v huv
    have := large a
    omega
  have hf4 : 4 ≤ (S false).card := (bound true).1
  have ht4 : 4 ≤ (S true).card := (bound false).1
  have hf5 : 5 ≤ (S false).card := (bound true).2 (by omega)
  have ht5 : 5 ≤ (S true).card := (bound false).2 (by omega)
  have disj : Disjoint (S false) (S true) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have e := (mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2
    cases e
  have hr : r ∉ S false ∪ S true := by simp [S]
  have le := card_le_univ (insert r (S false ∪ S true))
  rw [card_insert_of_notMem hr, card_union_of_disjoint disj] at le
  omega
