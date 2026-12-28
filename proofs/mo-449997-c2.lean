import OMAStatements.S_mo_449997_c2

namespace OMA.P_mo_449997_c2
open OMA.S_mo_449997_c2

/-- The complete graph on `{0,1,2,3}` inside `Fin 7`. -/
def A : SimpleGraph (Fin 7) where
  Adj a b := a ≠ b ∧ a ≤ 3 ∧ b ≤ 3
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The complete graph on `{3,4,5,6}` inside `Fin 7`. -/
def B : SimpleGraph (Fin 7) where
  Adj a b := a ≠ b ∧ 3 ≤ a ∧ 3 ≤ b
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The path 0-1-2-3-4-5-6. -/
def S : SimpleGraph (Fin 7) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- The tree with edges 13, 03, 02, 46, 36, 35. -/
def T : SimpleGraph (Fin 7) where
  Adj a b := (a, b) ∈ ([(1,3),(3,1),(0,3),(3,0),(0,2),(2,0),(4,6),(6,4),(3,6),(6,3),(3,5),(5,3)] : List (Fin 7 × Fin 7))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel A.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ a ≤ 3 ∧ b ≤ 3))
instance : DecidableRel B.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ 3 ≤ a ∧ 3 ≤ b))
instance : DecidableRel S.Adj := fun a b => inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))
instance : DecidableRel T.Adj := fun a b => inferInstanceAs (Decidable ((a, b) ∈ (_ : List (Fin 7 × Fin 7))))

theorem S_tree : S.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide +kernel

theorem T_tree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide +kernel

theorem le_copies (f : Sym2 (Fin 7)) : copies S f + copies T f ≤ copies (A ⊔ B) f := by
  induction f with
  | _ a b =>
    simp only [copies, SimpleGraph.mem_edgeSet]
    have h : ∀ a b : Fin 7, (S.Adj a b → (A ⊔ B).Adj a b ∧ ¬ T.Adj a b) ∧ (T.Adj a b → (A ⊔ B).Adj a b) := by
      decide +kernel
    have h1 := h a b
    split_ifs <;> simp_all

theorem A_support : A.support = (({0,1,2,3} : Finset (Fin 7)) : Set (Fin 7)) := by
  ext a
  rw [SimpleGraph.mem_support, Finset.mem_coe]
  revert a
  decide +kernel

theorem B_support : B.support = (({3,4,5,6} : Finset (Fin 7)) : Set (Fin 7)) := by
  ext a
  rw [SimpleGraph.mem_support, Finset.mem_coe]
  revert a
  decide +kernel

end OMA.P_mo_449997_c2

open OMA.S_mo_449997_c2 OMA.P_mo_449997_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449997_c2.main) := by
  intro h
  have hA : A.edgeSet.Nonempty := ⟨s(0,1), by rw [SimpleGraph.mem_edgeSet]; decide⟩
  have hB : B.edgeSet.Nonempty := ⟨s(4,5), by rw [SimpleGraph.mem_edgeSet]; decide⟩
  have hG : (A ⊔ B).edgeSet.Nonempty := ⟨s(0,1), by rw [SimpleGraph.mem_edgeSet]; decide⟩
  have hr : RigidInPlane (A ⊔ B) := by
    refine (h 7 (A ⊔ B) hG).2 fun e _ => ⟨S, T, S_tree, T_tree, fun f => ?_⟩
    have := le_copies f
    unfold doubleEdge
    split_ifs <;> omega
  have h2 := hr 2 ![A, B] (by intro i; fin_cases i; exacts [hA, hB]) (by
    apply le_antisymm
    · exact sup_le (le_iSup (fun i => ![A, B] i) 0) (le_iSup (fun i => ![A, B] i) 1)
    · refine iSup_le fun i => ?_
      fin_cases i
      · exact le_sup_left
      · exact le_sup_right)
  have cA : A.support.ncard = 4 := by rw [A_support, Set.ncard_coe_finset]; rfl
  have cB : B.support.ncard = 4 := by rw [B_support, Set.ncard_coe_finset]; rfl
  simp [Fin.sum_univ_two, cA, cB] at h2
