import OMAStatements.S_mo_211522_c2

namespace OMA.P_mo_211522_c2
open OMA.S_mo_211522_c2

/-- Two vertices and four parallel edges `a, b, c, d`. -/
def Gam : LabelledGraph 4 where
  V := Fin 2
  E := Fin 4
  finV := inferInstance
  finE := inferInstance
  src := fun _ => 0
  tgt := fun _ => 1
  lab := id

def cyc (i j : Fin 4) : List (Fin 4 × Bool) := [(i, true), (j, false)]

lemma cyc_isCycle (i j : Fin 4) (h : i ≠ j) : Gam.IsCycle (cyc i j) := by
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · show ([i, j] : List (Fin 4)).Nodup
    simpa using h
  · simp [cyc, LabelledGraph.start, Gam]
  · simp [cyc, LabelledGraph.start, LabelledGraph.finish, Gam]

lemma cyc_label (i j : Fin 4) : Gam.label (cyc i j) = cyc i j := rfl

def rel (i : Fin 3) : List (Fin 4 × Bool) := cyc i.castSucc i.succ

def f (i : Fin 4) : Equiv.Perm (Fin 3) := if i.val < 2 then Equiv.swap 0 1 else Equiv.swap 1 2

lemma mk_cyc (i j : Fin 4) :
    (FreeGroup.mk (cyc i j)) = FreeGroup.of i * (FreeGroup.of j)⁻¹ := rfl

end OMA.P_mo_211522_c2

open OMA.S_mo_211522_c2 OMA.P_mo_211522_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522_c2.main) := by
  intro H
  obtain ⟨e⟩ := H (PresentedGroup (FreeGroup.mk '' Set.range rel)) 4 3 rel ⟨MulEquiv.refl _⟩ Gam
    ⟨fun i => ⟨rel i, cyc_isCycle _ _ (by simp [Fin.ext_iff]), rfl⟩, by
      have h : ∀ e : Fin 4, ∃ i : Fin 3, e ∈ (rel i).map Prod.fst := by decide
      intro e
      obtain ⟨i, hi⟩ := h e
      exact ⟨rel i, cyc_isCycle _ _ (by simp [Fin.ext_iff]), hi, i, rfl⟩⟩
    {cyc 0 1, cyc 2 3}
    (by
      rintro c (rfl | rfl)
      · exact cyc_isCycle _ _ (by decide)
      · exact cyc_isCycle _ _ (by decide))
    (by
      have h : ∀ e : Fin 4, e ∈ (cyc 0 1).map Prod.fst ∨ e ∈ (cyc 2 3).map Prod.fst := by decide
      intro e
      rcases h e with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩)
  -- a homomorphism from the second group to `S₃` with noncommuting values
  have hf : ∀ w ∈ (FreeGroup.mk '' (Gam.label '' {cyc 0 1, cyc 2 3})), FreeGroup.lift f w = 1 := by
    rintro _ ⟨_, ⟨c, (rfl | rfl), rfl⟩, rfl⟩
    · rw [cyc_label, mk_cyc]; simp [f]
    · rw [cyc_label, mk_cyc]; simp [f]
  let φ := PresentedGroup.toGroup hf
  let ψ := φ.comp e.toMonoidHom
  -- in the first group all generators are equal
  have hg : ∀ i : Fin 3, (PresentedGroup.of i.castSucc : PresentedGroup (FreeGroup.mk '' Set.range rel))
      = PresentedGroup.of i.succ := by
    intro i
    have h := PresentedGroup.one_of_mem (rels := FreeGroup.mk '' Set.range rel)
      (x := FreeGroup.mk (rel i)) ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [rel, mk_cyc, map_mul, map_inv, mul_inv_eq_one] at h
    exact h
  have hg0 : ∀ i : Fin 4, (PresentedGroup.of i : PresentedGroup (FreeGroup.mk '' Set.range rel))
      = PresentedGroup.of 0 := by
    have h0 := hg 0
    have h1 := hg 1
    have h2 := hg 2
    intro i
    fin_cases i
    · rfl
    · exact h0.symm
    · exact (h0.trans h1).symm
    · exact (h0.trans (h1.trans h2)).symm
  have hz : ∀ g, ψ g ∈ Subgroup.zpowers (ψ (PresentedGroup.of 0)) := by
    intro g
    have : (⊤ : Subgroup (PresentedGroup (FreeGroup.mk '' Set.range rel))) ≤
        (Subgroup.zpowers (ψ (PresentedGroup.of 0))).comap ψ := by
      rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [hg0 i]
      exact Subgroup.mem_zpowers _
    exact this (Subgroup.mem_top g)
  have hv : ∀ i, f i ∈ Subgroup.zpowers (ψ (PresentedGroup.of 0)) := by
    intro i
    have h := hz (e.symm (PresentedGroup.of i))
    have h2 : ψ (e.symm (PresentedGroup.of i)) = f i := by
      simp [ψ, φ]
    rwa [h2] at h
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hv 0)
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1 (hv 2)
  have hc : f 0 * f 2 = f 2 * f 0 := by
    rw [← ha, ← hb]; exact zpow_mul_comm _ _ _
  revert hc
  decide
