import OMAReductions.R_mo_265770_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_265770_R1_H3_R1.H1 := by
  intro S hnot
  let f : FreeGroup (FreeGroup ℕ × S) →* Subgroup.normalClosure S := FreeGroup.lift fun p =>
    ⟨_, Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure p.2.2) p.1⟩
  let ψ := FreeGroup.lift fun p : FreeGroup ℕ × S =>
    Multiplicative.ofAdd (FreeAbelianGroup.of (PresentedGroup.mk S p.1, p.2))
  let σ := FreeAbelianGroup.lift fun p : PresentedGroup S × S =>
    Additive.ofMul (Abelianization.of (FreeGroup.of ((PresentedGroup.mk_surjective S p.1).choose, p.2)))
  have hψ : (Abelianization.lift ψ).toAdditiveLeft.comp σ = .id _ := by
    ext p
    simp [σ, ψ, (PresentedGroup.mk_surjective S p.1).choose_spec]
  have hσ : (Abelianization.map f).toAdditive.comp σ = OMA.S_mo_265770.relationMap S := by
    ext p
    simp [OMA.S_mo_265770.relationMap, σ, f]
  have hr : f.range = ⊤ := top_unique <| Subgroup.closure_closure_coe_preimage.ge.trans <|
    (Subgroup.closure_le _).2 fun y hy => by
      simp [Group.mem_conjugatesOfSet_iff, isConj_iff] at hy
      obtain ⟨s, hs, c, hc⟩ := hy
      exact ⟨.of (c, ⟨s, hs⟩), Subtype.ext <| by simp [f, hc]⟩
  simp [injective_iff_map_eq_zero] at hnot
  obtain ⟨x, hrel, hx⟩ := hnot
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (σ x).toMul
  obtain ⟨c, hc, hcw⟩ : f w ∈ (commutator _).map f := by
    rw [map_commutator_eq, hr, ← commutator_def, ← Abelianization.ker_of]
    exact (congr_arg (Abelianization.map f) hw).trans ((DFunLike.congr_fun hσ x).trans hrel)
  obtain ⟨⟨M⟩, h1, h2⟩ : ∃ v, f v = 1 ∧ ψ v = .ofAdd x :=
    ⟨w / c, by simp [hcw], by
      rw [map_div, show ψ c = 1 from Abelianization.commutator_subset_ker ψ hc, div_one]
      exact (congr_arg (Abelianization.lift ψ) hw).trans (DFunLike.congr_fun hψ x)⟩
  refine ⟨M.map fun t => (t.1.1, t.1.2, t.2), ?_, ?_⟩
  · simpa [f, FreeGroup.lift_mk, Subgroup.val_list_prod, Function.comp_def, Bool.cond_eq_ite,
      apply_ite, mul_ite, ite_mul, mul_assoc] using congr_arg Subtype.val h1
  · refine ne_of_eq_of_ne ?_ hx
    simpa [ψ, FreeGroup.lift_mk, toAdd_list_sum, Function.comp_def, Bool.cond_eq_ite, apply_ite,
      ite_smul] using congr_arg Multiplicative.toAdd h2
