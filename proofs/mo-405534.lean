import OMAStatements.S_mo_405534
open OMA.S_mo_405534
namespace OMAAux_S_mo_405534
lemma circle_countable : Countable (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) := by
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have key : ∀ e : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ),
      ∃ m : ℤ, ∀ x : ℝ, e (x : AddCircle (1:ℝ)) = (((m:ℝ) * x : ℝ) : AddCircle (1:ℝ)) := by
    intro e
    have hc : Continuous (fun x : ℝ => e (x : AddCircle (1:ℝ))) :=
      e.continuous.comp (AddCircle.continuous_mk' 1)
    have h0 : ((0:ℝ) : AddCircle (1:ℝ)) = e ((0:ℝ) : AddCircle (1:ℝ)) := by
      rw [AddCircle.coe_zero, map_zero]
    obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
      hcov.existsUnique_continuousMap_lifts ⟨_, hc⟩ 0 0 h0
    have hF' : ∀ x : ℝ, ((F x : ℝ) : AddCircle (1:ℝ)) = e (x : AddCircle (1:ℝ)) :=
      fun x => congrFun hF x
    have hadd : ∀ x y : ℝ, F (x + y) = F x + F y := by
      intro x y
      have : (fun y => F (x + y)) = fun y => F x + F y := by
        refine hcov.eq_of_comp_eq (F.continuous.comp (continuous_const_add x))
          (continuous_const.add F.continuous) ?_ 0 (by simp [hF0])
        funext y
        show ((F (x+y) : ℝ) : AddCircle (1:ℝ)) = ((F x + F y : ℝ) : AddCircle (1:ℝ))
        rw [AddCircle.coe_add, hF', hF', hF', AddCircle.coe_add, map_add]
      exact congrFun this y
    let G : ℝ →+ ℝ := AddMonoidHom.mk' F hadd
    have hlin : ∀ x : ℝ, F x = x * F 1 := by
      intro x
      have := map_real_smul G F.continuous x 1
      simpa [G] using this
    have h1 : ((F 1 : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [hF', AddCircle.coe_period, map_zero]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp h1
    refine ⟨m, fun x => ?_⟩
    rw [← hF', hlin, ← hm]
    simp [mul_comm]
  choose m hm using key
  refine Function.Injective.countable (f := m) fun a b h => ?_
  refine DFunLike.ext _ _ fun z => ?_
  induction z using QuotientAddGroup.induction_on with
  | H x => rw [hm a x, hm b x, h]
theorem main_aux :
    (∀ {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
      [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
      [DiscreteTopology (MonoidHom.ker q)], Function.Surjective q → Continuous q →
      ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
        ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g)) ∧
    (IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) ∧
      ¬ ∃ e : (ℝ ≃ₜ+ ℝ) ≃ (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)),
        ∀ a b, e (a.trans b) = (e a).trans (e b))  := by
  refine ⟨?_, AddCircle.isCoveringMap_coe 1, ?_⟩
  · intro G H _ _ _ _ _ _ q _ hsurj hcont
    have hcomm : ∀ g : G, q g ∈ Subgroup.center H → g ∈ Subgroup.center G := by
      intro g hg
      have hmem : ∀ h : G, h * g * h⁻¹ * g⁻¹ ∈ q.ker := by
        intro h
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
          Subgroup.mem_center_iff.mp hg (q h), mul_inv_cancel_right, mul_inv_cancel]
      let c : G → q.ker := fun h => ⟨_, hmem h⟩
      have hc : Continuous c := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      rw [Subgroup.mem_center_iff]
      intro h
      have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace G) hc (x := h) (y := 1)
      have h1 := congrArg Subtype.val this
      simp only [c, one_mul, inv_one, mul_one, mul_inv_cancel] at h1
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
      exact h1
    have hcent : ∀ g : G, g ∈ Subgroup.center G → q g ∈ Subgroup.center H := by
      intro g hg
      rw [Subgroup.mem_center_iff]
      intro h
      obtain ⟨a, rfl⟩ := hsurj h
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg a]
    let φ : G →* H ⧸ Subgroup.center H := (QuotientGroup.mk' _).comp q
    have hφ : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp hsurj
    have hker : φ.ker = Subgroup.center G := by
      ext g
      rw [MonoidHom.mem_ker]
      show ((q g : H) : H ⧸ Subgroup.center H) = 1 ↔ _
      rw [QuotientGroup.eq_one_iff]
      exact ⟨hcomm g, hcent g⟩
    refine ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ), fun g => rfl⟩
  · rintro ⟨e, -⟩
    have h1 : Countable (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) := circle_countable
    have h2 : Countable (ℝ ≃ₜ+ ℝ) := Function.Injective.countable e.injective
    let m : ℝˣ → (ℝ ≃ₜ+ ℝ) := fun c =>
      { toFun := fun x => c.val * x
        invFun := fun x => c.inv * x
        left_inv := fun x => by
          show c.inv * (c.val * x) = x
          rw [← mul_assoc, c.inv_val, one_mul]
        right_inv := fun x => by
          show c.val * (c.inv * x) = x
          rw [← mul_assoc, c.val_inv, one_mul]
        map_add' := fun x y => mul_add _ _ _
        continuous_toFun := continuous_const_mul _
        continuous_invFun := continuous_const_mul _ }
    have hm : Function.Injective m := by
      intro a b h
      have : a.val * 1 = b.val * 1 := DFunLike.congr_fun h 1
      exact Units.ext (by simpa using this)
    have h3 : Countable ℝˣ := hm.countable
    have h4 : Countable (Set.Ioi (0:ℝ)) := by
      refine Function.Injective.countable (f := fun x : Set.Ioi (0:ℝ) => Units.mk0 x.1 x.2.ne') ?_
      intro a b h
      exact Subtype.ext (congrArg Units.val h)
    have h5 : (Set.Ioi (0:ℝ)).Countable := Set.countable_coe_iff.mp h4
    have h6 := Cardinal.mk_Ioi_real 0
    rw [← Cardinal.le_aleph0_iff_set_countable, h6] at h5
    exact absurd h5 (not_le.mpr Cardinal.aleph0_lt_continuum)
end OMAAux_S_mo_405534

theorem OMA.solution : type_of% @OMA.S_mo_405534.main := by exact @OMAAux_S_mo_405534.main_aux
