import OMAStatements.S_mo_201289_c2

namespace OMA.P_mo_201289_c2
open OMA.S_mo_201289_c2 Filter Topology

universe u v

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {I : Type v}

lemma iMap_eq (μ : Ultrafilter I) (x : I → X) (a : X)
    (h : ∀ᶠ j in (μ : Filter I), x j = a) :
    iMap X μ (Quotient.mk _ x) = a := by
  change (μ.map x).lim = a
  have h1 : ((μ.map x : Ultrafilter X) : Filter X) ≤ 𝓝 (μ.map x).lim := Ultrafilter.le_nhds_lim _
  have h2 : ((μ.map x : Ultrafilter X) : Filter X) ≤ 𝓝 a := by
    have : Tendsto x (μ : Filter I) (𝓝 a) := tendsto_const_nhds.congr' (h.mono fun _ hj => hj.symm)
    exact this
  exact tendsto_nhds_unique (f := id) (l := ((μ.map x : Ultrafilter X) : Filter X)) h1 h2

lemma good_of_cont (μ : Ultrafilter I) (hc : Continuous (iMap X μ)) :
    Subsingleton X ∨ ∃ i : I, μ = pure i := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨hX, hμ⟩ := hne
  obtain ⟨a, b, hab⟩ := hX
  have hfin : ∀ F : Finset I, (F : Set I) ∉ μ := by
    intro F hF
    obtain ⟨i, _, hi⟩ := Ultrafilter.eq_pure_of_finite_mem F.finite_toSet hF
    exact hμ i hi
  have hV : IsOpen ((fun x : I → X => iMap X μ (Quotient.mk _ x)) ⁻¹' {b}ᶜ) :=
    isOpen_compl_singleton.preimage (hc.comp continuous_quotient_mk')
  have ha : (fun _ : I => a) ∈ ((fun x : I → X => iMap X μ (Quotient.mk _ x)) ⁻¹' {b}ᶜ) := by
    change iMap X μ _ ≠ b
    rw [iMap_eq μ _ a (Eventually.of_forall fun _ => rfl)]
    exact hab
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hV _ ha
  have hy : (fun j => if j ∈ F then a else b) ∈ (F : Set I).pi u := by
    intro j hj
    have : j ∈ F := hj
    simp only [this, if_true]
    exact (hu j this).2
  refine hsub hy ?_
  refine iMap_eq μ _ b ?_
  have : (F : Set I)ᶜ ∈ μ := Ultrafilter.compl_mem_iff_notMem.mpr (hfin F)
  refine mem_of_superset this fun j hj => ?_
  have : j ∉ F := hj
  simp [this]

lemma homeo_of_good (μ : Ultrafilter I) (h : Subsingleton X ∨ ∃ i : I, μ = pure i) :
    IsHomeomorph (iMap X μ) := by
  have hr : ∀ a : X, iMap X μ (Quotient.mk _ fun _ => a) = a := fun a =>
    iMap_eq μ _ a (Eventually.of_forall fun _ => rfl)
  have key : (∀ q : Ultrapower X μ, Quotient.mk _ (fun _ => iMap X μ q) = q) ∧
      Continuous (iMap X μ) := by
    rcases h with h | ⟨i, rfl⟩
    · refine ⟨fun q => ?_, continuous_of_const fun _ _ => Subsingleton.elim _ _⟩
      induction q using Quotient.inductionOn with
      | h x => exact congrArg _ (Subsingleton.elim _ _)
    · have hx : ∀ x : I → X, iMap X (pure i) (Quotient.mk _ x) = x i := fun x =>
        iMap_eq (pure i) x (x i) (by simp)
      refine ⟨fun q => ?_, ?_⟩
      · induction q using Quotient.inductionOn with
        | h x =>
          rw [hx]
          apply Quotient.sound
          change ∀ᶠ j in ((pure i : Ultrafilter I) : Filter I), x i = x j
          simp
      · refine continuous_quot_lift _ ?_
        exact (continuous_apply i).congr fun x => (hx x).symm
  let e : Ultrapower X μ ≃ₜ X :=
    { toFun := iMap X μ
      invFun := fun a => Quotient.mk _ fun _ => a
      left_inv := key.1
      right_inv := hr
      continuous_toFun := key.2
      continuous_invFun := continuous_quotient_mk'.comp (continuous_pi fun _ => continuous_id) }
  exact e.isHomeomorph

lemma sub_of_all (h : ∀ (I : Type v) (μ : Ultrafilter I), Continuous (iMap X μ)) :
    Subsingleton X := by
  rcases good_of_cont _ (h (ULift.{v} ℕ) (hyperfilter _)) with h | ⟨i, hi⟩
  · exact h
  · exfalso
    have h1 : ({i} : Set (ULift.{v} ℕ)) ∈ hyperfilter (ULift.{v} ℕ) := by
      rw [hi]; exact Set.mem_singleton i
    exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton i) h1

end OMA.P_mo_201289_c2

open OMA.P_mo_201289_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_201289_c2.main := by
  intro X _ _ _
  refine ⟨fun I μ => ⟨⟨good_of_cont μ, fun h => (homeo_of_good μ h).continuous⟩,
    ⟨fun h => good_of_cont μ h.continuous, homeo_of_good μ⟩⟩,
    ⟨sub_of_all, fun h I μ => (homeo_of_good μ (Or.inl h)).continuous⟩,
    ⟨fun h => sub_of_all fun I μ => (h I μ).continuous, fun h I μ => homeo_of_good μ (Or.inl h)⟩⟩
