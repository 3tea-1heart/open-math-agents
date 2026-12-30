import OMAReductions.R_mo_492925_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The fibres are compact by properness and discrete by local
invertibility. Thus f is a covering. Lift the identity at a chosen
base point, then use uniqueness of lifts of f to get the other
inverse identity.
-/

theorem OMA.solution : OMA.R_mo_492925_R1_H2_R2_H2_R1.H1 := by
  intro n f hp hl
  let E := EuclideanSpace ℝ (Fin n)
  have cov : IsCoveringMap f := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn _ hl.isLocalHomeomorphOn
    intro y _
    apply (hp.isCompact_preimage (isCompact_singleton (x := y))).finite
    apply hl.isLocalHomeomorphOn.isDiscrete_of_image
    exact ((Set.finite_singleton y).subset (Set.image_preimage_subset f _)).isDiscrete
  obtain ⟨g,⟨hg,fg⟩,_⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id E) (f 0) 0 rfl
  let F : C(E,E) := ⟨f,hp.continuous⟩
  have left : g.comp F = ContinuousMap.id E := by
    apply (cov.existsUnique_continuousMap_lifts F 0 0 rfl).unique
    · refine ⟨hg, ?_⟩
      funext x
      exact congrFun fg (f x)
    · exact ⟨rfl,rfl⟩
  exact ⟨{ toFun := f, invFun := g, left_inv := fun x => DFunLike.congr_fun left x,
           right_inv := fun y => congrFun fg y, continuous_toFun := hp.continuous,
           continuous_invFun := g.continuous }, rfl⟩
