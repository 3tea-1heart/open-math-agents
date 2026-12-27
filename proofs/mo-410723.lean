import OMAStatements.S_mo_410723
import Mathlib
open MeasureTheory OMA.S_mo_410723 in
theorem OMA.solution : type_of% @OMA.S_mo_410723.main := by
  intro M _ _ _ μ _ F h
  letI : MeasurableSpace F := MeasurableSpace.generateFrom (openHits F)
  let f : M → F := fun x => ⟨{x}, h x⟩
  have hpre : ∀ U : Set M, f ⁻¹' (hit F U) = U := by
    intro U; ext x; simp [f, hit]
  have hf : Measurable f := by
    apply measurable_generateFrom
    rintro H ⟨U, hU, rfl⟩
    rw [hpre]; exact hU.measurableSet
  refine ⟨μ.map f, (MeasureTheory.Measure.isProbabilityMeasure_map hf.aemeasurable : IsProbabilityMeasure (μ.map f)), ?_⟩
  intro U hU
  rw [Measure.map_apply hf (MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩), hpre]
