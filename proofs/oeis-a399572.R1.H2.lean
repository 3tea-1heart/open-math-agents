import OMAReductions.R_oeis_a399572_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A Padovan index and a triangular index for every listed value. -/

theorem OMA.solution : OMA.R_oeis_a399572_R1.H2 := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by decide +kernel⟩, ⟨0, by decide⟩⟩
  · exact ⟨⟨0, by decide +kernel⟩, ⟨1, by decide⟩⟩
  · exact ⟨⟨10, by decide +kernel⟩, ⟨2, by decide⟩⟩
  · exact ⟨⟨17, by decide +kernel⟩, ⟨6, by decide⟩⟩
  · exact ⟨⟨18, by decide +kernel⟩, ⟨7, by decide⟩⟩
  · exact ⟨⟨27, by decide +kernel⟩, ⟨26, by decide⟩⟩
  · exact ⟨⟨28, by decide +kernel⟩, ⟨30, by decide⟩⟩
  · exact ⟨⟨31, by decide +kernel⟩, ⟨46, by decide⟩⟩
