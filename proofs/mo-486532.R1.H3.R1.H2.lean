-- Credit: @bigdegenenergy
import OMAReductions.R_mo_486532_R1_H3_R1

-- Credit: @longvvy
open OMA.S_mo_486532

theorem OMA.solution : OMA.R_mo_486532_R1_H3_R1.H2 := by
  intro n K c hc hit A hA
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hc).2 hA) (le_sInf ?_)
  rintro _ ⟨B, hB, rfl⟩
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun h => ?_)
  obtain ⟨z, hz, hlt⟩ := hit B hB.1 h
  exact hB.2 z hz (interior_maximal
    (fun x (hx : K.gauge x < 1) => hx.le) (isOpen_lt K.continuous continuous_const) hlt)
