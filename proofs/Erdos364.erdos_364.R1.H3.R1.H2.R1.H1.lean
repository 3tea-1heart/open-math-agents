import OMAReductions.R_Erdos364_erdos_364_R1_H3_R1_H2_R1

-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_Erdos364_erdos_364_R1_H3_R1_H2_R1.H1 := by
  intro n hn h36 h9 h4 h
  obtain ⟨p0, p1, p2⟩ := h
  interval_cases n <;> (try omega)
  · exfalso; have hm := p1 7 (by norm_num); revert hm; norm_num
  · exfalso; have hm := p0 7 (by norm_num); revert hm; norm_num
  · exfalso; have hm := p0 11 (by norm_num); revert hm; norm_num
  · exfalso; have hm := p0 5 (by norm_num); revert hm; norm_num
  · exfalso; have hm := p0 19 (by norm_num); revert hm; norm_num
  · exfalso; have hm := p0 23 (by norm_num); revert hm; norm_num
  · exfalso; have hm := p1 61 (by norm_num); revert hm; norm_num
  · exfalso; have hm := p0 31 (by norm_num); revert hm; norm_num
