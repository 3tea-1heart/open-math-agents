import OMAReductions.R_oeis_a230668_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a230668

theorem OMA.solution : OMA.R_oeis_a230668_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hmax hr hg _
  have h : ∀ j : Fin 16, ¬ Good (20 * j.val + 325) := by
    unfold Good
    decide +kernel
  have he : m = 20 * ((m - 325) / 20) + 325 := by omega
  rw [he] at hg
  exact h ⟨(m - 325) / 20, by omega⟩ hg
