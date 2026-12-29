import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Decompose a functional vanishing on the intersection into two
functionals vanishing on the respective subspaces. -/

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V U _ _ _ _ M L w
  constructor
  · intro hw
    have hw' : w ∈ (M ⊓ L.range).dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator w).mpr
      intro x hx
      obtain ⟨hm, y, rfl⟩ := Submodule.mem_inf.mp hx
      exact hw y hm
    rw [Subspace.dualAnnihilator_inf_eq] at hw'
    obtain ⟨d, hd, e, he, rfl⟩ := Submodule.mem_sup.mp hw'
    refine ⟨d, (Submodule.mem_dualAnnihilator d).mp hd, ?_⟩
    intro y
    rw [LinearMap.add_apply, (Submodule.mem_dualAnnihilator e).mp he _ (L.mem_range_self y),
      add_zero]
  · rintro ⟨d, hd, agree⟩ y hy
    exact (agree y).trans (hd _ hy)
