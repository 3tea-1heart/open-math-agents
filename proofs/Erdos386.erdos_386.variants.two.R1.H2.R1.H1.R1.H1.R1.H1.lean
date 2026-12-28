import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1

-- Source: https://www.erdosproblems.com/386 and https://oeis.org/A280992
-- Credit: @PythonProgrammer77
-- The known example 715 works simultaneously for all thresholds in this step.
open Finset

private theorem factors715 :
    (715 : ℕ).choose 2 = 255255 ∧ Squarefree (255255 : ℕ) ∧
    (255255 : ℕ).primeFactors = (Icc 3 17).filter Nat.Prime ∧
    (∏ p ∈ (Icc 3 17).filter Nat.Prime, p) = 255255 := by
  rw [Nat.choose_two_right, Nat.squarefree_iff_nodup_primeFactorsList (by decide)]
  decide +kernel

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro B hB
  refine ⟨715, 3, 17, by omega, ?_⟩
  obtain ⟨hc, hs, hf, hp⟩ := factors715
  rw [hc, hp]
  refine ⟨hs, ?_, by decide⟩
  intro p hpr hd
  have hm : p ∈ (255255 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hd, by decide⟩
  rw [hf] at hm
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
