import OMAReductions.R_oeis_a304522_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a304522_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  have hfin : (OMA.S_oeis_a304522.reps 1001).Finite :=
    (Set.finite_Iio 1001).subset (fun f hf => hf.2.1)
  have h0 : (0 : ℕ) ∈ OMA.S_oeis_a304522.reps 1001 := by
    refine ⟨⟨0, rfl⟩, by norm_num, ?_, ?_⟩
    · decide
    · show Squarefree (1001 : ℕ)
      decide +kernel
  have h8 : (8 : ℕ) ∈ OMA.S_oeis_a304522.reps 1001 := by
    refine ⟨⟨6, by decide⟩, by norm_num, ?_, ?_⟩
    · decide
    · show Squarefree (993 : ℕ)
      decide +kernel
  have h2 : 1 < OMA.S_oeis_a304522.a 1001 := by
    unfold OMA.S_oeis_a304522.a
    rw [Set.one_lt_ncard hfin]
    exact ⟨0, h0, 8, h8, by norm_num⟩
  constructor
  · omega
  · intro h; omega
