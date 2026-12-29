import OMAReductions.R_oeis_a023037_R1_H2_R1
import Mathlib

open OMA.S_oeis_a023037 in
theorem OMA.solution : OMA.R_oeis_a023037_R1_H2_R1.H1 := by
  intro p hp hle d _ hd2
  have := hp.two_le
  suffices ∃ n ∈ [0, 1, 2], bell (n + d) % p ≠ bell n % p from this.imp fun _ => (·.2)
  interval_cases p <;> simp [aSeq, Finset.sum_range_succ] at hd2 <;> interval_cases d <;>
    simp [bell, Fin.sum_univ_castSucc, Nat.choose]
