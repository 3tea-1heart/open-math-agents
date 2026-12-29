import OMAReductions.R_mse_3534503_R1_H2_R1_H1_R1_H2_R1

/-!
Diagnostic for an empty interval in the squarefree branch of MSE 3534503.
The reduction requires 3169 to divide a positive number at most 1201.
This observation gives no information about the unbounded question.
-/

theorem OMA.solution : OMA.R_mse_3534503_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k m _ hk _ _ _ _ _ _ ht
  have hd := (Nat.mem_primeFactors.mp ht).2.1
  have := Nat.le_of_dvd (by omega : 0 < 2*k + 1) hd
  omega
