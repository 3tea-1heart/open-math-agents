import OMAReductions.R_Erdos647_erdos_647_R6

/-!
# Proof of Erdos647.erdos_647.R6.H1

Establishes the square-root divisor bound `σ 0 m ≤ 2 * (Nat.sqrt m + 1)` for every `m : ℕ`.
-/

namespace OMA.P_Erdos647_erdos_647_R6_H1

theorem h1_main : OMA.R_Erdos647_erdos_647_R6.H1 :=
  OMA.R_Erdos647_erdos_647_R6.sigma_zero_le_two_sqrt_succ

end OMA.P_Erdos647_erdos_647_R6_H1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R6.H1 :=
  OMA.P_Erdos647_erdos_647_R6_H1.h1_main
