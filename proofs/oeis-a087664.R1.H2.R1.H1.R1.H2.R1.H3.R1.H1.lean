import OMAReductions.R_oeis_a087664_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Every member of this residue list forces the starting value to be
at least 256581679. This excludes the endpoint before iteration. -/

private theorem residue_bound {n m : ℕ} {rs : List ℕ} (h : n % m ∈ rs)
    (check : rs.all (fun r => decide (256581679 ≤ r)) = true) :
    256581679 ≤ n := by
  have lo : 256581679 ≤ n % m :=
    of_decide_eq_true ((List.all_eq_true.mp check) _ h)
  exact lo.trans (Nat.mod_le _ _)

theorem OMA.solution : OMA.R_oeis_a087664_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n _ hm he
  have lo := residue_bound hm (by decide +kernel)
  omega
