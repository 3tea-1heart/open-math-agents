import OMAReductions.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof of wpc-evasiveness-conjecture.R1.H2.R1.H1.R1.H2.R1.H1

There is no Fermat prime in `(300, 600]`: if `300 < q <= 600` and
`q - 1 = 2^a`, then `a = 9` and `q = 513 = 3 * 171`, contradicting
`Nat.Prime q`.
-/

namespace OMA.P_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H2_R1_H1

theorem main : OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro q _ hlo hhi hq _ _ _ ⟨a, ha⟩
  exfalso
  have ha_lo : 9 ≤ a := by
    by_contra h
    have hle : a ≤ 8 := by omega
    have hp : 2 ^ a ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hle
    norm_num at hp
    omega
  have ha_hi : a ≤ 9 := by
    by_contra h
    have hge : 10 ≤ a := by omega
    have hp : 2 ^ 10 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hge
    norm_num at hp
    omega
  have ha9 : a = 9 := by omega
  subst ha9
  have hq513 : q = 513 := by norm_num at ha; omega
  subst hq513
  have hdvd : 3 ∣ 513 := by omega
  rcases hq.eq_one_or_self_of_dvd 3 hdvd with h1 | h2 <;> omega

end OMA.P_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.P_wpc_evasiveness_conjecture_R1_H2_R1_H1_R1_H2_R1_H1.main
