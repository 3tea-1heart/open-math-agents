import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2_H3_R1

/-!
The small-exponent range is empty already from the size bounds:
for k ≤ 300 the linear bound gives m ≤ 451, whereas the lower
bound on m exceeds 1000. Use monotonicity to avoid expanding the power.
-/

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2_H3_R1.H1 := by
  intro k m _ hk _ hm _ hsize
  have upper : m ≤ 451 := by
    clear hm
    omega
  have lower : 10 ^ 3 < m :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by decide)) hm
  exact False.elim ((not_lt_of_ge (upper.trans (by decide : 451 ≤ 10 ^ 3))) lower)
