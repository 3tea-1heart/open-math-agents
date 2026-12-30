import OMAReductions.R_tag_system_11111_20_1_R1_H4_R1

theorem OMA.solution : OMA.R_tag_system_11111_20_1_R1_H4_R1.H1 := by
  intro t r h
  cases t with
  | zero =>
    have h1 : 2 ^ 23 ≤ 2 ^ (0 + (20 * r + 23)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← h] at h1
    norm_num at h1
  | succ s =>
    have e : s + 1 + (20 * r + 23) = (s + (20 * r + 23)) + 1 := by omega
    rw [e, pow_succ 2 s, pow_succ 2 (s + (20 * r + 23))] at h
    generalize 2 ^ (s + (20 * r + 23)) = b at h
    generalize 2 ^ s = a at h
    omega
