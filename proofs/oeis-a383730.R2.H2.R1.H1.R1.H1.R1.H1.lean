import OMAReductions.R_oeis_a383730_R2_H2_R1_H1_R1_H1_R1

-- Step oeis-a383730.R2.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a383730.R2.H2.R1.H1.R1.H1.R1
-- Credit: @Stewasev
-- H1 := ∀ m n : ℕ, n < m*(m+1)/2 → t (n+1) ≤ m

theorem OMA.solution : OMA.R_oeis_a383730_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro m n hn
  unfold OMA.S_oeis_a383730.t
  set g := Nat.findGreatest (fun k => k * (k + 1) / 2 < n + 1) (n + 1) with hg
  have h1 : g * (g + 1) / 2 < n + 1 :=
    Nat.findGreatest_spec (P := fun k => k * (k + 1) / 2 < n + 1) (m := 0) (Nat.zero_le _) (by simp)
  have hle : g ≤ n + 1 := Nat.findGreatest_le _
  have h2 : ¬ ((g + 1) * (g + 1 + 1) / 2 < n + 1) := by
    by_cases hgn : g + 1 ≤ n + 1
    · exact Nat.findGreatest_is_greatest (P := fun k => k * (k + 1) / 2 < n + 1) (n := n + 1) (k := g + 1) (by rw [← hg]; omega) hgn
    · exfalso
      have hgeq : g = n + 1 := by omega
      have : n + 1 ≤ g * (g + 1) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        rw [hgeq]; nlinarith
      omega
  have e : (g + 1) * (g + 1 + 1) / 2 = g * (g + 1) / 2 + (g + 1) := by
    rw [show (g + 1) * (g + 1 + 1) = g * (g + 1) + (g + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
  have hgm : g + 1 ≤ m := by
    by_contra hc
    have hmg : m ≤ g := by omega
    have : m * (m + 1) / 2 ≤ g * (g + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hmg (by omega))
    omega
  omega

