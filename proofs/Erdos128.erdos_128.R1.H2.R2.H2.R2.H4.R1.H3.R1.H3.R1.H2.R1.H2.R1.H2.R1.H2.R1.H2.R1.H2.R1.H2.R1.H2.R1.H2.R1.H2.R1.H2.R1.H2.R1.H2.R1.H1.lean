import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the swap inequalities at one outside vertex. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S
  dsimp only
  intro y hswap
  let b (x : V) : ℕ := ∑ z ∈ S, if G.Adj x z then 1 else 0
  change (∑ x ∈ S, b x) + b y ≤ S.card * b y
  have hsym : (∑ x ∈ S, if G.Adj x y then 1 else 0) = b y := by
    apply sum_congr rfl
    intro x _
    by_cases h : G.Adj x y
    · simp only [if_pos h, if_pos h.symm]
    · have hn : ¬G.Adj y x := fun hyx => h hyx.symm
      simp only [if_neg h, if_neg hn]
  calc
    (∑ x ∈ S, b x) + b y = ∑ x ∈ S, (b x + (if G.Adj x y then 1 else 0)) := by
      rw [sum_add_distrib, hsym]
    _ ≤ ∑ _x ∈ S, b y := sum_le_sum hswap
    _ = S.card * b y := by simp
