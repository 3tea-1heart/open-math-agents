import OMAReductions.R_oeis_a230668_R1_H2_R1_H1_R1

-- Step oeis-a230668.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a230668.R1.H2.R1.H1.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ∀ m : ℕ, 17 ≤ m → m ≤ 317 → m % 20 = 5 → Good m → ¬ ∀ i : ℕ, i < 5 → Good (m + 2 * i)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a230668_R1_H2_R1_H1_R1.H1 := by
  (try unfold OMA.R_oeis_a230668_R1_H2_R1_H1_R1.H1)
  first
    | (decide +kernel; done)
    | ((try simp only [OMA.R_oeis_a230668_R1_H2_R1_H1_R1.H1]); decide +kernel; done)
    | (delta OMA.R_oeis_a230668_R1_H2_R1_H1_R1.H1; decide +kernel; done)
