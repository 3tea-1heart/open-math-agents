import OMAReductions.R_Erdos25_erdos_25_R1_H2_R1_H2_R1

-- Step Erdos25.erdos_25.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos25.erdos_25.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (d r : ℕ → ℕ), d 1 ≤ 1 → (∀ i, 0 < d i) → StrictMono d → (∀ i, r i < d i) →     ¬ Summable (fun i => (d i : ℝ)⁻¹) →     CauchySeq (fun n : ℕ =>       (∑ k ∈ (Iic n).filter (fun k => ∀ i, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log n)

-- The hypotheses are contradictory: 0 < d 0 < d 1 ≤ 1 is impossible in ℕ.
theorem OMA.solution : OMA.R_Erdos25_erdos_25_R1_H2_R1_H2_R1.H1 := by
  intro d r h1 hpos hmono
  have h01 : d 0 < d 1 := hmono Nat.zero_lt_one
  have h0 : 0 < d 0 := hpos 0
  exfalso
  omega
