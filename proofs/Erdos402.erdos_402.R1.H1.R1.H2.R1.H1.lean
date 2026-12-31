import OMAReductions.R_Erdos402_erdos_402_R1_H1_R1_H2_R1
import Mathlib.Tactic

-- Step Erdos402.erdos_402.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.R1.H1.R1.H2.R1
-- Credit: @DavetheSlayer

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H1_R1_H2_R1.H1 := by
  intro B h1B h0B _ _ _ _ _ _
  have hne : B.Nonempty := ⟨1, h1B⟩
  let x : ℕ := B.max' hne
  have hxB : x ∈ B := Finset.max'_mem B hne
  refine ⟨x, hxB, 1, h1B, ?_⟩
  rw [Nat.gcd_one_right, one_mul]
  have hsub : B ⊆ Finset.Icc 1 x := by
    intro z hz
    rw [Finset.mem_Icc]
    refine ⟨?_, Finset.le_max' B z hz⟩
    by_contra hlt
    have hz0 : z = 0 := by omega
    exact h0B (hz0 ▸ hz)
  calc B.card ≤ (Finset.Icc 1 x).card := Finset.card_le_card hsub
    _ = x := by simp
