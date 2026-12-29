import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1

-- Source: https://oeis.org/A195441
-- Credit: @PythonProgrammer77

-- Seven bases cover the full interval, including every residue modulo 30.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem cover :
    ∀ q ∈ List.range 301, 61 < q →
      ∃ p ∈ ([5,7,3,17,11,13,23] : List ℕ),
        p.Prime ∧ ¬ p ∣ q - 1 ∧ p ≤ (p.digits (q - 2)).sum := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro q r i j hu _ hl _ _ _ _ _
  obtain ⟨p, _, hp⟩ := cover q (List.mem_range.mpr (by omega)) hl
  exact ⟨p, hp⟩
