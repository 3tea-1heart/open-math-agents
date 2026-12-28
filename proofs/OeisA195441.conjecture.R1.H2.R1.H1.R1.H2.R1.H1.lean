import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Source: https://oeis.org/A195441
-- Credit: @PythonProgrammer77

-- Include 91 and 121: even primality of q is unnecessary here.
private theorem digitWitness (q : ℕ) (hu : q ≤ 300) (hl : 61 < q) (hr : q % 30 = 1) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum := by
  have h : q = 91 ∨ q = 121 ∨ q = 151 ∨ q = 181 ∨ q = 211 ∨ q = 241 ∨ q = 271 := by
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨13, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨17, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro q p j hu _ hl hr _ _ _
  exact digitWitness q hu hl hr
