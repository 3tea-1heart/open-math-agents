import OMAReductions.R_mo_177743_R1_H1_R1


theorem OMA.solution : OMA.R_mo_177743_R1_H1_R1.H1 := by
  refine ⟨fun S hno => ?_, fun S x y hsmall s hs => ?_⟩
  · by_contra hlt
    exact hno (OMA.MultipointGCD.conic_through_five S (by omega))
  · have hlt := hsmall s hs
    have hpos : 0 < Int.gcd (x - s.1) (y - s.2) := by
      by_contra h0
      have hz : Int.gcd (x - s.1) (y - s.2) = 0 := by omega
      obtain ⟨hx0, hy0⟩ := Int.gcd_eq_zero_iff.mp hz
      rw [hx0, hy0] at hlt
      simp at hlt
    have hsq : 1 ≤ (Int.gcd (x - s.1) (y - s.2)) ^ 2 := by nlinarith
    exact ⟨hpos, by omega⟩
