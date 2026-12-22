import OMAReductions.R_mo_252570_R1

open scoped PowerSeries
open OMA.S_mo_252570

theorem OMA.solution : OMA.R_mo_252570_R1.H1 := by
  have hc0 : PowerSeries.coeff 0 cubeSeries = 1 := by
    unfold cubeSeries
    rw [PowerSeries.coeff_mk, if_pos ⟨0, by norm_num⟩]
  have hc1 : PowerSeries.coeff 1 cubeSeries = 1 := by
    unfold cubeSeries
    rw [PowerSeries.coeff_mk, if_pos ⟨1, by norm_num⟩]
  have hc2 : PowerSeries.coeff 2 cubeSeries = 0 := by
    unfold cubeSeries
    rw [PowerSeries.coeff_mk, if_neg]
    rintro ⟨n, hn⟩
    by_cases hle : n ≤ 1
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> omega
    · have h8 : 8 ≤ n ^ 3 := by
        have h2 : 2 ≤ n := by omega
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ n ^ 3 := Nat.pow_le_pow_left h2 3
      omega
  refine ⟨hc0, hc1, hc2, fun r P hdeg0 hP hev => hP ?_⟩
  have hC : P = MvPolynomial.C (MvPolynomial.coeff 0 P) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  rw [hC, MvPolynomial.eval₂_C] at hev
  have hcoeff0 : MvPolynomial.coeff 0 P = 0 := by
    simpa using congrArg (fun f : ℂ⟦X⟧ => PowerSeries.coeff 0 f) hev
  rw [hC, hcoeff0, map_zero]
