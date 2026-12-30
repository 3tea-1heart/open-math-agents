import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool), 3 < p.natDegree → p.natDegree = 1 →     ComplexityTheory.IsPolyTime R →     ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),       ComplexityTheory.IsPolyTime G ∧       ∀ x : List Bool,         0 < q.eval x.length ∧         (∀ i < q.eval x.length,           (G (List.replicate x.length false, i)).length = p.eval x.length) ∧         |(((Finset.range (q.eval x.length)).filter             fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /             ((q.eval x.length : ℕ) : ℚ) -          ((Finset.univ.filter             fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /             (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2
  intro p R h3 h1
  omega

