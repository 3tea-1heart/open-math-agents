import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1_H2_R1

-- Step minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H3.R1.H2.R1
-- Weak duality for the 3-copy + PPT certificate at n = 34 (35 Dicke levels), the twin of the n = 33 step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/minimum-symmetric-qubit-code-three-errors.R1.H2.R1.H2.R1.H2.R1.H2.lean
-- (the n = 33 proof, pull request 379590 by @chrisneeley; the lemma below is copied from it, the main proof adapted to 35 levels)
-- Credit: @djinyus (this n = 34 adaptation)

private lemma psd_re_nonneg_of_three_copy {n : ℕ}
    (M : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n → ℂ)
    (hM : ∀ x : Fin n × Fin n × Fin n → ℂ, 0 ≤ (∑ i, ∑ j, star (x i) * M i j * x j).re)
    (v w : Fin 2 → Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, (M i j * ((∑ c, v c j.1 * star (v c i.1)) * (∑ c, v c j.2.1 * star (v c i.2.1)) *
      ∑ c, w c j.2.2 * star (w c i.2.2))).re := by
  refine (Fintype.sum_nonneg fun c : Fin 2 × Fin 2 × Fin 2 =>
    hM fun k => v c.1 k.1 * v c.2.1 k.2.1 * w c.2.2 k.2.2).trans_eq ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Complex.re_sum, ← Finset.sum_add_distrib,
    ← Complex.add_re, star_mul']
  congr! 7
  ring

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨y0, S, Q, hy0, hS, hQ, hineq⟩ ⟨v, horth, hkl⟩
  have hbound := hineq v horth hkl
  have hS' := psd_re_nonneg_of_three_copy S hS v v
  have hQ' := psd_re_nonneg_of_three_copy Q hQ v (star v)
  simp only [Complex.add_re, Finset.sum_add_distrib, Fin.sum_univ_two, Pi.star_apply, star_star,
    mul_comm (v _ _)] at hbound hS' hQ'
  have h := (add_nonneg hS' hQ').trans hbound
  simp only [← Complex.re_sum, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_add_distrib, horth] at h
  norm_num at h
  linarith
