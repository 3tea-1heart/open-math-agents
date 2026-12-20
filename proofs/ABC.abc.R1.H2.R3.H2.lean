import OMAReductions.R_ABC_abc_R1_H2_R3

-- Reused by lts-wiki: OMA.R_ABC_abc_R1_H2_R3.H2 states the same proposition as OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2.H2,
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c808956a075f7791e1748f4bafeb57b167fd0934/proofs/ABC.abc.variants.lt_constant_mul.R1.H2.R2.H2.lean (via LTS Wiki)

-- Step ABC.abc.variants.lt_constant_mul.R1.H2.R2.H2: hypothesis H2 of reduction ABC.abc.variants.lt_constant_mul.R1.H2.R2
-- Credit: @granaria

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R3.H2 := by
  intro ε _ _
  refine ⟨0, fun X z Y _ _ hz _ _ _ heq ⟨r, s, t, hsum, _, hprod⟩ => ?_⟩
  have h1 : Even (Y ^ 2 + 27 * (z : ℤ) ^ 2) := by
    rw [heq]
    exact ⟨2 * X ^ 3, by ring⟩
  have h2 : Even (r + s + t) := by simp [hsum]
  have h3 : ¬Even (z : ℤ) := by simpa using hz
  have h4 : ¬Even (27 : ℤ) := by decide
  simp only [← hprod, Int.even_add, Int.even_mul, Int.even_pow' two_ne_zero, h3, h4, or_false,
    iff_false] at h1 h2
  tauto
