import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1

-- Credit: @ordinarybob
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H1.R1.H2.R1.lean
-- Credit: @kumagi (H2_holds nonparallelism lemma for shifted factor changes)

/-!
# Nonparallelism for Shifted Changes in Narrow Semiprime Chains (Erdős Problem 409)

We prove `OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1.H2`:
for consecutive edges `(a, b) → (x, y) → (c, d)` with `a * b < x * y`, all products
congruent to `23 (mod 24)`, and shifted product equations `x * y + 1 = (a + 1) * (b + 1)`
and `c * d + 1 = (x + 1) * (y + 1)`, the determinant
`(x - a - 1) * (d - y - 1) - (y - b - 1) * (c - x - 1)` is nonzero,
by applying `OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1.H2_holds`.
-/

theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1.H2 :=
  OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1_H2_R1.H2_holds
