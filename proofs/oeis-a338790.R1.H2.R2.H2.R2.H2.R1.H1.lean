import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1

-- Step oeis-a338790.R1.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a338790.R1.H2.R2.H2.R2.H2.R1
-- Credit: @huurou
-- Source: the kernel-checked bound follows proofs/oeis-a338790.R1.H2.R2.H2.R2.H3.R1.H1.lean
-- Credit: @Energetix39

/-
No n ≤ 300 has five distinct prime factors (the least such n is 2·3·5·7·11 = 2310),
so the hypotheses `n ≤ 300` and `5 ≤ n.primeFactors.card` are contradictory.
The bound on the number of prime factors is checked in the kernel for every n ≤ 300.
-/

set_option maxRecDepth 100000 in
theorem OMA.few_prime_factors : ∀ n ∈ Finset.range 301, n.primeFactors.card < 5 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro n _ hle _ h5
  have h := OMA.few_prime_factors n (Finset.mem_range.mpr (by omega))
  exact absurd h5 (by omega)
