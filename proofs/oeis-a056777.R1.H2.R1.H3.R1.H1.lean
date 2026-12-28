import OMAReductions.R_oeis_a056777_R1_H2_R1_H3_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A056777 (J. McCranie's conjecture and the
-- computational verification reported by H. Roy Choudhury, June 2026).

open ArithmeticFunction

/- The two simultaneous failures of squarefreeness among odd starting
values in this interval. The kernel checks the finite classification. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma odd_pair_classification (n : ℕ) (hn : n ≤ 301) (ho : Odd n)
    (h : ¬ Squarefree n) (h' : ¬ Squarefree (n + 12)) :
    n = 63 ∨ n = 135 := by
  have hfin : ∀ i : Fin 151, ¬ Squarefree (2 * i.val + 1) →
      ¬ Squarefree (2 * i.val + 13) → i.val = 31 ∨ i.val = 67 := by
    decide +kernel
  obtain ⟨k, rfl⟩ := ho
  have hi : k = 31 ∨ k = 67 := hfin ⟨k, by omega⟩ h h'
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a056777_R1_H2_R1_H3_R1.H1 := by
  intro n _ hn ho h h' _ _ _ hlen _ _ hsum
  rcases odd_pair_classification n hn ho h h' with rfl | rfl
  · -- 63 and 75 each have just three prime factors counted with multiplicity.
    exact (by decide +kernel : ¬ (4 ≤ (63 : ℕ).primeFactorsList.length ∨
      4 ≤ (63 + 12 : ℕ).primeFactorsList.length)) hlen
  · -- The divisor sum drops from 240 to 228 instead of increasing by 12.
    rw [sigma_one_apply, sigma_one_apply] at hsum
    exact (by decide +kernel :
      (∑ d ∈ (135 + 12 : ℕ).divisors, d) ≠ (∑ d ∈ (135 : ℕ).divisors, d) + 12) hsum
