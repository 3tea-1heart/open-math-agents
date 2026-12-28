import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H1_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A056777 and the formal reduction by @walterreade.

-- The bound is sharp since 315 = 3^2 * 5 * 7. This rules out the
-- entire small branch irrespective of the factorization of n + 12.
set_option maxRecDepth 4096 in
private theorem odd_repeated_lower_bound {n : ℕ} (ho : Odd n)
    (hc : 3 ≤ n.primeFactors.card) (hs : ¬ Squarefree n) : 315 ≤ n := by
  have below : ∀ i : Fin 157, 3 ≤ (2*i.val+1).primeFactors.card →
      Squarefree (2*i.val+1) := by
    decide +kernel
  obtain ⟨i, rfl⟩ := ho
  by_contra! h
  exact hs (below ⟨i, by omega⟩ hc)

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro n p q b hn ho _ hc hs
  exact ((by decide : ¬ 315 ≤ 300) ((odd_repeated_lower_bound ho hc hs).trans hn)).elim
