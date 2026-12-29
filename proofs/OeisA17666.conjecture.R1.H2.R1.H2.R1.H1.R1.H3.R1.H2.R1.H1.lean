import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Credit: @op200

namespace OMA

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/proofs/Erdos292.erdos_292.variants.martin.lean#L1155-L1162 (via LTS Wiki)
lemma two_pow_primeFactors_card_le {n : ℕ} (hn : 0 < n) : 2 ^ n.primeFactors.card ≤ n := by
  have h1 : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have h2 : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod (fun _ _ => by omega) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact h3.trans h2

end OMA

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro m k hlo hhi _ _ _ hcard
  -- Even the product of the distinct prime factors exceeds the cutoff.
  have hmin : 2 ^ 54 ≤ m :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hcard).trans
      (OMA.two_pow_primeFactors_card_le (by omega : 0 < m))
  exact absurd (hmin.trans hhi) (by decide)
