import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1

-- Source: https://oeis.org/A076495
-- Credit: @PythonProgrammer77

private theorem size276 (m b : ℕ) (hm : 0 < m) (hb : b ≤ m.minFac) :
    b ^ m.primeFactors.card ≤ m := by
  have lower (p : ℕ) (hp : p ∈ m.primeFactors) : b ≤ p :=
    hb.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.dvd_of_mem_primeFactors hp))
  exact (Finset.pow_card_le_prod m.primeFactors id b lower).trans
    (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro m hm ho _ hmin hc
  have hpos : 0 < m := by obtain ⟨a, ha⟩ := ho; omega
  have h : 11 ^ 7 ≤ m :=
    (Nat.pow_le_pow_right (by decide) hc).trans (size276 m 11 hpos hmin)
  omega
