import OMAReductions.R_mo_303141_R1_H1_R1


private lemma six_full_ge_64 (n : ℕ) (hn : 1 < n)
    (hf : ∀ p ∈ n.primeFactors, 6 ≤ n.factorization p) : 64 ≤ n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
  have h6 : 6 ≤ n.factorization p := hf p hmem
  have hp6 : p ^ 6 ∣ n := (hp.pow_dvd_iff_le_factorization (by omega)).mpr h6
  have hle : p ^ 6 ≤ n := Nat.le_of_dvd (by omega) hp6
  have h64 : 64 ≤ p ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ p ^ 6 := Nat.pow_le_pow_left hp.two_le 6
  omega

theorem OMA.solution : OMA.R_mo_303141_R1_H1_R1.H1 := by
  refine ⟨six_full_ge_64, fun A B C hA hB hSum hg hfA hfB hfC => ?_⟩
  obtain ⟨hAB, hAC, hBC⟩ := OMA.R_mo_303141_R1.pairwise_coprime hSum hg
  refine ⟨hAB, hAC, hBC, ?_⟩
  by_cases hA1 : A = 1
  · subst hA1
    by_cases hB1 : B = 1
    · subst hB1
      have hC64 := six_full_ge_64 C (by omega) hfC
      omega
    · have hB64 := six_full_ge_64 B (by omega) hfB
      omega
  · have hA64 := six_full_ge_64 A (by omega) hfA
    omega
