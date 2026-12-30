import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1

-- Step Grimm.grimm_conjecture.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture.R2.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 8 ≤ n → 4*n ≤ k^2 →     (∀ i : Fin k, (n + i.val).Composite) →     ∀ T : Finset (Fin k), T.card = 3 →       (T.biUnion (fun i => (n + i.val).primeFactors)).card ≠ 2

private lemma no_prime_in_range {n k : ℕ} (hcomp : ∀ i : Fin k, (n + i.val).Composite)
    (p : ℕ) (hp : p.Prime) (hlo : n ≤ p) (hhi : p < n + k) : False := by
  let j : Fin k := ⟨p - n, by omega⟩
  have he : n + j.val = p := by change n + (p - n) = p; omega
  exact (hcomp j).2 (he ▸ hp)

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n k hlo hhi _ h4n hcomp
  have hk : 35 ≤ k := by nlinarith
  exfalso
  by_cases h1 : n ≤ 331
  · exact no_prime_in_range hcomp 331 (by norm_num) (by omega) (by omega)
  by_cases h2 : n ≤ 359
  · exact no_prime_in_range hcomp 359 (by norm_num) (by omega) (by omega)
  by_cases h3 : n ≤ 389
  · exact no_prime_in_range hcomp 389 (by norm_num) (by omega) (by omega)
  by_cases h4 : n ≤ 421
  · exact no_prime_in_range hcomp 421 (by norm_num) (by omega) (by omega)
  by_cases h5 : n ≤ 449
  · exact no_prime_in_range hcomp 449 (by norm_num) (by omega) (by omega)
  by_cases h6 : n ≤ 479
  · exact no_prime_in_range hcomp 479 (by norm_num) (by omega) (by omega)
  by_cases h7 : n ≤ 509
  · exact no_prime_in_range hcomp 509 (by norm_num) (by omega) (by omega)
  by_cases h8 : n ≤ 541
  · exact no_prime_in_range hcomp 541 (by norm_num) (by omega) (by omega)
  by_cases h9 : n ≤ 571
  · exact no_prime_in_range hcomp 571 (by norm_num) (by omega) (by omega)
  exact no_prime_in_range hcomp 601 (by norm_num) (by omega) (by omega)

