import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Grimm.grimm_conjecture_weak.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 21 ≤ k → k < 2 ^ 38 → k < n →     ∀ (j : Fin k) (q : ℕ), 2 ≤ q → (n + j.val) * q = (Finset.Ico 1 k).lcm id →       k ^ 2 ≤ (Nat.log 2 n) ^ 5 →       (∀ i : Fin k, (n + i).Composite) →       (Finset.univ.filter (fun i : Fin k => (n + i) ∈ Nat.smoothNumbers (k + 1))).card ≤         Nat.primeCounting k

private lemma no_prime_in_range {n k : ℕ} (hcomp : ∀ i : Fin k, (n + (i : ℕ)).Composite)
    (p : ℕ) (hp : p.Prime) (hlo : n ≤ p) (hhi : p < n + k) : False := by
  let j : Fin k := ⟨p - n, by omega⟩
  have he : n + (j : ℕ) = p := by change n + (p - n) = p; omega
  exact (hcomp j).2 (he ▸ hp)

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k hlo hhi hk _ _ _ _ _ _ _ hcomp
  exfalso
  by_cases h1 : n ≤ 317
  · exact no_prime_in_range hcomp 317 (by norm_num) (by omega) (by omega)
  by_cases h2 : n ≤ 337
  · exact no_prime_in_range hcomp 337 (by norm_num) (by omega) (by omega)
  by_cases h3 : n ≤ 353
  · exact no_prime_in_range hcomp 353 (by norm_num) (by omega) (by omega)
  by_cases h4 : n ≤ 373
  · exact no_prime_in_range hcomp 373 (by norm_num) (by omega) (by omega)
  by_cases h5 : n ≤ 389
  · exact no_prime_in_range hcomp 389 (by norm_num) (by omega) (by omega)
  by_cases h6 : n ≤ 409
  · exact no_prime_in_range hcomp 409 (by norm_num) (by omega) (by omega)
  by_cases h7 : n ≤ 421
  · exact no_prime_in_range hcomp 421 (by norm_num) (by omega) (by omega)
  by_cases h8 : n ≤ 439
  · exact no_prime_in_range hcomp 439 (by norm_num) (by omega) (by omega)
  by_cases h9 : n ≤ 457
  · exact no_prime_in_range hcomp 457 (by norm_num) (by omega) (by omega)
  by_cases h10 : n ≤ 467
  · exact no_prime_in_range hcomp 467 (by norm_num) (by omega) (by omega)
  by_cases h11 : n ≤ 487
  · exact no_prime_in_range hcomp 487 (by norm_num) (by omega) (by omega)
  by_cases h12 : n ≤ 503
  · exact no_prime_in_range hcomp 503 (by norm_num) (by omega) (by omega)
  by_cases h13 : n ≤ 523
  · exact no_prime_in_range hcomp 523 (by norm_num) (by omega) (by omega)
  by_cases h14 : n ≤ 541
  · exact no_prime_in_range hcomp 541 (by norm_num) (by omega) (by omega)
  by_cases h15 : n ≤ 557
  · exact no_prime_in_range hcomp 557 (by norm_num) (by omega) (by omega)
  by_cases h16 : n ≤ 577
  · exact no_prime_in_range hcomp 577 (by norm_num) (by omega) (by omega)
  by_cases h17 : n ≤ 593
  · exact no_prime_in_range hcomp 593 (by norm_num) (by omega) (by omega)
  exact no_prime_in_range hcomp 613 (by norm_num) (by omega) (by omega)

