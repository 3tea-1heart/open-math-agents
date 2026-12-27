import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H1_R1
open List
open Finset

private def check (i : ℕ) : Bool :=
  decide ((i+1).primeFactors.card ≠ 2 ∨
    ¬ (64 * ∏ r ∈ (i+1).primeFactors, r) ∣ i * ((i+1) * ∏ r ∈ (i+1).primeFactors, (r-1)) ∨
    i = 32 ∨ (i^2+1).primeFactors.card < 3 ∨ (i^2+1).primeFactorsList.Nodup)

theorem ckm1 (ν1 : _) (h : (List.range 43).all (fun j => check (ν1 + j)) = true := by
    decide +kernel) :
    (List.range 43).all (fun j => check (ν1 + j)) = true := h

set_option maxHeartbeats 900000 in
section
set_option maxRecDepth 3000 in
section
private def run0 := ckm1 0

private def run1 := ckm1 43

private def run2 := ckm1 86

private def run3 := ckm1 129

private def run4 := ckm1 172

private def run5 := ckm1 215

private def run6 := ckm1 258
end
end

private theorem screen (k : ℕ) (hk : k ≤ 300) : check k = true := by
  let i := k / 43
  have hi : i < 7 := by omega
  have hj : k % 43 ∈ List.range 43 := List.mem_range.2 (Nat.mod_lt _ (by decide))
  have e : 43 * i + k % 43 = k := by omega
  rw [← e]
  interval_cases i
  exacts [all_eq_true.mp run0 _ hj, all_eq_true.mp run1 _ hj, all_eq_true.mp run2 _ hj, all_eq_true.mp run3 _ hj, all_eq_true.mp run4 _ hj, all_eq_true.mp run5 _ hj, all_eq_true.mp run6 _ hj]

private theorem exceptional : (32^2+1 : ℕ).totient ≠ 32 * (32+1 : ℕ).totient := by
  rw [show (32^2+1 : ℕ) = 25*41 by decide, Nat.totient_mul (by decide)]
  decide +kernel

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H1_R1.H1 := by
  intro k p hk _ _ he _ hcard hp _ hd _ _ hqr _ _ h64
  obtain ⟨q, r, _, _, hne, hset, _⟩ := hqr
  have hc : (k+1).primeFactors.card = 2 := by
    rw [hset, card_pair hne.symm]
  have dvd : (64 * ∏ r ∈ (k+1).primeFactors, r) ∣ k * ((k+1) * ∏ r ∈ (k+1).primeFactors, (r-1)) := by
    rw [← Nat.totient_mul_prod_primeFactors, ← mul_assoc]
    exact mul_dvd_mul_right h64 _
  have h := screen k hk
  simp only [check, decide_eq_true_eq] at h
  rcases h with h | h | h | h | h
  · exact (h hc).elim
  · exact (h dvd).elim
  · rw [h] at he
    exact (exceptional he).elim
  · exact (Nat.not_lt_of_ge hcard h).elim
  · have hs : Squarefree (k^2+1) :=
      (Nat.squarefree_iff_nodup_primeFactorsList (by positivity)).2 h
    exact (Nat.squarefree_iff_prime_squarefree.1 hs p hp (by rwa [← pow_two])).elim
