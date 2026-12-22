import OMAReductions.R_mo_434111_R1

open OMA.S_mo_434111

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 :=
  Nat.nth_prime_zero_eq_two

private lemma nth_prime_odd_ge_three {i : ℕ} (hi : 1 ≤ i) :
    3 ≤ Nat.nth Nat.Prime i ∧ (Nat.nth Nat.Prime i) % 2 = 1 := by
  have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
  have hinf : {p : ℕ | p.Prime}.Infinite :=
    Set.infinite_of_forall_exists_gt (fun n =>
      let ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1); ⟨p, hp2, by omega⟩)
  have hgt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime i :=
    Nat.nth_strictMono hinf (by omega)
  rw [nth_prime_zero] at hgt
  refine ⟨by omega, ?_⟩
  rcases hp.eq_two_or_odd with h2 | hodd
  · omega
  · exact hodd

private lemma odd_sum_even_ge_four : ∀ m : ℕ, 1 ≤ m → 4 ≤ s (2 * m + 1) ∧ (s (2 * m + 1)) % 2 = 0
  | 0, h => by omega
  | 1, _ => by
    unfold s
    rw [show (2 * 1 + 1 : ℕ) = 3 by rfl]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, nth_prime_zero]
    obtain ⟨h1a, h1b⟩ := nth_prime_odd_ge_three (i := 1) (by omega)
    obtain ⟨h2a, h2b⟩ := nth_prime_odd_ge_three (i := 2) (by omega)
    omega
  | m + 2, _ => by
    obtain ⟨iha, ihb⟩ := odd_sum_even_ge_four (m + 1) (by omega)
    have hstep : s (2 * (m + 2) + 1) =
        s (2 * (m + 1) + 1) + Nat.nth Nat.Prime (2 * m + 3) + Nat.nth Nat.Prime (2 * m + 4) := by
      unfold s
      have hrew : 2 * (m + 2) + 1 = (2 * (m + 1) + 1) + 1 + 1 := by omega
      rw [hrew, Finset.sum_range_succ, Finset.sum_range_succ]
      have ha : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have hb : 2 * (m + 1) + 1 + 1 = 2 * m + 4 := by omega
      rw [ha, hb]
    obtain ⟨h1a, h1b⟩ := nth_prime_odd_ge_three (i := 2 * m + 3) (by omega)
    obtain ⟨h2a, h2b⟩ := nth_prime_odd_ge_three (i := 2 * m + 4) (by omega)
    rw [hstep]
    omega

theorem OMA.solution : OMA.R_mo_434111_R1.H1 := by
  refine ⟨?_, ?_⟩
  · unfold s
    rw [Finset.sum_range_one, nth_prime_zero]
    norm_num
  · intro k hk3 hodd_k
    rcases hodd_k with ⟨m, rfl⟩
    obtain ⟨hge4, hmod2⟩ := odd_sum_even_ge_four m (by omega)
    intro hp
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · omega
