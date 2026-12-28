import OMAReductions.R_oeis_a071558_R1_H2_R1
import Mathlib

-- Reduction oeis-a071558.R1.H2.R1.H2.R1
-- Credit: @TheBeems
-- Remove a lone factor 2 or 3 from n and transfer it out of the
-- smaller witness, keeping the same two endpoints. For the remaining
-- moduli, sieve to the cube root and exclude balanced semiprimes.
-- rough_factors reused from our OeisA229969.conjecture_3a.R3 (#342485).

namespace OMA.R_oeis_a071558_R1_H2_R1_H2_R1

private lemma rough_factors (w : ℕ) (hw : 1 < w) (hc : ¬ w.Prime) (hr : w < w.minFac ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p ^ 2 ∧ w = p * q := by
  let p := w.minFac
  let q := w / p
  have hp : p.Prime := Nat.minFac_prime (n := w) (by omega)
  have hpq : p ≤ q := Nat.minFac_le_div (n := w) (by omega) hc
  have hw_eq : w = p * q := (Nat.mul_div_cancel' (Nat.minFac_dvd w)).symm
  have hw_lt : w < p * p ^ 2 := calc
    w < p ^ 3 := hr
    _ = p * p ^ 2 := by ring
  have hq_lt : q < p ^ 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left p h
    rw [← hw_eq] at hmul
    exact (not_le_of_gt hw_lt) hmul
  have hq : q.Prime := by
    by_contra hqc
    have hp_two : 2 ≤ p := hp.two_le
    have hq_pos : 0 < q := by omega
    have hq_min_prime : q.minFac.Prime := Nat.minFac_prime (n := q) (by omega)
    have hdq : q ∣ w := ⟨p, hw_eq.trans (Nat.mul_comm p q)⟩
    have hdm : q.minFac ∣ w := (Nat.minFac_dvd q).trans hdq
    have hpm : p ≤ q.minFac := Nat.minFac_le_of_dvd hq_min_prime.two_le hdm
    have hsq : p ^ 2 ≤ q.minFac ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hpm hpm
    exact (not_le_of_gt hq_lt) (hsq.trans (Nat.minFac_sq_le_self hq_pos hqc))
  exact ⟨p, q, hp, hq, hpq, hq_lt, hw_eq⟩

private theorem endpoint (w : ℕ) (hw : 1 < w)
    (ok : w < w.minFac ^ 3 ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < p^2 → w ≠ p*q) :
    w.Prime := by
  by_contra h
  obtain ⟨p,q,hp,hq,le,lt,e⟩ := rough_factors w hw h ok.1
  exact ok.2 p q hp hq le lt e

def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 60000 →
    ∃ k : ℕ, 1 ≤ k ∧ 6 ∣ n*k ∧ Nat.Prime (n*k-1) ∧ Nat.Prime (n*k+1) ∧
      (k : ℝ) < Real.sqrt n * Real.log n

def H2 : Prop :=
  ∀ n : ℕ, 60000 < n →
    (∀ d : ℕ, (d = 2 ∨ d = 3) → d ∣ n → d*d ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ 6 ∣ n*k ∧ (k : ℝ) < Real.sqrt n * Real.log n ∧
      ∀ w ∈ ({n*k-1, n*k+1} : Finset ℕ), w < w.minFac ^ 3 ∧
        ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < p^2 → w ≠ p*q

theorem main : H1 → H2 → OMA.R_oeis_a071558_R1_H2_R1.H2 := by
  intro finite rough
  have all (n : ℕ) (hn : 20000 < n) :
      ∃ k : ℕ, 1 ≤ k ∧ 6 ∣ n*k ∧ Nat.Prime (n*k-1) ∧ Nat.Prime (n*k+1) ∧
        (k : ℝ) < Real.sqrt n * Real.log n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n ≤ 60000
      · exact finite n hn small
      by_cases norm : ∀ d : ℕ, (d = 2 ∨ d = 3) → d ∣ n → d*d ∣ n
      · obtain ⟨k, hk, six, bound, sieve⟩ := rough n (by omega) norm
        have large := Nat.le_mul_of_pos_right n (show 0 < k by omega)
        exact ⟨k, hk, six, endpoint (n*k-1) (by omega) (sieve (n*k-1) (by simp)),
          endpoint (n*k+1) (by omega) (sieve (n*k+1) (by simp)), bound⟩
      push_neg at norm
      obtain ⟨d, hd, divides, once⟩ := norm
      obtain ⟨m, em⟩ := divides
      have low : 20000 < m := by rcases hd with rfl | rfl <;> omega
      have lt : m < n := by rcases hd with rfl | rfl <;> omega
      have prime : d.Prime := by rcases hd with rfl | rfl <;> decide
      have dm : ¬ d ∣ m := by
        intro h
        apply once
        rw [em]
        exact Nat.mul_dvd_mul_left _ h
      obtain ⟨k, hk, six, p, q, bound⟩ := ih m lt low
      have ds : d ∣ 6 := by rcases hd with rfl | rfl <;> decide
      obtain ⟨j, ej⟩ := (prime.dvd_mul.mp (ds.trans six)).resolve_left dm
      have pos : 1 ≤ j := by rcases hd with rfl | rfl <;> omega
      have same : n*j = m*k := by rw [em, ej]; ring
      refine ⟨j, pos, ?_, ?_, ?_, ?_⟩
      · rwa [same]
      · rwa [same]
      · rwa [same]
      have ml : (m : ℝ) ≤ n := by exact_mod_cast lt.le
      have jm : j ≤ k := by rcases hd with rfl | rfl <;> omega
      exact lt_of_le_of_lt (by exact_mod_cast jm : (j : ℝ) ≤ k)
        (bound.trans_le (mul_le_mul (Real.sqrt_le_sqrt ml)
          (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) ml)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))) (Real.sqrt_nonneg _)))
  intro n hn
  obtain ⟨k, hk, _, p, q, bound⟩ := all n hn
  exact ⟨k, hk, p, q, bound⟩

end OMA.R_oeis_a071558_R1_H2_R1_H2_R1
