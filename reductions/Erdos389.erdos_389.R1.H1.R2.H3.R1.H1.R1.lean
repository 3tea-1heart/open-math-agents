import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2_H3_R1
import Mathlib

/-!
For a prime power q the two binomial coefficients have different
carry indicators only at opposite ends of the residue interval.
A loss occurs when twice the residue of N is below the residue of r.
A gain occurs when it exceeds that threshold by at least q.

For primes larger than r the threshold is constant. The loss events
then concern only divisors of the short block N, N-1, ..., N-⌊(r-1)/2⌋.
Split the search into a positive upper density estimate for these
large primes and a zero density exceptional set for the fixed bases.
-/

namespace OMA.R_Erdos389_erdos_389_R1_H1_R2_H3_R1_H1_R1

open Finset

/-- For the large bases there are arbitrarily large windows with a
positive proportion of simultaneous successes. -/
def H1 : Prop := by
  classical
  exact ∀ r : ℕ, 9 ≤ r → ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧
    X ≤ C * ((Icc (r + 1) X).filter fun N =>
      ∀ p : ℕ, p.Prime → r < p →
        let J := Ico 1 (Nat.log p (2 * N) + 1)
        (J.filter fun i => 2 * (N % p ^ i) < r).card ≤
          (J.filter fun i => p ^ i + r ≤ 2 * (N % p ^ i)).card).card

/-- In finitely many fixed bases the union of the exceptional sets has
density zero. The threshold at each digit is the residue of r. -/
def H2 : Prop := by
  classical
  exact ∀ r : ℕ, 9 ≤ r → ∀ C : ℕ, 0 < C → ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    C * ((Icc (r + 1) X).filter fun N =>
      ∃ p : ℕ, p.Prime ∧ p ≤ r ∧
        let J := Ico 1 (Nat.log p (2 * N) + 1)
        (J.filter fun i => p ^ i + r % p ^ i ≤ 2 * (N % p ^ i)).card <
          (J.filter fun i => 2 * (N % p ^ i) < r % p ^ i).card).card < X

lemma residue_sum {x y q : ℕ} (hq : 0 < q) :
    x % q + y % q = (x + y) % q + (if q ≤ x % q + y % q then q else 0) := by
  have h := Nat.mod_add_mod_lt x y hq
  rw [Nat.add_mod x y q]
  split
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ x % q + y % q),
        Nat.mod_eq_of_lt (by omega : x % q + y % q - q < q)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x % q + y % q < q)]
    omega

private lemma local_balance {r N q : ℕ} (hr : r ≤ 2 * N) (hq : 0 < q) :
    (if q ≤ r % q + (2 * N - r) % q then 1 else 0 : ℕ) +
    (if q + r % q ≤ 2 * (N % q) then 1 else 0) =
    (if q ≤ N % q + N % q then 1 else 0) +
    (if 2 * (N % q) < r % q then 1 else 0) := by
  have h := residue_sum (x := r) (y := 2 * N - r) hq
  rw [Nat.add_sub_of_le hr] at h
  have k := residue_sum (x := N) (y := N) hq
  rw [← two_mul N] at k
  have hu := Nat.mod_lt (2 * N - r) hq
  split_ifs at * <;> omega

private lemma carry_comparison {r N p : ℕ} (hr : r ≤ 2 * N) (hp : p.Prime)
    (h : let J := Ico 1 (Nat.log p (2 * N) + 1)
         (J.filter fun i => 2 * (N % p ^ i) < r % p ^ i).card ≤
         (J.filter fun i => p ^ i + r % p ^ i ≤ 2 * (N % p ^ i)).card) :
    ((2 * N).choose r).factorization p ≤ ((2 * N).choose N).factorization p := by
  let J := Ico 1 (Nat.log p (2 * N) + 1)
  have eq := Finset.sum_congr (s₁ := J) rfl
    (fun i _ => local_balance (q := p ^ i) hr (pow_pos hp.pos i))
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at eq
  rw [Nat.factorization_choose hp hr (Nat.lt_succ_self _),
      Nat.factorization_choose hp (show N ≤ 2 * N by omega) (Nat.lt_succ_self _),
      show 2 * N - N = N by omega]
  dsimp only [J] at eq
  dsimp only at h
  exact Nat.le_of_add_le_add_right (eq.le.trans (Nat.add_le_add_left h _))

theorem main : H1 → H2 → OMA.R_Erdos389_erdos_389_R1_H1_R2_H3_R1.H1 := by
  classical
  intro large small a ha
  let r := a - 1
  have hr : 9 ≤ r := by omega
  obtain ⟨C,hC,hwin⟩ := large r hr
  obtain ⟨B,hB⟩ := small r hr C hC
  obtain ⟨X,hX,hgood⟩ := hwin B
  have gap := lt_of_lt_of_le (hB X hX) hgood
  obtain ⟨N,hN,havoid⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left gap)
  obtain ⟨hNX,hlarge⟩ := mem_filter.mp hN
  have hn := (mem_Icc.mp hNX).1
  refine ⟨N, by omega, ?_⟩
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.centralBinom_eq_two_mul_choose]
  apply mul_dvd_mul_left
  have hrN : r ≤ 2 * N := by omega
  apply (Nat.factorization_le_iff_dvd (Nat.choose_pos hrN).ne'
    (Nat.choose_pos (show N ≤ 2 * N by omega)).ne').mp
  intro p
  by_cases hp : p.Prime
  · apply carry_comparison hrN hp
    rcases le_or_gt p r with hpr | hpr
    · exact le_of_not_gt fun bad => havoid (mem_filter.mpr ⟨hNX,p,hp,hpr,bad⟩)
    · have modr (i : ℕ) (hi : i ∈ Ico 1 (Nat.log p (2 * N) + 1)) : r % p ^ i = r :=
        Nat.mod_eq_of_lt (hpr.trans_le (Nat.le_self_pow (by have := (mem_Ico.mp hi).1; omega) p))
      dsimp only
      convert hlarge p hp hpr using 2
      · exact filter_congr fun i hi => by rw [modr i hi]
      · exact filter_congr fun i hi => by rw [modr i hi]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos389_erdos_389_R1_H1_R2_H3_R1_H1_R1
