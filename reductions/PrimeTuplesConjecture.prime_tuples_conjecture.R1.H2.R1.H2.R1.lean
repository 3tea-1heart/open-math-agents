import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1
import Mathlib

/-!
# Prime tuples from one-sided correlations on a sifted interval

Keep an index only when each form has least prime factor strictly above
the cube root of its value. On these indices the negative of the parity
sign of the prime factor count is +1 for a prime and -1 for a semiprime,
including a prime square.

H1 asks for nonempty sifted intervals arbitrarily far out. H2 permits
each nonconstant product of signs to have mean as low as -1 / 2^k.
The empty product then outweighs all 2^k - 1 possible deficits combined.
Neither estimate is proved here. The argument also permits repeated forms.
-/

namespace OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1_H2_R1

open Finset

private theorem composite_sign {m : ℕ} (hm : 1 < m) (hr : m < m.minFac ^ 3)
    (hc : ¬ m.Prime) : -((-1 : ℤ) ^ ArithmeticFunction.cardFactors m) = -1 := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  obtain ⟨q, he⟩ := Nat.minFac_dvd m
  change m = p * q at he
  have hq : q.Prime := by
    have hpos : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at he; omega
    have hne : q ≠ 1 := fun h => hc (by simpa [he, h] using hp)
    by_contra hn
    have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hne).two_le
      ((Nat.minFac_dvd q).trans (dvd_of_mul_left_eq p he.symm))
    have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self hpos hn)
    exact hr.not_ge (calc
      p ^ 3 = p * p ^ 2 := by ring
      _ ≤ p * q := Nat.mul_le_mul_left _ hsq
      _ = m := he.symm)
  rw [he, ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
  decide

private theorem joint {k : ℕ} (S : Finset ℕ) (f : ℕ → Fin k → ℤ)
    (hS : S.Nonempty)
    (h : ∀ T : Finset (Fin k), T.Nonempty →
      -(S.card : ℤ) ≤ (2 : ℤ) ^ k * ∑ n ∈ S, ∏ i ∈ T, f n i) :
    ∃ n ∈ S, ∀ i, f n i ≠ -1 := by
  by_contra! bad
  let C (T : Finset (Fin k)) : ℤ := ∑ n ∈ S, ∏ i ∈ T, f n i
  let P := (univ : Finset (Fin k)).powerset
  have zero : ∑ T ∈ P, C T = 0 := by
    unfold C
    rw [sum_comm]
    refine sum_eq_zero fun n hn => ?_
    obtain ⟨i, hi⟩ := bad n hn
    have hz : ∏ j : Fin k, (1 + f n j) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi])
    rwa [prod_one_add] at hz
  have empty : (∅ : Finset (Fin k)) ∈ P := mem_powerset.mpr (empty_subset _)
  have pos : 0 < (S.card : ℤ) := by exact_mod_cast card_pos.mpr hS
  have total : 0 < ∑ T ∈ P, ((S.card : ℤ) + (2 : ℤ)^k *
      (C T - if T = ∅ then (S.card : ℤ) else 0)) := by
    apply sum_pos'
    · intro T _
      by_cases ht : T = ∅
      · simp [ht, C]
      · rw [if_neg ht, sub_zero]
        have ht' := h T (nonempty_iff_ne_empty.mpr ht)
        unfold C
        omega
    · exact ⟨∅, empty, by simpa [C] using pos⟩
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, zero, sum_ite_eq' _ ∅,
    if_pos empty, sum_const, nsmul_eq_mul] at total
  simp [P] at total

def H1 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i)) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i)) →
    (∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j) →
    ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      ((Ioc X (2 * X)).filter fun n => ∀ i : Fin k,
        let m := (a i : ℕ) * n + b i
        m < m.minFac ^ 3).Nonempty

def H2 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i)) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i)) →
    (∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j) →
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
    let S := (Ioc X (2 * X)).filter fun n => ∀ i : Fin k,
      let m := (a i : ℕ) * n + b i
      m < m.minFac ^ 3
    ∀ T : Finset (Fin k), T.Nonempty →
      -(S.card : ℤ) ≤ (2 : ℤ) ^ k *
        ∑ n ∈ S, ∏ i ∈ T, -((-1 : ℤ) ^ ArithmeticFunction.cardFactors ((a i : ℕ) * n + b i))

theorem main : H1 → H2 → OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H2 := by
  intro hs hc k hk a b cop loc diff N
  obtain ⟨B, hB⟩ := hc hk a b cop loc diff
  obtain ⟨X, hX, hS⟩ := hs hk a b cop loc diff (max B (max N 1))
  let S := (Ioc X (2 * X)).filter fun n => ∀ i : Fin k,
      let m := (a i : ℕ) * n + b i
      m < m.minFac ^ 3
  obtain ⟨n, hn, good⟩ := joint S
    (fun n i => -((-1 : ℤ) ^ ArithmeticFunction.cardFactors ((a i : ℕ) * n + b i)))
    hS (hB X (by omega))
  obtain ⟨hi, rough⟩ := mem_filter.mp hn
  have hx := (mem_Ioc.mp hi).1
  refine ⟨n, by omega, fun i => ?_⟩
  have hle : n ≤ (a i : ℕ) * n := Nat.le_mul_of_pos_left n (a i).pos
  by_contra hnprime
  exact good i (composite_sign (by omega) (rough i) hnprime)

end OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1_H2_R1
