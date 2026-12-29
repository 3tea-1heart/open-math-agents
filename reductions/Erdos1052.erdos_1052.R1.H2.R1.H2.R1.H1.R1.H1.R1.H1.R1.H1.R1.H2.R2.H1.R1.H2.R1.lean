import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1

/-!
Split H2 by j.1.val ≤ 22 vs 22 < j.1.val.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∀ (j : Fin 45 × Fin 1738537), j.1.val ≤ 22 → ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    (∀ w ∈ S, 3151 ≤ w) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ w ∈ S, w ≠ 65537 ∧ 3151 ≤ w ∧
      607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ ¬ 607 ∣ w + 1 ∧
      1 < orderOf ((w : ZMod 607) ^ 2) ∧ orderOf ((w : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ n.factorization w ∧
      (3 ∣ n.factorization w ∨ 101 ∣ n.factorization w)) →
    ∀ r : ℕ, r.Prime → 11 ≤ r → r ∣ padicValNat 2 n / 16 →
      ∀ q ∈ n.primeFactors, q ∣ 2 ^ padicValNat 2 n + 1 →
      orderOf (-(65536 : ZMod q)) = r → r ≤ P

def H2 : Prop :=
  ∀ (j : Fin 45 × Fin 1738537), 22 < j.1.val → ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    (∀ w ∈ S, 3151 ≤ w) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ w ∈ S, w ≠ 65537 ∧ 3151 ≤ w ∧
      607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ ¬ 607 ∣ w + 1 ∧
      1 < orderOf ((w : ZMod 607) ^ 2) ∧ orderOf ((w : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ n.factorization w ∧
      (3 ∣ n.factorization w ∨ 101 ∣ n.factorization w)) →
    ∀ r : ℕ, r.Prime → 11 ≤ r → r ∣ padicValNat 2 n / 16 →
      ∀ q ∈ n.primeFactors, q ∣ 2 ^ padicValNat 2 n + 1 →
      orderOf (-(65536 : ZMod q)) = r → r ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 j
  by_cases h : j.1.val ≤ 22
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
