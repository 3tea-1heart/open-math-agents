import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2

/-!
Split H2 by j.1.val ≤ 22 vs 22 < j.1.val.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1

open Unitary607Modular
open Unitary607Primes
open Unitary607Support

def H1 : Prop :=
  ∀ (j : Fin 45 × Fin 1738537), j.1.val ≤ 22 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S → 8 ≤ S.card → S.card = j.1.val → j.2.val ∈ S → j.2.val ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card p) ≤ 2101/2097 →
    (5001/5000 : ℚ) < ∏ p ∈ S, (1+5/(p : ℚ)) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    n.factorization 65537 % 32 = 16 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ (j : Fin 45 × Fin 1738537), 22 < j.1.val → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S → 8 ≤ S.card → S.card = j.1.val → j.2.val ∈ S → j.2.val ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card p) ≤ 2101/2097 →
    (5001/5000 : ℚ) < ∏ p ∈ S, (1+5/(p : ℚ)) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 32 = 16 →
    n.factorization 65537 % 32 = 16 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2.H2 := by
  intro h1 h2 j
  by_cases h : j.1.val ≤ 22
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1
