import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2

/-!
Split H1 at j = 380.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1

open Finset
open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_sq S_abund facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)
open Finset
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_sq S_abund facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)
open Finset
open Finset
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_sq S_abund facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)
open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)
open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prime_dvd_prime_pow)
open Finset
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)
open Finset
open Finset

def H1 : Prop :=
  ∀ j ∈ Finset.Icc 1 760, j ≤ 380 → ∃ Q : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
      n.factorization 3 = 764 →
      padicValNat 2 n % 16 = 8 →
      padicValNat 2 n % 144 ≠ 72 →
      (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
          51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
          94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
          143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
        padicValNat 2 n % (2 * d) ≠ d) →
      (∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} : Finset ℕ), padicValNat 2 n % (2 * D) ≠ D) →
      (∀ q : ℕ, q.Prime → q ≤ 127 → ¬ q ∣ padicValNat 2 n / 8) →
      q.Prime → padicValNat 2 n / 8 = q^j → q ≤ Q

def H2 : Prop :=
  ∀ j ∈ Finset.Icc 1 760, 380 < j → ∃ Q : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
      n.factorization 3 = 764 →
      padicValNat 2 n % 16 = 8 →
      padicValNat 2 n % 144 ≠ 72 →
      (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
          51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
          94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
          143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
        padicValNat 2 n % (2 * d) ≠ d) →
      (∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} : Finset ℕ), padicValNat 2 n % (2 * D) ≠ D) →
      (∀ q : ℕ, q.Prime → q ≤ 127 → ¬ q ∣ padicValNat 2 n / 8) →
      q.Prime → padicValNat 2 n / 8 = q^j → q ≤ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2.H1 := by
  intro h1 h2 j hmem
  by_cases h : j ≤ 380
  · exact h1 j hmem h
  · exact h2 j hmem (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1
