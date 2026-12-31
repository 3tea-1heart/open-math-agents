import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1

/-!
Split H2 at A.card = 10.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ), A.card ≤ 10 → ∀ (a b : ℕ), a ∈ A → b ∈ A → (∀ n ∈ A, a ≤ n ∧ n ≤ b) →
    2 ≤ A.card → (∀ n ∈ A, ¬ n.Prime) → 3 ≤ a.totient →
    b ^ 2 ≤ (b - a.totient) ^ 3 →
    StrictMonoOn Nat.totient (A : Set ℕ) →
    a.totient.primeCounting + A.card = b.primeCounting + 1 →
    (∀ t : ℕ, a ≤ t → t < b →
      ∃ x ∈ A, ∃ y ∈ A, x ≤ t ∧ t < y ∧ y.totient.primeCounting < x.primeCounting) →
    False

def H2 : Prop :=
  ∀ (A : Finset ℕ), 10 < A.card → ∀ (a b : ℕ), a ∈ A → b ∈ A → (∀ n ∈ A, a ≤ n ∧ n ≤ b) →
    2 ≤ A.card → (∀ n ∈ A, ¬ n.Prime) → 3 ≤ a.totient →
    b ^ 2 ≤ (b - a.totient) ^ 3 →
    StrictMonoOn Nat.totient (A : Set ℕ) →
    a.totient.primeCounting + A.card = b.primeCounting + 1 →
    (∀ t : ℕ, a ≤ t → t < b →
      ∃ x ∈ A, ∃ y ∈ A, x ≤ t ∧ t < y ∧ y.totient.primeCounting < x.primeCounting) →
    False

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 A
  by_cases h : A.card ≤ 10
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1_H2_R1
