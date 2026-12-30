import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1

/-!
Split H1 at A.card = 10.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ), A.card ≤ 10 → ∀ (a b h : ℕ), a ∈ A → b ∈ A → (∀ n ∈ A, a ≤ n ∧ n ≤ b) →
    2 ≤ A.card → 3 ≤ a.totient → h = b - a.totient →
    4 * b ≤ (h + 3 - 2 * A.card) ^ 2 → h ^ 3 < b ^ 2 →
    (∀ n ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q ≤ h ∧ b ≤ p * h ∧ n = p * q) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p * q ∈ A) →
    StrictMonoOn Nat.totient (A : Set ℕ) →
    a.totient.primeCounting + A.card = b.primeCounting + 1 →
    (∀ t : ℕ, a ≤ t → t < b →
      ∃ x ∈ A, ∃ y ∈ A, x ≤ t ∧ t < y ∧ y.totient.primeCounting < x.primeCounting) →
    False

def H2 : Prop :=
  ∀ (A : Finset ℕ), 10 < A.card → ∀ (a b h : ℕ), a ∈ A → b ∈ A → (∀ n ∈ A, a ≤ n ∧ n ≤ b) →
    2 ≤ A.card → 3 ≤ a.totient → h = b - a.totient →
    4 * b ≤ (h + 3 - 2 * A.card) ^ 2 → h ^ 3 < b ^ 2 →
    (∀ n ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q ≤ h ∧ b ≤ p * h ∧ n = p * q) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p * q ∈ A) →
    StrictMonoOn Nat.totient (A : Set ℕ) →
    a.totient.primeCounting + A.card = b.primeCounting + 1 →
    (∀ t : ℕ, a ≤ t → t < b →
      ∃ x ∈ A, ∃ y ∈ A, x ≤ t ∧ t < y ∧ y.totient.primeCounting < x.primeCounting) →
    False

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 A
  by_cases h : A.card ≤ 10
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H2_R1_H1_R1
