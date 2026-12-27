import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (F : Finset (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
    (∀ A ∈ F, A = ∅ ∨ 3 ≤ A.card) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ i : Fin n, F.card ≤ 2 * (F.filter (fun A => i ∈ A)).card

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (F : Finset (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
    (∀ A ∈ F, A = ∅ ∨ 3 ≤ A.card) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ i : Fin n, F.card ≤ 2 * (F.filter (fun A => i ∈ A)).card

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1_H2_R1
