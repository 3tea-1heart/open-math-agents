import OMAReductions.R_mo_460862_R1

/-!
Split H2 at A = 0.
-/

namespace OMA.R_mo_460862_R1_H2_R1

open OMA.S_mo_460862

def H1 : Prop :=
  ∀ A B : ℝ, A ≤ 0 → 0 < A → 0 < B → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (M : Matrix (Fin n) (Fin n) ℤ), M.det = 1 →
        ((Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 ≠ 0).card : ℝ) ≤ A * n →
        (∀ i j, (|M i j| : ℝ) < B) →
        ∃ l : List (Fin n × Fin n × ℤ), (l.length : ℝ) ≤ C * n ∧
          (∀ t ∈ l, t.1 ≠ t.2.1 ∧ (|t.2.2| : ℝ) < D) ∧
          M = (l.map fun t => Matrix.transvection t.1 t.2.1 t.2.2).prod

def H2 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < A → 0 < B → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (M : Matrix (Fin n) (Fin n) ℤ), M.det = 1 →
        ((Finset.univ.filter fun p : Fin n × Fin n => M p.1 p.2 ≠ 0).card : ℝ) ≤ A * n →
        (∀ i j, (|M i j| : ℝ) < B) →
        ∃ l : List (Fin n × Fin n × ℤ), (l.length : ℝ) ≤ C * n ∧
          (∀ t ∈ l, t.1 ≠ t.2.1 ∧ (|t.2.2| : ℝ) < D) ∧
          M = (l.map fun t => Matrix.transvection t.1 t.2.1 t.2.2).prod

theorem main : H1 → H2 → OMA.R_mo_460862_R1.H2 := by
  intro h1 h2 A B
  rcases le_or_gt A 0 with hle | hgt
  · exact h1 A B hle
  · exact h2 A B hgt

end OMA.R_mo_460862_R1_H2_R1
