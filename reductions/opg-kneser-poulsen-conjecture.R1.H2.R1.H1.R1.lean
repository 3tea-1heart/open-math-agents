import OMAReductions.R_opg_kneser_poulsen_conjecture_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R1_H1_R1

open MeasureTheory Metric

def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 300 → 3 ≤ n → 2 ≤ m → m ≤ n + 4 →
    ∀ (p q : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
      volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

def H2 : Prop :=
  ∀ (n m : ℕ), 300 < n → 3 ≤ n → 2 ≤ m → m ≤ n + 4 →
    ∀ (p q : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i j, dist (p i) (p j) ≤ dist (q i) (q j)) →
      volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1)

theorem main : H1 → H2 → OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 n m
  by_cases h : n ≤ 300
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R1_H1_R1
