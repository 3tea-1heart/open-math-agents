import OMAReductions.R_wpc_sausage_conjecture_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wpc_sausage_conjecture_R1_H2_R1

open MeasureTheory Metric Set OMA.S_wpc_sausage_conjecture
open scoped ENNReal BigOperators

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (_hn5 : 5 ≤ n) (_hn41 : n ≤ 41) (k : ℕ) (hk : 2 ≤ k),
    ∀ c : Fin k → EuclideanSpace ℝ (Fin n),
      c ⟨0, by omega⟩ = 0 →
      (Pairwise fun i j => 2 ≤ dist (c i) (c j)) →
      (k : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ hullVolume c →
      hullVolume c < ⊤ →
      hullVolume (sausage n k (by omega)) ≤ hullVolume c

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (_hn5 : 5 ≤ n) (_hn41 : n ≤ 41) (k : ℕ) (hk : 2 ≤ k),
    ∀ c : Fin k → EuclideanSpace ℝ (Fin n),
      c ⟨0, by omega⟩ = 0 →
      (Pairwise fun i j => 2 ≤ dist (c i) (c j)) →
      (k : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤ hullVolume c →
      hullVolume c < ⊤ →
      hullVolume (sausage n k (by omega)) ≤ hullVolume c

theorem main : H1 → H2 → OMA.R_wpc_sausage_conjecture_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wpc_sausage_conjecture_R1_H2_R1
