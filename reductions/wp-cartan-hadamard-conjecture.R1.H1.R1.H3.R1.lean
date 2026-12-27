import OMAReductions.R_wp_cartan_hadamard_conjecture_R1_H1_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1_H3_R1

open MeasureTheory OMA.S_wp_cartan_hadamard_conjecture
open scoped BigOperators ContDiff ENNReal

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (g : MetricTensor n), 2 ≤ n → n ≤ 4 →
    ¬ (∃ G : Matrix (Fin n) (Fin n) ℝ, ∀ x, g.tensor x = G) →
    GeodesicallyComplete g → (∀ x u v, sectionalNumerator g x u v ≤ 0) →
    (∀ x, 0 < volumeDensity g x) →
    (∀ x u v, metricPair g x u v = metricPair g x v u) →
    (∀ x a i j, christoffel g x a i j = christoffel g x a j i) →
    (∀ x u, sectionalNumerator g x u u = 0) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (g : MetricTensor n), 2 ≤ n → n ≤ 4 →
    ¬ (∃ G : Matrix (Fin n) (Fin n) ℝ, ∀ x, g.tensor x = G) →
    GeodesicallyComplete g → (∀ x u v, sectionalNumerator g x u v ≤ 0) →
    (∀ x, 0 < volumeDensity g x) →
    (∀ x u v, metricPair g x u v = metricPair g x v u) →
    (∀ x a i j, christoffel g x a i j = christoffel g x a j i) →
    (∀ x u, sectionalNumerator g x u u = 0) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

theorem main : H1 → H2 → OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1.H3 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_cartan_hadamard_conjecture_R1_H1_R1_H3_R1
