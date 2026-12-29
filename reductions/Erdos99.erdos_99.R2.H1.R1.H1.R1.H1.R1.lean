import OMAReductions.R_Erdos99_erdos_99_R2_H1_R1_H1_R1

namespace OMA.R_Erdos99_erdos_99_R2_H1_R1_H1_R1_H1_R1

open EuclideanGeometry Filter

/-- Even-order density inequality, residue class `n % 3 = 0`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, Even n → n % 3 = 0 → ∀ A : Finset ℝ²,
    let T : Finset ℝ² → Prop := fun B => B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => Metric.diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
    let u : Finset ℝ² → ℕ := fun B => ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card
    let d : Finset ℝ² → ℕ := fun B =>
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = Metric.diam (B : Set ℝ²))).card
    let S : Finset ℝ² := A.filter (fun p => ∃ q ∈ A, dist p q = 1)
    (T A ∧ ∀ B : Finset ℝ², T B → u A ≤ u B ∧ (u B = u A → d A ≤ d B)) →
      ((A \ S).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Metric.diam (A : Set ℝ²) ^ 2
        ≤ (n : ℝ) + 19 * Metric.diam (S : Set ℝ²)

/-- Even-order density inequality, residue class `n % 3 ≠ 0`. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, Even n → n % 3 ≠ 0 → ∀ A : Finset ℝ²,
    let T : Finset ℝ² → Prop := fun B => B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => Metric.diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
    let u : Finset ℝ² → ℕ := fun B => ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card
    let d : Finset ℝ² → ℕ := fun B =>
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = Metric.diam (B : Set ℝ²))).card
    let S : Finset ℝ² := A.filter (fun p => ∃ q ∈ A, dist p q = 1)
    (T A ∧ ∀ B : Finset ℝ², T B → u A ≤ u B ∧ (u B = u A → d A ≤ d B)) →
      ((A \ S).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Metric.diam (A : Set ℝ²) ^ 2
        ≤ (n : ℝ) + 19 * Metric.diam (S : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2 he
  by_cases h3 : n % 3 = 0
  · exact hn1 he h3
  · exact hn2 he h3

end OMA.R_Erdos99_erdos_99_R2_H1_R1_H1_R1_H1_R1
