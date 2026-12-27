import OMAReductions.R_wp_quadrisecants_of_wild_knots_R2

/-!
Split H2 at a = 0.
-/

namespace OMA.R_wp_quadrisecants_of_wild_knots_R2_H2_R1

open OMA.S_wp_quadrisecants_of_wild_knots Set Filter Topology

def H1 : Prop :=
  ∀ (a b : ℝ), a ≤ 0 → a < 0 → 0 < b →
    ∀ f : C(Icc a b, Space), Function.Injective f →
    (∀ ε : ℝ, 0 < ε → Filter.Eventually (fun g : C(Icc a b, Space) =>
      Function.Injective g →
      (∃ (n : ℕ) (u v : Fin n → Space), range g = ⋃ i, segment ℝ (u i) (v i)) →
      ∀ t : Fin 4 → Icc a b, (∀ i j, i ≠ j → ε ≤ dist (t i) (t j)) →
        ∀ s : Fin 4 → Icc (0 : ℝ) 1, ¬ ∀ i,
          g (t i) = (s i : ℝ) • (g (t 1) - g (t 0)) + g (t 0)) (𝓝 f)) →
    ∃ (h : Space ≃ₜ Space) (p v : Space) (d : ℝ), 0 < d ∧
      ∀ t : Icc a b, |(t : ℝ)| < d → ∃ r : ℝ, h (f t) = r • v + p

def H2 : Prop :=
  ∀ (a b : ℝ), 0 < a → a < 0 → 0 < b →
    ∀ f : C(Icc a b, Space), Function.Injective f →
    (∀ ε : ℝ, 0 < ε → Filter.Eventually (fun g : C(Icc a b, Space) =>
      Function.Injective g →
      (∃ (n : ℕ) (u v : Fin n → Space), range g = ⋃ i, segment ℝ (u i) (v i)) →
      ∀ t : Fin 4 → Icc a b, (∀ i j, i ≠ j → ε ≤ dist (t i) (t j)) →
        ∀ s : Fin 4 → Icc (0 : ℝ) 1, ¬ ∀ i,
          g (t i) = (s i : ℝ) • (g (t 1) - g (t 0)) + g (t 0)) (𝓝 f)) →
    ∃ (h : Space ≃ₜ Space) (p v : Space) (d : ℝ), 0 < d ∧
      ∀ t : Icc a b, |(t : ℝ)| < d → ∃ r : ℝ, h (f t) = r • v + p

theorem main : H1 → H2 → OMA.R_wp_quadrisecants_of_wild_knots_R2.H2 := by
  intro h1 h2 a b
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b hle
  · exact h2 a b hgt

end OMA.R_wp_quadrisecants_of_wild_knots_R2_H2_R1
