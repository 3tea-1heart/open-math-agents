import OMAReductions.R_wp_dirac_motzkin_conjecture_R1_H3_R1

/-!
Split H2 by S.card ≤ 10 vs 10 < S.card.
-/

namespace OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1_H2_R1

open OMA.S_wp_dirac_motzkin_conjecture

def H1 : Prop :=
  ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))), S.card ≤ 10 → ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) → 26 ≤ S.card →
    (∀ L : Finset (EuclideanSpace ℝ (Fin 2)),
      L ⊆ S → Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) → 2 * L.card < S.card) →
    (∀ L : Finset (EuclideanSpace ℝ (Fin 2)),
      L ⊆ S → Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ (a ∈ L ∧ b ∈ L ∧ c ∈ L)) →
    S.card.choose 2 <
      3 * (@Finset.filter _ (fun U : Finset (EuclideanSpace ℝ (Fin 2)) =>
        Collinear ℝ (U : Set (EuclideanSpace ℝ (Fin 2))))
        (fun _ => Classical.propDecidable _) (S.powersetCard 3)).card + S.card / 2 →
    S.card / 2 ≤ ordinaryLines S

def H2 : Prop :=
  ∀ (S : Finset (EuclideanSpace ℝ (Fin 2))), 10 < S.card → ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) → 26 ≤ S.card →
    (∀ L : Finset (EuclideanSpace ℝ (Fin 2)),
      L ⊆ S → Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) → 2 * L.card < S.card) →
    (∀ L : Finset (EuclideanSpace ℝ (Fin 2)),
      L ⊆ S → Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ (a ∈ L ∧ b ∈ L ∧ c ∈ L)) →
    S.card.choose 2 <
      3 * (@Finset.filter _ (fun U : Finset (EuclideanSpace ℝ (Fin 2)) =>
        Collinear ℝ (U : Set (EuclideanSpace ℝ (Fin 2))))
        (fun _ => Classical.propDecidable _) (S.powersetCard 3)).card + S.card / 2 →
    S.card / 2 ≤ ordinaryLines S

theorem main : H1 → H2 → OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_wp_dirac_motzkin_conjecture_R1_H3_R1_H2_R1
