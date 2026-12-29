import OMAReductions.R_mo_466455_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_mo_466455_R1_H2_R1_H1_R1

open OMA.S_mo_466455

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (v w : Fin n → Space), 5 ≤ n → HasVertices v → HasVertices w →
    (∀ F : Finset (Fin n), Facet v F → F.card ≤ 3) →
    (∀ F : Finset (Fin n), Facet w F → F.card ≤ 3) →
    (∀ i j, Edge v i j ↔ Edge w i j) →
    (∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j)) →
    (∀ i, angularDefect v i = angularDefect w i) →
    ∃ e : Space ≃ᵢ Space, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (v w : Fin n → Space), 5 ≤ n → HasVertices v → HasVertices w →
    (∀ F : Finset (Fin n), Facet v F → F.card ≤ 3) →
    (∀ F : Finset (Fin n), Facet w F → F.card ≤ 3) →
    (∀ i j, Edge v i j ↔ Edge w i j) →
    (∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j)) →
    (∀ i, angularDefect v i = angularDefect w i) →
    ∃ e : Space ≃ᵢ Space, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w)

theorem main : H1 → H2 → OMA.R_mo_466455_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_466455_R1_H2_R1_H1_R1
