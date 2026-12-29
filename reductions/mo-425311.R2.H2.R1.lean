import OMAReductions.R_mo_425311_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_mo_425311_R2_H2_R1

open OMA.S_mo_425311

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (v : Fin m → Lattice),
    4 ≤ m →
    Function.Injective v →
    (∀ i, 0 < (v i).1 ∨ ((v i).1 = 0 ∧ 0 < (v i).2)) →
    (∃ i j k : Fin m,
      (v i).1 * (v j).2 - (v i).2 * (v j).1 ≠ 0 ∧
      (v j).1 * (v k).2 - (v j).2 * (v k).1 ≠ 0 ∧
      (v k).1 * (v i).2 - (v k).2 * (v i).1 ≠ 0) →
      ∃ B : Finset Lattice, B.Nonempty ∧ ∀ i, TilesByTranslation {0, v i} B

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ (v : Fin m → Lattice),
    4 ≤ m →
    Function.Injective v →
    (∀ i, 0 < (v i).1 ∨ ((v i).1 = 0 ∧ 0 < (v i).2)) →
    (∃ i j k : Fin m,
      (v i).1 * (v j).2 - (v i).2 * (v j).1 ≠ 0 ∧
      (v j).1 * (v k).2 - (v j).2 * (v k).1 ≠ 0 ∧
      (v k).1 * (v i).2 - (v k).2 * (v i).1 ≠ 0) →
      ∃ B : Finset Lattice, B.Nonempty ∧ ∀ i, TilesByTranslation {0, v i} B

theorem main : H1 → H2 → OMA.R_mo_425311_R2.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_425311_R2_H2_R1
