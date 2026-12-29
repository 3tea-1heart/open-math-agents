import OMAReductions.R_oeis_a257911_R1

/-!
Split H3 at a1 = 300.
-/

namespace OMA.R_oeis_a257911_R1_H3_R1

open OMA.S_oeis_a257911

def H1 : Prop :=
  ∀ (a1 : ℕ), a1 ≤ 300 → ∀ (d1 : ℤ),
    (d1 = 0 → Set.MapsTo (dSeq a1 d1) {n : ℕ | 1 ≤ n} (Set.univ : Set ℤ) ∧
              Set.SurjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} (Set.univ : Set ℤ)) ∧
    (0 < d1 → Set.MapsTo (dSeq a1 d1) {n : ℕ | 1 ≤ n} {z : ℤ | z ≠ 0} ∧
              Set.SurjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} {z : ℤ | z ≠ 0})

def H2 : Prop :=
  ∀ (a1 : ℕ), 300 < a1 → ∀ (d1 : ℤ),
    (d1 = 0 → Set.MapsTo (dSeq a1 d1) {n : ℕ | 1 ≤ n} (Set.univ : Set ℤ) ∧
              Set.SurjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} (Set.univ : Set ℤ)) ∧
    (0 < d1 → Set.MapsTo (dSeq a1 d1) {n : ℕ | 1 ≤ n} {z : ℤ | z ≠ 0} ∧
              Set.SurjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} {z : ℤ | z ≠ 0})

theorem main : H1 → H2 → OMA.R_oeis_a257911_R1.H3 := by
  intro h1 h2 a1
  by_cases h : a1 ≤ 300
  · exact h1 a1 h
  · exact h2 a1 (Nat.lt_of_not_ge h)

end OMA.R_oeis_a257911_R1_H3_R1
