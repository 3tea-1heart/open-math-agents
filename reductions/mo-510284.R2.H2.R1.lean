import OMAReductions.R_mo_510284_R2

/-!
Split H2 at n = 303.
-/

namespace OMA.R_mo_510284_R2_H2_R1

open OMA.S_mo_510284

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ ∀ r ∈ rects, Irreducible p r

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ ∀ r ∈ rects, Irreducible p r

theorem main : H1 → H2 → OMA.R_mo_510284_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 303
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_510284_R2_H2_R1
