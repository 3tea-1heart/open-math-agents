import OMAReductions.R_oeis_a257881_R1

/-!
Split H1 at a = 0.
-/

namespace OMA.R_oeis_a257881_R1_H1_R1

open OMA.S_oeis_a257881

def H1 : Prop :=
  ∀ a d : ℤ, a ≤ 0 → 0 ≤ a → ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N,
    ((Finset.range (n + 1)).filter fun i => y a d i < 0).card ≤
      ((Finset.range (n + 1)).filter fun i => 0 < y a d i).card + C

def H2 : Prop :=
  ∀ a d : ℤ, 0 < a → 0 ≤ a → ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N,
    ((Finset.range (n + 1)).filter fun i => y a d i < 0).card ≤
      ((Finset.range (n + 1)).filter fun i => 0 < y a d i).card + C

theorem main : H1 → H2 → OMA.R_oeis_a257881_R1.H1 := by
  intro h1 h2 a d
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a d hle
  · exact h2 a d hgt

end OMA.R_oeis_a257881_R1_H1_R1
