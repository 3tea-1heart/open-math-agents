import OMAReductions.R_BealConjecture_beal_conjecture_R4

/-!
Split H1 at A = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R4_H1_R1

open BealConjecture

def H1 : Prop :=
  ∀ {A B C x y z : ℕ}, A ≤ 300 → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
    Even A → Odd B → Odd C →
    A ^ x + B ^ y ≠ C ^ z

def H2 : Prop :=
  ∀ {A B C x y z : ℕ}, 300 < A → A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    Nat.Coprime A B → Nat.Coprime A C → Nat.Coprime B C →
    Even A → Odd B → Odd C →
    A ^ x + B ^ y ≠ C ^ z

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R4.H1 := by
  intro h1 h2 A B C x y z
  by_cases h : A ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R4_H1_R1
