import OMAReductions.R_oeis_a005479_R1_H2_R1_H1_R1

/-!
Split H2 at t = 313.
-/

namespace OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a005479

def H1 : Prop :=
  ∀ t : ℕ, 13 ≤ t → t ≤ 313 → t % 4 = 1 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 3 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

def H2 : Prop :=
  ∀ t : ℕ, 313 < t → t % 4 = 1 →
    lucas (2 ^ t) % 210 = 107 → lucas (2 ^ t) % 11 = 3 →
    2 ^ (t + 1) ∣ lucas (2 ^ t) + 1 → ¬ (lucas (2 ^ t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 t hn
  by_cases h : t ≤ 313
  · exact h1 t hn h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005479_R1_H2_R1_H1_R1_H2_R1
