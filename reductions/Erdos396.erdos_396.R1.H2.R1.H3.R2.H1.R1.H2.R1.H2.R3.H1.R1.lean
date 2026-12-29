import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3

/-!
Split H1 by fs.card ≤ 2 vs 2 < fs.card.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3_H1_R1

open Polynomial Finset

def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]), fs.card ≤ 2 → (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    Infinite {t : ℕ | ∀ f ∈ fs, (f.eval (t : ℤ)).natAbs.Prime}

def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]), 2 < fs.card → (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    Infinite {t : ℕ | ∀ f ∈ fs, (f.eval (t : ℤ)).natAbs.Prime}

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 fs
  by_cases h : fs.card ≤ 2
  · exact h1 fs h
  · exact h2 fs (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3_H1_R1
