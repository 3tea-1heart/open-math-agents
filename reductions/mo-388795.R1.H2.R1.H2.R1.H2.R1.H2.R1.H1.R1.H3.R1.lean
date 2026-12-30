import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Split H3 by u ≤ 10 vs 10 < u.
-/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open OMA.S_mo_388795

def H1 : Prop :=
  ∀ (u v : Nat), u ≤ 10 → 2145716 < u → u < 1811233322 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

def H2 : Prop :=
  ∀ (u v : Nat), 10 < u → 2145716 < u → u < 1811233322 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 u v
  by_cases h : u ≤ 10
  · exact h1 u v h
  · exact h2 u v (Nat.lt_of_not_ge h)

end OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
