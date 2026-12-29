import OMAReductions.R_opg_bases_of_many_weights_R1_H2_R2

/-!
Split H1 by Nat.card α ≤ 10 vs 10 < Nat.card α.
-/

namespace OMA.R_opg_bases_of_many_weights_R1_H2_R2_H1_R1

open Set Matroid Pointwise
open OMA.S_opg_bases_of_many_weights (baseWeights)

def H1 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G), Nat.card α ≤ 10 → ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    1 < M.eRank → M.eRank.toNat + 2 ≤ M.E.ncard →
    (∀ I : Set α, I ⊆ M.E → I.ncard ≤ M.eRank.toNat → M.Indep I) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

def H2 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G), 10 < Nat.card α → ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    1 < M.eRank → M.eRank.toNat + 2 ≤ M.E.ncard →
    (∀ I : Set α, I ⊆ M.E → I.ncard ≤ M.eRank.toNat → M.Indep I) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

theorem main : H1 → H2 → OMA.R_opg_bases_of_many_weights_R1_H2_R2.H1 := by
  intro h1 h2 α G _ _ _ M w
  by_cases h : Nat.card α ≤ 10
  · exact h1 α G M w h
  · exact h2 α G M w (Nat.lt_of_not_ge h)

end OMA.R_opg_bases_of_many_weights_R1_H2_R2_H1_R1
