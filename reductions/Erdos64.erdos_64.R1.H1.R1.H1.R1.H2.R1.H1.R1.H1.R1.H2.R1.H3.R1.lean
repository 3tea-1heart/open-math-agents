import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Split H3 at Fintype.card A = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

open SimpleGraph
open scoped commutatorElement

def H1 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b : A), Fintype.card A ≤ 10 → Subgroup.closure ({a, b} : Set A) = ⊤ →
    a ≠ 1 → b ≠ 1 → a ≠ b → ¬ (Commute a ⁅a, b⁆ ∧ Commute b ⁅a, b⁆) →
    ¬ IsPGroup 2 ((⊤ : Subgroup A).lowerCentralSeries 3) → Odd (Nat.card A) →
    21 ≤ Nat.card A → ¬ Group.IsNilpotent A → Group.IsSolvable A →
    commutator A ≠ ⊥ → commutator A ≠ ⊤ → ¬ IsMulCommutative (commutator A) →
    (∀ (N : Subgroup A), N.Normal → N.index = 3 → a * b ∉ N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))

def H2 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b : A), 10 < Fintype.card A → Subgroup.closure ({a, b} : Set A) = ⊤ →
    a ≠ 1 → b ≠ 1 → a ≠ b → ¬ (Commute a ⁅a, b⁆ ∧ Commute b ⁅a, b⁆) →
    ¬ IsPGroup 2 ((⊤ : Subgroup A).lowerCentralSeries 3) → Odd (Nat.card A) →
    21 ≤ Nat.card A → ¬ Group.IsNilpotent A → Group.IsSolvable A →
    commutator A ≠ ⊥ → commutator A ≠ ⊤ → ¬ IsMulCommutative (commutator A) →
    (∀ (N : Subgroup A), N.Normal → N.index = 3 → a * b ∉ N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = a * u.2 ∨ v.2 = b * u.2))

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 A _ _ a b
  by_cases h : Fintype.card A ≤ 10
  · exact h1 A a b h
  · exact h2 A a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
