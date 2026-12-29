import OMAReductions.R_arxiv_2103_04040_R1_H2_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_arxiv_2103_04040_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), Nat.card G ≤ 100 → p.Prime →
    IsSolvable G → (p = 2 ∨ p = 3) →
    ¬ OMA.S_arxiv_2103_04040.IsPNilpotent p G →
    (∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) →
    Subgroup.center G = ⊥ →
    (∀ (P : Sylow p G) (Δ : Finset G), Δ.card ≤ 2 →
      Subgroup.closure (Δ : Set G) ≠ (P : Subgroup G)) →
    (∀ (P : Sylow p G) (Q : Subgroup G), Q ≤ (P : Subgroup G) →
      (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) →
      (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    (∀ (Q : Subgroup G), IsPGroup p Q → Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ OMA.S_arxiv_2103_04040.IsPBase p Δ

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), 100 < Nat.card G → p.Prime →
    IsSolvable G → (p = 2 ∨ p = 3) →
    ¬ OMA.S_arxiv_2103_04040.IsPNilpotent p G →
    (∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) →
    Subgroup.center G = ⊥ →
    (∀ (P : Sylow p G) (Δ : Finset G), Δ.card ≤ 2 →
      Subgroup.closure (Δ : Set G) ≠ (P : Subgroup G)) →
    (∀ (P : Sylow p G) (Q : Subgroup G), Q ≤ (P : Subgroup G) →
      (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) →
      (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    (∀ (Q : Subgroup G), IsPGroup p Q → Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ OMA.S_arxiv_2103_04040.IsPBase p Δ

theorem main : H1 → H2 → OMA.R_arxiv_2103_04040_R1_H2_R1.H2 := by
  intro h1 h2 G _ _ p
  by_cases h : Nat.card G ≤ 100
  · exact h1 G p h
  · exact h2 G p (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2103_04040_R1_H2_R1_H2_R1
