import OMAReductions.R_arxiv_1812_06288_R2_H3_R1

/-!
Split H3 at Fintype.card V = 10.
-/

namespace OMA.R_arxiv_1812_06288_R2_H3_R1_H3_R1

open Set OMA.S_arxiv_1812_06288

def H1 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V], Fintype.card V ≤ 10 → (lines V).ncard + 1 = Fintype.card V →
    5 ≤ {p : V | ({p} : Set V)ᶜ ∉ lines V}.ncard →
    (∀ p : V, ({p} : Set V)ᶜ ∉ lines V →
      ∀ L ∈ lines V, ∃ x y : V, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = line x y) →
    ∀ a b c d : V, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    line a b = line c d →
    (dist a b = dist c d ∧ dist a c = dist b d ∧ dist a d = dist b c ∧
      (dist a b = dist a c + dist a d ∨ dist a c = dist a b + dist a d ∨
        dist a d = dist a b + dist a c)) →
    ∃ x y : V, x ≠ y ∧ line x y = univ

def H2 : Prop :=
  ∀ (V : Type) [MetricSpace V] [Fintype V], 10 < Fintype.card V → (lines V).ncard + 1 = Fintype.card V →
    5 ≤ {p : V | ({p} : Set V)ᶜ ∉ lines V}.ncard →
    (∀ p : V, ({p} : Set V)ᶜ ∉ lines V →
      ∀ L ∈ lines V, ∃ x y : V, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = line x y) →
    ∀ a b c d : V, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    line a b = line c d →
    (dist a b = dist c d ∧ dist a c = dist b d ∧ dist a d = dist b c ∧
      (dist a b = dist a c + dist a d ∨ dist a c = dist a b + dist a d ∨
        dist a d = dist a b + dist a c)) →
    ∃ x y : V, x ≠ y ∧ line x y = univ

theorem main : H1 → H2 → OMA.R_arxiv_1812_06288_R2_H3_R1.H3 := by
  intro h1 h2 V _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V h
  · exact h2 V (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1812_06288_R2_H3_R1_H3_R1
