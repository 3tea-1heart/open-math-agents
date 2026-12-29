import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1

/-!
Split H3 into abelian and non-abelian groups.
-/

namespace OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (G : Type) [Group G], (∀ a b : G, a * b = b * a) → Group.IsFinitelyPresented G →
    (∃ x y : G, x * y ≠ y * x) → (∀ x : G, IsOfFinOrder x → x = 1) →
    ∀ a : ℕ → G, (∀ i, ∃ k : ℤ, a (i+1) ^ k = a i) →
      (∀ i, ¬ ∃ k : ℤ, IsConj (a (i+1)) (a i ^ k)) →
      ∃ x : G, ∀ i, ¬ ∃ k : ℤ, IsConj x (a i ^ k)

def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ (∀ a b : G, a * b = b * a) → Group.IsFinitelyPresented G →
    (∃ x y : G, x * y ≠ y * x) → (∀ x : G, IsOfFinOrder x → x = 1) →
    ∀ a : ℕ → G, (∀ i, ∃ k : ℤ, a (i+1) ^ k = a i) →
      (∀ i, ¬ ∃ k : ℤ, IsConj (a (i+1)) (a i ^ k)) →
      ∃ x : G, ∀ i, ¬ ∃ k : ℤ, IsConj x (a i ^ k)

theorem main : H1 → H2 → OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1.H3 := by
  intro h1 h2 G _
  by_cases h : ∀ a b : G, a * b = b * a
  · exact h1 G h
  · exact h2 G h

end OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1_H3_R1
