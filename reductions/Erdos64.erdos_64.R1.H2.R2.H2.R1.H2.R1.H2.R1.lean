import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1

/-!
Split H2 at Fintype.card W = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj], Fintype.card W ≤ 10 → H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H →
    (∃ u v : W, H.Adj u v ∧ ∀ w, ¬ (H.Adj u w ∧ H.Adj v w)) →
    (∃ v a b c : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ H.Adj a b ∧ ¬ H.Adj b c ∧ ¬ H.Adj a c) →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    21 ≤ Fintype.card W →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    ¬ cycleGraph 5 ⊑ H →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj], 10 < Fintype.card W → H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H →
    (∃ u v : W, H.Adj u v ∧ ∀ w, ¬ (H.Adj u w ∧ H.Adj v w)) →
    (∃ v a b c : W, H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ H.Adj a b ∧ ¬ H.Adj b c ∧ ¬ H.Adj a c) →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    21 ≤ Fintype.card W →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    ¬ cycleGraph 5 ⊑ H →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 W H _ _
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W H h
  · exact h2 W H (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H2_R1_H2_R1
