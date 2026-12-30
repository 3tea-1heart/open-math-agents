import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (D : SimpleGraph V) [Fintype V] [DecidableRel D.Adj]
    (a b : V), Fintype.card V ≤ 10 → a ≠ b → ¬ D.Adj a b →
    D.degree a = 2 → D.degree b = 2 →
    (∀ x, x ≠ a → x ≠ b → D.degree x = 3) →
    (∀ (U : Finset V) (p q : V × V), U.Nonempty → (a ∉ U ∨ b ∉ U) →
      ¬ (∀ x ∈ U, ∀ y ∉ U, D.Adj x y →
        (x, y) = p ∨ ((x, y) = q ∧ a ∉ U ∧ b ∉ U))) →
    (¬ ∃ f : V → Bool, ∀ x y, D.Adj x y → f x ≠ f y) →
    ∃ (k : ℕ) (x : V) (c : D.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

set_option maxHeartbeats 4000000 in

def H2 : Prop :=
  ∀ (V : Type) (D : SimpleGraph V) [Fintype V] [DecidableRel D.Adj]
    (a b : V), 10 < Fintype.card V → a ≠ b → ¬ D.Adj a b →
    D.degree a = 2 → D.degree b = 2 →
    (∀ x, x ≠ a → x ≠ b → D.degree x = 3) →
    (∀ (U : Finset V) (p q : V × V), U.Nonempty → (a ∉ U ∨ b ∉ U) →
      ¬ (∀ x ∈ U, ∀ y ∉ U, D.Adj x y →
        (x, y) = p ∨ ((x, y) = q ∧ a ∉ U ∧ b ∉ U))) →
    (¬ ∃ f : V → Bool, ∀ x y, D.Adj x y → f x ≠ f y) →
    ∃ (k : ℕ) (x : V) (c : D.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 V D _ _ a b
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V D a b h
  · exact h2 V D a b (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H2_R1
