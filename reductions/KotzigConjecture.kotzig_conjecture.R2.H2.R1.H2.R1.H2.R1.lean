import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1

/-!
Split H2 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), Nat.card V ≤ 10 → T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ (W : Set V) (k : ℕ), k ≤ n ∧ (T.induce W).IsTree ∧
        (T.induce W).edgeSet.ncard = k ∧
        (∃ edge : Fin k ≃ (T.induce W).edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
          ∃ u : W, u ∈ (edge i).val ∧ u ∈ (edge j).val) ∧
        Nonempty (Fin (n - k) ≃ {v // v ∉ W}) ∧
        (∀ v ∉ W, ∃ u : W, T.Adj u.val v)) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
      (¬ ∃ (a b c : ℕ) (f : Unit ⊕ (Fin (a + b + c) ⊕ (Fin (b + c) ⊕ Fin c)) ≃ V),
        n = a + 2 * b + 3 * c ∧
        (∀ i : Fin (a + b + c), T.Adj (f (.inl ())) (f (.inr (.inl i)))) ∧
        (∀ j : Fin (b + c),
          T.Adj (f (.inr (.inl (j.castLE (by omega : b + c ≤ a + b + c)))))
            (f (.inr (.inr (.inl j))))) ∧
        (∀ k : Fin c,
          T.Adj (f (.inr (.inr (.inl (k.castLE (by omega : c ≤ b + c))))))
            (f (.inr (.inr (.inr k)))))) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
      ∃ g : V ↪ Fin (2 * n + 1),
        ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d

def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), 10 < Nat.card V → T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ (W : Set V) (k : ℕ), k ≤ n ∧ (T.induce W).IsTree ∧
        (T.induce W).edgeSet.ncard = k ∧
        (∃ edge : Fin k ≃ (T.induce W).edgeSet, ∀ i j : Fin k, j.val = i.val + 1 →
          ∃ u : W, u ∈ (edge i).val ∧ u ∈ (edge j).val) ∧
        Nonempty (Fin (n - k) ≃ {v // v ∉ W}) ∧
        (∀ v ∉ W, ∃ u : W, T.Adj u.val v)) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
      (¬ ∃ (a b c : ℕ) (f : Unit ⊕ (Fin (a + b + c) ⊕ (Fin (b + c) ⊕ Fin c)) ≃ V),
        n = a + 2 * b + 3 * c ∧
        (∀ i : Fin (a + b + c), T.Adj (f (.inl ())) (f (.inr (.inl i)))) ∧
        (∀ j : Fin (b + c),
          T.Adj (f (.inr (.inl (j.castLE (by omega : b + c ≤ a + b + c)))))
            (f (.inr (.inr (.inl j))))) ∧
        (∀ k : Fin c,
          T.Adj (f (.inr (.inr (.inl (k.castLE (by omega : c ≤ b + c))))))
            (f (.inr (.inr (.inr k)))))) →
      (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 3) →
      ∃ g : V ↪ Fin (2 * n + 1),
        ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d

theorem main : H1 → H2 → OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ T
  by_cases h : Nat.card V ≤ 10
  · exact h1 T h
  · exact h2 T (Nat.lt_of_not_ge h)

end OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1_H2_R1_H2_R1
