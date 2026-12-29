import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R3

/-!
Split H2 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R3_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), Nat.card V ≤ 10 → T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
    (¬ ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      Nonempty (T ≃g SimpleGraph.fromRel (fun u v : Fin (n + 1) =>
        (u.val = 0 ∧ (v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1)) ∨
        (1 ≤ u.val ∧ u.val ≠ a ∧ u.val ≠ a + b ∧ v.val = u.val + 1)))) →
    ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst)

def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), 10 < Nat.card V → T.IsTree →
    ∀ n : ℕ, T.edgeSet.ncard = n →
    (¬ ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      Nonempty (T ≃g SimpleGraph.fromRel (fun u v : Fin (n + 1) =>
        (u.val = 0 ∧ (v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1)) ∨
        (1 ≤ u.val ∧ u.val ≠ a ∧ u.val ≠ a + b ∧ v.val = u.val + 1)))) →
    ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst)

theorem main : H1 → H2 → OMA.R_KotzigConjecture_kotzig_conjecture_R3.H2 := by
  intro h1 h2 V _ T
  by_cases h : Nat.card V ≤ 10
  · exact h1 T h
  · exact h2 T (Nat.lt_of_not_ge h)

end OMA.R_KotzigConjecture_kotzig_conjecture_R3_H2_R1
