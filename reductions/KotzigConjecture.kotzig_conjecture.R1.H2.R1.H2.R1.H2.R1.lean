import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1

/-!
Split H2 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), Nat.card V ≤ 10 → T.IsTree →
    (∃ v, 2 < (T.neighborSet v).ncard) →
    (¬ ∃ c : V, ∀ v, v ≠ c → T.Adj c v) →
    ∀ n : ℕ, T.edgeSet.ncard = n →
    (¬ ∃ b ≤ n, Nonempty (T ≃g (SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n))))) →
    (∃ v, 3 < (T.neighborSet v).ncard) →
    ∃ e : V ↪ Fin (2*n+1), Function.Injective (fun d : T.Dart => e d.snd-e d.fst)

def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), 10 < Nat.card V → T.IsTree →
    (∃ v, 2 < (T.neighborSet v).ncard) →
    (¬ ∃ c : V, ∀ v, v ≠ c → T.Adj c v) →
    ∀ n : ℕ, T.edgeSet.ncard = n →
    (¬ ∃ b ≤ n, Nonempty (T ≃g (SimpleGraph.fromRel (fun u v : Fin (n+1) =>
      (u.val=b ∧ b<v.val) ∨ (u.val<b ∧ v.val=n))))) →
    (∃ v, 3 < (T.neighborSet v).ncard) →
    ∃ e : V ↪ Fin (2*n+1), Function.Injective (fun d : T.Dart => e d.snd-e d.fst)

theorem main : H1 → H2 → OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ T
  by_cases h : Nat.card V ≤ 10
  · exact h1 T h
  · exact h2 T (Nat.lt_of_not_ge h)

end OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1_H2_R1_H2_R1
