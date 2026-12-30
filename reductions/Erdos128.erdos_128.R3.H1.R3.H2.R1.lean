import OMAReductions.R_Erdos128_erdos_128_R3_H1_R3

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos128_erdos_128_R3_H1_R3_H2_R1

open SimpleGraph Finset
open Finset SimpleGraph
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R3 (two_mul_induce_edgeSet_ncard)
open scoped Classical
open SimpleGraph Finset
open scoped Classical
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (¬ (∃ (H:SimpleGraph V) (k r:ℕ) (e:Fin 3 × Fin k ≃ V), H.CliqueFree 3 ∧
      (∀ a i j, ¬ H.Adj (e (a,i)) (e (a,j))) ∧
      (∀ a b:Fin 3, a≠b → ∀ i:Fin k, ({j:Fin k | H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).ncard=r) ∧
      500*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V)^2)) →
    (¬ (∃ (k:ℕ) (e:Fin 3 × Fin k ≃ V), ∀ a i j, ¬ G.Adj (e (a,i)) (e (a,j)))) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → G.CliqueFree 3 →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    (¬ (∃ (H:SimpleGraph V) (k r:ℕ) (e:Fin 3 × Fin k ≃ V), H.CliqueFree 3 ∧
      (∀ a i j, ¬ H.Adj (e (a,i)) (e (a,j))) ∧
      (∀ a b:Fin 3, a≠b → ∀ i:Fin k, ({j:Fin k | H.Adj (e (a,i)) (e (b,j))}:Set (Fin k)).ncard=r) ∧
      500*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V)^2)) →
    (¬ (∃ (k:ℕ) (e:Fin 3 × Fin k ≃ V), ∀ a i j, ¬ G.Adj (e (a,i)) (e (a,j)))) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R3.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos128_erdos_128_R3_H1_R3_H2_R1
