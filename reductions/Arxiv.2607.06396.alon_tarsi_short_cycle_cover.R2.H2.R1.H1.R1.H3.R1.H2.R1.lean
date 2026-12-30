import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H3_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H3_R1_H2_R1

open SimpleGraph Arxiv.«2607.06396»
open Finset SimpleGraph Arxiv.«2607.06396»
open Finset SimpleGraph Arxiv.«2607.06396»

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsBridgeless → G.edgeFinset.Nonempty →
    (∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
    6 * G.support.ncard < 5 * G.edgeFinset.card + 6 →
    (¬ ∃ (x : V) (S : Set V) (u v : V),
      u ≠ x ∧ v ≠ x ∧ u ∈ G.support ∧ v ∈ G.support ∧ u ∈ S ∧ v ∉ S ∧
      ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S)) →
    (∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G) →
    (∃ v, ¬ Even (G.degree v)) →
    ¬ (∃ a b x y : V, a ≠ b ∧ x ≠ y ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧ G.Adj b y ∧
      ∀ z, ¬ Even (G.degree z) ↔ z = a ∨ z = b) →
    ∃ family : List (Finset (Sym2 V)),
      (∀ S ∈ family, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, G.degree v = 2 → ∃ S ∈ family, ∃ e ∈ S, v ∈ e) ∧
      (family.map Finset.card).sum + 2 ≤ 2 * G.support.ncard

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.IsBridgeless → G.edgeFinset.Nonempty →
    (∃ side : V → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
    6 * G.support.ncard < 5 * G.edgeFinset.card + 6 →
    (¬ ∃ (x : V) (S : Set V) (u v : V),
      u ≠ x ∧ v ≠ x ∧ u ∈ G.support ∧ v ∈ G.support ∧ u ∈ S ∧ v ∉ S ∧
      ∀ a b, a ≠ x → b ≠ x → G.Adj a b → (a ∈ S ↔ b ∈ S)) →
    (∀ A : SimpleGraph V, A ≤ G → A.IsBridgeless → G.support ⊆ A.support → A = G) →
    (∃ v, ¬ Even (G.degree v)) →
    ¬ (∃ a b x y : V, a ≠ b ∧ x ≠ y ∧ G.Adj a x ∧ G.Adj b x ∧ G.Adj a y ∧ G.Adj b y ∧
      ∀ z, ¬ Even (G.degree z) ↔ z = a ∨ z = b) →
    ∃ family : List (Finset (Sym2 V)),
      (∀ S ∈ family, S ⊆ G.edgeFinset ∧ ∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, G.degree v = 2 → ∃ S ∈ family, ∃ e ∈ S, v ∈ e) ∧
      (family.map Finset.card).sum + 2 ≤ 2 * G.support.ncard

theorem main : H1 → H2 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H3_R1_H2_R1
