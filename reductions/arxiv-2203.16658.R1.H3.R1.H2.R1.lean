import OMAReductions.R_arxiv_2203_16658_R1_H3_R1

/-!
Split H2 by Nat.card G ≤ 10 vs 10 < Nat.card G.
-/

namespace OMA.R_arxiv_2203_16658_R1_H3_R1_H2_R1

open Finset
open Finset

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (A : Finset G), Nat.card G ≤ 10 → (0 : G) ∉ A → 10 ≤ A.card → (∑ x ∈ A, x) ≠ 0 →
    (∀ (F : Type) [AddCommGroup F] [Finite F] (f : G →+ F),
      Nat.card F < Nat.card G → ¬ Set.InjOn f (↑(insert 0 A) : Set G)) →
    (∀ B : Finset G, 10 ≤ B.card → B.card < A.card → (0 : G) ∉ B →
      (∃ l : List G, l.Nodup ∧ l.toFinset = B ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)) →
    (∀ x ∈ A, ∀ l : List G, l.Nodup → l.toFinset = A.erase x →
      (∀ i j : ℕ, i < j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) →
      ∀ d : ℕ, d ≤ l.length → (x ≠ ∑ a ∈ A, a ∨ 0 < d ∧ d < l.length) →
      ∃ i j : ℕ, i ≤ d ∧ d ≤ j ∧ i < j ∧ j ≤ l.length ∧ (0 < i ∨ j < l.length) ∧
        (l.take i).sum = (l.take j).sum + x) →
    (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (A : Finset G), 10 < Nat.card G → (0 : G) ∉ A → 10 ≤ A.card → (∑ x ∈ A, x) ≠ 0 →
    (∀ (F : Type) [AddCommGroup F] [Finite F] (f : G →+ F),
      Nat.card F < Nat.card G → ¬ Set.InjOn f (↑(insert 0 A) : Set G)) →
    (∀ B : Finset G, 10 ≤ B.card → B.card < A.card → (0 : G) ∉ B →
      (∃ l : List G, l.Nodup ∧ l.toFinset = B ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)) →
    (∀ x ∈ A, ∀ l : List G, l.Nodup → l.toFinset = A.erase x →
      (∀ i j : ℕ, i < j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length) →
      ∀ d : ℕ, d ≤ l.length → (x ≠ ∑ a ∈ A, a ∨ 0 < d ∧ d < l.length) →
      ∃ i j : ℕ, i ≤ d ∧ d ≤ j ∧ i < j ∧ j ≤ l.length ∧ (0 < i ∨ j < l.length) ∧
        (l.take i).sum = (l.take j).sum + x) →
    (∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ ∀ i j : ℕ, i < j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length)

theorem main : H1 → H2 → OMA.R_arxiv_2203_16658_R1_H3_R1.H2 := by
  intro h1 h2 G _ _ _ A
  by_cases h : Nat.card G ≤ 10
  · exact h1 G A h
  · exact h2 G A (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2203_16658_R1_H3_R1_H2_R1
