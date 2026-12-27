import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1_H3_R1

/-!
Split H2 at Fintype.card A = 10.
-/

namespace OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1_H3_R1_H2_R1

open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open private exact_degree separable from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1
open NumberField IsDedekindDomain
open NumberField Finset
open Finset Polynomial
open Finset Polynomial NumberField
open NumberField
open NumberField IsDedekindDomain MulAction Finset
open NumberField IsDedekindDomain MulAction
open NumberField IsDedekindDomain MulAction
open NumberField Finset MulAction
open NumberField MulAction Polynomial OeisA217785
open scoped Classical
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open NumberField
open SunNewton
open SunNewton
open SunNewton
open NumberField Finset
open SunNewton
open SunNewton
open NumberField Finset Polynomial
open SunNewton
open NumberField
open SunNewton
open NumberField Finset MulAction
open NumberField MulAction Polynomial OeisA217785 SunNewton Finset Equiv
open scoped Classical
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction
open scoped Classical
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction
open scoped Classical
open MulAction
open scoped Classical
open NumberField Polynomial MulAction OeisA217785
open scoped Classical
open MulAction Equiv Polynomial OeisA217785
open scoped Classical

def H1 : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (G : Subgroup (Perm A)) (n : ℕ), Fintype.card A ≤ 10 → Fintype.card A = n → 30 ≤ n → Even n → (∀ b : ℕ, n ≠ 2^b) →
    (n-1).Prime → IsPreprimitive G A →
    (∃ g ∈ G, g.IsCycle ∧ g.support.card = n-1) →
    (∃ g ∈ G, g ≠ 1 ∧ ∃ b c d : A, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ g b = b ∧ g c = c ∧ g d = d) →
    alternatingGroup A ≤ G

def H2 : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (G : Subgroup (Perm A)) (n : ℕ), 10 < Fintype.card A → Fintype.card A = n → 30 ≤ n → Even n → (∀ b : ℕ, n ≠ 2^b) →
    (n-1).Prime → IsPreprimitive G A →
    (∃ g ∈ G, g.IsCycle ∧ g.support.card = n-1) →
    (∃ g ∈ G, g ≠ 1 ∧ ∃ b c d : A, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ g b = b ∧ g c = c ∧ g d = d) →
    alternatingGroup A ≤ G

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 A _ _ G n
  by_cases h : Fintype.card A ≤ 10
  · exact h1 A G n h
  · exact h2 A G n (Nat.lt_of_not_ge h)

end OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1_H3_R1_H2_R1
