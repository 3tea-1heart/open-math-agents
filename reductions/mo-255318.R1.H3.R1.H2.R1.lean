import OMAReductions.R_mo_255318_R1_H3_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_mo_255318_R1_H3_R1_H2_R1

open Computability
open OMA.S_mo_255318 (Word relations wordValue)

def H1 : Prop :=
  ∀ n r : ℕ, 300 < n → n ≤ 600 → 3 ≤ n → 2 ≤ r →
    ∃ test : Word n → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id encodeBool test) ∧
      ∀ w, test w = true ↔ wordValue r w = 1

def H2 : Prop :=
  ∀ n r : ℕ, 600 < n → 3 ≤ n → 2 ≤ r →
    ∃ test : Word n → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id encodeBool test) ∧
      ∀ w, test w = true ↔ wordValue r w = 1

theorem main : H1 → H2 → OMA.R_mo_255318_R1_H3_R1.H2 := by
  intro h1 h2 n r hlo
  by_cases h : n ≤ 600
  · exact h1 n r hlo h
  · exact h2 n r (Nat.lt_of_not_ge h)

end OMA.R_mo_255318_R1_H3_R1_H2_R1
