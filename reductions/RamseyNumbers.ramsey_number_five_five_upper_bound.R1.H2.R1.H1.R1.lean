import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1

/-!
Split H1 at n = 321.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1_H1_R1

open Finset SimpleGraph RamseyNumbers
open OMA.Ramsey55

def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 321 → n ≤ 23 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v ≤ 11) → (∃ v, G.degree v = 11) →
    G.edgeFinset.card ≤ if n = 21 then 107 else if n = 22 then 114 else 122

def H2 : Prop :=
  ∀ n : ℕ, 321 < n → n ≤ 23 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v ≤ 11) → (∃ v, G.degree v = 11) →
    G.edgeFinset.card ≤ if n = 21 then 107 else if n = 22 then 114 else 122

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 321
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1_H1_R1
