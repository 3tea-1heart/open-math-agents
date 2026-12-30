import FormalConjectures.Wikipedia.Firoozbakht

/-!
# Small-Index (`n ≤ 4`) vs. Asymptotic (`5 ≤ n`) Split for Firoozbakht's Conjecture (`R2`)

Splits `Firoozbakht.firoozbakht_conjecture` into small prime indices `n ≤ 4` (`H1`) and higher
prime indices `5 ≤ n` (`H2`).
-/

open Firoozbakht

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_R2

/-- Small-index cases (`n ≤ 4`) of Firoozbakht's conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 4 → firoozbakhtSeq (n + 1) < firoozbakhtSeq n

/-- Higher-index cases (`5 ≤ n`) of Firoozbakht's conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → firoozbakhtSeq (n + 1) < firoozbakhtSeq n

theorem main : H1 → H2 → type_of% @Firoozbakht.firoozbakht_conjecture := by
  intro h1 h2 n
  by_cases hn : n ≤ 4
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_Firoozbakht_firoozbakht_conjecture_R2
