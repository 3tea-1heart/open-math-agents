import FormalConjectures.Wikipedia.RudinsConjecture

/-!
# Parity Split (`Even N` vs. `Odd N`) for the Strong Rudin Conjecture (`R2`)

Splits `RudinsConjecture.rudins_conjecture_strong` (`∀ N ≥ 6, Q N 24 1 = Qmax N`) into even
lengths (`6 ≤ N`, `Even N`, `H1`) and odd lengths (`7 ≤ N`, `Odd N`, `H2`).
-/

open RudinsConjecture

namespace OMA.R_RudinsConjecture_rudins_conjecture_strong_R2

/-- Strong Rudin conjecture for even lengths (`6 ≤ N`, `Even N`). -/
def H1 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → Q N 24 1 = Qmax N

/-- Strong Rudin conjecture for odd lengths (`7 ≤ N`, `Odd N`). -/
def H2 : Prop :=
  ∀ N : ℕ, 7 ≤ N → Odd N → Q N 24 1 = Qmax N

theorem main : H1 → H2 → type_of% @RudinsConjecture.rudins_conjecture_strong := by
  intro h1 h2 N hN
  rcases Nat.even_or_odd N with hev | hodd
  · exact h1 N hN hev
  · obtain ⟨k, hk⟩ := hodd
    exact h2 N (by omega) ⟨k, hk⟩

end OMA.R_RudinsConjecture_rudins_conjecture_strong_R2
