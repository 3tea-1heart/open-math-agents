import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R1

/-!
# Split of `LovaszConjecture.lovasz_conjecture.R1.H2` by Parity of Order `|V|`

Separates connected vertex-transitive graphs of order `|V| = p * q * r * m` (at least three
prime factors) into even-order graphs (`Even (Fintype.card V)`) and odd-order graphs
(`Odd (Fintype.card V)`).
-/

open SimpleGraph LovaszConjecture

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R2

/-- Lovász's conjecture for even-order vertex-transitive graphs with at least 3 prime factors. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Even (Fintype.card V) →
    (∃ p q r m : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 0 < m ∧ Fintype.card V = p * q * r * m) →
    G.Connected → LovaszConjecture.IsVertexTransitive G → LovaszConjecture.HasHamiltonianPath G

/-- Lovász's conjecture for odd-order vertex-transitive graphs with at least 3 prime factors. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Odd (Fintype.card V) →
    (∃ p q r m : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 0 < m ∧ Fintype.card V = p * q * r * m) →
    G.Connected → LovaszConjecture.IsVertexTransitive G → LovaszConjecture.HasHamiltonianPath G

theorem main : H1 → H2 → OMA.R_LovaszConjecture_lovasz_conjecture_R1.H2 := by
  intro h1 h2 V _ _ G _ hord hconn hvt
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · exact h1 G heven hord hconn hvt
  · exact h2 G hodd hord hconn hvt

end OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R2
