import OMAReductions.R_smith_longest_cycles_conjecture_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_smith_longest_cycles_conjecture_R2_H2_R1

open SimpleGraph OMA.S_smith_longest_cycles_conjecture

def H1 : Prop :=
  ∀ (n k : ℕ), n ≤ 300 → 3 ≤ k → ∀ (G : SimpleGraph (Fin n)), IsKConnected G k →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle G c → IsLongestCycle G d →
      c.support.toFinset.card + d.support.toFinset.card < n + k →
      2 ≤ (c.support.toFinset ∩ d.support.toFinset).card →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

def H2 : Prop :=
  ∀ (n k : ℕ), 300 < n → 3 ≤ k → ∀ (G : SimpleGraph (Fin n)), IsKConnected G k →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle G c → IsLongestCycle G d →
      c.support.toFinset.card + d.support.toFinset.card < n + k →
      2 ≤ (c.support.toFinset ∩ d.support.toFinset).card →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

theorem main : H1 → H2 → OMA.R_smith_longest_cycles_conjecture_R2.H2 := by
  intro h1 h2 n k
  by_cases h : n ≤ 300
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_smith_longest_cycles_conjecture_R2_H2_R1
