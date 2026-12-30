import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R6_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_hartsfield_ringel_antimagic_conjecture_R6_H2_R1_H1_R1

open SimpleGraph
open OMA.S_hartsfield_ringel_antimagic_conjecture
open Classical in

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n → 3 ≤ G.edgeFinset.card →
    G.IsTree → ¬ (∃ c : Fin n, G = starGraph c) →
    (∀ v : Fin n, 1 ≤ G.degree v) → (∃ v : Fin n, 2 ≤ G.degree v) →
    Antimagic G

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n → 3 ≤ G.edgeFinset.card →
    G.IsTree → ¬ (∃ c : Fin n, G = starGraph c) →
    (∀ v : Fin n, 1 ≤ G.degree v) → (∃ v : Fin n, 2 ≤ G.degree v) →
    Antimagic G

theorem main : H1 → H2 → OMA.R_hartsfield_ringel_antimagic_conjecture_R6_H2_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_hartsfield_ringel_antimagic_conjecture_R6_H2_R1_H1_R1
