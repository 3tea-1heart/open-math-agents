import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R5

/-!
Split H2 at n = 300.
-/

namespace OMA.R_hartsfield_ringel_antimagic_conjecture_R5_H2_R1

open SimpleGraph
open OMA.S_hartsfield_ringel_antimagic_conjecture

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
      ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) →
      ¬ (∃ v : Fin n, G.degree v = 2) → Antimagic G

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
      ¬ Nonempty (SimpleGraph.Iso G (⊤ : SimpleGraph (Fin 2))) →
      ¬ (∃ v : Fin n, G.degree v = 2) → Antimagic G

theorem main : H1 → H2 → OMA.R_hartsfield_ringel_antimagic_conjecture_R5.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_hartsfield_ringel_antimagic_conjecture_R5_H2_R1
