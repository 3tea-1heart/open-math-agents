import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R2

-- Credit: @bigdegenenergy

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R2_H1_R1

open SimpleGraph
open scoped Classical BigOperators

theorem sum_le_of_l_le {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ)
    (h : G.l ≤ (k : ℝ)) : ∑ v, indepNeighborsCard G v ≤ k * Fintype.card V := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold SimpleGraph.l averageIndepNeighbors indepNeighbors at h
  have bound := (div_le_iff₀ hn).mp h
  exact_mod_cast bound

def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected →
    (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (G.radius.toNat ≤ 2 ∨ G.path ≤ G.radius.toNat + 2 ∨ G.path < 2 * G.radius.toNat - 1) →
    ∑ v, indepNeighborsCard G v ≤ (G.path - G.radius.toNat) * Fintype.card V

def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected →
    (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 3 → G.path = 6 → G.l ≤ 3

def H3 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected →
    (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    G.radius.toNat = 4 → G.path = 7 → G.l ≤ 3

-- The three closed steps remove every radius below three and every gap below four.
-- The radius bound and the vertex with large local independence are available for use.
def H4 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V), G.Connected →
    (¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 ≤ G.radius.toNat → 4 ≤ G.path - G.radius.toNat →
    2 * G.radius.toNat - 1 ≤ G.path →
    (∀ v, G.path - G.radius.toNat < indepNeighborsCard G v +
      (Finset.univ.filter fun u => G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj v w).card) →
    (∃ v, G.path - G.radius.toNat < indepNeighborsCard G v) →
    ∑ v, indepNeighborsCard G v ≤ (G.path - G.radius.toNat) * Fintype.card V

theorem main : H1 → H2 → H3 → H4 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R2.H1 := by
  intro small radiusThree radiusFour rest V _ _ _ G hc h4 heavy
  by_cases near : G.radius.toNat ≤ 2 ∨ G.path ≤ G.radius.toNat + 2 ∨
      G.path < 2 * G.radius.toNat - 1
  · exact small G hc h4 near
  push Not at near
  by_cases narrow : G.path - G.radius.toNat = 3
  · apply sum_le_of_l_le
    rw [narrow]
    rcases (by omega : G.radius.toNat = 3 ∨ G.radius.toNat = 4) with h | h
    · exact radiusThree G hc h4 h (by omega)
    · exact radiusFour G hc h4 h (by omega)
  by_cases large : ∃ v, G.path - G.radius.toNat < indepNeighborsCard G v
  · exact rest G hc h4 (by omega) (by omega) (by omega) heavy large
  · push Not at large
    calc
      ∑ v, indepNeighborsCard G v ≤ ∑ _v : V, (G.path - G.radius.toNat) :=
        Finset.sum_le_sum fun v _ => large v
      _ = _ := by simp [Nat.mul_comm]

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R2_H1_R1
