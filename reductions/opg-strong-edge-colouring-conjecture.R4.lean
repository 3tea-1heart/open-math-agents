import OMAStatements.S_opg_strong_edge_colouring_conjecture

/-!
# Strong edge-colouring conjecture: acyclic graphs (forests) split

Splits the Erdos-Nesetril strong edge-colouring conjecture along acyclicity
(Faudree, Gyarfas, Schelp and Tuza 1989):
* Unconditional glue: the sharp forest bound `2 * Delta - 1` always satisfies
  both conjecture inequalities (`4 * m <= 5 * Delta^2` for even `Delta`, and
  `4 * m + 2 * Delta <= 5 * Delta^2 + 1` for odd `Delta`);
* `H1`: every finite acyclic graph (forest) admits a strong edge-colouring with
  at most `2 * G.maxDegree - 1` colours;
* `H2`: remaining graphs containing at least one cycle.
-/

namespace OMA.R_opg_strong_edge_colouring_conjecture_R4

open OMA.S_opg_strong_edge_colouring_conjecture

lemma forest_bound_even (d : ℕ) : 4 * (2 * d - 1) ≤ 5 * d ^ 2 := by
  by_cases hd : d = 0
  · subst hd; simp
  · zify [show 1 ≤ 2 * d by omega]
    have hd1 : (1 : ℤ) ≤ d := by omega
    nlinarith [sq_nonneg ((d : ℤ) - 1)]

lemma forest_bound_odd (d : ℕ) : 4 * (2 * d - 1) + 2 * d ≤ 5 * d ^ 2 + 1 := by
  by_cases hd : d = 0
  · subst hd; simp
  · zify [show 1 ≤ 2 * d by omega]
    nlinarith [sq_nonneg ((d : ℤ) - 1)]

/-- Strong edge-colouring of forests: every finite acyclic graph admits a strong
edge-colouring with at most `2 * G.maxDegree - 1` colours (sharp on double stars). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsAcyclic →
    ∃ c : G.edgeSet → Fin (2 * G.maxDegree - 1), IsStrongEdgeColouring G c

/-- Cyclic remainder: graphs containing at least one cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ G.IsAcyclic →
    ∃ (m : ℕ) (c : G.edgeSet → Fin m), IsStrongEdgeColouring G c ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_edge_colouring_conjecture.main := by
  intro h1 h2 V _ G _
  by_cases hac : G.IsAcyclic
  · obtain ⟨c, hc⟩ := h1 V G hac
    exact ⟨2 * G.maxDegree - 1, c, hc,
      fun _ => forest_bound_even G.maxDegree,
      fun _ => forest_bound_odd G.maxDegree⟩
  · exact h2 V G hac

end OMA.R_opg_strong_edge_colouring_conjecture_R4
