import OMAStatements.S_opg_odd_cycle_transversal_in_triangle_free_graphs

/-!
# Odd-cycle transversal in triangle-free graphs: large independence number split

Splits Erdos's n^2 / 25 odd-cycle transversal conjecture along the independence
number threshold alpha(G) >= 3n / 5 (Erdos, Faudree, Pach and Spencer 1988):
* Unconditional glue: any graph whose edge deletion leaves a bipartite partition
  admits only even-length cycles;
* `H1`: triangle-free graphs containing an independent set `I` with `3 * |V| <= 5 * |I|`
  (resolved by Mantel's theorem on the complement `V \ I`, giving at most `(2n/5)^2 / 4 = n^2/25`
  internal edges to remove);
* `H2`: open core of triangle-free graphs with `5 * |I| < 3 * |V|` for every independent set `I`.
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R5

private lemma walk_parity_of_bipartition {V : Type} {H : SimpleGraph V} (B : Set V)
    (hB : ∀ u v : V, H.Adj u v → (u ∈ B ↔ v ∉ B)) :
    ∀ {u v : V} (w : H.Walk u v), Even w.length ↔ (u ∈ B ↔ v ∈ B) := by
  intro u v w
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    have hstep := hB a b hab
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
    tauto

lemma even_cycles_of_bipartition {V : Type} {H : SimpleGraph V} (B : Set V)
    (hB : ∀ u v : V, H.Adj u v → (u ∈ B ↔ v ∉ B))
    (v : V) (c : H.Walk v v) : Even c.length :=
  (walk_parity_of_bipartition B hB c).mpr Iff.rfl

/-- Large independence number regime: triangle-free graphs with an independent set of size
at least `3 * |V| / 5`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ 3 * Fintype.card V ≤ 5 * I.card) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

/-- Small independence number open core: triangle-free graphs with every independent set
strictly smaller than `3 * |V| / 5`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 5 * I.card < 3 * Fintype.card V) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs.main := by
  intro h1 h2 V _ G hG
  by_cases hI : ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ 3 * Fintype.card V ≤ 5 * I.card
  · exact h1 V G hG hI
  · push Not at hI
    exact h2 V G hG hI

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R5
