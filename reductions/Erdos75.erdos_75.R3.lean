import FormalConjectures.ErdosProblems.«75»

/-!
# Rational `1 / (k + 2)` Mesh Reduction and Chromatic-Cardinal Bridge for Erdős 75 (`R3`)

Unconditionally proves that the independent-set lower bound `I.card > n ^ (1 - ε)` for all real
`ε > 0` follows from the countable rational mesh `ε_k = 1 / (k + 2)` (`k : ℕ`) via monotonicity
of `n ^ (1 - ε)` in `ε` for `n ≥ 1`.

Splits `Erdos75.erdos_75` into:
- `H1`: Chromatic-cardinal upper bound: `#V = ℵ_ 1 → ℵ_ 1 ≤ G.chromaticCardinal → G.chromaticCardinal = ℵ_ 1`.
- `H2`: Existence of a graph `G` on `V` with `#V = ℵ_ 1`, `ℵ_ 1 ≤ G.chromaticCardinal`, and the
  independent-set lower bound along the countable rational mesh `1 / (k + 2)`.
-/

namespace OMA.R_Erdos75_erdos_75_R3

open Cardinal

/-- Any graph on a vertex set of cardinality `ℵ_ 1` with `ℵ_ 1 ≤ chromaticCardinal` has `chromaticCardinal = ℵ_ 1`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    #V = ℵ_ 1 → ℵ_ 1 ≤ G.chromaticCardinal → G.chromaticCardinal = ℵ_ 1

/-- Existence of a graph on `ℵ_ 1` vertices with `ℵ_ 1 ≤ chromaticCardinal` satisfying the `1 / (k + 2)` mesh. -/
def H2 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V),
    ℵ_ 1 ≤ G.chromaticCardinal ∧
    #V = ℵ_ 1 ∧
    ∀ k : ℕ, ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (H : G.Subgraph),
      H.verts.ncard = n →
      ∃ (I : Finset V),
        (I : Set V) ⊆ H.verts ∧
        G.IsIndepSet (I : Set V) ∧
        (I.card : ℝ) > (n : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))

theorem main : H1 → H2 → type_of% @Erdos75.erdos_75 := by
  intro h1 h2
  rcases h2 with ⟨V, G, hchiGe, hcard, hmesh⟩
  refine ⟨V, G, h1 V G hcard hchiGe, hcard, ?_⟩
  intro ε hε
  rcases exists_nat_one_div_lt hε with ⟨k, hk⟩
  have hle : 1 / ((k : ℝ) + 2) ≤ ε := by
    have h12 : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    exact le_trans h12 hk.le
  filter_upwards [hmesh k, Filter.eventually_ge_atTop 1] with n hn hge1 H hH
  rcases hn H hH with ⟨I, hIsub, hIind, hIcard⟩
  refine ⟨I, hIsub, hIind, ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge1
  have hpow : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - 1 / ((k : ℝ) + 2)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact lt_of_le_of_lt hpow hIcard

end OMA.R_Erdos75_erdos_75_R3
