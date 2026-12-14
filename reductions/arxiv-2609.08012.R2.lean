import OMAStatements.S_arxiv_2609_08012
import Mathlib

/-!
# Uniformity Split for Labelled Tight-Tree Counts in Hypergraphs (arxiv-2609.08012)

Separates the labelled tight `r`-tree counting lower bound into graphs (`r = 2`),
3-uniform hypergraphs (`r = 3`), and higher-uniformity hypergraphs (`4 ≤ r`).
-/

namespace OMA.R_arxiv_2609_08012_R2

open OMA.S_arxiv_2609_08012

/-- Graph case (`r = 2`). -/
def H1 : Prop :=
  ∀ (n t : ℕ), 2 ≤ n → 0 < t →
  ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) ≤ d →
  ∀ (host : Finset (Finset (Fin n))), IsUniform 2 host →
    d / (2 : ℝ) * (n.choose 1 : ℝ) ≤ (host.card : ℝ) →
  ∀ (tree : Finset (Finset (Fin (t + 2 - 1)))), IsTightTree 2 t tree →
    ((1 : ℕ).factorial : ℝ) * (n.choose 1 : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ)

/-- Three-uniform hypergraph case (`r = 3`). -/
def H2 : Prop :=
  ∀ (n t : ℕ), 3 ≤ n → 0 < t →
  ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) ≤ d →
  ∀ (host : Finset (Finset (Fin n))), IsUniform 3 host →
    d / (3 : ℝ) * (n.choose 2 : ℝ) ≤ (host.card : ℝ) →
  ∀ (tree : Finset (Finset (Fin (t + 3 - 1)))), IsTightTree 3 t tree →
    ((2 : ℕ).factorial : ℝ) * (n.choose 2 : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ)

/-- Higher-uniformity hypergraphs (`4 ≤ r`). -/
def H3 : Prop :=
  ∀ (n r t : ℕ), 4 ≤ r → r ≤ n → 0 < t →
  ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) ≤ d →
  ∀ (host : Finset (Finset (Fin n))), IsUniform r host →
    d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ) →
  ∀ (tree : Finset (Finset (Fin (t + r - 1)))), IsTightTree r t tree →
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2609_08012.main := by
  intro h1 h2 h3 n r t hr2 hrn ht d hd host hunif hcard tree htree
  by_cases hr2eq : r = 2
  · subst hr2eq
    exact h1 n t hrn ht d hd host hunif hcard tree htree
  · by_cases hr3eq : r = 3
    · subst hr3eq
      exact h2 n t hrn ht d hd host hunif hcard tree htree
    · exact h3 n r t (by omega) hrn ht d hd host hunif hcard tree htree

end OMA.R_arxiv_2609_08012_R2
