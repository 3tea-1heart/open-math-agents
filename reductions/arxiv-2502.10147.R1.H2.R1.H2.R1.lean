import OMAReductions.R_arxiv_2502_10147_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2502_10147_R1_H2_R1_H2_R1

open OMA.S_arxiv_2502_10147

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.Connected → 7 ≤ G.maxDegree → G.cliqueNum + 5 ≤ G.maxDegree →
      6 ≤ k → k < G.maxDegree →
        G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k →
          OMA.S_arxiv_2502_10147.IsRecolorable G k

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)) (k : ℕ),
    letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
    G.Connected → 7 ≤ G.maxDegree → G.cliqueNum + 5 ≤ G.maxDegree →
      6 ≤ k → k < G.maxDegree →
        G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k →
          OMA.S_arxiv_2502_10147.IsRecolorable G k

theorem main : H1 → H2 → OMA.R_arxiv_2502_10147_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2502_10147_R1_H2_R1_H2_R1
