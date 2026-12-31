import OMAReductions.R_wp_goldberg_seymour_conjecture_R1

/-!
# Global Odd-Order Density Extraction and Odd-Order (`n ≥ 5`) vs. Even-Order (`n ≥ 4`) Split for the Goldberg–Seymour Conjecture (`R1.H2`)

Unconditionally proves that for any loopless multigraph `G` with odd order `4 ≤ G.numVertices`,
we have `5 ≤ G.numVertices` and `G.inducedEdgeCount Finset.univ = G.numEdges`, so the odd-set
density hypothesis at `S = Finset.univ` directly yields the global bound
`2 * G.numEdges ≤ k * (G.numVertices - 1)`.

Splits `wp-goldberg-seymour-conjecture.R1.H2` into:
- `H1`: odd-order genuine multigraphs (`5 ≤ G.numVertices`, `Odd G.numVertices`, with the explicit
  global bound `2 * G.numEdges ≤ k * (G.numVertices - 1)`);
- `H2`: even-order genuine multigraphs (`4 ≤ G.numVertices`, `Even G.numVertices`).
-/

namespace OMA.R_wp_goldberg_seymour_conjecture_R1_H2_R1

open OMA.S_wp_goldberg_seymour_conjecture

private lemma inducedEdgeCount_univ (G : LooplessMultigraph) :
    G.inducedEdgeCount Finset.univ = G.numEdges := by
  unfold LooplessMultigraph.inducedEdgeCount
  have hfilt : Finset.univ.filter (fun e : Fin G.numEdges => G.u e ∈ Finset.univ ∧ G.v e ∈ Finset.univ) =
      Finset.univ := by
    ext e; simp
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Odd-order genuine multigraphs (`5 ≤ |V|`, `Odd |V|`) with explicit global density bound. -/
def H1 : Prop :=
  ∀ (G : LooplessMultigraph) (k : ℕ),
    4 ≤ k →
    5 ≤ G.numVertices →
    Odd G.numVertices →
    k < G.numEdges →
    2 * G.numEdges ≤ k * (G.numVertices - 1) →
    (∃ e : Fin G.numEdges, k + 1 < G.deg (G.u e) + G.deg (G.v e)) →
    (∃ e₁ e₂ : Fin G.numEdges, e₁ ≠ e₂ ∧
      ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂))) →
    (∀ x : Fin G.numVertices, G.deg x + 1 ≤ k) →
    (∀ S : Finset (Fin G.numVertices),
      3 ≤ S.card → Odd S.card → 2 * G.inducedEdgeCount S ≤ k * (S.card - 1)) →
    G.HasProperEdgeColoring k

/-- Even-order genuine multigraphs (`4 ≤ |V|`, `Even |V|`). -/
def H2 : Prop :=
  ∀ (G : LooplessMultigraph) (k : ℕ),
    4 ≤ k →
    4 ≤ G.numVertices →
    Even G.numVertices →
    k < G.numEdges →
    (∃ e : Fin G.numEdges, k + 1 < G.deg (G.u e) + G.deg (G.v e)) →
    (∃ e₁ e₂ : Fin G.numEdges, e₁ ≠ e₂ ∧
      ((G.u e₁ = G.u e₂ ∧ G.v e₁ = G.v e₂) ∨ (G.u e₁ = G.v e₂ ∧ G.v e₁ = G.u e₂))) →
    (∀ x : Fin G.numVertices, G.deg x + 1 ≤ k) →
    (∀ S : Finset (Fin G.numVertices),
      3 ≤ S.card → Odd S.card → 2 * G.inducedEdgeCount S ≤ k * (S.card - 1)) →
    G.HasProperEdgeColoring k

theorem main :
    H1 → H2 → OMA.R_wp_goldberg_seymour_conjecture_R1.H2 := by
  intro h1 h2 G k hk hV hE hgreed hpar hdeg hodd
  rcases Nat.even_or_odd G.numVertices with hev | hod
  · exact h2 G k hk hV hev hE hgreed hpar hdeg hodd
  · have h5 : 5 ≤ G.numVertices := by
      rcases hod with ⟨m, hm⟩
      omega
    have hglob : 2 * G.numEdges ≤ k * (G.numVertices - 1) := by
      have hcard : (Finset.univ : Finset (Fin G.numVertices)).card = G.numVertices := by
        rw [Finset.card_univ, Fintype.card_fin]
      have h := hodd Finset.univ (by rw [hcard]; omega) (by rw [hcard]; exact hod)
      rwa [inducedEdgeCount_univ, hcard] at h
    exact h1 G k hk h5 hod hE hglob hgreed hpar hdeg hodd

end OMA.R_wp_goldberg_seymour_conjecture_R1_H2_R1
