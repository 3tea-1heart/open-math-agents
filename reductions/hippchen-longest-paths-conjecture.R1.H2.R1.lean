import OMAReductions.R_hippchen_longest_paths_conjecture_R1

/-!
# Reduction of Hippchen's Longest Paths Conjecture (`k ≥ 7`)

For `k ≥ 7` in the non-trivial counting regime `p.length + q.length + 2 < n + k`, we
unconditionally derive:
- `p.length = q.length`,
- `3 * k + 3 ≤ n`, and
- minimum degree `∀ w : Fin n, k ≤ G.degree w` from `k`-connectivity,

and split the problem into bipartite graphs (`G.Colorable 2`, where extremal tightness is achieved
by complete bipartite graphs) and non-bipartite graphs (`¬ G.Colorable 2`).
-/

namespace OMA.R_hippchen_longest_paths_conjecture_R1_H2_R1

open Classical

private lemma degree_ge_k {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : OMA.S_hippchen_longest_paths_conjecture.IsKConnected G k) (w : Fin n) :
    k ≤ G.degree w := by
  by_contra hlt
  push Not at hlt
  let S : Finset (Fin n) := G.neighborFinset w
  have hScard : S.card < k := by
    simpa [S, SimpleGraph.card_neighborFinset_eq_degree] using hlt
  have hw_not_S : w ∉ S := by
    simp [S, SimpleGraph.mem_neighborFinset]
  have hconn := hG.2 S hScard
  have hex_z : ∃ z : Fin n, z ≠ w ∧ z ∉ S := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ insert w S := by
      intro z _
      rw [Finset.mem_insert]
      by_cases hzw : z = w
      · exact Or.inl hzw
      · exact Or.inr (hall z hzw)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hw_not_S] at hle
    have hkn := hG.1
    omega
  obtain ⟨z, hzw, hz_not_S⟩ := hex_z
  have hw_mem : w ∈ ((S : Set (Fin n))ᶜ) := hw_not_S
  have hz_mem : z ∈ ((S : Set (Fin n))ᶜ) := hz_not_S
  obtain ⟨walk⟩ := hconn ⟨w, hw_mem⟩ ⟨z, hz_mem⟩
  generalize hz_eq : (⟨z, hz_mem⟩ : ↑((S : Set (Fin n))ᶜ)) = zsub at walk
  cases walk with
  | nil =>
    have hEq : z = w := congrArg Subtype.val hz_eq
    exact hzw hEq
  | @cons _ xsub _ hadj _ =>
    have hxS : xsub.val ∈ S := (G.mem_neighborFinset w xsub.val).mpr hadj
    exact xsub.property hxS

/-- Bipartite `k ≥ 7` regime with `p.length = q.length`, `3 * k + 3 ≤ n`, and `δ(G) ≥ k`. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 7 ≤ k → 3 * k + 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    G.Colorable 2 →
    OMA.S_hippchen_longest_paths_conjecture.IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      OMA.S_hippchen_longest_paths_conjecture.IsLongestPath G p →
      OMA.S_hippchen_longest_paths_conjecture.IsLongestPath G q →
      p.length = q.length → 2 * k ≤ p.length →
      p.length + q.length + 2 < n + k → k ≤ (p.support.toFinset ∩ q.support.toFinset).card

/-- Non-bipartite `k ≥ 7` regime with `p.length = q.length`, `3 * k + 3 ≤ n`, and `δ(G) ≥ k`. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 7 ≤ k → 3 * k + 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    ¬ G.Colorable 2 →
    OMA.S_hippchen_longest_paths_conjecture.IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      OMA.S_hippchen_longest_paths_conjecture.IsLongestPath G p →
      OMA.S_hippchen_longest_paths_conjecture.IsLongestPath G q →
      p.length = q.length → 2 * k ≤ p.length →
      p.length + q.length + 2 < n + k → k ≤ (p.support.toFinset ∩ q.support.toFinset).card

theorem main : H1 → H2 → OMA.R_hippchen_longest_paths_conjecture_R1.H2 := by
  intro h1 h2 n k hk7 G hG a b c d p q hp hq hwide hsparse
  have hpq : p.length = q.length := le_antisymm (hq.2 a b p hp.1) (hp.2 c d q hq.1)
  have hn : 3 * k + 3 ≤ n := by omega
  have hdeg : ∀ w : Fin n, k ≤ G.degree w := degree_ge_k hG
  by_cases hbip : G.Colorable 2
  · exact h1 n k hk7 hn G hbip hG hdeg a b c d p q hp hq hpq hwide hsparse
  · exact h2 n k hk7 hn G hbip hG hdeg a b c d p q hp hq hpq hwide hsparse

end OMA.R_hippchen_longest_paths_conjecture_R1_H2_R1
