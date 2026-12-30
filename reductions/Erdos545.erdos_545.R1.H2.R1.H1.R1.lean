import OMAReductions.R_Erdos545_erdos_545_R1_H2_R1

/-
# Complement-Edge Normalization and Universal-Vertex Split for `Erdos545.erdos_545.R1.H2.R1.H1`

Reduces the spanning `(n + 1)`-vertex high-minimum-degree frontier
(`Erdos545.erdos_545.R1.H2.R1.H1`) of Erdős Problem 545 by proving unconditionally:

1. **Elimination of `t = n - 1` (`t_add_two_le_n`)**: by handshaking,
   `(n + 1)(t + 1) ≤ ∑ v, deg_G(v) = n(n - 1) + 2t`, which forces `t + 2 ≤ n`.
2. **Exact complement edge count (`compl_edgeSet_ncard`)**: `Gᶜ` has exactly `n - t` edges.
3. **Complement max-degree bound (`compl_degree_lt`)**: `∀ v, deg_{Gᶜ}(v) < n - t` (so `Gᶜ`
   is never a star `K_{1, n - t}`).
4. **Universal-vertex lower bound (`universal_vertex_card_ge`)**: at least `2t + 1 - n`
   vertices of `G` have full degree `n` (i.e. are isolated in `Gᶜ`).

This splits `Erdos545.erdos_545.R1.H2.R1.H1` into two independent regimes (both equipped with
`t + 2 ≤ n`, `Gᶜ.edgeSet.ncard = n - t`, and `∀ v, Gᶜ.degree v < n - t`):
- `H1`: **Nearly complete / universal-vertex regime (`n ≤ 2 * t`)**, where `G` has at least
  `2t + 1 - n ≥ 1` universal vertices (degree `n`) and `Gᶜ` has `n - t ≤ n / 2` edges.
- `H2`: **Lower-`t` spanning regime (`2 * t < n`)**, where `t < n / 2` and `t + 2 ≤ n`.
-/

namespace OMA.R_Erdos545_erdos_545_R1_H2_R1_H1_R1

open Filter SimpleGraph Finset
open scoped Classical

/-- Nearly complete spanning `(n + 1)`-vertex regime (`n ≤ 2 * t`, `t + 2 ≤ n`):
`Gᶜ` has `n - t` edges with max degree `< n - t`, and `G` has at least `2t + 1 - n ≥ 1`
universal vertices of degree `n`. -/
def H1 : Prop :=
  ∀ᶠ edges : ℕ in atTop, ∀ n t : ℕ, t + 2 ≤ n → n ≤ 2 * t → edges = n.choose 2 + t →
    ∀ graph : SimpleGraph (Fin (n + 1)),
      (∀ vertex, t < graph.degree vertex) →
      graph.edgeSet.ncard = edges →
      graphᶜ.edgeSet.ncard = n - t →
      (∀ vertex, graphᶜ.degree vertex < n - t) →
      2 * t + 1 - n ≤ (Finset.univ.filter (fun v : Fin (n + 1) => graph.degree v = n)).card →
      diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)

/-- Lower-`t` spanning `(n + 1)`-vertex regime (`2 * t < n`, `t + 2 ≤ n`):
`Gᶜ` has `n - t` edges with max degree `< n - t`. -/
def H2 : Prop :=
  ∀ᶠ edges : ℕ in atTop, ∀ n t : ℕ, t + 2 ≤ n → 2 * t < n → edges = n.choose 2 + t →
    ∀ graph : SimpleGraph (Fin (n + 1)),
      (∀ vertex, t < graph.degree vertex) →
      graph.edgeSet.ncard = edges →
      graphᶜ.edgeSet.ncard = n - t →
      (∀ vertex, graphᶜ.degree vertex < n - t) →
      diagonalGraphRamsey graph ≤ diagonalGraphRamsey (Erdos545.knPlusTEdges n t)

section Helpers

private lemma edgeSet_ncard_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma sum_degrees_eq_two_mul_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ v : V, G.degree v = 2 * G.edgeSet.ncard := by
  rw [edgeSet_ncard_eq_card, G.sum_degrees_eq_twice_card_edges]

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

end Helpers

/-- In any simple graph on `Fin (n + 1)`, `deg_G(v) + deg_{Gᶜ}(v) = n`. -/
theorem degree_add_compl_degree {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    G.degree v + Gᶜ.degree v = n := by
  rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj] at hw1 hw2
    exact hw2.2 hw1
  have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · exact h.ne.symm
      · exact hne.symm
    · intro hne
      by_cases h : G.Adj v w
      · exact Or.inl h
      · exact Or.inr ⟨hne.symm, h⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Handshaking eliminates `t = n - 1`: if `G` on `n + 1` vertices has `n.choose 2 + t` edges
(`t < n`) and every vertex has degree `> t`, then `t + 2 ≤ n`. -/
theorem t_add_two_le_n {n t : ℕ} (htn : t < n) (G : SimpleGraph (Fin (n + 1)))
    (hdeg : ∀ v, t < G.degree v) (hedge : G.edgeSet.ncard = n.choose 2 + t) :
    t + 2 ≤ n := by
  have hsum : (n + 1) * (t + 1) ≤ ∑ v : Fin (n + 1), G.degree v := by
    calc (n + 1) * (t + 1)
        = ∑ _v : Fin (n + 1), (t + 1) := by simp
      _ ≤ ∑ v : Fin (n + 1), G.degree v := Finset.sum_le_sum fun v _ => hdeg v
  rw [sum_degrees_eq_two_mul_ncard, hedge] at hsum
  have hch := two_mul_choose_two n
  have hn1 : 1 ≤ n := by omega
  have hmul : n * (n - 1) + n = n * n := by
    calc n * (n - 1) + n = n * (n - 1 + 1) := by ring
      _ = n * n := by rw [Nat.sub_add_cancel hn1]
  nlinarith

/-- Exact complement edge count: `G` on `n + 1` vertices with `n.choose 2 + t` edges (`t < n`)
has `Gᶜ.edgeSet.ncard = n - t`. -/
theorem compl_edgeSet_ncard {n t : ℕ} (htn : t < n) (G : SimpleGraph (Fin (n + 1)))
    (hedge : G.edgeSet.ncard = n.choose 2 + t) :
    Gᶜ.edgeSet.ncard = n - t := by
  have hsum : ∑ v : Fin (n + 1), (G.degree v + Gᶜ.degree v) = (n + 1) * n := by
    calc ∑ v : Fin (n + 1), (G.degree v + Gᶜ.degree v)
        = ∑ _v : Fin (n + 1), n := Finset.sum_congr rfl fun v _ => degree_add_compl_degree G v
      _ = (n + 1) * n := by simp
  rw [Finset.sum_add_distrib, sum_degrees_eq_two_mul_ncard G, sum_degrees_eq_two_mul_ncard Gᶜ,
    hedge] at hsum
  have hch := two_mul_choose_two n
  have hn1 : 1 ≤ n := by omega
  have hmul : n * (n - 1) + 2 * n = (n + 1) * n := by
    have : n - 1 + 1 = n := Nat.sub_add_cancel hn1
    nlinarith
  omega

/-- Complement max-degree bound: `∀ v, deg_{Gᶜ}(v) < n - t`. -/
theorem compl_degree_lt {n t : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (hdeg : ∀ v, t < G.degree v) (v : Fin (n + 1)) :
    Gᶜ.degree v < n - t := by
  have h1 := degree_add_compl_degree G v
  have h2 := hdeg v
  omega

/-- Universal-vertex lower bound: `G` on `n + 1` vertices with `n - t` missing edges
has at least `2t + 1 - n` vertices of full degree `n`. -/
theorem universal_vertex_card_ge {n t : ℕ} (htn : t < n) (G : SimpleGraph (Fin (n + 1)))
    (hedge : G.edgeSet.ncard = n.choose 2 + t) :
    2 * t + 1 - n ≤ (Finset.univ.filter (fun v : Fin (n + 1) => G.degree v = n)).card := by
  let U := Finset.univ.filter (fun v : Fin (n + 1) => G.degree v = n)
  let N := Finset.univ.filter (fun v : Fin (n + 1) => ¬ G.degree v = n)
  have hdisj : Disjoint U N := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
  have hunion : U ∪ N = Finset.univ := by
    ext v
    simp only [U, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (G.degree v = n)
  have hsplit : U.card + N.card = n + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hNle : N.card ≤ 2 * (n - t) := by
    calc N.card
        = ∑ _v ∈ N, 1 := by simp
      _ ≤ ∑ v ∈ N, Gᶜ.degree v := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hne : G.degree v ≠ n := (Finset.mem_filter.mp hv).2
          have hadd := degree_add_compl_degree G v
          omega
      _ ≤ ∑ v : Fin (n + 1), Gᶜ.degree v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 2 * Gᶜ.edgeSet.ncard := sum_degrees_eq_two_mul_ncard Gᶜ
      _ = 2 * (n - t) := by rw [compl_edgeSet_ncard htn G hedge]
  change 2 * t + 1 - n ≤ U.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos545_erdos_545_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with edges h1e h2e
  intro n t htn hedge_eq vertices hvn _hv2m graph hdeg hedge
  subst hvn
  have hedge' : graph.edgeSet.ncard = n.choose 2 + t := hedge.trans hedge_eq
  have ht2 : t + 2 ≤ n := t_add_two_le_n htn graph hdeg hedge'
  have hcompl_e : graphᶜ.edgeSet.ncard = n - t := compl_edgeSet_ncard htn graph hedge'
  have hcompl_d : ∀ v, graphᶜ.degree v < n - t := compl_degree_lt graph hdeg
  by_cases hnt : n ≤ 2 * t
  · exact h1e n t ht2 hnt hedge_eq graph hdeg hedge hcompl_e hcompl_d
      (universal_vertex_card_ge htn graph hedge')
  · exact h2e n t ht2 (by omega) hedge_eq graph hdeg hedge hcompl_e hcompl_d

end OMA.R_Erdos545_erdos_545_R1_H2_R1_H1_R1
