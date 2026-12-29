import OMAStatements.S_wp_oberwolfach_problem

/-!
# Base-Case Discharge (`n ≤ 3`), Disconnected Order Bound (`7 ≤ n`), and Walecki vs. Multi-Cycle Split for the Oberwolfach Problem

Unconditionally establishes:
- `n = 1` is impossible for a 2-regular simple graph (`G.degree 0 < 1 < 2`);
- `n = 3` is solved directly (`G = K₃`, decomposed by the single identity copy `m = 1, σ 0 = 1`);
- every disconnected 2-regular graph on an odd number `n` of vertices has `7 ≤ n` (each connected
  component contains a vertex and its two distinct neighbors, so `≥ 3` vertices; two distinct
  components give `6 ≤ n`, and `Odd n` forces `7 ≤ n`).

Splits the remaining `5 ≤ n` odd cases into:
- `H1`: connected 2-regular graphs (`G.Connected`, single Hamilton cycle — Walecki's theorem);
- `H2`: disconnected 2-regular graphs (`¬ G.Connected`, `7 ≤ n`, multi-cycle Oberwolfach problem).
-/

open OMA.S_wp_oberwolfach_problem

namespace OMA.R_wp_oberwolfach_problem_R2

open Classical

private lemma three_le_card_component_supp {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 2) (C : G.ConnectedComponent) :
    3 ≤ C.supp.ncard := by
  obtain ⟨v, hv⟩ := C.exists_rep
  have hv_not : v ∉ G.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
  have hsub : ((insert v (G.neighborFinset v) : Finset (Fin n)) : Set (Fin n)) ⊆ C.supp := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw
    rcases hw with rfl | hadj
    · exact hv
    · have hEq : G.connectedComponentMk w = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr ⟨SimpleGraph.Walk.cons hadj.symm .nil⟩
      exact hEq.trans hv
  have hle := Set.ncard_le_ncard hsub (Set.toFinite C.supp)
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hv_not,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg v] at hle
  omega

private lemma seven_le_of_not_connected {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hodd : Odd n) (hdeg : ∀ v, G.degree v = 2) (h5 : 5 ≤ n) (hnc : ¬ G.Connected) :
    7 ≤ n := by
  have hneV : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hex_disj : ∃ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ := by
    by_contra hall
    push Not at hall
    apply hnc
    refine SimpleGraph.Connected.mk fun u v => ?_
    exact SimpleGraph.ConnectedComponent.exact (hall (G.connectedComponentMk u) (G.connectedComponentMk v))
  obtain ⟨C₁, C₂, hne⟩ := hex_disj
  have hdisj : Disjoint C₁.supp C₂.supp := by
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  have h1 : 3 ≤ C₁.supp.ncard := three_le_card_component_supp hdeg C₁
  have h2 : 3 ≤ C₂.supp.ncard := three_le_card_component_supp hdeg C₂
  have hunion : (C₁.supp ∪ C₂.supp).ncard = C₁.supp.ncard + C₂.supp.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hle : (C₁.supp ∪ C₂.supp).ncard ≤ n := by
    have h := Set.ncard_le_ncard (Set.subset_univ (C₁.supp ∪ C₂.supp)) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rcases hodd with ⟨k, hk⟩
  omega

private lemma case_n_three (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 2) :
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin 3)),
      ∀ u v : Fin 3, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v) := by
  refine ⟨1, fun _ => Equiv.refl (Fin 3), fun u v huv => ?_⟩
  refine ⟨0, ?_, fun i _ => Fin.ext (by omega)⟩
  change G.Adj u v
  have hu_not : u ∉ G.neighborFinset u := by simp [SimpleGraph.mem_neighborFinset]
  have hcard : (insert u (G.neighborFinset u)).card = 3 := by
    rw [Finset.card_insert_of_notMem hu_not, SimpleGraph.card_neighborFinset_eq_degree, hdeg u]
  have huniv : insert u (G.neighborFinset u) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
  have hv_mem : v ∈ insert u (G.neighborFinset u) := by rw [huniv]; exact Finset.mem_univ v
  rcases Finset.mem_insert.mp hv_mem with rfl | hvN
  · exact absurd rfl huv
  · exact (G.mem_neighborFinset u v).mp hvN

/-- Connected 2-regular graphs (`G.Connected`, single Hamilton cycle `C_n`, `5 ≤ n`, odd) — Walecki's theorem. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    5 ≤ n → Odd n → G.Connected → (∀ v, G.degree v = 2) →
      ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
        ∀ u v : Fin n, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v)

/-- Disconnected 2-regular graphs (`¬ G.Connected`, `7 ≤ n`, odd, excluding `{4, 5}` and `{3, 3, 5}`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    7 ≤ n → Odd n → ¬ G.Connected → (∀ v, G.degree v = 2) →
    componentSizes G ≠ {4, 5} → componentSizes G ≠ {3, 3, 5} →
      ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
        ∀ u v : Fin n, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v)

theorem main : H1 → H2 → type_of% @OMA.S_wp_oberwolfach_problem.main := by
  intro h1 h2 n G _ hodd hdeg h45 h335
  by_cases hn5 : 5 ≤ n
  · by_cases hconn : G.Connected
    · exact h1 n G hn5 hodd hconn hdeg
    · have h7 : 7 ≤ n := seven_le_of_not_connected hodd hdeg hn5 hconn
      exact h2 n G h7 hodd hconn hdeg h45 h335
  · have hn_cases : n = 1 ∨ n = 3 := by
      rcases hodd with ⟨k, hk⟩
      omega
    rcases hn_cases with rfl | rfl
    · exfalso
      have h0 := hdeg ⟨0, by decide⟩
      have hlt := G.degree_lt_card_verts ⟨0, by decide⟩
      rw [Fintype.card_fin] at hlt
      omega
    · exact case_n_three G hdeg

end OMA.R_wp_oberwolfach_problem_R2
