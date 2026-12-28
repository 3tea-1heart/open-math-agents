import OMAStatements.S_opg_partitioning_edge_connectivity

/-!
# Base-Case Discharge (`a = 0`, `b = 0`, `|V| ≤ 1`), Symmetry (`a ≤ b`), and `a = 1` vs. `a ≥ 2` Split for Partitioning Edge-Connectivity

Unconditionally discharges:
- `a = 0` (take `A = ∅`, `Aᶜ = Set.univ`) and `b = 0` (take `A = Set.univ`, `Aᶜ = ∅`),
- `Fintype.card V ≤ 1` (all vertex pairs are equal, so `A = ∅` works trivially), and
- reduces general `(a, b)` to `a ≤ b` by complementation `A ↦ Aᶜ` (`Aᶜᶜ = A`).

Splits the remaining `1 ≤ a ≤ b` and `2 ≤ |V|` cases into:
- `H1`: `a = 1` (splitting off a `1`-edge-connected spanning subgraph from a `(b + 3)`-edge-connected multigraph);
- `H2`: `2 ≤ a ≤ b` (higher edge-connectivity partitioning).
-/

open OMA.S_opg_partitioning_edge_connectivity

namespace OMA.R_opg_partitioning_edge_connectivity_R3

private lemma edgeConn_zero {V E : Type} (ends : E → Sym2 V) (A : Set E) :
    EdgeConn 0 ends A := fun _ hF => absurd hF (Nat.not_lt_zero _)

private lemma edgeConn_mono {V E : Type} {k₁ k₂ : ℕ} {ends : E → Sym2 V} {A : Set E}
    (hle : k₁ ≤ k₂) (h : EdgeConn k₂ ends A) : EdgeConn k₁ ends A :=
  fun F hF => h F (lt_of_lt_of_le hF hle)

private lemma edgeConn_of_card_le_one {V E : Type} [Fintype V] (k : ℕ) (ends : E → Sym2 V)
    (A : Set E) (h1 : Fintype.card V ≤ 1) : EdgeConn k ends A := by
  intro _ _ x y
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
  rw [Subsingleton.elim x y]

/-- Partitioning a `(b + 3)`-edge-connected multigraph on `|V| ≥ 2` into `1`-edge-connected and
`b`-edge-connected spanning subgraphs (`1 ≤ b`). -/
def H1 : Prop :=
  ∀ (b : ℕ), 1 ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    2 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) → EdgeConn (b + 3) ends Set.univ →
      ∃ A : Set E, EdgeConn 1 ends A ∧ EdgeConn b ends Aᶜ

/-- Higher edge-connectivity partitioning (`2 ≤ a ≤ b`, `|V| ≥ 2`). -/
def H2 : Prop :=
  ∀ (a b : ℕ), 2 ≤ a → a ≤ b → ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    2 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) → EdgeConn (a + b + 2) ends Set.univ →
      ∃ A : Set E, EdgeConn a ends A ∧ EdgeConn b ends Aᶜ

theorem main : H1 → H2 → type_of% @OMA.S_opg_partitioning_edge_connectivity.main := by
  intro h1 h2 a b V E _ _ ends hnl hconn
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨∅, edgeConn_zero ends ∅, by rw [Set.compl_empty]; exact edgeConn_mono (by omega) hconn⟩
  · by_cases hb0 : b = 0
    · subst hb0
      exact ⟨Set.univ, edgeConn_mono (by omega) hconn, by rw [Set.compl_univ]; exact edgeConn_zero ends ∅⟩
    · by_cases hV1 : Fintype.card V ≤ 1
      · exact ⟨∅, edgeConn_of_card_le_one a ends ∅ hV1, edgeConn_of_card_le_one b ends ∅ᶜ hV1⟩
      · have hV2 : 2 ≤ Fintype.card V := by omega
        have hordered : ∀ (a' b' : ℕ), 1 ≤ a' → a' ≤ b' → EdgeConn (a' + b' + 2) ends Set.univ →
            ∃ A : Set E, EdgeConn a' ends A ∧ EdgeConn b' ends Aᶜ := by
          intro a' b' ha'1 hab' hc'
          by_cases ha'eq : a' = 1
          · subst ha'eq
            have heq : 1 + b' + 2 = b' + 3 := by omega
            rw [heq] at hc'
            exact h1 b' (by omega) V E ends hV2 hnl hc'
          · exact h2 a' b' (by omega) hab' V E ends hV2 hnl hc'
        by_cases hab : a ≤ b
        · exact hordered a b (by omega) hab hconn
        · have heq : a + b + 2 = b + a + 2 := by omega
          rw [heq] at hconn
          obtain ⟨A', hA'b, hA'a⟩ := hordered b a (by omega) (by omega) hconn
          exact ⟨A'ᶜ, hA'a, by rwa [compl_compl]⟩

end OMA.R_opg_partitioning_edge_connectivity_R3
