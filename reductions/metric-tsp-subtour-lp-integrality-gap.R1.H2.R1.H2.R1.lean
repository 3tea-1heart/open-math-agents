import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1

-- Reduction metric-tsp-subtour-lp-integrality-gap.R1.H2.R1.H2.R1
-- Credit: @iKzN

namespace OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1
open Finset Filter OMA.S_metric_tsp_subtour_lp_integrality_gap
open Set (extremePoints)
open scoped Topology
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1 (edge_upper)

/-- A non-half-integral fractional 2-matching admits a degree-preserving
direction supported entirely on edges strictly between zero and one. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ x : Sym2 (Fin n) → ℝ, IsSubtourFeasible n x →
    (∃ e ∈ completeEdges n, ∀ k : ℕ, 2 * x e ≠ k) →
    ∃ d : Sym2 (Fin n) → ℝ, d ≠ 0 ∧
      (∀ e, d e ≠ 0 → e ∈ completeEdges n ∧ 0 < x e ∧ x e < 1) ∧
      ∀ v, ∑ e ∈ cut n {v}, d e = 0

/-- Extremality forces a tight cut detecting any such direction. The two
internal edge sets and the cut each contain at least two fractional edges. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ x ∈ extremePoints ℝ {y : Sym2 (Fin n) → ℝ | IsSubtourFeasible n y ∧
      ∀ e ∉ completeEdges n, y e = 0},
    ∀ d : Sym2 (Fin n) → ℝ, d ≠ 0 →
      (∀ e, d e ≠ 0 → e ∈ completeEdges n ∧ 0 < x e ∧ x e < 1) →
      (∀ v, ∑ e ∈ cut n {v}, d e = 0) →
    let F (A : Finset (Sym2 (Fin n))) := A.filter fun e => 0 < x e ∧ x e < 1
    let I (S : Finset (Fin n)) := (completeEdges n).filter fun e =>
      (S.filter fun v => v ∈ e).card = 2
    ∃ S : Finset (Fin n), 3 ≤ S.card ∧ 3 ≤ Sᶜ.card ∧
      (∑ e ∈ cut n S, x e) = 2 ∧ (∑ e ∈ cut n S, d e) ≠ 0 ∧
      2 ≤ (F (I S)).card ∧ 2 ≤ (F (cut n S)).card ∧ 2 ≤ (F (I Sᶜ)).card

/-- It suffices to bound the cost on a split into three blocks of
fractional edges, certified by a tight cut of the subtour LP. -/
def H3 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ c ∈ extremePoints ℝ {d : Sym2 (Fin n) → ℝ | IsMetricCost n d ∧
      (∀ e, d e ≤ 1) ∧ (∀ e ∉ completeEdges n, d e = 0) ∧
      ∀ T : Finset (Sym2 (Fin n)),
        (∃ (a : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk a a),
          p.IsHamiltonianCycle ∧ T = p.edges.toFinset) → 1 ≤ ∑ e ∈ T, d e},
    ∀ x ∈ extremePoints ℝ {y : Sym2 (Fin n) → ℝ | IsSubtourFeasible n y ∧
      ∀ e ∉ completeEdges n, y e = 0},
    (∃ e ∈ completeEdges n, ∀ k : ℕ, 2 * x e ≠ k) →
    let F (A : Finset (Sym2 (Fin n))) := A.filter fun e => 0 < x e ∧ x e < 1
    let I (S : Finset (Fin n)) := (completeEdges n).filter fun e =>
      (S.filter fun v => v ∈ e).card = 2
    ∀ S : Finset (Fin n), 3 ≤ S.card → 3 ≤ Sᶜ.card →
      (∑ e ∈ cut n S, x e) = 2 →
      2 ≤ (F (I S)).card → 2 ≤ (F (cut n S)).card → 2 ≤ (F (I Sᶜ)).card →
      3 / 4 ≤ ∑ e ∈ completeEdges n, c e * x e

variable {n : ℕ}

/-- The nonintegral part of an integral mass has integral mass too.
In particular, two fractional edges together must carry exactly one. -/
lemma fractional_mass {x : Sym2 (Fin n) → ℝ} (A : Finset (Sym2 (Fin n)))
    (bounds : ∀ e ∈ A, 0 ≤ x e ∧ x e ≤ 1) (k : ℤ)
    (total : ∑ e ∈ A, x e = k) :
    let F := A.filter fun e => 0 < x e ∧ x e < 1
    F.Nonempty → 2 ≤ F.card ∧ (F.card = 2 → ∑ e ∈ F, x e = 1) := by
  intro F ne
  let U := A.filter fun e => x e = 1
  have eq : ∑ e ∈ F, x e = ((k - (U.card : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [eq_sub_iff_add_eq, ← total]
    have count : (U.card : ℝ) = ∑ _e ∈ U, (1 : ℝ) := by simp
    rw [count]
    unfold F U
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    obtain ⟨hl, hu⟩ := bounds e he
    split_ifs <;> grind
  have lower : (0 : ℝ) < ∑ e ∈ F, x e :=
    sum_pos (fun e h => (mem_filter.mp h).2.1) ne
  have upper : ∑ e ∈ F, x e < (F.card : ℝ) := by
    simpa using sum_lt_sum_of_nonempty ne
      (f := x) (g := fun _ => (1 : ℝ)) (fun e h => (mem_filter.mp h).2.2)
  rw [eq] at lower upper
  have pos : (0 : ℤ) < k - (U.card : ℤ) := by exact_mod_cast lower
  have lt : k - (U.card : ℤ) < (F.card : ℤ) := by exact_mod_cast upper
  refine ⟨by omega, fun h => ?_⟩
  rw [eq, show k - (U.card : ℤ) = 1 by omega, Int.cast_one]

lemma endpoints {e : Sym2 (Fin n)} (he : e ∈ completeEdges n) :
    (univ.filter fun v => v ∈ e).card = 2 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have h := (SimpleGraph.top_adj u v).mp (SimpleGraph.mem_edgeFinset.mp he)
    rw [show (univ.filter fun z => z ∈ s(u,v)) = {u,v} by
      ext z
      simp [Sym2.mem_iff]]
    simp [h]

lemma incidence (S : Finset (Fin n)) (z : Sym2 (Fin n) → ℝ) :
    (∑ v ∈ S, ∑ e ∈ cut n {v}, z e) =
      ∑ e ∈ completeEdges n, ((S.filter fun v => v ∈ e).card : ℝ) * z e := by
  simp only [cut, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_boole, sum_mul]
  apply sum_congr rfl
  intro v _
  by_cases h : v ∈ e <;> simp [Finset.filter_singleton, h]

theorem main : H1 → H2 → H3 → OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1.H2 := by
  intro dir splitCut bound n hn c hc x hx frac
  obtain ⟨d, nd, supp, bal⟩ := dir n hn x hx.1.1 frac
  obtain ⟨S, hs, ht, tight, _, l, m, r⟩ := splitCut n hn x hx d nd supp bal
  have hn6 : 6 ≤ n := by
    have eq := card_add_card_compl S
    rw [Fintype.card_fin] at eq
    omega
  exact bound n hn6 c hc x hx frac S hs ht tight l m r

end OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1
