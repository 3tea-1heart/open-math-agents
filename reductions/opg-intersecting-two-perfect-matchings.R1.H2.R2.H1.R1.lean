import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1_H2_R2

namespace OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2_H1_R1
open SimpleGraph Finset
open scoped Classical

/-- Weighted matching bound. Only one matching is requested for each price vector. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ∀ w : Sym2 V → ℤ, (∀ e, 0 ≤ w e) →
      ∃ N : G.Subgraph, N.IsPerfectMatching ∧
        3 * (∑ e, if e ∈ N.edgeSet then w e else 0) ≤ ∑ e, w e

/-- Finite minimax with denominators cleared, independent of graph theory. -/
def H2 : Prop :=
  ∀ (A B : Type) [Finite A] [Fintype B] (L : A → B → ℤ),
    (∀ w : B → ℤ, (∀ b, 0 ≤ w b) → ∃ a, (∑ b, w b * L a b) ≤ 0) →
      ∃ n : ℕ, 0 < n ∧ ∃ p : Fin n → A, ∀ b, (∑ i, L (p i) b) ≤ 0

private lemma cost {B : Type} [Fintype B] (s : Set B) (w : B → ℤ) :
    (∑ b, w b * (3 * (if b ∈ s then 1 else 0) - 1)) =
      3 * (∑ b, if b ∈ s then w b else 0) - ∑ b, w b := by
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  by_cases h : b ∈ s <;> simp [h]
  ring

private lemma frequency {n : ℕ} (q : Fin n → Prop) [DecidablePred q]
    (h : (∑ i, (3 * (if q i then 1 else 0) - 1 : ℤ)) ≤ 0) :
    3 * (univ.filter q).card ≤ n := by
  rw [sum_sub_distrib, ← mul_sum, sum_boole] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast (sub_nonpos.mp h)

theorem main : H1 → H2 → OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2.H1 := by
  intro weighted minimax V _ G _ reg bridges M _
  let A := {N : G.Subgraph // N.IsPerfectMatching}
  let L : A → Sym2 V → ℤ := fun a e => 3 * (if e ∈ a.val.edgeSet then 1 else 0) - 1
  have response : ∀ w : Sym2 V → ℤ, (∀ e, 0 ≤ w e) → ∃ a, (∑ e, w e * L a e) ≤ 0 := by
    intro w hw
    obtain ⟨N,hN,h⟩ := weighted V G reg bridges w hw
    refine ⟨⟨N,hN⟩,?_⟩
    exact (cost N.edgeSet w).trans_le (sub_nonpos.mpr h)
  obtain ⟨n,pos,p,hp⟩ := minimax A (Sym2 V) L response
  refine ⟨n,pos,fun i => (p i).val,fun i => (p i).property,?_⟩
  intro e _
  exact frequency (fun i => e ∈ (p i).val.edgeSet) (hp e)

end OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2_H1_R1

