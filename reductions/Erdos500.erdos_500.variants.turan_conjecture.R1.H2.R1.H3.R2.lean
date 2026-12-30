import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1

/-
# Exact 4-Set Deficit Identity and Minimum-Degree Dichotomy for Turán's `K_4^3` Frontier
(`Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H3`)

Reduces the sole remaining open frontier `R1.H2.R1.H3` of Turán's 5/9 conjecture for `K_4^3`
by proving the exact 4-set double-counting deficit identity unconditionally:

For any `K_4^3`-free 3-uniform hypergraph `H` on `Fin n`, letting `N_k` denote the number of
4-sets `S` with `(H.hypergraphInduce S).card = k`:
1. `N_4 = 0` (`induce_card_le_three`).
2. `(n - 3) * H.card = ∑ S ∈ powersetCard 4, (H.hypergraphInduce S).card` (`sum_induce_card_eq`).
3. `(n - 3) * H.card + (3 * N_0 + 2 * N_1 + N_2) = 3 * n.choose 4` (`deficit_identity`).
4. Since `4 * n.choose 4 = (n - 3) * n.choose 3`, the Turán upper bound
   `H.card ≤ (5 / 9 + ε) * n.choose 3` holds automatically whenever
   `(7 / 9 - 4 * ε) * n.choose 4 ≤ 3 * N_0 + 2 * N_1 + N_2` (`card_le_of_deficit_ge`).

This eliminates all high-deficit hypergraphs (including `N_1 ≥ (7 / 18) * n.choose 4`) and
splits the remaining strictly low-deficit counterexample space losslessly into two independent
minimum-degree regimes:
- `H1`: **High minimum-degree regime** — every vertex has link-graph size at least
  `(5 / 9) * (n - 1).choose 2`.
- `H2`: **Low-degree vertex regime** — some vertex has link-graph size strictly below
  `(5 / 9) * (n - 1).choose 2`.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R2

open Filter Finset
open scoped Classical

/-- High minimum-degree low-deficit regime: no large `K_4^3`-free 3-graph has `N_1 ≥ δ * C(n,4)`,
weighted 4-set deficit `3 N_0 + 2 N_1 + N_2 < (7/9 - 4ε) C(n,4)`, and every vertex degree
at least `(5/9) C(n-1, 2)`. -/
def H1 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    δ * (n.choose 4 : ℝ) ≤
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    3 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 0)).card : ℝ) +
    2 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) +
    ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 2)).card : ℝ) <
      (7 / 9 - 4 * ε) * (n.choose 4 : ℝ) →
    (∀ v : Fin n, (5 / 9 : ℝ) * ((n - 1).choose 2 : ℝ) ≤
      ((H.filter (fun e => v ∈ e)).card : ℝ)) →
    False

/-- Low-degree vertex low-deficit regime: no large `K_4^3`-free 3-graph has `N_1 ≥ δ * C(n,4)`,
weighted 4-set deficit `3 N_0 + 2 N_1 + N_2 < (7/9 - 4ε) C(n,4)`, and a vertex of degree
strictly below `(5/9) C(n-1, 2)`. -/
def H2 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    δ * (n.choose 4 : ℝ) ≤
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    3 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 0)).card : ℝ) +
    2 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) +
    ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 2)).card : ℝ) <
      (7 / 9 - 4 * ε) * (n.choose 4 : ℝ) →
    (∃ v : Fin n, ((H.filter (fun e => v ∈ e)).card : ℝ) <
      (5 / 9 : ℝ) * ((n - 1).choose 2 : ℝ)) →
    False

section Helpers

private lemma four_mul_choose_four (n : ℕ) : 4 * n.choose 4 = (n - 3) * n.choose 3 := by
  have h := Nat.choose_succ_right_eq n 3
  linarith

private lemma induce_card_le_three {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3) (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    {S : Finset (Fin n)} (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4) :
    (H.hypergraphInduce S).card ≤ 3 := by
  have hScard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
  have hsub : H.hypergraphInduce S ⊆ S.powersetCard 3 := by
    intro e he
    rw [Finset.mem_powersetCard]
    have he' := Finset.mem_filter.mp he
    exact ⟨he'.2, (Finset.mem_powersetCard.mp (hH he'.1)).2⟩
  by_contra hgt
  have heq : H.hypergraphInduce S = S.powersetCard 3 := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_powersetCard, hScard]
    have h43 : Nat.choose 4 3 = 4 := by decide
    omega
  apply hfree
  refine ⟨S, hScard, ?_⟩
  rw [← heq]
  exact Finset.filter_subset _ _

private lemma card_superset_four {n : ℕ} {e : Finset (Fin n)} (he : e.card = 3) :
    (((Finset.univ : Finset (Fin n)).powersetCard 4).filter (fun S => e ⊆ S)).card = n - 3 := by
  have himg : ((Finset.univ : Finset (Fin n)).powersetCard 4).filter (fun S => e ⊆ S) =
      (Finset.univ \ e).image (fun v => insert v e) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ]
    constructor
    · rintro ⟨hScard, heS⟩
      have hpos : 0 < (S \ e).card := by
        rw [Finset.card_sdiff_of_subset heS, hScard, he]
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff] at hv
      refine ⟨v, hv.2, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨hv.1, heS⟩
      · rw [Finset.card_insert_of_notMem hv.2, he, hScard]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨by rw [Finset.card_insert_of_notMem hv, he], Finset.subset_insert v e⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, Fintype.card_fin, he]
  · intro v1 hv1 v2 hv2 heq
    dsimp only at heq
    have hv1' : v1 ∉ e := (Finset.mem_sdiff.mp hv1).2
    have hmem : v1 ∈ insert v2 e := by rw [← heq]; exact Finset.mem_insert_self v1 e
    rcases Finset.mem_insert.mp hmem with rfl | h
    · rfl
    · exact False.elim (hv1' h)

private lemma sum_induce_card_eq {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, (H.hypergraphInduce S).card =
      (n - 3) * H.card := by
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, (H.hypergraphInduce S).card
      = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
          ∑ e ∈ H, if e ⊆ S then 1 else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.hypergraphInduce, Finset.card_filter]
    _ = ∑ e ∈ H, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 4,
          if e ⊆ S then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ H, (((Finset.univ : Finset (Fin n)).powersetCard 4).filter (fun S => e ⊆ S)).card := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.card_filter]
    _ = ∑ _e ∈ H, (n - 3) := by
        refine Finset.sum_congr rfl fun e he => card_superset_four (Finset.mem_powersetCard.mp (hH he)).2
    _ = (n - 3) * H.card := by simp [Nat.mul_comm]

end Helpers

/-- Exact 4-set deficit identity for `K_4^3`-free 3-graphs on `Fin n`. -/
theorem deficit_identity {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3) (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    (n - 3) * H.card +
      (3 * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 0)).card +
       2 * (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 1)).card +
       (((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 2)).card) =
      3 * n.choose 4 := by
  let U4 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 4
  have hsum3 : (∑ S ∈ U4, (H.hypergraphInduce S).card) +
      (∑ S ∈ U4, (3 - (H.hypergraphInduce S).card)) = 3 * n.choose 4 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ S ∈ U4, ((H.hypergraphInduce S).card + (3 - (H.hypergraphInduce S).card))
        = ∑ _S ∈ U4, 3 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hle := induce_card_le_three hH hfree hS
          omega
      _ = 3 * U4.card := by simp [Nat.mul_comm]
      _ = 3 * n.choose 4 := by simp [U4]
  have hfib : ∑ S ∈ U4, (3 - (H.hypergraphInduce S).card) =
      ∑ k ∈ Finset.range 4, ∑ S ∈ U4.filter (fun S => (H.hypergraphInduce S).card = k),
        (3 - (H.hypergraphInduce S).card) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro S hS
    rw [Finset.mem_range]
    have hle := induce_card_le_three hH hfree hS
    omega
  have hfib' : ∑ k ∈ Finset.range 4, ∑ S ∈ U4.filter (fun S => (H.hypergraphInduce S).card = k),
        (3 - (H.hypergraphInduce S).card) =
      3 * (U4.filter (fun S => (H.hypergraphInduce S).card = 0)).card +
      2 * (U4.filter (fun S => (H.hypergraphInduce S).card = 1)).card +
      (U4.filter (fun S => (H.hypergraphInduce S).card = 2)).card := by
    have hterm : ∀ k ∈ Finset.range 4,
        ∑ S ∈ U4.filter (fun S => (H.hypergraphInduce S).card = k),
          (3 - (H.hypergraphInduce S).card) =
        (3 - k) * (U4.filter (fun S => (H.hypergraphInduce S).card = k)).card := by
      intro k _
      calc ∑ S ∈ U4.filter (fun S => (H.hypergraphInduce S).card = k),
            (3 - (H.hypergraphInduce S).card)
          = ∑ _S ∈ U4.filter (fun S => (H.hypergraphInduce S).card = k), (3 - k) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [(Finset.mem_filter.mp hS).2]
        _ = (3 - k) * (U4.filter (fun S => (H.hypergraphInduce S).card = k)).card := by
            simp [Nat.mul_comm]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_range_succ]
  rw [sum_induce_card_eq hH, hfib, hfib'] at hsum3
  exact hsum3

/-- Whenever the weighted 4-set deficit is at least `(7/9 - 4ε) C(n,4)` (for `n ≥ 4`),
the Turán density upper bound `H.card ≤ (5/9 + ε) C(n,3)` holds unconditionally. -/
theorem card_le_of_deficit_ge {n : ℕ} {ε : ℝ} {H : Finset (Finset (Fin n))}
    (hn4 : 4 ≤ n) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4)
    (hdef : (7 / 9 - 4 * ε) * (n.choose 4 : ℝ) ≤
      3 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 0)).card : ℝ) +
      2 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) +
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 2)).card : ℝ)) :
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) := by
  have hid : ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) +
      (3 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 0)).card : ℝ) +
       2 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) +
       ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
          (fun S => (H.hypergraphInduce S).card = 2)).card : ℝ)) =
      3 * (n.choose 4 : ℝ) := by
    exact_mod_cast deficit_identity hH hfree
  have hch : 4 * (n.choose 4 : ℝ) = ((n - 3 : ℕ) : ℝ) * (n.choose 3 : ℝ) := by
    exact_mod_cast four_mul_choose_four n
  have hpos : (0 : ℝ) < ((n - 3 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 3 by omega)
  have h1 : ((n - 3 : ℕ) : ℝ) * (H.card : ℝ) ≤ (20 / 9 + 4 * ε) * (n.choose 4 : ℝ) := by linarith
  have h2 : (20 / 9 + 4 * ε) * (n.choose 4 : ℝ) =
      ((n - 3 : ℕ) : ℝ) * ((5 / 9 + ε) * (n.choose 3 : ℝ)) := by
    linear_combination (5 / 9 + ε) * hch
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 ε δ hε hδ
  filter_upwards [h1 ε δ hε hδ, h2 ε δ hε hδ, Filter.eventually_ge_atTop 4] with n h1n h2n hn4
  intro H hH hfree hN1
  by_cases hdef :
      (7 / 9 - 4 * ε) * (n.choose 4 : ℝ) ≤
        3 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
            (fun S => (H.hypergraphInduce S).card = 0)).card : ℝ) +
        2 * ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
            (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) +
        ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
            (fun S => (H.hypergraphInduce S).card = 2)).card : ℝ)
  · exact card_le_of_deficit_ge hn4 hH hfree hdef
  · have hlt := lt_of_not_ge hdef
    by_cases hdeg : ∀ v : Fin n, (5 / 9 : ℝ) * ((n - 1).choose 2 : ℝ) ≤
        ((H.filter (fun e => v ∈ e)).card : ℝ)
    · exact False.elim (h1n H hH hfree hN1 hlt hdeg)
    · push Not at hdeg
      exact False.elim (h2n H hH hfree hN1 hlt hdeg)

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R2
