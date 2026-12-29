import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1

-- Step metric-tsp-subtour-lp-integrality-gap.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction metric-tsp-subtour-lp-integrality-gap.R1.H2.R1.H2.R1
-- Credit: @ordinarybob

/-!
# Tight-cut detection and three-block fractional split for subtour LP extreme points

Given an extreme point `x` of the subtour-elimination LP and a nonzero degree-preserving direction
`d` supported on edges `e ∈ completeEdges n` with `0 < x e < 1`:

1. Extremality of `x` forces a proper nonempty tight cut `S` (`∑_{cut n S} x = 2`) with
   `∑_{cut n S} d ≠ 0`; otherwise `x ± ε • d` are both feasible for sufficiently small `ε > 0`.
2. The vertex-incidence identity gives `2 * ∑_{I S} z + ∑_{cut n S} z = ∑_{v ∈ S} ∑_{cut n {v}} z`,
   and similarly for `Sᶜ` using `cut n Sᶜ = cut n S`.
3. Applying this to `z = d` shows `I S`, `cut n S`, and `I Sᶜ` each contain at least one edge of
   `supp d` (hence a fractional edge); applying it to `z = x` shows all three have integral total
   `x`-mass, so `fractional_mass` yields at least 2 fractional edges in each block.
4. Since a vertex set of size `≤ 2` spans at most 1 edge in `completeEdges n`, `2 ≤ (F (I S)).card`
   and `2 ≤ (F (I Sᶜ)).card` immediately force `3 ≤ S.card` and `3 ≤ Sᶜ.card`.
-/

namespace MetricTspH2

open Finset Filter OMA.S_metric_tsp_subtour_lp_integrality_gap
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1 (edge_upper)
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1 (fractional_mass endpoints incidence)
open Set (extremePoints)
open scoped Topology

private lemma cut_compl_eq {n : ℕ} (S : Finset (Fin n)) : cut n Sᶜ = cut n S := by
  ext e
  simp only [cut, Finset.mem_filter]
  refine and_congr_right fun he => ?_
  have h2 := endpoints he
  have hdisj : Disjoint (S.filter fun v => v ∈ e) (Sᶜ.filter fun v => v ∈ e) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
  have hunion : (S.filter fun v => v ∈ e) ∪ (Sᶜ.filter fun v => v ∈ e) =
      Finset.univ.filter fun v => v ∈ e := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    tauto
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, h2] at hsum
  omega

private lemma handshake {n : ℕ} (S : Finset (Fin n)) (z : Sym2 (Fin n) → ℝ) :
    let I := (completeEdges n).filter fun e => (S.filter fun v => v ∈ e).card = 2
    (∑ v ∈ S, ∑ e ∈ cut n {v}, z e) = 2 * (∑ e ∈ I, z e) + ∑ e ∈ cut n S, z e := by
  intro I
  rw [incidence S z]
  have hI : 2 * (∑ e ∈ I, z e) =
      ∑ e ∈ completeEdges n, if (S.filter fun v => v ∈ e).card = 2 then 2 * z e else 0 := by
    rw [Finset.mul_sum, Finset.sum_filter]
  have hC : (∑ e ∈ cut n S, z e) =
      ∑ e ∈ completeEdges n, if (S.filter fun v => v ∈ e).card = 1 then z e else 0 := by
    rw [cut, Finset.sum_filter]
  rw [hI, hC, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hle : (S.filter fun v => v ∈ e).card ≤ 2 := by
    rw [← endpoints he]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
  have hc : (S.filter fun v => v ∈ e).card = 0 ∨ (S.filter fun v => v ∈ e).card = 1 ∨
      (S.filter fun v => v ∈ e).card = 2 := by omega
  rcases hc with h | h | h <;> simp [h]

private lemma card_internal_le_one_of_card_le_two {n : ℕ} (S : Finset (Fin n))
    (hS : S.card ≤ 2) :
    ((completeEdges n).filter fun e => (S.filter fun v => v ∈ e).card = 2).card ≤ 1 := by
  let I := (completeEdges n).filter fun e => (S.filter fun v => v ∈ e).card = 2
  by_cases hne : I.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    have hsub : I ⊆ {e₀} := by
      intro e he
      rw [Finset.mem_singleton]
      have hsub0 : S.filter (fun v => v ∈ e₀) = S := by
        have hle := Finset.card_le_card (Finset.filter_subset (fun v => v ∈ e₀) S)
        have hc0 : (S.filter fun v => v ∈ e₀).card = 2 := (Finset.mem_filter.mp he₀).2
        exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hsub1 : S.filter (fun v => v ∈ e) = S := by
        have hc1 : (S.filter fun v => v ∈ e).card = 2 := (Finset.mem_filter.mp he).2
        exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hS2 : S.card = 2 := by
        rw [← hsub0]; exact (Finset.mem_filter.mp he₀).2
      obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp hS2
      have hu0 : u ∈ e₀ := (Finset.mem_filter.mp (hsub0.symm ▸ hSuv.symm ▸ Finset.mem_insert_self u {v})).2
      have hv0 : v ∈ e₀ := (Finset.mem_filter.mp (hsub0.symm ▸ hSuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      have hu1 : u ∈ e := (Finset.mem_filter.mp (hsub1.symm ▸ hSuv.symm ▸ Finset.mem_insert_self u {v})).2
      have hv1 : v ∈ e := (Finset.mem_filter.mp (hsub1.symm ▸ hSuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      have he0_eq : e₀ = s(u, v) := by
        induction e₀ using Sym2.inductionOn with
        | _ a b =>
          rw [Sym2.mem_iff] at hu0 hv0
          rcases hu0 with rfl | rfl <;> rcases hv0 with rfl | rfl
          · exact absurd rfl huv
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv
      have he1_eq : e = s(u, v) := by
        induction e using Sym2.inductionOn with
        | _ a b =>
          rw [Sym2.mem_iff] at hu1 hv1
          rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
          · exact absurd rfl huv
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl huv
      exact he1_eq.trans he0_eq.symm
    exact (Finset.card_le_card hsub).trans (by simp)
  · change I.card ≤ 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem main_H2 :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H2 := by
  classical
  intro n hn x hx d hd_ne hd_supp hd_bal
  let P : Set (Sym2 (Fin n) → ℝ) :=
    {y | IsSubtourFeasible n y ∧ ∀ e ∉ completeEdges n, y e = 0}
  have hxP : x ∈ P := hx.1
  have hxF : IsSubtourFeasible n x := hxP.1
  have hx0 : ∀ e ∉ completeEdges n, x e = 0 := hxP.2
  have hd0 : ∀ e ∉ completeEdges n, d e = 0 := fun e he => by
    by_contra hne; exact he (hd_supp e hne).1
  -- Step 1: Find a proper nonempty tight cut `S` with `∑ e ∈ cut n S, d e ≠ 0`
  have hex_S : ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      (∑ e ∈ cut n S, x e) = 2 ∧ (∑ e ∈ cut n S, d e) ≠ 0 := by
    by_contra hno
    push Not at hno
    have hev_edge : ∀ e ∈ completeEdges n, ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ x e + t * d e := by
      intro e he
      by_cases hde : d e = 0
      · exact Eventually.of_forall fun t => by rw [hde, mul_zero, add_zero]; exact hxF.2.2 e he
      · have hpos : 0 < x e := (hd_supp e hde).2.1
        have hcont : ContinuousAt (fun t : ℝ => x e + t * d e) 0 := by fun_prop
        exact (hcont.tendsto.eventually (lt_mem_nhds (by simpa using hpos))).mono fun _ ht => ht.le
    have hev_cut : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        ∀ᶠ t : ℝ in 𝓝 0, 2 ≤ ∑ e ∈ cut n S, (x e + t * d e) := by
      intro S hSne hSuniv
      have hge : 2 ≤ ∑ e ∈ cut n S, x e := hxF.2.1 S hSne hSuniv
      rcases hge.eq_or_lt with heq | hlt
      · have hdS : ∑ e ∈ cut n S, d e = 0 := hno S hSne hSuniv heq.symm
        refine Eventually.of_forall fun t => ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdS, mul_zero, add_zero, ← heq]
      · have hcont : ContinuousAt (fun t : ℝ => ∑ e ∈ cut n S, (x e + t * d e)) 0 := by fun_prop
        have hval : (2 : ℝ) < ∑ e ∈ cut n S, (x e + (0 : ℝ) * d e) := by simpa using hlt
        exact (hcont.tendsto.eventually (lt_mem_nhds hval)).mono fun _ ht => ht.le
    have hev_all_edges : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ completeEdges n, 0 ≤ x e + t * d e :=
      Filter.eventually_all.mpr fun e => by
        by_cases he : e ∈ completeEdges n
        · exact (hev_edge e he).mono fun t ht _ => ht
        · exact Eventually.of_forall fun _ h => absurd h he
    have hev_all_cuts : ∀ᶠ t : ℝ in 𝓝 0,
        ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
          2 ≤ ∑ e ∈ cut n S, (x e + t * d e) :=
      Filter.eventually_all.mpr fun S => by
        by_cases hS : S.Nonempty ∧ S ≠ Finset.univ
        · exact (hev_cut S hS.1 hS.2).mono fun t ht _ _ => ht
        · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hS
    have hev_mem : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ P := by
      filter_upwards [hev_all_edges, hev_all_cuts] with t hE hC
      refine ⟨⟨fun v => ?_, fun S h1 h2 => ?_, fun e he => hE e he⟩, fun e he => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hxF.1 v, hd_bal v, mul_zero, add_zero]
      · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hC S h1 h2
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx0 e he, hd0 e he, mul_zero, add_zero]
    have hev_neg : ∀ᶠ t : ℝ in 𝓝 0, x + (-t) • d ∈ P :=
      (continuous_neg.tendsto (0 : ℝ)).eventually (by simpa using hev_mem)
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht_pos, hplus, hminus⟩ :=
      (hpos_ev.and ((hev_mem.and hev_neg).filter_mono nhdsWithin_le_nhds)).exists
    have hseg : x ∈ openSegment ℝ (x + t • d) (x + (-t) • d) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have heq_pts : x + t • d = x + (-t) • d := by
      have hseg2 : x ∈ openSegment ℝ (x + (-t) • d) (x + t • d) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h1 := hx.2 hplus hminus hseg
      have h2 := hx.2 hminus hplus hseg2
      exact h1.trans h2.symm
    apply hd_ne
    ext e
    have he : x e + t * d e = x e + (-t) * d e := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun heq_pts e
    have hmul : (2 * t) * d e = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
  obtain ⟨S, _, _, htight, hd_cut⟩ := hex_S
  let F (A : Finset (Sym2 (Fin n))) := A.filter fun e => 0 < x e ∧ x e < 1
  let I (T : Finset (Fin n)) := (completeEdges n).filter fun e =>
    (T.filter fun v => v ∈ e).card = 2
  have hbounds : ∀ A : Finset (Sym2 (Fin n)), A ⊆ completeEdges n →
      ∀ e ∈ A, 0 ≤ x e ∧ x e ≤ 1 :=
    fun _ hA e he => ⟨hxF.2.2 e (hA he), edge_upper hn hxF e (hA he)⟩
  -- Helper: nonzero `d`-sum implies nonempty fractional edges
  have hfrac_of_d : ∀ A : Finset (Sym2 (Fin n)), (∑ e ∈ A, d e) ≠ 0 → (F A).Nonempty := by
    intro A hne
    by_contra hemp
    apply hne
    apply Finset.sum_eq_zero
    intro e he
    by_contra hde
    have hmem : e ∈ F A := Finset.mem_filter.mpr ⟨he, (hd_supp e hde).2⟩
    exact hemp ⟨e, hmem⟩
  -- Block 1: `cut n S`
  have hF_cut : 2 ≤ (F (cut n S)).card :=
    (fractional_mass (cut n S) (hbounds _ (Finset.filter_subset _ _)) 2
      (by simpa using htight) (hfrac_of_d _ hd_cut)).1
  -- Block 2: `I S`
  have hhand_x_S := handshake S x
  have hhand_d_S := handshake S d
  have hIS_x : ∑ e ∈ I S, x e = (((S.card : ℤ) - 1 : ℤ) : ℝ) := by
    have hsum_deg : ∑ v ∈ S, ∑ e ∈ cut n {v}, x e = 2 * (S.card : ℝ) := by
      simp [hxF.1, mul_comm]
    dsimp only at hhand_x_S
    rw [hsum_deg, htight] at hhand_x_S
    push_cast
    linarith
  have hIS_d : ∑ e ∈ I S, d e ≠ 0 := by
    have hsum_deg : ∑ v ∈ S, ∑ e ∈ cut n {v}, d e = 0 := by
      simp [hd_bal]
    dsimp only at hhand_d_S
    rw [hsum_deg] at hhand_d_S
    intro h0
    apply hd_cut
    linarith
  have hF_IS : 2 ≤ (F (I S)).card :=
    (fractional_mass (I S) (hbounds _ (Finset.filter_subset _ _)) ((S.card : ℤ) - 1)
      hIS_x (hfrac_of_d _ hIS_d)).1
  -- Block 3: `I Sᶜ`
  have htight_c : ∑ e ∈ cut n Sᶜ, x e = 2 := by rw [cut_compl_eq, htight]
  have hd_cut_c : ∑ e ∈ cut n Sᶜ, d e ≠ 0 := by rw [cut_compl_eq]; exact hd_cut
  have hhand_x_Sc := handshake Sᶜ x
  have hhand_d_Sc := handshake Sᶜ d
  have hISc_x : ∑ e ∈ I Sᶜ, x e = (((Sᶜ.card : ℤ) - 1 : ℤ) : ℝ) := by
    have hsum_deg : ∑ v ∈ Sᶜ, ∑ e ∈ cut n {v}, x e = 2 * (Sᶜ.card : ℝ) := by
      simp [hxF.1, mul_comm]
    dsimp only at hhand_x_Sc
    rw [hsum_deg, htight_c] at hhand_x_Sc
    push_cast
    linarith
  have hISc_d : ∑ e ∈ I Sᶜ, d e ≠ 0 := by
    have hsum_deg : ∑ v ∈ Sᶜ, ∑ e ∈ cut n {v}, d e = 0 := by
      simp [hd_bal]
    dsimp only at hhand_d_Sc
    rw [hsum_deg] at hhand_d_Sc
    intro h0
    apply hd_cut_c
    linarith
  have hF_ISc : 2 ≤ (F (I Sᶜ)).card :=
    (fractional_mass (I Sᶜ) (hbounds _ (Finset.filter_subset _ _)) ((Sᶜ.card : ℤ) - 1)
      hISc_x (hfrac_of_d _ hISc_d)).1
  -- Cardinalities `3 ≤ S.card` and `3 ≤ Sᶜ.card` follow from `2 ≤ (F (I S)).card` and `2 ≤ (F (I Sᶜ)).card`
  have hS_ge3 : 3 ≤ S.card := by
    by_contra hlt
    have h1 : (I S).card ≤ 1 := card_internal_le_one_of_card_le_two S (by omega)
    have h2 : (F (I S)).card ≤ (I S).card := Finset.card_filter_le _ _
    omega
  have hSc_ge3 : 3 ≤ Sᶜ.card := by
    by_contra hlt
    have h1 : (I Sᶜ).card ≤ 1 := card_internal_le_one_of_card_le_two Sᶜ (by omega)
    have h2 : (F (I Sᶜ)).card ≤ (I Sᶜ).card := Finset.card_filter_le _ _
    omega
  exact ⟨S, hS_ge3, hSc_ge3, htight, hd_cut, hF_IS, hF_cut, hF_ISc⟩

end MetricTspH2

theorem OMA.solution : OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H2 :=
  MetricTspH2.main_H2
