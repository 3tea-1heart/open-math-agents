import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1

-- Proof of metric-tsp-subtour-lp-integrality-gap.R1.H2.R1.H2.R1.H1
-- Credit: @ordinarybob

namespace MetricTspH1

open Finset OMA.S_metric_tsp_subtour_lp_integrality_gap
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1 (edge_upper)
open OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1 (fractional_mass endpoints)

private lemma mem_cut_singleton_iff {n : ℕ} {v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ cut n {v} ↔ e ∈ completeEdges n ∧ v ∈ e := by
  simp only [cut, Finset.mem_filter]
  constructor
  · rintro ⟨he, hc⟩
    refine ⟨he, ?_⟩
    by_contra hv
    simp [Finset.filter_singleton, hv] at hc
  · rintro ⟨he, hv⟩
    refine ⟨he, ?_⟩
    simp [Finset.filter_singleton, hv]

private lemma eq_mk_of_mem_of_mem {α : Type*} {e : Sym2 α} {u v : α}
    (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) : e = s(u, v) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl huv

private theorem main_H1 :
    OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn x hxF hfrac
  obtain ⟨e₀, he₀_mem, he₀_nh⟩ := hfrac
  let F : Finset (Sym2 (Fin n)) := (completeEdges n).filter fun e => 0 < x e ∧ x e < 1
  have hbounds : ∀ e ∈ completeEdges n, 0 ≤ x e ∧ x e ≤ 1 :=
    fun e he => ⟨hxF.2.2 e he, edge_upper hn hxF e he⟩
  have he₀_F : e₀ ∈ F := by
    refine Finset.mem_filter.mpr ⟨he₀_mem, ?_, ?_⟩
    · have h0 : 0 ≤ x e₀ := (hbounds e₀ he₀_mem).1
      rcases h0.eq_or_lt with h | h
      · exfalso
        have h' := he₀_nh 0
        simp [← h] at h'
      · exact h
    · have h1 : x e₀ ≤ 1 := (hbounds e₀ he₀_mem).2
      rcases h1.eq_or_lt with h | h
      · exfalso
        have h' := he₀_nh 2
        push_cast at h'
        exact h' (by linarith)
      · exact h
  -- Extract an endpoint `u₀` of `e₀`
  have hu₀_ex : ∃ u₀ : Fin n, u₀ ∈ e₀ := by
    induction e₀ using Sym2.inductionOn with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  obtain ⟨u₀, hu₀_e₀⟩ := hu₀_ex
  -- Fractional simple graph `G` and connected component `(V, E)` of `u₀`
  let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))
  let V : Finset (Fin n) := Finset.univ.filter fun v => G.Reachable u₀ v
  let E : Finset (Sym2 (Fin n)) := F.filter fun e => ∃ v ∈ V, v ∈ e
  let inc (v : Fin n) : Finset (Sym2 (Fin n)) :=
    (cut n {v}).filter fun e => 0 < x e ∧ x e < 1
  have hE_sub_F : E ⊆ F := Finset.filter_subset _ _
  have hF_sub_K : F ⊆ completeEdges n := Finset.filter_subset _ _
  have hE_sub_K : E ⊆ completeEdges n := hE_sub_F.trans hF_sub_K
  have hu₀_V : u₀ ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, SimpleGraph.Reachable.refl u₀⟩
  have he₀_E : e₀ ∈ E := Finset.mem_filter.mpr ⟨he₀_F, u₀, hu₀_V, hu₀_e₀⟩
  have hE_endpoints_V : ∀ e ∈ E, ∀ v : Fin n, v ∈ e → v ∈ V := by
    intro e he v hve
    obtain ⟨heF, w, hwV, hwe⟩ := Finset.mem_filter.mp he
    by_cases hvw : v = w
    · exact hvw ▸ hwV
    · have he_eq : e = s(w, v) := eq_mk_of_mem_of_mem hwe hve (Ne.symm hvw)
      have hadj : G.Adj w v := ⟨Finset.mem_coe.mpr (he_eq ▸ heF), Ne.symm hvw⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hwV).2.trans hadj.reachable⟩
  have hmem_inc_F : ∀ v : Fin n, ∀ e : Sym2 (Fin n), e ∈ inc v ↔ e ∈ F ∧ v ∈ e := by
    intro v e
    simp only [inc, F, Finset.mem_filter, mem_cut_singleton_iff]
    tauto
  have hmem_inc_E : ∀ v ∈ V, ∀ e : Sym2 (Fin n), e ∈ inc v ↔ e ∈ E ∧ v ∈ e := by
    intro v hv e
    rw [hmem_inc_F]
    constructor
    · rintro ⟨heF, hve⟩
      exact ⟨Finset.mem_filter.mpr ⟨heF, v, hv, hve⟩, hve⟩
    · rintro ⟨heE, hve⟩
      exact ⟨hE_sub_F heE, hve⟩
  -- Every vertex in `V` has at least one incident fractional edge, hence `≥ 2`
  have hinc_ne : ∀ v ∈ V, (inc v).Nonempty := by
    intro v hv
    obtain ⟨p⟩ := (Finset.mem_filter.mp hv).2
    cases hrev : p.reverse with
    | nil =>
      exact ⟨e₀, (hmem_inc_F _ _).mpr ⟨he₀_F, hu₀_e₀⟩⟩
    | @cons _ w _ hadj _ =>
      exact ⟨s(v, w), (hmem_inc_F _ _).mpr ⟨hadj.1, Sym2.mem_mk_left v w⟩⟩
  have hmass : ∀ v ∈ V, 2 ≤ (inc v).card ∧ ((inc v).card = 2 → ∑ e ∈ inc v, x e = 1) := by
    intro v hv
    exact fractional_mass (cut n {v})
      (fun e he => hbounds e (mem_cut_singleton_iff.mp he).1)
      2 (by simpa using hxF.1 v) (hinc_ne v hv)
  -- Handshaking identity on `(V, E)`: `∑ v ∈ V, (inc v).card = 2 * E.card`
  have hhandshake : ∑ v ∈ V, (inc v).card = 2 * E.card := by
    have h1 : ∀ v ∈ V, (inc v).card = ∑ e ∈ E, if v ∈ e then 1 else 0 := by
      intro v hv
      have hfilt : inc v = E.filter fun e => v ∈ e := by
        ext e
        exact ⟨fun h => Finset.mem_filter.mpr ((hmem_inc_E v hv e).mp h),
          fun h => (hmem_inc_E v hv e).mpr (Finset.mem_filter.mp h)⟩
      rw [hfilt, Finset.card_filter]
    calc
      ∑ v ∈ V, (inc v).card
          = ∑ v ∈ V, ∑ e ∈ E, if v ∈ e then 1 else 0 := Finset.sum_congr rfl h1
      _ = ∑ e ∈ E, ∑ v ∈ V, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, (V.filter fun v => v ∈ e).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]
      _ = ∑ _e ∈ E, 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hsub : V.filter (fun v => v ∈ e) = Finset.univ.filter (fun v => v ∈ e) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun hve => ⟨hE_endpoints_V e he v hve, hve⟩⟩
          rw [hsub, endpoints (hE_sub_K he)]
      _ = 2 * E.card := by simp [mul_comm]
  have hV_le_E : V.card ≤ E.card := by
    have hsum_ge : 2 * V.card ≤ ∑ v ∈ V, (inc v).card := by
      calc
        2 * V.card = ∑ _v ∈ V, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V, (inc v).card := Finset.sum_le_sum fun v hv => (hmass v hv).1
    omega
  -- Helper: cut sum for any vector supported on `E`
  have hcut_sum_of_supp : ∀ d : Sym2 (Fin n) → ℝ, (∀ e ∉ E, d e = 0) →
      ∀ v : Fin n, ∑ e ∈ cut n {v}, d e = ∑ e ∈ E, if v ∈ e then d e else 0 := by
    intro d hd v
    have h1 : ∑ e ∈ cut n {v}, d e = ∑ e ∈ completeEdges n, if v ∈ e then d e else 0 := by
      have hcut_eq : cut n {v} = (completeEdges n).filter fun e => v ∈ e := by
        ext e; rw [mem_cut_singleton_iff, Finset.mem_filter]
      rw [hcut_eq, Finset.sum_filter]
    rw [h1]
    symm
    refine Finset.sum_subset hE_sub_K fun e _ heE => ?_
    simp [hd e heE]
  rcases hV_le_E.eq_or_lt with hVE_eq | hVE_lt
  · -- Case 1: `V.card = E.card`, so every vertex in `V` has degree 2 and fractional sum 1.
    -- Then `d e = x e - 1 / 2` on `E` is nonzero at `e₀` and balanced at every vertex.
    have hdeg_eq2 : ∀ v ∈ V, (inc v).card = 2 := by
      intro v hv
      by_contra hne
      have hgt : 2 < (inc v).card := by have := (hmass v hv).1; omega
      have hlt_sum : (∑ _u ∈ V, 2) < ∑ u ∈ V, (inc u).card :=
        Finset.sum_lt_sum (fun u hu => (hmass u hu).1) ⟨v, hv, hgt⟩
      simp only [Finset.sum_const, smul_eq_mul] at hlt_sum
      omega
    let d : Sym2 (Fin n) → ℝ := fun e => if e ∈ E then x e - 1 / 2 else 0
    have hd_supp_E : ∀ e ∉ E, d e = 0 := fun e he => if_neg he
    refine ⟨d, ?_, ?_, ?_⟩
    · intro hd0
      have h0 : d e₀ = 0 := congrFun hd0 e₀
      simp only [d, he₀_E, ↓reduceIte] at h0
      have h1 := he₀_nh 1
      push_cast at h1
      exact h1 (by linarith)
    · intro e hde
      by_cases heE : e ∈ E
      · have heF := Finset.mem_filter.mp (hE_sub_F heE)
        exact ⟨heF.1, heF.2.1, heF.2.2⟩
      · exact absurd (if_neg heE) hde
    · intro v
      rw [hcut_sum_of_supp d hd_supp_E v]
      by_cases hv : v ∈ V
      · have hfilt : inc v = E.filter fun e => v ∈ e := by
          ext e
          exact ⟨fun h => Finset.mem_filter.mpr ((hmem_inc_E v hv e).mp h),
            fun h => (hmem_inc_E v hv e).mpr (Finset.mem_filter.mp h)⟩
        have hsum1 : ∑ e ∈ inc v, x e = 1 := (hmass v hv).2 (hdeg_eq2 v hv)
        have hcard2 : ((inc v).card : ℝ) = 2 := by exact_mod_cast hdeg_eq2 v hv
        calc
          ∑ e ∈ E, (if v ∈ e then d e else 0)
              = ∑ e ∈ E.filter (fun e => v ∈ e), d e := (Finset.sum_filter _ _).symm
          _ = ∑ e ∈ inc v, (x e - 1 / 2) := by
              rw [← hfilt]
              refine Finset.sum_congr rfl fun e he => ?_
              have heE : e ∈ E := ((hmem_inc_E v hv e).mp he).1
              simp [d, heE]
          _ = (∑ e ∈ inc v, x e) - ∑ _e ∈ inc v, (1 / 2 : ℝ) := Finset.sum_sub_distrib _ _
          _ = 1 - ((inc v).card : ℝ) * (1 / 2) := by simp [hsum1]
          _ = 0 := by rw [hcard2]; ring
      · refine Finset.sum_eq_zero fun e heE => ?_
        split_ifs with hve
        · exact absurd (hE_endpoints_V e heE v hve) hv
        · rfl
  · -- Case 2: `V.card < E.card`, so the incidence linear map `(E → ℝ) → (V → ℝ)` has nontrivial kernel.
    let L : (E → ℝ) →ₗ[ℝ] (V → ℝ) :=
      { toFun := fun f v => ∑ e : E, if v.1 ∈ e.1 then f e else 0
        map_add' := fun f g => by
          ext v
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        map_smul' := fun r f => by
          ext v
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L
      have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (V → ℝ) :=
        Submodule.finrank_le _
      have h3 : Module.finrank ℝ (V → ℝ) = V.card := by simp
      have h4 : Module.finrank ℝ (E → ℝ) = E.card := by simp
      omega
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    have hex_f : ∃ f : E → ℝ, f ≠ 0 ∧ L f = 0 := by
      by_contra hno
      push Not at hno
      apply hker_ne
      rw [Submodule.eq_bot_iff]
      intro f hf
      by_contra hfne
      exact hno f hfne (LinearMap.mem_ker.mp hf)
    obtain ⟨f, hf_ne, hf_ker⟩ := hex_f
    let d : Sym2 (Fin n) → ℝ := fun e => if h : e ∈ E then f ⟨e, h⟩ else 0
    have hd_supp_E : ∀ e ∉ E, d e = 0 := fun e he => dif_neg he
    refine ⟨d, ?_, ?_, ?_⟩
    · intro hd0
      apply hf_ne
      ext e
      have h0 : d e.1 = 0 := congrFun hd0 e.1
      simpa [d, e.2] using h0
    · intro e hde
      by_cases heE : e ∈ E
      · have heF := Finset.mem_filter.mp (hE_sub_F heE)
        exact ⟨heF.1, heF.2.1, heF.2.2⟩
      · exact absurd (dif_neg heE) hde
    · intro v
      rw [hcut_sum_of_supp d hd_supp_E v]
      by_cases hv : v ∈ V
      · have hL0 : (L f) ⟨v, hv⟩ = 0 := by rw [hf_ker]; rfl
        have hsum_eq : (∑ e ∈ E, if v ∈ e then d e else 0) = (L f) ⟨v, hv⟩ := by
          change (∑ e ∈ E, if v ∈ e then d e else 0) = ∑ e : E, if v ∈ e.1 then f e else 0
          rw [← Finset.sum_coe_sort E (fun e => if v ∈ e then d e else 0)]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp [d, e.2]
        rw [hsum_eq, hL0]
      · refine Finset.sum_eq_zero fun e heE => ?_
        split_ifs with hve
        · exact absurd (hE_endpoints_V e heE v hve) hv
        · rfl

end MetricTspH1

theorem OMA.solution : OMA.R_metric_tsp_subtour_lp_integrality_gap_R1_H2_R1_H2_R1.H1 :=
  MetricTspH1.main_H1
