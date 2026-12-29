import OMAReductions.R_kourovka_19_82_generalized_fitting_height_R1

-- Step kourovka-19-82-generalized-fitting-height.R1.H2: hypothesis H2 of reduction kourovka-19-82-generalized-fitting-height.R1
-- Credit: @ordinarybob

/-!
# Trimming a soluble subgroup to exact Fitting height

Given a finite group `G` and a soluble subgroup `K ≤ G` with `genFittingHeight G ≤ fittingHeight K`,
we set `m = genFittingHeight G`, take the `m`-th term `N = upperSeries fitting K m` of the upper
Fitting series of `K`, and let `K' = N.map K.subtype ≤ G`. Using
`upperSeries_fitting_of_normal_le` from the parent reduction, `upperSeries fitting N i` maps onto
`upperSeries fitting K i ⊓ N`, which reaches `N` at `i = m` and cannot stabilize strictly before `m`
without forcing `upperSeries fitting K j = ⊤` for some `j < m ≤ fittingHeight K`. Hence
`fittingHeight K' = fittingHeight N = m = genFittingHeight G`.
-/

namespace Kourovka1982H2

open OMA.S_kourovka_19_82_generalized_fitting_height
open OMA.R_kourovka_19_82_generalized_fitting_height_R1

private theorem main_H2 : OMA.R_kourovka_19_82_generalized_fitting_height_R1.H2 := by
  intro G _ _ K hKsol hle
  have : Group.IsSolvable ↥K := hKsol
  let m : ℕ := genFittingHeight G
  let N : Subgroup ↥K := upperSeries fitting ↥K m
  have hN_norm : N.Normal := upperSeries_normal fitting fitting_characteristic ↥K m
  let K' : Subgroup G := N.map K.subtype
  let e : ↥N ≃* ↥K' := Subgroup.equivMapOfInjective N K.subtype K.subtype_injective
  have hK'sol : Group.IsSolvable ↥K' := isSolvable_of_mulEquiv e
  have hheight_eq : fittingHeight ↥K' = fittingHeight ↥N :=
    height_eq_of_mulEquiv fitting fitting_map_mulEquiv fitting_characteristic e.symm
  have hNm_top : upperSeries fitting ↥N m = ⊤ := by
    have hmap := upperSeries_fitting_of_normal_le N m
    have hself : upperSeries fitting ↥K m ⊓ N = N := inf_idem N
    rw [hself] at hmap
    ext x
    simp only [Subgroup.mem_top, iff_true]
    have hx : x.1 ∈ (upperSeries fitting ↥N m).map N.subtype := by
      rw [hmap]; exact x.2
    obtain ⟨y, hy, hye⟩ := hx
    exact Subtype.ext hye ▸ hy
  have hN_le : fittingHeight ↥N ≤ m := Nat.sInf_le hNm_top
  have hN_ge : m ≤ fittingHeight ↥N := by
    by_contra hlt
    push Not at hlt
    set j : ℕ := fittingHeight ↥N
    have hj_top : upperSeries fitting ↥N j = ⊤ :=
      Nat.sInf_mem (exists_upperSeries_fitting_eq_top ↥N)
    have hmapj := upperSeries_fitting_of_normal_le N j
    have htop_map : (⊤ : Subgroup ↥N).map N.subtype = N := by
      ext x
      exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩⟩
    rw [hj_top, htop_map] at hmapj
    have hN_le_j : upperSeries fitting ↥K m ≤ upperSeries fitting ↥K j := by
      change N ≤ upperSeries fitting ↥K j
      rw [hmapj]
      exact inf_le_left
    have hj1_le_m : j + 1 ≤ m := hlt
    have hstep_le : upperSeries fitting ↥K (j + 1) ≤ upperSeries fitting ↥K j :=
      (upperSeries_mono fitting fitting_map_mulEquiv fitting_characteristic ↥K hj1_le_m).trans hN_le_j
    have hstep_ge : upperSeries fitting ↥K j ≤ upperSeries fitting ↥K (j + 1) :=
      upperSeries_le_succ fitting fitting_map_mulEquiv fitting_characteristic ↥K j
    have hKj_top : upperSeries fitting ↥K j = ⊤ :=
      upperSeries_fitting_eq_top_of_eq_succ ↥K j (le_antisymm hstep_ge hstep_le)
    have hK_le_j : fittingHeight ↥K ≤ j := Nat.sInf_le hKj_top
    omega
  refine ⟨K', hK'sol, ?_⟩
  rw [hheight_eq]
  exact le_antisymm hN_ge hN_le

end Kourovka1982H2

theorem OMA.solution : OMA.R_kourovka_19_82_generalized_fitting_height_R1.H2 :=
  Kourovka1982H2.main_H2
