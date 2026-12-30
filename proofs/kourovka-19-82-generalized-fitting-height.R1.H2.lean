import OMAReductions.R_kourovka_19_82_generalized_fitting_height_R1
import Mathlib

-- Credit: @ordinarybob

-- Proof of step kourovka-19-82-generalized-fitting-height.R1.H2:
-- trim any soluble subgroup K with genFittingHeight G <= fittingHeight K down to exact
-- equality using the normal subgroup F_m(K) where m = genFittingHeight G.
-- Credit: @bigdegenenergy

open OMA.S_kourovka_19_82_generalized_fitting_height
open OMA.R_kourovka_19_82_generalized_fitting_height_R1

theorem OMA.solution : OMA.R_kourovka_19_82_generalized_fitting_height_R1.H2 := by
  intro G _ _ K hKsol hle
  let m := genFittingHeight G
  let N : Subgroup K := upperSeries fitting K m
  haveI hN_norm : N.Normal := upperSeries_normal fitting fitting_characteristic K m
  let K' : Subgroup G := N.map K.subtype
  haveI : Group.IsSolvable K := hKsol
  haveI : Group.IsSolvable ↥N := inferInstance
  haveI : Group.IsSolvable ↥K' :=
    isSolvable_of_mulEquiv (Subgroup.equivMapOfInjective N K.subtype K.subtype_injective)
  refine ⟨K', inferInstance, ?_⟩
  have hKm_top : upperSeries fitting N m = ⊤ := by
    have h := upperSeries_fitting_of_normal_le N m
    ext n
    simp only [Subgroup.mem_top, iff_true]
    have : n.1 ∈ (upperSeries fitting N m).map N.subtype := by
      rw [h]; exact ⟨n.2, n.2⟩
    obtain ⟨x, hx, hxe⟩ := this
    exact Subtype.ext hxe ▸ hx
  have hN_lt : ∀ i < m, upperSeries fitting N i ≠ ⊤ := by
    intro i hi htop
    have h := upperSeries_fitting_of_normal_le N i
    rw [htop] at h
    have heq_sub : N ≤ upperSeries fitting K i := by
      intro x hx
      have : x ∈ (⊤ : Subgroup ↥N).map N.subtype := ⟨⟨x, hx⟩, Subgroup.mem_top _, rfl⟩
      rw [h] at this
      exact this.1
    have h1 : upperSeries fitting K (i + 1) ≤ N :=
      upperSeries_mono fitting fitting_map_mulEquiv fitting_characteristic K (by omega : i + 1 ≤ m)
    have h2 : upperSeries fitting K i = upperSeries fitting K (i + 1) :=
      le_antisymm (upperSeries_le_succ fitting fitting_map_mulEquiv fitting_characteristic K i) (h1.trans heq_sub)
    have htopK : upperSeries fitting K i = ⊤ :=
      upperSeries_fitting_eq_top_of_eq_succ K i h2
    have hfh_le : fittingHeight K ≤ i := Nat.sInf_le htopK
    omega
  have hfhN : fittingHeight N = m := by
    unfold fittingHeight height
    refine le_antisymm (Nat.sInf_le hKm_top) ?_
    refine le_csInf ⟨m, hKm_top⟩ ?_
    intro k hk
    by_contra hlt
    push Not at hlt
    exact hN_lt k hlt hk
  have hfh_eq : fittingHeight K' = fittingHeight N :=
    height_eq_of_mulEquiv fitting fitting_map_mulEquiv fitting_characteristic
      (Subgroup.equivMapOfInjective N K.subtype K.subtype_injective).symm
  omega

