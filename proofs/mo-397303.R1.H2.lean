import OMAReductions.R_mo_397303_R1
import Mathlib.SetTheory.Cardinal.Subfield

-- Credit: @bigdegenenergy

noncomputable section

open Set MeasureTheory
open scoped Cardinal ENNReal NNReal

namespace OMA.P_mo_397303_R1_H2

private abbrev W := (Ordinal.omega.{0} 1).ToType

private def adjoining (F : Subfield ℝ) (x : ℝ) : Subfield ℝ :=
  Subfield.closure (insert x (F : Set ℝ))

private theorem countable_initial (ξ : W) : (Iio ξ).Countable := by
  apply Cardinal.le_aleph0_iff_set_countable.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h := Cardinal.mk_Iio_lt ξ (by
    rw [Cardinal.mk_toType, Ordinal.card_omega, Cardinal.ord_aleph, Ordinal.type_toType])
  simpa only [W, Cardinal.mk_toType, Ordinal.card_omega] using h

private theorem le_adjoining (F : Subfield ℝ) (x : ℝ) : F ≤ adjoining F x :=
  fun _ hx => Subfield.subset_closure (Or.inr hx)

private theorem mem_adjoining (F : Subfield ℝ) (x : ℝ) : x ∈ adjoining F x :=
  Subfield.subset_closure (mem_insert _ _)

private theorem closure_countable {s : Set ℝ} (hs : s.Countable) :
    (Subfield.closure s : Set ℝ).Countable :=
  Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max s).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hs) le_rfl))

private theorem iSup_countable {ι : Type*} [Countable ι] {F : ι → Subfield ℝ}
    (h : ∀ i, (F i : Set ℝ).Countable) : (↑(⨆ i, F i) : Set ℝ).Countable := by
  have hsub : (⨆ i, F i) ≤ Subfield.closure (⋃ i, (F i : Set ℝ)) :=
    iSup_le (fun i x hx => Subfield.subset_closure (mem_iUnion.mpr ⟨i, hx⟩))
  exact (closure_countable (countable_iUnion h)).mono hsub

private theorem coe_iSup_subset_of_monotone {ι : Type*} [LinearOrder ι] {F : ι → Subfield ℝ}
    (hF : Monotone F) {D : Set ℝ} (hD : ((⊥ : Subfield ℝ) : Set ℝ) ⊆ D)
    (h : ∀ i, (F i : Set ℝ) ⊆ D) : (↑(⨆ i, F i) : Set ℝ) ⊆ D := by
  classical
  cases isEmpty_or_nonempty ι
  · rw [show (⨆ i, F i) = ⊥ from le_antisymm (iSup_le (fun i => isEmptyElim i)) bot_le]
    exact hD
  · intro x hx
    obtain ⟨i, hi⟩ := (Subfield.mem_iSup_of_directed hF.directed_le).mp hx
    exact h i hi

end OMA.P_mo_397303_R1_H2

theorem OMA.solution : OMA.R_mo_397303_R1.H2 := by
  classical
  intro a D E _ha0 ha1 hDle hq hExt hEdim hEcov
  let W := (Ordinal.omega.{0} 1).ToType
  let prior (ξ : W) (prev : ∀ η : W, η < ξ → Subfield ℝ) :=
    ⨆ η : Iio ξ, prev η η.2
  let ok (F : Subfield ℝ) := (F : Set ℝ).Countable ∧ (F : Set ℝ) ⊆ D
  let step (ξ : W) (prev : ∀ η : W, η < ξ → Subfield ℝ) : Subfield ℝ :=
    if h : ok (prior ξ prev) then
      OMA.P_mo_397303_R1_H2.adjoining (prior ξ prev) (hExt _ h.1 h.2 (E ξ) (hEdim ξ)).choose
    else prior ξ prev
  let F := wellFounded_lt.fix step
  let P (ξ : W) := prior ξ (fun η _ => F η)
  have eqF (ξ : W) : F ξ = step ξ (fun η _ => F η) := WellFounded.fix_eq _ _ _
  have step_ge (ξ : W) (prev : ∀ η : W, η < ξ → Subfield ℝ) : prior ξ prev ≤ step ξ prev := by
    unfold step
    split
    · exact OMA.P_mo_397303_R1_H2.le_adjoining _ _
    · exact le_rfl
  have monoF : Monotone F := by
    apply monotone_iff_forall_lt.mpr
    intro i j hij
    have h₁ : F i ≤ P j := le_iSup (fun η : Iio j => F η) ⟨i, hij⟩
    have h₂ : P j ≤ F j := by
      rw [eqF j]
      change prior j (fun η _ => F η) ≤ step j (fun η _ => F η)
      exact step_ge j (fun η _ => F η)
    exact h₁.trans h₂
  have good : ∀ ξ : W, ok (F ξ) := by
    let wf : WellFounded ((· < ·) : W → W → Prop) := wellFounded_lt
    intro ξ
    refine wf.induction (C := fun η => ok (F η)) ξ ?_
    intro ξ ih
    let : Countable (Iio ξ) := (OMA.P_mo_397303_R1_H2.countable_initial ξ).to_subtype
    have hpC : (P ξ : Set ℝ).Countable :=
      OMA.P_mo_397303_R1_H2.iSup_countable (fun η : Iio ξ => (ih η.val (mem_Iio.mp η.2)).1)
    have hpD : (P ξ : Set ℝ) ⊆ D :=
      OMA.P_mo_397303_R1_H2.coe_iSup_subset_of_monotone
        (fun i j hij => monoF (show i.val ≤ j.val from hij)) hq
        (fun η : Iio ξ => (ih η.val (mem_Iio.mp η.2)).2)
    have hp : ok (P ξ) := ⟨hpC, hpD⟩
    have eq : F ξ = OMA.P_mo_397303_R1_H2.adjoining (P ξ)
        (hExt _ hpC hpD (E ξ) (hEdim ξ)).choose :=
      (eqF ξ).trans (dif_pos hp)
    change (F ξ : Set ℝ).Countable ∧ (F ξ : Set ℝ) ⊆ D
    rw [eq]
    exact ⟨OMA.P_mo_397303_R1_H2.closure_countable (hpC.insert _),
      (hExt (P ξ) hpC hpD (E ξ) (hEdim ξ)).choose_spec.2⟩
  let K : Subfield ℝ := ⨆ ξ, F ξ
  have hKsub : (K : Set ℝ) ⊆ D :=
    OMA.P_mo_397303_R1_H2.coe_iSup_subset_of_monotone monoF hq (fun ξ => (good ξ).2)
  refine ⟨K.toSubring, ?_, ?_⟩
  · by_contra hnpos
    have hzero : dimH (K : Set ℝ) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnpos)
    obtain ⟨ξ, hKE⟩ := hEcov (K : Set ℝ) hzero
    have hPB : ok (P ξ) := by
      let : Countable (Iio ξ) := (OMA.P_mo_397303_R1_H2.countable_initial ξ).to_subtype
      exact ⟨OMA.P_mo_397303_R1_H2.iSup_countable (fun η : Iio ξ => (good η).1),
        OMA.P_mo_397303_R1_H2.coe_iSup_subset_of_monotone
          (fun i j hij => monoF (show i.val ≤ j.val from hij)) hq
          (fun η : Iio ξ => (good η).2)⟩
    let x := (hExt _ hPB.1 hPB.2 (E ξ) (hEdim ξ)).choose
    have hnx : x ∉ E ξ := (hExt (P ξ) hPB.1 hPB.2 (E ξ) (hEdim ξ)).choose_spec.1
    have hx : x ∈ F ξ := by
      have eq : F ξ = OMA.P_mo_397303_R1_H2.adjoining (P ξ) x := (eqF ξ).trans (dif_pos hPB)
      rw [eq]
      exact OMA.P_mo_397303_R1_H2.mem_adjoining _ _
    exact hnx (hKE (le_iSup F ξ hx))
  · exact ((dimH_mono hKsub).trans hDle).trans_lt (ENNReal.coe_lt_one_iff.mpr ha1)
