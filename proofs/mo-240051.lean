import OMAStatements.S_mo_240051
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_240051

open MeasureTheory

abbrev Hm := Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1

noncomputable def E (f g : Hm) : Set ℝ :=
  (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x}

theorem E_sub_aux (f g : Hm) : E f g ⊆ Set.Icc 0 1 := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

theorem E_fin_aux (f g : Hm) : volume (E f g) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (measure_mono (E_sub_aux f g))

theorem d_eq_aux (f g : Hm) : d f g = (volume (E f g)).toReal := rfl

theorem E_symm_aux (f g : Hm) : E f g = E g f := by
  unfold E; congr 1; ext x; exact ne_comm

theorem E_tri_aux (f g h : Hm) : E f h ⊆ E f g ∪ E g h := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases hfg : f x = g x
  · right; exact ⟨x, by simp only [Set.mem_ofPred_eq] at hx ⊢; rwa [← hfg], rfl⟩
  · left; exact ⟨x, hfg, rfl⟩

theorem E_pos_aux (f g : Hm) (hne : f ≠ g) : 0 < volume (E f g) := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra hc; push Not at hc; exact hne (Homeomorph.ext hc)
  have hS : IsOpen {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x} :=
    isOpen_ne_fun f.continuous g.continuous
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.1 hS
  have hxV : (x : ℝ) ∈ V := by
    have : x ∈ (Subtype.val ⁻¹' V : Set (Set.Icc (0 : ℝ) 1)) := by rw [hVS]; exact hx
    exact this
  have hcl : (x : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact x.2
  have hne' : (V ∩ Set.Ioo (0 : ℝ) 1).Nonempty := mem_closure_iff.1 hcl V hV hxV
  have hsub : V ∩ Set.Ioo (0 : ℝ) 1 ⊆ E f g := by
    rintro y ⟨hyV, hy⟩
    refine ⟨⟨y, Set.Ioo_subset_Icc_self hy⟩, ?_, rfl⟩
    rw [← hVS]; exact hyV
  exact lt_of_lt_of_le ((hV.inter isOpen_Ioo).measure_pos volume hne') (measure_mono hsub)

end OMA.S_mo_240051

open OMA.S_mo_240051 in
theorem OMA.solution : type_of% @OMA.S_mo_240051.main := by
  refine ⟨fun f g => ENNReal.toReal_nonneg, fun f g => ?_, fun f g => ?_, fun f g h => ?_⟩
  · constructor
    · intro h0
      by_contra hne
      rw [d_eq_aux, ENNReal.toReal_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact (E_pos_aux f g hne).ne' h0
      · exact E_fin_aux f g h0
    · rintro rfl
      rw [d_eq_aux]
      have : E f f = ∅ := by
        unfold E; simp
      rw [this]; simp
  · rw [d_eq_aux, d_eq_aux, E_symm_aux]
  · rw [d_eq_aux, d_eq_aux, d_eq_aux, ← ENNReal.toReal_add (E_fin_aux f g) (E_fin_aux g h)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨E_fin_aux f g, E_fin_aux g h⟩) ?_
    exact (MeasureTheory.measure_mono (E_tri_aux f g h)).trans (MeasureTheory.measure_union_le _ _)
