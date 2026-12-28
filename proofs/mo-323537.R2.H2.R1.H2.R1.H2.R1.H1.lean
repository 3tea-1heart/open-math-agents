import OMAReductions.R_mo_323537_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology Filter
open scoped Pointwise

theorem OMA.solution : OMA.R_mo_323537_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro G _ _ _ _ _ _ U hU h1U
  obtain ⟨L, hL, h1int, hLU⟩ := exists_compact_subset hU h1U
  let e : L := ⟨1, interior_subset h1int⟩
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hl : Subtype.val ⁻¹' (interior L) ∈ 𝓝 e :=
    (isOpen_interior.preimage continuous_subtype_val).mem_nhds h1int
  obtain ⟨W, ⟨heW, hWo⟩, hWl⟩ := (nhds_basis_clopen e).mem_iff.mp hl
  let V : Set G := Subtype.val '' W
  have hVc : IsCompact V := hWo.isClosed.isCompact.image continuous_subtype_val
  have hVo : IsOpen V := by
    obtain ⟨O, ho, hO⟩ := isOpen_induced_iff.mp hWo.isOpen
    have hV : V = O ∩ interior L := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by simpa [← hO] using hy, hWl hy⟩
      · rintro ⟨hx, hxL⟩
        exact ⟨⟨x, interior_subset hxL⟩, by rw [← hO]; exact hx, rfl⟩
    rw [hV]
    exact ho.inter isOpen_interior
  have h1V : 1 ∈ V := ⟨e, heW, rfl⟩
  let P : Subgroup G :=
    { carrier := {g | ∀ x ∈ V, g * x ∈ V ∧ g⁻¹ * x ∈ V}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x hx
        have ha' := ha x hx
        have hb' := hb x hx
        exact ⟨by simpa [mul_assoc] using (ha _ hb'.1).1,
          by simpa [mul_assoc] using (hb _ ha'.2).2⟩
      inv_mem' := by
        intro a ha x hx
        simpa only [inv_inv] using (ha x hx).symm }
  have hPo : IsOpen (P : Set G) := by
    let F : G × G → G × G := fun p => (p.1 * p.2, p.1⁻¹ * p.2)
    have hF : Continuous F :=
      (continuous_fst.mul continuous_snd).prodMk (continuous_fst.inv.mul continuous_snd)
    have hFV : ({1} : Set G) ×ˢ V ⊆ F ⁻¹' (V ×ˢ V) := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      have : a = 1 := ha
      simp [F, this, hb]
    obtain ⟨A, B, hAo, _, hA, hB, hAB⟩ :=
      generalized_tube_lemma isCompact_singleton hVc
        (hF.isOpen_preimage _ (hVo.prod hVo)) hFV
    apply P.isOpen_of_mem_nhds (g := 1)
    exact Filter.mem_of_superset (hAo.mem_nhds (hA rfl)) (fun g hg x hx => by
      change F (g, x) ∈ V ×ˢ V
      exact hAB (mk_mem_prod hg (hB hx)))
  let P' : OpenSubgroup G := ⟨P, hPo⟩
  have hPV : (P : Set G) ⊆ V := by
    intro g hg
    simpa using (hg 1 h1V).1
  exact ⟨P', hVc.of_isClosed_subset P'.isClosed hPV,
    hPV.trans (fun _ hx => by
      obtain ⟨x, _, rfl⟩ := hx
      exact hLU x.property)⟩
