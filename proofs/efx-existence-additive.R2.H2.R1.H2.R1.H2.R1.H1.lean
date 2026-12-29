import OMAReductions.R_efx_existence_additive_R2_H2_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_efx_existence_additive_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n m u P
  let R : Fin n → Fin n → Prop := fun i j =>
    ∀ t x, x ∈ P t → (∑ g ∈ (P t).erase x, u i g) ≤ ∑ g ∈ P j, u i g
  let nbr : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (R i)
  by_cases hhall : ∀ I : Finset (Fin n), I.card ≤ (I.biUnion nbr).card
  · left
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hhall
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
    refine ⟨Equiv.ofBijective f hfbij, fun i t x hx => ?_⟩
    exact (Finset.mem_filter.mp (hfmem i)).2 t x hx
  · right
    push Not at hhall
    obtain ⟨I, hlt⟩ := hhall
    let Jall : Finset (Fin n) := Finset.univ \ I.biUnion nbr
    have hJall_card : n + 1 - I.card ≤ Jall.card := by
      have hsub : I.biUnion nbr ⊆ Finset.univ := Finset.subset_univ _
      have hc := Finset.card_sdiff_of_subset hsub
      have hI : I.card ≤ n := by
        simpa using Finset.card_le_univ I
      simp only [Jall, Finset.card_univ, Fintype.card_fin] at hc ⊢
      omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hJall_card
    have hI_le : I.card ≤ n := by simpa using Finset.card_le_univ I
    refine ⟨I, J, by omega, fun i hi => ?_⟩
    have hJ_pos : 0 < J.card := by omega
    obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hJ_pos
    have hnotR : ∀ j ∈ J, ¬ R i j := by
      intro j hj hR
      have hj_all : j ∈ Jall := hJsub hj
      have hj_not : j ∉ I.biUnion nbr := (Finset.mem_sdiff.mp hj_all).2
      exact hj_not (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩⟩)
    have hpair_ex : ∀ j ∈ J, ∃ t x, x ∈ P t ∧ (∑ g ∈ P j, u i g) < ∑ g ∈ (P t).erase x, u i g := by
      intro j hj
      have h := hnotR j hj
      dsimp [R] at h
      push Not at h
      exact h
    let S : Finset (Σ _ : Fin n, Fin m) := Finset.univ.sigma P
    obtain ⟨t0, x0, hx0, _⟩ := hpair_ex j0 hj0
    have hS_ne : S.Nonempty := ⟨⟨t0, x0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    obtain ⟨⟨tm, xm⟩, hmem_m, hmax⟩ :=
      Finset.exists_max_image S (fun p => ∑ g ∈ (P p.1).erase p.2, u i g) hS_ne
    have hxm : xm ∈ P tm := (Finset.mem_sigma.mp hmem_m).2
    have hbeats : ∀ j ∈ J, (∑ g ∈ P j, u i g) < ∑ g ∈ (P tm).erase xm, u i g := by
      intro j hj
      obtain ⟨tj, xj, hxj, hlt_j⟩ := hpair_ex j hj
      have hle_max : (∑ g ∈ (P tj).erase xj, u i g) ≤ ∑ g ∈ (P tm).erase xm, u i g :=
        hmax ⟨tj, xj⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hxj⟩)
      exact lt_of_lt_of_le hlt_j hle_max
    have htm_notJ : tm ∉ J := by
      intro htmJ
      have h1 := hbeats tm htmJ
      have h2 : ∑ g ∈ (P tm).erase xm, u i g ≤ ∑ g ∈ P tm, u i g :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset xm (P tm))
      omega
    exact ⟨tm, htm_notJ, xm, hxm, hbeats⟩
