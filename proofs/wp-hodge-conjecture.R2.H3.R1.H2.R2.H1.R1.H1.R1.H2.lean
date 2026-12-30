import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1

open OMA.S_wp_hodge_conjecture

/-- In degree zero every chain is a cycle. In higher degrees take the boundary kernel. -/
private lemma cycles_subspace {E : Type} [TopologicalSpace E] (q : ℕ) :
    ∃ Z : Submodule ℚ (Chain q E), ∀ a, a ∈ Z ↔ IsCycle a := by
  cases q with
  | zero => exact ⟨⊤, fun a => iff_of_true (Submodule.mem_top : a ∈ (⊤ : Submodule ℚ (Chain 0 E))) trivial⟩
  | succ j => exact ⟨LinearMap.ker (boundary j), fun _ => Iff.rfl⟩

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro E _ q S φ obstruction
  obtain ⟨Z, hz⟩ := cycles_subspace (E := E) q
  let W := Finsupp.supported ℚ ℚ S
  by_contra none
  -- Vanishing on supported cycles splits into vanishing on cycles and on supported chains.
  have hφ : φ ∈ (Z ⊓ W).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator φ).mpr
    intro a ha
    have hs := (Finsupp.mem_supported ℚ a).mp ha.2
    exact Classical.byContradiction fun ne => none ⟨a, fun _ h => hs h, (hz a).mp ha.1, ne⟩
  rw [Subspace.dualAnnihilator_inf_eq] at hφ
  obtain ⟨f, hf, g, hg, eq⟩ := Submodule.mem_sup.mp hφ
  obtain ⟨s, hs, bad⟩ := obstruction f fun a ha =>
    (Submodule.mem_dualAnnihilator f).mp hf a ((hz a).mpr ha)
  have zero := (Submodule.mem_dualAnnihilator g).mp hg _ (Finsupp.single_mem_supported ℚ 1 hs)
  apply bad
  rw [← eq, LinearMap.add_apply, zero, add_zero]

