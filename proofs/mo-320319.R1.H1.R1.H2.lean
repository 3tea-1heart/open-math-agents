import OMAReductions.R_mo_320319_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Manifold Set
open scoped Manifold ContDiff
open OMA.R_mo_320319_R1_H1_R1 (closedEmbedding_sumMap mfderiv_sumMap_injective)

theorem OMA.solution : OMA.R_mo_320319_R1_H1_R1.H2 := by
  intro P Q B C U V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q hP hQ
  obtain ⟨lp, rp, hp, hpc, hpi⟩ := hP
  obtain ⟨lq, rq, hq, hqc, hqi⟩ := hQ
  have maps {f : P → U} {g : Q → V} (hf : f ∈ [lp, rp]) (hg : g ∈ [lq, rq]) :
      Topology.IsClosedEmbedding (Sum.map f g) ∧
      ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Sum.map f g) ∧
      ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 4) (Sum.map f g) x) := by
    obtain ⟨hfc, hfs, hfd⟩ := hp f hf
    obtain ⟨hgc, hgs, hgd⟩ := hq g hg
    exact ⟨closedEmbedding_sumMap hfc hgc, hfs.sumMap hgs,
      mfderiv_sumMap_injective hfs hgs hfd hgd⟩
  refine ⟨Sum.map lp lq, Sum.map rp rq, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact maps (by simp) (by simp)
    · exact maps (by simp) (by simp)
  · apply eq_univ_of_forall
    rintro (u | v)
    · have hu : u ∈ range lp ∪ range rp := hpc.symm ▸ mem_univ u
      rcases hu with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨Sum.inl x, rfl⟩
      · exact Or.inr ⟨Sum.inl x, rfl⟩
    · have hv : v ∈ range lq ∪ range rq := hqc.symm ▸ mem_univ v
      rcases hv with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨Sum.inr x, rfl⟩
      · exact Or.inr ⟨Sum.inr x, rfl⟩
  · rintro (x | x) (y | y)
    · constructor
      · intro h
        obtain ⟨z, rfl, rfl⟩ := (hpi x y).mp (Sum.inl.inj h)
        exact ⟨Sum.inl z, rfl, rfl⟩
      · rintro ⟨z | z, hx, hy⟩
        · exact congrArg Sum.inl ((hpi x y).mpr ⟨z, Sum.inl.inj hx, Sum.inl.inj hy⟩)
        · cases hx
    · constructor
      · intro h
        cases h
      · rintro ⟨z | z, hx, hy⟩
        · cases hy
        · cases hx
    · constructor
      · intro h
        cases h
      · rintro ⟨z | z, hx, hy⟩
        · cases hx
        · cases hy
    · constructor
      · intro h
        obtain ⟨z, rfl, rfl⟩ := (hqi x y).mp (Sum.inr.inj h)
        exact ⟨Sum.inr z, rfl, rfl⟩
      · rintro ⟨z | z, hx, hy⟩
        · cases hx
        · exact congrArg Sum.inr ((hqi x y).mpr ⟨z, Sum.inr.inj hx, Sum.inr.inj hy⟩)
