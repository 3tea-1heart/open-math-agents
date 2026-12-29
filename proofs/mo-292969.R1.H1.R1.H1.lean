import OMAReductions.R_mo_292969_R1_H1_R1

-- Step mo-292969.R1.H1.R1.H1: hypothesis H1 of reduction mo-292969.R1.H1.R1
-- An edge gives the braid relation s t s = t s t, so t = (s t) s (s t)^-1.
-- Induction along a walk composes these conjugators.
-- Credit: @benfavre

namespace OMA.ART

open OMA.S_mo_292969

theorem braid {ι : Type} (A : SimpleGraph ι) {i j : ι} (h : A.Adj i j) :
    generator A i * generator A j * generator A i =
      generator A j * generator A i * generator A j := by
  have hm : (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ relators A :=
    ⟨i, j, h.ne, Or.inl ⟨h, rfl⟩⟩
  have := PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
  simpa [generator, PresentedGroup.of, map_mul] using this

theorem adj_conj {ι : Type} (A : SimpleGraph ι) {i j : ι} (h : A.Adj i j) :
    generator A j = (generator A i * generator A j) * generator A i *
      (generator A i * generator A j)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, braid A h]
  simp only [mul_assoc]

theorem reach_conj : ∀ (ι : Type) (A : SimpleGraph ι) (i j : ι), A.Reachable i j →
    ∃ z : ArtinGroup A, generator A j = z * generator A i * z⁻¹ := by
  intro ι A i j ⟨w⟩
  induction w with
  | nil => exact ⟨1, by simp⟩
  | @cons u v w h p ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * (generator A u * generator A v), ?_⟩
    rw [hz]
    conv_lhs => rw [adj_conj A h]
    group

end OMA.ART

theorem OMA.solution : OMA.R_mo_292969_R1_H1_R1.H1 := OMA.ART.reach_conj
