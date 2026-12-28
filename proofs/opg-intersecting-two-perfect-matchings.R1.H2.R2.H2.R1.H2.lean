import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @benfavre
-- The odd components of H minus U, as vertex sets, are disjoint, odd, closed off from
-- everything outside U, and outnumber U by the definition of a Tutte violator.

namespace OMA.TUT

open SimpleGraph
open scoped Classical

theorem thm : ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (U : Set V), H.IsTutteViolator U →
    ∃ F : Finset (Finset V), U.toFinset.card < F.card ∧
      Set.PairwiseDisjoint (↑F : Set (Finset V)) (fun S => S) ∧
      ∀ S ∈ F, Odd S.card ∧ ∀ x ∈ S, ∀ y, y ∉ S → H.Adj x y → y ∈ U := by
  intro V _ H U hU
  classical
  let K := ((⊤ : H.Subgraph).deleteVerts U).coe
  let toF : K.ConnectedComponent → Finset V := fun c => c.supp.toFinset.image Subtype.val
  have memF : ∀ c x, x ∈ toF c ↔ ∃ w : ((⊤ : H.Subgraph).deleteVerts U).verts,
      K.connectedComponentMk w = c ∧ w.1 = x := by
    intro c x
    simp only [toF, Finset.mem_image, Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
  have cardF : ∀ c, (toF c).card = c.supp.ncard := by
    intro c
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have injF : Function.Injective toF := by
    intro c d h
    apply ConnectedComponent.supp_injective
    have := Finset.image_injective Subtype.val_injective h
    exact Set.toFinset_inj.mp this
  refine ⟨K.oddComponents.toFinset.image toF, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ injF, ← Set.ncard_eq_toFinset_card',
      ← Set.ncard_eq_toFinset_card']
    exact hU
  · intro S hS T hT hST
    simp only [Finset.coe_image, Set.mem_image, Set.mem_toFinset] at hS hT
    obtain ⟨c, -, rfl⟩ := hS
    obtain ⟨d, -, rfl⟩ := hT
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨w, hw, rfl⟩ := (memF c _).mp hx
    obtain ⟨w', hw', hww⟩ := (memF d _).mp hx'
    have : w' = w := Subtype.ext hww
    subst this
    exact hST (by rw [← hw, ← hw'])
  · intro S hS
    simp only [Finset.mem_image, Set.mem_toFinset] at hS
    obtain ⟨c, hc, rfl⟩ := hS
    refine ⟨by rw [cardF]; exact hc, fun x hx y hy hxy => ?_⟩
    by_contra hyU
    obtain ⟨w, hw, rfl⟩ := (memF c _).mp hx
    have hyv : y ∈ ((⊤ : H.Subgraph).deleteVerts U).verts := by
      simp [Subgraph.deleteVerts_verts, hyU]
    have hadj : K.Adj w ⟨y, hyv⟩ := by
      show ((⊤ : H.Subgraph).deleteVerts U).Adj w.1 y
      rw [Subgraph.deleteVerts_adj]
      have hwU : w.1 ∉ U := by
        have := w.2
        simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff] at this
        exact this.2
      exact ⟨trivial, hwU, trivial, hyU, hxy⟩
    apply hy
    rw [memF]
    exact ⟨⟨y, hyv⟩, by rw [← hw]; exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm, rfl⟩

end OMA.TUT

theorem OMA.solution : OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R2_H2_R1.H2 := OMA.TUT.thm
