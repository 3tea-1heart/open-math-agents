import OMAReductions.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step mo-440101.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @qwe75983 with OpenAI Codex
/-!
# Counting a product of two subgroups

The cosets of J meeting K are indexed by the cosets of J.subgroupOf K
in K. This only uses left cosets, with no normality assumption.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_mo_440101_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro G _ K J _ _
  let inc : K ⧸ J.subgroupOf K ↪ G ⧸ J :=
    { toFun := Quotient.map' K.subtype (fun a b => by
        simp_rw [QuotientGroup.leftRel_eq]
        exact id)
      inj' := Quotient.ind₂' <| by
        intro a b h
        simpa only [Quotient.map'_mk'', QuotientGroup.eq] using! h }
  have him : (↑K : Set G).image (fun g : G => (g : G ⧸ J)) = Set.range inc := by
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨QuotientGroup.mk (⟨g, hg⟩ : K), rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.ind' with
      | _ a => exact ⟨a.val, a.property, rfl⟩
  change Nat.card ↥((K : Set G) * (J : Set G)) = _
  rw [J.card_mul_eq_card_subgroup_mul_card_quotient, him, Nat.card_range_of_injective inc.injective,
    mul_comm, Subgroup.index_eq_card]
