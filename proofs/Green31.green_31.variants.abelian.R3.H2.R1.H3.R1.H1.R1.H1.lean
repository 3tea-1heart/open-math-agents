import OMAReductions.R_Green31_green_31_variants_abelian_R3_H2_R1_H3_R1_H1_R1

-- Step Green31.green_31.variants.abelian.R3.H2.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Green31.green_31.variants.abelian.R3.H2.R1.H3.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/442205fbb32724597a1ad2c02af95c27652b30dd/reductions/Green31.green_31.variants.abelian.R3.H2.R1.H3.R1.H1.R1.lean

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R3_H2_R1_H3_R1_H1_R1.H1 := by
  intro G _ _ _ hi _ h
  have hj : Function.Injective (0 : ZMod 1 →+ G) :=
    fun _ _ _ => Subsingleton.elim _ _
  have hsize := h 1 (by decide) 0 hj
  omega
