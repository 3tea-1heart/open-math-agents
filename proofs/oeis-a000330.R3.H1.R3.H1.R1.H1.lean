import OMAReductions.R_oeis_a000330_R3_H1_R3_H1_R1

-- Step oeis-a000330.R3.H1.R3.H1.R1.H1: hypothesis H1 of reduction oeis-a000330.R3.H1.R3.H1.R1
-- Credit: @MonMothma1ABY
-- H1 := ∃ d U V : ℤ,   let D := -6 * d   0 < d ∧   V^2 = U^3 - D^2 * U + D^3 * (2 * d * (d^2 - 1) - 24 * 5323) ∧   D ∣ U ∧ D^2 ∣ V ∧ Odd (U / D) ∧ Even (d - 1 + V / D^2)

open OMA.S_oeis_a000330

-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/proofs/oeis-a000330.R3.H1.R1.H2.lean#L14-L18 (via LTS Wiki)
lemma square_pyramidal_5323 :
    (5323 : ℤ) = generalizedPolygonalPyramidal 4 (-7531886055067) +
      generalizedPolygonalPyramidal 4 (-42268493457962) +
      generalizedPolygonalPyramidal 4 42348061588074 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000330_R3_H1_R3_H1_R1.H1 := by
  -- The parent equivalence reorders the indices to obtain a positive gap.
  exact (OMA.R_oeis_a000330_R3_H1_R3_H1_R1.represented_iff_curve
    (by decide : (0 : ℤ) < 5323)).mp
    ⟨-7531886055067, -42268493457962, 42348061588074, square_pyramidal_5323⟩
