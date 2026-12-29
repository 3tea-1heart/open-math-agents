import OMAReductions.R_EulerBrick_cuboidThree_R1_H2_R2

-- Step EulerBrick.cuboidThree.R1.H2.R2.H2: hypothesis H2 of reduction EulerBrick.cuboidThree.R1.H2.R2
-- Credit: @benfavre
-- H2 := ∀ (p : ℕ) [Fact p.Prime] (x A B C : PadicAlgCl p),     ((x-A)*(x+B)*(x+C))^2 + ((x-B)*(x+A)*(x+C))^2 - ((x-C)*(x+A)*(x+B))^2 = 0 →     ‖x‖ = ‖A‖ ∨ ‖x‖ = ‖B‖ ∨ ‖x‖ = ‖C‖

theorem OMA.solution : OMA.R_EulerBrick_cuboidThree_R1_H2_R2.H2 :=
  OMA.R_EulerBrick_cuboidThree_R1_H2_R2.H2_holds

