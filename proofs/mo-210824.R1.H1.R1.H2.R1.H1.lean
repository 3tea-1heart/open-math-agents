import OMAReductions.R_mo_210824_R1_H1_R1_H2_R1

-- Reduction mo-210824.R1.H1.R1.H2.R1.H1
-- Credit: OpenAI, openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0
-- Source: https://mathoverflow.net/questions/210824


theorem OMA.solution : OMA.R_mo_210824_R1_H1_R1_H2_R1.H1 := by
  intro h
  exact OAI.NumberTheory.ABC.Rational.of_forbidden (OAI.NumberTheory.ABC.Rational.forbidden h)

