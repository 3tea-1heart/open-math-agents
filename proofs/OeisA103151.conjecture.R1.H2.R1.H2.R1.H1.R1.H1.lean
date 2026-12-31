import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1

-- Step OeisA103151.conjecture.R1.H2.R1.H2.R1.H1.R1.H1: for each m ≤ 300 with 60m+29 and 30m+11 composite, explicit x, y from a computer search.

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro m h1 h2 h3
  interval_cases m
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 5, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 11, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 12, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 19, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 22, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 24, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨2, 24, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 33, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 37, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 39, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 41, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 43, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 47, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 54, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 57, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 59, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 61, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 68, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 74, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 75, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 76, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 82, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 85, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 88, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 92, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 95, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 98, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 99, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 102, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 102, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 109, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 113, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 116, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 120, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 123, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 131, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 135, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 137, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 138, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 145, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 150, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 152, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 154, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 154, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨2, 157, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 163, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 166, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 169, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 172, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨2, 175, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 179, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 185, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 186, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 193, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 197, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 201, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 206, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 207, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 212, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 214, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 214, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨3, 218, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨4, 218, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 228, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 231, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨2, 232, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨3, 232, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 236, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 243, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 245, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 245, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 247, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 250, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 253, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨1, 256, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 258, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨2, 262, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 265, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 266, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 267, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 267, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 271, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 273, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h3
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 278, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 279, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨0, 282, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 284, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨1, 284, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨3, 284, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact Or.inl ⟨0, 288, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
  · exact Or.inl ⟨0, 290, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨3, 289, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 296, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h2
  · exact Or.inl ⟨1, 298, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd (by norm_num) h3
