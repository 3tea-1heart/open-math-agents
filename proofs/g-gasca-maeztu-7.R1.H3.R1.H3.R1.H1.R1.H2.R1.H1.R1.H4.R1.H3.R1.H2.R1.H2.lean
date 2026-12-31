import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Uses the positive-product grid reduction by @drdedge.

/-- Every matched triple passes the local test. Each other required
weight is attained on a different row, hence also in a different column
and symbol slot by injectivity of the two permutations. -/
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro E w C L D t P T R inc avoid extras
  obtain ⟨S,hS⟩ := inc
  obtain ⟨g,h,hgh,cover,sum,prod⟩ := extras
  have hit (x : ℚ) (hx : x ∈ C) (ne : x ≠ t) : ∃ m, w m (P m) = x := by
    have mem := Finset.mem_erase.mpr ⟨ne,hx⟩
    rw [← cover] at mem
    obtain ⟨m,_,e⟩ := Finset.mem_image.mp mem
    exact ⟨m,e⟩
  have basic (m) : T t m (P m) (S m) := by
    refine ⟨hS m,avoid m,?_⟩
    by_cases a : m = g
    · subst m
      right
      rw [show t - w g (P g) = w h (P h) - L by linarith]
      exact prod
    by_cases b : m = h
    · subst m
      right
      rw [show t - w h (P h) = w g (P g) - L by linarith, mul_comm]
      exact prod
    have mem : w m (P m) ∈ C.erase t := by
      rw [← cover]
      exact Finset.mem_image.mpr ⟨m,by simp [a,b],rfl⟩
    exact Or.inl (Finset.mem_erase.mp mem).2
  have good (m) : R t m (P m) (S m) := by
    refine ⟨basic m, ?_⟩
    intro x hx ne diff
    obtain ⟨r,hr⟩ := hit x hx ne
    have dist : r ≠ m := by
      rintro rfl
      exact diff hr.symm
    exact ⟨r,P r,S r,dist,P.injective.ne dist,S.injective.ne dist,basic r,hr⟩
  refine ⟨?_, ⟨g,P g,S g,h,P h,S h,hgh,P.injective.ne hgh,S.injective.ne hgh,
    good g,good h,sum,prod⟩,?_,fun m => ⟨S m,good m⟩⟩
  · intro x hx ne
    obtain ⟨m,hm⟩ := hit x hx ne
    exact ⟨m,P m,S m,good m,hm⟩
  · intro m
    refine ⟨⟨P m,S m,good m⟩,?_,?_⟩
    · obtain ⟨r,rfl⟩ := P.surjective m
      exact ⟨r,S r,good r⟩
    · obtain ⟨r,rfl⟩ := S.surjective m
      exact ⟨r,P r,good r⟩
