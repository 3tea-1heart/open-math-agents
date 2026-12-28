import OMAReductions.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1_H3_R1

-- Source: https://arxiv.org/abs/1401.0300v46 (8.8b), abelian chain step
-- Credit: @PythonProgrammer77
-- In fact the assertion needs neither noncommutativity nor torsion-freeness.
private theorem misses_chain {G : Type} [Group G] (hc : ∀ a b : G, a * b = b * a)
    (fg : Group.FG G) (a : ℕ → G)
    (ha : ∀ i, ∃ k : ℤ, a (i+1) ^ k = a i)
    (hs : ∀ i, ¬ ∃ k : ℤ, IsConj (a (i+1)) (a i ^ k)) :
    ∃ x : G, ∀ i, ¬ ∃ k : ℤ, IsConj x (a i ^ k) := by
  letI : CommGroup G := { ‹Group G› with mul_comm := hc }
  have hm : Monotone (fun i => Subgroup.zpowers (a i)) := by
    apply monotone_nat_of_le_succ
    intro i
    exact Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr (ha i))
  by_contra! h
  choose f k he using h
  obtain ⟨S, hS⟩ := Group.fg_def.mp fg
  let n := S.sup f
  have ht : (⊤ : Subgroup G) ≤ Subgroup.zpowers (a n) := by
    rw [← hS, Subgroup.closure_le]
    intro g hg
    exact hm (show f g ≤ n from Finset.le_sup (f := f) hg)
      (Subgroup.mem_zpowers_iff.mpr ⟨k g, (isConj_iff_eq.mp (he g)).symm⟩)
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (ht (Subgroup.mem_top (a (n+1))))
  exact hs n ⟨r, isConj_iff_eq.mpr hr.symm⟩

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8b_R1_H3_R1_H3_R1.H1 := by
  intro G inst hc fp _ _
  obtain ⟨n, φ, hφ, _⟩ := fp.out
  exact misses_chain hc (Group.fg_of_surjective hφ)
