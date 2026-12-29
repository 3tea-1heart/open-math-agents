import OMAStatements.S_mo_118616_c2

namespace OMA.P_mo_118616_c2
open OMA.S_mo_118616_c2

/-- The step function on the integers. -/
noncomputable def H (i : ℤ) : ℂ := if 0 ≤ i then 1 else 0

/-- The step function on rotations, extended by `F (z * s) = F z`. -/
noncomputable def F : DihedralGroup 0 → ℂ
  | .r i => H i
  | .sr i => H (-(show ℤ from i))

theorem H_shift (i j : ℤ) (h : H (i + j) - H i ≠ 0) : -|j| ≤ i ∧ i ≤ |j| := by
  have h1 := neg_abs_le j
  have h2 := le_abs_self j
  by_contra hc
  apply h
  unfold H
  by_cases h0 : 0 ≤ i
  · rw [if_pos h0, if_pos (by omega), sub_self]
  · rw [if_neg h0, if_neg (by omega), sub_self]

theorem right_mem (g : DihedralGroup 0) : Memℓp (rightReg g F - F) 2 := by
  have key : Memℓp (rightReg g F - F) 0 := by
    rw [memℓp_zero_iff]
    obtain ⟨j, hj⟩ : ∃ j : ℤ, g = .r j ∨ g = .sr j := by
      cases g with
      | r j => exact ⟨j, Or.inl rfl⟩
      | sr j => exact ⟨j, Or.inr rfl⟩
    have fin : (Set.Icc (-|j|) |j|).Finite := Set.finite_Icc _ _
    refine ((fin.image (fun i : ℤ => (DihedralGroup.r i : DihedralGroup 0))).union
      (fin.image (fun i : ℤ => (DihedralGroup.sr i : DihedralGroup 0)))).subset ?_
    rintro (i | i) hx
    · refine Or.inl ⟨i, ?_, rfl⟩
      rcases hj with rfl | rfl
      · exact H_shift i j hx
      · have hx' : H (-((j : ℤ) - (show ℤ from i))) - H i ≠ 0 := hx
        rw [show -((j : ℤ) - (show ℤ from i)) = (show ℤ from i) + -j by ring] at hx'
        have := H_shift _ _ hx'
        rwa [abs_neg] at this
    · refine Or.inr ⟨i, ?_, rfl⟩
      have aux : ∀ i : ℤ, -|j| ≤ -i ∧ -i ≤ |j| → i ∈ Set.Icc (-|j|) |j| := by
        intro i h
        constructor <;> linarith [h.1, h.2]
      apply aux
      rcases hj with rfl | rfl
      · have hx' : H (-((show ℤ from i) + j)) - H (-(show ℤ from i)) ≠ 0 := hx
        rw [show -((show ℤ from i) + j) = -(show ℤ from i) + -j by ring] at hx'
        have := H_shift _ _ hx'
        rwa [abs_neg] at this
      · have hx' : H (j - (show ℤ from i)) - H (-(show ℤ from i)) ≠ 0 := hx
        rw [show j - (show ℤ from i) = -(show ℤ from i) + j by ring] at hx'
        exact H_shift _ _ hx'
  exact key.of_exponent_ge (by simp)

theorem left_not_mem : ¬ Memℓp (leftReg (DihedralGroup.sr 0 : DihedralGroup 0) F - F) 2 := by
  intro h
  have hs := h.summable (by norm_num)
  have inj : Function.Injective
      (fun n : ℕ => (DihedralGroup.r ((n : ℤ) + 1 : ℤ) : DihedralGroup 0)) := by
    intro a b hab
    have : ((a : ℤ) + 1 : ℤ) = (b : ℤ) + 1 := DihedralGroup.r.inj hab
    omega
  have h1 := hs.comp_injective inj
  have h2 : ∀ n : ℕ, (leftReg (DihedralGroup.sr 0 : DihedralGroup 0) F - F)
      (DihedralGroup.r ((n : ℤ) + 1 : ℤ)) = -1 := by
    intro n
    change H (-((0 : ℤ) + ((n : ℤ) + 1))) - H ((n : ℤ) + 1) = -1
    unfold H
    rw [if_neg (by omega), if_pos (by omega)]
    norm_num
  have h3 : Summable (fun _ : ℕ => (1 : ℝ)) := by
    refine h1.congr fun n => ?_
    simp only [Function.comp, h2]
    simp
  have h4 := h3.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h4)

end OMA.P_mo_118616_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118616_c2.main) := by
  intro h
  exact OMA.P_mo_118616_c2.left_not_mem
    (h (DihedralGroup 0) OMA.P_mo_118616_c2.F OMA.P_mo_118616_c2.right_mem (DihedralGroup.sr 0))
