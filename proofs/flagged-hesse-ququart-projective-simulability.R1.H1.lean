import OMAReductions.R_flagged_hesse_ququart_projective_simulability_R1
import Mathlib

-- Credit: @longvvy

open Matrix ComplexOrder OMA.S_flagged_hesse_ququart_projective_simulability in
theorem OMA.solution : OMA.R_flagged_hesse_ququart_projective_simulability_R1.H1 := by
  intro ⟨L, p, P, _, hp_nn, hp_sum, hP_proj, hP_orth, hP_sum, hP_rep⟩
  exfalso
  obtain ⟨j₀, -, hp₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp_sum.trans_ne one_ne_zero)
  have key : ∀ a (h : Fin 4 → ℂ) (s : ℂ), flaggedHesse a = s • vecMulVec h (star h) → ∀ i, h i = 1 →
      P j₀ a = P j₀ a i i • vecMulVec h (star h) := by
    intro a h s hF i hi
    have hk : ∀ w, star h ⬝ᵥ w = 0 → P j₀ a *ᵥ w = 0 := by
      intro w hw
      have h0 : ∑ j, (p j : ℂ) * (star (P j a *ᵥ w) ⬝ᵥ (P j a *ᵥ w)) = 0 := by
        trans star w ⬝ᵥ (flaggedHesse a *ᵥ w)
        · rw [show flaggedHesse a = ∑ j, (p j : ℂ) • P j a by simpa [depolarize] using hP_rep a,
            sum_mulVec, dotProduct_sum]
          congr with j
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
            (hP_proj j a).1, (hP_proj j a).2]
        · simp [hF, smul_mulVec, vecMulVec_mulVec, hw]
      simpa [hp₀] using congrFun ((Fintype.sum_eq_zero_iff_of_nonneg fun j =>
        mul_nonneg (Complex.zero_le_real.2 (hp_nn j)) (dotProduct_star_self_nonneg _)).1 h0) j₀
    have row : ∀ k l, P j₀ a k l = P j₀ a k i * star (h l) := fun k l => by
      have := congrFun (hk (Pi.single l 1 - Pi.single i (star (h l))) (by simp [dotProduct_sub, hi])) k
      simpa [mulVec_sub, sub_eq_zero, mul_comm] using this
    have herm := IsHermitian.apply (hP_proj j₀ a).1
    ext k l
    rw [row, ← herm k i, row i, star_mul', herm, star_star]
    simp [vecMulVec_apply, mul_assoc]
  have hz : ∀ r k, z r k ⟨(r+1)%3, by omega⟩ = 1 := by
    intro r k
    have : (r+1)%3 ≠ (r+2)%3 := by omega
    simp [z, e, this]
  have hH := fun (a : Fin 10) (ha : a.val < 9) =>
    key a (z (a/3) (a%3)) _ (if_pos ha) _ (hz _ _)
  have hne : ∀ r s k l, r < 3 → s < 3 → r ≠ s → star (z r k) ⬝ᵥ z s l ≠ 0 := by
    intro r s k l hr hs h
    have : ω ≠ 0 := fun h => by simpa [ω] using congrArg Complex.re h
    interval_cases r <;> interval_cases s <;> simp_all [z, e, dotProduct, Fin.sum_univ_four]
  obtain ⟨r, hr, h0⟩ : ∃ r < 3, ∀ a : Fin 10, a.val < 9 → a.val/3 ≠ r → P j₀ a = 0 := by
    by_cases h : ∃ a : Fin 10, a.val < 9 ∧ P j₀ a ≠ 0
    · obtain ⟨a, ha, hQ⟩ := h
      refine ⟨a.val/3, by omega, fun b hb h => ?_⟩
      have := hP_orth j₀ a b (h <| · ▸ rfl)
      rw [hH a ha, hH b hb, smul_mul_smul_comm, vecMulVec_mul_vecMulVec] at this
      have := congrFun (congrFun this ⟨(a/3+1)%3, by omega⟩) ⟨(b/3+1)%3, by omega⟩
      simp [vecMulVec_apply, hz, hne (a/3) (b/3) (a%3) (b%3) (by omega) (by omega) h.symm] at this
      rw [hH b hb, this.resolve_left fun h => hQ (by rw [hH a ha, h, zero_smul]), zero_smul]
    · exact ⟨0, by omega, fun a ha _ => by_contra fun hQ => h ⟨a, ha, hQ⟩⟩
  have := congrFun (congrFun (hP_sum j₀) ⟨r, by omega⟩) ⟨r, by omega⟩
  rw [Matrix.sum_apply, Finset.sum_eq_zero] at this
  · simp at this
  intro a _
  by_cases ha : a.val < 9
  · by_cases har : a.val/3 = r
    · subst har
      have : a.val/3 ≠ (a.val/3+1)%3 ∧ a.val/3 ≠ (a.val/3+2)%3 := by omega
      rw [hH a ha]
      simp [z, e, vecMulVec_apply, this]
    · rw [h0 a ha har]; rfl
  · rw [key a (e 3) 1 (by simp [flaggedHesse, ha]) 3 (by simp [e])]
    simp [e, vecMulVec_apply, hr.ne]
