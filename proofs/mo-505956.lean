import OMAStatements.S_mo_505956
open OMA.S_mo_505956 Matrix

-- Everything is read off block multiplication: one cocycle lemma, one block expansion of the similitude identity.
theorem OMA.solution : type_of% @OMA.S_mo_505956.main := by
  have e {g} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) : fromBlocks (blkA M) (blkB M) (blkC M) (blkD M) = M := fromBlocks_toBlocks M
  have y g M N Z (h : IsUnit (blkC N * Z + blkD N).det) :
      siegelJ (M * N) Z = siegelJ M (siegelAct N Z) * siegelJ N Z ∧
      siegelAct (M * N) Z = @siegelAct g M (siegelAct N Z) := by
    have k A B : (A * blkA N + B * blkC N) * Z + (A * blkB N + B * blkD N) = (A * siegelAct N Z + B) * (blkC N * Z + blkD N) := by
      rw [Matrix.add_mul _ B, Matrix.mul_assoc A (siegelAct N Z), siegelAct, nonsing_inv_mul_cancel_right _ _ h]
      noncomm_ring
    have := fromBlocks_multiply (blkA M) (blkB M) (blkC M) (blkD M) (blkA N) (blkB N) (blkC N) (blkD N)
    rw [e, e, ← e (M * N), fromBlocks_inj] at this
    rw [siegelJ, siegelAct.eq_1 (M * N), this.1, this.2.1, this.2.2.1, this.2.2.2, k, k, Matrix.mul_inv_rev, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h]
    exact ⟨det_mul _ _, rfl⟩
  refine ⟨fun g M N a b h i => ⟨?_, ?_, ?_⟩, fun g M N Z h _ => y g M N Z h, fun g k M N a b f Z h _ => ?_, fun g k l f Z hl hk => ?_, fun k l m p hp => ⟨by ring, by ring, ?_, ?_⟩⟩
  · unfold isGSp at *
    rw [transpose_mul, mul_smul, ← i, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h]
    simp only [Matrix.mul_assoc]
  · have := congrArg det h
    have := (isUnit_det_J (Fin g) ℂ).ne_zero
    simp_all [← two_mul, sympJ, J]
    grind
  · rw [isGSp, sympJ, ← e M] at h
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] at h
    exact ⟨(add_neg_eq_zero.1 h.1).symm, (add_neg_eq_zero.1 h.2.2.2).symm, neg_injective (h.2.1 ▸ by abel)⟩
  · simp [gspSlash, y _ M N Z h, mul_pow]
    ring
  · have ⟨h, i⟩ : siegelAct (l • 1) Z = Z ∧ siegelJ (l • 1) Z = l ^ g := by
      rw [← fromBlocks_one, fromBlocks_smul]
      change (l • 1 * Z + l • 0) * (l • 0 * Z + l • 1)⁻¹ = Z ∧ (l • 0 * Z + l • 1).det = _
      simp [inv_eq_left_inv (show l⁻¹ • 1 * l • (1 : Matrix (Fin g) (Fin g) ℂ) = 1 by simp [hl, smul_smul]), hl, smul_smul]
    have ⟨m, n⟩ := Nat.even_mul_succ_self g
    have ⟨j, c⟩ := Nat.le.dest (show m + m ≤ k * g by nlinarith)
    use by simp [isGSp, smul_smul, sq], h, i
    rw [gspSlash, h, i, n, ← c, show m + m + j - (m + m) / 2 = m + j by omega]
    simp [← pow_mul, mul_comm g, ← c]
    field_simp
    ring_nf
    simp
  · rw [← zpow_add₀ (by linarith)]
    ring_nf
  · rw [zpow_eq_one_iff_right₀] <;> grind
