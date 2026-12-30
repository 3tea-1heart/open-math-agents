import OMAReductions.R_rational_matrix_zero_word_polynomial_R2
import Mathlib

theorem OMA.solution : OMA.R_rational_matrix_zero_word_polynomial_R2.H1 := by
  intro d X hfin htr
  -- two equal powers
  obtain ⟨i, j, hij, hX⟩ : ∃ i j : ℕ, i < j ∧ X ^ i = X ^ j := by
    have := hfin.to_subtype
    obtain ⟨x, y, hxy, hf⟩ :=
      Finite.exists_ne_map_eq_of_infinite (Set.rangeFactorization fun i : ℕ => X ^ i)
    have h' : X ^ x = X ^ y := congrArg Subtype.val hf
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, h'⟩
    · exact ⟨y, x, h, h'.symm⟩
  obtain ⟨p, hp⟩ : ∃ p, j = i + p := ⟨j - i, by omega⟩
  have hp0 : 0 < p := by omega
  have hper : ∀ k : ℕ, X ^ (i + k * p) = X ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc X ^ (i + (k + 1) * p) = X ^ (i + p) * X ^ (k * p) := by
              rw [← pow_add]; congr 1; ring
        _ = X ^ i * X ^ (k * p) := by rw [← hp, ← hX]
        _ = X ^ (i + k * p) := by rw [← pow_add]
        _ = X ^ i := ih
  obtain ⟨N, hN⟩ : ∃ N, N = (i + 1) * p := ⟨_, rfl⟩
  have hN1 : i + 1 ≤ N := by
    rw [hN]; exact Nat.le_mul_of_pos_right _ hp0
  have hperN : X ^ (i + N) = X ^ i := by rw [hN]; exact hper (i + 1)
  have hidem : IsIdempotentElem (X ^ N) := by
    show X ^ N * X ^ N = X ^ N
    rw [← pow_add]
    calc X ^ (N + N) = X ^ (N - i) * X ^ (i + N) := by rw [← pow_add]; congr 1; omega
      _ = X ^ (N - i) * X ^ i := by rw [hperN]
      _ = X ^ N := by rw [← pow_add]; congr 1; omega
  have htrN : (X ^ N).trace = 0 := htr N (by omega)
  have hlin : IsIdempotentElem (Matrix.toLin' (X ^ N)) := by
    show Matrix.toLin' (X ^ N) * Matrix.toLin' (X ^ N) = Matrix.toLin' (X ^ N)
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hidem.eq]
  have hlin0 : Matrix.toLin' (X ^ N) = 0 := by
    apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hlin
    rw [Matrix.trace_toLin'_eq]; exact htrN
  have hE0 : X ^ N = 0 := Matrix.toLin'.injective (hlin0.trans (map_zero _).symm)
  have hnil : IsNilpotent X := ⟨N, hE0⟩
  have hchar : X.charpoly = Polynomial.X ^ (Fintype.card (Fin d)) := by
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
    exact sub_eq_zero.mp this
  have hcayley := Matrix.aeval_self_charpoly X
  rw [hchar, Fintype.card_fin, map_pow, Polynomial.aeval_X] at hcayley
  exact hcayley
