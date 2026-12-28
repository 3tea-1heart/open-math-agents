import OMAReductions.R_mo_184793_R1

/-!
Diagonalize the positive semidefinite matrix. The number of nonzero eigenvalues is its rank,
so the corresponding eigenvectors, scaled by the square roots of the eigenvalues, fit into
the columns of a `k × n` Gram factor.
-/

open Matrix

theorem OMA.solution : OMA.R_mo_184793_R1.H1 := by
  classical
  intro n k G hG hrank
  let h := hG.1
  let lam := h.eigenvalues
  let U : Matrix (Fin k) (Fin k) ℝ := h.eigenvectorUnitary
  have hspec : ∀ i j, G i j = ∑ l, lam l * U i l * U j l := by
    intro i j
    have hs := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    conv_lhs => rw [hs]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal]
    simp [lam, U, Matrix.star_apply, mul_comm]
  let S := {l : Fin k // lam l ≠ 0}
  have hcard : Fintype.card S ≤ n := by
    rw [← h.rank_eq_card_non_zero_eigs]; exact hrank
  let e : S ↪ Fin n := (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hcard)
  let col : Fin k → Fin k → ℝ := fun i l => Real.sqrt (lam l) * U i l
  let B : Matrix (Fin k) (Fin n) ℝ := fun i c => ∑ s : S, if e s = c then col i s.1 else 0
  have hB : ∀ i (s : S), B i (e s) = col i s.1 := by
    intro i s
    show (∑ t : S, if e t = e s then col i t.1 else 0) = _
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      exact if_neg (fun h' => ht (e.injective h'))
    · simp
  have hB0 : ∀ i c, c ∉ Finset.univ.image e → B i c = 0 := by
    intro i c hc
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg]
    intro hs
    exact hc (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩)
  refine ⟨B, ?_⟩
  ext i j
  rw [hspec, Matrix.mul_apply]
  have h1 : ∑ c, B i c * B.transpose c j = ∑ s : S, col i s.1 * col j s.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image (fun a _ b _ hab => e.injective hab)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.transpose_apply, hB, hB]
    · intro c _ hc
      rw [hB0 i c hc, zero_mul]
  rw [h1]
  have h2 : ∑ s : S, col i s.1 * col j s.1 = ∑ s : S, lam s.1 * U i s.1 * U j s.1 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hnn : 0 ≤ lam s.1 := hG.eigenvalues_nonneg s.1
    calc col i s.1 * col j s.1 = (Real.sqrt (lam s.1) * Real.sqrt (lam s.1)) * U i s.1 * U j s.1 := by
          simp only [col]; ring
      _ = _ := by rw [Real.mul_self_sqrt hnn]
  rw [h2, ← Finset.sum_subtype (Finset.univ.filter fun l => lam l ≠ 0) (by simp)
    (fun l => lam l * U i l * U j l)]
  rw [Finset.sum_filter_of_ne]
  intro l _ hl h0
  exact hl (by simp [h0])
