import OMAStatements.S_mo_371175_c2

namespace OMA.P_mo_371175_c2

open OMA.S_mo_371175_c2

/-- A matrix of rank at most `k` factors through `Fin k`. -/
lemma exists_factor {K : Type*} [Field K] {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]
    [DecidableEq C] {k : ℕ} (M : Matrix R C K) (h : M.rank ≤ k) :
    ∃ (X : Matrix R (Fin k) K) (Y : Matrix (Fin k) C K), M = X * Y := by
  have h1 : Module.finrank K (LinearMap.range M.mulVecLin) ≤ Module.finrank K (Fin k → K) := by
    simpa [Matrix.rank] using h
  obtain ⟨g, hg⟩ := finrank_le_iff_exists_linearMap.mp h1
  obtain ⟨l, hl⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  refine ⟨LinearMap.toMatrix' ((LinearMap.range M.mulVecLin).subtype ∘ₗ l),
    LinearMap.toMatrix' (g ∘ₗ M.mulVecLin.rangeRestrict), ?_⟩
  rw [← LinearMap.toMatrix'_comp]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun x => ?_
  have h2 := LinearMap.congr_fun hl (M.mulVecLin.rangeRestrict x)
  have h3 : l (g (M.mulVecLin.rangeRestrict x)) = M.mulVecLin.rangeRestrict x := h2
  change M.mulVec x = ((l (g (M.mulVecLin.rangeRestrict x)) : LinearMap.range M.mulVecLin) : R → K)
  rw [h3]
  rfl

lemma sum_mul_sum_eq {K : Type*} [Field K] {m n p q k : ℕ}
    (A : Fin m → Matrix (Fin p) (Fin k) K) (B : Fin n → Matrix (Fin k) (Fin q) K)
    (u : Fin m → K) (v : Fin n → K) :
    (∑ i, u i • A i) * (∑ j, v j • B j) = ∑ i, ∑ j, (u i * v j) • (A i * B j) := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul_comm]

lemma separates_iff {K : Type*} [Field K] {m n p q k : ℕ}
    (C : Fin m → Fin n → Matrix (Fin p) (Fin q) K)
    (A : Fin m → Matrix (Fin p) (Fin k) K) (B : Fin n → Matrix (Fin k) (Fin q) K) :
    (∀ (u : Fin m → K) (v : Fin n → K), F C u v = (∑ i, u i • A i) * (∑ j, v j • B j)) ↔
      blockMatrix C = stack A * sideBySide B := by
  constructor
  · intro h
    have hC : ∀ i j, C i j = A i * B j := by
      intro i j
      have := h (Pi.single i 1) (Pi.single j 1)
      simpa [F, Pi.single_apply, ite_smul] using this
    ext r c
    simp [blockMatrix, stack, sideBySide, hC, Matrix.mul_apply]
  · intro h u v
    rw [sum_mul_sum_eq, F]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext a b
    have := congrFun (congrFun h (i, a)) (j, b)
    simpa [blockMatrix, stack, sideBySide, Matrix.mul_apply] using this

end OMA.P_mo_371175_c2

open OMA.S_mo_371175_c2 OMA.P_mo_371175_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_371175_c2.main := by
  intro K _ m n p q k C
  refine ⟨separates_iff C, ?_, ?_⟩
  · rintro ⟨A, B, h⟩
    rw [(separates_iff C A B).mp h]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  · intro h
    obtain ⟨X, Y, hXY⟩ := exists_factor (blockMatrix C) h
    exact ⟨fun i => Matrix.of fun a s => X (i, a) s, fun j => Matrix.of fun s b => Y s (j, b),
      (separates_iff C _ _).mpr hXY⟩
