import OMAStatements.S_mo_453935_c2

namespace OMA.P_mo_453935_c2
open OMA.S_mo_453935_c2 Filter Topology

def F (q : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ := ![q.2 0 + q.1 0, (q.2 1 - q.1 0) ^ 2]

def B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

def s₀ (p : Fin 1 → ℝ) : Fin 2 → ℝ := ![-p 0, p 0]
def D : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 1]

lemma F_zero (p : Fin 1 → ℝ) (x : Fin 2 → ℝ) (h : F (p, x) = 0) : x = s₀ p := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [F] at h0 h1
  funext i
  fin_cases i
  · simp [s₀]; linarith
  · simp [s₀]; linarith

lemma sel : IsLocalSelection F 0 0 s₀ := by
  refine ⟨?_, Eventually.of_forall fun p => ?_⟩
  · funext i; fin_cases i <;> simp [s₀]
  · funext i; fin_cases i <;> simp [s₀, F]

lemma hs₀ : HasStrictFDerivAt s₀ (toMap D) 0 := by
  have h : s₀ = fun p => toMap D p := by
    funext p i
    fin_cases i <;> simp [s₀, toMap, D, Matrix.mulVec, dotProduct]
  rw [h]
  exact (toMap D).hasStrictFDerivAt

lemma hF : HasStrictFDerivAt F ((toMap B).coprod (toMap A)) (0, 0) := by
  have hp : HasStrictFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 2 → ℝ) => q.1 0)
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))) (0, 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))).hasStrictFDerivAt
  have hx (i : Fin 2) : HasStrictFDerivAt (fun q : (Fin 1 → ℝ) × (Fin 2 → ℝ) => q.2 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))) (0, 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 2 → ℝ))).hasStrictFDerivAt
  rw [hasStrictFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((hx 0).add hp).congr_fderiv ?_
    ext v <;> simp [toMap, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine (((hx 1).sub hp).pow 2).congr_fderiv ?_
    ext v <;> simp [toMap, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end OMA.P_mo_453935_c2

open OMA.S_mo_453935_c2 OMA.P_mo_453935_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453935_c2.main) := by
  intro H
  obtain ⟨s, ⟨_, hs⟩, hd⟩ := H 1 2 2 le_rfl F 0 0 B A A
    (by funext i; fin_cases i <;> simp [F]) hF
    (by
      intro j
      apply Submodule.subset_span
      refine ⟨0, ?_⟩
      funext i
      fin_cases j; fin_cases i <;> simp [A, B, Matrix.col])
    (by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two])
    ⟨s₀, sel, _, hs₀⟩
  have he : s₀ =ᶠ[nhds 0] s := hs.mono fun p hp => (F_zero p _ hp).symm
  have key : ∀ M : Matrix (Fin 2) (Fin 1) ℝ, HasStrictFDerivAt s (toMap M) 0 → M 1 0 = 1 := by
    intro M hM
    have h := (hM.hasFDerivAt.congr_of_eventuallyEq he).unique hs₀.hasFDerivAt
    have h1 := congrFun (DFunLike.congr_fun h (fun _ => 1)) 1
    simpa [toMap, D, Matrix.mulVec, dotProduct] using h1
  rcases hd with h | h
  · have := key _ h
    simp [A, B, Matrix.mul_apply] at this
  · have := key _ h
    simp [A, B, Matrix.mul_apply] at this
