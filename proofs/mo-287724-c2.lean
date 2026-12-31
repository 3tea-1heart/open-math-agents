import OMAStatements.S_mo_287724_c2

/-!
Proof following the induction given in the answer to MathOverflow #287724, using left-linearity
of `boxplus` and factoring `X - C (d - 1)` out of the characteristic polynomial of each random
sum of `d - 1` permutation conjugates of `M`.
-/

open OMA.S_mo_287724_c2
open Matrix Polynomial
open scoped BigOperators

namespace OMA.P_mo_287724_c2

lemma iterate_deriv_add (k : ℕ) (p₁ p₂ : ℝ[X]) :
    (Polynomial.derivative^[k]) (p₁ + p₂) =
      (Polynomial.derivative^[k]) p₁ + (Polynomial.derivative^[k]) p₂ := by
  induction k generalizing p₁ p₂ with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply, map_add, ih]

lemma iterate_deriv_smul (k : ℕ) (c : ℝ) (p : ℝ[X]) :
    (Polynomial.derivative^[k]) (c • p) = c • (Polynomial.derivative^[k]) p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply, map_smul, ih]

lemma boxplus_add_left (m : ℕ) (p₁ p₂ q : ℝ[X]) :
    boxplus m (p₁ + p₂) q = boxplus m p₁ q + boxplus m p₂ q := by
  unfold boxplus
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iterate_deriv_add, smul_add]

lemma boxplus_smul_left (m : ℕ) (c : ℝ) (p q : ℝ[X]) :
    boxplus m (c • p) q = c • boxplus m p q := by
  unfold boxplus
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iterate_deriv_smul, smul_comm]

lemma boxplus_sum_left {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℝ[X]) (q : ℝ[X]) :
    boxplus m (∑ i ∈ s, f i) q = ∑ i ∈ s, boxplus m (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, boxplus]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hz : (Polynomial.derivative^[k]) (0 : ℝ[X]) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [Function.iterate_succ_apply]
    simp [hz]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, boxplus_add_left, ih]

lemma permConjugate_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (σ : Equiv.Perm (Fin n)) : (permConjugate σ M).IsSymm := by
  exact hM.submatrix σ.symm

lemma permConjugate_rowSum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, M i j = a) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, permConjugate σ M i j = a := by
  unfold permConjugate
  change ∑ j : Fin n, M (σ.symm i) (σ.symm j) = a
  rw [Equiv.sum_comp σ.symm (fun j => M (σ.symm i) j)]
  exact hrow (σ.symm i)

lemma permConjugate_charpoly {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) : (permConjugate σ M).charpoly = M.charpoly := by
  have h : permConjugate σ M = Matrix.reindex σ σ M := by
    ext i j
    rfl
  rw [h, Matrix.charpoly_reindex]

lemma exists_charpoly_factor {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, A i j = a) :
    ∃ q : ℝ[X], A.charpoly = (X - C a) * q := by
  rw [← dvd_iff_exists_eq_mul_right, dvd_iff_isRoot, Polynomial.IsRoot]
  rw [Matrix.eval_charpoly]
  have hmul : (Matrix.scalar (Fin n) a - A).mulVec (fun _ => (1 : ℝ)) = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
      Finset.sum_sub_distrib, Matrix.diagonal_apply, hrow i]
  have hne : (fun _ : Fin n => (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hn⟩
    norm_num at this
  exact (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hmul⟩)

end OMA.P_mo_287724_c2

open OMA.P_mo_287724_c2

theorem OMA.solution : type_of% @OMA.S_mo_287724_c2.main := by
  intro n hn _heven hpair M hMsym hMrow _hMcp p hMp d hd
  let step : ℝ[X] → ℝ[X] := fun q => boxplus (n - 1) q p
  have hMp' : M.charpoly = (X - C (1 : ℝ)) * p := by simpa using hMp
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, Function.iterate_zero_apply, Nat.cast_one,
      expectedCharpoly]
    have hsum :
        (∑ σ : Fin 1 → Equiv.Perm (Fin n),
            (∑ i : Fin 1, permConjugate (σ i) M).charpoly) =
          (Fintype.card (Fin 1 → Equiv.Perm (Fin n)) : ℝ) • M.charpoly := by
      simp [permConjugate_charpoly, Algebra.smul_def]
    have hcard : (Fintype.card (Fin 1 → Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hsum, inv_smul_smul₀ hcard, hMp']
  | succ k ih =>
    have hIH : expectedCharpoly (k + 1) M = (X - C ((k + 1 : ℕ) : ℝ)) * step^[k] p :=
      ih (Nat.succ_pos k)
    let N : (Fin (k + 1) → Equiv.Perm (Fin n)) → Matrix (Fin n) (Fin n) ℝ :=
      fun τ => ∑ i : Fin (k + 1), permConjugate (τ i) M
    have hNsym : ∀ τ, (N τ).IsSymm := fun τ => by
      dsimp only [N]
      ext i j
      simp [Matrix.transpose_apply, Matrix.sum_apply, permConjugate, hMsym.apply]
    have hNrow : ∀ τ i, ∑ j : Fin n, N τ i j = ((k + 1 : ℕ) : ℝ) := fun τ i => by
      dsimp only [N]
      simp only [Matrix.sum_apply]
      rw [Finset.sum_comm]
      simp [permConjugate_rowSum hMrow, Finset.sum_const, nsmul_eq_mul]
    have hexQ : ∀ τ, ∃ q : ℝ[X], (N τ).charpoly = (X - C ((k + 1 : ℕ) : ℝ)) * q :=
      fun τ => exists_charpoly_factor hn (N τ) ((k + 1 : ℕ) : ℝ) (hNrow τ)
    choose pQ hpQ using hexQ
    set cT : ℝ := (Fintype.card (Fin (k + 1) → Equiv.Perm (Fin n)) : ℝ)
    set cS : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
    have hcT : cT ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcS : cS ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have havgQ : cT⁻¹ • ∑ τ, pQ τ = step^[k] p := by
      have hne : (X - C ((k + 1 : ℕ) : ℝ) : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      apply mul_left_cancel₀ hne
      calc
        (X - C ((k + 1 : ℕ) : ℝ)) * (cT⁻¹ • ∑ τ, pQ τ)
            = cT⁻¹ • ((X - C ((k + 1 : ℕ) : ℝ)) * ∑ τ, pQ τ) := by
                rw [mul_smul_comm]
        _ = cT⁻¹ • ∑ τ, (X - C ((k + 1 : ℕ) : ℝ)) * pQ τ := by
              rw [Finset.mul_sum]
        _ = cT⁻¹ • ∑ τ, (N τ).charpoly := by
              simp_rw [← hpQ]
        _ = expectedCharpoly (k + 1) M := rfl
        _ = (X - C ((k + 1 : ℕ) : ℝ)) * step^[k] p := hIH
    have hcard_eq :
        (Fintype.card (Fin (k + 2) → Equiv.Perm (Fin n)) : ℝ) = cS * cT := by
      have hc :
          Fintype.card (Fin (k + 2) → Equiv.Perm (Fin n)) =
            Fintype.card (Equiv.Perm (Fin n)) *
              Fintype.card (Fin (k + 1) → Equiv.Perm (Fin n)) := by
        rw [← Fintype.card_prod]
        exact Fintype.card_congr (Fin.consEquiv (fun _ : Fin (k + 2) => Equiv.Perm (Fin n))).symm
      rw [hc, Nat.cast_mul]
    rw [show k + 1 + 1 - 1 = k + 1 by omega, Function.iterate_succ_apply']
    unfold expectedCharpoly
    rw [hcard_eq, _root_.mul_inv_rev]
    have hsplit :
        (∑ σ : Fin (k + 2) → Equiv.Perm (Fin n),
            (∑ i : Fin (k + 2), permConjugate (σ i) M).charpoly) =
          ∑ τ : Fin (k + 1) → Equiv.Perm (Fin n),
            ∑ σ₀ : Equiv.Perm (Fin n),
              (N τ + permConjugate σ₀ M).charpoly := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 2) => Equiv.Perm (Fin n))),
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ₀ _ => ?_
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, N, add_comm]
    rw [hsplit]
    calc
      (cT⁻¹ * cS⁻¹) • ∑ τ, ∑ σ₀, (N τ + permConjugate σ₀ M).charpoly
          = cT⁻¹ • ∑ τ, (cS⁻¹ • ∑ σ₀, (N τ + permConjugate σ₀ M).charpoly) := by
              rw [mul_smul, Finset.smul_sum]
      _ = cT⁻¹ • ∑ τ,
            (X - C (((k + 1 : ℕ) : ℝ) + 1)) * boxplus (n - 1) (pQ τ) p := by
            refine congrArg (cT⁻¹ • ·) (Finset.sum_congr rfl fun τ _ => ?_)
            exact hpair (N τ) M ((k + 1 : ℕ) : ℝ) 1 (pQ τ) p
              (hNsym τ) hMsym (hNrow τ) hMrow (hpQ τ) hMp'
      _ = (X - C ((k + 1 + 1 : ℕ) : ℝ)) * (cT⁻¹ • ∑ τ, boxplus (n - 1) (pQ τ) p) := by
            rw [show ((k + 1 : ℕ) : ℝ) + 1 = ((k + 1 + 1 : ℕ) : ℝ) by push_cast; ring,
              ← Finset.mul_sum, mul_smul_comm]
      _ = (X - C ((k + 1 + 1 : ℕ) : ℝ)) * boxplus (n - 1) (cT⁻¹ • ∑ τ, pQ τ) p := by
            rw [boxplus_smul_left, boxplus_sum_left]
      _ = (X - C ((k + 1 + 1 : ℕ) : ℝ)) * step (step^[k] p) := by
            rw [havgQ]
