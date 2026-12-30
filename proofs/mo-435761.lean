import OMAStatements.S_mo_435761
import Mathlib

namespace Mo435761Proof

open OMA.S_mo_435761 Matrix Polynomial

/-- The multiplicative group `G_m = GL_1` over `ℚ`, defined by the empty set of equations. -/
abbrev Gm : AffineAlgebraicGroup :=
  ⟨1, ∅, fun _ _ _ _ => nofun, fun _ _ _ _ _ _ _ _ => nofun, fun _ _ _ _ _ _ => nofun⟩

lemma disproof_main : ¬ (type_of% @OMA.S_mo_435761.main) := by
  intro hall
  obtain ⟨H, f, e, he_mul, he_comp⟩ := hall Gm
  let g : ℚˣ →* Gm.points ℚ := (GeneralLinearGroup.scalar (Fin 1)).codRestrict _ fun _ _ => nofun
  have hg (t : ℚˣ) (a b : Fin 1) : (g t).1.1 a b = t.1 := if_pos (Subsingleton.elim a b)
  let two : ℚˣ := .mk0 2 two_ne_zero
  -- The 2-adic valuation shows that `2` survives in the rationalised abelianisation.
  let v : Gm.points ℚ →* Multiplicative ℤ :=
    .mk' (fun q => .ofAdd (padicValRat 2 q.1.1.det)) fun a b => by
      rw [← ofAdd_add, ← padicValRat.mul a.1.det_ne_zero b.1.det_ne_zero, ← det_mul]
      rfl
  have h2 : padicValRat 2 2 = 1 := padicValRat.self one_lt_two
  have hv : abRatMap (g two) ≠ 0 := fun h => by
    have := congrArg (fun z => TensorProduct.lid ℤ ℚ
      ((Abelianization.lift v).toAdditiveLeft.toIntLinearMap.rTensor ℚ z)) h
    simp [abRatMap, v, hg, two, h2] at this
  -- The matrix entries of `f (g t)` are Laurent polynomials in `t`, with coefficients `c`.
  let Φ : MvPolynomial (Option (Fin 1 × Fin 1)) ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ ℤ :=
    MvPolynomial.aeval fun x => .single (x.elim (-1) fun _ => 1) 1
  let c (i j) := (Φ (f.poly i j)).coeff
  let K := Finset.univ.sup fun x : Fin H.dim × Fin H.dim => (c x.1 x.2).support
  let F (t) := (f.toFun ℚ (g t)).1.1
  have hF (t i j) : F t i j = ∑ k ∈ K, c i j k * (t ^ k : ℚˣ).1 := by
    have h : MvPolynomial.aeval (glCoord (g t).1) = (AddMonoidAlgebra.lift ℚ ℚ ℤ
        ((Units.coeHom ℚ).comp (zpowersHom ℚˣ t))).comp Φ :=
      MvPolynomial.algHom_ext fun x => by
        rcases x with _ | ⟨a, b⟩ <;>
          simp only [Φ, MvPolynomial.aeval_X, AlgHom.comp_apply, AddMonoidAlgebra.lift_single] <;>
          simp [glCoord, hg]
    refine (f.map_entry ℚ (g t) i j).trans ?_
    rw [h, AlgHom.comp_apply, AddMonoidAlgebra.lift_apply, Finsupp.sum_of_support_subset _
      (Finset.le_sup (f := fun x : Fin H.dim × Fin H.dim => (c x.1 x.2).support)
        (Finset.mem_univ (i, j)))]
    all_goals simp [c, K]
  -- Every `t ^ k`-coefficient column of `f ∘ g` is an eigenvector of all `f (g s)`.
  have li : LinearIndependent ℚ fun (k : ℤ) (t : ℚˣ) => (t ^ k : ℚˣ).1 :=
    (linearIndependent_monoidHom ℚˣ ℚ).comp (fun k => (Units.coeHom ℚ).comp (zpowGroupHom k))
      fun a b h => zpow_right_injective₀ (two_pos (α := ℚ)) (by norm_num)
        (by simpa [two] using DFunLike.congr_fun h two)
  have eig (s j k) (hk : k ∈ K) : F s *ᵥ (c · j k) = (s ^ k : ℚˣ).1 • (c · j k) := by
    ext i
    refine sub_eq_zero.1 (linearIndependent_iff'.1 li K
      (fun k => ∑ x, F s i x * c x j k - (s ^ k : ℚˣ).1 * c i j k) ?_ k hk)
    ext t
    have : F (s * t) i j = ∑ x, F s i x * F t x j := by simp [F, Matrix.mul_apply]
    simp only [hF (s * t), hF t, Finset.mul_sum, mul_zpow, Units.val_mul] at this
    rw [Finset.sum_comm] at this
    simpa [sub_mul, Finset.sum_mul, sub_eq_zero, mul_assoc, mul_left_comm] using this.symm
  obtain ⟨i, j, k, hk, hk0, hc⟩ : ∃ i j, ∃ k ∈ K, k ≠ 0 ∧ c i j k ≠ 0 := by
    by_contra! h
    have h2 : f.toFun ℚ (g two) = f.toFun ℚ (g 1) := by
      refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
      show F two i j = F 1 i j
      rw [hF, hF]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases h0 : k = 0 <;> simp [h0, h i j k hk]
    refine hv ?_
    rw [← he_comp, h2, map_one, map_one]
    simpa using he_mul 1 1
  -- A prime `ℓ` beyond `dim H` and `|k|`: `g 2` has an `ℓ`-th root in `H`, which is impossible.
  obtain ⟨ℓ, hℓ, hp⟩ := Nat.exists_infinite_primes (H.dim + k.natAbs + 1)
  let h : H.points ℚ := e.symm (.tmul ℤ (.ofMul (Abelianization.of (g two))) (ℓ : ℚ)⁻¹)
  have hh : h ^ ℓ = f.toFun ℚ (g two) := by
    refine e.injective <|
      (map_nsmul (AddMonoidHom.mk' (M := Additive (H.points ℚ)) e he_mul) ℓ (.ofMul h)).trans ?_
    show ℓ • e h = _
    rw [e.apply_symm_apply, he_comp, ← TensorProduct.tmul_smul, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero)]
    rfl
  have hB : h.1.1 ^ ℓ = F two := congrArg (fun x : H.points ℚ => x.1.1) hh
  have hroot (b : ℚ) : b ^ ℓ ≠ (two ^ k : ℚˣ).1 := fun hb => by
    have := congrArg (padicValRat 2) hb
    simp [two, h2] at this
    exact hk0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, this.symm⟩ (by simp; omega))
  obtain ⟨a, b, hab⟩ := ((X_pow_sub_C_irreducible_of_prime hp hroot).coprime_iff_not_dvd
    (n := h.1.1.charpoly)).2 fun hd => by
      have := natDegree_le_of_dvd hd h.1.1.charpoly_monic.ne_zero
      simp [charpoly_natDegree_eq_dim] at this
      omega
  have := congrArg (fun p => aeval h.1.1 p *ᵥ (c · j k)) hab
  simp [aeval_self_charpoly, Algebra.algebraMap_eq_smul_one, ← mulVec_mulVec, sub_mulVec,
    smul_mulVec, hB, eig two j k hk] at this
  exact hc (congrFun this.symm i)

end Mo435761Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435761.main) :=
  Mo435761Proof.disproof_main
