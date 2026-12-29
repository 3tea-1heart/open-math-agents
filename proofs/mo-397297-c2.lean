import OMAStatements.S_mo_397297_c2

namespace OMA.P_mo_397297_c2

open Polynomial Matrix

variable {R : Type*} [CommRing R]

/-- The points `v` together with a new variable in the last place. -/
noncomputable def ext {m : ℕ} (v : Fin m → R) : Fin (m + 1) → R[X] :=
  Fin.snoc (α := fun _ => R[X]) (fun i => C (v i)) X

@[simp] lemma ext_castSucc {m : ℕ} (v : Fin m → R) (i : Fin m) : ext v i.castSucc = C (v i) := by
  simp [ext]

@[simp] lemma ext_last {m : ℕ} (v : Fin m → R) : ext v (Fin.last m) = X := by
  simp [ext]

lemma coeff_swap (f : R[X][X]) (i k : ℕ) :
    ((Bivariate.swap f).coeff k).coeff i = (f.coeff i).coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Bivariate.swap_C, Bivariate.swap_Y, ← C_pow,
      coeff_mul_C, coeff_map, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    split_ifs <;> simp

lemma swap_det {n : ℕ} (N : Matrix (Fin n) (Fin n) R[X][X]) (B : Matrix (Fin n) (Fin n) R[X][X])
    (h : ∀ i j, Bivariate.swap (N i j) = B i j) : Bivariate.swap N.det = B.det := by
  have h1 := RingHom.map_det (Bivariate.swap (R := R)).toRingEquiv.toRingHom N
  have h2 : (Bivariate.swap (R := R)).toRingEquiv.toRingHom.mapMatrix N = B := by
    ext1 i j; exact h i j
  rw [h2] at h1
  exact h1

/-- The characteristic polynomial of the extended matrix as a polynomial in the new variable. -/
lemma swap_charpoly {m : ℕ} (hm : 1 ≤ m) (v : Fin m → R) :
    (Bivariate.swap (vandermonde (ext v)).charpoly).natDegree ≤ m ∧
    (Bivariate.swap (vandermonde (ext v)).charpoly).coeff m = -(vandermonde v).charpoly := by
  let D : Fin (m + 1) → Matrix (Fin m) (Fin m) R[X] := fun j => Matrix.of fun i l =>
    (if i.castSucc = j.succAbove l then X else 0) - C (v i ^ ((j.succAbove l : Fin (m+1)) : ℕ))
  have key : Bivariate.swap (vandermonde (ext v)).charpoly =
      ∑ j : Fin (m + 1), ((-1) ^ (m + (j : ℕ)) *
        ((if Fin.last m = j then C X else 0) - X ^ (j : ℕ)) * C (D j).det) := by
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X][X] := Matrix.of fun i j =>
      (if i = j then C X else 0) - (ext v i ^ (j : ℕ)).map C
    have hB : Bivariate.swap (vandermonde (ext v)).charpoly = B.det := by
      rw [Matrix.charpoly]
      refine swap_det _ _ fun i j => ?_
      rw [charmatrix_apply, map_sub, vandermonde_apply, Bivariate.swap_C, diagonal_apply]
      simp only [B, Matrix.of_apply]
      split_ifs
      · rw [Bivariate.swap_Y]
      · rw [map_zero]
    rw [hB, det_succ_row B (Fin.last m)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : B (Fin.last m) j = (if Fin.last m = j then C X else 0) - X ^ (j : ℕ) := by
      simp only [B, Matrix.of_apply, ext_last, Polynomial.map_pow, Polynomial.map_X]
    have e2 : B.submatrix (Fin.last m).succAbove j.succAbove = (C : R[X] →+* _).mapMatrix (D j) := by
      ext1 i l
      rw [submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Fin.succAbove_last]
      simp only [B, D, Matrix.of_apply, ext_castSucc, ← C_pow, Polynomial.map_C, C_sub]
      split_ifs <;> simp
    rw [e1, e2, RingHom.map_det, Fin.val_last]
  have hD : (D (Fin.last m)).det = (vandermonde v).charpoly := by
    rw [Matrix.charpoly]
    congr 1
    ext1 i l
    simp [D, charmatrix_apply, diagonal_apply, vandermonde_apply]
  have hs : ∀ (k : ℕ), ((-1 : R[X][X]) ^ k) = C ((-1) ^ k) := by intro k; simp
  constructor
  · rw [key]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    rw [hs]
    refine (natDegree_mul_C_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
    refine (natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_X_pow_le _).trans (by omega)))
    split_ifs <;> simp
  · rw [key, finsetSum_coeff, Finset.sum_eq_single (Fin.last m)]
    · rw [hs, coeff_mul_C, coeff_C_mul, hD, coeff_sub]
      have : (C X : R[X][X]).coeff m = 0 := coeff_C_of_ne_zero (by omega)
      simp [this, ← two_mul]
    · intro j _ hj
      have h1 : m ≠ (j : ℕ) := fun h => hj (Fin.ext (by simp [← h]))
      rw [hs, coeff_mul_C, coeff_C_mul, if_neg (Ne.symm hj), coeff_sub, coeff_X_pow, if_neg h1]
      simp
    · simp

/-- An eigenvalue of the matrix with rows `(1,0,...,0)` and `(1,s,...,s^m)`. -/
lemma eig {A : Type*} [CommRing A] [IsDomain A] {m : ℕ} (hm : 1 ≤ m) (s μ : A)
    (u : Fin (m + 1) → A) (hu : ∀ i : Fin m, u i.castSucc = 0) (hl : u (Fin.last m) = s)
    (h : (vandermonde u).charpoly.eval μ = 0) (h0 : μ ≠ 0) (h1 : μ ≠ 1) : μ = s ^ m := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff] at h
  obtain ⟨w, hw, h⟩ := h
  have hr : ∀ i, μ * w i = ∑ j : Fin (m + 1), u i ^ (j : ℕ) * w j := by
    intro i
    have := congrFun h i
    rw [sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    have e1 : ((scalar (Fin (m + 1))) μ *ᵥ w) i = μ * w i := by
      rw [scalar_apply, mulVec_diagonal]
    rw [e1] at this
    exact this
  have hc : ∀ i : Fin m, μ * w i.castSucc = w 0 := by
    intro i
    rw [hr, hu, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [zero_pow (fun h => hj (Fin.ext h)), zero_mul]
    · simp
  have hw0 : w 0 = 0 := by
    have := hc ⟨0, hm⟩
    have e : (Fin.castSucc ⟨0, hm⟩ : Fin (m + 1)) = 0 := rfl
    rw [e] at this
    have h2 : (μ - 1) * w 0 = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h1)
  have hwi : ∀ i : Fin m, w i.castSucc = 0 := fun i =>
    (mul_eq_zero.1 ((hc i).trans hw0)).resolve_left h0
  have hwl : w (Fin.last m) ≠ 0 := by
    intro h3
    apply hw
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using h3
    · simpa using hwi i
  have := hr (Fin.last m)
  rw [Fin.sum_univ_castSucc, hl] at this
  simp only [hwi, mul_zero, Finset.sum_const_zero, zero_add, Fin.val_last] at this
  exact mul_right_cancel₀ hwl this

/-- A factor whose leading coefficient in the new variable is a unit is trivial. -/
lemma no_factor [IsDomain R] {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) (v : Fin m → R)
    (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0) (φ : R →+* K) (hφ : ∀ i, φ (v i) = 0)
    (f g : R[X][X]) (hf : f.Monic) (hg : g.Monic) (hfg : f * g = (vandermonde (ext v)).charpoly)
    (hd : 1 ≤ f.natDegree) (hu : IsUnit (Bivariate.swap f).leadingCoeff) : False := by
  obtain ⟨hP1, hP2⟩ := swap_charpoly hm v
  have hPm := charpoly_monic (vandermonde v)
  have hPd : (vandermonde v).charpoly.natDegree = m := by simp [charpoly_natDegree_eq_dim]
  have hPn : (Bivariate.swap (vandermonde (ext v)).charpoly).natDegree = m := by
    refine le_antisymm hP1 (le_natDegree_of_ne_zero ?_)
    rw [hP2]; exact neg_ne_zero.2 hPm.ne_zero
  have hsm : Bivariate.swap f * Bivariate.swap g =
      Bivariate.swap (vandermonde (ext v)).charpoly := by rw [← map_mul, hfg]
  have hsf : Bivariate.swap f ≠ 0 := by simpa using hf.ne_zero
  have hsg : Bivariate.swap g ≠ 0 := by simpa using hg.ne_zero
  have hdeg : (Bivariate.swap f).natDegree + (Bivariate.swap g).natDegree = m := by
    rw [← natDegree_mul hsf hsg, hsm, hPn]
  have hlc : (Bivariate.swap f).leadingCoeff * (Bivariate.swap g).leadingCoeff =
      -(vandermonde v).charpoly := by
    rw [← leadingCoeff_mul, hsm, leadingCoeff, hPn, hP2]
  obtain ⟨u, hu1, hu2⟩ := Polynomial.isUnit_iff.1 hu
  -- the degrees in the main variable
  have hgd : m ≤ g.natDegree := by
    have h1 : (Bivariate.swap g).leadingCoeff.natDegree = m := by
      have := congrArg natDegree hlc
      rwa [← hu2, natDegree_C_mul hu1.ne_zero, natDegree_neg, hPd] at this
    rw [← h1]
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [leadingCoeff, coeff_swap, coeff_eq_zero_of_natDegree_lt hN, coeff_zero]
  have hsum : f.natDegree + g.natDegree = m + 1 := by
    rw [← hf.natDegree_mul hg, hfg]; simp [charpoly_natDegree_eq_dim]
  have hf1 : f.natDegree = 1 := by omega
  obtain ⟨l, hl⟩ : ∃ l : R[X], f = X - C l := by
    refine ⟨-f.coeff 0, ?_⟩
    have := hf.as_sum
    rw [hf1] at this
    rw [this]; simp
  -- the root has positive degree in the new variable, with unit leading coefficient
  set e := (Bivariate.swap f).natDegree with he
  have hc0 : l.coeff e = -u := by
    have : ((Bivariate.swap f).coeff e).coeff 0 = u := by
      change (Bivariate.swap f).leadingCoeff.coeff 0 = u
      rw [← hu2]; simp
    rw [coeff_swap, hl] at this
    simp at this
    rw [← this, neg_neg]
  have he0 : e ≠ 0 := by
    intro h0
    have : ((Bivariate.swap f).coeff e).coeff 1 = 0 := by
      change (Bivariate.swap f).leadingCoeff.coeff 1 = 0
      rw [← hu2]; exact coeff_C_of_ne_zero one_ne_zero
    rw [coeff_swap, hl, h0] at this
    simp at this
  have hroot : (vandermonde (ext v)).charpoly.eval l = 0 := by
    rw [← hfg, hl]; simp
  have hcφ : (l.map φ).coeff e ≠ 0 := by
    rw [coeff_map, hc0]; exact ((hu1.neg).map φ).ne_zero
  have hem : e = m := by
    have h1 : l.map φ = X ^ m := by
      refine eig hm X (l.map φ) (fun i => (ext v i).map φ) (fun i => ?_) ?_ ?_ ?_ ?_
      · simp [hφ]
      · simp
      · have h2 := congrArg (mapRingHom φ) hroot
        rw [map_zero, ← eval₂_hom, ← eval_map, ← charpoly_map] at h2
        have e1 : (vandermonde (ext v)).map (mapRingHom φ) =
            vandermonde (fun i => (ext v i).map φ) := by
          ext1 i j
          simp [vandermonde_apply]
        rw [e1] at h2
        exact h2
      · intro h; rw [h] at hcφ; simp at hcφ
      · intro h; rw [h, coeff_one, if_neg he0] at hcφ; exact hcφ rfl
    rw [h1, coeff_X_pow] at hcφ
    by_contra h
    exact hcφ (if_neg h)
  -- so the cofactor is the smaller characteristic polynomial
  have hg0 : Bivariate.swap g = C (Bivariate.swap g).leadingCoeff := by
    have : (Bivariate.swap g).natDegree = 0 := by omega
    rw [leadingCoeff, this]; exact eq_C_of_natDegree_eq_zero this
  have hgm : g = (Bivariate.swap g).leadingCoeff.map C := by
    apply Bivariate.swap.injective
    rw [Bivariate.swap_map_C]; exact hg0
  have hgP : g = (vandermonde v).charpoly.map C := by
    have h1 : (Bivariate.swap g).leadingCoeff.Monic := by
      rw [hgm] at hg
      exact monic_of_injective C_injective hg
    have h2 := congrArg leadingCoeff hlc
    rw [leadingCoeff_mul, h1.leadingCoeff, leadingCoeff_neg, hPm.leadingCoeff, mul_one, ← hu2,
      leadingCoeff_C] at h2
    rw [← hu2, h2] at hlc
    rw [hgm]
    congr 1
    simpa using hlc
  -- compare traces
  have hgc : g = (vandermonde fun i => C (v i)).charpoly := by
    rw [hgP, ← charpoly_map]
    congr 1
    ext1 i j
    simp [vandermonde_apply]
  have hl1 : l = X ^ m := by
    have h1 := congrArg nextCoeff hfg
    rw [hf.nextCoeff_mul hg, hgc, ← neg_inj, neg_add, ← trace_eq_neg_charpoly_nextCoeff,
      ← trace_eq_neg_charpoly_nextCoeff, hl, nextCoeff_X_sub_C, trace, trace,
      Fin.sum_univ_castSucc] at h1
    simp [vandermonde_apply] at h1
    linear_combination h1
  -- compare values at the point where the new variable equals an old one
  have h2 := congrArg (fun p => (eval 0 p).eval (v ⟨0, hm⟩)) hfg
  simp only [hgc, hl, hl1, eval_mul, eval_charpoly] at h2
  have h3 : eval (v ⟨0, hm⟩) ((scalar (Fin (m+1))) (0 : R[X]) - vandermonde (ext v)).det = 0 := by
    rw [map_zero, zero_sub, det_neg, eval_mul, det_vandermonde]
    have : eval (v ⟨0, hm⟩) (∏ i : Fin (m+1), ∏ j ∈ Finset.Ioi i, (ext v j - ext v i)) = 0 := by
      rw [eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.castSucc ⟨0, hm⟩)) ?_
      rw [eval_prod]
      refine Finset.prod_eq_zero (i := Fin.last m) (by simp; omega) ?_
      rw [ext_last, ext_castSucc]; simp
    rw [this, mul_zero]
  rw [h3] at h2
  have h4 : ((scalar (Fin m)) (0 : R[X]) - vandermonde (fun i => C (v i))).det =
      C ((-1) ^ m * (vandermonde v).det) := by
    rw [map_zero, zero_sub, det_neg, Fintype.card_fin, C_mul, RingHom.map_det]
    congr 1
    · simp
    · congr 1
      ext1 i j
      simp [vandermonde_apply]
  rw [h4, eval_C] at h2
  have h5 : (vandermonde v).det ≠ 0 := det_vandermonde_ne_zero_iff.2 hv
  simp [hv0, h5] at h2

/-- The induction step. -/
lemma step [IsDomain R] {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) (v : Fin m → R)
    (hv : Function.Injective v) (hv0 : ∀ i, v i ≠ 0) (φ : R →+* K) (hφ : ∀ i, φ (v i) = 0)
    (hirr : Irreducible (vandermonde v).charpoly) :
    Irreducible (vandermonde (ext v)).charpoly := by
  have hmon := charpoly_monic (vandermonde (ext v))
  have hdeg : (vandermonde (ext v)).charpoly.natDegree = m + 1 := by
    simp [charpoly_natDegree_eq_dim]
  refine (hmon.irreducible_iff_natDegree').2 ⟨?_, fun f g hf hg hfg hmem => ?_⟩
  · intro h; rw [h] at hdeg; simp at hdeg
  · rw [Finset.mem_Ioc, hdeg] at hmem
    have hsum := hf.natDegree_mul hg
    rw [hfg, hdeg] at hsum
    obtain ⟨hP1, hP2⟩ := swap_charpoly hm v
    have hPn : (Bivariate.swap (vandermonde (ext v)).charpoly).natDegree = m := by
      refine le_antisymm hP1 (le_natDegree_of_ne_zero ?_)
      rw [hP2]; exact neg_ne_zero.2 (charpoly_monic (vandermonde v)).ne_zero
    have hlc : (Bivariate.swap f).leadingCoeff * (Bivariate.swap g).leadingCoeff =
        -(vandermonde v).charpoly := by
      rw [← leadingCoeff_mul, ← map_mul, hfg, leadingCoeff, hPn, hP2]
    have hirr' : Irreducible (-(vandermonde v).charpoly) := by
      exact (Associated.neg_right (Associated.refl _)).irreducible hirr
    rcases hirr'.isUnit_or_isUnit hlc.symm with h | h
    · exact no_factor hm v hv hv0 φ hφ f g hf hg hfg (by omega) h
    · exact no_factor hm v hv hv0 φ hφ g f hg hf (by rw [mul_comm, hfg]) (by omega) h

/-- Irreducibility over the polynomial ring itself. -/
lemma irr (K : Type*) [Field K] (n : ℕ) :
    Irreducible (vandermonde (fun i : Fin (n + 1) =>
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))).charpoly := by
  induction n with
  | zero =>
    have : (vandermonde (fun i : Fin (0 + 1) =>
        (MvPolynomial.X i : MvPolynomial (Fin (0 + 1)) K))).charpoly = X - C 1 := by
      simp [Matrix.charpoly, det_unique, vandermonde_apply]
    rw [this]; exact irreducible_X_sub_C _
  | succ n ih =>
    have h := step (K := K) (Nat.succ_pos n)
      (fun i : Fin (n + 1) => (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K))
      (MvPolynomial.X_injective) (fun i => MvPolynomial.X_ne_zero i)
      (MvPolynomial.constantCoeff) (fun i => by simp) ih
    let E : MvPolynomial (Fin (n + 1 + 1)) K ≃ₐ[K] (MvPolynomial (Fin (n + 1)) K)[X] :=
      (MvPolynomial.renameEquiv K finSuccEquivLast).trans (MvPolynomial.optionEquivLeft K _)
    have hE : ∀ i, E (MvPolynomial.X i) = ext (fun i : Fin (n + 1) =>
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) K)) i := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [E, MvPolynomial.optionEquivLeft_X_none]
      · simp [E, MvPolynomial.optionEquivLeft_X_some]
    rw [← MulEquiv.irreducible_iff (Polynomial.mapEquiv E.toRingEquiv)]
    convert h using 1
    change Polynomial.map (E.toRingEquiv.toRingHom) _ = _
    rw [← charpoly_map]
    congr 1
    ext1 i j
    simp only [Matrix.map_apply, vandermonde_apply, map_pow]
    congr 1
    exact hE i

end OMA.P_mo_397297_c2

open Polynomial Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_397297_c2.main := by
  intro K _ n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := OMA.P_mo_397297_c2.irr K n
  rw [(charpoly_monic _).irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing (MvPolynomial (Fin (n + 1)) K)), ← charpoly_map] at h
  convert h using 2
  ext1 i j
  simp [vandermonde_apply]
