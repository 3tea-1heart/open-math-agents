import OMAStatements.S_arxiv_2502_04051_c2

/-!
Refutation of the Hom-Dixmier Conjecture with `n = 4`, `m = 1`, `k = k' = (1, 0, 0, 0)`; the
construction works over every field of characteristic zero.

A polynomial map `F` with `det J(F)` a nonzero constant gives the endomorphism `y_i ↦ F_i(y)`,
`x_i ↦ ∑_j N_ij(y) x_j` of the Weyl algebra, `N` the inverse transpose of `J(F)`. If it is
surjective then every `y_i` is a polynomial in the `F_j`, so `F` is injective. We take
`F = (y_0, G(y_1, y_2, y_3))`, where `G` is, up to scaling of the coordinates, the
three-dimensional map with constant Jacobian determinant that Levent Alpöge announced in July 2026.
Because `y_0` is untouched the endomorphism commutes with `y_0 ↦ y_0 + 1`.
-/

open MvPolynomial OMA.S_arxiv_2502_04051_c2

namespace OMA.P_arxiv_2502_04051_c2

section general

variable {K : Type} [Field K] {n : ℕ} {A : Type} [Ring A] [Algebra K A]

theorem exists_iota (Y : Fin n → A) (hY : ∀ i j, Y i * Y j = Y j * Y i) :
    ∃ ι : MvPolynomial (Fin n) K →ₐ[K] A, ∀ i, ι (X i) = Y i := by
  have hc : ∀ a ∈ Set.range Y, ∀ b ∈ Set.range Y, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hY i j
  letI : CommRing (Algebra.adjoin K (Set.range Y)) := Algebra.adjoinCommRingOfComm K hc
  let g : MvPolynomial (Fin n) K →ₐ[K] Algebra.adjoin K (Set.range Y) :=
    aeval fun i => ⟨Y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨(Algebra.adjoin K (Set.range Y)).val.comp g, fun i => ?_⟩
  have : g (X i) = ⟨Y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := aeval_X _ _
  simp [this]

theorem x_iota (Xx : Fin n → A) (ι : MvPolynomial (Fin n) K →ₐ[K] A)
    (hxy : ∀ i j, Xx i * ι (X j) - ι (X j) * Xx i = if i = j then 1 else 0)
    (i : Fin n) (p : MvPolynomial (Fin n) K) :
    Xx i * ι p = ι p * Xx i + ι (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : ι (C c) = algebraMap K A c := ι.commutes c
    rw [this, Algebra.commutes c]
    simp
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | mul_X p j hp =>
    have h := hxy i j
    have h2 : Xx i * ι (X j) = ι (X j) * Xx i + if i = j then 1 else 0 := by
      rw [← h]; abel
    rw [map_mul, ← mul_assoc, hp, add_mul, mul_assoc, h2, mul_add, ← mul_assoc, Derivation.leibniz,
      pderiv_X]
    simp only [smul_eq_mul, map_add, map_mul, Pi.single_apply, eq_comm (a := j)]
    rw [← map_mul ι (X j), mul_comm (X j), map_mul]
    split_ifs <;> simp <;> abel

/-- The operator `∑_j N_ij x_j`. -/
noncomputable def T (Xx : Fin n → A) (ι : MvPolynomial (Fin n) K →ₐ[K] A)
    (N : Fin n → Fin n → MvPolynomial (Fin n) K) (i : Fin n) : A :=
  ∑ j, ι (N i j) * Xx j

/-- The derivation `∑_j N_ij ∂_j`. -/
noncomputable def D (N : Fin n → Fin n → MvPolynomial (Fin n) K) (i : Fin n) :
    Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
  mkDerivation K (N i)

theorem D_eq (N : Fin n → Fin n → MvPolynomial (Fin n) K) (i : Fin n)
    (p : MvPolynomial (Fin n) K) : D N i p = ∑ j, N i j * pderiv j p := by
  let S : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
    Finset.sum Finset.univ fun j => N i j • pderiv j
  have hS : ∀ q, S q = ∑ j, N i j * pderiv j q := by
    intro q
    change (Derivation.coeFnAddMonoidHom S) q = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have : D N i = S := by
    apply MvPolynomial.derivation_ext
    intro l
    rw [hS]
    simp [D, mkDerivation_X, pderiv_X, Pi.single_apply]
  rw [this, hS]

theorem T_iota (Xx : Fin n → A) (ι : MvPolynomial (Fin n) K →ₐ[K] A)
    (hxy : ∀ i j, Xx i * ι (X j) - ι (X j) * Xx i = if i = j then 1 else 0)
    (N : Fin n → Fin n → MvPolynomial (Fin n) K) (i : Fin n) (p : MvPolynomial (Fin n) K) :
    T Xx ι N i * ι p = ι p * T Xx ι N i + ι (D N i p) := by
  rw [D_eq, map_sum, T, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, x_iota Xx ι hxy, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    ← map_mul, mul_comm p]

/-- The derivations `D i` commute when `D i (F l) = δ_il`. -/
theorem D_comm (N : Fin n → Fin n → MvPolynomial (Fin n) K) (F : Fin n → MvPolynomial (Fin n) K)
    (hD : ∀ i l, D N i (F l) = if i = l then 1 else 0) (i l : Fin n)
    (p : MvPolynomial (Fin n) K) : D N i (D N l p) = D N l (D N i p) := by
  let e : Fin n → MvPolynomial (Fin n) K := fun j => ⁅D N i, D N l⁆ (X j)
  have hE : ⁅D N i, D N l⁆ = D (fun _ => e) i := by
    apply MvPolynomial.derivation_ext
    intro j
    simp [D, mkDerivation_X, e]
  let NM : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) := Matrix.of N
  let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) := Matrix.of fun a b => pderiv a (F b)
  have h1 : NM * J = 1 := by
    ext1 a b
    have := hD a b
    rw [D_eq] at this
    simpa [NM, J, Matrix.mul_apply, Matrix.one_apply] using this
  have h2 : J * NM = 1 := mul_eq_one_comm.mp h1
  have h3 : Matrix.vecMul e J = 0 := by
    ext1 m
    have h4 : ⁅D N i, D N l⁆ (F m) = 0 := by
      rw [Derivation.commutator_apply, hD, hD]
      split_ifs <;> simp
    rw [hE, D_eq] at h4
    simpa [J, Matrix.vecMul, dotProduct] using h4
  have h5 : e = 0 := by
    have := congrArg (fun v => Matrix.vecMul v NM) h3
    simpa [Matrix.vecMul_vecMul, h2] using this
  have h6 : ⁅D N i, D N l⁆ p = 0 := by
    rw [hE, D_eq]
    simp [h5]
  rw [Derivation.commutator_apply] at h6
  exact sub_eq_zero.mp h6

theorem T_comm (Xx : Fin n → A) (hxx : ∀ i j, Xx i * Xx j = Xx j * Xx i)
    (ι : MvPolynomial (Fin n) K →ₐ[K] A)
    (hxy : ∀ i j, Xx i * ι (X j) - ι (X j) * Xx i = if i = j then 1 else 0)
    (N : Fin n → Fin n → MvPolynomial (Fin n) K) (F : Fin n → MvPolynomial (Fin n) K)
    (hD : ∀ i l, D N i (F l) = if i = l then 1 else 0) (i l : Fin n) :
    T Xx ι N i * T Xx ι N l = T Xx ι N l * T Xx ι N i := by
  have key : ∀ a b, T Xx ι N a * T Xx ι N b =
      (∑ j, ∑ c, ι (N b j * N a c) * (Xx c * Xx j)) + ∑ j, ι (D N a (N b j)) * Xx j := by
    intro a b
    conv_lhs => rw [T.eq_def Xx ι N b, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, T_iota Xx ι hxy, add_mul]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [T, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul]
    simp only [mul_assoc]
  rw [key, key, Finset.sum_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (N l j), hxx c j]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := D_comm N F hD i l (X j)
    have hX : ∀ a, D N a (X j) = N a j := fun a => mkDerivation_X _ _ _
    rw [hX, hX] at this
    rw [this]

end general

section weyl

variable {K : Type} [Field K] {n : ℕ}

theorem w_xx (i j : Fin n) : x K n i * x K n j = x K n j * x K n i := by
  have h := RingQuot.mkAlgHom_rel K (WeylRel.xx (K := K) i j)
  simp only [map_sub, map_mul, map_zero] at h
  exact sub_eq_zero.mp h

theorem w_yy (i j : Fin n) : y K n i * y K n j = y K n j * y K n i := by
  have h := RingQuot.mkAlgHom_rel K (WeylRel.yy (K := K) i j)
  simp only [map_sub, map_mul, map_zero] at h
  exact sub_eq_zero.mp h

theorem w_xy (i j : Fin n) :
    x K n i * y K n j - y K n j * x K n i = if i = j then 1 else 0 := by
  have h := RingQuot.mkAlgHom_rel K (WeylRel.xy (K := K) i j)
  rw [apply_ite (RingQuot.mkAlgHom K (WeylRel K n)), map_one, map_zero, map_sub, map_mul,
    map_mul] at h
  exact h

theorem exists_lift {A : Type} [Ring A] [Algebra K A] (Xx Y : Fin n → A)
    (hxx : ∀ i j, Xx i * Xx j = Xx j * Xx i) (hyy : ∀ i j, Y i * Y j = Y j * Y i)
    (hxy : ∀ i j, Xx i * Y j - Y j * Xx i = if i = j then 1 else 0) :
    ∃ f : Weyl K n →ₐ[K] A, (∀ i, f (x K n i) = Xx i) ∧ ∀ i, f (y K n i) = Y i := by
  have h : ∀ ⦃a b⦄, WeylRel K n a b →
      FreeAlgebra.lift K (Sum.elim Xx Y) a = FreeAlgebra.lift K (Sum.elim Xx Y) b := by
    intro a b h
    cases h with
    | xx i j => simp [freeX, hxx i j]
    | yy i j => simp [freeY, hyy i j]
    | xy i j =>
      rw [apply_ite (FreeAlgebra.lift K (Sum.elim Xx Y)), map_one, map_zero, ← hxy i j]
      simp only [freeX, freeY, map_sub, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
        Sum.elim_inl]
  refine ⟨RingQuot.liftAlgHom K ⟨_, h⟩, fun i => ?_, fun i => ?_⟩
  · simp [x, freeX]
  · simp [y, freeY]

theorem weyl_ext {A : Type} [Ring A] [Algebra K A] (f g : Weyl K n →ₐ[K] A)
    (hx : ∀ i, f (x K n i) = g (x K n i)) (hy : ∀ i, f (y K n i) = g (y K n i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext s
  rcases s with i | i
  · exact hx i
  · exact hy i

theorem twist_x (k : Fin n → K) (i : Fin n) : twist k (x K n i) = x K n i := by
  simp only [twist, x, freeX, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inl]

theorem twist_y (k : Fin n → K) (i : Fin n) :
    twist k (y K n i) = y K n i + algebraMap K (Weyl K n) (k i) := by
  simp only [twist, y, freeY, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr]

/-- An étale polynomial map that is not injective and commutes with a translation gives a
homomorphism of hom-associative Weyl algebras that is nonzero and not surjective. -/
theorem general (k : Fin n → K) (N : Fin n → Fin n → MvPolynomial (Fin n) K)
    (F : Fin n → MvPolynomial (Fin n) K)
    (hD : ∀ i l, D N i (F l) = if i = l then 1 else 0)
    (hF : ∀ i, aeval (fun j => X j + C (k j)) (F i) = F i + C (k i))
    (hN : ∀ i l, aeval (fun j => X j + C (k j)) (N i l) = N i l)
    (p q : Fin n → K) (hpq : p ≠ q) (hFpq : ∀ i, eval p (F i) = eval q (F i)) :
    ∃ φ : Weyl K n →ₐ[K] Weyl K n, (∀ a, φ (twist k a) = twist k (φ a)) ∧
      φ.toLinearMap ≠ 0 ∧ ¬ Function.Surjective φ := by
  obtain ⟨ι, hι⟩ := exists_iota (K := K) (y K n) (fun i j => w_yy i j)
  have hxy : ∀ i j, x K n i * ι (X j) - ι (X j) * x K n i = if i = j then 1 else 0 := by
    intro i j
    rw [hι]
    exact w_xy i j
  -- the endomorphism
  obtain ⟨φ, hφx, hφy⟩ := exists_lift (K := K) (T (x K n) ι N) (fun i => ι (F i))
    (T_comm (x K n) w_xx ι hxy N F hD)
    (fun i j => by rw [← map_mul, ← map_mul, mul_comm])
    (fun i j => by
      rw [T_iota (x K n) ι hxy, add_sub_cancel_left, hD, apply_ite ι, map_one, map_zero])
  -- the action of the Weyl algebra on polynomials
  obtain ⟨ρ, hρx, hρy⟩ := exists_lift (K := K) (n := n)
    (A := Module.End K (MvPolynomial (Fin n) K))
    (fun i => (pderiv i : Derivation K _ _).toLinearMap)
    (fun i => LinearMap.mulLeft K (X i))
    (fun i j => by
      refine LinearMap.ext fun p => ?_
      have h := D_comm (K := K) (n := n) (fun a b => if a = b then 1 else 0) X
        (fun a b => by simp [D, mkDerivation_X]) i j
      have hd : ∀ a (q : MvPolynomial (Fin n) K),
          D (fun a b => if a = b then 1 else 0) a q = pderiv a q := by
        intro a q
        rw [D_eq]
        simp
      simp only [hd] at h
      exact h p)
    (fun i j => by
      refine LinearMap.ext fun p => ?_
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply]
      ring)
    (fun i j => by
      refine LinearMap.ext fun p => ?_
      have : ((if i = j then 1 else 0 : Module.End K (MvPolynomial (Fin n) K))) p =
          if i = j then p else 0 := by split_ifs <;> rfl
      rw [this]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
        Derivation.coeFn_coe, Derivation.leibniz, pderiv_X,
        smul_eq_mul, Pi.single_apply, eq_comm (a := j)]
      split_ifs <;> ring)
  have hρι : ∀ p q, ρ (ι p) q = p * q := by
    have : ρ.comp ι = Algebra.lmul K (MvPolynomial (Fin n) K) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, hι, hρy]
      rfl
    intro p q
    exact congrArg (fun f => f q) (DFunLike.congr_fun this p)
  have hρT : ∀ i p, ρ (T (x K n) ι N i) p = D N i p := by
    intro i p
    rw [D_eq, T, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Module.End.mul_apply, hρι, hρx]
    rfl
  refine ⟨φ, ?_, ?_, ?_⟩
  · -- equivariance
    have hσ : ∀ p, twist k (ι p) = ι (aeval (fun j => X j + C (k j)) p) := by
      have : (twist k).comp ι =
          ι.comp (aeval (fun j => X j + C (k j)) :
            MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K) := by
        apply MvPolynomial.algHom_ext
        intro i
        have hC : ι (C (k i)) = algebraMap K _ (k i) := ι.commutes _
        rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, hι, twist_y, map_add, hι, hC]
      exact fun p => DFunLike.congr_fun this p
    have : φ.comp (twist k) = (twist k).comp φ := by
      apply weyl_ext
      · intro i
        rw [AlgHom.comp_apply, AlgHom.comp_apply, twist_x, hφx, T, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, twist_x, hσ, hN]
      · intro i
        have hC : ι (C (k i)) = algebraMap K _ (k i) := ι.commutes _
        rw [AlgHom.comp_apply, AlgHom.comp_apply, twist_y, map_add, hφy, hσ, hF, map_add, hC,
          AlgHom.commutes]
    exact fun a => DFunLike.congr_fun this a
  · -- nonzero
    intro h0
    have h1 : φ 1 = 0 := congrArg (fun f => f 1) h0
    rw [map_one] at h1
    have h2 := congrArg (fun a => ρ a 1) h1
    simp only [map_one, map_zero] at h2
    exact one_ne_zero h2
  · -- not surjective
    intro hs
    let R : Subalgebra K (MvPolynomial (Fin n) K) := (aeval F).range
    have hFR : ∀ i, F i ∈ R := fun i => ⟨X i, aeval_X _ _⟩
    have hDR : ∀ i, ∀ p ∈ R, D N i p ∈ R := by
      rintro i _ ⟨p, rfl⟩
      induction p using MvPolynomial.induction_on with
      | C c =>
        have : aeval F (C c) = algebraMap K (MvPolynomial (Fin n) K) c :=
          (aeval F).commutes c
        change D N i (aeval F (C c)) ∈ R
        rw [this, Derivation.map_algebraMap]
        exact R.zero_mem
      | add p q hp hq =>
        change D N i (aeval F (p + q)) ∈ R
        rw [map_add, map_add]
        exact R.add_mem hp hq
      | mul_X p j hp =>
        change D N i (aeval F (p * X j)) ∈ R
        rw [map_mul, aeval_X, Derivation.leibniz, hD]
        refine R.add_mem (R.mul_mem ⟨p, rfl⟩ ?_) (R.mul_mem (hFR j) hp)
        split_ifs
        · exact R.one_mem
        · exact R.zero_mem
    have key : ∀ f : FreeAlgebra K (Fin n ⊕ Fin n), ∀ p ∈ R,
        ρ (φ (RingQuot.mkAlgHom K (WeylRel K n) f)) p ∈ R := by
      intro f
      induction f using FreeAlgebra.induction with
      | grade0 c =>
        intro p hp
        rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
        exact R.smul_mem hp c
      | grade1 s =>
        intro p hp
        rcases s with i | i
        · change ρ (φ (x K n i)) p ∈ R
          rw [hφx, hρT]
          exact hDR i p hp
        · change ρ (φ (y K n i)) p ∈ R
          rw [hφy, hρι]
          exact R.mul_mem (hFR i) hp
      | mul a b ha hb =>
        intro p hp
        rw [map_mul, map_mul, map_mul]
        exact ha _ (hb p hp)
      | add a b ha hb =>
        intro p hp
        rw [map_add, map_add, map_add]
        exact R.add_mem (ha p hp) (hb p hp)
    apply hpq
    funext i
    obtain ⟨a, ha⟩ := hs (y K n i)
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K (WeylRel K n) a
    have h1 := key f 1 R.one_mem
    rw [ha, hρy] at h1
    obtain ⟨g, hg⟩ := h1
    have hg' : aeval F g = (X i : MvPolynomial (Fin n) K) := by
      refine hg.trans ?_
      simp
    have hev : ∀ r : Fin n → K, r i = eval (fun j => eval r (F j)) g := by
      intro r
      have h2 := congrArg (eval r) hg'
      rw [eval_X] at h2
      rw [← h2, aeval_def, eval₂_eq', map_sum, eval_eq']
      simp
    rw [hev p, hev q, funext hFpq]

end weyl

section example4

variable {K : Type} [Field K]

/-- The polynomial map. -/
noncomputable def F : Fin 4 → MvPolynomial (Fin 4) K :=
  ![X 0,
    (1 + 2 * X 1 * X 2) ^ 3 * X 3 + 4 * X 2 ^ 2 * (1 + 2 * X 1 * X 2) * (2 + 3 * X 1 * X 2),
    X 2 + 3 * X 1 * (1 + 2 * X 1 * X 2) ^ 2 * X 3 + 12 * X 1 * X 2 ^ 2 * (2 + 3 * X 1 * X 2),
    X 1 - 3 * X 1 ^ 2 * X 2 - X 1 ^ 3 * X 3]

/-- The partial derivatives of `F`: the entry `J l j` is `∂_j F_l`. -/
noncomputable def J : Fin 4 → Fin 4 → MvPolynomial (Fin 4) K :=
  ![![1, 0, 0, 0],
    ![0, 6 * (1 + 2 * X 1 * X 2) ^ 2 * X 2 * X 3 + 8 * X 2 ^ 3 * (2 + 3 * X 1 * X 2)
        + 12 * X 2 ^ 3 * (1 + 2 * X 1 * X 2),
      6 * (1 + 2 * X 1 * X 2) ^ 2 * X 1 * X 3 + 8 * X 2 * (1 + 2 * X 1 * X 2) * (2 + 3 * X 1 * X 2)
        + 8 * X 1 * X 2 ^ 2 * (2 + 3 * X 1 * X 2) + 12 * X 1 * X 2 ^ 2 * (1 + 2 * X 1 * X 2),
      (1 + 2 * X 1 * X 2) ^ 3],
    ![0, 3 * (1 + 2 * X 1 * X 2) ^ 2 * X 3 + 12 * X 1 * (1 + 2 * X 1 * X 2) * X 2 * X 3
        + 12 * X 2 ^ 2 * (2 + 3 * X 1 * X 2) + 36 * X 1 * X 2 ^ 3,
      1 + 12 * X 1 ^ 2 * (1 + 2 * X 1 * X 2) * X 3 + 24 * X 1 * X 2 * (2 + 3 * X 1 * X 2)
        + 36 * X 1 ^ 2 * X 2 ^ 2,
      3 * X 1 * (1 + 2 * X 1 * X 2) ^ 2],
    ![0, 1 - 6 * X 1 * X 2 - 3 * X 1 ^ 2 * X 3, -3 * X 1 ^ 2, -X 1 ^ 3]]

/-- The inverse transpose of the Jacobian matrix, written with its cofactors. -/
noncomputable def N : Fin 4 → Fin 4 → MvPolynomial (Fin 4) K :=
  ![![1, 0, 0, 0],
    ![0, J 2 3 * J 3 2 - J 2 2 * J 3 3, J 2 1 * J 3 3 - J 2 3 * J 3 1,
      J 2 2 * J 3 1 - J 2 1 * J 3 2],
    ![0, J 3 3 * J 1 2 - J 3 2 * J 1 3, J 3 1 * J 1 3 - J 3 3 * J 1 1,
      J 3 2 * J 1 1 - J 3 1 * J 1 2],
    ![0, J 1 3 * J 2 2 - J 1 2 * J 2 3, J 1 1 * J 2 3 - J 1 3 * J 2 1,
      J 1 2 * J 2 1 - J 1 1 * J 2 2]]

theorem hJ (l j : Fin 4) : pderiv j (F l) = (J l j : MvPolynomial (Fin 4) K) := by
  have hn : ∀ (m : ℕ) [m.AtLeastTwo], pderiv j (OfNat.ofNat m : MvPolynomial (Fin 4) K) = 0 :=
    fun m _ => Derivation.map_natCast _ m
  fin_cases l <;>
    simp only [F, J, Derivation.leibniz, Derivation.leibniz_pow, hn, pderiv_X, map_add, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, Fin.reduceFinMk, Matrix.cons_val,
      Fin.zero_eta, Fin.isValue, Fin.mk_one] <;>
    fin_cases j <;> simp <;> ring

theorem hdet : (J 1 1 * (J 2 3 * J 3 2 - J 2 2 * J 3 3) + J 1 2 * (J 2 1 * J 3 3 - J 2 3 * J 3 1)
    + J 1 3 * (J 2 2 * J 3 1 - J 2 1 * J 3 2) : MvPolynomial (Fin 4) K) = 1 := by
  simp only [J, Matrix.cons_val, Fin.isValue]
  ring

theorem hD (i l : Fin 4) : D N i (F l) = if i = l then (1 : MvPolynomial (Fin 4) K) else 0 := by
  have hd := hdet (K := K)
  have h0 : ∀ j : Fin 4, j ≠ 0 → (J 0 j : MvPolynomial (Fin 4) K) = 0 ∧
      (J j 0 : MvPolynomial (Fin 4) K) = 0 := by
    intro j hj
    fin_cases j <;> simp_all [J]
  have h00 : (J 0 0 : MvPolynomial (Fin 4) K) = 1 := by simp [J]
  obtain ⟨a1, b1⟩ := h0 1 (by decide)
  obtain ⟨a2, b2⟩ := h0 2 (by decide)
  obtain ⟨a3, b3⟩ := h0 3 (by decide)
  rw [D_eq]
  simp only [hJ, Fin.sum_univ_four]
  fin_cases i <;> fin_cases l <;>
    simp only [N, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.isValue, Fin.mk_one, a1, b1,
      a2, b2, a3, b3, h00, reduceIte, Fin.reduceEq] <;>
    first
      | ring1
      | linear_combination hd

theorem shift_J (k : Fin 4 → K) (h1 : k 1 = 0) (h2 : k 2 = 0) (h3 : k 3 = 0) (i l : Fin 4) :
    aeval (R := K) (fun j => X j + C (k j)) (J i l) = (J i l : MvPolynomial (Fin 4) K) := by
  fin_cases i <;> fin_cases l <;> 
    simp only [J, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.isValue, Fin.mk_one, map_add,
      map_sub, map_neg, map_mul, map_pow, map_one, map_zero, map_ofNat, aeval_X, h1, h2, h3,
      add_zero]

theorem shift_N (k : Fin 4 → K) (h1 : k 1 = 0) (h2 : k 2 = 0) (h3 : k 3 = 0) (i l : Fin 4) :
    aeval (R := K) (fun j => X j + C (k j)) (N i l) = (N i l : MvPolynomial (Fin 4) K) := by
  have h := shift_J k h1 h2 h3
  fin_cases i <;> fin_cases l <;>
    simp only [N, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      map_sub, map_mul, map_one, map_zero, h]

theorem shift_F (k : Fin 4 → K) (h1 : k 1 = 0) (h2 : k 2 = 0) (h3 : k 3 = 0) (i : Fin 4) :
    aeval (R := K) (fun j => X j + C (k j)) (F i) = (F i + C (k i) : MvPolynomial (Fin 4) K) := by
  fin_cases i <;> 
    simp only [F, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.isValue, Fin.mk_one, map_add,
      map_sub, map_mul, map_pow, map_one, map_zero, map_ofNat, aeval_X, h1, h2, h3, add_zero]

/-- For every field of characteristic zero and every `c`, the algebra `A_4^k` with
`k = (c, 0, 0, 0)` has a nonzero endomorphism that is not surjective. -/
theorem example4 [CharZero K] (c : K) :
    ∃ φ : Weyl K 4 →ₐ[K] Weyl K 4, (∀ a, φ (twist ![c, 0, 0, 0] a) = twist ![c, 0, 0, 0] (φ a)) ∧
      φ.toLinearMap ≠ 0 ∧ ¬ Function.Surjective φ := by
  refine general ![c, 0, 0, 0] N F hD (shift_F _ rfl rfl rfl) (shift_N _ rfl rfl rfl)
    ![0, 0, 0, -1 / 8] ![0, 1, -3 / 4, 13 / 4] ?_ ?_
  · intro h
    have := congrFun h 1
    simp at this
  · intro i
    fin_cases i <;> simp [F] <;> norm_num

end example4

end OMA.P_arxiv_2502_04051_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_04051_c2.main) := by
  intro h
  obtain ⟨φ, h1, h2, h3⟩ := OMA.P_arxiv_2502_04051_c2.example4 (K := ℚ) 1
  have hk : {i | (![1, 0, 0, 0] : Fin 4 → ℚ) i ≠ 0}.ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp
  refine h3 (h ℚ 4 1 (by norm_num) ![1, 0, 0, 0] ![1, 0, 0, 0] hk hk φ.toLinearMap
    ⟨fun a b => ?_, h1⟩ h2).2
  change φ (twist _ (a * b)) = twist _ (φ a * φ b)
  rw [h1, map_mul]
