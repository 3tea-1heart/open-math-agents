import OMAStatements.S_mo_168735

namespace MO168735

open MvPolynomial OMA.S_mo_168735

/-- Polynomial map `ℂⁿ → ℂⁿ` represented by its coordinate polynomials. -/
abbrev PolyMap (n : ℕ) := Fin n → MvPolynomial (Fin n) ℂ

/-- Composition of polynomial maps `(F ∘ G)_i = aeval G (F i)`. -/
noncomputable def compMap {n : ℕ} (F G : PolyMap n) : PolyMap n :=
  fun i => aeval G (F i)

/-- Identity polynomial map. -/
noncomputable def idMap (n : ℕ) : PolyMap n := fun i => X i

/-- Jacobian matrix `(∂ F_i / ∂ x_j)`. -/
noncomputable def jacMat {n : ℕ} (F : PolyMap n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  Matrix.of fun i j => pderiv j (F i)

/-- A polynomial automorphism of `ℂⁿ` with Jacobian determinant `1`. -/
structure UnimodularAuto (n : ℕ) where
  toFun : PolyMap n
  invFun : PolyMap n
  left_inv : compMap invFun toFun = idMap n
  right_inv : compMap toFun invFun = idMap n
  det_jac : (jacMat toFun).det = 1

/-- Core inductive invariant: a Keller map not finite over an irreducible divisor `g`. -/
def BadKeller (n : ℕ) (F : PolyMap n) (g : MvPolynomial (Fin n) ℂ) : Prop :=
  IsKeller F ∧ Irreducible g ∧ ¬ IsFiniteOverDivisor F g

/-- `F` vanishes at 0 and has identity linear part (`F(0) = 0, JF(0) = I`). -/
def HasIdLinearPart {n : ℕ} (F : PolyMap n) : Prop :=
  (∀ i, eval (0 : Fin n → ℂ) (F i) = 0) ∧
  (∀ i j, eval (0 : Fin n → ℂ) (pderiv j (F i)) = if i = j then 1 else 0)

/-- `BadKeller` with `F(0) = 0, JF(0) = I`, and `g(0) ≠ 0`. -/
def GoodBadKeller (n : ℕ) (F : PolyMap n) (g : MvPolynomial (Fin n) ℂ) : Prop :=
  BadKeller n F g ∧ HasIdLinearPart F ∧ eval (0 : Fin n → ℂ) g ≠ 0

/-- Embed `ℂ[x₁,…,xₙ]` into `ℂ[x₁,…,xₙ, y₁,…,yₘ]` via the first `n` variables. -/
noncomputable def embedPoly (n m : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + m)) ℂ :=
  rename (Fin.castAdd m)

/-- Stabilization `F × id_m : ℂ^{n+m} → ℂ^{n+m}`. -/
noncomputable def stabilizeMap {n : ℕ} (m : ℕ) (F : PolyMap n) : PolyMap (n + m) :=
  fun i => Fin.addCases (fun a => embedPoly n m (F a)) (fun b => X (Fin.natAdd n b)) i

/-- Every nonlinear coordinate of `F` is homogeneous of degree 3. -/
def IsCubicHomogeneous {n : ℕ} (F : PolyMap n) : Prop :=
  ∀ i : Fin n, (F i - X i).IsHomogeneous 3



/-! ### Part 1: Composition, Chain Rule, and Unimodular Automorphisms -/

theorem aeval_compMap {n : ℕ} (F G : PolyMap n) (p : MvPolynomial (Fin n) ℂ) :
    aeval (compMap F G) p = aeval G (aeval F p) := by
  have h : aeval (compMap F G) = (aeval G).comp (aeval F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [compMap]
  exact AlgHom.congr_fun h p

theorem compMap_assoc {n : ℕ} (F G H : PolyMap n) :
    compMap F (compMap G H) = compMap (compMap F G) H := by
  funext i
  exact aeval_compMap G H (F i)

theorem compMap_idMap_left {n : ℕ} (F : PolyMap n) :
    compMap (idMap n) F = F := by
  funext i
  simp [compMap, idMap]

theorem aeval_idMap {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    aeval (idMap n) p = p :=
  MvPolynomial.aeval_X_left_apply p

theorem compMap_idMap_right {n : ℕ} (F : PolyMap n) :
    compMap F (idMap n) = F := by
  funext i
  exact aeval_idMap (F i)

theorem pderiv_aeval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (G : PolyMap n) (j : Fin n) :
    pderiv j (aeval G p) = ∑ k : Fin n, aeval G (pderiv k p) * pderiv j (G k) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, map_add, aeval_X, pderiv_mul, hp]
    have hsplit :
        ∑ k : Fin n,
            (aeval G (pderiv k p) * G i +
              aeval G p * aeval G (pderiv k (X i : MvPolynomial (Fin n) ℂ))) *
            pderiv j (G k) =
          (∑ k : Fin n, aeval G (pderiv k p) * pderiv j (G k)) * G i +
            aeval G p * pderiv j (G i) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki
          simp [pderiv_X_of_ne (Ne.symm hki)]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    exact hsplit.symm

theorem jacMat_comp {n : ℕ} (F G : PolyMap n) :
    jacMat (compMap F G) = (jacMat F).map (aeval G) * jacMat G := by
  apply Matrix.ext
  intro i j
  simp only [jacMat, compMap, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  exact pderiv_aeval (F i) G j

theorem jacMat_idMap (n : ℕ) : jacMat (idMap n) = 1 := by
  apply Matrix.ext
  intro i j
  simp only [jacMat, idMap, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [pderiv_X_of_ne h, h]

theorem isKeller_comp {n : ℕ} {F G : PolyMap n} (hF : IsKeller F) (hG : IsKeller G) :
    IsKeller (compMap F G) := by
  change (jacMat F).det = 1 at hF
  change (jacMat G).det = 1 at hG
  change (jacMat (compMap F G)).det = 1
  rw [jacMat_comp, Matrix.det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hF, hG,
    map_one, one_mul]

theorem UnimodularAuto.det_jac_inv {n : ℕ} (α : UnimodularAuto n) :
    (jacMat α.invFun).det = 1 := by
  have h1 : (jacMat (compMap α.toFun α.invFun)).det = 1 := by
    rw [α.right_inv, jacMat_idMap, Matrix.det_one]
  rw [jacMat_comp, Matrix.det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, α.det_jac,
    map_one, one_mul] at h1
  exact h1

noncomputable def UnimodularAuto.symm {n : ℕ} (α : UnimodularAuto n) : UnimodularAuto n where
  toFun := α.invFun
  invFun := α.toFun
  left_inv := α.right_inv
  right_inv := α.left_inv
  det_jac := α.det_jac_inv

noncomputable def UnimodularAuto.trans {n : ℕ} (α β : UnimodularAuto n) : UnimodularAuto n where
  toFun := compMap α.toFun β.toFun
  invFun := compMap β.invFun α.invFun
  left_inv := by
    rw [← compMap_assoc, compMap_assoc α.invFun α.toFun β.toFun, α.left_inv,
      compMap_idMap_left, β.left_inv]
  right_inv := by
    rw [← compMap_assoc, compMap_assoc β.toFun β.invFun α.invFun, β.right_inv,
      compMap_idMap_left, α.right_inv]
  det_jac := isKeller_comp α.det_jac β.det_jac

noncomputable def UnimodularAuto.toRingEquiv {n : ℕ} (α : UnimodularAuto n) :
    MvPolynomial (Fin n) ℂ ≃+* MvPolynomial (Fin n) ℂ where
  toFun := aeval α.toFun
  invFun := aeval α.invFun
  left_inv p := by
    rw [← aeval_compMap, α.right_inv, aeval_idMap]
  right_inv p := by
    rw [← aeval_compMap, α.left_inv, aeval_idMap]
  map_mul' := map_mul (aeval α.toFun)
  map_add' := map_add (aeval α.toFun)

theorem irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu => hx.not_isUnit ?_, fun a b hab => ?_⟩
  · rcases hu with ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr ⟨e.symm ↑u⁻¹, ?_⟩
    apply e.injective
    rw [map_mul, e.apply_symm_apply, map_one, ← hu, Units.mul_inv]
  · have hmul : x = e.symm a * e.symm b := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, hab]
    rcases hx.isUnit_or_isUnit hmul with ha | hb
    · left
      rcases isUnit_iff_exists_inv.mp ha with ⟨c, hc⟩
      refine isUnit_iff_exists_inv.mpr ⟨e c, ?_⟩
      have := congrArg e hc
      simpa only [map_mul, e.apply_symm_apply, map_one] using this
    · right
      rcases isUnit_iff_exists_inv.mp hb with ⟨c, hc⟩
      refine isUnit_iff_exists_inv.mpr ⟨e c, ?_⟩
      have := congrArg e hc
      simpa only [map_mul, e.apply_symm_apply, map_one] using this

/-! ### Part 2: Integrality Over a Prime Divisor and Left/Right Automorphism Invariance -/

def IsIntOver {n : ℕ} (F : PolyMap n) (g z : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial (Fin n) ℂ),
    ¬ g ∣ P.leadingCoeff ∧ (P.map (aeval F).toRingHom).eval z = 0

private def notDvdSubmonoid {n : ℕ} {g : MvPolynomial (Fin n) ℂ} (hp : Prime g) :
    Submonoid (MvPolynomial (Fin n) ℂ) where
  carrier := {a | ¬ g ∣ a}
  one_mem' h := hp.not_isUnit (isUnit_of_dvd_one h)
  mul_mem' ha hb hab := (hp.dvd_or_dvd hab).elim ha hb

private theorem notDvdSubmonoid_le_nonZeroDivisors {n : ℕ} {g : MvPolynomial (Fin n) ℂ}
    (hp : Prime g) :
    notDvdSubmonoid hp ≤ nonZeroDivisors (MvPolynomial (Fin n) ℂ) := by
  intro a ha
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  rw [h0] at ha
  exact ha (dvd_zero g)

private theorem isIntOver_add_mul {n : ℕ} (F : PolyMap n) {g : MvPolynomial (Fin n) ℂ}
    (hp : Prime g) :
    (∀ z w, IsIntOver F g z → IsIntOver F g w → IsIntOver F g (z + w)) ∧
    (∀ z w, IsIntOver F g z → IsIntOver F g w → IsIntOver F g (z * w)) := by
  let M₀ := notDvdSubmonoid hp
  let φ : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ := (aeval (R := ℂ) F).toRingHom
  let A_p := Localization M₀
  let B_p := Localization (M₀.map φ)
  let _ : Algebra A_p B_p :=
    (IsLocalization.map B_p φ (Submonoid.le_comap_map M₀ : M₀ ≤ (M₀.map φ).comap φ)).toAlgebra
  have hcomp :
      (algebraMap A_p B_p).comp (algebraMap (MvPolynomial (Fin n) ℂ) A_p) =
        (algebraMap (MvPolynomial (Fin n) ℂ) B_p).comp φ :=
    IsLocalization.map_comp (M := M₀) (S := A_p) (T := M₀.map φ) (Q := B_p) (g := φ)
      (Submonoid.le_comap_map M₀)
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) A_p) :=
    IsLocalization.injective A_p (notDvdSubmonoid_le_nonZeroDivisors hp)
  have hiff : ∀ z : MvPolynomial (Fin n) ℂ,
      IsIntOver F g z ↔ IsIntegral A_p (algebraMap (MvPolynomial (Fin n) ℂ) B_p z) := by
    intro z
    constructor
    · rintro ⟨P, hL, heval⟩
      let s : M₀ := ⟨P.leadingCoeff, hL⟩
      let u : A_pˣ := (IsLocalization.map_units A_p s).unit
      have hu : (u : A_p) = algebraMap (MvPolynomial (Fin n) ℂ) A_p P.leadingCoeff :=
        IsUnit.unit_spec (IsLocalization.map_units A_p s)
      let Q : Polynomial A_p :=
        Polynomial.C (↑u⁻¹ : A_p) * P.map (algebraMap (MvPolynomial (Fin n) ℂ) A_p)
      refine ⟨Q, ?_, ?_⟩
      · have hLC : (P.map (algebraMap (MvPolynomial (Fin n) ℂ) A_p)).leadingCoeff =
            algebraMap (MvPolynomial (Fin n) ℂ) A_p P.leadingCoeff :=
          Polynomial.leadingCoeff_map_of_injective hinj P
        have hmul_ne : (↑u⁻¹ : A_p) *
            (P.map (algebraMap (MvPolynomial (Fin n) ℂ) A_p)).leadingCoeff = 1 := by
          rw [hLC, ← hu, Units.inv_mul]
        have hdeg : Q.natDegree = (P.map (algebraMap (MvPolynomial (Fin n) ℂ) A_p)).natDegree := by
          apply le_antisymm
          · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_C_mul]
            change (↑u⁻¹ : A_p) *
              (P.map (algebraMap (MvPolynomial (Fin n) ℂ) A_p)).leadingCoeff ≠ 0
            rw [hmul_ne]
            have hnt : Nontrivial A_p := hinj.nontrivial
            exact one_ne_zero
        change Q.coeff Q.natDegree = 1
        rw [hdeg, Polynomial.coeff_C_mul]
        exact hmul_ne
      · simp only [Q, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hcomp]
        have h1 : Polynomial.eval₂ ((algebraMap (MvPolynomial (Fin n) ℂ) B_p).comp φ)
            (algebraMap (MvPolynomial (Fin n) ℂ) B_p z) P =
            algebraMap (MvPolynomial (Fin n) ℂ) B_p ((P.map φ).eval z) := by
          rw [Polynomial.eval_map, Polynomial.hom_eval₂]
        rw [h1, heval, map_zero, mul_zero]
    · rintro ⟨Q, hQmonic, hQeval⟩
      let d := Q.natDegree
      obtain ⟨S, hS⟩ := IsLocalization.exist_integer_multiples M₀ (Finset.range d) Q.coeff
      choose b hb using fun i : {i // i ∈ Finset.range d} => hS i.1 i.2
      let R : Polynomial (MvPolynomial (Fin n) ℂ) :=
        (∑ i ∈ (Finset.range d).attach, Polynomial.monomial i.1 (b i)) +
          Polynomial.monomial d (S : MvPolynomial (Fin n) ℂ)
      have hRcoeff_lt : ∀ k (hk : k < d), R.coeff k = b ⟨k, Finset.mem_range.mpr hk⟩ := by
        intro k hk
        simp only [R, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        have hne : d ≠ k := ne_of_gt hk
        rw [if_neg hne, add_zero]
        rw [Finset.sum_eq_single ⟨k, Finset.mem_range.mpr hk⟩]
        · simp
        · intro x _ hx
          have hxk : x.1 ≠ k := fun h => hx (Subtype.ext h)
          simp [hxk]
        · intro hmem
          exact absurd (Finset.mem_attach _ _) hmem
      have hRcoeff_eq : R.coeff d = (S : MvPolynomial (Fin n) ℂ) := by
        simp only [R, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
          ite_true]
        have hsum0 : ∑ x ∈ (Finset.range d).attach, (if x.1 = d then b x else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hxlt : x.1 < d := Finset.mem_range.mp x.2
          simp [ne_of_lt hxlt]
        rw [hsum0, zero_add]
      have hRcoeff_gt : ∀ k > d, R.coeff k = 0 := by
        intro k hk
        simp only [R, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        have hne : d ≠ k := ne_of_lt hk
        rw [if_neg hne, add_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hxlt : x.1 < d := Finset.mem_range.mp x.2
        simp [ne_of_lt (lt_trans hxlt hk)]
      have hSne : (S : MvPolynomial (Fin n) ℂ) ≠ 0 := by
        intro h0
        have hmem : (S : MvPolynomial (Fin n) ℂ) ∈ M₀ := S.2
        rw [h0] at hmem
        exact hmem (dvd_zero g)
      have hRdeg : R.natDegree = d := by
        apply le_antisymm
        · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => hRcoeff_gt k hk)
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [hRcoeff_eq]
          exact hSne
      have hRLC : R.leadingCoeff = (S : MvPolynomial (Fin n) ℂ) := by
        change R.coeff R.natDegree = _
        rw [hRdeg, hRcoeff_eq]
      have hRmap : R.map (algebraMap (MvPolynomial (Fin n) ℂ) A_p) =
          Polynomial.C (algebraMap (MvPolynomial (Fin n) ℂ) A_p (S : MvPolynomial (Fin n) ℂ)) * Q := by
        apply Polynomial.ext
        intro k
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
        rcases lt_trichotomy k d with hk | rfl | hk
        · rw [hRcoeff_lt k hk]
          have hbk := hb ⟨k, Finset.mem_range.mpr hk⟩
          rw [Algebra.smul_def] at hbk
          exact hbk
        · rw [hRcoeff_eq]
          have hQd : Q.coeff d = 1 := hQmonic.leadingCoeff
          rw [hQd, mul_one]
        · rw [hRcoeff_gt k hk, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
      have heval0 : algebraMap (MvPolynomial (Fin n) ℂ) B_p ((R.map φ).eval z) = 0 := by
        have h1 : algebraMap (MvPolynomial (Fin n) ℂ) B_p ((R.map φ).eval z) =
            Polynomial.eval₂ ((algebraMap (MvPolynomial (Fin n) ℂ) B_p).comp φ)
              (algebraMap (MvPolynomial (Fin n) ℂ) B_p z) R := by
          rw [Polynomial.eval_map, Polynomial.hom_eval₂]
        rw [h1, ← hcomp, ← Polynomial.eval₂_map, hRmap, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        have hQ0 : Polynomial.eval₂ (algebraMap A_p B_p)
            (algebraMap (MvPolynomial (Fin n) ℂ) B_p z) Q = 0 := hQeval
        rw [hQ0, mul_zero]
      rw [IsLocalization.map_eq_zero_iff (M₀.map φ) B_p] at heval0
      rcases heval0 with ⟨⟨m, t, ht, rfl⟩, hm⟩
      refine ⟨Polynomial.C t * R, ?_, ?_⟩
      · have hLC : (Polynomial.C t * R).leadingCoeff = t * (S : MvPolynomial (Fin n) ℂ) := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hRLC]
        rw [hLC]
        exact M₀.mul_mem ht S.2
      · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C]
        exact hm
  refine ⟨fun z w hz hw => ?_, fun z w hz hw => ?_⟩
  · exact (hiff (z + w)).mpr (by rw [map_add]; exact ((hiff z).mp hz).add ((hiff w).mp hw))
  · exact (hiff (z * w)).mpr (by rw [map_mul]; exact ((hiff z).mp hz).mul ((hiff w).mp hw))

theorem isIntOver_C {n : ℕ} {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ}
    (hg : Irreducible g) (c : ℂ) : IsIntOver F g (C c) := by
  refine ⟨Polynomial.X - Polynomial.C (C c), ?_, ?_⟩
  · have hmonic : (Polynomial.X - Polynomial.C (C c) : Polynomial (MvPolynomial (Fin n) ℂ)).Monic :=
      Polynomial.monic_X_sub_C (C c)
    rw [hmonic.leadingCoeff]
    intro hdvd
    exact hg.not_isUnit (isUnit_of_dvd_one hdvd)
  · simp

theorem isIntOver_add {n : ℕ} {F : PolyMap n} {g z w : MvPolynomial (Fin n) ℂ}
    (hg : Irreducible g) (hz : IsIntOver F g z) (hw : IsIntOver F g w) :
    IsIntOver F g (z + w) :=
  (isIntOver_add_mul F (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg)).1 z w hz hw

theorem isIntOver_mul {n : ℕ} {F : PolyMap n} {g z w : MvPolynomial (Fin n) ℂ}
    (hg : Irreducible g) (hz : IsIntOver F g z) (hw : IsIntOver F g w) :
    IsIntOver F g (z * w) :=
  (isIntOver_add_mul F (UniqueFactorizationMonoid.irreducible_iff_prime.mp hg)).2 z w hz hw

theorem isIntOver_of_isFiniteOverDivisor {n : ℕ} {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ}
    (hg : Irreducible g) (hfin : IsFiniteOverDivisor F g) (p : MvPolynomial (Fin n) ℂ) :
    IsIntOver F g p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact isIntOver_C hg c
  | add p q hp hq => exact isIntOver_add hg hp hq
  | mul_X p k hp => exact isIntOver_mul hg hp (hfin k)

theorem badKeller_left_right {n : ℕ} {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ}
    (α β : UnimodularAuto n) (h : BadKeller n F g) :
    BadKeller n (compMap α.toFun (compMap F β.toFun)) (aeval α.invFun g) := by
  have hg' : Irreducible (aeval α.invFun g) :=
    irreducible_of_ringEquiv α.symm.toRingEquiv h.2.1
  refine ⟨isKeller_comp α.det_jac (isKeller_comp h.1 β.det_jac), hg', ?_⟩
  intro hfin
  apply h.2.2
  intro k
  obtain ⟨P, hL, heval⟩ := isIntOver_of_isFiniteOverDivisor hg' hfin (β.toFun k)
  let Q : Polynomial (MvPolynomial (Fin n) ℂ) := P.map (aeval α.toFun).toRingHom
  refine ⟨Q, ?_, ?_⟩
  · have hLC : Q.leadingCoeff = aeval α.toFun P.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective α.toRingEquiv.injective P
    rw [hLC]
    intro hdvd
    rcases hdvd with ⟨r, hr⟩
    apply hL
    refine ⟨aeval α.invFun r, ?_⟩
    have h1 := congrArg (aeval α.invFun) hr
    rw [map_mul, ← aeval_compMap, α.right_inv, aeval_idMap] at h1
    exact h1
  · have hring :
        (aeval (R := ℂ) β.invFun).toRingHom.comp
            (aeval (R := ℂ) (compMap α.toFun (compMap F β.toFun))).toRingHom =
          (aeval (R := ℂ) F).toRingHom.comp (aeval (R := ℂ) α.toFun).toRingHom := by
      apply RingHom.ext
      intro p
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [aeval_compMap, aeval_compMap, ← aeval_compMap β.toFun β.invFun, β.right_inv, aeval_idMap]
    have hβk : aeval β.invFun (β.toFun k) = X k := by
      change compMap β.toFun β.invFun k = idMap n k
      rw [β.right_inv]
    have hmap : Q.map (aeval F).toRingHom =
        (P.map (aeval (compMap α.toFun (compMap F β.toFun))).toRingHom).map
          (aeval β.invFun).toRingHom := by
      dsimp only [Q]
      rw [Polynomial.map_map, Polynomial.map_map, hring]
    rw [hmap, ← hβk]
    have hev : ((P.map (aeval (compMap α.toFun (compMap F β.toFun))).toRingHom).map
          (aeval β.invFun).toRingHom).eval (aeval β.invFun (β.toFun k)) =
        aeval β.invFun ((P.map (aeval (compMap α.toFun (compMap F β.toFun))).toRingHom).eval
          (β.toFun k)) := by
      rw [Polynomial.eval_map]
      symm
      exact Polynomial.hom_eval₂ _ (RingHom.id _) (aeval β.invFun).toRingHom (β.toFun k)
    rw [hev, heval, map_zero]

/-! ### Part 3: Stabilization Invariance -/

theorem pderiv_rename_of_injective {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℂ) (i : σ) :
    pderiv (f i) (rename f p) = rename f (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, rename_X, pderiv_mul, hp]
    by_cases hki : k = i
    · subst hki
      simp
    · have hfne : f k ≠ f i := fun h => hki (hf h)
      simp [pderiv_X_of_ne hki, pderiv_X_of_ne hfne]

theorem pderiv_rename_of_not_mem_range {σ τ : Type*} {f : σ → τ} {y : τ}
    (hy : ∀ i : σ, f i ≠ y) (p : MvPolynomial σ ℂ) :
    pderiv y (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p k hp =>
    simp [hp, pderiv_X_of_ne (hy k)]

private theorem castAdd_ne_natAdd {n m : ℕ} (a : Fin n) (b : Fin m) :
    Fin.castAdd m a ≠ Fin.natAdd n b := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

theorem isKeller_stabilize {n : ℕ} (m : ℕ) {F : PolyMap n} (hF : IsKeller F) :
    IsKeller (stabilizeMap m F) := by
  change (jacMat F).det = 1 at hF
  change (jacMat (stabilizeMap m F)).det = 1
  have hdet : (jacMat (stabilizeMap m F)).det =
      ((jacMat (stabilizeMap m F)).reindex finSumFinEquiv.symm finSumFinEquiv.symm).det := by
    rw [Matrix.det_reindex_self]
  rw [hdet]
  have hblock :
      (jacMat (stabilizeMap m F)).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks ((jacMat F).map (embedPoly n m)) 0 0 1 := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl a =>
      cases j with
      | inl c =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, jacMat, stabilizeMap, Matrix.of_apply,
          Fin.addCases_left, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, embedPoly]
        exact pderiv_rename_of_injective (Fin.castAdd_injective n m) (F a) c
      | inr d =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, jacMat, stabilizeMap,
          Matrix.of_apply, Fin.addCases_left, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
          embedPoly]
        exact pderiv_rename_of_not_mem_range (fun k => castAdd_ne_natAdd k d) (F a)
    | inr b =>
      cases j with
      | inl c =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, jacMat, stabilizeMap,
          Matrix.of_apply, Fin.addCases_right, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact pderiv_X_of_ne (Ne.symm (castAdd_ne_natAdd c b))
      | inr d =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          finSumFinEquiv_apply_right, jacMat, stabilizeMap, Matrix.of_apply,
          Fin.addCases_right, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        by_cases hbd : b = d
        · subst hbd
          simp
        · have hne : Fin.natAdd n b ≠ Fin.natAdd n d := fun h =>
            hbd (Fin.natAdd_injective m n h)
          simp [pderiv_X_of_ne hne, hbd]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hF, map_one]

private def lastOptionEquiv (k : ℕ) : Fin (k + 1) ≃ Option (Fin k) where
  toFun := Fin.lastCases none some
  invFun := fun o => o.elim (Fin.last k) Fin.castSucc
  left_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  right_inv o := by
    cases o with
    | none => simp
    | some j => simp

private noncomputable def splitLastEquiv (k : ℕ) :
    MvPolynomial (Fin (k + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin k) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (lastOptionEquiv k)).trans (MvPolynomial.optionEquivLeft ℂ (Fin k))

private theorem splitLastEquiv_X_castSucc (k : ℕ) (i : Fin k) :
    splitLastEquiv k (X (Fin.castSucc i)) = Polynomial.C (X i) := by
  simp only [splitLastEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, rename_X,
    lastOptionEquiv, Equiv.coe_fn_mk, Fin.lastCases_castSucc, MvPolynomial.optionEquivLeft_X_some]

private theorem splitLastEquiv_rename_castSucc (k : ℕ) (p : MvPolynomial (Fin k) ℂ) :
    splitLastEquiv k (rename Fin.castSucc p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [rename_C, splitLastEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.optionEquivLeft_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, hp, splitLastEquiv_X_castSucc]

private theorem splitLastEquiv_X_last (k : ℕ) :
    splitLastEquiv k (X (Fin.last k)) = Polynomial.X := by
  simp only [splitLastEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, rename_X,
    lastOptionEquiv, Equiv.coe_fn_mk, Fin.lastCases_last, MvPolynomial.optionEquivLeft_X_none]

private theorem irreducible_C_poly {R : Type*} [CommRing R] [IsDomain R] {f : R}
    (hf : Irreducible f) : Irreducible (Polynomial.C f) := by
  refine ⟨fun hu => hf.not_isUnit (Polynomial.isUnit_C.mp hu), fun P Q hPQ => ?_⟩
  have hfne : f ≠ 0 := hf.ne_zero
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hPQ
    exact hfne (Polynomial.C_eq_zero.mp hPQ)
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPQ
    exact hfne (Polynomial.C_eq_zero.mp hPQ)
  have hdeg : P.natDegree + Q.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hPne hQne, ← hPQ, Polynomial.natDegree_C]
  have hPd : P.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hQd : Q.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_left hdeg
  have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPd
  have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQd
  rw [hPeq, hQeq, ← map_mul] at hPQ
  have hfPQ : f = P.coeff 0 * Q.coeff 0 := Polynomial.C_injective hPQ
  rcases hf.isUnit_or_isUnit hfPQ with h1 | h2
  · left
    rw [hPeq]
    exact Polynomial.isUnit_C.mpr h1
  · right
    rw [hQeq]
    exact Polynomial.isUnit_C.mpr h2

private theorem irreducible_rename_castSucc {k : ℕ} {f : MvPolynomial (Fin k) ℂ}
    (hf : Irreducible f) : Irreducible (rename Fin.castSucc f) := by
  have hC : Irreducible (Polynomial.C f) := irreducible_C_poly hf
  have h1 := irreducible_of_ringEquiv (splitLastEquiv k).symm.toRingEquiv hC
  have heq : (splitLastEquiv k).symm (Polynomial.C f) = rename Fin.castSucc f := by
    rw [← splitLastEquiv_rename_castSucc k f]
    exact (splitLastEquiv k).symm_apply_apply _
  simpa only [RingEquiv.coe_toEquiv_symm, AlgEquiv.coe_ringEquiv, heq] using h1

private theorem embedPoly_succ {n m : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    embedPoly n (m + 1) p = rename Fin.castSucc (embedPoly n m p) := by
  simp only [embedPoly, rename_rename]
  rfl

private theorem embedPoly_zero {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    embedPoly n 0 p = p := by
  have h : Fin.castAdd 0 = (id : Fin n → Fin (n + 0)) := by
    funext i
    ext
    simp
  simp [embedPoly, h]

theorem irreducible_embedPoly {n : ℕ} (m : ℕ) {g : MvPolynomial (Fin n) ℂ}
    (hg : Irreducible g) : Irreducible (embedPoly n m g) := by
  induction m with
  | zero =>
    simpa [embedPoly_zero] using hg
  | succ m ih =>
    rw [embedPoly_succ]
    exact irreducible_rename_castSucc ih

private noncomputable def evalLast (k : ℕ) (c : ℂ) :
    MvPolynomial (Fin (k + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ :=
  aeval (Fin.lastCases (C c) X)

private theorem evalLast_eq_eval_splitLast (k : ℕ) (c : ℂ) (L : MvPolynomial (Fin (k + 1)) ℂ) :
    evalLast k c L = (splitLastEquiv k L).eval (C c) := by
  induction L using MvPolynomial.induction_on with
  | C a =>
    simp only [evalLast, aeval_C, MvPolynomial.algebraMap_eq, splitLastEquiv,
      AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, rename_C,
      MvPolynomial.optionEquivLeft_C, Polynomial.eval_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.lastCases ?_ ?_ i
    · simp only [evalLast, aeval_X, Fin.lastCases_last, splitLastEquiv_X_last, Polynomial.eval_X]
    · intro j
      have hX : (X (Fin.castSucc j) : MvPolynomial (Fin (k + 1)) ℂ) =
          rename Fin.castSucc (X j : MvPolynomial (Fin k) ℂ) := by
        simp
      rw [hX, splitLastEquiv_rename_castSucc, Polynomial.eval_C]
      simp only [evalLast, rename_X, aeval_X, Fin.lastCases_castSucc]

private theorem exists_evalLast_not_dvd {k : ℕ} {g : MvPolynomial (Fin k) ℂ}
    (hp : Prime g) {L : MvPolynomial (Fin (k + 1)) ℂ}
    (hL : ¬ rename Fin.castSucc g ∣ L) :
    ∃ c : ℂ, ¬ g ∣ evalLast k c L := by
  classical
  let R := MvPolynomial (Fin k) ℂ
  let I : Ideal R := Ideal.span ({g} : Set R)
  have hIprime : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have : IsDomain (R ⧸ I) := Ideal.Quotient.isDomain I
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let P : Polynomial R := splitLastEquiv k L
  let Pbar : Polynomial (R ⧸ I) := P.map q
  have hPbar_ne : Pbar ≠ 0 := by
    intro h0
    have hdvd_coeff : ∀ d : ℕ, g ∣ P.coeff d := by
      intro d
      have hqd : q (P.coeff d) = 0 := by
        have := congrArg (fun S => S.coeff d) h0
        simpa [Pbar, Polynomial.coeff_map] using this
      have hmem : P.coeff d ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hqd
      exact Ideal.mem_span_singleton.mp hmem
    choose a ha using hdvd_coeff
    let Q : Polynomial R := ∑ d ∈ P.support, Polynomial.monomial d (a d)
    have hPQ : P = Polynomial.C g * Q := by
      apply Polynomial.ext
      intro d
      rw [Polynomial.coeff_C_mul]
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hd : d ∈ P.support
      · rw [Finset.sum_eq_single d]
        · simp [ha d]
        · intro x _ hxd
          simp [hxd]
        · intro hnot
          exact absurd hd hnot
      · have h0d : P.coeff d = 0 := Polynomial.notMem_support_iff.mp hd
        have hsum0 : ∑ x ∈ P.support, (if x = d then a x else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxd : x ≠ d := fun h => hd (h ▸ hx)
          simp [hxd]
        rw [h0d, hsum0, mul_zero]
    apply hL
    refine ⟨(splitLastEquiv k).symm Q, ?_⟩
    apply (splitLastEquiv k).injective
    rw [map_mul, splitLastEquiv_rename_castSucc, (splitLastEquiv k).apply_symm_apply]
    exact hPQ
  let emb : ℂ → R ⧸ I := fun c => q (C c)
  have hemb_inj : Function.Injective emb := by
    intro c₁ c₂ hEq
    by_contra hne
    have hsub : q (C (c₁ - c₂)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr hEq
    have hdvd : g ∣ C (c₁ - c₂) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)
    have hunit : IsUnit (C (c₁ - c₂) : R) := by
      refine isUnit_iff_exists_inv.mpr ⟨C (c₁ - c₂)⁻¹, ?_⟩
      rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
    exact hp.not_isUnit (isUnit_of_dvd_unit hdvd hunit)
  have hfin : ({c : ℂ | Pbar.eval (emb c) = 0}).Finite := by
    have hsub : {c : ℂ | Pbar.eval (emb c) = 0} ⊆ emb ⁻¹' (Pbar.roots.toFinset : Set (R ⧸ I)) := by
      intro c hc
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hPbar_ne]
      exact hc
    exact ((Pbar.roots.toFinset.finite_toSet).preimage hemb_inj.injOn).subset hsub
  have hnot_univ : {c : ℂ | Pbar.eval (emb c) = 0} ≠ Set.univ := by
    intro huniv
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ∉ {c : ℂ | Pbar.eval (emb c) = 0} := by
    by_contra hall
    push Not at hall
    apply hnot_univ
    ext c
    simp [hall c]
  refine ⟨c, ?_⟩
  intro hdvd
  apply hc
  change Pbar.eval (q (C c)) = 0
  have hev : Pbar.eval (q (C c)) = q (P.eval (C c)) := by
    rw [Polynomial.eval_map]
    symm
    exact Polynomial.hom_eval₂ P (RingHom.id _) q (C c)
  rw [hev, ← evalLast_eq_eval_splitLast k c L]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)

private noncomputable def evalExtra {n m : ℕ} (u : Fin m → ℂ) :
    MvPolynomial (Fin (n + m)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval (Fin.addCases (fun i => X i) (fun j => C (u j)))

private theorem evalExtra_zero {n : ℕ} (u : Fin 0 → ℂ) (L : MvPolynomial (Fin (n + 0)) ℂ) :
    evalExtra u L = L := by
  have h : evalExtra u = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = Fin.castAdd 0 i := by
      ext
      simp
    simp only [evalExtra, aeval_X]
    conv_lhs => rw [hi]
    exact Fin.addCases_left i
  exact AlgHom.congr_fun h L

private theorem evalExtra_snoc {n m : ℕ} (u : Fin m → ℂ) (c : ℂ)
    (L : MvPolynomial (Fin (n + (m + 1))) ℂ) :
    evalExtra (Fin.snoc u c) L = evalExtra u (evalLast (n + m) c L) := by
  have h : evalExtra (Fin.snoc u c) = (evalExtra u).comp (evalLast (n + m) c) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases ?_ ?_ i
    · have hlast : Fin.last (n + m) = Fin.natAdd n (Fin.last m) := by
        ext
        simp
      change evalExtra (Fin.snoc u c) (X (Fin.last (n + m))) =
        evalExtra u (evalLast (n + m) c (X (Fin.last (n + m))))
      rw [evalLast, aeval_X, Fin.lastCases_last, evalExtra, evalExtra, aeval_C,
        MvPolynomial.algebraMap_eq, hlast, aeval_X, Fin.addCases_right, Fin.snoc_last]
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro a
        have ha : Fin.castSucc (Fin.castAdd m a) = Fin.castAdd (m + 1) a := by
          ext
          simp
        simp only [AlgHom.comp_apply, evalLast, aeval_X, Fin.lastCases_castSucc, evalExtra]
        rw [ha, Fin.addCases_left, Fin.addCases_left]
      · intro b
        have hb : Fin.castSucc (Fin.natAdd n b) = Fin.natAdd n (Fin.castSucc b) := by
          ext
          simp
        simp only [AlgHom.comp_apply, evalLast, aeval_X, Fin.lastCases_castSucc, evalExtra]
        rw [hb, Fin.addCases_right, Fin.addCases_right, Fin.snoc_castSucc]
  exact AlgHom.congr_fun h L

private theorem exists_evalExtra_not_dvd {n : ℕ} (m : ℕ) {g : MvPolynomial (Fin n) ℂ}
    (hg : Irreducible g) {L : MvPolynomial (Fin (n + m)) ℂ}
    (hL : ¬ embedPoly n m g ∣ L) :
    ∃ u : Fin m → ℂ, ¬ g ∣ evalExtra u L := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [evalExtra_zero]
    rwa [embedPoly_zero] at hL
  | succ m ih =>
    have hgm_irr : Irreducible (embedPoly n m g) := irreducible_embedPoly m hg
    have hgm_prime : Prime (embedPoly n m g) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hgm_irr
    rw [embedPoly_succ] at hL
    obtain ⟨c, hc⟩ := exists_evalLast_not_dvd hgm_prime hL
    obtain ⟨u, hu⟩ := ih hc
    refine ⟨Fin.snoc u c, ?_⟩
    rw [evalExtra_snoc]
    exact hu

private theorem evalExtra_embedPoly {n m : ℕ} (u : Fin m → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    evalExtra u (embedPoly n m p) = p := by
  have h : (evalExtra u).comp (embedPoly n m) = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evalExtra, embedPoly]
  exact AlgHom.congr_fun h p

private theorem evalExtra_aeval_stabilize {n m : ℕ} (u : Fin m → ℂ) (F : PolyMap n)
    (p : MvPolynomial (Fin (n + m)) ℂ) :
    evalExtra u (aeval (stabilizeMap m F) p) = aeval F (evalExtra u p) := by
  have h : (evalExtra u).comp (aeval (stabilizeMap m F)) =
      (aeval F).comp (evalExtra u) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [AlgHom.comp_apply, aeval_X, stabilizeMap, Fin.addCases_left,
        evalExtra_embedPoly]
      simp only [evalExtra, aeval_X, Fin.addCases_left]
    · intro b
      simp only [AlgHom.comp_apply, aeval_X, stabilizeMap, Fin.addCases_right,
        evalExtra, aeval_C, MvPolynomial.algebraMap_eq]
  exact AlgHom.congr_fun h p

theorem badKeller_stabilize {n : ℕ} (m : ℕ) {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ}
    (h : BadKeller n F g) :
    BadKeller (n + m) (stabilizeMap m F) (embedPoly n m g) := by
  refine ⟨isKeller_stabilize m h.1, irreducible_embedPoly m h.2.1, ?_⟩
  intro hfin
  apply h.2.2
  intro k
  obtain ⟨P, hL, heval⟩ := hfin (Fin.castAdd m k)
  obtain ⟨u, hu⟩ := exists_evalExtra_not_dvd m h.2.1 hL
  let Q : Polynomial (MvPolynomial (Fin n) ℂ) := P.map (evalExtra u).toRingHom
  refine ⟨Q, ?_, ?_⟩
  · have hne : (evalExtra u).toRingHom P.leadingCoeff ≠ 0 := by
      intro h0
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
      rw [h0] at hu
      exact hu (dvd_zero g)
    have hLC : Q.leadingCoeff = evalExtra u P.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (evalExtra u).toRingHom hne
    rw [hLC]
    exact hu
  · have hring :
        (aeval F).toRingHom.comp (evalExtra u).toRingHom =
          (evalExtra u).toRingHom.comp (aeval (stabilizeMap m F)).toRingHom := by
      apply RingHom.ext
      intro p
      exact (evalExtra_aeval_stabilize u F p).symm
    have hmap : Q.map (aeval F).toRingHom =
        (P.map (aeval (stabilizeMap m F)).toRingHom).map (evalExtra u).toRingHom := by
      dsimp only [Q]
      rw [Polynomial.map_map, Polynomial.map_map, hring]
    have hXk : evalExtra u (X (Fin.castAdd m k)) = X k := by
      simp [evalExtra]
    rw [hmap, ← hXk]
    have hev : ((P.map (aeval (stabilizeMap m F)).toRingHom).map (evalExtra u).toRingHom).eval
          (evalExtra u (X (Fin.castAdd m k))) =
        evalExtra u ((P.map (aeval (stabilizeMap m F)).toRingHom).eval (X (Fin.castAdd m k))) := by
      rw [Polynomial.eval_map]
      symm
      exact Polynomial.hom_eval₂ _ (RingHom.id _) (evalExtra u).toRingHom (X (Fin.castAdd m k))
    rw [hev, heval, map_zero]

/-! ### Part 4: Unimodular Automorphism Constructors and Linear Part Preservation -/

noncomputable def blockLowerAuto (n m : ℕ) (H : Fin m → MvPolynomial (Fin n) ℂ) :
    UnimodularAuto (n + m) where
  toFun := fun i =>
    Fin.addCases (fun a => X (Fin.castAdd m a))
      (fun b => X (Fin.natAdd n b) + embedPoly n m (H b)) i
  invFun := fun i =>
    Fin.addCases (fun a => X (Fin.castAdd m a))
      (fun b => X (Fin.natAdd n b) - embedPoly n m (H b)) i
  left_inv := by
    have hfix : ∀ p : MvPolynomial (Fin n) ℂ,
        aeval (fun i : Fin (n + m) =>
          Fin.addCases (fun a => X (Fin.castAdd m a))
            (fun b => X (Fin.natAdd n b) + embedPoly n m (H b)) i) (embedPoly n m p) =
          embedPoly n m p := by
      intro p
      have h : (aeval (fun i : Fin (n + m) =>
          Fin.addCases (fun a => X (Fin.castAdd m a))
            (fun b => X (Fin.natAdd n b) + embedPoly n m (H b)) i)).comp (embedPoly n m) =
          embedPoly n m := by
        apply MvPolynomial.algHom_ext
        intro a
        simp [embedPoly]
      exact AlgHom.congr_fun h p
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp [compMap, idMap]
    · intro b
      simp only [compMap, idMap, Fin.addCases_right, map_sub, aeval_X, hfix, add_sub_cancel_right]
  right_inv := by
    have hfix : ∀ p : MvPolynomial (Fin n) ℂ,
        aeval (fun i : Fin (n + m) =>
          Fin.addCases (fun a => X (Fin.castAdd m a))
            (fun b => X (Fin.natAdd n b) - embedPoly n m (H b)) i) (embedPoly n m p) =
          embedPoly n m p := by
      intro p
      have h : (aeval (fun i : Fin (n + m) =>
          Fin.addCases (fun a => X (Fin.castAdd m a))
            (fun b => X (Fin.natAdd n b) - embedPoly n m (H b)) i)).comp (embedPoly n m) =
          embedPoly n m := by
        apply MvPolynomial.algHom_ext
        intro a
        simp [embedPoly]
      exact AlgHom.congr_fun h p
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp [compMap, idMap]
    · intro b
      simp only [compMap, idMap, Fin.addCases_right, map_add, aeval_X, hfix, sub_add_cancel]
  det_jac := by
    let F : PolyMap (n + m) := fun i =>
      Fin.addCases (fun a => X (Fin.castAdd m a))
        (fun b => X (Fin.natAdd n b) + embedPoly n m (H b)) i
    change (jacMat F).det = 1
    have hdet : (jacMat F).det =
        ((jacMat F).reindex finSumFinEquiv.symm finSumFinEquiv.symm).det := by
      rw [Matrix.det_reindex_self]
    rw [hdet]
    let Cmat : Matrix (Fin m) (Fin n) (MvPolynomial (Fin (n + m)) ℂ) :=
      Matrix.of fun b c => pderiv (Fin.castAdd m c) (embedPoly n m (H b))
    have hblock :
        (jacMat F).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
          Matrix.fromBlocks 1 0 Cmat 1 := by
      apply Matrix.ext
      intro i j
      cases i with
      | inl a =>
        cases j with
        | inl c =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            finSumFinEquiv_apply_left, jacMat, F, Matrix.of_apply, Fin.addCases_left,
            Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
          by_cases hac : a = c
          · subst hac
            simp
          · have hne : Fin.castAdd m a ≠ Fin.castAdd m c := fun h =>
              hac (Fin.castAdd_injective n m h)
            simp [pderiv_X_of_ne hne, hac]
        | inr d =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, jacMat, F, Matrix.of_apply,
            Fin.addCases_left, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          exact pderiv_X_of_ne (castAdd_ne_natAdd a d)
      | inr b =>
        cases j with
        | inl c =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, jacMat, F, Matrix.of_apply,
            Fin.addCases_right, Matrix.fromBlocks_apply₂₁, Cmat, map_add]
          rw [pderiv_X_of_ne (Ne.symm (castAdd_ne_natAdd c b)), zero_add]
        | inr d =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            finSumFinEquiv_apply_right, jacMat, F, Matrix.of_apply, Fin.addCases_right,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply, map_add]
          have h0 : pderiv (Fin.natAdd n d) (embedPoly n m (H b)) = 0 :=
            pderiv_rename_of_not_mem_range (fun k => castAdd_ne_natAdd k d) (H b)
          rw [h0, add_zero]
          by_cases hbd : b = d
          · subst hbd
            simp
          · have hne : Fin.natAdd n b ≠ Fin.natAdd n d := fun h =>
              hbd (Fin.natAdd_injective m n h)
            simp [pderiv_X_of_ne hne, hbd]
    rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]

noncomputable def blockUpperAuto (n m : ℕ) (H : Fin n → MvPolynomial (Fin m) ℂ) :
    UnimodularAuto (n + m) where
  toFun := fun i =>
    Fin.addCases (fun a => X (Fin.castAdd m a) + rename (Fin.natAdd n) (H a))
      (fun b => X (Fin.natAdd n b)) i
  invFun := fun i =>
    Fin.addCases (fun a => X (Fin.castAdd m a) - rename (Fin.natAdd n) (H a))
      (fun b => X (Fin.natAdd n b)) i
  left_inv := by
    have hfix : ∀ p : MvPolynomial (Fin m) ℂ,
        aeval (fun i : Fin (n + m) =>
          Fin.addCases (fun a => X (Fin.castAdd m a) + rename (Fin.natAdd n) (H a))
            (fun b => X (Fin.natAdd n b)) i) (rename (Fin.natAdd n) p) =
          rename (Fin.natAdd n) p := by
      intro p
      have h : (aeval (fun i : Fin (n + m) =>
          Fin.addCases (fun a => X (Fin.castAdd m a) + rename (Fin.natAdd n) (H a))
            (fun b => X (Fin.natAdd n b)) i)).comp (rename (Fin.natAdd n)) =
          rename (Fin.natAdd n) := by
        apply MvPolynomial.algHom_ext
        intro b
        simp
      exact AlgHom.congr_fun h p
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [compMap, idMap, Fin.addCases_left, map_sub, aeval_X, hfix, add_sub_cancel_right]
    · intro b
      simp [compMap, idMap]
  right_inv := by
    have hfix : ∀ p : MvPolynomial (Fin m) ℂ,
        aeval (fun i : Fin (n + m) =>
          Fin.addCases (fun a => X (Fin.castAdd m a) - rename (Fin.natAdd n) (H a))
            (fun b => X (Fin.natAdd n b)) i) (rename (Fin.natAdd n) p) =
          rename (Fin.natAdd n) p := by
      intro p
      have h : (aeval (fun i : Fin (n + m) =>
          Fin.addCases (fun a => X (Fin.castAdd m a) - rename (Fin.natAdd n) (H a))
            (fun b => X (Fin.natAdd n b)) i)).comp (rename (Fin.natAdd n)) =
          rename (Fin.natAdd n) := by
        apply MvPolynomial.algHom_ext
        intro b
        simp
      exact AlgHom.congr_fun h p
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [compMap, idMap, Fin.addCases_left, map_add, aeval_X, hfix, sub_add_cancel]
    · intro b
      simp [compMap, idMap]
  det_jac := by
    let F : PolyMap (n + m) := fun i =>
      Fin.addCases (fun a => X (Fin.castAdd m a) + rename (Fin.natAdd n) (H a))
        (fun b => X (Fin.natAdd n b)) i
    change (jacMat F).det = 1
    have hdet : (jacMat F).det =
        ((jacMat F).reindex finSumFinEquiv.symm finSumFinEquiv.symm).det := by
      rw [Matrix.det_reindex_self]
    rw [hdet]
    let Bmat : Matrix (Fin n) (Fin m) (MvPolynomial (Fin (n + m)) ℂ) :=
      Matrix.of fun a d => pderiv (Fin.natAdd n d) (rename (Fin.natAdd n) (H a))
    have hblock :
        (jacMat F).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
          Matrix.fromBlocks 1 Bmat 0 1 := by
      apply Matrix.ext
      intro i j
      cases i with
      | inl a =>
        cases j with
        | inl c =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            finSumFinEquiv_apply_left, jacMat, F, Matrix.of_apply, Fin.addCases_left,
            Matrix.fromBlocks_apply₁₁, Matrix.one_apply, map_add]
          have h0 : pderiv (Fin.castAdd m c) (rename (Fin.natAdd n) (H a)) = 0 :=
            pderiv_rename_of_not_mem_range (fun k => Ne.symm (castAdd_ne_natAdd c k)) (H a)
          rw [h0, add_zero]
          by_cases hac : a = c
          · subst hac
            simp
          · have hne : Fin.castAdd m a ≠ Fin.castAdd m c := fun h =>
              hac (Fin.castAdd_injective n m h)
            simp [pderiv_X_of_ne hne, hac]
        | inr d =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, jacMat, F, Matrix.of_apply,
            Fin.addCases_left, Matrix.fromBlocks_apply₁₂, Bmat, map_add]
          rw [pderiv_X_of_ne (castAdd_ne_natAdd a d), zero_add]
      | inr b =>
        cases j with
        | inl c =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, jacMat, F, Matrix.of_apply,
            Fin.addCases_right, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          exact pderiv_X_of_ne (Ne.symm (castAdd_ne_natAdd c b))
        | inr d =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            finSumFinEquiv_apply_right, jacMat, F, Matrix.of_apply, Fin.addCases_right,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          by_cases hbd : b = d
          · subst hbd
            simp
          · have hne : Fin.natAdd n b ≠ Fin.natAdd n d := fun h =>
              hbd (Fin.natAdd_injective m n h)
            simp [pderiv_X_of_ne hne, hbd]
    rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]

noncomputable def affineAuto {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.det = 1) (hL : Minv * M = 1) (hR : M * Minv = 1) (b : Fin n → ℂ) :
    UnimodularAuto n where
  toFun := fun i => ∑ j : Fin n, C (M i j) * X j + C (b i)
  invFun := fun i => ∑ j : Fin n, C (Minv i j) * (X j - C (b j))
  left_inv := by
    funext i
    simp only [compMap, idMap, map_sum, map_mul, map_sub, aeval_C, aeval_X,
      MvPolynomial.algebraMap_eq, add_sub_cancel_right]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum :
        ∑ k : Fin n, ∑ j : Fin n, C (Minv i j) * (C (M j k) * X k) =
          ∑ k : Fin n, C ((Minv * M) i k) * X k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [hsum, hL]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  right_inv := by
    funext i
    simp only [compMap, idMap, map_add, map_sum, map_mul, aeval_C, aeval_X,
      MvPolynomial.algebraMap_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum :
        ∑ k : Fin n, ∑ j : Fin n, C (M i j) * (C (Minv j k) * (X k - C (b k))) =
          ∑ k : Fin n, C ((M * Minv) i k) * (X k - C (b k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [hsum, hR]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  det_jac := by
    have hjac :
        jacMat (fun i : Fin n => ∑ j : Fin n, C (M i j) * X j + C (b i)) =
          M.map (C : ℂ →+* MvPolynomial (Fin n) ℂ) := by
      apply Matrix.ext
      intro i j
      simp only [jacMat, Matrix.of_apply, Matrix.map_apply, map_add, pderiv_C, add_zero, map_sum,
        pderiv_C_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [pderiv_X_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hjac, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hM, map_one]

theorem eval_aeval_polyMap {n : ℕ} (x : Fin n → ℂ) (G : PolyMap n) (p : MvPolynomial (Fin n) ℂ) :
    eval x (aeval G p) = eval (fun j => eval x (G j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, aeval_X, eval_X, hp]

theorem eval_zero_compMap {n : ℕ} (F G : PolyMap n) (i : Fin n) :
    eval 0 (compMap F G i) = eval (fun j => eval 0 (G j)) (F i) :=
  eval_aeval_polyMap 0 G (F i)

theorem hasIdLinearPart_comp {n : ℕ} {F G : PolyMap n}
    (hF : HasIdLinearPart F) (hG : HasIdLinearPart G) :
    HasIdLinearPart (compMap F G) := by
  have hG0 : (fun j : Fin n => eval (0 : Fin n → ℂ) (G j)) = 0 := by
    funext j
    exact hG.1 j
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [eval_zero_compMap, hG0]
    exact hF.1 i
  · change eval (0 : Fin n → ℂ) (pderiv j (aeval G (F i))) = if i = j then 1 else 0
    rw [pderiv_aeval, map_sum]
    simp_rw [map_mul, eval_aeval_polyMap, hG0, hF.2, hG.2]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

theorem hasIdLinearPart_stabilize {n : ℕ} (m : ℕ) {F : PolyMap n}
    (hF : HasIdLinearPart F) :
    HasIdLinearPart (stabilizeMap m F) := by
  have heval_embed : ∀ p : MvPolynomial (Fin n) ℂ,
      eval (0 : Fin (n + m) → ℂ) (embedPoly n m p) = eval (0 : Fin n → ℂ) p := by
    intro p
    simp only [embedPoly, eval_rename]
    rfl
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.addCases ?_ ?_ i
    · intro a
      simp only [stabilizeMap, Fin.addCases_left]
      rw [heval_embed]
      exact hF.1 a
    · intro b
      simp [stabilizeMap]
  · refine Fin.addCases ?_ ?_ i
    · intro a
      refine Fin.addCases ?_ ?_ j
      · intro c
        simp only [stabilizeMap, Fin.addCases_left, embedPoly]
        rw [pderiv_rename_of_injective (Fin.castAdd_injective n m)]
        change eval (0 : Fin (n + m) → ℂ) (embedPoly n m (pderiv c (F a))) = _
        rw [heval_embed, hF.2 a c]
        by_cases hac : a = c
        · subst hac
          simp
        · have hne : Fin.castAdd m a ≠ Fin.castAdd m c := fun h =>
            hac (Fin.castAdd_injective n m h)
          simp [hac, hne]
      · intro d
        simp only [stabilizeMap, Fin.addCases_left, embedPoly]
        rw [pderiv_rename_of_not_mem_range (fun k => castAdd_ne_natAdd k d), map_zero]
        simp [castAdd_ne_natAdd a d]
    · intro b
      refine Fin.addCases ?_ ?_ j
      · intro c
        simp only [stabilizeMap, Fin.addCases_right]
        rw [pderiv_X_of_ne (Ne.symm (castAdd_ne_natAdd c b)), map_zero]
        simp [Ne.symm (castAdd_ne_natAdd c b)]
      · intro d
        simp only [stabilizeMap, Fin.addCases_right]
        by_cases hbd : b = d
        · subst hbd
          simp
        · have hne : Fin.natAdd n b ≠ Fin.natAdd n d := fun h =>
            hbd (Fin.natAdd_injective m n h)
          simp [pderiv_X_of_ne hne, hne]



namespace Part2

/-! ### Alpöge 3D volume-preserving Keller counterexample -/

/-- Volume-preserving tweaked Alpöge 3D Keller map. -/
noncomputable def alpogeG : PolyMap 3 :=
  ![X 0 - C ((3 : ℂ) / 2) * X 0 ^ 2 * X 1 - C ((1 : ℂ) / 2) * X 0 ^ 3 * X 2,
    X 1 + C 3 * X 0 * (1 + X 0 * X 1) ^ 2 * X 2 + C 3 * X 0 * X 1 ^ 2 * (4 + 3 * X 0 * X 1),
    (1 + X 0 * X 1) ^ 3 * X 2 + X 1 ^ 2 * (1 + X 0 * X 1) * (4 + 3 * X 0 * X 1)]

/-- Irreducible Jelonek divisor for `alpogeG`. -/
noncomputable def alpogeH : MvPolynomial (Fin 3) ℂ :=
  C 108 * X 0 ^ 2 * X 2 ^ 2 + (C 16 - C 36 * X 0 * X 1) * X 2 + (C 2 * X 0 * X 1 ^ 3 - X 1 ^ 2)

private lemma pderiv_alpogeG_00 :
    pderiv (0 : Fin 3) (alpogeG 0) =
      1 - C 3 * X 0 * X 1 - C ((3 : ℂ) / 2) * X 0 ^ 2 * X 2 := by
  simp only [alpogeG, Matrix.cons_val_zero, map_sub, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have h1 : C ((3 : ℂ) / 2) * (2 : MvPolynomial (Fin 3) ℂ) = C 3 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have h2 : C ((1 : ℂ) / 2) * (3 : MvPolynomial (Fin 3) ℂ) = C ((3 : ℂ) / 2) := by
    rw [← map_ofNat C 3, ← map_mul]; norm_num
  linear_combination -(X 0 * X 1) * h1 - (X 0 ^ 2 * X 2) * h2

private lemma pderiv_alpogeG_01 :
    pderiv (1 : Fin 3) (alpogeG 0) = -C ((3 : ℂ) / 2) * X 0 ^ 2 := by
  simp only [alpogeG, Matrix.cons_val_zero, map_sub, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

private lemma pderiv_alpogeG_02 :
    pderiv (2 : Fin 3) (alpogeG 0) = -C ((1 : ℂ) / 2) * X 0 ^ 3 := by
  simp only [alpogeG, Matrix.cons_val_zero, map_sub, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  ring

private lemma pderiv_alpogeG_10 :
    pderiv (0 : Fin 3) (alpogeG 1) =
      3 * (1 + X 0 * X 1) ^ 2 * X 2 + 6 * X 0 * X 1 * (1 + X 0 * X 1) * X 2 +
        12 * X 1 ^ 2 + 18 * X 0 * X 1 ^ 3 := by
  have h4 : (4 : MvPolynomial (Fin 3) ℂ) = C 4 := (map_ofNat C 4).symm
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := (map_ofNat C 3).symm
  simp only [alpogeG, Matrix.cons_val_one, Matrix.cons_val_zero, h4, h3, map_add, pderiv_mul,
    pderiv_C, pderiv_pow, pderiv_one, pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  rw [← h4, ← h3]
  ring

private lemma pderiv_alpogeG_11 :
    pderiv (1 : Fin 3) (alpogeG 1) =
      1 + 6 * X 0 ^ 2 * (1 + X 0 * X 1) * X 2 + 24 * X 0 * X 1 + 27 * X 0 ^ 2 * X 1 ^ 2 := by
  have h4 : (4 : MvPolynomial (Fin 3) ℂ) = C 4 := (map_ofNat C 4).symm
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := (map_ofNat C 3).symm
  simp only [alpogeG, Matrix.cons_val_one, Matrix.cons_val_zero, h4, h3, map_add, pderiv_mul,
    pderiv_C, pderiv_pow, pderiv_one, pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  rw [← h4, ← h3]
  ring

private lemma pderiv_alpogeG_12 :
    pderiv (2 : Fin 3) (alpogeG 1) = 3 * X 0 * (1 + X 0 * X 1) ^ 2 := by
  have h4 : (4 : MvPolynomial (Fin 3) ℂ) = C 4 := (map_ofNat C 4).symm
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := (map_ofNat C 3).symm
  simp only [alpogeG, Matrix.cons_val_one, Matrix.cons_val_zero, h4, h3, map_add, pderiv_mul,
    pderiv_C, pderiv_pow, pderiv_one, pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  rw [← h4, ← h3]
  ring

private lemma alpogeG_two :
    alpogeG 2 = (1 + X 0 * X 1) ^ 3 * X 2 + X 1 ^ 2 * (1 + X 0 * X 1) * (4 + 3 * X 0 * X 1) :=
  rfl

private lemma pderiv_alpogeG_20 :
    pderiv (0 : Fin 3) (alpogeG 2) =
      3 * X 1 * (1 + X 0 * X 1) ^ 2 * X 2 + X 1 ^ 3 * (7 + 6 * X 0 * X 1) := by
  rw [alpogeG_two]
  have h4 : (4 : MvPolynomial (Fin 3) ℂ) = C 4 := (map_ofNat C 4).symm
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := (map_ofNat C 3).symm
  simp only [h4, h3, map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_one, pderiv_X,
    Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  rw [← h4, ← h3]
  ring

private lemma pderiv_alpogeG_21 :
    pderiv (1 : Fin 3) (alpogeG 2) =
      3 * X 0 * (1 + X 0 * X 1) ^ 2 * X 2 +
        X 1 * (8 + 21 * X 0 * X 1 + 12 * X 0 ^ 2 * X 1 ^ 2) := by
  rw [alpogeG_two]
  have h4 : (4 : MvPolynomial (Fin 3) ℂ) = C 4 := (map_ofNat C 4).symm
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := (map_ofNat C 3).symm
  simp only [h4, h3, map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_one, pderiv_X,
    Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  rw [← h4, ← h3]
  ring

private lemma pderiv_alpogeG_22 :
    pderiv (2 : Fin 3) (alpogeG 2) = (1 + X 0 * X 1) ^ 3 := by
  rw [alpogeG_two]
  have h4 : (4 : MvPolynomial (Fin 3) ℂ) = C 4 := (map_ofNat C 4).symm
  have h3 : (3 : MvPolynomial (Fin 3) ℂ) = C 3 := (map_ofNat C 3).symm
  simp only [h4, h3, map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_one, pderiv_X,
    Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  rw [← h4, ← h3]
  ring

private lemma alpoge_cofactor00 {R : Type*} [CommRing R] (x y z : R) :
    (1 + 6 * x ^ 2 * (1 + x * y) * z + 24 * x * y + 27 * x ^ 2 * y ^ 2) * (1 + x * y) ^ 3 -
      3 * x * (1 + x * y) ^ 2 *
        (3 * x * (1 + x * y) ^ 2 * z + y * (8 + 21 * x * y + 12 * x ^ 2 * y ^ 2)) =
    -3 * (x ^ 2 * z) * (1 + x * y) ^ 4 +
      (1 + 3 * (x * y) - 9 * (x * y) ^ 2 - 32 * (x * y) ^ 3 - 30 * (x * y) ^ 4 - 9 * (x * y) ^ 5) := by
  ring

private lemma alpoge_cofactor01 {R : Type*} [CommRing R] (x y z : R) :
    x ^ 2 * ((3 * (1 + x * y) ^ 2 * z + 6 * x * y * (1 + x * y) * z + 12 * y ^ 2 + 18 * x * y ^ 3) *
        (1 + x * y) ^ 3 -
      3 * x * (1 + x * y) ^ 2 *
        (3 * y * (1 + x * y) ^ 2 * z + y ^ 3 * (7 + 6 * x * y))) =
    3 * (x ^ 2 * z) * (1 + x * y) ^ 4 +
      (x * y) ^ 2 * (12 + 33 * (x * y) + 30 * (x * y) ^ 2 + 9 * (x * y) ^ 3) := by
  ring

private lemma alpoge_cofactor02 {R : Type*} [CommRing R] (x y z : R) :
    x ^ 3 * ((3 * (1 + x * y) ^ 2 * z + 6 * x * y * (1 + x * y) * z + 12 * y ^ 2 + 18 * x * y ^ 3) *
        (3 * x * (1 + x * y) ^ 2 * z + y * (8 + 21 * x * y + 12 * x ^ 2 * y ^ 2)) -
      (1 + 6 * x ^ 2 * (1 + x * y) * z + 24 * x * y + 27 * x ^ 2 * y ^ 2) *
        (3 * y * (1 + x * y) ^ 2 * z + y ^ 3 * (7 + 6 * x * y))) =
    9 * (x ^ 2 * z) ^ 2 * (1 + x * y) ^ 4 +
      (x * y) * (x ^ 2 * z) *
        (21 + 117 * (x * y) + 216 * (x * y) ^ 2 + 165 * (x * y) ^ 3 + 45 * (x * y) ^ 4) +
      (x * y) ^ 3 * (89 + 222 * (x * y) + 189 * (x * y) ^ 2 + 54 * (x * y) ^ 3) := by
  ring

private lemma alpoge_det_combine {R : Type*} [CommRing R] (t v : R) :
    (2 - 6 * t - 3 * v) *
        (-3 * v * (1 + t) ^ 4 + (1 + 3 * t - 9 * t ^ 2 - 32 * t ^ 3 - 30 * t ^ 4 - 9 * t ^ 5)) +
      3 * (3 * v * (1 + t) ^ 4 + t ^ 2 * (12 + 33 * t + 30 * t ^ 2 + 9 * t ^ 3)) -
      (9 * v ^ 2 * (1 + t) ^ 4 +
        t * v * (21 + 117 * t + 216 * t ^ 2 + 165 * t ^ 3 + 45 * t ^ 4) +
        t ^ 3 * (89 + 222 * t + 189 * t ^ 2 + 54 * t ^ 3)) = 2 * 1 := by
  ring

private lemma det_fin_three_group {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    2 * (a00 * a11 * a22 - a00 * a12 * a21 - a01 * a10 * a22 + a01 * a12 * a20 +
      a02 * a10 * a21 - a02 * a11 * a20) =
    (2 * a00) * (a11 * a22 - a12 * a21) - (2 * a01) * (a10 * a22 - a12 * a20) +
      (2 * a02) * (a10 * a21 - a11 * a20) := by
  ring

private lemma det_fin_three_combine_step {R : Type*} [CommRing R] (a b c m0 m1 m2 : R) :
    a * m0 - (-3 * b) * m1 + (-c) * m2 = a * m0 + 3 * (b * m1) - (c * m2) := by
  ring

theorem alpogeG_isKeller : IsKeller alpogeG := by
  unfold IsKeller
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, pderiv_alpogeG_00, pderiv_alpogeG_01, pderiv_alpogeG_02,
    pderiv_alpogeG_10, pderiv_alpogeG_11, pderiv_alpogeG_12,
    pderiv_alpogeG_20, pderiv_alpogeG_21, pderiv_alpogeG_22]
  apply mul_left_cancel₀ (two_ne_zero : (2 : MvPolynomial (Fin 3) ℂ) ≠ 0)
  have h3 : (C 3 : MvPolynomial (Fin 3) ℂ) = 3 := map_ofNat C 3
  have h32 : (2 : MvPolynomial (Fin 3) ℂ) * C ((3 : ℂ) / 2) = 3 := by
    rw [← map_ofNat C 2, ← map_mul, ← map_ofNat C 3]; norm_num
  have h12 : (2 : MvPolynomial (Fin 3) ℂ) * C ((1 : ℂ) / 2) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, ← map_one C]; norm_num
  rw [h3]
  set x : MvPolynomial (Fin 3) ℂ := X 0
  set y : MvPolynomial (Fin 3) ℂ := X 1
  set z : MvPolynomial (Fin 3) ℂ := X 2
  have hrow0 : 2 * (1 - 3 * x * y - C ((3 : ℂ) / 2) * x ^ 2 * z) = 2 - 6 * (x * y) - 3 * (x ^ 2 * z) := by
    linear_combination -(x ^ 2 * z) * h32
  have hrow1 : 2 * (-C ((3 : ℂ) / 2) * x ^ 2) = -3 * x ^ 2 := by
    linear_combination -x ^ 2 * h32
  have hrow2 : 2 * (-C ((1 : ℂ) / 2) * x ^ 3) = -x ^ 3 := by
    linear_combination -x ^ 3 * h12
  rw [det_fin_three_group, hrow0, hrow1, hrow2, det_fin_three_combine_step,
    alpoge_cofactor00 x y z, alpoge_cofactor01 x y z, alpoge_cofactor02 x y z]
  exact alpoge_det_combine (x * y) (x ^ 2 * z)

/-! ### Auxiliary ring equivalences and irreducibility of `alpogeH` -/

private abbrev R2 := MvPolynomial (Fin 2) ℂ

private def permZ : Fin 3 ≃ Fin 3 where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- Equivalence `ℂ[x, y, z] ≃ₐ[ℂ] ℂ[x, y][Z]` sending `X 0 ↦ C (X 0)`, `X 1 ↦ C (X 1)`, `X 2 ↦ Z`. -/
private noncomputable def mv3EquivPolyZ :
    MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] Polynomial R2 :=
  (renameEquiv ℂ permZ).trans (finSuccEquiv ℂ 2)

private lemma mv3EquivPolyZ_X0 : mv3EquivPolyZ (X 0) = Polynomial.C (X 0) := by
  change (finSuccEquiv ℂ 2) (renameEquiv ℂ permZ (X 0)) = Polynomial.C (X 0)
  rw [renameEquiv_apply, rename_X]
  change (finSuccEquiv ℂ 2) (X (Fin.succ (0 : Fin 2))) = Polynomial.C (X 0)
  exact finSuccEquiv_X_succ

private lemma mv3EquivPolyZ_X1 : mv3EquivPolyZ (X 1) = Polynomial.C (X 1) := by
  change (finSuccEquiv ℂ 2) (renameEquiv ℂ permZ (X 1)) = Polynomial.C (X 1)
  rw [renameEquiv_apply, rename_X]
  change (finSuccEquiv ℂ 2) (X (Fin.succ (1 : Fin 2))) = Polynomial.C (X 1)
  exact finSuccEquiv_X_succ

private lemma mv3EquivPolyZ_X2 : mv3EquivPolyZ (X 2) = Polynomial.X := by
  simp [mv3EquivPolyZ, permZ, finSuccEquiv_X_zero]

private lemma mv3EquivPolyZ_C (a : ℂ) : mv3EquivPolyZ (C a) = Polynomial.C (C a) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

private lemma mv3EquivPolyZ_symm_X : mv3EquivPolyZ.symm Polynomial.X = X 2 := by
  rw [← mv3EquivPolyZ_X2, AlgEquiv.symm_apply_apply]

private lemma mv3EquivPolyZ_symm_C_X0 : mv3EquivPolyZ.symm (Polynomial.C (X 0)) = X 0 := by
  rw [← mv3EquivPolyZ_X0, AlgEquiv.symm_apply_apply]

private lemma mv3EquivPolyZ_symm_C_X1 : mv3EquivPolyZ.symm (Polynomial.C (X 1)) = X 1 := by
  rw [← mv3EquivPolyZ_X1, AlgEquiv.symm_apply_apply]

/-- Equivalence `ℂ[x, y] ≃ₐ[ℂ] ℂ[x][Y]` sending `X 0 ↦ C X`, `X 1 ↦ Y`. -/
private noncomputable def mv2EquivPolyY : R2 ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans
    ((finSuccEquiv ℂ 1).trans
      (Polynomial.mapAlgEquiv
        ((finSuccEquiv ℂ 0).trans (Polynomial.mapAlgEquiv (isEmptyAlgEquiv ℂ (Fin 0))))))

private lemma mv2EquivPolyY_X0 : mv2EquivPolyY (X 0) = Polynomial.C Polynomial.X := by
  rw [mv2EquivPolyY, AlgEquiv.trans_apply, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
  have h1 : (finSuccEquiv ℂ 1) (X (Equiv.swap (0 : Fin 2) 1 0)) = Polynomial.C (X 0) := by
    change (finSuccEquiv ℂ 1) (X (Fin.succ (0 : Fin 1))) = Polynomial.C (X 0)
    exact finSuccEquiv_X_succ
  rw [h1]
  change Polynomial.map _ (Polynomial.C (X 0)) = Polynomial.C Polynomial.X
  rw [Polynomial.map_C]
  congr 1
  change Polynomial.map _ ((finSuccEquiv ℂ 0) (X 0)) = Polynomial.X
  rw [finSuccEquiv_X_zero, Polynomial.map_X]

private lemma mv2EquivPolyY_X1 : mv2EquivPolyY (X 1) = Polynomial.X := by
  simp [mv2EquivPolyY, finSuccEquiv_X_zero]

private lemma mv2EquivPolyY_C (a : ℂ) :
    mv2EquivPolyY (C a) = Polynomial.C (Polynomial.C a) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

private lemma eval_zero_eq_mv2EquivPolyY (p : R2) :
    eval ![0, 0] p = (Polynomial.eval 0 (mv2EquivPolyY p)).eval 0 := by
  let f1 : R2 →ₐ[ℂ] ℂ := aeval ![0, 0]
  let f2 : R2 →ₐ[ℂ] ℂ :=
    (Polynomial.aeval (0 : ℂ)).comp
      (((Polynomial.aeval (0 : Polynomial ℂ)).restrictScalars ℂ).comp mv2EquivPolyY.toAlgHom)
  have h : f1 = f2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [f1, f2, mv2EquivPolyY_X0]
    · simp [f1, f2, mv2EquivPolyY_X1]
  have h' := AlgHom.congr_fun h p
  simpa [f1, f2, aeval_eq_eval] using h'

private noncomputable def hA : R2 := C 108 * X 0 ^ 2
private noncomputable def hB : R2 := C 16 - C 36 * X 0 * X 1
private noncomputable def hC : R2 := C 2 * X 0 * X 1 ^ 3 - X 1 ^ 2

private noncomputable def alpogeHPoly : Polynomial R2 :=
  Polynomial.C hA * Polynomial.X ^ 2 + Polynomial.C hB * Polynomial.X + Polynomial.C hC

private lemma mv3EquivPolyZ_alpogeH : mv3EquivPolyZ alpogeH = alpogeHPoly := by
  simp only [alpogeH, alpogeHPoly, hA, hB, hC, map_add, map_sub, map_mul, map_pow,
    mv3EquivPolyZ_C, mv3EquivPolyZ_X0, mv3EquivPolyZ_X1, mv3EquivPolyZ_X2]

private lemma hA_ne_zero : hA ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 0]) h
  simp [hA] at this

private lemma alpogeHPoly_coeff (n : ℕ) :
    alpogeHPoly.coeff n = if n = 2 then hA else if n = 1 then hB else if n = 0 then hC else 0 := by
  simp only [alpogeHPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  rcases n with _ | _ | _ | n <;> simp

private lemma alpogeHPoly_natDegree : alpogeHPoly.natDegree = 2 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [alpogeHPoly_coeff]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp [h0, h1, h2]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [alpogeHPoly_coeff]
    simp [hA_ne_zero]

private lemma alpogeHPoly_ne_zero : alpogeHPoly ≠ 0 := by
  intro h
  have := alpogeHPoly_natDegree
  rw [h, Polynomial.natDegree_zero] at this
  omega

private lemma poly_eq_linear_of_natDegree_le_one {R : Type*} [Semiring R]
    {P : Polynomial R} (hP : P.natDegree ≤ 1) :
    P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    have hlt : P.natDegree < n + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma isUnit_of_natDegree_zero_of_dvd_alpogeHPoly {P : Polynomial R2}
    (hP0 : P.natDegree = 0) (hPdvd : P ∣ alpogeHPoly) : IsUnit P := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hP0] at hPdvd ⊢
  set p : R2 := P.coeff 0
  rcases hPdvd with ⟨Q, hQ⟩
  have hp_dvd_A : p ∣ hA := by
    refine ⟨Q.coeff 2, ?_⟩
    have := congrArg (fun f => Polynomial.coeff f 2) hQ
    simpa [alpogeHPoly_coeff] using this
  have hp_dvd_B : p ∣ hB := by
    refine ⟨Q.coeff 1, ?_⟩
    have := congrArg (fun f => Polynomial.coeff f 1) hQ
    simpa [alpogeHPoly_coeff] using this
  have hp_ne : p ≠ 0 := by
    intro hp0
    rcases hp_dvd_A with ⟨s, hs⟩
    rw [hp0, zero_mul] at hs
    exact hA_ne_zero hs
  -- Map `p ∣ hA` into `ℂ[x][Y]`
  have heA : mv2EquivPolyY hA = Polynomial.C (Polynomial.C 108 * Polynomial.X ^ 2) := by
    simp [hA, mv2EquivPolyY_C, mv2EquivPolyY_X0]
  have heA_ne : mv2EquivPolyY hA ≠ 0 := by
    intro h
    exact hA_ne_zero (mv2EquivPolyY.injective (by simpa using h))
  rcases hp_dvd_A with ⟨s, hs⟩
  have hes : mv2EquivPolyY hA = mv2EquivPolyY p * mv2EquivPolyY s := by
    rw [hs, map_mul]
  have hep_ne : mv2EquivPolyY p ≠ 0 := fun h => heA_ne (by rw [hes, h, zero_mul])
  have hes_ne : mv2EquivPolyY s ≠ 0 := fun h => heA_ne (by rw [hes, h, mul_zero])
  have hdeg_sum : (mv2EquivPolyY p).natDegree + (mv2EquivPolyY s).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hep_ne hes_ne, ← hes, heA, Polynomial.natDegree_C]
  have hep_deg : (mv2EquivPolyY p).natDegree = 0 := by omega
  set q : Polynomial ℂ := (mv2EquivPolyY p).coeff 0
  have hep_eq : mv2EquivPolyY p = Polynomial.C q := Polynomial.eq_C_of_natDegree_eq_zero hep_deg
  have hq_ne : q ≠ 0 := fun h => hep_ne (by rw [hep_eq, h, map_zero])
  have hq_dvd : q ∣ Polynomial.C 108 * Polynomial.X ^ 2 := by
    refine ⟨(mv2EquivPolyY s).coeff 0, ?_⟩
    have := congrArg (fun f => Polynomial.coeff f 0) hes
    rw [heA, hep_eq, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul] at this
    exact this
  have hq_deg : q.natDegree = 0 := by
    by_contra hpos
    have hdeg_ne : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq_ne]
      exact_mod_cast hpos
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
    have hr0 : r = 0 := by
      rcases hq_dvd with ⟨t, ht⟩
      have hev := congrArg (Polynomial.eval r) ht
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        hr.eq_zero, zero_mul] at hev
      have h108 : (108 : ℂ) ≠ 0 := by norm_num
      have hr2 : r ^ 2 = 0 := (mul_eq_zero.mp hev).resolve_left h108
      exact sq_eq_zero_iff.mp hr2
    have hq0 : q.eval 0 = 0 := by simpa [hr0] using hr.eq_zero
    have hp_eval0 : eval ![0, 0] p = 0 := by
      rw [eval_zero_eq_mv2EquivPolyY, hep_eq, Polynomial.eval_C, hq0]
    rcases hp_dvd_B with ⟨u, hu⟩
    have hB0 := congrArg (eval ![0, 0]) hu
    simp only [hB, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hp_eval0, zero_mul, mul_zero, sub_zero] at hB0
    norm_num at hB0
  have hq_unit : IsUnit q := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hq0_ne : q.coeff 0 ≠ 0 := by
      intro hc
      apply hq_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hc, map_zero]
    exact (IsUnit.mk0 (q.coeff 0) hq0_ne).map Polynomial.C
  have hep_unit : IsUnit (mv2EquivPolyY p) := by
    rw [hep_eq]
    exact hq_unit.map Polynomial.C
  have hp_unit : IsUnit p := by
    rw [← mv2EquivPolyY.symm_apply_apply p]
    exact hep_unit.map mv2EquivPolyY.symm.toRingHom
  exact hp_unit.map Polynomial.C

private lemma alpogeHPoly_irreducible : Irreducible alpogeHPoly := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [alpogeHPoly_natDegree] at h0
    omega
  · intro P Q hPQ
    have hP_ne : P ≠ 0 := fun h => alpogeHPoly_ne_zero (by rw [hPQ, h, zero_mul])
    have hQ_ne : Q ≠ 0 := fun h => alpogeHPoly_ne_zero (by rw [hPQ, h, mul_zero])
    have hdeg : P.natDegree + Q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hP_ne hQ_ne, ← hPQ, alpogeHPoly_natDegree]
    by_cases hP0 : P.natDegree = 0
    · exact Or.inl (isUnit_of_natDegree_zero_of_dvd_alpogeHPoly hP0 ⟨Q, hPQ⟩)
    · by_cases hQ0 : Q.natDegree = 0
      · exact Or.inr (isUnit_of_natDegree_zero_of_dvd_alpogeHPoly hQ0 ⟨P, by rw [mul_comm]; exact hPQ⟩)
      · exfalso
        have hP1 : P.natDegree = 1 := by omega
        have hQ1 : Q.natDegree = 1 := by omega
        set a₁ := P.coeff 1
        set b₁ := P.coeff 0
        set a₂ := Q.coeff 1
        set b₂ := Q.coeff 0
        have hPeq : P = Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ :=
          poly_eq_linear_of_natDegree_le_one (by omega)
        have hQeq : Q = Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂ :=
          poly_eq_linear_of_natDegree_le_one (by omega)
        have hmul : alpogeHPoly =
            Polynomial.C (a₁ * a₂) * Polynomial.X ^ 2 +
              Polynomial.C (a₁ * b₂ + a₂ * b₁) * Polynomial.X + Polynomial.C (b₁ * b₂) := by
          rw [hPQ, hPeq, hQeq]
          simp only [map_mul, map_add]
          ring
        have hhA : hA = a₁ * a₂ := by
          have := congrArg (fun f => Polynomial.coeff f 2) hmul
          simp only [alpogeHPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
          simpa using this
        have hhB : hB = a₁ * b₂ + a₂ * b₁ := by
          have := congrArg (fun f => Polynomial.coeff f 1) hmul
          simp only [alpogeHPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
          simpa using this
        have hhC : hC = b₁ * b₂ := by
          have := congrArg (fun f => Polynomial.coeff f 0) hmul
          simp only [alpogeHPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
          simpa using this
        have hdisc : hB ^ 2 - 4 * hA * hC = (a₁ * b₂ - a₂ * b₁) ^ 2 := by
          rw [hhA, hhB, hhC]
          ring
        let φ : R2 →ₐ[ℂ] Polynomial ℂ := aeval ![Polynomial.X, (1 : Polynomial ℂ)]
        have hφ := congrArg φ hdisc
        set f : Polynomial ℂ := φ (a₁ * b₂ - a₂ * b₁)
        have hlhs : φ (hB ^ 2 - 4 * hA * hC) =
            Polynomial.C (-864) * Polynomial.X ^ 3 + Polynomial.C 1728 * Polynomial.X ^ 2 +
              Polynomial.C (-1152) * Polynomial.X + Polynomial.C 256 := by
          simp only [φ, hA, hB, hC, map_sub, map_mul, map_pow, map_neg, map_ofNat, aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hrhs : φ ((a₁ * b₂ - a₂ * b₁) ^ 2) = f ^ 2 := map_pow φ _ 2
        have hdeg3 : (φ (hB ^ 2 - 4 * hA * hC)).natDegree = 3 := by
          rw [hlhs]
          apply le_antisymm
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro n hn
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            have h0 : n ≠ 0 := by omega
            have h1 : n ≠ 1 := by omega
            have h2 : n ≠ 2 := by omega
            have h3 : n ≠ 3 := by omega
            simp [h0, h1, h2, h3]
          · apply Polynomial.le_natDegree_of_ne_zero
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            norm_num
        have hdeg_even : (f ^ 2).natDegree = 2 * f.natDegree := Polynomial.natDegree_pow f 2
        rw [hφ, hrhs, hdeg_even] at hdeg3
        omega

theorem alpogeH_irreducible : Irreducible alpogeH := by
  have h := alpogeHPoly_irreducible
  refine ⟨fun hu => h.not_isUnit (by rw [← mv3EquivPolyZ_alpogeH]; exact hu.map mv3EquivPolyZ.toRingHom), ?_⟩
  intro a b hab
  have hab' : alpogeHPoly = mv3EquivPolyZ a * mv3EquivPolyZ b := by
    rw [← mv3EquivPolyZ_alpogeH, hab, map_mul]
  rcases h.isUnit_or_isUnit hab' with ha | hb
  · left
    rw [← mv3EquivPolyZ.symm_apply_apply a]
    exact ha.map mv3EquivPolyZ.symm.toRingHom
  · right
    rw [← mv3EquivPolyZ.symm_apply_apply b]
    exact hb.map mv3EquivPolyZ.symm.toRingHom

/-! ### Non-finiteness of `alpogeG` over `alpogeH` -/

private abbrev F2 := FractionRing R2

private noncomputable def cF : F2 := algebraMap R2 F2 (X 0)
private noncomputable def wF : F2 := algebraMap R2 F2 (X 1)

private lemma cF_ne_zero : cF ≠ 0 := by
  intro h
  have hx : (X 0 : R2) = 0 := IsFractionRing.injective R2 F2 (by rw [map_zero]; exact h)
  have := congrArg (eval ![1, 0]) hx
  simp at this

private noncomputable def Y0 : Fin 3 → F2 :=
  ![cF / 2, (-3 * wF ^ 2 + 4 * wF) / cF, (-wF ^ 3 + wF ^ 2) / cF ^ 2]

private noncomputable def Y0_2 : Fin 2 → F2 :=
  ![cF / 2, (-3 * wF ^ 2 + 4 * wF) / cF]

private noncomputable def Ypoly : Fin 3 → Polynomial F2 :=
  ![Polynomial.C (cF / 2),
    Polynomial.C ((-3 * wF ^ 2 + 4 * wF) / cF) + Polynomial.C 2 * Polynomial.X,
    Polynomial.C ((-wF ^ 3 + wF ^ 2) / cF ^ 2) + Polynomial.C (wF / cF) * Polynomial.X]

private lemma Ypoly_eval_zero (i : Fin 3) : (Ypoly i).eval 0 = Y0 i := by
  fin_cases i <;> simp [Ypoly, Y0]

private abbrev K2 := FractionRing (Polynomial F2)

private noncomputable def TK : K2 := algebraMap (Polynomial F2) K2 Polynomial.X

private lemma TK_ne_zero : TK ≠ 0 := by
  intro h
  have hx : (Polynomial.X : Polynomial F2) = 0 :=
    IsFractionRing.injective (Polynomial F2) K2 (by rw [map_zero]; exact h)
  exact Polynomial.X_ne_zero hx

private noncomputable def gammaK : Fin 3 → K2 :=
  ![TK⁻¹,
    algebraMap (Polynomial F2) K2 (Polynomial.C (wF / cF) - Polynomial.X),
    algebraMap (Polynomial F2) K2
      (Polynomial.C (-3 * wF / cF) * Polynomial.X + Polynomial.C 5 * Polynomial.X ^ 2 -
        Polynomial.C cF * Polynomial.X ^ 3)]

private lemma aeval_gammaK_alpogeG (i : Fin 3) :
    aeval gammaK (alpogeG i) = algebraMap (Polynomial F2) K2 (Ypoly i) := by
  let ι : Polynomial F2 →+* K2 := algebraMap (Polynomial F2) K2
  let j : F2 →+* K2 := ι.comp Polynomial.C
  set cc : K2 := j cF
  set cw : K2 := j wF
  set T : K2 := TK
  have hc : cc ≠ 0 := by
    intro h
    have h1 : Polynomial.C cF = (0 : Polynomial F2) :=
      IsFractionRing.injective (Polynomial F2) K2 (by rw [map_zero]; exact h)
    exact cF_ne_zero (Polynomial.C_eq_zero.mp h1)
  have hT : T ≠ 0 := TK_ne_zero
  have hX : ι Polynomial.X = T := rfl
  have h32 : algebraMap ℂ K2 ((3 : ℂ) / 2) = (3 : K2) / 2 := by
    rw [map_div₀, map_ofNat, map_ofNat]
  have h12 : algebraMap ℂ K2 ((1 : ℂ) / 2) = (1 : K2) / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  have hg0 : gammaK 0 = T⁻¹ := rfl
  have hg1 : gammaK 1 = cw / cc - T := by
    change ι (Polynomial.C (wF / cF) - Polynomial.X) = cw / cc - T
    rw [map_sub, hX]
    change j (wF / cF) - T = cw / cc - T
    rw [map_div₀]
  have hg2 : gammaK 2 = -(3 * cw) / cc * T + 5 * T ^ 2 - cc * T ^ 3 := by
    change ι (Polynomial.C (-3 * wF / cF) * Polynomial.X + Polynomial.C 5 * Polynomial.X ^ 2 -
        Polynomial.C cF * Polynomial.X ^ 3) = _
    simp only [map_sub, map_add, map_mul, map_pow, hX]
    change j (-3 * wF / cF) * T + j 5 * T ^ 2 - j cF * T ^ 3 = _
    simp only [map_div₀, map_mul, map_neg, map_ofNat, cc, cw]
    ring
  have hy0 : ι (Ypoly 0) = cc / 2 := by
    change j (cF / 2) = cc / 2
    simp only [map_div₀, map_ofNat, cc]
  have hy1 : ι (Ypoly 1) = (-(3 * cw ^ 2) + 4 * cw) / cc + 2 * T := by
    change ι (Polynomial.C ((-3 * wF ^ 2 + 4 * wF) / cF) + Polynomial.C 2 * Polynomial.X) = _
    simp only [map_add, map_mul, hX]
    change j ((-3 * wF ^ 2 + 4 * wF) / cF) + j 2 * T = _
    simp only [map_div₀, map_add, map_mul, map_neg, map_pow, map_ofNat, cc, cw]
    ring
  have hy2 : ι (Ypoly 2) = (-cw ^ 3 + cw ^ 2) / cc ^ 2 + cw / cc * T := by
    change ι (Polynomial.C ((-wF ^ 3 + wF ^ 2) / cF ^ 2) + Polynomial.C (wF / cF) * Polynomial.X) = _
    simp only [map_add, map_mul, hX]
    change j ((-wF ^ 3 + wF ^ 2) / cF ^ 2) + j (wF / cF) * T = _
    simp only [map_div₀, map_add, map_neg, map_pow, cc, cw]
  fin_cases i
  · change aeval gammaK (alpogeG 0) = ι (Ypoly 0)
    have ha0 : alpogeG 0 =
        X 0 - C ((3 : ℂ) / 2) * X 0 ^ 2 * X 1 - C ((1 : ℂ) / 2) * X 0 ^ 3 * X 2 := rfl
    rw [ha0, hy0]
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, h32, h12, hg0, hg1, hg2]
    field_simp [hT, hc]
    ring
  · change aeval gammaK (alpogeG 1) = ι (Ypoly 1)
    have ha1 : alpogeG 1 =
        X 1 + C 3 * X 0 * (1 + X 0 * X 1) ^ 2 * X 2 + C 3 * X 0 * X 1 ^ 2 * (4 + 3 * X 0 * X 1) :=
      rfl
    rw [ha1, hy1]
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X, hg0, hg1, hg2]
    field_simp [hT, hc]
    ring
  · change aeval gammaK (alpogeG 2) = ι (Ypoly 2)
    rw [alpogeG_two, hy2]
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X, hg0, hg1, hg2]
    field_simp [hT, hc]
    ring

private lemma aeval_gammaK_comp_alpogeG (q : MvPolynomial (Fin 3) ℂ) :
    aeval gammaK (aeval alpogeG q) = algebraMap (Polynomial F2) K2 (aeval Ypoly q) := by
  let f1 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] K2 := (aeval gammaK).comp (aeval alpogeG)
  let f2 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] K2 :=
    (IsScalarTower.toAlgHom ℂ (Polynomial F2) K2).comp (aeval Ypoly)
  have h : f1 = f2 := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [f1, f2] using aeval_gammaK_alpogeG i
  exact AlgHom.congr_fun h q

private lemma eval_zero_aeval_Ypoly (q : MvPolynomial (Fin 3) ℂ) :
    (aeval Ypoly q).eval 0 = aeval Y0 q := by
  let f1 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] F2 :=
    ((Polynomial.aeval (0 : F2)).restrictScalars ℂ).comp (aeval Ypoly)
  let f2 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] F2 := aeval Y0
  have h : f1 = f2 := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa [f1, f2] using Ypoly_eval_zero i
  exact AlgHom.congr_fun h q

private lemma aeval_Y0_alpogeH : aeval Y0 alpogeH = 0 := by
  have hc : cF ≠ 0 := cF_ne_zero
  have hy0 : Y0 0 = cF / 2 := rfl
  have hy1 : Y0 1 = (-3 * wF ^ 2 + 4 * wF) / cF := rfl
  have hy2 : Y0 2 = (-wF ^ 3 + wF ^ 2) / cF ^ 2 := rfl
  simp only [alpogeH, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hy0, hy1, hy2]
  field_simp [hc]
  ring

private lemma aeval_Y0_mv3Symm_C (r : R2) :
    aeval Y0 (mv3EquivPolyZ.symm (Polynomial.C r)) = aeval Y0_2 r := by
  let f1 : R2 →ₐ[ℂ] F2 :=
    (aeval Y0).comp (mv3EquivPolyZ.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℂ R2 (Polynomial R2)))
  let f2 : R2 →ₐ[ℂ] F2 := aeval Y0_2
  have h : f1 = f2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [f1, f2, Polynomial.algebraMap_eq, mv3EquivPolyZ_symm_C_X0, Y0, Y0_2]
    · simp [f1, f2, Polynomial.algebraMap_eq, mv3EquivPolyZ_symm_C_X1, Y0, Y0_2]
  have h' := AlgHom.congr_fun h r
  simpa [f1, f2, Polynomial.algebraMap_eq] using h'

/-- Pseudo-division by `alpogeHPoly` in `R2[Z]`. -/
private lemma pseudodiv_alpogeHPoly (f : Polynomial R2) :
    ∃ (m : ℕ) (U : Polynomial R2) (r₁ r₀ : R2),
      Polynomial.C hA ^ m * f = U * alpogeHPoly + (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hle : n ≤ 1
    · refine ⟨0, 0, f.coeff 1, f.coeff 0, ?_⟩
      simp only [pow_zero, one_mul, zero_mul, zero_add]
      exact poly_eq_linear_of_natDegree_le_one (hn ▸ hle)
    · have hge2 : 2 ≤ n := by omega
      set a : R2 := f.coeff n
      set f' : Polynomial R2 :=
        Polynomial.C hA * f - Polynomial.C a * Polynomial.X ^ (n - 2) * alpogeHPoly
      have hdeg_lt : f'.natDegree < n := by
        have hle' : f'.natDegree ≤ n - 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro i hi
          have hge_n : n ≤ i := by omega
          have h_term :
              Polynomial.C a * Polynomial.X ^ (n - 2) * alpogeHPoly =
                Polynomial.C (a * hA) * Polynomial.X ^ n +
                  Polynomial.C (a * hB) * Polynomial.X ^ (n - 1) +
                  Polynomial.C (a * hC) * Polynomial.X ^ (n - 2) := by
            have hk2 : n - 2 + 2 = n := by omega
            have hk1 : n - 2 + 1 = n - 1 := by omega
            simp only [alpogeHPoly, map_mul]
            calc Polynomial.C a * Polynomial.X ^ (n - 2) *
                  (Polynomial.C hA * Polynomial.X ^ 2 + Polynomial.C hB * Polynomial.X + Polynomial.C hC)
                = Polynomial.C a * Polynomial.C hA * (Polynomial.X ^ (n - 2) * Polynomial.X ^ 2) +
                    Polynomial.C a * Polynomial.C hB * (Polynomial.X ^ (n - 2) * Polynomial.X) +
                    Polynomial.C a * Polynomial.C hC * Polynomial.X ^ (n - 2) := by ring
              _ = Polynomial.C a * Polynomial.C hA * Polynomial.X ^ n +
                    Polynomial.C a * Polynomial.C hB * Polynomial.X ^ (n - 1) +
                    Polynomial.C a * Polynomial.C hC * Polynomial.X ^ (n - 2) := by
                  rw [← pow_add, hk2, ← pow_succ, hk1]
          simp only [f', h_term, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            Polynomial.coeff_add]
          by_cases hin : i = n
          · subst hin
            have hne1 : i ≠ i - 1 := by omega
            have hne2 : i ≠ i - 2 := by omega
            simp [hne1, hne2, a, mul_comm]
          · have hgt : n < i := by omega
            have hne1 : i ≠ n - 1 := by omega
            have hne2 : i ≠ n - 2 := by omega
            have hfi : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hn ▸ hgt)
            simp [hin, hne1, hne2, hfi]
        omega
      obtain ⟨m, U, r₁, r₀, hrec⟩ := ih f'.natDegree hdeg_lt f' rfl
      refine ⟨m + 1, U + Polynomial.C hA ^ m * Polynomial.C a * Polynomial.X ^ (n - 2), r₁, r₀, ?_⟩
      have hsub : Polynomial.C hA * f = f' + Polynomial.C a * Polynomial.X ^ (n - 2) * alpogeHPoly := by
        simp [f']
      calc Polynomial.C hA ^ (m + 1) * f
          = Polynomial.C hA ^ m * (Polynomial.C hA * f) := by ring
        _ = Polynomial.C hA ^ m * f' +
              Polynomial.C hA ^ m * Polynomial.C a * Polynomial.X ^ (n - 2) * alpogeHPoly := by
            rw [hsub]; ring
        _ = (U + Polynomial.C hA ^ m * Polynomial.C a * Polynomial.X ^ (n - 2)) * alpogeHPoly +
              (Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀) := by
            rw [hrec]; ring

/-- Denominator-clearing bridge from `F2 = FractionRing R2` to pointwise evaluation in `ℂ`. -/
private lemma exists_mul_cF_pow_eq (r : R2) :
    ∃ (N : ℕ) (p : R2),
      cF ^ N * aeval Y0_2 r = algebraMap R2 F2 p ∧
      ∀ (c₀ w₀ : ℂ), c₀ ≠ 0 →
        eval ![c₀, w₀] p = c₀ ^ N * eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] r := by
  have hY0 : Y0_2 0 = cF / 2 := rfl
  have hY1 : Y0_2 1 = (-3 * wF ^ 2 + 4 * wF) / cF := rfl
  induction r using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, ?_, ?_⟩
    · simp only [pow_zero, one_mul, aeval_C]
      exact IsScalarTower.algebraMap_apply ℂ R2 F2 a
    · intro c₀ w₀ _
      simp
  | add r₁ r₂ ih₁ ih₂ =>
    obtain ⟨N₁, p₁, h₁, he₁⟩ := ih₁
    obtain ⟨N₂, p₂, h₂, he₂⟩ := ih₂
    refine ⟨N₁ + N₂, X 0 ^ N₂ * p₁ + X 0 ^ N₁ * p₂, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow]
      have hX0 : algebraMap R2 F2 (X 0) = cF := rfl
      rw [hX0, ← h₁, ← h₂]
      ring
    · intro c₀ w₀ hc₀
      simp only [map_add, map_mul, map_pow, eval_X, Matrix.cons_val_zero]
      rw [he₁ c₀ w₀ hc₀, he₂ c₀ w₀ hc₀]
      ring
  | mul_X r₁ i ih₁ =>
    obtain ⟨N₁, p₁, h₁, he₁⟩ := ih₁
    fin_cases i
    · refine ⟨N₁, p₁ * (C ((1 : ℂ) / 2) * X 0), ?_, ?_⟩
      · change cF ^ N₁ * aeval Y0_2 (r₁ * X 0) = algebraMap R2 F2 (p₁ * (C ((1 : ℂ) / 2) * X 0))
        simp only [map_mul, aeval_X, hY0]
        have hX0 : algebraMap R2 F2 (X 0) = cF := rfl
        have hhalf : algebraMap R2 F2 (C ((1 : ℂ) / 2)) = (1 : F2) / 2 := by
          have : algebraMap R2 F2 (C ((1 : ℂ) / 2)) = algebraMap ℂ F2 ((1 : ℂ) / 2) := rfl
          rw [this, map_div₀, map_one, map_ofNat]
        rw [hX0, hhalf, ← mul_assoc, h₁]
        ring
      · intro c₀ w₀ hc₀
        change eval ![c₀, w₀] (p₁ * (C ((1 : ℂ) / 2) * X 0)) =
          c₀ ^ N₁ * eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] (r₁ * X 0)
        simp only [map_mul, eval_C, eval_X, Matrix.cons_val_zero]
        rw [he₁ c₀ w₀ hc₀]
        ring
    · refine ⟨N₁ + 1, p₁ * (-C 3 * X 1 ^ 2 + C 4 * X 1), ?_, ?_⟩
      · change cF ^ (N₁ + 1) * aeval Y0_2 (r₁ * X 1) =
          algebraMap R2 F2 (p₁ * (-C 3 * X 1 ^ 2 + C 4 * X 1))
        simp only [map_mul, map_add, map_neg, map_pow, aeval_X, hY1]
        have hX1 : algebraMap R2 F2 (X 1) = wF := rfl
        have hC3 : algebraMap R2 F2 (C (3 : ℂ)) = (3 : F2) := by
          change algebraMap ℂ F2 (3 : ℂ) = 3; exact map_ofNat _ 3
        have hC4 : algebraMap R2 F2 (C (4 : ℂ)) = (4 : F2) := by
          change algebraMap ℂ F2 (4 : ℂ) = 4; exact map_ofNat _ 4
        rw [hX1, hC3, hC4]
        calc cF ^ (N₁ + 1) * (aeval Y0_2 r₁ * ((-3 * wF ^ 2 + 4 * wF) / cF))
            = (cF ^ N₁ * aeval Y0_2 r₁) * (cF * ((-3 * wF ^ 2 + 4 * wF) / cF)) := by ring
          _ = algebraMap R2 F2 p₁ * (-3 * wF ^ 2 + 4 * wF) := by
              rw [h₁, mul_div_cancel₀ _ cF_ne_zero]
      · intro c₀ w₀ hc₀
        change eval ![c₀, w₀] (p₁ * (-C 3 * X 1 ^ 2 + C 4 * X 1)) =
          c₀ ^ (N₁ + 1) * eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] (r₁ * X 1)
        simp only [map_mul, map_add, map_neg, map_pow, eval_C, eval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [he₁ c₀ w₀ hc₀]
        field_simp [hc₀]
        ring

private lemma mv2_eq_zero_of_eval_eq_zero (p : R2) (h : ∀ x : Fin 2 → ℂ, eval x p = 0) :
    p = 0 := by
  apply MvPolynomial.funext
  intro x
  simp [h x]

private lemma rem_eq_zero_of_Y0_relation (r₁ r₀ : R2)
    (hrel : aeval Y0_2 r₁ * ((-wF ^ 3 + wF ^ 2) / cF ^ 2) + aeval Y0_2 r₀ = 0) :
    r₁ = 0 ∧ r₀ = 0 := by
  obtain ⟨N₁, p₁, hp₁, he₁⟩ := exists_mul_cF_pow_eq r₁
  obtain ⟨N₀, p₀, hp₀, he₀⟩ := exists_mul_cF_pow_eq r₀
  have hR2 : X 0 ^ N₀ * p₁ * (-X 1 ^ 3 + X 1 ^ 2) + X 0 ^ (N₁ + 2) * p₀ = 0 := by
    apply IsFractionRing.injective R2 F2
    simp only [map_zero, map_add, map_mul, map_neg, map_pow]
    have hX0 : algebraMap R2 F2 (X 0) = cF := rfl
    have hX1 : algebraMap R2 F2 (X 1) = wF := rfl
    rw [hX0, hX1, ← hp₁, ← hp₀]
    have hmul := congrArg (fun z => cF ^ (N₁ + N₀ + 2) * z) hrel
    simp only [mul_zero, mul_add] at hmul
    have hrew :
        cF ^ (N₁ + N₀ + 2) * (aeval Y0_2 r₁ * ((-wF ^ 3 + wF ^ 2) / cF ^ 2)) +
          cF ^ (N₁ + N₀ + 2) * aeval Y0_2 r₀ =
        cF ^ N₀ * (cF ^ N₁ * aeval Y0_2 r₁) * (-wF ^ 3 + wF ^ 2) +
          cF ^ (N₁ + 2) * (cF ^ N₀ * aeval Y0_2 r₀) := by
      field_simp [cF_ne_zero]
      ring
    rw [← hrew]
    exact hmul
  have hpt : ∀ (c₀ w₀ : ℂ), c₀ ≠ 0 →
      eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] r₁ * ((-w₀ ^ 3 + w₀ ^ 2) / c₀ ^ 2) +
        eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] r₀ = 0 := by
    intro c₀ w₀ hc₀
    have hev := congrArg (eval ![c₀, w₀]) hR2
    simp only [map_zero, map_add, map_mul, map_neg, map_pow, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hev
    rw [he₁ c₀ w₀ hc₀, he₀ c₀ w₀ hc₀] at hev
    have hc_pow : c₀ ^ (N₁ + N₀ + 2) ≠ 0 := pow_ne_zero _ hc₀
    apply mul_left_cancel₀ hc_pow
    rw [mul_zero]
    have hrew :
        c₀ ^ (N₁ + N₀ + 2) *
          (eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] r₁ * ((-w₀ ^ 3 + w₀ ^ 2) / c₀ ^ 2) +
            eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] r₀) =
        c₀ ^ N₀ * (c₀ ^ N₁ * eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] r₁) *
            (-w₀ ^ 3 + w₀ ^ 2) +
          c₀ ^ (N₁ + 2) * (c₀ ^ N₀ * eval ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] r₀) := by
      field_simp [hc₀]
      ring
    rw [hrew]
    exact hev
  -- For any `(u₀, v₀)` with `u₀ ≠ 0` and `3 * u₀ * v₀ ≠ 2`, both `r₁` and `r₀` vanish at `(u₀, v₀)`.
  have hvanish : ∀ (u₀ v₀ : ℂ), u₀ ≠ 0 → 3 * u₀ * v₀ ≠ 2 →
      eval ![u₀, v₀] r₁ = 0 ∧ eval ![u₀, v₀] r₀ = 0 := by
    intro u₀ v₀ hu₀ huv
    set c₀ : ℂ := 2 * u₀
    have hc₀ : c₀ ≠ 0 := mul_ne_zero (by norm_num) hu₀
    set quad : Polynomial ℂ :=
      Polynomial.C (-3) * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X - Polynomial.C (c₀ * v₀)
    have hq_deg : quad.degree ≠ 0 := by
      have hnat : quad.natDegree = 2 := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro n hn
          simp only [quad, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          have h0 : n ≠ 0 := by omega
          have h1 : n ≠ 1 := by omega
          have h2 : n ≠ 2 := by omega
          simp [h0, h1, h2]
        · apply Polynomial.le_natDegree_of_ne_zero
          simp only [quad, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          norm_num
      have hq_ne : quad ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hnat; omega
      rw [Polynomial.degree_eq_natDegree hq_ne, hnat]
      exact by norm_num
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root quad hq_deg
    have hw_eq : -3 * w₀ ^ 2 + 4 * w₀ = c₀ * v₀ := by
      have h0 := hw₀.eq_zero
      simp only [quad, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h0
      linear_combination h0
    set w₁ : ℂ := (4 : ℂ) / 3 - w₀
    have hw₁_eq : -3 * w₁ ^ 2 + 4 * w₁ = c₀ * v₀ := by
      rw [← hw_eq]
      simp only [w₁]
      ring
    have hvec₀ : ![c₀ / 2, (-3 * w₀ ^ 2 + 4 * w₀) / c₀] = ![u₀, v₀] := by
      ext i; fin_cases i
      · change c₀ / 2 = u₀
        simp [c₀]
      · change (-3 * w₀ ^ 2 + 4 * w₀) / c₀ = v₀
        rw [hw_eq, mul_div_cancel_left₀ _ hc₀]
    have hvec₁ : ![c₀ / 2, (-3 * w₁ ^ 2 + 4 * w₁) / c₀] = ![u₀, v₀] := by
      ext i; fin_cases i
      · change c₀ / 2 = u₀
        simp [c₀]
      · change (-3 * w₁ ^ 2 + 4 * w₁) / c₀ = v₀
        rw [hw₁_eq, mul_div_cancel_left₀ _ hc₀]
    have heq₀ := hpt c₀ w₀ hc₀
    have heq₁ := hpt c₀ w₁ hc₀
    rw [hvec₀] at heq₀
    rw [hvec₁] at heq₁
    have hdiff : eval ![u₀, v₀] r₁ * (-2 * (w₀ - 2 / 3) ^ 3 / c₀ ^ 2) = 0 := by
      have hsub := congrArg₂ (· - ·) heq₀ heq₁
      simp only [sub_self] at hsub
      have halg :
          (eval ![u₀, v₀] r₁ * ((-w₀ ^ 3 + w₀ ^ 2) / c₀ ^ 2) + eval ![u₀, v₀] r₀) -
            (eval ![u₀, v₀] r₁ * ((-w₁ ^ 3 + w₁ ^ 2) / c₀ ^ 2) + eval ![u₀, v₀] r₀) =
          eval ![u₀, v₀] r₁ * (-2 * (w₀ - 2 / 3) ^ 3 / c₀ ^ 2) := by
        simp only [w₁]
        field_simp [hc₀]
        ring
      rw [← halg]
      exact hsub
    have hw_ne : w₀ ≠ 2 / 3 := by
      intro hw_eq23
      rw [hw_eq23] at hw_eq
      apply huv
      have : 2 * u₀ * v₀ = 4 / 3 := by
        dsimp only [c₀] at hw_eq
        linear_combination -hw_eq
      linear_combination (3 / 2 : ℂ) * this
    have hfac_ne : -2 * (w₀ - 2 / 3) ^ 3 / c₀ ^ 2 ≠ 0 := by
      apply div_ne_zero
      · apply mul_ne_zero (by norm_num)
        exact pow_ne_zero 3 (sub_ne_zero.mpr hw_ne)
      · exact pow_ne_zero 2 hc₀
    have hr₁_zero : eval ![u₀, v₀] r₁ = 0 := (mul_eq_zero.mp hdiff).resolve_right hfac_ne
    have hr₀_zero : eval ![u₀, v₀] r₀ = 0 := by
      rw [hr₁_zero, zero_mul, zero_add] at heq₀
      exact heq₀
    exact ⟨hr₁_zero, hr₀_zero⟩
  set factor : R2 := X 0 * (C 3 * X 0 * X 1 - C 2)
  have hfac_ne : factor ≠ 0 := by
    intro h
    have := congrArg (eval ![1, 0]) h
    simp [factor] at this
  have hprod₁ : factor * r₁ = 0 := by
    apply mv2_eq_zero_of_eval_eq_zero
    intro x
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]
    by_cases hu : x 0 = 0
    · simp [factor, hu]
    · by_cases huv : 3 * x 0 * x 1 = 2
      · simp [factor, huv]
      · simp [(hvanish (x 0) (x 1) hu huv).1]
  have hprod₀ : factor * r₀ = 0 := by
    apply mv2_eq_zero_of_eval_eq_zero
    intro x
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]
    by_cases hu : x 0 = 0
    · simp [factor, hu]
    · by_cases huv : 3 * x 0 * x 1 = 2
      · simp [factor, huv]
      · simp [(hvanish (x 0) (x 1) hu huv).2]
  exact ⟨(mul_eq_zero.mp hprod₁).resolve_left hfac_ne,
         (mul_eq_zero.mp hprod₀).resolve_left hfac_ne⟩

private lemma prime_X0_mv3 : Prime (X 0 : MvPolynomial (Fin 3) ℂ) := by
  rw [← MulEquiv.prime_iff (finSuccEquiv ℂ 2), finSuccEquiv_X_zero]
  exact Polynomial.prime_X

private lemma alpogeH_dvd_of_X0_pow_mul {Q : MvPolynomial (Fin 3) ℂ} :
    ∀ k : ℕ, alpogeH ∣ X 0 ^ k * Q → alpogeH ∣ Q := by
  intro k
  induction k with
  | zero =>
    intro h
    simpa using h
  | succ k ih =>
    rintro ⟨U, hU⟩
    have hX0_dvd : X 0 ∣ alpogeH * U := ⟨X 0 ^ k * Q, by rw [← hU]; ring⟩
    have hnot : ¬ (X 0 : MvPolynomial (Fin 3) ℂ) ∣ alpogeH := by
      rintro ⟨V, hV⟩
      have hev := congrArg (eval ![0, 0, 1]) hV
      simp [alpogeH] at hev
    have hX0_dvd_U : X 0 ∣ U := (prime_X0_mv3.dvd_or_dvd hX0_dvd).resolve_left hnot
    rcases hX0_dvd_U with ⟨U', rfl⟩
    have hX0_ne : (X 0 : MvPolynomial (Fin 3) ℂ) ≠ 0 := prime_X0_mv3.ne_zero
    have hcancel : X 0 ^ k * Q = alpogeH * U' := by
      apply mul_left_cancel₀ hX0_ne
      calc X 0 * (X 0 ^ k * Q) = X 0 ^ (k + 1) * Q := by ring
        _ = alpogeH * (X 0 * U') := hU
        _ = X 0 * (alpogeH * U') := by ring
    exact ih ⟨U', hcancel⟩

private lemma alpogeH_dvd_of_aeval_Y0_eq_zero (Q : MvPolynomial (Fin 3) ℂ)
    (hQ : aeval Y0 Q = 0) : alpogeH ∣ Q := by
  obtain ⟨m, U, r₁, r₀, hdiv⟩ := pseudodiv_alpogeHPoly (mv3EquivPolyZ Q)
  have hdiv3 := congrArg mv3EquivPolyZ.symm hdiv
  have hA3 : mv3EquivPolyZ.symm (Polynomial.C hA) = C 108 * X 0 ^ 2 := by
    have : mv3EquivPolyZ (C 108 * X 0 ^ 2) = Polynomial.C hA := by
      simp [hA, mv3EquivPolyZ_C, mv3EquivPolyZ_X0]
    rw [← this, AlgEquiv.symm_apply_apply]
  have hH3 : mv3EquivPolyZ.symm alpogeHPoly = alpogeH := by
    rw [← mv3EquivPolyZ_alpogeH, AlgEquiv.symm_apply_apply]
  simp only [map_mul, map_pow, map_add, AlgEquiv.symm_apply_apply, hA3, hH3,
    mv3EquivPolyZ_symm_X] at hdiv3
  have hev := congrArg (aeval Y0) hdiv3
  have hy2 : Y0 2 = (-wF ^ 3 + wF ^ 2) / cF ^ 2 := rfl
  simp only [map_mul, map_pow, map_add, hQ, mul_zero, aeval_Y0_alpogeH, zero_add,
    aeval_Y0_mv3Symm_C, aeval_X, hy2] at hev
  obtain ⟨hr₁, hr₀⟩ := rem_eq_zero_of_Y0_relation r₁ r₀ hev.symm
  simp only [hr₁, hr₀, map_zero, zero_mul, add_zero] at hdiv3
  have hC108_ne : (108 : ℂ) ≠ 0 := by norm_num
  have hmul : X 0 ^ (2 * m) * Q =
      alpogeH * (C ((108 : ℂ)⁻¹ ^ m) * mv3EquivPolyZ.symm U) := by
    have hinv : C ((108 : ℂ)⁻¹ ^ m) * (C (108 : ℂ) ^ m) = (1 : MvPolynomial (Fin 3) ℂ) := by
      rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hC108_ne, one_pow, map_one]
    calc X 0 ^ (2 * m) * Q
        = (C ((108 : ℂ)⁻¹ ^ m) * C (108 : ℂ) ^ m) * (X 0 ^ (2 * m) * Q) := by rw [hinv, one_mul]
      _ = C ((108 : ℂ)⁻¹ ^ m) * ((C 108 * X 0 ^ 2) ^ m * Q) := by ring
      _ = C ((108 : ℂ)⁻¹ ^ m) * (mv3EquivPolyZ.symm U * alpogeH) := by rw [hdiv3]
      _ = alpogeH * (C ((108 : ℂ)⁻¹ ^ m) * mv3EquivPolyZ.symm U) := by ring
  exact alpogeH_dvd_of_X0_pow_mul (2 * m) ⟨_, hmul⟩

theorem alpogeG_not_finite : ¬ IsFiniteOverDivisor alpogeG alpogeH := by
  intro hfin
  obtain ⟨P, hndvd, heval⟩ := hfin 0
  set d := P.natDegree
  have hsum :
      ∑ j ∈ Finset.range (d + 1), aeval alpogeG (P.coeff j) * (X 0 : MvPolynomial (Fin 3) ℂ) ^ j = 0 := by
    rw [Polynomial.eval_map] at heval
    rw [Polynomial.eval₂_eq_sum_range] at heval
    simpa [d] using heval
  have hK :
      ∑ j ∈ Finset.range (d + 1),
        algebraMap (Polynomial F2) K2 (aeval Ypoly (P.coeff j)) * (TK⁻¹) ^ j = 0 := by
    have h1 := congrArg (aeval gammaK) hsum
    have hg0 : gammaK 0 = TK⁻¹ := rfl
    simp only [map_sum, map_zero, map_mul, map_pow, aeval_gammaK_comp_alpogeG,
      aeval_X, hg0] at h1
    exact h1
  have hpoly :
      ∑ j ∈ Finset.range (d + 1),
        aeval Ypoly (P.coeff j) * (Polynomial.X : Polynomial F2) ^ (d - j) = 0 := by
    apply IsFractionRing.injective (Polynomial F2) K2
    rw [map_zero, map_sum]
    have hmul := congrArg (fun z => z * TK ^ d) hK
    rw [zero_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [map_mul, map_pow]
    have hTK : algebraMap (Polynomial F2) K2 Polynomial.X = TK := rfl
    rw [hTK, mul_assoc]
    congr 1
    have hsplit : TK ^ d = TK ^ j * TK ^ (d - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjle]
    rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ TK_ne_zero, one_pow, one_mul]
  have hev0 := congrArg (Polynomial.eval (0 : F2)) hpoly
  rw [Polynomial.eval_zero, Polynomial.eval_finsetSum] at hev0
  rw [Finset.sum_range_succ] at hev0
  have hprev :
      ∑ j ∈ Finset.range d,
        Polynomial.eval (0 : F2) (aeval Ypoly (P.coeff j) * Polynomial.X ^ (d - j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < d := Finset.mem_range.mp hj
    have hpos : d - j ≠ 0 := by omega
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hpos]
  rw [hprev, zero_add] at hev0
  simp only [Nat.sub_self, pow_zero, mul_one, eval_zero_aeval_Ypoly] at hev0
  have hlead : aeval Y0 P.leadingCoeff = 0 := hev0
  exact hndvd (alpogeH_dvd_of_aeval_Y0_eq_zero P.leadingCoeff hlead)

theorem alpogeG_badKeller : BadKeller 3 alpogeG alpogeH :=
  ⟨alpogeG_isKeller, alpogeH_irreducible, alpogeG_not_finite⟩

/-! ### Shift evaluations at `(0, 0, 1)` -/

theorem alpogeG_eval_shift : ∀ i, eval ![0, 0, 1] (alpogeG i) = ![0, 0, 1] i := by
  intro i
  fin_cases i <;> simp [alpogeG]

theorem alpogeH_eval_shift : eval ![0, 0, 1] alpogeH = 16 := by
  simp [alpogeH]

theorem alpogeG_jac_shift :
    ∀ i j, eval ![0, 0, 1] (pderiv j (alpogeG i)) =
      (Matrix.of ![![(1 : ℂ), 0, 0], ![3, 1, 0], ![0, 0, 1]]) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pderiv_alpogeG_00, pderiv_alpogeG_01, pderiv_alpogeG_02,
      pderiv_alpogeG_10, pderiv_alpogeG_11, pderiv_alpogeG_12,
      pderiv_alpogeG_20, pderiv_alpogeG_21, pderiv_alpogeG_22]


end Part2

namespace Part3

structure Part1Ops where
  isKeller_comp : ∀ {n : ℕ} {F G : PolyMap n}, IsKeller F → IsKeller G → IsKeller (compMap F G)
  badKeller_left_right : ∀ {n : ℕ} {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ}
      (α β : UnimodularAuto n), BadKeller n F g →
      BadKeller n (compMap α.toFun (compMap F β.toFun)) (aeval α.invFun g)
  badKeller_stabilize : ∀ {n : ℕ} (m : ℕ) {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ},
      BadKeller n F g → BadKeller (n + m) (stabilizeMap m F) (embedPoly n m g)
  blockLowerAuto : ∀ (n m : ℕ), (Fin m → MvPolynomial (Fin n) ℂ) → UnimodularAuto (n + m)
  blockLowerAuto_toFun : ∀ n m H i, (blockLowerAuto n m H).toFun i =
      Fin.addCases (fun a => X (Fin.castAdd m a))
        (fun b => X (Fin.natAdd n b) + embedPoly n m (H b)) i
  blockLowerAuto_invFun : ∀ n m H i, (blockLowerAuto n m H).invFun i =
      Fin.addCases (fun a => X (Fin.castAdd m a))
        (fun b => X (Fin.natAdd n b) - embedPoly n m (H b)) i
  blockUpperAuto : ∀ (n m : ℕ), (Fin n → MvPolynomial (Fin m) ℂ) → UnimodularAuto (n + m)
  blockUpperAuto_toFun : ∀ n m H i, (blockUpperAuto n m H).toFun i =
      Fin.addCases (fun a => X (Fin.castAdd m a) + rename (Fin.natAdd n) (H a))
        (fun b => X (Fin.natAdd n b)) i
  blockUpperAuto_invFun : ∀ n m H i, (blockUpperAuto n m H).invFun i =
      Fin.addCases (fun a => X (Fin.castAdd m a) - rename (Fin.natAdd n) (H a))
        (fun b => X (Fin.natAdd n b)) i
  hasIdLinearPart_comp : ∀ {n : ℕ} {F G : PolyMap n},
      HasIdLinearPart F → HasIdLinearPart G → HasIdLinearPart (compMap F G)
  hasIdLinearPart_stabilize : ∀ {n : ℕ} (m : ℕ) {F : PolyMap n},
      HasIdLinearPart F → HasIdLinearPart (stabilizeMap m F)

/-! Section 1: Monomial degree, rename, derivative, and linear-part helpers -/

private abbrev mdeg {n : ℕ} (m : Fin n →₀ ℕ) : ℕ := m.sum (fun _ e => e)

private lemma mdeg_zero {n : ℕ} : mdeg (0 : Fin n →₀ ℕ) = 0 := by
  simp [mdeg]

private lemma mdeg_add {n : ℕ} (p q : Fin n →₀ ℕ) : mdeg (p + q) = mdeg p + mdeg q := by
  unfold mdeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma mdeg_single {n : ℕ} (j : Fin n) (e : ℕ) : mdeg (Finsupp.single j e) = e := by
  simp [mdeg]

private lemma mdeg_mapDomain {n k : ℕ} (f : Fin n → Fin k) (m : Fin n →₀ ℕ) :
    mdeg (Finsupp.mapDomain f m) = mdeg m := by
  unfold mdeg
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private lemma eq_zero_of_mdeg_eq_zero {n : ℕ} {m : Fin n →₀ ℕ} (hm : mdeg m = 0) : m = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hle : m j ≤ mdeg m :=
    Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma exists_single_of_mdeg_eq_one {n : ℕ} {m : Fin n →₀ ℕ} (hm : mdeg m = 1) :
    ∃ j : Fin n, m = Finsupp.single j 1 := by
  have hne : m ≠ 0 := by
    intro h0
    rw [h0, mdeg_zero] at hm
    omega
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hpos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  have hle : m j ≤ 1 := by
    rw [← hm]
    exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hj
  have hmj : m j = 1 := by omega
  refine ⟨j, ?_⟩
  ext i
  by_cases hij : i = j
  · subst hij
    simp [hmj]
  · rw [Finsupp.single_eq_of_ne hij]
    by_contra hmi
    have hi : i ∈ m.support := Finsupp.mem_support_iff.mpr hmi
    have hsum : m i + m j ≤ mdeg m := by
      have hpair : ({i, j} : Finset (Fin n)) ⊆ m.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc m i + m j = ∑ x ∈ ({i, j} : Finset (Fin n)), m x := by
            rw [Finset.sum_pair hij]
        _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum_of_subset hpair
    omega

private lemma monomial_split {n : ℕ} (m : Fin n →₀ ℕ) (k : ℕ) (hk : k ≤ mdeg m) :
    ∃ p q : Fin n →₀ ℕ, m = p + q ∧ mdeg p = k := by
  induction k with
  | zero => exact ⟨0, m, by simp, mdeg_zero⟩
  | succ k ih =>
    obtain ⟨p, q, hmq, hp⟩ := ih (Nat.le_of_succ_le hk)
    have hq_pos : 1 ≤ mdeg q := by
      have h1 : mdeg m = mdeg p + mdeg q := by rw [hmq, mdeg_add]
      omega
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, mdeg_zero] at hq_pos
      omega
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hq_ne
    have hqj : 1 ≤ q j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    refine ⟨p + Finsupp.single j 1, q - Finsupp.single j 1, ?_, ?_⟩
    · ext i
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, hmq]
      by_cases hij : i = j
      · subst hij
        simp only [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hij]
        omega
    · rw [mdeg_add, hp, mdeg_single]

private lemma totalDegree_le_iff_mdeg {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {d : ℕ} :
    p.totalDegree ≤ d ↔ ∀ m ∈ p.support, mdeg m ≤ d := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]

private lemma coeff_eq_zero_of_totalDegree_lt {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    {m : Fin n →₀ ℕ} {d : ℕ} (hp : p.totalDegree < d) (hm : mdeg m = d) :
    coeff m p = 0 := by
  by_contra hne
  have hmem : m ∈ p.support := mem_support_iff.mpr hne
  have hle : mdeg m ≤ p.totalDegree := totalDegree_le_iff_mdeg.mp le_rfl m hmem
  omega

private lemma support_rename_of_injective {n k : ℕ} {f : Fin n → Fin k}
    (hf : Function.Injective f) (p : MvPolynomial (Fin n) ℂ) :
    (rename f p).support = p.support.image (Finsupp.mapDomain f) := by
  ext s
  simp only [mem_support_iff, Finset.mem_image]
  constructor
  · intro hs
    rw [p.as_sum, map_sum] at hs
    simp only [rename_monomial, coeff_sum] at hs
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [coeff_monomial] at hne
    split_ifs at hne with hms
    · exact ⟨m, mem_support_iff.mp hm, hms⟩
    · exact (hne rfl).elim
  · rintro ⟨m, hm, rfl⟩
    rw [coeff_rename_mapDomain f hf]
    exact hm

private lemma totalDegree_rename_of_injective {n k : ℕ} {f : Fin n → Fin k}
    (hf : Function.Injective f) (p : MvPolynomial (Fin n) ℂ) :
    (rename f p).totalDegree = p.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_rename_of_injective hf, Finset.sup_image]
  congr 1
  ext m
  exact mdeg_mapDomain f m

private lemma card_filter_rename {n k : ℕ} {f : Fin n → Fin k}
    (hf : Function.Injective f) (p : MvPolynomial (Fin n) ℂ) (d : ℕ) :
    ((rename f p).support.filter (fun m => mdeg m = d)).card =
      (p.support.filter (fun m => mdeg m = d)).card := by
  have heq : (rename f p).support.filter (fun m => mdeg m = d) =
      (p.support.filter (fun m => mdeg m = d)).image (Finsupp.mapDomain f) := by
    ext s
    simp only [Finset.mem_filter, support_rename_of_injective hf, Finset.mem_image]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, hdeg⟩
      exact ⟨m, ⟨hm, by rwa [mdeg_mapDomain] at hdeg⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hdeg⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, by rwa [mdeg_mapDomain]⟩
  rw [heq, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective hf)]

private lemma filter_sub_of_totalDegree_lt {n : ℕ} {A B : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hB : B.totalDegree < d) :
    (A - B).support.filter (fun m => mdeg m = d) =
      A.support.filter (fun m => mdeg m = d) := by
  ext m
  simp only [Finset.mem_filter, mem_support_iff, coeff_sub]
  constructor
  · rintro ⟨hne, hm⟩
    rw [coeff_eq_zero_of_totalDegree_lt hB hm, sub_zero] at hne
    exact ⟨hne, hm⟩
  · rintro ⟨hne, hm⟩
    rw [coeff_eq_zero_of_totalDegree_lt hB hm, sub_zero]
    exact ⟨hne, hm⟩

private lemma card_filter_eq_zero_of_totalDegree_lt {n : ℕ} {A : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hA : A.totalDegree < d) :
    (A.support.filter (fun m => mdeg m = d)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm hdeg
  have hle : mdeg m ≤ A.totalDegree := totalDegree_le_iff_mdeg.mp le_rfl m hm
  omega

private lemma aeval_X_comp_eq_rename {n k : ℕ} (f : Fin n → Fin k)
    (p : MvPolynomial (Fin n) ℂ) :
    aeval (fun i => (X (f i) : MvPolynomial (Fin k) ℂ)) p = rename f p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul_X p a ih => simp only [map_mul, aeval_X, rename_X, ih]

private lemma eval_aeval_eq {n k : ℕ} (x : Fin k → ℂ) (F : Fin n → MvPolynomial (Fin k) ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    eval x (aeval F p) = eval (fun i => eval x (F i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul_X p a ih => simp only [map_mul, aeval_X, eval_X, ih]

private lemma pderiv_rename_apply {n k : ℕ} {f : Fin n → Fin k} (hf : Function.Injective f)
    (a : Fin n) (q : MvPolynomial (Fin n) ℂ) :
    pderiv (f a) (rename f q) = rename f (pderiv a q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p b ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, ih]
    by_cases h : b = a
    · subst h; simp
    · have hne : f b ≠ f a := fun heq => h (hf heq)
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

private lemma pderiv_rename_not_mem_range {n k : ℕ} {f : Fin n → Fin k}
    (j : Fin k) (hj : ∀ a : Fin n, f a ≠ j) (q : MvPolynomial (Fin n) ℂ) :
    pderiv j (rename f q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p a ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, ih]
    rw [Pi.single_eq_of_ne (hj a)]
    simp

private lemma eval_zero_eq_coeff_zero {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    eval (0 : Fin n → ℂ) p = coeff 0 p := by
  rw [eval_zero, constantCoeff_eq]

private lemma eval_zero_pderiv_eq_coeff_single {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    eval (0 : Fin n → ℂ) (pderiv j p) = coeff (Finsupp.single j 1) p := by
  rw [eval_zero_eq_coeff_zero, coeff_pderiv]
  simp

private lemma isHomogeneous_monomial_of_mdeg {n : ℕ} (m : Fin n →₀ ℕ) (c : ℂ) {d : ℕ}
    (hm : mdeg m = d) : (monomial m c : MvPolynomial (Fin n) ℂ).IsHomogeneous d := by
  intro s hs
  rw [coeff_monomial] at hs
  split_ifs at hs with hms
  · subst hms
    rw [Finsupp.weight_apply]
    simpa [mdeg] using hm
  · exact (hs rfl).elim

private lemma eval_zero_of_isHomogeneous_ge_one {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {k : ℕ}
    (hp : p.IsHomogeneous k) (hk : 1 ≤ k) : eval (0 : Fin n → ℂ) p = 0 := by
  rw [eval_zero_eq_coeff_zero]
  by_contra hne
  have h := hp hne
  rw [Finsupp.weight_apply, Finsupp.sum_zero_index] at h
  omega

private lemma eval_zero_pderiv_of_isHomogeneous_ge_two {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {k : ℕ}
    (hp : p.IsHomogeneous k) (hk : 2 ≤ k) (j : Fin n) :
    eval (0 : Fin n → ℂ) (pderiv j p) = 0 := by
  rw [eval_zero_pderiv_eq_coeff_single]
  by_contra hne
  have h := hp hne
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] at h
  simp at h
  omega

private lemma hasIdLinearPart_blockLowerAuto (ops : Part1Ops) {n m : ℕ}
    (H : Fin m → MvPolynomial (Fin n) ℂ)
    (h0 : ∀ b, eval (0 : Fin n → ℂ) (H b) = 0)
    (h1 : ∀ b j, eval (0 : Fin n → ℂ) (pderiv j (H b)) = 0) :
    HasIdLinearPart (ops.blockLowerAuto n m H).toFun := by
  constructor
  · intro i
    rw [ops.blockLowerAuto_toFun]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp
    · simp only [Fin.addCases_right, map_add, eval_X, Pi.zero_apply, zero_add]
      rw [embedPoly, eval_rename]
      exact h0 b
  · intro i j
    rw [ops.blockLowerAuto_toFun]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.addCases_left, pderiv_X]
      by_cases hij : Fin.castAdd m a = j
      · subst hij; simp
      · simp [hij]
    · simp only [Fin.addCases_right, map_add, pderiv_X]
      have hH : eval (0 : Fin (n + m) → ℂ) (pderiv j (embedPoly n m (H b))) = 0 := by
        refine Fin.addCases (fun c => ?_) (fun d => ?_) j
        · rw [embedPoly, pderiv_rename_apply (Fin.castAdd_injective n m), eval_rename]
          exact h1 b c
        · rw [embedPoly, pderiv_rename_not_mem_range]
          · simp
          · intro c hc
            have hval : (Fin.castAdd m c).val = (Fin.natAdd n d).val := congrArg Fin.val hc
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            omega
      rw [hH, add_zero]
      by_cases hij : Fin.natAdd n b = j
      · subst hij; simp
      · simp [hij]

private lemma hasIdLinearPart_blockUpperAuto (ops : Part1Ops) {n m : ℕ}
    (H : Fin n → MvPolynomial (Fin m) ℂ)
    (h0 : ∀ a, eval (0 : Fin m → ℂ) (H a) = 0)
    (h1 : ∀ a b, eval (0 : Fin m → ℂ) (pderiv b (H a)) = 0) :
    HasIdLinearPart (ops.blockUpperAuto n m H).toFun := by
  constructor
  · intro i
    rw [ops.blockUpperAuto_toFun]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.addCases_left, map_add, eval_X, Pi.zero_apply, zero_add]
      rw [eval_rename]
      exact h0 a
    · simp
  · intro i j
    rw [ops.blockUpperAuto_toFun]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [Fin.addCases_left, map_add, pderiv_X]
      have hH : eval (0 : Fin (n + m) → ℂ) (pderiv j (rename (Fin.natAdd n) (H a))) = 0 := by
        refine Fin.addCases (fun c => ?_) (fun d => ?_) j
        · rw [pderiv_rename_not_mem_range]
          · simp
          · intro d hd
            have hval : (Fin.natAdd n d).val = (Fin.castAdd m c).val := congrArg Fin.val hd
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
        · rw [pderiv_rename_apply (Fin.natAdd_injective m n), eval_rename]
          exact h1 a d
      rw [hH, add_zero]
      by_cases hij : Fin.castAdd m a = j
      · subst hij; simp
      · simp [hij]
    · simp only [Fin.addCases_right, pderiv_X]
      by_cases hij : Fin.natAdd n b = j
      · subst hij; simp
      · simp [hij]

/-! Section 2: BCW Degree Reduction to Degree ≤ 3 -/

private noncomputable def maxDeg {n : ℕ} (F : PolyMap n) : ℕ :=
  Finset.univ.sup (fun i : Fin n => (F i).totalDegree)

private noncomputable def topMonCount {n : ℕ} (F : PolyMap n) (d : ℕ) : ℕ :=
  ∑ i : Fin n, ((F i).support.filter (fun m => mdeg m = d)).card

private lemma totalDegree_le_maxDeg {n : ℕ} (F : PolyMap n) (i : Fin n) :
    (F i).totalDegree ≤ maxDeg F :=
  Finset.le_sup (f := fun j : Fin n => (F j).totalDegree) (Finset.mem_univ i)

private lemma maxDeg_le_iff {n : ℕ} {F : PolyMap n} {d : ℕ} :
    maxDeg F ≤ d ↔ ∀ i : Fin n, (F i).totalDegree ≤ d := by
  simp [maxDeg]

private lemma totalDegree_monomial_le {n : ℕ} (m : Fin n →₀ ℕ) (c : ℂ) :
    (monomial m c).totalDegree ≤ mdeg m := by
  rw [totalDegree_le_iff_mdeg]
  intro s hs
  rw [mem_support_iff, coeff_monomial] at hs
  split_ifs at hs with hms
  · rw [← hms]
  · exact (hs rfl).elim

private lemma bcw_degree_step (ops : Part1Ops) {n : ℕ} {F : PolyMap n}
    {g : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (h : GoodBadKeller n F g) (hd : 4 ≤ d) (hmax : maxDeg F ≤ d)
    (hcnt : 0 < topMonCount F d) :
    ∃ (n' : ℕ) (F' : PolyMap n') (g' : MvPolynomial (Fin n') ℂ),
      GoodBadKeller n' F' g' ∧ maxDeg F' ≤ d ∧ topMonCount F' d < topMonCount F d := by
  obtain ⟨i₀, -, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hcnt)
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hi₀_ne)
  rw [Finset.mem_filter] at hm₀
  obtain ⟨hm₀_supp, hm₀_deg⟩ := hm₀
  obtain ⟨p, q, hmpq, hp_deg⟩ := monomial_split m₀ 2 (by omega)
  have hq_deg : mdeg q = d - 2 := by
    have h1 : mdeg m₀ = mdeg p + mdeg q := by rw [hmpq, mdeg_add]
    omega
  let c₀ : ℂ := coeff m₀ (F i₀)
  let P : MvPolynomial (Fin n) ℂ := monomial p c₀
  let Q : MvPolynomial (Fin n) ℂ := monomial q 1
  have hPQ : P * Q = monomial m₀ c₀ := by
    change monomial p c₀ * monomial q 1 = monomial m₀ c₀
    rw [monomial_mul, mul_one, ← hmpq]
  have hP_hom : P.IsHomogeneous 2 := isHomogeneous_monomial_of_mdeg p c₀ hp_deg
  have hQ_hom : Q.IsHomogeneous (d - 2) := isHomogeneous_monomial_of_mdeg q 1 hq_deg
  let H₂ : Fin 2 → MvPolynomial (Fin n) ℂ := ![P, Q]
  let σ₂ : UnimodularAuto (n + 2) := ops.blockLowerAuto n 2 H₂
  let H₁ : Fin n → MvPolynomial (Fin 2) ℂ := fun i => if i = i₀ then -(X 0 * X 1) else 0
  let σ₁ : UnimodularAuto (n + 2) := ops.blockUpperAuto n 2 H₁
  let M : PolyMap (n + 2) := compMap (stabilizeMap 2 F) σ₂.toFun
  let F' : PolyMap (n + 2) := compMap σ₁.toFun M
  let g' : MvPolynomial (Fin (n + 2)) ℂ := aeval σ₁.invFun (embedPoly n 2 g)
  have hM_left : ∀ a : Fin n, M (Fin.castAdd 2 a) = embedPoly n 2 (F a) := by
    intro a
    change aeval σ₂.toFun (stabilizeMap 2 F (Fin.castAdd 2 a)) = embedPoly n 2 (F a)
    simp only [stabilizeMap, Fin.addCases_left, embedPoly, aeval_rename]
    have hcomp : σ₂.toFun ∘ Fin.castAdd 2 = fun k => X (Fin.castAdd 2 k) := by
      ext k
      simp only [Function.comp_apply, σ₂, ops.blockLowerAuto_toFun, Fin.addCases_left]
    rw [hcomp]
    exact aeval_X_comp_eq_rename (Fin.castAdd 2) (F a)
  have hM_right : ∀ b : Fin 2, M (Fin.natAdd n b) = X (Fin.natAdd n b) + embedPoly n 2 (H₂ b) := by
    intro b
    change aeval σ₂.toFun (stabilizeMap 2 F (Fin.natAdd n b)) = _
    simp only [stabilizeMap, Fin.addCases_right, aeval_X, σ₂, ops.blockLowerAuto_toFun]
  have hM_r0 : M (Fin.natAdd n 0) = X (Fin.natAdd n 0) + embedPoly n 2 P := hM_right 0
  have hM_r1 : M (Fin.natAdd n 1) = X (Fin.natAdd n 1) + embedPoly n 2 Q := hM_right 1
  let E : MvPolynomial (Fin (n + 2)) ℂ :=
    embedPoly n 2 P * X (Fin.natAdd n 1) + embedPoly n 2 Q * X (Fin.natAdd n 0) +
      X (Fin.natAdd n 0) * X (Fin.natAdd n 1)
  let R : MvPolynomial (Fin n) ℂ := F i₀ - monomial m₀ c₀
  have hF'_left_ne : ∀ a : Fin n, a ≠ i₀ → F' (Fin.castAdd 2 a) = embedPoly n 2 (F a) := by
    intro a ha
    change aeval M (σ₁.toFun (Fin.castAdd 2 a)) = _
    rw [ops.blockUpperAuto_toFun, Fin.addCases_left]
    simp only [H₁, if_neg ha, map_zero, add_zero, aeval_X]
    exact hM_left a
  have hF'_left_eq : F' (Fin.castAdd 2 i₀) = embedPoly n 2 R - E := by
    change aeval M (σ₁.toFun (Fin.castAdd 2 i₀)) = _
    rw [ops.blockUpperAuto_toFun, Fin.addCases_left]
    simp only [H₁, if_pos rfl, map_neg, map_mul, rename_X, map_add, aeval_X]
    rw [hM_left i₀, hM_r0, hM_r1]
    have hR : embedPoly n 2 R = embedPoly n 2 (F i₀) - embedPoly n 2 P * embedPoly n 2 Q := by
      simp only [R, ← hPQ, map_sub, map_mul]
    rw [hR]
    dsimp only [E]
    ring
  have hF'_r0 : F' (Fin.natAdd n 0) = X (Fin.natAdd n 0) + embedPoly n 2 P := by
    change aeval M (σ₁.toFun (Fin.natAdd n 0)) = _
    rw [ops.blockUpperAuto_toFun, Fin.addCases_right, aeval_X]
    exact hM_r0
  have hF'_r1 : F' (Fin.natAdd n 1) = X (Fin.natAdd n 1) + embedPoly n 2 Q := by
    change aeval M (σ₁.toFun (Fin.natAdd n 1)) = _
    rw [ops.blockUpperAuto_toFun, Fin.addCases_right, aeval_X]
    exact hM_r1
  have hP_deg : (embedPoly n 2 P).totalDegree ≤ 2 := by
    rw [embedPoly, totalDegree_rename_of_injective (Fin.castAdd_injective n 2)]
    exact le_trans (totalDegree_monomial_le p c₀) (le_of_eq hp_deg)
  have hQ_deg : (embedPoly n 2 Q).totalDegree ≤ d - 2 := by
    rw [embedPoly, totalDegree_rename_of_injective (Fin.castAdd_injective n 2)]
    exact le_trans (totalDegree_monomial_le q 1) (le_of_eq hq_deg)
  have hE_deg : E.totalDegree < d := by
    have h1 : (embedPoly n 2 P * X (Fin.natAdd n 1)).totalDegree ≤ 3 :=
      le_trans (totalDegree_mul _ _) (by rw [totalDegree_X]; omega)
    have h2 : (embedPoly n 2 Q * X (Fin.natAdd n 0)).totalDegree ≤ d - 1 :=
      le_trans (totalDegree_mul _ _) (by rw [totalDegree_X]; omega)
    have h3 : (X (Fin.natAdd n 0) * X (Fin.natAdd n 1) : MvPolynomial (Fin (n + 2)) ℂ).totalDegree ≤ 2 :=
      le_trans (totalDegree_mul _ _) (by rw [totalDegree_X, totalDegree_X])
    have h12 : (embedPoly n 2 P * X (Fin.natAdd n 1) +
        embedPoly n 2 Q * X (Fin.natAdd n 0)).totalDegree ≤ max 3 (d - 1) :=
      le_trans (totalDegree_add _ _) (max_le_max h1 h2)
    have hE_le : E.totalDegree ≤ max (max 3 (d - 1)) 2 :=
      le_trans (totalDegree_add _ _) (max_le_max h12 h3)
    omega
  have hr0_deg : (F' (Fin.natAdd n 0)).totalDegree < d := by
    rw [hF'_r0]
    have hle := le_trans (totalDegree_add _ _) (max_le_max (le_of_eq (totalDegree_X (Fin.natAdd n 0))) hP_deg)
    omega
  have hr1_deg : (F' (Fin.natAdd n 1)).totalDegree < d := by
    rw [hF'_r1]
    have hle := le_trans (totalDegree_add _ _) (max_le_max (le_of_eq (totalDegree_X (Fin.natAdd n 1))) hQ_deg)
    omega
  have hR_supp : R.support = (F i₀).support.erase m₀ := by
    ext s
    simp only [mem_support_iff, Finset.mem_erase, R, coeff_sub, coeff_monomial]
    by_cases hs : s = m₀
    · subst hs
      simp [c₀]
    · have hne : m₀ ≠ s := Ne.symm hs
      simp [hs, hne]
  have hR_deg : R.totalDegree ≤ d := by
    rw [totalDegree_le_iff_mdeg]
    intro s hs
    rw [hR_supp, Finset.mem_erase] at hs
    have hFi₀ : (F i₀).totalDegree ≤ d := le_trans (totalDegree_le_maxDeg F i₀) hmax
    exact totalDegree_le_iff_mdeg.mp hFi₀ s hs.2
  have hF'_max : maxDeg F' ≤ d := by
    rw [maxDeg_le_iff]
    intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · by_cases ha : a = i₀
      · rw [ha, hF'_left_eq]
        have h1 : (embedPoly n 2 R).totalDegree ≤ d := by
          rw [embedPoly, totalDegree_rename_of_injective (Fin.castAdd_injective n 2)]
          exact hR_deg
        exact le_trans (totalDegree_sub _ _) (max_le h1 (le_of_lt hE_deg))
      · rw [hF'_left_ne a ha, embedPoly, totalDegree_rename_of_injective (Fin.castAdd_injective n 2)]
        exact le_trans (totalDegree_le_maxDeg F a) hmax
    · fin_cases b
      · exact le_of_lt hr0_deg
      · exact le_of_lt hr1_deg
  have hF'_cnt : topMonCount F' d < topMonCount F d := by
    unfold topMonCount
    rw [Fin.sum_univ_add]
    have hright_zero : ∑ b : Fin 2, ((F' (Fin.natAdd n b)).support.filter (fun m => mdeg m = d)).card = 0 := by
      rw [Fin.sum_univ_two]
      rw [card_filter_eq_zero_of_totalDegree_lt hr0_deg, card_filter_eq_zero_of_totalDegree_lt hr1_deg]
    rw [hright_zero, add_zero]
    refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · intro a _
      by_cases ha : a = i₀
      · rw [ha, hF'_left_eq, filter_sub_of_totalDegree_lt hE_deg, embedPoly,
          card_filter_rename (Fin.castAdd_injective n 2), hR_supp]
        have hsub : ((F i₀).support.erase m₀).filter (fun m => mdeg m = d) ⊆
            (F i₀).support.filter (fun m => mdeg m = d) :=
          Finset.filter_subset_filter _ (Finset.erase_subset m₀ _)
        exact Finset.card_le_card hsub
      · rw [hF'_left_ne a ha, embedPoly, card_filter_rename (Fin.castAdd_injective n 2)]
    · rw [hF'_left_eq, filter_sub_of_totalDegree_lt hE_deg, embedPoly,
        card_filter_rename (Fin.castAdd_injective n 2), hR_supp]
      have heq : ((F i₀).support.erase m₀).filter (fun m => mdeg m = d) =
          ((F i₀).support.filter (fun m => mdeg m = d)).erase m₀ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [heq]
      exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hm₀_supp, hm₀_deg⟩)
  have hbad' : BadKeller (n + 2) F' g' :=
    ops.badKeller_left_right σ₁ σ₂ (ops.badKeller_stabilize 2 h.1)
  have hσ₂_id : HasIdLinearPart σ₂.toFun := by
    apply hasIdLinearPart_blockLowerAuto ops H₂
    · intro b
      fin_cases b
      · exact eval_zero_of_isHomogeneous_ge_one hP_hom (by omega)
      · exact eval_zero_of_isHomogeneous_ge_one hQ_hom (by omega)
    · intro b j
      fin_cases b
      · exact eval_zero_pderiv_of_isHomogeneous_ge_two hP_hom (by omega) j
      · exact eval_zero_pderiv_of_isHomogeneous_ge_two hQ_hom (by omega) j
  have hH₁_hom : ∀ a : Fin n, (H₁ a).IsHomogeneous 2 := by
    intro a
    dsimp only [H₁]
    split_ifs
    · exact ((isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2))).neg
    · exact isHomogeneous_zero (Fin 2) ℂ 2
  have hσ₁_id : HasIdLinearPart σ₁.toFun := by
    apply hasIdLinearPart_blockUpperAuto ops H₁
    · intro a
      exact eval_zero_of_isHomogeneous_ge_one (hH₁_hom a) (by omega)
    · intro a b
      exact eval_zero_pderiv_of_isHomogeneous_ge_two (hH₁_hom a) (by omega) b
  have hid' : HasIdLinearPart F' :=
    ops.hasIdLinearPart_comp hσ₁_id
      (ops.hasIdLinearPart_comp (ops.hasIdLinearPart_stabilize 2 h.2.1) hσ₂_id)
  have hg0' : eval (0 : Fin (n + 2) → ℂ) g' ≠ 0 := by
    have hinv0 : ∀ j : Fin (n + 2), eval (0 : Fin (n + 2) → ℂ) (σ₁.invFun j) = 0 := by
      intro j
      rw [ops.blockUpperAuto_invFun]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp only [Fin.addCases_left, map_sub, eval_X, Pi.zero_apply, zero_sub, neg_eq_zero]
        rw [eval_rename]
        exact eval_zero_of_isHomogeneous_ge_one (hH₁_hom a) (by omega)
      · simp
    have hev : eval (0 : Fin (n + 2) → ℂ) g' = eval (0 : Fin n → ℂ) g := by
      dsimp only [g']
      rw [eval_aeval_eq]
      have hfun : (fun j => eval (0 : Fin (n + 2) → ℂ) (σ₁.invFun j)) = 0 := funext hinv0
      rw [hfun, embedPoly, eval_rename]
      rfl
    rw [hev]
    exact h.2.2
  exact ⟨n + 2, F', g', ⟨hbad', hid', hg0'⟩, hF'_max, hF'_cnt⟩

private lemma bcw_degree_drop_one (ops : Part1Ops) (d : ℕ) (hd : 4 ≤ d) :
    ∀ (c : ℕ) {n : ℕ} {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ},
      GoodBadKeller n F g → maxDeg F ≤ d → topMonCount F d ≤ c →
      ∃ (n₁ : ℕ) (F₁ : PolyMap n₁) (g₁ : MvPolynomial (Fin n₁) ℂ),
        GoodBadKeller n₁ F₁ g₁ ∧ maxDeg F₁ < d := by
  intro c
  induction c with
  | zero =>
    intro n F g h hmax hcnt
    refine ⟨n, F, g, h, ?_⟩
    have hzero : topMonCount F d = 0 := Nat.eq_zero_of_le_zero hcnt
    have hlt : maxDeg F ≤ d - 1 := by
      rw [maxDeg_le_iff]
      intro i
      rw [totalDegree_le_iff_mdeg]
      intro m hm
      have hle : mdeg m ≤ d := totalDegree_le_iff_mdeg.mp (le_trans (totalDegree_le_maxDeg F i) hmax) m hm
      have hne : mdeg m ≠ d := by
        intro heq
        have hpos : 0 < ((F i).support.filter (fun s => mdeg s = d)).card :=
          Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, heq⟩⟩
        have hle_sum : ((F i).support.filter (fun s => mdeg s = d)).card ≤ topMonCount F d :=
          Finset.single_le_sum (f := fun j : Fin n => ((F j).support.filter (fun s => mdeg s = d)).card)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      omega
    omega
  | succ c ih =>
    intro n F g h hmax hcnt
    by_cases h0 : topMonCount F d = 0
    · exact ih h hmax (by omega)
    · obtain ⟨n', F', g', h', hmax', hcnt'⟩ :=
        bcw_degree_step ops h hd hmax (Nat.pos_of_ne_zero h0)
      exact ih h' hmax' (by omega)

theorem bcw_degree_reduce (ops : Part1Ops) {n : ℕ} {F : PolyMap n}
    {g : MvPolynomial (Fin n) ℂ} (h : GoodBadKeller n F g) :
    ∃ (n₁ : ℕ) (F₁ : PolyMap n₁) (g₁ : MvPolynomial (Fin n₁) ℂ),
      GoodBadKeller n₁ F₁ g₁ ∧ (∀ i, (F₁ i).totalDegree ≤ 3) := by
  suffices aux : ∀ (d : ℕ) {m : ℕ} {G : PolyMap m} {q : MvPolynomial (Fin m) ℂ},
      GoodBadKeller m G q → maxDeg G ≤ d →
      ∃ (n₁ : ℕ) (F₁ : PolyMap n₁) (g₁ : MvPolynomial (Fin n₁) ℂ),
        GoodBadKeller n₁ F₁ g₁ ∧ maxDeg F₁ ≤ 3 by
    obtain ⟨n₁, F₁, g₁, h₁, hmax₁⟩ := aux (maxDeg F) h le_rfl
    exact ⟨n₁, F₁, g₁, h₁, maxDeg_le_iff.mp hmax₁⟩
  intro d
  induction d with
  | zero =>
    intro m G q hG hmax
    exact ⟨m, G, q, hG, by omega⟩
  | succ k ih =>
    intro m G q hG hmax
    by_cases hk : k + 1 ≤ 3
    · exact ⟨m, G, q, hG, le_trans hmax hk⟩
    · obtain ⟨m', G', q', hG', hmax'⟩ :=
        bcw_degree_drop_one ops (k + 1) (by omega) (topMonCount G (k + 1)) hG hmax le_rfl
      exact ih hG' (Nat.lt_succ_iff.mp hmax')

/-! Section 3: Homogeneous decomposition and scaling helpers -/

private lemma isHomogeneous_pderiv {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {k : ℕ}
    (hp : p.IsHomogeneous (k + 1)) (j : Fin n) : (pderiv j p).IsHomogeneous k := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hne : coeff (m + Finsupp.single j 1) p ≠ 0 := left_ne_zero_of_mul hm
  have h := hp hne
  rw [map_add] at h
  have h1 : Finsupp.weight (1 : Fin n → ℕ) (Finsupp.single j 1) = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
    simp
  rw [h1] at h
  omega

private lemma isHomogeneous_rename_apply {n k : ℕ} (f : Fin n → Fin k)
    {p : MvPolynomial (Fin n) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    (rename f p).IsHomogeneous d := by
  intro s hs
  rw [p.as_sum, map_sum] at hs
  simp only [rename_monomial, coeff_sum] at hs
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [coeff_monomial] at hne
  split_ifs at hne with hms
  · subst hms
    have hm' := hp (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at hm' ⊢
    have h1 : (Finsupp.mapDomain f m).sum (fun i c => c • (1 : Fin k → ℕ) i) =
        mdeg (Finsupp.mapDomain f m) := by simp [mdeg]
    have h2 : m.sum (fun i c => c • (1 : Fin n → ℕ) i) = mdeg m := by simp [mdeg]
    rw [h1, mdeg_mapDomain, ← h2]
    exact hm'
  · exact (hne rfl).elim

private lemma homogeneous_decomp_le3 {n : ℕ} {F : PolyMap n} (hid : HasIdLinearPart F)
    (hdeg : ∀ i, (F i).totalDegree ≤ 3) (i : Fin n) :
    F i = X i + homogeneousComponent 2 (F i) + homogeneousComponent 3 (F i) := by
  ext m
  simp only [coeff_add, coeff_homogeneousComponent]
  have hdeg_eq : m.degree = mdeg m := rfl
  rw [hdeg_eq]
  have hX_ne_one : ∀ s : Fin n →₀ ℕ, mdeg s ≠ 1 → coeff s (X i : MvPolynomial (Fin n) ℂ) = 0 := by
    intro s hs
    rw [coeff_X]
    split_ifs with heq
    · subst heq
      exfalso
      exact hs (mdeg_single i 1)
    · rfl
  by_cases hm0 : mdeg m = 0
  · have hm : m = 0 := eq_zero_of_mdeg_eq_zero hm0
    subst hm
    have hF0 : coeff 0 (F i) = 0 := by rw [← eval_zero_eq_coeff_zero]; exact hid.1 i
    have hX0 : coeff 0 (X i : MvPolynomial (Fin n) ℂ) = 0 := hX_ne_one 0 (by rw [mdeg_zero]; omega)
    simp [hF0, hX0]
  · by_cases hm1 : mdeg m = 1
    · obtain ⟨j, rfl⟩ := exists_single_of_mdeg_eq_one hm1
      have hFj : coeff (Finsupp.single j 1) (F i) = if i = j then 1 else 0 := by
        rw [← eval_zero_pderiv_eq_coeff_single]
        exact hid.2 i j
      have hXj : coeff (Finsupp.single j 1) (X i : MvPolynomial (Fin n) ℂ) = if i = j then 1 else 0 := by
        rw [coeff_X]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
            intro heq
            exact hij ((Finsupp.single_left_inj (by omega : (1 : ℕ) ≠ 0)).mp heq)
          simp [hij, hne]
      simp [hFj, hXj]
    · by_cases hm2 : mdeg m = 2
      · simp [hm2, hX_ne_one m hm1]
      · by_cases hm3 : mdeg m = 3
        · simp [hm3, hX_ne_one m hm1]
        · have hFm : coeff m (F i) = 0 :=
            coeff_eq_zero_of_totalDegree_lt (by have := hdeg i; omega) rfl
          simp [hm2, hm3, hFm, hX_ne_one m hm1]

private lemma aeval_const_mul_X_of_isHomogeneous {n m : ℕ} (c : MvPolynomial (Fin m) ℂ)
    (f : Fin n → Fin m) {p : MvPolynomial (Fin n) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    aeval (fun j => c * X (f j)) p = c ^ d * rename f p := by
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_deg : mdeg s = d := by
    have h := hp (mem_support_iff.mp hs)
    rw [Finsupp.weight_apply] at h
    simpa [mdeg] using h
  rw [aeval_monomial, algebraMap_eq, rename_monomial, monomial_eq]
  have hprod1 : (s.prod fun j e => (c * X (f j)) ^ e) =
      (s.prod fun _ e => c ^ e) * (s.prod fun j e => (X (f j) : MvPolynomial (Fin m) ℂ) ^ e) := by
    simp only [mul_pow]
    exact Finsupp.prod_mul
  have hprod2 : (s.prod fun _ e => c ^ e) = c ^ d := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    exact congrArg (c ^ ·) hs_deg
  have hprod3 : ((Finsupp.mapDomain f s).prod fun k e => (X k : MvPolynomial (Fin m) ℂ) ^ e) =
      (s.prod fun j e => (X (f j) : MvPolynomial (Fin m) ℂ) ^ e) := by
    exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  rw [hprod1, hprod2, hprod3]
  ring

/-! Section 4: Homogenization coordinates, `scaleT`, `scaleTExt`, `unscale` -/

private abbrev xIdx {n : ℕ} (i : Fin n) : Fin (n + (n + 1)) := Fin.castAdd (n + 1) i

private abbrev yIdx {n : ℕ} (i : Fin n) : Fin (n + (n + 1)) := Fin.natAdd n (Fin.castAdd 1 i)

private abbrev tIdx (n : ℕ) : Fin (n + (n + 1)) := Fin.natAdd n (Fin.natAdd n 0)

private noncomputable abbrev tVar (n : ℕ) : MvPolynomial (Fin (n + (n + 1))) ℂ := X (tIdx n)

private lemma xIdx_ne_tIdx {n : ℕ} (i : Fin n) : xIdx i ≠ tIdx n := by
  intro h
  have hv := congrArg Fin.val h
  simp only [xIdx, tIdx, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private noncomputable def scaleT (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + (n + 1))) ℂ :=
  aeval (fun j : Fin n => tVar n * X (xIdx j))

private noncomputable def scaleTExt (n : ℕ) :
    MvPolynomial (Fin (n + (n + 1))) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + (n + 1))) ℂ :=
  aeval (Fin.addCases (fun i : Fin n => tVar n * X (xIdx i)) (fun b : Fin (n + 1) => X (Fin.natAdd n b)))

private lemma scaleTExt_embedPoly (n : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    scaleTExt n (embedPoly n (n + 1) p) = scaleT n p := by
  simp only [scaleTExt, scaleT, embedPoly, aeval_rename]
  congr 1
  ext i
  simp

private def degX {n : ℕ} (m : Fin (n + (n + 1)) →₀ ℕ) : ℕ :=
  ∑ i : Fin n, m (xIdx i)

private lemma degX_le_mdeg {n : ℕ} (m : Fin (n + (n + 1)) →₀ ℕ) : degX m ≤ mdeg m := by
  unfold degX mdeg
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_add]
  exact Nat.le_add_right _ _

private lemma degX_add_single_tIdx {n : ℕ} (m : Fin (n + (n + 1)) →₀ ℕ) (k : ℕ) :
    degX (m + Finsupp.single (tIdx n) k) = degX m := by
  unfold degX
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (xIdx_ne_tIdx i), add_zero]

private lemma scaleTExt_monomial (n : ℕ) (m : Fin (n + (n + 1)) →₀ ℕ) (c : ℂ) :
    scaleTExt n (monomial m c) = monomial (m + Finsupp.single (tIdx n) (degX m)) c := by
  rw [scaleTExt, aeval_monomial, algebraMap_eq, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  conv_lhs => rw [Fin.prod_univ_add]
  conv_rhs => rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, mul_pow, Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin n, tVar n ^ m (xIdx i)) = tVar n ^ degX m := by
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  have h2 : (∏ i : Fin n, (X (xIdx i) : MvPolynomial (Fin (n + (n + 1))) ℂ) ^
      (m + Finsupp.single (tIdx n) (degX m)) (xIdx i)) =
      ∏ i : Fin n, X (xIdx i) ^ m (xIdx i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (xIdx_ne_tIdx i), add_zero]
  have h3 : (∏ b : Fin (n + 1), (X (Fin.natAdd n b) : MvPolynomial (Fin (n + (n + 1))) ℂ) ^
      (m + Finsupp.single (tIdx n) (degX m)) (Fin.natAdd n b)) =
      tVar n ^ degX m * ∏ b : Fin (n + 1), X (Fin.natAdd n b) ^ m (Fin.natAdd n b) := by
    have hsplit : ∀ b : Fin (n + 1),
        (X (Fin.natAdd n b) : MvPolynomial (Fin (n + (n + 1))) ℂ) ^
          (m + Finsupp.single (tIdx n) (degX m)) (Fin.natAdd n b) =
        (X (Fin.natAdd n b) ^ (Finsupp.single (tIdx n) (degX m)) (Fin.natAdd n b)) *
          (X (Fin.natAdd n b) ^ m (Fin.natAdd n b)) := by
      intro b
      simp only [Finsupp.coe_add, Pi.add_apply, pow_add, mul_comm]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single (Fin.natAdd n 0)]
    · simp [tVar, tIdx]
    · intro b _ hb
      have hne : Fin.natAdd n b ≠ tIdx n := by
        intro heq
        exact hb (Fin.natAdd_injective (n + 1) n heq)
      rw [Finsupp.single_eq_of_ne hne, pow_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [h1, h2, h3]
  ring

private lemma scaleTExt_injective (n : ℕ) : Function.Injective (scaleTExt n) := by
  have hφ : Function.Injective (fun m : Fin (n + (n + 1)) →₀ ℕ => m + Finsupp.single (tIdx n) (degX m)) := by
    intro m₁ m₂ h
    have hx : ∀ i : Fin n, m₁ (xIdx i) = m₂ (xIdx i) := by
      intro i
      have hi := DFunLike.congr_fun h (xIdx i)
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (xIdx_ne_tIdx i),
        add_zero] at hi
      exact hi
    have hdeg : degX m₁ = degX m₂ := Finset.sum_congr rfl fun i _ => hx i
    ext k
    have hk := DFunLike.congr_fun h k
    simp only [Finsupp.coe_add, Pi.add_apply, hdeg] at hk
    omega
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext m₀
  have hcoeff : coeff (m₀ + Finsupp.single (tIdx n) (degX m₀)) (scaleTExt n P) = coeff m₀ P := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [scaleTExt_monomial, coeff_sum, coeff_monomial]
    by_cases hm₀ : m₀ ∈ P.support
    · rw [Finset.sum_eq_single m₀]
      · simp
      · intro m _ hne
        rw [if_neg (fun heq => hne (hφ heq))]
      · intro h
        exact (h hm₀).elim
    · rw [Finset.sum_eq_zero]
      · by_contra hne
        exact hm₀ (mem_support_iff.mpr (Ne.symm hne))
      · intro m hm
        rw [if_neg (fun heq => hm₀ (by rw [← hφ heq]; exact hm))]
  rw [hP, coeff_zero] at hcoeff
  exact hcoeff.symm

private noncomputable def unscale {n : ℕ} (D : ℕ)
    (P : MvPolynomial (Fin (n + (n + 1))) ℂ) : MvPolynomial (Fin (n + (n + 1))) ℂ :=
  ∑ m ∈ P.support, monomial (m + Finsupp.single (tIdx n) (D - degX m)) (coeff m P)

private lemma scaleTExt_unscale {n : ℕ} {D : ℕ} {P : MvPolynomial (Fin (n + (n + 1))) ℂ}
    (hD : P.totalDegree ≤ D) :
    scaleTExt n (unscale D P) = tVar n ^ D * P := by
  unfold unscale
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : degX m ≤ D := le_trans (degX_le_mdeg m) (totalDegree_le_iff_mdeg.mp hD m hm)
  rw [scaleTExt_monomial, degX_add_single_tIdx, add_assoc, ← Finsupp.single_add,
    Nat.sub_add_cancel hle]
  have hXpow : tVar n ^ D = monomial (Finsupp.single (tIdx n) D) (1 : ℂ) := by
    rw [tVar, X_pow_eq_monomial]
  rw [hXpow, monomial_mul, one_mul, add_comm m (Finsupp.single (tIdx n) D)]

/-! Section 5: Irreducibility of `embedPoly` and `scaleT n g` -/

private lemma irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible (e x)) : Irreducible x := by
  constructor
  · intro hu
    exact hx.not_isUnit (hu.map e.toRingHom)
  · intro a b hab
    have heq : e x = e a * e b := by rw [hab, map_mul]
    rcases hx.isUnit_or_isUnit heq with hua | hub
    · left; simpa using hua.map e.symm.toRingHom
    · right; simpa using hub.map e.symm.toRingHom

private lemma irreducible_C_polynomial {R : Type*} [CommRing R] [IsDomain R]
    {p : R} (hp : Irreducible p) : Irreducible (Polynomial.C p) := by
  constructor
  · intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have h0 := congrArg (fun f : Polynomial R => f.coeff 0) hq
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
      Polynomial.coeff_one_zero] at h0
    exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q.coeff 0, h0⟩)
  · intro a b hab
    have hp0 : Polynomial.C p ≠ 0 := by
      intro h0
      exact hp.ne_zero (Polynomial.C_eq_zero.mp h0)
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact hp0 hab
    have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact hp0 hab
    have hdeg : a.natDegree + b.natDegree = 0 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, Polynomial.natDegree_C]
    have ha_deg : a.natDegree = 0 := by omega
    have hb_deg : b.natDegree = 0 := by omega
    have haC : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
    have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb_deg
    have h0 : p = a.coeff 0 * b.coeff 0 := by
      have hc := congrArg (fun f : Polynomial R => f.coeff 0) hab
      simpa [Polynomial.mul_coeff_zero] using hc
    rcases hp.isUnit_or_isUnit h0 with hua | hub
    · left
      rw [haC]
      exact hua.map Polynomial.C
    · right
      rw [hbC]
      exact hub.map Polynomial.C

private def optionFinEquiv (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun := Option.elim' (Fin.last k) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv := by
    rintro (_ | i)
    · simp
    · simp
  right_inv := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp

private lemma irreducible_rename_castSucc {k : ℕ} {p : MvPolynomial (Fin k) ℂ}
    (hp : Irreducible p) : Irreducible (rename Fin.castSucc p) := by
  let e : MvPolynomial (Fin (k + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin k) ℂ) :=
    (renameEquiv ℂ (optionFinEquiv k)).symm.trans (optionEquivLeft ℂ (Fin k))
  have he : ∀ q : MvPolynomial (Fin k) ℂ, e (rename Fin.castSucc q) = Polynomial.C q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [rename_C, ← algebraMap_eq, AlgEquiv.commutes]
      simp [Polynomial.algebraMap_apply, algebraMap_eq]
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
    | mul_X q i ih =>
      rw [map_mul, map_mul, map_mul, ih, rename_X]
      have h1 : (renameEquiv ℂ (optionFinEquiv k)).symm (X (Fin.castSucc i)) =
          (X (some i) : MvPolynomial (Option (Fin k)) ℂ) := by
        apply (renameEquiv ℂ (optionFinEquiv k)).injective
        simp [optionFinEquiv]
      have hX : e (X (Fin.castSucc i)) = Polynomial.C (X i) := by
        change (optionEquivLeft ℂ (Fin k)) ((renameEquiv ℂ (optionFinEquiv k)).symm (X (Fin.castSucc i))) = _
        rw [h1, optionEquivLeft_X_some]
      rw [hX]
  apply irreducible_of_ringEquiv e.toRingEquiv
  change Irreducible (e (rename Fin.castSucc p))
  rw [he p]
  exact irreducible_C_polynomial hp

private lemma irreducible_embedPoly (n : ℕ) :
    ∀ (m : ℕ) {g : MvPolynomial (Fin n) ℂ}, Irreducible g → Irreducible (embedPoly n m g) := by
  intro m
  induction m with
  | zero =>
    intro g hg
    have hid : embedPoly n 0 g = g := by
      have h : (Fin.castAdd 0 : Fin n → Fin (n + 0)) = id := by
        ext i; simp
      rw [embedPoly, h, rename_id]
      rfl
    rwa [hid]
  | succ m ih =>
    intro g hg
    have hcomp : embedPoly n (m + 1) g = rename Fin.castSucc (embedPoly n m g) := by
      rw [embedPoly, embedPoly, rename_rename]
      have hfun : Fin.castAdd (m + 1) = (Fin.castSucc ∘ Fin.castAdd m : Fin n → Fin (n + m + 1)) := by
        funext i
        exact Fin.ext rfl
      rw [hfun]
    rw [hcomp]
    exact irreducible_rename_castSucc (ih hg)

private noncomputable def zeroVar {m : ℕ} (j : Fin m) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  aeval (fun i => if i = j then (0 : MvPolynomial (Fin m) ℂ) else X i)

private lemma zeroVar_monomial {m : ℕ} (j : Fin m) (s : Fin m →₀ ℕ) (c : ℂ) :
    zeroVar j (monomial s c) = if s j = 0 then monomial s c else 0 := by
  rw [zeroVar, aeval_monomial, algebraMap_eq]
  by_cases hs : s j = 0
  · rw [if_pos hs, monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hs]
    · simp [hij]
  · rw [if_neg hs]
    have hprod : (s.prod fun i e => (if i = j then (0 : MvPolynomial (Fin m) ℂ) else X i) ^ e) = 0 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [zero_pow hs]
    rw [hprod, mul_zero]

private lemma X_dvd_iff_zeroVar_eq_zero {m : ℕ} (j : Fin m) (P : MvPolynomial (Fin m) ℂ) :
    X j ∣ P ↔ zeroVar j P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩
    rw [map_mul, zeroVar, aeval_X, if_pos rfl, zero_mul]
  · intro h0
    have hge : ∀ s ∈ P.support, 1 ≤ s j := by
      intro s hs
      by_contra hlt
      have hs0 : s j = 0 := by omega
      have hc : coeff s (zeroVar j P) = coeff s P := by
        rw [P.as_sum, map_sum]
        simp only [zeroVar_monomial, coeff_sum]
        rw [Finset.sum_eq_single s]
        · simp [hs0]
        · intro r _ hrs
          split_ifs
          · rw [coeff_monomial, if_neg hrs]
          · rw [coeff_zero]
        · intro h; exact (h hs).elim
      rw [h0, coeff_zero] at hc
      exact (mem_support_iff.mp hs) hc.symm
    refine ⟨∑ s ∈ P.support, monomial (s - Finsupp.single j 1) (coeff s P), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hX : (X j : MvPolynomial (Fin m) ℂ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [hX, monomial_mul, one_mul]
    refine congrArg (fun t => monomial t (coeff s P)) ?_
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hij : i = j
    · subst hij
      have h1 := hge s hs
      simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hij]
      omega

private lemma dvd_X_pow {m : ℕ} (j : Fin m) :
    ∀ (N : ℕ) {B : MvPolynomial (Fin m) ℂ}, B ∣ X j ^ N →
      ∃ (U : MvPolynomial (Fin m) ℂ) (k : ℕ), IsUnit U ∧ B = U * X j ^ k := by
  intro N
  induction N with
  | zero =>
    intro B hB
    rw [pow_zero] at hB
    exact ⟨B, 0, isUnit_of_dvd_one hB, by simp⟩
  | succ N ih =>
    intro B hB
    obtain ⟨C, hCB⟩ := hB
    have hz : zeroVar j B * zeroVar j C = 0 := by
      rw [← map_mul, ← hCB, pow_succ, map_mul, zeroVar, aeval_X, if_pos rfl, mul_zero]
    have hXj_ne : (X j : MvPolynomial (Fin m) ℂ) ≠ 0 := X_ne_zero j
    rcases mul_eq_zero.mp hz with hBz | hCz
    · obtain ⟨B₁, rfl⟩ := (X_dvd_iff_zeroVar_eq_zero j B).mpr hBz
      have hB₁ : B₁ ∣ X j ^ N := by
        refine ⟨C, ?_⟩
        apply mul_left_cancel₀ hXj_ne
        calc X j * X j ^ N = X j ^ (N + 1) := by rw [pow_succ']
          _ = (X j * B₁) * C := hCB
          _ = X j * (B₁ * C) := by ring
      obtain ⟨U, k, hU, rfl⟩ := ih hB₁
      exact ⟨U, k + 1, hU, by rw [pow_succ]; ring⟩
    · obtain ⟨C₁, rfl⟩ := (X_dvd_iff_zeroVar_eq_zero j C).mpr hCz
      have hB' : B ∣ X j ^ N := by
        refine ⟨C₁, ?_⟩
        apply mul_left_cancel₀ hXj_ne
        calc X j * X j ^ N = X j ^ (N + 1) := by rw [pow_succ']
          _ = B * (X j * C₁) := hCB
          _ = X j * (B * C₁) := by ring
      exact ih hB'

private lemma zeroVar_tIdx_scaleT (n : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    zeroVar (tIdx n) (scaleT n p) = C (eval (0 : Fin n → ℂ) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [zeroVar, scaleT]
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | mul_X p i _ =>
    simp only [map_mul, scaleT, aeval_X, eval_X, Pi.zero_apply, mul_zero, map_zero]
    rw [zeroVar, aeval_X, if_pos rfl, zero_mul, mul_zero]

private lemma irreducible_scaleT {n : ℕ} {g : MvPolynomial (Fin n) ℂ}
    (hg : Irreducible g) (hg0 : eval (0 : Fin n → ℂ) g ≠ 0) :
    Irreducible (scaleT n g) := by
  constructor
  · intro hu
    let evalT1 : MvPolynomial (Fin (n + (n + 1))) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
      aeval (Fin.addCases (fun i : Fin n => X i) (fun _ : Fin (n + 1) => (1 : MvPolynomial (Fin n) ℂ)))
    have h1 : evalT1.comp (scaleT n) = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
      apply algHom_ext
      intro i
      simp [evalT1, scaleT, tVar, tIdx, xIdx]
    have hg1 : evalT1 (scaleT n g) = g := AlgHom.congr_fun h1 g
    exact hg.not_isUnit (hg1 ▸ hu.map evalT1.toRingHom)
  · intro A B hab
    have hnot_dvd_B : ¬ tVar n ∣ B := by
      intro hdvd
      have hz := congrArg (zeroVar (tIdx n)) hab
      rw [zeroVar_tIdx_scaleT, map_mul, (X_dvd_iff_zeroVar_eq_zero (tIdx n) B).mp hdvd, mul_zero] at hz
      exact hg0 (C_eq_zero.mp hz)
    have hnot_dvd_A : ¬ tVar n ∣ A := by
      intro hdvd
      have hz := congrArg (zeroVar (tIdx n)) hab
      rw [zeroVar_tIdx_scaleT, map_mul, (X_dvd_iff_zeroVar_eq_zero (tIdx n) A).mp hdvd, zero_mul] at hz
      exact hg0 (C_eq_zero.mp hz)
    let DA := A.totalDegree
    let DB := B.totalDegree
    let A' := unscale DA A
    let B' := unscale DB B
    have hEq : tVar n ^ (DA + DB) * embedPoly n (n + 1) g = A' * B' := by
      apply scaleTExt_injective n
      dsimp only [A', B']
      rw [map_mul, map_mul, map_pow, scaleTExt_embedPoly,
        scaleTExt_unscale (le_rfl : A.totalDegree ≤ DA),
        scaleTExt_unscale (le_rfl : B.totalDegree ≤ DB)]
      have ht : scaleTExt n (tVar n) = tVar n := by
        simp [scaleTExt, tVar, tIdx]
      rw [ht, hab, pow_add]
      ring
    have hprime : Prime (embedPoly n (n + 1) g) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_embedPoly n (n + 1) hg)
    have hdvd_AB : embedPoly n (n + 1) g ∣ A' * B' := ⟨tVar n ^ (DA + DB), by rw [← hEq, mul_comm]⟩
    have finish : ∀ (X₀ Y₀ : MvPolynomial (Fin (n + (n + 1))) ℂ) (DX DY : ℕ),
        Y₀.totalDegree ≤ DY →
        ¬ tVar n ∣ Y₀ →
        tVar n ^ (DX + DY) * embedPoly n (n + 1) g = unscale DX X₀ * unscale DY Y₀ →
        embedPoly n (n + 1) g ∣ unscale DX X₀ →
        IsUnit Y₀ := by
      intro X₀ Y₀ DX DY hDY hndvdY hEq₀ hdvdX
      obtain ⟨Q, hQ⟩ := hdvdX
      have hdivY' : unscale DY Y₀ ∣ tVar n ^ (DX + DY) := by
        refine ⟨Q, ?_⟩
        apply mul_left_cancel₀ hprime.ne_zero
        calc embedPoly n (n + 1) g * tVar n ^ (DX + DY)
            = tVar n ^ (DX + DY) * embedPoly n (n + 1) g := mul_comm _ _
          _ = unscale DX X₀ * unscale DY Y₀ := hEq₀
          _ = (embedPoly n (n + 1) g * Q) * unscale DY Y₀ := by rw [hQ]
          _ = embedPoly n (n + 1) g * (unscale DY Y₀ * Q) := by ring
      obtain ⟨U, k, hU, hY'⟩ := dvd_X_pow (tIdx n) (DX + DY) hdivY'
      have hscaled : tVar n ^ DY * Y₀ = scaleTExt n U * tVar n ^ k := by
        have h1 := congrArg (scaleTExt n) hY'
        rw [scaleTExt_unscale hDY, map_mul, map_pow] at h1
        have ht : scaleTExt n (tVar n) = tVar n := by simp [scaleTExt, tVar, tIdx]
        rwa [ht] at h1
      have hU' : IsUnit (scaleTExt n U) := hU.map (scaleTExt n).toRingHom
      have ht_ne : tVar n ≠ 0 := X_ne_zero (tIdx n)
      rcases lt_trichotomy k DY with hlt | rfl | hgt
      · exfalso
        have hsub : tVar n ^ (DY - k) * Y₀ = scaleTExt n U := by
          apply mul_left_cancel₀ (pow_ne_zero k ht_ne)
          calc tVar n ^ k * (tVar n ^ (DY - k) * Y₀)
              = tVar n ^ (k + (DY - k)) * Y₀ := by rw [pow_add, mul_assoc]
            _ = tVar n ^ DY * Y₀ := by rw [Nat.add_sub_of_le (le_of_lt hlt)]
            _ = scaleTExt n U * tVar n ^ k := hscaled
            _ = tVar n ^ k * scaleTExt n U := mul_comm _ _
        have htdvd : tVar n ∣ scaleTExt n U := by
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : DY - k ≠ 0)
          refine ⟨tVar n ^ r * Y₀, ?_⟩
          rw [← hsub, hr, pow_succ', mul_assoc]
        have hzU : zeroVar (tIdx n) (scaleTExt n U) = 0 :=
          (X_dvd_iff_zeroVar_eq_zero (tIdx n) _).mp htdvd
        have huZ : IsUnit (zeroVar (tIdx n) (scaleTExt n U)) := hU'.map (zeroVar (tIdx n)).toRingHom
        rw [hzU] at huZ
        exact not_isUnit_zero huZ
      · have hYeq : Y₀ = scaleTExt n U := by
          apply mul_left_cancel₀ (pow_ne_zero k ht_ne)
          rw [hscaled, mul_comm]
        rwa [hYeq]
      · exfalso
        have hsub : Y₀ = scaleTExt n U * tVar n ^ (k - DY) := by
          apply mul_left_cancel₀ (pow_ne_zero DY ht_ne)
          calc tVar n ^ DY * Y₀ = scaleTExt n U * tVar n ^ k := hscaled
            _ = scaleTExt n U * (tVar n ^ DY * tVar n ^ (k - DY)) := by
                rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
            _ = tVar n ^ DY * (scaleTExt n U * tVar n ^ (k - DY)) := by ring
        have htdvd : tVar n ∣ Y₀ := by
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - DY ≠ 0)
          refine ⟨scaleTExt n U * tVar n ^ r, ?_⟩
          rw [hsub, hr, pow_succ]
          ring
        exact hndvdY htdvd
    rcases hprime.dvd_or_dvd hdvd_AB with hA | hB
    · right
      exact finish A B DA DB le_rfl hnot_dvd_B hEq hA
    · left
      have hEq' : tVar n ^ (DB + DA) * embedPoly n (n + 1) g = unscale DB B * unscale DA A := by
        rw [add_comm DB DA, mul_comm (unscale DB B) (unscale DA A)]
        exact hEq
      exact finish B A DB DA le_rfl hnot_dvd_A hEq' hB

/-! Section 6: Polynomial nonvanishing over `ℂ`-rings -/

private lemma exists_eval_ne_zero_polynomial {A : Type*} [CommRing A] (ι : ℂ →+* A)
    {p : Polynomial A} (hp : p ≠ 0) {U : Set ℂ} (hU : U.Infinite) :
    ∃ c ∈ U, p.eval (ι c) ≠ 0 := by
  by_contra hall
  push Not at hall
  suffices aux : ∀ (d : ℕ) (q : Polynomial A) (V : Set ℂ),
      q.natDegree ≤ d → V.Infinite → (∀ c ∈ V, q.eval (ι c) = 0) → q = 0 by
    exact hp (aux p.natDegree p U le_rfl hU hall)
  intro d
  induction d with
  | zero =>
    intro q V hdeg hV hzero
    obtain ⟨c₀, hc₀⟩ := hV.nonempty
    have hqC : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have h0 := hzero c₀ hc₀
    rw [hqC, Polynomial.eval_C] at h0
    rw [hqC, h0, map_zero]
  | succ d ih =>
    intro q V hdeg hV hzero
    by_cases hq0 : q = 0
    · exact hq0
    · have : Nontrivial A := by
        by_contra hnt
        rw [not_nontrivial_iff_subsingleton] at hnt
        exact hq0 (Subsingleton.elim q 0)
      obtain ⟨c₀, hc₀⟩ := hV.nonempty
      have hroot : q.IsRoot (ι c₀) := hzero c₀ hc₀
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      by_cases hr0 : r = 0
      · rw [hr, hr0, mul_zero]
      · have hmon : (Polynomial.X - Polynomial.C (ι c₀)).Monic := Polynomial.monic_X_sub_C _
        have hrdeg : r.natDegree ≤ d := by
          have hmul : q.natDegree = (Polynomial.X - Polynomial.C (ι c₀)).natDegree + r.natDegree := by
            rw [hr, hmon.natDegree_mul' hr0]
          rw [Polynomial.natDegree_X_sub_C] at hmul
          omega
        have hrzero : ∀ c ∈ V \ {c₀}, r.eval (ι c) = 0 := by
          intro c hc
          have hne : c - c₀ ≠ 0 := sub_ne_zero.mpr hc.2
          have hev := hzero c hc.1
          rw [hr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            ← map_sub] at hev
          have hmul := congrArg (ι (c - c₀)⁻¹ * ·) hev
          rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hmul
          exact hmul
        have hr0' := ih r (V \ {c₀}) hrdeg (hV.sdiff (Set.finite_singleton c₀)) hrzero
        exact (hr0 hr0').elim

private lemma exists_eval_ne_zero_mvPolynomial {A : Type*} [CommRing A] (ι : ℂ →+* A) :
    ∀ (m : ℕ) {f : MvPolynomial (Fin m) A} (_ : f ≠ 0) {U : Fin m → Set ℂ}
      (_ : ∀ i, (U i).Infinite),
    ∃ v : Fin m → ℂ, (∀ i, v i ∈ U i) ∧ eval (fun i => ι (v i)) f ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro f hf U _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro hev
    apply hf
    ext s
    have hs : s = 0 := by ext i; exact Fin.elim0 i
    subst hs
    rw [coeff_zero, ← constantCoeff_eq, ← eval_zero]
    convert hev
  | succ m ih =>
    intro f hf U hU
    let p : Polynomial (MvPolynomial (Fin m) A) := MvPolynomial.finSuccEquiv A m f
    have hp0 : p ≠ 0 := by
      intro h0
      exact hf ((MvPolynomial.finSuccEquiv A m).injective (by simpa [p] using h0))
    obtain ⟨c₀, hc₀, hpc₀⟩ := exists_eval_ne_zero_polynomial (C.comp ι) hp0 (hU 0)
    obtain ⟨v', hv', hval⟩ := ih hpc₀ (U := fun i => U i.succ) (fun i => hU i.succ)
    refine ⟨Fin.cons (α := fun _ => ℂ) c₀ v', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hc₀
      · simpa using hv' j
    · have heq : ∀ q : MvPolynomial (Fin (m + 1)) A,
          eval (fun i => ι (Fin.cons (α := fun _ => ℂ) c₀ v' i)) q =
            eval (fun i => ι (v' i)) ((MvPolynomial.finSuccEquiv A m q).eval (C (ι c₀))) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a =>
          simp only [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C,
            RingHom.comp_apply, Polynomial.eval_C, eval_C]
        | add f₁ f₂ ih₁ ih₂ =>
          simp only [map_add, Polynomial.eval_add, ih₁, ih₂]
        | mul_X q i ihq =>
          simp only [map_mul, Polynomial.eval_mul, ihq]
          congr 1
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [finSuccEquiv_X_zero]
          · simp [finSuccEquiv_X_succ]
      rw [heq f]
      exact hval

private lemma exists_specialize_not_dvd {n : ℕ} {g : MvPolynomial (Fin n) ℂ}
    {M : MvPolynomial (Fin (n + (n + 1))) ℂ} (hndvd : ¬ embedPoly n (n + 1) g ∣ M) :
    ∃ (y₀ : Fin n → ℂ) (lam : ℂ), lam ≠ 0 ∧
      ¬ g ∣ aeval (Fin.addCases (fun i : Fin n => X i)
        (Fin.addCases (fun i : Fin n => C (y₀ i)) (fun _ : Fin 1 => C lam))) M := by
  let R := MvPolynomial (Fin n) ℂ
  let e_idx : Fin (n + (n + 1)) ≃ Fin (n + 1) ⊕ Fin n :=
    finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n) (Fin (n + 1)))
  let e_split : MvPolynomial (Fin (n + (n + 1))) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) R :=
    (renameEquiv ℂ e_idx).trans (sumAlgEquiv ℂ (Fin (n + 1)) (Fin n))
  have he_embed : ∀ p : R, e_split (embedPoly n (n + 1) p) = C p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change (sumAlgEquiv ℂ (Fin (n + 1)) (Fin n)) ((renameEquiv ℂ e_idx) (rename (Fin.castAdd (n + 1)) (C c))) =
        C (C c)
      rw [rename_C, renameEquiv_apply, rename_C, sumAlgEquiv_C_inl]
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X p i ih =>
      simp only [map_mul, ih]
      congr 1
      change (sumAlgEquiv ℂ (Fin (n + 1)) (Fin n)) ((renameEquiv ℂ e_idx) (rename (Fin.castAdd (n + 1)) (X i))) =
        C (X i)
      rw [rename_X, renameEquiv_apply, rename_X]
      have hidx : e_idx (Fin.castAdd (n + 1) i) = Sum.inr i := by
        simp [e_idx, finSumFinEquiv_symm_apply_castAdd]
      rw [hidx, sumAlgEquiv_X_inr]
  let Mtilde : MvPolynomial (Fin (n + 1)) R := e_split M
  have hex_coeff : ∃ s : Fin (n + 1) →₀ ℕ, ¬ g ∣ coeff s Mtilde := by
    by_contra hall
    push Not at hall
    let q : (Fin (n + 1) →₀ ℕ) → R := fun s => Classical.choose (hall s)
    have hq : ∀ s, coeff s Mtilde = g * q s := fun s => Classical.choose_spec (hall s)
    let Qtilde : MvPolynomial (Fin (n + 1)) R := ∑ s ∈ Mtilde.support, monomial s (q s)
    have hprod : C g * Qtilde = Mtilde := by
      rw [Finset.mul_sum]
      conv_rhs => rw [Mtilde.as_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [C_mul_monomial, ← hq s]
    apply hndvd
    refine ⟨e_split.symm Qtilde, ?_⟩
    apply e_split.injective
    rw [map_mul, he_embed, AlgEquiv.apply_symm_apply]
    exact hprod.symm
  let I : Ideal R := Ideal.span {g}
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hmap_ne : MvPolynomial.map π Mtilde ≠ 0 := by
    obtain ⟨s, hs⟩ := hex_coeff
    intro h0
    have hc : coeff s (MvPolynomial.map π Mtilde) = 0 := by rw [h0, coeff_zero]
    rw [coeff_map] at hc
    have hmem : coeff s Mtilde ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hc
    exact hs (Ideal.mem_span_singleton.mp hmem)
  let U : Fin (n + 1) → Set ℂ := fun b =>
    if b = Fin.natAdd n 0 then {c : ℂ | c ≠ 0} else Set.univ
  have hU : ∀ b, (U b).Infinite := by
    intro b
    dsimp only [U]
    split_ifs
    · have heq : ({c : ℂ | c ≠ 0} : Set ℂ) = Set.univ \ {0} := by
        ext c; simp
      rw [heq]
      exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
    · exact Set.infinite_univ
  obtain ⟨v, hvU, hval⟩ := exists_eval_ne_zero_mvPolynomial (π.comp C) (n + 1) hmap_ne hU
  have hlam : v (Fin.natAdd n 0) ≠ 0 := by
    have h := hvU (Fin.natAdd n 0)
    dsimp only [U] at h
    rw [if_pos rfl] at h
    exact h
  refine ⟨fun i => v (Fin.castAdd 1 i), v (Fin.natAdd n 0), hlam, ?_⟩
  have heval_eq : ∀ q : MvPolynomial (Fin (n + (n + 1))) ℂ,
      eval (fun b => C (v b)) (e_split q) =
        aeval (Fin.addCases (fun i : Fin n => X i)
          (Fin.addCases (fun i : Fin n => C (v (Fin.castAdd 1 i)))
            (fun _ : Fin 1 => C (v (Fin.natAdd n 0))))) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      change eval (fun b => C (v b))
          ((sumAlgEquiv ℂ (Fin (n + 1)) (Fin n)) ((renameEquiv ℂ e_idx) (C c))) = _
      rw [renameEquiv_apply, rename_C, sumAlgEquiv_C_inl, eval_C, aeval_C, algebraMap_eq]
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X q j ih =>
      simp only [map_mul, ih]
      congr 1
      change eval (fun b => C (v b))
          ((sumAlgEquiv ℂ (Fin (n + 1)) (Fin n)) ((renameEquiv ℂ e_idx) (X j))) = _
      rw [renameEquiv_apply, rename_X, aeval_X]
      refine Fin.addCases (fun i => ?_) (fun b => ?_) j
      · have hidx : e_idx (Fin.castAdd (n + 1) i) = Sum.inr i := by
          simp [e_idx, finSumFinEquiv_symm_apply_castAdd]
        rw [hidx, sumAlgEquiv_X_inr, eval_C, Fin.addCases_left]
      · have hidx : e_idx (Fin.natAdd n b) = Sum.inl b := by
          simp [e_idx, finSumFinEquiv_symm_apply_natAdd]
        rw [hidx, sumAlgEquiv_X_inl, eval_X, Fin.addCases_right]
        refine Fin.addCases (fun i => ?_) (fun u => ?_) b
        · simp
        · fin_cases u
          simp
  intro hdvd
  apply hval
  have hcomm : ∀ q : MvPolynomial (Fin (n + 1)) R,
      eval (fun b => (π.comp C) (v b)) (MvPolynomial.map π q) =
        π (eval (fun b => C (v b)) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X q b ih => simp only [map_mul, map_X, eval_X, ih]; rfl
  rw [hcomm Mtilde, heval_eq M]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)

/-! Section 7: Homogenization to Cubic-Homogeneous Degree 3 -/

private noncomputable def homogenizePhi {n : ℕ} (F : PolyMap n) : PolyMap (n + (n + 1)) :=
  Fin.addCases
    (fun i => X (xIdx i) + tVar n * embedPoly n (n + 1) (homogeneousComponent 2 (F i)) +
      tVar n ^ 2 * embedPoly n (n + 1) (homogeneousComponent 3 (F i)))
    (fun b => X (Fin.natAdd n b))

private lemma homogenize_isCubic (ops : Part1Ops) {n : ℕ} (F : PolyMap n) :
    let H₃ : Fin n → MvPolynomial (Fin n) ℂ := fun i => homogeneousComponent 3 (F i)
    let τ₁ := ops.blockLowerAuto n (n + 1) (Fin.addCases H₃ (fun _ => 0))
    let τ₂ := ops.blockUpperAuto n (n + 1) (fun i => -(X (Fin.natAdd n 0) ^ 2 * X (Fin.castAdd 1 i)))
    IsCubicHomogeneous (compMap τ₂.toFun (compMap (homogenizePhi F) τ₁.toFun)) := by
  intro H₃ τ₁ τ₂
  let H₂ : Fin n → MvPolynomial (Fin n) ℂ := fun i => homogeneousComponent 2 (F i)
  let M₂ : PolyMap (n + (n + 1)) := compMap (homogenizePhi F) τ₁.toFun
  let F₂ : PolyMap (n + (n + 1)) := compMap τ₂.toFun M₂
  have hτ₁_t : τ₁.toFun (tIdx n) = tVar n := by
    dsimp only [τ₁, tIdx, tVar]
    rw [ops.blockLowerAuto_toFun, Fin.addCases_right, Fin.addCases_right, map_zero, add_zero]
  have hM₂_x : ∀ i : Fin n, M₂ (xIdx i) =
      X (xIdx i) + tVar n * embedPoly n (n + 1) (H₂ i) + tVar n ^ 2 * embedPoly n (n + 1) (H₃ i) := by
    intro i
    change aeval τ₁.toFun (homogenizePhi F (xIdx i)) = _
    simp only [homogenizePhi, xIdx, Fin.addCases_left, map_add, map_mul, map_pow, aeval_X]
    have hτ₁_x : ∀ k : Fin n, τ₁.toFun (xIdx k) = X (xIdx k) := by
      intro k
      dsimp only [τ₁, xIdx]
      rw [ops.blockLowerAuto_toFun, Fin.addCases_left]
    have hτ₁_emb : ∀ q : MvPolynomial (Fin n) ℂ,
        aeval τ₁.toFun (embedPoly n (n + 1) q) = embedPoly n (n + 1) q := by
      intro q
      rw [embedPoly, aeval_rename]
      have hcomp : τ₁.toFun ∘ Fin.castAdd (n + 1) = fun k => X (Fin.castAdd (n + 1) k) :=
        funext hτ₁_x
      rw [hcomp]
      exact aeval_X_comp_eq_rename (Fin.castAdd (n + 1)) q
    rw [hτ₁_x i, hτ₁_t, hτ₁_emb (H₂ i), hτ₁_emb (H₃ i)]
  have hM₂_y : ∀ i : Fin n, M₂ (yIdx i) = X (yIdx i) + embedPoly n (n + 1) (H₃ i) := by
    intro i
    change aeval τ₁.toFun (homogenizePhi F (yIdx i)) = _
    simp only [homogenizePhi, yIdx, Fin.addCases_right, aeval_X, τ₁, ops.blockLowerAuto_toFun,
      Fin.addCases_left]
  have hM₂_t : M₂ (tIdx n) = tVar n := by
    change aeval τ₁.toFun (homogenizePhi F (tIdx n)) = _
    simp only [homogenizePhi, tIdx, Fin.addCases_right, aeval_X]
    exact hτ₁_t
  intro k
  refine Fin.addCases (fun i => ?_) (fun b => ?_) k
  · have hF₂_x : F₂ (xIdx i) = X (xIdx i) + tVar n * embedPoly n (n + 1) (H₂ i) -
        tVar n ^ 2 * X (yIdx i) := by
      change aeval M₂ (τ₂.toFun (xIdx i)) = _
      rw [ops.blockUpperAuto_toFun, Fin.addCases_left]
      simp only [map_add, map_neg, map_mul, map_pow, rename_X, aeval_X]
      rw [hM₂_x i, hM₂_t, hM₂_y i]
      ring
    change (F₂ (xIdx i) - X (xIdx i)).IsHomogeneous 3
    rw [hF₂_x]
    have hsub : X (xIdx i) + tVar n * embedPoly n (n + 1) (H₂ i) - tVar n ^ 2 * X (yIdx i) -
        X (xIdx i) = tVar n * embedPoly n (n + 1) (H₂ i) - tVar n ^ 2 * X (yIdx i) := by ring
    rw [hsub]
    have ht1 : (tVar n).IsHomogeneous 1 := isHomogeneous_X ℂ (tIdx n)
    have h1 : (tVar n * embedPoly n (n + 1) (H₂ i)).IsHomogeneous 3 :=
      ht1.mul (isHomogeneous_rename_apply (Fin.castAdd (n + 1)) (homogeneousComponent_isHomogeneous 2 (F i)))
    have h2 : (tVar n ^ 2 * X (yIdx i)).IsHomogeneous 3 :=
      (ht1.pow 2).mul (isHomogeneous_X ℂ (yIdx i))
    exact h1.sub h2
  · refine Fin.addCases (fun i => ?_) (fun u => ?_) b
    · have hF₂_y : F₂ (yIdx i) = X (yIdx i) + embedPoly n (n + 1) (H₃ i) := by
        change aeval M₂ (τ₂.toFun (yIdx i)) = _
        rw [ops.blockUpperAuto_toFun, Fin.addCases_right, aeval_X]
        exact hM₂_y i
      change (F₂ (yIdx i) - X (yIdx i)).IsHomogeneous 3
      rw [hF₂_y, add_sub_cancel_left]
      exact isHomogeneous_rename_apply (Fin.castAdd (n + 1)) (homogeneousComponent_isHomogeneous 3 (F i))
    · fin_cases u
      have hF₂_t : F₂ (tIdx n) = tVar n := by
        change aeval M₂ (τ₂.toFun (tIdx n)) = _
        rw [ops.blockUpperAuto_toFun, Fin.addCases_right, aeval_X]
        exact hM₂_t
      change (F₂ (tIdx n) - tVar n).IsHomogeneous 3
      rw [hF₂_t, sub_self]
      exact isHomogeneous_zero (Fin (n + (n + 1))) ℂ 3

private lemma homogenize_isKeller {n : ℕ} {F : PolyMap n}
    (hkeller : IsKeller F) (hid : HasIdLinearPart F) (hdeg : ∀ i, (F i).totalDegree ≤ 3) :
    IsKeller (homogenizePhi F) := by
  let H₂ : Fin n → MvPolynomial (Fin n) ℂ := fun i => homogeneousComponent 2 (F i)
  let H₃ : Fin n → MvPolynomial (Fin n) ℂ := fun i => homogeneousComponent 3 (F i)
  have hF_decomp : ∀ i, F i = X i + H₂ i + H₃ i := fun i => homogeneous_decomp_le3 hid hdeg i
  unfold IsKeller
  change (jacMat (homogenizePhi F)).det = 1
  let M_blk := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (jacMat (homogenizePhi F))
  have hdet_eq : (jacMat (homogenizePhi F)).det = M_blk.det :=
    (Matrix.det_reindex_self finSumFinEquiv.symm (jacMat (homogenizePhi F))).symm
  rw [hdet_eq]
  let B : Matrix (Fin n) (Fin (n + 1)) (MvPolynomial (Fin (n + (n + 1))) ℂ) :=
    Matrix.of fun i b => pderiv (Fin.natAdd n b) (homogenizePhi F (xIdx i))
  have hM_blk : M_blk = Matrix.fromBlocks ((jacMat F).map (scaleT n).toRingHom) B 0 1 := by
    apply Matrix.ext
    rintro (i | b) (j | b')
    · simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, jacMat,
        Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change pderiv (xIdx j) (homogenizePhi F (xIdx i)) = scaleT n (pderiv j (F i))
      have hdt : pderiv (xIdx j) (tVar n) = 0 := by
        rw [tVar, pderiv_X, Pi.single_eq_of_ne (Ne.symm (xIdx_ne_tIdx j))]
      have hdt2 : pderiv (xIdx j) (tVar n ^ 2) = 0 := by
        rw [pow_two, Derivation.leibniz, hdt]
        simp
      have hp_lhs : pderiv (xIdx j) (homogenizePhi F (xIdx i)) =
          pderiv (xIdx j) (X (xIdx i)) +
            tVar n * embedPoly n (n + 1) (pderiv j (H₂ i)) +
            tVar n ^ 2 * embedPoly n (n + 1) (pderiv j (H₃ i)) := by
        simp only [homogenizePhi, xIdx, Fin.addCases_left, map_add, Derivation.leibniz, hdt, hdt2,
          smul_eq_mul]
        rw [embedPoly, pderiv_rename_apply (Fin.castAdd_injective n (n + 1)),
          pderiv_rename_apply (Fin.castAdd_injective n (n + 1))]
        ring
      rw [hp_lhs, hF_decomp i, map_add, map_add, map_add, map_add]
      have hterm0 : pderiv (xIdx j) (X (xIdx i) : MvPolynomial (Fin (n + (n + 1))) ℂ) =
          scaleT n (pderiv j (X i)) := by
        simp only [pderiv_X]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : xIdx i ≠ xIdx j := fun heq => hij (Fin.castAdd_injective n (n + 1) heq)
          rw [Pi.single_eq_of_ne hij 1, Pi.single_eq_of_ne hne 1, map_zero]
      have hterm2 : tVar n * embedPoly n (n + 1) (pderiv j (H₂ i)) =
          scaleT n (pderiv j (H₂ i)) := by
        have h := aeval_const_mul_X_of_isHomogeneous (tVar n) (Fin.castAdd (n + 1))
          (isHomogeneous_pderiv (homogeneousComponent_isHomogeneous 2 (F i)) j)
        rw [pow_one] at h
        exact h.symm
      have hterm3 : tVar n ^ 2 * embedPoly n (n + 1) (pderiv j (H₃ i)) =
          scaleT n (pderiv j (H₃ i)) := by
        have h := aeval_const_mul_X_of_isHomogeneous (tVar n) (Fin.castAdd (n + 1))
          (isHomogeneous_pderiv (homogeneousComponent_isHomogeneous 3 (F i)) j)
        exact h.symm
      rw [hterm0, hterm2, hterm3]
    · simp [M_blk, B, jacMat, xIdx]
    · simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, jacMat, Matrix.of_apply, homogenizePhi, Fin.addCases_right, pderiv_X]
      have hne : Fin.natAdd n b ≠ Fin.castAdd (n + 1) j := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      exact Pi.single_eq_of_ne hne 1
    · simp only [M_blk, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, jacMat,
        Matrix.of_apply, homogenizePhi, Fin.addCases_right, pderiv_X]
      by_cases hbb : b = b'
      · subst hbb; simp
      · have hne : Fin.natAdd n b ≠ Fin.natAdd n b' :=
          fun heq => hbb (Fin.natAdd_injective (n + 1) n heq)
        simp [hbb, hne]
  rw [hM_blk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  change ((scaleT n).toRingHom.mapMatrix (jacMat F)).det = 1
  rw [← RingHom.map_det]
  have hF_det : (jacMat F).det = 1 := hkeller
  rw [hF_det, map_one]

private lemma homogenize_not_isFiniteOverDivisor {n : ℕ} {F : PolyMap n}
    {g : MvPolynomial (Fin n) ℂ}
    (h : GoodBadKeller n F g) (hdeg : ∀ i, (F i).totalDegree ≤ 3)
    (hg_mid_irred : Irreducible (scaleT n g)) :
    ¬ IsFiniteOverDivisor (homogenizePhi F) (scaleT n g) := by
  let H₂ : Fin n → MvPolynomial (Fin n) ℂ := fun i => homogeneousComponent 2 (F i)
  let H₃ : Fin n → MvPolynomial (Fin n) ℂ := fun i => homogeneousComponent 3 (F i)
  have hF_decomp : ∀ i, F i = X i + H₂ i + H₃ i := fun i => homogeneous_decomp_le3 h.2.1 hdeg i
  intro hfin
  apply h.1.2.2
  intro k
  obtain ⟨P, hndvdL, hevalP⟩ := hfin (xIdx k)
  let L := P.leadingCoeff
  let D := L.totalDegree
  let M := unscale D L
  have hM_ndvd : ¬ embedPoly n (n + 1) g ∣ M := by
    intro hdvdM
    obtain ⟨Q, hQ⟩ := hdvdM
    have hdiv_tL : scaleT n g ∣ tVar n ^ D * L := by
      refine ⟨scaleTExt n Q, ?_⟩
      calc tVar n ^ D * L = scaleTExt n M := (scaleTExt_unscale (le_rfl : L.totalDegree ≤ D)).symm
        _ = scaleTExt n (embedPoly n (n + 1) g * Q) := by rw [hQ]
        _ = scaleT n g * scaleTExt n Q := by rw [map_mul, scaleTExt_embedPoly]
    have hprime_gmid : Prime (scaleT n g) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_mid_irred
    rcases hprime_gmid.dvd_or_dvd hdiv_tL with hdiv_tpow | hdiv_L
    · have hdiv_t : scaleT n g ∣ tVar n := hprime_gmid.dvd_of_dvd_pow hdiv_tpow
      obtain ⟨R, hR⟩ := hdiv_t
      have hzt : zeroVar (tIdx n) (tVar n) = 0 := by rw [zeroVar, tVar, aeval_X, if_pos rfl]
      have hz := congrArg (zeroVar (tIdx n)) hR
      rw [hzt, map_mul, zeroVar_tIdx_scaleT] at hz
      have hzR : zeroVar (tIdx n) R = 0 := by
        rcases mul_eq_zero.mp hz.symm with hc | hr
        · exact (h.2.2 (C_eq_zero.mp hc)).elim
        · exact hr
      obtain ⟨R', rfl⟩ := (X_dvd_iff_zeroVar_eq_zero (tIdx n) R).mpr hzR
      have hu : scaleT n g * R' = 1 := by
        apply mul_left_cancel₀ (X_ne_zero (tIdx n))
        calc tVar n * (scaleT n g * R') = scaleT n g * (tVar n * R') := by ring
          _ = tVar n := hR.symm
          _ = tVar n * 1 := (mul_one _).symm
      exact hg_mid_irred.not_isUnit (isUnit_iff_exists_inv.mpr ⟨R', hu⟩)
    · exact hndvdL hdiv_L
  obtain ⟨y₀, lam, hlam, hspec_ndvd⟩ := exists_specialize_not_dvd hM_ndvd
  let ψ : MvPolynomial (Fin (n + (n + 1))) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    aeval (Fin.addCases (fun i : Fin n => C lam⁻¹ * X i)
      (Fin.addCases (fun i : Fin n => C (y₀ i)) (fun _ : Fin 1 => C lam)))
  have hψt : ψ (tVar n) = C lam := by simp [ψ, tVar, tIdx]
  have hψ_ndvd : ¬ g ∣ ψ L := by
    intro hdvd
    apply hspec_ndvd
    have hcomp_hom : ψ.comp (scaleTExt n) =
        aeval (Fin.addCases (fun i : Fin n => X i)
          (Fin.addCases (fun i : Fin n => C (y₀ i)) (fun _ : Fin 1 => C lam))) := by
      apply algHom_ext
      intro j
      simp only [AlgHom.comp_apply, aeval_X]
      refine Fin.addCases (fun i => ?_) (fun b => ?_) j
      · simp only [scaleTExt, Fin.addCases_left, aeval_X, map_mul, hψt]
        have hψx : ψ (X (xIdx i)) = C lam⁻¹ * X i := by simp [ψ, xIdx]
        rw [hψx, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_mul]
      · refine Fin.addCases (fun i => ?_) (fun u => ?_) b
        · simp [scaleTExt, ψ]
        · fin_cases u
          simp [scaleTExt, ψ]
    have hcomp_M : ψ (scaleTExt n M) =
        aeval (Fin.addCases (fun i : Fin n => X i)
          (Fin.addCases (fun i : Fin n => C (y₀ i)) (fun _ : Fin 1 => C lam))) M :=
      AlgHom.congr_fun hcomp_hom M
    rw [← hcomp_M, scaleTExt_unscale (le_rfl : L.totalDegree ≤ D), map_mul, map_pow, hψt]
    exact dvd_mul_of_dvd_right hdvd _
  have hψ_Φ : ψ.comp (aeval (homogenizePhi F)) = (aeval F).comp ψ := by
    apply algHom_ext
    intro j
    simp only [AlgHom.comp_apply, aeval_X]
    refine Fin.addCases (fun i => ?_) (fun b => ?_) j
    · have hψ_emb : ∀ (q : MvPolynomial (Fin n) ℂ) (d : ℕ), q.IsHomogeneous d →
          ψ (embedPoly n (n + 1) q) = C (lam⁻¹ ^ d) * q := by
        intro q d hq
        have h1 : ψ (embedPoly n (n + 1) q) = aeval (fun r : Fin n => C lam⁻¹ * X r) q := by
          simp only [ψ, embedPoly, aeval_rename]
          congr 1
          ext r
          simp
        have h2 := aeval_const_mul_X_of_isHomogeneous (C lam⁻¹) id hq
        rw [rename_id, AlgHom.id_apply, ← map_pow] at h2
        rw [h1]
        exact h2
      have hψx : ψ (X (xIdx i)) = C lam⁻¹ * X i := by simp [ψ, xIdx]
      simp only [homogenizePhi, xIdx, Fin.addCases_left, map_add, map_mul, map_pow, hψx, hψt]
      rw [hψ_emb (H₂ i) 2 (homogeneousComponent_isHomogeneous 2 (F i)),
        hψ_emb (H₃ i) 3 (homogeneousComponent_isHomogeneous 3 (F i))]
      have hc2 : C lam * (C (lam⁻¹ ^ 2) * H₂ i) = C lam⁻¹ * H₂ i := by
        rw [← mul_assoc, ← map_mul]
        congr 2
        field_simp [hlam]
      have hc3 : C lam ^ 2 * (C (lam⁻¹ ^ 3) * H₃ i) = C lam⁻¹ * H₃ i := by
        rw [← map_pow, ← mul_assoc, ← map_mul]
        congr 2
        field_simp [hlam]
      rw [hc2, hc3, aeval_C, algebraMap_eq, aeval_X, hF_decomp i]
      ring
    · refine Fin.addCases (fun i => ?_) (fun u => ?_) b
      · simp [homogenizePhi, ψ]
      · fin_cases u
        simp [homogenizePhi, ψ]
  let P₁ : Polynomial (MvPolynomial (Fin n) ℂ) := P.map ψ.toRingHom
  let Q : Polynomial (MvPolynomial (Fin n) ℂ) := P₁.comp (Polynomial.C (C lam⁻¹) * Polynomial.X)
  refine ⟨Q, ?_, ?_⟩
  · have hψL_ne : ψ L ≠ 0 := by
      intro h0
      apply hψ_ndvd
      rw [h0]
      exact dvd_zero g
    have hP₁_lc : P₁.leadingCoeff = ψ L :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ.toRingHom hψL_ne
    have hP₁_deg : P₁.natDegree = P.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ.toRingHom hψL_ne
    have hlin_deg : (Polynomial.C (C lam⁻¹ : MvPolynomial (Fin n) ℂ) * Polynomial.X).natDegree = 1 := by
      have hne : (C lam⁻¹ : MvPolynomial (Fin n) ℂ) ≠ 0 := by
        intro h0
        exact inv_ne_zero hlam (C_eq_zero.mp h0)
      rw [Polynomial.natDegree_C_mul_X _ hne]
    have hlin_lc : (Polynomial.C (C lam⁻¹ : MvPolynomial (Fin n) ℂ) * Polynomial.X).leadingCoeff = C lam⁻¹ := by
      rw [Polynomial.leadingCoeff, hlin_deg, Polynomial.coeff_C_mul_X]
      simp
    have hQ_lc : Q.leadingCoeff = ψ L * (C lam⁻¹) ^ P.natDegree := by
      dsimp only [Q]
      rw [Polynomial.leadingCoeff_comp
        (by omega : (Polynomial.C (C lam⁻¹ : MvPolynomial (Fin n) ℂ) * Polynomial.X).natDegree ≠ 0)]
      rw [hP₁_lc, hP₁_deg, hlin_lc]
    intro hdvdQ
    rw [hQ_lc] at hdvdQ
    apply hψ_ndvd
    obtain ⟨r, hr⟩ := hdvdQ
    refine ⟨r * C (lam ^ P.natDegree), ?_⟩
    calc ψ L = ψ L * (C lam⁻¹ ^ P.natDegree * C (lam ^ P.natDegree)) := by
          rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hlam, one_pow, map_one, mul_one]
      _ = (ψ L * C lam⁻¹ ^ P.natDegree) * C (lam ^ P.natDegree) := by ring
      _ = g * (r * C (lam ^ P.natDegree)) := by rw [hr]; ring
  · have h1 : (P₁.map (aeval F).toRingHom).eval (C lam⁻¹ * X k) = 0 := by
      have hz := congrArg ψ.toRingHom hevalP
      rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at hz
      have hring : ψ.toRingHom.comp (aeval (homogenizePhi F)).toRingHom =
          (aeval F).toRingHom.comp ψ.toRingHom :=
        congrArg AlgHom.toRingHom hψ_Φ
      have hψxk : ψ.toRingHom (X (xIdx k)) = C lam⁻¹ * X k := by simp [ψ, xIdx]
      rw [hring, hψxk, ← Polynomial.eval_map, ← Polynomial.map_map] at hz
      exact hz
    dsimp only [Q]
    rw [Polynomial.map_comp, Polynomial.eval_comp]
    have hlin : ((Polynomial.C (C lam⁻¹ : MvPolynomial (Fin n) ℂ) * Polynomial.X).map
        (aeval F).toRingHom).eval (X k) = C lam⁻¹ * X k := by
      simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hlin]
    exact h1

theorem bcw_homogenize_cubic (ops : Part1Ops) {n : ℕ} {F : PolyMap n}
    {g : MvPolynomial (Fin n) ℂ} (h : GoodBadKeller n F g)
    (hdeg : ∀ i, (F i).totalDegree ≤ 3) :
    ∃ (n₂ : ℕ) (F₂ : PolyMap n₂) (g₂ : MvPolynomial (Fin n₂) ℂ),
      BadKeller n₂ F₂ g₂ ∧ IsCubicHomogeneous F₂ := by
  let H₃ : Fin n → MvPolynomial (Fin n) ℂ := fun i => homogeneousComponent 3 (F i)
  let τ₁ : UnimodularAuto (n + (n + 1)) :=
    ops.blockLowerAuto n (n + 1) (Fin.addCases H₃ (fun _ => 0))
  let τ₂ : UnimodularAuto (n + (n + 1)) :=
    ops.blockUpperAuto n (n + 1) (fun i => -(X (Fin.natAdd n 0) ^ 2 * X (Fin.castAdd 1 i)))
  let F₂ : PolyMap (n + (n + 1)) := compMap τ₂.toFun (compMap (homogenizePhi F) τ₁.toFun)
  let g₂ : MvPolynomial (Fin (n + (n + 1))) ℂ := aeval τ₂.invFun (scaleT n g)
  have hΦ_keller : IsKeller (homogenizePhi F) := homogenize_isKeller h.1.1 h.2.1 hdeg
  have hg_mid_irred : Irreducible (scaleT n g) := irreducible_scaleT h.1.2.1 h.2.2
  have hΦ_not_fin : ¬ IsFiniteOverDivisor (homogenizePhi F) (scaleT n g) :=
    homogenize_not_isFiniteOverDivisor h hdeg hg_mid_irred
  have hΦ_bad : BadKeller (n + (n + 1)) (homogenizePhi F) (scaleT n g) :=
    ⟨hΦ_keller, hg_mid_irred, hΦ_not_fin⟩
  exact ⟨n + (n + 1), F₂, g₂, ops.badKeller_left_right τ₂ τ₁ hΦ_bad, homogenize_isCubic ops F⟩


end Part3

namespace Part4

structure Part4Ops where
  badKeller_left_right : ∀ {n : ℕ} {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ}
      (α β : UnimodularAuto n), BadKeller n F g →
      BadKeller n (compMap α.toFun (compMap F β.toFun)) (aeval α.invFun g)
  badKeller_stabilize : ∀ {n : ℕ} (m : ℕ) {F : PolyMap n} {g : MvPolynomial (Fin n) ℂ},
      BadKeller n F g → BadKeller (n + m) (stabilizeMap m F) (embedPoly n m g)
  blockLowerAuto : ∀ (n m : ℕ), (Fin m → MvPolynomial (Fin n) ℂ) → UnimodularAuto (n + m)
  blockLowerAuto_toFun : ∀ n m H i, (blockLowerAuto n m H).toFun i =
      Fin.addCases (fun a => X (Fin.castAdd m a))
        (fun b => X (Fin.natAdd n b) + embedPoly n m (H b)) i
  blockLowerAuto_invFun : ∀ n m H i, (blockLowerAuto n m H).invFun i =
      Fin.addCases (fun a => X (Fin.castAdd m a))
        (fun b => X (Fin.natAdd n b) - embedPoly n m (H b)) i
  blockUpperAuto : ∀ (n m : ℕ), (Fin n → MvPolynomial (Fin m) ℂ) → UnimodularAuto (n + m)
  blockUpperAuto_toFun : ∀ n m H i, (blockUpperAuto n m H).toFun i =
      Fin.addCases (fun a => X (Fin.castAdd m a) + rename (Fin.natAdd n) (H a))
        (fun b => X (Fin.natAdd n b)) i
  blockUpperAuto_invFun : ∀ n m H i, (blockUpperAuto n m H).invFun i =
      Fin.addCases (fun a => X (Fin.castAdd m a) - rename (Fin.natAdd n) (H a))
        (fun b => X (Fin.natAdd n b)) i
  auto_symm : ∀ {n : ℕ}, UnimodularAuto n → UnimodularAuto n
  auto_symm_toFun : ∀ {n : ℕ} (α : UnimodularAuto n), (auto_symm α).toFun = α.invFun
  auto_trans : ∀ {n : ℕ}, UnimodularAuto n → UnimodularAuto n → UnimodularAuto n
  auto_trans_toFun : ∀ {n : ℕ} (α β : UnimodularAuto n),
      (auto_trans α β).toFun = compMap α.toFun β.toFun

lemma cubic_monomial_as_cubes {n : ℕ} (a b c : Fin n) :
    (X a * X b * X c : MvPolynomial (Fin n) ℂ) =
      C (1 / 6 : ℂ) *
        ((X a + X b + X c) ^ 3 - (X a + X b) ^ 3 - (X a + X c) ^ 3 - (X b + X c) ^ 3 +
          X a ^ 3 + X b ^ 3 + X c ^ 3) := by
  have h6 : C (1 / 6 : ℂ) * (6 : MvPolynomial (Fin n) ℂ) = 1 := by
    rw [← map_ofNat C 6, ← C_mul]
    norm_num
  have hpoly :
      (X a + X b + X c : MvPolynomial (Fin n) ℂ) ^ 3 - (X a + X b) ^ 3 - (X a + X c) ^ 3 -
        (X b + X c) ^ 3 + X a ^ 3 + X b ^ 3 + X c ^ 3 =
      (6 : MvPolynomial (Fin n) ℂ) * (X a * X b * X c) := by
    ring
  rw [hpoly, ← mul_assoc, h6, one_mul]

private lemma finsupp_sum_eq_zero_iff {n : ℕ} (d : Fin n →₀ ℕ) :
    d.sum (fun _ e => e) = 0 ↔ d = 0 := by
  constructor
  · intro h
    ext i
    by_cases h0 : d i = 0
    · exact h0
    · have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr h0
      have hle : d i ≤ d.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hmem
      omega
  · rintro rfl
    simp

private lemma finsupp_peel_one {n k : ℕ} (d : Fin n →₀ ℕ)
    (hd : d.sum (fun _ e => e) = k + 1) :
    ∃ (a : Fin n) (d' : Fin n →₀ ℕ),
      d = d' + Finsupp.single a 1 ∧ d'.sum (fun _ e => e) = k := by
  have hne : d ≠ 0 := by
    intro h0
    rw [h0] at hd
    simp at hd
  have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨a, ha⟩ := hsupp
  have hda : 1 ≤ d a := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
  have heq : d - Finsupp.single a 1 + Finsupp.single a 1 = d := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hj
    · subst hj
      omega
    · omega
  refine ⟨a, d - Finsupp.single a 1, heq.symm, ?_⟩
  have hsum :
      (d - Finsupp.single a 1 + Finsupp.single a 1).sum (fun _ e => e) =
        (d - Finsupp.single a 1).sum (fun _ e => e) + (Finsupp.single a 1).sum (fun _ e => e) :=
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  rw [heq, hd, Finsupp.sum_single_index rfl] at hsum
  omega

private lemma finsupp_degree_three_decomp {n : ℕ} (d : Fin n →₀ ℕ)
    (hd : d.sum (fun _ e => e) = 3) :
    ∃ a b c : Fin n,
      d = Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 := by
  obtain ⟨c, d2, rfl, hd2⟩ := finsupp_peel_one d hd
  obtain ⟨b, d1, rfl, hd1⟩ := finsupp_peel_one d2 hd2
  obtain ⟨a, d0, rfl, hd0⟩ := finsupp_peel_one d1 hd1
  rw [(finsupp_sum_eq_zero_iff d0).mp hd0, zero_add]
  exact ⟨a, b, c, rfl⟩

private lemma monomial_triple {n : ℕ} (a b c : Fin n) :
    (monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ) :
      MvPolynomial (Fin n) ℂ) = X a * X b * X c := by
  simp only [X, monomial_mul, one_mul]

private def stdBasisVec {n : ℕ} (a j : Fin n) : ℂ :=
  if j = a then 1 else 0

private noncomputable def sevenWeights : Fin 7 → ℂ
  | ⟨0, _⟩ => 1 / 6
  | ⟨1, _⟩ => -(1 / 6)
  | ⟨2, _⟩ => -(1 / 6)
  | ⟨3, _⟩ => -(1 / 6)
  | ⟨4, _⟩ => 1 / 6
  | ⟨5, _⟩ => 1 / 6
  | ⟨6, _⟩ => 1 / 6

private def sevenCoeffs {n : ℕ} (a b c : Fin n) : Fin 7 → Fin n → ℂ
  | ⟨0, _⟩ => fun j => stdBasisVec a j + stdBasisVec b j + stdBasisVec c j
  | ⟨1, _⟩ => fun j => stdBasisVec a j + stdBasisVec b j
  | ⟨2, _⟩ => fun j => stdBasisVec a j + stdBasisVec c j
  | ⟨3, _⟩ => fun j => stdBasisVec b j + stdBasisVec c j
  | ⟨4, _⟩ => fun j => stdBasisVec a j
  | ⟨5, _⟩ => fun j => stdBasisVec b j
  | ⟨6, _⟩ => fun j => stdBasisVec c j

private lemma sum_stdBasisVec {n : ℕ} (a : Fin n) :
    (∑ j : Fin n, C (stdBasisVec a j) * X j : MvPolynomial (Fin n) ℂ) = X a := by
  simp [stdBasisVec]

private lemma triple_as_seven_cubes {n : ℕ} (a b c : Fin n) :
    (X a * X b * X c : MvPolynomial (Fin n) ℂ) =
      ∑ k : Fin 7, C (sevenWeights k) * (∑ j : Fin n, C (sevenCoeffs a b c k j) * X j) ^ 3 := by
  rw [Fin.sum_univ_seven]
  simp only [sevenWeights, sevenCoeffs, C_add, add_mul, Finset.sum_add_distrib, sum_stdBasisVec]
  rw [cubic_monomial_as_cubes]
  simp only [C_neg]
  ring

theorem cubic_homogeneous_as_sum_cubes {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) ℂ) (hH : ∀ i, (H i).IsHomogeneous 3) :
    ∃ (m : ℕ) (B : Matrix (Fin n) (Fin m) ℂ) (Cmat : Matrix (Fin m) (Fin n) ℂ),
      ∀ i : Fin n, H i = ∑ r : Fin m, C (B i r) * (∑ j : Fin n, C (Cmat r j) * X j) ^ 3 := by
  classical
  let toDeg : Fin n × Fin n × Fin n → (Fin n →₀ ℕ) :=
    fun t => Finsupp.single t.1 1 + Finsupp.single t.2.1 1 + Finsupp.single t.2.2 1
  let D : Finset (Fin n →₀ ℕ) := Finset.univ.image toDeg
  have hsub : ∀ i : Fin n, (H i).support ⊆ D := by
    intro i d hd
    have hdeg : d.sum (fun _ e => e) = 3 := by
      have h3 := hH i (mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply] using h3
    obtain ⟨a, b, c, rfl⟩ := finsupp_degree_three_decomp d hdeg
    exact Finset.mem_image.mpr ⟨(a, b, c), Finset.mem_univ _, rfl⟩
  let pick : {d // d ∈ D} → Fin n × Fin n × Fin n :=
    fun d => Classical.choose (Finset.mem_image.mp d.2)
  have hpick : ∀ d : {d // d ∈ D}, toDeg (pick d) = d.1 :=
    fun d => (Classical.choose_spec (Finset.mem_image.mp d.2)).2
  let e : ({d // d ∈ D} × Fin 7) ≃ Fin (Fintype.card ({d // d ∈ D} × Fin 7)) :=
    Fintype.equivFin ({d // d ∈ D} × Fin 7)
  let m : ℕ := Fintype.card ({d // d ∈ D} × Fin 7)
  let B : Matrix (Fin n) (Fin m) ℂ :=
    Matrix.of fun i r => coeff (e.symm r).1.1 (H i) * sevenWeights (e.symm r).2
  let Cmat : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun r j =>
      let t := pick (e.symm r).1
      sevenCoeffs t.1 t.2.1 t.2.2 (e.symm r).2 j
  refine ⟨m, B, Cmat, fun i => ?_⟩
  let term : ({d // d ∈ D} × Fin 7) → MvPolynomial (Fin n) ℂ := fun p =>
    C (coeff p.1.1 (H i) * sevenWeights p.2) *
      (∑ j : Fin n,
        C (sevenCoeffs (pick p.1).1 (pick p.1).2.1 (pick p.1).2.2 p.2 j) * X j) ^ 3
  calc
    H i = ∑ d ∈ (H i).support, monomial d (coeff d (H i)) := (H i).as_sum
    _ = ∑ d ∈ (H i).support, C (coeff d (H i)) * monomial d 1 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [C_mul_monomial, mul_one]
    _ = ∑ d ∈ D, C (coeff d (H i)) * monomial d 1 := by
          refine Finset.sum_subset (hsub i) fun d _ hdnot => ?_
          have hcoeff : coeff d (H i) = 0 := by
            by_contra hne
            exact hdnot (mem_support_iff.mpr hne)
          rw [hcoeff, map_zero, zero_mul]
    _ = ∑ d : {d // d ∈ D}, C (coeff d.1 (H i)) * monomial d.1 1 :=
          (Finset.sum_coe_sort D (fun d => C (coeff d (H i)) * monomial d 1)).symm
    _ = ∑ d : {d // d ∈ D}, ∑ k : Fin 7, term (d, k) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          conv_lhs => rw [← hpick d]
          rw [monomial_triple, triple_as_seven_cubes, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [term, ← mul_assoc, ← C_mul, hpick d]
    _ = ∑ p : {d // d ∈ D} × Fin 7, term p := (Fintype.sum_prod_type term).symm
    _ = ∑ r : Fin m, term (e.symm r) := (Equiv.sum_comp e.symm term).symm
    _ = ∑ r : Fin m, C (B i r) * (∑ j : Fin n, C (Cmat r j) * X j) ^ 3 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rfl

theorem druzkowski_linearize (ops : Part4Ops) {n : ℕ} {F : PolyMap n}
    {g : MvPolynomial (Fin n) ℂ}
    (hBad : BadKeller n F g) (hCub : IsCubicHomogeneous F) :
    ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (g₃ : MvPolynomial (Fin N) ℂ),
      BadKeller N (cubicLinearMap A) g₃ := by
  obtain ⟨m, B, Cmat, hH⟩ := cubic_homogeneous_as_sum_cubes (fun i => F i - X i) hCub
  have hF : ∀ i : Fin n,
      F i = X i + ∑ r : Fin m, C (B i r) * (∑ j : Fin n, C (Cmat r j) * X j) ^ 3 := by
    intro i
    exact eq_add_of_sub_eq' (hH i)
  let A : Matrix (Fin (n + m)) (Fin (n + m)) ℂ :=
    Matrix.of fun i k =>
      Fin.addCases
        (fun _ => (0 : ℂ))
        (fun r => Fin.addCases (fun j => Cmat r j) (fun s => (Cmat * B) r s) k)
        i
  let L : Fin m → MvPolynomial (Fin (n + m)) ℂ := fun r =>
    (∑ j : Fin n, C (Cmat r j) * X (Fin.castAdd m j)) +
    (∑ s : Fin m, C ((Cmat * B) r s) * X (Fin.natAdd n s))
  have hA_left : ∀ a : Fin n, cubicLinearMap A (Fin.castAdd m a) = X (Fin.castAdd m a) := by
    intro a
    simp [cubicLinearMap, A]
  have hA_right : ∀ r : Fin m,
      cubicLinearMap A (Fin.natAdd n r) = X (Fin.natAdd n r) + (L r) ^ 3 := by
    intro r
    simp only [cubicLinearMap, L]
    congr 2
    rw [Fin.sum_univ_add]
    simp [A]
  let U : Fin n → MvPolynomial (Fin m) ℂ := fun i => - ∑ r : Fin m, C (B i r) * X r
  let V : Fin m → MvPolynomial (Fin n) ℂ := fun r => (∑ j : Fin n, C (Cmat r j) * X j) ^ 3
  let σ : UnimodularAuto (n + m) := ops.blockUpperAuto n m U
  let τ : UnimodularAuto (n + m) := ops.blockLowerAuto n m V
  let β : UnimodularAuto (n + m) := ops.auto_trans τ (ops.auto_symm σ)
  have hσ_to_left : ∀ a : Fin n,
      σ.toFun (Fin.castAdd m a) =
        X (Fin.castAdd m a) - ∑ r : Fin m, C (B a r) * X (Fin.natAdd n r) := by
    intro a
    rw [ops.blockUpperAuto_toFun]
    simp [U, sub_eq_add_neg]
  have hσ_to_right : ∀ r : Fin m, σ.toFun (Fin.natAdd n r) = X (Fin.natAdd n r) := by
    intro r
    rw [ops.blockUpperAuto_toFun]
    simp
  have hσ_inv_left : ∀ a : Fin n,
      σ.invFun (Fin.castAdd m a) =
        X (Fin.castAdd m a) + ∑ r : Fin m, C (B a r) * X (Fin.natAdd n r) := by
    intro a
    rw [ops.blockUpperAuto_invFun]
    simp [U]
  have hσ_inv_right : ∀ r : Fin m, σ.invFun (Fin.natAdd n r) = X (Fin.natAdd n r) := by
    intro r
    rw [ops.blockUpperAuto_invFun]
    simp
  have hτ_to_left : ∀ a : Fin n, τ.toFun (Fin.castAdd m a) = X (Fin.castAdd m a) := by
    intro a
    rw [ops.blockLowerAuto_toFun]
    simp
  have hτ_to_right : ∀ r : Fin m,
      τ.toFun (Fin.natAdd n r) =
        X (Fin.natAdd n r) + (∑ j : Fin n, C (Cmat r j) * X (Fin.castAdd m j)) ^ 3 := by
    intro r
    rw [ops.blockLowerAuto_toFun]
    simp [V, embedPoly]
  have hLin : ∀ r : Fin m,
      (∑ j : Fin n, C (Cmat r j) * σ.invFun (Fin.castAdd m j)) = L r := by
    intro r
    simp only [hσ_inv_left, mul_add, Finset.sum_add_distrib, L]
    congr 1
    calc
      ∑ j : Fin n, C (Cmat r j) * ∑ s : Fin m, C (B j s) * X (Fin.natAdd n s)
          = ∑ j : Fin n, ∑ s : Fin m, C (Cmat r j) * (C (B j s) * X (Fin.natAdd n s)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      _ = ∑ s : Fin m, ∑ j : Fin n, C (Cmat r j) * (C (B j s) * X (Fin.natAdd n s)) :=
            Finset.sum_comm
      _ = ∑ s : Fin m, C ((Cmat * B) r s) * X (Fin.natAdd n s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [C_mul, mul_assoc]
  have hβ_toFun : β.toFun = compMap τ.toFun σ.invFun := by
    rw [ops.auto_trans_toFun, ops.auto_symm_toFun]
  have hβ_left : ∀ a : Fin n, β.toFun (Fin.castAdd m a) = σ.invFun (Fin.castAdd m a) := by
    intro a
    rw [hβ_toFun, compMap, hτ_to_left, aeval_X]
  have hβ_right : ∀ r : Fin m, β.toFun (Fin.natAdd n r) = X (Fin.natAdd n r) + (L r) ^ 3 := by
    intro r
    rw [hβ_toFun, compMap, hτ_to_right]
    simp only [map_add, map_pow, map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_eq_C_mul, mul_one]
    rw [hσ_inv_right, hLin]
  let M : PolyMap (n + m) := compMap (stabilizeMap m F) β.toFun
  have hM_left : ∀ a : Fin n,
      M (Fin.castAdd m a) =
        X (Fin.castAdd m a) +
          (∑ r : Fin m, C (B a r) * X (Fin.natAdd n r)) +
          ∑ r : Fin m, C (B a r) * (L r) ^ 3 := by
    intro a
    change aeval β.toFun (stabilizeMap m F (Fin.castAdd m a)) = _
    simp only [stabilizeMap, Fin.addCases_left, embedPoly, hF a, map_add, map_sum, map_mul,
      map_pow, rename_X, rename_C, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_eq_C_mul, mul_one]
    simp only [hβ_left, hLin]
    rw [hσ_inv_left]
  have hM_right : ∀ r : Fin m, M (Fin.natAdd n r) = X (Fin.natAdd n r) + (L r) ^ 3 := by
    intro r
    change aeval β.toFun (stabilizeMap m F (Fin.natAdd n r)) = _
    simp only [stabilizeMap, Fin.addCases_right, aeval_X]
    exact hβ_right r
  have hEq : compMap σ.toFun (compMap (stabilizeMap m F) β.toFun) = cubicLinearMap A := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun r => ?_) i
    · change aeval M (σ.toFun (Fin.castAdd m a)) = cubicLinearMap A (Fin.castAdd m a)
      rw [hσ_to_left, hA_left]
      simp only [map_sub, map_sum, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_eq_C_mul, mul_one]
      rw [hM_left]
      simp only [hM_right, mul_add, Finset.sum_add_distrib]
      ring
    · change aeval M (σ.toFun (Fin.natAdd n r)) = cubicLinearMap A (Fin.natAdd n r)
      rw [hσ_to_right, hA_right, aeval_X, hM_right]
  refine ⟨n + m, A, aeval σ.invFun (embedPoly n m g), ?_⟩
  rw [← hEq]
  exact ops.badKeller_left_right σ β (ops.badKeller_stabilize m hBad)


end Part4

namespace Assembly

private noncomputable def part1Ops : Part3.Part1Ops where
  isKeller_comp := isKeller_comp
  badKeller_left_right := badKeller_left_right
  badKeller_stabilize := badKeller_stabilize
  blockLowerAuto := blockLowerAuto
  blockLowerAuto_toFun := fun _ _ _ _ => rfl
  blockLowerAuto_invFun := fun _ _ _ _ => rfl
  blockUpperAuto := blockUpperAuto
  blockUpperAuto_toFun := fun _ _ _ _ => rfl
  blockUpperAuto_invFun := fun _ _ _ _ => rfl
  hasIdLinearPart_comp := hasIdLinearPart_comp
  hasIdLinearPart_stabilize := hasIdLinearPart_stabilize

private noncomputable def part4Ops : Part4.Part4Ops where
  badKeller_left_right := badKeller_left_right
  badKeller_stabilize := badKeller_stabilize
  blockLowerAuto := blockLowerAuto
  blockLowerAuto_toFun := fun _ _ _ _ => rfl
  blockLowerAuto_invFun := fun _ _ _ _ => rfl
  blockUpperAuto := blockUpperAuto
  blockUpperAuto_toFun := fun _ _ _ _ => rfl
  blockUpperAuto_invFun := fun _ _ _ _ => rfl
  auto_symm := UnimodularAuto.symm
  auto_symm_toFun := fun _ => rfl
  auto_trans := UnimodularAuto.trans
  auto_trans_toFun := fun _ _ => rfl

private def shiftPt : Fin 3 → ℂ := ![0, 0, 1]
private def shiftNeg : Fin 3 → ℂ := ![0, 0, -1]
private def matL : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(1 : ℂ), 0, 0], ![3, 1, 0], ![0, 0, 1]]
private def matLinv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![(1 : ℂ), 0, 0], ![-3, 1, 0], ![0, 0, 1]]

private lemma matLinv_det : matLinv.det = 1 := by
  simp [matLinv, Matrix.det_fin_three]

private lemma matL_mul_matLinv : matL * matLinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matL, matLinv, Matrix.mul_apply, Fin.sum_univ_three]

private lemma matLinv_mul_matL : matLinv * matL = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matL, matLinv, Matrix.mul_apply, Fin.sum_univ_three]

private lemma base_goodBadKeller :
    ∃ (F : PolyMap 3) (g : MvPolynomial (Fin 3) ℂ), GoodBadKeller 3 F g := by
  let β : UnimodularAuto 3 := affineAuto 1 1 (by simp) (by simp) (by simp) shiftPt
  let α : UnimodularAuto 3 :=
    affineAuto matLinv matL matLinv_det matL_mul_matLinv matLinv_mul_matL shiftNeg
  let F₀ : PolyMap 3 := compMap α.toFun (compMap Part2.alpogeG β.toFun)
  let g₀ : MvPolynomial (Fin 3) ℂ := aeval α.invFun Part2.alpogeH
  refine ⟨F₀, g₀, badKeller_left_right α β Part2.alpogeG_badKeller, ?_, ?_⟩
  · have hβ0 : (fun j => eval (0 : Fin 3 → ℂ) (β.toFun j)) = shiftPt := by
      funext j
      fin_cases j <;> simp [β, affineAuto, shiftPt, Fin.sum_univ_three]
    have hGβ0 : (fun j => eval (0 : Fin 3 → ℂ) (compMap Part2.alpogeG β.toFun j)) = shiftPt := by
      funext j
      rw [eval_zero_compMap, hβ0]
      exact Part2.alpogeG_eval_shift j
    constructor
    · intro i
      rw [eval_zero_compMap, hGβ0]
      fin_cases i <;> simp [α, affineAuto, matLinv, shiftPt, shiftNeg, Fin.sum_univ_three]
    · intro i j
      have hJ : jacMat F₀ =
          ((jacMat α.toFun).map (aeval (compMap Part2.alpogeG β.toFun))) *
          (((jacMat Part2.alpogeG).map (aeval β.toFun)) * jacMat β.toFun) := by
        change jacMat (compMap α.toFun (compMap Part2.alpogeG β.toFun)) = _
        rw [jacMat_comp, jacMat_comp]
      have hJev : (jacMat F₀).map (eval (0 : Fin 3 → ℂ)) =
          ((jacMat α.toFun).map (eval shiftPt)) *
          (((jacMat Part2.alpogeG).map (eval shiftPt)) *
            ((jacMat β.toFun).map (eval (0 : Fin 3 → ℂ)))) := by
        rw [hJ]
        simp only [Matrix.map_mul]
        congr 1
        · ext a b
          simp only [Matrix.map_apply]
          rw [eval_aeval_polyMap, hGβ0]
        · congr 1
          ext a b
          simp only [Matrix.map_apply]
          rw [eval_aeval_polyMap, hβ0]
      have hJα : (jacMat α.toFun).map (eval shiftPt) = matLinv := by
        ext a b
        simp only [Matrix.map_apply, jacMat, Matrix.of_apply, α, affineAuto,
          map_add, map_sum, pderiv_C, add_zero, pderiv_C_mul, pderiv_X,
          map_mul, eval_C]
        fin_cases a <;> fin_cases b <;> simp [matLinv, Fin.sum_univ_three]
      have hJG : (jacMat Part2.alpogeG).map (eval shiftPt) = matL := by
        ext a b
        simp only [Matrix.map_apply, jacMat, Matrix.of_apply]
        exact Part2.alpogeG_jac_shift a b
      have hJβ : (jacMat β.toFun).map (eval (0 : Fin 3 → ℂ)) = 1 := by
        ext a b
        simp only [Matrix.map_apply, jacMat, Matrix.of_apply, β, affineAuto,
          map_add, map_sum, pderiv_C, add_zero, pderiv_C_mul, pderiv_X,
          map_mul, eval_C]
        fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply, Fin.sum_univ_three]
      rw [hJα, hJG, hJβ, mul_one, matLinv_mul_matL] at hJev
      have hij := congr_fun (congr_fun hJev i) j
      simpa [jacMat, Matrix.one_apply] using hij
  · have hα0 : (fun j => eval (0 : Fin 3 → ℂ) (α.invFun j)) = shiftPt := by
      funext j
      fin_cases j <;> simp [α, affineAuto, matL, shiftPt, shiftNeg, Fin.sum_univ_three]
    change eval (0 : Fin 3 → ℂ) (aeval α.invFun Part2.alpogeH) ≠ 0
    rw [eval_aeval_polyMap, hα0]
    change eval ![0, 0, 1] Part2.alpogeH ≠ 0
    rw [Part2.alpogeH_eval_shift]
    norm_num

theorem mo_168735_solution :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (g : MvPolynomial (Fin n) ℂ),
      IsKeller (cubicLinearMap A) ∧ Irreducible g ∧
        ¬ IsFiniteOverDivisor (cubicLinearMap A) g := by
  obtain ⟨F₀, g₀, hGood₀⟩ := base_goodBadKeller
  obtain ⟨n₁, F₁, g₁, hGood₁, hdeg₁⟩ := Part3.bcw_degree_reduce part1Ops hGood₀
  obtain ⟨n₂, F₂, g₂, hBad₂, hCub₂⟩ := Part3.bcw_homogenize_cubic part1Ops hGood₁ hdeg₁
  obtain ⟨N, A, g₃, hK, hI, hNF⟩ := Part4.druzkowski_linearize part4Ops hBad₂ hCub₂
  exact ⟨N, A, g₃, hK, hI, hNF⟩

end Assembly

end MO168735

theorem OMA.solution : type_of% @OMA.S_mo_168735.main :=
  MO168735.Assembly.mo_168735_solution
