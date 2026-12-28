import OMAStatements.S_mo_199606

-- Reduction mo-199606.R2: Fundamental group of projective hypersurface complements via the
-- Hopf C*-fibration central extension, abelianization degree rigidity, cyclic-center kernel
-- alignment, and low-dimensional / linear classification.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE LITERATURE'S EXACT STRUCTURAL DECOMPOSITION.
-- MathOverflow 199606 asks whether a zero-fixing ambient homeomorphism h : (C^n, X, 0) ~= (C^n, Y, 0)
-- between the affine cones X = f^{-1}(0), Y = g^{-1}(0) of irreducible homogeneous polynomials
-- f, g in C[x_1, ..., x_n] forces pi_1(CP^{n-1} \ X*) ~= pi_1(CP^{n-1} \ Y*).
-- Unlike R1 (which only isolates complex-linear equivalences L(X) = Y), this reduction exposes the
-- Hopf C*-bundle central extension governing the problem:
--   1 -> <zeta_X> -> pi_1(C^n \ X, v) -p_*-> pi_1(CP^{n-1} \ X*, p(v)) -> 1,
-- where zeta_X(t) = exp(2*pi*i*t) * v is the scalar S^1-fiber loop.
-- Because h restricts immediately to a homeomorphism h_aff : C^n \ X ~= C^n \ Y, we ALWAYS get a
-- group isomorphism Phi = (h_aff)_* : pi_1(C^n \ X, v) ~=* pi_1(C^n \ Y, h(v)). The entire open
-- problem therefore reduces to four orthogonal components:
-- 1. H1 (Hopf C*-bundle exactness, classical): for n >= 3, p_* : pi_1(C^n \ X, v) ->
--    pi_1(CP^{n-1} \ X*, p(v)) is surjective with kernel <zeta_X>.
-- 2. H2 (Abelianization & fiber degree, classical): for irreducible homogeneous f of degree d in
--    n >= 3 variables, H_1(C^n \ X; Z) ~= Z (kernel = commutator subgroup), and the abelianization
--    sends zeta_X to +-d (from f(e^{2*pi*i*t} v) = e^{2*pi*i*d*t} f(v)).
-- 3. H3 (Degree invariance — Zariski Multiplicity Conjecture for homogeneous cones, open in general):
--    a zero-fixing ambient homeomorphism h : (C^n, X, 0) ~= (C^n, Y, 0) forces deg(f) = deg(g).
--    (Proved for n = 3 and dim Sing(X) <= 2 by Zariski/Ephraim/Sampaio; open for high-dimensional
--    singular loci.)
-- 4. H4 (Non-cyclic center core, open): equal-degree pairs (n >= 3, d >= 2) whose affine complement
--    group pi_1(C^n \ X) has a non-cyclic center (e.g., Milnor fiber Euler characteristic 0 where
--    extra central elements obstruct automatic alignment of <zeta_X> and <zeta_Y>).
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- 1. Dimensions n = 0 (vacuous: C is a field), n = 1 (CP^0 is a subsingleton), and n = 2 (using
--    algebraic closure of C, every irreducible homogeneous polynomial in 2 variables has degree 1).
-- 2. Degree d = 1 in all dimensions n (any two nonzero linear forms are GL_n(C)-equivalent,
--    descending to a homeomorphism of projective complements).
-- 3. Explicit construction of the scalar fiber loop zeta_X(t) = exp(2*pi*i*t) * v and an
--    unconditional homotopy proof on the square [0,1]^2 that [zeta_X] lies in the center of
--    pi_1(C^n \ X, v).
-- 4. The cyclic-center kernel-alignment theorem: whenever pi_1(C^n \ X, v) has cyclic center and
--    deg(f) = deg(g), ANY isomorphism Phi : pi_1(C^n \ X, v) ~=* pi_1(C^n \ Y, h(v)) automatically
--    preserves the abelianization norm |phi(-)|, hence sends [zeta_X] to [zeta_Y]^{+-1}, hence
--    descends via QuotientGroup.congr to pi_1(CP^{n-1} \ X*) ~=* pi_1(CP^{n-1} \ Y*).

namespace OMA.R_mo_199606_R2

open MvPolynomial Topology
open OMA.S_mo_199606 (zeroSet projImage)

/-! ### Part 1: Basic homogeneity, degree positivity, and nonempty complements -/

private lemma homogeneous_eval_smul {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) (a : ℂ) (v : Fin n → ℂ) :
    eval (a • v) f = a ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  calc
    _ = f.coeff m * ((∏ i ∈ m.support, a ^ m i) * ∏ i ∈ m.support, v i ^ m i) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
      ring

private lemma degree_pos_of_irreducible {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) : 0 < d := by
  by_contra h
  have hd0 : d = 0 := by omega
  have hdeg : f.totalDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hf.totalDegree_le)
  have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg
  have ha : f.coeff 0 ≠ 0 := fun h0 => hi.ne_zero (by simpa [h0] using hC)
  exact hi.not_isUnit (hC.symm ▸ (isUnit_iff_ne_zero.mpr ha).map C)

private lemma exists_eval_ne_zero {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) : ∃ v : Fin n → ℂ, eval v f ≠ 0 := by
  by_contra! h
  exact hi.ne_zero (hf.eq_zero_of_forall_eval_eq_zero h)

private lemma ne_zero_of_eval_ne_zero {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) {v : Fin n → ℂ} (hv : eval v f ≠ 0) :
    v ≠ 0 := by
  have hd : d ≠ 0 := (degree_pos_of_irreducible hi hf).ne'
  rintro rfl
  apply hv
  simpa [zero_pow hd] using homogeneous_eval_smul hf 0 (0 : Fin n → ℂ)

private lemma proj_mem_compl_of_eval_ne_zero {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) {v : Fin n → ℂ} (hv : eval v f ≠ 0) (hv0 : v ≠ 0) :
    Projectivization.mk ℂ v hv0 ∈ (projImage (zeroSet f))ᶜ := by
  rintro ⟨w, hw, hw0, heq⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ v w hv0 hw0).mp heq
  change eval w f = 0 at hw
  apply hv
  rw [← ha, homogeneous_eval_smul hf, hw, mul_zero]

private lemma fundamental_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (e x)) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  exact ⟨E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)⟩

/-! ### Part 2: Linear equivalence descent and degree-1 classification -/

private lemma continuous_projective_map {n : ℕ}
    (L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    Continuous (Projectivization.map L.toLinearMap L.injective) := by
  change Continuous (X := Quotient (projectivizationSetoid ℂ (Fin n → ℂ))) _
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  let T : {v : Fin n → ℂ // v ≠ 0} → {v : Fin n → ℂ // v ≠ 0} :=
    fun v => ⟨L v.1, fun h => v.2 (L.injective (h.trans L.map_zero.symm))⟩
  have hT : Continuous T :=
    (L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  exact isQuotientMap_quotient_mk'.continuous.comp hT

private lemma proj_homeomorph_of_linearEquiv {n : ℕ} {A B : Set (Fin n → ℂ)}
    (L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (hAB : L '' A = B) :
    Nonempty (↥(projImage A)ᶜ ≃ₜ ↥(projImage B)ᶜ) := by
  let F := Projectivization.map L.toLinearMap L.injective
  let G := Projectivization.map L.symm.toLinearMap L.symm.injective
  have hGF : Function.LeftInverse G F := fun p => by
    induction p using Projectivization.ind with
    | h v hv => simp [F, G, Projectivization.map_mk]
  have hFG : Function.RightInverse G F := fun p => by
    induction p using Projectivization.ind with
    | h v hv => simp [F, G, Projectivization.map_mk]
  let e : Projectivization ℂ (Fin n → ℂ) ≃ₜ Projectivization ℂ (Fin n → ℂ) :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := continuous_projective_map L
      continuous_invFun := continuous_projective_map L.symm }
  refine ⟨e.subtype (fun p => not_congr ?_)⟩
  change p ∈ projImage A ↔ F p ∈ projImage B
  constructor
  · rintro ⟨v, hvA, hv, rfl⟩
    exact ⟨L v, hAB ▸ Set.mem_image_of_mem L hvA, _, Projectivization.map_mk _ _ _ _⟩
  · rintro ⟨w, hwB, hw, heq⟩
    rcases (hAB.symm ▸ hwB) with ⟨v, hvA, rfl⟩
    have hv : v ≠ 0 := fun h => hw (by simp [h])
    refine ⟨v, hvA, hv, hGF.injective ?_⟩
    exact heq.trans (Projectivization.map_mk _ _ _ _).symm

private lemma eval_eq_linearMap_of_homogeneous_one {n : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous 1) :
    ∃ φ : (Fin n → ℂ) →ₗ[ℂ] ℂ, ∀ v, eval v f = φ v := by
  let φ : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ i : Fin n, f.coeff (Finsupp.single i 1) * v i
      map_add' := fun v w => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  refine ⟨φ, fun v => ?_⟩
  rw [eval_eq]
  change ∑ m ∈ f.support, f.coeff m * ∏ i ∈ m.support, v i ^ m i =
    ∑ i : Fin n, f.coeff (Finsupp.single i 1) * v i
  have hsingle : ∀ m ∈ f.support, ∃ i : Fin n, m = Finsupp.single i 1 := by
    intro m hm
    have hdeg : m.sum (fun _ k => k) = 1 := by
      have := hf (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply] using this
    have hne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [Finsupp.sum, hempty] at hdeg
    obtain ⟨i, hi⟩ := hne
    have hmi_pos : 1 ≤ m i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hle : m i ≤ m.sum (fun _ k => k) :=
      Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
    have hmi_eq : m i = 1 := by omega
    refine ⟨i, Finsupp.ext fun j => ?_⟩
    by_cases hij : j = i
    · subst hij; simp [hmi_eq]
    · simp only [Finsupp.single_eq_of_ne hij]
      by_contra hmj
      have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
      have hmj_pos : 1 ≤ m j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmj)
      have hpair : m i + m j ≤ m.sum (fun _ k => k) := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ m.support := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hi
          · rw [Finset.mem_singleton.mp hx]; exact hj
        have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m x) hsub
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hij)] at hle2
        exact hle2
      omega
  have hsub : f.support ⊆ Finset.univ.image (fun i : Fin n => Finsupp.single i 1) := by
    intro m hm
    obtain ⟨i, rfl⟩ := hsingle m hm
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (by
      intro i _ j _ hij
      have := congrArg (fun g : Fin n →₀ ℕ => g i) hij
      simp only [Finsupp.single_eq_same] at this
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at this
      omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · intro m _ hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

private lemma linear_forms_linearEquiv {n : ℕ} {f g : MvPolynomial (Fin n) ℂ}
    (hif : Irreducible f) (hig : Irreducible g)
    (hf : f.IsHomogeneous 1) (hg : g.IsHomogeneous 1) :
    ∃ L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), L '' zeroSet f = zeroSet g := by
  obtain ⟨φ, hφ⟩ := eval_eq_linearMap_of_homogeneous_one hf
  obtain ⟨ψ, hψ⟩ := eval_eq_linearMap_of_homogeneous_one hg
  obtain ⟨u₀, hu₀⟩ := exists_eval_ne_zero hif hf
  obtain ⟨w₀, hw₀⟩ := exists_eval_ne_zero hig hg
  have hφu₀ : φ u₀ ≠ 0 := by rwa [← hφ]
  have hψw₀ : ψ w₀ ≠ 0 := by rwa [← hψ]
  let u : Fin n → ℂ := (φ u₀)⁻¹ • u₀
  let w : Fin n → ℂ := (ψ w₀)⁻¹ • w₀
  have hφu : φ u = 1 := by simp [u, map_smul, inv_mul_cancel₀ hφu₀]
  have hψw : ψ w = 1 := by simp [w, map_smul, inv_mul_cancel₀ hψw₀]
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨c • u, by simp [map_smul, hφu]⟩
  have hψ_surj : LinearMap.range ψ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    exact ⟨c • w, by simp [map_smul, hψw]⟩
  have hrank_eq : Module.finrank ℂ (LinearMap.ker φ) = Module.finrank ℂ (LinearMap.ker ψ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hφ_surj] at h1
    rw [hψ_surj] at h2
    omega
  let eK : LinearMap.ker φ ≃ₗ[ℂ] LinearMap.ker ψ := LinearEquiv.ofFinrankEq _ _ hrank_eq
  have hkerφ : ∀ v, v - φ v • u ∈ LinearMap.ker φ := fun v => by
    simp [LinearMap.mem_ker, map_sub, map_smul, hφu]
  have hkerψ : ∀ v, v - ψ v • w ∈ LinearMap.ker ψ := fun v => by
    simp [LinearMap.mem_ker, map_sub, map_smul, hψw]
  let L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v => (eK ⟨v - φ v • u, hkerφ v⟩).1 + φ v • w
      invFun := fun v => (eK.symm ⟨v - ψ v • w, hkerψ v⟩).1 + ψ v • u
      map_add' := fun x y => by
        have hsub : (⟨(x + y) - φ (x + y) • u, hkerφ (x + y)⟩ : LinearMap.ker φ) =
            ⟨x - φ x • u, hkerφ x⟩ + ⟨y - φ y • u, hkerφ y⟩ := by
          apply Subtype.ext
          change (x + y) - φ (x + y) • u = (x - φ x • u) + (y - φ y • u)
          simp only [map_add, add_smul]
          abel
        rw [hsub, map_add, Submodule.coe_add, map_add, add_smul]
        abel
      map_smul' := fun c x => by
        have hsub : (⟨c • x - φ (c • x) • u, hkerφ (c • x)⟩ : LinearMap.ker φ) =
            c • ⟨x - φ x • u, hkerφ x⟩ := by
          apply Subtype.ext
          change c • x - φ (c • x) • u = c • (x - φ x • u)
          simp only [map_smul, smul_eq_mul, smul_sub, mul_smul]
        rw [hsub, map_smul, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, RingHom.id_apply,
          smul_add, mul_smul]
      left_inv := fun v => by
        dsimp only
        have hψL : ψ ((eK ⟨v - φ v • u, hkerφ v⟩).1 + φ v • w) = φ v := by
          rw [map_add, map_smul, (eK ⟨v - φ v • u, hkerφ v⟩).2, hψw]
          simp
        have hsub : (⟨((eK ⟨v - φ v • u, hkerφ v⟩).1 + φ v • w) -
            ψ ((eK ⟨v - φ v • u, hkerφ v⟩).1 + φ v • w) • w,
            hkerψ _⟩ : LinearMap.ker ψ) = eK ⟨v - φ v • u, hkerφ v⟩ := by
          apply Subtype.ext
          change (eK ⟨v - φ v • u, hkerφ v⟩).1 + φ v • w -
            ψ ((eK ⟨v - φ v • u, hkerφ v⟩).1 + φ v • w) • w = (eK ⟨v - φ v • u, hkerφ v⟩).1
          rw [hψL]
          abel
        rw [hsub, LinearEquiv.symm_apply_apply, hψL]
        change (v - φ v • u) + φ v • u = v
        abel
      right_inv := fun v => by
        dsimp only
        have hφL : φ ((eK.symm ⟨v - ψ v • w, hkerψ v⟩).1 + ψ v • u) = ψ v := by
          rw [map_add, map_smul, (eK.symm ⟨v - ψ v • w, hkerψ v⟩).2, hφu]
          simp
        have hsub : (⟨((eK.symm ⟨v - ψ v • w, hkerψ v⟩).1 + ψ v • u) -
            φ ((eK.symm ⟨v - ψ v • w, hkerψ v⟩).1 + ψ v • u) • u,
            hkerφ _⟩ : LinearMap.ker φ) = eK.symm ⟨v - ψ v • w, hkerψ v⟩ := by
          apply Subtype.ext
          change (eK.symm ⟨v - ψ v • w, hkerψ v⟩).1 + ψ v • u -
            φ ((eK.symm ⟨v - ψ v • w, hkerψ v⟩).1 + ψ v • u) • u =
              (eK.symm ⟨v - ψ v • w, hkerψ v⟩).1
          rw [hφL]
          abel
        rw [hsub, LinearEquiv.apply_symm_apply, hφL]
        change (v - ψ v • w) + ψ v • w = v
        abel }
  have hψL : ∀ v, ψ (L v) = φ v := fun v => by
    change ψ ((eK ⟨v - φ v • u, hkerφ v⟩).1 + φ v • w) = φ v
    rw [map_add, map_smul, (eK ⟨v - φ v • u, hkerφ v⟩).2, hψw]
    simp
  refine ⟨L, Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    change eval (L x) g = 0
    rw [hψ, hψL, ← hφ]
    exact hx
  · intro hy
    refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
    change eval (L.symm y) f = 0
    rw [hφ, ← hψL, L.apply_symm_apply, ← hψ]
    exact hy

private lemma solve_degree_one {n : ℕ} {f g : MvPolynomial (Fin n) ℂ}
    (hif : Irreducible f) (hig : Irreducible g)
    (hf : f.IsHomogeneous 1) (hg : g.IsHomogeneous 1) :
    ∃ (x : ↥(projImage (zeroSet f))ᶜ) (y : ↥(projImage (zeroSet g))ᶜ),
      Nonempty (FundamentalGroup ↥(projImage (zeroSet f))ᶜ x ≃*
        FundamentalGroup ↥(projImage (zeroSet g))ᶜ y) := by
  obtain ⟨L, hL⟩ := linear_forms_linearEquiv hif hig hf hg
  obtain ⟨e⟩ := proj_homeomorph_of_linearEquiv L hL
  obtain ⟨v, hv⟩ := exists_eval_ne_zero hif hf
  have hv0 : v ≠ 0 := ne_zero_of_eval_ne_zero hif hf hv
  let x : ↥(projImage (zeroSet f))ᶜ :=
    ⟨Projectivization.mk ℂ v hv0, proj_mem_compl_of_eval_ne_zero hf hv hv0⟩
  exact ⟨x, e x, fundamental_of_homeomorph e x⟩

/-! ### Part 3: Unconditional solution for n = 0, n = 1, and n = 2 (over algebraically closed C) -/

private lemma solve_n0 {f g : MvPolynomial (Fin 0) ℂ} (hif : Irreducible f) :
    ∃ (x : ↥(projImage (zeroSet f))ᶜ) (y : ↥(projImage (zeroSet g))ᶜ),
      Nonempty (FundamentalGroup ↥(projImage (zeroSet f))ᶜ x ≃*
        FundamentalGroup ↥(projImage (zeroSet g))ᶜ y) := by
  exfalso
  let e : MvPolynomial (Fin 0) ℂ ≃+* ℂ := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
  have hne : e f ≠ 0 := fun h => hif.ne_zero (e.injective (h.trans (map_zero e).symm))
  have hu : IsUnit (e f) := isUnit_iff_ne_zero.mpr hne
  exact hif.not_isUnit (by simpa using hu.map e.symm)

private lemma solve_n1 {f g : MvPolynomial (Fin 1) ℂ}
    (hif : Irreducible f) (hig : Irreducible g)
    {df dg : ℕ} (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) :
    ∃ (x : ↥(projImage (zeroSet f))ᶜ) (y : ↥(projImage (zeroSet g))ᶜ),
      Nonempty (FundamentalGroup ↥(projImage (zeroSet f))ᶜ x ≃*
        FundamentalGroup ↥(projImage (zeroSet g))ᶜ y) := by
  have hsub : Subsingleton (Projectivization ℂ (Fin 1 → ℂ)) := by
    refine ⟨fun p q => ?_⟩
    induction p using Projectivization.ind with
    | h v hv =>
      induction q using Projectivization.ind with
      | h w hw =>
        have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by rw [Fin.eq_zero i]; exact h)
        have hw0 : w 0 ≠ 0 := fun h => hw (funext fun i => by rw [Fin.eq_zero i]; exact h)
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨v 0 / w 0, funext fun i => ?_⟩
        rw [Fin.eq_zero i]
        simp [div_mul_cancel₀ _ hw0]
  obtain ⟨v, hv⟩ := exists_eval_ne_zero hif hf
  obtain ⟨w, hw⟩ := exists_eval_ne_zero hig hg
  have hv0 : v ≠ 0 := ne_zero_of_eval_ne_zero hif hf hv
  have hw0 : w ≠ 0 := ne_zero_of_eval_ne_zero hig hg hw
  let x : ↥(projImage (zeroSet f))ᶜ :=
    ⟨Projectivization.mk ℂ v hv0, proj_mem_compl_of_eval_ne_zero hf hv hv0⟩
  let y : ↥(projImage (zeroSet g))ᶜ :=
    ⟨Projectivization.mk ℂ w hw0, proj_mem_compl_of_eval_ne_zero hg hw hw0⟩
  let e : ↥(projImage (zeroSet f))ᶜ ≃ₜ ↥(projImage (zeroSet g))ᶜ :=
    { toFun := fun _ => y
      invFun := fun _ => x
      left_inv := fun a => Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun b => Subtype.ext (Subsingleton.elim _ _)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact ⟨x, y, fundamental_of_homeomorph e x⟩

private lemma fin2_monomial_sum {m : Fin 2 →₀ ℕ} {d : ℕ}
    (hm : m.degree = d) : m 0 + m 1 = d := by
  have hsum : m.sum (fun _ k => k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  change m.sum (fun _ k => k) = d at hm
  omega

private lemma fin2_eval_e0 {d : ℕ} {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsHomogeneous d) :
    eval ![1, 0] f = f.coeff (Finsupp.single 0 d) := by
  rw [eval_eq]
  have hterm : ∀ m ∈ f.support,
      f.coeff m * ∏ i ∈ m.support, (![1, 0] : Fin 2 → ℂ) i ^ m i =
        if m = Finsupp.single 0 d then f.coeff (Finsupp.single 0 d) else 0 := by
    intro m hm
    have hdeg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (mem_support_iff.mp hm)
    have hsum : m 0 + m 1 = d := fin2_monomial_sum hdeg
    have hprod : (∏ i ∈ m.support, (![1, 0] : Fin 2 → ℂ) i ^ m i) = (0 : ℂ) ^ m 1 := by
      change m.prod (fun i e => (![1, 0] : Fin 2 → ℂ) i ^ e) = (0 : ℂ) ^ m 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    by_cases hm1 : m 1 = 0
    · have hmeq : m = Finsupp.single 0 d := by
        ext i
        fin_cases i
        · simp; omega
        · simp [hm1]
      rw [if_pos hmeq, hprod, hm1, pow_zero, mul_one, hmeq]
    · have hne : m ≠ Finsupp.single 0 d := by
        intro heq
        have := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
        simp at this
        exact hm1 this
      simp [hne, hprod, zero_pow hm1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private lemma fin2_eval_e1 {d : ℕ} {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsHomogeneous d) :
    eval ![0, 1] f = f.coeff (Finsupp.single 1 d) := by
  rw [eval_eq]
  have hterm : ∀ m ∈ f.support,
      f.coeff m * ∏ i ∈ m.support, (![0, 1] : Fin 2 → ℂ) i ^ m i =
        if m = Finsupp.single 1 d then f.coeff (Finsupp.single 1 d) else 0 := by
    intro m hm
    have hdeg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (mem_support_iff.mp hm)
    have hsum : m 0 + m 1 = d := fin2_monomial_sum hdeg
    have hprod : (∏ i ∈ m.support, (![0, 1] : Fin 2 → ℂ) i ^ m i) = (0 : ℂ) ^ m 0 := by
      change m.prod (fun i e => (![0, 1] : Fin 2 → ℂ) i ^ e) = (0 : ℂ) ^ m 0
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    by_cases hm0 : m 0 = 0
    · have hmeq : m = Finsupp.single 1 d := by
        ext i
        fin_cases i
        · simp [hm0]
        · simp; omega
      rw [if_pos hmeq, hprod, hm0, pow_zero, mul_one, hmeq]
    · have hne : m ≠ Finsupp.single 1 d := by
        intro heq
        have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
        simp at this
        exact hm0 this
      simp [hne, hprod, zero_pow hm0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm

private lemma fin2_X_dvd_of_eval_zero {d : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hf : f.IsHomogeneous d) (j : Fin 2)
    (heval : f.coeff (Finsupp.single (1 - j) d) = 0) :
    MvPolynomial.X j ∣ f := by
  let q : MvPolynomial (Fin 2) ℂ :=
    ∑ m ∈ f.support, MvPolynomial.monomial (m - Finsupp.single j 1) (f.coeff m)
  refine ⟨q, ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  have hsum : m 0 + m 1 = d := fin2_monomial_sum hdeg
  have hmj : 1 ≤ m j := by
    by_contra hlt
    have hmj0 : m j = 0 := by omega
    have hmeq : m = Finsupp.single (1 - j) d := by
      ext i
      fin_cases j <;> fin_cases i <;> simp_all
    exact (mem_support_iff.mp hm) (hmeq ▸ heval)
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  have hm_eq : m = Finsupp.single j 1 + (m - Finsupp.single j 1) := by
    apply Finsupp.ext
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne hij]
  rw [← hm_eq]

private lemma not_isUnit_linear_fin2 (c : ℂ) :
    ¬ IsUnit (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c * MvPolynomial.X (1 : Fin 2)) := by
  intro hu
  have h0 : eval (0 : Fin 2 → ℂ)
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c * MvPolynomial.X (1 : Fin 2)) = 0 := by
    simp
  have hne : eval (0 : Fin 2 → ℂ)
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C c * MvPolynomial.X (1 : Fin 2)) ≠ 0 :=
    (hu.map (MvPolynomial.eval (0 : Fin 2 → ℂ))).ne_zero
  exact hne h0

private lemma totalDegree_le_one_of_mul_unit_linear {f q : MvPolynomial (Fin 2) ℂ}
    {l : MvPolynomial (Fin 2) ℂ} (hl : l.totalDegree ≤ 1) (hf : f = l * q) (hq : IsUnit q) :
    f.totalDegree ≤ 1 := by
  have hq0 : q.totalDegree = 0 := by
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hq
    have h1 := MvPolynomial.totalDegree_mul q u
    have hq_ne : q ≠ 0 := hq.ne_zero
    have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
    have heq : (q * u).totalDegree = 0 := by rw [hu, MvPolynomial.totalDegree_one]
    have hdeg_sum : q.totalDegree + u.totalDegree = 0 := by
      have hge := MvPolynomial.totalDegree_mul_of_isDomain hq_ne hu_ne
      omega
    omega
  calc f.totalDegree = (l * q).totalDegree := by rw [hf]
    _ ≤ l.totalDegree + q.totalDegree := MvPolynomial.totalDegree_mul l q
    _ ≤ 1 := by omega

private lemma degree_eq_one_of_irreducible_fin2 {d : ℕ} {f : MvPolynomial (Fin 2) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) : d = 1 := by
  have hd_pos : 0 < d := degree_pos_of_irreducible hi hf
  by_contra hne1
  have hd2 : 2 ≤ d := by omega
  have htd : f.totalDegree = d := hf.totalDegree hi.ne_zero
  by_cases h0 : f.coeff (Finsupp.single 0 d) = 0
  · obtain ⟨q, hq⟩ := fin2_X_dvd_of_eval_zero hf 1 (by simpa using h0)
    have hXnu : ¬ IsUnit (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
      intro hu
      have : eval (0 : Fin 2 → ℂ) (MvPolynomial.X (1 : Fin 2)) ≠ 0 :=
        (hu.map (MvPolynomial.eval (0 : Fin 2 → ℂ))).ne_zero
      simp at this
    rcases hi.isUnit_or_isUnit hq with h1 | h2
    · exact hXnu h1
    · have hle := totalDegree_le_one_of_mul_unit_linear
        (l := MvPolynomial.X (1 : Fin 2)) (by simp [MvPolynomial.totalDegree_X]) hq h2
      omega
  · let P : Polynomial ℂ :=
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (f.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k))) * Polynomial.X ^ k
    have hPcoeff : ∀ k, P.coeff k =
        if k ≤ d then f.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) else 0 := by
      intro k
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      by_cases hk : k ≤ d
      · have hmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
        simp [hk, hmem]
      · have hmem : k ∉ Finset.range (d + 1) := by simp [Finset.mem_range]; omega
        simp [hk, hmem]
    have hPdeg_ne : P.degree ≠ 0 := by
      have hPd : P.coeff d ≠ 0 := by
        rw [hPcoeff d]
        simp [h0]
      have hle : (d : WithBot ℕ) ≤ P.degree := Polynomial.le_degree_of_ne_zero hPd
      intro hdeg0
      rw [hdeg0] at hle
      have : d ≤ 0 := WithBot.coe_le_coe.mp hle
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hPdeg_ne
    have heval_r : eval ![r, 1] f = 0 := by
      have hPeval : P.eval r = eval ![r, 1] f := by
        rw [eval_eq]
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        symm
        let emb : ℕ → (Fin 2 →₀ ℕ) := fun k => Finsupp.single 0 k + Finsupp.single 1 (d - k)
        have hsub : f.support ⊆ (Finset.range (d + 1)).image emb := by
          intro m hm
          have hdeg : m.degree = d := by
            rw [Finsupp.degree_eq_weight_one]
            exact hf (mem_support_iff.mp hm)
          have hsum : m 0 + m 1 = d := fin2_monomial_sum hdeg
          refine Finset.mem_image.mpr ⟨m 0, Finset.mem_range.mpr (by omega), ?_⟩
          ext i
          fin_cases i
          · simp [emb]
          · simp [emb]; omega
        rw [Finset.sum_subset hsub]
        · rw [Finset.sum_image (by
            intro a _ b _ hab
            have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hab
            simpa [emb] using this)]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hprod : (∏ i ∈ (emb k).support, (![r, 1] : Fin 2 → ℂ) i ^ (emb k) i) = r ^ k := by
            change (emb k).prod (fun i e => (![r, 1] : Fin 2 → ℂ) i ^ e) = r ^ k
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
            simp [emb]
          rw [hprod]
        · intro m _ hm
          simp [MvPolynomial.notMem_support_iff.mp hm]
      rw [← hPeval]
      exact hr
    let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C r * MvPolynomial.X 1, MvPolynomial.X 1]
    let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C r * MvPolynomial.X 1, MvPolynomial.X 1]
    have hψφ : ∀ p, ψ (φ p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [φ, ψ]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [φ, ψ]
    have hφ_hom : (φ f).IsHomogeneous d := by
      have hvars : ∀ i : Fin 2,
          (![MvPolynomial.X 0 + MvPolynomial.C r * MvPolynomial.X 1, MvPolynomial.X 1] :
            Fin 2 → MvPolynomial (Fin 2) ℂ) i |> fun p => p.IsHomogeneous 1 := by
        intro i
        fin_cases i
        · have hc : (MvPolynomial.C r * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
            simpa using (MvPolynomial.isHomogeneous_C (Fin 2) r).mul
              (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
          exact (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).add hc
        · exact MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)
      rw [f.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
      have hdeg : m.degree = d := by
        rw [Finsupp.degree_eq_weight_one]
        exact hf (mem_support_iff.mp hm)
      have hsum : m 0 + m 1 = d := fin2_monomial_sum hdeg
      rw [MvPolynomial.monomial_eq, map_mul]
      have hφC : φ (MvPolynomial.C (f.coeff m)) = MvPolynomial.C (f.coeff m) := by
        simp [φ]
      rw [hφC]
      have hprod : φ (m.prod fun i k => MvPolynomial.X i ^ k) =
          (MvPolynomial.X 0 + MvPolynomial.C r * MvPolynomial.X 1) ^ m 0 *
            (MvPolynomial.X 1) ^ m 1 := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul,
          map_pow, map_pow]
        simp [φ]
      rw [hprod]
      have h1 : ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.C r * MvPolynomial.X (1 : Fin 2)) ^ m 0).IsHomogeneous (m 0) := by
        simpa using (hvars 0).pow (m 0)
      have h2 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ m 1).IsHomogeneous (m 1) := by
        simpa using (hvars 1).pow (m 1)
      have h12 : ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.C r * MvPolynomial.X (1 : Fin 2)) ^ m 0 *
          (MvPolynomial.X (1 : Fin 2)) ^ m 1).IsHomogeneous d := by
        rw [← hsum]
        exact h1.mul h2
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (f.coeff m)).mul h12
    have hφ_eval01 : eval ![0, 1] (φ f) = 0 := by
      have hev : ∀ p, eval ![0, 1] (φ p) = eval ![r, 1] p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => simp [φ]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, hp]
          fin_cases i <;> simp [φ]
      rw [hev, heval_r]
    have hcoeff1 : (φ f).coeff (Finsupp.single 1 d) = 0 := by
      rw [← fin2_eval_e1 hφ_hom, hφ_eval01]
    obtain ⟨q', hq'⟩ := fin2_X_dvd_of_eval_zero hφ_hom 0 (by simpa using hcoeff1)
    have hfac : f = (MvPolynomial.X 0 - MvPolynomial.C r * MvPolynomial.X 1) * ψ q' := by
      have := congrArg ψ hq'
      rw [hψφ, map_mul] at this
      simpa [ψ] using this
    rcases hi.isUnit_or_isUnit hfac with h1 | h2
    · exact not_isUnit_linear_fin2 r h1
    · have hl_deg : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C r * MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
        · simp [MvPolynomial.totalDegree_X]
        · calc (MvPolynomial.C r * MvPolynomial.X (1 : Fin 2)).totalDegree
              ≤ (MvPolynomial.C r).totalDegree + (MvPolynomial.X (1 : Fin 2)).totalDegree :=
                MvPolynomial.totalDegree_mul _ _
            _ ≤ 1 := by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      have hle := totalDegree_le_one_of_mul_unit_linear hl_deg hfac h2
      omega

/-! ### Part 4: Scalar fiber loop construction and centrality via [0,1]^2 homotopy -/

private noncomputable def fiberPath {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) (v : ↥(zeroSet f)ᶜ) : Path v v where
  toFun t :=
    ⟨Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) • v.1, by
      change eval (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) • v.1) f ≠ 0
      rw [homogeneous_eval_smul hf]
      exact mul_ne_zero (pow_ne_zero d (Complex.exp_ne_zero _)) v.2⟩
  continuous_toFun := by
    have hexp : Continuous (fun t : unitInterval =>
        Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))
    exact Continuous.subtype_mk (hexp.smul continuous_const) _
  source' := by
    apply Subtype.ext
    simp
  target' := by
    apply Subtype.ext
    change Complex.exp (2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ)) • v.1 = v.1
    rw [Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, one_smul]

private lemma fiberLoop_mem_center {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) (v : ↥(zeroSet f)ᶜ) :
    FundamentalGroup.fromPath ⟦fiberPath hf v⟧ ∈
      Subgroup.center (FundamentalGroup ↥(zeroSet f)ᶜ v) := by
  rw [Subgroup.mem_center_iff]
  intro g
  refine Quotient.inductionOn g fun α => ?_
  change FundamentalGroup.fromPath ⟦α⟧ * FundamentalGroup.fromPath ⟦fiberPath hf v⟧ =
    FundamentalGroup.fromPath ⟦fiberPath hf v⟧ * FundamentalGroup.fromPath ⟦α⟧
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  change ⟦(fiberPath hf v).trans α⟧ = ⟦α.trans (fiberPath hf v)⟧
  apply Quotient.sound
  refine Nonempty.intro ?_
  let s1 : ℝ → ℝ := fun u => if u ≤ 2⁻¹ then 2 * u else 1
  let t1 : ℝ → ℝ := fun u => if u ≤ 2⁻¹ then 0 else 2 * u - 1
  let s2 : ℝ → ℝ := fun u => if u ≤ 2⁻¹ then 0 else 2 * u - 1
  let t2 : ℝ → ℝ := fun u => if u ≤ 2⁻¹ then 2 * u else 1
  have hs1_cont : Continuous s1 :=
    Continuous.if_le (continuous_const.mul continuous_id) continuous_const
      continuous_id continuous_const (fun x hx => by linarith)
  have ht1_cont : Continuous t1 :=
    Continuous.if_le continuous_const ((continuous_const.mul continuous_id).sub continuous_const)
      continuous_id continuous_const (fun x hx => by linarith)
  have hs2_cont : Continuous s2 := ht1_cont
  have ht2_cont : Continuous t2 := hs1_cont
  let sH : unitInterval × unitInterval → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * s1 (p.2 : ℝ) + (p.1 : ℝ) * s2 (p.2 : ℝ)
  let tH : unitInterval × unitInterval → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * t1 (p.2 : ℝ) + (p.1 : ℝ) * t2 (p.2 : ℝ)
  have htH_mem : ∀ p : unitInterval × unitInterval, tH p ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨⟨r, hr0, hr1⟩, ⟨u, hu0, hu1⟩⟩
    have h1 : 0 ≤ t1 u ∧ t1 u ≤ 1 := by
      dsimp [t1]; split_ifs <;> constructor <;> linarith
    have h2 : 0 ≤ t2 u ∧ t2 u ≤ 1 := by
      dsimp [t2]; split_ifs <;> constructor <;> linarith
    dsimp [tH]
    constructor <;> nlinarith
  have hsH_cont : Continuous sH :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hs1_cont.comp (continuous_subtype_val.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (hs2_cont.comp (continuous_subtype_val.comp continuous_snd)))
  have htH_cont : Continuous (fun p => (⟨tH p, htH_mem p⟩ : unitInterval)) :=
    Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (ht1_cont.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (ht2_cont.comp (continuous_subtype_val.comp continuous_snd)))) _
  refine
    { toFun := fun p =>
        ⟨Complex.exp (2 * Real.pi * Complex.I * (sH p : ℂ)) • (α ⟨tH p, htH_mem p⟩).1, by
          change eval (Complex.exp (2 * Real.pi * Complex.I * (sH p : ℂ)) •
            (α ⟨tH p, htH_mem p⟩).1) f ≠ 0
          rw [homogeneous_eval_smul hf]
          exact mul_ne_zero (pow_ne_zero d (Complex.exp_ne_zero _)) (α ⟨tH p, htH_mem p⟩).2⟩
      continuous_toFun := by
        have hexp : Continuous (fun p : unitInterval × unitInterval =>
            Complex.exp (2 * Real.pi * Complex.I * (sH p : ℂ))) :=
          Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp hsH_cont))
        exact Continuous.subtype_mk
          (hexp.smul (continuous_subtype_val.comp (α.continuous.comp htH_cont))) _
      map_zero_left := fun u => by
        apply Subtype.ext
        change Complex.exp (2 * Real.pi * Complex.I * ((sH (0, u) : ℝ) : ℂ)) •
            (α ⟨tH (0, u), htH_mem (0, u)⟩).1 = ((fiberPath hf v).trans α u).1
        have hs0 : sH (0, u) = s1 (u : ℝ) := by simp [sH]
        have ht0 : tH (0, u) = t1 (u : ℝ) := by simp [tH]
        rw [hs0]
        by_cases hu : (u : ℝ) ≤ (2 : ℝ)⁻¹
        · have hteq : (⟨tH (0, u), htH_mem (0, u)⟩ : unitInterval) = 0 := by
            apply Subtype.ext; change tH (0, u) = 0; rw [ht0]; simp [t1, hu]
          have hs1u : s1 (u : ℝ) = 2 * (u : ℝ) := by simp [s1, hu]
          have htr : ((fiberPath hf v).trans α u).1 =
              Complex.exp (2 * Real.pi * Complex.I * ((2 * (u : ℝ) : ℝ) : ℂ)) • v.1 := by
            rw [Path.trans_apply]; simp [hu, fiberPath]
          rw [hteq, α.source, hs1u, htr]
        · have hs1u : s1 (u : ℝ) = 1 := by simp [s1, hu]
          have hteq : (⟨tH (0, u), htH_mem (0, u)⟩ : unitInterval) =
              ⟨2 * (u : ℝ) - 1, ⟨by linarith, by have := u.2.2; linarith⟩⟩ := by
            apply Subtype.ext; change tH (0, u) = 2 * (u : ℝ) - 1; rw [ht0]; simp [t1, hu]
          have htr : ((fiberPath hf v).trans α u).1 =
              (α ⟨2 * (u : ℝ) - 1, ⟨by linarith, by have := u.2.2; linarith⟩⟩).1 := by
            rw [Path.trans_apply]; simp [hu]
          rw [hs1u, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, one_smul, hteq, htr]
      map_one_left := fun u => by
        apply Subtype.ext
        change Complex.exp (2 * Real.pi * Complex.I * ((sH (1, u) : ℝ) : ℂ)) •
            (α ⟨tH (1, u), htH_mem (1, u)⟩).1 = (α.trans (fiberPath hf v) u).1
        have hs1' : sH (1, u) = s2 (u : ℝ) := by simp [sH]
        have ht1' : tH (1, u) = t2 (u : ℝ) := by simp [tH]
        rw [hs1']
        by_cases hu : (u : ℝ) ≤ (2 : ℝ)⁻¹
        · have hs2u : s2 (u : ℝ) = 0 := by simp [s2, hu]
          have hteq : (⟨tH (1, u), htH_mem (1, u)⟩ : unitInterval) =
              ⟨2 * (u : ℝ), ⟨by have := u.2.1; linarith, by linarith⟩⟩ := by
            apply Subtype.ext; change tH (1, u) = 2 * (u : ℝ); rw [ht1']; simp [t2, hu]
          have htr : (α.trans (fiberPath hf v) u).1 =
              (α ⟨2 * (u : ℝ), ⟨by have := u.2.1; linarith, by linarith⟩⟩).1 := by
            rw [Path.trans_apply]; simp [hu]
          rw [hs2u, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hteq, htr]
        · have hteq : (⟨tH (1, u), htH_mem (1, u)⟩ : unitInterval) = 1 := by
            apply Subtype.ext; change tH (1, u) = 1; rw [ht1']; simp [t2, hu]
          have hs2u : s2 (u : ℝ) = 2 * (u : ℝ) - 1 := by simp [s2, hu]
          have htr : (α.trans (fiberPath hf v) u).1 =
              Complex.exp (2 * Real.pi * Complex.I * ((2 * (u : ℝ) - 1 : ℝ) : ℂ)) • v.1 := by
            rw [Path.trans_apply]; simp [hu, fiberPath]
          rw [hteq, α.target, hs2u, htr]
      prop' := fun r u hu => by
        rcases hu with rfl | rfl
        · apply Subtype.ext
          rw [Path.coe_toContinuousMap, Path.source]
          have hs0 : sH (r, 0) = 0 := by simp [sH, s1, s2]
          have ht0 : (⟨tH (r, 0), htH_mem (r, 0)⟩ : unitInterval) = 0 := by
            apply Subtype.ext; simp [tH, t1, t2]
          change Complex.exp (2 * Real.pi * Complex.I * ((sH (r, 0) : ℝ) : ℂ)) •
              (α ⟨tH (r, 0), htH_mem (r, 0)⟩).1 = v.1
          rw [hs0, ht0, α.source, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
        · apply Subtype.ext
          rw [Path.coe_toContinuousMap, Path.target]
          have hs1' : sH (r, 1) = 1 := by
            simp only [sH, s1, s2, Set.Icc.coe_one]
            split_ifs <;> linarith
          have ht1' : (⟨tH (r, 1), htH_mem (r, 1)⟩ : unitInterval) = 1 := by
            apply Subtype.ext
            simp only [tH, t1, t2, Set.Icc.coe_one]
            split_ifs <;> linarith
          change Complex.exp (2 * Real.pi * Complex.I * ((sH (r, 1) : ℝ) : ℂ)) •
              (α ⟨tH (r, 1), htH_mem (r, 1)⟩).1 = v.1
          rw [hs1', ht1', α.target, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, one_smul] }

/-! ### Part 5: Cyclic-center kernel-alignment theorem -/

private lemma zpowers_normal_of_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) : (Subgroup.zpowers z).Normal := by
  constructor
  intro g hg x
  rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, rfl⟩
  have hcomm : x * z ^ k * x⁻¹ = z ^ k := by
    have hzk : z ^ k ∈ Subgroup.center G := Subgroup.zpow_mem (Subgroup.center G) hz k
    rw [Subgroup.mem_center_iff.mp hzk x, mul_inv_cancel_right]
  rw [hcomm]
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩

private lemma map_commutator_eq {G G' : Type*} [Group G] [Group G'] (Φ : G ≃* G') :
    Subgroup.map Φ.toMonoidHom (commutator G) = commutator G' := by
  let : Bracket G G := commutatorElement
  let : Bracket G' G' := commutatorElement
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    change Φ ⁅a, b⁆ ∈ commutator G'
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · rw [commutator_def, Subgroup.commutator_le]
    intro a' _ b' _
    refine ⟨⁅Φ.symm a', Φ.symm b'⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
    simp [map_commutatorElement]

private lemma quotient_iso_of_cyclic_center
    {G G' : Type*} [Group G] [Group G']
    (Φ : G ≃* G')
    (ζ : G) (ζ' : G')
    (hζ : ζ ∈ Subgroup.center G) (hζ' : ζ' ∈ Subgroup.center G')
    (hcyc : IsCyclic (Subgroup.center G))
    (φ : G →* Multiplicative ℤ) (φ' : G' →* Multiplicative ℤ)
    (hφ_surj : Function.Surjective φ) (hφ'_surj : Function.Surjective φ')
    (hφ_ker : φ.ker = commutator G) (hφ'_ker : φ'.ker = commutator G')
    (d : ℕ) (hd : 0 < d)
    (hdeg : (Multiplicative.toAdd (φ ζ)).natAbs = d)
    (hdeg' : (Multiplicative.toAdd (φ' ζ')).natAbs = d) :
    haveI : (Subgroup.zpowers ζ).Normal := zpowers_normal_of_mem_center hζ
    haveI : (Subgroup.zpowers ζ').Normal := zpowers_normal_of_mem_center hζ'
    Nonempty ((G ⧸ Subgroup.zpowers ζ) ≃* (G' ⧸ Subgroup.zpowers ζ')) := by
  have : (Subgroup.zpowers ζ).Normal := zpowers_normal_of_mem_center hζ
  have : (Subgroup.zpowers ζ').Normal := zpowers_normal_of_mem_center hζ'
  let ψ : G →* Multiplicative ℤ := φ'.comp Φ.toMonoidHom
  have hψ_surj : Function.Surjective ψ := hφ'_surj.comp Φ.surjective
  have hψ_ker : ψ.ker = φ.ker := by
    rw [hφ_ker]
    ext g
    simp only [ψ, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    change Φ g ∈ φ'.ker ↔ g ∈ commutator G
    rw [hφ'_ker, ← map_commutator_eq Φ]
    constructor
    · rintro ⟨x, hx, hxeq⟩
      have := Φ.injective hxeq
      rwa [← this]
    · intro hg
      exact ⟨g, hg, rfl⟩
  obtain ⟨g₁, hg₁⟩ := hφ_surj (Multiplicative.ofAdd 1)
  let u : ℤ := Multiplicative.toAdd (ψ g₁)
  have hψ_eq : ∀ g : G, Multiplicative.toAdd (ψ g) = u * Multiplicative.toAdd (φ g) := by
    intro g
    let k : ℤ := Multiplicative.toAdd (φ g)
    have hker : g * g₁ ^ (-k) ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, hg₁]
      change Multiplicative.ofAdd k * Multiplicative.ofAdd (1 : ℤ) ^ (-k) = 1
      rw [← ofAdd_zsmul, ← ofAdd_add]
      simp
    rw [← hψ_ker, MonoidHom.mem_ker, map_mul, map_zpow] at hker
    have hmul : ψ g = ψ g₁ ^ k := by
      calc ψ g = (ψ g * ψ g₁ ^ (-k)) * ψ g₁ ^ k := by group
        _ = 1 * ψ g₁ ^ k := by rw [hker]
        _ = ψ g₁ ^ k := one_mul _
    rw [hmul, toAdd_zpow, zsmul_eq_mul, Int.cast_id]
    dsimp [u, k]
    ring
  obtain ⟨g₂, hg₂⟩ := hψ_surj (Multiplicative.ofAdd 1)
  have hu_abs : u.natAbs = 1 := by
    have h1 : (1 : ℤ) = u * Multiplicative.toAdd (φ g₂) := by
      have := hψ_eq g₂
      simpa [hg₂] using this
    have habs := congrArg Int.natAbs h1
    rw [Int.natAbs_one, Int.natAbs_mul] at habs
    exact Nat.eq_one_of_mul_eq_one_right habs.symm
  have habs_eq : ∀ g : G,
      (Multiplicative.toAdd (ψ g)).natAbs = (Multiplicative.toAdd (φ g)).natAbs := by
    intro g
    rw [hψ_eq g, Int.natAbs_mul, hu_abs, one_mul]
  obtain ⟨⟨z, hz⟩, hgen⟩ := hcyc
  have hz_mem : ∀ x ∈ Subgroup.center G, ∃ k : ℤ, z ^ k = x := by
    intro x hx
    obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa using this
  obtain ⟨a, ha⟩ := hz_mem ζ hζ
  have hsymm_center : Φ.symm ζ' ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro x
    apply Φ.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact Subgroup.mem_center_iff.mp hζ' (Φ x)
  obtain ⟨b, hb⟩ := hz_mem (Φ.symm ζ') hsymm_center
  have hb' : (Φ z) ^ b = ζ' := by
    have := congrArg Φ hb
    simpa [map_zpow] using this
  have hda : a.natAbs * (Multiplicative.toAdd (φ z)).natAbs = d := by
    rw [← hdeg, ← ha, map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id, Int.natAbs_mul]
  have hdb : b.natAbs * (Multiplicative.toAdd (φ z)).natAbs = d := by
    rw [← hdeg', ← hb', map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id, Int.natAbs_mul]
    have hψz : (Multiplicative.toAdd (φ' (Φ z))).natAbs = (Multiplicative.toAdd (φ z)).natAbs :=
      habs_eq z
    rw [hψz]
  have hφz_pos : 0 < (Multiplicative.toAdd (φ z)).natAbs := by
    by_contra h0
    have hz0 : (Multiplicative.toAdd (φ z)).natAbs = 0 := by omega
    rw [hz0, mul_zero] at hda
    omega
  have hab_abs : a.natAbs = b.natAbs :=
    Nat.eq_of_mul_eq_mul_right hφz_pos (hda.trans hdb.symm)
  have hΦζ : Φ ζ = ζ' ∨ Φ ζ = ζ'⁻¹ := by
    rcases Int.natAbs_eq_natAbs_iff.mp hab_abs with rfl | rfl
    · left; rw [← ha, map_zpow, hb']
    · right; rw [← ha, map_zpow, zpow_neg, hb']
  have hmap : Subgroup.map Φ.toMonoidHom (Subgroup.zpowers ζ) = Subgroup.zpowers ζ' := by
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
      rcases hΦζ with h | h
      · exact ⟨k, by rw [map_zpow, h]⟩
      · exact ⟨-k, by rw [map_zpow, h, inv_zpow', zpow_neg]⟩
    · rintro ⟨k, rfl⟩
      rcases hΦζ with h | h
      · exact ⟨ζ ^ k, ⟨k, rfl⟩, by rw [map_zpow, h]⟩
      · exact ⟨ζ ^ (-k), ⟨-k, rfl⟩, by rw [map_zpow, h, inv_zpow', neg_neg]⟩
  exact ⟨QuotientGroup.congr (Subgroup.zpowers ζ) (Subgroup.zpowers ζ') Φ hmap⟩

/-! ### Hypotheses H1–H4 -/

/-- **Hopf C*-bundle exactness (classical algebraic topology).** For `n >= 3` and an irreducible
homogeneous polynomial `f` of degree `d`, the canonical projection `C^n \ X -> CP^{n-1} \ X*`
induces a surjective homomorphism on fundamental groups whose kernel is the central cyclic subgroup
generated by the scalar fiber loop `t -> exp(2 * pi * i * t) * v`. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (f : MvPolynomial (Fin n) ℂ),
    3 ≤ n → Irreducible f → f.IsHomogeneous d →
    ∀ (v : ↥(zeroSet f)ᶜ) (γ : Path v v),
      (∀ t : unitInterval,
        (γ t).1 = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) • v.1) →
      ∀ (hv0 : v.1 ≠ 0) (hp : Projectivization.mk ℂ v.1 hv0 ∈ (projImage (zeroSet f))ᶜ),
        ∃ ψ : FundamentalGroup ↥(zeroSet f)ᶜ v →*
            FundamentalGroup ↥(projImage (zeroSet f))ᶜ ⟨Projectivization.mk ℂ v.1 hv0, hp⟩,
          Function.Surjective ψ ∧ ψ.ker = Subgroup.zpowers (FundamentalGroup.fromPath ⟦γ⟧)

/-- **Abelianization and fiber winding degree (classical algebraic topology).** For `n >= 3` and
an irreducible homogeneous polynomial `f` of degree `d`, the abelianization of `pi_1(C^n \ X, v)`
is infinite cyclic (`H_1(C^n \ X; Z) ~= Z`), and the scalar fiber loop `t -> exp(2*pi*i*t) * v`
maps to `+-d` (matching the degree-`d` homogeneity `f(exp(2*pi*i*t) * v) = exp(2*pi*i*d*t) * f(v)`). -/
def H2 : Prop :=
  ∀ (n d : ℕ) (f : MvPolynomial (Fin n) ℂ),
    3 ≤ n → Irreducible f → f.IsHomogeneous d →
    ∀ (v : ↥(zeroSet f)ᶜ) (γ : Path v v),
      (∀ t : unitInterval,
        (γ t).1 = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) • v.1) →
      ∃ φ : FundamentalGroup ↥(zeroSet f)ᶜ v →* Multiplicative ℤ,
        Function.Surjective φ ∧
        φ.ker = commutator (FundamentalGroup ↥(zeroSet f)ᶜ v) ∧
        (Multiplicative.toAdd (φ (FundamentalGroup.fromPath ⟦γ⟧))).natAbs = d

/-- **Degree invariance (Zariski Multiplicity Conjecture for homogeneous cones).** For `n >= 3`,
a zero-fixing ambient homeomorphism `h : (C^n, f^{-1}(0), 0) ~= (C^n, g^{-1}(0), 0)` between the
affine cones of irreducible homogeneous polynomials `f, g` forces `deg(f) = deg(g)`.

Proved for `n = 3` and whenever `dim Sing(X) <= 2` (Zariski, Ephraim, Sampaio); open in general. -/
def H3 : Prop :=
  ∀ (n df dg : ℕ) (f g : MvPolynomial (Fin n) ℂ),
    3 ≤ n → Irreducible f → Irreducible g →
    f.IsHomogeneous df → g.IsHomogeneous dg →
    (∃ h : (Fin n → ℂ) ≃ₜ (Fin n → ℂ), h '' zeroSet f = zeroSet g ∧ h 0 = 0) →
    df = dg

/-- **Non-cyclic center open core.** Equal-degree irreducible homogeneous hypersurfaces (`n >= 3`,
`d >= 2`) admitting a zero-fixing ambient cone homeomorphism whose affine complement fundamental
group `pi_1(C^n \ X, v)` has a non-cyclic center (e.g., Milnor fiber Euler characteristic `0`).

When `center(pi_1(C^n \ X, v))` is cyclic, the glue unconditionally proves from `H1`, `H2`, and
`H3` that `h_*` aligns the scalar fiber kernels `<zeta_X>` and `<zeta_Y>`, yielding
`pi_1(CP^{n-1} \ X*) ~=* pi_1(CP^{n-1} \ Y*)`. -/
def H4 : Prop :=
  ∀ (n d : ℕ) (f g : MvPolynomial (Fin n) ℂ),
    3 ≤ n → 2 ≤ d → Irreducible f → Irreducible g →
    f.IsHomogeneous d → g.IsHomogeneous d →
    (∃ h : (Fin n → ℂ) ≃ₜ (Fin n → ℂ), h '' zeroSet f = zeroSet g ∧ h 0 = 0) →
    (∀ v : ↥(zeroSet f)ᶜ, ¬ IsCyclic (Subgroup.center (FundamentalGroup ↥(zeroSet f)ᶜ v))) →
    ∃ (x : ↥(projImage (zeroSet f))ᶜ) (y : ↥(projImage (zeroSet g))ᶜ),
      Nonempty (FundamentalGroup ↥(projImage (zeroSet f))ᶜ x ≃*
        FundamentalGroup ↥(projImage (zeroSet g))ᶜ y)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_199606.main := by
  intro h1 h2 h3 h4 n f g hif hig ⟨df, hdf⟩ ⟨dg, hdg⟩ hh
  match n with
  | 0 => exact solve_n0 hif
  | 1 => exact solve_n1 hif hig hdf hdg
  | 2 =>
    have hdf1 : df = 1 := degree_eq_one_of_irreducible_fin2 hif hdf
    have hdg1 : dg = 1 := degree_eq_one_of_irreducible_fin2 hig hdg
    subst hdf1; subst hdg1
    exact solve_degree_one hif hig hdf hdg
  | n + 3 =>
    have hn3 : 3 ≤ n + 3 := by omega
    have hdeq : df = dg := h3 (n + 3) df dg f g hn3 hif hig hdf hdg hh
    subst hdeq
    have hd_pos : 0 < df := degree_pos_of_irreducible hif hdf
    by_cases hd1 : df = 1
    · subst hd1
      exact solve_degree_one hif hig hdf hdg
    · have hd2 : 2 ≤ df := by omega
      by_cases hcyc : ∃ v : ↥(zeroSet f)ᶜ,
          IsCyclic (Subgroup.center (FundamentalGroup ↥(zeroSet f)ᶜ v))
      · obtain ⟨v, hv_cyc⟩ := hcyc
        obtain ⟨h, hXY, _⟩ := hh
        let h_aff : ↥(zeroSet f)ᶜ ≃ₜ ↥(zeroSet g)ᶜ :=
          h.subtype (fun u => not_congr (by
            constructor
            · intro hu; exact hXY ▸ Set.mem_image_of_mem h hu
            · intro hu
              rcases (hXY.symm ▸ hu) with ⟨w, hw, hweq⟩
              exact h.injective hweq ▸ hw))
        let w : ↥(zeroSet g)ᶜ := h_aff v
        obtain ⟨Φ⟩ := fundamental_of_homeomorph h_aff v
        have hv0 : v.1 ≠ 0 := ne_zero_of_eval_ne_zero hif hdf v.2
        have hw0 : w.1 ≠ 0 := ne_zero_of_eval_ne_zero hig hdg w.2
        have hpv : Projectivization.mk ℂ v.1 hv0 ∈ (projImage (zeroSet f))ᶜ :=
          proj_mem_compl_of_eval_ne_zero hdf v.2 hv0
        have hpw : Projectivization.mk ℂ w.1 hw0 ∈ (projImage (zeroSet g))ᶜ :=
          proj_mem_compl_of_eval_ne_zero hdg w.2 hw0
        let γf : Path v v := fiberPath hdf v
        let γg : Path w w := fiberPath hdg w
        obtain ⟨ψf, hψf_surj, hψf_ker⟩ :=
          h1 (n + 3) df f hn3 hif hdf v γf (fun _ => rfl) hv0 hpv
        obtain ⟨ψg, hψg_surj, hψg_ker⟩ :=
          h1 (n + 3) df g hn3 hig hdg w γg (fun _ => rfl) hw0 hpw
        obtain ⟨φf, hφf_surj, hφf_ker, hφf_deg⟩ :=
          h2 (n + 3) df f hn3 hif hdf v γf (fun _ => rfl)
        obtain ⟨φg, hφg_surj, hφg_ker, hφg_deg⟩ :=
          h2 (n + 3) df g hn3 hig hdg w γg (fun _ => rfl)
        have hζf_center : FundamentalGroup.fromPath ⟦γf⟧ ∈
            Subgroup.center (FundamentalGroup ↥(zeroSet f)ᶜ v) :=
          fiberLoop_mem_center hdf v
        have hζg_center : FundamentalGroup.fromPath ⟦γg⟧ ∈
            Subgroup.center (FundamentalGroup ↥(zeroSet g)ᶜ w) :=
          fiberLoop_mem_center hdg w
        have : (Subgroup.zpowers (FundamentalGroup.fromPath ⟦γf⟧)).Normal :=
          zpowers_normal_of_mem_center hζf_center
        have : (Subgroup.zpowers (FundamentalGroup.fromPath ⟦γg⟧)).Normal :=
          zpowers_normal_of_mem_center hζg_center
        obtain ⟨eQ⟩ := quotient_iso_of_cyclic_center Φ
          (FundamentalGroup.fromPath ⟦γf⟧) (FundamentalGroup.fromPath ⟦γg⟧)
          hζf_center hζg_center hv_cyc φf φg hφf_surj hφg_surj hφf_ker hφg_ker
          df hd_pos hφf_deg hφg_deg
        let e1 : (FundamentalGroup ↥(zeroSet f)ᶜ v ⧸
            Subgroup.zpowers (FundamentalGroup.fromPath ⟦γf⟧)) ≃*
            FundamentalGroup ↥(projImage (zeroSet f))ᶜ ⟨Projectivization.mk ℂ v.1 hv0, hpv⟩ :=
          (QuotientGroup.quotientMulEquivOfEq hψf_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective ψf hψf_surj)
        let e2 : (FundamentalGroup ↥(zeroSet g)ᶜ w ⧸
            Subgroup.zpowers (FundamentalGroup.fromPath ⟦γg⟧)) ≃*
            FundamentalGroup ↥(projImage (zeroSet g))ᶜ ⟨Projectivization.mk ℂ w.1 hw0, hpw⟩ :=
          (QuotientGroup.quotientMulEquivOfEq hψg_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective ψg hψg_surj)
        exact ⟨⟨Projectivization.mk ℂ v.1 hv0, hpv⟩,
          ⟨Projectivization.mk ℂ w.1 hw0, hpw⟩,
          ⟨e1.symm.trans (eQ.trans e2)⟩⟩
      · push Not at hcyc
        exact h4 (n + 3) df f g hn3 hd2 hif hig hdf hdg hh hcyc

end OMA.R_mo_199606_R2
