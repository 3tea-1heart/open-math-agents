import OMAStatements.S_mo_412827_c2
import Mathlib
open scoped Manifold ContDiff Polynomial TensorProduct
open Filter
namespace OMA.P_mo_412827_c2

theorem smooth_ext (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K L
  have h4 : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range x)) L := hx.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hx.1

theorem extend (R P L : Type) [CommRing R] [CommRing P] [Field L] [Algebra R P] [Algebra P L]
    [Algebra R L] [IsScalarTower R P L] [Algebra.FormallySmooth P L] (δ : Derivation R P L) :
    ∃ δ' : Derivation R L L, ∀ p, δ' (algebraMap P L p) = δ p := by
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R P L) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R P L z).mp hz
    have : Subsingleton (Algebra.H1Cotangent P L) :=
      Algebra.FormallySmooth.subsingleton_h1Cotangent
    rw [Subsingleton.elim w 0, map_zero]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (KaehlerDifferential.mapBaseChange R P L) (LinearMap.ker_eq_bot.2 hinj)
  let f : L ⊗[P] (Ω[P⁄R]) →ₗ[L] L := LinearMap.liftBaseChange L δ.liftKaehlerDifferential
  refine ⟨(f ∘ₗ g).compDer (KaehlerDifferential.D R L), fun p => ?_⟩
  have h : KaehlerDifferential.D R L (algebraMap P L p) =
      KaehlerDifferential.mapBaseChange R P L (1 ⊗ₜ KaehlerDifferential.D R P p) := by simp
  have h2 := LinearMap.congr_fun hg (1 ⊗ₜ KaehlerDifferential.D R P p)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  change f (g (KaehlerDifferential.D R L (algebraMap P L p))) = δ p
  rw [h, h2]
  simp [f]

theorem indep (Q : ℝ[X][X]) (h : ∀ t : ℝ, Q.eval₂ (Polynomial.evalRingHom t) (Real.exp t) = 0) :
    Q = 0 := by
  by_contra hQ
  have hlead : Q.leadingCoeff ≠ 0 := by simpa using hQ
  have key : Tendsto (fun t : ℝ => Q.leadingCoeff.eval t) atTop (nhds 0) := by
    have h1 : ∀ t : ℝ, Q.leadingCoeff.eval t =
        - ∑ i ∈ Finset.range Q.natDegree, (Q.coeff i).eval t * Real.exp (-((Q.natDegree - i : ℝ) * t)) := by
      intro t
      have h2 := h t
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h2
      have h3 : Real.exp (-(Q.natDegree * t)) * Real.exp t ^ Q.natDegree = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
      have h4 : ∑ i ∈ Finset.range Q.natDegree, (Q.coeff i).eval t * Real.exp (-((Q.natDegree - i : ℝ) * t))
          = Real.exp (-(Q.natDegree * t)) * ∑ i ∈ Finset.range Q.natDegree,
            Polynomial.evalRingHom t (Q.coeff i) * Real.exp t ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
        simp only [Polynomial.coe_evalRingHom]
        congr 2; ring
      rw [h4, eq_neg_of_add_eq_zero_left h2]
      simp only [Polynomial.coe_evalRingHom, Polynomial.coeff_natDegree]
      linear_combination (-Q.leadingCoeff.eval t) * h3
    have h5 : Tendsto (fun t : ℝ => - ∑ i ∈ Finset.range Q.natDegree,
        (Q.coeff i).eval t * Real.exp (-((Q.natDegree - i : ℝ) * t))) atTop (nhds (-∑ i ∈ Finset.range Q.natDegree, 0)) := by
      refine (tendsto_finsetSum _ fun i hi => ?_).neg
      have hi' : (i : ℝ) + 1 ≤ Q.natDegree := by exact_mod_cast Finset.mem_range.1 hi
      refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp (Polynomial.tendsto_div_exp_atTop (Q.coeff i)))
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [Function.comp, norm_mul, div_eq_mul_inv, ← Real.exp_neg]
      gcongr
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.2
      nlinarith
    simp only [Finset.sum_const_zero, neg_zero] at h5
    exact h5.congr fun t => (h1 t).symm
  exact hlead (by simpa using ((Polynomial.tendsto_nhds_iff _).1 key).1)

abbrev Sm := C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯

/-- evaluation of a polynomial in two variables at `x, e` -/
noncomputable def phi (x e : Sm) : ℝ[X][X] →ₐ[ℝ] Sm :=
  Polynomial.eval₂AlgHom (Polynomial.aeval x) e (fun _ => Commute.all _ _)

theorem phi_CX (x e : Sm) : phi x e (Polynomial.C Polynomial.X) = x := by simp [phi]

theorem phi_X (x e : Sm) : phi x e Polynomial.X = e := by simp [phi]

noncomputable def evt (t : ℝ) : Sm →+* ℝ where
  toFun f := f t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem phi_inj (x e : Sm) (hx : ∀ t, x t = t) (he : ∀ t, e t = Real.exp t) :
    Function.Injective (phi x e) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  refine indep Q fun t => ?_
  have h1 : (evt t).comp (phi x e : ℝ[X][X] →+* Sm) =
      Polynomial.eval₂RingHom (Polynomial.evalRingHom t) (Real.exp t) := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, phi_CX]
      simpa using (show evt t x = t from hx t)
    · simp only [RingHom.comp_apply, RingHom.coe_coe, phi_X]
      simpa using (show evt t e = Real.exp t from he t)
  have h2 := RingHom.congr_fun h1 Q
  simp only [RingHom.comp_apply, RingHom.coe_coe, hQ, map_zero] at h2
  exact h2.symm

theorem phi_range (x e : Sm) : (phi x e).range = Algebra.adjoin ℝ {x, e} := by
  apply le_antisymm
  · rintro _ ⟨Q, rfl⟩
    have hx : x ∈ Algebra.adjoin ℝ {x, e} := Algebra.subset_adjoin (by simp)
    have he : e ∈ Algebra.adjoin ℝ {x, e} := Algebra.subset_adjoin (by simp)
    change Polynomial.eval₂ _ e Q ∈ _
    rw [Polynomial.eval₂_eq_sum_range]
    refine sum_mem fun i _ => mul_mem ?_ (pow_mem he i)
    exact Algebra.adjoin_mono (by simp) (Polynomial.aeval_mem_adjoin_singleton ℝ x)
  · rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | rfl)
    · exact ⟨_, phi_CX _ _⟩
    · exact ⟨_, phi_X _ _⟩

theorem noZD (x e : Sm) (hx : ∀ t, x t = t) (he : ∀ t, e t = Real.exp t) (a b : Sm)
    (ha : a ∈ Algebra.adjoin ℝ {x, e}) (hb : b ∈ Algebra.adjoin ℝ {x, e}) (hab : a * b = 0) :
    a = 0 ∨ b = 0 := by
  rw [← phi_range] at ha hb
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  have h : p * q = 0 := phi_inj x e hx he (by simpa using hab)
  rcases mul_eq_zero.1 h with rfl | rfl <;> simp

theorem ext2 (k F L : Type) [Field k] [Field F] [CharZero F] [Field L] [Algebra k F]
    [Algebra k L] (ι : F →ₐ[k] L) (δ : Derivation k F F) :
    ∃ δ' : Derivation k L L, ∀ f, δ' (ι f) = ι (δ f) := by
  let _ : Algebra F L := ι.toRingHom.toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq fun r => (ι.commutes r).symm
  have := smooth_ext F L
  exact extend k F L ((Algebra.linearMap F L).compDer δ)

theorem gen56 (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (B : Subalgebra k A) [IsDomain B] (S : Submonoid A) (hS : ∀ b : B, b ≠ 0 → b.1 ∈ S)
    (I : Ideal (Localization S)) (hI : I.IsMaximal) :
    ∃ ι : FractionRing B →+* Localization S ⧸ I,
      Function.Injective ι ∧
      (∀ b : B, ι (algebraMap _ _ b) = Ideal.Quotient.mk I (algebraMap _ (Localization S) b.1)) ∧
      ∀ δ : Derivation k (FractionRing B) (FractionRing B),
        ∃ δ' : Derivation k (Localization S ⧸ I) (Localization S ⧸ I),
          ∀ f, δ' (ι f) = ι (δ f) := by
  let _ : Field (Localization S ⧸ I) := Ideal.Quotient.field I
  let j : B →ₐ[k] Localization S ⧸ I :=
    (Ideal.Quotient.mkₐ k I).comp ((IsScalarTower.toAlgHom k A (Localization S)).comp B.val)
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hb0
    have hu := (IsLocalization.map_units (Localization S) ⟨b.1, hS b hb0⟩).map (Ideal.Quotient.mk I)
    exact hu.ne_zero hb
  let ι : FractionRing B →ₐ[k] Localization S ⧸ I := IsFractionRing.liftAlgHom (g := j) hj
  have hι : ∀ b, ι (algebraMap _ _ b) = j b := fun b => IsFractionRing.lift_algebraMap hj b
  have : CharZero (FractionRing B) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  exact ⟨ι.toRingHom, ι.toRingHom.injective, hι, fun δ => ext2 k _ _ ι δ⟩

theorem final2 (k A L : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A] [Field L]
    [Algebra A L] [Algebra k L] [IsScalarTower k A L] (φ : k[X][X] →ₐ[k] A)
    (hj : ∀ q, algebraMap A L (φ q) = 0 → q = 0) :
    KaehlerDifferential.D k A (φ Polynomial.X) ≠
      φ Polynomial.X • KaehlerDifferential.D k A (φ (Polynomial.C Polynomial.X)) := by
  intro hD
  let j : k[X][X] →ₐ[k] L := (IsScalarTower.toAlgHom k A L).comp φ
  have hj' : Function.Injective j := (injective_iff_map_eq_zero _).2 hj
  let ι : FractionRing k[X][X] →ₐ[k] L := IsFractionRing.liftAlgHom (g := j) hj'
  have hι : ∀ b, ι (algebraMap _ _ b) = j b := fun b => IsFractionRing.lift_algebraMap hj' b
  let _ : Algebra k[X][X] L := j.toRingHom.toAlgebra
  let _ : Algebra (FractionRing k[X][X]) L := ι.toRingHom.toAlgebra
  have : IsScalarTower k[X][X] (FractionRing k[X][X]) L :=
    .of_algebraMap_eq fun r => (hι r).symm
  have : IsScalarTower k k[X][X] L := .of_algebraMap_eq fun r => (j.commutes r).symm
  have : CharZero (FractionRing k[X][X]) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have := smooth_ext (FractionRing k[X][X]) L
  have : Algebra.FormallySmooth k[X][X] (FractionRing k[X][X]) :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallySmooth k[X][X] L := .comp _ (FractionRing k[X][X]) _
  let δ : Derivation k k[X][X] k[X][X] := (Polynomial.derivative' (R := k[X])).restrictScalars k
  obtain ⟨δ', h'⟩ := extend k k[X][X] L ((Algebra.linearMap _ _).compDer δ)
  let d : Derivation k A L := δ'.compAlgebraMap A
  have dq : ∀ q, d (φ q) = j (Polynomial.derivative q) := h'
  have h3 := congrArg d.liftKaehlerDifferential hD
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D, dq, dq] at h3
  simp at h3

theorem sol (x e : Sm) (hx : ∀ t, x t = t) (he : ∀ t, e t = Real.exp t) :
    (∃ S : Submonoid Sm,
      (∀ a, a ∈ S ↔ a ∈ Algebra.adjoin ℝ {x, e} ∧ a ≠ 0) ∧
      ∀ I : Ideal (Localization S), I.IsMaximal →
        ∃ ι : FractionRing (Algebra.adjoin ℝ {x, e}) →+* Localization S ⧸ I,
          Function.Injective ι ∧
          (∀ b : Algebra.adjoin ℝ {x, e},
            ι (algebraMap _ _ b) = Ideal.Quotient.mk I (algebraMap _ (Localization S) b.1)) ∧
          ∀ δ : Derivation ℝ (FractionRing (Algebra.adjoin ℝ {x, e}))
              (FractionRing (Algebra.adjoin ℝ {x, e})),
            ∃ δ' : Derivation ℝ (Localization S ⧸ I) (Localization S ⧸ I),
              ∀ f, δ' (ι f) = ι (δ f)) ∧
    KaehlerDifferential.D ℝ Sm e ≠ e • KaehlerDifferential.D ℝ Sm x := by
  have h10 : (1 : Sm) ≠ 0 := fun h => one_ne_zero (α := ℝ) (congrArg (evt 0) h)
  let S : Submonoid Sm :=
    { carrier := {a | a ∈ Algebra.adjoin ℝ {x, e} ∧ a ≠ 0}
      one_mem' := ⟨one_mem _, h10⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun h =>
        (noZD x e hx he a b ha.1 hb.1 h).elim ha.2 hb.2⟩ }
  have hS : ∀ a, a ∈ S ↔ a ∈ Algebra.adjoin ℝ {x, e} ∧ a ≠ 0 := fun _ => Iff.rfl
  clear_value S
  have hB : IsDomain (Algebra.adjoin ℝ {x, e}) := by
    have : Nontrivial (Algebra.adjoin ℝ {x, e}) := ⟨1, 0, fun h => h10 (congrArg Subtype.val h)⟩
    have : NoZeroDivisors (Algebra.adjoin ℝ {x, e}) := ⟨fun {a b} h => by
      have := noZD x e hx he a b a.2 b.2 (congrArg Subtype.val h)
      exact this.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)⟩
    exact NoZeroDivisors.to_isDomain _
  refine ⟨⟨S, hS, fun I hI => ?_⟩, ?_⟩
  · exact gen56 ℝ Sm _ S (fun b hb => (hS _).2 ⟨b.2, fun h => hb (Subtype.ext h)⟩) I hI
  · have hnt : Nontrivial (Localization S) := by
      refine ⟨⟨1, 0, fun h => ?_⟩⟩
      have h1 : algebraMap Sm (Localization S) 1 = 0 := by rw [map_one, h]
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff S (Localization S) _).1 h1
      exact ((hS _).1 m.2).2 (by rw [← hm, mul_one])
    obtain ⟨I, hI⟩ := Ideal.exists_maximal (Localization S)
    let _ : Field (Localization S ⧸ I) := Ideal.Quotient.field I
    have h := final2 ℝ Sm (Localization S ⧸ I) (phi x e) (by
      intro b hb
      by_contra hb0
      have hbS : phi x e b ∈ S := (hS _).2 ⟨phi_range x e ▸ ⟨b, rfl⟩, fun h => hb0
        (phi_inj x e hx he (by rw [h, map_zero]))⟩
      have hu := (IsLocalization.map_units (Localization S) ⟨_, hbS⟩).map (Ideal.Quotient.mk I)
      exact hu.ne_zero hb)
    rwa [phi_X, phi_CX] at h

end OMA.P_mo_412827_c2

theorem OMA.solution : type_of% @OMA.S_mo_412827_c2.main := by
  intro x e hx he
  exact OMA.P_mo_412827_c2.sol x e hx he
