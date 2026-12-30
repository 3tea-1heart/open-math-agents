import OMAReductions.R_mo_243113_R3_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_243113_R3_H3_R2_H3
open OMA.S_mo_243113 OMA.R_mo_243113_R3 IsLocalRing Ideal

section RegularPS
variable {R : Type} [CommRing R]
lemma powerSeries_regular [IsRegularLocalRing R] : IsRegularLocalRing (PowerSeries R) := by
  let c := PowerSeries.constantCoeff (R := R)
  have heq : Ideal.span {(PowerSeries.X : PowerSeries R)} = RingHom.ker c := by
    ext x; exact (Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff)
  have hX : (PowerSeries.X : PowerSeries R) ∈ maximalIdeal _ := by
    exact fun h ↦ not_isUnit_zero (M₀ := R) (by simpa [c] using h.map c)
  have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
    (x := (PowerSeries.X : PowerSeries R)) PowerSeries.X_mul_injective
    (by simpa [ringJacobson_eq_maximalIdeal] using hX)
  have hc : Function.Surjective c := PowerSeries.constantCoeff_surj
  rw [heq, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hc)] at hd
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hd, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), ← Nat.cast_one,
    ← Nat.cast_add, Nat.cast_le]
  have h := PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_isPrime
    (P := maximalIdeal (PowerSeries R))
  rwa [map_maximalIdeal_of_surjective c hc] at h

lemma mvPowerSeries_regular [IsRegularLocalRing R] (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero => exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | succ n ih =>
    have := powerSeries_regular (R := MvPowerSeries (Fin n) R)
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv R n).symm.toRingEquiv

end RegularPS

noncomputable section

section UFD
open OMA.R_mo_243113_R3.AuslanderBuchsbaum Module CategoryTheory Abelian
open scoped Pointwise TensorProduct
def localized_ideal_equiv {R : Type} [CommRing R] (T : Submonoid R) (I : Ideal R) :
    LocalizedModule T I ≃ₗ[Localization T] Ideal.map (algebraMap R (Localization T)) I := by
  let S := Localization T
  let J := Ideal.map (algebraMap R S) I
  let ψ : I →ₗ[R] J := {
    toFun := fun x => ⟨algebraMap R S x.1, Ideal.mem_map_of_mem _ x.2⟩
    map_add' := fun a b => by ext; exact map_add _ _ _
    map_smul' := fun r a => by ext; simp [Algebra.smul_def]
  }
  have : IsLocalizedModule T ψ := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      obtain ⟨u, hu⟩ := IsLocalization.map_units S s
      refine ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
      · have h1 : (u : S) * x.1 = (u : S) * y.1 := by
          simpa [hu, Algebra.smul_def] using congrArg Subtype.val hxy
        exact u.isUnit.mul_left_cancel h1
      · refine ⟨⟨(↑u⁻¹ : S) * y.1, Ideal.mul_mem_left J _ y.2⟩, Subtype.ext ?_⟩
        rw [Module.algebraMap_end_apply, Submodule.coe_smul_of_tower, Algebra.smul_def, ← hu,
          ← mul_assoc, Units.mul_inv, one_mul]
    · intro y
      have hy := y.2
      rw [IsLocalization.mem_map_algebraMap_iff T S] at hy
      obtain ⟨⟨x, s⟩, hxs⟩ := hy
      refine ⟨⟨x, s⟩, Subtype.ext ?_⟩
      rw [Submonoid.smul_def, Submodule.coe_smul_of_tower, Algebra.smul_def]
      change algebraMap R S s * y.1 = algebraMap R S x.1
      rw [mul_comm, hxs]
    · intro x y hxy
      have h1 : algebraMap R S x.1 = algebraMap R S y.1 := congrArg Subtype.val hxy
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists T S).mp h1
      exact ⟨c, Subtype.ext hc⟩
  exact (IsLocalizedModule.iso T ψ).extendScalarsOfIsLocalization T S

lemma stably_free_of_projective_of_res
    {Res : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M], ℕ → Prop}
    (base : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V],
      Res A V 0 ↔ ∃ k : ℕ, Nonempty (V ≃ₗ[A] (Fin k → A)))
    (step : ∀ {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V] {d : ℕ},
      Res A V (d+1) ↔ ∃ (W : Type) (_addW : AddCommGroup W) (_modW : Module A W) (k : ℕ)
        (f : W →ₗ[A] (Fin k → A)) (g : (Fin k → A) →ₗ[A] V),
        Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g ∧ Res A W d)
    {S : Type} [CommRing S] :
    ∀ (n : ℕ) (P : Type) [AddCommGroup P] [Module S P],
      Module.Projective S P → Res S P n →
      ∃ a b : ℕ, Nonempty ((P × (Fin a → S)) ≃ₗ[S] (Fin b → S))
  | 0, P, _, _, _, hres => by
    obtain ⟨k, ⟨e⟩⟩ := base.mp hres
    let e0 : (P × (Fin 0 → S)) ≃ₗ[S] P := {
      toFun := Prod.fst
      invFun := fun p => (p, fun i => i.elim0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨_, f⟩ => Prod.ext rfl (funext fun i => i.elim0)
      right_inv := fun _ => rfl
    }
    exact ⟨0, k, ⟨e0.trans e⟩⟩
  | n + 1, P, _, _, hP, hres => by
    obtain ⟨K, _, _, k, f, g, hf, hg, hex, hK⟩ := step.mp hres
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
    have hgs : ∀ p : P, g (s p) = p := fun p => LinearMap.congr_fun hs p
    have hsplit : ∀ v : Fin k → S, v - s (g v) ∈ LinearMap.range f := fun v => by
      rw [hex, LinearMap.mem_ker, map_sub, hgs (g v), sub_self]
    choose retK hretK using hsplit
    let eSplit : (P × K) ≃ₗ[S] (Fin k → S) := {
      toFun := fun x => s x.1 + f x.2
      invFun := fun v => (g v, retK v)
      map_add' := fun x y => by simp [map_add]; abel
      map_smul' := fun c x => by simp [map_smul]
      left_inv := fun ⟨p, u⟩ => by
        apply Prod.ext
        · have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
          simp [map_add, hgs p, h0]
        · apply hf
          rw [hretK]
          have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
          simp [map_add, hgs p, h0]
      right_inv := fun v => by
        change s (g v) + f (retK v) = v
        rw [hretK]
        abel
    }
    have hprojK : Module.Projective S K := by
      have : Module.Projective S (P × K) := Module.Projective.of_equiv eSplit.symm
      exact Module.Projective.of_split (LinearMap.inr S P K) (LinearMap.snd S P K)
        (by ext x; rfl)
    obtain ⟨a, b, ⟨eK⟩⟩ := stably_free_of_projective_of_res base step n K hprojK hK
    refine ⟨b, k + a, ⟨?_⟩⟩
    have e1 : (P × (Fin b → S)) ≃ₗ[S] (P × (K × (Fin a → S))) :=
      LinearEquiv.prodCongr (LinearEquiv.refl S P) eK.symm
    have e2 : (P × (K × (Fin a → S))) ≃ₗ[S] ((P × K) × (Fin a → S)) :=
      LinearEquiv.prodAssoc S P K (Fin a → S) |>.symm
    have e3 : ((P × K) × (Fin a → S)) ≃ₗ[S] ((Fin k → S) × (Fin a → S)) :=
      LinearEquiv.prodCongr eSplit (LinearEquiv.refl S (Fin a → S))
    have e4 : ((Fin k → S) × (Fin a → S)) ≃ₗ[S] (Fin (k + a) → S) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin a) S S).symm.trans
        (LinearEquiv.funCongrLeft S S finSumFinEquiv.symm)
    exact e1.trans (e2.trans (e3.trans e4))

lemma fin_rank_le_of_injective {S : Type} [CommRing S] [IsDomain S] {m n : ℕ}
    (f : (Fin m → S) →ₗ[S] (Fin n → S)) (hf : Function.Injective f) : m ≤ n := by
  let K := FractionRing S
  have hinjK : Function.Injective (f.baseChange K) := by
    have : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
    exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hle := LinearMap.finrank_le_finrank_of_injective hinjK
  have h1 : Module.finrank K (K ⊗[S] (Fin m → S)) = m := by
    let b := (Pi.basisFun S (Fin m)).baseChange K
    simp [Module.finrank_eq_card_basis b]
  have h2 : Module.finrank K (K ⊗[S] (Fin n → S)) = n := by
    let b := (Pi.basisFun S (Fin n)).baseChange K
    simp [Module.finrank_eq_card_basis b]
  omega

lemma isPrincipal_of_stably_free_ideal {S : Type} [CommRing S] [IsDomain S]
    {p : Ideal S} (hp : p ≠ ⊥) {a b : ℕ}
    (e : (p × (Fin a → S)) ≃ₗ[S] (Fin b → S)) : p.IsPrincipal := by
  obtain ⟨p₀, hp₀, hp₀ne⟩ := p.ne_bot_iff.mp hp
  let eFin : (S × (Fin a → S)) ≃ₗ[S] (Fin (1 + a) → S) :=
    (LinearEquiv.prodCongr (LinearEquiv.funUnique (Fin 1) S S).symm (LinearEquiv.refl S _)).trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin a) S S).symm.trans
        (LinearEquiv.funCongrLeft S S finSumFinEquiv.symm))
  let ι : (p × (Fin a → S)) →ₗ[S] (S × (Fin a → S)) :=
    LinearMap.prodMap p.subtype LinearMap.id
  have hι_inj : Function.Injective ι := fun x y hxy =>
    Prod.ext (Subtype.ext (by simpa [ι] using congrArg Prod.fst hxy))
      (by simpa [ι] using congrArg Prod.snd hxy)
  have hba : b ≤ 1 + a :=
    fin_rank_le_of_injective ((eFin.toLinearMap.comp ι).comp e.symm.toLinearMap)
      (eFin.injective.comp (hι_inj.comp e.symm.injective))
  let μ₀_left : S →ₗ[S] p := {
    toFun := fun s => ⟨s * p₀, Ideal.mul_mem_left p s hp₀⟩
    map_add' := fun s₁ s₂ => Subtype.ext (add_mul s₁ s₂ p₀)
    map_smul' := fun r s => Subtype.ext (by simp [smul_eq_mul, mul_assoc])
  }
  let μ₀ : (S × (Fin a → S)) →ₗ[S] (p × (Fin a → S)) :=
    LinearMap.prodMap μ₀_left LinearMap.id
  have hμ₀_inj : Function.Injective μ₀ := fun x y hxy =>
    Prod.ext
      (mul_right_cancel₀ hp₀ne (by simpa [μ₀, μ₀_left] using congrArg (fun z : p × (Fin a → S) => z.1.1) hxy))
      (by simpa [μ₀] using congrArg Prod.snd hxy)
  have hab : 1 + a ≤ b :=
    fin_rank_le_of_injective ((e.toLinearMap.comp μ₀).comp eFin.symm.toLinearMap)
      (e.injective.comp (hμ₀_inj.comp eFin.symm.injective))
  have hb_eq : b = 1 + a := le_antisymm hba hab
  let e' : (p × (Fin a → S)) ≃ₗ[S] (S × (Fin a → S)) :=
    e.trans ((LinearEquiv.funCongrLeft S S (finCongr hb_eq.symm)).trans eFin.symm)
  let A : Module.End S (S × (Fin a → S)) := ι.comp e'.symm.toLinearMap
  let d : S := LinearMap.det A
  have hd_mem : d ∈ p := by
    let bBase : Basis (Unit ⊕ Fin a) S (S × (Fin a → S)) :=
      (Basis.singleton Unit S).prod (Pi.basisFun S (Fin a))
    let M : Matrix (Unit ⊕ Fin a) (Unit ⊕ Fin a) S := LinearMap.toMatrix bBase bBase A
    have hd_eq : d = M.det := (LinearMap.det_toMatrix bBase A).symm
    rw [hd_eq, Matrix.det_apply']
    apply Ideal.sum_mem
    intro σ _
    apply Ideal.mul_mem_left
    let i₀ : Unit ⊕ Fin a := σ.symm (Sum.inl ())
    have hmem0 : M (σ i₀) i₀ ∈ p := by
      have hσ : σ i₀ = Sum.inl () := σ.apply_symm_apply (Sum.inl ())
      rw [hσ]
      change (LinearMap.toMatrix bBase bBase A) (Sum.inl ()) i₀ ∈ p
      rw [LinearMap.toMatrix_apply]
      have hrepr : bBase.repr (A (bBase i₀)) (Sum.inl ()) = (A (bBase i₀)).1 := by
        simp [bBase]
      rw [hrepr]
      exact (e'.symm (bBase i₀)).1.2
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Unit ⊕ Fin a => M (σ i) i)
      (Finset.mem_univ i₀)]
    exact Ideal.mul_mem_right _ _ hmem0
  have hd_dvd : ∀ y ∈ p, d ∣ y := by
    intro y hy
    let μy_left : S →ₗ[S] p := {
      toFun := fun s => ⟨y * s, Ideal.mul_mem_right s p hy⟩
      map_add' := fun s₁ s₂ => Subtype.ext (mul_add y s₁ s₂)
      map_smul' := fun r s => Subtype.ext (by simp [smul_eq_mul]; ring)
    }
    let μy : (S × (Fin a → S)) →ₗ[S] (p × (Fin a → S)) :=
      LinearMap.prodMap μy_left LinearMap.id
    let B : Module.End S (S × (Fin a → S)) := e'.toLinearMap.comp μy
    have hAB : A.comp B = LinearMap.prodMap (LinearMap.mulLeft S y) LinearMap.id := by
      ext ⟨s, v⟩ <;> simp [A, B, ι, μy, μy_left]
    have hdet : LinearMap.det A * LinearMap.det B = y := by
      rw [← LinearMap.det_comp, hAB, LinearMap.det_prodMap, LinearMap.det_mulLeft, LinearMap.det_id,
        mul_one]
    exact ⟨LinearMap.det B, hdet.symm⟩
  refine ⟨d, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem p).mpr hd_mem)⟩
  intro y hy
  exact Ideal.mem_span_singleton.mpr (hd_dvd y hy)

lemma uniqueFactorizationMonoid_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank ≤ d → UniqueFactorizationMonoid R
  | 0, R, _, _, hd => by
    have hd0 : (maximalIdeal R).spanFinrank = 0 := Nat.le_zero.mp hd
    let : Field R := (isField_of_spanFinrank_maximalIdeal_zero hd0).toField
    infer_instance
  | d + 1, R, _, _, hd => by
    by_cases h0 : (maximalIdeal R).spanFinrank = 0
    · let : Field R := (isField_of_spanFinrank_maximalIdeal_zero h0).toField
      infer_instance
    have : IsDomain R := isDomain_of_isRegularLocalRing R
    have hne_bot : maximalIdeal R ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal R).spanFinrank = 0 := by simp [hbot]
      exact h0 this
    obtain ⟨x, hx, hx2, _⟩ := exists_notMem_sq_and_notMem_primes hne_bot Set.finite_empty
      (fun _ h => h.elim) (fun _ h => h.elim)
    have hx_prime : Prime x := prime_of_notMem_maximalIdeal_sq hx hx2
    rw [UniqueFactorizationMonoid.iff_localizationAway_of_prime hx_prime]
    let S := Localization.Away x
    have : IsDomain S := IsLocalization.Away.isDomain S hx_prime.ne_zero
    have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers x) S inferInstance
    rw [UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
    intro p hp hp_ht
    have hp_ne_bot : p ≠ ⊥ := p.ne_bot_of_height_eq_one hp_ht
    have hflat_p : Module.Flat S p := by
      apply flat_of_localized_maximal
      intro q hq
      let Sq := Localization.AtPrime q
      let Q : Ideal R := q.comap (algebraMap R S)
      have : Q.IsPrime := Ideal.IsPrime.comap (algebraMap R S)
      have hxQ : x ∉ Q := by
        intro hxmem
        have hunit : IsUnit (algebraMap R S x) := IsLocalization.Away.algebraMap_isUnit x
        exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hxmem hunit)
      have hQlt : Q < maximalIdeal R :=
        lt_of_le_of_ne (le_maximalIdeal (inferInstance : Q.IsPrime).ne_top)
          (fun hEq => hxQ (hEq ▸ hx))
      have hQht : Q.height < (maximalIdeal R).height :=
        Ideal.height_strict_mono_of_isPrime_of_isPrime hQlt
      have : IsRegularLocalRing (Localization.AtPrime Q) :=
        isRegularLocalRing_localization_atPrime Q
      have hdimQ : ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞) =
          (Q.height : WithBot ℕ∞) := by
        rw [IsRegularLocalRing.spanFinrank_maximalIdeal, ← maximalIdeal_height_eq_ringKrullDim,
          ← IsLocalization.height_under Q.primeCompl, IsLocalization.AtPrime.under_maximalIdeal _ Q]
      have hdimR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) =
          ((maximalIdeal R).height : WithBot ℕ∞) := by
        rw [IsRegularLocalRing.spanFinrank_maximalIdeal, ← maximalIdeal_height_eq_ringKrullDim]
      have hsfQ_lt : (maximalIdeal (Localization.AtPrime Q)).spanFinrank < (maximalIdeal R).spanFinrank := by
        have hlt : ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞) <
            ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by
          rw [hdimQ, hdimR]
          exact WithBot.coe_lt_coe.mpr hQht
        exact_mod_cast hlt
      have hUFD_Q : UniqueFactorizationMonoid (Localization.AtPrime Q) :=
        uniqueFactorizationMonoid_of_isRegularLocalRing_aux d (Localization.AtPrime Q) (by omega)
      let eIso : Localization.AtPrime Q ≃ₐ[R] Sq :=
        IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := Submonoid.powers x) q
      have hUFD_Sq : UniqueFactorizationMonoid Sq :=
        eIso.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid hUFD_Q
      have : IsDomain Sq := IsLocalization.isDomain_localization q.primeCompl_le_nonZeroDivisors
      let pq : Ideal Sq := p.map (algebraMap S Sq)
      have hpq_princ : pq.IsPrincipal := by
        by_cases hpq_le : p ≤ q
        · have hdisj : Disjoint (q.primeCompl : Set S) (p : Set S) := by
            rw [Set.disjoint_left]
            intro a ha hap
            exact ha (hpq_le hap)
          have : pq.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl Sq p hp hdisj
          have hht_pq : pq.height = 1 := by
            rw [← IsLocalization.height_under q.primeCompl,
              IsLocalization.under_map_of_isPrime_disjoint q.primeCompl Sq hp hdisj, hp_ht]
          exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hht_pq
        · have htop : pq = ⊤ := by
            obtain ⟨a, hap, haq⟩ := SetLike.not_le_iff_exists.mp hpq_le
            have hu : IsUnit (algebraMap S Sq a) :=
              IsLocalization.map_units (M := q.primeCompl) Sq ⟨a, haq⟩
            exact Ideal.eq_top_of_isUnit_mem pq (Ideal.mem_map_of_mem _ hap) hu
          exact ⟨1, by rw [htop]; exact Ideal.span_singleton_one.symm⟩
      have hpq_ne_bot : pq ≠ ⊥ := by
        have hinj : Function.Injective (algebraMap S Sq) :=
          IsLocalization.injective Sq q.primeCompl_le_nonZeroDivisors
        intro hbot
        apply hp_ne_bot
        exact (Ideal.map_eq_bot_iff_of_injective hinj).mp hbot
      obtain ⟨g, hg⟩ := hpq_princ
      have hg0 : g ≠ 0 := fun h => hpq_ne_bot (by simp [hg, h])
      let mulG : Sq →ₗ[Sq] pq := {
        toFun := fun s => ⟨s * g, by rw [hg, Ideal.mem_span_singleton]; exact ⟨s, mul_comm s g⟩⟩
        map_add' := fun a b => Subtype.ext (add_mul a b g)
        map_smul' := fun r a => Subtype.ext (by simp [smul_eq_mul, mul_assoc])
      }
      let eFree : Sq ≃ₗ[Sq] pq := LinearEquiv.ofBijective mulG
        ⟨fun a b hab => mul_right_cancel₀ hg0 (congrArg Subtype.val hab),
         fun ⟨y, hy⟩ => by
           rw [hg, Ideal.mem_span_singleton] at hy
           obtain ⟨s, rfl⟩ := hy
           exact ⟨s, Subtype.ext (mul_comm s g)⟩⟩
      have : Module.Free Sq pq := Module.Free.of_equiv eFree
      have : Module.Free Sq (LocalizedModule q.primeCompl p) :=
        Module.Free.of_equiv (localized_ideal_equiv q.primeCompl p).symm
      have : Module.Flat Sq (LocalizedModule q.primeCompl p) := inferInstance
      have : Module.Flat S Sq := IsLocalization.flat Sq q.primeCompl
      exact Module.Flat.trans S Sq (LocalizedModule q.primeCompl p)
    have : Module.Finite S p := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian p)
    have : Module.FinitePresentation S p := Module.finitePresentation_of_finite S p
    have hproj_p : Module.Projective S p := Module.Flat.projective_of_finitePresentation
    obtain ⟨Res, base, step⟩ := resolutionRules
    let P : Ideal R := p.under R
    have : Module.Finite R P := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian P)
    have hpdP := hasProjectiveDimensionLE_of_isRegularLocalRing (R := R) P
    have hresP := resOfPD base step (maximalIdeal R).spanFinrank P hpdP
    have hresLoc := resLoc base step (Submonoid.powers x) hresP
    have hmapP : Ideal.map (algebraMap R S) P = p :=
      IsLocalization.map_under (Submonoid.powers x) S p
    let eP : LocalizedModule (Submonoid.powers x) P ≃ₗ[S] p :=
      (localized_ideal_equiv (Submonoid.powers x) P).trans (LinearEquiv.ofEq _ _ hmapP)
    have hres_p := resEquiv base step eP hresLoc
    obtain ⟨a, b, ⟨eSF⟩⟩ := stably_free_of_projective_of_res base step (maximalIdeal R).spanFinrank p hproj_p hres_p
    exact isPrincipal_of_stably_free_ideal hp_ne_bot eSF

lemma uniqueFactorizationMonoid_of_isRegularLocalRing (R : Type) [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R :=
  uniqueFactorizationMonoid_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R le_rfl

end UFD

end

section Koenig

private def compStep {X : ℕ → Type*} (f : ∀ n, X (n + 1) → X n)
    {m n : ℕ} (h : m ≤ n) : X n → X m :=
  Nat.leRec id (fun {k} _ ih x => ih (f k x)) h

private lemma compStep_refl {X : ℕ → Type*} (f : ∀ n, X (n + 1) → X n) (m : ℕ) (x : X m) :
    compStep f (le_refl m) x = x := by
  simp [compStep]

private lemma compStep_succ {X : ℕ → Type*} (f : ∀ n, X (n + 1) → X n)
    {m n : ℕ} (h : m ≤ n) (x : X (n + 1)) :
    compStep f (Nat.le_succ_of_le h) x = compStep f h (f n x) := by
  unfold compStep
  exact congrFun (Nat.leRec_succ (motive := fun k _ => X k → X m) id (fun {k} _ ih y => ih (f k y)) h) x

private lemma compStep_trans {X : ℕ → Type*} (f : ∀ n, X (n + 1) → X n)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : X c) :
    compStep f hab (compStep f hbc x) = compStep f (hab.trans hbc) x := by
  induction c, hbc using Nat.le_induction with
  | base => rw [compStep_refl]
  | succ k hk ih =>
    rw [compStep_succ f hk, compStep_succ f (hab.trans hk), ih (f k x)]

private lemma compStep_step {X : ℕ → Type*} (f : ∀ n, X (n + 1) → X n)
    {m n : ℕ} (h : m + 1 ≤ n) (x : X n) :
    f m (compStep f h x) = compStep f (Nat.le_of_succ_le h) x := by
  have h1 := compStep_trans f (Nat.le_succ m) h x
  simpa [compStep_succ, compStep_refl] using h1

lemma koenig_tower {X : ℕ → Type*} [∀ n, Finite (X n)]
    (hne : ∀ n, Nonempty (X n)) (f : ∀ n, X (n + 1) → X n) :
    ∃ g : ∀ n, X n, ∀ n, f n (g (n + 1)) = g n := by
  classical
  let Ext : ∀ m, X m → Prop := fun m x => ∀ n (h : m ≤ n), ∃ y : X n, compStep f h y = x
  have h0 : ∃ x : X 0, Ext 0 x := by
    let seq : ℕ → X 0 := fun n => compStep f (Nat.zero_le n) (Classical.arbitrary (X n))
    obtain ⟨x₀, hinf⟩ := Finite.exists_infinite_fiber seq
    refine ⟨x₀, fun n _ => ?_⟩
    obtain ⟨N, hNmem, hNgt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt n
    refine ⟨compStep f (le_of_lt hNgt) (Classical.arbitrary (X N)), ?_⟩
    rw [compStep_trans f (Nat.zero_le n) (le_of_lt hNgt)]
    exact hNmem
  have hstep : ∀ m (x : X m), Ext m x → ∃ x' : X (m + 1), Ext (m + 1) x' ∧ f m x' = x := by
    intro m x hx
    choose y hy using fun k : ℕ => hx (m + 1 + k) (by omega)
    let seq : ℕ → X (m + 1) := fun k => compStep f (by omega : m + 1 ≤ m + 1 + k) (y k)
    obtain ⟨x', hinf⟩ := Finite.exists_infinite_fiber seq
    refine ⟨x', fun n hn => ?_, ?_⟩
    · obtain ⟨k, hkmem, hkgt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt (n - (m + 1))
      have hkle : n ≤ m + 1 + k := by omega
      refine ⟨compStep f hkle (y k), ?_⟩
      rw [compStep_trans f hn hkle]
      exact hkmem
    · obtain ⟨⟨k, hkmem⟩⟩ := hinf.nonempty
      have hseq : compStep f (by omega : m + 1 ≤ m + 1 + k) (y k) = x' := hkmem
      rw [← hseq, compStep_step f (by omega : m + 1 ≤ m + 1 + k) (y k), hy k]
  let chain : ∀ n, {x : X n // Ext n x} := fun n =>
    Nat.rec ⟨h0.choose, h0.choose_spec⟩
      (fun m prev => ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.1⟩) n
  exact ⟨fun n => (chain n).1, fun n => (hstep n (chain n).1 (chain n).2).choose_spec.2⟩

end Koenig

section UFDStabilization

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [UniqueFactorizationMonoid R] [UniqueFactorizationMonoid S]

lemma multiset_rel_card_eq {α β : Type*} {r : α → β → Prop} {s : Multiset α} {t : Multiset β}
    (h : Multiset.Rel r s t) : s.card = t.card := by
  induction h with
  | zero => rfl
  | cons _ _ ih => simp [ih]

lemma card_factors_mul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    (UniqueFactorizationMonoid.factors (a * b)).card =
      (UniqueFactorizationMonoid.factors a).card + (UniqueFactorizationMonoid.factors b).card := by
  have hrel := UniqueFactorizationMonoid.factors_mul ha hb
  rw [multiset_rel_card_eq hrel, Multiset.card_add]

lemma card_factors_multiset_prod (m : Multiset R) (hm : ∀ x ∈ m, x ≠ 0) :
    (UniqueFactorizationMonoid.factors m.prod).card =
      (m.map fun x => (UniqueFactorizationMonoid.factors x).card).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [UniqueFactorizationMonoid.factors_one]
  | cons a m ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha0 : a ≠ 0 := hm a (Multiset.mem_cons_self a m)
    have hm0 : m.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hm 0 (Multiset.mem_cons_of_mem h) rfl)
    rw [card_factors_mul ha0 hm0, ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))]

lemma card_factors_le_map (φ : R →+* S) (hloc : ∀ x : R, IsUnit (φ x) → IsUnit x)
    {x : R} (hfx : φ x ≠ 0) :
    (UniqueFactorizationMonoid.factors x).card ≤ (UniqueFactorizationMonoid.factors (φ x)).card := by
  have hx0 : x ≠ 0 := fun h => hfx (by simp [h])
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hx0
  have hmap : φ ((UniqueFactorizationMonoid.factors x).prod) * φ u = φ x := by
    rw [← map_mul, hu]
  have hassoc : Associated ((UniqueFactorizationMonoid.factors x).map φ).prod (φ x) :=
    ⟨u.map φ.toMonoidHom, by simpa [map_multiset_prod] using hmap⟩
  rw [← hassoc.card_factors_eq]
  have hne : ∀ y ∈ (UniqueFactorizationMonoid.factors x).map φ, y ≠ 0 := by
    intro y hy h0
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hy
    have hprod0 : ((UniqueFactorizationMonoid.factors x).map φ).prod = 0 :=
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨q, hq, h0⟩)
    rw [map_multiset_prod, hprod0, zero_mul] at hmap
    exact hfx hmap.symm
  rw [card_factors_multiset_prod _ hne]
  have hge1 : ∀ q ∈ UniqueFactorizationMonoid.factors x,
      1 ≤ (UniqueFactorizationMonoid.factors (φ q)).card := by
    intro q hq
    have hqirr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq
    have hqnu : ¬ IsUnit (φ q) := fun hu => hqirr.not_isUnit (hloc q hu)
    have hq0 : φ q ≠ 0 := hne (φ q) (Multiset.mem_map_of_mem φ hq)
    have hpos := (UniqueFactorizationMonoid.factors_pos hq0).mpr hqnu
    exact Multiset.card_pos.mpr (ne_of_gt hpos)
  calc
    (UniqueFactorizationMonoid.factors x).card
        = ((UniqueFactorizationMonoid.factors x).map fun _ => (1 : ℕ)).sum := by simp
    _ ≤ ((UniqueFactorizationMonoid.factors x).map fun q =>
          (UniqueFactorizationMonoid.factors (φ q)).card).sum := by
        generalize UniqueFactorizationMonoid.factors x = m at hge1 ⊢
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a m ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact Nat.add_le_add (hge1 a (Multiset.mem_cons_self a m))
            (ih fun q hq => hge1 q (Multiset.mem_cons_of_mem hq))
    _ = (((UniqueFactorizationMonoid.factors x).map φ).map fun y =>
          (UniqueFactorizationMonoid.factors y).card).sum := by
        rw [Multiset.map_map]; rfl

lemma irreducible_of_card_factors_eq_one {x : R} (hx0 : x ≠ 0)
    (hc : (UniqueFactorizationMonoid.factors x).card = 1) : Irreducible x := by
  obtain ⟨q, hq⟩ := Multiset.card_eq_one.mp hc
  have hqirr : Irreducible q :=
    UniqueFactorizationMonoid.irreducible_of_factor q (by rw [hq]; simp)
  have hprod := UniqueFactorizationMonoid.factors_prod hx0
  rw [hq, Multiset.prod_singleton] at hprod
  exact hprod.irreducible_iff.mp hqirr

lemma map_irreducible_of_card_eq (φ : R →+* S) (hloc : ∀ x : R, IsUnit (φ x) → IsUnit x)
    {d q : R} (hfd : φ d ≠ 0)
    (heq : (UniqueFactorizationMonoid.factors d).card =
      (UniqueFactorizationMonoid.factors (φ d)).card)
    (hq : Irreducible q) (hqd : q ∣ d) : Irreducible (φ q) := by
  obtain ⟨r, rfl⟩ := hqd
  have hfq0 : φ q ≠ 0 := fun h => hfd (by rw [map_mul, h, zero_mul])
  have hfr0 : φ r ≠ 0 := fun h => hfd (by rw [map_mul, h, mul_zero])
  have hq0 : q ≠ 0 := hq.ne_zero
  have hr0 : r ≠ 0 := fun h => hfr0 (by simp [h])
  rw [map_mul, card_factors_mul hq0 hr0, card_factors_mul hfq0 hfr0] at heq
  have hq1 : (UniqueFactorizationMonoid.factors q).card = 1 := by
    have hpos : 0 < (UniqueFactorizationMonoid.factors q).card :=
      Multiset.card_pos.mpr (ne_of_gt ((UniqueFactorizationMonoid.factors_pos hq0).mpr hq.not_isUnit))
    by_contra hne1
    have hge2 : 2 ≤ (UniqueFactorizationMonoid.factors q).card := by omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hpos)
    obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem ha
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [hm, h0, Multiset.card_cons, Multiset.card_zero] at hne1
      exact hne1 rfl
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hm_ne
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hq0
    rw [hm, Multiset.prod_cons, mul_assoc] at hu
    have hairr : Irreducible a := UniqueFactorizationMonoid.irreducible_of_factor a ha
    have hbirr : Irreducible b :=
      UniqueFactorizationMonoid.irreducible_of_factor b (hm ▸ Multiset.mem_cons_of_mem hb)
    have hmu_nu : ¬ IsUnit (m.prod * u) := by
      intro hu'
      have hbdvd : b ∣ m.prod * u := dvd_mul_of_dvd_left (Multiset.dvd_prod hb) _
      exact hbirr.not_isUnit (isUnit_of_dvd_unit hbdvd hu')
    rcases hq.isUnit_or_isUnit hu.symm with hau | hmu
    · exact hairr.not_isUnit hau
    · exact hmu_nu hmu
  have hle_q : 1 ≤ (UniqueFactorizationMonoid.factors (φ q)).card := by
    have := card_factors_le_map φ hloc hfq0; omega
  have hle_r : (UniqueFactorizationMonoid.factors r).card ≤
      (UniqueFactorizationMonoid.factors (φ r)).card := card_factors_le_map φ hloc hfr0
  have hfq1 : (UniqueFactorizationMonoid.factors (φ q)).card = 1 := by omega
  exact irreducible_of_card_factors_eq_one hfq0 hfq1

end UFDStabilization

section PrimeAvoidanceAndArtinian

lemma exists_avoid_primes {R : Type*} [CommRing R] {s : ℕ} (π : Fin s → R)
    (hprime : ∀ l, Prime (π l))
    (hincomp : ∀ l₁ l₂, Ideal.span {π l₁} ≤ Ideal.span {π l₂} →
      Ideal.span {π l₁} = Ideal.span {π l₂})
    (l₀ : Fin s) {t : R} (ht : ¬ π l₀ ∣ t) :
    ∃ b : R, ∀ l : Fin s, ¬ π l ∣ (t + b * π l₀) := by
  classical
  let good : Finset (Fin s) := Finset.univ.filter fun k =>
    Ideal.span {π k} ≠ Ideal.span {π l₀} ∧ ¬ π k ∣ t
  let b : R := ∏ k ∈ good, π k
  refine ⟨b, fun l hdiv => ?_⟩
  by_cases heq : Ideal.span {π l} = Ideal.span {π l₀}
  · have hll0 : π l ∣ π l₀ := by
      rw [← Ideal.mem_span_singleton, heq]; exact Ideal.mem_span_singleton_self _
    have hdiv_t : π l ∣ t := by
      have h1 : π l ∣ b * π l₀ := dvd_mul_of_dvd_right hll0 b
      exact (dvd_add_left h1).mp hdiv
    have hl0l : π l₀ ∣ π l := by
      rw [← Ideal.mem_span_singleton, ← heq]; exact Ideal.mem_span_singleton_self _
    exact ht (hl0l.trans hdiv_t)
  · by_cases hlt : π l ∣ t
    · -- l is bad: π l ∣ t, so π l ∣ b * π l₀, impossible since π l is prime!
      have hdiv_prod : π l ∣ b * π l₀ := (dvd_add_right hlt).mp hdiv
      rcases (hprime l).dvd_or_dvd hdiv_prod with hb | hl0
      · have hex : ∀ (G : Finset (Fin s)), π l ∣ ∏ k ∈ G, π k → ∃ k ∈ G, π l ∣ π k := by
          intro G
          induction G using Finset.induction_on with
          | empty =>
            intro h1
            exfalso
            exact (hprime l).not_isUnit (isUnit_of_dvd_one h1)
          | @insert a g ha ih =>
            intro h1
            rw [Finset.prod_insert ha] at h1
            rcases (hprime l).dvd_or_dvd h1 with hla | hlg
            · exact ⟨a, Finset.mem_insert_self a g, hla⟩
            · obtain ⟨k, hk, hlk⟩ := ih hlg
              exact ⟨k, Finset.mem_insert_of_mem hk, hlk⟩
        obtain ⟨k, hkg, hlk⟩ := hex good hb
        have hle : Ideal.span {π k} ≤ Ideal.span {π l} :=
          Ideal.span_singleton_le_span_singleton.mpr hlk
        have hsp : Ideal.span {π k} = Ideal.span {π l} := hincomp k l hle
        have hkl : π k ∣ π l := by
          rw [← Ideal.mem_span_singleton, hsp]; exact Ideal.mem_span_singleton_self _
        exact (Finset.mem_filter.mp hkg).2.2 (hkl.trans hlt)
      · have hle : Ideal.span {π l₀} ≤ Ideal.span {π l} :=
          Ideal.span_singleton_le_span_singleton.mpr hl0
        exact heq (hincomp l₀ l hle).symm
    · -- l ∈ good, so π l ∣ b, hence π l ∣ b * π l₀, hence π l ∣ t, contradiction!
      have hlgood : l ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ l, heq, hlt⟩
      have hlb : π l ∣ b := Finset.dvd_prod_of_mem π hlgood
      have hdiv_t : π l ∣ t := (dvd_add_left (dvd_mul_of_dvd_left hlb _)).mp hdiv
      exact hlt hdiv_t

lemma loc_mk_surj {R : Type*} [CommRing R] (S : Submonoid R) (z : Localization S) :
    ∃ (a : R) (s : S), Localization.mk a s = z :=
  Localization.induction_on z fun p => ⟨p.1, p.2, rfl⟩

lemma isField_localization_quot_prime {R : Type*} [CommRing R] {s : ℕ} (π : Fin s → R)
    (hprime : ∀ l, Prime (π l))
    (hincomp : ∀ l₁ l₂, Ideal.span {π l₁} ≤ Ideal.span {π l₂} →
      Ideal.span {π l₁} = Ideal.span {π l₂})
    (W : Submonoid R) (hW : ∀ x, x ∈ W ↔ ∀ l : Fin s, ¬ π l ∣ x)
    (l₀ : Fin s) :
    IsField (Localization W ⧸ Ideal.span {algebraMap R (Localization W) (π l₀)}) := by
  let RW := Localization W
  let q := Ideal.span {algebraMap R RW (π l₀)}
  have hnt : Nontrivial (RW ⧸ q) := by
    rw [Ideal.Quotient.nontrivial_iff]
    intro htop
    have h1 : (1 : RW) ∈ q := htop ▸ trivial
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨z, hz⟩ := h1
    obtain ⟨r, w, rfl⟩ := loc_mk_surj W z
    have h1eq : (1 : RW) = Localization.mk (1 : R) 1 := (Localization.mk_one).symm
    have hmul : algebraMap R RW (π l₀) * Localization.mk r w =
        Localization.mk (π l₀ * r) w := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
    rw [hmul] at hz
    have hrel := Localization.mk_eq_mk_iff.mp (h1eq.symm.trans hz)
    rw [Localization.r_iff_exists] at hrel
    obtain ⟨c, hc⟩ := hrel
    simp only [Submonoid.coe_one, one_mul, mul_one] at hc
    have hdiv : π l₀ ∣ (c : R) * (w : R) := ⟨(c : R) * r, by linear_combination hc⟩
    rcases (hprime l₀).dvd_or_dvd hdiv with hc' | hw'
    · exact (hW c).mp c.2 l₀ hc'
    · exact (hW w).mp w.2 l₀ hw'
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx0 => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t, w, rfl⟩ := loc_mk_surj W z
  have ht : ¬ π l₀ ∣ t := by
    intro hdiv
    apply hx0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨r, rfl⟩ := hdiv
    refine ⟨Localization.mk r w, ?_⟩
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  obtain ⟨b, hb⟩ := exists_avoid_primes π hprime hincomp l₀ ht
  let u : R := t + b * π l₀
  have huW : u ∈ W := (hW u).mpr hb
  refine ⟨Ideal.Quotient.mk q (Localization.mk (w : R) ⟨u, huW⟩), ?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk q), Ideal.Quotient.eq]
  have hsub : Localization.mk t w * Localization.mk (w : R) ⟨u, huW⟩ - 1 =
      algebraMap R RW (π l₀) * Localization.mk (-b) ⟨u, huW⟩ := by
    rw [Localization.mk_mul, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
    have h1 : (1 : RW) = Localization.mk (1 : R) 1 := (Localization.mk_one).symm
    rw [h1, sub_eq_add_neg, Localization.neg_mk, Localization.add_mk]
    apply Localization.mk_eq_mk_iff.mpr
    rw [Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, mul_one, u]
    ring
  rw [hsub]
  exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩

lemma isArtinian_quot_prod_of_fields {R : Type*} [CommRing R] :
    ∀ (l : List R), (∀ q ∈ l, IsField (R ⧸ Ideal.span {q})) →
      IsArtinian R (R ⧸ Ideal.span {l.prod})
  | [], _ => by
    rw [List.prod_nil, Ideal.span_singleton_one]
    haveI : Subsingleton (R ⧸ (⊤ : Ideal R)) := ⟨fun a b => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact Ideal.Quotient.eq.mpr trivial⟩
    haveI : Finite (R ⧸ (⊤ : Ideal R)) := Finite.of_subsingleton
    exact isArtinian_of_finite
  | q :: qs, hfields => by
    have hq : IsField (R ⧸ Ideal.span {q}) := hfields q (List.mem_cons_self ..)
    have ih : IsArtinian R (R ⧸ Ideal.span {qs.prod}) :=
      isArtinian_quot_prod_of_fields qs (fun r hr => hfields r (List.mem_cons_of_mem q hr))
    letI : Field (R ⧸ Ideal.span {q}) := hq.toField
    have hqArt : IsArtinian R (R ⧸ Ideal.span {q}) :=
      isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := Ideal.span {q}))
    -- Short exact sequence: 0 → K → R ⧸ (q * qs.prod) → R ⧸ (qs.prod) → 0
    -- where K is a quotient of R ⧸ (q) via x ↦ qs.prod * x!
    let I := Ideal.span {q * qs.prod}
    let J := Ideal.span {qs.prod}
    have hIJ : I ≤ J := Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left qs.prod q)
    let π : (R ⧸ I) →ₗ[R] (R ⧸ J) := Submodule.factor hIJ
    have hπ_surj : Function.Surjective π := Submodule.factor_surjective hIJ
    let K := LinearMap.ker π
    have hK_art : IsArtinian R K := by
      let ψ : (R ⧸ Ideal.span {q}) →ₗ[R] K :=
        (Ideal.span {q}).liftQ
          ((LinearMap.toSpanSingleton R (R ⧸ I) (Ideal.Quotient.mk I qs.prod)).codRestrict K
            fun r => by
              rw [LinearMap.mem_ker]
              change Submodule.factor hIJ (r • Ideal.Quotient.mk I qs.prod) = 0
              rw [map_smul]
              have h0 : Submodule.factor hIJ (Ideal.Quotient.mk I qs.prod) = 0 := by
                change Ideal.Quotient.mk J qs.prod = 0
                exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self qs.prod)
              rw [h0, smul_zero])
          (fun r hr => by
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            rw [LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply]
            change r • Ideal.Quotient.mk I qs.prod = 0
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
            rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
              Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact ⟨c, by ring⟩)
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨x, hx⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [LinearMap.mem_ker] at hx
        have hrJ : r ∈ J := by
          have hx' : Ideal.Quotient.mk J r = 0 := hx
          exact Ideal.Quotient.eq_zero_iff_mem.mp hx'
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hrJ
        refine ⟨Ideal.Quotient.mk (Ideal.span {q}) c, Subtype.ext ?_⟩
        change c • Ideal.Quotient.mk I qs.prod = Ideal.Quotient.mk I (qs.prod * c)
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_comm]
      exact isArtinian_of_surjective _ ψ hψ_surj
    have hQ_art : IsArtinian R ((R ⧸ I) ⧸ K) :=
      isArtinian_of_linearEquiv (π.quotKerEquivOfSurjective hπ_surj).symm
    exact (isArtinian_iff_submodule_quotient K).mpr ⟨hK_art, hQ_art⟩

lemma isArtinianRing_of_isArtinian_algebra (R B : Type*) [CommRing R] [CommRing B]
    [Algebra R B] [IsArtinian R B] : IsArtinianRing B :=
  isArtinian_of_tower R inferInstance

lemma isUnit_of_nonZeroDivisor_artinian {B : Type*} [CommRing B] [IsArtinianRing B]
    {a : B} (ha : ∀ b : B, a * b = 0 → b = 0) : IsUnit a := by
  let f : ℕ →o (Ideal B)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (Ideal.span {a ^ n}), fun m n hmn =>
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow a hmn)⟩
  obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes f
  have hle : Ideal.span {a ^ k} ≤ Ideal.span {a ^ (k + 1)} :=
    (hk (k + 1) (Nat.le_succ k)).ge
  have hmem : a ^ k ∈ Ideal.span {a ^ (k + 1)} := hle (Ideal.mem_span_singleton_self _)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
  have hpow : ∀ n (x : B), a ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ', mul_assoc] at hx
      exact ih x (ha _ hx)
  have hab : a ^ k * (1 - a * b) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hb, sub_self]
  have h1 : a * b = 1 := sub_eq_zero.mp (hpow k _ hab) |>.symm
  exact isUnit_iff_exists_inv.mpr ⟨b, h1⟩

end PrimeAvoidanceAndArtinian

section MainTheorem

lemma tau_surj {Λ : Type} [CommRing Λ] {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb h)).toRingHom :=
  fun y => ⟨MvPowerSeries.rename (Fin.castLEEmb h) y, MvPowerSeries.killCompl_rename_app y⟩

lemma tau_constantCoeff {Λ : Type} [CommRing Λ] {m n : ℕ} (h : m ≤ n)
    (x : MvPowerSeries (Fin n) Λ) :
    MvPowerSeries.constantCoeff ((MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb h)) x) =
      MvPowerSeries.constantCoeff x := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_killCompl,
    Finsupp.embDomain_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma tau_isUnit_iff {Λ : Type} [CommRing Λ] {m n : ℕ} (h : m ≤ n)
    (x : MvPowerSeries (Fin n) Λ) :
    IsUnit ((MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb h)) x) ↔ IsUnit x := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.isUnit_iff_constantCoeff,
    tau_constantCoeff]

lemma dvd_of_dvd_mul_prod_primes {R : Type*} [CommRing R] [IsDomain R]
    {t x : R} : ∀ (l : List R), (∀ p ∈ l, Prime p) → (∀ p ∈ l, ¬ p ∣ t) →
      t ∣ l.prod * x → t ∣ x
  | [], _, _, h => by simpa using h
  | p :: ps, hp, hnd, hdiv => by
    have hpp : Prime p := hp p (List.mem_cons_self ..)
    have hndp : ¬ p ∣ t := hnd p (List.mem_cons_self ..)
    rw [List.prod_cons, mul_assoc] at hdiv
    obtain ⟨y, hy⟩ := hdiv
    have hp_ty : p ∣ t * y := ⟨ps.prod * x, hy.symm⟩
    have hp_y : p ∣ y := (hpp.dvd_or_dvd hp_ty).resolve_left hndp
    obtain ⟨y', rfl⟩ := hp_y
    have hps_x : ps.prod * x = t * y' := mul_left_cancel₀ hpp.ne_zero (by linear_combination hy)
    exact dvd_of_dvd_mul_prod_primes ps (fun q hq => hp q (List.mem_cons_of_mem p hq))
      (fun q hq => hnd q (List.mem_cons_of_mem p hq)) ⟨y', hps_x⟩

lemma artinian_localization_finish {Tinf Ainf : Type} [CommRing Tinf] [CommRing Ainf]
    (θinf : Tinf →+* Ainf) {s r₀ : ℕ} (π : Fin s → Tinf)
    (hπ_prime : ∀ l, Prime (π l))
    (hπ_incomp : ∀ l₁ l₂, Ideal.span {π l₁} ≤ Ideal.span {π l₂} →
      Ideal.span {π l₁} = Ideal.span {π l₂})
    (W : Submonoid Tinf) (hW : ∀ x, x ∈ W ↔ ∀ l : Fin s, ¬ π l ∣ x)
    (hW_nzd : ∀ t ∈ W, ∀ a : Ainf, θinf t * a = 0 → a = 0)
    (e : Fin r₀ → Ainf) (hΦinf_surj : ∀ a : Ainf, ∃ v : Fin r₀ → Tinf, ∑ k, θinf (v k) * e k = a)
    (dinf uinf : Tinf) (huinf_unit : IsUnit uinf) (hdinf_eq : dinf = (∏ l : Fin s, π l) * uinf)
    (hdinf_kill : θinf dinf = 0) :
    (∃ U : Finset (Ideal Ainf),
      (∀ P ∈ U, P ∈ (⊥ : Ideal Ainf).minimalPrimes) ∧
      ∀ a b : Ainf, a * b = 0 → b ≠ 0 → ∃ P ∈ U, a ∈ P) ∧
    (∀ a : Ainf, (∀ b : Ainf, a * b = 0 → b = 0) →
      ∃ t ∈ W, ∃ b : Ainf, a * b = θinf t) := by
  classical
  let W_A : Submonoid Ainf := W.map θinf.toMonoidHom
  let TW := Localization W
  let B := Localization W_A
  let ιB : Ainf →+* B := algebraMap Ainf B
  have hιB_inj : Function.Injective ιB := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [IsLocalization.map_eq_zero_iff W_A B] at ha
    obtain ⟨⟨_, ⟨t, ht, rfl⟩⟩, hta⟩ := ha
    exact hW_nzd t ht a hta
  let gTW : TW →+* B := IsLocalization.map B θinf (show W ≤ W_A.comap θinf from fun t ht => ⟨t, ht, rfl⟩)
  let dW : TW := algebraMap Tinf TW dinf
  have hdW_kill : gTW dW = 0 := by
    change IsLocalization.map B θinf _ (algebraMap Tinf TW dinf) = 0
    rw [IsLocalization.map_eq, hdinf_kill, map_zero]
  let gQ : (TW ⧸ Ideal.span {dW}) →+* B := Ideal.Quotient.lift (Ideal.span {dW}) gTW (fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hdW_kill, zero_mul])
  letI : Algebra (TW ⧸ Ideal.span {dW}) B := gQ.toAlgebra
  haveI hQ_art : IsArtinianRing (TW ⧸ Ideal.span {dW}) := by
    have hprod_eq : Ideal.span {dW} =
        Ideal.span {(List.ofFn fun l : Fin s => algebraMap Tinf TW (π l)).prod} := by
      have huW : IsUnit (algebraMap Tinf TW uinf) := huinf_unit.map (algebraMap Tinf TW)
      have hdW_eq : dW = (List.ofFn fun l : Fin s => algebraMap Tinf TW (π l)).prod *
          algebraMap Tinf TW uinf := by
        simp only [dW, hdinf_eq, map_mul, map_prod]
        rw [List.prod_ofFn]
      rw [hdW_eq, Ideal.span_singleton_mul_right_unit huW]
    have hTW_art : IsArtinian TW (TW ⧸ Ideal.span
        {(List.ofFn fun l : Fin s => algebraMap Tinf TW (π l)).prod}) := by
      apply isArtinian_quot_prod_of_fields
      intro q hq
      rw [List.mem_ofFn] at hq
      obtain ⟨l, rfl⟩ := hq
      exact isField_localization_quot_prime π hπ_prime hπ_incomp W hW l
    have hTW_art' : IsArtinian TW (TW ⧸ Ideal.span {dW}) := by
      rw [hprod_eq]; exact hTW_art
    exact isArtinianRing_of_isArtinian_algebra TW (TW ⧸ Ideal.span {dW})
  haveI hB_fin : Module.Finite (TW ⧸ Ideal.span {dW}) B := by
    rw [Module.finite_def]
    refine ⟨Finset.univ.image (fun k : Fin r₀ => ιB (e k)), ?_⟩
    rw [eq_top_iff]
    intro b _
    obtain ⟨a, ⟨_, ⟨t, ht, rfl⟩⟩, rfl⟩ := loc_mk_surj W_A b
    obtain ⟨v, hv⟩ := hΦinf_surj a
    let stA : W_A := ⟨θinf t, ⟨t, ht, rfl⟩⟩
    have hmk : Localization.mk a stA =
        ∑ k : Fin r₀, gQ (Ideal.Quotient.mk _ (Localization.mk (v k) ⟨t, ht⟩)) * ιB (e k) := by
      have h1 : ∀ k : Fin r₀,
          gQ (Ideal.Quotient.mk _ (Localization.mk (v k) ⟨t, ht⟩)) * ιB (e k) =
          Localization.mk (θinf (v k) * e k) stA := by
        intro k
        have hg : gQ (Ideal.Quotient.mk _ (Localization.mk (v k) ⟨t, ht⟩)) =
            Localization.mk (θinf (v k)) stA := by
          change gTW (Localization.mk (v k) ⟨t, ht⟩) = Localization.mk (θinf (v k)) stA
          have hu : IsUnit (ιB (stA : Ainf)) := IsLocalization.map_units B stA
          apply hu.mul_left_cancel
          have hL : ιB (stA : Ainf) * gTW (Localization.mk (v k) ⟨t, ht⟩) =
              gTW (algebraMap Tinf TW t * Localization.mk (v k) ⟨t, ht⟩) := by
            rw [map_mul]
            congr 1
            change ιB (θinf t) = IsLocalization.map B θinf _ (algebraMap Tinf TW t)
            rw [IsLocalization.map_eq]
          have hM : algebraMap Tinf TW t * Localization.mk (v k) ⟨t, ht⟩ =
              algebraMap Tinf TW (v k) := by
            rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
              Localization.mk_mul, one_mul]
            apply Localization.mk_eq_mk_iff.mpr
            rw [Localization.r_iff_exists]
            refine ⟨1, ?_⟩
            simp only [Submonoid.coe_one, one_mul, mul_one]
          have hR : ιB (stA : Ainf) * Localization.mk (θinf (v k)) stA = ιB (θinf (v k)) := by
            rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
              Localization.mk_mul, one_mul]
            apply Localization.mk_eq_mk_iff.mpr
            rw [Localization.r_iff_exists]
            refine ⟨1, ?_⟩
            simp only [Submonoid.coe_one, one_mul, mul_one]
          rw [hL, hM, hR]
          exact IsLocalization.map_eq _ (v k)
        rw [hg]
        change Localization.mk (θinf (v k)) stA * Localization.mk (e k) 1 = _
        rw [Localization.mk_mul, mul_one]
      simp_rw [h1]
      rw [← hv]
      clear hv h1
      induction (Finset.univ : Finset (Fin r₀)) using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | @insert k fs hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
        rw [← Localization.add_mk_self]
    change Localization.mk a stA ∈ _
    rw [hmk]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hsm : gQ (Ideal.Quotient.mk _ (Localization.mk (v k) ⟨t, ht⟩)) * ιB (e k) =
        Ideal.Quotient.mk (Ideal.span {dW}) (Localization.mk (v k) ⟨t, ht⟩) • ιB (e k) := rfl
    rw [hsm]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
  haveI hB_art_mod : IsArtinian (TW ⧸ Ideal.span {dW}) B := inferInstance
  haveI hB_art : IsArtinianRing B := isArtinianRing_of_isArtinian_algebra (TW ⧸ Ideal.span {dW}) B
  haveI hB_noeth : IsNoetherianRing B := inferInstance
  have hmin_fin : (⊥ : Ideal B).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing B ⊥
  let UB : Finset (Ideal B) := hmin_fin.toFinset
  let U : Finset (Ideal Ainf) := UB.image (Ideal.comap ιB)
  refine ⟨⟨U, ?_, ?_⟩, ?_⟩
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    have hQmin : Q ∈ (⊥ : Ideal B).minimalPrimes := hmin_fin.mem_toFinset.mp hQ
    have hQprime : Q.IsPrime := hQmin.1.1
    refine ⟨⟨Ideal.comap_isPrime ιB Q, bot_le⟩, ?_⟩
    intro P' ⟨hP'prime, _⟩ hP'le
    have hdisj : Disjoint (W_A : Set Ainf) (P' : Set Ainf) := by
      rw [Set.disjoint_left]
      intro x hxW hxP'
      have hxQ : ιB x ∈ Q := hP'le hxP'
      have hxU : IsUnit (ιB x) := IsLocalization.map_units B ⟨x, hxW⟩
      exact hQprime.ne_top (Ideal.eq_top_of_isUnit_mem Q hxQ hxU)
    have hmapP' : (P'.map ιB).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint W_A B P' hP'prime hdisj
    have hmap_le : P'.map ιB ≤ Q := Ideal.map_le_iff_le_comap.mpr hP'le
    have hQ_le : Q ≤ P'.map ιB := hQmin.2 ⟨hmapP', bot_le⟩ hmap_le
    intro x hxQ
    have hmem : ιB x ∈ P'.map ιB := hQ_le hxQ
    have hcomap : (P'.map ιB).comap ιB = P' :=
      IsLocalization.comap_map_of_isPrime_disjoint W_A B hP'prime hdisj
    exact hcomap ▸ hmem
  · intro a b hab hb
    have hιa_nu : ¬ IsUnit (ιB a) := by
      intro hu
      have hb0 : ιB b = 0 := hu.mul_left_cancel (by rw [← map_mul, hab, map_zero, mul_zero])
      exact hb (hιB_inj (hb0.trans (map_zero ιB).symm))
    obtain ⟨Q, hQmax, haQ⟩ := Ideal.exists_le_maximal (Ideal.span {ιB a})
      (Ideal.span_singleton_ne_top hιa_nu)
    have hQprime : Q.IsPrime := hQmax.isPrime
    have hQmin : Q ∈ (⊥ : Ideal B).minimalPrimes := by
      refine ⟨⟨hQprime, bot_le⟩, fun Q' ⟨hQ'p, _⟩ hQ'le => ?_⟩
      have hQ'max : Q'.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal Q').mp hQ'p
      exact (hQ'max.eq_of_le hQmax.ne_top hQ'le).ge
    refine ⟨Q.comap ιB, Finset.mem_image.mpr ⟨Q, hmin_fin.mem_toFinset.mpr hQmin, rfl⟩, ?_⟩
    exact haQ (Ideal.mem_span_singleton_self _)
  · intro a ha
    have hιa_nzd : ∀ y : B, ιB a * y = 0 → y = 0 := by
      intro y hy
      obtain ⟨b, w, rfl⟩ := loc_mk_surj W_A y
      have hmul : Localization.mk (a * b) w = Localization.mk (0 : Ainf) 1 := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul] at hy
        exact hy.trans (Localization.mk_zero 1).symm
      have hrel := Localization.mk_eq_mk_iff.mp hmul
      rw [Localization.r_iff_exists] at hrel
      obtain ⟨⟨_, ⟨t, ht, rfl⟩⟩, htab⟩ := hrel
      simp only [Submonoid.coe_one, mul_zero, mul_one, one_mul] at htab
      have hab0 : a * b = 0 := hW_nzd t ht (a * b) htab
      have hb0 : b = 0 := ha b hab0
      rw [hb0, Localization.mk_zero]
    have hιa_unit : IsUnit (ιB a) := isUnit_of_nonZeroDivisor_artinian hιa_nzd
    obtain ⟨u, hu⟩ := hιa_unit
    obtain ⟨b, ⟨_, ⟨t, ht, rfl⟩⟩, hbu⟩ := loc_mk_surj W_A (↑u⁻¹ : B)
    let stA : W_A := ⟨θinf t, ⟨t, ht, rfl⟩⟩
    have hprod1 : Localization.mk (a * b) stA = Localization.mk (1 : Ainf) 1 := by
      have h1 : ιB a * (↑u⁻¹ : B) = 1 := by rw [← hu, Units.mul_inv]
      rw [← hbu, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul] at h1
      exact h1.trans (Localization.mk_one).symm
    have hrel := Localization.mk_eq_mk_iff.mp hprod1
    rw [Localization.r_iff_exists] at hrel
    obtain ⟨⟨_, ⟨t', ht', rfl⟩⟩, hteq⟩ := hrel
    simp only [Submonoid.coe_one, mul_one, one_mul] at hteq
    refine ⟨t' * t, W.mul_mem ht' ht, θinf t' * b, ?_⟩
    rw [map_mul]
    linear_combination hteq

theorem artinian_of_square_presentation
    (Λ : Type) [CommRing Λ] [IsDomain Λ]
    (d : ℕ → ℕ) (hd : ∀ j, d j ≤ d (j + 1))
    (hUFD : ∀ j, UniqueFactorizationMonoid (MvPowerSeries (Fin (d j)) Λ))
    (A : ℕ → Type) [∀ j, CommRing (A j)]
    (psi : ∀ j, A (j + 1) →+* A j)
    (θ : ∀ j, MvPowerSeries (Fin (d j)) Λ →+* A j)
    (hθ_compat : ∀ j x, psi j (θ (j + 1) x) =
      θ j ((MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb (hd j))) x))
    (r₀ : ℕ) (e : Fin r₀ → projLimRing A psi)
    (M : ∀ j, Matrix (Fin r₀) (Fin r₀) (MvPowerSeries (Fin (d j)) Λ))
    (hM_compat : ∀ j i k,
      (MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb (hd j))) (M (j + 1) i k) = M j i k)
    (hΦ_surj : ∀ j (a : A j), ∃ v : Fin r₀ → MvPowerSeries (Fin (d j)) Λ,
      ∑ k, θ j (v k) * (e k).val j = a)
    (hΦ_ker : ∀ j (v : Fin r₀ → MvPowerSeries (Fin (d j)) Λ),
      (∑ k, θ j (v k) * (e k).val j = 0) ↔ ∃ w : Fin r₀ → MvPowerSeries (Fin (d j)) Λ,
        (M j).mulVec w = v)
    (hd0 : MvPowerSeries.constantCoeff (M 0).det ≠ 0) :
    let Ainf := projLimRing A psi
    (∃ U : Finset (Ideal Ainf),
      (∀ P ∈ U, P ∈ (⊥ : Ideal Ainf).minimalPrimes) ∧
      ∀ a b : Ainf, a * b = 0 → b ≠ 0 → ∃ P ∈ U, a ∈ P) ∧
    (∀ a : Ainf, (∀ b : Ainf, a * b = 0 → b = 0) →
      ∃ i₁, ∀ i ≥ i₁, ∀ b : A i, a.val i * b = 0 → b = 0) := by
  classical
  letI := hUFD
  let T (j : ℕ) := MvPowerSeries (Fin (d j)) Λ
  let τ (j : ℕ) : T (j + 1) →+* T j :=
    (MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb (hd j))).toRingHom
  have hTdom : ∀ j, IsDomain (T j) := fun j => NoZeroDivisors.to_isDomain _
  letI := hTdom
  have hτ_det : ∀ j, τ j (M (j + 1)).det = (M j).det := by
    intro j
    rw [RingHom.map_det]
    congr 1
    exact Matrix.ext fun i k => hM_compat j i k
  have hdet_const : ∀ j, MvPowerSeries.constantCoeff (M j).det =
      MvPowerSeries.constantCoeff (M 0).det := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← hτ_det j]
      exact tau_constantCoeff (hd j) (M (j + 1)).det
  have hdet_ne : ∀ j, (M j).det ≠ 0 := by
    intro j h0
    apply hd0
    rw [← hdet_const j, h0, map_zero]
  -- Step 1: Ω((M j).det) is non-increasing, so it attains its minimum at some j₀
  let om (j : ℕ) : ℕ := (UniqueFactorizationMonoid.factors (M j).det).card
  have hom_anti : ∀ j, om (j + 1) ≤ om j := by
    intro j
    have h1 := card_factors_le_map (τ j) (fun x hu => (tau_isUnit_iff (hd j) x).mp hu)
      (by rw [hτ_det j]; exact hdet_ne j)
    rwa [hτ_det j] at h1
  have hmin : ∃ j₀, ∀ j, om j₀ ≤ om j := by
    let S : Set ℕ := Set.range om
    have hne : S.Nonempty := ⟨om 0, 0, rfl⟩
    obtain ⟨j₀, hj₀⟩ := Nat.sInf_mem hne
    refine ⟨j₀, fun j => ?_⟩
    rw [hj₀]
    exact Nat.sInf_le ⟨j, rfl⟩
  obtain ⟨j₀, hj₀⟩ := hmin
  let s : ℕ := om j₀
  have hom_eq : ∀ j ≥ j₀, om j = s := by
    intro j hj
    have hle : om j ≤ om j₀ := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ k _ ih => exact (hom_anti k).trans ih
    exact le_antisymm hle (hj₀ j)
  -- Step 2: König's lemma for compatible s-tuples of irreducible Associates of (M (j₀ + k)).det
  let Tuple (k : ℕ) :=
    { f : Fin s → Associates (T (j₀ + k)) //
      (∀ l, Irreducible (f l)) ∧ ∏ l : Fin s, f l = Associates.mk (M (j₀ + k)).det }
  have hTuple_fin : ∀ k, Finite (Tuple k) := by
    intro k
    let j := j₀ + k
    let B : Finset (Associates (T j)) :=
      ((UniqueFactorizationMonoid.factors (M j).det).map Associates.mk).toFinset
    have hmem : ∀ (t : Tuple k) (l : Fin s), t.1 l ∈ B := by
      intro t l
      rw [Multiset.mem_toFinset, Multiset.mem_map]
      obtain ⟨q, hq⟩ := Associates.mk_surjective (t.1 l)
      have hqirr : Irreducible q := Associates.irreducible_mk.mp (Eq.subst hq.symm (t.2.1 l))
      have hq_dvd : q ∣ (M j).det := by
        apply Associates.mk_dvd_mk.mp
        have h1 : t.1 l ∣ ∏ i : Fin s, t.1 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
        rw [t.2.2] at h1
        exact hq.symm ▸ h1
      obtain ⟨r, hr, hqr⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd
        (hdet_ne j) hqirr hq_dvd
      exact ⟨r, hr, (Associates.mk_eq_mk_iff_associated.mpr hqr.symm).trans hq⟩
    let emb : Tuple k → (Fin s → B) := fun t l => ⟨t.1 l, hmem t l⟩
    have hinj : Function.Injective emb := fun t₁ t₂ h =>
      Subtype.ext (funext fun l => congrArg Subtype.val (congrFun h l))
    exact Finite.of_injective emb hinj
  have hTuple_ne : ∀ k, Nonempty (Tuple k) := by
    intro k
    let j := j₀ + k
    let L := (UniqueFactorizationMonoid.factors (M j).det).toList
    have hLlen : L.length = s := by
      rw [Multiset.length_toList]
      exact hom_eq j (Nat.le_add_right j₀ k)
    let f : Fin s → Associates (T j) := fun l => Associates.mk (L.get ⟨l.1, by omega⟩)
    refine ⟨⟨f, ?_, ?_⟩⟩
    · intro l
      rw [Associates.irreducible_mk]
      have hmem : L.get ⟨l.1, by omega⟩ ∈ UniqueFactorizationMonoid.factors (M j).det := by
        rw [← Multiset.mem_toList]; exact List.get_mem L _
      exact UniqueFactorizationMonoid.irreducible_of_factor _ hmem
    · have hprod : (∏ l : Fin s, f l) = Associates.mk L.prod := by
        have h1 : (∏ l : Fin s, f l) = Associates.mk (∏ l : Fin s, L.get ⟨l.1, by omega⟩) :=
          (map_prod Associates.mkMonoidHom (fun l : Fin s => L.get ⟨l.1, by omega⟩) Finset.univ).symm
        rw [h1]
        congr 1
        have hfin : (∏ l : Fin s, L.get ⟨l.1, by omega⟩) = (List.ofFn fun l : Fin s => L.get ⟨l.1, by omega⟩).prod := by
          rw [List.prod_ofFn]
        rw [hfin]
        congr 1
        refine List.ext_get (by simp [hLlen]) (fun i h1 h2 => by simp)
      rw [hprod, Multiset.prod_toList]
      exact Associates.mk_eq_mk_iff_associated.mpr (UniqueFactorizationMonoid.factors_prod (hdet_ne j))
  let assocMap (k : ℕ) : Associates (T (j₀ + k + 1)) →* Associates (T (j₀ + k)) := {
    toFun := fun x => Quotient.liftOn x (fun r => Associates.mk (τ (j₀ + k) r))
      (fun a b hab => Associates.mk_eq_mk_iff_associated.mpr (hab.map (τ (j₀ + k)).toMonoidHom))
    map_one' := by change Associates.mk (τ (j₀ + k) 1) = 1; rw [map_one]; rfl
    map_mul' := fun x y => by
      obtain ⟨a, rfl⟩ := Associates.mk_surjective x
      obtain ⟨b, rfl⟩ := Associates.mk_surjective y
      change Associates.mk (τ (j₀ + k) (a * b)) =
        Associates.mk (τ (j₀ + k) a) * Associates.mk (τ (j₀ + k) b)
      rw [map_mul, Associates.mk_mul_mk] }
  let mapTuple (k : ℕ) (t : Tuple (k + 1)) : Tuple k := by
    refine ⟨fun l => assocMap k (t.1 l), ?_, ?_⟩
    · intro l
      obtain ⟨q, hq⟩ := Associates.mk_surjective (t.1 l)
      have hqirr : Irreducible q := Associates.irreducible_mk.mp (Eq.subst hq.symm (t.2.1 l))
      change Irreducible (assocMap k (t.1 l))
      rw [← hq]
      change Irreducible (Associates.mk (τ (j₀ + k) q))
      rw [Associates.irreducible_mk]
      have hq_dvd : q ∣ (M (j₀ + (k + 1))).det := by
        apply Associates.mk_dvd_mk.mp
        have h1 : t.1 l ∣ ∏ i : Fin s, t.1 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
        rw [t.2.2] at h1
        exact hq.symm ▸ h1
      have heq_om : (UniqueFactorizationMonoid.factors (M (j₀ + (k + 1))).det).card =
          (UniqueFactorizationMonoid.factors (τ (j₀ + k) (M (j₀ + (k + 1))).det)).card := by
        change om (j₀ + k + 1) = (UniqueFactorizationMonoid.factors (τ (j₀ + k) (M (j₀ + k + 1)).det)).card
        rw [hτ_det (j₀ + k)]
        change om (j₀ + k + 1) = om (j₀ + k)
        rw [hom_eq _ (by omega), hom_eq _ (by omega)]
      have hfd : τ (j₀ + k) (M (j₀ + (k + 1))).det ≠ 0 := by
        change τ (j₀ + k) (M (j₀ + k + 1)).det ≠ 0
        rw [hτ_det]; exact hdet_ne _
      exact map_irreducible_of_card_eq (τ (j₀ + k))
        (fun x hu => (tau_isUnit_iff (hd (j₀ + k)) x).mp hu) hfd heq_om hqirr hq_dvd
    · rw [← map_prod, t.2.2]
      change Associates.mk (τ (j₀ + k) (M (j₀ + k + 1)).det) = Associates.mk (M (j₀ + k)).det
      rw [hτ_det (j₀ + k)]
  obtain ⟨gt, hgt⟩ := koenig_tower hTuple_ne mapTuple
  -- Step 3: Lift each gt · l to compatible actual elements π l ∈ Tinf := projLimRing T τ
  let Tinf := projLimRing T τ
  have hlift_tail : ∀ l : Fin s, ∃ p : ∀ k : ℕ, T (j₀ + k),
      (∀ k, Associates.mk (p k) = (gt k).1 l) ∧
      ∀ k, τ (j₀ + k) (p (k + 1)) = p k := by
    intro l
    have h0 : ∃ x : T (j₀ + 0), Associates.mk x = (gt 0).1 l := Associates.mk_surjective _
    have hstep : ∀ k (x : T (j₀ + k)), Associates.mk x = (gt k).1 l →
        ∃ y : T (j₀ + (k + 1)), Associates.mk y = (gt (k + 1)).1 l ∧ τ (j₀ + k) y = x := by
      intro k x hx
      obtain ⟨q, hq⟩ := Associates.mk_surjective ((gt (k + 1)).1 l)
      have hmap : Associates.mk (τ (j₀ + k) q) = Associates.mk x := by
        rw [hx, ← hgt k]
        change Associates.mk (τ (j₀ + k) q) = assocMap k ((gt (k + 1)).1 l)
        rw [← hq]
        rfl
      obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp hmap
      obtain ⟨v, hv⟩ := tau_surj (Λ := Λ) (hd (j₀ + k)) (u : T (j₀ + k))
      have hv' : τ (j₀ + k) v = (u : T (j₀ + k)) := hv
      have hvunit : IsUnit v := (tau_isUnit_iff (hd (j₀ + k)) v).mp (by
        change IsUnit (τ (j₀ + k) v); rw [hv']; exact u.isUnit)
      refine ⟨q * v, ?_, ?_⟩
      · have hv1 : Associates.mk v = 1 :=
          (Associates.mk_eq_mk_iff_associated.mpr (associated_one_iff_isUnit.mpr hvunit)).trans
            Associates.mk_one
        have hmul : Associates.mk (q * v) = Associates.mk q * Associates.mk v :=
          (Associates.mk_mul_mk).symm
        rw [hmul, hv1, mul_one, hq]
      · rw [map_mul, hv']; exact hu
    let seq : ∀ k, {x : T (j₀ + k) // Associates.mk x = (gt k).1 l} := fun k =>
      Nat.rec ⟨h0.choose, h0.choose_spec⟩
        (fun m prev => ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.1⟩) k
    exact ⟨fun k => (seq k).1, fun k => (seq k).2, fun k => (hstep k (seq k).1 (seq k).2).choose_spec.2⟩
  -- Helper: extend any tail-compatible family (k ↦ x_k ∈ T (j₀ + k)) down to all j : ℕ
  have extend_down : ∀ (x : ∀ k, T (j₀ + k)), (∀ k, τ (j₀ + k) (x (k + 1)) = x k) →
      ∃ y : Tinf, ∀ k, y.val (j₀ + k) = x k := by
    intro x hx
    let f_le : ∀ {a b : ℕ}, a ≤ b → T b →+* T a := fun {a b} hab =>
      (MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb (by
        clear hx x
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => exact ih.trans (hd m)))).toRingHom
    have hf_step : ∀ {a b : ℕ} (hab : a ≤ b) (z : T (b + 1)),
        f_le (Nat.le_succ_of_le hab) z = f_le hab (τ b z) := by
      intro a b hab z
      ext deg
      change MvPowerSeries.coeff deg (MvPowerSeries.killCompl _ z) =
        MvPowerSeries.coeff deg (MvPowerSeries.killCompl _ (MvPowerSeries.killCompl _ z))
      rw [MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_killCompl]
      congr 1
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
        Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
      rfl
    let yfun : ∀ j, T j := fun j =>
      if h : j₀ ≤ j then
        (show j₀ + (j - j₀) = j by omega) ▸ x (j - j₀)
      else
        f_le (by omega : j ≤ j₀) (x 0)
    have hy_tail : ∀ k, yfun (j₀ + k) = x k := by
      intro k
      have hge : j₀ ≤ j₀ + k := Nat.le_add_right j₀ k
      simp only [yfun, dif_pos hge]
      have h1 : ∀ (m : ℕ) (hm : m = k) (h2 : j₀ + m = j₀ + k),
          (h2 ▸ x m : T (j₀ + k)) = x k := by
        rintro _ rfl _; rfl
      exact h1 (j₀ + k - j₀) (Nat.add_sub_cancel_left j₀ k) _
    have hy_mem : ∀ j, τ j (yfun (j + 1)) = yfun j := by
      intro j
      by_cases hj : j₀ ≤ j
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
        change τ (j₀ + k) (yfun (j₀ + (k + 1))) = yfun (j₀ + k)
        rw [hy_tail (k + 1), hy_tail k]
        exact hx k
      · by_cases hj1 : j₀ ≤ j + 1
        · have heq : j + 1 = j₀ := by omega
          have h0 : yfun (j + 1) = heq ▸ x 0 := by
            subst heq
            simp only [yfun, dif_pos le_rfl]
            have hcast : ∀ (m : ℕ) (hm : m = 0) (h2 : j + 1 + m = j + 1),
                (h2 ▸ x m : T (j + 1)) = x 0 := by rintro _ rfl _; rfl
            exact hcast (j + 1 - (j + 1)) (Nat.sub_self _) _
          subst heq
          change τ j (yfun (j + 1)) = yfun j
          rw [h0]
          simp only [yfun, dif_neg hj]
          ext deg
          rfl
        · simp only [yfun, dif_neg hj, dif_neg hj1]
          ext deg
          change MvPowerSeries.coeff deg (MvPowerSeries.killCompl _ (MvPowerSeries.killCompl _ (x 0))) =
            MvPowerSeries.coeff deg (MvPowerSeries.killCompl _ (x 0))
          rw [MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_killCompl, MvPowerSeries.coeff_killCompl]
          congr 1
          rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
            Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
          rfl
    exact ⟨⟨yfun, hy_mem⟩, hy_tail⟩
  choose p_tail hp_assoc hp_compat using hlift_tail
  choose π hπ_tail using fun l => extend_down (p_tail l) (hp_compat l)
  -- Prime property of (π l).val j for j ≥ j₀
  have hπ_prime_stage : ∀ l : Fin s, ∀ j ≥ j₀, Prime ((π l).val j) := by
    intro l j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hπ_tail l k]
    rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
    exact Associates.irreducible_mk.mp ((hp_assoc l k).symm ▸ (gt k).2.1 l)
  -- Factorization d_inf = u_inf * ∏ l, π l in Tinf!
  let dinf : Tinf := ⟨fun j => (M j).det, hτ_det⟩
  have hprod_assoc : ∀ k, Associated (∏ l : Fin s, (π l).val (j₀ + k)) (M (j₀ + k)).det := by
    intro k
    rw [← Associates.mk_eq_mk_iff_associated]
    rw [show Associates.mk (∏ l : Fin s, (π l).val (j₀ + k)) =
      ∏ l : Fin s, Associates.mk ((π l).val (j₀ + k)) from
      map_prod Associates.mkMonoidHom (fun l : Fin s => (π l).val (j₀ + k)) Finset.univ]
    convert (gt k).2.2 using 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hπ_tail l k, hp_assoc l k]
  choose u_tail hu_tail using hprod_assoc
  have hu_compat : ∀ k, τ (j₀ + k) (u_tail (k + 1) : T (j₀ + (k + 1))) = (u_tail k : T (j₀ + k)) := by
    intro k
    have h1 := congrArg (τ (j₀ + k)) (hu_tail (k + 1))
    rw [map_mul, map_prod] at h1
    have hprod_eq : (∏ l : Fin s, τ (j₀ + k) ((π l).val (j₀ + (k + 1)))) =
        ∏ l : Fin s, (π l).val (j₀ + k) :=
      Finset.prod_congr rfl fun l _ => (π l).property (j₀ + k)
    have hdet_k : τ (j₀ + k) (M (j₀ + (k + 1))).det = (M (j₀ + k)).det := hτ_det (j₀ + k)
    rw [hprod_eq, hdet_k, ← hu_tail k] at h1
    have hne : (∏ l : Fin s, (π l).val (j₀ + k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ => (hπ_prime_stage l (j₀ + k) (Nat.le_add_right j₀ k)).ne_zero
    exact mul_left_cancel₀ hne h1
  obtain ⟨uinf, huinf_tail⟩ := extend_down (fun k => (u_tail k : T (j₀ + k))) hu_compat
  have huinf_unit : IsUnit uinf := by
    have hall : ∀ j, IsUnit (uinf.val j) := by
      intro j
      by_cases hj : j₀ ≤ j
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [huinf_tail k]
        exact (u_tail k).isUnit
      · have h0 : IsUnit (uinf.val j₀) := by rw [← Nat.add_zero j₀, huinf_tail 0]; exact (u_tail 0).isUnit
        have hdown : ∀ m n, m ≤ n → IsUnit (uinf.val n) → IsUnit (uinf.val m) := by
          intro m n hmn hn
          induction n, hmn using Nat.le_induction with
          | base => exact hn
          | succ k _ ih => exact ih (uinf.property k ▸ hn.map (τ k))
        exact hdown j j₀ (by omega) h0
    choose uj huj using hall
    have hinv_mem : (fun j => (uj j)⁻¹.val) ∈ Tinf := by
      intro j
      change τ j (uj (j + 1))⁻¹.val = (uj j)⁻¹.val
      apply (uj j).isUnit.mul_left_cancel
      rw [Units.mul_inv]
      have h1 : (uj j : T j) = τ j (uj (j + 1) : T (j + 1)) := by
        rw [huj j, huj (j + 1), uinf.property j]
      rw [h1, ← map_mul, Units.mul_inv, map_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv_mem⟩, Subtype.ext (funext fun j => by
      change uinf.val j * (uj j)⁻¹.val = 1
      rw [← huj j, Units.mul_inv])⟩
  have hdinf_eq : dinf = (∏ l : Fin s, π l) * uinf := by
    apply Subtype.ext
    funext j
    have htail_eq : ∀ k, dinf.val (j₀ + k) = ((∏ l : Fin s, π l) * uinf).val (j₀ + k) := by
      intro k
      have hprod_val : ((∏ l : Fin s, π l) * uinf).val (j₀ + k) =
          (∏ l : Fin s, (π l).val (j₀ + k)) * uinf.val (j₀ + k) := by
        simpa using (map_mul ((Pi.evalRingHom T (j₀ + k)).comp Tinf.subtype) (∏ l : Fin s, π l) uinf).trans
          (by rw [map_prod]; rfl)
      rw [hprod_val, huinf_tail k, hu_tail k]
    by_cases hj : j₀ ≤ j
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj; exact htail_eq k
    · have hdown : ∀ m n, m ≤ n → dinf.val n = ((∏ l : Fin s, π l) * uinf).val n →
          dinf.val m = ((∏ l : Fin s, π l) * uinf).val m := by
        intro m n hmn hn
        induction n, hmn using Nat.le_induction with
        | base => exact hn
        | succ k _ ih =>
          apply ih
          rw [← dinf.property k, ← ((∏ l : Fin s, π l) * uinf).property k, hn]
      exact hdown j j₀ (by omega) (by simpa using htail_eq 0)
  -- Step 4: Divisibility criterion and primality of π l in Tinf
  have hπ_dvd_iff : ∀ (l : Fin s) (x : Tinf), π l ∣ x ↔ ∀ j ≥ j₀, (π l).val j ∣ x.val j := by
    intro l x
    constructor
    · rintro ⟨q, rfl⟩ j _
      exact ⟨q.val j, rfl⟩
    · intro hall
      choose q_tail hq_tail using fun k => hall (j₀ + k) (Nat.le_add_right j₀ k)
      have hq_compat : ∀ k, τ (j₀ + k) (q_tail (k + 1)) = q_tail k := by
        intro k
        have h1 := congrArg (τ (j₀ + k)) (hq_tail (k + 1))
        rw [map_mul] at h1
        have hx1 : τ (j₀ + k) (x.val (j₀ + (k + 1))) = x.val (j₀ + k) := x.property (j₀ + k)
        have hπ1 : τ (j₀ + k) ((π l).val (j₀ + (k + 1))) = (π l).val (j₀ + k) := (π l).property (j₀ + k)
        rw [hx1, hπ1, hq_tail k] at h1
        exact mul_left_cancel₀ (hπ_prime_stage l (j₀ + k) (Nat.le_add_right j₀ k)).ne_zero h1.symm
      obtain ⟨q, hq⟩ := extend_down q_tail hq_compat
      refine ⟨q, Subtype.ext (funext fun j => ?_)⟩
      have htail : ∀ k, x.val (j₀ + k) = (π l * q).val (j₀ + k) := fun k => by
        change x.val (j₀ + k) = (π l).val (j₀ + k) * q.val (j₀ + k)
        rw [hq k, hq_tail k]
      by_cases hj : j₀ ≤ j
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj; exact htail k
      · have hdown : ∀ m n, m ≤ n → x.val n = (π l * q).val n → x.val m = (π l * q).val m := by
          intro m n hmn hn
          induction n, hmn using Nat.le_induction with
          | base => exact hn
          | succ k _ ih =>
            apply ih
            rw [← x.property k, ← (π l * q).property k, hn]
        exact hdown j j₀ (by omega) (by simpa using htail 0)
  have hπ_prime : ∀ l : Fin s, Prime (π l) := by
    intro l
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      exact (hπ_prime_stage l j₀ le_rfl).ne_zero (congrArg (fun x : Tinf => x.val j₀) h0)
    · intro hu
      exact (hπ_prime_stage l j₀ le_rfl).not_unit (hu.map ((Pi.evalRingHom T j₀).comp Tinf.subtype))
    · intro a b hab
      by_contra hneither
      push Not at hneither
      obtain ⟨hna, hnb⟩ := hneither
      rw [hπ_dvd_iff] at hna hnb
      push Not at hna hnb
      obtain ⟨j₁, hj₁, hnd₁⟩ := hna
      obtain ⟨j₂, hj₂, hnd₂⟩ := hnb
      let j := max j₁ j₂
      have hj : j₀ ≤ j := le_trans hj₁ (le_max_left _ _)
      have hdown_dvd : ∀ {m n} (hmn : m ≤ n) (z : Tinf),
          (π l).val n ∣ z.val n → (π l).val m ∣ z.val m := by
        intro m n hmn z hdn
        induction n, hmn using Nat.le_induction with
        | base => exact hdn
        | succ k _ ih =>
          apply ih
          obtain ⟨c, hc⟩ := hdn
          refine ⟨τ k c, ?_⟩
          rw [← z.property k, ← (π l).property k, hc, map_mul]
      have hnd1' : ¬ (π l).val j ∣ a.val j := fun h => hnd₁ (hdown_dvd (le_max_left _ _) a h)
      have hnd2' : ¬ (π l).val j ∣ b.val j := fun h => hnd₂ (hdown_dvd (le_max_right _ _) b h)
      have habj : (π l).val j ∣ a.val j * b.val j := (hπ_dvd_iff l (a * b)).mp hab j hj
      rcases (hπ_prime_stage l j hj).dvd_or_dvd habj with ha | hb
      · exact hnd1' ha
      · exact hnd2' hb
  have hπ_incomp : ∀ l₁ l₂, Ideal.span {π l₁} ≤ Ideal.span {π l₂} →
      Ideal.span {π l₁} = Ideal.span {π l₂} := by
    intro l₁ l₂ hle
    apply le_antisymm hle
    have hdvd : π l₂ ∣ π l₁ := Ideal.span_singleton_le_span_singleton.mp hle
    obtain ⟨q, hq⟩ := hdvd
    have hqu : IsUnit q := by
      have hall : ∀ j ≥ j₀, IsUnit (q.val j) := by
        intro j hj
        have hj_eq : (π l₁).val j = (π l₂).val j * q.val j :=
          congrArg (fun z : Tinf => z.val j) hq
        have hirr1 := (hπ_prime_stage l₁ j hj).irreducible
        have hnu2 := (hπ_prime_stage l₂ j hj).not_unit
        exact (hirr1.isUnit_or_isUnit hj_eq).resolve_left hnu2
      have hall' : ∀ j, IsUnit (q.val j) := by
        intro j
        by_cases hj : j₀ ≤ j
        · exact hall j hj
        · have hdown : ∀ m n, m ≤ n → IsUnit (q.val n) → IsUnit (q.val m) := by
            intro m n hmn hn
            induction n, hmn using Nat.le_induction with
            | base => exact hn
            | succ k _ ih => exact ih (q.property k ▸ hn.map (τ k))
          exact hdown j j₀ (by omega) (hall j₀ le_rfl)
      choose uj huj using hall'
      have hinv : (fun j => (uj j)⁻¹.val) ∈ Tinf := by
        intro j
        change τ j (uj (j + 1))⁻¹.val = (uj j)⁻¹.val
        apply (uj j).isUnit.mul_left_cancel
        rw [Units.mul_inv]
        have h1 : (uj j : T j) = τ j (uj (j + 1) : T (j + 1)) := by
          rw [huj j, huj (j + 1), q.property j]
        rw [h1, ← map_mul, Units.mul_inv, map_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (funext fun j => by
        change q.val j * (uj j)⁻¹.val = 1
        rw [← huj j, Units.mul_inv])⟩
    obtain ⟨u, rfl⟩ := hqu
    exact Ideal.span_singleton_le_span_singleton.mpr ⟨↑u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
  -- Handle s = 0 separately: then dinf is a unit, so A j = 0 for all j!
  by_cases hs0 : s = 0
  · have hA0 : ∀ j (a : A j), a = 0 := by
      intro j a
      obtain ⟨v, rfl⟩ := hΦ_surj j a
      have hd_unit : IsUnit (M j).det := by
        have hd_eq : (M j).det = (∏ l : Fin s, (π l).val j) * uinf.val j := by
          simpa [dinf] using congrArg ((Pi.evalRingHom T j).comp Tinf.subtype) hdinf_eq
        have hprod1 : (∏ l : Fin s, (π l).val j) = 1 :=
          Finset.prod_eq_one fun l _ => False.elim (by have := l.isLt; omega)
        rw [hd_eq, hprod1, one_mul]
        exact huinf_unit.map ((Pi.evalRingHom T j).comp Tinf.subtype)
      obtain ⟨u, hu⟩ := hd_unit
      refine (hΦ_ker j v).mpr ⟨(↑u⁻¹ : T j) • ((M j).adjugate.mulVec v), ?_⟩
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, ← hu, Units.inv_mul, one_smul]
    refine ⟨⟨∅, by simp, fun a b _ hb => ?_⟩, fun a _ => ⟨0, fun i _ b _ => hA0 i b⟩⟩
    exact False.elim (hb (Subtype.ext (funext fun j => hA0 j (b.val j))))
  -- Now s > 0, so every t ∈ W has t.val j ≠ 0 for j ≥ jt!
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
  -- Step 5: Define W = {t ∈ Tinf | ∀ l, ¬ π l ∣ t}, prove stagewise nonzerodivisor on A_j
  let W : Submonoid Tinf := {
    carrier := {t | ∀ l : Fin s, ¬ π l ∣ t}
    one_mem' := fun l h => (hπ_prime l).not_unit (isUnit_of_dvd_one h)
    mul_mem' := fun {a b} ha hb l h =>
      ((hπ_prime l).dvd_or_dvd h).elim (ha l) (hb l) }
  have hW_stage : ∀ t ∈ W, ∃ jt ≥ j₀, ∀ j ≥ jt, ∀ a : A j, θ j (t.val j) * a = 0 → a = 0 := by
    intro t ht
    have hnd_each : ∀ l : Fin s, ∃ jl ≥ j₀, ¬ (π l).val jl ∣ t.val jl := by
      intro l
      have h := ht l
      rw [hπ_dvd_iff] at h
      push Not at h
      exact h
    choose jl hjl_ge hjl_nd using hnd_each
    let jt := max j₀ (Finset.univ.sup jl)
    refine ⟨jt, le_max_left _ _, fun j hj a ha => ?_⟩
    have hj_ge : j₀ ≤ j := le_trans (le_max_left _ _) hj
    have hnd_j : ∀ l : Fin s, ¬ (π l).val j ∣ t.val j := by
      intro l hdiv
      apply hjl_nd l
      have hle : jl l ≤ j := le_trans (le_trans (Finset.le_sup (f := jl) (Finset.mem_univ l))
        (le_max_right _ _)) hj
      clear hj hj_ge a ha
      induction j, hle using Nat.le_induction with
      | base => exact hdiv
      | succ k _ ih =>
        apply ih
        obtain ⟨c, hc⟩ := hdiv
        exact ⟨τ k c, by rw [← t.property k, ← (π l).property k, hc, map_mul]⟩
    -- Cramer's rule!
    obtain ⟨v, rfl⟩ := hΦ_surj j a
    have hmul0 : ∑ k, θ j (t.val j * v k) * (e k).val j = 0 := by
      rw [← ha, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, mul_assoc]
    obtain ⟨w, hw⟩ := (hΦ_ker j (fun k => t.val j * v k)).mp hmul0
    have hcram : ∀ k, (M j).det * w k = t.val j * ((M j).adjugate.mulVec v k) := by
      intro k
      have h1 : (M j).adjugate.mulVec ((M j).mulVec w) =
          (M j).adjugate.mulVec (t.val j • v) := congrArg (M j).adjugate.mulVec hw
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      exact congrFun h1 k
    have ht_dvd_w : ∀ k, t.val j ∣ w k := by
      intro k
      have hdvd : t.val j ∣ (M j).det * w k := ⟨(M j).adjugate.mulVec v k, hcram k⟩
      have hd_eq : (M j).det = (∏ l : Fin s, (π l).val j) * uinf.val j := by
        simpa [dinf] using congrArg ((Pi.evalRingHom T j).comp Tinf.subtype) hdinf_eq
      have hu_j : IsUnit (uinf.val j) :=
        huinf_unit.map ((Pi.evalRingHom T j).comp Tinf.subtype)
      have hdvd' : t.val j ∣ (List.ofFn fun l : Fin s => (π l).val j).prod * (uinf.val j * w k) := by
        rw [List.prod_ofFn, ← mul_assoc, ← hd_eq]
        exact hdvd
      have hres := dvd_of_dvd_mul_prod_primes (List.ofFn fun l : Fin s => (π l).val j)
        (fun p hp => by
          rw [List.mem_ofFn] at hp
          obtain ⟨l, rfl⟩ := hp
          exact hπ_prime_stage l j hj_ge)
        (fun p hp => by
          rw [List.mem_ofFn] at hp
          obtain ⟨l, rfl⟩ := hp
          exact hnd_j l)
        hdvd'
      obtain ⟨c, hc⟩ := hres
      obtain ⟨u, hu⟩ := hu_j
      refine ⟨↑u⁻¹ * c, ?_⟩
      have h1 := congrArg (fun z => (↑u⁻¹ : T j) * z) hc
      simp only [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h1
      rw [h1]; ring
    choose w' hw' using ht_dvd_w
    have ht0 : t.val j ≠ 0 := fun ht0 => hnd_j ⟨0, hs_pos⟩ (ht0 ▸ dvd_zero _)
    have hv_eq : (M j).mulVec w' = v := by
      funext k
      apply mul_left_cancel₀ ht0
      have h1 : (M j).mulVec w k = t.val j * v k := congrFun hw k
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hw' r]; ring
    exact (hΦ_ker j v).mpr ⟨w', hv_eq⟩
  -- Step 6: Build θ_inf : Tinf →+* Ainf and show W maps to nonzerodivisors on Ainf
  let Ainf := projLimRing A psi
  let θinf : Tinf →+* Ainf := {
    toFun := fun t => ⟨fun j => θ j (t.val j), fun j => by
      rw [hθ_compat j (t.val (j + 1))]
      exact congrArg (θ j) (t.property j)⟩
    map_zero' := Subtype.ext (funext fun j => map_zero (θ j))
    map_one' := Subtype.ext (funext fun j => map_one (θ j))
    map_add' := fun x y => Subtype.ext (funext fun j => map_add (θ j) (x.val j) (y.val j))
    map_mul' := fun x y => Subtype.ext (funext fun j => map_mul (θ j) (x.val j) (y.val j)) }
  have hW_nzd : ∀ t ∈ W, ∀ a : Ainf, θinf t * a = 0 → a = 0 := by
    intro t ht a ha
    obtain ⟨jt, _, hjt⟩ := hW_stage t ht
    apply Subtype.ext
    funext j
    have hge : ∀ k ≥ jt, a.val k = 0 := fun k hk =>
      hjt k hk (a.val k) (congrArg (fun z : Ainf => z.val k) ha)
    by_cases hj : jt ≤ j
    · exact hge j hj
    · have hdown : ∀ m n, m ≤ n → a.val n = 0 → a.val m = 0 := by
        intro m n hmn hn
        induction n, hmn using Nat.le_induction with
        | base => exact hn
        | succ k _ ih => exact ih (by rw [← a.property k, hn, map_zero])
      exact hdown j jt (by omega) (hge jt le_rfl)
  -- Step 7: Show Ainf is finitely generated over Tinf (by e : Fin r₀ → Ainf) and killed by dinf!
  -- Wait: for any a ∈ Ainf, lift a_j = ∑ k, θ j (v_j k) * (e k).val j?
  -- WAIT: To lift v compatibly across j, we only need that Ainf / ... wait:
  -- For B = Localization (W.map θinf) Ainf, we want B to be finitely generated over T_W = Localization W Tinf!
  -- CHECK: Does a ∈ Ainf lie in ∑ k, θinf(Tinf) * e k?!
  -- Check: at each j, Φ_j : T_j^{r₀} → A_j is surjective, and its kernel is M_j(T_j^{r₀})!
  -- Can we lift a ∈ Ainf to v ∈ Tinf^{r₀}?
  -- Check step j → j+1: given v_j with Φ_j(v_j) = a_j, pick v'_{j+1} with Φ_{j+1}(v'_{j+1}) = a_{j+1}.
  -- Then Φ_j(τ_j(v'_{j+1}) - v_j) = psi_j(a_{j+1}) - a_j = 0!
  -- So τ_j(v'_{j+1}) - v_j = M_j w_j!
  -- Since τ_j : T_{j+1} ↠ T_j is SURJECTIVE, lift w_j to w_{j+1} ∈ T_{j+1}^{r₀}!
  -- Set v_{j+1} := v'_{j+1} - M_{j+1} w_{j+1}!
  -- Then Φ_{j+1}(v_{j+1}) = a_{j+1} AND τ_j(v_{j+1}) = τ_j(v'_{j+1}) - M_j w_j = v_j!!
  have hΦinf_surj : ∀ a : Ainf, ∃ v : Fin r₀ → Tinf, ∑ k, θinf (v k) * e k = a := by
    intro a
    have h0 : ∃ v : Fin r₀ → T 0, ∑ k, θ 0 (v k) * (e k).val 0 = a.val 0 := hΦ_surj 0 (a.val 0)
    have hstep : ∀ j (vj : Fin r₀ → T j), (∑ k, θ j (vj k) * (e k).val j = a.val j) →
        ∃ vj1 : Fin r₀ → T (j + 1),
          (∑ k, θ (j + 1) (vj1 k) * (e k).val (j + 1) = a.val (j + 1)) ∧
          ∀ k, τ j (vj1 k) = vj k := by
      intro j vj hvj
      obtain ⟨v', hv'⟩ := hΦ_surj (j + 1) (a.val (j + 1))
      have hdiff0 : ∑ k, θ j (τ j (v' k) - vj k) * (e k).val j = 0 := by
        have hmap := congrArg (psi j) hv'
        rw [map_sum, a.property j] at hmap
        have hmap' : ∑ k, θ j (τ j (v' k)) * (e k).val j = a.val j := by
          rw [← hmap]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, hθ_compat j (v' k), (e k).property j]
          rfl
        calc ∑ k, θ j (τ j (v' k) - vj k) * (e k).val j
            = ∑ k, (θ j (τ j (v' k)) * (e k).val j - θ j (vj k) * (e k).val j) := by
              refine Finset.sum_congr rfl fun k _ => by rw [map_sub, sub_mul]
          _ = (∑ k, θ j (τ j (v' k)) * (e k).val j) - ∑ k, θ j (vj k) * (e k).val j := by
              rw [Finset.sum_sub_distrib]
          _ = a.val j - a.val j := by rw [hmap', hvj]
          _ = 0 := sub_self _
      obtain ⟨wj, hwj⟩ := (hΦ_ker j (fun k => τ j (v' k) - vj k)).mp hdiff0
      choose w1 hw1 using fun k => tau_surj (Λ := Λ) (hd j) (wj k)
      let vj1 : Fin r₀ → T (j + 1) := fun k => v' k - (M (j + 1)).mulVec w1 k
      refine ⟨vj1, ?_, ?_⟩
      · have hker1 : ∑ k, θ (j + 1) ((M (j + 1)).mulVec w1 k) * (e k).val (j + 1) = 0 :=
          (hΦ_ker (j + 1) _).mpr ⟨w1, rfl⟩
        calc ∑ k, θ (j + 1) (vj1 k) * (e k).val (j + 1)
            = (∑ k, θ (j + 1) (v' k) * (e k).val (j + 1)) -
              ∑ k, θ (j + 1) ((M (j + 1)).mulVec w1 k) * (e k).val (j + 1) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by simp [vj1, map_sub, sub_mul]
          _ = a.val (j + 1) - 0 := by rw [hv', hker1]
          _ = a.val (j + 1) := sub_zero _
      · intro k
        simp only [vj1, map_sub]
        have hMw : τ j ((M (j + 1)).mulVec w1 k) = (M j).mulVec wj k := by
          simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          exact congrArg₂ (· * ·) (hM_compat j k r) (hw1 r)
        rw [hMw, congrFun hwj k]
        ring
    let seq : ∀ j, {v : Fin r₀ → T j // ∑ k, θ j (v k) * (e k).val j = a.val j} := fun j =>
      Nat.rec ⟨h0.choose, h0.choose_spec⟩
        (fun m prev => ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.1⟩) j
    refine ⟨fun k => ⟨fun j => (seq j).1 k, fun j =>
      (hstep j (seq j).1 (seq j).2).choose_spec.2 k⟩, ?_⟩
    apply Subtype.ext
    funext j
    have hhom := map_sum ((Pi.evalRingHom A j).comp Ainf.subtype)
      (fun k => θinf (⟨fun j => (seq j).1 k, fun j =>
        (hstep j (seq j).1 (seq j).2).choose_spec.2 k⟩ : Tinf) * e k) Finset.univ
    change ((Pi.evalRingHom A j).comp Ainf.subtype) _ = a.val j
    rw [hhom]
    simpa [θinf] using (seq j).2
  -- Also dinf kills Ainf!
  have hdinf_kill : θinf dinf = 0 := by
    apply Subtype.ext
    funext j
    change θ j (M j).det = 0
    obtain ⟨v, hv⟩ := hΦ_surj j 1
    have h1 : θ j (M j).det = ∑ k, θ j ((M j).det * v k) * (e k).val j := by
      rw [← mul_one (θ j (M j).det), ← hv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
    rw [h1]
    refine (hΦ_ker j _).mpr ⟨(M j).adjugate.mulVec v, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  -- Step 8: Finish via artinian_localization_finish!
  obtain ⟨hU, hpers⟩ := artinian_localization_finish θinf π hπ_prime hπ_incomp W (fun _ => Iff.rfl)
    hW_nzd e hΦinf_surj dinf uinf huinf_unit hdinf_eq hdinf_kill
  refine ⟨hU, fun a ha => ?_⟩
  obtain ⟨t, htW, b, hprod_eq⟩ := hpers a ha
  obtain ⟨jt, _, hjt⟩ := hW_stage t htW
  refine ⟨jt, fun j hj c hc => ?_⟩
  have hprod_j : a.val j * b.val j = θ j (t.val j) :=
    congrArg (fun z : Ainf => z.val j) hprod_eq
  apply hjt j hj c
  rw [← hprod_j]
  calc a.val j * b.val j * c
      = b.val j * (a.val j * c) := by ring
    _ = b.val j * 0 := by rw [hc]
    _ = 0 := mul_zero _

end MainTheorem


end OMA.P_mo_243113_R3_H3_R2_H3

theorem OMA.solution : OMA.R_mo_243113_R3_H3_R2.H3 := by
  intro Λ _ _ _ d hd A _ psi θ hθ_compat r₀ e M hM_compat hΦ_surj hΦ_ker hd0
  have hUFD : ∀ j, UniqueFactorizationMonoid (MvPowerSeries (Fin (d j)) Λ) := fun j =>
    have : IsRegularLocalRing (MvPowerSeries (Fin (d j)) Λ) :=
      OMA.P_mo_243113_R3_H3_R2_H3.mvPowerSeries_regular (d j)
    OMA.P_mo_243113_R3_H3_R2_H3.uniqueFactorizationMonoid_of_isRegularLocalRing _
  exact OMA.P_mo_243113_R3_H3_R2_H3.artinian_of_square_presentation Λ d hd hUFD
    A psi θ hθ_compat r₀ e M hM_compat hΦ_surj hΦ_ker hd0
