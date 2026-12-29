import OMAStatements.S_mo_231561_c2

namespace OMA.P_mo_231561_c2

open NumberField IntermediateField OMA.S_mo_231561_c2

/-- If `x ^ p - x` is divisible by `p` for all integers `x` of a quadratic field, `p` splits. -/
theorem splits_of_pow_sub (F : Type*) [Field F] [NumberField F] (h2 : Module.finrank ℚ F = 2)
    (p : ℕ) (hp : p.Prime) (h : ∀ x : 𝓞 F, ∃ z : 𝓞 F, x ^ p - x = (p : 𝓞 F) * z) :
    SplitsIn p F := by
  set I : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)} with hI
  have hN : Ideal.absNorm I = p ^ 2 := by
    rw [hI, Ideal.absNorm_span_natCast, RingOfIntegers.rank, h2]
  have hItop : I ≠ ⊤ := by
    intro hh
    rw [hh, Ideal.absNorm_top] at hN
    have := Nat.one_lt_pow (two_ne_zero) hp.one_lt
    omega
  obtain ⟨P, hPm, hIP⟩ := Ideal.exists_le_maximal I hItop
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hIP
  have hPN0 : Ideal.absNorm P ≠ 0 := by
    intro hh
    rw [hQ, map_mul, hh, zero_mul] at hN
    exact (pow_ne_zero 2 hp.ne_zero) hN.symm
  have hPN1 : Ideal.absNorm P ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact hPm.ne_top
  have hxI : ∀ x : 𝓞 F, x ^ p - x ∈ I := by
    intro x
    obtain ⟨z, hz⟩ := h x
    rw [hz]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hle : Ideal.absNorm P ≤ p := by
    letI : Field (𝓞 F ⧸ P) := Ideal.Quotient.field P
    have hfin : Finite (𝓞 F ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P (by
      intro hh; exact hPN0 (by rw [hh, Ideal.absNorm_bot]))
    letI := Fintype.ofFinite (𝓞 F ⧸ P)
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    change Nat.card (𝓞 F ⧸ P) ≤ p
    rw [Nat.card_eq_fintype_card]
    have hne : (Polynomial.X ^ p - Polynomial.X : Polynomial (𝓞 F ⧸ P)) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt
    have := Polynomial.card_le_degree_of_subset_roots
      (p := (Polynomial.X ^ p - Polynomial.X : Polynomial (𝓞 F ⧸ P))) (Z := Finset.univ) (by
        intro x _
        rw [Polynomial.mem_roots hne]
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        have := Ideal.Quotient.eq_zero_iff_mem.mpr (hIP (hxI y))
        simpa using this)
    rwa [FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt] at this
  have hmul : Ideal.absNorm P * Ideal.absNorm Q = p ^ 2 := by rw [← map_mul, ← hQ, hN]
  have hPp : Ideal.absNorm P = p := by
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hmul)
    interval_cases k
    · exact absurd (by simpa only [pow_zero] using hk') hPN1
    · simpa using hk'
    · have := hp.one_lt
      nlinarith
  have hQp : Ideal.absNorm Q = p := by
    rw [hPp, sq] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  refine ⟨P, Q, hPm.isPrime, Ideal.isPrime_of_irreducible_absNorm (by rw [hQp]; exact hp), ?_, hQ⟩
  rintro rfl
  have hsub : P ≤ P * P := by
    intro x hx
    have h1 : x ^ p ∈ P * P := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hp.two_le
      rw [pow_add, sq]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hx hx)
    have h2 := hxI x
    rw [hQ] at h2
    have := Ideal.sub_mem _ h1 h2
    simpa using this
  have h3 := Ideal.absNorm_dvd_absNorm_of_le hsub
  rw [map_mul, hPp] at h3
  have := Nat.le_of_dvd hp.pos h3
  have := hp.one_lt
  nlinarith

section cyc
variable (q : ℕ) [Fact q.Prime] (L : Type*) [Field L] [NumberField L]
  [IsCyclotomicExtension {q} ℚ L]

instance : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩

/-- Frobenius congruence in the cyclotomic field. -/
theorem frob (p : ℕ) (hp : p.Prime) (σ : Gal(L/ℚ))
    (hσ : ((IsCyclotomicExtension.Rat.galEquivZMod q L σ : (ZMod q)ˣ) : ZMod q) = p)
    (y : 𝓞 L) : ∃ z : 𝓞 L, y ^ p - σ • y = (p : 𝓞 L) * z := by
  have hζ := IsCyclotomicExtension.zeta_spec q ℚ L
  set ζ := hζ.toInteger with hz
  have hζ1 : ζ ^ q = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  let I : Ideal (𝓞 L) := Ideal.span {(p : 𝓞 L)}
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (𝓞 L ⧸ I) p := by
    apply CharP.quotient (𝓞 L) p
    intro hu
    have h1 := Ideal.absNorm_span_natCast (S := 𝓞 L) p
    rw [Ideal.span_singleton_eq_top.mpr hu, Ideal.absNorm_top, RingOfIntegers.rank] at h1
    have := Nat.one_lt_pow (Module.finrank_pos (R := ℚ) (M := L)).ne' hp.one_lt
    omega
  let f : 𝓞 L →ₐ[ℤ] (𝓞 L ⧸ I) := ((frobenius (𝓞 L ⧸ I) p).comp (Ideal.Quotient.mk I)).toIntAlgHom
  let g : 𝓞 L →ₐ[ℤ] (𝓞 L ⧸ I) :=
    ((Ideal.Quotient.mk I).comp (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ)).toIntAlgHom
  have htop : Algebra.adjoin ℤ {ζ} = ⊤ := by
    rw [hz, ← hζ.integralPowerBasis_gen]
    exact PowerBasis.adjoin_gen_eq_top _
  have hfg : f = g := by
    apply AlgHom.ext_of_adjoin_eq_top htop
    rintro _ rfl
    change (Ideal.Quotient.mk I ζ) ^ p = Ideal.Quotient.mk I (σ • ζ)
    rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq q L σ hζ1, ← map_pow]
    congr 1
    have h1 : ((IsCyclotomicExtension.Rat.galEquivZMod q L σ : (ZMod q)ˣ) : ZMod q).val = p % q := by
      rw [hσ, ZMod.val_natCast]
    rw [h1, ← pow_mod_orderOf ζ p, ← hζ.toInteger_isPrimitiveRoot.eq_orderOf]
  have h2 : (Ideal.Quotient.mk I y) ^ p = Ideal.Quotient.mk I (σ • y) := DFunLike.congr_fun hfg y
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
  exact h2

theorem splits (p : ℕ) (hp : p.Prime) (hpq : p ≠ q) (hsq : IsSquare (p : ZMod q))
    (K : IntermediateField ℚ L) (hK : Module.finrank ℚ K = 2) : SplitsIn p K := by
  haveI := IsCyclotomicExtension.isGalois {q} ℚ L
  apply splits_of_pow_sub K hK p hp
  intro x
  obtain ⟨r, hr⟩ := hsq
  have hp0 : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hp]
    exact fun h => hpq h.symm
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hp0 hr
  let τ := (IsCyclotomicExtension.Rat.galEquivZMod q L).symm (Units.mk0 r hr0)
  have hidx : K.fixingSubgroup.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hK]
  have hmem : τ * τ ∈ K.fixingSubgroup := Subgroup.mul_self_mem_of_index_two hidx τ
  obtain ⟨z, hz⟩ := frob q L p hp (τ * τ) (by
    rw [map_mul, MulEquiv.apply_symm_apply, Units.val_mul, Units.val_mk0, hr]) (algebraMap (𝓞 K) (𝓞 L) x)
  have hfix : (τ * τ) • (algebraMap (𝓞 K) (𝓞 L) x) = algebraMap (𝓞 K) (𝓞 L) x := by
    apply RingOfIntegers.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem _ (x : K).2
  rw [hfix] at hz
  have hzL : ((x : K) : L) ^ p - ((x : K) : L) = p * (z : L) := by
    have := congrArg (fun t : 𝓞 L => (t : L)) hz
    simp only [map_sub, map_pow, map_mul, map_natCast] at this
    exact this
  have hpL : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpL' : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  let w : K := ((x : K) ^ p - x) / p
  have hw : (w : L) = z := by
    simp only [w]
    push_cast
    rw [hzL]; field_simp
  have hwi : IsIntegral ℤ w := by
    have h1 : IsIntegral ℤ (algebraMap K L w) := by
      change IsIntegral ℤ (w : L)
      rw [hw]; exact z.isIntegral_coe
    exact (isIntegral_algebraMap_iff (algebraMap K L).injective).mp h1
  refine ⟨⟨w, hwi⟩, ?_⟩
  apply RingOfIntegers.ext
  simp only [map_sub, map_pow]
  change (x : K) ^ p - x = p * w
  simp only [w]; field_simp

include q in
theorem unique (K K' : IntermediateField ℚ L) (hK : Module.finrank ℚ K = 2)
    (hK' : Module.finrank ℚ K' = 2) : K' = K := by
  haveI := IsCyclotomicExtension.isGalois {q} ℚ L
  have hidx : K.fixingSubgroup.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hK]
  have hidx' : K'.fixingSubgroup.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hK']
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  let e := IsCyclotomicExtension.Rat.galEquivZMod q L
  let g := e.symm u
  have hg : ∀ s : Gal(L/ℚ), ∃ k : ℤ, g ^ k = s := by
    intro s
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu (e s))
    exact ⟨k, by rw [← map_zpow, hk]; simp⟩
  have key : ∀ H : Subgroup Gal(L/ℚ), H.index = 2 → ∀ k : ℤ, g ^ k ∈ H ↔ Even k := by
    intro H hH k
    have h2 : g ^ (2 : ℤ) ∈ H := by
      rw [zpow_two]; exact Subgroup.mul_self_mem_of_index_two hH g
    have hgn : g ∉ H := by
      intro hh
      have : H = ⊤ := by
        rw [eq_top_iff]; intro s _
        obtain ⟨k, rfl⟩ := hg s
        exact H.zpow_mem hh k
      rw [this] at hH; simp at hH
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp only [even_two_mul, iff_true]
      rw [zpow_mul]; exact H.zpow_mem h2 m
    · have h3 : ¬ Even (2 * m + 1) := by simp
      simp only [h3, iff_false]
      rw [zpow_add, zpow_one, zpow_mul]
      intro hh
      exact hgn ((H.mul_mem_cancel_left (H.zpow_mem h2 m)).mp hh)
  have hH : K'.fixingSubgroup = K.fixingSubgroup := by
    ext s
    obtain ⟨k, rfl⟩ := hg s
    rw [key _ hidx, key _ hidx']
  rw [← IsGalois.fixedField_fixingSubgroup K', hH, IsGalois.fixedField_fixingSubgroup]

theorem gauss (hq : q ≠ 2) : ∃ a : L, a ^ 2 = ((ZMod.χ₄ q : ℤ) : L) * q := by
  have hζ := IsCyclotomicExtension.zeta_spec q ℚ L
  have hrc : ringChar (ZMod q) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  let χ : MulChar (ZMod q) L := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom L)
  have h1 : χ ≠ 1 := by
    intro hh
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hrc
    have := congrArg (fun c : MulChar (ZMod q) L => c a) hh
    simp [χ, MulChar.ringHomComp_apply, ha] at this
    norm_num at this
  have h2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod q)).comp _
  have h := gaussSum_sq h1 h2 (AddChar.zmodChar_primitive_of_primitive_root q hζ)
  refine ⟨_, h.trans ?_⟩
  rw [ZMod.card]
  congr 1
  simp only [χ, MulChar.ringHomComp_apply]
  rw [quadraticChar_neg_one hrc, ZMod.card]
  simp

omit [IsCyclotomicExtension {q} ℚ L] in
theorem deg (a : L) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (ha : a ^ 2 = (ε : L) * q) :
    Module.finrank ℚ ℚ⟮a⟯ = 2 := by
  have hqp : q.Prime := Fact.out
  have hirr : ∀ r : ℚ, r ^ 2 ≠ (ε : ℚ) * q := by
    intro r hr
    rcases hε with rfl | rfl
    · apply (Nat.Prime.irrational_sqrt hqp)
      refine ⟨|r|, ?_⟩
      rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
      congr 1
      have : r ^ 2 = q := by simpa using hr
      exact_mod_cast this
    · have : (0 : ℚ) < q := by exact_mod_cast hqp.pos
      push_cast at hr
      nlinarith [sq_nonneg r]
  have hai : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  rw [IntermediateField.adjoin.finrank hai]
  have hirrP : Irreducible (Polynomial.X ^ 2 - Polynomial.C ((ε : ℚ) * q)) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two hirr
  rw [← minpoly.eq_of_irreducible_of_monic hirrP (by simp [ha])
    (Polynomial.monic_X_pow_sub_C _ two_ne_zero), Polynomial.natDegree_X_pow_sub_C]

end cyc
end OMA.P_mo_231561_c2

open OMA.P_mo_231561_c2 OMA.S_mo_231561_c2 IntermediateField in
theorem OMA.solution : type_of% @OMA.S_mo_231561_c2.main := by
  intro q _ hq L _ iA iC
  have h0 : CharZero L := algebraRat.charZero L
  have hA : iA = @DivisionRing.toRatAlgebra L _ h0 := Subsingleton.elim _ _
  subst hA
  have : NumberField L := IsCyclotomicExtension.numberField {q} ℚ L
  obtain ⟨a, ha⟩ := gauss q L hq
  have hodd : q % 2 = 1 := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq
  have h1 : q % 4 = 1 → ZMod.χ₄ q = 1 := ZMod.χ₄_nat_one_mod_four
  have h3 : q % 4 = 3 → ZMod.χ₄ q = -1 := ZMod.χ₄_nat_three_mod_four
  have hd := deg q L a (ZMod.χ₄ q) (by
    rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h | h
    · exact Or.inl (h1 h)
    · exact Or.inr (h3 h)) ha
  refine ⟨ℚ⟮a⟯, ⟨hd, fun K' hK' => unique q L _ _ hd hK'⟩, fun h => ⟨a, ?_, rfl⟩,
    fun h => ⟨a, ?_, rfl⟩, fun p hp hpq hsq => splits q L p hp hpq hsq _ hd⟩
  · rw [ha, h1 h]; simp
  · rw [ha, h3 h]; simp
