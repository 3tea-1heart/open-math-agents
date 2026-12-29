import OMAStatements.S_mo_448562_c2

namespace OMA.P_mo_448562_c2

open Polynomial NumberField OMA.S_mo_448562_c2

section

variable {K : Type} [Field K] [NumberField K] {p : ℕ}

lemma coe_smul' (σ : K ≃ₐ[ℚ] K) (x : 𝓞 K) :
    algebraMap (𝓞 K) K (σ • x) = σ (algebraMap (𝓞 K) K x) := by
  rw [algebraMap.smul', AlgEquiv.smul_def]

lemma aeval_coe (f : ℤ[X]) (b : 𝓞 K) :
    aeval (algebraMap (𝓞 K) K b) f = algebraMap (𝓞 K) K (aeval b f) :=
  aeval_algebraMap_apply K b f

lemma under_eq {P : Ideal (𝓞 K)} (hP : P.LiesOver (Ideal.span {(p : ℤ)})) :
    P.under ℤ = Ideal.span {(p : ℤ)} := hP.over.symm

lemma card_under {P : Ideal (𝓞 K)} (hP : P.LiesOver (Ideal.span {(p : ℤ)})) :
    Nat.card (ℤ ⧸ P.under ℤ) = p := by
  rw [under_eq hP]
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma frob {P : Ideal (𝓞 K)} (hP : P.LiesOver (Ideal.span {(p : ℤ)}))
    {σ : K ≃ₐ[ℚ] K} (h : IsArithFrobAt ℤ σ P) (x : 𝓞 K) : (σ • x) - x ^ p ∈ P := by
  have := h x
  rw [card_under hP] at this
  exact this

lemma cast_mem {P : Ideal (𝓞 K)} (hP : P.LiesOver (Ideal.span {(p : ℤ)})) :
    (p : 𝓞 K) ∈ P := by
  have h : (p : ℤ) ∈ P.under ℤ := by
    rw [under_eq hP]; exact Ideal.mem_span_singleton_self _
  have h2 := Ideal.mem_comap.mp h
  simpa using h2

lemma charP_quot (hp : p.Prime) {P : Ideal (𝓞 K)} (hPp : P.IsPrime)
    (hP : P.LiesOver (Ideal.span {(p : ℤ)})) : CharP (𝓞 K ⧸ P) p := by
  haveI := hPp
  haveI := Fact.mk hp
  have h0 : ((p : ℕ) : 𝓞 K ⧸ P) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (cast_mem hP)
    simpa using this
  exact (CharP.charP_iff_prime_eq_zero hp).mpr h0

lemma frob_mem_range (hp : p.Prime) {k : Type} [CommRing k] [IsDomain k] [CharP k p] (y : k)
    (hy : y ^ p = y) : ∃ a : ZMod p, ZMod.castHom (dvd_refl p) k a = y := by
  haveI := Fact.mk hp
  haveI : CharP (FractionRing k) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective k (FractionRing k)) p
  have h : algebraMap k (FractionRing k) y ∈ (⊥ : Subfield (FractionRing k)) := by
    rw [Subfield.mem_bot_iff_pow_eq_self (FractionRing k) p, ← map_pow, hy]
  rw [mem_bot_iff_intCast p] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨(n : ZMod p), ?_⟩
  apply IsFractionRing.injective k (FractionRing k)
  rw [map_intCast, map_intCast, hn]

lemma exists_frob (hp : p.Prime) [IsGalois ℚ K] : ∃ σ, σ ∈ artinSymbol K p := by
  haveI : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  obtain ⟨⟨P, hPp, hP⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  have hne : P ≠ ⊥ := by
    rintro rfl
    have := cast_mem hP
    simp [hp.ne_zero] at this
  haveI := hPp
  haveI : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hne
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (R := ℤ) (G := K ≃ₐ[ℚ] K) (Q := P)
  exact ⟨σ, P, hPp, hP, hσ⟩

/-- if part -/
lemma if_part (hp : p.Prime) (f : ℤ[X]) (hf : f.Monic) {σ : K ≃ₐ[ℚ] K}
    (hσ : σ ∈ artinSymbol K p) {β : K} (hβ : aeval β f = 0) (hfix : σ β = β) :
    ∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x := by
  obtain ⟨P, hPp, hP, h⟩ := hσ
  haveI := hPp
  haveI := charP_quot hp hPp hP
  haveI := Fact.mk hp
  have hint : IsIntegral ℤ β := ⟨f, hf, by simpa [aeval_def] using hβ⟩
  obtain ⟨b, rfl⟩ : ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = β := ⟨⟨β, hint⟩, rfl⟩
  have hb : aeval b f = 0 := by
    apply RingOfIntegers.coe_injective
    rw [map_zero, ← hβ, aeval_coe]
  have hsb : σ • b = b := RingOfIntegers.coe_injective (by rw [coe_smul', hfix])
  have h1 := frob hP h b
  rw [hsb] at h1
  have h2 : (Ideal.Quotient.mk P b) ^ p = Ideal.Quotient.mk P b := by
    rw [← map_pow]; exact (Ideal.Quotient.eq.mpr h1).symm
  obtain ⟨a, ha⟩ := frob_mem_range hp _ h2
  refine ⟨a, ?_⟩
  apply (ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)).injective
  rw [eval_map, hom_eval₂, ha, map_zero]
  have h3 := congrArg (Ideal.Quotient.mk P) hb
  rw [aeval_def, hom_eval₂, map_zero] at h3
  rw [← h3]
  congr 1
  exact RingHom.ext_int _ _

/-- converse -/
lemma conv_part (hp : p.Prime) (f : ℤ[X]) (hf : f.Monic)
    [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))]
    (hsep : (f.map (Int.castRingHom (ZMod p))).Separable)
    (x : ZMod p) (hx : (f.map (Int.castRingHom (ZMod p))).IsRoot x)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ∈ artinSymbol K p) : ∃ β : K, aeval β f = 0 ∧ σ β = β := by
  obtain ⟨P, hPp, hP, h⟩ := hσ
  haveI := hPp
  haveI := charP_quot hp hPp hP
  haveI := Fact.mk hp
  set π := Ideal.Quotient.mk P
  set ι := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ P)
  set F : (𝓞 K)[X] := f.map (algebraMap ℤ (𝓞 K)) with hF
  have hFm : F.Monic := hf.map _
  have hred : F.map π = (f.map (Int.castRingHom (ZMod p))).map ι := by
    rw [hF, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hsepF : (F.map π).Separable := by rw [hred]; exact hsep.map
  have hrootF : (F.map π).eval (ι x) = 0 := by
    rw [hred, eval_map, eval₂_hom, hx.eq_zero, map_zero]
  -- a root of `F` above `x`
  have hsplit : (F.map (algebraMap (𝓞 K) K)).Splits := by
    have h1 := IsSplittingField.splits K (f.map (Int.castRingHom ℚ))
    rw [Polynomial.map_map] at h1 ⊢
    convert h1 using 2
    exact RingHom.ext_int _ _
  have hex : ∃ b : 𝓞 K, F.eval b = 0 ∧ π b = ι x := by
    set r := (F.map (algebraMap (𝓞 K) K)).roots with hr
    have hlift : ∀ z ∈ r, ∃ c : 𝓞 K, algebraMap (𝓞 K) K c = z := by
      intro z hz
      have hz1 := (mem_roots'.mp hz).2
      have hz2 : IsIntegral (𝓞 K) z := ⟨F, hFm, by
        rw [← eval_map]; exact hz1⟩
      exact ⟨⟨z, isIntegral_trans z hz2⟩, rfl⟩
    choose! c hc using hlift
    have hprod : F = ((r.map c).map (fun a => X - C a)).prod := by
      apply Polynomial.map_injective (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
      rw [hsplit.eq_prod_roots_of_monic (hFm.map _), Polynomial.map_multiset_prod, ← hr,
        Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro z hz
      simp [hc z hz]
    have h0 := hrootF
    rw [hprod, Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.prod_eq_zero_iff] at h0
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at h0
    obtain ⟨z, hz, hz0⟩ := h0
    refine ⟨c z, ?_, ?_⟩
    · apply RingOfIntegers.coe_injective
      have hz1 := (mem_roots'.mp hz).2
      rw [← hc z hz, IsRoot.def, eval_map, eval₂_hom] at hz1
      rw [hz1, map_zero]
    · simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hz0
      exact (sub_eq_zero.mp hz0).symm
  obtain ⟨b, hb, hbx⟩ := hex
  have haev : ∀ c : 𝓞 K, aeval c f = F.eval c := fun c => by
    rw [hF, eval_map, aeval_def]
  have hsroot : F.eval (σ • b) = 0 := by
    rw [← haev] at hb ⊢
    apply RingOfIntegers.coe_injective
    have e3 : aeval (σ (algebraMap (𝓞 K) K b)) f = σ (aeval (algebraMap (𝓞 K) K b) f) := by
      have e := hom_eval₂ f (algebraMap ℤ K) (σ : K →+* K) (algebraMap (𝓞 K) K b)
      rw [aeval_def, aeval_def]
      refine Eq.trans ?_ e.symm
      exact congrArg (fun r => eval₂ r (σ (algebraMap (𝓞 K) K b)) f) (RingHom.ext_int _ _)
    rw [← aeval_coe, coe_smul', e3, aeval_coe, hb, map_zero, map_zero]
  have hsx : π (σ • b) = ι x := by
    have h1 : π (σ • b) = π (b ^ p) := Ideal.Quotient.eq.mpr (frob hP h b)
    rw [h1, map_pow, hbx, ← map_pow, ZMod.pow_card]
  have hfix : σ • b = b := by
    by_contra hne
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show F.IsRoot b from hb)
    have hgs : g.eval (σ • b) = 0 := by
      rw [hg, eval_mul, eval_sub, eval_X, eval_C] at hsroot
      exact (mul_eq_zero.mp hsroot).resolve_left (sub_ne_zero.mpr hne)
    have hgx : (g.map π).eval (ι x) = 0 := by
      rw [← hsx, eval_map, eval₂_hom, hgs, map_zero]
    have hder : (derivative (F.map π)).eval (ι x) = 0 := by
      rw [hg]
      simp [derivative_mul, hgx, hbx]
    obtain ⟨u, v, huv⟩ := hsepF
    have := congrArg (eval (ι x)) huv
    rw [eval_add, eval_mul, eval_mul, hrootF, hder, eval_one] at this
    simp at this
  refine ⟨algebraMap (𝓞 K) K b, ?_, ?_⟩
  · rw [aeval_coe, haev, hb, map_zero]
  · rw [← coe_smul', hfix]

end

end OMA.P_mo_448562_c2

open OMA.P_mo_448562_c2 OMA.S_mo_448562_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_448562_c2.main := by
  intro f hf _ _ K _ _ _ p hp _ hsep
  haveI : IsGalois ℚ K := by
    haveI : Normal ℚ K := Normal.of_isSplittingField (f.map (Int.castRingHom ℚ))
    exact ⟨⟩
  obtain ⟨σ₀, h₀⟩ := exists_frob (K := K) hp
  refine ⟨⟨fun ⟨x, hx⟩ σ hσ => conv_part hp f hf hsep x hx hσ, fun h => ?_⟩,
    ⟨fun ⟨x, hx⟩ => ⟨σ₀, h₀, conv_part hp f hf hsep x hx h₀⟩, ?_⟩⟩
  · obtain ⟨β, h1, h2⟩ := h σ₀ h₀
    exact if_part hp f hf h₀ h1 h2
  · rintro ⟨σ, hσ, β, h1, h2⟩
    exact if_part hp f hf hσ h1 h2
