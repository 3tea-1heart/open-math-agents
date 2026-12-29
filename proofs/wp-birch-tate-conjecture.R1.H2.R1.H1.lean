import OMAReductions.R_wp_birch_tate_conjecture_R1_H2_R1

-- Proof of wp-birch-tate-conjecture.R1.H2.R1.H1 (Hecke / Dirichlet factorization):
-- For any totally real number field F with [F : ℚ] ≤ 2, its Dedekind zeta function continues
-- holomorphically to ℂ \ {1}:
--   • [F : ℚ] = 1: ζ_F(s) = ζ(s).
--   • [F : ℚ] = 2: F = ℚ(√d) (squarefree d > 1), ζ_F(s) = ζ(s) · L(s, χ) where χ is the
--     quadratic Dirichlet character modulo d (if d ≡ 1 mod 4) or 4d (otherwise).
-- Written independently in Lean 4 using Mathlib's DedekindZeta, DirichletContinuation,
-- RiemannZeta, and JacobiSymbol libraries.

open NumberField Ideal Polynomial BigOperators
open OMA.S_wp_birch_tate_conjecture

namespace OMA.R_wp_birch_tate_conjecture_R1_H2_R1.Proof

/-! ### Part 1: Multiplicativity of ideal norm counts and the Riemann zeta link -/

private noncomputable def normCount (F : Type) [Field F] [NumberField F] : ArithmeticFunction ℕ :=
  ⟨fun n => if n = 0 then 0 else Nat.card {I : Ideal (𝓞 F) // absNorm I = n}, rfl⟩

private lemma dedekindZeta_eq_LSeries_normCount (F : Type) [Field F] [NumberField F] (s : ℂ) :
    dedekindZeta F s = LSeries (fun n => (normCount F n : ℂ)) s := by
  unfold dedekindZeta LSeries
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp [LSeries.term, hn, normCount]

private lemma absNorm_eq_card_quot {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.Free ℤ S] [Module.Finite ℤ S] (I : Ideal S) :
    Ideal.absNorm I = Nat.card (S ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

open scoped ArithmeticFunction

private lemma LSeries_one_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => if n = 0 then (0 : ℂ) else 1) s = riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h0; subst h0; simp at hs; norm_num at hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  unfold LSeries
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn, Complex.zero_cpow hs0]
  · simp [LSeries.term, hn]

private lemma LSeriesSummable_one {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => if n = 0 then (0 : ℂ) else 1) s := by
  have hs0 : s ≠ 0 := by intro h0; subst h0; simp at hs; norm_num at hs
  have h := Complex.summable_one_div_nat_cpow.mpr hs
  refine h.congr fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn, Complex.zero_cpow hs0]
  · simp [LSeries.term, hn]

private lemma LSeriesSummable_mulChar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => if n = 0 then (0 : ℂ) else χ n) s := by
  have h1 : Summable (LSeries.term (fun n => if n = 0 then (0 : ℂ) else (1 : ℂ)) s) :=
    LSeriesSummable_one hs
  refine Summable.of_norm_bounded h1.norm fun n => ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term, hn, if_false, norm_div, norm_one]
    gcongr
    have hle : ‖χ n‖ ≤ 1 := by
      by_cases hu : IsUnit (n : ZMod N)
      · obtain ⟨u, hu⟩ := hu
        have hpow : (χ n) ^ Fintype.card (ZMod N)ˣ = 1 := by
          rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
        have hnp : ‖χ n‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
          rw [← norm_pow, hpow, norm_one]
        have hpos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
        exact le_of_eq (by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (pow_lt_one₀ (norm_nonneg _) hlt hpos.ne') hnp
          · exact ne_of_gt (one_lt_pow₀ hgt hpos.ne') hnp)
      · rw [χ.map_nonunit hu, norm_zero]; norm_num
    exact hle

/-! ### Part 2: Degree 1 case (`F ≅ ℚ`) -/

private lemma int_absNorm_span_singleton (g : ℤ) :
    Ideal.absNorm (Ideal.span {g}) = g.natAbs := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have heq : Ideal.span {g} = Ideal.span {(g.natAbs : ℤ)} := by
    rcases Int.natAbs_eq g with hg | hg
    · conv_lhs => rw [hg]
    · conv_lhs => rw [hg]
      rw [Ideal.span_singleton_neg]
  rw [heq, Nat.card_congr (Int.quotientSpanNatEquivZMod g.natAbs).toEquiv, Nat.card_zmod]

private lemma card_ideal_int (n : ℕ) (hn : n ≠ 0) :
    Nat.card {I : Ideal ℤ // Ideal.absNorm I = n} = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨Ideal.span {(n : ℤ)}, by simp [int_absNorm_span_singleton]⟩, ?_⟩
  rintro ⟨I, hI⟩
  apply Subtype.ext; dsimp only
  have hgen := Submodule.IsPrincipal.span_singleton_generator I
  set g := Submodule.IsPrincipal.generator I
  have hna : g.natAbs = n := by rw [← hI, ← hgen, int_absNorm_span_singleton]
  rw [← hgen, ← hna]
  change Ideal.span {g} = Ideal.span {(g.natAbs : ℤ)}
  rcases Int.natAbs_eq g with hg | hg
  · conv_lhs => rw [hg]
  · conv_lhs => rw [hg]
    rw [Ideal.span_singleton_neg]

private lemma degree_one_case (F : Type) [Field F] [NumberField F]
    (h1 : Module.finrank ℚ F = 1) : ∃ z : ℂ, IsDedekindValueAtMinusOne F z := by
  have hbij : Function.Bijective (algebraMap ℚ F) := by
    have hinj : Function.Injective (algebraMap ℚ F) := RingHom.injective _
    refine ⟨hinj, ?_⟩
    have hrange : LinearMap.range (Algebra.linearMap ℚ F) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h1])
    intro x
    have hx : x ∈ LinearMap.range (Algebra.linearMap ℚ F) := by rw [hrange]; trivial
    exact hx
  have hO_surj : Function.Surjective (algebraMap ℤ (𝓞 F)) := by
    intro x
    obtain ⟨q, hq⟩ := hbij.2 (x : F)
    have hq_int : IsIntegral ℤ q := by
      have hx : IsIntegral ℤ (x : F) := x.2
      rw [← hq] at hx
      exact isIntegral_algebraMap_iff (RingHom.injective (algebraMap ℚ F)) |>.mp hx
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    refine ⟨m, Subtype.ext ?_⟩
    change algebraMap ℤ F m = (x : F)
    rw [IsScalarTower.algebraMap_apply ℤ ℚ F, hm, hq]
  have hO_inj : Function.Injective (algebraMap ℤ (𝓞 F)) := fun a b hab => by
    have : (a : F) = (b : F) := congrArg Subtype.val hab
    exact_mod_cast this
  let eO : ℤ ≃+* 𝓞 F := RingEquiv.ofBijective (algebraMap ℤ (𝓞 F))
    ⟨hO_inj, hO_surj⟩
  refine ⟨riemannZeta (-1), riemannZeta, ?_, ?_, rfl⟩
  · intro s hs
    exact (differentiableAt_riemannZeta (by simpa using hs)).differentiableWithinAt
  · intro s hs
    rw [dedekindZeta_eq_LSeries_normCount, ← LSeries_one_eq_riemannZeta hs]
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, hn, if_false, normCount, ArithmeticFunction.coe_mk]
      have hc : Nat.card {I : Ideal (𝓞 F) // absNorm I = n} =
          Nat.card {I : Ideal ℤ // absNorm I = n} := by
        let eqI : Ideal (𝓞 F) ≃ Ideal ℤ :=
          { toFun := Ideal.comap eO.toRingHom
            invFun := Ideal.map eO.toRingHom
            left_inv := fun I => Ideal.map_comap_of_surjective _ eO.surjective I
            right_inv := fun I => Ideal.comap_map_of_bijective _ eO.bijective }
        refine Nat.card_congr (Equiv.subtypeEquiv eqI fun I => ?_)
        have hnorm : absNorm (eqI I) = absNorm I := by
          change absNorm (Ideal.comap eO.toRingHom I) = absNorm I
          rw [absNorm_eq_card_quot, absNorm_eq_card_quot]
          refine Nat.card_congr (Ideal.quotientEquiv (Ideal.comap eO.toRingHom I) I eO
            (Ideal.map_comap_of_surjective _ eO.surjective I).symm).toEquiv
        rw [hnorm]
      rw [hc, card_ideal_int n hn, Nat.cast_one]

/-! ### Part 3: Quadratic field generator `F = ℚ(√d)` with squarefree `d > 1` -/

private lemma exists_sq_mul_squarefree (M : ℕ) (hM : 0 < M) :
    ∃ d k : ℕ, 0 < d ∧ 0 < k ∧ Squarefree d ∧ M = d * k ^ 2 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hsf : Squarefree M
    · exact ⟨M, 1, hM, one_pos, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp_dvd, hp_nunit⟩ := hsf
      have hp_gt1 : 1 < p := by
        have hp_ne0 : p ≠ 0 := by rintro rfl; simp at hp_dvd; omega
        have hp_ne1 : p ≠ 1 := fun h1 => hp_nunit (h1 ▸ isUnit_one)
        omega
      obtain ⟨Q, hQ⟩ := hp_dvd
      have hQpos : 0 < Q := by
        by_contra h0; push Not at h0
        have : Q = 0 := by omega
        subst this; simp at hQ; omega
      have hQlt : Q < M := by
        rw [hQ]
        have : 1 < p * p := by nlinarith
        nlinarith
      obtain ⟨d, k, hd, hk, hsf_d, hQeq⟩ := ih Q hQlt hQpos
      exact ⟨d, p * k, hd, by positivity, hsf_d, by rw [hQ, hQeq]; ring⟩

private lemma exists_quadratic_gen (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (h2 : Module.finrank ℚ F = 2) :
    ∃ (d : ℕ) (α : F), 1 < d ∧ Squarefree d ∧ α ^ 2 = (d : F) ∧
      ∀ x : F, ∃ a b : ℚ, x = (a : F) + (b : F) * α := by
  -- Pick θ ∉ ℚ
  have hnot_surj : ¬ Function.Surjective (algebraMap ℚ F) := by
    intro hsurj
    have hbij : Function.Bijective (algebraMap ℚ F) := ⟨RingHom.injective _, hsurj⟩
    let e := LinearEquiv.ofBijective (Algebra.linearMap ℚ F) hbij
    have := e.finrank_eq
    rw [Module.finrank_self, h2] at this
    omega
  simp only [Function.Surjective, not_forall, not_exists] at hnot_surj
  obtain ⟨θ, hθ⟩ := hnot_surj
  have hli : LinearIndependent ℚ ![1, θ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hθ (-(g 0 / g 1))
      have h1 : (g 1 : F) * θ = -(g 0 : F) := by
        simp only [Algebra.smul_def, mul_one] at hg
        change ((g 0 : ℚ) : F) + ((g 1 : ℚ) : F) * θ = 0 at hg
        linear_combination hg
      have hne' : (g 1 : F) ≠ 0 := by exact_mod_cast hne
      have hg1F : (-(g 0 / g 1) : ℚ) = -(g 0 / g 1) := rfl
      change (algebraMap ℚ F) (-(g 0 / g 1)) = θ
      rw [map_neg, map_div₀]
      change -(((g 0 : ℚ) : F) / ((g 1 : ℚ) : F)) = θ
      field_simp [hne']
      linear_combination -h1
    have hg0 : g 0 = 0 := by
      simp only [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one, map_zero, zero_mul] at hg
      exact (map_eq_zero (algebraMap ℚ F)).mp hg
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℚ (Set.range ![1, θ]) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, h2]
  have hrep : ∀ x : F, ∃ a b : ℚ, x = (a : F) + (b : F) * θ := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range ![1, θ]) := by rw [hspan]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc, Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_two, Algebra.smul_def]
  obtain ⟨q0, p0, hθ2⟩ := hrep (θ ^ 2)
  let β : F := 2 * θ - (p0 : F)
  let m : ℚ := p0 ^ 2 + 4 * q0
  have hβ2 : β ^ 2 = (m : F) := by
    dsimp only [β, m]
    push_cast
    linear_combination 4 * hθ2
  have hβ_notQ : ∀ r : ℚ, (r : F) ≠ β := by
    intro r hr
    apply hθ ((r + p0) / 2)
    change (((r + p0) / 2 : ℚ) : F) = θ
    dsimp only [β] at hr
    push_cast; linear_combination hr / 2
  have hβ_ne : β ≠ 0 := fun h0 => hβ_notQ 0 (by simpa using h0.symm)
  have hm_ne : m ≠ 0 := by
    intro h0; rw [h0] at hβ2; push_cast at hβ2
    exact hβ_ne (sq_eq_zero_iff.mp hβ2)
  have hm_pos : 0 < m := by
    obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace F) := inferInstance
    have hr := NumberField.IsTotallyReal.isReal w
    have hconj : starRingEnd ℂ (w.embedding β) = w.embedding β := by
      have h := NumberField.InfinitePlace.isReal_iff.mp hr
      exact congrFun (congrArg DFunLike.coe h) β
    have him : (w.embedding β).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hsq : ((w.embedding β).re) ^ 2 = (m : ℝ) := by
      have hmul : (w.embedding β) * (w.embedding β) = (m : ℂ) := by
        rw [← sq, ← map_pow, hβ2]; simp
      have := congrArg Complex.re hmul
      simpa [Complex.mul_re, him, sq] using this
    have hnn : (0 : ℝ) ≤ (m : ℝ) := by rw [← hsq]; exact sq_nonneg _
    have hm_nn : (0 : ℚ) ≤ m := by exact_mod_cast hnn
    exact lt_of_le_of_ne hm_nn (Ne.symm hm_ne)
  have hnum_pos : 0 < m.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hm_pos).ne'
  let M : ℕ := m.num.natAbs * m.den
  have hMpos : 0 < M := mul_pos hnum_pos m.pos
  obtain ⟨d, k, hd_pos, hk_pos, hsf_d, hMeq⟩ := exists_sq_mul_squarefree M hMpos
  let α : F := ((m.den : ℚ) / (k : ℚ) : ℚ) • β
  have hα2 : α ^ 2 = (d : F) := by
    dsimp only [α]
    rw [Algebra.smul_def, mul_pow, hβ2]
    have hq_eq : ((m.den : ℚ) / (k : ℚ)) ^ 2 * m = (d : ℚ) := by
      have hm_eq : m = (m.num.natAbs : ℚ) / (m.den : ℚ) := by
        have hpos : (0 : ℤ) ≤ m.num := (Rat.num_pos.mpr hm_pos).le
        have habs : (m.num.natAbs : ℚ) = (m.num : ℚ) := by
          have : (m.num.natAbs : ℤ) = m.num := Int.natAbs_of_nonneg hpos
          rw [← Int.cast_natCast, this]
        rw [habs, Rat.num_div_den]
      have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast hk_pos.ne'
      have hden_ne : (m.den : ℚ) ≠ 0 := by exact_mod_cast m.pos.ne'
      have hM_q : (m.num.natAbs : ℚ) * (m.den : ℚ) = (d : ℚ) * (k : ℚ) ^ 2 := by
        exact_mod_cast hMeq
      calc ((m.den : ℚ) / (k : ℚ)) ^ 2 * m
          = ((m.den : ℚ) / (k : ℚ)) ^ 2 * ((m.num.natAbs : ℚ) / (m.den : ℚ)) := by conv_rhs => rw [← hm_eq]
        _ = ((m.num.natAbs : ℚ) * (m.den : ℚ)) / (k : ℚ) ^ 2 := by field_simp [hk_ne, hden_ne]
        _ = ((d : ℚ) * (k : ℚ) ^ 2) / (k : ℚ) ^ 2 := by rw [hM_q]
        _ = (d : ℚ) := mul_div_cancel_right₀ _ (pow_ne_zero 2 hk_ne)
    have := congrArg (algebraMap ℚ F) hq_eq
    simpa [map_mul, map_pow] using this
  have hα_notQ : ∀ r : ℚ, (r : F) ≠ α := by
    intro r hr
    apply hβ_notQ (r * (k : ℚ) / (m.den : ℚ))
    have hα_eq : α = (algebraMap ℚ F ((m.den : ℚ) / (k : ℚ))) * β := by
      dsimp only [α]; rw [Algebra.smul_def]
    rw [hα_eq] at hr
    have hden_neF : (m.den : F) ≠ 0 := by exact_mod_cast m.pos.ne'
    have hk_neF : (k : F) ≠ 0 := by exact_mod_cast hk_pos.ne'
    have hr' : (r : F) * (k : F) = (m.den : F) * β := by
      have hk_inv : (algebraMap ℚ F ((m.den : ℚ) / (k : ℚ))) * (k : F) = (m.den : F) := by
        rw [map_div₀, map_natCast, map_natCast, div_mul_cancel₀ _ hk_neF]
      calc (r : F) * (k : F) = ((algebraMap ℚ F ((m.den : ℚ) / (k : ℚ))) * β) * (k : F) := by rw [← hr]
        _ = ((algebraMap ℚ F ((m.den : ℚ) / (k : ℚ))) * (k : F)) * β := by ring
        _ = (m.den : F) * β := by rw [hk_inv]
    change (algebraMap ℚ F) (r * (k : ℚ) / (m.den : ℚ)) = β
    rw [map_div₀, map_mul, map_natCast, map_natCast]
    field_simp [hden_neF]
    exact hr'
  have hd_gt1 : 1 < d := by
    by_contra hle; push Not at hle
    have hd1 : d = 1 := by omega
    rw [hd1, Nat.cast_one] at hα2
    have hfac : (α - 1) * (α + 1) = 0 := by linear_combination hα2
    rcases mul_eq_zero.mp hfac with h | h
    · exact hα_notQ 1 (by push_cast; linear_combination -h)
    · exact hα_notQ (-1) (by push_cast; linear_combination -h)
  refine ⟨d, α, hd_gt1, hsf_d, hα2, fun x => ?_⟩
  obtain ⟨a, b, rfl⟩ := hrep x
  let c : ℚ := (k : ℚ) / (m.den : ℚ)
  have hθ_eq : θ = ((p0 / 2 : ℚ) : F) + ((c / 2 : ℚ) : F) * α := by
    have hden_ne : (m.den : F) ≠ 0 := by exact_mod_cast m.pos.ne'
    have hk_ne : (k : F) ≠ 0 := by exact_mod_cast hk_pos.ne'
    dsimp only [α, β, c]
    rw [Algebra.smul_def]
    push_cast
    field_simp [hden_ne, hk_ne]
    ring
  refine ⟨a + b * (p0 / 2), b * (c / 2), ?_⟩
  rw [hθ_eq]; push_cast; ring

/-! ### Part 4: Quadratic Dirichlet character matching the splitting of every prime -/

private def jacobiMulChar (d : ℕ) [NeZero d] : MulChar (ZMod d) ℤ where
  toFun a := jacobiSym (a.val : ℤ) d
  map_one' := by
    by_cases hd1 : d = 1
    · subst hd1; simp [jacobiSym]
    · have : Fact (1 < d) := ⟨by have := NeZero.ne d; omega⟩
      rw [ZMod.val_one]
      exact jacobiSym.one_left d
  map_mul' a b := by
    rw [ZMod.val_mul]
    have hmod : jacobiSym (((a.val * b.val) % d : ℕ) : ℤ) d =
        jacobiSym ((a.val : ℤ) * (b.val : ℤ)) d :=
      jacobiSym.mod_left' (by
        rw [Int.natCast_emod, Nat.cast_mul, Int.emod_emod])
    rw [hmod, jacobiSym.mul_left]
  map_nonunit' a ha := by
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime] at ha
    rw [jacobiSym.eq_zero_iff_not_coprime]
    intro h
    apply ha
    have hg : Int.gcd (a.val : ℤ) d = 1 := h
    rw [Int.gcd_natCast_natCast] at hg
    exact Nat.coprime_iff_gcd_eq_one.mpr hg

private lemma jacobiMulChar_natCast (d n : ℕ) [NeZero d] :
    jacobiMulChar d (n : ZMod d) = jacobiSym (n : ℤ) d := by
  change jacobiSym ((n : ZMod d).val : ℤ) d = jacobiSym (n : ℤ) d
  rw [ZMod.val_natCast]
  exact jacobiSym.mod_left' (by rw [Int.natCast_emod, Int.emod_emod])

private def liftChar {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : MulChar (ZMod M) ℤ) : MulChar (ZMod N) ℤ where
  toFun a := if IsUnit a then χ (ZMod.castHom hMN (ZMod M) a) else 0
  map_one' := by simp [map_one]
  map_mul' a b := by
    by_cases ha : IsUnit a <;> by_cases hb : IsUnit b
    · simp [ha, hb, ha.mul hb, map_mul]
    · have hab : ¬ IsUnit (a * b) := fun h => hb (isUnit_of_mul_isUnit_right h)
      simp [ha, hb, hab]
    · have hab : ¬ IsUnit (a * b) := fun h => ha (isUnit_of_mul_isUnit_left h)
      simp [ha, hb, hab]
    · have hab : ¬ IsUnit (a * b) := fun h => ha (isUnit_of_mul_isUnit_left h)
      simp [ha, hb, hab]
  map_nonunit' a ha := by simp [ha]

private lemma liftChar_natCast {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : MulChar (ZMod M) ℤ) (n : ℕ) (hn : Nat.Coprime n N) :
    liftChar hMN χ (n : ZMod N) = χ (n : ZMod M) := by
  have hu : IsUnit (n : ZMod N) := (ZMod.isUnit_iff_coprime n N).mpr hn
  simp [liftChar, hu, ZMod.cast_natCast hMN]

private lemma quadChar_exists (d : ℕ) (hd : 1 < d) (hsf : Squarefree d) :
    ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N),
      χ ≠ 1 ∧
      ∀ p : ℕ, p.Prime →
        ((d % 4 = 1 ∧ p = 2 → χ (p : ZMod N) = if d % 8 = 1 then 1 else -1) ∧
         (d % 4 ≠ 1 ∧ p = 2 → χ (p : ZMod N) = 0) ∧
         (p ≠ 2 → χ (p : ZMod N) = (jacobiSym (d : ℤ) p : ℂ))) := by
  have hd_ne0 : d ≠ 0 := by omega
  have hd_mod : d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by
    have h4 : ¬ (4 ∣ d) := fun h4 => (by norm_num : ¬ IsUnit (2 : ℕ)) (hsf 2 (by omega))
    omega
  rcases hd_mod with h1 | h2 | h3
  · haveI : NeZero d := ⟨hd_ne0⟩
    let χ : DirichletCharacter ℂ d := MulChar.ringHomComp (jacobiMulChar d) (Int.castRingHom ℂ)
    have hχ_ne1 : χ ≠ 1 := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      have hp_odd : p ≠ 2 := by intro h2; subst h2; omega
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp_odd)
      have hcop : Nat.Coprime p (d / p) := by
        have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
        by_contra hnc
        have hdvd_p : p ∣ d / p := (hp.coprime_iff_not_dvd.not.mp hnc |> not_not.mp)
        exact hp.not_isUnit (hsf p (by obtain ⟨t, ht⟩ := hdvd_p; exact ⟨t, by rw [← hmul, ht]; ring⟩))
      haveI : NeZero (d / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos).ne'⟩
      obtain ⟨x, hxp, hxdp⟩ := Nat.chineseRemainder hcop a.val 1
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 => ha (by
        have ha0 : a = 0 := by rw [← ZMod.natCast_zmod_val a, h0]; simp
        exact ha0 ▸ ⟨0, by ring⟩)
      have hxp_eq : x % p = a.val := by
        have := hxp; change x % p = a.val % p at this; rwa [Nat.mod_eq_of_lt a.val_lt] at this
      have hu : IsUnit (x : ZMod d) := by
        rw [ZMod.isUnit_iff_coprime, ← Nat.mul_div_cancel' hpd]
        refine Nat.Coprime.mul_right ?_ ?_
        · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hxp_eq]
          exact Nat.coprime_iff_gcd_eq_one.mp ((hp.coprime_iff_not_dvd.mpr fun hd =>
            by have := Nat.le_of_dvd ha_pos hd; have := a.val_lt; omega).symm)
        · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
            show x % (d / p) = 1 % (d / p) from hxdp]
          by_cases h1dp : d / p = 1
          · rw [h1dp]; simp
          · rw [Nat.mod_eq_of_lt (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos; omega : 1 < d / p)]; simp
      intro hEq
      have hval : χ (x : ZMod d) = -1 := by
        simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
        rw [jacobiMulChar_natCast, ← Nat.mul_div_cancel' hpd, jacobiSym.mul_right]
        have h1' : jacobiSym (x : ℤ) p = -1 := by
          have : jacobiSym (x : ℤ) p = jacobiSym (a.val : ℤ) p :=
            jacobiSym.mod_left' (by exact_mod_cast hxp)
          rw [this, ← jacobiSym.legendreSym.to_jacobiSym]
          exact (legendreSym.eq_neg_one_iff p).mpr (by
            simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using ha)
        have h2' : jacobiSym (x : ℤ) (d / p) = 1 := by
          have : jacobiSym (x : ℤ) (d / p) = jacobiSym (1 : ℤ) (d / p) :=
            jacobiSym.mod_left' (by exact_mod_cast hxdp)
          rw [this, jacobiSym.one_left]
        rw [h1', h2']; norm_num
      rw [hEq, MulChar.one_apply hu] at hval
      norm_num at hval
    refine ⟨d, inferInstance, χ, hχ_ne1, fun p hp => ⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, rfl⟩
      simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
      rw [jacobiMulChar_natCast]
      have hodd : Odd d := Nat.odd_iff.mpr (by omega)
      rw [Nat.cast_ofNat, jacobiSym.at_two hodd]
      have h8 : d % 8 = 1 ∨ d % 8 = 5 := by omega
      rcases h8 with h8 | h8 <;> (rw [ZMod.χ₈_nat_eq_if_mod_eight]; simp [h8, show d % 2 = 1 by omega])
    · rintro ⟨h, _⟩; exact absurd h1 h
    · intro hp2
      simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
      rw [jacobiMulChar_natCast]
      exact_mod_cast jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two hp2) h1
  · let m : ℕ := d / 2
    have hdm : d = 2 * m := by omega
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hm_pos : 0 < m := by omega
    haveI : NeZero m := ⟨hm_pos.ne'⟩
    haveI : NeZero (8 * m) := ⟨by omega⟩
    have hcop8m : Nat.Coprime 8 m :=
      (by norm_num : (8 : ℕ) = 2 ^ 3) ▸ hm_odd.coprime_two_left.pow_left 3
    by_cases hm1 : m % 4 = 1
    · let χZ : MulChar (ZMod (8 * m)) ℤ :=
        liftChar (dvd_mul_right 8 m) ZMod.χ₈ * liftChar (dvd_mul_left m 8) (jacobiMulChar m)
      let χ : DirichletCharacter ℂ (8 * m) := MulChar.ringHomComp χZ (Int.castRingHom ℂ)
      refine ⟨8 * m, inferInstance, χ, ?_, fun p hp => ⟨?_, ?_, ?_⟩⟩
      · intro hEq
        obtain ⟨x, hx8, hxm⟩ := Nat.chineseRemainder hcop8m 5 1
        have hcop_x : Nat.Coprime x (8 * m) := by
          refine Nat.Coprime.mul_right ?_ ?_
          · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
              show x % 8 = 5 from by simpa [Nat.ModEq] using hx8]; decide
          · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
              show x % m = 1 % m from hxm]
            by_cases h1m : m = 1
            · rw [h1m]; simp
            · rw [Nat.mod_eq_of_lt (by omega : 1 < m)]; simp
        have hu : IsUnit (x : ZMod (8 * m)) := (ZMod.isUnit_iff_coprime x (8 * m)).mpr hcop_x
        have hval : χ (x : ZMod (8 * m)) = -1 := by
          simp only [χ, χZ, MulChar.ringHomComp_apply, MulChar.mul_apply, Int.coe_castRingHom]
          rw [liftChar_natCast _ _ x hcop_x, liftChar_natCast _ _ x hcop_x]
          have hx8' : (x : ZMod 8) = 5 := by
            rw [← ZMod.natCast_mod x 8, show x % 8 = 5 from by simpa [Nat.ModEq] using hx8]; rfl
          have hxm' : (x : ZMod m) = 1 := by
            rw [← ZMod.natCast_mod x m, show x % m = 1 % m from hxm, ZMod.natCast_mod]; simp
          rw [hx8', hxm', map_one, mul_one]; norm_num [ZMod.χ₈_nat_eq_if_mod_eight]
        rw [hEq, MulChar.one_apply hu] at hval; norm_num at hval
      · rintro ⟨h, _⟩; exact absurd h (by omega)
      · rintro ⟨_, rfl⟩
        have hnu : ¬ IsUnit ((2 : ℕ) : ZMod (8 * m)) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc; have := Nat.dvd_gcd (dvd_refl 2) (⟨4 * m, by ring⟩ : 2 ∣ 8 * m)
          rw [hc.gcd_eq_one] at this; omega
        exact χ.map_nonunit hnu
      · intro hp2
        have hp_odd : Odd p := hp.odd_of_ne_two hp2
        haveI : NeZero p := ⟨hp.ne_zero⟩
        simp only [χ, χZ, MulChar.ringHomComp_apply, MulChar.mul_apply, Int.coe_castRingHom]
        by_cases hpm : p ∣ m
        · have hnu : ¬ IsUnit (p : ZMod (8 * m)) := by
            rw [ZMod.isUnit_iff_coprime]; intro hc
            have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right hpm 8)
            rw [hc.gcd_eq_one] at this; exact hp.ne_one (Nat.dvd_one.mp this)
          have h0_l : χZ (p : ZMod (8 * m)) = 0 := χZ.map_nonunit hnu
          have h0_r : jacobiSym (d : ℤ) p = 0 := by
            rw [jacobiSym.eq_zero_iff_not_coprime]
            have : Nat.gcd d p = p := Nat.gcd_eq_right (hdm ▸ dvd_mul_of_dvd_right hpm 2)
            simpa [Int.gcd_natCast_natCast, this] using hp.ne_one
          change (χZ (p : ZMod _) : ℂ) = (jacobiSym (d : ℤ) p : ℂ)
          simp [h0_l, h0_r]
        · have hcop_p : Nat.Coprime p (8 * m) :=
            Nat.Coprime.mul_right ((by norm_num : (8 : ℕ) = 2 ^ 3) ▸ hp_odd.coprime_two_right.pow_right 3)
              (hp.coprime_iff_not_dvd.mpr hpm)
          rw [liftChar_natCast _ _ p hcop_p, liftChar_natCast _ _ p hcop_p,
            jacobiMulChar_natCast, hdm, Nat.cast_mul, jacobiSym.mul_left,
            Nat.cast_ofNat, jacobiSym.at_two hp_odd,
            jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd hm1]
    · have hm3 : m % 4 = 3 := by omega
      let χZ : MulChar (ZMod (8 * m)) ℤ :=
        liftChar (dvd_mul_right 8 m) ZMod.χ₈' * liftChar (dvd_mul_left m 8) (jacobiMulChar m)
      let χ : DirichletCharacter ℂ (8 * m) := MulChar.ringHomComp χZ (Int.castRingHom ℂ)
      refine ⟨8 * m, inferInstance, χ, ?_, fun p hp => ⟨?_, ?_, ?_⟩⟩
      · intro hEq
        obtain ⟨x, hx8, hxm⟩ := Nat.chineseRemainder hcop8m 5 1
        have hcop_x : Nat.Coprime x (8 * m) := by
          refine Nat.Coprime.mul_right ?_ ?_
          · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
              show x % 8 = 5 from by simpa [Nat.ModEq] using hx8]; decide
          · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
              show x % m = 1 % m from hxm]
            by_cases h1m : m = 1
            · rw [h1m]; simp
            · rw [Nat.mod_eq_of_lt (by omega : 1 < m)]; simp
        have hu : IsUnit (x : ZMod (8 * m)) := (ZMod.isUnit_iff_coprime x (8 * m)).mpr hcop_x
        have hval : χ (x : ZMod (8 * m)) = -1 := by
          simp only [χ, χZ, MulChar.ringHomComp_apply, MulChar.mul_apply, Int.coe_castRingHom]
          rw [liftChar_natCast _ _ x hcop_x, liftChar_natCast _ _ x hcop_x]
          have hx8' : (x : ZMod 8) = 5 := by
            rw [← ZMod.natCast_mod x 8, show x % 8 = 5 from by simpa [Nat.ModEq] using hx8]; rfl
          have hxm' : (x : ZMod m) = 1 := by
            rw [← ZMod.natCast_mod x m, show x % m = 1 % m from hxm, ZMod.natCast_mod]; simp
          rw [hx8', hxm', map_one, mul_one]
          have hv : ZMod.χ₈' (5 : ZMod 8) = -1 := by decide
          simp [hv]
        rw [hEq, MulChar.one_apply hu] at hval; norm_num at hval
      · rintro ⟨h, _⟩; exact absurd h (by omega)
      · rintro ⟨_, rfl⟩
        have hnu : ¬ IsUnit ((2 : ℕ) : ZMod (8 * m)) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hc; have := Nat.dvd_gcd (dvd_refl 2) (⟨4 * m, by ring⟩ : 2 ∣ 8 * m)
          rw [hc.gcd_eq_one] at this; omega
        exact χ.map_nonunit hnu
      · intro hp2
        have hp_odd : Odd p := hp.odd_of_ne_two hp2
        haveI : NeZero p := ⟨hp.ne_zero⟩
        simp only [χ, χZ, MulChar.ringHomComp_apply, MulChar.mul_apply, Int.coe_castRingHom]
        by_cases hpm : p ∣ m
        · have hnu : ¬ IsUnit (p : ZMod (8 * m)) := by
            rw [ZMod.isUnit_iff_coprime]; intro hc
            have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right hpm 8)
            rw [hc.gcd_eq_one] at this; exact hp.ne_one (Nat.dvd_one.mp this)
          have h0_l : χZ (p : ZMod (8 * m)) = 0 := χZ.map_nonunit hnu
          have h0_r : jacobiSym (d : ℤ) p = 0 := by
            rw [jacobiSym.eq_zero_iff_not_coprime]
            have : Nat.gcd d p = p := Nat.gcd_eq_right (hdm ▸ dvd_mul_of_dvd_right hpm 2)
            simpa [Int.gcd_natCast_natCast, this] using hp.ne_one
          change (χZ (p : ZMod _) : ℂ) = (jacobiSym (d : ℤ) p : ℂ)
          simp [h0_l, h0_r]
        · have hcop_p : Nat.Coprime p (8 * m) :=
            Nat.Coprime.mul_right ((by norm_num : (8 : ℕ) = 2 ^ 3) ▸ hp_odd.coprime_two_right.pow_right 3)
              (hp.coprime_iff_not_dvd.mpr hpm)
          rw [liftChar_natCast _ _ p hcop_p, liftChar_natCast _ _ p hcop_p,
            jacobiMulChar_natCast, hdm, Nat.cast_mul, jacobiSym.mul_left,
            Nat.cast_ofNat, jacobiSym.at_two hp_odd]
          have hχ4 : ZMod.χ₈' (p : ZMod 8) = ZMod.χ₈ (p : ZMod 8) * ZMod.χ₄ (p : ZMod 4) := by
            have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
              have := Nat.odd_iff.mp hp_odd; omega
            rcases hp8 with h | h | h | h
            · have h8 : (p : ZMod 8) = 1 := by rw [← ZMod.natCast_mod p 8, h]; rfl
              have h4 : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, show p % 4 = 1 by omega]; rfl
              rw [h8, h4]; decide
            · have h8 : (p : ZMod 8) = 3 := by rw [← ZMod.natCast_mod p 8, h]; rfl
              have h4 : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, show p % 4 = 3 by omega]; rfl
              rw [h8, h4]; decide
            · have h8 : (p : ZMod 8) = 5 := by rw [← ZMod.natCast_mod p 8, h]; rfl
              have h4 : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, show p % 4 = 1 by omega]; rfl
              rw [h8, h4]; decide
            · have h8 : (p : ZMod 8) = 7 := by rw [← ZMod.natCast_mod p 8, h]; rfl
              have h4 : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, show p % 4 = 3 by omega]; rfl
              rw [h8, h4]; decide
          rw [hχ4, mul_assoc]
          have hqr : jacobiSym (p : ℤ) m = ZMod.χ₄ (p : ZMod 4) * jacobiSym (m : ℤ) p := by
            have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
            rcases hp4 with hp4 | hp4
            · rw [jacobiSym.quadratic_reciprocity_one_mod_four hp4 hm_odd]
              rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hp4, show p % 2 = 1 by omega]
            · rw [jacobiSym.quadratic_reciprocity_three_mod_four hp4 hm3]
              rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hp4, show p % 2 = 1 by omega]
          rw [hqr]
          have hsq : ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ (p : ZMod 4) = 1 := by
            have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
            rcases hp4 with hp4 | hp4 <;> (rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hp4, show p % 2 = 1 by omega])
          have hsimp : ZMod.χ₈ (p : ZMod 8) * (ZMod.χ₄ (p : ZMod 4) * (ZMod.χ₄ (p : ZMod 4) * jacobiSym (m : ℤ) p)) =
              ZMod.χ₈ (p : ZMod 8) * jacobiSym (m : ℤ) p := by
            rw [← mul_assoc (ZMod.χ₄ (p : ZMod 4)), hsq, one_mul]
          exact_mod_cast hsimp
  · haveI : NeZero d := ⟨hd_ne0⟩
    haveI : NeZero (4 * d) := ⟨by omega⟩
    have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
    have hcop4d : Nat.Coprime 4 d :=
      (by norm_num : (4 : ℕ) = 2 ^ 2) ▸ hd_odd.coprime_two_left.pow_left 2
    let χZ : MulChar (ZMod (4 * d)) ℤ :=
      liftChar (dvd_mul_right 4 d) ZMod.χ₄ * liftChar (dvd_mul_left d 4) (jacobiMulChar d)
    let χ : DirichletCharacter ℂ (4 * d) := MulChar.ringHomComp χZ (Int.castRingHom ℂ)
    refine ⟨4 * d, inferInstance, χ, ?_, fun p hp => ⟨?_, ?_, ?_⟩⟩
    · intro hEq
      obtain ⟨x, hx4, hxd⟩ := Nat.chineseRemainder hcop4d 3 1
      have hcop_x : Nat.Coprime x (4 * d) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
            show x % 4 = 3 from by simpa [Nat.ModEq] using hx4]; decide
        · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
            show x % d = 1 % d from hxd]
          by_cases h1d : d = 1
          · rw [h1d]; simp
          · rw [Nat.mod_eq_of_lt (by omega : 1 < d)]; simp
      have hu : IsUnit (x : ZMod (4 * d)) := (ZMod.isUnit_iff_coprime x (4 * d)).mpr hcop_x
      have hval : χ (x : ZMod (4 * d)) = -1 := by
        simp only [χ, χZ, MulChar.ringHomComp_apply, MulChar.mul_apply, Int.coe_castRingHom]
        rw [liftChar_natCast _ _ x hcop_x, liftChar_natCast _ _ x hcop_x]
        have hx4' : (x : ZMod 4) = 3 := by
          rw [← ZMod.natCast_mod x 4, show x % 4 = 3 from by simpa [Nat.ModEq] using hx4]; rfl
        have hxd' : (x : ZMod d) = 1 := by
          rw [← ZMod.natCast_mod x d, show x % d = 1 % d from hxd, ZMod.natCast_mod]; simp
        rw [hx4', hxd', map_one, mul_one]; norm_num [ZMod.χ₄_nat_eq_if_mod_four]
      rw [hEq, MulChar.one_apply hu] at hval; norm_num at hval
    · rintro ⟨h, _⟩; exact absurd h (by omega)
    · rintro ⟨_, rfl⟩
      have hnu : ¬ IsUnit ((2 : ℕ) : ZMod (4 * d)) := by
        rw [ZMod.isUnit_iff_coprime]
        intro hc; have := Nat.dvd_gcd (dvd_refl 2) (⟨2 * d, by ring⟩ : 2 ∣ 4 * d)
        rw [hc.gcd_eq_one] at this; omega
      exact χ.map_nonunit hnu
    · intro hp2
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      haveI : NeZero p := ⟨hp.ne_zero⟩
      simp only [χ, χZ, MulChar.ringHomComp_apply, MulChar.mul_apply, Int.coe_castRingHom]
      by_cases hpd : p ∣ d
      · have hnu : ¬ IsUnit (p : ZMod (4 * d)) := by
          rw [ZMod.isUnit_iff_coprime]; intro hc
          have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right hpd 4)
          rw [hc.gcd_eq_one] at this; exact hp.ne_one (Nat.dvd_one.mp this)
        have h0_l : χZ (p : ZMod (4 * d)) = 0 := χZ.map_nonunit hnu
        have h0_r : jacobiSym (d : ℤ) p = 0 := by
          rw [jacobiSym.eq_zero_iff_not_coprime]
          have : Nat.gcd d p = p := Nat.gcd_eq_right hpd
          simpa [Int.gcd_natCast_natCast, this] using hp.ne_one
        change (χZ (p : ZMod _) : ℂ) = (jacobiSym (d : ℤ) p : ℂ)
        simp [h0_l, h0_r]
      · have hcop_p : Nat.Coprime p (4 * d) :=
          Nat.Coprime.mul_right ((by norm_num : (4 : ℕ) = 2 ^ 2) ▸ hp_odd.coprime_two_right.pow_right 2)
            (hp.coprime_iff_not_dvd.mpr hpd)
        rw [liftChar_natCast _ _ p hcop_p, liftChar_natCast _ _ p hcop_p, jacobiMulChar_natCast]
        have hqr : jacobiSym (p : ℤ) d = ZMod.χ₄ (p : ZMod 4) * jacobiSym (d : ℤ) p := by
          have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
          rcases hp4 with hp4 | hp4
          · rw [jacobiSym.quadratic_reciprocity_one_mod_four hp4 hd_odd]
            rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hp4, show p % 2 = 1 by omega]
          · rw [jacobiSym.quadratic_reciprocity_three_mod_four hp4 h3]
            rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hp4, show p % 2 = 1 by omega]
        rw [hqr, ← mul_assoc]
        have hsq : ZMod.χ₄ (p : ZMod 4) * ZMod.χ₄ (p : ZMod 4) = 1 := by
          have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
          rcases hp4 with hp4 | hp4 <;> (rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hp4, show p % 2 = 1 by omega])
        rw [hsq, one_mul]

/-! ### Part 5: Ring of integers `𝓞 F ≅ ℤ[ω]` and quadratic prime-power counting -/

private lemma quadratic_ring_of_integers (F : Type) [Field F] [NumberField F]
    {d : ℕ} {α : F} (hd : 1 < d) (hsf : Squarefree d) (hα2 : α ^ 2 = (d : F))
    (hrep : ∀ x : F, ∃ a b : ℚ, x = (a : F) + (b : F) * α) :
    ∃ (ω : 𝓞 F) (c b : ℤ),
      ω ^ 2 = (c : 𝓞 F) * ω + (b : 𝓞 F) ∧
      (∀ x : 𝓞 F, ∃ m n : ℤ, x = (m : 𝓞 F) + (n : 𝓞 F) * ω) ∧
      (∀ m n : ℤ, (m : 𝓞 F) + (n : 𝓞 F) * ω = 0 → m = 0 ∧ n = 0) ∧
      (d % 4 = 1 → c = 1 ∧ 4 * b = (d : ℤ) - 1) ∧
      (d % 4 ≠ 1 → c = 0 ∧ b = (d : ℤ)) := by
  have hα_notQ : ∀ r : ℚ, (r : F) ≠ α := by
    intro r hr
    have hsq : r ^ 2 = (d : ℚ) := by
      have : ((r ^ 2 : ℚ) : F) = ((d : ℚ) : F) := by
        push_cast; rw [← hα2, ← hr]
      exact_mod_cast this
    have hr_int : IsIntegral ℤ r :=
      ⟨X ^ 2 - C (d : ℤ), monic_X_pow_sub_C _ (by norm_num), by
        simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
        exact sub_eq_zero.mpr (by exact_mod_cast hsq)⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
    have hzd : z.natAbs ^ 2 = d := by
      have : (z : ℚ) ^ 2 = (d : ℚ) := by
        rw [show (z : ℚ) = algebraMap ℤ ℚ z from rfl, hz]; exact hsq
      have : z ^ 2 = (d : ℤ) := by exact_mod_cast this
      exact_mod_cast (by rwa [Int.natAbs_sq] : (z.natAbs : ℤ) ^ 2 = (d : ℤ))
    have hu : IsUnit z.natAbs := hsf z.natAbs ⟨1, by rw [← hzd]; ring⟩
    have hz1 : z.natAbs = 1 := Nat.isUnit_iff.mp hu
    rw [hz1] at hzd; omega
  have huniq : ∀ a b : ℚ, (a : F) + (b : F) * α = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hb : b = 0 := by
      by_contra hne
      apply hα_notQ (-a / b)
      have hneF : (b : F) ≠ 0 := by exact_mod_cast hne
      push_cast; field_simp [hneF]; linear_combination -hab
    refine ⟨?_, hb⟩
    simp only [hb, Rat.cast_zero, zero_mul, add_zero] at hab
    exact_mod_cast hab
  have hmem_int : ∀ a b : ℚ, IsIntegral ℤ ((a : F) + (b : F) * α) →
      ∃ u v : ℤ, 2 * a = (u : ℚ) ∧ 2 * b = (v : ℚ) ∧ 4 ∣ u ^ 2 - (d : ℤ) * v ^ 2 := by
    intro a b hint
    by_cases hb0 : b = 0
    · simp only [hb0, Rat.cast_zero, zero_mul, add_zero] at hint
      have ha_int : IsIntegral ℤ a :=
        isIntegral_algebraMap_iff (RingHom.injective (algebraMap ℚ F)) |>.mp hint
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha_int
      exact ⟨2 * z, 0, by push_cast; rw [← hz]; simp, by simp [hb0], ⟨z ^ 2, by ring⟩⟩
    · set x : F := (a : F) + (b : F) * α
      let p : Polynomial ℚ := X ^ 2 - C (2 * a) * X + C (a ^ 2 - (d : ℚ) * b ^ 2)
      have hp_mon : p.Monic := by
        dsimp only [p]; monicity!
      have hp_deg : p.natDegree = 2 := by
        dsimp only [p]; compute_degree!
      have hp_eval : aeval x p = 0 := by
        dsimp only [p, x]
        simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
        simp only [eq_ratCast]
        push_cast
        linear_combination (b : F) ^ 2 * hα2
      have hmin_eq : minpoly ℚ x = p := by
        refine (minpoly.eq_of_irreducible_of_monic ?_ hp_eval hp_mon).symm
        by_contra hred
        have hdeg_le : (minpoly ℚ x).natDegree ≤ 1 := by
          have hdvd := minpoly.dvd ℚ x hp_eval
          obtain ⟨q, hq⟩ := hdvd
          have hqne : q ≠ 0 := fun h0 => hp_mon.ne_zero (by rw [hq, h0, mul_zero])
          have hmin_ne : minpoly ℚ x ≠ 0 := minpoly.ne_zero hint.tower_top
          have hsum : (minpoly ℚ x).natDegree + q.natDegree = 2 := by
            rw [← natDegree_mul hmin_ne hqne, ← hq, hp_deg]
          have hmin_pos : 0 < (minpoly ℚ x).natDegree := minpoly.natDegree_pos hint.tower_top
          have hq_pos : 0 < q.natDegree := by
            by_contra hq0; push Not at hq0
            have hq_deg0 : q.natDegree = 0 := by omega
            have hq_unit : IsUnit q := by
              have hq_lc : q.leadingCoeff = 1 := by
                have := congrArg Polynomial.leadingCoeff hq
                rw [Polynomial.leadingCoeff_mul, hp_mon.leadingCoeff,
                  (minpoly.monic hint.tower_top).leadingCoeff, one_mul] at this
                exact this.symm
              rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg0]
              have hq0 : q.coeff 0 = 1 := by
                have h := hq_lc; rw [Polynomial.leadingCoeff, hq_deg0] at h; exact h
              rw [hq0, map_one]; exact isUnit_one
            exact hred (by
              have hmin_irr : Irreducible (minpoly ℚ x) := minpoly.irreducible hint.tower_top
              rw [hq]; exact (associated_mul_unit_right _ _ hq_unit).irreducible hmin_irr)
          omega
        have h1 : (minpoly ℚ x).natDegree = 1 := by
          have hxQ_int : IsIntegral ℚ x := IsIntegral.tower_top (R := ℤ) (A := ℚ) hint
          have := minpoly.natDegree_pos hxQ_int; omega
        obtain ⟨v, hv, u, hEq⟩ := Polynomial.natDegree_eq_one.mp h1
        have := minpoly.aeval ℚ x
        rw [← hEq] at this
        simp only [map_add, map_mul, aeval_X, aeval_C] at this
        have hxQ : x = ((-u / v : ℚ) : F) := by
          have hvF : (v : F) ≠ 0 := by exact_mod_cast hv
          have hlin : (v : F) * x + (u : F) = 0 := by
            simpa [eq_ratCast] using this
          push_cast; field_simp [hvF]; linear_combination hlin
        exact hb0 (huniq (a + u / v) b (by
          have : (a : F) + (b : F) * α = ((-u / v : ℚ) : F) := hxQ
          push_cast at this ⊢; linear_combination this)).2
      -- Galois conjugation σ(a' + b' α) = a' - b' α preserves integrality over ℤ!
      let σfun : F → F := fun y =>
        let r := (hrep y).choose
        let t := (hrep y).choose_spec.choose
        (r : F) - (t : F) * α
      have hσ_eq : ∀ r t : ℚ, σfun ((r : F) + (t : F) * α) = (r : F) - (t : F) * α := by
        intro r t
        dsimp only [σfun]
        have hr := (hrep ((r : F) + (t : F) * α)).choose_spec.choose_spec
        set r' := (hrep ((r : F) + (t : F) * α)).choose
        set t' := (hrep ((r : F) + (t : F) * α)).choose_spec.choose
        have ⟨h1, h2⟩ := huniq (r' - r) (t' - t) (by push_cast; linear_combination hr.symm)
        have hreq : r' = r := by linarith
        have hteq : t' = t := by linarith
        change (r' : F) - (t' : F) * α = (r : F) - (t : F) * α
        rw [hreq, hteq]
      let σ : F →+* F :=
        { toFun := σfun
          map_one' := by simpa using hσ_eq 1 0
          map_zero' := by simpa using hσ_eq 0 0
          map_mul' := fun y z => by
            obtain ⟨r1, t1, rfl⟩ := hrep y
            obtain ⟨r2, t2, rfl⟩ := hrep z
            rw [hσ_eq r1 t1, hσ_eq r2 t2]
            have hmul : ((r1 : F) + (t1 : F) * α) * ((r2 : F) + (t2 : F) * α) =
                ((r1 * r2 + (d : ℚ) * t1 * t2 : ℚ) : F) + ((r1 * t2 + t1 * r2 : ℚ) : F) * α := by
              push_cast; linear_combination (t1 : F) * (t2 : F) * hα2
            rw [hmul, hσ_eq]; push_cast; linear_combination -(t1 : F) * (t2 : F) * hα2
          map_add' := fun y z => by
            obtain ⟨r1, t1, rfl⟩ := hrep y
            obtain ⟨r2, t2, rfl⟩ := hrep z
            rw [hσ_eq r1 t1, hσ_eq r2 t2]
            have hadd : ((r1 : F) + (t1 : F) * α) + ((r2 : F) + (t2 : F) * α) =
                ((r1 + r2 : ℚ) : F) + ((t1 + t2 : ℚ) : F) * α := by push_cast; ring
            rw [hadd, hσ_eq]; push_cast; ring }
      have hx'_int : IsIntegral ℤ ((a : F) - (b : F) * α) := by
        obtain ⟨q, hq_mon, hq_eval⟩ := hint
        refine ⟨q, hq_mon, ?_⟩
        have hmap := congrArg σ hq_eval
        rw [map_zero, Polynomial.hom_eval₂] at hmap
        have hcomp : σ.comp (algebraMap ℤ F) = algebraMap ℤ F := by
          ext z; simp [σ, hσ_eq]
        rw [hcomp] at hmap
        have hx' : σ x = (a : F) - (b : F) * α := hσ_eq a b
        rwa [hx'] at hmap
      have hu_ex : ∃ u : ℤ, 2 * a = (u : ℚ) := by
        have hint_sum : IsIntegral ℤ (x + ((a : F) - (b : F) * α)) := hint.add hx'_int
        have heq_sum : x + ((a : F) - (b : F) * α) = ((2 * a : ℚ) : F) := by
          dsimp only [x]; push_cast; ring
        rw [heq_sum] at hint_sum
        have hqa : IsIntegral ℤ (2 * a) :=
          (isIntegral_algebraMap_iff (RingHom.injective (algebraMap ℚ F))).mp hint_sum
        obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqa
        exact ⟨u, by simpa using hu.symm⟩
      have hw_ex : ∃ w : ℤ, a ^ 2 - (d : ℚ) * b ^ 2 = (w : ℚ) := by
        have hint_prod : IsIntegral ℤ (x * ((a : F) - (b : F) * α)) := hint.mul hx'_int
        have heq_prod : x * ((a : F) - (b : F) * α) = ((a ^ 2 - (d : ℚ) * b ^ 2 : ℚ) : F) := by
          dsimp only [x]; push_cast; linear_combination -(b : F) ^ 2 * hα2
        rw [heq_prod] at hint_prod
        have hqw : IsIntegral ℤ (a ^ 2 - (d : ℚ) * b ^ 2) :=
          (isIntegral_algebraMap_iff (RingHom.injective (algebraMap ℚ F))).mp hint_prod
        obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqw
        exact ⟨w, by simpa using hw.symm⟩
      obtain ⟨u, hu⟩ := hu_ex
      obtain ⟨w, hw⟩ := hw_ex
      have hdb2 : (d : ℚ) * (2 * b) ^ 2 = ((u ^ 2 - 4 * w : ℤ) : ℚ) := by
        push_cast; rw [← hu, ← hw]; ring
      have hv_ex : ∃ v : ℤ, 2 * b = (v : ℚ) := by
        set r : ℚ := 2 * b
        have hq_eq : (d : ℤ) * r.num ^ 2 = (u ^ 2 - 4 * w) * (r.den : ℤ) ^ 2 := by
          have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
          have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
          have : (d : ℚ) * (r.num : ℚ) ^ 2 = ((u ^ 2 - 4 * w : ℤ) : ℚ) * (r.den : ℚ) ^ 2 := by
            rw [hr] at hdb2; field_simp [hden] at hdb2; linarith
          exact_mod_cast this
        have hden_dvd_d : r.den ^ 2 ∣ d := by
          have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) :=
            r.reduced.symm.pow 2 2
          have hdvdZ : (r.den : ℤ) ^ 2 ∣ (d : ℤ) * r.num ^ 2 := ⟨u ^ 2 - 4 * w, by linarith⟩
          have hdvdN : r.den ^ 2 ∣ d * r.num.natAbs ^ 2 := by
            exact_mod_cast (by rwa [Int.natAbs_sq] : (r.den : ℤ) ^ 2 ∣ (d : ℤ) * (r.num.natAbs : ℤ) ^ 2)
          exact hcop.dvd_of_dvd_mul_right hdvdN
        have hden1 : r.den = 1 :=
          Nat.isUnit_iff.mp (hsf r.den (by rwa [pow_two] at hden_dvd_d))
        exact ⟨r.num, by rw [← Rat.num_div_den r, hden1]; simp⟩
      obtain ⟨v, hv⟩ := hv_ex
      refine ⟨u, v, hu, hv, ⟨w, ?_⟩⟩
      have : ((u ^ 2 - (d : ℤ) * v ^ 2 : ℤ) : ℚ) = ((4 * w : ℤ) : ℚ) := by
        push_cast; rw [← hu, ← hv, ← hw]; ring
      exact_mod_cast this
  by_cases h1 : d % 4 = 1
  · let ωF : F := (1 + α) / 2
    have hωF_sq : ωF ^ 2 = ωF + (((d : ℤ) - 1) / 4 : ℤ) := by
      dsimp only [ωF]
      have hd4 : (((d : ℤ) - 1) / 4 : ℤ) * 4 = (d : ℤ) - 1 := by omega
      have hcast : (((((d : ℤ) - 1) / 4 : ℤ) : ℚ) : F) = ((d : F) - 1) / 4 := by
        have : (4 : F) * (((((d : ℤ) - 1) / 4 : ℤ) : ℚ) : F) = (d : F) - 1 := by
          have : (4 : ℤ) * (((d : ℤ) - 1) / 4) = (d : ℤ) - 1 := by linarith
          exact_mod_cast this
        linear_combination this / 4
      push_cast at hcast ⊢
      rw [hcast]; linear_combination hα2 / 4
    let b0 : ℤ := ((d : ℤ) - 1) / 4
    have hω_int : IsIntegral ℤ ωF :=
      ⟨X ^ 2 - X - C b0, by monicity!, by
        simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
        change ωF ^ 2 - ωF - (b0 : F) = 0
        linear_combination hωF_sq⟩
    let ω : 𝓞 F := ⟨ωF, hω_int⟩
    refine ⟨ω, 1, b0, ?_, ?_, ?_, fun _ => ⟨rfl, by omega⟩, fun h => absurd h1 h⟩
    · apply Subtype.ext
      push_cast
      change ωF ^ 2 = 1 * ωF + (b0 : F)
      linear_combination hωF_sq
    · intro x
      obtain ⟨a, b, hx⟩ := hrep (x : F)
      obtain ⟨u, v, hu, hv, h4⟩ := hmem_int a b (hx ▸ x.2)
      have hpar : (u - v) % 2 = 0 := by
        obtain ⟨k, hk⟩ := h4
        have hsq_even : ∀ t : ℤ, t % 2 = 0 → (t * t) % 4 = 0 := fun t ht => by
          set q := t / 2
          have ht2 : t = 2 * q := by omega
          have hq : t * t = 4 * (q * q) := by rw [ht2]; ring
          rw [hq]; omega
        have hsq_odd : ∀ t : ℤ, t % 2 = 1 → (t * t) % 4 = 1 := fun t ht => by
          set q := t / 2
          have ht2 : t = 2 * q + 1 := by omega
          have hq : t * t = 4 * (q * q + q) + 1 := by rw [ht2]; ring
          rw [hq]; omega
        have hd_mod1 : (d : ℤ) % 4 = 1 := by exact_mod_cast h1
        set dq := (d : ℤ) / 4
        have hd_eq : (d : ℤ) = 4 * dq + 1 := by omega
        have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
        have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
        rcases hu2 with hu2 | hu2 <;> rcases hv2 with hv2 | hv2
        · omega
        · have h1u := hsq_even u hu2
          have h1v := hsq_odd v hv2
          set vq := (v * v) / 4
          have hv_eq : v * v = 4 * vq + 1 := by omega
          have hdv : ((d : ℤ) * (v * v)) % 4 = 1 := by
            have hq : (d : ℤ) * (v * v) = 4 * (dq * (4 * vq + 1) + vq) + 1 := by
              rw [hd_eq, hv_eq]; ring
            rw [hq]; omega
          have hsub : u * u - (d : ℤ) * (v * v) = 4 * k := by linarith
          omega
        · have h1u := hsq_odd u hu2
          have h1v := hsq_even v hv2
          set vq := (v * v) / 4
          have hv_eq : v * v = 4 * vq := by omega
          have hdv : ((d : ℤ) * (v * v)) % 4 = 0 := by
            have hq : (d : ℤ) * (v * v) = 4 * ((d : ℤ) * vq) := by rw [hv_eq]; ring
            rw [hq]; omega
          have hsub : u * u - (d : ℤ) * (v * v) = 4 * k := by linarith
          omega
        · omega
      refine ⟨(u - v) / 2, v, Subtype.ext ?_⟩
      change (x : F) = (((u - v) / 2 : ℤ) : F) + (v : F) * ωF
      rw [hx]; dsimp only [ωF]
      have h2m : (((u - v) / 2 : ℤ) : ℚ) * 2 = (u : ℚ) - (v : ℚ) := by
        exact_mod_cast (by omega : ((u - v) / 2) * 2 = u - v)
      have h2mF : (((u - v) / 2 : ℤ) : F) = ((u : F) - (v : F)) / 2 := by
        have h := congrArg (algebraMap ℚ F) h2m
        simp only [eq_ratCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_intCast, Rat.cast_ofNat] at h
        field_simp; linear_combination h
      have haF : (a : F) = (u : F) / 2 := by
        have h := congrArg (algebraMap ℚ F) hu
        simp only [eq_ratCast, Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat] at h
        field_simp; linear_combination h
      have hbF : (b : F) = (v : F) / 2 := by
        have h := congrArg (algebraMap ℚ F) hv
        simp only [eq_ratCast, Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat] at h
        field_simp; linear_combination h
      rw [h2mF, haF, hbF]; ring
    · intro m n hmn
      have hF : (((m : ℚ) + (n : ℚ) / 2 : ℚ) : F) + (((n : ℚ) / 2 : ℚ) : F) * α = 0 := by
        have := congrArg Subtype.val hmn
        change (m : F) + (n : F) * ((1 + α) / 2) = 0 at this
        push_cast; linear_combination this
      obtain ⟨h1', h2'⟩ := huniq _ _ hF
      exact ⟨by exact_mod_cast (by linarith : (m : ℚ) = 0),
        by exact_mod_cast (by linarith : (n : ℚ) = 0)⟩
  · have hω_int : IsIntegral ℤ α :=
      ⟨X ^ 2 - C (d : ℤ), by monicity!, by
        simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
        simp only [map_natCast]
        linear_combination hα2⟩
    let ω : 𝓞 F := ⟨α, hω_int⟩
    refine ⟨ω, 0, (d : ℤ), ?_, ?_, ?_, fun h => absurd h h1, fun _ => ⟨rfl, rfl⟩⟩
    · apply Subtype.ext
      push_cast
      change α ^ 2 = 0 * α + (d : F)
      linear_combination hα2
    · intro x
      obtain ⟨a, b, hx⟩ := hrep (x : F)
      obtain ⟨u, v, hu, hv, h4⟩ := hmem_int a b (hx ▸ x.2)
      have heven : u % 2 = 0 ∧ v % 2 = 0 := by
        obtain ⟨k, hk⟩ := h4
        have hd23 : (d : ℤ) % 4 = 2 ∨ (d : ℤ) % 4 = 3 := by
          have : ¬ (4 ∣ d) := fun h4d => by
            have : 2 * 2 ∣ d := by omega
            exact (by norm_num : ¬ IsUnit 2) (hsf 2 this)
          omega
        have hsq_even : ∀ t : ℤ, t % 2 = 0 → (t * t) % 4 = 0 := fun t ht => by
          set q := t / 2
          have ht2 : t = 2 * q := by omega
          have hq : t * t = 4 * (q * q) := by rw [ht2]; ring
          rw [hq]; omega
        have hsq_odd : ∀ t : ℤ, t % 2 = 1 → (t * t) % 4 = 1 := fun t ht => by
          set q := t / 2
          have ht2 : t = 2 * q + 1 := by omega
          have hq : t * t = 4 * (q * q + q) + 1 := by rw [ht2]; ring
          rw [hq]; omega
        have hdv_mod : ∀ r : ℤ, 0 ≤ r → r < 4 → (d : ℤ) % 4 = r → (v * v) % 4 = 1 → ((d : ℤ) * (v * v)) % 4 = r % 4 := by
          intro r hr0 hr4 hr hv4
          set dq := (d : ℤ) / 4
          set vq := (v * v) / 4
          have hde : (d : ℤ) = 4 * dq + r := by omega
          have hve : v * v = 4 * vq + 1 := by omega
          have hq : (d : ℤ) * (v * v) = 4 * (dq * (4 * vq + 1) + r * vq) + r := by
            rw [hde, hve]; ring
          rw [hq]; omega
        have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
        have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
        have hmul : (u * u - (d : ℤ) * (v * v)) % 4 = 0 := by rw [show u * u - (d : ℤ) * (v * v) = 4 * k by linarith]; omega
        rcases hu2 with hu2 | hu2 <;> rcases hv2 with hv2 | hv2
        · exact ⟨hu2, hv2⟩
        · exfalso
          have hu4 := hsq_even u hu2
          have hv4 := hsq_odd v hv2
          rcases hd23 with hd2 | hd3
          · have := hdv_mod 2 (by norm_num) (by norm_num) hd2 hv4; omega
          · have := hdv_mod 3 (by norm_num) (by norm_num) hd3 hv4; omega
        · exfalso
          have hu4 := hsq_odd u hu2
          have hv4 := hsq_even v hv2
          set vq := (v * v) / 4
          have hve : v * v = 4 * vq := by omega
          have hdv : ((d : ℤ) * (v * v)) % 4 = 0 := by
            have hq : (d : ℤ) * (v * v) = 4 * ((d : ℤ) * vq) := by rw [hve]; ring
            rw [hq]; omega
          omega
        · exfalso
          have hu4 := hsq_odd u hu2
          have hv4 := hsq_odd v hv2
          rcases hd23 with hd2 | hd3
          · have := hdv_mod 2 (by norm_num) (by norm_num) hd2 hv4; omega
          · have := hdv_mod 3 (by norm_num) (by norm_num) hd3 hv4; omega
      refine ⟨u / 2, v / 2, Subtype.ext ?_⟩
      change (x : F) = ((u / 2 : ℤ) : F) + ((v / 2 : ℤ) : F) * α
      rw [hx]
      have haF : (a : F) = ((u / 2 : ℤ) : F) := by
        have : a = ((u / 2 : ℤ) : ℚ) := by
          have : (u / 2) * 2 = u := by omega
          have : ((u / 2 : ℤ) : ℚ) * 2 = (u : ℚ) := by exact_mod_cast this
          linarith
        rw [this]; push_cast; rfl
      have hbF : (b : F) = ((v / 2 : ℤ) : F) := by
        have : b = ((v / 2 : ℤ) : ℚ) := by
          have : (v / 2) * 2 = v := by omega
          have : ((v / 2 : ℤ) : ℚ) * 2 = (v : ℚ) := by exact_mod_cast this
          linarith
        rw [this]; push_cast; rfl
      rw [haF, hbF]
    · intro m n hmn
      have hF : ((m : ℚ) : F) + ((n : ℚ) : F) * α = 0 := by
        have h := congrArg Subtype.val hmn; push_cast at h ⊢; exact h
      obtain ⟨h1', h2'⟩ := huniq _ _ hF
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩

private lemma exists_prime_pow_eq_absNorm {F : Type} [Field F] [NumberField F]
    {P : Ideal (𝓞 F)} (hP : Prime P) : ∃ (q : ℕ), q.Prime ∧ ∃ k : ℕ, 0 < k ∧ absNorm P = q ^ k := by
  have hne : P ≠ ⊥ := hP.ne_zero
  haveI : P.IsPrime := Ideal.isPrime_of_prime hP
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hne
  have hmem : ∃ n : ℕ, 0 < n ∧ (n : 𝓞 F) ∈ P := by
    have hpos : 0 < absNorm P := Nat.pos_of_ne_zero fun h0 => hne (Ideal.absNorm_eq_zero_iff.mp h0)
    exact ⟨absNorm P, hpos, Ideal.absNorm_mem P⟩
  obtain ⟨q, hq, hqmem⟩ : ∃ q : ℕ, q.Prime ∧ (q : 𝓞 F) ∈ P := by
    obtain ⟨n, hn, hnm⟩ := hmem
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h1 : n = 1
      · exfalso; rw [h1, Nat.cast_one] at hnm
        exact hP.not_unit (by rw [Ideal.eq_top_of_isUnit_mem P hnm isUnit_one, ← Ideal.one_eq_top]; exact isUnit_one)
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
        obtain ⟨t, ht⟩ := hpd
        rw [ht, Nat.cast_mul] at hnm
        rcases ‹P.IsPrime›.mem_or_mem hnm with hpm | htm
        · exact ⟨p, hp, hpm⟩
        · have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ht; omega
          exact ih t (by have := hp.two_le; nlinarith) ht_pos htm
  have hspan_le : Ideal.span {(q : ℤ)} ≤ P.comap (algebraMap ℤ (𝓞 F)) := by
    rw [Ideal.span_singleton_le_iff_mem]
    simpa using hqmem
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  have hcomap : P.comap (algebraMap ℤ (𝓞 F)) = Ideal.span {(q : ℤ)} :=
    (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hspan_le).symm
  haveI : (Ideal.span {(q : ℤ)}).IsMaximal := hmax
  haveI : P.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hcomap.symm⟩
  refine ⟨q, hq, (Ideal.span {(q : ℤ)}).inertiaDeg' P, ?_, ?_⟩
  · exact Ideal.inertiaDeg'_pos (Ideal.span {(q : ℤ)}) P
  · exact Ideal.absNorm_eq_pow_inertiaDeg P (Nat.prime_iff_prime_int.mp hq)

set_option maxHeartbeats 1600000 in
private lemma quadratic_factorization (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (h2 : Module.finrank ℚ F = 2) :
    ∃ z : ℂ, IsDedekindValueAtMinusOne F z := by
  obtain ⟨d, α, hd, hsf, hα2, hrep⟩ := exists_quadratic_gen F h2
  obtain ⟨N, hN, χ, hχ_ne1, hχ_prime⟩ := quadChar_exists d hd hsf
  obtain ⟨ω, c, b, hω_sq, hω_span, hω_lin, hc1, hc0⟩ :=
    quadratic_ring_of_integers F hd hsf hα2 hrep
  haveI : NeZero N := hN
  -- Z(s) = ζ(s) · L(s, χ) is holomorphic on ℂ \ {1}
  refine ⟨riemannZeta (-1) * DirichletCharacter.LFunction χ (-1),
    fun s => riemannZeta s * DirichletCharacter.LFunction χ s, ?_, ?_, rfl⟩
  · intro s hs
    exact ((differentiableAt_riemannZeta (by simpa using hs)).mul
      (DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ_ne1))).differentiableWithinAt
  · intro s hs
    -- Show every prime-power coefficient of normCount F agrees with (1 * χ)(p^k),
    -- hence normCount F = 1 * χ as arithmetic functions, hence LSeries equality.
    have hcoeff : ∀ n : ℕ, n ≠ 0 →
        (normCount F n : ℂ) = ∑ m ∈ n.divisors, χ (m : ZMod N) := by
      -- Both sides are multiplicative in n; check on prime powers p^k via 𝓞 F ≅ ℤ[ω].
      have hmul_lhs : (normCount F).IsMultiplicative := by
        refine ⟨?_, ?_⟩
        · simp [normCount, Nat.card_eq_one_iff_exists]
        · intro m n hcop
          by_cases hm : m = 0
          · simp [hm, normCount]
          by_cases hn : n = 0
          · simp [hn, normCount]
          simp only [normCount, ArithmeticFunction.coe_mk, hm, hn, mul_eq_zero, or_self, if_false]
          let e : {I : Ideal (𝓞 F) // absNorm I = m} × {J : Ideal (𝓞 F) // absNorm J = n} ≃
              {K : Ideal (𝓞 F) // absNorm K = m * n} :=
            { toFun := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ =>
                ⟨I * J, by rw [map_mul, hI, hJ]⟩
              invFun := fun ⟨K, hK⟩ =>
                let fac := UniqueFactorizationMonoid.normalizedFactors K
                let fm := fac.filter fun P => Nat.Coprime (absNorm P) n
                let fn := fac.filter fun P => ¬ Nat.Coprime (absNorm P) n
                ⟨⟨fm.prod, by
                  have hprod_eq : fm.prod * fn.prod = K := by
                    rw [← Multiset.prod_add, Multiset.filter_add_not]
                    exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors
                      (by intro h0; simp [h0] at hK; exact mul_ne_zero hm hn (by rcases hK with h | h <;> simp [h] at hm hn)))
                  have hnorm_prod : absNorm fm.prod * absNorm fn.prod = m * n := by
                    rw [← map_mul, hprod_eq, hK]
                  have hcop_ms : ∀ (s : Multiset (Ideal (𝓞 F))) (k : ℕ),
                      (∀ P ∈ s, Nat.Coprime (absNorm P) k) → Nat.Coprime (absNorm s.prod) k := by
                    intro s k hs
                    induction s using Multiset.induction_on with
                    | empty => simp
                    | cons P t ih =>
                      rw [Multiset.prod_cons, map_mul]
                      exact (hs P (Multiset.mem_cons_self P t)).mul_left
                        (ih fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
                  have hdvd_m : absNorm fm.prod ∣ m := by
                    have hcm : Nat.Coprime (absNorm fm.prod) n :=
                      hcop_ms fm n fun P hP => (Multiset.mem_filter.mp hP).2
                    exact hcm.dvd_of_dvd_mul_right ⟨absNorm fn.prod, hnorm_prod.symm⟩
                  have hdvd_n : absNorm fn.prod ∣ n := by
                    have hcn : Nat.Coprime (absNorm fn.prod) m :=
                      hcop_ms fn m fun P hP => by
                        have hPfac : P ∈ fac := (Multiset.mem_filter.mp hP).1
                        have hnot : ¬ Nat.Coprime (absNorm P) n := (Multiset.mem_filter.mp hP).2
                        have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPfac
                        have hPnorm_dvd : absNorm P ∣ m * n := by
                          rw [← hK, show K = fac.prod from (associated_iff_eq.mp
                            (UniqueFactorizationMonoid.prod_normalizedFactors (by
                              intro h0; simp [h0] at hK; exact mul_ne_zero hm hn (by rcases hK with h | h <;> simp [h] at hm hn)))).symm,
                            map_multiset_prod]
                          exact Multiset.dvd_prod (Multiset.mem_map_of_mem absNorm hPfac)
                        obtain ⟨q, hq, k, hk_pos, hPeq⟩ :=
                          exists_prime_pow_eq_absNorm hPprime
                        have hqdvd_n : q ∣ n := by
                          rw [hPeq] at hnot
                          by_contra hqn
                          exact hnot ((hq.coprime_iff_not_dvd.mpr hqn).pow_left k)
                        have hq_ndvd_m : ¬ (q ∣ m) := fun hqm =>
                          hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm hqdvd_n)
                        rw [hPeq]
                        exact (hq.coprime_iff_not_dvd.mpr hq_ndvd_m).pow_left k
                    exact hcn.dvd_of_dvd_mul_left ⟨absNorm fm.prod, by linarith [hnorm_prod]⟩
                  exact Nat.dvd_antisymm hdvd_m (by
                    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd_n
                    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd_m
                    have hpos_n : 0 < absNorm fn.prod := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hnorm_prod; exact mul_ne_zero hm hn hnorm_prod.symm
                    have := Nat.eq_of_mul_eq_mul_right hpos_n (by nlinarith : absNorm fm.prod * absNorm fn.prod = m * absNorm fn.prod)
                    exact this.symm.dvd)⟩,
                 ⟨fn.prod, by
                  have hprod_eq : fm.prod * fn.prod = K := by
                    rw [← Multiset.prod_add, Multiset.filter_add_not]
                    exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors
                      (by intro h0; simp [h0] at hK; exact mul_ne_zero hm hn (by rcases hK with h | h <;> simp [h] at hm hn)))
                  have hnorm_prod : absNorm fm.prod * absNorm fn.prod = m * n := by
                    rw [← map_mul, hprod_eq, hK]
                  have hcop_ms : ∀ (s : Multiset (Ideal (𝓞 F))) (k : ℕ),
                      (∀ P ∈ s, Nat.Coprime (absNorm P) k) → Nat.Coprime (absNorm s.prod) k := by
                    intro s k hs
                    induction s using Multiset.induction_on with
                    | empty => simp
                    | cons P t ih =>
                      rw [Multiset.prod_cons, map_mul]
                      exact (hs P (Multiset.mem_cons_self P t)).mul_left
                        (ih fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
                  have hdvd_m : absNorm fm.prod ∣ m :=
                    (hcop_ms fm n fun P hP => (Multiset.mem_filter.mp hP).2).dvd_of_dvd_mul_right
                      ⟨absNorm fn.prod, hnorm_prod.symm⟩
                  have hdvd_n : absNorm fn.prod ∣ n := by
                    have hcn : Nat.Coprime (absNorm fn.prod) m := hcop_ms fn m fun P hP => by
                      have hPfac : P ∈ fac := (Multiset.mem_filter.mp hP).1
                      have hnot : ¬ Nat.Coprime (absNorm P) n := (Multiset.mem_filter.mp hP).2
                      have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPfac
                      obtain ⟨q, hq, k, _, hPeq⟩ :=
                        exists_prime_pow_eq_absNorm hPprime
                      have hqdvd_n : q ∣ n := by
                        rw [hPeq] at hnot; by_contra hqn
                        exact hnot ((hq.coprime_iff_not_dvd.mpr hqn).pow_left k)
                      have hq_ndvd_m : ¬ (q ∣ m) := fun hqm =>
                        hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqm hqdvd_n)
                      rw [hPeq]; exact (hq.coprime_iff_not_dvd.mpr hq_ndvd_m).pow_left k
                    exact hcn.dvd_of_dvd_mul_left ⟨absNorm fm.prod, by linarith [hnorm_prod]⟩
                  have hpos_m : 0 < absNorm fm.prod := Nat.pos_of_ne_zero fun h0 => by
                    rw [h0, zero_mul] at hnorm_prod; exact mul_ne_zero hm hn hnorm_prod.symm
                  have hle_m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd_m
                  have hle_n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd_n
                  nlinarith⟩⟩
              left_inv := fun ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ => by
                have hIne : I ≠ ⊥ := by intro h0; simp [h0] at hI; exact hm hI.symm
                have hJne : J ≠ ⊥ := by intro h0; simp [h0] at hJ; exact hn hJ.symm
                have hfac : UniqueFactorizationMonoid.normalizedFactors (I * J) =
                    UniqueFactorizationMonoid.normalizedFactors I +
                    UniqueFactorizationMonoid.normalizedFactors J :=
                  UniqueFactorizationMonoid.normalizedFactors_mul hIne hJne
                have hfm : (UniqueFactorizationMonoid.normalizedFactors I).filter
                    (fun P => Nat.Coprime (absNorm P) n) =
                    UniqueFactorizationMonoid.normalizedFactors I :=
                  Multiset.filter_eq_self.mpr fun P hP => by
                    have hPdvd : absNorm P ∣ m := by
                      rw [← hI, show I = (UniqueFactorizationMonoid.normalizedFactors I).prod from
                        (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne)).symm,
                        map_multiset_prod]
                      exact Multiset.dvd_prod (Multiset.mem_map_of_mem absNorm hP)
                    exact hcop.coprime_dvd_left hPdvd
                have hfn : (UniqueFactorizationMonoid.normalizedFactors J).filter
                    (fun P => Nat.Coprime (absNorm P) n) = 0 :=
                  Multiset.filter_eq_nil.mpr fun P hP => by
                    have hPdvd : absNorm P ∣ n := by
                      rw [← hJ, show J = (UniqueFactorizationMonoid.normalizedFactors J).prod from
                        (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJne)).symm,
                        map_multiset_prod]
                      exact Multiset.dvd_prod (Multiset.mem_map_of_mem absNorm hP)
                    intro hc
                    have h1' : absNorm P = 1 :=
                      Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hPdvd)
                    have htop : P = ⊤ := Ideal.absNorm_eq_one_iff.mp h1'
                    exact (UniqueFactorizationMonoid.prime_of_normalized_factor P hP).not_unit
                      (htop ▸ (Ideal.one_eq_top (R := 𝓞 F)).symm ▸ (isUnit_one : IsUnit (1 : Ideal (𝓞 F))))
                apply Prod.ext
                · apply Subtype.ext
                  dsimp only
                  rw [hfac, Multiset.filter_add, hfm, hfn, add_zero]
                  exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne)
                · apply Subtype.ext
                  dsimp only
                  have hnotI : (UniqueFactorizationMonoid.normalizedFactors I).filter
                      (fun P => ¬ Nat.Coprime (absNorm P) n) = 0 := by
                    have htot := Multiset.filter_add_not (fun P => Nat.Coprime (absNorm P) n)
                      (UniqueFactorizationMonoid.normalizedFactors I)
                    rw [hfm] at htot
                    simpa using htot
                  have hnotJ : (UniqueFactorizationMonoid.normalizedFactors J).filter
                      (fun P => ¬ Nat.Coprime (absNorm P) n) = UniqueFactorizationMonoid.normalizedFactors J := by
                    have htot := Multiset.filter_add_not (fun P => Nat.Coprime (absNorm P) n)
                      (UniqueFactorizationMonoid.normalizedFactors J)
                    rw [hfn, zero_add] at htot; exact htot
                  rw [hfac, Multiset.filter_add, hnotI, hnotJ, zero_add]
                  exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJne)
              right_inv := fun ⟨K, hK⟩ => by
                apply Subtype.ext
                dsimp only
                rw [← Multiset.prod_add, Multiset.filter_add_not]
                exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors
                  (by intro h0; simp [h0] at hK; exact mul_ne_zero hm hn (by rcases hK with h | h <;> simp [h] at hm hn))) }
          rw [← Nat.card_prod]
          exact Nat.card_congr e.symm
      -- Prime-power case: compute normCount F (p ^ k) directly from the 3 splitting types
      have hpp : ∀ (p k : ℕ), p.Prime →
          (normCount F (p ^ k) : ℂ) = ∑ j ∈ Finset.range (k + 1), (χ (p : ZMod N)) ^ j := by
        intro p k hp
        haveI : NeZero p := ⟨hp.ne_zero⟩
        have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
        simp only [normCount, ArithmeticFunction.coe_mk, hpk_ne, if_false]
        have ideal_eq_of_le_of_absNorm_eq : ∀ {I J : Ideal (𝓞 F)},
            I ≤ J → absNorm I = absNorm J → absNorm I ≠ 0 → I = J := by
          intro I J hle heq hne
          obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
          have hKn : absNorm K = 1 := by
            have hmul := congrArg absNorm hK
            rw [map_mul, ← heq] at hmul
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (by simpa using hmul.symm)
          rw [hK, Ideal.absNorm_eq_one_iff.mp hKn, Ideal.mul_top]
        -- Helper: maximal ideal 𝔭 = span {p, ω - r} for a root r of X^2 - cX - b mod p
        have hroot_ideal : ∀ r : ℤ, (p : ℤ) ∣ r ^ 2 - c * r - b →
            let P : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F), ω - (r : 𝓞 F)}
            P.IsMaximal ∧ absNorm P = p := by
          intro r hr P
          let φ : 𝓞 F →+* ZMod p :=
            { toFun := fun x =>
                let m := (hω_span x).choose
                let n := (hω_span x).choose_spec.choose
                ((m + n * r : ℤ) : ZMod p)
              map_one' := by
                set m1 := (hω_span 1).choose
                set n1 := (hω_span 1).choose_spec.choose
                have h : (1 : 𝓞 F) = (m1 : 𝓞 F) + (n1 : 𝓞 F) * ω := (hω_span 1).choose_spec.choose_spec
                have hzero : ((m1 - 1 : ℤ) : 𝓞 F) + (n1 : 𝓞 F) * ω = 0 := by
                  push_cast; linear_combination h.symm
                have ⟨hm, hn⟩ := hω_lin (m1 - 1) n1 hzero
                have hm1 : m1 = 1 := by omega
                change ((m1 + n1 * r : ℤ) : ZMod p) = 1
                simp [hm1, hn]
              map_mul' := fun x y => by
                set mx := (hω_span x).choose; set nx := (hω_span x).choose_spec.choose
                set my := (hω_span y).choose; set ny := (hω_span y).choose_spec.choose
                have hx := (hω_span x).choose_spec.choose_spec
                have hy := (hω_span y).choose_spec.choose_spec
                set mxy := (hω_span (x * y)).choose; set nxy := (hω_span (x * y)).choose_spec.choose
                have hxy := (hω_span (x * y)).choose_spec.choose_spec
                have hprod : x * y = ((mx * my + nx * ny * b : ℤ) : 𝓞 F) +
                    ((mx * ny + nx * my + nx * ny * c : ℤ) : 𝓞 F) * ω := by
                  rw [hx, hy]; push_cast; linear_combination (nx : 𝓞 F) * (ny : 𝓞 F) * hω_sq
                have hzero : ((mxy - (mx * my + nx * ny * b) : ℤ) : 𝓞 F) +
                    ((nxy - (mx * ny + nx * my + nx * ny * c) : ℤ) : 𝓞 F) * ω = 0 := by
                  have h1 := hxy.symm.trans hprod
                  push_cast at h1 ⊢
                  linear_combination h1
                have ⟨hm0, hn0⟩ := hω_lin (mxy - (mx * my + nx * ny * b)) (nxy - (mx * ny + nx * my + nx * ny * c)) hzero
                have hm : mxy = mx * my + nx * ny * b := by omega
                have hn : nxy = mx * ny + nx * my + nx * ny * c := by omega
                obtain ⟨t, ht⟩ := hr
                have hmod : (r ^ 2 : ZMod p) = (c : ZMod p) * r + b := by
                  have : ((r ^ 2 - c * r - b : ℤ) : ZMod p) = 0 := by
                    rw [ht, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
                  push_cast at this; linear_combination this
                change ((mxy + nxy * r : ℤ) : ZMod p) = ((mx + nx * r : ℤ) : ZMod p) * ((my + ny * r : ℤ) : ZMod p)
                rw [hm, hn]; push_cast; linear_combination (nx : ZMod p) * (ny : ZMod p) * hmod.symm
              map_zero' := by
                set m0 := (hω_span 0).choose
                set n0 := (hω_span 0).choose_spec.choose
                have h : (0 : 𝓞 F) = (m0 : 𝓞 F) + (n0 : 𝓞 F) * ω := (hω_span 0).choose_spec.choose_spec
                have ⟨hm, hn⟩ := hω_lin m0 n0 h.symm
                change ((m0 + n0 * r : ℤ) : ZMod p) = 0
                simp [hm, hn]
              map_add' := fun x y => by
                set mx := (hω_span x).choose; set nx := (hω_span x).choose_spec.choose
                set my := (hω_span y).choose; set ny := (hω_span y).choose_spec.choose
                have hx := (hω_span x).choose_spec.choose_spec
                have hy := (hω_span y).choose_spec.choose_spec
                set mxy := (hω_span (x + y)).choose; set nxy := (hω_span (x + y)).choose_spec.choose
                have hxy := (hω_span (x + y)).choose_spec.choose_spec
                have hsum : x + y = ((mx + my : ℤ) : 𝓞 F) + ((nx + ny : ℤ) : 𝓞 F) * ω := by
                  rw [hx, hy]; push_cast; ring
                have hzero : ((mxy - (mx + my) : ℤ) : 𝓞 F) + ((nxy - (nx + ny) : ℤ) : 𝓞 F) * ω = 0 := by
                  have h1 := hxy.symm.trans hsum
                  push_cast at h1 ⊢
                  linear_combination h1
                have ⟨hm0, hn0⟩ := hω_lin (mxy - (mx + my)) (nxy - (nx + ny)) hzero
                have hm : mxy = mx + my := by omega
                have hn : nxy = nx + ny := by omega
                change ((mxy + nxy * r : ℤ) : ZMod p) = ((mx + nx * r : ℤ) : ZMod p) + ((my + ny * r : ℤ) : ZMod p)
                rw [hm, hn]; push_cast; ring }
          have hφ_surj : Function.Surjective φ := fun z =>
            ⟨(z.val : 𝓞 F), by
              set mz := (hω_span (z.val : 𝓞 F)).choose
              set nz := (hω_span (z.val : 𝓞 F)).choose_spec.choose
              have h : (z.val : 𝓞 F) = (mz : 𝓞 F) + (nz : 𝓞 F) * ω := (hω_span (z.val : 𝓞 F)).choose_spec.choose_spec
              have hzero : ((mz - (z.val : ℤ) : ℤ) : 𝓞 F) + (nz : 𝓞 F) * ω = 0 := by
                push_cast at h ⊢; linear_combination h.symm
              have ⟨hm0, hn0⟩ := hω_lin (mz - (z.val : ℤ)) nz hzero
              have hm : mz = (z.val : ℤ) := by omega
              change ((mz + nz * r : ℤ) : ZMod p) = z
              simp [hm, hn0]⟩
          have hker : RingHom.ker φ = P := by
            ext x; constructor
            · intro hx
              set m := (hω_span x).choose; set n := (hω_span x).choose_spec.choose
              have hxe := (hω_span x).choose_spec.choose_spec
              have hdvd : (p : ℤ) ∣ m + n * r := by
                exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hx
              obtain ⟨t, ht⟩ := hdvd
              rw [hxe, show x = x from rfl]
              have hrew : (m : 𝓞 F) + (n : 𝓞 F) * ω = (t : 𝓞 F) * (p : 𝓞 F) + (n : 𝓞 F) * (ω - (r : 𝓞 F)) := by
                have : (m : 𝓞 F) + (n : 𝓞 F) * (r : 𝓞 F) = (p : 𝓞 F) * (t : 𝓞 F) := by exact_mod_cast ht
                linear_combination this
              rw [hrew]
              exact Ideal.add_mem P
                (Ideal.mul_mem_left P _ (Ideal.subset_span (by simp)))
                (Ideal.mul_mem_left P _ (Ideal.subset_span (by simp)))
            · intro hx
              refine Ideal.span_le.mpr ?_ hx
              rintro y (rfl | rfl)
              · change φ (p : 𝓞 F) = 0
                set mp := (hω_span (p : 𝓞 F)).choose
                set np := (hω_span (p : 𝓞 F)).choose_spec.choose
                have h : (p : 𝓞 F) = (mp : 𝓞 F) + (np : 𝓞 F) * ω := (hω_span (p : 𝓞 F)).choose_spec.choose_spec
                have hzero : ((mp - (p : ℤ) : ℤ) : 𝓞 F) + (np : 𝓞 F) * ω = 0 := by
                  push_cast at h ⊢; linear_combination h.symm
                have ⟨hm0, hn0⟩ := hω_lin (mp - (p : ℤ)) np hzero
                have hm : mp = (p : ℤ) := by omega
                change ((mp + np * r : ℤ) : ZMod p) = 0
                simp [hm, hn0]
              · change φ (ω - (r : 𝓞 F)) = 0
                set mr := (hω_span (ω - (r : 𝓞 F))).choose
                set nr := (hω_span (ω - (r : 𝓞 F))).choose_spec.choose
                have h : ω - (r : 𝓞 F) = (mr : 𝓞 F) + (nr : 𝓞 F) * ω := (hω_span (ω - (r : 𝓞 F))).choose_spec.choose_spec
                have hzero : ((mr + r : ℤ) : 𝓞 F) + ((nr - 1 : ℤ) : 𝓞 F) * ω = 0 := by
                  push_cast at h ⊢; linear_combination h.symm
                have ⟨hm0, hn0⟩ := hω_lin (mr + r) (nr - 1) hzero
                have hm : mr = -r := by omega
                have hn : nr = 1 := by omega
                change ((mr + nr * r : ℤ) : ZMod p) = 0
                simp [hm, hn]
          haveI : Fact p.Prime := ⟨hp⟩
          have hmax : P.IsMaximal := by
            rw [← hker]; exact RingHom.ker_isMaximal_of_surjective φ hφ_surj
          have hnorm : absNorm P = p := by
            rw [absNorm_eq_card_quot, ← hker]
            have heq := RingHom.quotientKerEquivOfSurjective hφ_surj
            rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
          exact ⟨hmax, hnorm⟩
        -- Helper: exact norm of span {p} is p ^ 2
        have hnorm_p : absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ 2 := by
          rw [absNorm_eq_card_quot]
          let g : (ZMod p × ZMod p) → 𝓞 F ⧸ Ideal.span {(p : 𝓞 F)} :=
            fun q => Ideal.Quotient.mk _ ((q.1.val : 𝓞 F) + (q.2.val : 𝓞 F) * ω)
          have hbij : Function.Bijective g := by
            constructor
            · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ hEq
              have hmem : ((a1.val : 𝓞 F) + (b1.val : 𝓞 F) * ω) -
                  ((a2.val : 𝓞 F) + (b2.val : 𝓞 F) * ω) ∈ Ideal.span {(p : 𝓞 F)} :=
                Ideal.Quotient.eq.mp hEq
              obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
              obtain ⟨my, ny, hy_eq⟩ := hω_span y
              have hlin := hω_lin ((a1.val : ℤ) - a2.val - p * my) ((b1.val : ℤ) - b2.val - p * ny)
                (by rw [hy_eq] at hy; push_cast; linear_combination hy)
              have ha : a1 = a2 := by
                have hd : (p : ℤ) ∣ (a1.val : ℤ) - a2.val := ⟨my, by linarith [hlin.1]⟩
                have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
                push_cast at h0; have h0' := sub_eq_zero.mp h0
                simpa [ZMod.natCast_zmod_val] using h0'
              have hb : b1 = b2 := by
                have hd : (p : ℤ) ∣ (b1.val : ℤ) - b2.val := ⟨ny, by linarith [hlin.2]⟩
                have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
                push_cast at h0; have h0' := sub_eq_zero.mp h0
                simpa [ZMod.natCast_zmod_val] using h0'
              exact Prod.ext ha hb
            · intro q
              obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
              obtain ⟨m, n, hx⟩ := hω_span x
              refine ⟨((m : ZMod p), (n : ZMod p)), Ideal.Quotient.eq.mpr ?_⟩
              have h1 : (p : ℤ) ∣ ((m : ZMod p).val : ℤ) - m := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [ZMod.natCast_zmod_val]
              have h2 : (p : ℤ) ∣ ((n : ZMod p).val : ℤ) - n := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [ZMod.natCast_zmod_val]
              obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
              rw [hx]
              exact Ideal.mem_span_singleton.mpr ⟨(t1 : 𝓞 F) + (t2 : 𝓞 F) * ω, by
                have h1' : (((m : ZMod p).val : ℤ) : 𝓞 F) - (m : 𝓞 F) = (p : 𝓞 F) * (t1 : 𝓞 F) := by exact_mod_cast ht1
                have h2' : (((n : ZMod p).val : ℤ) : 𝓞 F) - (n : 𝓞 F) = (p : 𝓞 F) * (t2 : 𝓞 F) := by exact_mod_cast ht2
                push_cast at h1' h2' ⊢; linear_combination h1' + h2' * ω⟩
          rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_prod,
            Nat.card_eq_fintype_card, ZMod.card, pow_two]
        -- Helper: split case (2 distinct roots mod p) ⇒ card = k + 1
        have hsplit : ∀ r1 r2 : ℤ, (p : ℤ) ∣ r1 ^ 2 - c * r1 - b →
            (p : ℤ) ∣ r2 ^ 2 - c * r2 - b → ¬ ((p : ℤ) ∣ r1 - r2) →
            Nat.card {I : Ideal (𝓞 F) // absNorm I = p ^ k} = k + 1 := by
          intro r1 r2 hr1 hr2 hdiff
          set P1 : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F), ω - (r1 : 𝓞 F)}
          set P2 : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F), ω - (r2 : 𝓞 F)}
          have ⟨hP1m, hP1n⟩ := hroot_ideal r1 hr1
          have ⟨hP2m, hP2n⟩ := hroot_ideal r2 hr2
          have hP12_ne : P1 ≠ P2 := fun hEq => by
            have h1' : ω - (r1 : 𝓞 F) ∈ P1 := Ideal.subset_span (by simp)
            have h2' : ω - (r2 : 𝓞 F) ∈ P1 := hEq ▸ Ideal.subset_span (by simp)
            have hsub : ((r2 - r1 : ℤ) : 𝓞 F) ∈ P1 := by
              have := Ideal.sub_mem P1 h1' h2'; push_cast; convert this using 1; ring
            have hdvd : (p : ℤ) ∣ r2 - r1 := by
              haveI : Fact p.Prime := ⟨hp⟩
              have hP1_cop : IsCoprime ((r2 - r1 : ℤ) : 𝓞 F) (p : 𝓞 F) → False := fun hcop =>
                hP1m.ne_top (by
                  obtain ⟨u, v, huv⟩ := hcop
                  exact Ideal.eq_top_of_isUnit_mem P1
                    (huv ▸ Ideal.add_mem P1 (Ideal.mul_mem_left P1 u hsub)
                      (Ideal.mul_mem_left P1 v (Ideal.subset_span (by simp)))) isUnit_one)
              by_contra hnd
              have hnd' : ¬ (p : ℤ) ∣ r2 - r1 := hnd
              have hcopZ : IsCoprime (r2 - r1 : ℤ) (p : ℤ) := by
                rw [Int.isCoprime_iff_gcd_eq_one]
                have hpg : Int.gcd (r2 - r1) p ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (r2 - r1) (p : ℤ))
                have hnat := hp.eq_one_or_self_of_dvd (Int.gcd (r2 - r1) p) hpg
                rcases hnat with h | h
                · exact h
                · exact absurd (by
                    have := Int.gcd_dvd_left (r2 - r1) p
                    rwa [h] at this) hnd'
              obtain ⟨u, v, huv⟩ := hcopZ
              exact hP1_cop ⟨(u : 𝓞 F), (v : 𝓞 F), by exact_mod_cast huv⟩
            exact hdiff (by obtain ⟨t, ht⟩ := hdvd; exact ⟨-t, by linarith⟩)
          have hmul_eq : P1 * P2 = Ideal.span {(p : 𝓞 F)} := by
            have hle : P1 * P2 ≤ Ideal.span {(p : 𝓞 F)} := by
              rw [Ideal.span_mul_span]
              refine Ideal.span_le.mpr ?_
              rintro _ ⟨x, hx, y, hy, rfl⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact Ideal.mem_span_singleton.mpr ⟨(p : 𝓞 F), rfl⟩
              · exact Ideal.mem_span_singleton.mpr ⟨ω - (r2 : 𝓞 F), rfl⟩
              · exact Ideal.mem_span_singleton.mpr ⟨ω - (r1 : 𝓞 F), by ring⟩
              · -- (ω - r1)(ω - r2) = (c - r1 - r2)*ω + (b + r1*r2), both divisible by p!
                have hsum_dvd : (p : ℤ) ∣ r1 + r2 - c := by
                  have hsub : (p : ℤ) ∣ (r1 - r2) * (r1 + r2 - c) := by
                    have h1' := hr1; have h2' := hr2
                    have : (r1 - r2) * (r1 + r2 - c) = (r1 ^ 2 - c * r1 - b) - (r2 ^ 2 - c * r2 - b) := by ring
                    rw [this]; exact dvd_sub h1' h2'
                  haveI : Fact p.Prime := ⟨hp⟩
                  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
                  exact (hpZ.dvd_or_dvd hsub).resolve_left hdiff
                obtain ⟨t1, ht1⟩ := hsum_dvd
                have hprod_dvd : (p : ℤ) ∣ b + r1 * r2 := by
                  obtain ⟨s, hs⟩ := hr1
                  exact ⟨-s + r1 * t1, by linear_combination -hs + r1 * ht1⟩
                obtain ⟨t2, ht2⟩ := hprod_dvd
                exact Ideal.mem_span_singleton.mpr ⟨(-t1 : 𝓞 F) * ω + (t2 : 𝓞 F), by
                  have h1' : (c : 𝓞 F) - (r1 : 𝓞 F) - (r2 : 𝓞 F) = (p : 𝓞 F) * (-t1 : 𝓞 F) := by
                    exact_mod_cast (by linarith : c - r1 - r2 = (p : ℤ) * (-t1))
                  have h2' : (b : 𝓞 F) + (r1 : 𝓞 F) * (r2 : 𝓞 F) = (p : 𝓞 F) * (t2 : 𝓞 F) := by
                    exact_mod_cast ht2
                  linear_combination hω_sq + h1' * ω + h2'⟩
            have hge_norm : absNorm (P1 * P2) = p ^ 2 := by rw [map_mul, hP1n, hP2n, pow_two]
            exact ideal_eq_of_le_of_absNorm_eq hle (by rw [hge_norm, hnorm_p])
              (by rw [hge_norm]; exact pow_ne_zero 2 hp.ne_zero)
          -- Every prime ideal of norm p divides span {p} = P1 * P2, so equals P1 or P2!
          have hprimes : ∀ Q : Ideal (𝓞 F), Prime Q → absNorm Q = p → Q = P1 ∨ Q = P2 := by
            intro Q hQp hQn
            have hp_in_Q : (p : 𝓞 F) ∈ Q := by
              have hcard := absNorm_eq_card_quot Q
              rw [hQn] at hcard
              have : (p : 𝓞 F ⧸ Q) = 0 := by
                have := addOrderOf_dvd_natCard (1 : 𝓞 F ⧸ Q)
                rw [← hcard] at this
                have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp this
                simpa [nsmul_eq_mul] using h
              exact Ideal.Quotient.eq_zero_iff_mem.mp this
            have hQ_dvd : Q ∣ P1 * P2 :=
              hmul_eq ▸ Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hp_in_Q)
            rcases hQp.dvd_or_dvd hQ_dvd with h1 | h2
            · left; exact (ideal_eq_of_le_of_absNorm_eq (Ideal.dvd_iff_le.mp h1) (by rw [hP1n, hQn]) (by rw [hP1n]; exact hp.ne_zero)).symm
            · right; exact (ideal_eq_of_le_of_absNorm_eq (Ideal.dvd_iff_le.mp h2) (by rw [hP2n, hQn]) (by rw [hP2n]; exact hp.ne_zero)).symm
          -- Bijection Fin (k + 1) ≃ {I // absNorm I = p ^ k} via i ↦ P1^i * P2^(k-i)
          let e : Fin (k + 1) ≃ {I : Ideal (𝓞 F) // absNorm I = p ^ k} :=
            { toFun := fun i => ⟨P1 ^ i.val * P2 ^ (k - i.val), by
                rw [map_mul, map_pow, map_pow, hP1n, hP2n, ← pow_add,
                  Nat.add_sub_cancel' (by omega)]⟩
              invFun := fun ⟨I, hI⟩ =>
                let fac := UniqueFactorizationMonoid.normalizedFactors I
                ⟨(fac.filter (· = P1)).card, by
                  have hIne : I ≠ ⊥ := by intro h0; simp [h0] at hI; exact hpk_ne hI.symm
                  have hcard_le : (fac.filter (· = P1)).card ≤ k := by
                    have hsum : (fac.map absNorm).prod = p ^ k := by
                      rw [← map_multiset_prod, associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne), hI]
                    have h1' : (fac.filter (· = P1)).map absNorm = Multiset.replicate (fac.filter (· = P1)).card p := by
                      refine Multiset.eq_replicate.mpr ⟨by simp, fun x hx => ?_⟩
                      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
                      rw [(Multiset.mem_filter.mp hQ).2, hP1n]
                    have h2' : ((fac.filter (· = P1)).map absNorm).prod ∣ (fac.map absNorm).prod :=
                      Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.filter_le (· = P1) fac))
                    have hpow_dvd : p ^ (fac.filter (· = P1)).card ∣ p ^ k := by
                      rw [h1', Multiset.prod_replicate, hsum] at h2'
                      exact h2'
                    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpow_dvd
                  omega⟩
              left_inv := fun i => by
                apply Fin.ext
                dsimp only
                have hP1ne : P1 ≠ ⊥ := by
                  intro h0; have h := hP1n; change absNorm P1 = p at h
                  rw [h0, Ideal.absNorm_bot] at h; exact hp.ne_zero h.symm
                have hP2ne : P2 ≠ ⊥ := by
                  intro h0; have h := hP2n; change absNorm P2 = p at h
                  rw [h0, Ideal.absNorm_bot] at h; exact hp.ne_zero h.symm
                have hP1p : Prime P1 := (Ideal.prime_iff_isPrime hP1ne).mpr hP1m.isPrime
                have hP2p : Prime P2 := (Ideal.prime_iff_isPrime hP2ne).mpr hP2m.isPrime
                have hnormP1 : normalize P1 = P1 := associated_iff_eq.mp (normalize_associated P1)
                have hnormP2 : normalize P2 = P2 := associated_iff_eq.mp (normalize_associated P2)
                have hfilter_nsmul : ∀ (n : ℕ) (Q : Ideal (𝓞 F)),
                    ((n • ({Q} : Multiset (Ideal (𝓞 F)))).filter (· = P1)).card =
                      if Q = P1 then n else 0 := by
                  intro n Q
                  induction n with
                  | zero => simp
                  | succ m ih =>
                    rw [succ_nsmul, Multiset.filter_add, Multiset.card_add, ih, Multiset.filter_singleton]
                    split_ifs <;> simp
                rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hP1ne) (pow_ne_zero _ hP2ne),
                  UniqueFactorizationMonoid.normalizedFactors_pow, UniqueFactorizationMonoid.normalizedFactors_pow,
                  UniqueFactorizationMonoid.normalizedFactors_irreducible hP1p.irreducible,
                  UniqueFactorizationMonoid.normalizedFactors_irreducible hP2p.irreducible,
                  hnormP1, hnormP2, Multiset.filter_add, Multiset.card_add,
                  hfilter_nsmul, hfilter_nsmul]
                simp [hP12_ne.symm]
              right_inv := fun ⟨I, hI⟩ => by
                apply Subtype.ext; dsimp only
                have hIne : I ≠ ⊥ := by intro h0; simp [h0] at hI; exact hpk_ne hI.symm
                set fac := UniqueFactorizationMonoid.normalizedFactors I
                have hall : ∀ Q ∈ fac, Q = P1 ∨ Q = P2 := by
                  intro Q hQ
                  have hQp := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
                  have hQne : Q ≠ ⊥ := hQp.ne_zero
                  have hQm : Q.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.prime_iff_isPrime hQne |>.mp hQp) hQne
                  have hQdvd : absNorm Q ∣ p ^ k := by
                    rw [← hI, ← associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne), map_multiset_prod]
                    exact Multiset.dvd_prod (Multiset.mem_map_of_mem absNorm hQ)
                  obtain ⟨j, _, hQj⟩ := (Nat.dvd_prime_pow hp).mp hQdvd
                  haveI : Q.IsPrime := (Ideal.prime_iff_isPrime hQne).mp hQp
                  have hp_in_Q : (p : 𝓞 F) ∈ Q := by
                    have hcard := absNorm_eq_card_quot Q
                    rw [hQj] at hcard
                    have hpow0 : ((p : 𝓞 F ⧸ Q)) ^ j = 0 := by
                      have hd := addOrderOf_dvd_natCard (1 : 𝓞 F ⧸ Q)
                      rw [← hcard] at hd
                      have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
                      simpa [nsmul_eq_mul, Nat.cast_pow] using h
                    exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero hpow0)
                  have hdvd_prod : Q ∣ P1 * P2 :=
                    hmul_eq ▸ Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hp_in_Q)
                  rcases hQp.dvd_or_dvd hdvd_prod with h1 | h2
                  · left
                    have hle : P1 ≤ Q := Ideal.dvd_iff_le.mp h1
                    exact (hP1m.eq_of_le hQm.ne_top hle).symm
                  · right
                    have hle : P2 ≤ Q := Ideal.dvd_iff_le.mp h2
                    exact (hP2m.eq_of_le hQm.ne_top hle).symm
                have hsplit_fac : fac = fac.filter (· = P1) + fac.filter (· = P2) := by
                  conv_lhs => rw [← Multiset.filter_add_not (· = P1) fac]
                  congr 1; apply Multiset.filter_congr; intro Q hQ
                  constructor
                  · intro hne; exact (hall Q hQ).resolve_left hne
                  · intro h; rw [h]; exact hP12_ne.symm
                have hcard_sum : (fac.filter (· = P1)).card + (fac.filter (· = P2)).card = k := by
                  have hprod_eq : (fac.map absNorm).prod = p ^ k := by
                    rw [← map_multiset_prod, associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne), hI]
                  have h1' : (fac.map absNorm).prod = p ^ fac.card := by
                    have : fac.map absNorm = Multiset.replicate fac.card p := by
                      refine Multiset.eq_replicate.mpr ⟨by simp, fun x hx => ?_⟩
                      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
                      rcases hall Q hQ with h | h <;> rw [h]
                      · exact hP1n
                      · exact hP2n
                    rw [this, Multiset.prod_replicate]
                  rw [h1'] at hprod_eq
                  have := Nat.pow_right_injective hp.one_lt hprod_eq
                  conv_rhs => rw [← this, hsplit_fac, Multiset.card_add]
                have hf1 : fac.filter (· = P1) = Multiset.replicate (fac.filter (· = P1)).card P1 :=
                  Multiset.eq_replicate.mpr ⟨rfl, fun Q hQ => (Multiset.mem_filter.mp hQ).2⟩
                have hf2 : fac.filter (· = P2) = Multiset.replicate (fac.filter (· = P2)).card P2 :=
                  Multiset.eq_replicate.mpr ⟨rfl, fun Q hQ => (Multiset.mem_filter.mp hQ).2⟩
                rw [show k - (fac.filter (· = P1)).card = (fac.filter (· = P2)).card by omega,
                  ← Multiset.prod_replicate, ← Multiset.prod_replicate, ← hf1, ← hf2,
                  ← Multiset.prod_add, ← hsplit_fac]
                exact associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne) }
          exact (Nat.card_congr e.symm).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
        -- Helper: every prime ideal Q with absNorm Q ∣ p ^ k contains (p : 𝓞 F)
        have hprime_contains_p : ∀ Q : Ideal (𝓞 F), Prime Q → absNorm Q ∣ p ^ k → (p : 𝓞 F) ∈ Q := by
          intro Q hQp hQdvd
          have hQne : Q ≠ ⊥ := hQp.ne_zero
          haveI : Q.IsPrime := (Ideal.prime_iff_isPrime hQne).mp hQp
          obtain ⟨j, _, hQj⟩ := (Nat.dvd_prime_pow hp).mp hQdvd
          have hcard := absNorm_eq_card_quot Q
          rw [hQj] at hcard
          have hpow0 : ((p : 𝓞 F ⧸ Q)) ^ j = 0 := by
            have hd := addOrderOf_dvd_natCard (1 : 𝓞 F ⧸ Q)
            rw [← hcard] at hd
            have h := addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
            simpa [nsmul_eq_mul, Nat.cast_pow] using h
          exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero hpow0)
        -- Helper: ramified case (double root r mod p) ⇒ card = 1
        have hram : ∀ r : ℤ, (p : ℤ) ∣ r ^ 2 - c * r - b → (p : ℤ) ∣ 2 * r - c →
            Nat.card {I : Ideal (𝓞 F) // absNorm I = p ^ k} = 1 := by
          intro r hr hdouble
          set P : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F), ω - (r : 𝓞 F)}
          have ⟨hPm, hPn⟩ := hroot_ideal r hr
          have hPne : P ≠ ⊥ := by
            intro h0; have h := hPn; change absNorm P = p at h
            rw [h0, Ideal.absNorm_bot] at h; exact hp.ne_zero h.symm
          have hPp : Prime P := (Ideal.prime_iff_isPrime hPne).mpr hPm.isPrime
          have hsq : P * P = Ideal.span {(p : 𝓞 F)} := by
            have hle : P * P ≤ Ideal.span {(p : 𝓞 F)} := by
              rw [Ideal.span_mul_span]; refine Ideal.span_le.mpr ?_
              rintro _ ⟨x, hx, y, hy, rfl⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact Ideal.mem_span_singleton.mpr ⟨(p : 𝓞 F), rfl⟩
              · exact Ideal.mem_span_singleton.mpr ⟨ω - (r : 𝓞 F), rfl⟩
              · exact Ideal.mem_span_singleton.mpr ⟨ω - (r : 𝓞 F), by ring⟩
              · obtain ⟨t1, ht1⟩ := hdouble
                obtain ⟨s, hs⟩ := hr
                have ht2 : b + r * r = (p : ℤ) * (-s + r * t1) := by linear_combination -hs + r * ht1
                exact Ideal.mem_span_singleton.mpr ⟨(-t1 : 𝓞 F) * ω + ((-s + r * t1 : ℤ) : 𝓞 F), by
                  have h1' : (c : 𝓞 F) - 2 * (r : 𝓞 F) = (p : 𝓞 F) * (-t1 : 𝓞 F) := by
                    exact_mod_cast (by linarith : c - 2 * r = (p : ℤ) * (-t1))
                  have h2' : (b : 𝓞 F) + (r : 𝓞 F) * (r : 𝓞 F) = (p : 𝓞 F) * ((-s + r * t1 : ℤ) : 𝓞 F) := by
                    exact_mod_cast ht2
                  linear_combination hω_sq + h1' * ω + h2'⟩
            exact ideal_eq_of_le_of_absNorm_eq hle (by rw [map_mul, hPn, ← pow_two, hnorm_p])
              (by rw [map_mul, hPn]; exact mul_ne_zero hp.ne_zero hp.ne_zero)
          refine Nat.card_eq_one_iff_exists.mpr ⟨⟨P ^ k, by rw [map_pow, hPn]⟩, fun ⟨I, hI⟩ => ?_⟩
          apply Subtype.ext; dsimp only
          have hIne : I ≠ ⊥ := by intro h0; simp [h0] at hI; exact hpk_ne hI.symm
          set fac := UniqueFactorizationMonoid.normalizedFactors I
          have hall : ∀ Q ∈ fac, Q = P := fun Q hQ => by
            have hQp := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
            have hQne : Q ≠ ⊥ := hQp.ne_zero
            have hQm := Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hQne).mp hQp) hQne
            have hQdvd : absNorm Q ∣ p ^ k := by
              rw [← hI, ← associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne), map_multiset_prod]
              exact Multiset.dvd_prod (Multiset.mem_map_of_mem absNorm hQ)
            have hpQ := hprime_contains_p Q hQp hQdvd
            have hdvd : Q ∣ P * P := hsq ▸ Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hpQ)
            have hQP : Q ∣ P := (hQp.dvd_or_dvd hdvd).elim id id
            exact (hPm.eq_of_le hQm.ne_top (Ideal.dvd_iff_le.mp hQP)).symm
          have hrep_fac : fac = Multiset.replicate fac.card P := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
          have hcard_eq : fac.card = k := by
            have hprod : (fac.map absNorm).prod = p ^ k := by
              rw [← map_multiset_prod, associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne), hI]
            rw [hrep_fac, Multiset.map_replicate, Multiset.prod_replicate, hPn] at hprod
            exact Nat.pow_right_injective hp.one_lt hprod
          rw [← associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne)]
          change fac.prod = P ^ k
          rw [hrep_fac, hcard_eq, Multiset.prod_replicate]
        -- Helper: inert case (no root mod p) ⇒ card = if Even k then 1 else 0
        have hinert : (∀ r : ℤ, ¬ ((p : ℤ) ∣ r ^ 2 - c * r - b)) →
            Nat.card {I : Ideal (𝓞 F) // absNorm I = p ^ k} = if Even k then 1 else 0 := by
          intro hnoroot
          set P : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
          have hPm : P.IsMaximal := by
            refine Ideal.Quotient.maximal_ideal_iff_isField_quotient P |>.mpr ?_
            refine ⟨⟨0, 1, by
              intro hEq
              have h1 : (1 : 𝓞 F) ∈ P := by
                have := Ideal.Quotient.eq.mp hEq.symm; simpa using this
              have hnorm1 : absNorm P = 1 := Ideal.absNorm_eq_one_iff.mpr (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
              rw [hnorm_p] at hnorm1; have := hp.two_le; nlinarith⟩,
              mul_comm, fun {q} hq => ?_⟩
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
            obtain ⟨m, n, hx⟩ := hω_span x
            have hnot_both : ¬ ((p : ℤ) ∣ m ∧ (p : ℤ) ∣ n) := by
              rintro ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
              apply hq
              rw [Ideal.Quotient.eq_zero_iff_mem, hx]
              exact Ideal.mem_span_singleton.mpr ⟨(t1 : 𝓞 F) + (t2 : 𝓞 F) * ω, by
                have h1' : (m : 𝓞 F) = (p : 𝓞 F) * (t1 : 𝓞 F) := by exact_mod_cast ht1
                have h2' : (n : 𝓞 F) = (p : 𝓞 F) * (t2 : 𝓞 F) := by exact_mod_cast ht2
                rw [h1', h2']; ring⟩
            -- Norm of m + n ω = m² + c m n - b n² is coprime to p!
            have hN_ndvd : ¬ ((p : ℤ) ∣ m ^ 2 + c * m * n - b * n ^ 2) := by
              intro hNdvd
              haveI : Fact p.Prime := ⟨hp⟩
              by_cases hn_dvd : (p : ℤ) ∣ n
              · obtain ⟨tn, htn⟩ := hn_dvd
                have hm_dvd : (p : ℤ) ∣ m ^ 2 := by
                  obtain ⟨s, hs⟩ := hNdvd
                  exact ⟨s - c * m * tn + b * n * tn, by rw [htn] at hs ⊢; linarith⟩
                exact hnot_both ⟨(Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hm_dvd, ⟨tn, htn⟩⟩
              · have hn_ne0 : (n : ZMod p) ≠ 0 := by
                  intro h0; exact hn_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0)
                let rz : ZMod p := -(m : ZMod p) * (n : ZMod p)⁻¹
                apply hnoroot (rz.val : ℤ)
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                have hN0 : ((m : ZMod p) ^ 2 + c * m * n - b * n ^ 2) = 0 := by
                  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hNdvd
                  push_cast at this; exact this
                have hrz : (rz.val : ZMod p) = rz := ZMod.natCast_zmod_val rz
                push_cast [hrz]
                dsimp only [rz]
                field_simp [hn_ne0]
                linear_combination hN0
            haveI : Fact p.Prime := ⟨hp⟩
            set Nval : ℤ := m ^ 2 + c * m * n - b * n ^ 2
            have hcopZ : IsCoprime Nval (p : ℤ) := by
              rw [Int.isCoprime_iff_gcd_eq_one]
              have hpg : Int.gcd Nval p ∣ p := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right Nval (p : ℤ))
              rcases hp.eq_one_or_self_of_dvd (Int.gcd Nval p) hpg with h | h
              · exact h
              · exact absurd (by have := Int.gcd_dvd_left Nval p; rwa [h] at this) hN_ndvd
            obtain ⟨u, v, huv⟩ := hcopZ
            refine ⟨Ideal.Quotient.mk P ((u : 𝓞 F) * (((m + c * n : ℤ) : 𝓞 F) - (n : 𝓞 F) * ω)), ?_⟩
            rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk P), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
            rw [hx]
            refine Ideal.mem_span_singleton.mpr ⟨-(v : 𝓞 F), ?_⟩
            have hmul_eq : ((m : 𝓞 F) + (n : 𝓞 F) * ω) * (((m + c * n : ℤ) : 𝓞 F) - (n : 𝓞 F) * ω) = (Nval : 𝓞 F) := by
              dsimp only [Nval]; push_cast; linear_combination -(n : 𝓞 F) ^ 2 * hω_sq
            have h1' : (u : 𝓞 F) * (Nval : 𝓞 F) + (v : 𝓞 F) * (p : 𝓞 F) = 1 := by exact_mod_cast huv
            linear_combination (u : 𝓞 F) * hmul_eq + h1'
          have hPne : P ≠ ⊥ := by
            intro h0; have h := hnorm_p; change absNorm P = p ^ 2 at h
            rw [h0, Ideal.absNorm_bot] at h; exact pow_ne_zero 2 hp.ne_zero h.symm
          have hPp : Prime P := (Ideal.prime_iff_isPrime hPne).mpr hPm.isPrime
          have hall_eq : ∀ I : Ideal (𝓞 F), absNorm I = p ^ k → ∃ j : ℕ, 2 * j = k ∧ I = P ^ j := by
            intro I hI
            have hIne : I ≠ ⊥ := by intro h0; simp [h0] at hI; exact hpk_ne hI.symm
            set fac := UniqueFactorizationMonoid.normalizedFactors I
            have hall : ∀ Q ∈ fac, Q = P := fun Q hQ => by
              have hQp := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
              have hQne : Q ≠ ⊥ := hQp.ne_zero
              have hQm := Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hQne).mp hQp) hQne
              have hQdvd : absNorm Q ∣ p ^ k := by
                rw [← hI, ← associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne), map_multiset_prod]
                exact Multiset.dvd_prod (Multiset.mem_map_of_mem absNorm hQ)
              have hpQ := hprime_contains_p Q hQp hQdvd
              exact (hPm.eq_of_le hQm.ne_top ((Ideal.span_singleton_le_iff_mem Q).mpr hpQ)).symm
            have hrep_fac : fac = Multiset.replicate fac.card P := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
            have hprod : p ^ (2 * fac.card) = p ^ k := by
              rw [pow_mul, ← hnorm_p, ← Multiset.prod_replicate, ← Multiset.map_replicate,
                ← hrep_fac, ← map_multiset_prod,
                associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne), hI]
            refine ⟨fac.card, Nat.pow_right_injective hp.one_lt hprod, ?_⟩
            rw [← associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hIne)]
            change fac.prod = P ^ fac.card
            conv_lhs => rw [hrep_fac, Multiset.prod_replicate]
          by_cases hev : Even k
          · simp only [hev, if_true]
            obtain ⟨j, hj⟩ := hev
            refine Nat.card_eq_one_iff_exists.mpr ⟨⟨P ^ j, by rw [map_pow, hnorm_p, ← pow_mul]; congr 1; omega⟩, ?_⟩
            rintro ⟨I, hI⟩; obtain ⟨j', hj', rfl⟩ := hall_eq I hI
            apply Subtype.ext; dsimp only; congr 1; omega
          · simp only [hev, if_false]
            have : IsEmpty {I : Ideal (𝓞 F) // absNorm I = p ^ k} := ⟨fun ⟨I, hI⟩ => by
              obtain ⟨j, hj, _⟩ := hall_eq I hI; exact hev ⟨j, by omega⟩⟩
            exact Nat.card_eq_zero.mpr (Or.inl this)
        -- Helper for alternating sum of (-1)^j
        have hev_sum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j) = if Even n then 1 else 0 := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            by_cases hm : Even m
            · have hno : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
              simp [hm, hno, hm.neg_one_pow]
            · have hyes : Even (m + 1) := by rwa [Nat.even_add_one]
              have hodd : Odd m := Nat.not_even_iff_odd.mp hm
              simp [hm, hyes, hodd.neg_one_pow]
        -- Now match χ(p) to the 3 cases (p = 2 and p odd)
        have ⟨hχ2_1, hχ2_0, hχ_odd⟩ := hχ_prime p hp
        by_cases hp2 : p = 2
        · subst hp2
          by_cases hd1 : d % 4 = 1
          · obtain ⟨hce, hbe⟩ := hc1 hd1
            rw [hχ2_1 ⟨hd1, rfl⟩]
            by_cases hd8 : d % 8 = 1
            · simp only [hd8, if_true, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
              exact_mod_cast hsplit 0 1 (by omega) (by omega) (by omega)
            · simp only [hd8, if_false, hev_sum k]
              exact_mod_cast hinert (fun r => by
                have hb_odd : b % 2 = 1 := by omega
                rintro ⟨t, ht⟩
                have hr2 : r % 2 = 0 ∨ r % 2 = 1 := by omega
                rcases hr2 with hr2 | hr2
                · have hq : r = 2 * (r / 2) := by omega
                  rw [hq, hce] at ht; ring_nf at ht; omega
                · have hq : r = 2 * (r / 2) + 1 := by omega
                  rw [hq, hce] at ht; ring_nf at ht; omega)
          · obtain ⟨hce, hbe⟩ := hc0 hd1
            rw [hχ2_0 ⟨hd1, rfl⟩]
            have hsum0 : (∑ j ∈ Finset.range (k + 1), (0 : ℂ) ^ j) = 1 := by
              rw [Finset.sum_eq_single 0] <;> simp +contextual
            rw [hsum0]
            exact_mod_cast hram (d : ℤ) (by
              have h2dvd : (2 : ℤ) ∣ (d : ℤ) * ((d : ℤ) - 1) := by
                by_cases he : Even d
                · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (by exact_mod_cast he)) _
                · have hodd : Odd (d : ℤ) := by exact_mod_cast Nat.not_even_iff_odd.mp he
                  exact dvd_mul_of_dvd_right (by obtain ⟨t, ht⟩ := hodd; exact ⟨t, by linarith⟩) _
              obtain ⟨t, ht⟩ := h2dvd
              exact ⟨t, by rw [hce, hbe]; linear_combination ht⟩) (by rw [hce]; exact ⟨d, by ring⟩)
        · -- Odd prime p
          haveI : Fact p.Prime := ⟨hp⟩
          rw [hχ_odd hp2]
          have hJ_val : jacobiSym (d : ℤ) p = legendreSym p (d : ℤ) := (jacobiSym.legendreSym.to_jacobiSym (p := p) (a := d)).symm
          rw [hJ_val]
          have h2ne : (2 : ZMod p) ≠ 0 := by
            intro h0
            have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
            exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)
          have h4ne : (4 : ZMod p) ≠ 0 := by
            rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
          let u : ZMod p := if d % 4 = 1 then 1 else 2
          have hu_ne : u ≠ 0 := by
            dsimp only [u]; split_ifs
            · exact one_ne_zero
            · exact h2ne
          have hdisc_Z : (c : ZMod p) ^ 2 + 4 * (b : ZMod p) = u ^ 2 * (d : ZMod p) := by
            by_cases hd1 : d % 4 = 1
            · obtain ⟨hce, hbe⟩ := hc1 hd1
              have h4b : (4 : ZMod p) * (b : ZMod p) = (d : ZMod p) - 1 := by
                have h := congrArg (Int.cast (R := ZMod p)) hbe; push_cast at h; exact h
              simp only [u, hd1, if_true, hce, Int.cast_one, one_pow, one_mul]
              linear_combination h4b
            · obtain ⟨hce, hbe⟩ := hc0 hd1
              have hbZ : (b : ZMod p) = (d : ZMod p) := by
                have h := congrArg (Int.cast (R := ZMod p)) hbe; push_cast at h; exact h
              simp only [u, hd1, if_false, hce, Int.cast_zero, hbZ]; ring
          have hquad_tri : ∀ r : ℤ, (p : ℤ) ∣ r ^ 2 - c * r - b ↔
              ((2 * (r : ZMod p) - (c : ZMod p)) * u⁻¹) ^ 2 = (d : ZMod p) := by
            intro r
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            constructor
            · intro h0; push_cast at h0
              have hsq : (2 * (r : ZMod p) - (c : ZMod p)) ^ 2 = u ^ 2 * (d : ZMod p) := by
                linear_combination 4 * h0 + hdisc_Z
              rw [mul_pow, hsq, mul_assoc, mul_comm (d : ZMod p), ← mul_assoc,
                ← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, one_mul]
            · intro heq; push_cast
              have hsq : (2 * (r : ZMod p) - (c : ZMod p)) ^ 2 = u ^ 2 * (d : ZMod p) := by
                have := congrArg (fun x => u ^ 2 * x) heq
                rw [mul_pow, ← mul_assoc, mul_comm (u ^ 2), mul_assoc, ← mul_pow,
                  mul_inv_cancel₀ hu_ne, one_pow, mul_one] at this
                exact this
              have h4 : (4 : ZMod p) * ((r : ZMod p) ^ 2 - c * r - b) = 0 := by
                linear_combination hsq - hdisc_Z
              exact (mul_eq_zero.mp h4).resolve_left h4ne
          by_cases h0 : legendreSym p (d : ℤ) = 0
          · rw [h0]; simp only [Int.cast_zero]
            have hsum0 : (∑ j ∈ Finset.range (k + 1), (0 : ℂ) ^ j) = 1 := by
              rw [Finset.sum_eq_single 0] <;> simp +contextual
            rw [hsum0]
            have hpd : (p : ℤ) ∣ (d : ℤ) := (legendreSym.eq_zero_iff p (d : ℤ)).mp h0 |>
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
            let rz : ZMod p := (c : ZMod p) * (2 : ZMod p)⁻¹
            have h2r : (2 * (rz.val : ℤ) - c : ℤ) ≡ 0 [ZMOD p] := by
              rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; simp only [ZMod.natCast_zmod_val, rz]
              field_simp [h2ne]; ring
            have hdouble : (p : ℤ) ∣ 2 * (rz.val : ℤ) - c := Int.modEq_zero_iff_dvd.mp h2r
            have hroot : (p : ℤ) ∣ (rz.val : ℤ) ^ 2 - c * (rz.val : ℤ) - b := by
              rw [hquad_tri]
              have h0' : (2 * ((rz.val : ℤ) : ZMod p) - (c : ZMod p)) = 0 := by
                have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdouble
                simpa [Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using this
              rw [h0', zero_mul, zero_pow two_ne_zero]
              have hd0 : ((d : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
              simpa using hd0.symm
            exact_mod_cast hram (rz.val : ℤ) hroot hdouble
          · by_cases h1 : legendreSym p (d : ℤ) = 1
            · rw [h1]; simp only [Int.cast_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
              obtain ⟨sq, hsq⟩ := (legendreSym.eq_one_iff p (by
                intro hd0; exact h0 ((legendreSym.eq_zero_iff p (d : ℤ)).mpr hd0))).mp h1
              have hsq_ne : sq ≠ 0 := fun hs0 => by
                rw [hs0, mul_zero] at hsq
                exact h0 ((legendreSym.eq_zero_iff p (d : ℤ)).mpr hsq)
              let z1 : ZMod p := ((c : ZMod p) + u * sq) * (2 : ZMod p)⁻¹
              let z2 : ZMod p := ((c : ZMod p) - u * sq) * (2 : ZMod p)⁻¹
              have hr1 : (p : ℤ) ∣ (z1.val : ℤ) ^ 2 - c * (z1.val : ℤ) - b := by
                rw [hquad_tri]; push_cast; simp only [ZMod.natCast_zmod_val, z1]
                rw [show (2 * (((c : ZMod p) + u * sq) * 2⁻¹) - c) * u⁻¹ = sq by
                  field_simp [h2ne, hu_ne]; ring, pow_two, ← hsq]; push_cast; rfl
              have hr2 : (p : ℤ) ∣ (z2.val : ℤ) ^ 2 - c * (z2.val : ℤ) - b := by
                rw [hquad_tri]; push_cast; simp only [ZMod.natCast_zmod_val, z2]
                rw [show (2 * (((c : ZMod p) - u * sq) * 2⁻¹) - c) * u⁻¹ = -sq by
                  field_simp [h2ne, hu_ne]; ring, neg_sq, pow_two, ← hsq]; push_cast; rfl
              have hdiff : ¬ ((p : ℤ) ∣ (z1.val : ℤ) - (z2.val : ℤ)) := by
                intro hdvd
                have h0' : (z1 - z2 : ZMod p) = 0 := by
                  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
                  push_cast at this; simpa [ZMod.natCast_zmod_val] using this
                have : z1 - z2 = u * sq := by dsimp only [z1, z2]; field_simp [h2ne]; ring
                exact mul_ne_zero hu_ne hsq_ne (this.symm.trans h0')
              exact_mod_cast hsplit (z1.val : ℤ) (z2.val : ℤ) hr1 hr2 hdiff
            · have hm1 : legendreSym p (d : ℤ) = -1 := by
                rcases legendreSym.eq_one_or_neg_one p (fun hd0 =>
                  h0 ((legendreSym.eq_zero_iff p (d : ℤ)).mpr hd0)) with h | h
                · exact absurd h h1
                · exact h
              rw [hm1]; simp only [Int.cast_neg, Int.cast_one, hev_sum k]
              have hnsq : ¬ IsSquare (d : ZMod p) := by
                have := (legendreSym.eq_neg_one_iff p).mp hm1
                simpa [Int.cast_natCast] using this
              exact_mod_cast hinert fun r hr => hnsq ⟨(2 * (r : ZMod p) - (c : ZMod p)) * u⁻¹, by
                have := (hquad_tri r).mp hr; rw [pow_two] at this; exact this.symm⟩
      -- Conclude normCount F = 1 * χ via strong induction using multiplicativity
      intro n hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases h1 : n = 1
        · subst h1; simp [hmul_lhs.map_one]
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
        let k := n.factorization p
        have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn hpd
        let m := n / p ^ k
        have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpk_dvd) (pow_pos hp.pos k)
        have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
        have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn).pow_left k
        have hm_lt : m < n := by
          have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
          nlinarith
        have hnorm_mul : (normCount F n : ℂ) = (normCount F (p ^ k) : ℂ) * (normCount F m : ℂ) := by
          rw [← hnm]; exact_mod_cast hmul_lhs.map_mul_of_coprime hcop
        rw [hnorm_mul, hpp p k hp, ih m hm_lt hm_pos.ne']
        -- Rewrite ∑_{d | p^k} χ(d) * ∑_{e | m} χ(e) = ∑_{x | p^k * m} χ(x)
        have hsum_pk : (∑ j ∈ Finset.range (k + 1), (χ (p : ZMod N)) ^ j) =
            ∑ d ∈ (p ^ k).divisors, χ (d : ZMod N) := by
          rw [Nat.divisors_prime_pow hp, Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [map_pow]
        rw [hsum_pk, ← hnm, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun (p' : ℕ × ℕ) _ => p'.1 * p'.2) ?_ ?_ ?_ ?_
        · rintro ⟨a, b⟩ hmem
          simp only [Finset.mem_product, Nat.mem_divisors] at hmem ⊢
          exact ⟨mul_dvd_mul hmem.1.1 hmem.2.1, mul_ne_zero (pow_ne_zero k hp.ne_zero) hm_pos.ne'⟩
        · rintro ⟨a1, b1⟩ h1' ⟨a2, b2⟩ h2' heq
          simp only [Finset.mem_product, Nat.mem_divisors] at h1' h2'
          have ha1 : a1 ∣ p ^ k := h1'.1.1; have hb1 : b1 ∣ m := h1'.2.1
          have ha2 : a2 ∣ p ^ k := h2'.1.1; have hb2 : b2 ∣ m := h2'.2.1
          have ha_eq : a1 = a2 := Nat.dvd_antisymm
            ((hcop.coprime_dvd_left ha1 |>.coprime_dvd_right hb2).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a1 b1))
            ((hcop.coprime_dvd_left ha2 |>.coprime_dvd_right hb1).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a2 b2))
          have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos ha1 (pow_pos hp.pos k)
          have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha1_pos (ha_eq ▸ heq)
          exact Prod.ext ha_eq hb_eq
        · intro x hx
          simp only [Nat.mem_divisors] at hx
          refine ⟨(Nat.gcd x (p ^ k), Nat.gcd x m), ?_, ?_⟩
          · simp only [Finset.mem_product, Nat.mem_divisors]
            exact ⟨⟨Nat.gcd_dvd_right _ _, pow_ne_zero k hp.ne_zero⟩,
              ⟨Nat.gcd_dvd_right _ _, hm_pos.ne'⟩⟩
          · have hcop_g : Nat.Coprime (Nat.gcd x (p ^ k)) (Nat.gcd x m) :=
              (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
            have hdvd1 : Nat.gcd x (p ^ k) * Nat.gcd x m ∣ x :=
              hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
            have hdvd2 : x ∣ Nat.gcd x (p ^ k) * Nat.gcd x m := by
              set g1 := Nat.gcd x (p ^ k)
              obtain ⟨y, hy⟩ := Nat.gcd_dvd_left x (p ^ k)
              obtain ⟨z, hz⟩ := Nat.gcd_dvd_right x (p ^ k)
              have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right x (pow_pos hp.pos k)
              have hcop_yz : Nat.Coprime y z := by
                have hg := Nat.gcd_mul_left g1 y z
                rw [← hy, ← hz] at hg
                have h1' : g1 * Nat.gcd y z = g1 * 1 := by simpa using hg.symm
                exact Nat.eq_of_mul_eq_mul_left hg1_pos h1'
              have hy_dvd : y ∣ z * m := by
                obtain ⟨q, hq⟩ := hx.1
                exact ⟨q, Nat.eq_of_mul_eq_mul_left hg1_pos (by
                  calc g1 * (z * m) = (g1 * z) * m := by ring
                    _ = p ^ k * m := by rw [← hz]
                    _ = x * q := hq
                    _ = g1 * (y * q) := by rw [hy]; ring)⟩
              have hy_m : y ∣ m := hcop_yz.dvd_of_dvd_mul_left hy_dvd
              have hy_g2 : y ∣ Nat.gcd x m := Nat.dvd_gcd (hy ▸ dvd_mul_left y g1) hy_m
              conv_lhs => rw [hy]
              exact mul_dvd_mul_left g1 hy_g2
            exact Nat.dvd_antisymm hdvd1 hdvd2
        · rintro ⟨a, b⟩ _; simp [map_mul]
    -- Apply ArithmeticFunction.LSeries_mul'
    let f1 : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else 1, rfl⟩
    let fχ : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else χ (n : ZMod N), rfl⟩
    have hf_eq : (fun n => (normCount F n : ℂ)) = (fun n => (f1 * fχ) n) := by
      ext n
      by_cases hn : n = 0
      · simp [hn, normCount, ArithmeticFunction.coe_mk]
      · rw [hcoeff n hn, ArithmeticFunction.mul_apply]
        rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => f1 a * fχ b)]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
        have hq_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hm)) hm_pos
        simp [f1, fχ, hm_pos.ne', hq_pos.ne']
    rw [dedekindZeta_eq_LSeries_normCount, hf_eq]
    have hs1 : LSeriesSummable (fun n => f1 n) s := LSeriesSummable_one hs
    have hsχ : LSeriesSummable (fun n => fχ n) s := LSeriesSummable_mulChar χ hs
    rw [ArithmeticFunction.LSeries_mul' hs1 hsχ]
    have hL1 : LSeries (fun n => f1 n) s = riemannZeta s := LSeries_one_eq_riemannZeta hs
    have hLχ : LSeries (fun n => fχ n) s = DirichletCharacter.LFunction χ s := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
      unfold LSeries
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0 <;> simp [LSeries.term, fχ, hn]
    rw [hL1, hLχ]

end OMA.R_wp_birch_tate_conjecture_R1_H2_R1.Proof

theorem OMA.solution :
    OMA.R_wp_birch_tate_conjecture_R1_H2_R1.H1 := by
  intro F _ _ _ hle
  by_cases h0 : Module.finrank ℚ F = 0
  · exact absurd h0 (Module.finrank_pos (R := ℚ) (M := F)).ne'
  by_cases h1 : Module.finrank ℚ F = 1
  · exact OMA.R_wp_birch_tate_conjecture_R1_H2_R1.Proof.degree_one_case F h1
  · have h2 : Module.finrank ℚ F = 2 := by omega
    exact OMA.R_wp_birch_tate_conjecture_R1_H2_R1.Proof.quadratic_factorization F h2
