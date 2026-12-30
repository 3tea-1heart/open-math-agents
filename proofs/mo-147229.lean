import OMAStatements.S_mo_147229
open OMA.S_mo_147229 MvPolynomial

namespace LineDimension

open scoped Polynomial

variable {k : Type} [Field k] {σ τ : Type} {n s : ℕ}

-- For the lower bound, count the interpolation conditions on ordered pairs.
-- The height argument works on a basic open set where a chosen minor is nonzero.
lemma height_max (P : Ideal (MvPolynomial σ k)) [Finite σ] [hP : P.IsMaximal] :
    (Nat.card σ : ℕ∞) ≤ P.height := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [Nat.card_congr e.symm, ← RingEquiv.height_map (renameEquiv k e.symm).toRingEquiv]
    apply ih
  | h_empty => simp
  | @h_option β _ ih =>
    let Q := P.map (optionEquivLeft k β).toRingEquiv
    have hQ : Q.IsMaximal := Ideal.map_isMaximal_of_equiv _
    have hl : Q.LiesOver (Q.under (MvPolynomial β k)) := ⟨rfl⟩
    have hq : (Q.under (MvPolynomial β k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    rw [← RingEquiv.height_map (optionEquivLeft k β).toRingEquiv,
      Polynomial.height_eq_height_add_one (Q.under (MvPolynomial β k)) Q]
    simp only [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (by simpa [Nat.card_eq_fintype_card] using ih (Q.under (MvPolynomial β k))) _

lemma height_open_le {R : Type} [CommRing R] (I J P : Ideal R) [P.IsPrime]
    (hIP : I ≤ P) (h : ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → Q ≤ P → J ≤ Q) :
    ((P.map (Ideal.Quotient.mk I)).height : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J) := by
  let π := Ideal.Quotient.mk I
  let p : PrimeSpectrum (R ⧸ I) :=
    ⟨P.map π, Ideal.isPrime_map_quotientMk_of_isPrime hIP⟩
  have sub (q : Set.Iic p) : (PrimeSpectrum.comap π q.val) ∈ PrimeSpectrum.zeroLocus (J : Set R) := by
    apply (PrimeSpectrum.mem_zeroLocus ..).mpr
    refine h (q.val.asIdeal.comap π) inferInstance ?_ ?_
    · intro a ha
      change Ideal.Quotient.mk I a ∈ q.val.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact q.val.asIdeal.zero_mem
    · have hq : q.val.asIdeal ≤ P.map π := q.property
      refine le_trans (Ideal.comap_mono (f := π) hq) ?_
      rw [Ideal.comap_map_of_surjective' π Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_of_le_left hIP]
  let g : Set.Iic p → PrimeSpectrum.zeroLocus (J : Set R) :=
    fun q => ⟨PrimeSpectrum.comap π q.val, sub q⟩
  change (p.asIdeal.height : WithBot ℕ∞) ≤ _
  rw [PrimeSpectrum.height_eq_orderHeight, Order.height_eq_krullDim_Iic, ringKrullDim_quotient]
  apply Order.krullDim_le_of_strictMono g
  intro a b hab
  change a.val.asIdeal.comap π < b.val.asIdeal.comap π
  refine lt_of_le_not_ge (Ideal.comap_mono hab.le) fun hba => hab.not_ge ?_
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact hba (show y ∈ b.val.asIdeal.comap π from hx)

lemma open_bound [Finite σ] [IsAlgClosed k] [Fintype τ] (F : τ → MvPolynomial σ k)
    (S : Set (σ → k)) (z : σ → k) (w : MvPolynomial σ k)
    (hz : ∀ i, aeval z (F i) = 0) (hw : aeval z w ≠ 0)
    (hS : ∀ x : σ → k, (∀ i, aeval x (F i) = 0) → aeval x w ≠ 0 → x ∈ S) :
    (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial σ k ⧸ vanishingIdeal k S) + (Fintype.card τ : WithBot ℕ∞) := by
  let P : Ideal (MvPolynomial σ k) := vanishingIdeal k ({z} : Set (σ → k))
  let I := Ideal.span (Set.range F)
  have hFP : Set.range F ⊆ (P : Set _) := by
    rintro _ ⟨i, rfl⟩
    exact (mem_vanishingIdeal_singleton_iff z (F i)).mpr (hz i)
  have hIP : I ≤ P := Ideal.span_le.mpr hFP
  have hle : ((P.map (Ideal.Quotient.mk I)).height : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial σ k ⧸ vanishingIdeal k S) := by
    apply height_open_le I _ P hIP
    intro Q hQ hIQ hQP p hp
    have hwQ : w ∉ Q := fun hm => hw ((mem_vanishingIdeal_singleton_iff z w).mp (hQP hm))
    have hmem : w * p ∈ vanishingIdeal k (zeroLocus k Q) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [map_mul]
      by_cases he : aeval x w = 0
      · simp [he]
      · have hxS : x ∈ S :=
          hS x (fun i => hx _ (hIQ (Ideal.subset_span (Set.mem_range_self i)))) he
        rw [(mem_vanishingIdeal_iff.mp hp) x hxS, mul_zero]
    rw [IsPrime.vanishingIdeal_zeroLocus] at hmem
    exact (hQ.mem_or_mem hmem).resolve_left hwQ
  have hc : (Set.range F).encard ≤ (Fintype.card τ : ℕ∞) := by
    simpa using Set.encard_image_le F Set.univ
  have ht := (height_max P).trans (Ideal.height_le_height_add_encard_of_subset _ hFP)
  rw [← WithBot.coe_natCast, ← WithBot.coe_natCast]
  refine (WithBot.coe_mono ht).trans ?_
  dsimp only
  rw [WithBot.coe_add]
  exact add_le_add hle (WithBot.coe_mono hc)


lemma homogeneous_scale {p : MvPolynomial σ k} {d : ℕ} (hp : p.IsHomogeneous d)
    (x : σ → k) (a : k) :
    eval (fun j => a * x j) p = a ^ d * eval x p := by
  rw [← p.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hm]
  ring

noncomputable def restrictPoly (p : MvPolynomial σ k) (u v : σ → k) : k[X] :=
  aeval (fun j => Polynomial.C (u j) + Polynomial.X * Polynomial.C (v j)) p

lemma restrict_eval (p : MvPolynomial σ k) (u v : σ → k) (a : k) :
    (restrictPoly p u v).eval a = eval (fun j => u j + a * v j) p := by
  change Polynomial.aeval a (restrictPoly p u v) = _
  rw [restrictPoly, comp_aeval_apply]
  simp [aeval_eq_eval]
  congr 2
  funext i
  rw [mul_comm]

lemma restrict_le {p : MvPolynomial σ k} {d : ℕ} (hp : p.IsHomogeneous d) (u v : σ → k) :
    (restrictPoly p u v).natDegree ≤ d := by
  unfold restrictPoly
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, hp.degree_eq_sum_deg_support hm]
  refine (Polynomial.natDegree_prod_le ..).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [Polynomial.natDegree_pow]
  have h : (Polynomial.C (u j) + Polynomial.X * Polynomial.C (v j)).natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  exact (Nat.mul_le_mul_left _ h).trans (by simp)

noncomputable def node {d : ℕ} (i : Fin (d+1)) : k := ((i.val + 1 : ℕ) : k)

lemma node_inj [CharZero k] (d : ℕ) : Function.Injective (node (d := d) (k := k)) := by
  intro i j hij
  unfold node at hij
  exact Fin.ext (Nat.add_right_cancel (Nat.cast_injective (R := k) hij))

lemma node_ne [CharZero k] {d : ℕ} (i : Fin (d+1)) : (node i : k) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

lemma restrict_all [CharZero k] {p : MvPolynomial σ k} {d : ℕ} (hp : p.IsHomogeneous d)
    (u v : σ → k) (hz : ∀ i : Fin (d+1), eval (fun j => u j + node i * v j) p = 0)
    (a b : k) : eval (fun j => a * u j + b * v j) p = 0 := by
  have hzero : restrictPoly p u v = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (node_inj d)
    · intro i
      rw [restrict_eval, hz]
    · simpa using Nat.lt_succ_of_le (restrict_le hp u v)
  by_cases ha : a = 0
  · subst a
    have hrev : restrictPoly p v u = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        ((inv_injective (G := k)).comp (node_inj d))
      · intro i
        rw [Function.comp_apply, restrict_eval]
        have hn : (node i : k) ≠ 0 := node_ne i
        have he : (fun j => v j + (node i : k)⁻¹ * u j) =
            fun j => (node i : k)⁻¹ * (u j + node i * v j) := by
          funext j
          rw [mul_add, inv_mul_cancel_left₀ hn, add_comm]
        rw [he, homogeneous_scale hp, hz, mul_zero]
      · simpa using Nat.lt_succ_of_le (restrict_le hp v u)
    have hv := restrict_eval p v u 0
    simp [hrev] at hv
    simp only [zero_mul, zero_add, homogeneous_scale hp, hv.symm, mul_zero]
  · have he : (fun j => a * u j + b * v j) = fun j => a * (u j + (b/a) * v j) := by
      funext j
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ ha]
    rw [he, homogeneous_scale hp, ← restrict_eval, hzero, Polynomial.eval_zero, mul_zero]


def bracket (u v : σ → k) (i j : σ) := u i * v j - u j * v i

lemma ind_iff_bracket (f : Fin 2 → σ → k) :
    LinearIndependent k f ↔ ∃ i j, bracket (f 0) (f 1) i j ≠ 0 := by
  rw [linearIndependent_fin2]
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
    change f 1 j ≠ 0 at hj
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h (f 0 j / f 1 j))
    refine ⟨i, j, fun he => hi ?_⟩
    change f 0 j / f 1 j * f 1 i = f 0 i
    rw [div_mul_eq_mul_div, div_eq_iff hj]
    exact (sub_eq_zero.mp he).symm
  · rintro ⟨i, j, hij⟩
    exact ⟨fun h => hij (by simp [bracket, h]),
      fun a ha => hij (by rw [← ha]; simp only [bracket, Pi.smul_apply, smul_eq_mul]; ring)⟩

abbrev Samples (deg : Fin s → ℕ) := Σ i, Fin (deg i + 1)

noncomputable def tests (deg : Fin s → ℕ) (f : Fin s → MvPolynomial σ k)
    (z : Samples deg) : MvPolynomial (Fin 2 × σ) k :=
  bind₁ (fun j => X (0,j) + C (node z.2) * X (1,j)) (f z.1)

lemma test_eq {K : Type} [Field K] [Algebra k K]
    (deg : Fin s → ℕ) (f : Fin s → MvPolynomial σ k)
    (p : Fin 2 × σ → K) (i : Fin s) (z : Fin (deg i + 1)) :
    aeval p (tests deg f ⟨i,z⟩) =
      aeval (fun j => p (0,j) + node z * p (1,j)) (f i) := by
  simp [tests, aeval_bind₁, node]

lemma line_lower [IsAlgClosed k] [CharZero k] (deg : Fin s → ℕ)
    (f : Fin s → MvPolynomial (Fin (n+1)) k) (hhom : ∀ i, (f i).IsHomogeneous (deg i))
    (hnum : (0 : ℤ) ≤ 2 * n - ((∑ i, deg i : ℕ) : ℤ) - s - 2)
    (hline : (linePairs k n s f).Nonempty) :
    ((2*n+2-s-∑ i, deg i : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (MvPolynomial (Fin 2 × Fin (n+1)) k ⧸
        vanishingIdeal k (linePairs k n s f)) := by
  obtain ⟨p, hpi, hp⟩ := hline
  obtain ⟨r, t, hrt⟩ := (ind_iff_bracket _).mp hpi
  let w : MvPolynomial (Fin 2 × Fin (n+1)) k := X (0,r)*X (1,t)-X (0,t)*X (1,r)
  have htest (z : Samples deg) : aeval p (tests deg f z) = 0 := by
    rcases z with ⟨i,z⟩
    rw [test_eq, aeval_eq_eval]
    simpa using hp i 1 (node z)
  have hw : aeval p w ≠ 0 := by simpa [w, bracket] using hrt
  have hs (x : Fin 2 × Fin (n+1) → k) (hx : ∀ z, aeval x (tests deg f z) = 0)
      (hxw : aeval x w ≠ 0) : x ∈ linePairs k n s f := by
    refine ⟨(ind_iff_bracket _).mpr ⟨r,t,?_⟩, ?_⟩
    · simpa [bracket, w] using hxw
    · intro i
      apply restrict_all (hhom i)
      intro z
      simpa only [test_eq, aeval_eq_eval] using hx ⟨i,z⟩
  have hb := open_bound _ _ p w htest hw hs
  have he : Nat.card (Fin 2 × Fin (n+1)) =
      (2*n+2-s-∑ i, deg i) + Fintype.card (Samples deg) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Samples, Fintype.card_sigma, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
    omega
  rw [he, Nat.cast_add] at hb
  exact ENat.WithBot.add_le_add_natCast_right_iff.mp hb


-- Produce a line for a family of equations with a transcendental parameter.
-- Specialize it using a valuation ring, choosing a basis with independent reductions.
lemma deformation [Fintype τ] (G : τ → MvPolynomial τ k) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t : K) (q : τ → K),
      (∀ a : k, t ≠ algebraMap k K a) ∧ ∀ i, q i + t * aeval q (G i) = 0 := by
  let R := MvPolynomial (Option τ) k
  let M : Ideal R := vanishingIdeal k ({0} : Set (Option τ → k))
  let H : τ → R := fun i => X (some i) + X none * rename some (G i)
  have hM : Ideal.span (Set.range H) ≤ M := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    simp [H]
  obtain ⟨P, hp, hPM⟩ := Ideal.exists_minimalPrimes_le hM
  have hP : P.IsPrime := hp.isPrime
  let A := R ⧸ P
  let K := FractionRing A
  let ev : R →ₐ[k] K := (IsScalarTower.toAlgHom k A K).comp (Ideal.Quotient.mkₐ k P)
  let z : Option τ → K := fun j => ev (X j)
  have hes : ev = aeval z := by ext j; simp [z]
  have hker (a : R) : ev a = 0 ↔ a ∈ P := by
    change algebraMap A K (Ideal.Quotient.mk P a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A K), Ideal.Quotient.eq_zero_iff_mem]
  have hrel (i : τ) : z (some i) + z none * aeval (z ∘ some) (G i) = 0 := by
    have he := (hker (H i)).mpr (hp.le (Ideal.subset_span (Set.mem_range_self i)))
    rw [hes] at he
    change aeval z (X (some i) + X none * rename some (G i)) = (0 : K) at he
    simpa [H, aeval_rename] using he
  refine ⟨K, inferInstance, inferInstance, z none, z ∘ some, ?_, hrel⟩
  intro a ha
  have hzero : a = 0 := by
    have haP : X none - C a ∈ P := by
      rw [← hker, hes, map_sub, aeval_X, aeval_C]
      exact sub_eq_zero.mpr ha
    have h := (mem_vanishingIdeal_singleton_iff _ _).mp (hPM haP)
    simpa using h
  have hz0 : z none = 0 := by rw [ha, hzero, map_zero]
  have hz : z = 0 := by
    funext j
    cases j with
    | none => exact hz0
    | some i => simpa [hz0] using hrel i
  have hMP : M ≤ P := by
    intro p h
    rw [← hker, hes, hz]
    have hh := (mem_vanishingIdeal_singleton_iff _ _).mp h
    have hh' := congrArg (Algebra.ofId k K) hh
    rw [comp_aeval_apply, map_zero] at hh'
    simpa only [Function.comp_def, Pi.zero_apply, map_zero] using! hh'
  have hj := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range H) hp
  rw [le_antisymm hPM hMP] at hj
  have htop := (height_max M).trans hj
  have hcard : (Set.range H).ncard ≤ Fintype.card τ := by
    simpa using Set.ncard_image_le (s := Set.univ) (f := H) (Set.finite_univ)
  norm_cast at htop
  simp only [Nat.card_eq_fintype_card, Fintype.card_option] at htop
  omega

lemma valuation_over [IsAlgClosed k] {K : Type} [Field K] [Algebra k K]
    (t : K) (ht : ∀ a : k, t ≠ algebraMap k K a) :
    ∃ V : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ V) ∧ t ∉ V := by
  have hn : t ∉ (integralClosure k K).toSubring := by
    intro hm
    obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
      (⟨t,hm⟩ : integralClosure k K)
    exact ht a (congrArg Subtype.val ha).symm
  obtain ⟨V, hV, h⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  exact ⟨V, fun a => hV ((integralClosure k K).algebraMap_mem a), h⟩

lemma integral_pair [Finite σ] (V : ValuationSubring k) (u v : σ → k)
    (hind : ∃ i j, bracket u v i j ≠ 0) :
    ∃ (U W : σ → V) (i j : σ),
      U i = 1 ∧ W i = 0 ∧ U j = 0 ∧ W j = 1 ∧
      ∀ a b : V, ∃ c d : k, ∀ r, ((a * U r + b * W r : V) : k) = c * u r + d * v r := by
  classical
  let _ := Fintype.ofFinite σ
  obtain ⟨r, t, hrt⟩ := hind
  obtain ⟨⟨i,j⟩, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (σ × σ)) (fun z => V.valuation (bracket u v z.1 z.2))
    ⟨(r,t), Finset.mem_univ _⟩
  let Δ := bracket u v i j
  have hex (x y : σ) : ∃ a : V, (a : k) * Δ = bracket u v x y :=
    (V.valuation_le_iff ..).mp (hmax (x,y) (Finset.mem_univ _))
  choose D hD using hex
  have hΔ : Δ ≠ 0 := by
    intro h0
    exact hrt (by rw [← hD, h0, mul_zero])
  have hii (x : σ) : D x x = 0 := by
    apply Subtype.ext
    apply mul_right_cancel₀ hΔ
    rw [hD]
    simp [bracket]
  have hij : D i j = 1 := by
    apply Subtype.ext
    apply mul_right_cancel₀ hΔ
    rw [hD]
    simp [Δ]
  refine ⟨fun x => D x j, fun x => D i x, i, j, hij, hii i, hii j, hij, ?_⟩
  intro a b
  refine ⟨((a : k) * v j - b * v i) / Δ, ((b : k) * u i - a * u j) / Δ, ?_⟩
  intro x
  change ((a : k) * D x j + b * D i x) = _
  apply mul_right_cancel₀ hΔ
  rw [add_mul, mul_assoc, mul_assoc (b : k), hD, hD, add_mul,
      div_mul_eq_mul_div, div_mul_cancel₀ _ hΔ, div_mul_eq_mul_div, div_mul_cancel₀ _ hΔ]
  unfold bracket
  ring

lemma descend_zero [Finite σ] [IsAlgClosed k] {K : Type} [Field K] [Algebra k K]
    (F : τ → MvPolynomial σ k) (p : σ → K) (hp : ∀ i, aeval p (F i) = 0)
    (w : MvPolynomial σ k) (hw : aeval p w ≠ 0) :
    ∃ x : σ → k, (∀ i, aeval x (F i) = 0) ∧ aeval x w ≠ 0 := by
  let I := RingHom.ker (aeval p (R := k)).toRingHom
  have hI : I.IsPrime := RingHom.ker_isPrime _
  have hn : w ∉ vanishingIdeal k (zeroLocus k I) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    exact hw
  rw [mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨x, hx, h⟩ := hn
  exact ⟨x, fun i => hx (F i) (hp i), h⟩


lemma descend_pair [IsAlgClosed k] {K : Type} [Field K] [Algebra k K]
    (f : Fin s → MvPolynomial (Fin (n+1)) k) (u v : Fin (n+1) → K)
    (hind : ∃ i j, bracket u v i j ≠ 0)
    (hz : ∀ i, ∀ a b : K, aeval (fun j => a * u j + b * v j) (f i) = 0) :
    (linePairs k n s f).Nonempty := by
  let F : Fin s × k × k → MvPolynomial (Fin 2 × Fin (n+1)) k := fun z =>
    bind₁ (fun j => C z.2.1 * X (0,j) + C z.2.2 * X (1,j)) (f z.1)
  obtain ⟨r,t,hrt⟩ := hind
  let w : MvPolynomial (Fin 2 × Fin (n+1)) k := X (0,r)*X (1,t)-X (0,t)*X (1,r)
  let p : Fin 2 × Fin (n+1) → K := fun z => if z.1 = 0 then u z.2 else v z.2
  have he (z) : aeval p (F z) = 0 := by
    simp [F, aeval_bind₁, p, hz]
  have hw : aeval p w ≠ 0 := by simpa [w, p, bracket] using hrt
  obtain ⟨x,hx,hxw⟩ := descend_zero F p he w hw
  refine ⟨x, (ind_iff_bracket _).mpr ⟨r,t,?_⟩, ?_⟩
  · simpa [w, bracket] using hxw
  · intro i a b
    simpa [F, aeval_bind₁, aeval_eq_eval] using hx (i,a,b)

open IsLocalRing in
set_option maxHeartbeats 700000 in
lemma specialize [IsAlgClosed k] {K : Type} [Field K] [Algebra k K]
    (f g : Fin s → MvPolynomial (Fin (n+1)) k) (u v : Fin (n+1) → K)
    (hind : ∃ i j, bracket u v i j ≠ 0)
    (t : K) (ht : ∀ a : k, t ≠ algebraMap k K a)
    (hz : ∀ i, ∀ a b : K, aeval (fun j => a * u j + b * v j) (g i) +
        t * aeval (fun j => a * u j + b * v j) (f i) = 0) :
    (linePairs k n s f).Nonempty := by
  obtain ⟨V,hV,hnt⟩ := valuation_over t ht
  obtain ⟨U,W,r,l,hrU,hrW,hlU,hlW,hUW⟩ := integral_pair V u v hind
  let φ : k →+* V := (algebraMap k K).codRestrict V.toSubring hV
  let _ : Algebra k V := φ.toAlgebra
  let e : V →ₐ[k] K := { V.subtype with commutes' := fun _ => rfl }
  let ρ : V →ₐ[k] ResidueField V := IsScalarTower.toAlgHom _ _ _
  have hm : t⁻¹ ∈ (V.nonunits : Set K) := V.inv_mem_nonunits_iff.mpr (.inr hnt)
  rw [← V.image_maximalIdeal] at hm
  obtain ⟨w,hw,he⟩ := hm
  have hw0 : ρ w = 0 := (residue_eq_zero_iff w).mpr hw
  have ht0 : t ≠ 0 := by simpa using ht 0
  refine descend_pair f (ρ ∘ U) (ρ ∘ W) ⟨r,l,?_⟩ ?_
  · simp [bracket, hrU, hrW, hlU, hlW]
  intro i a b
  obtain ⟨a,rfl⟩ := residue_surjective a
  obtain ⟨b,rfl⟩ := residue_surjective b
  obtain ⟨c,d,h⟩ := hUW a b
  let x := fun j => a * U j + b * W j
  have hex : (fun i => e (x i)) = fun j => c * u j + d * v j := funext h
  have ha : w * aeval x (g i) + aeval x (f i) = 0 := by
    apply (show Function.Injective e from fun _ _ hh => Subtype.ext hh)
    rw [map_add, map_mul, comp_aeval_apply, comp_aeval_apply, hex, map_zero]
    change e w = t⁻¹ at he
    rw [he]
    have hrel := congrArg (fun z => t⁻¹ * z) (hz i c d)
    simpa only [mul_add, inv_mul_cancel_left₀ ht0, mul_zero] using hrel
  have hb := congrArg ρ ha
  rw [map_add, map_mul, hw0, zero_mul, zero_add, map_zero, comp_aeval_apply] at hb
  change aeval (fun j => ρ a * ρ (U j) + ρ b * ρ (W j)) (f i) = 0
  simpa only [Function.comp_def, x, map_mul, map_add] using hb


abbrev Slot (deg : Fin s → ℕ) := Σ i, Fin (deg i)

abbrev Move (deg : Fin s → ℕ) := Σ i, Fin (deg i - 1)

def lo {deg : Fin s → ℕ} (p : Move deg) : Slot deg :=
  ⟨p.1, ⟨p.2.val, by have := p.2.isLt; omega⟩⟩

def hi {deg : Fin s → ℕ} (p : Move deg) : Slot deg :=
  ⟨p.1, ⟨p.2.val + 1, by have := p.2.isLt; omega⟩⟩

lemma lo_ne_hi {deg : Fin s → ℕ} (p : Move deg) : lo p ≠ hi p := by
  intro h
  have h' := congrArg (fun q : Slot deg => q.2.val) h
  exact Nat.ne_of_lt (Nat.lt_succ_self _) h'

lemma two_moves (deg : Fin s → ℕ) (hd : ∀ i, 1 ≤ deg i)
    (h : s + 2 ≤ ∑ i, deg i) :
    ∃ p q : Move deg, lo p ≠ lo q ∧ hi p ≠ hi q ∧ lo p ≠ hi q := by
  have hc : 1 < Fintype.card (Move deg) := by
    have he : Fintype.card (Move deg) + s = ∑ i, deg i := by
      simp only [Move, Fintype.card_sigma, Fintype.card_fin]
      have h1 : s = ∑ _ : Fin s, 1 := by simp
      conv_lhs => rhs; rw [h1]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hd i)
    omega
  obtain ⟨p,q,hpq⟩ := Fintype.one_lt_card_iff.mp hc
  have hl : lo p ≠ lo q := by
    rcases p with ⟨i,a⟩
    rcases q with ⟨j,b⟩
    intro he
    obtain rfl : i = j := congrArg Sigma.fst he
    exact hpq (congrArg (Sigma.mk i) (Fin.ext (congrArg (fun z : Slot deg => z.2.val) he)))
  have hu : hi p ≠ hi q := by
    rcases p with ⟨i,a⟩
    rcases q with ⟨j,b⟩
    intro he
    obtain rfl : i = j := congrArg Sigma.fst he
    have he' : a.val + 1 = b.val + 1 := congrArg (fun z : Slot deg => z.2.val) he
    exact hpq (congrArg (Sigma.mk i) (Fin.ext (Nat.add_right_cancel he')))
  by_cases hh : lo p = hi q
  · refine ⟨q,p,hl.symm,hu.symm,?_⟩
    intro h'
    have h₁ : p.2.val = q.2.val + 1 := congrArg (fun z : Slot deg => z.2.val) hh
    have h₂ : q.2.val = p.2.val + 1 := congrArg (fun z : Slot deg => z.2.val) h'
    omega
  · exact ⟨p,q,hl,hu,hh⟩

-- In the chart of lines use two fixed coordinates and solve the binary-form
-- interpolation conditions. The two coefficient shifts save a coordinate at d = n.
section Chart
variable {A : Type} [CommRing A]

def chartSum {deg : Fin s → ℕ} (u v : Slot deg → A) (i : Fin s) (x : A) : A :=
  ∑ j : Fin (deg i), x ^ j.val * (u ⟨i,j⟩ + x * v ⟨i,j⟩)

lemma vander_solve [CharZero k] [Algebra k A] {d : ℕ} (y : Fin (d+1) → A) :
    ∃ c : Fin (d+1) → A, ∀ z : Fin (d+1),
      ∑ j : Fin (d+1), (algebraMap k A (node z)) ^ j.val * c j = y z := by
  let V := Matrix.vandermonde (node (k := k) (d := d))
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (node_inj _))
  have hu : IsUnit (V.map (algebraMap k A)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change IsUnit ((algebraMap k A).mapMatrix V).det
    rw [← RingHom.map_det]
    exact hv.map _
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu y
  refine ⟨c,fun z => ?_⟩
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, V, Matrix.vandermonde_apply,
    map_pow] using congrFun hc z

lemma split_coeff {d : ℕ} (hd : 1 ≤ d) (c : Fin (d+1) → A) :
    ∃ u v : Fin d → A, ∀ x : A, (∑ j : Fin d, x ^ j.val * (u j + x * v j)) =
      ∑ j : Fin (d+1), x ^ j.val * c j := by
  cases d with
  | zero => omega
  | succ d =>
    refine ⟨fun j => c j.castSucc, fun j => if j = Fin.last d then c (Fin.last (d+1)) else 0,
      fun x => ?_⟩
    rw [Fin.sum_univ_castSucc (n := d+1)]
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp [mul_ite, pow_succ, mul_assoc]

lemma unrestricted_chart [CharZero k] [Algebra k A] (deg : Fin s → ℕ)
    (hd : ∀ i, 1 ≤ deg i) (y : Samples deg → A) :
    ∃ u v : Slot deg → A, ∀ i (z : Fin (deg i+1)),
      chartSum u v i (algebraMap k A (node z)) = y ⟨i,z⟩ := by
  have hs (i : Fin s) : ∃ u v : Fin (deg i) → A, ∀ z : Fin (deg i+1),
      (∑ j : Fin (deg i), (algebraMap k A (node z)) ^ j.val *
        (u j + algebraMap k A (node z) * v j)) = y ⟨i,z⟩ := by
    obtain ⟨c,hc⟩ := vander_solve (k := k) (fun z => y ⟨i,z⟩)
    obtain ⟨u,v,he⟩ := split_coeff (hd i) c
    exact ⟨u,v,fun z => (he _).trans (hc z)⟩
  choose u v hv using hs
  exact ⟨fun z => u z.1 z.2, fun z => v z.1 z.2, hv⟩

lemma slide {deg : Fin s → ℕ} (p : Move deg) (a : A) (u v : Slot deg → A)
    (i : Fin s) (x : A) :
    chartSum (fun z => u z - if z = hi p then a else 0)
        (fun z => v z + if z = lo p then a else 0) i x = chartSum u v i x := by
  rcases p with ⟨r,j⟩
  have aux : (∑ l : Fin (deg i), x ^ l.val *
      (if (⟨i,l⟩ : Slot deg) = hi ⟨r,j⟩ then a else 0)) =
      ∑ l : Fin (deg i), x ^ l.val *
        (x * (if (⟨i,l⟩ : Slot deg) = lo ⟨r,j⟩ then a else 0)) := by
    by_cases h : i = r
    · subst r
      simp [hi, lo, mul_ite, pow_succ, mul_assoc]
    · simp [hi, lo, h]
  simp only [chartSum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [aux]
  abel

lemma small_chart [CharZero k] [Algebra k A] (deg : Fin s → ℕ)
    (hd : ∀ i, 1 ≤ deg i) (hfano : (∑ i, deg i) < n + 1)
    (hnum : (0 : ℤ) ≤ 2 * n - ((∑ i, deg i : ℕ) : ℤ) - s - 2)
    (y : Samples deg → A) :
    ∃ (ι : Type) (_ : Fintype ι) (c : Slot deg → ι) (U W : ι → A),
      Fintype.card ι + 2 ≤ n + 1 ∧ ∀ i (z : Fin (deg i+1)),
      chartSum (U ∘ c) (W ∘ c) i (algebraMap k A (node z)) = y ⟨i,z⟩ := by
  classical
  obtain ⟨u,v,h⟩ := unrestricted_chart (k := k) deg hd y
  have hcard : Fintype.card (Slot deg) = ∑ i, deg i := by
    simp [Slot, Fintype.card_sigma]
  by_cases hlt : (∑ i, deg i) < n
  · exact ⟨Slot deg, inferInstance, id, u, v, by omega, h⟩
  obtain ⟨p,q,hl,hu,hlh⟩ := two_moves deg hd (by omega)
  let a := v (hi q) - v (lo p)
  let b := u (hi q) - u (lo p)
  let u' := fun z => u z - if z = hi p then a else 0
  let v' := fun z => v z + if z = lo p then a else 0
  let U := fun z => u' z - if z = hi q then b else 0
  let W := fun z => v' z + if z = lo q then b else 0
  have hU : U (lo p) = U (hi q) := by
    simp [U,u',lo_ne_hi,hlh,hu.symm,b]
  have hW : W (lo p) = W (hi q) := by
    simp [W,v',hlh.symm,hl,(lo_ne_hi q).symm,a]
  let ι := {z : Slot deg // z ≠ lo p}
  let c : Slot deg → ι := fun z => if hz : z = lo p then ⟨hi q,hlh.symm⟩ else ⟨z,hz⟩
  have hc (F : Slot deg → A) (he : F (lo p) = F (hi q)) :
      (fun z : ι => F z.val) ∘ c = F := by
    funext z
    by_cases hze : z = lo p
    · subst z; simp [c, he]
    · simp [c, hze]
  refine ⟨ι, inferInstance, c, fun z => U z.val, fun z => W z.val, ?_, ?_⟩
  · have he : Fintype.card ι = Fintype.card (Slot deg) - 1 := by
      simp [ι]
    omega
  · intro i z
    rw [hc U hU, hc W hW]
    exact (slide q b u' v' _ _).trans ((slide p a u v _ _).trans (h i z))

end Chart

set_option maxHeartbeats 600000 in
lemma chart_polys [CharZero k] (deg : Fin s → ℕ)
    (hd : ∀ i, 1 ≤ deg i) (hfano : (∑ i, deg i) < n + 1)
    (hnum : (0 : ℤ) ≤ 2 * n - ((∑ i, deg i : ℕ) : ℤ) - s - 2) :
    ∃ (g : Fin s → MvPolynomial (Fin (n+1)) k)
      (u v : Fin (n+1) → MvPolynomial (Samples deg) k) (r l : Fin (n+1)),
      (∀ i, (g i).IsHomogeneous (deg i)) ∧ u r = 1 ∧ u l = 0 ∧ v r = 0 ∧ v l = 1 ∧
      ∀ i (z : Fin (deg i+1)), aeval (fun j => u j + C (node z) * v j) (g i) = X ⟨i,z⟩ := by
  classical
  let R := MvPolynomial (Samples deg) k
  obtain ⟨ι, fi, c, U, W, hc, h⟩ := small_chart (k := k) deg hd hfano hnum (X (R := k))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Option (Option ι)) (β := Fin (n+1)) (by simpa [Nat.add_assoc] using hc)
  let r := e none
  let l := e (some none)
  let t : ι → Fin (n+1) := fun b => e (some (some b))
  let u' : Option (Option ι) → R := fun z => z.elim 1 (fun a => a.elim 0 U)
  let v' : Option (Option ι) → R := fun z => z.elim 0 (fun a => a.elim 1 W)
  let u := Function.extend e u' 0
  let v := Function.extend e v' 0
  let g : Fin s → MvPolynomial (Fin (n+1)) k := fun i =>
    ∑ j : Fin (deg i), X r ^ (deg i - 1 - j.val) * X l ^ j.val * X (t (c ⟨i,j⟩))
  have ur : u r = 1 := e.injective.extend_apply u' 0 none
  have ul : u l = 0 := e.injective.extend_apply u' 0 (some none)
  have vr : v r = 0 := e.injective.extend_apply v' 0 none
  have vl : v l = 1 := e.injective.extend_apply v' 0 (some none)
  have ut (b : ι) : u (t b) = U b := e.injective.extend_apply u' 0 (some (some b))
  have vt (b : ι) : v (t b) = W b := e.injective.extend_apply v' 0 (some (some b))
  refine ⟨g,u,v,r,l,?_,ur,ul,vr,vl,?_⟩
  · intro i
    apply IsHomogeneous.sum
    intro j _
    have h1 := ((isHomogeneous_X k r).pow (deg i - 1 - j.val)).mul
      ((isHomogeneous_X k l).pow j.val)
    have he : 1 * (deg i - 1 - j.val) + 1 * j.val + 1 = deg i := by omega
    simpa only [he] using h1.mul (isHomogeneous_X k (t (c ⟨i,j⟩)))
  · intro i z
    simp only [g, map_sum, map_mul, map_pow, aeval_X, ur, ul, vr, vl, ut, vt,
      mul_zero, add_zero, one_pow, mul_one, zero_add, one_mul]
    exact h i z

lemma extend_vanish [CharZero k] {K : Type} [Field K] [Algebra k K]
    {d : ℕ} {f g : MvPolynomial σ k} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (u v : σ → K) (t : K)
    (h : ∀ i : Fin (d+1), aeval (fun j => u j + node i * v j) g +
          t * aeval (fun j => u j + node i * v j) f = 0) :
    ∀ a b : K, aeval (fun j => a * u j + b * v j) g +
          t * aeval (fun j => a * u j + b * v j) f = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let F := MvPolynomial.map (algebraMap k K) g + C t * MvPolynomial.map (algebraMap k K) f
  have hh : F.IsHomogeneous d := (hg.map _).add
    (by simpa only [zero_add] using (isHomogeneous_C σ t).mul (hf.map (algebraMap k K)))
  have he (x : σ → K) : eval x F = aeval x g + t * aeval x f := by
    simp only [F, map_add, map_mul, eval_C, ← eval₂_eq_eval_map]
    rfl
  intro a b
  rw [← he]
  apply restrict_all hh u v
  intro i
  rw [he]
  exact h i

set_option maxHeartbeats 600000 in
lemma line_exists [IsAlgClosed k] [CharZero k] (deg : Fin s → ℕ)
    (f : Fin s → MvPolynomial (Fin (n+1)) k) (_hs : 1 < s)
    (hd : ∀ i, 1 ≤ deg i) (hhom : ∀ i, (f i).IsHomogeneous (deg i))
    (hfano : (∑ i, deg i) < n + 1)
    (hnum : (0 : ℤ) ≤ 2 * n - ((∑ i, deg i : ℕ) : ℤ) - s - 2) :
    (linePairs k n s f).Nonempty := by
  obtain ⟨g,u,v,r,l,hg,ur,ul,vr,vl,he⟩ := chart_polys (k := k) deg hd hfano hnum
  let G : Samples deg → MvPolynomial (Samples deg) k :=
    fun z => aeval (fun j => u j + C (node z.2) * v j) (f z.1)
  obtain ⟨K, _, _, t, q, ht, hq⟩ := deformation G
  let E := aeval (R := k) q
  refine specialize f g (E ∘ u) (E ∘ v) ⟨r,l,?_⟩ t ht ?_
  · simp [bracket, ur,ul,vr,vl]
  intro i
  apply extend_vanish (hhom i) (hg i)
  intro z
  have hh := hq ⟨i,z⟩
  have hx := congrArg E (he i z)
  rw [comp_aeval_apply, aeval_X] at hx
  simp only [G, comp_aeval_apply, map_add, map_mul, node, map_natCast] at hh hx
  simpa only [E, Function.comp_def, node, hx] using hh


-- Upper bound. The tangent pencil idea is inspired by Chenglong Yu,
-- arXiv:2610.38812. We use a division argument for several gradient rows.
-- A form is recorded by its coefficients on lists of coordinate indices.
-- Insertion and contraction satisfy the Cartan identity on this larger space.
section Wedge

variable {R B : Type} [CommRing R] [CommRing B] {ι : Type}

abbrev Form (σ R : Type) := List σ → R

def cut (a : σ) (P : Form σ R) : Form σ R := fun l => P (a :: l)

def wedge (g : σ → R) (P : Form σ R) : Form σ R
  | [] => 0
  | a :: l => g a * P l - wedge g (cut a P) l

def pureForm (d : ℕ) (P : Form σ R) : Prop := ∀ l : List σ, l.length ≠ d → P l = 0

def wedged (G : ι → σ → R) : List ι → Form σ R → Form σ R
  | [], P => P
  | j :: J, P => wedge (G j) (wedged G J P)

def killed (G : ι → σ → R) (J : List ι) (P : Form σ R) : Prop :=
  ∀ j ∈ J, wedge (G j) P = 0

lemma cut_wedge (a : σ) (g : σ → R) (P : Form σ R) :
    cut a (wedge g P) = g a • P - wedge g (cut a P) := rfl

lemma wedge_sub (g : σ → R) (P Q : Form σ R) :
    wedge g (P-Q) = wedge g P - wedge g Q := by
  funext l
  induction l generalizing P Q with
  | nil => simp [wedge]
  | cons a l ih =>
    have e : cut a (P-Q) = cut a P - cut a Q := rfl
    rw [wedge, e, ih]
    simp only [Pi.sub_apply, wedge]
    ring

lemma wedge_add (g : σ → R) (P Q : Form σ R) :
    wedge g (P+Q) = wedge g P + wedge g Q := by
  funext l
  induction l generalizing P Q with
  | nil => simp [wedge]
  | cons a l ih =>
    have e : cut a (P+Q) = cut a P + cut a Q := rfl
    rw [wedge, e, ih]
    simp only [Pi.add_apply, wedge]
    ring

lemma wedge_zero (g : σ → R) : wedge g 0 = 0 := by
  simpa using wedge_sub g 0 0

lemma wedge_scale (g : σ → R) (a : R) (P : Form σ R) :
    wedge g (a • P) = a • wedge g P := by
  funext l
  induction l generalizing P with
  | nil => simp [wedge]
  | cons b l ih =>
    have e : cut b (a • P) = a • cut b P := rfl
    rw [wedge, e, ih]
    simp only [Pi.smul_apply, smul_eq_mul, wedge]
    ring

lemma wedge_self (g : σ → R) (P : Form σ R) : wedge g (wedge g P) = 0 := by
  funext l
  induction l generalizing P with
  | nil => rfl
  | cons a l ih =>
    rw [wedge, cut_wedge, wedge_sub, wedge_scale, Pi.sub_apply, ih]
    simp

lemma wedge_swap (g h : σ → R) (P : Form σ R) :
    wedge g (wedge h P) = -wedge h (wedge g P) := by
  funext l
  induction l generalizing P with
  | nil => simp [wedge]
  | cons a l ih =>
    rw [Pi.neg_apply, wedge, wedge, cut_wedge, cut_wedge, wedge_sub, wedge_sub,
        wedge_scale, wedge_scale, Pi.sub_apply, Pi.sub_apply, ih]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    ring

lemma wedge_pure (g : σ → R) {P : Form σ R} {d : ℕ} (h : pureForm d P) :
    pureForm (d+1) (wedge g P) := by
  intro l
  induction l generalizing d P with
  | nil => simp [wedge]
  | cons a l ih =>
    intro hn
    rw [wedge, h l (by simp at hn; exact hn), mul_zero, zero_sub]
    cases d with
    | zero =>
      have he : cut a P = 0 := funext fun z => h _ (by simp)
      simp [he, wedge_zero]
    | succ d =>
      have he : pureForm d (cut a P) := fun z hz => h _ (by simpa)
      rw [ih he (by simpa using hn), neg_zero]

lemma wedged_killed (G : ι → σ → R) (J : List ι) (P : Form σ R) :
    killed G J (wedged G J P) := by
  induction J with
  | nil => simp [killed]
  | cons j J ih =>
    intro i hi
    rw [wedged]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact wedge_self _ _
    · rw [wedge_swap, ih i hi, wedge_zero, neg_zero]

lemma wedge_map (φ : R →+* B) (g : σ → R) (P : Form σ R) :
    φ ∘ wedge g P = wedge (φ ∘ g) (φ ∘ P) := by
  funext l
  induction l generalizing P with
  | nil => simp [wedge]
  | cons a l ih =>
    simp only [Function.comp_apply, wedge, map_sub, map_mul] at ih ⊢
    rw [ih]
    rfl

lemma wedged_map (φ : R →+* B) (G : ι → σ → R) (J : List ι) (P : Form σ R) :
    φ ∘ wedged G J P = wedged (fun j => φ ∘ G j) J (φ ∘ P) := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [wedged, wedge_map, ih, wedged]


lemma wedge_sum {β : Type} (S : Finset β) (g : σ → R) (f : β → Form σ R) :
    wedge g (∑ a ∈ S, f a) = ∑ a ∈ S, wedge g (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wedge_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, wedge_add, ih, Finset.sum_insert ha]

variable [Fintype σ]

def contract (a : σ → R) (P : Form σ R) : Form σ R := ∑ i, a i • cut i P

lemma cartan (a g : σ → R) (P : Form σ R) :
    wedge g (contract a P) = (∑ i, a i * g i) • P - contract a (wedge g P) := by
  rw [contract, wedge_sum, Finset.sum_smul, contract, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [wedge_scale, cut_wedge, smul_sub, smul_smul, sub_sub_cancel]

lemma contract_pure (a : σ → R) {d : ℕ} {P : Form σ R} (h : pureForm (d+1) P) :
    pureForm d (contract a P) := by
  intro l hl
  have he (i : σ) : P (i::l) = 0 := h _ (by simpa using hl)
  simp [contract, Finset.sum_apply, cut, he]

def dualAt (G : ι → σ → R) (x : R) : Prop :=
  ∀ j : ι, ∃ a : σ → R, (∑ i, a i * G j i) = x ∧ ∀ k, k ≠ j → ∑ i, a i * G k i = 0

-- Each parameter has simultaneous dual rows. In the successive quotients,
-- multiplication by a parameter can be cancelled up to the same factor δ.
def depth : ℕ → {R : Type} → [CommRing R] → R → (ι → σ → R) → Prop
  | 0, _, _, _, _ => True
  | n + 1, R, _, δ, G =>
    ∃ x : R, (∀ y : R, x * y = 0 → δ * y = 0) ∧ dualAt G x ∧
      ∃ (B : Type) (_ : CommRing B) (π : R →+* B), Function.Surjective π ∧
        (∀ a, π a = 0 → x ∣ a) ∧ π x = 0 ∧ depth n (π δ) (fun i => π ∘ G i)

lemma split_head {x : R} {G : ι → σ → R} (hd : dualAt G x)
    {j : ι} {J : List ι} (hj : j ∉ J) {P : Form σ R} (hp : killed G (j::J) P) :
    ∃ a : σ → R, wedge (G j) (contract a P) = x • P ∧ killed G J (contract a P) := by
  obtain ⟨a, he, ho⟩ := hd j
  refine ⟨a, ?_, ?_⟩
  · rw [cartan, he, hp _ (by simp)]
    simp [contract, show ∀ i : σ, cut i (0 : Form σ R) = 0 from fun i => rfl]
  · intro k hk
    have hkj : k ≠ j := fun e => hj (e ▸ hk)
    rw [cartan, ho _ hkj, hp _ (List.mem_cons_of_mem _ hk)]
    simp [contract, show ∀ i : σ, cut i (0 : Form σ R) = 0 from fun i => rfl]

omit [Fintype σ] in
lemma cancel_up {x δ : R} (h : ∀ y, x * y = 0 → δ * y = 0)
    {P Q : Form σ R} (he : x • P = x • Q) : δ • P = δ • Q := by
  funext l
  change δ * P l = δ * Q l
  apply sub_eq_zero.mp
  rw [← mul_sub]
  apply h
  rw [mul_sub, sub_eq_zero]
  exact congrFun he l

lemma small_killed {δ x : R} {G : ι → σ → R}
    (hc : ∀ y, x * y = 0 → δ * y = 0) (hd : dualAt G x)
    (J : List ι) (hj : J.Nodup) {P : Form σ R} (hp : killed G J P) :
    ∀ l : List σ, l.length < J.length → δ ^ J.length * P l = 0 := by
  induction J generalizing P with
  | nil => simp
  | cons j J ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hj
    obtain ⟨a,he,hq⟩ := split_head hd hne hp
    intro l hl
    simp only [List.length_cons] at hl ⊢
    have hw : ∀ (L : List σ), L.length ≤ J.length →
        wedge (G j) (δ ^ J.length • contract a P) L = 0 := by
      have hx := ih hn hq
      suffices ∀ (Q : Form σ R) (L : List σ), L.length ≤ J.length →
          (∀ z : List σ, z.length < L.length → Q z = 0) → wedge (G j) Q L = 0 from
        fun L hL => this _ L hL (fun z hz => hx z (hz.trans_le hL))
      intro Q L
      induction L generalizing Q with
      | nil => intros; rfl
      | cons a L ihL =>
        intro hL hQ
        simp only [List.length_cons] at hL
        rw [wedge, hQ L (by simp), mul_zero, ihL _ (by omega) (fun z hz => ?_), sub_zero]
        exact hQ (a::z) (by simpa using hz)
    have ht := hw l (by omega)
    rw [wedge_scale, he, smul_comm, Pi.smul_apply, smul_eq_mul] at ht
    rw [pow_succ', mul_assoc]
    exact hc _ ht

omit [Fintype σ] in
lemma wedged_zero (G : ι → σ → R) (J : List ι) : wedged G J 0 = 0 := by
  induction J with
  | nil => rfl
  | cons j J ih => rw [wedged, ih, wedge_zero]

def selectDegree (d : ℕ) (P : Form σ R) : Form σ R :=
  fun l => if l.length = d then P l else 0

omit [Fintype σ] in
lemma wedge_select (g : σ → R) (P : Form σ R) (d : ℕ) :
    wedge g (selectDegree d P) = selectDegree (d+1) (wedge g P) := by
  funext l
  induction l generalizing P d with
  | nil => simp [wedge,selectDegree]
  | cons a l ih =>
    cases d with
    | zero =>
      have h : cut a (selectDegree 0 P) = 0 := by ext; simp [cut,selectDegree]
      rw [wedge, h, wedge_zero]
      cases l <;> simp [selectDegree,wedge]
    | succ d =>
      have h : cut a (selectDegree (d+1) P) = selectDegree d (cut a P) := by
        ext; simp [selectDegree,cut]
      rw [wedge,h,ih]
      by_cases hl : l.length = d+1 <;> simp [selectDegree,wedge,hl]

def cost (s : ℕ) : ℕ → ℕ
  | 0 => s
  | d + 1 => cost s d + (1 + cost s d)

lemma cost_ge (s d : ℕ) : s ≤ cost s d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [cost]; omega

-- Contract against a dual, divide in the quotient, then lift and cancel.
-- The number of factors δ depends only on the form degree and number of rows.
lemma division_step {δ x : R} {G : ι → σ → R}
    (hc : ∀ y, x * y = 0 → δ * y = 0) (hd : dualAt G x)
    {j : ι} {J : List ι} (hj : j ∉ J) {P : Form σ R} (hp : killed G (j :: J) P)
    (π : R →+* B) (hπ : Function.Surjective π) (hk : ∀ a, π a = 0 → x ∣ a) (hz : π x = 0)
    (e : ℕ) (d : ℕ) (hP : pureForm (d+1) P)
    (ih : ∀ Q : Form σ B, pureForm d Q → killed (fun i => π ∘ G i) (j::J) Q →
      ∃ U, (π δ) ^ e • Q = wedged (fun i => π ∘ G i) (j::J) U) :
    ∃ W : Form σ R, pureForm d W ∧ killed G J W ∧ wedge (G j) W = δ ^ (1+e) • P := by
  obtain ⟨a,he,hq⟩ := split_head hd hj hp
  let Q := contract a P
  have hm : killed (fun i => π ∘ G i) (j::J) (π ∘ Q) := by
    intro i hi
    rw [← wedge_map]
    rcases List.mem_cons.mp hi with rfl | hi
    · unfold Q
      rw [he]
      ext; simp [hz]
    · rw [show wedge (G i) Q = 0 from hq i hi]
      ext; simp
  have hqm : pureForm d (π ∘ Q) := by
    intro l hl
    exact (congrArg π (contract_pure a hP l hl)).trans (map_zero _)
  obtain ⟨U',hU'⟩ := ih _ hqm hm
  choose U hU using fun l => hπ (U' l)
  have hUk : π ∘ (δ ^ e • Q - wedged G (j::J) U) = 0 := by
    have h1 : π ∘ (δ ^ e • Q) = (π δ)^e • (π ∘ Q) := by ext; simp
    have h2 : π ∘ U = U' := funext hU
    have h3 := (h1.trans hU').trans ((by rw [wedged_map,h2] : π ∘ wedged G (j::J) U =
      wedged (fun i => π ∘ G i) (j::J) U')).symm
    funext l
    exact (map_sub π _ _).trans (sub_eq_zero.mpr (congrFun h3 l))
  choose W hW using fun l => hk _ (congrFun hUk l)
  have hw : x • W = δ ^ e • Q - wedged G (j::J) U := (funext hW).symm
  have hwj : wedge (G j) (δ • W) = δ ^ (1+e) • P := by
    rw [wedge_scale, pow_add, pow_one, mul_smul]
    apply cancel_up hc
    rw [← wedge_scale, hw, wedge_sub, wedge_scale, wedged_killed _ _ _ _ (by simp),
      sub_zero, smul_comm x]
    exact congrArg (fun f : Form σ R => δ ^ e • f) he
  have hwk : killed G J (δ • W) := by
    intro i hi
    rw [wedge_scale, ← show δ • (0 : Form σ R) = 0 from smul_zero _]
    apply cancel_up hc
    rw [← wedge_scale, hw, wedge_sub, wedge_scale, show wedge (G i) Q = 0 from hq i hi,
      wedged_killed G _ _ _ (List.mem_cons_of_mem _ hi), smul_zero, smul_zero, sub_zero]
  refine ⟨selectDegree d (δ • W), fun l hl => if_neg hl, ?_, ?_⟩
  · intro i hi
    rw [wedge_select, hwk i hi]
    ext; simp [selectDegree]
  · rw [wedge_select, hwj]
    funext l
    by_cases hl : l.length = d+1
    · exact if_pos hl
    · simp [selectDegree, hl, hP l hl]


lemma division {δ : R} {G : ι → σ → R} {t : ℕ} (hd : depth (t+1) δ G)
    (d : ℕ) (J : List ι) (hj : J.Nodup) (hs : J.length ≤ s)
    (hc : d+2 ≤ J.length + (t+1)) {P : Form σ R} (hpp : pureForm d P)
    (hp : killed G J P) : ∃ U, δ ^ cost s d • P = wedged G J U := by
  induction d using Nat.strong_induction_on generalizing R J t with
  | h d ih =>
    by_cases hsmall : d < J.length
    · obtain ⟨x,hx,hdx,_⟩ := hd
      refine ⟨0, ?_⟩
      rw [wedged_zero]
      funext l
      by_cases h : l.length < J.length
      · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (hs.trans (cost_ge s d))
        rw [hm, pow_add, mul_comm, mul_smul, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, small_killed hx hdx J hj hp l h, mul_zero]
        rfl
      · simp [hpp l (by omega)]
    cases J with
    | nil => exact ⟨_,rfl⟩
    | cons j J =>
      simp only [List.length_cons] at hsmall hs hc
      obtain ⟨hn,hJ⟩ := List.nodup_cons.mp hj
      cases d with
      | zero => omega
      | succ d =>
        cases t with
        | zero => omega
        | succ t =>
          obtain ⟨x,hx,hg,B,_,π,hπ,hk,hz,hb⟩ := hd
          obtain ⟨W,hw,hwk,hwe⟩ := division_step hx hg hn hp π hπ hk hz
            (cost s d) d hpp (fun Q h₁ h₂ => ih d (by omega) hb (j::J) hj hs (by simp; omega) h₁ h₂)
          have hd' : depth (t+1+1) δ G := ⟨x,hx,hg,B,inferInstance,π,hπ,hk,hz,hb⟩
          obtain ⟨U,hU⟩ := ih d (by omega) hd' J hJ (by omega) (by omega) hw hwk
          exact ⟨U, by rw [wedged, ← hU, wedge_scale, hwe, ← mul_smul, ← pow_add, cost]⟩

end Wedge

-- Spread the coefficients over the integers and reduce at a sufficiently large prime.
-- Frobenius multiplies all orders of vanishing by p while the cost stays fixed.
section Reduction
variable {R : Type} [CommRing R]

lemma big_prime [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]
    (a : R) (ha : a ≠ 0) (n : ℕ) :
    ∃ (F : Type) (_ : Field F) (φ : R →+* F) (p : ℕ), p.Prime ∧
      CharP F p ∧ n < p ∧ φ a ≠ 0 := by
  have hj : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro P hP
    by_cases h : P = ⊥
    · subst P
      apply bot_unique
      intro x hx
      obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp hx 3
      rw [Ideal.mem_bot] at hz ⊢
      have he : z * (3*x+1) = 1 := by linarith
      have hu : IsUnit (3*x+1) := ⟨⟨_,z, (mul_comm _ z).trans he, he⟩,rfl⟩
      rcases Int.isUnit_iff.mp hu with h|h <;> omega
    · have : P.IsMaximal := hP.isMaximal_of_ne_bot h
      exact Ideal.jacobson_eq_self_of_isMaximal
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ)
  have hn : a * (n.factorial : R) ∉ (⊥ : Ideal R).jacobson := by
    rw [← Ideal.radical_eq_jacobson, Ideal.IsPrime.radical (inferInstance : (⊥ : Ideal R).IsPrime)]
    exact mul_ne_zero ha (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [Ideal.jacobson, Ideal.mem_sInf] at hn
  push Not at hn
  obtain ⟨M,⟨_,hM⟩,hx⟩ := hn
  let F := R ⧸ M
  let _ : Field F := Ideal.Quotient.field M
  let φ : R →+* F := Ideal.Quotient.mk M
  have hu : φ a * (n.factorial : F) ≠ 0 := by
    rw [← map_natCast φ, ← map_mul]
    exact fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hf : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing _ _
  have hp : (ringChar F).Prime := by
    rcases CharP.char_is_prime_or_zero F (ringChar F) with h | h
    · exact h
    · have hc0 : CharP F 0 := h ▸ ringChar.charP F
      have hc : CharZero F := CharP.charP_to_charZero F
      exact (Int.not_isField (isField_of_isIntegral_of_isField
        (FaithfulSMul.algebraMap_injective ℤ F) (Field.toIsField F))).elim
  refine ⟨F, inferInstance, φ, ringChar F, hp, inferInstance, ?_, left_ne_zero_of_mul hu⟩
  by_contra! he
  exact right_ne_zero_of_mul hu ((CharP.cast_eq_zero_iff F (ringChar F) _).mpr
    (Nat.dvd_factorial hp.pos he))

lemma coeff_lift [Algebra.FiniteType ℤ R] (φ : R →+* k[X]) :
    ∃ (T : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ T) (ψ : R →+* T[X]),
      ∀ a : R, (ψ a).map T.val.toRingHom = φ a := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType ℤ R).out
  let t := s.biUnion fun a => (φ a).support.image (φ a).coeff
  let T := Algebra.adjoin ℤ (t : Set k)
  have hT : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp ⟨t,rfl⟩
  let π := Polynomial.mapRingHom T.val.toRingHom
  have hl (a : R) : ∃ q : T[X], π q = φ a := by
    have h : a ∈ Algebra.adjoin ℤ (s : Set R) := hs.symm ▸ Algebra.mem_top
    induction h using Algebra.adjoin_induction with
    | mem a ha =>
      apply (Polynomial.lifts_iff_coeff_lifts (f := T.val.toRingHom) (φ a)).mpr
      intro i
      by_cases hi : i ∈ (φ a).support
      · exact ⟨⟨_,Algebra.subset_adjoin (Finset.mem_biUnion.mpr
          ⟨a,ha,Finset.mem_image_of_mem _ hi⟩ : (φ a).coeff i ∈ t)⟩,rfl⟩
      · exact ⟨0,(map_zero _).trans (Polynomial.notMem_support_iff.mp hi).symm⟩
    | algebraMap n => exact ⟨(n : T[X]), by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨x+y, by rw [map_add, hx, hy, map_add]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact ⟨x*y, by rw [map_mul, hx, hy, map_mul]⟩
  choose ψ hψ using hl
  have hinj : Function.Injective π := Polynomial.map_injective _ (show Function.Injective T.val.toRingHom from Subtype.val_injective)
  let f : R →+* T[X] :=
    { toFun := ψ
      map_one' := hinj (by rw [hψ, map_one, map_one])
      map_zero' := hinj (by rw [hψ, map_zero, map_zero])
      map_add' a b := hinj (by rw [map_add π, hψ, hψ, hψ, map_add])
      map_mul' a b := hinj (by rw [map_mul π, hψ, hψ, hψ, map_mul]) }
  exact ⟨T,hT,f,hψ⟩
lemma reduce_poly [Algebra.FiniteType ℤ R] [CharZero k] (φ : R →+* k[X])
    (a : R) (ha : φ a ≠ 0) (n : ℕ) :
    ∃ (F : Type) (_ : Field F) (ψ : R →+* F[X]) (p : ℕ), p.Prime ∧ CharP F p ∧ n < p ∧
      ψ a ≠ 0 ∧ (∀ r, (ψ r).natDegree ≤ (φ r).natDegree) ∧
      (∀ r m, Polynomial.X ^ m ∣ φ r → Polynomial.X ^ m ∣ ψ r) := by
  obtain ⟨T,_,f,hf⟩ := coeff_lift φ
  have hn : f a ≠ 0 := fun h => ha (by rw [← hf, h, Polynomial.map_zero])
  obtain ⟨F,_,g,p,hp,hc,hbig,hne⟩ := big_prime (f a).leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr hn) n
  let ψ := (Polynomial.mapRingHom g).comp f
  have inj : Function.Injective T.val.toRingHom := Subtype.val_injective
  refine ⟨F,inferInstance,ψ,p,hp,hc,hbig,?_,?_,?_⟩
  · intro h
    apply hne
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map]
    change (ψ a).coeff _ = _
    rw [h, Polynomial.coeff_zero]
  · intro r
    rw [← hf, Polynomial.natDegree_map_eq_of_injective inj]
    exact Polynomial.natDegree_map_le
  · intro r m h
    rw [← hf, Polynomial.X_pow_dvd_iff] at h
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    change ((f r).map g).coeff i = _
    rw [Polynomial.coeff_map]
    have he := h i hi
    rw [Polynomial.coeff_map, map_eq_zero_iff _ inj] at he
    rw [he, map_zero]


variable {ι η B : Type} [CommRing B]

lemma wedge_dvd (g : σ → k[X]) (P : Form σ k[X]) (u v : ℕ)
    (hg : ∀ i, Polynomial.X ^ u ∣ g i) (hP : ∀ l, Polynomial.X ^ v ∣ P l) (l : List σ) :
    Polynomial.X ^ (u+v) ∣ wedge g P l := by
  induction l generalizing P with
  | nil => simp [wedge]
  | cons a l ih =>
    rw [wedge]
    exact dvd_sub (by rw [pow_add]; exact mul_dvd_mul (hg a) (hP l))
      (ih (cut a P) fun z => hP _)

lemma wedged_dvd (G : ι → σ → k[X]) (P : Form σ k[X]) (a : ι → ℕ)
    (hg : ∀ i j, Polynomial.X ^ a i ∣ G i j) (J : List ι) (l : List σ) :
    Polynomial.X ^ (J.map a).sum ∣ wedged G J P l := by
  induction J generalizing l with
  | nil => simp
  | cons i J ih =>
    rw [List.map_cons, List.sum_cons, wedged]
    exact wedge_dvd _ _ _ _ (hg i) ih l

lemma killed.map {G : ι → σ → R} {J : List ι} {P : Form σ R} (h : killed G J P)
    (φ : R →+* B) : killed (fun j => φ ∘ G j) J (φ ∘ P) := by
  intro j hj
  rw [← wedge_map, h j hj]
  funext l
  exact map_zero φ

lemma pureForm.map {P : Form σ R} {d : ℕ} (h : pureForm d P)
    (φ : R →+* B) : pureForm d (φ ∘ P) := by
  intro l hl
  simp [h l hl]

variable [Fintype σ]

lemma dualAt.map {G : ι → σ → R} {x : R} (h : dualAt G x)
    (φ : R →+* B) : dualAt (fun j => φ ∘ G j) (φ x) := by
  intro j
  obtain ⟨a,ha,hk⟩ := h j
  refine ⟨φ ∘ a, ?_, ?_⟩
  · rw [← ha, map_sum]
    simp only [Function.comp_apply, map_mul]
  · intro i hi
    simpa only [Function.comp_apply, map_sum, map_mul, map_zero] using congrArg φ (hk i hi)

lemma depth_ops (z : η → R) (δ : R) (G : ι → σ → R) (D : η → R →+ R)
    (hc : ∀ i a, D i (z i * a) = δ * a)
    (hm : ∀ i j, j ≠ i → ∀ a, D i (z j * a) = z j * D i a)
    (I : Ideal R) (J : List η) (hn : J.Nodup)
    (hd : ∀ j ∈ J, dualAt (fun i => Ideal.Quotient.mk I ∘ G i) (Ideal.Quotient.mk I (z j)))
    (hi : ∀ j ∈ J, ∀ a ∈ I, D j a ∈ I) :
    depth J.length (Ideal.Quotient.mk I δ) (fun i => Ideal.Quotient.mk I ∘ G i) := by
  induction J generalizing I with
  | nil => trivial
  | cons j J ih =>
    have ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    let H := I ⊔ Ideal.span {z j}
    have h : I ≤ H := le_sup_left
    let π := Ideal.Quotient.factor h
    rw [List.length_cons, depth]
    refine ⟨_,?_,hd j (by simp),R ⧸ H,inferInstance,π,Ideal.Quotient.factor_surjective h,?_,?_,?_⟩
    · intro y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
      intro hy
      rw [← hc j]
      exact hi j (by simp) _ hy
    · intro y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [show π (Ideal.Quotient.mk I a) = Ideal.Quotient.mk H a from rfl,
        Ideal.Quotient.eq_zero_iff_mem]
      intro ha
      obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, zero_add]
      exact map_dvd _ (Ideal.mem_span_singleton.mp hc)
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (show z j ∈ H from (show Ideal.span {z j} ≤ H from le_sup_right) (Ideal.subset_span (Set.mem_singleton _)))
    · apply ih H hn'
      · intro i hi'
        exact (hd i (by simp [hi'])).map π
      · intro i hi' a ha
        obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp ha
        obtain ⟨e,rfl⟩ := Ideal.mem_span_singleton.mp hc
        rw [map_add, hm i j (fun he => hj (he.symm ▸ hi'))]
        exact Submodule.mem_sup.mpr
          ⟨_,hi i (by simp [hi']) _ hb,_,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),rfl⟩


def operators (z : η → R) (δ : R) : Prop :=
  ∀ m : ℕ, ∃ D : η → R →+ R, (∀ i a, D i (z i ^ m * a) = δ * a) ∧
    (∀ i j, j ≠ i → ∀ a, D i (z j ^ m * a) = z j ^ m * D i a)

variable [Fintype ι] [Fintype η]

set_option maxHeartbeats 1000000 in
lemma degree_bound_fg [Algebra.FiniteType ℤ R] [CharZero k]
    (φ : R →+* k[X]) {δ : R} {z : η → R} (hop : operators z δ)
    (hδ : φ δ ≠ 0) (G : ι → σ → R) (a : ι → ℕ)
    (ha : ∀ i j, Polynomial.X ^ a i ∣ φ (G i j)) (hd : ∀ i, dualAt G (z i))
    (t : ℕ) (ht : Fintype.card η = t+1)
    (d : ℕ) (hc : d+2 ≤ Fintype.card ι + Fintype.card η)
    {P : Form σ R} (hp : pureForm d P) (hk : ∀ i, wedge (G i) P = 0)
    (l : List σ) (hl : φ (P l) ≠ 0) : ∑ i, a i ≤ (φ (P l)).natDegree := by
  classical
  let c := cost (Fintype.card ι) d
  obtain ⟨F,_,ψ,p,hprime,hchar,hbig,hn,hdeg,hord⟩ :=
    reduce_poly φ (δ * P l) (by rw [map_mul]; exact mul_ne_zero hδ hl) (c * (φ δ).natDegree)
  rw [map_mul] at hn
  have : Fact p.Prime := ⟨hprime⟩
  let I := Ideal.span {(p : R)}
  let π := Ideal.Quotient.mk I
  let B := R ⧸ I
  have hψ : ∀ a ∈ I, ψ a = 0 := by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_natCast, CharP.cast_eq_zero F[X] p, zero_mul]
  let f := Ideal.Quotient.lift I ψ hψ
  have : Nontrivial B := f.domain_nontrivial
  have : CharP B p := (CharP.charP_iff_prime_eq_zero hprime).mpr (by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  let ρ := (frobenius B p).comp π
  let H := fun i => ρ ∘ G i
  obtain ⟨D,he,hm⟩ := hop p
  have hh : depth (t+1) (π δ) H := by
    let J := (Finset.univ : Finset η).toList
    have hJ : J.length = t+1 := by simp [J,ht]
    rw [← hJ]
    have hH : H = fun i => π ∘ fun j => (G i j)^p := by
      funext i j
      simp only [H, ρ, Function.comp_apply, RingHom.comp_apply, frobenius_def, map_pow]
    rw [hH]
    apply depth_ops (fun i => z i ^ p) δ _ D he hm I J (Finset.nodup_toList _)
    · intro i _
      rw [← hH, map_pow]
      exact (hd i).map ρ
    · intro i _ b hb
      obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hb
      apply Ideal.mem_span_singleton.mpr
      exact ⟨D i u, by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
  let J := (Finset.univ : Finset ι).toList
  have hJ : J.length = Fintype.card ι := by simp [J]
  have hP : killed G J P := fun i _ => hk i
  obtain ⟨U,hU⟩ := division hh d J (Finset.nodup_toList _) hJ.le
    (by rw [hJ, ← ht]; exact hc) (hp.map ρ) (hP.map ρ)
  have heq : ψ δ ^ c * (ψ (P l)) ^ p = wedged (fun i => f ∘ H i) J (f ∘ U) l := by
    rw [← wedged_map, ← hU]
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow,
      ρ, RingHom.comp_apply, frobenius_def]
    rfl
  have hdiv : Polynomial.X ^ (p * ∑ i, a i) ∣ ψ δ ^ c * (ψ (P l)) ^ p := by
    rw [heq]
    have hje : p * ∑ i, a i = (J.map (fun i => p * a i)).sum := by
      rw [Finset.mul_sum, ← List.sum_toFinset _ (Finset.nodup_toList _)]
      simp
    rw [hje]
    apply wedged_dvd
    intro i j
    rw [mul_comm, pow_mul]
    change _ ∣ f ((π (G i j)) ^ p)
    rw [map_pow]
    exact pow_dvd_pow_of_dvd (hord _ _ (ha i j)) _
  have hne := mul_ne_zero (pow_ne_zero c (left_ne_zero_of_mul hn))
    (pow_ne_zero p (right_ne_zero_of_mul hn))
  have hle := (Polynomial.natDegree_le_of_dvd hdiv hne).trans Polynomial.natDegree_mul_le
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
  by_contra! hc'
  have hmul := Nat.mul_le_mul_left p (show (φ (P l)).natDegree + 1 ≤ ∑ i, a i from hc')
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have h₁ := Nat.mul_le_mul_left p (hdeg (P l))
  have h₂ := Nat.mul_le_mul_left c (hdeg δ)
  omega


end Reduction

-- A finite module over a polynomial ring has a free submodule containing a
-- fixed nonzero scalar multiple of the whole module. Divide by monomials in
-- these coordinates and keep a finite type subring stable under the operations.
section Lattice

variable {B R : Type} [CommRing B] [IsDomain B] [CommRing R] [Algebra B R]

lemma lattice_base (B : Type) [CommRing B] [IsDomain B] [Algebra B R] (S : Finset R) :
    ∃ (T : Finset R) (δ : B), δ ≠ 0 ∧ LinearIndepOn B id (T : Set R) ∧
      ∀ x ∈ S, δ • x ∈ Submodule.span B (T : Set R) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,1,one_ne_zero,by simp,by simp⟩
  | insert x S _ ih =>
    obtain ⟨T,δ,hδ,hT,hS⟩ := ih
    by_cases h : ∀ r : B, r • x ∈ Submodule.span B (T : Set R) → r = 0
    · refine ⟨insert x T,δ,hδ,by simpa using hT.id_insert' h,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.span_mono (show (T : Set R) ⊆ ↑(insert x T : Finset R) from
          by simp) (hS _ hy)
    · push Not at h
      obtain ⟨r,hr,hn⟩ := h
      refine ⟨T,r*δ,mul_ne_zero hn hδ,hT,?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rw [mul_comm, mul_smul]
        exact Submodule.smul_mem _ _ hr
      · rw [mul_smul]
        exact Submodule.smul_mem _ _ (hS _ hy)

lemma lattice (B : Type) [CommRing B] [IsDomain B] (R : Type) [CommRing R] [Algebra B R]
    [Module.Finite B R] :
    ∃ (δ : B) (β : Type) (_ : Fintype β) (v : β → R) (e : R →ₗ[B] β → B),
      δ ≠ 0 ∧ ∀ x, ∑ i, e x i • v i = δ • x := by
  classical
  obtain ⟨S,hS⟩ := (inferInstance : Module.Finite B R).fg_top
  obtain ⟨T,δ,hδ,hT,h⟩ := lattice_base B S
  let v : T → R := Subtype.val
  have hv : LinearIndependent B v := hT
  have hm : ∀ x : R, δ • x ∈ Submodule.span B (Set.range v) := by
    have hr : Set.range v = (T : Set R) := Subtype.range_coe
    rw [hr]
    intro x
    have hx : x ∈ Submodule.span B (S : Set R) := by rw [hS]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact h _ hx
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  let g := (δ • (LinearMap.id : R →ₗ[B] R)).codRestrict (Submodule.span B (Set.range v)) hm
  let e := (Finsupp.linearEquivFunOnFinite B B T).toLinearMap.comp (hv.repr.comp g)
  refine ⟨δ,T,inferInstance,v,e,hδ,?_⟩
  intro x
  have he := hv.linearCombination_repr (g x)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at he
  exact he

variable {η β : Type}

lemma div_other (i j : η) (h : j ≠ i) (n m : ℕ) (b : MvPolynomial η k) :
    (X j ^ n * b).divMonomial (Finsupp.single i m) =
      X j ^ n * b.divMonomial (Finsupp.single i m) := by
  classical
  ext d
  rw [coeff_divMonomial, X_pow_eq_monomial, coeff_monomial_mul', coeff_monomial_mul']
  simp only [Finsupp.single_le_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
    zero_add, one_mul, coeff_divMonomial]
  split
  · rename_i hd
    rw [add_tsub_assoc_of_le (Finsupp.single_le_iff.mpr hd)]
  · rfl

lemma div_range {K : Type} [CommRing K] (φ : K →+* k) (a : η →₀ ℕ)
    {b : MvPolynomial η k} (hb : b ∈ (MvPolynomial.map φ).range) :
    b.divMonomial a ∈ (MvPolynomial.map φ).range := by
  obtain ⟨c,rfl⟩ := hb
  refine ⟨c.divMonomial a, ?_⟩
  ext
  rw [coeff_map, coeff_divMonomial, coeff_divMonomial, coeff_map]

lemma lattice_subring (U : Set (MvPolynomial η k)) (hU : U.Finite) :
    ∃ T : Subalgebra ℤ k, Algebra.FiniteType ℤ T ∧ U ⊆ Set.range (MvPolynomial.map T.val.toRingHom) := by
  classical
  let t := hU.toFinset.biUnion fun a => a.coeffs
  let T := Algebra.adjoin ℤ (t : Set k)
  refine ⟨T,T.fg_iff_finiteType.mp ⟨t,rfl⟩,?_⟩
  intro a ha
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  exact ⟨⟨c,Algebra.subset_adjoin (show c ∈ t from
    Finset.mem_biUnion.mpr ⟨a,by simpa using ha,hc⟩)⟩,rfl⟩

variable [Fintype η] [Fintype β]

omit [IsDomain B] [Fintype β] in
lemma spread_coe {γ : Type} [Fintype γ] (v : γ → R)
    (e : R →ₗ[B] β → B)
    {K : Type} [CommRing K] (φ : K →+* B)
    (h1 : 1 ∈ Set.range v)
    (he : ∀ i j, e (v i) j ∈ φ.range)
    (hm : ∀ i j, ∃ c : γ → B, (∀ t, c t ∈ φ.range) ∧ ∑ t, c t • v t = v i * v j)
    [Algebra K R] (hφ : ∀ a, algebraMap K R a = algebraMap B R (φ a))
    {x : R} (hx : x ∈ Algebra.adjoin K (Set.range v)) : ∀ j, e x j ∈ φ.range := by
  let good := fun x => ∀ i j, e (x * v i) j ∈ φ.range
  have step : ∀ a, a ∈ Algebra.adjoin K (Set.range v) → ∀ b, good b → good (a*b) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨u,rfl⟩ := ha
      intro b hb i j
      obtain ⟨c,hc,hs⟩ := hm u i
      rw [mul_comm (v u), mul_assoc, ← hs, Finset.mul_sum, map_sum, Finset.sum_apply]
      apply Subring.sum_mem
      intro t _
      rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul]
      exact φ.range.mul_mem (hc t) (hb t j)
    | algebraMap a =>
      intro b hb i j
      rw [mul_assoc, hφ, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]
      exact φ.range.mul_mem (RingHom.mem_range_self _ _) (hb i j)
    | add a b _ _ ha hb =>
      intro u hu i j
      rw [add_mul, add_mul, map_add, Pi.add_apply]
      exact φ.range.add_mem (ha u hu i j) (hb u hu i j)
    | mul a b _ _ ha hb =>
      intro u hu
      rw [mul_assoc]
      exact ha _ (hb _ hu)
  have h := step x hx 1 (by simpa [good] using he)
  obtain ⟨i,hi⟩ := h1
  simpa [hi] using h i

variable [Algebra (MvPolynomial η k) R] [Module.Finite (MvPolynomial η k) R]

set_option maxHeartbeats 800000 in
lemma spread (v : β → R) (e : R →ₗ[MvPolynomial η k] β → MvPolynomial η k)
    (U : Set R) (hU : U.Finite) :
    ∃ (S : Subalgebra ℤ R), Algebra.FiniteType ℤ S ∧ U ⊆ ↑S ∧
      (∀ i : η, algebraMap (MvPolynomial η k) R (X i) ∈ S) ∧
      ∀ x ∈ S, ∀ i : η, ∀ m : ℕ, ∑ j, ((e x j).divMonomial (Finsupp.single i m)) • v j ∈ S := by
  classical
  obtain ⟨V,hV⟩ := (inferInstance : Module.Finite (MvPolynomial η k) R).fg_top
  let W := insert (1 : R) (V ∪ hU.toFinset ∪ Finset.univ.image v)
  let w : W → R := Subtype.val
  have hr : Set.range w = (W : Set R) := Subtype.range_coe
  have hW : Submodule.span (MvPolynomial η k) (Set.range w) = ⊤ := by
    apply top_unique
    rw [← hV, hr]
    exact Submodule.span_mono (by simp [W]; grind)
  have hm (i j : W) : ∃ c : W → MvPolynomial η k, ∑ t, c t • w t = w i * w j :=
    (Submodule.mem_span_range_iff_exists_fun _).mp (by rw [hW]; trivial)
  choose c hc using hm
  let Z := Set.range (fun ij : W × β => e (w ij.1) ij.2) ∪
    Set.range (fun ijl : W × W × W => c ijl.1 ijl.2.1 ijl.2.2)
  obtain ⟨T,hT,hZ⟩ := lattice_subring Z ((Set.finite_range _).union (Set.finite_range _))
  let K := MvPolynomial η T
  let φ : K →+* MvPolynomial η k := MvPolynomial.map T.val.toRingHom
  let : Algebra K R := ((algebraMap (MvPolynomial η k) R).comp φ).toAlgebra
  let S := Algebra.adjoin K (Set.range w)
  have hft : Algebra.FiniteType ℤ S := by
    have ht : Algebra.FiniteType ℤ K := Algebra.FiniteType.trans hT
      (inferInstance : Algebra.FiniteType T (MvPolynomial η T))
    exact ht.trans (S.fg_iff_finiteType.mp ⟨W,by rw [← hr]⟩)
  refine ⟨S.restrictScalars ℤ,hft,?_,?_,?_⟩
  · intro x hx
    apply Algebra.subset_adjoin (R := K) (s := Set.range w)
    rw [hr]
    simp [W,hx]
  · intro i
    have h : algebraMap (MvPolynomial η k) R (X i) = algebraMap K R (X i) := by
      change _ = algebraMap (MvPolynomial η k) R (φ (X i))
      exact congrArg _ (map_X T.val.toRingHom i).symm
    rw [h]
    exact S.algebraMap_mem _
  · intro x hx i m
    have hxe : ∀ j, e x j ∈ φ.range :=
      spread_coe w e φ (by simp [hr,W])
        (fun i j => hZ (Or.inl ⟨(i,j),rfl⟩))
        (fun i j => ⟨c i j,fun t => hZ (Or.inr ⟨(i,j,t),rfl⟩),hc i j⟩) (fun _ => rfl) hx
    change _ ∈ S
    apply S.sum_mem
    intro j _
    obtain ⟨b,hb⟩ := div_range T.val.toRingHom (Finsupp.single i m) (hxe j)
    rw [← hb, Algebra.smul_def]
    apply S.mul_mem (S.algebraMap_mem b)
    apply Algebra.subset_adjoin
    rw [hr]
    simp [W]


set_option maxHeartbeats 1000000 in
lemma spread_ops (inj : Function.Injective (algebraMap (MvPolynomial η k) R))
    (N : η → ℕ) (U : Set R) (hU : U.Finite) :
    ∃ (S : Subalgebra ℤ R) (_ : Algebra.FiniteType ℤ S) (δ : S) (z : η → S),
      U ⊆ ↑S ∧ (∀ i, (z i : R) = algebraMap (MvPolynomial η k) R (X i) ^ N i) ∧
      δ ≠ 0 ∧ operators z δ := by
  obtain ⟨δ,β,_,v,e,hδ,he⟩ := lattice (MvPolynomial η k) R
  let α := algebraMap (MvPolynomial η k) R
  obtain ⟨S,hS,hU',hz,hd⟩ := spread v e (insert (α δ) U) (hU.insert _)
  let z := fun i : η => (⟨α (X i) ^ N i,S.pow_mem (hz i) _⟩ : S)
  let d : S := ⟨α δ,hU' (Set.mem_insert _ _)⟩
  refine ⟨S,hS,d,z,(Set.subset_insert _ _).trans hU',fun _ => rfl,?_,?_⟩
  · exact fun h => hδ (inj ((congrArg Subtype.val h).trans (map_zero _).symm))
  intro m
  let D : η → S →+ S := fun i =>
    { toFun := fun a => ⟨_,hd a a.property i (N i * m)⟩
      map_zero' := by
        apply Subtype.ext
        change ∑ j, ((e (0 : R) j).divMonomial (Finsupp.single i (N i*m))) • v j = 0
        simp
      map_add' := by
        intro a b
        apply Subtype.ext
        simp only [Subalgebra.coe_add, map_add, Pi.add_apply, add_divMonomial, add_smul,
          Finset.sum_add_distrib] }
  have hmul (i : η) (a : S) (j : β) :
      e ((z i ^ m * a : S) : R) j = X i ^ (N i * m) * e a j := by
    change e ((α (X i) ^ N i)^m * (a : R)) j = _
    rw [← pow_mul, ← map_pow, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨D,?_,?_⟩
  · intro i a
    apply Subtype.ext
    change ∑ j, ((e ↑(z i ^ m * a) j).divMonomial (Finsupp.single i (N i*m))) • v j =
      α δ * a
    simp only [hmul, X_pow_eq_monomial, divMonomial_monomial_mul]
    exact (he a).trans (Algebra.smul_def _ _)
  · intro i j hj a
    apply Subtype.ext
    change ∑ t, ((e ↑(z j ^ m * a) t).divMonomial (Finsupp.single i (N i*m))) • v t =
      (α (X j) ^ N j)^m * ∑ t, ((e ↑a t).divMonomial (Finsupp.single i (N i*m))) • v t
    rw [← pow_mul, ← map_pow, ← Algebra.smul_def, Finset.smul_sum]
    simp only [hmul, div_other i j hj, mul_smul]

end Lattice

section Bound
variable {R K ι η : Type} [CommRing R] [Field K] [Fintype ι] [Fintype η] [Fintype σ]

lemma pureForm.finite {P : Form σ R} {d : ℕ} (h : pureForm d P) :
    (Set.range P).Finite := by
  apply ((Set.finite_range fun g : Fin d → σ => P (List.ofFn g)).insert 0).subset
  rintro _ ⟨l,rfl⟩
  by_cases hl : l.length = d
  · subst d
    exact Or.inr ⟨l.get,by simp⟩
  · exact Or.inl (h _ hl)

omit [Fintype σ] in
lemma wedge_back {B : Type} [CommRing B] {g : σ → R} {P : Form σ R}
    (φ : R →+* B) (hi : Function.Injective φ)
    (h : wedge (φ ∘ g) (φ ∘ P) = 0) : wedge g P = 0 := by
  rw [← wedge_map] at h
  funext l
  exact hi ((congrFun h l).trans (map_zero _).symm)

variable [Algebra (MvPolynomial η K) R] [Module.Finite (MvPolynomial η K) R]

set_option maxHeartbeats 1000000 in
lemma degree_bound [CharZero k] (φ : R →+* k[X]) (hi : Function.Injective φ)
    (inj : Function.Injective (algebraMap (MvPolynomial η K) R))
    (G : ι → σ → R) (a : ι → ℕ)
    (ha : ∀ i j, Polynomial.X ^ a i ∣ φ (G i j))
    (hd : ∀ i, ∃ N : ℕ, dualAt G (algebraMap (MvPolynomial η K) R (X i) ^ N))
    (ht : 0 < Fintype.card η)
    (d : ℕ) (hc : d+2 ≤ Fintype.card ι + Fintype.card η)
    {P : Form σ R} (hp : pureForm d P) (hk : ∀ i, wedge (G i) P = 0)
    (l : List σ) (hl : φ (P l) ≠ 0) : ∑ i, a i ≤ (φ (P l)).natDegree := by
  choose N hN using hd
  unfold dualAt at hN
  choose v hv hv' using hN
  let U := Set.range P ∪ Set.range (fun ij : ι × σ => G ij.1 ij.2) ∪
    Set.range (fun ijk : η × ι × σ => v ijk.1 ijk.2.1 ijk.2.2)
  obtain ⟨S,hS,δ,z,hU,hz,hδ,hop⟩ := spread_ops inj N U
    ((hp.finite.union (Set.finite_range _)).union (Set.finite_range _))
  let H := fun i j => (⟨G i j,hU (Or.inl (Or.inr ⟨(i,j),rfl⟩))⟩ : S)
  let Q := fun l => (⟨P l,hU (Or.inl (Or.inl ⟨l,rfl⟩))⟩ : S)
  let w := fun i j k => (⟨v i j k,hU (Or.inr ⟨(i,j,k),rfl⟩)⟩ : S)
  let ψ := φ.comp S.val.toRingHom
  have hψ : Function.Injective ψ := hi.comp (show Function.Injective S.val.toRingHom from
    Subtype.val_injective)
  have hH : ∀ i, dualAt H (z i) := by
    intro i j
    refine ⟨w i j, ?_, ?_⟩
    · apply Subtype.ext
      change S.val _ = _
      rw [map_sum, hz]
      exact hv i j
    · intro u hu
      apply Subtype.ext
      change S.val _ = _
      rw [map_sum]
      exact hv' i j u hu
  have hQ : pureForm d Q := fun t ht => Subtype.ext (hp _ ht)
  have hK : ∀ i, wedge (H i) Q = 0 := fun i => wedge_back S.val.toRingHom
    (show Function.Injective S.val.toRingHom from Subtype.val_injective) (hk i)
  exact degree_bound_fg ψ hop ((map_ne_zero_iff _ hψ).mpr hδ) H a ha hH
    (Fintype.card η - 1) (by omega) d hc hQ hK l hl

end Bound

-- By smoothness, the ideal of simultaneous dual scalars vanishes only at
-- the vertex on the affine cone. Use the adjugate and the Nullstellensatz.
section Dual
variable {R ι : Type} [CommRing R] [Fintype σ]

lemma dot_repr (g : (σ → k) →ₗ[k] k) (v : σ → k) :
    ∑ i, g (Pi.basisFun k σ i) * v i = g v := by
  have h := congrArg g ((Pi.basisFun k σ).sum_repr v)
  simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm] using h

lemma li_dual {G : ι → σ → k} (h : LinearIndependent k G) : dualAt G 1 := by
  intro i
  let p := Submodule.span k (G '' {i}ᶜ)
  obtain ⟨g,hg,hi⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[k] k) (h.notMem_span i) 1
  refine ⟨fun j => g (Pi.basisFun k σ j), (dot_repr g _).trans hi, ?_⟩
  intro j hj
  rw [dot_repr]
  have hmem : G j ∈ p := Submodule.subset_span ⟨j,hj,rfl⟩
  exact DFunLike.congr_fun hg ⟨G j,hmem⟩

def dualIdeal (G : ι → σ → R) : Ideal R where
  carrier := {x | dualAt G x}
  zero_mem' := fun _ => ⟨0,by simp,by simp⟩
  add_mem' := by
    intro x y hx hy j
    obtain ⟨a,ha,ha'⟩ := hx j
    obtain ⟨b,hb,hb'⟩ := hy j
    refine ⟨a+b,by simp [add_mul, Finset.sum_add_distrib, ha, hb],?_⟩
    intro i hi
    simp [add_mul, Finset.sum_add_distrib, ha' i hi, hb' i hi]
  smul_mem' := by
    intro r x hx j
    obtain ⟨a,ha,ha'⟩ := hx j
    refine ⟨r • a,by simp [mul_assoc, ← Finset.mul_sum,ha],?_⟩
    intro i hi
    simp [mul_assoc, ← Finset.mul_sum, ha' i hi]

variable [Fintype ι]

lemma dual_det (G : ι → σ → R) (φ : R →+* k) (ψ : k →+* R) (hr : ∀ x, φ (ψ x) = x)
    (h : LinearIndependent k (fun i => φ ∘ G i)) :
    ∃ a, dualAt G a ∧ φ a = 1 := by
  classical
  have hd := li_dual h
  unfold dualAt at hd
  choose v hv ho using hd
  let A : Matrix ι σ (R) := Matrix.of G
  let B : Matrix σ ι (R) := Matrix.of fun j i => ψ (v i j)
  let M := A * B
  have he : (φ).mapMatrix M = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.mul_apply,
      A, B, Matrix.of_apply, map_sum, map_mul, hr, Matrix.one_apply]
    simp only [Function.comp_apply] at hv ho
    by_cases hij : i = j
    · subst i
      simpa [mul_comm] using hv j
    · simpa only [mul_comm, if_neg hij] using ho j i hij
  refine ⟨M.det,?_,by rw [RingHom.map_det, he, Matrix.det_one]⟩
  let W := B * M.adjugate
  have hw : A * W = M.det • (1 : Matrix ι ι _) := by
    rw [show W = B * M.adjugate from rfl, ← Matrix.mul_assoc]
    exact Matrix.mul_adjugate M
  intro j
  have hw' (i : ι) : ∑ t, W t j * G i t = if i = j then M.det else 0 := by
    have eq := congrArg (fun D : Matrix ι ι _ => D i j) hw
    simpa [Matrix.mul_apply, A, mul_comm, Matrix.one_apply, mul_ite] using eq
  exact ⟨fun i => W i j, by simp [hw'],fun i hi => by simp [hw', hi]⟩

lemma smooth_dual [IsAlgClosed k] (f : ι → MvPolynomial σ k)
    (hsm : ∀ x : σ → k, x ≠ 0 → (∀ i, eval x (f i) = 0) →
      LinearIndependent k (fun i => fun j => eval x (pderiv j (f i))))
    (φ : MvPolynomial σ k →+* R) (hf : ∀ i, φ (f i) = 0) (j : σ) :
    φ (X j) ∈ (dualIdeal (fun i t => φ (pderiv t (f i)))).radical := by
  let G := fun i t => pderiv t (f i)
  let I := dualIdeal (fun i => φ ∘ G i)
  let J := I.comap φ
  have h : X j ∈ vanishingIdeal k (zeroLocus k J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    have hx' : ∀ p ∈ J, eval x p = 0 := fun p hp => hx p hp
    by_cases he : x = 0
    · simp [he]
    have hfx : ∀ i, eval x (f i) = 0 :=
      fun i => hx' _ (show φ (f i) ∈ I by rw [hf]; exact I.zero_mem)
    obtain ⟨a,ha,heq⟩ := dual_det G (eval x) C (fun c => eval_C c) (hsm x he hfx)
    exact (one_ne_zero (heq.symm.trans (hx' a (ha.map φ)))).elim
  rw [vanishingIdeal_zeroLocus_eq_radical] at h
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [← map_pow]; exact hn⟩

end Dual

section Normalize
variable {R : Type} [CommRing R] [Algebra k R]

lemma translated_vars (c : σ → k) :
    Function.Bijective (aeval (fun i => X i - C (c i)) :
      MvPolynomial σ k →ₐ[k] MvPolynomial σ k) := by
  let f : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval (fun i => X i - C (c i))
  let g : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval (fun i => X i + C (c i))
  have h1 : g.comp f = AlgHom.id _ _ := by
    apply algHom_ext
    intro i
    simp [g,f,algebraMap_eq]
  have h2 : f.comp g = AlgHom.id _ _ := by
    apply algHom_ext
    intro i
    simp [g,f,algebraMap_eq]
  exact ⟨Function.LeftInverse.injective (show Function.LeftInverse g f from
    fun x => DFunLike.congr_fun h1 x),Function.RightInverse.surjective
    (show Function.RightInverse g f from fun x => DFunLike.congr_fun h2 x)⟩

lemma trdeg_finite_map [IsDomain R] (g : MvPolynomial (Fin n) k →ₐ[k] R)
    (hi : Function.Injective g) (hf : g.Finite) : Algebra.trdeg k R = n := by
  let B := MvPolynomial (Fin n) k
  let : Algebra B R := g.toRingHom.toAlgebra
  have : FaithfulSMul B R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : Module.Finite B R := hf
  have : IsScalarTower k B R := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  rw [← trdeg_add_eq k B, trdeg_eq_zero (R := B), add_zero]
  simp [B, MvPolynomial.trdeg_of_isDomain]

lemma dim_upper_of_trdeg (k : Type) [Field k] (R : Type) [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (m : ℕ) (h : Algebra.trdeg k R ≤ m) :
    ringKrullDim R ≤ (m : WithBot ℕ∞) := by
  obtain ⟨n,g,hi,hf⟩ := exists_finite_inj_algHom_of_fg k R
  rw [trdeg_finite_map g hi hf] at h
  have hn : n ≤ m := by exact_mod_cast h
  let B := MvPolynomial (Fin n) k
  let : Algebra B R := g.toRingHom.toAlgebra
  have : Module.Finite B R := hf
  have hle : ringKrullDim R ≤ ringKrullDim B := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B R))
    intro I J hIJ
    exact Ideal.IsIntegral.comap_lt_comap (show I.asIdeal < J.asIdeal from hIJ)
  refine hle.trans ?_
  unfold B
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simpa using (show (n : WithBot ℕ∞) ≤ m from by exact_mod_cast hn)

lemma norm_at [IsDomain R] [Algebra.FiniteType k R] (I : Ideal R)
    (hI : ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ I) :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] R), Algebra.trdeg k R = n ∧
      Function.Injective g ∧ g.Finite ∧ ∀ i, g (X i) ∈ I := by
  obtain ⟨n,g,hi,hf⟩ := exists_finite_inj_algHom_of_fg k R
  choose c hc using (fun i : Fin n => hI (g (X i)))
  let t : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    aeval (fun i => X i - C (c i))
  have ht : Function.Bijective t := translated_vars c
  refine ⟨n,g.comp t,trdeg_finite_map g hi hf,hi.comp ht.1,?_,?_⟩
  · exact RingHom.Finite.comp (show g.toRingHom.Finite from hf)
      (RingHom.Finite.of_surjective t.toRingHom ht.2)
  · intro i
    rw [AlgHom.comp_apply, show t (X i) = X i - C (c i) from aeval_X _ _, map_sub,
      ← algebraMap_eq, g.commutes]
    exact hc i

lemma residue_adjoin (K : Type) [Field K] [Algebra K R] (s : Set R)
    (I : Ideal (Algebra.adjoin K s)) (h : ∀ x (hx : x ∈ s),
      (⟨x,Algebra.subset_adjoin hx⟩ : Algebra.adjoin K s) ∈ I) :
    ∀ a : Algebra.adjoin K s, ∃ c : K, a - algebraMap K _ c ∈ I := by
  let A := Algebra.adjoin K s
  rintro ⟨a,ha⟩
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact ⟨0,by rw [map_zero,sub_zero]; exact h _ ha⟩
  | algebraMap c => exact ⟨c,sub_self (algebraMap K A c) ▸ I.zero_mem⟩
  | add a b ha hb ia ib =>
    obtain ⟨x,hx⟩ := ia
    obtain ⟨y,hy⟩ := ib
    refine ⟨x+y,?_⟩
    rw [map_add]
    change ((⟨a,ha⟩ : A) + ⟨b,hb⟩) - _ ∈ I
    rw [add_sub_add_comm]
    exact I.add_mem hx hy
  | mul a b ha hb ia ib =>
    obtain ⟨x,hx⟩ := ia
    obtain ⟨y,hy⟩ := ib
    refine ⟨x*y,?_⟩
    rw [map_mul]
    change ((⟨a,ha⟩ : A) * ⟨b,hb⟩) - _ ∈ I
    have e (u v r t : A) : u*v-r*t = v*(u-r)+r*(v-t) := by ring
    rw [e]
    exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)

end Normalize

-- Translate a Noether normalization to the vertex before adjoining the
-- integral coefficients. The order estimate now applies on the cone.
section Cone
variable {K L ι : Type} [Field K] [Field L] [CharZero L] [Algebra K L] [Fintype ι] [Fintype σ]

omit [Algebra K L] in
lemma degree_extension {A S : Type} [CommRing A] [CommRing S]
    [Algebra K A] [Algebra A S] [Module.Finite A S]
    (g : MvPolynomial (Fin n) K →ₐ[K] A) (hi : Function.Injective g) (hf : g.Finite)
    (hπ : Function.Injective (algebraMap A S))
    (G : ι → σ → A) (hz : ∀ i, g (X i) ∈ (dualIdeal G).radical)
    (φ : S →+* L[X]) (hinj : Function.Injective φ)
    (a : ι → ℕ) (ha : ∀ i j, Polynomial.X ^ a i ∣ φ (algebraMap A S (G i j)))
    (d : ℕ) (ht : 0 < n) (hc : d+2 ≤ Fintype.card ι + n)
    {Q : Form σ S} (hq : pureForm d Q)
    (hk : ∀ i, wedge (algebraMap A S ∘ G i) Q = 0)
    (l : List σ) (hl : φ (Q l) ≠ 0) : ∑ i, a i ≤ (φ (Q l)).natDegree := by
  let π := algebraMap A S
  have hπf : RingHom.Finite π := RingHom.finite_algebraMap.mpr inferInstance
  let α := π.comp g.toRingHom
  have hα : RingHom.Finite α := RingHom.Finite.comp hπf (show g.toRingHom.Finite from hf)
  let : Algebra (MvPolynomial (Fin n) K) S := α.toAlgebra
  have : Module.Finite (MvPolynomial (Fin n) K) S := hα
  let H := fun i => π ∘ G i
  have hH (i : Fin n) : ∃ m : ℕ, dualAt H (algebraMap (MvPolynomial (Fin n) K) S (X i) ^ m) := by
    obtain ⟨m,hm⟩ := hz i
    refine ⟨m,?_⟩
    change dualAt H ((π (g (X i)))^m)
    rw [← map_pow]
    exact dualAt.map (show dualAt G ((g (X i))^m) from hm) π
  exact degree_bound φ hinj (show Function.Injective (algebraMap (MvPolynomial (Fin n) K) S)
    from hπ.comp hi) H a ha hH (by simpa using ht) d (by simpa using hc) hq hk l hl

set_option maxHeartbeats 1500000 in
lemma cone_bound (w : σ → L[X]) (G : ι → σ → ↥(Algebra.adjoin K (Set.range w)))
    (hd : ∀ i, (⟨w i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ :
      Algebra.adjoin K (Set.range w)) ∈ (dualIdeal G).radical)
    (a : ι → ℕ) (ha : ∀ i j, Polynomial.X ^ a i ∣ (G i j : L[X]))
    (d : ℕ) (ht : 0 < Algebra.trdeg K (Algebra.adjoin K (Set.range w)))
    (hc : (d : Cardinal.{0}) + 2 ≤ (Fintype.card ι : Cardinal.{0}) +
      Algebra.trdeg K (Algebra.adjoin K (Set.range w)))
    {P : Form σ L[X]} (hp : pureForm d P)
    (hint : ∀ l, IsIntegral (Algebra.adjoin K (Set.range w)) (P l))
    (hk : ∀ i, wedge (fun j => (G i j : L[X])) P = 0)
    (l : List σ) (hl : P l ≠ 0) : ∑ i, a i ≤ (P l).natDegree := by
  let A := Algebra.adjoin K (Set.range w)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have hA := residue_adjoin K (Set.range w) (dualIdeal G).radical
    (by rintro _ ⟨i,rfl⟩; exact hd i)
  obtain ⟨n,g,hg,hi,hf,hz⟩ := norm_at (dualIdeal G).radical hA
  rw [hg] at ht hc
  let S := Algebra.adjoin A (Set.range P)
  have hs : Module.Finite A S := Algebra.finite_adjoin_of_finite_of_isIntegral hp.finite
    (by rintro _ ⟨u,rfl⟩; exact hint u)
  let π := algebraMap A S
  have hπ : Function.Injective π := by
    intro a b h
    exact Subtype.ext (congrArg (fun x : S => (x : L[X])) h)
  let H := fun i => π ∘ G i
  let Q : Form σ S := fun l => ⟨P l,Algebra.subset_adjoin (Set.mem_range_self _)⟩
  let φ := S.val.toRingHom
  have hinj : Function.Injective φ := Subtype.val_injective
  have hq : pureForm d Q := fun u hu => hinj ((hp u hu).trans (map_zero φ).symm)
  have hk' (i : ι) : wedge (H i) Q = 0 := wedge_back φ hinj (hk i)
  have ht' : 0 < n := by exact_mod_cast ht
  have hc' : d + 2 ≤ Fintype.card ι + n := by exact_mod_cast hc
  exact degree_extension g hi hf hπ G hz φ hinj a ha d ht' hc' hq hk' l hl

end Cone

-- For homogeneous H compare H(v + t u) with H(X v + t u) by scaling t.
-- A monic factorization makes the scaled constant terms integral over K[X v].
section Pencil
variable {R B : Type} [CommRing R] [CommRing B]

noncomputable def pencil (ι : k →+* R) (v u : σ → R) : MvPolynomial σ k →+* R[X] :=
  eval₂Hom (Polynomial.C.comp ι) (fun j => Polynomial.C (v j) + Polynomial.X * Polynomial.C (u j))

lemma pencil_eval (ι : k →+* R) (v u : σ → R) (f : MvPolynomial σ k) (r : R) :
    (pencil ι v u f).eval r = eval₂Hom ι (fun j => v j + r*u j) f := by
  change Polynomial.evalRingHom r _ = _
  rw [pencil, map_eval₂Hom]
  have e : (Polynomial.evalRingHom r).comp (Polynomial.C.comp ι) = ι := by
    ext; simp
  simp only [e, map_add, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

lemma pencil_map (ι : k →+* R) (v u : σ → R) (f : MvPolynomial σ k) (φ : R →+* B) :
    (pencil ι v u f).map φ = pencil (φ.comp ι) (φ ∘ v) (φ ∘ u) f := by
  change Polynomial.mapRingHom φ _ = _
  rw [pencil, map_eval₂Hom]
  have e : (Polynomial.mapRingHom φ).comp (Polynomial.C.comp ι) = Polynomial.C.comp (φ.comp ι) := by
    ext; simp
  simp only [e, map_add, map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
    pencil, Function.comp_apply]

lemma pencil_le [IsDomain R] (ι : k →+* R) (v u : σ → R) {f : MvPolynomial σ k} {e : ℕ}
    (hf : f.IsHomogeneous e) : (pencil ι v u f).natDegree ≤ e := by
  unfold pencil
  rw [← f.support_sum_monomial_coeff, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [eval₂Hom_monomial, Finsupp.prod, RingHom.comp_apply]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, hf.degree_eq_sum_deg_support hm]
  refine (Polynomial.natDegree_prod_le ..).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [Polynomial.natDegree_pow]
  have h : (Polynomial.C (v j) + Polynomial.X * Polynomial.C (u j)).natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  exact (Nat.mul_le_mul_left _ h).trans (by simp)

lemma homog_eval (ι : k →+* R) (v : σ → R) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) (a : R) :
    eval₂Hom ι (fun j => a * v j) p = a ^ d * eval₂Hom ι v p := by
  rw [← p.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂Hom_monomial, eval₂Hom_monomial, Finsupp.prod, Finsupp.prod]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support hm]
  ring

noncomputable def coneVec (v : σ → R) : σ → R[X] :=
  fun i => Polynomial.X * Polynomial.C (v i)

noncomputable def blow (p : R[X]) : R[X][X] :=
  (p.map Polynomial.C).scaleRoots Polynomial.X

lemma cone_eval (ι : k →+* R) (v : σ → R) {p : MvPolynomial σ k} {e : ℕ}
    (hp : p.IsHomogeneous e) :
    eval₂Hom (Polynomial.C.comp ι) (coneVec v) p =
      Polynomial.X ^ e * Polynomial.C (eval₂Hom ι v p) := by
  rw [map_eval₂Hom]
  exact homog_eval _ (fun j => Polynomial.C (v j)) hp _

variable {L : Type} [Field L]

lemma blow_eval (p : L[X]) (r : L) :
    (blow p).eval (Polynomial.X * Polynomial.C r) =
      Polynomial.X ^ p.natDegree * Polynomial.C (p.eval r) := by
  rw [blow, Polynomial.scaleRoots_eval_mul, Polynomial.eval_map_apply,
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]

lemma blow_specialize (p : L[X]) (hp : p ≠ 0) :
    ((blow p).eval 1).eval 0 = p.leadingCoeff := by
  let π := Polynomial.evalRingHom (0 : L)
  have he : π.comp Polynomial.C = RingHom.id L := by ext; simp [π]
  have hn : π (p.map Polynomial.C).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective]
    simpa [π] using hp
  have h : π ((blow p).eval 1) = ((blow p).map π).eval (π 1) :=
    (Polynomial.eval_map_apply π 1).symm
  rw [blow, Polynomial.map_scaleRoots _ _ _ hn, Polynomial.map_map, he,
    Polynomial.map_id, map_one] at h
  have hx : π Polynomial.X = 0 := by simp [π]
  rw [hx, Polynomial.scaleRoots_zero, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, smul_eq_mul, mul_one] at h
  exact h

lemma pencil_specialize (ι : k →+* L) (v u : σ → L) (f : MvPolynomial σ k) :
    ((pencil (Polynomial.C.comp ι) (coneVec v) (Polynomial.C ∘ u) f).eval 1).eval 0 =
      eval₂Hom ι u f := by
  rw [pencil_eval]
  change Polynomial.evalRingHom 0 _ = _
  rw [map_eval₂Hom]
  have he : (Polynomial.evalRingHom (0:L)).comp (Polynomial.C.comp ι) = ι := by ext; simp
  simp [he,coneVec]

lemma pencil_blow [Infinite L] (ι : k →+* L) (v u : σ → L) {f : MvPolynomial σ k}
    {e : ℕ} (hf : f.IsHomogeneous e) :
    pencil (Polynomial.C.comp ι) (coneVec v) (Polynomial.C ∘ u) f =
      Polynomial.C (Polynomial.X ^ (e-(pencil ι v u f).natDegree)) * blow (pencil ι v u f) := by
  let g : L → L[X] := fun r => Polynomial.X * Polynomial.C r
  have hi : Function.Injective g := fun a b h =>
    Polynomial.C_injective (mul_left_cancel₀ Polynomial.X_ne_zero h)
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨r,rfl⟩
  simp only [Set.mem_ofPred_eq,g,Polynomial.eval_mul,Polynomial.eval_C,blow_eval,pencil_eval]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (pencil_le ι v u hf), ← cone_eval _ _ hf]
  congr 2
  funext i
  simp [coneVec]
  ring

lemma pencil_top [Infinite L] (ι : k →+* L) (v u : σ → L) {f : MvPolynomial σ k}
    {e : ℕ} (hf : f.IsHomogeneous e) (hne : eval₂Hom ι u f ≠ 0) :
    (pencil ι v u f).natDegree = e ∧ (pencil ι v u f).leadingCoeff = eval₂Hom ι u f ∧
    pencil (Polynomial.C.comp ι) (coneVec v) (Polynomial.C ∘ u) f = blow (pencil ι v u f) := by
  have he := pencil_specialize ι v u f
  have hb := pencil_blow ι v u hf
  rw [hb, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X] at he
  have hh : (pencil ι v u f).natDegree = e := by
    refine (pencil_le ι v u hf).antisymm (le_of_not_gt ?_)
    intro h
    rw [zero_pow (Nat.sub_pos_of_lt h).ne',zero_mul] at he
    exact hne he.symm
  rw [hh,Nat.sub_self,pow_zero,map_one,one_mul] at hb
  rw [hh,Nat.sub_self,pow_zero,one_mul] at he
  have hn : pencil ι v u f ≠ 0 := by
    intro h
    rw [h, blow, Polynomial.map_zero, Polynomial.zero_scaleRoots,
      Polynomial.eval_zero, Polynomial.eval_zero] at he
    exact hne he.symm
  exact ⟨hh,(blow_specialize _ hn).symm.trans he,hb⟩

lemma integral_divisor [IsDomain R] [IsDomain B] [Algebra R B]
    (hi : Function.Injective (algebraMap R B))
    (p : R[X]) (q : B[X]) (u v : R) (hu : u*v = 1)
    (hp : (p.map (algebraMap R B)).leadingCoeff = algebraMap R B u)
    (hq : q.leadingCoeff = algebraMap R B u)
    (hd : q ∣ p.map (algebraMap R B)) : IsIntegral R (q.coeff 0) := by
  rw [Polynomial.leadingCoeff_map_of_injective hi] at hp
  have h1 : (Polynomial.C v * p).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hi hp,
      mul_comm, hu]
  have h2 : (Polynomial.C (algebraMap R B v) * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hq,
      ← map_mul, mul_comm, hu, map_one]
  have h := Polynomial.isIntegral_coeff_of_dvd _ _ h1 h2
    (by rw [Polynomial.map_mul,Polynomial.map_C]; exact mul_dvd_mul_left _ hd) 0
  rw [Polynomial.coeff_C_mul] at h
  have h' := (isIntegral_algebraMap (A := B) (x := u)).mul h
  rwa [← mul_assoc, ← map_mul,hu,map_one,one_mul] at h'

variable {K : Type} [Field K] [Algebra K L]

set_option maxHeartbeats 800000 in
lemma pencil_integral [Infinite L] (ι : k →+* K) (v : σ → L) (u : σ → K)
    {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e)
    (hne : eval₂Hom ((algebraMap K L).comp ι) ((algebraMap K L) ∘ u) f ≠ 0)
    (Q q : L[X]) (hQ : Q.Monic)
    (he : pencil ((algebraMap K L).comp ι) v ((algebraMap K L) ∘ u) f = Q*q) :
    IsIntegral (Algebra.adjoin K (Set.range (coneVec v)))
      (Polynomial.X ^ q.natDegree * Polynomial.C (q.eval 0)) := by
  let A := Algebra.adjoin K (Set.range (coneVec v))
  let α := algebraMap A L[X]
  let π := algebraMap K A
  let t := eval₂Hom ι u f
  have ht : algebraMap K L t =
      eval₂Hom ((algebraMap K L).comp ι) ((algebraMap K L) ∘ u) f := map_eval₂Hom _ _ _ _
  have htn : t ≠ 0 := fun h => hne (ht.symm.trans (by rw [h,map_zero]))
  let c : σ → A := fun j => ⟨coneVec v j,Algebra.subset_adjoin (Set.mem_range_self _)⟩
  let W := pencil (π.comp ι) c (π ∘ u) f
  let p := pencil ((algebraMap K L).comp ι) v ((algebraMap K L) ∘ u) f
  obtain ⟨_,hl,hb⟩ := pencil_top _ v _ hf hne
  have hw : W.map α = blow p := by
    rw [show W = pencil (π.comp ι) c (π ∘ u) f from rfl, pencil_map, ← hb]
    rfl
  have hp : (W.map α).leadingCoeff = α (π t) := by
    rw [hw,blow,Polynomial.leadingCoeff_scaleRoots,
      Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective]
    change Polynomial.C p.leadingCoeff = Polynomial.C (algebraMap K L t)
    rw [ht,hl]
  have hq : (blow q).leadingCoeff = α (π t) := by
    rw [← hp,hw,blow,blow,Polynomial.leadingCoeff_scaleRoots,
      Polynomial.leadingCoeff_scaleRoots, Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective,
      Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective,show p = Q*q from he,
      Polynomial.leadingCoeff_mul,hQ,one_mul]
  have hd : blow q ∣ W.map α := by
    rw [hw]
    apply Polynomial.scaleRoots_dvd
    exact Polynomial.map_dvd _ (by rw [show p = Q*q from he]; exact dvd_mul_left _ _)
  have hi : Function.Injective α := Subtype.val_injective
  have h := integral_divisor hi W _ (π t) (π t⁻¹)
    (by rw [← map_mul,mul_inv_cancel₀ htn,map_one]) hp hq hd
  rw [blow,Polynomial.coeff_scaleRoots,Polynomial.coeff_map,Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,Nat.sub_zero,mul_comm] at h
  exact h

end Pencil

-- The generator of the coefficient ideal removes the common factor of
-- the tangent minors. At least one resulting coefficient survives at t = 0.
section Primitive
variable {L : Type} [Field L] {ι : Type}

lemma common_factor (D H : ι → L[X]) (hd : D ≠ 0) (hh : H ≠ 0)
    (he : ∀ i j, D i * H j = H i * D j) :
    ∃ (T Q : L[X]) (P : ι → L[X]), T ≠ 0 ∧ Q.Monic ∧ D = T • P ∧ H = Q • P ∧
      ∃ i, (P i).eval 0 ≠ 0 := by
  let I := Ideal.span (Set.range D)
  let t := Submodule.IsPrincipal.generator I
  have ht : Ideal.span {t} = I := Ideal.span_singleton_generator _
  have htI : t ∈ I := by rw [← ht]; exact Ideal.subset_span (Set.mem_singleton _)
  have hdiv (i : ι) : t ∣ D i := by
    rw [← Ideal.mem_span_singleton, ht]
    exact Ideal.subset_span (Set.mem_range_self _)
  choose p hp using hdiv
  have htn : t ≠ 0 := by
    rintro h
    apply hd
    funext i
    rw [hp,h,zero_mul]; rfl
  have aux (x : L[X]) (hx : x ∈ I) : ∃ y, ∀ j, x * H j = y * D j := by
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      exact ⟨H i,he i⟩
    | zero => exact ⟨0,by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      exact ⟨u+v,fun j => by rw [add_mul,add_mul,hu,hv]⟩
    | smul a b _ hb =>
      obtain ⟨u,hu⟩ := hb
      exact ⟨a*u,fun j => by rw [smul_eq_mul,mul_assoc,hu,mul_assoc]⟩
  obtain ⟨q,hq⟩ := aux t htI
  have hH (i : ι) : H i = q * p i := by
    apply mul_left_cancel₀ htn
    rw [hq,hp,mul_left_comm]
  have hqn : q ≠ 0 := by
    rintro h
    apply hh
    funext i
    rw [hH,h,zero_mul]; rfl
  have hn : ∃ i, (p i).eval 0 ≠ 0 := by
    by_contra! h
    have hl : I ≤ Ideal.span {t * Polynomial.X} := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe,Ideal.mem_span_singleton,hp]
      exact mul_dvd_mul_left _ (Polynomial.X_dvd_iff.mpr
        ((Polynomial.coeff_zero_eq_eval_zero _).trans (h i)))
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hl htI)
    have hu : 1 = Polynomial.X * c := mul_left_cancel₀ htn (by rw [mul_one, ← mul_assoc, ← hc])
    exact Polynomial.not_isUnit_X (isUnit_of_dvd_one ⟨_,hu⟩)
  obtain ⟨i,hi⟩ := hn
  let a := q.leadingCoeff
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqn
  have heq (s r : L[X]) : s * Polynomial.C a⁻¹ * (Polynomial.C a * r) = s * r := by
    rw [mul_assoc, ← mul_assoc (Polynomial.C _), ← map_mul, inv_mul_cancel₀ ha,map_one,one_mul]
  exact ⟨t*Polynomial.C a⁻¹,q*Polynomial.C a⁻¹,fun i => Polynomial.C a * p i,
    mul_ne_zero htn (Polynomial.C_ne_zero.mpr (inv_ne_zero ha)),
    Polynomial.monic_mul_leadingCoeff_inv hqn,
    funext fun j => (hp j).trans (heq _ _).symm,
    funext fun j => (hH j).trans (heq _ _).symm,
    i,by rw [Polynomial.eval_mul,Polynomial.eval_C]; exact mul_ne_zero ha hi⟩

end Primitive

-- Contract the ambient volume with tangent rows and compare the result
-- to the exterior product of independent conormal rows.
section Exterior
variable {R ι β : Type} [CommRing R]

def eps (σ R : Type) [CommRing R] : Form σ R
  | [] => 1
  | _ :: _ => 0

lemma eps_pure : pureForm 0 (eps σ R) := by
  rintro (_|l)
  · simp
  · exact fun _ => rfl

lemma wedged_pure (G : ι → σ → R) (J : List ι) :
    pureForm J.length (wedged G J (eps σ R)) := by
  induction J with
  | nil => exact eps_pure
  | cons i J ih => exact wedge_pure (G i) ih

lemma eps_map {B : Type} [CommRing B] (φ : R →+* B) : φ ∘ eps σ R = eps σ B := by
  funext l
  cases l
  · exact map_one φ
  · exact map_zero φ

lemma wedge_lin (g h : σ → R) (r : R) (P : Form σ R) :
    wedge (g + r • h) P = wedge g P + r • wedge h P := by
  funext l
  induction l generalizing P with
  | nil => simp [wedge]
  | cons i l ih =>
    rw [wedge,ih]
    simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma wedge_lin_zero (P : Form σ R) : wedge 0 P = 0 := by
  simpa using wedge_lin 0 0 1 P

variable [Fintype σ]

lemma contract_zero (a : σ → R) : contract a 0 = 0 := by
  simp [contract, show ∀ i : σ, cut i (0 : Form σ R) = 0 from fun i => rfl]

lemma contract_orthogonal (a : σ → R) (G : ι → σ → R) (J : List ι)
    (h : ∀ j ∈ J, ∑ i, a i * G j i = 0) :
    contract a (wedged G J (eps σ R)) = 0 := by
  induction J with
  | nil =>
    have e : ∀ i : σ, cut i (eps σ R) = 0 := fun i => rfl
    simp [wedged,contract,e]
  | cons j J ih =>
    have hh := cartan a (G j) (wedged G J (eps σ R))
    rw [ih (fun t ht => h _ (by simp [ht])),wedge_zero,h j (by simp),zero_smul,
      zero_sub,eq_comm,neg_eq_zero] at hh
    exact hh

omit [Fintype σ] in
lemma form_cancel [IsDomain R] {x : R} (hx : x ≠ 0) {P : Form σ R} (h : x • P = 0) :
    P = 0 := funext fun l => (mul_eq_zero.mp (show x * P l = 0 from congrFun h l)).resolve_left hx

lemma wedged_ne [IsDomain R] (G : ι → σ → R) (J : List ι) (hn : J.Nodup)
    {x : R} (hx : x ≠ 0) (hd : dualAt G x) : wedged G J (eps σ R) ≠ 0 := by
  induction J with
  | nil => exact fun h => one_ne_zero (show (1:R) = 0 from congrFun h [])
  | cons j J ih =>
    have ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,hb⟩ := hd j
    intro he
    rw [wedged] at he
    have h := cartan a (G j) (wedged G J (eps σ R))
    rw [he,contract_zero,contract_orthogonal a G J (fun t ht => hb t (by rintro rfl; contradiction)),
      wedge_zero,ha,sub_zero] at h
    exact ih hn' (form_cancel hx h.symm)

lemma killed_factor (G : ι → σ → R) (J : List ι) (hn : J.Nodup)
    {x : R} (hd : dualAt G x) {P : Form σ R} (hp : pureForm J.length P)
    (hk : killed G J P) : ∃ c : R, x ^ J.length • P = c • wedged G J (eps σ R) := by
  induction J generalizing P with
  | nil =>
    refine ⟨P [],?_⟩
    rw [List.length_nil,pow_zero,one_smul]
    funext l
    cases l with
    | nil => simp [wedged,eps]
    | cons a l => simp [wedged,eps,hp (a::l) (by simp)]
  | cons j J ih =>
    have ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,hb⟩ := split_head hd hj hk
    obtain ⟨c,hc⟩ := ih hn' (contract_pure a hp) hb
    refine ⟨c,?_⟩
    rw [List.length_cons,pow_succ,mul_smul,← ha,← wedge_scale,hc,wedge_scale,wedged]

noncomputable def volume (σ R : Type) [Fintype σ] [CommRing R] : Form σ R :=
  wedged (Pi.basisFun R σ) Finset.univ.toList (eps σ R)

lemma volume_ne [IsDomain R] : volume σ R ≠ 0 := by
  classical
  apply wedged_ne _ _ (Finset.nodup_toList _) one_ne_zero
  intro i
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · simp [Pi.basisFun_apply, Pi.single_apply]
  · intro j hj
    simp [Pi.basisFun_apply, Pi.single_apply, hj]

lemma volume_pure : pureForm (Fintype.card σ) (volume σ R) := by
  simpa [volume] using wedged_pure (Pi.basisFun R σ) Finset.univ.toList

lemma volume_top (g : σ → R) : wedge g (volume σ R) = 0 := by
  classical
  have van (i : σ) : wedge (Pi.basisFun R σ i) (volume σ R) = 0 :=
    wedged_killed _ _ _ i (by simp)
  let b := Pi.basisFun R σ
  have h (S : Finset σ) :
      wedge (∑ i ∈ S, b.repr g i • b i) (volume σ R) = 0 := by
    induction S using Finset.induction_on with
    | empty => simp [wedge_lin_zero]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, add_comm, wedge_lin, ih, show wedge (b i) (volume σ R) = 0 from van i]
      simp
  simpa only [b.sum_repr] using h Finset.univ

noncomputable def contracted (D : ι → σ → R) : List ι → Form σ R → Form σ R
  | [], P => P
  | i::I, P => contract (D i) (contracted D I P)

lemma contracted_pure (D : ι → σ → R) (I : List ι) {d : ℕ}
    {P : Form σ R} (hp : pureForm (d + I.length) P) :
    pureForm d (contracted D I P) := by
  induction I generalizing d with
  | nil => exact hp
  | cons i I ih =>
    exact contract_pure _ (ih (d := d+1) (by rw [List.length_cons] at hp; convert hp using 1; omega))

lemma contracted_kill (D : ι → σ → R) (I : List ι) {g : σ → R}
    (hg : ∀ i ∈ I, ∑ j, D i j * g j = 0) {P : Form σ R} (hp : wedge g P = 0) :
    wedge g (contracted D I P) = 0 := by
  induction I with
  | nil => exact hp
  | cons i I ih =>
    rw [contracted,cartan,ih (fun j h => hg j (by simp [h])),contract_zero,hg _ (by simp),
      zero_smul,sub_zero]

lemma contracted_ne [IsDomain R] (D : ι → σ → R) (I : List ι) (hn : I.Nodup)
    {x : R} (hx : x ≠ 0) (hd : dualAt D x) :
    contracted D I (volume σ R) ≠ 0 := by
  induction I with
  | nil => exact volume_ne
  | cons i I ih =>
    have ⟨hi,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨a,ha,hb⟩ := hd i
    have h := cartan (D i) a (contracted D I (volume σ R))
    have he (j : ι) (hj : j ∈ I) : ∑ t, D j t * a t = 0 := by
      simpa only [mul_comm] using hb j (by rintro rfl; contradiction)
    intro h0
    rw [contracted] at h0
    rw [h0,wedge_zero,contracted_kill D I he (volume_top _),contract_zero,sub_zero,
      show ∑ t, D i t * a t = x from by simpa only [mul_comm] using ha] at h
    exact ih hn' (form_cancel hx h.symm)


lemma volume_degree (l : List σ) : (volume σ k[X] l).natDegree = 0 := by
  classical
  have h : Polynomial.C ∘ volume σ k = volume σ k[X] := by
    rw [volume,volume,wedged_map,eps_map]
    congr 1
    funext i j
    simp [Pi.basisFun_apply,Pi.single_apply,apply_ite Polynomial.C]
  rw [← h,Function.comp_apply,Polynomial.natDegree_C]

lemma contracted_degree (D : ι → σ → k[X]) (a : ι → ℕ)
    (hD : ∀ i j, (D i j).natDegree ≤ a i) (I : List ι) (l : List σ) :
    (contracted D I (volume σ k[X]) l).natDegree ≤ (I.map a).sum := by
  induction I generalizing l with
  | nil => simp [contracted,volume_degree]
  | cons i I ih =>
    rw [contracted,contract,Finset.sum_apply,List.map_cons,List.sum_cons]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hD i j) (ih (j::l)))

omit [Fintype σ] in
lemma wedge_homog {g : σ → MvPolynomial σ k} {a : ℕ} (hg : ∀ i, (g i).IsHomogeneous a)
    {P : Form σ (MvPolynomial σ k)} {b : ℕ} (hp : ∀ l, (P l).IsHomogeneous b)
    (l : List σ) : (wedge g P l).IsHomogeneous (a+b) := by
  induction l generalizing P with
  | nil => exact isHomogeneous_zero _ _ _
  | cons i l ih =>
    rw [wedge]
    exact ((hg i).mul (hp l)).sub (ih (P := cut i P) (fun _ => hp _))

omit [Fintype σ] in
lemma wedged_homog {G : ι → σ → MvPolynomial σ k} (a : ι → ℕ)
    (hg : ∀ i j, (G i j).IsHomogeneous (a i))
    (I : List ι) (l : List σ) :
    (wedged G I (eps σ _) l).IsHomogeneous (I.map a).sum := by
  induction I generalizing l with
  | nil =>
    cases l
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | cons i I ih =>
    rw [wedged,List.map_cons,List.sum_cons]
    exact wedge_homog (hg i) ih _

variable {L : Type} [Field L] [Fintype ι]

lemma dual_poly (G : ι → σ → L[X])
    (h : LinearIndependent L (fun i => Polynomial.evalRingHom 0 ∘ G i)) :
    ∃ x, x ≠ 0 ∧ dualAt G x := by
  obtain ⟨x,hx,he⟩ := dual_det G (Polynomial.evalRingHom 0) Polynomial.C
    (fun c => Polynomial.eval_C) h
  exact ⟨x,fun h0 => one_ne_zero (he.symm.trans (by rw [h0,map_zero])),hx⟩

lemma proportional {G : ι → σ → L[X]}
    (h : LinearIndependent L (fun i => Polynomial.evalRingHom 0 ∘ G i))
    {D : Form σ L[X]} (hp : pureForm (Fintype.card ι) D)
    (hk : ∀ i, wedge (G i) D = 0) :
    let H := wedged G Finset.univ.toList (eps σ _)
    H ≠ 0 ∧ ∀ i j, D i * H j = H i * D j := by
  obtain ⟨x,hx,hdu⟩ := dual_poly G h
  let I := (Finset.univ : Finset ι).toList
  let H := wedged G I (eps σ _)
  have hn : I.Nodup := Finset.nodup_toList _
  have hlen : I.length = Fintype.card ι := by simp [I]
  rw [← hlen] at hp
  obtain ⟨c,hc⟩ := killed_factor G I hn hdu hp (fun i _ => hk i)
  have he (l : List σ) : x ^ I.length * D l = c * H l := congrFun hc l
  refine ⟨wedged_ne G I hn hx hdu,?_⟩
  intro i j
  apply mul_left_cancel₀ (pow_ne_zero I.length hx)
  change _ * (D i * H j) = _ * (H i * D j)
  rw [← mul_assoc,he,mul_left_comm (x ^ _) (H i),he]
  ring


omit [Fintype σ] in
lemma wedge_left_scale (g : σ → R) (x : R) (P : Form σ R) :
    wedge (x • g) P = x • wedge g P := by
  simpa [wedge_lin_zero] using wedge_lin 0 g x P

omit [Fintype σ] in
lemma specialize_kill {T : L[X]} (ht : T ≠ 0) {P : Form σ L[X]}
    {g : σ → L[X]} (h : wedge g (T • P) = 0) (b : ℕ) :
    wedge (fun j => Polynomial.C ((g j).eval 0))
      (fun l => Polynomial.X ^ b * Polynomial.C ((P l).eval 0)) = 0 := by
  rw [wedge_scale] at h
  have he := form_cancel ht h
  let ψ : L[X] →+* L[X] := Polynomial.C.comp (Polynomial.evalRingHom 0)
  change wedge (ψ ∘ g) ((Polynomial.X : L[X]) ^ b • (ψ ∘ P)) = 0
  rw [wedge_scale,← wedge_map,he]
  simp [Function.comp_def]
  rfl

variable {K : Type} [Field K] [Algebra K L] [Infinite L]

omit [Fintype σ] in
lemma scaled_factor (ι : k →+* K) (u : σ → K) (v : σ → L)
    (hs : ∀ f : MvPolynomial σ k, eval₂Hom ((algebraMap K L).comp ι) ((algebraMap K L) ∘ u) f = 0 →
      pencil ((algebraMap K L).comp ι) v ((algebraMap K L) ∘ u) f = 0)
    (D : Form σ L[X]) (d b : ℕ) (hd : D ≠ 0) (hp : pureForm d D)
    (hb : ∀ l, (D l).natDegree ≤ b)
    (H : Form σ (MvPolynomial σ k)) (e : ℕ) (hh : ∀ l, (H l).IsHomogeneous e)
    (hn : (pencil ((algebraMap K L).comp ι) v ((algebraMap K L) ∘ u)) ∘ H ≠ 0)
    (he : ∀ i j, D i * pencil ((algebraMap K L).comp ι) v ((algebraMap K L) ∘ u) (H j) =
      pencil ((algebraMap K L).comp ι) v ((algebraMap K L) ∘ u) (H i) * D j) :
    ∃ P : Form σ L[X], pureForm d P ∧
      (∀ l, IsIntegral (Algebra.adjoin K (Set.range (coneVec v))) (P l)) ∧
      (∀ g : σ → L[X], wedge g D = 0 → wedge (fun j => Polynomial.C ((g j).eval 0)) P = 0) ∧
      ∃ l, P l ≠ 0 ∧ (P l).natDegree ≤ b := by
  let ψ := pencil ((algebraMap K L).comp ι) v ((algebraMap K L) ∘ u)
  obtain ⟨T,Q,U,hT,hQ,hD,hH,l,hl⟩ := common_factor D (ψ ∘ H) hd hn he
  have hU {i : List σ} (hi : U i ≠ 0) :
      (U i).natDegree = e - Q.natDegree ∧
      IsIntegral (Algebra.adjoin K (Set.range (coneVec v)))
        (Polynomial.X ^ (U i).natDegree * Polynomial.C ((U i).eval 0)) := by
    have heq : ψ (H i) = Q * U i := congrFun hH i
    have hne : eval₂Hom ((algebraMap K L).comp ι) ((algebraMap K L) ∘ u) (H i) ≠ 0 :=
      fun h => (mul_ne_zero hQ.ne_zero hi) (heq.symm.trans (hs _ h))
    have he' : (ψ (H i)).natDegree = e := (pencil_top _ v _ (hh i) hne).1
    rw [heq,Polynomial.natDegree_mul hQ.ne_zero hi] at he'
    exact ⟨by omega,pencil_integral _ v u (hh i) hne Q (U i) hQ heq⟩
  let P := fun i => Polynomial.X ^ (e-Q.natDegree) * Polynomial.C ((U i).eval 0)
  refine ⟨P,?_,?_,?_,l,?_,?_⟩
  · intro i hi
    have h0 := hp i hi
    rw [hD,Pi.smul_apply,smul_eq_mul] at h0
    simp [P,(mul_eq_zero.mp h0).resolve_left hT]
  · intro i
    by_cases hi : U i = 0
    · simp [P,hi,isIntegral_zero]
    · unfold P
      rw [← (hU hi).1]
      exact (hU hi).2
  · intro g hg
    rw [hD] at hg
    exact specialize_kill hT hg _
  · exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.C_ne_zero.mpr hl)
  · have hu : U l ≠ 0 := fun h => hl (by rw [h,Polynomial.eval_zero])
    have hle := hb l
    rw [hD,Pi.smul_apply,smul_eq_mul,Polynomial.natDegree_mul hT hu] at hle
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_C,← (hU hu).1]
    omega

set_option maxHeartbeats 800000 in
lemma tangent_vector [Fintype β] (φ : k →+* K) (u : σ → K) (v : σ → L)
    (hs : ∀ f : MvPolynomial σ k, eval₂Hom ((algebraMap K L).comp φ) ((algebraMap K L) ∘ u) f = 0 →
      pencil ((algebraMap K L).comp φ) v ((algebraMap K L) ∘ u) f = 0)
    (G : β → σ → MvPolynomial σ k) (a : β → ℕ) (hg : ∀ i j, (G i j).IsHomogeneous (a i))
    (hgi : LinearIndependent L (fun i => eval₂Hom ((algebraMap K L).comp φ) v ∘ G i))
    (T : ι → σ → L[X]) (w : ι → ℕ) (hw : ∀ i j, (T i j).natDegree ≤ w i)
    (hti : LinearIndependent L (fun i => Polynomial.evalRingHom 0 ∘ T i))
    (ho : ∀ i j, ∑ t, T i t * pencil ((algebraMap K L).comp φ) v ((algebraMap K L) ∘ u)
      (G j t) = 0)
    (hc : Fintype.card β + Fintype.card ι = Fintype.card σ) :
    ∃ P : Form σ L[X], pureForm (Fintype.card β) P ∧
      (∀ l, IsIntegral (Algebra.adjoin K (Set.range (coneVec v))) (P l)) ∧
      (∀ g : σ → L[X], (∀ i, ∑ j, T i j * g j = 0) →
        wedge (fun j => Polynomial.C ((g j).eval 0)) P = 0) ∧
      ∃ l, P l ≠ 0 ∧ (P l).natDegree ≤ ∑ i, w i := by
  classical
  let ψ := pencil ((algebraMap K L).comp φ) v ((algebraMap K L) ∘ u)
  let I := (Finset.univ : Finset ι).toList
  let J := (Finset.univ : Finset β).toList
  let D := contracted T I (volume σ L[X])
  obtain ⟨x,hx,hd⟩ := dual_poly T hti
  have hD : D ≠ 0 := contracted_ne T I (Finset.nodup_toList _) hx hd
  have hp : pureForm (Fintype.card β) D := by
    apply contracted_pure
    simpa only [I,Finset.length_toList,Finset.card_univ,hc] using (volume_pure (σ := σ) (R := L[X]))
  have hb (l : List σ) : (D l).natDegree ≤ ∑ i, w i := by
    have h := contracted_degree T w hw I l
    rwa [← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset] at h
  have hv : LinearIndependent L (fun i => Polynomial.evalRingHom 0 ∘ (ψ ∘ G i)) := by
    simpa [Function.comp_def,ψ,pencil_eval] using hgi
  have hk (i : β) : wedge (ψ ∘ G i) D = 0 :=
    contracted_kill T I (fun j _ => ho j i) (volume_top _)
  let H := wedged G J (eps σ _)
  have he : ψ ∘ H = wedged (fun i => ψ ∘ G i) J (eps σ _) := by
    rw [show H = wedged G J (eps σ _) from rfl, wedged_map,eps_map]
  have H0 : ψ ∘ H ≠ 0 ∧ ∀ i j, D i * (ψ ∘ H) j = (ψ ∘ H) i * D j := by
    rw [he]
    exact proportional hv hp hk
  obtain ⟨P,hP,hInt,hkill,hl⟩ := scaled_factor φ u v hs D _ _ hD hp hb H _
    (wedged_homog a hg J) H0.1 H0.2
  exact ⟨P,hP,hInt,fun g hg => hkill g (contracted_kill T I (fun i _ => hg i) (volume_top _)),hl⟩

end Exterior

section ConeTest
variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] [Fintype σ] [Fintype τ]

omit [CharZero L] in
lemma rank_test [IsAlgClosed k] (v : σ → L) (hv : v ≠ 0) (f : τ → MvPolynomial σ k)
    (hsm : ∀ x : σ → k, x ≠ 0 → (∀ i, eval x (f i) = 0) →
      LinearIndependent k (fun i => fun j => eval x (pderiv j (f i))))
    (ψ : MvPolynomial σ k →+* L) (hf : ∀ i, ψ (f i) = 0) (hx : ∀ j, ψ (X j) = v j)
    {P : Form σ L[X]} {d : ℕ} (hp : pureForm d P)
    (hk : ∀ i, wedge (fun j => Polynomial.C (ψ (pderiv j (f i)))) P = 0)
    {l : List σ} (hl : P l ≠ 0) : Fintype.card τ ≤ d := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨n,hn⟩ := smooth_dual f hsm ψ hf j
  have hd : dualAt (fun i t => ψ (pderiv t (f i))) ((ψ (X j))^n) := hn
  have hne : Polynomial.C ((ψ (X j))^n) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ (by rw [hx]; exact hj))
  let J := (Finset.univ : Finset τ).toList
  by_contra! h
  have hlen : l.length = d := by_contradiction fun h0 => hl (hp l h0)
  have e := small_killed (δ := (1 : L[X])) (fun y hy => by
      rw [(mul_eq_zero.mp hy).resolve_left hne,mul_zero]) (hd.map Polynomial.C) J
    (Finset.nodup_toList _) (P := P) (fun i _ => hk i) l (by simpa [J,hlen] using h)
  exact hl (by simpa using e)

set_option maxHeartbeats 900000 in
lemma cone_test [IsAlgClosed k] (φ : k →+* K) (v : σ → L)
    (f : τ → MvPolynomial σ k) (deg : τ → ℕ)
    (hhom : ∀ i, (f i).IsHomogeneous (deg i))
    (hsm : ∀ x : σ → k, x ≠ 0 → (∀ i, eval x (f i) = 0) →
      LinearIndependent k (fun i => fun j => eval x (pderiv j (f i))))
    (hf : ∀ i, eval₂Hom ((algebraMap K L).comp φ) v (f i) = 0)
    (d : ℕ) (ht : 0 < Algebra.trdeg K (Algebra.adjoin K (Set.range (coneVec v))))
    (hc : (d : Cardinal.{0}) + 2 ≤ (Fintype.card τ : Cardinal.{0}) +
      Algebra.trdeg K (Algebra.adjoin K (Set.range (coneVec v))))
    (P : Form σ L[X]) (hp : pureForm d P)
    (hint : ∀ l, IsIntegral (Algebra.adjoin K (Set.range (coneVec v))) (P l))
    (hk : ∀ i, wedge (fun j => Polynomial.C
      (eval₂Hom ((algebraMap K L).comp φ) v (pderiv j (f i)))) P = 0)
    (l : List σ) (hl : P l ≠ 0) : ∑ i, (deg i - 1) ≤ (P l).natDegree := by
  let A := Algebra.adjoin K (Set.range (coneVec v))
  let x : σ → A := fun j => ⟨coneVec v j,Algebra.subset_adjoin (Set.mem_range_self _)⟩
  let ψ := eval₂Hom ((algebraMap K A).comp φ) x
  let G := fun i j => ψ (pderiv j (f i))
  have hx {g : MvPolynomial σ k} {e : ℕ} (hg : g.IsHomogeneous e) :
      (ψ g : L[X]) = Polynomial.X ^ e * Polynomial.C (eval₂Hom ((algebraMap K L).comp φ) v g) := by
    change A.val.toRingHom (eval₂Hom _ _ _) = _
    rw [map_eval₂Hom]
    exact cone_eval ((algebraMap K L).comp φ) v hg
  have hψ (i : τ) : ψ (f i) = 0 := by
    apply Subtype.ext
    rw [hx (hhom i),hf,map_zero,mul_zero]
    rfl
  have hd (j : σ) : x j ∈ (dualIdeal G).radical := by
    have h := smooth_dual f hsm ψ hψ j
    rw [show ψ (X j) = x j from eval₂Hom_X' _ _ _] at h
    exact h
  let a := fun i => deg i - 1
  let Y := fun i j => Polynomial.C (eval₂Hom ((algebraMap K L).comp φ) v (pderiv j (f i)))
  have he (i : τ) (j : σ) : (G i j : L[X]) = Polynomial.X ^ a i * Y i j := hx (hhom i).pderiv
  have ha (i : τ) (j : σ) : Polynomial.X ^ a i ∣ (G i j : L[X]) := ⟨Y i j,he i j⟩
  refine cone_bound (coneVec v) G hd a ha d ht hc hp hint ?_ l hl
  intro i
  rw [show (fun j => (G i j : L[X])) = (Polynomial.X : L[X]) ^ a i • Y i from funext (he i),
    wedge_left_scale, show wedge (Y i) P = 0 from hk i,smul_zero]

end ConeTest

-- Choose coordinate transcendence bases. For each coordinate outside a
-- basis, take a homogeneous relation of least degree involving that coordinate.
section Bases
variable {L K : Type} [Field L] [Field K] [Algebra k L] [Algebra k K]

lemma extend_coords [Finite σ] (v : σ → L) (S : Set σ) (hs : AlgebraicIndepOn k v S) :
    ∃ I : Set σ, S ⊆ I ∧ Maximal (AlgebraicIndepOn k v) I := by
  let U := {I : Set σ | S ⊆ I ∧ AlgebraicIndepOn k v I}
  obtain ⟨I,⟨hi,ha⟩,hm⟩ := (Set.toFinite U).exists_maximal ⟨S,Set.Subset.rfl,hs⟩
  exact ⟨I,hi,ha,fun J hj hij => hm ⟨hi.trans hij,hj⟩ hij⟩

lemma coord_base {v : σ → L} {I : Set σ} (h : Maximal (AlgebraicIndepOn k v) I)
    (hs : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range v)) L) :
    IsTranscendenceBasis k (v ∘ (Subtype.val : I → σ)) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨h.1,?_⟩
  rw [Set.range_comp,Subtype.range_coe]
  constructor
  intro a
  apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ (hs.1 a)
  rintro x ⟨⟨i,rfl⟩,hx⟩
  have hn : i ∉ I := fun hi => hx (Set.mem_image_of_mem _ hi)
  by_contra hc
  exact hn (h.2 (h.1.insert hc) (Set.subset_insert _ _) (Set.mem_insert _ _))

lemma coord_degree [Fintype σ] {v : σ → L} {I : Set σ} [Fintype I]
    (h : Maximal (AlgebraicIndepOn k v) I)
    (hs : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range v)) L) :
    Algebra.trdeg k L = Fintype.card I := by
  simpa using (coord_base h hs).cardinalMk_eq_trdeg.symm

lemma transfer_indep (u : σ → K) (v : σ → L)
    (he : ∀ p : MvPolynomial σ k, aeval u p = 0 ↔ aeval v p = 0) (I : Set σ) :
    AlgebraicIndepOn k u I ↔ AlgebraicIndepOn k v I := by
  change AlgebraicIndependent k (u ∘ (Subtype.val : I → σ)) ↔
    AlgebraicIndependent k (v ∘ (Subtype.val : I → σ))
  simp only [algebraicIndependent_comp_subtype,he]

lemma cone_trdeg {v : σ → L} {I : Set σ} [Fintype I] (h : AlgebraicIndepOn k v I) :
    (Fintype.card I : Cardinal.{0}) ≤ Algebra.trdeg k (Algebra.adjoin k (Set.range (coneVec v))) := by
  let A := Algebra.adjoin k (Set.range (coneVec v))
  let x : I → A := fun i => ⟨coneVec v i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  let φ : A →ₐ[k] L := (Polynomial.aeval (1:L)).restrictScalars k |>.comp A.val
  have e : φ ∘ x = v ∘ (Subtype.val : I → σ) := by
    funext i
    change Polynomial.aeval (1:L) (Polynomial.X * Polynomial.C (v i)) = _
    simp
  have ha : AlgebraicIndependent k x := by
    apply AlgebraicIndependent.of_comp φ
    rw [e]
    exact h
  simpa using ha.cardinalMk_le_trdeg

lemma component_zero {v : σ → L} {p : MvPolynomial σ k}
    (h : eval₂Hom (Polynomial.C.comp (algebraMap k L)) (coneVec v) p = 0)
    (n : ℕ) (hn : n ∈ Finset.range (p.totalDegree+1)) :
    aeval v (homogeneousComponent n p) = 0 := by
  let φ := eval₂Hom (Polynomial.C.comp (algebraMap k L)) (coneVec v)
  have he : ∑ i ∈ Finset.range (p.totalDegree+1), φ (homogeneousComponent i p) = 0 := by
    rw [← map_sum, sum_homogeneousComponent]
    exact h
  have hh := congrArg (fun f : L[X] => f.coeff n) he
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem n hn, Polynomial.coeff_zero] at hh
  · rw [show φ (homogeneousComponent n p) = _ from cone_eval (algebraMap k L) v
      (homogeneousComponent_isHomogeneous n p), Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      if_pos rfl,one_mul] at hh
    exact hh
  · intro i _ hi
    rw [show φ (homogeneousComponent i p) = _ from cone_eval (algebraMap k L) v
      (homogeneousComponent_isHomogeneous i p), Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      if_neg (Ne.symm hi),zero_mul]

lemma exists_relation {v : σ → L} (hs : ∀ p : MvPolynomial σ k, aeval v p = 0 →
      eval₂Hom (Polynomial.C.comp (algebraMap k L)) (coneVec v) p = 0)
    {I : Set σ} (h : ¬AlgebraicIndepOn k v I) :
    ∃ (d : ℕ) (p : MvPolynomial σ k), p ≠ 0 ∧ p.IsHomogeneous d ∧
      p ∈ supported k I ∧ aeval v p = 0 := by
  change ¬AlgebraicIndependent k (v ∘ (Subtype.val : I → σ)) at h
  rw [algebraicIndependent_comp_subtype] at h
  push Not at h
  obtain ⟨p,hp,hv,hn⟩ := h
  have hw : ∃ d ∈ Finset.range (p.totalDegree+1), homogeneousComponent d p ≠ 0 := by
    by_contra! h0
    exact hn ((sum_homogeneousComponent _).symm.trans (Finset.sum_eq_zero h0))
  obtain ⟨d,hd,hne⟩ := hw
  refine ⟨d,_,hne,homogeneousComponent_isHomogeneous _ _,?_,component_zero (hs p hv) d hd⟩
  rw [mem_supported] at hp ⊢
  intro i hi
  obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support i).mp hi
  rw [support_homogeneousComponent] at hm
  exact hp ((mem_vars_iff_mem_support i).mpr ⟨m,(Finset.mem_filter.mp hm).1,hi⟩)

lemma pderiv_vars (p : MvPolynomial σ k) (i : σ) : (pderiv i p).vars ⊆ p.vars := by
  intro j hj
  obtain ⟨m,hm,hj⟩ := (mem_vars_iff_mem_support j).mp hj
  rw [mem_support_iff,coeff_pderiv] at hm
  apply (mem_vars_iff_mem_support j).mpr
  refine ⟨_,mem_support_iff.mpr (left_ne_zero_of_mul hm),?_⟩
  rw [Finsupp.mem_support_iff,Finsupp.add_apply]
  exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) _)

lemma pderiv_nonzero [CharZero k] {p : MvPolynomial σ k} {i : σ} (hi : i ∈ p.vars) :
    pderiv i p ≠ 0 := by
  obtain ⟨m,hm,hj⟩ := (mem_vars_iff_mem_support i).mp hi
  have he : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  apply support_nonempty.mp
  refine ⟨m - Finsupp.single i 1,mem_support_iff.mpr ?_⟩
  rw [coeff_pderiv,tsub_add_cancel_of_le he]
  exact mul_ne_zero (mem_support_iff.mp hm) (by rw [← Nat.cast_one (R := k), ← Nat.cast_add]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

lemma conormal_one [CharZero k] {v : σ → L} (hs : ∀ p : MvPolynomial σ k, aeval v p = 0 →
      eval₂Hom (Polynomial.C.comp (algebraMap k L)) (coneVec v) p = 0)
    {I : Set σ} (h : Maximal (AlgebraicIndepOn k v) I) (i : σ) (hi : i ∉ I) :
    ∃ (d : ℕ) (p : MvPolynomial σ k), p.IsHomogeneous d ∧ aeval v p = 0 ∧
      aeval v (pderiv i p) ≠ 0 ∧ ∀ j ∉ I, j ≠ i → pderiv j p = 0 := by
  classical
  have hn : ¬ AlgebraicIndepOn k v (insert i I) :=
    fun he => hi (h.2 he (Set.subset_insert _ _) (Set.mem_insert _ _))
  have hex := exists_relation hs hn
  let d := Nat.find hex
  obtain ⟨p,hp,hph,hps,hpv⟩ := Nat.find_spec hex
  have him : i ∈ p.vars := by
    by_contra hno
    apply hp
    refine algebraicIndependent_comp_subtype.mp h.1 _ (mem_supported.mpr ?_) hpv
    intro j hj
    exact (Set.mem_insert_iff.mp (mem_supported.mp hps hj)).resolve_left (by
      rintro rfl; contradiction)
  refine ⟨d,p,hph,hpv,?_,?_⟩
  · intro he
    have hpos : 0 < d := by
      obtain ⟨m,hm,hi⟩ := (mem_vars_iff_mem_support i).mp him
      rw [show d = _ from hph.degree_eq_sum_deg_support hm]
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have hm := Nat.find_min' hex (m := d-1) ⟨_,pderiv_nonzero him,hph.pderiv,
      mem_supported.mpr (fun _ hj => mem_supported.mp hps (pderiv_vars p i hj)),he⟩
    exact (Nat.sub_lt hpos Nat.one_pos).not_ge hm
  · intro j hj hji
    apply pderiv_eq_zero_of_notMem_vars
    exact fun hmem => hj ((Set.mem_insert_iff.mp (mem_supported.mp hps hmem)).resolve_left hji)


lemma conormals [CharZero k] {v : σ → L} (hs : ∀ p : MvPolynomial σ k, aeval v p = 0 →
      eval₂Hom (Polynomial.C.comp (algebraMap k L)) (coneVec v) p = 0)
    {I : Set σ} [Fintype ↥(Iᶜ)] (h : Maximal (AlgebraicIndepOn k v) I) :
    ∃ (d : ↥(Iᶜ) → ℕ) (p : ↥(Iᶜ) → MvPolynomial σ k),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ (∀ i, aeval v (p i) = 0) ∧
      LinearIndependent L (fun i => fun j => aeval v (pderiv j (p i))) := by
  choose d p hh hp hd ho using fun i : ↥(Iᶜ) => conormal_one hs h i i.property
  refine ⟨d,p,hh,hp,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc j
  have he := congrFun hc j.val
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  rw [Finset.sum_eq_single j] at he
  · exact (mul_eq_zero.mp he).resolve_right (hd j)
  · intro i _ hij
    rw [ho i j j.property (fun h => hij (Subtype.ext h.symm)),map_zero,mul_zero]
  · simp


end Bases

-- Lift prescribed values on independent coordinates to derivations by
-- formal smoothness and the square-zero extension. Rows over K kill u,
-- so these rows contribute zero to the degree of the pencil.
section Tangents
variable {K L R A : Type} [Field K] [Field L] [Algebra k L]

lemma lift_section [CommRing A] [Algebra k A] [Algebra A L] [IsScalarTower k A L]
    [Algebra.FormallySmooth A L] [CommRing R] [Algebra k R]
    (g : A →ₐ[k] R) (π : R →ₐ[k] L) (hπ : Function.Surjective π)
    (h0 : IsNilpotent (RingHom.ker π.toRingHom)) (he : ∀ a, π (g a) = algebraMap A L a) :
    ∃ f : L →ₐ[k] R, (∀ x, π (f x) = x) ∧ ∀ a, f (algebraMap A L a) = g a := by
  let : Algebra A R := g.toRingHom.toAlgebra
  let p : R →ₐ[A] L := ⟨π.toRingHom,he⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) p hπ h0
  have hf (a : A) : f (algebraMap A L a) = g a := f.commutes a
  let F : L →ₐ[k] R := ⟨f.toRingHom,fun c => by
    change f (algebraMap k L c) = _
    rw [IsScalarTower.algebraMap_apply k A L, hf,g.commutes]⟩
  exact ⟨F,fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A L) p hπ h0 x,hf⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma smooth_over_subring [CharZero L] (S : Set L) :
    Algebra.FormallySmooth (Algebra.adjoin k S) L := by
  let F := IntermediateField.adjoin k S
  have : Algebra.FormallySmooth (Algebra.adjoin k S) F :=
    .of_isLocalization (nonZeroDivisors _)
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis F L
  have ht' := ht.isAlgebraic_field
  have : Algebra.FormallySmooth F L :=
    .of_algebraicIndependent_of_isSeparable ht.1
  exact .comp _ F _

open TrivSqZeroExt in
set_option maxHeartbeats 800000 in
lemma tangent_exists [CharZero L] {x : σ → L} (h : AlgebraicIndependent k x) (b : σ → L) :
    ∃ D : Derivation k L L, ∀ i, D (x i) = b i := by
  let A := Algebra.adjoin k (Set.range x)
  let R := TrivSqZeroExt L L
  let v : σ → R := fun i => (x i,b i)
  let g : A →ₐ[k] R := (aeval v).comp h.aevalEquiv.symm.toAlgHom
  let π : R →ₐ[k] L := fstHom k L L
  have he (a : A) : π (g a) = algebraMap A L a := by
    obtain ⟨p,rfl⟩ := h.aevalEquiv.surjective a
    have e : π.comp (aeval v) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,aeval_X,aeval_X]
      rfl
    change π (aeval v (h.aevalEquiv.symm (h.aevalEquiv p))) = _
    rw [AlgEquiv.symm_apply_apply,← AlgHom.comp_apply,e,h.algebraMap_aevalEquiv]
  have : Algebra.FormallySmooth A L := smooth_over_subring _
  obtain ⟨f,hf,hfg⟩ := lift_section g π (fun t => ⟨inl t,rfl⟩)
    (show IsNilpotent (RingHom.ker π.toRingHom) from ⟨2,kerIdeal_sq L L⟩) he
  let D : L →ₗ[k] L := ((sndHom L L).restrictScalars k).comp f.toLinearMap
  have hm (x y : L) : D (x*y) = x • D y + y • D x := by
    change (f (x*y)).snd = x • (f y).snd + y • (f x).snd
    rw [map_mul,snd_mul,IsCentralScalar.op_smul_eq_smul,
      show (f x).fst = x from hf x,show (f y).fst = y from hf y]
  refine ⟨Derivation.mk' D hm,?_⟩
  intro i
  have heq : f (x i) = v i := by
    have ht := hfg (h.aevalEquiv (X i))
    rw [h.algebraMap_aevalEquiv,aeval_X] at ht
    rw [ht]
    change aeval v (h.aevalEquiv.symm (h.aevalEquiv _)) = _
    rw [AlgEquiv.symm_apply_apply,aeval_X]
  change (f (x i)).snd = _
  rw [heq]; rfl

lemma tangent_chain [Fintype σ] (D : Derivation k L L) (x : σ → L) (p : MvPolynomial σ k) :
    ∑ j, D (x j) * aeval x (pderiv j p) = D (aeval x p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,mul_add,Finset.sum_add_distrib,hp,hq]
  | mul_X p j hp =>
    simp only [pderiv_mul,map_add,map_mul,aeval_X,mul_add,Finset.sum_add_distrib]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,← hp]
    simp only [pderiv_X,Pi.single_apply,apply_ite (aeval x), map_one,map_zero,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [Finset.mul_sum]
    simp [mul_comm,mul_left_comm,add_comm]

noncomputable def tangentRow (D : Derivation k L L) (u v : σ → L) : σ → L[X] :=
  fun j => Polynomial.C (D (v j)) + Polynomial.X * Polynomial.C (D (u j))

lemma tangent_eval (D : Derivation k L L) (u v : σ → L) (j : σ) (a : k) :
    (tangentRow D u v j).eval (algebraMap k L a) = D (v j + algebraMap k L a * u j) := by
  simp [tangentRow,Derivation.leibniz]
  exact mul_comm _ _

lemma tangent_vanish [Infinite k] [Fintype σ] (D : Derivation k L L) (u v : σ → L)
    (p : MvPolynomial σ k) (hp : pencil (algebraMap k L) v u p = 0) :
    ∑ j, tangentRow D u v j * pencil (algebraMap k L) v u (pderiv j p) = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (algebraMap k L).injective).mono
  rintro _ ⟨a,rfl⟩
  have he : aeval (fun j => v j + algebraMap k L a * u j) p = 0 :=
    (pencil_eval (algebraMap k L) v u p (algebraMap k L a)).symm.trans
      (by rw [hp,Polynomial.eval_zero])
  simp only [Set.mem_ofPred_eq,Polynomial.eval_finsetSum,Polynomial.eval_mul,tangent_eval,
    pencil_eval,Polynomial.eval_zero]
  exact (tangent_chain D _ _).trans ((congrArg D he).trans (map_zero _))


variable [Algebra k K] [Algebra K L] [IsScalarTower k K L] [CharZero L]

lemma adapted_derivations {v : σ → L} {I J : Set σ}
    (hi : AlgebraicIndepOn k v I) (hj : AlgebraicIndepOn K v J)
    (i : I) : ∃ D : Derivation k L L, D (v i) = 1 ∧
      (∀ j : I, j ≠ i → (j.val ∈ J ∨ i.val ∉ J) → D (v j) = 0) ∧
      (i.val ∈ J → ∀ c : K, D (algebraMap K L c) = 0) := by
  classical
  by_cases h : i.val ∈ J
  · let ii : J := ⟨i.val,h⟩
    obtain ⟨D,hD⟩ := tangent_exists (show AlgebraicIndependent K (v ∘ (Subtype.val : J → σ))
      from hj) (Pi.single ii 1)
    refine ⟨D.restrictScalars k,?_,?_,?_⟩
    · simpa [ii] using hD ii
    · intro j hji hh
      let jj : J := ⟨j.val,hh.resolve_right (not_not.mpr h)⟩
      have hne : jj ≠ ii := fun e => hji (Subtype.ext (congrArg (fun t : J => t.val) e))
      exact (hD jj).trans (Pi.single_eq_of_ne hne _)
    · exact fun _ c => D.map_algebraMap c
  · obtain ⟨D,hD⟩ := tangent_exists (show AlgebraicIndependent k (v ∘ (Subtype.val : I → σ))
      from hi) (Pi.single i 1)
    exact ⟨D,(hD i).trans (Pi.single_eq_same _ _),
      fun j hji _ => (hD j).trans (Pi.single_eq_of_ne hji _),fun h' => (h h').elim⟩

set_option maxHeartbeats 700000 in
lemma tangent_rows [Fintype σ] [Infinite k] (u : σ → K) {v : σ → L} {I J : Set σ}
    [Fintype I] [Fintype J] (hi : AlgebraicIndepOn k v I) (hj : AlgebraicIndepOn K v J)
    (hsub : J ⊆ I) :
    ∃ (T : I → σ → L[X]) (a : I → ℕ), (∑ i, a i) + Fintype.card J = Fintype.card I ∧
      (∀ i j, (T i j).natDegree ≤ a i) ∧
      LinearIndependent L (fun i => Polynomial.evalRingHom 0 ∘ T i) ∧
      ∀ (p : MvPolynomial σ k), pencil (algebraMap k L) v ((algebraMap K L) ∘ u) p = 0 →
        ∀ i, ∑ j, T i j * pencil (algebraMap k L) v ((algebraMap K L) ∘ u)
          (pderiv j p) = 0 := by
  classical
  choose D hone hzero hv using adapted_derivations hi hj
  let T := fun i => tangentRow (D i) ((algebraMap K L) ∘ u) v
  let a := fun i : I => if i.val ∈ J then 0 else 1
  refine ⟨T,a,?_,?_,?_,fun p hp i => tangent_vanish _ _ _ _ hp⟩
  · have he : Fintype.card {i : I // i.val ∈ J} = Fintype.card J :=
      Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtype (fun h => hsub h))
    have he' := Fintype.sum_subtype_add_sum_subtype (fun i : I => i.val ∈ J) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,he] at he'
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i : I => i.val ∈ J)]
    have h0 (j : {i : I // i.val ∈ J}) : a j.val = 0 := if_pos j.property
    have h1 (j : {i : I // i.val ∉ J}) : a j.val = 1 := if_neg j.property
    simp only [h0,h1,Finset.sum_const_zero,zero_add,Finset.sum_const,
      Finset.card_univ,smul_eq_mul,mul_one]
    rw [add_comm]
    exact he'
  · intro i j
    by_cases hi : i.val ∈ J
    · simp [T,tangentRow,hv i hi]
    · rw [show a i = 1 from if_neg hi]
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp
      · exact Polynomial.natDegree_mul_le.trans (by simp)
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have he (j : I) : ∑ i, c i * D i (v j) = 0 := by
      simpa [T,tangentRow,Finset.sum_apply] using congrFun hc j.val
    have hz (j : I) (hj : j.val ∈ J) : c j = 0 := by
      have h := he j
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),hone,mul_one] at h
      · exact h
      · intro i _ hij
        rw [hzero _ _ (Ne.symm hij) (Or.inl hj),mul_zero]
    intro j
    have h := he j
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),hone,mul_one] at h
    · exact h
    · intro i _ hij
      by_cases hi : i.val ∈ J
      · rw [hz _ hi,zero_mul]
      · rw [hzero _ _ (Ne.symm hij) (Or.inr hi),mul_zero]


end Tangents

-- Write y and l for the two basis sizes. If y + l exceeds the expected
-- dimension, the cone has enough parameters for division. This gives
-- sum (deg i - 1) ≤ y - l. Smoothness also gives y + s ≤ n + 1.
section TangentBound
variable {K L : Type} [Field L] [Field K] [Algebra K L]

lemma cone_pos (K : Type) [Field K] [Algebra K L] (v : σ → L) (hv : v ≠ 0) :
    0 < Algebra.trdeg K (Algebra.adjoin K (Set.range (coneVec v))) := by
  let A := Algebra.adjoin K (Set.range (coneVec v))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let x : A := ⟨coneVec v i,Algebra.subset_adjoin (Set.mem_range_self _)⟩
  have ht : Transcendental L (coneVec v i) := by
    intro h
    apply Polynomial.transcendental_X L
    have h' := h.mul (isAlgebraic_algebraMap (A := L[X]) (v i)⁻¹)
    change IsAlgebraic L (Polynomial.X * Polynomial.C (v i) * Polynomial.C (v i)⁻¹) at h'
    rwa [mul_assoc,← map_mul,mul_inv_cancel₀ hi,map_one,mul_one] at h'
  have : Algebra.Transcendental K A :=
    ⟨x,fun h => (ht.of_tower_top K) (h.algHom A.val)⟩
  exact trdeg_pos K A

variable [Algebra k K] [Algebra k L] [IsScalarTower k K L]
variable [IsAlgClosed k] [CharZero k] [CharZero L] [Fintype σ] [Fintype τ]

set_option maxHeartbeats 1500000 in
lemma tangent_inequality (u : σ → K) (v : σ → L)
    (f : τ → MvPolynomial σ k) (deg : τ → ℕ)
    (hhom : ∀ i, (f i).IsHomogeneous (deg i))
    (hsm : ∀ x : σ → k, x ≠ 0 → (∀ i, eval x (f i) = 0) →
      LinearIndependent k (fun i => fun j => eval x (pderiv j (f i))))
    (hf : ∀ i, aeval v (f i) = 0)
    (hv : v ≠ 0)
    (hcone : ∀ p : MvPolynomial σ k, aeval v p = 0 →
      eval₂Hom (Polynomial.C.comp (algebraMap k L)) (coneVec v) p = 0)
    (hs : ∀ p : MvPolynomial σ k, aeval v p = 0 →
      pencil (algebraMap k L) v ((algebraMap K L) ∘ u) p = 0)
    (he : ∀ p : MvPolynomial σ k, aeval ((algebraMap K L) ∘ u) p = 0 ↔ aeval v p = 0)
    {I J : Set σ} [Fintype I] [Fintype J] (hi : Maximal (AlgebraicIndepOn k v) I)
    (hj : AlgebraicIndepOn K v J) (hsub : J ⊆ I)
    (hnum : Fintype.card σ - Fintype.card I + 2 ≤ Fintype.card τ + Fintype.card J) :
    Fintype.card τ + Fintype.card I ≤ Fintype.card σ ∧
    (∑ i, (deg i - 1)) + Fintype.card J ≤ Fintype.card I := by
  classical
  let φ := algebraMap k K
  let u' := (algebraMap K L) ∘ u
  have hφ : (algebraMap K L).comp φ = algebraMap k L := (IsScalarTower.algebraMap_eq k K L).symm
  obtain ⟨d,p,hh,hp,hli⟩ := conormals hcone hi
  obtain ⟨T,w,hw,hT,hTi,ho⟩ := tangent_rows u hi.1 hj hsub
  let G := fun i j => pderiv j (p i)
  have hcard : Fintype.card ↥(Iᶜ) = Fintype.card σ - Fintype.card I :=
    Fintype.card_subtype_compl (fun i => i ∈ I)
  have hc : Fintype.card ↥(Iᶜ) + Fintype.card I = Fintype.card σ := by
    rw [hcard,Nat.sub_add_cancel (Fintype.card_subtype_le _)]
  have hrel (q : MvPolynomial σ k) (hq : eval₂Hom ((algebraMap K L).comp φ) u' q = 0) :
      pencil ((algebraMap K L).comp φ) v u' q = 0 := by
    rw [hφ] at hq ⊢
    exact hs _ ((he _).mp hq)
  obtain ⟨P,hP,hint,hkill,l,hl,hb⟩ := tangent_vector φ u v hrel G (fun i => d i - 1)
    (fun i _ => (hh i).pderiv) (by rw [hφ]; exact hli) T w hT hTi
    (by rw [hφ]; exact fun i j => ho _ (hs _ (hp j)) i) hc
  have hk (i : τ) : wedge (fun j => Polynomial.C (eval₂Hom ((algebraMap K L).comp φ)
      v (pderiv j (f i)))) P = 0 := by
    rw [hφ]
    have h := hkill _ (ho _ (hs _ (hf i)))
    simpa only [pencil_eval,zero_mul,add_zero] using h
  have hn : (Fintype.card ↥(Iᶜ) : Cardinal.{0}) + 2 ≤ (Fintype.card τ : Cardinal.{0}) +
      Algebra.trdeg K (Algebra.adjoin K (Set.range (coneVec v))) := by
    apply le_trans _ (add_le_add_right (cone_trdeg hj) _)
    rw [hcard]
    exact_mod_cast hnum
  have hbound := cone_test φ v f deg hhom hsm (by rw [hφ]; exact hf)
    _ (cone_pos K v hv) hn P hP hint hk l hl
  have hr := rank_test v hv f hsm (eval₂Hom ((algebraMap K L).comp φ) v)
    (by rw [hφ]; exact hf) (eval₂Hom_X' _ _) hP hk hl
  exact ⟨by omega,(Nat.add_le_add_right (hbound.trans hb) _).trans hw.le⟩

set_option maxHeartbeats 1000000 in
lemma field_bound (u : σ → K) (v : σ → L)
    (hu : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) K)
    (hv : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) L)
    (f : τ → MvPolynomial σ k) (deg : τ → ℕ)
    (hdeg : ∀ i, 1 ≤ deg i) (hhom : ∀ i, (f i).IsHomogeneous (deg i))
    (hsm : ∀ x : σ → k, x ≠ 0 → (∀ i, eval x (f i) = 0) →
      LinearIndependent k (fun i => fun j => eval x (pderiv j (f i))))
    (hf : ∀ i, aeval v (f i) = 0)
    (hcone : ∀ p : MvPolynomial σ k, aeval v p = 0 →
      eval₂Hom (Polynomial.C.comp (algebraMap k L)) (coneVec v) p = 0)
    (hs : ∀ p : MvPolynomial σ k, aeval v p = 0 →
      pencil (algebraMap k L) v ((algebraMap K L) ∘ u) p = 0)
    (he : ∀ p : MvPolynomial σ k, aeval ((algebraMap K L) ∘ u) p = 0 ↔ aeval v p = 0)
    (hF : ∑ i, deg i < Fintype.card σ) :
    Algebra.trdeg k L ≤ ((2 * Fintype.card σ - Fintype.card τ - ∑ i, deg i : ℕ) : Cardinal.{0}) := by
  classical
  obtain ⟨J,_,hj⟩ := extend_coords v ∅
    (show AlgebraicIndepOn K v ∅ from algebraicIndependent_empty_type)
  have hjk : AlgebraicIndepOn k v J :=
    AlgebraicIndependent.restrictScalars (algebraMap k K).injective hj.1
  obtain ⟨I,hsub,hi⟩ := extend_coords v J hjk
  have htr (p : MvPolynomial σ k) : aeval u p = 0 ↔ aeval v p = 0 := by
    rw [← map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective,
      map_aeval,← IsScalarTower.algebraMap_eq]
    exact he _
  have hi' : Maximal (AlgebraicIndepOn k u) I :=
    ⟨(transfer_indep u v htr I).mpr hi.1,fun S hS => hi.2 ((transfer_indep u v htr S).mp hS)⟩
  have hy := coord_degree hi' hu
  have hl := coord_degree hj hv
  rw [← trdeg_add_eq k K,hy,hl]
  suffices Fintype.card I + Fintype.card J ≤
      2 * Fintype.card σ - Fintype.card τ - ∑ i, deg i by exact_mod_cast this
  have hle : Fintype.card J ≤ Fintype.card I :=
    Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hiσ : Fintype.card I ≤ Fintype.card σ := Fintype.card_subtype_le _
  have hsum : ∑ i, (deg i - 1) + Fintype.card τ = ∑ i, deg i := by
    have h : ∑ i, (deg i - 1 + 1) = ∑ i, deg i :=
      Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hdeg i))
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using h
  by_contra! hc
  have hn : v ≠ 0 := by
    intro hz
    have hpos : 0 < Fintype.card I := by omega
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
    have h := algebraicIndependent_comp_subtype.mp hi.1 (X i.val)
      (mem_supported.mpr (by simp [i.property])) (by simp [hz])
    exact X_ne_zero _ h
  have hw := tangent_inequality u v f deg hhom hsm hf hn hcone hs he hi hj.1 hsub (by omega)
  omega

end TangentBound

-- At a minimal prime, a polynomial change of the two rows that specializes
-- to the identity preserves all relations. Its kernel is a prime contained
-- in the original one and contains the vanishing ideal of line pairs.
section Generic
variable {L : Type} [Field L] [Algebra k L]

lemma quotient_bound {R : Type} [CommRing R] (I : Ideal R) (m : WithBot ℕ∞)
    (h : ∀ P ∈ I.minimalPrimes, ringKrullDim (R ⧸ P) ≤ m) :
    ringKrullDim (R ⧸ I) ≤ m := by
  rw [ringKrullDim_quotient,Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  have hx : I ≤ x.val.asIdeal := (PrimeSpectrum.mem_zeroLocus ..).mp x.property
  obtain ⟨P,hP,hPx⟩ := Ideal.exists_minimalPrimes_le hx
  refine le_trans ?_ (h P hP)
  rw [Order.coheight_eq_krullDim_Ici,ringKrullDim_quotient]
  let g : Set.Ici x → PrimeSpectrum.zeroLocus (P : Set R) :=
    fun y => ⟨y.val.val,(PrimeSpectrum.mem_zeroLocus ..).mpr
      (show P ≤ y.val.val.asIdeal from hPx.trans y.property)⟩
  exact Order.krullDim_le_of_strictMono g (fun _ _ h => h)

lemma generated_algebraic (x : σ → L) (h : IntermediateField.adjoin k (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) L := by
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top,h]
  constructor
  intro a
  exact isAlgebraic_algebraMap (A := L) (⟨a,trivial⟩ : (⊤ : IntermediateField k L))

lemma gen_subfield (k : Type) [Field k] [Algebra k L] (u : σ → L) :
    let K := IntermediateField.adjoin k (Set.range u)
    let u' : σ → K := fun i => ⟨u i,IntermediateField.subset_adjoin k _ (Set.mem_range_self _)⟩
    IntermediateField.adjoin k (Set.range u') = ⊤ := by
  intro K u'
  let F := IntermediateField.adjoin k (Set.range u')
  have h : K ≤ F.map K.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨u' i,IntermediateField.subset_adjoin k _ (Set.mem_range_self _),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨a,ha,he⟩ := h x.property
  exact (show a = x from Subtype.ext he) ▸ ha

lemma gen_pair {A : Type} [CommRing A] [Algebra A L] [IsFractionRing A L]
    (y : Fin 2 × σ → L)
    (h : ∀ a : A, ∃ p : MvPolynomial (Fin 2 × σ) k, aeval y p = algebraMap A L a) :
    let K := IntermediateField.adjoin k (Set.range (fun j => y (0,j)))
    IntermediateField.adjoin K (Set.range (fun j => y (1,j))) = ⊤ := by
  intro K
  let V := IntermediateField.adjoin K (Set.range (fun j => y (1,j)))
  have hx (i : Fin 2 × σ) : y i ∈ V := by
    rcases i with ⟨a,i⟩
    fin_cases a
    · let u : K := ⟨y (0,i),IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
      exact V.algebraMap_mem u
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
  have ha (a : A) : algebraMap A L a ∈ V := by
    obtain ⟨p,hp⟩ := h a
    rw [← hp]
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C,IsScalarTower.algebraMap_apply k K L]
      exact V.algebraMap_mem _
    | add _ _ h1 h2 => rw [map_add]; exact V.add_mem h1 h2
    | mul_X _ i h1 => rw [map_mul,aeval_X]; exact V.mul_mem h1 (hx _)
  apply top_unique
  intro x _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
  exact V.div_mem (ha _) (ha _)


def moved {R : Type} [CommRing R] (x : Fin 2 × σ → R) (a b c d : R) : Fin 2 × σ → R :=
  fun i => if i.1 = 0 then a*x (0,i.2) + b*x (1,i.2) else c*x (0,i.2) + d*x (1,i.2)

lemma moved_id {R : Type} [CommRing R] (x : Fin 2 × σ → R) : moved x 1 0 0 1 = x := by
  funext ⟨i,j⟩
  fin_cases i <;> simp [moved]

lemma moved_map {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B)
    (x : Fin 2 × σ → R) (a b c d : R) :
    φ ∘ moved x a b c d = moved (φ ∘ x) (φ a) (φ b) (φ c) (φ d) := by
  funext ⟨i,j⟩
  fin_cases i <;> simp [moved]

lemma moved_pair (f : Fin s → MvPolynomial (Fin (n+1)) k)
    {x : Fin 2 × Fin (n+1) → k} (hx : x ∈ linePairs k n s f)
    (a b c d : k) (h : a*d-b*c ≠ 0) : moved x a b c d ∈ linePairs k n s f := by
  refine ⟨?_,?_⟩
  · rw [ind_iff_bracket]
    obtain ⟨i,j,hij⟩ := (ind_iff_bracket _).mp hx.1
    refine ⟨i,j,?_⟩
    convert mul_ne_zero h hij using 1
    simp [bracket,moved]
    ring
  · intro i r t
    have he : (fun j => r * moved x a b c d (0,j) + t * moved x a b c d (1,j)) =
        fun j => (r*a+t*c)*x (0,j) + (r*b+t*d)*x (1,j) := by
      funext j
      simp [moved]
      ring
    rw [he]
    exact hx.2 i _ _

lemma moved_eval (y : Fin 2 × σ → L) (a b c d : k) (p : MvPolynomial (Fin 2 × σ) k) :
    aeval y (bind₁ (moved X (C a) (C b) (C c) (C d)) p) =
      aeval (moved y (algebraMap k L a) (algebraMap k L b) (algebraMap k L c)
        (algebraMap k L d)) p := by
  rw [aeval_bind₁]
  congr 2
  funext ⟨i,j⟩
  fin_cases i <;> simp [moved]

lemma moved_vanish (f : Fin s → MvPolynomial (Fin (n+1)) k)
    (y : Fin 2 × Fin (n+1) → L)
    (hy : ∀ p ∈ vanishingIdeal k (linePairs k n s f), aeval y p = 0)
    (a b c d : k) (h : a*d-b*c ≠ 0) (p : MvPolynomial (Fin 2 × Fin (n+1)) k)
    (hp : p ∈ vanishingIdeal k (linePairs k n s f)) :
    aeval (moved y (algebraMap k L a) (algebraMap k L b) (algebraMap k L c)
        (algebraMap k L d)) p = 0 := by
  rw [← moved_eval]
  apply hy
  rw [mem_vanishingIdeal_iff]
  intro x hx
  rw [moved_eval]
  exact mem_vanishingIdeal_iff.mp hp _ (moved_pair f hx a b c d h)


noncomputable def motion (y : Fin 2 × σ → L) (a b c d : k[X]) : Fin 2 × σ → L[X] :=
  moved (Polynomial.C ∘ y) (a.map (algebraMap k L)) (b.map (algebraMap k L))
    (c.map (algebraMap k L)) (d.map (algebraMap k L))

lemma motion_eval (y : Fin 2 × σ → L) (a b c d : k[X]) (p : MvPolynomial (Fin 2 × σ) k)
    (t : k) :
    (aeval (motion y a b c d) p).eval (algebraMap k L t) =
      aeval (moved y (algebraMap k L (a.eval t)) (algebraMap k L (b.eval t))
        (algebraMap k L (c.eval t)) (algebraMap k L (d.eval t))) p := by
  let π := Polynomial.evalRingHom (algebraMap k L t)
  have he : π.comp (algebraMap k L[X]) = algebraMap k L := by
    ext; simp [π,Polynomial.algebraMap_apply]
  have hmap (x : k[X]) : π (x.map (algebraMap k L)) = algebraMap k L (x.eval t) :=
    Polynomial.eval_map_apply _ _
  change π (aeval _ _) = _
  rw [map_aeval,he]
  change eval₂Hom (algebraMap k L) (π ∘ moved _ _ _ _ _) _ = _
  rw [moved_map,hmap,hmap,hmap,hmap]
  have hf : π ∘ (Polynomial.C ∘ y) = y := by funext i; simp [π]
  rw [hf]
  rfl

set_option maxHeartbeats 600000 in
lemma motion_preserve [Infinite k] (f : Fin s → MvPolynomial (Fin (n+1)) k)
    (y : Fin 2 × Fin (n+1) → L)
    (hy : RingHom.ker (aeval y : MvPolynomial (Fin 2 × Fin (n+1)) k →ₐ[k] L).toRingHom ∈
      (vanishingIdeal k (linePairs k n s f)).minimalPrimes)
    (a b c d : k[X]) (t : k) (ha : a.eval t = 1) (hb : b.eval t = 0)
    (hc : c.eval t = 0) (hd : d.eval t = 1)
    (p : MvPolynomial (Fin 2 × Fin (n+1)) k) (hp : aeval y p = 0) :
    aeval (motion y a b c d) p = 0 := by
  let R := MvPolynomial (Fin 2 × Fin (n+1)) k
  let I := vanishingIdeal k (linePairs k n s f)
  let z := motion y a b c d
  let J := RingHom.ker (aeval z : R →ₐ[k] L[X]).toRingHom
  have hj : I ≤ J := by
    intro q hq
    change aeval z q = 0
    let Δ := a*d-b*c
    have hh : Δ.map (algebraMap k L) ≠ 0 := by
      intro he
      have h := Polynomial.eval_map_apply (p := Δ) (algebraMap k L) t
      rw [he] at h
      simp [Δ,ha,hb,hc,hd] at h
    apply (mul_eq_zero.mp _).resolve_right hh
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (algebraMap k L).injective).mono
    rintro _ ⟨r,rfl⟩
    simp only [Set.mem_ofPred_eq,z,Polynomial.eval_mul, Polynomial.eval_map_apply, motion_eval,
      Polynomial.eval_zero]
    by_cases he : Δ.eval r = 0
    · rw [he,map_zero,mul_zero]
    · rw [moved_vanish f y (fun w hw => hy.le hw) _ _ _ _ (by
        simpa [Δ] using he) q hq,zero_mul]
  have hle : J ≤ RingHom.ker (aeval y : R →ₐ[k] L).toRingHom := by
    intro q hq
    change aeval (motion y a b c d) q = 0 at hq
    have he := motion_eval y a b c d q t
    rw [hq,Polynomial.eval_zero,ha,hb,hc,hd,map_one,map_zero,moved_id] at he
    exact he.symm
  exact (hy.2 ⟨RingHom.ker_isPrime _,hj⟩ hle) (show p ∈ RingHom.ker (aeval y : R →ₐ[k] L).toRingHom from hp)


lemma component_data [Infinite k] (f : Fin s → MvPolynomial (Fin (n+1)) k)
    (y : Fin 2 × Fin (n+1) → L)
    (hy : RingHom.ker (aeval y : MvPolynomial (Fin 2 × Fin (n+1)) k →ₐ[k] L).toRingHom ∈
      (vanishingIdeal k (linePairs k n s f)).minimalPrimes) :
    let u := fun j => y (0,j)
    let v := fun j => y (1,j)
    (∀ i, aeval v (f i) = 0) ∧
    (∀ p : MvPolynomial (Fin (n+1)) k, aeval v p = 0 →
      eval₂Hom (Polynomial.C.comp (algebraMap k L)) (coneVec v) p = 0) ∧
    (∀ p : MvPolynomial (Fin (n+1)) k, aeval v p = 0 → pencil (algebraMap k L) v u p = 0) ∧
    (∀ p : MvPolynomial (Fin (n+1)) k, aeval u p = 0 ↔ aeval v p = 0) := by
  intro u v
  have aux (i : Fin 2) (a b c d : k[X]) (t : k) (ha : a.eval t = 1) (hb : b.eval t = 0)
      (hc : c.eval t = 0) (hd : d.eval t = 1) (p : MvPolynomial (Fin (n+1)) k)
      (hp : aeval (fun j => y (i,j)) p = 0) :
      aeval (fun j => motion y a b c d (i,j)) p = 0 := by
    have h := motion_preserve f y hy a b c d t ha hb hc hd (rename (fun j => (i,j)) p)
      (by rw [aeval_rename]; exact hp)
    rw [aeval_rename] at h
    exact h
  have spec (x : Fin (n+1) → L[X]) (p : MvPolynomial (Fin (n+1)) k)
      (hp : aeval x p = 0) : aeval (fun j => (x j).eval 0) p = 0 := by
    let π := Polynomial.evalRingHom (0 : L)
    have he : π.comp (algebraMap k L[X]) = algebraMap k L := by
      ext; simp [π,Polynomial.algebraMap_apply]
    have h := congrArg π hp
    rw [map_aeval,he,map_zero] at h
    exact h
  have eq : algebraMap k L[X] = Polynomial.C.comp (algebraMap k L) := by
    ext; simp [Polynomial.algebraMap_apply]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    let p := rename (fun j => ((1 : Fin 2),j)) (f i)
    have hp : p ∈ vanishingIdeal k (linePairs k n s f) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      unfold p
      rw [aeval_rename,aeval_eq_eval]
      simpa [Function.comp_def] using hx.2 i 0 1
    have he : aeval y p = 0 := hy.le hp
    unfold p at he
    rw [aeval_rename] at he
    exact he
  · intro p hp
    have h := aux 1 1 0 0 Polynomial.X 1 (by simp) (by simp) (by simp) (by simp) p hp
    rw [aeval_eq_eval₂Hom,eq] at h
    unfold coneVec
    simpa [motion,moved,v] using h
  · intro p hp
    have h := aux 1 1 0 Polynomial.X 1 0 (by simp) (by simp) (by simp) (by simp) p hp
    rw [aeval_eq_eval₂Hom,eq] at h
    simpa [motion,moved,pencil,v,u,add_comm] using h
  · intro p
    constructor
    · intro hp
      have h := aux 0 Polynomial.X (1-Polynomial.X) 0 1 1 (by simp) (by simp) (by simp)
        (by simp) p hp
      simpa [motion,moved,v] using spec _ _ h
    · intro hp
      have h := aux 1 1 0 (1-Polynomial.X) Polynomial.X 1 (by simp) (by simp) (by simp)
        (by simp) p hp
      simpa [motion,moved,u] using spec _ _ h


set_option maxHeartbeats 1000000 in
lemma generic_bound [IsAlgClosed k] [CharZero k] [CharZero L]
    (deg : Fin s → ℕ) (f : Fin s → MvPolynomial (Fin (n+1)) k)
    (hdeg : ∀ i, 1 ≤ deg i) (hhom : ∀ i, (f i).IsHomogeneous (deg i))
    (hsm : ∀ x : Fin (n+1) → k, x ≠ 0 → (∀ i, eval x (f i) = 0) →
      LinearIndependent k (fun i => fun j => eval x (pderiv j (f i))))
    (hF : ∑ i, deg i < n+1)
    {A : Type} [CommRing A] [Algebra A L] [IsFractionRing A L] (y : Fin 2 × Fin (n+1) → L)
    (h : ∀ a : A, ∃ p : MvPolynomial (Fin 2 × Fin (n+1)) k, aeval y p = algebraMap A L a)
    (hy : RingHom.ker (aeval y : MvPolynomial (Fin 2 × Fin (n+1)) k →ₐ[k] L).toRingHom ∈
      (vanishingIdeal k (linePairs k n s f)).minimalPrimes) :
    Algebra.trdeg k L ≤ ((2*n+2-s-∑ i, deg i : ℕ) : Cardinal.{0}) := by
  let u := fun j => y (0,j)
  let v := fun j => y (1,j)
  let K := IntermediateField.adjoin k (Set.range u)
  let u' : Fin (n+1) → K := fun i => ⟨u i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩
  have hu := generated_algebraic u' (gen_subfield k u)
  have hv : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) L :=
    generated_algebraic v (gen_pair y h)
  obtain ⟨hf,hcone,hs,he⟩ := component_data f y hy
  have hb := field_bound u' v hu hv f deg hdeg hhom hsm hf hcone hs he
    (by rw [Fintype.card_fin]; exact hF)
  rw [Fintype.card_fin,Fintype.card_fin,show 2*(n+1) = 2*n+2 by omega] at hb
  exact hb

set_option maxHeartbeats 1000000 in
lemma line_upper [IsAlgClosed k] [CharZero k] (deg : Fin s → ℕ)
    (f : Fin s → MvPolynomial (Fin (n+1)) k) (_hs : 1 < s)
    (hdeg : ∀ i, 1 ≤ deg i) (hhom : ∀ i, (f i).IsHomogeneous (deg i))
    (hsm : ∀ x : Fin (n+1) → k, x ≠ 0 → (∀ i, eval x (f i) = 0) →
      LinearIndependent k (fun i => fun j => eval x (pderiv j (f i))))
    (hF : ∑ i, deg i < n+1)
    (_hnum : (0 : ℤ) ≤ 2 * (n : ℤ) - ((∑ i, deg i : ℕ) : ℤ) - (s : ℤ) - 2) :
    ringKrullDim (MvPolynomial (Fin 2 × Fin (n+1)) k ⧸
        vanishingIdeal k (linePairs k n s f)) ≤
      ((2*n+2-s-∑ i, deg i : ℕ) : WithBot ℕ∞) := by
  apply quotient_bound
  intro P hP
  have : P.IsPrime := hP.isPrime
  let R := MvPolynomial (Fin 2 × Fin (n+1)) k
  let A := R ⧸ P
  let L := FractionRing A
  let ev : R →ₐ[k] L := (IsScalarTower.toAlgHom k A L).comp (Ideal.Quotient.mkₐ k P)
  let y := fun i => ev (X i)
  have he : ev = aeval y := by ext i; simp [y]
  have hh : RingHom.ker (aeval y : R →ₐ[k] L).toRingHom = P := by
    rw [← he]
    ext a
    change algebraMap A L (Ideal.Quotient.mk P a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L), Ideal.Quotient.eq_zero_iff_mem]
  have h (a : A) : ∃ p : R, aeval y p = algebraMap A L a := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨p,by rw [← he]; rfl⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hL := generic_bound deg f hdeg hhom hsm hF y h (by rw [hh]; exact hP)
  apply dim_upper_of_trdeg k
  exact (trdeg_le_of_injective (IsScalarTower.toAlgHom k A L)
    (IsFractionRing.injective A L)).trans hL


end Generic

end LineDimension

open LineDimension

theorem OMA.solution : type_of% @OMA.S_mo_147229.main := by
  intro k _ _ _ n s deg f hs hdeg hhom hsm hfano hnum
  let S := linePairs k n s f
  let R := MvPolynomial (Fin 2 × Fin (n+1)) k
  let m := 2*n+2-s-∑ i, deg i
  have hline : S.Nonempty := by
    exact line_exists deg f hs hdeg hhom hfano hnum
  have lower : (m : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ vanishingIdeal k S) := by
    exact line_lower deg f hhom hnum hline
  have upper : ringKrullDim (R ⧸ vanishingIdeal k S) ≤ (m : WithBot ℕ∞) := by
    exact line_upper deg f hs hdeg hhom hsm hfano hnum
  exact le_antisymm upper lower
