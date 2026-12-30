import OMAStatements.S_arxiv_2610_25845_c2

namespace OMA.P_arxiv_2610_25845_c2

universe u

open Cardinal Algebra

/-- A proper quotient of a finitely generated domain has smaller transcendence degree. -/
theorem trdeg_lt_same {K : Type*} {D C : Type u} [CommRing K] [IsDomain K] [CommRing D] [IsDomain D]
    [CommRing C] [IsDomain C] [Algebra K D] [Algebra K C] [FaithfulSMul K C]
    [Algebra.FiniteType K D] (g : D →ₐ[K] C) (hg : Function.Surjective g)
    (hn : ¬ Function.Injective g) : Algebra.trdeg K C < Algebra.trdeg K D := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K C
  have hfin : Algebra.trdeg K D < ℵ₀ := trdeg_lt_aleph0_of_finiteType
  have h1 : Algebra.trdeg K C ≤ Algebra.trdeg K D := trdeg_le_of_surjective g hg
  have hι : #ι = Algebra.trdeg K C := hx.cardinalMk_eq_trdeg
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.1 (by rw [hι]; exact h1.trans_lt hfin)
  choose y hy using fun i => hg (x i)
  have hyx : g ∘ y = x := funext hy
  have hyi : AlgebraicIndependent K y := AlgebraicIndependent.of_comp g (by rw [hyx]; exact hx.1)
  have hyb := hyi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [hι]; exact hle)
  have := hyb.isAlgebraic
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨z, hz, hz0⟩ := hn
  refine Ideal.comap_ne_bot_of_algebraic_mem (R := Algebra.adjoin K (Set.range y))
    (I := RingHom.ker g) hz0 hz (Algebra.IsAlgebraic.isAlgebraic z) ?_
  rw [eq_bot_iff]
  rintro ⟨w, hw⟩ hw'
  have hw0 : g w = 0 := hw'
  rw [Algebra.adjoin_range_eq_range_aeval] at hw
  obtain ⟨F, rfl⟩ := hw
  have : MvPolynomial.aeval x F = 0 := by
    rw [← hyx, ← hw0]
    exact (MvPolynomial.comp_aeval_apply y g F).symm
  have hF : F = 0 := (injective_iff_map_eq_zero _).1 hx.1 F this
  subst hF
  exact Subtype.ext (map_zero _)

/-- From characteristic `p` to characteristic `0`. -/
theorem trdeg_le_mixed {p : ℕ} [hp : Fact p.Prime] {D C : Type u} [CommRing D] [IsDomain D]
    [CharZero D] [CommRing C] [IsDomain C] [Algebra (ZMod p) C]
    (g : D →+* C) (hg : Function.Surjective g) :
    Algebra.trdeg (ZMod p) C ≤ Algebra.trdeg ℤ D := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' (ZMod p) C
  rw [← hx.cardinalMk_eq_trdeg]
  choose y hy using fun i => hg (x i)
  refine AlgebraicIndependent.cardinalMk_le_trdeg (x := y) ?_
  have key : ∀ F : MvPolynomial ι ℤ, MvPolynomial.aeval y F = 0 →
      MvPolynomial.map (Int.castRingHom (ZMod p)) F = 0 := by
    intro F hF
    apply (injective_iff_map_eq_zero _).1 hx.1
    have h2 : g (MvPolynomial.aeval y F) = 0 := by rw [hF, map_zero]
    rw [← h2]
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext_int _ _
    · exact (funext hy).symm
  refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
  ext d
  rw [MvPolynomial.coeff_zero]
  suffices H : ∀ (n : ℕ) (F : MvPolynomial ι ℤ), MvPolynomial.aeval y F = 0 →
      (F.coeff d).natAbs ≤ n → F.coeff d = 0 from H _ F hF le_rfl
  intro n
  induction n with
  | zero => intro F _ h; simpa using h
  | succ n ih =>
    intro F hF h
    obtain ⟨G, rfl⟩ := (MvPolynomial.C_dvd_iff_zmod p F).2 (key F hF)
    have hG : MvPolynomial.aeval y G = 0 := by
      rw [map_mul] at hF
      rcases mul_eq_zero.1 hF with h | h
      · exfalso
        have : ((p : ℤ) : D) = 0 := by simpa using h
        exact hp.out.ne_zero (by exact_mod_cast this)
      · exact h
    rw [MvPolynomial.coeff_C_mul] at h ⊢
    have hp2 := hp.out.two_le
    by_cases h0 : G.coeff d = 0
    · simp [h0]
    · rw [ih G hG ?_, mul_zero]
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h
      have : 0 < (G.coeff d).natAbs := Int.natAbs_pos.2 h0
      nlinarith

open Classical in
/-- Transcendence degree over the prime ring, plus one in characteristic zero. -/
noncomputable def meas (D : Type u) [CommRing D] : ℕ :=
  if CharZero D then Cardinal.toNat (Algebra.trdeg ℤ D) + 1
  else Cardinal.toNat (@Algebra.trdeg (ZMod (ringChar D)) D _ _ (ZMod.algebra D (ringChar D)))

theorem meas_zero (D : Type u) [CommRing D] [CharZero D] :
    meas D = Cardinal.toNat (Algebra.trdeg ℤ D) + 1 := by
  rw [meas, if_pos ‹CharZero D›]

theorem meas_p (p : ℕ) [hp : Fact p.Prime] (D : Type u) [CommRing D] [Nontrivial D] [CharP D p]
    [i : Algebra (ZMod p) D] : meas D = Cardinal.toNat (Algebra.trdeg (ZMod p) D) := by
  have h : ¬ CharZero D := by
    intro h
    exact hp.out.ne_zero (CharP.eq D ‹CharP D p› (CharP.ofCharZero D))
  rw [meas, if_neg h]
  obtain rfl : p = ringChar D := (ringChar.eq D p).symm
  congr 2
  exact Subsingleton.elim _ _

theorem fin_p (p : ℕ) [hp : Fact p.Prime] (D : Type u) [CommRing D] [Algebra.FiniteType ℤ D]
    [Algebra (ZMod p) D] : Algebra.FiniteType (ZMod p) D := by
  have : IsScalarTower ℤ (ZMod p) D := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  exact Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod p) D

/-- A ring homomorphism between `ZMod p`-algebras is `ZMod p`-linear. -/
def homp (p : ℕ) {B C : Type u} [CommRing B] [CommRing C] [Algebra (ZMod p) B]
    [Algebra (ZMod p) C] (f : B →+* C) : B →ₐ[ZMod p] C :=
  AlgHom.mk f fun r => congrFun (congrArg DFunLike.coe
    (Subsingleton.elim (f.comp (algebraMap (ZMod p) B)) (algebraMap (ZMod p) C))) r

theorem char_cases (D : Type u) [CommRing D] [IsDomain D] :
    CharZero D ∨ ∃ p : ℕ, Fact p.Prime ∧ CharP D p := by
  obtain ⟨p, hp⟩ := CharP.exists D
  rcases CharP.char_is_prime_or_zero D p with h | h
  · exact Or.inr ⟨p, ⟨h⟩, hp⟩
  · subst h
    exact Or.inl (CharP.charP_to_charZero D)

theorem meas_mono {B C : Type u} [CommRing B] [IsDomain B] [CommRing C] [IsDomain C]
    [Algebra.FiniteType ℤ C] (f : B →+* C) (hf : Function.Injective f) : meas B ≤ meas C := by
  rcases char_cases C with h | ⟨p, hp, h⟩
  · have : CharZero B := ⟨fun a b hab => by
      have := congrArg f hab
      simpa using this⟩
    rw [meas_zero, meas_zero]
    have := trdeg_le_of_injective f.toIntAlgHom hf
    exact Nat.succ_le_succ (Cardinal.toNat_le_toNat this trdeg_lt_aleph0_of_finiteType)
  · have : CharP B p := f.charP hf p
    let _ := ZMod.algebra B p
    let _ := ZMod.algebra C p
    have := fin_p p C
    rw [meas_p p, meas_p p]
    let f' : B →ₐ[ZMod p] C := homp p f
    exact Cardinal.toNat_le_toNat (trdeg_le_of_injective f' hf)
      trdeg_lt_aleph0_of_finiteType

theorem meas_lt {D C : Type u} [CommRing D] [IsDomain D] [CommRing C] [IsDomain C]
    [Algebra.FiniteType ℤ D] (g : D →+* C) (hg : Function.Surjective g)
    (hn : ¬ Function.Injective g) : meas C < meas D := by
  rcases char_cases C with h | ⟨p, hp, h⟩
  · have := h
    have : CharZero D := ⟨fun a b hab => by
      have := congrArg g hab
      simpa using this⟩
    rw [meas_zero C, meas_zero D]
    have e : Algebra.trdeg ℤ C < Algebra.trdeg ℤ D := trdeg_lt_same g.toIntAlgHom hg hn
    exact Nat.succ_lt_succ (Cardinal.toNat_lt_toNat e trdeg_lt_aleph0_of_finiteType)
  · rcases char_cases D with h' | ⟨q, hq, h'⟩
    · let _ := ZMod.algebra C p
      rw [meas_zero D, meas_p p C]
      exact Nat.lt_succ_of_le (Cardinal.toNat_le_toNat (trdeg_le_mixed g hg)
        trdeg_lt_aleph0_of_finiteType)
    · have hq0 : ((q : ℕ) : C) = 0 := by
        rw [← map_natCast g, CharP.cast_eq_zero, map_zero]
      have hpq : p ∣ q := (CharP.cast_eq_zero_iff C p q).1 hq0
      obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp.out hq.out).1 hpq
      let _ := ZMod.algebra D p
      let _ := ZMod.algebra C p
      have := fin_p p D
      rw [meas_p p, meas_p p]
      let g' : D →ₐ[ZMod p] C := homp p g
      exact Cardinal.toNat_lt_toNat (trdeg_lt_same g' hg hn)
        trdeg_lt_aleph0_of_finiteType

theorem ft_of_surj {A C : Type u} [CommRing A] [CommRing C] [Algebra.FiniteType ℤ A]
    (f : A →+* C) (hf : Function.Surjective f) : Algebra.FiniteType ℤ C :=
  Algebra.FiniteType.of_surjective f.toIntAlgHom hf

/-- The case of finitely generated rings. -/
theorem core {A S : Type u} [CommRing A] [CommRing S] [Algebra.FiniteType ℤ A] [IsReduced A]
    (φ π : A →+* S) (hφ : Function.Injective φ) (hπ : Function.Surjective π) :
    Function.Injective π := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  have hprime : ∀ P : minimalPrimes A, P.1.IsPrime := fun P => P.2.1.1
  have : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  have hQ : ∀ P : minimalPrimes A, ∃ Q ∈ minimalPrimes S, Q.comap φ = P.1 := by
    intro P
    apply Ideal.exists_minimalPrimes_comap_eq (I := ⊥) φ P.1
    have : Ideal.comap φ ⊥ = ⊥ := (RingHom.injective_iff_ker_eq_bot φ).1 hφ
    rw [this]
    exact P.2
  choose Q hQm hQc using hQ
  have hQp : ∀ P, (Q P).IsPrime := fun P => (hQm P).1.1
  have hτ : ∀ P : minimalPrimes A, ∃ P' : minimalPrimes A, P'.1 ≤ (Q P).comap π := by
    intro P
    obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A))
      (J := (Q P).comap π) bot_le
    exact ⟨⟨p, hp⟩, hle⟩
  choose τ hτ using hτ
  let m : minimalPrimes A → ℕ := fun P => meas (A ⧸ P.1)
  -- the quotient `S / Q P`
  have h1 : ∀ P, m P ≤ meas (S ⧸ Q P) := by
    intro P
    have := ft_of_surj ((Ideal.Quotient.mk (Q P)).comp π) (Ideal.Quotient.mk_surjective.comp hπ)
    refine meas_mono (Ideal.quotientMap (Q P) φ (hQc P).ge) ?_
    exact Ideal.quotientMap_injective' (hQc P).le
  have h2 : ∀ P, (Q P).comap π ≠ (τ P).1 → meas (S ⧸ Q P) < m (τ P) := by
    intro P hne
    have := ft_of_surj (Ideal.Quotient.mk (τ P).1) Ideal.Quotient.mk_surjective
    refine meas_lt (Ideal.quotientMap (Q P) π (hτ P)) (Ideal.quotientMap_surjective hπ) ?_
    intro hinj
    apply hne
    refine le_antisymm ?_ (hτ P)
    intro a ha
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hinj
    rw [Ideal.quotientMap_mk, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  have h3 : ∀ P, m P ≤ m (τ P) := by
    intro P
    have := ft_of_surj (Ideal.Quotient.mk (τ P).1) Ideal.Quotient.mk_surjective
    refine (h1 P).trans ?_
    have hs : Function.Surjective (Ideal.quotientMap (Q P) π (hτ P)) :=
      Ideal.quotientMap_surjective hπ
    by_cases h : Function.Injective (Ideal.quotientMap (Q P) π (hτ P))
    · exact meas_mono (RingEquiv.ofBijective _ ⟨h, hs⟩).symm.toRingHom (RingEquiv.injective _)
    · exact (meas_lt _ hs h).le
  have hgood : ∀ P : minimalPrimes A, RingHom.ker π ≤ P.1 := by
    by_contra hbad
    push Not at hbad
    obtain ⟨P, hPb, hPmax⟩ := Set.exists_max_image {P : minimalPrimes A | ¬ RingHom.ker π ≤ P.1} m
      (Set.toFinite _) hbad
    have h4 : ∀ P1, m P ≤ m P1 → (Q P1).comap π = (τ P1).1 := by
      intro P1 hP1
      by_cases hg : RingHom.ker π ≤ (τ P1).1
      · refine le_antisymm ?_ (hτ P1)
        have := Ideal.map_isPrime_of_surjective hπ hg
        have hmin := (hQm P1).2 (y := (τ P1).1.map π) ⟨this, bot_le⟩
          (Ideal.map_le_iff_le_comap.2 (hτ P1))
        refine (Ideal.comap_mono hmin).trans ?_
        rw [Ideal.comap_map_of_surjective π hπ]
        exact sup_le le_rfl hg
      · by_contra hne
        have := h2 P1 hne
        have := h1 P1
        have := hPmax (τ P1) hg
        omega
    let T := {P1 : minimalPrimes A // m P ≤ m P1}
    let σ : T → T := fun P1 => ⟨τ P1.1, P1.2.trans (h3 P1.1)⟩
    have hσ : Function.Injective σ := by
      intro a b hab
      have hab' : τ a.1 = τ b.1 := congrArg Subtype.val hab
      have e : (Q a.1).comap π = (Q b.1).comap π := by rw [h4 _ a.2, h4 _ b.2, hab']
      have e' := Ideal.comap_injective_of_surjective π hπ e
      apply Subtype.ext
      apply Subtype.ext
      rw [← hQc, ← hQc, e']
    obtain ⟨P1, hP1⟩ := Finite.surjective_of_injective hσ ⟨P, le_rfl⟩
    have hP1' : τ P1.1 = P := congrArg Subtype.val hP1
    apply hPb
    rw [← hP1', ← h4 _ P1.2]
    exact Ideal.comap_mono bot_le
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  have : sInf (minimalPrimes A) = (⊥ : Ideal A) := by
    rw [minimalPrimes, Ideal.sInf_minimalPrimes]
    exact (nilradical_eq_zero A)
  rw [← this]
  exact le_sInf fun P hP => hgood ⟨P, hP⟩

theorem mem_fin {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (s : Set A) (t : A)
    (ht : t ∈ Algebra.adjoin R s) :
    ∃ c : Finset R, t ∈ Algebra.adjoin ℤ (s ∪ algebraMap R A '' (c : Set R)) := by
  classical
  have mono : ∀ c c' : Finset R, c ⊆ c' → Algebra.adjoin ℤ (s ∪ algebraMap R A '' (c : Set R)) ≤
      Algebra.adjoin ℤ (s ∪ algebraMap R A '' (c' : Set R)) := fun c c' h =>
    Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono (by exact_mod_cast h)))
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, Algebra.subset_adjoin (Or.inl hx)⟩
  | algebraMap r => exact ⟨{r}, Algebra.subset_adjoin (Or.inr ⟨r, by simp, rfl⟩)⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c ∪ d, add_mem (mono _ _ Finset.subset_union_left hc)
      (mono _ _ Finset.subset_union_right hd)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c ∪ d, mul_mem (mono _ _ Finset.subset_union_left hc)
      (mono _ _ Finset.subset_union_right hd)⟩

end OMA.P_arxiv_2610_25845_c2

open OMA.P_arxiv_2610_25845_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25845_c2.main := by
  classical
  intro R A _ _ _ hft _ J φ hφ
  obtain ⟨s, hs⟩ := hft.out
  rw [eq_bot_iff]
  intro j hj
  choose y hy using fun a => Ideal.Quotient.mk_surjective (φ a)
  choose c hc using fun t : A => mem_fin (R := R) (s : Set A) t (by rw [hs]; trivial)
  let C : Finset R := c j ∪ s.biUnion fun a => c (y a)
  let G : Finset A := s ∪ C.image (algebraMap R A)
  let B : Subalgebra ℤ A := Algebra.adjoin ℤ (G : Set A)
  have hB : ∀ t, c t ⊆ C → t ∈ B := by
    intro t ht
    refine Algebra.adjoin_mono ?_ (hc t)
    intro a ha
    rcases ha with ha | ⟨r, hr, rfl⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ ha)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ht hr)))
  have hjB : j ∈ B := hB j Finset.subset_union_left
  have hyB : ∀ a ∈ s, y a ∈ B := fun a ha => hB _
    ((Finset.subset_biUnion_of_mem (fun a => c (y a)) ha).trans Finset.subset_union_right)
  let q : A →ₐ[ℤ] A ⧸ J := (Ideal.Quotient.mk J).toIntAlgHom
  let φ' : A →ₐ[ℤ] A ⧸ J := φ.toRingHom.toIntAlgHom
  have hle : B ≤ (B.map q).comap φ' := by
    refine Algebra.adjoin_le ?_
    intro a ha
    rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha
    · exact ⟨y a, hyB a ha, hy a⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨algebraMap R A r, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ ha)), (φ.commutes r).symm⟩
  have : Algebra.FiniteType ℤ B := (Subalgebra.fg_iff_finiteType B).1 ⟨G, rfl⟩
  have : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  have hinj := core (A := B) (S := B.map q)
    ((φ'.comp B.val).codRestrict (B.map q) fun b => hle b.2).toRingHom
    ((q.comp B.val).codRestrict (B.map q) fun b => ⟨b, b.2, rfl⟩).toRingHom
    (by
      intro a b hab
      exact Subtype.ext (hφ (congrArg Subtype.val hab)))
    (by
      rintro ⟨_, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩)
  have : (⟨j, hjB⟩ : B) = 0 := by
    apply hinj
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.2 hj
  exact congrArg Subtype.val this
