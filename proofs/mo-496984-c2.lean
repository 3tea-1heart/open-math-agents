import OMAStatements.S_mo_496984_c2

namespace OMA.P_mo_496984_c2

open Polynomial in
lemma alg {A L : Type*} [CommRing A] [IsDomain A] [CharZero A] [Field L] [Algebra A L]
    (hinj : Function.Injective (algebraMap A L)) [Algebra.IsAlgebraic A L] (θ : L) :
    ∃ (P : A[X]) (e : A), e ≠ 0 ∧ ∀ φ : A →+* ℂ, φ e ≠ 0 →
      (∃ t, eval₂ φ t P = 0) ∧ ∀ t, eval₂ φ t P = 0 → eval₂ φ t (derivative P) ≠ 0 ∧
        ∀ g : A[X], aeval θ g = 0 → eval₂ φ t g = 0 := by
  classical
  have hex : ∃ d, ∃ P : A[X], P ≠ 0 ∧ aeval θ P = 0 ∧ P.natDegree = d := by
    obtain ⟨P, h1, h2⟩ := Algebra.IsAlgebraic.isAlgebraic (R := A) θ
    exact ⟨_, P, h1, h2, rfl⟩
  obtain ⟨P, hP0, hPθ, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ Q : A[X], Q ≠ 0 → aeval θ Q = 0 → P.natDegree ≤ Q.natDegree := by
    intro Q h1 h2
    rw [hPd]
    exact Nat.find_min' hex ⟨Q, h1, h2, rfl⟩
  have hpos : 0 < P.natDegree := by
    by_contra h
    have h0 : P.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hPθ
    have := hinj (hPθ.trans (map_zero _).symm)
    apply hP0
    rw [eq_C_of_natDegree_eq_zero h0, this, C_0]
  have hD : aeval θ (derivative P) ≠ 0 := by
    intro h
    have h1 : derivative P ≠ 0 := fun h' => by
      have := derivative_eq_zero.mp h'
      omega
    have := hmin _ h1 h
    have := natDegree_derivative_lt (p := P) (by omega)
    omega
  obtain ⟨q, hq0, hq⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A)
    (aeval θ (derivative P))).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hD)
  obtain ⟨p, hp⟩ := X_dvd_sub_C (p := q)
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  refine ⟨P, P.leadingCoeff * q.coeff 0, mul_ne_zero hc hq0, fun φ hφ => ?_⟩
  rw [map_mul] at hφ
  have hφc := left_ne_zero_of_mul hφ
  have hφd := right_ne_zero_of_mul hφ
  refine ⟨?_, fun t ht => ?_⟩
  · have : (P.map φ).degree ≠ 0 := by
      rw [degree_map_eq_of_leadingCoeff_ne_zero φ hφc]
      exact (natDegree_pos_iff_degree_pos.mp hpos).ne'
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ this
    exact ⟨t, by rwa [IsRoot, eval_map] at ht⟩
  · have key : ∀ k, ∀ g : A[X], g.natDegree = k → aeval θ g = 0 → eval₂ φ t g = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro g hgk hg
        by_cases hg0 : g = 0
        · simp [hg0]
        have hle := hmin g hg0 hg
        have hlt := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hle (by omega)
        have := ih _ (hgk ▸ hlt) _ rfl (by simp [cancelLeads, hg, hPθ])
        simp only [cancelLeads, eval₂_sub, eval₂_mul, ht, eval₂_C, mul_zero, sub_zero,
          Nat.sub_eq_zero_of_le hle, eval₂_X_pow] at this
        rcases mul_eq_zero.mp this with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h hφc
          · simp at h
        · exact h
    refine ⟨fun h => hφd ?_, fun g hg => key _ g rfl hg⟩
    have hH : aeval θ (derivative P * p.comp (derivative P) + C (q.coeff 0)) = 0 := by
      have h2 := congrArg (aeval (aeval θ (derivative P))) hp
      rw [map_sub, hq, map_mul, aeval_X, aeval_C] at h2
      rw [map_add, map_mul, aeval_comp, aeval_C, ← h2]
      ring
    have := key _ _ rfl hH
    simpa [eval₂_add, eval₂_mul, h] using this

lemma poly_zero {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V) (hne : V.Nonempty)
    (p : MvPolynomial (Fin n) ℂ) (h : ∀ x ∈ V, MvPolynomial.eval x p = 0) : p = 0 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hV a ha
  apply MvPolynomial.funext_set (fun i => Metric.ball (a i) ε)
  · intro i
    exact infinite_of_mem_nhds (a i) (Metric.ball_mem_nhds _ hε)
  · intro x hx
    rw [map_zero]
    apply h x (hb _)
    rw [ball_pi _ hε]
    exact hx

lemma nonvanish {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V) (hne : V.Nonempty)
    {B : Type*} [CommRing B] [IsDomain B] [Algebra (MvPolynomial (Fin n) ℂ) B]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) ℂ) B]
    (ψ : (Fin n → ℂ) → (B →+* ℂ))
    (hψ : ∀ x ∈ V, ∀ r, ψ x (algebraMap _ B r) = MvPolynomial.eval x r) (b : B) (hb : b ≠ 0) :
    ∃ x ∈ V, ψ x b ≠ 0 := by
  by_contra! h
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin n) ℂ)
    b).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hb)
  refine hr (poly_zero hV hne r fun x hx => ?_)
  rw [← hψ x hx, hc, map_mul, h x hx, zero_mul]

def Good {n : ℕ} (B : Type*) [CommRing B] [Algebra (MvPolynomial (Fin n) ℂ) B]
    (V : Set (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (B →+* ℂ)) : Prop :=
  (∀ x ∈ V, ∀ r, ψ x (algebraMap _ B r) = MvPolynomial.eval x r) ∧
    ∀ b, ContDiffOn ℂ 1 (fun x => ψ x b) V

def LGood {n : ℕ} (B : Type*) [CommRing B] [Algebra (MvPolynomial (Fin n) ℂ) B] : Prop :=
  ∀ W : Set (Fin n → ℂ), IsOpen W → W.Nonempty → ∃ V ⊆ W, IsOpen V ∧ V.Nonempty ∧
    ∃ ψ, Good B V ψ

lemma invert (M : ℂ →L[ℂ] ℂ) (h : M 1 ≠ 0) : M.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h), ?_⟩
  ext
  simp

lemma eval_smooth {A : Type*} [CommRing A] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (ψ : E → (A →+* ℂ)) (h : E → ℂ) (x : E)
    (hψ : ∀ a, ContDiffAt ℂ 1 (fun x => ψ x a) x) (hh : ContDiffAt ℂ 1 h x)
    (g : Polynomial A) : ContDiffAt ℂ 1 (fun x => Polynomial.eval₂ (ψ x) (h x) g) x := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact ContDiffAt.sum fun i _ => (hψ _).mul (hh.pow i)

open Polynomial in
lemma step {n : ℕ} {A B L : Type*} [CommRing A] [CommRing B] [IsDomain A] [CharZero A] [Field L]
    [Algebra (MvPolynomial (Fin n) ℂ) A] [Algebra (MvPolynomial (Fin n) ℂ) B]
    [Algebra (MvPolynomial (Fin n) ℂ) L] [Algebra A L] [Algebra B L]
    [IsScalarTower (MvPolynomial (Fin n) ℂ) A L] [IsScalarTower (MvPolynomial (Fin n) ℂ) B L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) ℂ) A] [Algebra.IsAlgebraic A L]
    (hinj : Function.Injective (algebraMap A L)) (θ : L)
    (hB : ∀ b : B, ∃ g : A[X], aeval θ g = algebraMap B L b)
    (hA : LGood (n := n) A) : LGood (n := n) B := by
  intro W hW hWne
  obtain ⟨V, hVW, hV, hVne, ψ, hψ, hψs⟩ := hA W hW hWne
  obtain ⟨P, e, he, H⟩ := alg hinj θ
  obtain ⟨x₀, hx₀, hex₀⟩ := nonvanish hV hVne ψ hψ e he
  obtain ⟨⟨t₀, ht₀⟩, H0⟩ := H _ hex₀
  have hD := (H0 t₀ ht₀).1
  have hψa : ∀ x ∈ V, ∀ a, ContDiffAt ℂ 1 (fun x => ψ x a) x := fun x hx a =>
    (hψs a).contDiffAt (hV.mem_nhds hx)
  let F : (Fin n → ℂ) × ℂ → ℂ := fun z => eval₂ (ψ z.1) z.2 P
  have hF : ContDiffAt ℂ 1 F (x₀, t₀) :=
    eval_smooth (fun z : (Fin n → ℂ) × ℂ => ψ z.1) (fun z => z.2) (x₀, t₀)
      (fun a => (hψa x₀ hx₀ a).comp (x₀, t₀) contDiffAt_fst) contDiffAt_snd P
  have hinv : (fderiv ℂ F (x₀, t₀) ∘L .inr ℂ (Fin n → ℂ) ℂ).IsInvertible := by
    apply invert
    have h1 : HasDerivAt (fun t : ℂ => F (x₀, t)) (fderiv ℂ F (x₀, t₀) (0, 1)) t₀ :=
      (hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀))
    have h2 : HasDerivAt (fun t : ℂ => F (x₀, t)) (eval₂ (ψ x₀) t₀ (derivative P)) t₀ := by
      have := (P.map (ψ x₀)).hasDerivAt t₀
      simpa only [derivative_map, eval_map] using this
    have h3 := h1.unique h2
    simpa [h3] using hD
  let h := hF.implicitFunction one_ne_zero hinv
  have e1 : ∀ᶠ x in nhds x₀, F (x, h x) = 0 := by
    have := hF.eventually_apply_implicitFunction one_ne_zero hinv
    filter_upwards [this] with x hx
    exact hx.trans ht₀
  have e2 : ∀ᶠ x in nhds x₀, ContDiffAt ℂ 1 h x :=
    (hF.contDiffAt_implicitFunction one_ne_zero hinv).eventually (by simp)
  have e3 : ∀ᶠ x in nhds x₀, ψ x e ≠ 0 :=
    (hψa x₀ hx₀ e).continuousAt.eventually_ne hex₀
  obtain ⟨V', hV', hV'o, hx₀'⟩ := eventually_nhds_iff.mp
    (((hV.eventually_mem hx₀).and e1).and (e2.and e3))
  have hχ : ∀ x ∈ V', ∃ χ : B →+* ℂ, ∀ (b : B) (g : A[X]), aeval θ g = algebraMap B L b →
      χ b = eval₂ (ψ x) (h x) g := by
    intro x hx
    obtain ⟨⟨-, h1⟩, -, h3⟩ := hV' x hx
    have K := ((H _ h3).2 _ h1).2
    choose G hG using hB
    have K' : ∀ g g' : A[X], aeval θ g = aeval θ g' → eval₂ (ψ x) (h x) g = eval₂ (ψ x) (h x) g' := by
      intro g g' hgg
      have := K (g - g') (by rw [map_sub, hgg, sub_self])
      rwa [eval₂_sub, sub_eq_zero] at this
    refine ⟨{ toFun := fun b => eval₂ (ψ x) (h x) (G b)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
    · rw [K' _ 1 (by rw [hG]; simp)]; simp
    · intro a b
      rw [K' _ (G a * G b) (by rw [map_mul]; simp only [hG]; simp), eval₂_mul]
    · rw [K' _ 0 (by rw [hG]; simp)]; simp
    · intro a b
      rw [K' _ (G a + G b) (by rw [map_add]; simp only [hG]; simp), eval₂_add]
    · intro b g hg
      exact K' _ _ (by rw [hG, hg])
  have : Nonempty (B →+* ℂ) := ⟨(hχ x₀ hx₀').choose⟩
  choose! χ hχ using hχ
  refine ⟨V', fun x hx => hVW (hV' x hx).1.1, hV'o, ⟨x₀, hx₀'⟩, χ, ?_, ?_⟩
  · intro x hx r
    rw [hχ x hx _ (C (algebraMap _ A r)) (by
      rw [aeval_C, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]), eval₂_C]
    exact hψ x (hV' x hx).1.1 r
  · intro b
    obtain ⟨g, hg⟩ := hB b
    have : ContDiffOn ℂ 1 (fun x => eval₂ (ψ x) (h x) g) V' := fun x hx =>
      (eval_smooth ψ h x (hψa x (hV' x hx).1.1) (hV' x hx).2.1 g).contDiffWithinAt
    exact this.congr fun x hx => hχ x hx b g hg

lemma glue {n : ℕ} {B : Type*} [CommRing B] [Algebra (MvPolynomial (Fin n) ℂ) B]
    (hB : LGood (n := n) B) : ∃ U : Set (Fin n → ℂ), IsOpen U ∧ Dense U ∧
      ∃ ψ : (Fin n → ℂ) → (B →+* ℂ),
        (∀ x ∈ U, ∀ r, ψ x (algebraMap _ B r) = MvPolynomial.eval x r) ∧
        ∀ b, DifferentiableOn ℂ (fun x => ψ x b) U := by
  let G : Set (Set (Set (Fin n → ℂ))) :=
    {S | (∀ V ∈ S, IsOpen V ∧ ∃ ψ, Good B V ψ) ∧ S.PairwiseDisjoint id}
  obtain ⟨S, hS⟩ : ∃ S, Maximal (· ∈ G) S := by
    apply zorn_subset
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro V ⟨s, hs, hV⟩
      exact (hc hs).1 V hV
    · rw [Set.pairwiseDisjoint_sUnion hch.directedOn]
      exact fun s hs => (hc hs).2
  obtain ⟨hS1, hS2⟩ := hS.prop
  obtain ⟨-, -, -, -, ψ₀, -⟩ := hB Set.univ isOpen_univ Set.univ_nonempty
  have : Nonempty ((Fin n → ℂ) → (B →+* ℂ)) := ⟨ψ₀⟩
  choose! hSo Ψ hΨ using hS1
  have hcov : ∀ x ∈ ⋃₀ S, ∃ V ∈ S, x ∈ V := fun x hx => hx
  choose! 𝒱 h𝒱 hx𝒱 using hcov
  refine ⟨⋃₀ S, isOpen_sUnion hSo, ?_, fun x => Ψ (𝒱 x) x, ?_, ?_⟩
  · by_contra hd
    have hne : (closure (⋃₀ S))ᶜ.Nonempty := by
      rw [Set.nonempty_compl]
      exact fun h => hd (dense_iff_closure_eq.mpr h)
    obtain ⟨V, hVs, hVo, ⟨x, hx⟩, ψ, hψ⟩ := hB _ isClosed_closure.isOpen_compl hne
    have hdis : ∀ T ∈ S, Disjoint V T := fun T hT => Set.disjoint_left.mpr fun y hy hyT =>
      hVs hy (subset_closure ⟨T, hT, hyT⟩)
    have hmem : insert V S ∈ G := by
      refine ⟨?_, ?_⟩
      · rintro T (rfl | hT)
        · exact ⟨hVo, ψ, hψ⟩
        · exact ⟨hSo T hT, _, hΨ T hT⟩
      · exact hS2.insert fun T hT _ => hdis T hT
    have : V ∈ S := hS.le_of_ge hmem (Set.subset_insert _ _) (Set.mem_insert _ _)
    exact hVs hx (subset_closure ⟨V, this, hx⟩)
  · intro x hx r
    exact (hΨ _ (h𝒱 x hx)).1 x (hx𝒱 x hx) r
  · intro b x hx
    have h1 : DifferentiableAt ℂ (fun y => Ψ (𝒱 x) y b) x :=
      (((hΨ _ (h𝒱 x hx)).2 b).contDiffAt
        ((hSo _ (h𝒱 x hx)).mem_nhds (hx𝒱 x hx))).differentiableAt one_ne_zero
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(hSo _ (h𝒱 x hx)).mem_nhds (hx𝒱 x hx)] with y hy
    have hyU : y ∈ ⋃₀ S := ⟨_, h𝒱 x hx, hy⟩
    have : 𝒱 y = 𝒱 x := hS2.elim_set (h𝒱 y hyU) (h𝒱 x hx) y (hx𝒱 y hyU) hy
    rw [this]

section
variable {n : ℕ} {L : Type*} [Field L] [Algebra (MvPolynomial (Fin n) ℂ) L]
  [Algebra.IsAlgebraic (MvPolynomial (Fin n) ℂ) L]

lemma subalg (B : Subalgebra (MvPolynomial (Fin n) ℂ) L) :
    Algebra.IsAlgebraic (MvPolynomial (Fin n) ℂ) B :=
  Algebra.IsAlgebraic.of_injective B.val Subtype.val_injective

lemma adj (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) L))
    (s : Set L) (hs : s.Finite) :
    LGood (n := n) (Algebra.adjoin (MvPolynomial (Fin n) ℂ) s) := by
  have : FaithfulSMul (MvPolynomial (Fin n) ℂ) L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : CharZero L := charZero_of_injective_algebraMap hinj
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro W hW hWne
    have hb : ∀ b : Algebra.adjoin (MvPolynomial (Fin n) ℂ) (∅ : Set L),
        ∃ r, algebraMap (MvPolynomial (Fin n) ℂ) L r = b := by
      rintro ⟨b, hb⟩
      rwa [Algebra.adjoin_empty, Algebra.mem_bot] at hb
    choose ρ hρ using hb
    have hρ' : ∀ (b : Algebra.adjoin (MvPolynomial (Fin n) ℂ) (∅ : Set L)) (r),  algebraMap (MvPolynomial (Fin n) ℂ) L r = b → ρ b = r := fun b r h =>
      hinj ((hρ b).trans h.symm)
    let ρ' : Algebra.adjoin (MvPolynomial (Fin n) ℂ) (∅ : Set L) →+* MvPolynomial (Fin n) ℂ :=
      { toFun := ρ
        map_one' := hρ' _ _ (by simp)
        map_zero' := hρ' _ _ (by simp)
        map_mul' := fun a b => hρ' _ _ (by simp [hρ])
        map_add' := fun a b => hρ' _ _ (by simp [hρ]) }
    refine ⟨W, subset_rfl, hW, hWne, fun x => (MvPolynomial.eval x).comp ρ', ?_, ?_⟩
    · intro x _ r
      exact congrArg (MvPolynomial.eval x) (hρ' _ r rfl)
    · intro b
      change ContDiffOn ℂ 1 (fun x => MvPolynomial.eval x (ρ b)) W
      generalize ρ b = p
      apply ContDiff.contDiffOn
      induction p using MvPolynomial.induction_on with
      | C a => simpa using contDiff_const
      | add p q hp hq => simpa using hp.add hq
      | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)
  | @insert θ s _ _ ih =>
    have : Algebra.IsAlgebraic (Algebra.adjoin (MvPolynomial (Fin n) ℂ) s) L :=
      Algebra.IsAlgebraic.extendScalars (R := MvPolynomial (Fin n) ℂ) (FaithfulSMul.algebraMap_injective _ _)
    have := subalg (Algebra.adjoin (MvPolynomial (Fin n) ℂ) s)
    refine step (L := L) Subtype.val_injective θ ?_ ih
    rintro ⟨b, hb⟩
    change ∃ g : Polynomial _, Polynomial.aeval θ g = b
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨Polynomial.X, by simp⟩
      · exact ⟨Polynomial.C ⟨x, Algebra.subset_adjoin hx⟩, by simp⟩
    | algebraMap r => exact ⟨Polynomial.C (algebraMap _ _ r), by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, hg⟩ := hx
      obtain ⟨g', hg'⟩ := hy
      exact ⟨g + g', by rw [map_add, hg, hg']⟩
    | mul x y _ _ hx hy =>
      obtain ⟨g, hg⟩ := hx
      obtain ⟨g', hg'⟩ := hy
      exact ⟨g * g', by rw [map_mul, hg, hg']⟩

end

end OMA.P_mo_496984_c2

open OMA.P_mo_496984_c2 OMA.S_mo_496984_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_496984_c2.main := by
  intro n m f
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (Alg n)) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) ℂ)
      (FractionRing (MvPolynomial (Fin n) ℂ)) (Alg n)]
    exact (algebraMap (FractionRing (MvPolynomial (Fin n) ℂ)) (Alg n)).injective.comp
      (IsFractionRing.injective _ _)
  have halg : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℂ) (Alg n) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing (MvPolynomial (Fin n) ℂ))).mpr
      inferInstance
  have : FaithfulSMul (MvPolynomial (Fin n) ℂ) (Alg n) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  obtain ⟨U, hU, hUd, ψ, hψ, hψd⟩ := glue (adj hinj (Set.range f) (Set.finite_range f))
  have hle : ∀ a ∈ Algebra.adjoin ℂ (Set.range (fun p : MvPolynomial (Fin n) ℂ =>
      algebraMap (MvPolynomial (Fin n) ℂ) (Alg n) p) ∪ Set.range f),
      a ∈ Algebra.adjoin (MvPolynomial (Fin n) ℂ) (Set.range f) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨p, rfl⟩ | hx
      · exact Subalgebra.algebraMap_mem _ p
      · exact Algebra.subset_adjoin hx
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (Alg n)]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine ⟨U, hU, hUd, ⟨⟨⟨⟨fun a => ⟨fun u => ψ u ⟨a, hle a a.2⟩, fun x => ψ x ⟨a, hle a a.2⟩,
    hψd _, fun _ => rfl⟩, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · ext u
    exact map_one (ψ u)
  · intro a b
    ext u
    exact map_mul (ψ u) ⟨a, hle a a.2⟩ ⟨b, hle b b.2⟩
  · ext u
    exact map_zero (ψ u)
  · intro a b
    ext u
    exact map_add (ψ u) ⟨a, hle a a.2⟩ ⟨b, hle b b.2⟩
  · intro r
    ext u
    refine Eq.trans ?_ ((hψ u u.2 (MvPolynomial.C r)).trans (MvPolynomial.eval_C r))
    refine congrArg (ψ u) (Subtype.ext ?_)
    exact IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (Alg n) r
  · rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have := subalg (Algebra.adjoin (MvPolynomial (Fin n) ℂ) (Set.range f))
    obtain ⟨x, hx, h⟩ := nonvanish hU hUd.nonempty ψ hψ ⟨a, hle a a.2⟩
      (fun h => hne (Subtype.ext (show (a : Alg n) = 0 from congrArg (Subalgebra.val _) h)))
    exact h (congrFun (congrArg Subtype.val ha) ⟨x, hx⟩)
  · intro p u
    exact hψ u u.2 p
