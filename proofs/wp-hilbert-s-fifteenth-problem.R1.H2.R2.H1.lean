import OMAReductions.R_wp_hilbert_s_fifteenth_problem_R1_H2_R2

-- Credit: @longvvy

namespace OMA.Hilbert15QE

open MvPolynomial Topology OMA.S_wp_hilbert_s_fifteenth_problem

noncomputable def pt {σ : Type} (x : σ → ℂ) : PrimeSpectrum (MvPolynomial σ ℂ) :=
  MvPolynomial.pointToPoint (k := ℂ) x

lemma mem_pt_iff {σ : Type} (x : σ → ℂ) (p : MvPolynomial σ ℂ) :
    p ∈ (pt x).asIdeal ↔ MvPolynomial.eval x p = 0 := by
  change p ∈ MvPolynomial.vanishingIdeal ℂ {x} ↔ _
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  rfl

lemma pt_mem_basic_iff {σ : Type} (x : σ → ℂ)
    (C : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial σ ℂ)) :
    pt x ∈ C.toSet ↔
      MvPolynomial.eval x C.f ≠ 0 ∧ ∀ i : Fin C.n, MvPolynomial.eval x (C.g i) = 0 := by
  simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
    PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.range_subset_iff, SetLike.mem_coe,
    mem_pt_iff, and_comm]

def AlgDef {σ : Type} (P : (σ → ℂ) → Prop) : Prop :=
  ∃ s : Set (PrimeSpectrum (MvPolynomial σ ℂ)), IsConstructible s ∧
    ∀ x : σ → ℂ, P x ↔ pt x ∈ s

lemma AlgDef.congr {σ : Type} {P Q : (σ → ℂ) → Prop} (h : ∀ x, P x ↔ Q x) (hP : AlgDef P) :
    AlgDef Q := by
  obtain ⟨s, hs, hiff⟩ := hP
  exact ⟨s, hs, fun x => (h x).symm.trans (hiff x)⟩

lemma AlgDef.const {σ : Type} (p : Prop) : AlgDef (fun _ : σ → ℂ => p) := by
  by_cases hp : p
  · exact ⟨Set.univ, .univ, fun _ => by simp [hp]⟩
  · exact ⟨∅, .empty, fun _ => by simp [hp]⟩

lemma AlgDef.not {σ : Type} {P : (σ → ℂ) → Prop} (hP : AlgDef P) :
    AlgDef (fun x => ¬ P x) := by
  obtain ⟨s, hs, hiff⟩ := hP
  exact ⟨sᶜ, hs.compl, fun x => (hiff x).not⟩

lemma AlgDef.and {σ : Type} {P Q : (σ → ℂ) → Prop} (hP : AlgDef P) (hQ : AlgDef Q) :
    AlgDef (fun x => P x ∧ Q x) := by
  obtain ⟨s, hs, hPs⟩ := hP
  obtain ⟨t, ht, hQt⟩ := hQ
  exact ⟨s ∩ t, hs.inter ht, fun x => (hPs x).and (hQt x)⟩

lemma AlgDef.or {σ : Type} {P Q : (σ → ℂ) → Prop} (hP : AlgDef P) (hQ : AlgDef Q) :
    AlgDef (fun x => P x ∨ Q x) := by
  obtain ⟨s, hs, hPs⟩ := hP
  obtain ⟨t, ht, hQt⟩ := hQ
  exact ⟨s ∪ t, hs.union ht, fun x => (hPs x).or (hQt x)⟩

lemma AlgDef.imp {σ : Type} {P Q : (σ → ℂ) → Prop} (hP : AlgDef P) (hQ : AlgDef Q) :
    AlgDef (fun x => P x → Q x) :=
  (hP.not.or hQ).congr fun _ => imp_iff_not_or.symm

lemma AlgDef.forall_fin {σ ι : Type} [Finite ι] {P : ι → (σ → ℂ) → Prop}
    (h : ∀ i, AlgDef (P i)) : AlgDef (fun x => ∀ i, P i x) := by
  choose s hs hiff using h
  refine ⟨⋂ i, s i, IsConstructible.iInter hs, fun x => ?_⟩
  simp [hiff]

lemma AlgDef.exists_fin {σ ι : Type} [Finite ι] {P : ι → (σ → ℂ) → Prop}
    (h : ∀ i, AlgDef (P i)) : AlgDef (fun x => ∃ i, P i x) := by
  choose s hs hiff using h
  refine ⟨⋃ i, s i, IsConstructible.iUnion hs, fun x => ?_⟩
  simp [hiff]

lemma AlgDef.poly_eq_zero {σ : Type} (p : MvPolynomial σ ℂ) :
    AlgDef (fun x => MvPolynomial.eval x p = 0) := by
  let C : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial σ ℂ) := ⟨1, 1, fun _ => p⟩
  let S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ ℂ) := {C}
  refine ⟨S.toSet, S.isConstructible_toSet, fun x => ?_⟩
  simp [S, C, PrimeSpectrum.ConstructibleSetData.toSet, pt_mem_basic_iff]

lemma AlgDef.poly_eq {σ : Type} (p q : MvPolynomial σ ℂ) :
    AlgDef (fun x => MvPolynomial.eval x p = MvPolynomial.eval x q) :=
  (AlgDef.poly_eq_zero (p - q)).congr fun x => by rw [map_sub, sub_eq_zero]

lemma AlgDef.comp_poly {σ τ : Type} (φ : τ → MvPolynomial σ ℂ) {P : (τ → ℂ) → Prop}
    (hP : AlgDef P) : AlgDef (fun x : σ → ℂ => P (fun t => MvPolynomial.eval x (φ t))) := by
  obtain ⟨s, hs, hiff⟩ := hP
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  let Φ : MvPolynomial τ ℂ →+* MvPolynomial σ ℂ := MvPolynomial.eval₂Hom MvPolynomial.C φ
  have hΦ : ∀ (x : σ → ℂ) (q : MvPolynomial τ ℂ),
      MvPolynomial.eval x (Φ q) = MvPolynomial.eval (fun t => MvPolynomial.eval x (φ t)) q := by
    intro x q
    have hhom : (MvPolynomial.eval x).comp Φ =
        MvPolynomial.eval (fun t => MvPolynomial.eval x (φ t)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [Φ]
      · intro t; simp [Φ]
    exact DFunLike.congr_fun hhom q
  have hcomap : ∀ x : σ → ℂ,
      PrimeSpectrum.comap Φ (pt x) = pt (fun t => MvPolynomial.eval x (φ t)) := by
    intro x
    ext q
    change Φ q ∈ (pt x).asIdeal ↔ q ∈ (pt _).asIdeal
    rw [mem_pt_iff, mem_pt_iff, hΦ]
  refine ⟨(S.map Φ).toSet, (S.map Φ).isConstructible_toSet, fun x => ?_⟩
  dsimp only
  rw [hiff, PrimeSpectrum.ConstructibleSetData.toSet_map, Set.mem_preimage, hcomap]

lemma AlgDef.comp_map {σ τ : Type} (f : τ → σ) {P : (τ → ℂ) → Prop} (hP : AlgDef P) :
    AlgDef (fun x : σ → ℂ => P (x ∘ f)) := by
  refine (AlgDef.comp_poly (fun t => MvPolynomial.X (f t)) hP).congr fun x => ?_
  have : (fun t => MvPolynomial.eval x (MvPolynomial.X (f t))) = x ∘ f := by
    funext t; simp
  rw [this]

def snocPt {σ : Type} (x : σ → ℂ) (t : ℂ) : Option σ → ℂ
  | none => t
  | some a => x a

lemma exists_eval_of_prime_poly {Q : Ideal (Polynomial ℂ)} [hQp : Q.IsPrime]
    {f : Polynomial ℂ} (hf : f ∉ Q) {m : ℕ} {g : Fin m → Polynomial ℂ} (hg : ∀ i, g i ∈ Q) :
    ∃ t : ℂ, f.eval t ≠ 0 ∧ ∀ i, (g i).eval t = 0 := by
  classical
  by_cases hQ0 : Q = ⊥
  · subst hQ0
    have hf0 : f ≠ 0 := by simpa using hf
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset f.roots.toFinset
    refine ⟨t, ?_, fun i => ?_⟩
    · intro hft
      exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr hft))
    · have hgi : g i = 0 := by simpa using hg i
      simp [hgi]
  · obtain ⟨q, hqQ⟩ := (IsPrincipalIdealRing.principal Q).principal
    have hq0 : q ≠ 0 := by
      rintro rfl
      apply hQ0
      rw [hqQ, Ideal.span_singleton_eq_bot]
    have hqdeg : q.degree ≠ 0 := by
      intro hd
      have hu : IsUnit q := Polynomial.isUnit_iff_degree_eq_zero.mpr hd
      apply hQp.ne_top
      rw [hqQ, Ideal.span_singleton_eq_top]
      exact hu
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root q hqdeg
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr ht
    have hr0 : r ≠ 0 := by
      rintro rfl; simp at hr; exact hq0 hr
    have hlinQ : Polynomial.X - Polynomial.C t ∈ Q := by
      have hprod : (Polynomial.X - Polynomial.C t) * r ∈ Q := by
        rw [← hr, hqQ]; exact Ideal.subset_span (Set.mem_singleton q)
      rcases hQp.mem_or_mem hprod with h1 | h2
      · exact h1
      · exfalso
        rw [hqQ, Ideal.mem_span_singleton] at h2
        rcases h2 with ⟨u, hu⟩
        have heq : r * 1 = r * ((Polynomial.X - Polynomial.C t) * u) := by
          calc r * 1 = r := mul_one r
            _ = ((Polynomial.X - Polynomial.C t) * r) * u := by rw [← hr]; exact hu
            _ = r * ((Polynomial.X - Polynomial.C t) * u) := by ring
        have hunit := mul_left_cancel₀ hr0 heq
        have hev := congrArg (Polynomial.eval t) hunit
        simp at hev
    have mem_iff_eval : ∀ h : Polynomial ℂ, h.eval t = 0 ↔ h ∈ Q := by
      intro h
      have hdiv : Polynomial.X - Polynomial.C t ∣ h - Polynomial.C (h.eval t) := by
        rw [Polynomial.dvd_iff_isRoot]
        simp [Polynomial.IsRoot]
      rcases hdiv with ⟨w, hw⟩
      have hdiff : h - Polynomial.C (h.eval t) ∈ Q := by
        rw [hw]; exact Q.mul_mem_right w hlinQ
      constructor
      · intro h0
        simpa [h0] using hdiff
      · intro hhQ
        by_contra hne
        have hcQ : Polynomial.C (h.eval t) ∈ Q := by
          have := Q.sub_mem hhQ hdiff
          simpa using this
        apply hQp.ne_top
        rw [Ideal.eq_top_iff_one]
        have := Q.mul_mem_right (Polynomial.C (h.eval t)⁻¹) hcQ
        simpa [← Polynomial.C_mul, mul_inv_cancel₀ hne] using this
    exact ⟨t, fun h0 => hf ((mem_iff_eval f).mp h0), fun i => (mem_iff_eval (g i)).mpr (hg i)⟩

lemma AlgDef.exists_one {σ : Type} {P : (Option σ → ℂ) → Prop} (hP : AlgDef P) :
    AlgDef (fun x : σ → ℂ => ∃ t : ℂ, P (snocPt x t)) := by
  obtain ⟨s, hs, hiff⟩ := hP
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  let e : MvPolynomial (Option σ) ℂ →+* Polynomial (MvPolynomial σ ℂ) :=
    (MvPolynomial.optionEquivLeft ℂ σ).toRingHom
  let einv : Polynomial (MvPolynomial σ ℂ) →+* MvPolynomial (Option σ) ℂ :=
    (MvPolynomial.optionEquivLeft ℂ σ).symm.toRingHom
  have he_eval : ∀ (x : σ → ℂ) (t : ℂ) (p : MvPolynomial (Option σ) ℂ),
      Polynomial.eval t (Polynomial.map (MvPolynomial.eval x) (e p)) =
        MvPolynomial.eval (snocPt x t) p := by
    intro x t p
    have hhom : (((Polynomial.evalRingHom t).comp
        (Polynomial.mapRingHom (MvPolynomial.eval x))).comp e) =
        MvPolynomial.eval (snocPt x t) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [e]
      · intro a; cases a <;> simp [e, snocPt]
    exact DFunLike.congr_fun hhom p
  let S₁ := S.map e
  refine ⟨PrimeSpectrum.comap Polynomial.C '' S₁.toSet,
    PrimeSpectrum.isConstructible_comap_C S₁.isConstructible_toSet, fun x => ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    have hmem : pt (snocPt x t) ∈ S.toSet := (hiff _).mp ht
    let Q : PrimeSpectrum (Polynomial (MvPolynomial σ ℂ)) :=
      PrimeSpectrum.comap einv (pt (snocPt x t))
    refine ⟨Q, ?_, ?_⟩
    · rw [PrimeSpectrum.ConstructibleSetData.toSet_map, Set.mem_preimage]
      convert hmem using 1
      ext p
      change einv (e p) ∈ (pt (snocPt x t)).asIdeal ↔ p ∈ (pt (snocPt x t)).asIdeal
      have : einv (e p) = p := (MvPolynomial.optionEquivLeft ℂ σ).symm_apply_apply p
      rw [this]
    · ext r
      change einv (Polynomial.C r) ∈ (pt (snocPt x t)).asIdeal ↔ r ∈ (pt x).asIdeal
      rw [mem_pt_iff, mem_pt_iff, ← he_eval x t (einv (Polynomial.C r))]
      have : e (einv (Polynomial.C r)) = Polynomial.C r :=
        (MvPolynomial.optionEquivLeft ℂ σ).apply_symm_apply _
      rw [this]
      simp
  · rintro ⟨Q, hQS₁, hQC⟩
    rw [PrimeSpectrum.ConstructibleSetData.toSet_map, Set.mem_preimage,
      PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion₂] at hQS₁
    rcases hQS₁ with ⟨C, hCS, hCQ⟩
    simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
      PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.range_subset_iff] at hCQ
    rcases hCQ with ⟨hgQ, hfQ⟩
    let μ : Polynomial (MvPolynomial σ ℂ) →+* Polynomial ℂ :=
      Polynomial.mapRingHom (MvPolynomial.eval x)
    have hμ_surj : Function.Surjective μ := by
      intro q
      refine ⟨q.map MvPolynomial.C, ?_⟩
      change Polynomial.map (MvPolynomial.eval x) (q.map MvPolynomial.C) = q
      rw [Polynomial.map_map]
      have : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ := by ext z; simp
      rw [this, Polynomial.map_id]
    have hker : RingHom.ker μ ≤ Q.asIdeal := by
      intro q hq
      change Polynomial.map (MvPolynomial.eval x) q = 0 at hq
      rw [q.as_sum_support_C_mul_X_pow]
      refine Ideal.sum_mem Q.asIdeal fun d _ => Q.asIdeal.mul_mem_right _ ?_
      have hd : MvPolynomial.eval x (q.coeff d) = 0 := by
        have := congrArg (fun p => p.coeff d) hq
        simpa using this
      have hpt : q.coeff d ∈ (pt x).asIdeal := (mem_pt_iff x _).mpr hd
      rw [← hQC] at hpt
      exact hpt
    have : (Ideal.map μ Q.asIdeal).IsPrime :=
      Ideal.map_isPrime_of_surjective hμ_surj hker
    have hcomap_μ : Ideal.comap μ (Ideal.map μ Q.asIdeal) = Q.asIdeal := by
      rw [Ideal.comap_map_of_surjective μ hμ_surj]
      exact sup_eq_left.mpr hker
    have hf' : μ (e C.f) ∉ Ideal.map μ Q.asIdeal := by
      intro hmem
      have : e C.f ∈ Ideal.comap μ (Ideal.map μ Q.asIdeal) := hmem
      rw [hcomap_μ] at this
      exact hfQ this
    have hg' : ∀ i : Fin C.n, μ (e (C.g i)) ∈ Ideal.map μ Q.asIdeal :=
      fun i => Ideal.mem_map_of_mem μ (hgQ i)
    obtain ⟨t, hft, hgt⟩ := exists_eval_of_prime_poly hf' hg'
    refine ⟨t, (hiff _).mpr ?_⟩
    rw [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion₂]
    refine ⟨C, hCS, ?_⟩
    rw [pt_mem_basic_iff]
    refine ⟨?_, fun i => ?_⟩
    · rwa [← he_eval]
    · rw [← he_eval]; exact hgt i

lemma AlgDef.exists_fin_fun : ∀ (d : ℕ) {σ : Type} {P : ((σ ⊕ Fin d) → ℂ) → Prop},
    AlgDef P → AlgDef (fun x : σ → ℂ => ∃ y : Fin d → ℂ, P (Sum.elim x y))
  | 0, σ, P, hP => by
    let φ : σ ⊕ Fin 0 → σ := fun | .inl a => a | .inr b => Fin.elim0 b
    refine (hP.comp_map φ).congr fun x => ⟨fun h => ⟨Fin.elim0, ?_⟩, fun ⟨_, hy⟩ => ?_⟩
    · convert h using 1
      funext s
      cases s with
      | inl a => rfl
      | inr b => exact Fin.elim0 b
    · convert hy using 1
      funext s
      cases s with
      | inl a => rfl
      | inr b => exact Fin.elim0 b
  | d + 1, σ, P, hP => by
    let e : Fin (d + 1) ≃ Option (Fin d) := finSuccEquiv d
    let φ : σ ⊕ Fin (d + 1) → Option (σ ⊕ Fin d) := fun
      | .inl a => some (.inl a)
      | .inr i => match e i with
        | none => none
        | some j => some (.inr j)
    have h1 := AlgDef.exists_fin_fun d (hP.comp_map φ).exists_one
    refine h1.congr fun x => ?_
    constructor
    · rintro ⟨y, t, hyt⟩
      refine ⟨fun i => snocPt y t (e i), ?_⟩
      convert hyt using 1
      funext s
      rcases s with a | i
      · rfl
      · simp only [Sum.elim_inr, Function.comp_apply, φ]
        cases e i <;> rfl
    · rintro ⟨y, hy⟩
      refine ⟨fun j => y (e.symm (some j)), y (e.symm none), ?_⟩
      convert hy using 1
      funext s
      rcases s with a | i
      · rfl
      · simp only [Function.comp_apply, Sum.elim_inr, φ]
        cases hei : e i with
        | none =>
          simp only [snocPt]
          exact congrArg y (e.symm_apply_eq.mpr hei.symm)
        | some j =>
          simp only [snocPt, Sum.elim_inr]
          exact congrArg y (e.symm_apply_eq.mpr hei.symm)

lemma AlgDef.exists_fun (α : Type) [Fintype α] {σ : Type} {P : ((σ ⊕ α) → ℂ) → Prop}
    (hP : AlgDef P) : AlgDef (fun x : σ → ℂ => ∃ y : α → ℂ, P (Sum.elim x y)) := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have h0 : AlgDef (fun z : (σ ⊕ Fin (Fintype.card α)) → ℂ => P (z ∘ Sum.map id e)) :=
    hP.comp_map (Sum.map id e)
  have h1 := AlgDef.exists_fin_fun (Fintype.card α) h0
  refine h1.congr fun x => ⟨fun ⟨y, hy⟩ => ⟨y ∘ e, ?_⟩, fun ⟨y, hy⟩ => ⟨y ∘ e.symm, ?_⟩⟩
  · convert hy using 1; funext s; cases s <;> simp
  · convert hy using 1; funext s; cases s <;> simp

lemma AlgDef.exists_fun' (α : Type) [Fintype α] {σ : Type}
    {Q : (σ → ℂ) → (α → ℂ) → Prop}
    (hQ : AlgDef (fun z : (σ ⊕ α) → ℂ => Q (z ∘ Sum.inl) (z ∘ Sum.inr))) :
    AlgDef (fun x : σ → ℂ => ∃ y : α → ℂ, Q x y) := by
  refine (hQ.exists_fun α).congr fun x => exists_congr fun y => ?_
  have h1 : Sum.elim x y ∘ Sum.inl = x := by funext s; rfl
  have h2 : Sum.elim x y ∘ Sum.inr = y := by funext s; rfl
  rw [h1, h2]

lemma AlgDef.forall_fun' (α : Type) [Fintype α] {σ : Type}
    {Q : (σ → ℂ) → (α → ℂ) → Prop}
    (hQ : AlgDef (fun z : (σ ⊕ α) → ℂ => Q (z ∘ Sum.inl) (z ∘ Sum.inr))) :
    AlgDef (fun x : σ → ℂ => ∀ y : α → ℂ, Q x y) := by
  have h1 := AlgDef.exists_fun' α (Q := fun x y => ¬ Q x y) hQ.not
  refine h1.not.congr fun x => ?_
  simp only [not_exists, not_not]

lemma AlgDef.to_clauses {σ : Type} {P : (σ → ℂ) → Prop} (hP : AlgDef P) :
    ∃ (r : ℕ) (Q : Fin r → MvPolynomial σ ℂ) (E : Fin r → Set (MvPolynomial σ ℂ)),
      (∀ i, Q i ≠ 0) ∧
      ∀ x : σ → ℂ, P x ↔ ∃ i, MvPolynomial.eval x (Q i) ≠ 0 ∧
        ∀ p ∈ E i, MvPolynomial.eval x p = 0 := by
  classical
  obtain ⟨s, hs, hiff⟩ := hP
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  let S' := S.filter (fun C => C.f ≠ 0)
  let e : Fin S'.card ≃ {C // C ∈ S'} := S'.equivFin.symm
  refine ⟨S'.card, fun i => (e i).1.f, fun i => Set.range (e i).1.g, ?_, fun x => ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (e i).2).2
  · rw [hiff, PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion₂]
    constructor
    · rintro ⟨C, hCS, hC⟩
      rw [pt_mem_basic_iff] at hC
      have hf0 : C.f ≠ 0 := by
        intro h0; exact hC.1 (by simp [h0])
      have hCS' : C ∈ S' := Finset.mem_filter.mpr ⟨hCS, hf0⟩
      let i : Fin S'.card := e.symm ⟨C, hCS'⟩
      have hei : (e i).1 = C := congrArg Subtype.val (e.apply_symm_apply ⟨C, hCS'⟩)
      refine ⟨i, ?_, ?_⟩
      · dsimp only; rw [hei]; exact hC.1
      · dsimp only; rw [hei]
        rintro p ⟨j, rfl⟩
        exact hC.2 j
    · rintro ⟨i, hQi, hEi⟩
      refine ⟨(e i).1, (Finset.mem_filter.mp (e i).2).1, ?_⟩
      rw [pt_mem_basic_iff]
      exact ⟨hQi, fun j => hEi _ ⟨j, rfl⟩⟩

/-! ### Polynomial functions and first-order encoding of Schubert counts -/

def PolyFun {σ : Type} (f : (σ → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial σ ℂ, ∀ x : σ → ℂ, f x = MvPolynomial.eval x p

lemma PolyFun.coord {σ : Type} (a : σ) : PolyFun (fun x : σ → ℂ => x a) :=
  ⟨MvPolynomial.X a, fun _ => by simp⟩

lemma PolyFun.const {σ : Type} (c : ℂ) : PolyFun (fun _ : σ → ℂ => c) :=
  ⟨MvPolynomial.C c, fun _ => by simp⟩

lemma PolyFun.mul {σ : Type} {f g : (σ → ℂ) → ℂ} (hf : PolyFun f) (hg : PolyFun g) :
    PolyFun (fun x => f x * g x) := by
  rcases hf with ⟨p, hp⟩; rcases hg with ⟨q, hq⟩
  exact ⟨p * q, fun x => by simp [hp, hq]⟩

lemma PolyFun.sum {σ ι : Type} (s : Finset ι) {f : ι → (σ → ℂ) → ℂ}
    (hf : ∀ i, PolyFun (f i)) : PolyFun (fun x => ∑ i ∈ s, f i x) := by
  choose p hp using hf
  exact ⟨∑ i ∈ s, p i, fun x => by simp [hp]⟩

lemma PolyFun.comp_map {σ τ : Type} (u : τ → σ) {f : (τ → ℂ) → ℂ} (hf : PolyFun f) :
    PolyFun (fun x : σ → ℂ => f (x ∘ u)) := by
  rcases hf with ⟨p, hp⟩
  let Φ : MvPolynomial τ ℂ →+* MvPolynomial σ ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun t => MvPolynomial.X (u t))
  refine ⟨Φ p, fun x => ?_⟩
  dsimp only
  rw [hp]
  have hhom : MvPolynomial.eval (x ∘ u) = (MvPolynomial.eval x).comp Φ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [Φ]
    · intro t; simp [Φ]
  exact DFunLike.congr_fun hhom p

lemma AlgDef.eq_polyFun {σ : Type} {f g : (σ → ℂ) → ℂ} (hf : PolyFun f) (hg : PolyFun g) :
    AlgDef (fun x => f x = g x) := by
  rcases hf with ⟨p, hp⟩; rcases hg with ⟨q, hq⟩
  exact (AlgDef.poly_eq p q).congr fun x => by rw [hp, hq]

def LinIndepVec {p n : ℕ} (w : Fin p → Fin n → ℂ) : Prop :=
  ∀ c : Fin p → ℂ, (∀ r : Fin n, ∑ i : Fin p, c i * w i r = 0) → ∀ i : Fin p, c i = 0

def InSpanVec {k n : ℕ} (M : Fin k → Fin n → ℂ) (v : Fin n → ℂ) : Prop :=
  ∃ u : Fin k → ℂ, ∀ r : Fin n, v r = ∑ b : Fin k, u b * M b r

def SameSpanVec {k n : ℕ} (M₁ M₂ : Fin k → Fin n → ℂ) : Prop :=
  (∀ a : Fin k, InSpanVec M₂ (M₁ a)) ∧ (∀ a : Fin k, InSpanVec M₁ (M₂ a))

def InFlagVec {n : ℕ} (d : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Prop :=
  ∃ u : Fin n → ℂ, (∀ c : Fin n, ¬ (c : ℕ) < d → u c = 0) ∧
    ∀ r : Fin n, v r = ∑ c : Fin n, u c * g r c

def SchubertVec {n k : ℕ} (lam : Fin k → ℕ) (g : Matrix (Fin n) (Fin n) ℂ)
    (M : Fin k → Fin n → ℂ) : Prop :=
  ∀ i : Fin k, ∃ w : (Fin ((i : ℕ) + 1) × Fin n) → ℂ,
    LinIndepVec (fun a r => w (a, r)) ∧
    (∀ a : Fin ((i : ℕ) + 1), InSpanVec M (fun r => w (a, r))) ∧
    (∀ a : Fin ((i : ℕ) + 1), InFlagVec (n - k + ((i : ℕ) + 1) - lam i) g (fun r => w (a, r)))

def GoodMat {n k m : ℕ} (lam : Fin m → Fin k → ℕ) (g : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (M : Fin k → Fin n → ℂ) : Prop :=
  LinIndepVec M ∧ ∀ j : Fin m, SchubertVec (lam j) (g j) M

def HasCountVec {n k m : ℕ} (N : ℕ) (lam : Fin m → Fin k → ℕ)
    (g : Fin m → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ L : (Fin N × Fin k × Fin n) → ℂ,
    (∀ a : Fin N, GoodMat lam g (fun i r => L (a, i, r))) ∧
    (∀ a : Fin N, ∀ b : Fin N, a ≠ b →
      ¬ SameSpanVec (fun i r => L (a, i, r)) (fun i r => L (b, i, r))) ∧
    (∀ Mf : (Fin k × Fin n) → ℂ,
      GoodMat lam g (fun i r => Mf (i, r)) →
        ∃ a : Fin N, SameSpanVec (fun i r => Mf (i, r)) (fun i r => L (a, i, r)))

lemma AlgDef.linIndepVec {σ : Type} {p n : ℕ} {w : (σ → ℂ) → Fin p → Fin n → ℂ}
    (hw : ∀ i r, PolyFun (fun x => w x i r)) :
    AlgDef (fun x => LinIndepVec (w x)) := by
  refine AlgDef.forall_fun' (Fin p) ?_
  refine AlgDef.imp (AlgDef.forall_fin fun r => ?_) (AlgDef.forall_fin fun i => ?_)
  · exact AlgDef.eq_polyFun
      (PolyFun.sum Finset.univ fun i =>
        (PolyFun.coord (Sum.inr i)).mul ((hw i r).comp_map Sum.inl))
      (PolyFun.const 0)
  · exact AlgDef.eq_polyFun (PolyFun.coord (Sum.inr i)) (PolyFun.const 0)

lemma AlgDef.inSpanVec {σ : Type} {k n : ℕ} {M : (σ → ℂ) → Fin k → Fin n → ℂ}
    {v : (σ → ℂ) → Fin n → ℂ} (hM : ∀ b r, PolyFun (fun x => M x b r))
    (hv : ∀ r, PolyFun (fun x => v x r)) :
    AlgDef (fun x => InSpanVec (M x) (v x)) := by
  refine AlgDef.exists_fun' (Fin k) (AlgDef.forall_fin fun r => ?_)
  exact AlgDef.eq_polyFun ((hv r).comp_map Sum.inl)
    (PolyFun.sum Finset.univ fun b =>
      (PolyFun.coord (Sum.inr b)).mul ((hM b r).comp_map Sum.inl))

lemma AlgDef.sameSpanVec {σ : Type} {k n : ℕ} {M₁ M₂ : (σ → ℂ) → Fin k → Fin n → ℂ}
    (h1 : ∀ a r, PolyFun (fun x => M₁ x a r)) (h2 : ∀ a r, PolyFun (fun x => M₂ x a r)) :
    AlgDef (fun x => SameSpanVec (M₁ x) (M₂ x)) :=
  (AlgDef.forall_fin fun a => AlgDef.inSpanVec h2 (h1 a)).and
    (AlgDef.forall_fin fun a => AlgDef.inSpanVec h1 (h2 a))

lemma AlgDef.inFlagVec {σ : Type} {n : ℕ} (d : ℕ) {g : (σ → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {v : (σ → ℂ) → Fin n → ℂ} (hg : ∀ r c, PolyFun (fun x => g x r c))
    (hv : ∀ r, PolyFun (fun x => v x r)) :
    AlgDef (fun x => InFlagVec d (g x) (v x)) := by
  refine AlgDef.exists_fun' (Fin n) (AlgDef.and ?_ ?_)
  · exact AlgDef.forall_fin fun c => AlgDef.imp (AlgDef.const _)
      (AlgDef.eq_polyFun (PolyFun.coord (Sum.inr c)) (PolyFun.const 0))
  · exact AlgDef.forall_fin fun r => AlgDef.eq_polyFun ((hv r).comp_map Sum.inl)
      (PolyFun.sum Finset.univ fun c =>
        (PolyFun.coord (Sum.inr c)).mul ((hg r c).comp_map Sum.inl))

lemma AlgDef.schubertVec {σ : Type} {n k : ℕ} (lam : Fin k → ℕ)
    {g : (σ → ℂ) → Matrix (Fin n) (Fin n) ℂ} {M : (σ → ℂ) → Fin k → Fin n → ℂ}
    (hg : ∀ r c, PolyFun (fun x => g x r c)) (hM : ∀ b r, PolyFun (fun x => M x b r)) :
    AlgDef (fun x => SchubertVec lam (g x) (M x)) := by
  refine AlgDef.forall_fin fun i => AlgDef.exists_fun' (Fin ((i : ℕ) + 1) × Fin n) ?_
  have hw : ∀ a r,
      PolyFun (fun z : (σ ⊕ (Fin ((i : ℕ) + 1) × Fin n)) → ℂ => z (Sum.inr (a, r))) :=
    fun a r => PolyFun.coord (Sum.inr (a, r))
  refine (AlgDef.linIndepVec hw).and ((AlgDef.forall_fin fun a => ?_).and
    (AlgDef.forall_fin fun a => ?_))
  · exact AlgDef.inSpanVec (fun b r => (hM b r).comp_map Sum.inl) (fun r => hw a r)
  · exact AlgDef.inFlagVec _ (fun r c => (hg r c).comp_map Sum.inl) (fun r => hw a r)

lemma AlgDef.goodMat {σ : Type} {n k m : ℕ} (lam : Fin m → Fin k → ℕ)
    {g : (σ → ℂ) → Fin m → Matrix (Fin n) (Fin n) ℂ} {M : (σ → ℂ) → Fin k → Fin n → ℂ}
    (hg : ∀ j r c, PolyFun (fun x => g x j r c)) (hM : ∀ b r, PolyFun (fun x => M x b r)) :
    AlgDef (fun x => GoodMat lam (g x) (M x)) :=
  (AlgDef.linIndepVec hM).and
    (AlgDef.forall_fin fun j => AlgDef.schubertVec (lam j) (hg j) hM)

lemma AlgDef.hasCountVec {σ : Type} {n k m : ℕ} (N : ℕ) (lam : Fin m → Fin k → ℕ)
    {g : (σ → ℂ) → Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ j r c, PolyFun (fun x => g x j r c)) :
    AlgDef (fun x => HasCountVec N lam (g x)) := by
  refine AlgDef.exists_fun' (Fin N × Fin k × Fin n) ?_
  have hL : ∀ a i r,
      PolyFun (fun z : (σ ⊕ (Fin N × Fin k × Fin n)) → ℂ => z (Sum.inr (a, i, r))) :=
    fun a i r => PolyFun.coord (Sum.inr (a, i, r))
  have hg₁ : ∀ j r c, PolyFun (fun z : (σ ⊕ (Fin N × Fin k × Fin n)) → ℂ =>
      g (z ∘ Sum.inl) j r c) := fun j r c => (hg j r c).comp_map Sum.inl
  refine (AlgDef.forall_fin fun a => AlgDef.goodMat lam hg₁ (hL a)).and (AlgDef.and ?_ ?_)
  · exact AlgDef.forall_fin fun a => AlgDef.forall_fin fun b =>
      AlgDef.imp (AlgDef.const _) (AlgDef.sameSpanVec (hL a) (hL b)).not
  · refine AlgDef.forall_fun' (Fin k × Fin n) ?_
    have hMf : ∀ i r, PolyFun
        (fun w : ((σ ⊕ (Fin N × Fin k × Fin n)) ⊕ (Fin k × Fin n)) → ℂ => w (Sum.inr (i, r))) :=
      fun i r => PolyFun.coord (Sum.inr (i, r))
    have hg₂ : ∀ j r c, PolyFun
        (fun w : ((σ ⊕ (Fin N × Fin k × Fin n)) ⊕ (Fin k × Fin n)) → ℂ =>
          g ((w ∘ Sum.inl) ∘ Sum.inl) j r c) := fun j r c => (hg₁ j r c).comp_map Sum.inl
    have hL₂ : ∀ a i r, PolyFun
        (fun w : ((σ ⊕ (Fin N × Fin k × Fin n)) ⊕ (Fin k × Fin n)) → ℂ =>
          (w ∘ Sum.inl) (Sum.inr (a, i, r))) := fun a i r => (hL a i r).comp_map Sum.inl
    exact AlgDef.imp (AlgDef.goodMat lam hg₂ hMf)
      (AlgDef.exists_fin fun a => AlgDef.sameSpanVec hMf (hL₂ a))

/-! ### Equivalence between first-order encoding and Grassmannian Schubert count -/

lemma linIndepVec_iff {p n : ℕ} (w : Fin p → Fin n → ℂ) :
    LinIndepVec w ↔ LinearIndependent ℂ w := by
  rw [Fintype.linearIndependent_iff]
  unfold LinIndepVec
  refine forall_congr' fun c => imp_congr_left ?_
  rw [funext_iff]
  simp [Finset.sum_apply]

lemma inSpanVec_iff {k n : ℕ} (M : Fin k → Fin n → ℂ) (v : Fin n → ℂ) :
    InSpanVec M v ↔ v ∈ Submodule.span ℂ (Set.range M) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  unfold InSpanVec
  refine exists_congr fun u => ?_
  constructor
  · intro h; ext r; simp [Finset.sum_apply, h r]
  · intro h r; have := congrFun h r; simpa [Finset.sum_apply] using this.symm

lemma sameSpanVec_iff {k n : ℕ} (M₁ M₂ : Fin k → Fin n → ℂ) :
    SameSpanVec M₁ M₂ ↔ Submodule.span ℂ (Set.range M₁) = Submodule.span ℂ (Set.range M₂) := by
  simp only [SameSpanVec, inSpanVec_iff]
  rw [le_antisymm_iff, Submodule.span_le, Submodule.span_le,
    Set.range_subset_iff, Set.range_subset_iff]
  simp only [SetLike.mem_coe]

lemma inFlagVec_iff {n : ℕ} (d : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    InFlagVec d g v ↔ v ∈ flag g d := by
  classical
  constructor
  · rintro ⟨u, hu0, hv⟩
    have hveq : v = ∑ c : Fin n, u c • (fun r => g r c) := by
      ext r; simp [Finset.sum_apply, hv r]
    rw [hveq]
    refine Submodule.sum_mem (flag g d) fun c _ => ?_
    by_cases hc : (c : ℕ) < d
    · exact (flag g d).smul_mem (u c) (Submodule.subset_span ⟨c, hc, rfl⟩)
    · rw [hu0 c hc, zero_smul]; exact (flag g d).zero_mem
  · intro hv
    let W : Submodule ℂ (Fin n → ℂ) :=
      { carrier := {w | InFlagVec d g w}
        zero_mem' := ⟨0, fun _ _ => rfl, fun r => by simp⟩
        add_mem' := by
          rintro x y ⟨ux, hux, hx⟩ ⟨uy, huy, hy⟩
          refine ⟨ux + uy, fun c hc => by simp [hux c hc, huy c hc], fun r => ?_⟩
          simp [hx r, hy r, add_mul, Finset.sum_add_distrib]
        smul_mem' := by
          rintro a x ⟨ux, hux, hx⟩
          refine ⟨a • ux, fun c hc => by simp [hux c hc], fun r => ?_⟩
          simp [hx r, mul_assoc, Finset.mul_sum] }
    have hle : flag g d ≤ W := by
      unfold flag
      rw [Submodule.span_le]
      rintro w ⟨c₀, hc₀, rfl⟩
      refine ⟨fun c => if c = c₀ then 1 else 0, fun c hc => ?_, fun r => ?_⟩
      · have hne : c ≠ c₀ := fun h => hc (h ▸ hc₀)
        simp [hne]
      · simp
    exact hle hv

lemma finrank_ge_iff {n : ℕ} (p : ℕ) (W : Submodule ℂ (Fin n → ℂ)) :
    p ≤ Module.finrank ℂ W ↔
      ∃ w : (Fin p × Fin n) → ℂ, LinIndepVec (fun a r => w (a, r)) ∧
        ∀ a : Fin p, (fun r => w (a, r)) ∈ W := by
  constructor
  · intro hp
    let b := Module.finBasis ℂ W
    refine ⟨fun ar => (b (Fin.castLE hp ar.1)).1 ar.2, ?_, fun a => (b (Fin.castLE hp a)).2⟩
    rw [linIndepVec_iff, Fintype.linearIndependent_iff]
    intro c hc
    have hli : LinearIndependent ℂ (fun a : Fin p => b (Fin.castLE hp a)) :=
      b.linearIndependent.comp (Fin.castLE hp) (Fin.castLE_injective hp)
    rw [Fintype.linearIndependent_iff] at hli
    apply hli c
    apply Subtype.ext
    ext r
    have hcr := congrFun hc r
    simpa [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] using hcr
  · rintro ⟨w, hli, hw⟩
    rw [linIndepVec_iff] at hli
    let w' : Fin p → W := fun a => ⟨fun r => w (a, r), hw a⟩
    have hli' : LinearIndependent ℂ w' := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc
      apply hli c
      ext r
      have hcr := congrFun (congrArg Subtype.val hc) r
      simpa [w', AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] using hcr
    have hcard := hli'.fintype_card_le_finrank
    simpa using hcard

lemma goodMat_span_mem {n k m : ℕ} (lam : Fin m → Fin k → ℕ)
    (g : Fin m → Matrix (Fin n) (Fin n) ℂ) (M : Fin k → Fin n → ℂ) (hM : GoodMat lam g M) :
    let V := Submodule.span ℂ (Set.range M)
    Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V := by
  rcases hM with ⟨hli, hsch⟩
  rw [linIndepVec_iff] at hli
  refine ⟨by simpa using finrank_span_eq_card hli, fun j i => ?_⟩
  rw [finrank_ge_iff]
  rcases hsch j i with ⟨w, hwli, hwV, hwF⟩
  refine ⟨w, hwli, fun a => ⟨(inSpanVec_iff M _).mp (hwV a), (inFlagVec_iff _ _ _).mp (hwF a)⟩⟩

lemma exists_goodMat_of_mem {n k m : ℕ} (lam : Fin m → Fin k → ℕ)
    (g : Fin m → Matrix (Fin n) (Fin n) ℂ) (V : Submodule ℂ (Fin n → ℂ))
    (hV : Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V) :
    ∃ M : Fin k → Fin n → ℂ, GoodMat lam g M ∧ Submodule.span ℂ (Set.range M) = V := by
  rcases hV with ⟨hrank, hsch⟩
  let b := Module.finBasis ℂ V
  let M : Fin k → Fin n → ℂ := fun i => (b (Fin.cast hrank.symm i)).1
  have hli : LinearIndependent ℂ M := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hb : LinearIndependent ℂ (fun i : Fin k => b (Fin.cast hrank.symm i)) :=
      b.linearIndependent.comp _ (Fin.cast_injective _)
    rw [Fintype.linearIndependent_iff] at hb
    apply hb c
    apply Subtype.ext
    ext r
    have hcr := congrFun hc r
    simpa [M, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] using hcr
  have hspan : Submodule.span ℂ (Set.range M) = V := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro i; exact (b _).2
    · rw [finrank_span_eq_card hli, Fintype.card_fin, hrank]
  refine ⟨M, ⟨(linIndepVec_iff M).mpr hli, fun j i => ?_⟩, hspan⟩
  have hi := hsch j i
  rw [finrank_ge_iff] at hi
  rcases hi with ⟨w, hwli, hwVF⟩
  refine ⟨w, hwli, fun a => ?_, fun a => ?_⟩
  · rw [inSpanVec_iff, hspan]; exact (hwVF a).1
  · rw [inFlagVec_iff]; exact (hwVF a).2

lemma hasCountVec_iff {n k m : ℕ} (N : ℕ) (lam : Fin m → Fin k → ℕ)
    (g : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    HasCountVec N lam g ↔
      {V : Submodule ℂ (Fin n → ℂ) |
        Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}.Finite ∧
      {V : Submodule ℂ (Fin n → ℂ) |
        Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}.ncard = N := by
  classical
  set S := {V : Submodule ℂ (Fin n → ℂ) |
    Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}
  constructor
  · rintro ⟨L, hgood, hdist, hcov⟩
    let f : Fin N → Submodule ℂ (Fin n → ℂ) :=
      fun a => Submodule.span ℂ (Set.range (fun i r => L (a, i, r)))
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      exact hdist a b hne ((sameSpanVec_iff _ _).mpr hab)
    have hf_range : Set.range f = S := by
      ext V
      constructor
      · rintro ⟨a, rfl⟩
        exact goodMat_span_mem lam g _ (hgood a)
      · intro hVS
        obtain ⟨M, hMg, rfl⟩ := exists_goodMat_of_mem lam g V hVS
        obtain ⟨a, ha⟩ := hcov (fun ir => M ir.1 ir.2) hMg
        exact ⟨a, ((sameSpanVec_iff _ _).mp ha).symm⟩
    rw [← hf_range]
    refine ⟨Set.finite_range f, ?_⟩
    rw [Set.ncard_range_of_injective hf_inj, Nat.card_fin]
  · rintro ⟨hfin, hcard⟩
    have : Finite S := hfin.to_subtype
    have hnc : Nat.card S = N := by rw [Nat.card_coe_set_eq, hcard]
    let e : Fin N ≃ S := (Finite.equivFinOfCardEq hnc).symm
    have hex : ∀ a : Fin N, ∃ M : Fin k → Fin n → ℂ,
        GoodMat lam g M ∧ Submodule.span ℂ (Set.range M) = (e a).1 :=
      fun a => exists_goodMat_of_mem lam g (e a).1 (e a).2
    choose Ml hMl_good hMl_span using hex
    refine ⟨fun air => Ml air.1 air.2.1 air.2.2, fun a => hMl_good a, ?_, ?_⟩
    · intro a b hab hsame
      rw [sameSpanVec_iff] at hsame
      change Submodule.span ℂ (Set.range (Ml a)) = Submodule.span ℂ (Set.range (Ml b)) at hsame
      rw [hMl_span a, hMl_span b] at hsame
      exact hab (e.injective (Subtype.ext hsame))
    · intro Mf hMf
      have hVS : Submodule.span ℂ (Set.range (fun i r => Mf (i, r))) ∈ S :=
        goodMat_span_mem lam g _ hMf
      let a : Fin N := e.symm ⟨_, hVS⟩
      refine ⟨a, ?_⟩
      rw [sameSpanVec_iff]
      change _ = Submodule.span ℂ (Set.range (Ml a))
      rw [hMl_span a]
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨_, hVS⟩)).symm

end OMA.Hilbert15QE

open MvPolynomial OMA.S_wp_hilbert_s_fifteenth_problem OMA.Hilbert15QE in
theorem OMA.solution : OMA.R_wp_hilbert_s_fifteenth_problem_R1_H2_R2.H1 := by
  intro n k m _ _ lam _ _
  dsimp only
  set z : ℤ := schubertNumber n k m lam
  by_cases hz : z < 0
  · refine ⟨1, fun _ => 1, fun _ => ∅, fun _ => one_ne_zero, fun g _ => ?_⟩
    constructor
    · intro _
      exact ⟨0, by simp, fun _ hp => hp.elim⟩
    · rintro - ⟨_, hcard⟩
      omega
  · let N : ℕ := z.toNat
    have hNz : (N : ℤ) = z := Int.toNat_of_nonneg (by omega)
    let toG : ((Fin m × Fin n × Fin n) → ℂ) → Fin m → Matrix (Fin n) (Fin n) ℂ :=
      fun x j r c => x (j, r, c)
    have hdef : AlgDef (fun x : (Fin m × Fin n × Fin n) → ℂ => ¬ HasCountVec N lam (toG x)) :=
      (AlgDef.hasCountVec N lam (fun j r c => PolyFun.coord (j, r, c))).not
    obtain ⟨r, Q, E, hQ, hcl⟩ := hdef.to_clauses
    refine ⟨r, Q, E, hQ, fun g _ => ?_⟩
    let xg : (Fin m × Fin n × Fin n) → ℂ := fun t => g t.1 t.2.1 t.2.2
    have hxg : toG xg = g := by funext j r' c'; rfl
    have hgood : (({V : Submodule ℂ (Fin n → ℂ) |
        Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}.Finite ∧
      (({V : Submodule ℂ (Fin n → ℂ) |
        Module.finrank ℂ V = k ∧ ∀ j, SchubertCond k (lam j) (g j) V}.ncard : ℤ) = z)) ↔
      HasCountVec N lam (toG xg)) := by
      rw [hxg, hasCountVec_iff, ← hNz, Nat.cast_inj]
    rw [not_congr hgood]
    exact hcl xg
