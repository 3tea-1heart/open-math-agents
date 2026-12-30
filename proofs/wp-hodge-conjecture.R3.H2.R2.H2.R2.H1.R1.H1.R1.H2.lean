import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1

namespace OMA.H2Proof

open scoped BigOperators

private lemma finite_homogeneousSubmodule (m d : ℕ) :
    Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ d) := by
  let e : (Fin m → Fin (d + 1)) → (Fin m →₀ ℕ) :=
    fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))
  let S : Finset (MvPolynomial (Fin m) ℂ) :=
    Finset.univ.image (fun f : Fin m → Fin (d + 1) => MvPolynomial.monomial (e f) (1 : ℂ))
  have hle : MvPolynomial.homogeneousSubmodule (Fin m) ℂ d ≤ Submodule.span ℂ (S : Set (MvPolynomial (Fin m) ℂ)) := by
    intro p hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [MvPolynomial.as_sum p]
    refine Submodule.sum_mem _ (fun k hk => ?_)
    have hkdeg : k.sum (fun _ n => n) = d := by
      simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp hk)
    have hkle : ∀ i : Fin m, k i < d + 1 := by
      intro i
      have h1 : k i ≤ k.sum (fun _ n => n) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let f : Fin m → Fin (d + 1) := fun i => ⟨k i, hkle i⟩
    have hef : e f = k := by
      ext i
      simp [e, f]
    have hmon : MvPolynomial.monomial k (MvPolynomial.coeff k p) =
        MvPolynomial.coeff k p • MvPolynomial.monomial (e f) (1 : ℂ) := by
      rw [hef, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩)
  have hfin : Module.Finite ℂ (Submodule.span ℂ (S : Set (MvPolynomial (Fin m) ℂ))) :=
    Module.Finite.span_of_finite ℂ S.finite_toSet
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma exists_avoid_finset (m : ℕ) {T : Type} (v : T → Fin m → ℂ)
    (hno : ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 → P.IsHomogeneous d → ∃ a : T, MvPolynomial.eval (v a) P ≠ 0)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ)
    (poly : ι → MvPolynomial (Fin m) ℂ)
    (hp : ∀ x ∈ s, poly x ≠ 0 ∧ (poly x).IsHomogeneous (deg x)) :
    ∃ a : T, ∀ x ∈ s, MvPolynomial.eval (v a) (poly x) ≠ 0 := by
  have hprod_hom : (∏ x ∈ s, poly x).IsHomogeneous (∑ x ∈ s, deg x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [MvPolynomial.isHomogeneous_one]
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact (hp x (Finset.mem_insert_self x s)).2.mul
        (ih (fun y hy => hp y (Finset.mem_insert_of_mem hy)))
  have hprod_ne : (∏ x ∈ s, poly x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x hx => (hp x hx).1)
  obtain ⟨a, ha⟩ := hno (∑ x ∈ s, deg x) (∏ x ∈ s, poly x) hprod_ne hprod_hom
  refine ⟨a, fun x hx hzero => ha ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hx hzero

private def vanishSub (m : ℕ) {T : Type} (v : T → Fin m → ℂ) (d : ℕ) (A : Set T) :
    Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ d) where
  carrier := {P | ∀ a ∈ A, MvPolynomial.eval (v a) P.1 = 0}
  add_mem' := fun {P Q} hP hQ a ha => by
    change MvPolynomial.eval (v a) (P.1 + Q.1) = 0
    rw [map_add, hP a ha, hQ a ha, add_zero]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := fun c P hP a ha => by
    change MvPolynomial.eval (v a) (c • P.1) = 0
    rw [MvPolynomial.smul_eq_C_mul, map_mul, hP a ha, mul_zero]

private lemma vanishSub_mono (m : ℕ) {T : Type} (v : T → Fin m → ℂ) (d : ℕ)
    {A B : Set T} (hAB : A ⊆ B) :
    vanishSub m v d B ≤ vanishSub m v d A :=
  fun _ hP a ha => hP a (hAB ha)

private lemma exists_next (m : ℕ) {T : Type} (v : T → Fin m → ℂ)
    (hno : ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 → P.IsHomogeneous d → ∃ a : T, MvPolynomial.eval (v a) P ≠ 0)
    (n : ℕ) (prev : Fin n → T) :
    ∃ a : T, ∀ d ≤ n, ∀ I : Finset (Fin n),
      vanishSub m v d (prev '' (I : Set (Fin n))) ≠ ⊥ →
      vanishSub m v d (insert a (prev '' (I : Set (Fin n)))) <
        vanishSub m v d (prev '' (I : Set (Fin n))) := by
  classical
  let S : Finset (ℕ × Finset (Fin n)) :=
    ((Finset.range (n + 1)) ×ˢ (Finset.univ : Finset (Finset (Fin n)))).filter
      (fun p => vanishSub m v p.1 (prev '' (p.2 : Set (Fin n))) ≠ ⊥)
  let pick : (ℕ × Finset (Fin n)) → MvPolynomial (Fin m) ℂ := fun p =>
    if h : vanishSub m v p.1 (prev '' (p.2 : Set (Fin n))) ≠ ⊥ then
      (Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot h)).1
    else 1
  have hpick : ∀ p ∈ S, pick p ≠ 0 ∧ (pick p).IsHomogeneous p.1 := by
    intro p hp
    have hne : vanishSub m v p.1 (prev '' (p.2 : Set (Fin n))) ≠ ⊥ := (Finset.mem_filter.mp hp).2
    have hspec := Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne)
    set Q := Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)
    have hpick_eq : pick p = Q.1 := dif_pos hne
    rw [hpick_eq]
    refine ⟨?_, (MvPolynomial.mem_homogeneousSubmodule p.1 Q.1).mp Q.2⟩
    intro h0
    apply hspec.2
    exact Subtype.ext h0
  obtain ⟨a, ha⟩ := exists_avoid_finset m v hno S Prod.fst pick hpick
  refine ⟨a, fun d hd I hne => ?_⟩
  have hmemS : (d, I) ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd), Finset.mem_univ I⟩, hne⟩
  have havoid : MvPolynomial.eval (v a) (pick (d, I)) ≠ 0 := ha (d, I) hmemS
  have hspec := Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot hne)
  set Q := Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot hne)
  have hpick_eq : pick (d, I) = Q.1 := dif_pos hne
  rw [hpick_eq] at havoid
  refine lt_of_le_of_ne (vanishSub_mono m v d (Set.subset_insert a _)) ?_
  intro heq
  have hQmem : Q ∈ vanishSub m v d (insert a (prev '' (I : Set (Fin n)))) := by
    rw [heq]
    exact hspec.1
  exact havoid (hQmem a (Set.mem_insert a _))

private noncomputable def buildPrefix (m : ℕ) {T : Type} (v : T → Fin m → ℂ)
    (hno : ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 → P.IsHomogeneous d → ∃ a : T, MvPolynomial.eval (v a) P ≠ 0) :
    (n : ℕ) → Fin n → T
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (buildPrefix m v hno n) (Classical.choose (exists_next m v hno n (buildPrefix m v hno n)))

private noncomputable def buildSeq (m : ℕ) {T : Type} (v : T → Fin m → ℂ)
    (hno : ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 → P.IsHomogeneous d → ∃ a : T, MvPolynomial.eval (v a) P ≠ 0) (n : ℕ) : T :=
  Classical.choose (exists_next m v hno n (buildPrefix m v hno n))

private lemma buildPrefix_eq_buildSeq (m : ℕ) {T : Type} (v : T → Fin m → ℂ)
    (hno : ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 → P.IsHomogeneous d → ∃ a : T, MvPolynomial.eval (v a) P ≠ 0) :
    ∀ (n : ℕ) (k : Fin n), buildPrefix m v hno n k = buildSeq m v hno k.1
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    refine Fin.lastCases ?_ ?_ k
    · simp [buildPrefix, buildSeq]
    · intro j
      simp [buildPrefix, buildPrefix_eq_buildSeq m v hno n j]

private lemma buildSeq_step (m : ℕ) {T : Type} (v : T → Fin m → ℂ)
    (hno : ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 → P.IsHomogeneous d → ∃ a : T, MvPolynomial.eval (v a) P ≠ 0)
    (n d : ℕ) (hd : d ≤ n) (I : Finset ℕ) (hI : ∀ i ∈ I, i < n)
    (hne : vanishSub m v d (buildSeq m v hno '' (I : Set ℕ)) ≠ ⊥) :
    vanishSub m v d (buildSeq m v hno '' ((insert n I : Finset ℕ) : Set ℕ)) <
      vanishSub m v d (buildSeq m v hno '' (I : Set ℕ)) := by
  classical
  let I' : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.1 ∈ I)
  have himg : buildPrefix m v hno n '' (I' : Set (Fin n)) = buildSeq m v hno '' (I : Set ℕ) := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      exact ⟨k.1, hk.2, (buildPrefix_eq_buildSeq m v hno n k).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, hI i hi⟩, ?_, buildPrefix_eq_buildSeq m v hno n ⟨i, hI i hi⟩⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hi⟩
  have hspec := Classical.choose_spec (exists_next m v hno n (buildPrefix m v hno n)) d hd I'
  rw [himg] at hspec
  have hspec' := hspec hne
  change vanishSub m v d (insert (buildSeq m v hno n) (buildSeq m v hno '' (I : Set ℕ))) <
    vanishSub m v d (buildSeq m v hno '' (I : Set ℕ)) at hspec'
  rwa [Finset.coe_insert, Set.image_insert_eq]

private lemma finrank_add_card_le (m : ℕ) {T : Type} (v : T → Fin m → ℂ)
    (hno : ∀ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 → P.IsHomogeneous d → ∃ a : T, MvPolynomial.eval (v a) P ≠ 0)
    (d : ℕ) :
    ∀ (k : ℕ) (J : Finset ℕ), J.card = k → (∀ i ∈ J, d ≤ i) →
      vanishSub m v d (buildSeq m v hno '' (J : Set ℕ)) ≠ ⊥ →
      Module.finrank ℂ (vanishSub m v d (buildSeq m v hno '' (J : Set ℕ))) + J.card ≤
        Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ d) := by
  have : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ d) :=
    finite_homogeneousSubmodule m d
  intro k
  induction k with
  | zero =>
    intro J hJ _ _
    rw [hJ, add_zero]
    exact Submodule.finrank_le _
  | succ k ih =>
    intro J hJ hdJ hneJ
    have hnonempty : J.Nonempty := Finset.card_pos.mp (by omega)
    let n := J.max' hnonempty
    have hn : n ∈ J := J.max'_mem hnonempty
    let I := J.erase n
    have hIns : insert n I = J := Finset.insert_erase hn
    have hIcard : I.card = k := by
      have h1 : I.card + 1 = J.card := Finset.card_erase_add_one hn
      omega
    have hIlt : ∀ i ∈ I, i < n := by
      intro i hi
      have hiJ : i ∈ J := Finset.mem_of_mem_erase hi
      have hine : i ≠ n := Finset.ne_of_mem_erase hi
      exact lt_of_le_of_ne (J.le_max' i hiJ) hine
    have hdI : ∀ i ∈ I, d ≤ i := fun i hi => hdJ i (Finset.mem_of_mem_erase hi)
    have hdn : d ≤ n := hdJ n hn
    have hle : vanishSub m v d (buildSeq m v hno '' (J : Set ℕ)) ≤
        vanishSub m v d (buildSeq m v hno '' (I : Set ℕ)) :=
      vanishSub_mono m v d (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset n J)))
    have hneI : vanishSub m v d (buildSeq m v hno '' (I : Set ℕ)) ≠ ⊥ := by
      intro hbot
      apply hneJ
      exact le_bot_iff.mp (hbot ▸ hle)
    have hlt : vanishSub m v d (buildSeq m v hno '' (J : Set ℕ)) <
        vanishSub m v d (buildSeq m v hno '' (I : Set ℕ)) := by
      rw [← hIns]
      exact buildSeq_step m v hno n d hdn I hIlt hneI
    have hrank_lt : Module.finrank ℂ (vanishSub m v d (buildSeq m v hno '' (J : Set ℕ))) <
        Module.finrank ℂ (vanishSub m v d (buildSeq m v hno '' (I : Set ℕ))) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hIH := ih I hIcard hdI hneI
    omega

end OMA.H2Proof

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1.H2 := by
  intro m T v hseq
  by_contra hno
  push Not at hno
  let t := OMA.H2Proof.buildSeq m v hno
  obtain ⟨d, P, hPne, hPhom, hInf⟩ := hseq t
  have hInf' : ({i : ℕ | MvPolynomial.eval (v (t i)) P = 0} \ Set.Iio d).Infinite :=
    hInf.sdiff (Set.finite_Iio d)
  let N := Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ d) + 1
  obtain ⟨J, hJsub, hJcard⟩ := hInf'.exists_subset_card_eq N
  have hdJ : ∀ i ∈ J, d ≤ i := by
    intro i hi
    have hi' := hJsub hi
    exact not_lt.mp hi'.2
  have hneJ : OMA.H2Proof.vanishSub m v d (t '' (J : Set ℕ)) ≠ ⊥ := by
    intro hbot
    let Q : MvPolynomial.homogeneousSubmodule (Fin m) ℂ d :=
      ⟨P, (MvPolynomial.mem_homogeneousSubmodule d P).mpr hPhom⟩
    have hQmem : Q ∈ OMA.H2Proof.vanishSub m v d (t '' (J : Set ℕ)) := by
      rintro _ ⟨i, hi, rfl⟩
      exact (hJsub hi).1
    rw [hbot, Submodule.mem_bot] at hQmem
    exact hPne (congrArg Subtype.val hQmem)
  have hbound := OMA.H2Proof.finrank_add_card_le m v hno d N J hJcard hdJ hneJ
  omega
