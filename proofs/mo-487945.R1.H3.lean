import OMAReductions.R_mo_487945_R1

-- Step mo-487945.R1.H3: hypothesis H3 of reduction mo-487945.R1
-- Credit: @PythonProgrammer77

namespace OMA.P_mo_487945_R1_H3

open scoped BigOperators
open OMA.S_mo_487945 OMA.R_mo_487945_R1

/-! ### Section 1: Basic DVR, residue field, and cyclic quotient lemmas -/

abbrev Res (R : Type*) [CommRing R] [IsLocalRing R] := IsLocalRing.ResidueField R

abbrev ExpModule {R : Type*} [CommRing R] (π : R) {ℓ : ℕ} (e : Fin ℓ → ℕ) :=
  (i : Fin ℓ) → UniformizerQuotient π (e i)

lemma residue_surjective {R : Type*} [CommRing R] [IsLocalRing R] :
    Function.Surjective (IsLocalRing.residue R) :=
  Ideal.Quotient.mk_surjective

lemma maxIdeal_eq_span_pi {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) :
    IsLocalRing.maximalIdeal R = Ideal.span {π} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ

lemma residue_eq_zero_iff_dvd {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) (r : R) :
    IsLocalRing.residue R r = 0 ↔ π ∣ r := by
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) r = 0 ↔ π ∣ r
  rw [Ideal.Quotient.eq_zero_iff_mem, maxIdeal_eq_span_pi hπ, Ideal.mem_span_singleton]

/-- Any R-module annihilated by pi carries a Res R-module structure compatible with R. -/
noncomputable def resModule {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) [AddCommGroup M] [Module R M]
    (hM : ∀ x : M, π • x = 0) : Module (Res R) M :=
  let φR : R →+* Module.End ℤ M :=
    { toFun := fun r =>
        { toFun := fun x => r • x
          map_add' := smul_add r
          map_smul' := fun n x => smul_comm r n x }
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; change (a * b) • x = a • (b • x); rw [mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun a b => by ext x; change (a + b) • x = a • x + b • x; rw [add_smul] }
  let φ : Res R →+* Module.End ℤ M :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φR fun r hr => by
      rw [maxIdeal_eq_span_pi hπ, Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      ext x
      change (π * c) • x = 0
      rw [mul_comm, mul_smul, hM, smul_zero]
  Module.compHom M φ

lemma resModule_smul_mk {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) [AddCommGroup M] [Module R M]
    (hM : ∀ x : M, π • x = 0) (r : R) (x : M) :
    let _ : Module (Res R) M := resModule hπ hM
    (IsLocalRing.residue R r) • x = r • x := rfl

lemma resModule_isScalarTower {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) [AddCommGroup M] [Module R M]
    (hM : ∀ x : M, π • x = 0) :
    @IsScalarTower R (Res R) M _ (resModule hπ hM).toSMul _ := by
  let _ : Module (Res R) M := resModule hπ hM
  refine ⟨fun r a x => ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (IsLocalRing.residue R (r * s)) • x = r • ((IsLocalRing.residue R s) • x)
  rw [resModule_smul_mk, resModule_smul_mk, mul_smul]

lemma pi_pow_dvd_mul_iff {R : Type*} [CommRing R] [IsDomain R]
    {π : R} (hπ0 : π ≠ 0) (m a : ℕ) (r : R) :
    π ^ m ∣ π ^ a * r ↔ π ^ (m - a) ∣ r := by
  by_cases h : a ≤ m
  · have hm : m = a + (m - a) := (Nat.add_sub_cancel' h).symm
    conv_lhs => rw [hm, pow_add]
    exact mul_dvd_mul_iff_left (pow_ne_zero a hπ0)
  · have hsub : m - a = 0 := by omega
    rw [hsub, pow_zero]
    refine ⟨fun _ => one_dvd r, fun _ => ?_⟩
    have ha : a = m + (a - m) := by omega
    rw [ha, pow_add, mul_assoc]
    exact dvd_mul_right _ _

/-- Product decomposition of a finite additive group along a surjective AddMonoidHom. -/
lemma card_eq_card_target_mul_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) :
    Nonempty (A ≃ B × f.ker) := by
  let sec : B → A := fun b => Classical.choose (hf b)
  have hsec : ∀ b, f (sec b) = b := fun b => Classical.choose_spec (hf b)
  refine ⟨{
    toFun := fun a => (f a, ⟨a - sec (f a), by simp [map_sub, hsec]⟩)
    invFun := fun p => sec p.1 + p.2.1
    left_inv := fun a => by simp
    right_inv := fun ⟨b, ⟨z, hz⟩⟩ => by
      have hfz : f (sec b + z) = b := by
        rw [map_add, hsec]
        change b + f z = b
        rw [hz, add_zero]
      ext
      · exact hfz
      · simp [hfz] }⟩

lemma card_uniformizerQuotient {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q) :
    ∀ m : ℕ, Finite (UniformizerQuotient π m) ∧ Nat.card (UniformizerQuotient π m) = q ^ m := by
  have _ : Finite (Res R) := Nat.finite_of_card_ne_zero (hR.trans_ne hq.ne')
  intro m
  induction m with
  | zero =>
    have htop : Ideal.span ({π ^ 0} : Set R) = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one]
    have _ : Subsingleton (UniformizerQuotient π 0) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (by rw [htop]; trivial)
    exact ⟨Finite.of_subsingleton, by rw [pow_zero, Nat.card_unique]⟩
  | succ m ih =>
    obtain ⟨hfin_m, hcard_m⟩ := ih
    have _ : Finite (UniformizerQuotient π m) := hfin_m
    have hle : Ideal.span ({π ^ (m + 1)} : Set R) ≤ Ideal.span {π ^ m} := by
      rw [Ideal.span_singleton_le_span_singleton, pow_succ]
      exact dvd_mul_right _ _
    let f : UniformizerQuotient π (m + 1) →+ UniformizerQuotient π m :=
      (Ideal.Quotient.factor hle).toAddMonoidHom
    have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
    have hker_dvd : ∀ (x : f.ker) (r : R),
        Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) r = x.1 → π ^ m ∣ r := by
      intro x r hr
      have hx : Ideal.Quotient.factor hle x.1 = 0 := x.2
      rw [← hr, Ideal.Quotient.factor_mk] at hx
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    let toK : Res R → f.ker := fun a =>
      ⟨Quotient.liftOn' a (fun r => Ideal.Quotient.mk _ (π ^ m * r)) (fun r₁ r₂ hr => by
        have hsub : r₁ - r₂ ∈ IsLocalRing.maximalIdeal R := by
          simpa [Submodule.quotientRel_def] using hr
        rw [maxIdeal_eq_span_pi hπ, Ideal.mem_span_singleton] at hsub
        obtain ⟨c, hc⟩ := hsub
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨c, ?_⟩
        calc
          π ^ m * r₁ - π ^ m * r₂ = π ^ m * (r₁ - r₂) := by ring
          _ = π ^ m * (π * c) := by rw [hc]
          _ = π ^ (m + 1) * c := by rw [pow_succ]; ring),
      by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk (Ideal.span {π ^ m}) (π ^ m * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _⟩
    have htoK_bij : Function.Bijective toK := by
      constructor
      · intro a₁ a₂ h
        obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective a₁
        obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective a₂
        have heq : Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ m * r₁) =
            Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ m * r₂) := congrArg Subtype.val h
        have hsub : π ^ (m + 1) ∣ π ^ m * r₁ - π ^ m * r₂ :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
        rw [← mul_sub, pow_succ] at hsub
        have hdvd : π ∣ r₁ - r₂ := (mul_dvd_mul_iff_left (pow_ne_zero m hπ.ne_zero)).mp hsub
        exact Ideal.Quotient.eq.mpr (by rw [maxIdeal_eq_span_pi hπ, Ideal.mem_span_singleton]; exact hdvd)
      · intro x
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.1
        obtain ⟨c, hc⟩ := hker_dvd x r hr
        refine ⟨IsLocalRing.residue R c, Subtype.ext ?_⟩
        change Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ m * c) = x.1
        rw [← hc, hr]
    let eker : Res R ≃ f.ker := Equiv.ofBijective toK htoK_bij
    have _ : Finite f.ker := Finite.of_equiv (Res R) eker
    obtain ⟨eprod⟩ := card_eq_card_target_mul_ker f hsurj
    have _ : Finite (UniformizerQuotient π (m + 1)) := Finite.of_equiv _ eprod.symm
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_congr eprod, Nat.card_prod, hcard_m, ← Nat.card_congr eker, hR, pow_succ]

lemma card_pi_torsion {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q)
    (m a : ℕ) :
    Nat.card {x : UniformizerQuotient π m // π ^ a • x = 0} = q ^ min m a := by
  set k := min m a
  have hmk : m = (m - k) + k := by omega
  let toT : UniformizerQuotient π k → {x : UniformizerQuotient π m // π ^ a • x = 0} := fun y =>
    ⟨Quotient.liftOn' y (fun r => Ideal.Quotient.mk _ (π ^ (m - k) * r)) (fun r₁ r₂ hr => by
      have hsub : π ^ k ∣ r₁ - r₂ := by
        rw [← Ideal.mem_span_singleton]
        simpa [Submodule.quotientRel_def] using hr
      obtain ⟨c, hc⟩ := hsub
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      refine ⟨c, ?_⟩
      calc
        π ^ (m - k) * r₁ - π ^ (m - k) * r₂ = π ^ (m - k) * (r₁ - r₂) := by ring
        _ = π ^ (m - k) * (π ^ k * c) := by rw [hc]
        _ = π ^ m * c := by rw [← mul_assoc, ← pow_add, ← hmk]),
    by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk (Ideal.span {π ^ m}) (π ^ a * (π ^ (m - k) * r)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← mul_assoc, ← pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) r⟩
  have hbij : Function.Bijective toT := by
    constructor
    · intro y₁ y₂ h
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      have heq : Ideal.Quotient.mk (Ideal.span {π ^ m}) (π ^ (m - k) * r₁) =
          Ideal.Quotient.mk (Ideal.span {π ^ m}) (π ^ (m - k) * r₂) := congrArg Subtype.val h
      have hsub : π ^ m ∣ π ^ (m - k) * r₁ - π ^ (m - k) * r₂ :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
      rw [← mul_sub] at hsub
      conv_lhs at hsub => rw [hmk, pow_add]
      have hkc : π ^ k ∣ r₁ - r₂ := (mul_dvd_mul_iff_left (pow_ne_zero (m - k) hπ.ne_zero)).mp hsub
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hkc)
    · intro x
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.1
      have hx := x.2
      rw [← hr] at hx
      change Ideal.Quotient.mk (Ideal.span {π ^ m}) (π ^ a * r) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        pi_pow_dvd_mul_iff hπ.ne_zero] at hx
      have heq : m - a = m - k := by omega
      rw [heq] at hx
      obtain ⟨c, hc⟩ := hx
      refine ⟨Ideal.Quotient.mk _ c, Subtype.ext ?_⟩
      change Ideal.Quotient.mk (Ideal.span {π ^ m}) (π ^ (m - k) * c) = x.1
      rw [← hc, hr]
  rw [← Nat.card_congr (Equiv.ofBijective toT hbij), (card_uniformizerQuotient hπ hq hR k).2]

lemma card_pi_mul_torsion {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q)
    (m a : ℕ) :
    Nat.card {x : UniformizerQuotient π m //
      (∃ y : UniformizerQuotient π m, x = π • y) ∧ π ^ a • x = 0} = q ^ min (m - 1) a := by
  cases m with
  | zero =>
    have _ : Finite (UniformizerQuotient π 0) := (card_uniformizerQuotient hπ hq hR 0).1
    have h1 : Nat.card (UniformizerQuotient π 0) = 1 := by
      rw [(card_uniformizerQuotient hπ hq hR 0).2, pow_zero]
    have _ : Subsingleton (UniformizerQuotient π 0) := (Nat.card_eq_one_iff_unique.mp h1).1
    have _ : Unique {x : UniformizerQuotient π 0 //
        (∃ y : UniformizerQuotient π 0, x = π • y) ∧ π ^ a • x = 0} :=
      ⟨⟨⟨0, ⟨0, by simp⟩, by simp⟩⟩, fun z => Subtype.ext (Subsingleton.elim _ _)⟩
    rw [Nat.card_unique]
    simp
  | succ m =>
    set k := min m a
    have hmk : m + 1 = (m + 1 - k) + k := by omega
    let toT : UniformizerQuotient π k → {x : UniformizerQuotient π (m + 1) //
        (∃ y : UniformizerQuotient π (m + 1), x = π • y) ∧ π ^ a • x = 0} := fun y =>
      ⟨Quotient.liftOn' y (fun r => Ideal.Quotient.mk _ (π ^ (m + 1 - k) * r)) (fun r₁ r₂ hr => by
        have hsub : π ^ k ∣ r₁ - r₂ := by
          rw [← Ideal.mem_span_singleton]
          simpa [Submodule.quotientRel_def] using hr
        obtain ⟨c, hc⟩ := hsub
        apply Ideal.Quotient.eq.mpr
        rw [Ideal.mem_span_singleton]
        refine ⟨c, ?_⟩
        calc
          π ^ (m + 1 - k) * r₁ - π ^ (m + 1 - k) * r₂ = π ^ (m + 1 - k) * (r₁ - r₂) := by ring
          _ = π ^ (m + 1 - k) * (π ^ k * c) := by rw [hc]
          _ = π ^ (m + 1) * c := by rw [← mul_assoc, ← pow_add, ← hmk]),
      by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨⟨Ideal.Quotient.mk _ (π ^ (m - k) * r), ?_⟩, ?_⟩
        · change Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ (m + 1 - k) * r) =
            Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π * (π ^ (m - k) * r))
          have hs : m + 1 - k = (m - k) + 1 := by omega
          congr 1
          rw [hs, pow_succ', mul_assoc]
        · change Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ a * (π ^ (m + 1 - k) * r)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← mul_assoc, ← pow_add]
          exact dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) r⟩
    have hbij : Function.Bijective toT := by
      constructor
      · intro y₁ y₂ h
        obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
        obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
        have heq : Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ (m + 1 - k) * r₁) =
            Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ (m + 1 - k) * r₂) :=
          congrArg Subtype.val h
        have hsub : π ^ (m + 1) ∣ π ^ (m + 1 - k) * r₁ - π ^ (m + 1 - k) * r₂ :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
        rw [← mul_sub] at hsub
        conv_lhs at hsub => rw [hmk, pow_add]
        have hkc : π ^ k ∣ r₁ - r₂ :=
          (mul_dvd_mul_iff_left (pow_ne_zero (m + 1 - k) hπ.ne_zero)).mp hsub
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hkc)
      · intro x
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.1
        have hdvd : π ^ (m + 1 - k) ∣ r := by
          rcases le_or_gt m a with hma | ham
          · have hk : k = m := min_eq_left hma
            have h1 : m + 1 - k = 1 := by omega
            rw [h1, pow_one]
            obtain ⟨y, hy⟩ := x.2.1
            obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
            rw [← hr] at hy
            have hsub : π ^ (m + 1) ∣ r - π * s :=
              Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)
            have hpi : π ∣ r - π * s := dvd_trans (dvd_pow_self π (Nat.succ_ne_zero m)) hsub
            simpa using dvd_add hpi (dvd_mul_right π s)
          · have hk : k = a := min_eq_right (le_of_lt ham)
            have hx := x.2.2
            rw [← hr] at hx
            change Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ a * r) = 0 at hx
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
              pi_pow_dvd_mul_iff hπ.ne_zero] at hx
            rwa [hk]
        obtain ⟨c, hc⟩ := hdvd
        refine ⟨Ideal.Quotient.mk _ c, Subtype.ext ?_⟩
        change Ideal.Quotient.mk (Ideal.span {π ^ (m + 1)}) (π ^ (m + 1 - k) * c) = x.1
        rw [← hc, hr]
    rw [← Nat.card_congr (Equiv.ofBijective toT hbij), (card_uniformizerQuotient hπ hq hR k).2]
    simp [k]

/-! ### Section 2: GoodEnd characterization and fiber size -/

abbrev GoodEnd {R : Type*} [CommRing R] (π : R) (M : Type*) [AddCommGroup M] [Module R M] :=
  {X : Module.End R M // (∀ m : M, ∃ w : M, X w = π • m) ∧ (∀ x : M, X x = 0 → π • x = 0)}

lemma exists_partner {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) [AddCommGroup M] [Module R M] (X : GoodEnd π M) :
    ∃ Y : Module.End R M, X.1 * Y = π • 1 ∧ Y * X.1 = π • 1 := by
  classical
  let L : Submodule R M := LinearMap.range X.1
  let Q := M ⧸ L
  have hQ_ann : ∀ z : Q, π • z = 0 := by
    intro z
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective L z
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero L).mpr (X.2.1 m)
  let _ : Module (Res R) Q := resModule hπ hQ_ann
  have _ : IsScalarTower R (Res R) Q := resModule_isScalarTower hπ hQ_ann
  let B := Module.Basis.ofVectorSpace (Res R) Q
  let ι := Module.Basis.ofVectorSpaceIndex (Res R) Q
  let e : ι → M := fun α => Classical.choose (Submodule.mkQ_surjective L (B α))
  have he : ∀ α, L.mkQ (e α) = B α :=
    fun α => Classical.choose_spec (Submodule.mkQ_surjective L (B α))
  let y : ι → M := fun α => Classical.choose (X.2.1 (e α))
  have hy : ∀ α, X.1 (y α) = π • e α := fun α => Classical.choose_spec (X.2.1 (e α))
  let liftRes : Res R → R := fun a =>
    if a = 0 then 0 else Classical.choose (residue_surjective a)
  have hliftRes_zero : liftRes 0 = 0 := if_pos rfl
  have hliftRes_mk : ∀ a : Res R, IsLocalRing.residue R (liftRes a) = a := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp [liftRes]
    · simp only [liftRes, ha, ↓reduceIte]
      exact Classical.choose_spec (residue_surjective a)
  have hrep_exists : ∀ m : M, ∃ (c : ι →₀ R) (w : M),
      m = c.sum (fun α r => r • e α) + X.1 w := by
    intro m
    let b := B.repr (L.mkQ m)
    let c : ι →₀ R := b.mapRange liftRes hliftRes_zero
    have hdiff : m - c.sum (fun α r => r • e α) ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero L]
      change L.mkQ (m - c.sum (fun α r => r • e α)) = 0
      rw [map_sub, sub_eq_zero]
      have hsum : L.mkQ (c.sum (fun α r => r • e α)) =
          b.sum (fun α a => a • B α) := by
        rw [Finsupp.sum, map_sum, Finsupp.sum]
        have hsupp : c.support ⊆ b.support := Finsupp.support_mapRange
        rw [Finset.sum_subset hsupp]
        · refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_smul, he]
          change (IsLocalRing.residue R (liftRes (b α))) • B α = b α • B α
          rw [hliftRes_mk]
        · intro α _ hnot
          have hc0 : c α = 0 := Finsupp.notMem_support_iff.mp hnot
          rw [hc0, zero_smul, map_zero]
      rw [hsum]
      exact (B.linearCombination_repr (L.mkQ m)).symm
    obtain ⟨w, hw⟩ := hdiff
    refine ⟨c, w, ?_⟩
    rw [hw]
    abel
  have hrep_indep : ∀ (c₁ c₂ : ι →₀ R) (w₁ w₂ : M),
      c₁.sum (fun α r => r • e α) + X.1 w₁ = c₂.sum (fun α r => r • e α) + X.1 w₂ →
      c₁.sum (fun α r => r • y α) + π • w₁ = c₂.sum (fun α r => r • y α) + π • w₂ := by
    intro c₁ c₂ w₁ w₂ heq
    have hqeq := congrArg L.mkQ heq
    have hX0 : ∀ w : M, L.mkQ (X.1 w) = 0 :=
      fun w => (Submodule.Quotient.mk_eq_zero L).mpr ⟨w, rfl⟩
    rw [map_add, map_add, hX0, hX0, add_zero, add_zero] at hqeq
    have hsub_e : (c₁ - c₂).sum (fun α r => r • e α) =
        c₁.sum (fun α r => r • e α) - c₂.sum (fun α r => r • e α) := by
      simpa using Finsupp.sum_sub_index (f := c₁) (g := c₂) (h := fun α r => r • e α)
        (fun α a b => sub_smul a b (e α))
    have hsub_y : (c₁ - c₂).sum (fun α r => r • y α) =
        c₁.sum (fun α r => r • y α) - c₂.sum (fun α r => r • y α) := by
      simpa using Finsupp.sum_sub_index (f := c₁) (g := c₂) (h := fun α r => r • y α)
        (fun α a b => sub_smul a b (y α))
    have hsub_zero : (c₁ - c₂).sum (fun α r => (IsLocalRing.residue R r) • B α) = 0 := by
      have hmap : ∀ c : ι →₀ R,
          L.mkQ (c.sum (fun α r => r • e α)) =
            c.sum (fun α r => (IsLocalRing.residue R r) • B α) := by
        intro c
        rw [Finsupp.sum, map_sum, Finsupp.sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_smul, he, resModule_smul_mk]
      rw [← hmap (c₁ - c₂), hsub_e, map_sub, hqeq, sub_self]
    have hdvd_all : ∀ α : ι, π ∣ (c₁ - c₂) α := by
      intro α
      rw [← residue_eq_zero_iff_dvd hπ]
      let g : ι →₀ Res R := (c₁ - c₂).mapRange (IsLocalRing.residue R) (map_zero _)
      have hg0 : Finsupp.linearCombination (Res R) B g = 0 := by
        rw [Finsupp.linearCombination_apply]
        have hsum : g.sum (fun α a => a • B α) =
            (c₁ - c₂).sum (fun α r => (IsLocalRing.residue R r) • B α) :=
          Finsupp.sum_mapRange_index (fun α => zero_smul (Res R) (B α))
        rw [hsum, hsub_zero]
      have hlin := B.linearIndependent
      rw [linearIndependent_iff] at hlin
      have hg : g = 0 := hlin g hg0
      have := Finsupp.ext_iff.mp hg α
      simpa [g] using this
    let d : ι →₀ R :=
      (c₁ - c₂).mapRange (fun r => if h : π ∣ r then Classical.choose h else 0) (by
        have h0 : π ∣ (0 : R) := dvd_zero π
        rw [dif_pos h0]
        have hspec := Classical.choose_spec h0
        exact (mul_eq_zero.mp hspec.symm).resolve_left hπ.ne_zero)
    have hd : ∀ α, (c₁ - c₂) α = π * d α := by
      intro α
      have hα := hdvd_all α
      change (c₁ - c₂) α = π * (if h : π ∣ (c₁ - c₂) α then Classical.choose h else 0)
      rw [dif_pos hα]
      exact Classical.choose_spec hα
    have hker : X.1 (d.sum (fun α r => r • y α) + (w₁ - w₂)) = 0 := by
      rw [map_add, map_sub, Finsupp.sum, map_sum]
      have hterm : ∑ α ∈ d.support, X.1 (d α • y α) =
          (c₁ - c₂).sum (fun α r => r • e α) := by
        have hsupp : d.support ⊆ (c₁ - c₂).support := Finsupp.support_mapRange
        rw [Finsupp.sum, ← Finset.sum_subset hsupp]
        · refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_smul, hy, ← mul_smul, mul_comm (d α) π, ← hd α]
        · intro α _ hnot
          have hd0 : d α = 0 := Finsupp.notMem_support_iff.mp hnot
          have hc0 : (c₁ - c₂) α = 0 := by rw [hd α, hd0, mul_zero]
          rw [hc0, zero_smul]
      rw [hterm, hsub_e]
      calc
        c₁.sum (fun α r => r • e α) - c₂.sum (fun α r => r • e α) + (X.1 w₁ - X.1 w₂) =
            (c₁.sum (fun α r => r • e α) + X.1 w₁) - (c₂.sum (fun α r => r • e α) + X.1 w₂) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have hpi0 := X.2.2 _ hker
    rw [smul_add, smul_sub, Finsupp.sum, Finset.smul_sum] at hpi0
    have hterm_y : ∑ α ∈ d.support, π • (d α • y α) =
        c₁.sum (fun α r => r • y α) - c₂.sum (fun α r => r • y α) := by
      have hsupp : d.support ⊆ (c₁ - c₂).support := Finsupp.support_mapRange
      rw [← hsub_y, Finsupp.sum, ← Finset.sum_subset hsupp]
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [← mul_smul, ← hd α]
      · intro α _ hnot
        have hd0 : d α = 0 := Finsupp.notMem_support_iff.mp hnot
        have hc0 : (c₁ - c₂) α = 0 := by rw [hd α, hd0, mul_zero]
        rw [hc0, zero_smul]
    rw [hterm_y] at hpi0
    exact sub_eq_zero.mp (by
      calc
        (c₁.sum (fun α r => r • y α) + π • w₁) - (c₂.sum (fun α r => r • y α) + π • w₂) =
            (c₁.sum (fun α r => r • y α) - c₂.sum (fun α r => r • y α)) + (π • w₁ - π • w₂) := by abel
        _ = 0 := hpi0)
  let Yfun : M → M := fun m =>
    let c := Classical.choose (hrep_exists m)
    let w := Classical.choose (Classical.choose_spec (hrep_exists m))
    c.sum (fun α r => r • y α) + π • w
  have hYeval : ∀ (m : M) (c : ι →₀ R) (w : M),
      m = c.sum (fun α r => r • e α) + X.1 w →
      Yfun m = c.sum (fun α r => r • y α) + π • w := by
    intro m c w hm
    exact hrep_indep _ c _ w ((Classical.choose_spec (Classical.choose_spec (hrep_exists m))).symm.trans hm)
  let Y : Module.End R M :=
    { toFun := Yfun
      map_add' := fun m₁ m₂ => by
        obtain ⟨c₁, w₁, h₁⟩ := hrep_exists m₁
        obtain ⟨c₂, w₂, h₂⟩ := hrep_exists m₂
        rw [hYeval m₁ c₁ w₁ h₁, hYeval m₂ c₂ w₂ h₂]
        have hadd_e : (c₁ + c₂).sum (fun α r => r • e α) =
            c₁.sum (fun α r => r • e α) + c₂.sum (fun α r => r • e α) := by
          simpa using Finsupp.sum_add_index' (f := c₁) (g := c₂) (h := fun α r => r • e α)
            (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _)
        have hadd_y : (c₁ + c₂).sum (fun α r => r • y α) =
            c₁.sum (fun α r => r • y α) + c₂.sum (fun α r => r • y α) := by
          simpa using Finsupp.sum_add_index' (f := c₁) (g := c₂) (h := fun α r => r • y α)
            (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _)
        have h12 : m₁ + m₂ = (c₁ + c₂).sum (fun α r => r • e α) + X.1 (w₁ + w₂) := by
          rw [h₁, h₂, map_add, hadd_e]; abel
        rw [hYeval (m₁ + m₂) (c₁ + c₂) (w₁ + w₂) h12, smul_add, hadd_y]
        abel
      map_smul' := fun s m => by
        obtain ⟨c, w, hm⟩ := hrep_exists m
        rw [hYeval m c w hm]
        have hsm : s • m = (s • c).sum (fun α r => r • e α) + X.1 (s • w) := by
          rw [hm, smul_add, map_smul, Finsupp.sum, Finset.smul_sum, Finsupp.sum]
          have hsupp : (s • c).support ⊆ c.support := Finsupp.support_smul
          rw [Finset.sum_subset hsupp]
          · congr 1
            refine Finset.sum_congr rfl fun α _ => ?_
            simp [mul_smul]
          · intro α _ hnot
            have hs0 : (s • c) α = 0 := Finsupp.notMem_support_iff.mp hnot
            rw [hs0, zero_smul]
        rw [hYeval (s • m) (s • c) (s • w) hsm, smul_comm π s w, smul_add]
        congr 1
        rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
        have hsupp : (s • c).support ⊆ c.support := Finsupp.support_smul
        rw [Finset.sum_subset hsupp]
        · refine Finset.sum_congr rfl fun α _ => ?_
          simp [mul_smul]
        · intro α _ hnot
          have hs0 : (s • c) α = 0 := Finsupp.notMem_support_iff.mp hnot
          rw [hs0, zero_smul] }
  refine ⟨Y, ?_, ?_⟩
  · apply LinearMap.ext
    intro m
    obtain ⟨c, w, hm⟩ := hrep_exists m
    change X.1 (Yfun m) = π • m
    rw [hYeval m c w hm, map_add, map_smul, Finsupp.sum, map_sum, hm, smul_add, Finsupp.sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, hy, smul_comm]
  · apply LinearMap.ext
    intro w
    change Yfun (X.1 w) = π • w
    have h0 : X.1 w = (0 : ι →₀ R).sum (fun α r => r • e α) + X.1 w := by simp
    rw [hYeval (X.1 w) 0 w h0]
    simp

lemma card_vecSpace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Finite K] [Finite V] :
    Nat.card V = (Nat.card K) ^ Module.finrank K V := by
  have _ : Fintype K := Fintype.ofFinite K
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Module.Finite K V := Module.Finite.of_finite
  let B := Module.finBasis K V
  have e : V ≃ (Fin (Module.finrank K V) → K) := B.equivFun.toEquiv
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

lemma card_linearMap_vecSpace {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Finite K] [Finite V] [Finite W] :
    Nat.card (V →ₗ[K] W) = (Nat.card K) ^ (Module.finrank K V * Module.finrank K W) := by
  have _ : Fintype K := Fintype.ofFinite K
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype W := Fintype.ofFinite W
  have _ : Module.Finite K V := Module.Finite.of_finite
  have _ : Module.Finite K W := Module.Finite.of_finite
  let BV := Module.finBasis K V
  let e : (V →ₗ[K] W) ≃ (Fin (Module.finrank K V) → W) := (BV.constr K).symm.toEquiv
  rw [Nat.card_congr e, Nat.card_fun, card_vecSpace (K := K) (V := W), Nat.card_fin,
    ← pow_mul, mul_comm]

lemma card_eq_quot_mul_sub {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) :
    Nat.card M = Nat.card (M ⧸ S) * Nat.card S := by
  obtain ⟨e⟩ := card_eq_card_target_mul_ker S.mkQ.toAddMonoidHom (Submodule.mkQ_surjective S)
  let ek : S.mkQ.toAddMonoidHom.ker ≃ S :=
    { toFun := fun x => ⟨x.1, (Submodule.Quotient.mk_eq_zero S).mp x.2⟩
      invFun := fun x => ⟨x.1, (Submodule.Quotient.mk_eq_zero S).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr ek]

noncomputable def kerFinrank {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) [AddCommGroup M] [Module R M]
    (K : Submodule R M) (hK : ∀ x ∈ K, π • x = 0) : ℕ :=
  let _ : Module (Res R) K := resModule hπ (fun x => Subtype.ext (hK x.1 x.2))
  Module.finrank (Res R) K

lemma card_partner_fiber {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 1 < q) (hR : Nat.card (Res R) = q)
    [AddCommGroup M] [Module R M] [Finite M] (X : GoodEnd π M) :
    Nat.card {Y : Module.End R M // X.1 * Y = π • 1 ∧ Y * X.1 = π • 1} =
      q ^ (kerFinrank hπ (LinearMap.ker X.1) (fun x hx => X.2.2 x hx) ^ 2) := by
  classical
  have _ : Finite (Res R) := Nat.finite_of_card_ne_zero (hR.trans_ne (by omega))
  let K := LinearMap.ker X.1
  let L := LinearMap.range X.1
  let Q := M ⧸ L
  have _ : Finite Q := Finite.of_surjective L.mkQ (Submodule.mkQ_surjective L)
  have hK_ann : ∀ x : K, π • x = 0 := fun x => Subtype.ext (X.2.2 x.1 x.2)
  have hQ_ann : ∀ z : Q, π • z = 0 := by
    intro z
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective L z
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero L).mpr (X.2.1 m)
  let _ : Module (Res R) K := resModule hπ hK_ann
  let _ : Module (Res R) Q := resModule hπ hQ_ann
  have _ : IsScalarTower R (Res R) K := resModule_isScalarTower hπ hK_ann
  have _ : IsScalarTower R (Res R) Q := resModule_isScalarTower hπ hQ_ann
  obtain ⟨Y₀, hY₀1, hY₀2⟩ := exists_partner hπ X
  let eShift : {Y : Module.End R M // X.1 * Y = π • 1 ∧ Y * X.1 = π • 1} ≃
      {Δ : Module.End R M // X.1 * Δ = 0 ∧ Δ * X.1 = 0} :=
    { toFun := fun Y => ⟨Y.1 - Y₀, by
        constructor
        · rw [mul_sub, Y.2.1, hY₀1, sub_self]
        · rw [sub_mul, Y.2.2, hY₀2, sub_self]⟩
      invFun := fun Δ => ⟨Y₀ + Δ.1, by
        constructor
        · rw [mul_add, hY₀1, Δ.2.1, add_zero]
        · rw [add_mul, hY₀2, Δ.2.2, add_zero]⟩
      left_inv := fun Y => Subtype.ext (add_sub_cancel _ _)
      right_inv := fun Δ => Subtype.ext (add_sub_cancel_left _ _) }
  let eHomR : {Δ : Module.End R M // X.1 * Δ = 0 ∧ Δ * X.1 = 0} ≃ (Q →ₗ[R] K) :=
    { toFun := fun Δ =>
        Submodule.liftQ L
          (Δ.1.codRestrict K fun m => by
            rw [LinearMap.mem_ker]
            have := LinearMap.congr_fun Δ.2.1 m
            simpa using this)
          (by
            intro m hm
            obtain ⟨w, rfl⟩ := hm
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            have := LinearMap.congr_fun Δ.2.2 w
            simpa using this)
      invFun := fun f =>
        ⟨K.subtype.comp (f.comp L.mkQ), by
          constructor
          · apply LinearMap.ext; intro m
            change X.1 (f (L.mkQ m)).1 = 0
            exact (f (L.mkQ m)).2
          · apply LinearMap.ext; intro m
            change (f (L.mkQ (X.1 m))).1 = 0
            have h0 : L.mkQ (X.1 m) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr ⟨m, rfl⟩
            rw [h0, map_zero]
            rfl⟩
      left_inv := fun Δ => by
        apply Subtype.ext
        apply LinearMap.ext; intro m
        rfl
      right_inv := fun f => by
        apply LinearMap.ext; intro z
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective L z
        apply Subtype.ext
        rfl }
  let eHomRes : (Q →ₗ[R] K) ≃ (Q →ₗ[Res R] K) :=
    { toFun := fun f =>
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun a z => by
            obtain ⟨r, rfl⟩ := residue_surjective a
            change f ((IsLocalRing.residue R r) • z) = (IsLocalRing.residue R r) • f z
            rw [resModule_smul_mk, resModule_smul_mk, f.map_smul] }
      invFun := fun g =>
        { toFun := g
          map_add' := g.map_add
          map_smul' := fun r z => by
            change g (r • z) = r • g z
            rw [← resModule_smul_mk hπ hQ_ann, g.map_smul, resModule_smul_mk] }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_eq : Nat.card Q = Nat.card K := by
    have h1 : Nat.card M = Nat.card (M ⧸ K) * Nat.card K := card_eq_quot_mul_sub K
    have h2 : Nat.card M = Nat.card Q * Nat.card L := card_eq_quot_mul_sub L
    have h3 : Nat.card (M ⧸ K) = Nat.card L :=
      Nat.card_congr (LinearMap.quotKerEquivRange X.1).toEquiv
    have hLpos : 0 < Nat.card L := Nat.card_pos
    rw [h3, mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_right hLpos (h2.symm.trans h1)
  have hrank_eq : Module.finrank (Res R) Q = Module.finrank (Res R) K := by
    rw [card_vecSpace (K := Res R) (V := Q), card_vecSpace (K := Res R) (V := K), hR] at hcard_eq
    exact Nat.pow_right_injective hq hcard_eq
  rw [Nat.card_congr (eShift.trans (eHomR.trans eHomRes)),
    card_linearMap_vecSpace (K := Res R) (V := Q) (W := K), hR, hrank_eq, ← sq]
  rfl

lemma card_pairs_eq_sum_goodEnd {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 1 < q) (hR : Nat.card (Res R) = q)
    [AddCommGroup M] [Module R M] [Finite M] [Fintype (GoodEnd π M)] :
    Nat.card {xy : Module.End R M × Module.End R M //
      xy.1 * xy.2 = π • 1 ∧ xy.2 * xy.1 = π • 1} =
      ∑ X : GoodEnd π M,
        q ^ (kerFinrank hπ (LinearMap.ker X.1) (fun x hx => X.2.2 x (LinearMap.mem_ker.mp hx)) ^ 2) := by
  classical
  have _ : Finite (Module.End R M) :=
    Finite.of_injective (fun f : Module.End R M => (f : M → M)) DFunLike.coe_injective
  let e : {xy : Module.End R M × Module.End R M // xy.1 * xy.2 = π • 1 ∧ xy.2 * xy.1 = π • 1} ≃
      Σ X : GoodEnd π M, {Y : Module.End R M // X.1 * Y = π • 1 ∧ Y * X.1 = π • 1} :=
    { toFun := fun p =>
        ⟨⟨p.1.1, fun m => ⟨p.1.2 m, by have := LinearMap.congr_fun p.2.1 m; simpa using this⟩,
          fun x hx => by have := LinearMap.congr_fun p.2.2 x; simp [hx] at this; exact this.symm⟩,
         ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun X _ => ?_
  exact card_partner_fiber hπ hq hR X

/-! ### Section 3: Decomposition of GoodEnd over (K, L) and (M ⧸ K) ≃ₗ[R] L -/

abbrev SocleSub {R : Type*} [CommRing R] (π : R) (M : Type*) [AddCommGroup M] [Module R M] :=
  {K : Submodule R M // ∀ x ∈ K, π • x = 0}

abbrev CosocleSub {R : Type*} [CommRing R] (π : R) (M : Type*) [AddCommGroup M] [Module R M] :=
  {L : Submodule R M // ∀ m : M, π • m ∈ L}

private lemma linearEquiv_heq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {K₁ K₂ L₁ L₂ : Submodule R M} (hK : K₁ = K₂) (hL : L₁ = L₂)
    (e₁ : (M ⧸ K₁) ≃ₗ[R] L₁) (e₂ : (M ⧸ K₂) ≃ₗ[R] L₂)
    (hval : ∀ m : M, (e₁ (K₁.mkQ m)).1 = (e₂ (K₂.mkQ m)).1) :
    HEq e₁ e₂ := by
  subst hK
  subst hL
  rw [heq_eq_eq]
  apply LinearEquiv.ext
  intro z
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective K₁ z
  exact Subtype.ext (hval m)

noncomputable def goodEndEquivSigma {R M : Type*} [CommRing R] (π : R)
    [AddCommGroup M] [Module R M] :
    GoodEnd π M ≃ Σ p : SocleSub π M × CosocleSub π M, ((M ⧸ p.1.1) ≃ₗ[R] p.2.1) where
  toFun X :=
    ⟨(⟨LinearMap.ker X.1, fun x hx => X.2.2 x hx⟩,
      ⟨LinearMap.range X.1, fun m => X.2.1 m⟩),
     LinearMap.quotKerEquivRange X.1⟩
  invFun s :=
    let K := s.1.1.1
    let L := s.1.2.1
    let e := s.2
    let f : Module.End R M := L.subtype.comp (e.toLinearMap.comp K.mkQ)
    ⟨f,
      fun m => by
        obtain ⟨z, hz⟩ := e.surjective ⟨π • m, s.1.2.2 m⟩
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective K z
        exact ⟨w, congrArg Subtype.val hz⟩,
      fun x hx => by
        have h0 : e (K.mkQ x) = 0 := Subtype.ext hx
        have hmk0 : K.mkQ x = 0 := e.injective (h0.trans (map_zero e).symm)
        exact s.1.1.2 x ((Submodule.Quotient.mk_eq_zero K).mp hmk0)⟩
  left_inv X := by
    apply Subtype.ext
    apply LinearMap.ext
    intro m
    rfl
  right_inv s := by
    rcases s with ⟨⟨⟨K, hK⟩, ⟨L, hL⟩⟩, e⟩
    let f : Module.End R M := L.subtype.comp (e.toLinearMap.comp K.mkQ)
    have hker : LinearMap.ker f = K := by
      ext x
      simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        ZeroMemClass.coe_eq_zero, LinearEquiv.coe_coe, map_eq_zero_iff e e.injective,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hrange : LinearMap.range f = L := by
      ext y
      simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, Submodule.mkQ_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact (e (Submodule.Quotient.mk x)).2
      · intro hy
        obtain ⟨z, hz⟩ := e.surjective ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective K z
        exact ⟨x, congrArg Subtype.val hz⟩
    have hp : (⟨LinearMap.ker f, fun x hx => (by
        have h0 : e (K.mkQ x) = 0 := Subtype.ext hx
        have hmk0 : K.mkQ x = 0 := e.injective (h0.trans (map_zero e).symm)
        exact hK x ((Submodule.Quotient.mk_eq_zero K).mp hmk0))⟩,
      ⟨LinearMap.range f, fun m => by
        obtain ⟨z, hz⟩ := e.surjective ⟨π • m, hL m⟩
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective K z
        exact ⟨w, congrArg Subtype.val hz⟩⟩) =
      ((⟨K, hK⟩, ⟨L, hL⟩) : SocleSub π M × CosocleSub π M) :=
      Prod.ext (Subtype.ext hker) (Subtype.ext hrange)
    refine Sigma.ext hp ?_
    exact linearEquiv_heq hker hrange (LinearMap.quotKerEquivRange f) e fun m => rfl

/-! ### Section 4: Coordinate flags, jump profiles, splitting theorems, and uniqueness -/

open Classical in
noncomputable def liftRes {R : Type*} [CommRing R] [IsLocalRing R] (a : Res R) : R :=
  if a = 0 then 0 else Classical.choose (residue_surjective a)

open Classical in
lemma liftRes_zero {R : Type*} [CommRing R] [IsLocalRing R] : liftRes (0 : Res R) = 0 :=
  if_pos rfl

open Classical in
lemma residue_liftRes {R : Type*} [CommRing R] [IsLocalRing R] (a : Res R) :
    IsLocalRing.residue R (liftRes a) = a := by
  by_cases ha : a = 0
  · subst ha; rw [liftRes_zero, map_zero]
  · unfold liftRes
    rw [if_neg ha]
    exact Classical.choose_spec (residue_surjective a)

lemma finite_expModule {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) : Finite (ExpModule π e) := by
  have : ∀ i : Fin ℓ, Finite (UniformizerQuotient π (e i)) :=
    fun i => (card_uniformizerQuotient hπ hq hR (e i)).1
  exact Pi.finite

lemma card_pi_torsion_expModule {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (μ : Fin ℓ → ℕ) (a : ℕ) :
    Nat.card {x : ExpModule π μ // π ^ a • x = 0} = q ^ (∑ i : Fin ℓ, min (μ i) a) := by
  let e : {x : ExpModule π μ // π ^ a • x = 0} ≃
      ((i : Fin ℓ) → {y : UniformizerQuotient π (μ i) // π ^ a • y = 0}) :=
    { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, funext fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp_rw [card_pi_torsion hπ hq hR, Finset.prod_pow_eq_pow_sum]

def expGen {R : Type*} [CommRing R] (π : R) {ℓ : ℕ} (e : Fin ℓ → ℕ) (i : Fin ℓ) :
    ExpModule π e :=
  Pi.single i (1 : UniformizerQuotient π (e i))

noncomputable def cyclicMap {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (π : R) (m : ℕ) (v : N) (hv : π ^ m • v = 0) :
    UniformizerQuotient π m →ₗ[R] N :=
  Submodule.liftQ (Ideal.span {π ^ m}) (LinearMap.toSpanSingleton R N v) (by
    intro r hr
    rw [Ideal.mem_span_singleton] at hr
    rw [LinearMap.mem_ker]
    obtain ⟨c, rfl⟩ := hr
    change (π ^ m * c) • v = 0
    rw [mul_comm, mul_smul, hv, smul_zero])

lemma cyclicMap_mk {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (π : R) (m : ℕ) (v : N) (hv : π ^ m • v = 0) (r : R) :
    cyclicMap π m v hv (Ideal.Quotient.mk (Ideal.span {π ^ m}) r) = r • v := rfl

noncomputable def expLinearMap {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (π : R) {ℓ : ℕ} (e : Fin ℓ → ℕ) (v : Fin ℓ → N) (hv : ∀ i, π ^ (e i) • v i = 0) :
    ExpModule π e →ₗ[R] N :=
  ∑ i : Fin ℓ, (cyclicMap π (e i) (v i) (hv i)).comp (LinearMap.proj i)

lemma expLinearMap_apply {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (π : R) {ℓ : ℕ} (e : Fin ℓ → ℕ) (v : Fin ℓ → N) (hv : ∀ i, π ^ (e i) • v i = 0)
    (x : ExpModule π e) :
    expLinearMap π e v hv x = ∑ i : Fin ℓ, cyclicMap π (e i) (v i) (hv i) (x i) := by
  simp [expLinearMap]

lemma expLinearMap_mk {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (π : R) {ℓ : ℕ} (e : Fin ℓ → ℕ) (v : Fin ℓ → N) (hv : ∀ i, π ^ (e i) • v i = 0)
    (r : Fin ℓ → R) :
    expLinearMap π e v hv (fun i => Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r i)) =
      ∑ i : Fin ℓ, r i • v i := by
  rw [expLinearMap_apply]
  rfl

lemma expLinearMap_gen {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (π : R) {ℓ : ℕ} (e : Fin ℓ → ℕ) (v : Fin ℓ → N) (hv : ∀ i, π ^ (e i) • v i = 0)
    (j : Fin ℓ) :
    expLinearMap π e v hv (expGen π e j) = v j := by
  rw [expLinearMap_apply]
  rw [Finset.sum_eq_single j]
  · simp only [expGen, Pi.single_eq_same]
    have h1 : (1 : UniformizerQuotient π (e j)) = Ideal.Quotient.mk (Ideal.span {π ^ (e j)}) 1 := rfl
    rw [h1, cyclicMap_mk, one_smul]
  · intro i _ hij
    simp [expGen, Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma pi_pow_annihilates_expModule {R : Type*} [CommRing R] (π : R) {ℓ : ℕ} (e : Fin ℓ → ℕ)
    {P : ℕ} (hP : ∀ i, e i ≤ P) (x : ExpModule π e) :
    π ^ P • x = 0 := by
  funext i
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
  change π ^ P • x i = 0
  rw [← hr]
  change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ P * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact dvd_mul_of_dvd_left (pow_dvd_pow π (hP i)) r

/-! #### Combinatorial level indexing and muPart -/

def levelMult {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin ℓ => e i = m)).card

def posInLevel {ℓ : ℕ} (e : Fin ℓ → ℕ) (i : Fin ℓ) : ℕ :=
  (Finset.univ.filter (fun i' : Fin ℓ => e i' = e i ∧ i' < i)).card

def ValidProfile {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ) (d : Fin P → ℕ) : Prop :=
  ∀ j : Fin P, d j ≤ levelMult e (j.1 + 1)

def muPart {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ) (d : Fin P → ℕ) (i : Fin ℓ) : ℕ :=
  if h : e i - 1 < P then
    if posInLevel e i < d ⟨e i - 1, h⟩ then e i - 1 else e i
  else e i

lemma posInLevel_lt_levelMult {ℓ : ℕ} (e : Fin ℓ → ℕ) (i : Fin ℓ) :
    posInLevel e i < levelMult e (e i) := by
  unfold posInLevel levelMult
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  · have hi : i ∈ Finset.univ.filter (fun x : Fin ℓ => e x = e i) := by simp
    rw [← heq] at hi
    simp at hi

lemma posInLevel_strictMono {ℓ : ℕ} (e : Fin ℓ → ℕ) {i₁ i₂ : Fin ℓ}
    (heq : e i₁ = e i₂) (hlt : i₁ < i₂) :
    posInLevel e i₁ < posInLevel e i₂ := by
  unfold posInLevel
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1.trans heq, hx.2.trans hlt⟩
  · have hi : i₁ ∈ Finset.univ.filter (fun x : Fin ℓ => e x = e i₂ ∧ x < i₂) := by
      simp [heq, hlt]
    rw [← h] at hi
    simp at hi

lemma posInLevel_injOn_level {ℓ : ℕ} (e : Fin ℓ → ℕ) {i₁ i₂ : Fin ℓ}
    (heq : e i₁ = e i₂) (hp : posInLevel e i₁ = posInLevel e i₂) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with h | h | h
  · exact absurd hp (ne_of_lt (posInLevel_strictMono e heq h))
  · exact h
  · exact absurd hp.symm (ne_of_lt (posInLevel_strictMono e heq.symm h))

lemma posInLevel_bijective_level {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    Function.Bijective (fun i : {i : Fin ℓ // e i = m} =>
      (⟨posInLevel e i.1, by simpa only [i.2] using posInLevel_lt_levelMult e i.1⟩ :
        Fin (levelMult e m))) := by
  have hinj : Function.Injective (fun i : {i : Fin ℓ // e i = m} =>
      (⟨posInLevel e i.1, by simpa only [i.2] using posInLevel_lt_levelMult e i.1⟩ :
        Fin (levelMult e m))) := by
    intro a b hab
    apply Subtype.ext
    exact posInLevel_injOn_level e (a.2.trans b.2.symm) (congrArg Fin.val hab)
  have hcard : Fintype.card {i : Fin ℓ // e i = m} = Fintype.card (Fin (levelMult e m)) := by
    rw [Fintype.card_fin, Fintype.card_subtype]
    rfl
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

lemma card_level_lt {ℓ : ℕ} (e : Fin ℓ → ℕ) (m d : ℕ) (hd : d ≤ levelMult e m) :
    (Finset.univ.filter (fun i : Fin ℓ => e i = m ∧ posInLevel e i < d)).card = d := by
  let f : {i : Fin ℓ // e i = m} ≃ Fin (levelMult e m) :=
    Equiv.ofBijective _ (posInLevel_bijective_level e m)
  let g : {i : Fin ℓ // e i = m ∧ posInLevel e i < d} ≃ Fin d :=
    { toFun := fun x => ⟨posInLevel e x.1, x.2.2⟩
      invFun := fun k =>
        let y := f.symm ⟨k.1, lt_of_lt_of_le k.2 hd⟩
        ⟨y.1, y.2, by
          have hy := f.apply_symm_apply ⟨k.1, lt_of_lt_of_le k.2 hd⟩
          have hval : posInLevel e y.1 = k.1 := congrArg Fin.val hy
          rw [hval]; exact k.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        have h2 : f.symm ⟨posInLevel e x.1, lt_of_lt_of_le x.2.2 hd⟩ = ⟨x.1, x.2.1⟩ := by
          apply f.injective
          rw [f.apply_symm_apply]
          exact Fin.ext rfl
        exact congrArg Subtype.val h2
      right_inv := fun k => by
        apply Fin.ext
        dsimp only
        have hy := f.apply_symm_apply ⟨k.1, lt_of_lt_of_le k.2 hd⟩
        exact congrArg Fin.val hy }
  have h1 : (Finset.univ.filter (fun i : Fin ℓ => e i = m ∧ posInLevel e i < d)).card =
      Fintype.card {i : Fin ℓ // e i = m ∧ posInLevel e i < d} := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr g, Fintype.card_fin]

lemma muPart_le {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ) (d : Fin P → ℕ) (i : Fin ℓ) :
    muPart e P d i ≤ e i := by
  unfold muPart
  split_ifs <;> omega

/-! #### Coordinate flags and jump profiles over any field K -/

def socleFlag (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    Submodule K (Fin ℓ → K) where
  carrier := {c | ∀ i, e i < m → c i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun s _ ha i hi => by simp [ha i hi]

noncomputable def socleJump (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ)
    (W : Submodule K (Fin ℓ → K)) (j : Fin P) : ℕ :=
  Module.finrank K ↥(W ⊓ socleFlag K e (j.1 + 1)) -
    Module.finrank K ↥(W ⊓ socleFlag K e (j.1 + 2))

def cosocleFlag (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    Submodule K (Fin ℓ → K) where
  carrier := {c | ∀ i, m < e i → c i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun s _ ha i hi => by simp [ha i hi]

noncomputable def cosocleJump (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ)
    (W : Submodule K (Fin ℓ → K)) (j : Fin P) : ℕ :=
  levelMult e (j.1 + 1) -
    (Module.finrank K ↥(W ⊓ cosocleFlag K e (j.1 + 1)) -
      Module.finrank K ↥(W ⊓ cosocleFlag K e j.1))

lemma exists_sub_compl {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {U W : Submodule K V} (h : U ≤ W) :
    ∃ A : Submodule K V, A ≤ W ∧ A ⊓ U = ⊥ ∧ A ⊔ U = W := by
  let U' : Submodule K W := U.comap W.subtype
  obtain ⟨A', hA'⟩ := Submodule.exists_isCompl U'
  refine ⟨A'.map W.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rw [eq_bot_iff]
    rintro v ⟨⟨x, hxA', rfl⟩, hxU⟩
    have hx : x ∈ A' ⊓ U' := ⟨hxA', hxU⟩
    rw [hA'.symm.inf_eq_bot, Submodule.mem_bot] at hx
    simp [hx]
  · refine le_antisymm (sup_le (by rintro _ ⟨x, _, rfl⟩; exact x.2) h) ?_
    intro w hw
    have hmem : (⟨w, hw⟩ : W) ∈ A' ⊔ U' := by rw [hA'.symm.sup_eq_top]; trivial
    obtain ⟨a, ha, u, hu, heq⟩ := Submodule.mem_sup.mp hmem
    have hval : a.1 + u.1 = w := congrArg Subtype.val heq
    rw [← hval]
    exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ hu

lemma finrank_socleFlag (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    Module.finrank K ↥(socleFlag K e m) =
      (Finset.univ.filter (fun i : Fin ℓ => m ≤ e i)).card := by
  classical
  let eqv : ↥(socleFlag K e m) ≃ₗ[K] ({i : Fin ℓ // m ≤ e i} → K) :=
    { toFun := fun x i => x.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun i => if h : m ≤ e i then f ⟨i, h⟩ else 0, by
        intro i hi
        dsimp only
        rw [dif_neg (not_le_of_gt hi)]⟩
      left_inv := fun x => by
        apply Subtype.ext; funext i
        by_cases h : m ≤ e i
        · simp [h]
        · simp [h, x.2 i (lt_of_not_ge h)]
      right_inv := fun f => by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [LinearEquiv.finrank_eq eqv, Module.finrank_pi, Fintype.card_subtype]

lemma finrank_socleFlag_diff (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    Module.finrank K ↥(socleFlag K e m) - Module.finrank K ↥(socleFlag K e (m + 1)) =
      levelMult e m := by
  rw [finrank_socleFlag, finrank_socleFlag, levelMult]
  have hpart : Finset.univ.filter (fun i : Fin ℓ => m ≤ e i) =
      Finset.univ.filter (fun i : Fin ℓ => e i = m) ∪
      Finset.univ.filter (fun i : Fin ℓ => m + 1 ≤ e i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin ℓ => e i = m))
      (Finset.univ.filter (fun i : Fin ℓ => m + 1 ≤ e i)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  omega

lemma finrank_cosocleFlag (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    Module.finrank K ↥(cosocleFlag K e m) =
      (Finset.univ.filter (fun i : Fin ℓ => e i ≤ m)).card := by
  classical
  let eqv : ↥(cosocleFlag K e m) ≃ₗ[K] ({i : Fin ℓ // e i ≤ m} → K) :=
    { toFun := fun x i => x.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun i => if h : e i ≤ m then f ⟨i, h⟩ else 0, by
        intro i hi
        dsimp only
        rw [dif_neg (not_le_of_gt hi)]⟩
      left_inv := fun x => by
        apply Subtype.ext; funext i
        by_cases h : e i ≤ m
        · simp [h]
        · simp [h, x.2 i (lt_of_not_ge h)]
      right_inv := fun f => by
        funext ⟨i, hi⟩
        simp [hi] }
  rw [LinearEquiv.finrank_eq eqv, Module.finrank_pi, Fintype.card_subtype]

lemma finrank_cosocleFlag_diff (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    Module.finrank K ↥(cosocleFlag K e (m + 1)) - Module.finrank K ↥(cosocleFlag K e m) =
      levelMult e (m + 1) := by
  rw [finrank_cosocleFlag, finrank_cosocleFlag, levelMult]
  have hpart : Finset.univ.filter (fun i : Fin ℓ => e i ≤ m + 1) =
      Finset.univ.filter (fun i : Fin ℓ => e i = m + 1) ∪
      Finset.univ.filter (fun i : Fin ℓ => e i ≤ m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin ℓ => e i = m + 1))
      (Finset.univ.filter (fun i : Fin ℓ => e i ≤ m)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  omega

lemma finrank_inter_diff_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (W F₁ F₂ : Submodule K V) (hF : F₁ ≤ F₂) :
    Module.finrank K ↥(W ⊓ F₂) - Module.finrank K ↥(W ⊓ F₁) ≤
      Module.finrank K ↥F₂ - Module.finrank K ↥F₁ := by
  have h1 : W ⊓ F₁ ≤ W ⊓ F₂ := inf_le_inf_left W hF
  have hle1 : Module.finrank K ↥(W ⊓ F₁) ≤ Module.finrank K ↥(W ⊓ F₂) := Submodule.finrank_mono h1
  have hleF : Module.finrank K ↥F₁ ≤ Module.finrank K ↥F₂ := Submodule.finrank_mono hF
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ F₂) F₁
  have hinf : (W ⊓ F₂) ⊓ F₁ = W ⊓ F₁ := by
    rw [inf_assoc, inf_eq_right.mpr hF]
  have hsup : (W ⊓ F₂) ⊔ F₁ ≤ F₂ := sup_le inf_le_right hF
  have hsup_le : Module.finrank K ↥((W ⊓ F₂) ⊔ F₁) ≤ Module.finrank K ↥F₂ :=
    Submodule.finrank_mono hsup
  rw [hinf] at hmod
  omega

lemma socleJump_valid (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ)
    (W : Submodule K (Fin ℓ → K)) :
    ValidProfile e P (socleJump K e P W) := by
  intro j
  unfold socleJump
  have hF : socleFlag K e (j.1 + 2) ≤ socleFlag K e (j.1 + 1) := by
    intro c hc i hi; exact hc i (by omega)
  calc
    Module.finrank K ↥(W ⊓ socleFlag K e (j.1 + 1)) -
        Module.finrank K ↥(W ⊓ socleFlag K e (j.1 + 2)) ≤
      Module.finrank K ↥(socleFlag K e (j.1 + 1)) -
        Module.finrank K ↥(socleFlag K e (j.1 + 2)) :=
      finrank_inter_diff_le W _ _ hF
    _ = levelMult e (j.1 + 1) := finrank_socleFlag_diff K e (j.1 + 1)

lemma cosocleJump_valid (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ)
    (W : Submodule K (Fin ℓ → K)) :
    ValidProfile e P (cosocleJump K e P W) := by
  intro j
  unfold cosocleJump
  exact Nat.sub_le _ _

lemma sum_socleJump (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ)
    (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P)
    (W : Submodule K (Fin ℓ → K)) :
    ∑ j : Fin P, socleJump K e P W j = Module.finrank K W := by
  have hmono : ∀ m : ℕ,
      Module.finrank K ↥(W ⊓ socleFlag K e (m + 1)) ≤ Module.finrank K ↥(W ⊓ socleFlag K e m) := by
    intro m
    exact Submodule.finrank_mono (inf_le_inf_left W fun c hc i hi => hc i (by omega))
  have htelesc : ∀ k : ℕ,
      ∑ j ∈ Finset.range k,
        (Module.finrank K ↥(W ⊓ socleFlag K e (j + 1)) -
          Module.finrank K ↥(W ⊓ socleFlag K e (j + 2))) =
      Module.finrank K ↥(W ⊓ socleFlag K e 1) -
        Module.finrank K ↥(W ⊓ socleFlag K e (k + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : Module.finrank K ↥(W ⊓ socleFlag K e (k + 2)) ≤
          Module.finrank K ↥(W ⊓ socleFlag K e (k + 1)) := hmono (k + 1)
      have h2 : Module.finrank K ↥(W ⊓ socleFlag K e (k + 1)) ≤
          Module.finrank K ↥(W ⊓ socleFlag K e 1) := by
        exact Submodule.finrank_mono (inf_le_inf_left W fun c hc i hi => hc i (by omega))
      have hk2 : Module.finrank K ↥(W ⊓ socleFlag K e (k + 1 + 1)) =
          Module.finrank K ↥(W ⊓ socleFlag K e (k + 2)) := rfl
      rw [hk2]
      omega
  have hsum_eq : ∑ j : Fin P, socleJump K e P W j =
      ∑ j ∈ Finset.range P,
        (Module.finrank K ↥(W ⊓ socleFlag K e (j + 1)) -
          Module.finrank K ↥(W ⊓ socleFlag K e (j + 2))) := by
    unfold socleJump
    exact Fin.sum_univ_eq_sum_range (fun j =>
      Module.finrank K ↥(W ⊓ socleFlag K e (j + 1)) -
        Module.finrank K ↥(W ⊓ socleFlag K e (j + 2))) P
  rw [hsum_eq, htelesc P]
  have htop : socleFlag K e 1 = ⊤ := by
    ext c; simp only [socleFlag, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
    intro i hi; exact absurd (he i) (not_lt_of_ge (Nat.le_of_lt_succ hi))
  have hbot : socleFlag K e (P + 1) = ⊥ := by
    ext c; simp only [socleFlag, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_bot]
    constructor
    · intro h; funext i; exact h i (Nat.lt_succ_of_le (hP i))
    · rintro rfl i _; rfl
  rw [htop, hbot, inf_top_eq, inf_bot_eq, finrank_bot, Nat.sub_zero]

/-! #### Flag-adapted basis existence (Socle & Cosocle) -/

lemma exists_socle_flag_basis (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ)
    (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P)
    (W : Submodule K (Fin ℓ → K)) :
    ∃ w : Fin ℓ → (Fin ℓ → K),
      (∀ i, w i ∈ socleFlag K e (e i)) ∧
      LinearIndependent K w ∧
      (∀ c : Fin ℓ → K, (∑ i, c i • w i) ∈ W ↔
        ∀ i, ∀ h : e i - 1 < P, socleJump K e P W ⟨e i - 1, h⟩ ≤ posInLevel e i → c i = 0) := by
  classical
  have hA_ex : ∀ j : Fin P, ∃ A : Submodule K (Fin ℓ → K),
      A ≤ W ⊓ socleFlag K e (j.1 + 1) ∧
      A ⊓ (W ⊓ socleFlag K e (j.1 + 2)) = ⊥ ∧
      A ⊔ (W ⊓ socleFlag K e (j.1 + 2)) = W ⊓ socleFlag K e (j.1 + 1) := by
    intro j
    exact exists_sub_compl (inf_le_inf_left W fun c hc i hi => hc i (by omega))
  choose A hA_le hA_inf hA_sup using hA_ex
  have hA_infF : ∀ j : Fin P, A j ⊓ socleFlag K e (j.1 + 2) = ⊥ := by
    intro j
    rw [eq_bot_iff]
    intro x ⟨hxA, hxF⟩
    have hxW : x ∈ W := (hA_le j hxA).1
    have hx : x ∈ A j ⊓ (W ⊓ socleFlag K e (j.1 + 2)) := ⟨hxA, hxW, hxF⟩
    rwa [hA_inf j] at hx
  have hA_rank : ∀ j : Fin P, Module.finrank K ↥(A j) = socleJump K e P W j := by
    intro j
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A j) (W ⊓ socleFlag K e (j.1 + 2))
    rw [hA_sup j, hA_inf j, finrank_bot, add_zero] at hmod
    unfold socleJump
    omega
  have hB_ex : ∀ j : Fin P, ∃ B : Submodule K (Fin ℓ → K),
      B ≤ socleFlag K e (j.1 + 1) ∧
      B ⊓ (A j ⊔ socleFlag K e (j.1 + 2)) = ⊥ ∧
      B ⊔ (A j ⊔ socleFlag K e (j.1 + 2)) = socleFlag K e (j.1 + 1) := by
    intro j
    refine exists_sub_compl (sup_le ?_ ?_)
    · exact le_trans (hA_le j) inf_le_right
    · intro c hc i hi; exact hc i (by omega)
  choose B hB_le hB_inf hB_sup using hB_ex
  have hB_rank : ∀ j : Fin P,
      Module.finrank K ↥(B j) = levelMult e (j.1 + 1) - socleJump K e P W j := by
    intro j
    have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq (A j) (socleFlag K e (j.1 + 2))
    rw [hA_infF j, finrank_bot, add_zero, hA_rank j] at hmod1
    have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (B j) (A j ⊔ socleFlag K e (j.1 + 2))
    rw [hB_sup j, hB_inf j, finrank_bot, add_zero] at hmod2
    have hdiff : Module.finrank K ↥(socleFlag K e (j.1 + 1)) -
        Module.finrank K ↥(socleFlag K e (j.1 + 2)) = levelMult e (j.1 + 1) :=
      finrank_socleFlag_diff K e (j.1 + 1)
    omega
  have hAB_inf : ∀ j : Fin P, A j ⊓ B j = ⊥ := by
    intro j
    rw [eq_bot_iff]
    intro x ⟨hxA, hxB⟩
    have hx : x ∈ B j ⊓ (A j ⊔ socleFlag K e (j.1 + 2)) := ⟨hxB, Submodule.mem_sup_left hxA⟩
    rwa [hB_inf j] at hx
  have hAB_infF : ∀ j : Fin P, (A j ⊔ B j) ⊓ socleFlag K e (j.1 + 2) = ⊥ := by
    intro j
    rw [eq_bot_iff]
    intro x ⟨hxAB, hxF⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxAB
    have hb_mem : b ∈ A j ⊔ socleFlag K e (j.1 + 2) := by
      have : b = (-a) + (a + b) := by abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.neg_mem _ ha) hxF
    have hb0 : b = 0 := by
      have : b ∈ B j ⊓ (A j ⊔ socleFlag K e (j.1 + 2)) := ⟨hb, hb_mem⟩
      rw [hB_inf j, Submodule.mem_bot] at this
      exact this
    subst hb0
    rw [add_zero] at hxF ⊢
    have ha0 : a ∈ A j ⊓ socleFlag K e (j.1 + 2) := ⟨ha, hxF⟩
    rwa [hA_infF j] at ha0
  let α : (j : Fin P) → Module.Basis (Fin (socleJump K e P W j)) K ↥(A j) :=
    fun j => Module.finBasisOfFinrankEq K ↥(A j) (hA_rank j)
  let β : (j : Fin P) → Module.Basis (Fin (levelMult e (j.1 + 1) - socleJump K e P W j)) K ↥(B j) :=
    fun j => Module.finBasisOfFinrankEq K ↥(B j) (hB_rank j)
  have hj_lt : ∀ i : Fin ℓ, e i - 1 < P := fun i => by have := he i; have := hP i; omega
  have hj_eq : ∀ i : Fin ℓ, (⟨e i - 1, hj_lt i⟩ : Fin P).1 + 1 = e i := fun i => by
    have := he i; dsimp; omega
  let w : Fin ℓ → (Fin ℓ → K) := fun i =>
    let j : Fin P := ⟨e i - 1, hj_lt i⟩
    if h : posInLevel e i < socleJump K e P W j then
      (α j ⟨posInLevel e i, h⟩).1
    else
      (β j ⟨posInLevel e i - socleJump K e P W j, by
        have hlt := posInLevel_lt_levelMult e i
        have hjv : j.1 + 1 = e i := hj_eq i
        rw [← hjv] at hlt
        omega⟩).1
  have hwA : ∀ (i : Fin ℓ) (h : posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩),
      w i ∈ A ⟨e i - 1, hj_lt i⟩ := by
    intro i h
    simp only [w, h, ↓reduceDIte]
    exact (α ⟨e i - 1, hj_lt i⟩ ⟨posInLevel e i, h⟩).2
  have hwB : ∀ (i : Fin ℓ) (h : ¬ posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩),
      w i ∈ B ⟨e i - 1, hj_lt i⟩ := by
    intro i h
    simp only [w, h, ↓reduceDIte]
    exact (β ⟨e i - 1, hj_lt i⟩ _).2
  have hwF : ∀ i : Fin ℓ, w i ∈ socleFlag K e (e i) := by
    intro i
    rw [← hj_eq i]
    by_cases h : posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩
    · exact (hA_le _ (hwA i h)).2
    · exact hB_le _ (hwB i h)
  have hsumA_inj : ∀ (j : Fin P) (c : Fin ℓ → K),
      (∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ posInLevel e i < socleJump K e P W j),
        c i • w i) = 0 →
      ∀ i, e i = j.1 + 1 → posInLevel e i < socleJump K e P W j → c i = 0 := by
    intro j c hsum i hi hp
    let S := Finset.univ.filter (fun i' : Fin ℓ => e i' = j.1 + 1 ∧ posInLevel e i' < socleJump K e P W j)
    let g : Fin (socleJump K e P W j) → K := fun k =>
      ∑ i' ∈ S, if posInLevel e i' = k.1 then c i' else 0
    have hcomb : ∑ k : Fin (socleJump K e P W j), g k • α j k = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      simp_rw [SetLike.val_smul, g, Finset.sum_smul]
      rw [Finset.sum_comm]
      calc
        ∑ i' ∈ S, ∑ k : Fin (socleJump K e P W j),
            (if posInLevel e i' = k.1 then c i' else 0) • (α j k).1 =
          ∑ i' ∈ S, c i' • w i' := by
            refine Finset.sum_congr rfl fun i' hi' => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            have hj' : (⟨e i' - 1, hj_lt i'⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
            rw [Finset.sum_eq_single (⟨posInLevel e i', hi'.2⟩ : Fin (socleJump K e P W j))]
            · simp only [↓reduceIte, w]
              have hlt' : posInLevel e i' < socleJump K e P W ⟨e i' - 1, hj_lt i'⟩ := by
                rw [hj']; exact hi'.2
              rw [dif_pos hlt']
              congr 1
              generalize_proofs _ _
              cases hj'
              rfl
            · intro k _ hne
              have : posInLevel e i' ≠ k.1 := fun h => hne (Fin.ext h.symm)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
        _ = 0 := hsum
    have hg0 : ∀ k, g k = 0 := by
      have hli := (α j).linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hli g hcomb
    have hgi := hg0 ⟨posInLevel e i, hp⟩
    dsimp only [g] at hgi
    rw [Finset.sum_eq_single i] at hgi
    · simpa using hgi
    · intro i' hi' hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      have hneq : posInLevel e i' ≠ posInLevel e i :=
        fun h => hne (posInLevel_injOn_level e (hi'.1.trans hi.symm) h)
      simp [hneq]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hp⟩) hnot
  have hsumB_inj : ∀ (j : Fin P) (c : Fin ℓ → K),
      (∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ ¬ posInLevel e i < socleJump K e P W j),
        c i • w i) = 0 →
      ∀ i, e i = j.1 + 1 → ¬ posInLevel e i < socleJump K e P W j → c i = 0 := by
    intro j c hsum i hi hp
    let S := Finset.univ.filter (fun i' : Fin ℓ => e i' = j.1 + 1 ∧ ¬ posInLevel e i' < socleJump K e P W j)
    let g : Fin (levelMult e (j.1 + 1) - socleJump K e P W j) → K := fun k =>
      ∑ i' ∈ S, if posInLevel e i' - socleJump K e P W j = k.1 then c i' else 0
    have hcomb : ∑ k : Fin (levelMult e (j.1 + 1) - socleJump K e P W j), g k • β j k = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      simp_rw [SetLike.val_smul, g, Finset.sum_smul]
      rw [Finset.sum_comm]
      calc
        ∑ i' ∈ S, ∑ k : Fin (levelMult e (j.1 + 1) - socleJump K e P W j),
            (if posInLevel e i' - socleJump K e P W j = k.1 then c i' else 0) • (β j k).1 =
          ∑ i' ∈ S, c i' • w i' := by
            refine Finset.sum_congr rfl fun i' hi' => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            have hj' : (⟨e i' - 1, hj_lt i'⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
            have hk_lt : posInLevel e i' - socleJump K e P W j <
                levelMult e (j.1 + 1) - socleJump K e P W j := by
              have := posInLevel_lt_levelMult e i'
              rw [hi'.1] at this
              omega
            rw [Finset.sum_eq_single (⟨posInLevel e i' - socleJump K e P W j, hk_lt⟩)]
            · simp only [↓reduceIte, w]
              have hnot' : ¬ posInLevel e i' < socleJump K e P W ⟨e i' - 1, hj_lt i'⟩ := by
                rw [hj']; exact hi'.2
              rw [dif_neg hnot']
              congr 1
              generalize_proofs _ _
              cases hj'
              rfl
            · intro k _ hne
              have : posInLevel e i' - socleJump K e P W j ≠ k.1 := fun h => hne (Fin.ext h.symm)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
        _ = 0 := hsum
    have hg0 : ∀ k, g k = 0 := by
      have hli := (β j).linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hli g hcomb
    have hk_lt : posInLevel e i - socleJump K e P W j <
        levelMult e (j.1 + 1) - socleJump K e P W j := by
      have := posInLevel_lt_levelMult e i
      rw [hi] at this
      omega
    have hgi := hg0 ⟨posInLevel e i - socleJump K e P W j, hk_lt⟩
    dsimp only [g] at hgi
    rw [Finset.sum_eq_single i] at hgi
    · simpa using hgi
    · intro i' hi' hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      have hneq : posInLevel e i' - socleJump K e P W j ≠ posInLevel e i - socleJump K e P W j := by
        intro h
        have hpeq : posInLevel e i' = posInLevel e i := by omega
        exact hne (posInLevel_injOn_level e (hi'.1.trans hi.symm) hpeq)
      simp [hneq]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hp⟩) hnot
  refine ⟨w, hwF, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hind : ∀ k : ℕ, k ≤ P + 1 → ∀ i : Fin ℓ, e i < k → c i = 0 := by
      intro k
      induction k with
      | zero => intro _ i hi; omega
      | succ k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst hk0; intro i hi; have := he i; omega
        · have hkP : k - 1 < P := by omega
          let j : Fin P := ⟨k - 1, hkP⟩
          have hj1 : j.1 + 1 = k := by dsimp [j]; omega
          have hprev := ih (by omega)
          have hsplit : (∑ i ∈ Finset.univ.filter (fun i => e i = k), c i • w i) +
              (∑ i ∈ Finset.univ.filter (fun i => k + 1 ≤ e i), c i • w i) = 0 := by
            rw [← hc]
            have hunion : Finset.univ =
                (Finset.univ.filter (fun i : Fin ℓ => e i < k)) ∪
                ((Finset.univ.filter (fun i : Fin ℓ => e i = k)) ∪
                 (Finset.univ.filter (fun i : Fin ℓ => k + 1 ≤ e i))) := by
              ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
                true_iff]; omega
            have hd1 : Disjoint (Finset.univ.filter (fun i : Fin ℓ => e i < k))
                ((Finset.univ.filter (fun i : Fin ℓ => e i = k)) ∪
                 (Finset.univ.filter (fun i : Fin ℓ => k + 1 ≤ e i))) := by
              rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
              omega
            have hd2 : Disjoint (Finset.univ.filter (fun i : Fin ℓ => e i = k))
                (Finset.univ.filter (fun i : Fin ℓ => k + 1 ≤ e i)) := by
              rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              omega
            conv_rhs => rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2]
            have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => e i < k), c i • w i = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [hprev i hi, zero_smul]
            rw [hzero, zero_add]
          let sA := ∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ posInLevel e i < socleJump K e P W j),
            c i • w i
          let sB := ∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ ¬ posInLevel e i < socleJump K e P W j),
            c i • w i
          have hsAB : ∑ i ∈ Finset.univ.filter (fun i => e i = k), c i • w i = sA + sB := by
            rw [← hj1, ← Finset.sum_union]
            · congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              tauto
            · rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact h2.2 h1.2
          have hsA_mem : sA ∈ A j := by
            apply Submodule.sum_mem
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
            apply Submodule.smul_mem
            have hlt' : posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩ := by rw [hj']; exact hi.2
            have := hwA i hlt'
            rwa [hj'] at this
          have hsB_mem : sB ∈ B j := by
            apply Submodule.sum_mem
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
            apply Submodule.smul_mem
            have hnot' : ¬ posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩ := by rw [hj']; exact hi.2
            have := hwB i hnot'
            rwa [hj'] at this
          have htail_mem : (∑ i ∈ Finset.univ.filter (fun i => k + 1 ≤ e i), c i • w i) ∈
              socleFlag K e (j.1 + 2) := by
            apply Submodule.sum_mem
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            apply Submodule.smul_mem
            intro i' hi'
            exact hwF i i' (by omega)
          have hsAB0 : sA + sB = 0 := by
            rw [hsAB] at hsplit
            have hmemF : sA + sB ∈ socleFlag K e (j.1 + 2) := by
              have : sA + sB = -(∑ i ∈ Finset.univ.filter (fun i => k + 1 ≤ e i), c i • w i) :=
                eq_neg_of_add_eq_zero_left hsplit
              rw [this]
              exact Submodule.neg_mem _ htail_mem
            have hmem : sA + sB ∈ (A j ⊔ B j) ⊓ socleFlag K e (j.1 + 2) :=
              ⟨Submodule.add_mem_sup hsA_mem hsB_mem, hmemF⟩
            rwa [hAB_infF j, Submodule.mem_bot] at hmem
          have hsA0 : sA = 0 := by
            have : sA ∈ A j ⊓ B j := by
              refine ⟨hsA_mem, ?_⟩
              have : sA = -sB := eq_neg_of_add_eq_zero_left hsAB0
              rw [this]; exact Submodule.neg_mem _ hsB_mem
            rwa [hAB_inf j, Submodule.mem_bot] at this
          have hsB0 : sB = 0 := by rw [hsA0, zero_add] at hsAB0; exact hsAB0
          intro i hi
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heqk
          · exact hprev i hlt
          · by_cases hp : posInLevel e i < socleJump K e P W j
            · exact hsumA_inj j c hsA0 i (heqk.trans hj1.symm) hp
            · exact hsumB_inj j c hsB0 i (heqk.trans hj1.symm) hp
    intro i
    exact hind (P + 1) le_rfl i (Nat.lt_succ_of_le (hP i))
  · intro c
    constructor
    · intro hcW
      let cB : Fin ℓ → K := fun i =>
        if posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩ then 0 else c i
      have hA_in_W : (∑ i : Fin ℓ,
          (if posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩ then c i else 0) • w i) ∈ W := by
        apply Submodule.sum_mem
        intro i _
        split_ifs with h
        · exact Submodule.smul_mem W _ (hA_le _ (hwA i h)).1
        · rw [zero_smul]; exact W.zero_mem
      have hB_in_W : (∑ i : Fin ℓ, cB i • w i) ∈ W := by
        have hsum_eq : (∑ i : Fin ℓ, cB i • w i) =
            (∑ i : Fin ℓ, c i • w i) -
            (∑ i : Fin ℓ, (if posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩ then c i else 0) • w i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [cB]
          split_ifs <;> simp
        rw [hsum_eq]
        exact W.sub_mem hcW hA_in_W
      have hindB : ∀ k : ℕ, k ≤ P + 1 → ∀ i : Fin ℓ, e i < k → cB i = 0 := by
        intro k
        induction k with
        | zero => intro _ i hi; omega
        | succ k ih =>
          intro hk
          by_cases hk0 : k = 0
          · subst hk0; intro i hi; have := he i; omega
          · have hkP : k - 1 < P := by omega
            let j : Fin P := ⟨k - 1, hkP⟩
            have hj1 : j.1 + 1 = k := by dsimp [j]; omega
            have hprev := ih (by omega)
            let sB := ∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ ¬ posInLevel e i < socleJump K e P W j),
              cB i • w i
            let tail := ∑ i ∈ Finset.univ.filter (fun i => k + 1 ≤ e i), cB i • w i
            have hsplit : ∑ i : Fin ℓ, cB i • w i = sB + tail := by
              have hunion : Finset.univ =
                  (Finset.univ.filter (fun i : Fin ℓ => e i < k)) ∪
                  ((Finset.univ.filter (fun i : Fin ℓ => e i = k)) ∪
                   (Finset.univ.filter (fun i : Fin ℓ => k + 1 ≤ e i))) := by
                ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
                  true_iff]; omega
              have hd1 : Disjoint (Finset.univ.filter (fun i : Fin ℓ => e i < k))
                  ((Finset.univ.filter (fun i : Fin ℓ => e i = k)) ∪
                   (Finset.univ.filter (fun i : Fin ℓ => k + 1 ≤ e i))) := by
                rw [Finset.disjoint_left]
                intro i h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
                omega
              have hd2 : Disjoint (Finset.univ.filter (fun i : Fin ℓ => e i = k))
                  (Finset.univ.filter (fun i : Fin ℓ => k + 1 ≤ e i)) := by
                rw [Finset.disjoint_left]
                intro i h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                omega
              conv_lhs => rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2]
              have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => e i < k), cB i • w i = 0 := by
                apply Finset.sum_eq_zero
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                rw [hprev i hi, zero_smul]
              rw [hzero, zero_add]
              congr 1
              rw [← hj1]
              symm
              apply Finset.sum_subset
              · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
              · intro i hi hnot
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hnot
                have hp : posInLevel e i < socleJump K e P W j := by tauto
                have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
                have hcB0 : cB i = 0 := by
                  dsimp only [cB]; rw [hj', if_pos hp]
                rw [hcB0, zero_smul]
            have hsB_mem : sB ∈ B j := by
              apply Submodule.sum_mem
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
              apply Submodule.smul_mem
              have hnot' : ¬ posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩ := by rw [hj']; exact hi.2
              have := hwB i hnot'
              rwa [hj'] at this
            have htail_mem : tail ∈ socleFlag K e (j.1 + 2) := by
              apply Submodule.sum_mem
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              apply Submodule.smul_mem
              intro i' hi'; exact hwF i i' (by omega)
            have hsum_F : sB + tail ∈ W ⊓ socleFlag K e (j.1 + 1) := by
              refine ⟨hsplit ▸ hB_in_W, Submodule.add_mem _ (hB_le j hsB_mem) ?_⟩
              intro i' hi'; exact htail_mem i' (by omega)
            rw [← hA_sup j] at hsum_F
            have hsum_AF : sB + tail ∈ A j ⊔ socleFlag K e (j.1 + 2) :=
              (sup_le_sup_left inf_le_right (A j)) hsum_F
            have hsB0 : sB = 0 := by
              have hmem : sB ∈ B j ⊓ (A j ⊔ socleFlag K e (j.1 + 2)) := by
                refine ⟨hsB_mem, ?_⟩
                have : sB = (sB + tail) - tail := by abel
                rw [this]
                exact Submodule.sub_mem _ hsum_AF (Submodule.mem_sup_right htail_mem)
              rwa [hB_inf j, Submodule.mem_bot] at hmem
            intro i hi
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heqk
            · exact hprev i hlt
            · by_cases hp : posInLevel e i < socleJump K e P W j
              · have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
                dsimp only [cB]; rw [hj', if_pos hp]
              · exact hsumB_inj j cB hsB0 i (heqk.trans hj1.symm) hp
      intro i h hle
      have h0 := hindB (P + 1) le_rfl i (Nat.lt_succ_of_le (hP i))
      have hnot : ¬ posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩ := by
        have : (⟨e i - 1, hj_lt i⟩ : Fin P) = ⟨e i - 1, h⟩ := rfl
        omega
      simpa [cB, hnot] using h0
    · intro hzero
      apply Submodule.sum_mem
      intro i _
      by_cases hp : posInLevel e i < socleJump K e P W ⟨e i - 1, hj_lt i⟩
      · exact Submodule.smul_mem W _ (hA_le _ (hwA i hp)).1
      · rw [hzero i (hj_lt i) (le_of_not_gt hp), zero_smul]
        exact W.zero_mem

lemma exists_cosocle_flag_basis (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ)
    (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P)
    (W : Submodule K (Fin ℓ → K)) :
    ∃ u : Fin ℓ → (Fin ℓ → K),
      (∀ i, u i ∈ cosocleFlag K e (e i)) ∧
      LinearIndependent K u ∧
      (∀ c : Fin ℓ → K, (∑ i, c i • u i) ∈ W ↔
        ∀ i, ∀ h : e i - 1 < P, posInLevel e i < cosocleJump K e P W ⟨e i - 1, h⟩ → c i = 0) := by
  classical
  have hA_ex : ∀ j : Fin P, ∃ A : Submodule K (Fin ℓ → K),
      A ≤ W ⊓ cosocleFlag K e (j.1 + 1) ∧
      A ⊓ (W ⊓ cosocleFlag K e j.1) = ⊥ ∧
      A ⊔ (W ⊓ cosocleFlag K e j.1) = W ⊓ cosocleFlag K e (j.1 + 1) := by
    intro j
    exact exists_sub_compl (inf_le_inf_left W fun c hc i hi => hc i (by omega))
  choose A hA_le hA_inf hA_sup using hA_ex
  have hA_infG : ∀ j : Fin P, A j ⊓ cosocleFlag K e j.1 = ⊥ := by
    intro j
    rw [eq_bot_iff]
    intro x ⟨hxA, hxG⟩
    have hxW : x ∈ W := (hA_le j hxA).1
    have hx : x ∈ A j ⊓ (W ⊓ cosocleFlag K e j.1) := ⟨hxA, hxW, hxG⟩
    rwa [hA_inf j] at hx
  have hA_rank : ∀ j : Fin P,
      Module.finrank K ↥(A j) = levelMult e (j.1 + 1) - cosocleJump K e P W j := by
    intro j
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A j) (W ⊓ cosocleFlag K e j.1)
    rw [hA_sup j, hA_inf j, finrank_bot, add_zero] at hmod
    have hle : Module.finrank K ↥(W ⊓ cosocleFlag K e (j.1 + 1)) -
        Module.finrank K ↥(W ⊓ cosocleFlag K e j.1) ≤ levelMult e (j.1 + 1) := by
      have hF : cosocleFlag K e j.1 ≤ cosocleFlag K e (j.1 + 1) :=
        fun c hc i hi => hc i (by omega)
      calc
        _ ≤ Module.finrank K ↥(cosocleFlag K e (j.1 + 1)) -
              Module.finrank K ↥(cosocleFlag K e j.1) := finrank_inter_diff_le W _ _ hF
        _ = levelMult e (j.1 + 1) := finrank_cosocleFlag_diff K e j.1
    unfold cosocleJump
    omega
  have hB_ex : ∀ j : Fin P, ∃ B : Submodule K (Fin ℓ → K),
      B ≤ cosocleFlag K e (j.1 + 1) ∧
      B ⊓ (A j ⊔ cosocleFlag K e j.1) = ⊥ ∧
      B ⊔ (A j ⊔ cosocleFlag K e j.1) = cosocleFlag K e (j.1 + 1) := by
    intro j
    refine exists_sub_compl (sup_le ?_ ?_)
    · exact le_trans (hA_le j) inf_le_right
    · intro c hc i hi; exact hc i (by omega)
  choose B hB_le hB_inf hB_sup using hB_ex
  have hB_rank : ∀ j : Fin P, Module.finrank K ↥(B j) = cosocleJump K e P W j := by
    intro j
    have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq (A j) (cosocleFlag K e j.1)
    rw [hA_infG j, finrank_bot, add_zero, hA_rank j] at hmod1
    have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq (B j) (A j ⊔ cosocleFlag K e j.1)
    rw [hB_sup j, hB_inf j, finrank_bot, add_zero] at hmod2
    have hdiff := finrank_cosocleFlag_diff K e j.1
    have hcv := cosocleJump_valid K e P W j
    omega
  have hAB_inf : ∀ j : Fin P, A j ⊓ B j = ⊥ := by
    intro j
    rw [eq_bot_iff]
    intro x ⟨hxA, hxB⟩
    have hx : x ∈ B j ⊓ (A j ⊔ cosocleFlag K e j.1) := ⟨hxB, Submodule.mem_sup_left hxA⟩
    rwa [hB_inf j] at hx
  have hAB_infG : ∀ j : Fin P, (A j ⊔ B j) ⊓ cosocleFlag K e j.1 = ⊥ := by
    intro j
    rw [eq_bot_iff]
    intro x ⟨hxAB, hxG⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxAB
    have hb_mem : b ∈ A j ⊔ cosocleFlag K e j.1 := by
      have : b = (-a) + (a + b) := by abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.neg_mem _ ha) hxG
    have hb0 : b = 0 := by
      have : b ∈ B j ⊓ (A j ⊔ cosocleFlag K e j.1) := ⟨hb, hb_mem⟩
      rw [hB_inf j, Submodule.mem_bot] at this
      exact this
    subst hb0
    rw [add_zero] at hxG ⊢
    have ha0 : a ∈ A j ⊓ cosocleFlag K e j.1 := ⟨ha, hxG⟩
    rwa [hA_infG j] at ha0
  let β : (j : Fin P) → Module.Basis (Fin (cosocleJump K e P W j)) K ↥(B j) :=
    fun j => Module.finBasisOfFinrankEq K ↥(B j) (hB_rank j)
  let α : (j : Fin P) → Module.Basis (Fin (levelMult e (j.1 + 1) - cosocleJump K e P W j)) K ↥(A j) :=
    fun j => Module.finBasisOfFinrankEq K ↥(A j) (hA_rank j)
  have hj_lt : ∀ i : Fin ℓ, e i - 1 < P := fun i => by have := he i; have := hP i; omega
  have hj_eq : ∀ i : Fin ℓ, (⟨e i - 1, hj_lt i⟩ : Fin P).1 + 1 = e i := fun i => by
    have := he i; dsimp; omega
  let u : Fin ℓ → (Fin ℓ → K) := fun i =>
    let j : Fin P := ⟨e i - 1, hj_lt i⟩
    if h : posInLevel e i < cosocleJump K e P W j then
      (β j ⟨posInLevel e i, h⟩).1
    else
      (α j ⟨posInLevel e i - cosocleJump K e P W j, by
        have hlt := posInLevel_lt_levelMult e i
        have hjv : j.1 + 1 = e i := hj_eq i
        rw [← hjv] at hlt
        omega⟩).1
  have huB : ∀ (i : Fin ℓ) (h : posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩),
      u i ∈ B ⟨e i - 1, hj_lt i⟩ := by
    intro i h
    simp only [u, h, ↓reduceDIte]
    exact (β ⟨e i - 1, hj_lt i⟩ ⟨posInLevel e i, h⟩).2
  have huA : ∀ (i : Fin ℓ) (h : ¬ posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩),
      u i ∈ A ⟨e i - 1, hj_lt i⟩ := by
    intro i h
    simp only [u, h, ↓reduceDIte]
    exact (α ⟨e i - 1, hj_lt i⟩ _).2
  have huG : ∀ i : Fin ℓ, u i ∈ cosocleFlag K e (e i) := by
    intro i
    rw [← hj_eq i]
    by_cases h : posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩
    · exact hB_le _ (huB i h)
    · exact (hA_le _ (huA i h)).2
  have hsumB_inj : ∀ (j : Fin P) (c : Fin ℓ → K),
      (∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ posInLevel e i < cosocleJump K e P W j),
        c i • u i) = 0 →
      ∀ i, e i = j.1 + 1 → posInLevel e i < cosocleJump K e P W j → c i = 0 := by
    intro j c hsum i hi hp
    let S := Finset.univ.filter (fun i' : Fin ℓ => e i' = j.1 + 1 ∧ posInLevel e i' < cosocleJump K e P W j)
    let g : Fin (cosocleJump K e P W j) → K := fun k =>
      ∑ i' ∈ S, if posInLevel e i' = k.1 then c i' else 0
    have hcomb : ∑ k : Fin (cosocleJump K e P W j), g k • β j k = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      simp_rw [SetLike.val_smul, g, Finset.sum_smul]
      rw [Finset.sum_comm]
      calc
        ∑ i' ∈ S, ∑ k : Fin (cosocleJump K e P W j),
            (if posInLevel e i' = k.1 then c i' else 0) • (β j k).1 =
          ∑ i' ∈ S, c i' • u i' := by
            refine Finset.sum_congr rfl fun i' hi' => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            have hj' : (⟨e i' - 1, hj_lt i'⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
            rw [Finset.sum_eq_single (⟨posInLevel e i', hi'.2⟩ : Fin (cosocleJump K e P W j))]
            · simp only [↓reduceIte, u]
              have hlt' : posInLevel e i' < cosocleJump K e P W ⟨e i' - 1, hj_lt i'⟩ := by
                rw [hj']; exact hi'.2
              rw [dif_pos hlt']
              congr 1
              generalize_proofs _ _
              cases hj'
              rfl
            · intro k _ hne
              have : posInLevel e i' ≠ k.1 := fun h => hne (Fin.ext h.symm)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
        _ = 0 := hsum
    have hg0 : ∀ k, g k = 0 := by
      have hli := (β j).linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hli g hcomb
    have hgi := hg0 ⟨posInLevel e i, hp⟩
    dsimp only [g] at hgi
    rw [Finset.sum_eq_single i] at hgi
    · simpa using hgi
    · intro i' hi' hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      have hneq : posInLevel e i' ≠ posInLevel e i :=
        fun h => hne (posInLevel_injOn_level e (hi'.1.trans hi.symm) h)
      simp [hneq]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hp⟩) hnot
  have hsumA_inj : ∀ (j : Fin P) (c : Fin ℓ → K),
      (∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ ¬ posInLevel e i < cosocleJump K e P W j),
        c i • u i) = 0 →
      ∀ i, e i = j.1 + 1 → ¬ posInLevel e i < cosocleJump K e P W j → c i = 0 := by
    intro j c hsum i hi hp
    let S := Finset.univ.filter (fun i' : Fin ℓ => e i' = j.1 + 1 ∧ ¬ posInLevel e i' < cosocleJump K e P W j)
    let g : Fin (levelMult e (j.1 + 1) - cosocleJump K e P W j) → K := fun k =>
      ∑ i' ∈ S, if posInLevel e i' - cosocleJump K e P W j = k.1 then c i' else 0
    have hcomb : ∑ k : Fin (levelMult e (j.1 + 1) - cosocleJump K e P W j), g k • α j k = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
      simp_rw [SetLike.val_smul, g, Finset.sum_smul]
      rw [Finset.sum_comm]
      calc
        ∑ i' ∈ S, ∑ k : Fin (levelMult e (j.1 + 1) - cosocleJump K e P W j),
            (if posInLevel e i' - cosocleJump K e P W j = k.1 then c i' else 0) • (α j k).1 =
          ∑ i' ∈ S, c i' • u i' := by
            refine Finset.sum_congr rfl fun i' hi' => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            have hj' : (⟨e i' - 1, hj_lt i'⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
            have hk_lt : posInLevel e i' - cosocleJump K e P W j <
                levelMult e (j.1 + 1) - cosocleJump K e P W j := by
              have := posInLevel_lt_levelMult e i'
              rw [hi'.1] at this
              omega
            rw [Finset.sum_eq_single (⟨posInLevel e i' - cosocleJump K e P W j, hk_lt⟩)]
            · simp only [↓reduceIte, u]
              have hnot' : ¬ posInLevel e i' < cosocleJump K e P W ⟨e i' - 1, hj_lt i'⟩ := by
                rw [hj']; exact hi'.2
              rw [dif_neg hnot']
              congr 1
              generalize_proofs _ _
              cases hj'
              rfl
            · intro k _ hne
              have : posInLevel e i' - cosocleJump K e P W j ≠ k.1 := fun h => hne (Fin.ext h.symm)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
        _ = 0 := hsum
    have hg0 : ∀ k, g k = 0 := by
      have hli := (α j).linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hli g hcomb
    have hk_lt : posInLevel e i - cosocleJump K e P W j <
        levelMult e (j.1 + 1) - cosocleJump K e P W j := by
      have := posInLevel_lt_levelMult e i
      rw [hi] at this
      omega
    have hgi := hg0 ⟨posInLevel e i - cosocleJump K e P W j, hk_lt⟩
    dsimp only [g] at hgi
    rw [Finset.sum_eq_single i] at hgi
    · simpa using hgi
    · intro i' hi' hne
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      have hneq : posInLevel e i' - cosocleJump K e P W j ≠ posInLevel e i - cosocleJump K e P W j := by
        intro h
        have hpeq : posInLevel e i' = posInLevel e i := by omega
        exact hne (posInLevel_injOn_level e (hi'.1.trans hi.symm) hpeq)
      simp [hneq]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hp⟩) hnot
  refine ⟨u, huG, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hind : ∀ t : ℕ, t ≤ P → ∀ i : Fin ℓ, P - t < e i → c i = 0 := by
      intro t
      induction t with
      | zero => intro _ i hi; have := hP i; omega
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        let k := P - t
        have hkP : k - 1 < P := by omega
        let j : Fin P := ⟨k - 1, hkP⟩
        have hj1 : j.1 + 1 = k := by dsimp [j, k]; omega
        have hsplit : (∑ i ∈ Finset.univ.filter (fun i => e i = k), c i • u i) +
            (∑ i ∈ Finset.univ.filter (fun i => e i < k), c i • u i) = 0 := by
          rw [← hc]
          have hunion : Finset.univ =
              (Finset.univ.filter (fun i : Fin ℓ => k < e i)) ∪
              ((Finset.univ.filter (fun i : Fin ℓ => e i = k)) ∪
               (Finset.univ.filter (fun i : Fin ℓ => e i < k))) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
              true_iff]; omega
          have hd1 : Disjoint (Finset.univ.filter (fun i : Fin ℓ => k < e i))
              ((Finset.univ.filter (fun i : Fin ℓ => e i = k)) ∪
               (Finset.univ.filter (fun i : Fin ℓ => e i < k))) := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
            omega
          have hd2 : Disjoint (Finset.univ.filter (fun i : Fin ℓ => e i = k))
              (Finset.univ.filter (fun i : Fin ℓ => e i < k)) := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
          conv_rhs => rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2]
          have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => k < e i), c i • u i = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hprev i hi, zero_smul]
          rw [hzero, zero_add]
        let sB := ∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ posInLevel e i < cosocleJump K e P W j),
          c i • u i
        let sA := ∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ ¬ posInLevel e i < cosocleJump K e P W j),
          c i • u i
        have hsBA : ∑ i ∈ Finset.univ.filter (fun i => e i = k), c i • u i = sA + sB := by
          rw [← hj1, add_comm sA sB, ← Finset.sum_union]
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            tauto
          · rw [Finset.disjoint_left]
            intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact h2.2 h1.2
        have hsB_mem : sB ∈ B j := by
          apply Submodule.sum_mem
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
          apply Submodule.smul_mem
          have hlt' : posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩ := by rw [hj']; exact hi.2
          have := huB i hlt'
          rwa [hj'] at this
        have hsA_mem : sA ∈ A j := by
          apply Submodule.sum_mem
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
          apply Submodule.smul_mem
          have hnot' : ¬ posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩ := by rw [hj']; exact hi.2
          have := huA i hnot'
          rwa [hj'] at this
        have htail_mem : (∑ i ∈ Finset.univ.filter (fun i => e i < k), c i • u i) ∈
            cosocleFlag K e j.1 := by
          apply Submodule.sum_mem
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          apply Submodule.smul_mem
          intro i' hi'; exact huG i i' (by omega)
        have hsAB0 : sA + sB = 0 := by
          rw [hsBA] at hsplit
          have hmemG : sA + sB ∈ cosocleFlag K e j.1 := by
            have : sA + sB = -(∑ i ∈ Finset.univ.filter (fun i => e i < k), c i • u i) :=
              eq_neg_of_add_eq_zero_left hsplit
            rw [this]; exact Submodule.neg_mem _ htail_mem
          have hmem : sA + sB ∈ (A j ⊔ B j) ⊓ cosocleFlag K e j.1 :=
            ⟨Submodule.add_mem_sup hsA_mem hsB_mem, hmemG⟩
          rwa [hAB_infG j, Submodule.mem_bot] at hmem
        have hsA0 : sA = 0 := by
          have : sA ∈ A j ⊓ B j := by
            refine ⟨hsA_mem, ?_⟩
            have : sA = -sB := eq_neg_of_add_eq_zero_left hsAB0
            rw [this]; exact Submodule.neg_mem _ hsB_mem
          rwa [hAB_inf j, Submodule.mem_bot] at this
        have hsB0 : sB = 0 := by rw [hsA0, zero_add] at hsAB0; exact hsAB0
        intro i hi
        have hge : k ≤ e i := by omega
        rcases lt_or_eq_of_le hge with hgt | heqk
        · exact hprev i hgt
        · by_cases hp : posInLevel e i < cosocleJump K e P W j
          · exact hsumB_inj j c hsB0 i (heqk.symm.trans hj1.symm) hp
          · exact hsumA_inj j c hsA0 i (heqk.symm.trans hj1.symm) hp
    intro i
    exact hind P le_rfl i (by rw [Nat.sub_self]; exact he i)
  · intro c
    constructor
    · intro hcW
      let cB : Fin ℓ → K := fun i =>
        if posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩ then c i else 0
      have hA_in_W : (∑ i : Fin ℓ,
          (if posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩ then 0 else c i) • u i) ∈ W := by
        apply Submodule.sum_mem
        intro i _
        split_ifs with h
        · rw [zero_smul]; exact W.zero_mem
        · exact Submodule.smul_mem W _ (hA_le _ (huA i h)).1
      have hB_in_W : (∑ i : Fin ℓ, cB i • u i) ∈ W := by
        have hsum_eq : (∑ i : Fin ℓ, cB i • u i) =
            (∑ i : Fin ℓ, c i • u i) -
            (∑ i : Fin ℓ, (if posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩ then 0 else c i) • u i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [cB]; split_ifs <;> simp
        rw [hsum_eq]
        exact W.sub_mem hcW hA_in_W
      have hindB : ∀ t : ℕ, t ≤ P → ∀ i : Fin ℓ, P - t < e i → cB i = 0 := by
        intro t
        induction t with
        | zero => intro _ i hi; have := hP i; omega
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          let k := P - t
          have hkP : k - 1 < P := by omega
          let j : Fin P := ⟨k - 1, hkP⟩
          have hj1 : j.1 + 1 = k := by dsimp [j, k]; omega
          let sB := ∑ i ∈ Finset.univ.filter (fun i => e i = j.1 + 1 ∧ posInLevel e i < cosocleJump K e P W j),
            cB i • u i
          let tail := ∑ i ∈ Finset.univ.filter (fun i => e i < k), cB i • u i
          have hsplit : ∑ i : Fin ℓ, cB i • u i = sB + tail := by
            have hunion : Finset.univ =
                (Finset.univ.filter (fun i : Fin ℓ => k < e i)) ∪
                ((Finset.univ.filter (fun i : Fin ℓ => e i = k)) ∪
                 (Finset.univ.filter (fun i : Fin ℓ => e i < k))) := by
              ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
                true_iff]; omega
            have hd1 : Disjoint (Finset.univ.filter (fun i : Fin ℓ => k < e i))
                ((Finset.univ.filter (fun i : Fin ℓ => e i = k)) ∪
                 (Finset.univ.filter (fun i : Fin ℓ => e i < k))) := by
              rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
              omega
            have hd2 : Disjoint (Finset.univ.filter (fun i : Fin ℓ => e i = k))
                (Finset.univ.filter (fun i : Fin ℓ => e i < k)) := by
              rw [Finset.disjoint_left]
              intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              omega
            conv_lhs => rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2]
            have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => k < e i), cB i • u i = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [hprev i hi, zero_smul]
            rw [hzero, zero_add]
            congr 1
            rw [← hj1]
            symm
            apply Finset.sum_subset
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1
            · intro i hi hnot
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hnot
              have hnp : ¬ posInLevel e i < cosocleJump K e P W j := fun hp => hnot ⟨hi, hp⟩
              have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
              have hcB0 : cB i = 0 := by dsimp only [cB]; rw [hj', if_neg hnp]
              rw [hcB0, zero_smul]
          have hsB_mem : sB ∈ B j := by
            apply Submodule.sum_mem
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
            apply Submodule.smul_mem
            have hlt' : posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩ := by rw [hj']; exact hi.2
            have := huB i hlt'
            rwa [hj'] at this
          have htail_mem : tail ∈ cosocleFlag K e j.1 := by
            apply Submodule.sum_mem
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            apply Submodule.smul_mem
            intro i' hi'; exact huG i i' (by omega)
          have hsum_G : sB + tail ∈ W ⊓ cosocleFlag K e (j.1 + 1) := by
            refine ⟨hsplit ▸ hB_in_W, Submodule.add_mem _ (hB_le j hsB_mem) ?_⟩
            intro i' hi'; exact htail_mem i' (by omega)
          rw [← hA_sup j] at hsum_G
          have hsum_AG : sB + tail ∈ A j ⊔ cosocleFlag K e j.1 :=
            (sup_le_sup_left inf_le_right (A j)) hsum_G
          have hsB0 : sB = 0 := by
            have hmem : sB ∈ B j ⊓ (A j ⊔ cosocleFlag K e j.1) := by
              refine ⟨hsB_mem, ?_⟩
              have : sB = (sB + tail) - tail := by abel
              rw [this]
              exact Submodule.sub_mem _ hsum_AG (Submodule.mem_sup_right htail_mem)
            rwa [hB_inf j, Submodule.mem_bot] at hmem
          intro i hi
          have hge : k ≤ e i := by omega
          rcases lt_or_eq_of_le hge with hgt | heqk
          · exact hprev i hgt
          · by_cases hp : posInLevel e i < cosocleJump K e P W j
            · exact hsumB_inj j cB hsB0 i (heqk.symm.trans hj1.symm) hp
            · have hj' : (⟨e i - 1, hj_lt i⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
              dsimp only [cB]; rw [hj', if_neg hp]
      intro i h hlt
      have h0 := hindB P le_rfl i (by rw [Nat.sub_self]; exact he i)
      have hlt' : posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩ := hlt
      simpa [cB, hlt'] using h0
    · intro hzero
      apply Submodule.sum_mem
      intro i _
      by_cases hp : posInLevel e i < cosocleJump K e P W ⟨e i - 1, hj_lt i⟩
      · rw [hzero i (hj_lt i) hp, zero_smul]; exact W.zero_mem
      · exact Submodule.smul_mem W _ (hA_le _ (huA i hp)).1

/-! #### Socle and Cosocle bijections & Splitting Theorems 4A, 4B, 4C -/

/-- Socle of ExpModule pi e identified with Fin l -> Res R. -/
noncomputable def socleEmbed {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) :
    (Fin ℓ → Res R) →ₗ[R] ExpModule π e where
  toFun c i := Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ (e i - 1) * liftRes (c i))
  map_add' c₁ c₂ := by
    funext i
    change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ (e i - 1) * liftRes (c₁ i + c₂ i)) =
      Ideal.Quotient.mk (Ideal.span {π ^ (e i)})
        (π ^ (e i - 1) * liftRes (c₁ i) + π ^ (e i - 1) * liftRes (c₂ i))
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    have hdvd : π ∣ liftRes (c₁ i + c₂ i) - (liftRes (c₁ i) + liftRes (c₂ i)) := by
      rw [← residue_eq_zero_iff_dvd hπ, map_sub, map_add, residue_liftRes, residue_liftRes,
        residue_liftRes, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_⟩
    have hm : e i = (e i - 1) + 1 := by have := he i; omega
    calc
      π ^ (e i - 1) * liftRes (c₁ i + c₂ i) -
          (π ^ (e i - 1) * liftRes (c₁ i) + π ^ (e i - 1) * liftRes (c₂ i)) =
        π ^ (e i - 1) * (liftRes (c₁ i + c₂ i) - (liftRes (c₁ i) + liftRes (c₂ i))) := by ring
      _ = π ^ (e i - 1) * (π * t) := by rw [ht]
      _ = π ^ (e i) * t := by
        conv_rhs => rw [hm, pow_succ]
        ring
  map_smul' r c := by
    funext i
    change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ (e i - 1) * liftRes (r • c i)) =
      Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r * (π ^ (e i - 1) * liftRes (c i)))
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    have hdvd : π ∣ liftRes (r • c i) - r * liftRes (c i) := by
      rw [← residue_eq_zero_iff_dvd hπ, map_sub, map_mul, residue_liftRes, residue_liftRes]
      change IsLocalRing.residue R r * c i - IsLocalRing.residue R r * c i = 0
      exact sub_self _
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_⟩
    have hm : e i = (e i - 1) + 1 := by have := he i; omega
    calc
      π ^ (e i - 1) * liftRes (r • c i) - r * (π ^ (e i - 1) * liftRes (c i)) =
        π ^ (e i - 1) * (liftRes (r • c i) - r * liftRes (c i)) := by ring
      _ = π ^ (e i - 1) * (π * t) := by rw [ht]
      _ = π ^ (e i) * t := by
        conv_rhs => rw [hm, pow_succ]
        ring

lemma socleEmbed_injective {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) :
    Function.Injective (socleEmbed hπ e he) := by
  intro c₁ c₂ h
  funext i
  have hi := congrFun h i
  have hsub : π ^ (e i) ∣ π ^ (e i - 1) * liftRes (c₁ i) - π ^ (e i - 1) * liftRes (c₂ i) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hi)
  rw [← mul_sub] at hsub
  have hm : e i = (e i - 1) + 1 := by have := he i; omega
  conv_lhs at hsub => rw [hm, pow_succ]
  have hdvd : π ∣ liftRes (c₁ i) - liftRes (c₂ i) :=
    (mul_dvd_mul_iff_left (pow_ne_zero (e i - 1) hπ.ne_zero)).mp hsub
  rw [← residue_eq_zero_iff_dvd hπ, map_sub, residue_liftRes, residue_liftRes, sub_eq_zero] at hdvd
  exact hdvd

lemma socleEmbed_range {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) (x : ExpModule π e) :
    x ∈ LinearMap.range (socleEmbed hπ e he) ↔ π • x = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    funext i
    change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π * (π ^ (e i - 1) * liftRes (c i))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hm : e i = (e i - 1) + 1 := by have := he i; omega
    refine ⟨liftRes (c i), ?_⟩
    conv_rhs => rw [hm, pow_succ]
    ring
  · intro hx
    have hcoord : ∀ i : Fin ℓ, ∃ c : Res R,
        Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ (e i - 1) * liftRes c) = x i := by
      intro i
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x i)
      have hxi : π • x i = 0 := congrFun hx i
      rw [← hr] at hxi
      change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π * r) = 0 at hxi
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hxi
      have hm : e i = (e i - 1) + 1 := by have := he i; omega
      have hdvd : π ^ (e i - 1) ∣ r := by
        rw [hm, pow_succ', mul_dvd_mul_iff_left hπ.ne_zero] at hxi
        exact hxi
      obtain ⟨s, rfl⟩ := hdvd
      refine ⟨IsLocalRing.residue R s, ?_⟩
      rw [← hr]
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      have hsub : π ∣ liftRes (IsLocalRing.residue R s) - s := by
        rw [← residue_eq_zero_iff_dvd hπ, map_sub, residue_liftRes, sub_self]
      obtain ⟨t, ht⟩ := hsub
      refine ⟨t, ?_⟩
      calc
        π ^ (e i - 1) * liftRes (IsLocalRing.residue R s) - π ^ (e i - 1) * s =
          π ^ (e i - 1) * (liftRes (IsLocalRing.residue R s) - s) := by ring
        _ = π ^ (e i - 1) * (π * t) := by rw [ht]
        _ = π ^ (e i) * t := by rw [← mul_assoc, ← pow_succ, ← hm]
    choose c hc using hcoord
    exact ⟨c, funext hc⟩

noncomputable def socleSubEquiv {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) :
    SocleSub π (ExpModule π e) ≃ Submodule (Res R) (Fin ℓ → Res R) where
  toFun K :=
    { carrier := {c | socleEmbed hπ e he c ∈ K.1}
      add_mem' := fun ha hb => by rw [Set.mem_ofPred_eq, map_add]; exact K.1.add_mem ha hb
      zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact K.1.zero_mem
      smul_mem' := fun a c hc => by
        obtain ⟨r, rfl⟩ := residue_surjective a
        change socleEmbed hπ e he (r • c) ∈ K.1
        rw [map_smul]
        exact K.1.smul_mem r hc }
  invFun W :=
    ⟨(W.restrictScalars R).map (socleEmbed hπ e he), by
      rintro _ ⟨c, _, rfl⟩
      exact (socleEmbed_range hπ e he _).mp ⟨c, rfl⟩⟩
  left_inv K := by
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hx
      obtain ⟨c, rfl⟩ := (socleEmbed_range hπ e he x).mpr (K.2 x hx)
      exact ⟨c, hx, rfl⟩
  right_inv W := by
    ext c
    constructor
    · rintro ⟨c', hc', heq⟩
      rwa [← socleEmbed_injective hπ e he heq]
    · intro hc; exact ⟨c, hc, rfl⟩

lemma kerFinrank_socleSubEquiv {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i)
    (K : SocleSub π (ExpModule π e)) :
    kerFinrank hπ K.1 K.2 = Module.finrank (Res R) ↥(socleSubEquiv hπ e he K) := by
  unfold kerFinrank
  let _ : Module (Res R) K.1 := resModule hπ (fun x => Subtype.ext (K.2 x.1 x.2))
  let eqv : ↥(socleSubEquiv hπ e he K) ≃ₗ[Res R] K.1 :=
    { toFun := fun c => ⟨socleEmbed hπ e he c.1, c.2⟩
      map_add' := fun c₁ c₂ => Subtype.ext (map_add _ _ _)
      map_smul' := fun a c => by
        obtain ⟨r, rfl⟩ := residue_surjective a
        apply Subtype.ext
        change socleEmbed hπ e he (r • c.1) = ((IsLocalRing.residue R r) • (⟨socleEmbed hπ e he c.1, c.2⟩ : K.1)).1
        rw [map_smul]
        rfl
      invFun := fun x =>
        ⟨Classical.choose ((socleEmbed_range hπ e he x.1).mpr (K.2 x.1 x.2)), by
          have hspec := Classical.choose_spec ((socleEmbed_range hπ e he x.1).mpr (K.2 x.1 x.2))
          change socleEmbed hπ e he _ ∈ K.1
          rw [hspec]; exact x.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply socleEmbed_injective hπ e he
        exact Classical.choose_spec ((socleEmbed_range hπ e he (socleEmbed hπ e he c.1)).mpr (K.2 _ c.2))
      right_inv := fun x => by
        apply Subtype.ext
        exact Classical.choose_spec ((socleEmbed_range hπ e he x.1).mpr (K.2 x.1 x.2)) }
  exact (LinearEquiv.finrank_eq eqv).symm

/-- Theorem 4A (Socle Splitting): M / K is isomorphic to ExpModule pi (muPart e P (socleJump W)). -/
theorem socle_quotient_equiv {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P)
    (K : SocleSub π (ExpModule π e)) :
    Nonempty ((ExpModule π e ⧸ K.1) ≃ₗ[R]
      ExpModule π (muPart e P (socleJump (Res R) e P (socleSubEquiv hπ e he K)))) := by
  classical
  have _ : Finite (ExpModule π e) := finite_expModule hπ hq hR e
  let W := socleSubEquiv hπ e he K
  let d := socleJump (Res R) e P W
  obtain ⟨w, hwF, hwLI, hwW⟩ := exists_socle_flag_basis (Res R) e he hP W
  let v : Fin ℓ → ExpModule π e := fun i i' =>
    if e i ≤ e i' then
      Ideal.Quotient.mk (Ideal.span {π ^ (e i')}) (π ^ (e i' - e i) * liftRes (w i i'))
    else 0
  have hv_ord : ∀ i : Fin ℓ, π ^ (e i) • v i = 0 := by
    intro i; funext i'
    dsimp only [v, Pi.smul_apply, Pi.zero_apply]
    split_ifs with hle
    · change Ideal.Quotient.mk (Ideal.span {π ^ (e i')})
        (π ^ (e i) * (π ^ (e i' - e i) * liftRes (w i i'))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hle]
      exact dvd_mul_right _ _
    · simp
  have hv_soc : ∀ i : Fin ℓ, π ^ (e i - 1) • v i = socleEmbed hπ e he (w i) := by
    intro i; funext i'
    dsimp only [v, Pi.smul_apply, socleEmbed, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hle
    · change Ideal.Quotient.mk (Ideal.span {π ^ (e i')})
        (π ^ (e i - 1) * (π ^ (e i' - e i) * liftRes (w i i'))) =
        Ideal.Quotient.mk (Ideal.span {π ^ (e i')}) (π ^ (e i' - 1) * liftRes (w i i'))
      congr 1
      rw [← mul_assoc, ← pow_add]
      have hexp : e i - 1 + (e i' - e i) = e i' - 1 := by have := he i; omega
      rw [hexp]
    · rw [smul_zero]
      have h0 : w i i' = 0 := hwF i i' (lt_of_not_ge hle)
      rw [h0, liftRes_zero, mul_zero, map_zero]
  let Φ : Module.End R (ExpModule π e) := expLinearMap π e v hv_ord
  have hΦ_soc : ∀ c : Fin ℓ → Res R,
      Φ (socleEmbed hπ e he c) = socleEmbed hπ e he (∑ i : Fin ℓ, c i • w i) := by
    intro c
    change expLinearMap π e v hv_ord
      (fun i => Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ (e i - 1) * liftRes (c i))) = _
    rw [expLinearMap_mk, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, mul_smul, hv_soc i, ← map_smul]
    congr 1
    funext i'
    change IsLocalRing.residue R (liftRes (c i)) * w i i' = c i * w i i'
    rw [residue_liftRes]
  have hΦ_inj_soc : ∀ x : ExpModule π e, π • x = 0 → Φ x = 0 → x = 0 := by
    intro x hpx hΦx
    obtain ⟨c, rfl⟩ := (socleEmbed_range hπ e he x).mpr hpx
    rw [hΦ_soc] at hΦx
    have hc0 : ∑ i : Fin ℓ, c i • w i = 0 :=
      socleEmbed_injective hπ e he (hΦx.trans (map_zero _).symm)
    rw [Fintype.linearIndependent_iff] at hwLI
    have hc : c = 0 := funext (hwLI c hc0)
    rw [hc, map_zero]
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hΦx
    by_contra hx0
    have hex : ∃ t : ℕ, π ^ t • x = 0 := ⟨P, pi_pow_annihilates_expModule π e hP x⟩
    let t := Nat.find hex
    have ht0 : π ^ t • x = 0 := Nat.find_spec hex
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0' : t = 0 := by omega
      rw [ht0', pow_zero, one_smul] at ht0
      exact hx0 ht0
    let y := π ^ (t - 1) • x
    have hy0 : y ≠ 0 := Nat.find_min hex (Nat.sub_lt ht_pos Nat.one_pos)
    have hpy : π • y = 0 := by
      dsimp only [y]
      rw [← mul_smul, ← pow_succ', Nat.sub_add_cancel ht_pos]
      exact ht0
    have hΦy : Φ y = 0 := by dsimp only [y]; rw [map_smul, hΦx, smul_zero]
    exact hy0 (hΦ_inj_soc y hpy hΦy)
  have hΦ_bij : Function.Bijective Φ := Finite.injective_iff_bijective.mp hΦ_inj
  let Φe : ExpModule π e ≃ₗ[R] ExpModule π e := LinearEquiv.ofBijective Φ hΦ_bij
  have hle_mu : ∀ i : Fin ℓ, Ideal.span ({π ^ (e i)} : Set R) ≤ Ideal.span {π ^ (muPart e P d i)} := by
    intro i
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow π (muPart_le e P d i)
  let qMap : ExpModule π e →ₗ[R] ExpModule π (muPart e P d) :=
    { toFun := fun x i => Ideal.Quotient.factor (hle_mu i) (x i)
      map_add' := fun x y => funext fun i => map_add _ _ _
      map_smul' := fun r x => funext fun i => by
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x i)
        change Ideal.Quotient.factor (hle_mu i) (r • x i) =
          r • Ideal.Quotient.factor (hle_mu i) (x i)
        rw [← hs]
        rfl }
  have hqSurj : Function.Surjective qMap := by
    intro y
    have hcoord : ∀ i : Fin ℓ, ∃ xi : UniformizerQuotient π (e i),
        Ideal.Quotient.factor (hle_mu i) xi = y i :=
      fun i => Ideal.Quotient.factor_surjective (hle_mu i) (y i)
    choose x hx using hcoord
    exact ⟨x, funext hx⟩
  let compMap : ExpModule π e →ₗ[R] ExpModule π (muPart e P d) := qMap.comp Φe.symm.toLinearMap
  have hcompSurj : Function.Surjective compMap := hqSurj.comp Φe.symm.surjective
  have hker_eq : LinearMap.ker compMap = K.1 := by
    ext x
    rw [LinearMap.mem_ker]
    change qMap (Φe.symm x) = 0 ↔ x ∈ K.1
    have hj_lt : ∀ i : Fin ℓ, e i - 1 < P := fun i => by have := he i; have := hP i; omega
    constructor
    · intro hq0
      let z := Φe.symm x
      have hzx : Φ z = x := Φe.apply_symm_apply x
      have hpz : π • z = 0 := by
        funext i
        have hzi : Ideal.Quotient.factor (hle_mu i) (z i) = 0 := congrFun hq0 i
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z i)
        rw [← hr, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] at hzi
        change π • z i = 0
        rw [← hr]
        change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        have hmu_ge : e i - 1 ≤ muPart e P d i := by
          unfold muPart; split_ifs <;> omega
        have hdvd1 : π ^ (e i - 1) ∣ r := dvd_trans (pow_dvd_pow π hmu_ge) hzi
        have hm : e i = (e i - 1) + 1 := by have := he i; omega
        rw [hm, pow_succ']
        exact mul_dvd_mul_left π hdvd1
      obtain ⟨c, hc⟩ := (socleEmbed_range hπ e he z).mpr hpz
      have hcw : (∑ i : Fin ℓ, c i • w i) ∈ W := by
        rw [hwW c]
        intro i h hle
        have hmu_eq : muPart e P d i = e i := by
          unfold muPart
          rw [dif_pos h, if_neg (not_lt_of_ge hle)]
        have hzi : Ideal.Quotient.factor (hle_mu i) (z i) = 0 := congrFun hq0 i
        have hzi0 : z i = 0 := by
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z i)
          rw [← hr, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton, hmu_eq] at hzi
          rw [← hr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact hzi
        have hci0 : Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ (e i - 1) * liftRes (c i)) = 0 := by
          simpa [socleEmbed] using (congrFun hc i).trans hzi0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hci0
        have hm : e i = (e i - 1) + 1 := by have := he i; omega
        conv_lhs at hci0 => rw [hm, pow_succ]
        have hdvd : π ∣ liftRes (c i) :=
          (mul_dvd_mul_iff_left (pow_ne_zero (e i - 1) hπ.ne_zero)).mp hci0
        rw [← residue_eq_zero_iff_dvd hπ, residue_liftRes] at hdvd
        exact hdvd
      rw [← hzx, ← hc, hΦ_soc]
      exact hcw
    · intro hxK
      obtain ⟨c₀, hc₀⟩ := (socleEmbed_range hπ e he x).mpr (K.2 x hxK)
      have hc₀W : c₀ ∈ W := by change socleEmbed hπ e he c₀ ∈ K.1; rw [hc₀]; exact hxK
      have hspan : ⊤ ≤ Submodule.span (Res R) (Set.range w) := by
        have htop : Submodule.span (Res R) (Set.range w) = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [finrank_span_eq_card hwLI, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin])
        exact htop.ge
      let bw : Module.Basis (Fin ℓ) (Res R) (Fin ℓ → Res R) := Module.Basis.mk hwLI hspan
      let c : Fin ℓ → Res R := fun i => bw.repr c₀ i
      have hcsum : ∑ i : Fin ℓ, c i • w i = c₀ := by
        have := bw.sum_repr c₀
        simpa [bw, c] using this
      have hz_eq : Φe.symm x = socleEmbed hπ e he c := by
        apply Φe.injective
        rw [Φe.apply_symm_apply]
        change x = Φ (socleEmbed hπ e he c)
        rw [hΦ_soc, hcsum, hc₀]
      have hc_zero := (hwW c).mp (hcsum.symm ▸ hc₀W)
      rw [hz_eq]
      funext i
      change Ideal.Quotient.factor (hle_mu i)
        (Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ (e i - 1) * liftRes (c i))) = 0
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      by_cases hp : posInLevel e i < d ⟨e i - 1, hj_lt i⟩
      · have hmu : muPart e P d i = e i - 1 := by
          unfold muPart; rw [dif_pos (hj_lt i), if_pos hp]
        rw [hmu]
        exact dvd_mul_right _ _
      · rw [hc_zero i (hj_lt i) (le_of_not_gt hp), liftRes_zero, mul_zero]
        exact dvd_zero _
  exact ⟨(Submodule.quotEquivOfEq _ _ hker_eq.symm).trans
    (LinearMap.quotKerEquivOfSurjective compMap hcompSurj)⟩

/-! #### Cosocle map and Splitting Theorem 4B -/

noncomputable def redCoord {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) (m : ℕ) (hm : 0 < m) :
    UniformizerQuotient π m →ₗ[R] Res R :=
  Submodule.liftQ (Ideal.span {π ^ m}) (Algebra.linearMap R (Res R)) (by
    intro r hr
    rw [Ideal.mem_span_singleton] at hr
    rw [LinearMap.mem_ker]
    change IsLocalRing.residue R r = 0
    rw [residue_eq_zero_iff_dvd hπ]
    exact dvd_trans (dvd_pow_self π hm.ne') hr)

lemma redCoord_mk {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) (m : ℕ) (hm : 0 < m) (r : R) :
    redCoord hπ m hm (Ideal.Quotient.mk (Ideal.span {π ^ m}) r) = IsLocalRing.residue R r := rfl

lemma redCoord_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) (m : ℕ) (hm : 0 < m) (x : UniformizerQuotient π m) :
    redCoord hπ m hm x = 0 ↔ ∃ y : UniformizerQuotient π m, x = π • y := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [redCoord_mk, residue_eq_zero_iff_dvd hπ]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨Ideal.Quotient.mk _ s, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : π ^ m ∣ r - π * s := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)
    have hpi : π ∣ r - π * s := dvd_trans (dvd_pow_self π hm.ne') hsub
    simpa using dvd_add hpi (dvd_mul_right π s)

noncomputable def cosocleMap {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) :
    ExpModule π e →ₗ[R] (Fin ℓ → Res R) where
  toFun x i := redCoord hπ (e i) (he i) (x i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r x := funext fun i => (redCoord hπ (e i) (he i)).map_smul r (x i)

lemma cosocleMap_surjective {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) :
    Function.Surjective (cosocleMap hπ e he) := by
  intro c
  refine ⟨fun i => Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (liftRes (c i)), ?_⟩
  funext i
  exact residue_liftRes (c i)

lemma cosocleMap_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) (x : ExpModule π e) :
    cosocleMap hπ e he x = 0 ↔ ∃ y : ExpModule π e, x = π • y := by
  constructor
  · intro hx
    have hc : ∀ i : Fin ℓ, ∃ yi : UniformizerQuotient π (e i), x i = π • yi :=
      fun i => (redCoord_eq_zero_iff hπ (e i) (he i) (x i)).mp (congrFun hx i)
    choose y hy using hc
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    funext i
    exact (redCoord_eq_zero_iff hπ (e i) (he i) _).mpr ⟨y i, rfl⟩

noncomputable def cosocleSubEquiv {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) :
    CosocleSub π (ExpModule π e) ≃ Submodule (Res R) (Fin ℓ → Res R) where
  toFun L :=
    { carrier := {c | ∀ x : ExpModule π e, cosocleMap hπ e he x = c → x ∈ L.1}
      add_mem' := fun {c₁ c₂} hc₁ hc₂ x hx => by
        obtain ⟨x₁, hx₁⟩ := cosocleMap_surjective hπ e he c₁
        obtain ⟨x₂, hx₂⟩ := cosocleMap_surjective hπ e he c₂
        have hdiff : cosocleMap hπ e he (x - (x₁ + x₂)) = 0 := by
          rw [map_sub, map_add, hx, hx₁, hx₂, sub_self]
        obtain ⟨y, hy⟩ := (cosocleMap_eq_zero_iff hπ e he _).mp hdiff
        have hx_eq : x = x₁ + x₂ + π • y := by rw [← hy]; abel
        rw [hx_eq]
        exact L.1.add_mem (L.1.add_mem (hc₁ x₁ hx₁) (hc₂ x₂ hx₂)) (L.2 y)
      zero_mem' := fun x hx => by
        obtain ⟨y, rfl⟩ := (cosocleMap_eq_zero_iff hπ e he x).mp hx
        exact L.2 y
      smul_mem' := fun a c hc x hx => by
        obtain ⟨r, rfl⟩ := residue_surjective a
        obtain ⟨x₀, hx₀⟩ := cosocleMap_surjective hπ e he c
        have hdiff : cosocleMap hπ e he (x - r • x₀) = 0 := by
          rw [map_sub, map_smul, hx, hx₀]
          funext i
          exact sub_self _
        obtain ⟨y, hy⟩ := (cosocleMap_eq_zero_iff hπ e he _).mp hdiff
        have hx_eq : x = r • x₀ + π • y := by rw [← hy]; abel
        rw [hx_eq]
        exact L.1.add_mem (L.1.smul_mem r (hc x₀ hx₀)) (L.2 y) }
  invFun W :=
    ⟨(W.restrictScalars R).comap (cosocleMap hπ e he), fun m => by
      change cosocleMap hπ e he (π • m) ∈ W
      rw [(cosocleMap_eq_zero_iff hπ e he (π • m)).mpr ⟨m, rfl⟩]
      exact W.zero_mem⟩
  left_inv L := by
    apply Subtype.ext
    ext x
    constructor
    · intro hx; exact hx x rfl
    · intro hx x' hx'
      have hdiff : cosocleMap hπ e he (x' - x) = 0 := by
        rw [map_sub, hx', sub_self]
      obtain ⟨y, hy⟩ := (cosocleMap_eq_zero_iff hπ e he _).mp hdiff
      have hx'_eq : x' = x + π • y := by rw [← hy]; abel
      rw [hx'_eq]
      exact L.1.add_mem hx (L.2 y)
  right_inv W := by
    ext c
    constructor
    · intro hc
      obtain ⟨x, hx⟩ := cosocleMap_surjective hπ e he c
      have hmem : cosocleMap hπ e he x ∈ W := hc x hx
      rwa [hx] at hmem
    · intro hc x hx
      change cosocleMap hπ e he x ∈ W
      rwa [hx]

/-- Theorem 4B (Cosocle Splitting): ExpModule pi (muPart e P (cosocleJump W)) is isomorphic to L. -/
theorem cosocle_sub_equiv {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P)
    (L : CosocleSub π (ExpModule π e)) :
    Nonempty (ExpModule π (muPart e P (cosocleJump (Res R) e P (cosocleSubEquiv hπ e he L))) ≃ₗ[R]
      L.1) := by
  classical
  have _ : Finite (ExpModule π e) := finite_expModule hπ hq hR e
  let W := cosocleSubEquiv hπ e he L
  let d := cosocleJump (Res R) e P W
  obtain ⟨u, huG, huLI, huW⟩ := exists_cosocle_flag_basis (Res R) e he hP W
  let v : Fin ℓ → ExpModule π e := fun i i' =>
    if e i' ≤ e i then
      Ideal.Quotient.mk (Ideal.span {π ^ (e i')}) (liftRes (u i i'))
    else 0
  have hv_ord : ∀ i : Fin ℓ, π ^ (e i) • v i = 0 := by
    intro i; funext i'
    dsimp only [v, Pi.smul_apply, Pi.zero_apply]
    split_ifs with hle
    · change Ideal.Quotient.mk (Ideal.span {π ^ (e i')}) (π ^ (e i) * liftRes (u i i')) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (pow_dvd_pow π hle) _
    · simp
  have hv_cosoc : ∀ i : Fin ℓ, cosocleMap hπ e he (v i) = u i := by
    intro i; funext i'
    dsimp only [cosocleMap, LinearMap.coe_mk, AddHom.coe_mk, v]
    split_ifs with hle
    · rw [redCoord_mk, residue_liftRes]
    · rw [map_zero]
      exact (huG i i' (lt_of_not_ge hle)).symm
  let Ψ : Module.End R (ExpModule π e) := expLinearMap π e v hv_ord
  have hΨ_cosoc : ∀ x : ExpModule π e,
      cosocleMap hπ e he (Ψ x) = ∑ i : Fin ℓ, cosocleMap hπ e he x i • u i := by
    intro x
    have hr : ∀ i, ∃ r : R, Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) r = x i :=
      fun i => Ideal.Quotient.mk_surjective (x i)
    choose r hr using hr
    have hx : x = fun i => Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r i) :=
      funext fun i => (hr i).symm
    rw [hx]
    change cosocleMap hπ e he
      (expLinearMap π e v hv_ord (fun i => Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r i))) = _
    rw [expLinearMap_mk, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hv_cosoc i]
    funext i'
    rfl
  have hspan_u : ⊤ ≤ Submodule.span (Res R) (Set.range u) := by
    have htop : Submodule.span (Res R) (Set.range u) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card huLI, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin])
    exact htop.ge
  let bu : Module.Basis (Fin ℓ) (Res R) (Fin ℓ → Res R) := Module.Basis.mk huLI hspan_u
  have hΨ_surj_mod : ∀ x : ExpModule π e, ∃ z y : ExpModule π e, x = Ψ z + π • y := by
    intro x
    let c : Fin ℓ → Res R := fun i => bu.repr (cosocleMap hπ e he x) i
    obtain ⟨z, hz⟩ := cosocleMap_surjective hπ e he c
    have hdiff : cosocleMap hπ e he (x - Ψ z) = 0 := by
      rw [map_sub, hΨ_cosoc, hz]
      have hsum : ∑ i : Fin ℓ, c i • u i = cosocleMap hπ e he x := by
        have := bu.sum_repr (cosocleMap hπ e he x)
        simpa [bu, c] using this
      rw [hsum, sub_self]
    obtain ⟨y, hy⟩ := (cosocleMap_eq_zero_iff hπ e he _).mp hdiff
    exact ⟨z, y, by rw [← hy]; abel⟩
  have hΨ_surj_pow : ∀ t : ℕ, ∀ x : ExpModule π e, ∃ z y : ExpModule π e, x = Ψ z + π ^ t • y := by
    intro t
    induction t with
    | zero => intro x; exact ⟨0, x, by simp⟩
    | succ t ih =>
      intro x
      obtain ⟨z₁, y₁, hx₁⟩ := ih x
      obtain ⟨z₂, y₂, hy₁⟩ := hΨ_surj_mod y₁
      refine ⟨z₁ + π ^ t • z₂, y₂, ?_⟩
      rw [hx₁, hy₁, smul_add, map_add, map_smul, ← mul_smul, pow_succ]
      abel
  have hΨ_surj : Function.Surjective Ψ := by
    intro x
    obtain ⟨z, y, hxy⟩ := hΨ_surj_pow P x
    rw [pi_pow_annihilates_expModule π e hP y, add_zero] at hxy
    exact ⟨z, hxy.symm⟩
  have hΨ_bij : Function.Bijective Ψ := Finite.surjective_iff_bijective.mp hΨ_surj
  let Ψe : ExpModule π e ≃ₗ[R] ExpModule π e := LinearEquiv.ofBijective Ψ hΨ_bij
  have hj_lt : ∀ i : Fin ℓ, e i - 1 < P := fun i => by have := he i; have := hP i; omega
  let inclCoord : (i : Fin ℓ) →
      UniformizerQuotient π (muPart e P d i) →ₗ[R] UniformizerQuotient π (e i) := fun i =>
    if h : posInLevel e i < d ⟨e i - 1, hj_lt i⟩ then
      have hmu : muPart e P d i = e i - 1 := by unfold muPart; rw [dif_pos (hj_lt i), if_pos h]
      Submodule.liftQ (Ideal.span {π ^ (muPart e P d i)})
        (LinearMap.toSpanSingleton R (UniformizerQuotient π (e i))
          (Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) π))
        (by
          intro r hr
          rw [Ideal.mem_span_singleton] at hr
          rw [LinearMap.mem_ker]
          obtain ⟨s, rfl⟩ := hr
          change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π ^ (muPart e P d i) * s * π) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hmu]
          have hm : e i = (e i - 1) + 1 := by have := he i; omega
          refine ⟨s, ?_⟩
          conv_rhs => rw [hm, pow_succ]
          ring)
    else
      have hmu : muPart e P d i = e i := by unfold muPart; rw [dif_pos (hj_lt i), if_neg h]
      Submodule.liftQ (Ideal.span {π ^ (muPart e P d i)})
        (LinearMap.toSpanSingleton R (UniformizerQuotient π (e i))
          (Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) 1))
        (by
          intro r hr
          rw [Ideal.mem_span_singleton] at hr
          rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r * 1) = 0
          rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← hmu]
          exact hr)
  have hincl_inj : ∀ i : Fin ℓ, Function.Injective (inclCoord i) := by
    intro i
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    dsimp only [inclCoord] at hy
    by_cases hp : posInLevel e i < d ⟨e i - 1, hj_lt i⟩
    · rw [dif_pos hp] at hy
      have hmu : muPart e P d i = e i - 1 := by unfold muPart; rw [dif_pos (hj_lt i), if_pos hp]
      change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r * π) = 0 at hy
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
      have hm : e i = (e i - 1) + 1 := by have := he i; omega
      rw [hm, pow_succ, mul_comm r π, mul_comm (π ^ (e i - 1)) π,
        mul_dvd_mul_iff_left hπ.ne_zero] at hy
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hmu]
      exact hy
    · rw [dif_neg hp] at hy
      have hmu : muPart e P d i = e i := by unfold muPart; rw [dif_pos (hj_lt i), if_neg hp]
      change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r * 1) = 0 at hy
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← hmu] at hy
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hy
  have hincl_range : ∀ (i : Fin ℓ) (z : UniformizerQuotient π (e i)),
      z ∈ LinearMap.range (inclCoord i) ↔
        (posInLevel e i < d ⟨e i - 1, hj_lt i⟩ → redCoord hπ (e i) (he i) z = 0) := by
    intro i z
    by_cases hp : posInLevel e i < d ⟨e i - 1, hj_lt i⟩
    · simp only [hp, forall_true_left, redCoord_eq_zero_iff hπ (e i) (he i)]
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨Ideal.Quotient.mk _ r, ?_⟩
        dsimp only [inclCoord]
        rw [dif_pos hp]
        change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r * π) =
          Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π * r)
        rw [mul_comm]
      · rintro ⟨y, rfl⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨Ideal.Quotient.mk _ r, ?_⟩
        dsimp only [inclCoord]
        rw [dif_pos hp]
        change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r * π) =
          Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (π * r)
        rw [mul_comm]
    · simp only [hp, IsEmpty.forall_iff, iff_true]
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨Ideal.Quotient.mk _ r, ?_⟩
      dsimp only [inclCoord]
      rw [dif_neg hp]
      change Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) (r * 1) =
        Ideal.Quotient.mk (Ideal.span {π ^ (e i)}) r
      rw [mul_one]
  let iMap : ExpModule π (muPart e P d) →ₗ[R] ExpModule π e :=
    { toFun := fun y i => inclCoord i (y i)
      map_add' := fun y₁ y₂ => funext fun i => map_add _ _ _
      map_smul' := fun r y => funext fun i => (inclCoord i).map_smul r (y i) }
  have hiMap_inj : Function.Injective iMap := fun y₁ y₂ h =>
    funext fun i => hincl_inj i (congrFun h i)
  let compMap : ExpModule π (muPart e P d) →ₗ[R] ExpModule π e := Ψe.toLinearMap.comp iMap
  have hcomp_inj : Function.Injective compMap := Ψe.injective.comp hiMap_inj
  have hcomp_range : LinearMap.range compMap = L.1 := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hW_mem : cosocleMap hπ e he (Ψ (iMap y)) ∈ W := by
        rw [hΨ_cosoc, huW]
        intro i h hlt
        exact (hincl_range i (iMap y i)).mp ⟨y i, rfl⟩ hlt
      exact hW_mem (Ψ (iMap y)) rfl
    · intro hxL
      let z := Ψe.symm x
      have hzx : Ψ z = x := Ψe.apply_symm_apply x
      have hW_mem : cosocleMap hπ e he (Ψ z) ∈ W := by
        intro x' hx'
        have hdiff : cosocleMap hπ e he (x' - x) = 0 := by
          rw [map_sub, hx', hzx, sub_self]
        obtain ⟨y, hy⟩ := (cosocleMap_eq_zero_iff hπ e he _).mp hdiff
        have hx'_eq : x' = x + π • y := by rw [← hy]; abel
        rw [hx'_eq]
        exact L.1.add_mem hxL (L.2 y)
      rw [hΨ_cosoc, huW] at hW_mem
      have hcoord : ∀ i : Fin ℓ, ∃ yi : UniformizerQuotient π (muPart e P d i),
          inclCoord i yi = z i :=
        fun i => (hincl_range i (z i)).mpr (fun hlt => hW_mem i (hj_lt i) hlt)
      choose y hy using hcoord
      refine ⟨y, ?_⟩
      change Ψ (iMap y) = x
      have hi : iMap y = z := funext hy
      rw [hi, hzx]
  exact ⟨(LinearEquiv.ofInjective compMap hcomp_inj).trans (LinearEquiv.ofEq _ _ hcomp_range)⟩

/-! #### Theorem 4C (Uniqueness of jump profile from module isomorphism) -/

theorem muPart_unique_of_equiv {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 1 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P)
    {d₁ d₂ : Fin P → ℕ} (hd₁ : ValidProfile e P d₁) (hd₂ : ValidProfile e P d₂)
    (heqv : Nonempty (ExpModule π (muPart e P d₁) ≃ₗ[R] ExpModule π (muPart e P d₂))) :
    d₁ = d₂ := by
  obtain ⟨φ⟩ := heqv
  have hsum_eq : ∀ a : ℕ,
      ∑ i : Fin ℓ, min (muPart e P d₁ i) a = ∑ i : Fin ℓ, min (muPart e P d₂ i) a := by
    intro a
    have hcard : Nat.card {x : ExpModule π (muPart e P d₁) // π ^ a • x = 0} =
        Nat.card {x : ExpModule π (muPart e P d₂) // π ^ a • x = 0} := by
      apply Nat.card_congr
      refine
        { toFun := fun x => ⟨φ x.1, by rw [← map_smul, x.2, map_zero]⟩
          invFun := fun y => ⟨φ.symm y.1, by rw [← map_smul, y.2, map_zero]⟩
          left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
    rw [card_pi_torsion_expModule hπ (by omega) hR,
      card_pi_torsion_expModule hπ (by omega) hR] at hcard
    exact Nat.pow_right_injective hq hcard
  have hstep : ∀ (d : Fin P → ℕ) (hd : ValidProfile e P d) (j : Fin P),
      ∑ i : Fin ℓ, min (muPart e P d i) (j.1 + 1) -
        ∑ i : Fin ℓ, min (muPart e P d i) j.1 =
      (Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ e i)).card - d j := by
    intro d hd j
    have hdiff_sum : ∑ i : Fin ℓ, min (muPart e P d i) (j.1 + 1) -
        ∑ i : Fin ℓ, min (muPart e P d i) j.1 =
        (Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ muPart e P d i)).card := by
      have hterm : ∀ i : Fin ℓ,
          min (muPart e P d i) (j.1 + 1) =
            min (muPart e P d i) j.1 + (if j.1 + 1 ≤ muPart e P d i then 1 else 0) := by
        intro i; split_ifs <;> omega
      have hadd : ∑ i : Fin ℓ, min (muPart e P d i) (j.1 + 1) =
          (∑ i : Fin ℓ, min (muPart e P d i) j.1) +
            (Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ muPart e P d i)).card := by
        rw [Finset.card_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hterm i
      omega
    rw [hdiff_sum]
    have hsplit : Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ e i) =
        Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ muPart e P d i) ∪
        Finset.univ.filter (fun i : Fin ℓ => e i = j.1 + 1 ∧ posInLevel e i < d j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have hj_lt : e i - 1 < P := by have := he i; have := hP i; omega
      unfold muPart
      rw [dif_pos hj_lt]
      by_cases heq : e i = j.1 + 1
      · have hj' : (⟨e i - 1, hj_lt⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
        rw [hj']
        split_ifs with hp <;> omega
      · split_ifs <;> omega
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ muPart e P d i))
        (Finset.univ.filter (fun i : Fin ℓ => e i = j.1 + 1 ∧ posInLevel e i < d j)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hj_lt : e i - 1 < P := by have := he i; have := hP i; omega
      have hj' : (⟨e i - 1, hj_lt⟩ : Fin P) = j := Fin.ext (by dsimp only; omega)
      unfold muPart at h1
      rw [dif_pos hj_lt, hj', if_pos h2.2] at h1
      omega
    have hcard_drop : (Finset.univ.filter (fun i : Fin ℓ => e i = j.1 + 1 ∧ posInLevel e i < d j)).card =
        d j := card_level_lt e (j.1 + 1) (d j) (hd j)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_drop]
    omega
  funext j
  have h1 := hstep d₁ hd₁ j
  have h2 := hstep d₂ hd₂ j
  rw [hsum_eq (j.1 + 1), hsum_eq j.1] at h1
  have hle1 : d₁ j ≤ (Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ e i)).card := by
    calc
      d₁ j ≤ levelMult e (j.1 + 1) := hd₁ j
      _ ≤ (Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ e i)).card := by
        apply Finset.card_le_card
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have hle2 : d₂ j ≤ (Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ e i)).card := by
    calc
      d₂ j ≤ levelMult e (j.1 + 1) := hd₂ j
      _ ≤ (Finset.univ.filter (fun i : Fin ℓ => j.1 + 1 ≤ e i)).card := by
        apply Finset.card_le_card
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  omega

/-! ### Section 5: Automorphism group cardinality of ExpModule pi mu -/

abbrev Supp {ℓ : ℕ} (μ : Fin ℓ → ℕ) := {i : Fin ℓ // 0 < μ i}

def flagEndSubmodule (K : Type*) [Field K] {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    Submodule K (Module.End K (Supp μ → K)) where
  carrier := {g | ∀ (i j : Supp μ), μ j.1 < μ i.1 → g (Pi.single j 1) i = 0}
  add_mem' := fun ha hb i j hij => by simp [ha i j hij, hb i j hij]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun s _ ha i j hij => by simp [ha i j hij]

abbrev FlagEnd (K : Type*) [Field K] {ℓ : ℕ} (μ : Fin ℓ → ℕ) :=
  ↥(flagEndSubmodule K μ)

abbrev FlagAut (K : Type*) [Field K] {ℓ : ℕ} (μ : Fin ℓ → ℕ) :=
  {g : (Supp μ → K) ≃ₗ[K] (Supp μ → K) //
    ∀ (i j : Supp μ), μ j.1 < μ i.1 → g (Pi.single j 1) i = 0}

lemma uniformizerQuotient_zero_eq {R : Type*} [CommRing R] (π : R) (x y : UniformizerQuotient π 0) :
    x = y := by
  have htop : Ideal.span ({π ^ 0} : Set R) = ⊤ := by rw [pow_zero, Ideal.span_singleton_one]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq.mpr (by rw [htop]; trivial)

lemma expModule_eq_sum_gen {R : Type*} [CommRing R] (π : R) {ℓ : ℕ} (μ : Fin ℓ → ℕ)
    (r : Fin ℓ → R) :
    (fun i : Fin ℓ => (Ideal.Quotient.mk (Ideal.span {π ^ (μ i)}) (r i) : UniformizerQuotient π (μ i))) =
      ∑ j : Fin ℓ, r j • expGen π μ j := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [Pi.smul_apply, expGen, Pi.single_eq_same]
    change Ideal.Quotient.mk (Ideal.span {π ^ (μ i)}) (r i) =
      Ideal.Quotient.mk (Ideal.span {π ^ (μ i)}) (r i * 1)
    rw [mul_one]
  · intro j _ hji
    simp [expGen, Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma expGen_pi_pow {R : Type*} [CommRing R] (π : R) {ℓ : ℕ} (μ : Fin ℓ → ℕ) (j : Fin ℓ) :
    π ^ (μ j) • expGen π μ j = 0 := by
  funext i
  by_cases h : i = j
  · subst h
    simp only [Pi.smul_apply, expGen, Pi.single_eq_same, Pi.zero_apply]
    change Ideal.Quotient.mk (Ideal.span {π ^ (μ i)}) (π ^ (μ i) * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  · simp [expGen, Pi.single_eq_of_ne h]

noncomputable def redMod {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    ExpModule π μ →ₗ[R] (Supp μ → Res R) where
  toFun x i := redCoord hπ (μ i.1) i.2 (x i.1)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r x := funext fun i => (redCoord hπ (μ i.1) i.2).map_smul r (x i.1)

lemma redMod_surjective {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    Function.Surjective (redMod hπ μ) := by
  intro c
  refine ⟨fun i => if hi : 0 < μ i then
      Ideal.Quotient.mk (Ideal.span {π ^ (μ i)}) (liftRes (c ⟨i, hi⟩))
    else 0, ?_⟩
  funext ⟨i, hi⟩
  change redCoord hπ (μ i) hi
    (if hi' : 0 < μ i then Ideal.Quotient.mk (Ideal.span {π ^ (μ i)}) (liftRes (c ⟨i, hi'⟩)) else 0) =
    c ⟨i, hi⟩
  rw [dif_pos hi, redCoord_mk, residue_liftRes]

lemma redMod_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ) (x : ExpModule π μ) :
    redMod hπ μ x = 0 ↔ ∃ y : ExpModule π μ, x = π • y := by
  constructor
  · intro hx
    have hcoord : ∀ i : Fin ℓ, ∃ yi : UniformizerQuotient π (μ i), x i = π • yi := by
      intro i
      by_cases hi : 0 < μ i
      · exact (redCoord_eq_zero_iff hπ (μ i) hi (x i)).mp (congrFun hx ⟨i, hi⟩)
      · have h0 : μ i = 0 := by omega
        refine ⟨0, ?_⟩
        rw [smul_zero]
        have : ∀ z : UniformizerQuotient π (μ i), z = 0 := by
          rw [h0]; intro z; exact uniformizerQuotient_zero_eq π z 0
        exact this (x i)
    choose y hy using hcoord
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    funext ⟨i, hi⟩
    exact (redCoord_eq_zero_iff hπ (μ i) hi (π • y i)).mpr ⟨y i, rfl⟩

noncomputable def redEndLin {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ)
    (f : Module.End R (ExpModule π μ)) : Module.End (Res R) (Supp μ → Res R) where
  toFun c := ∑ j : Supp μ, c j • redMod hπ μ (f (expGen π μ j.1))
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul]

lemma redEndLin_single {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ)
    (f : Module.End R (ExpModule π μ)) (j : Supp μ) :
    redEndLin hπ μ f (Pi.single j 1) = redMod hπ μ (f (expGen π μ j.1)) := by
  classical
  change ∑ k : Supp μ, ((Pi.single j (1 : Res R) : Supp μ → Res R) k) •
      redMod hπ μ (f (expGen π μ k.1)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma redEndLin_mem_flag {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ)
    (f : Module.End R (ExpModule π μ)) :
    redEndLin hπ μ f ∈ flagEndSubmodule (Res R) μ := by
  intro i j hij
  rw [redEndLin_single]
  change redCoord hπ (μ i.1) i.2 (f (expGen π μ j.1) i.1) = 0
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f (expGen π μ j.1) i.1)
  have hord : π ^ (μ j.1) • (f (expGen π μ j.1) i.1) = 0 := by
    have h1 : f (π ^ (μ j.1) • expGen π μ j.1) = 0 := by
      rw [expGen_pi_pow, map_zero]
    rw [map_smul] at h1
    exact congrFun h1 i.1
  rw [← hr] at hord ⊢
  rw [redCoord_mk, residue_eq_zero_iff_dvd hπ]
  change Ideal.Quotient.mk (Ideal.span {π ^ (μ i.1)}) (π ^ (μ j.1) * r) = 0 at hord
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    pi_pow_dvd_mul_iff hπ.ne_zero] at hord
  exact dvd_trans (dvd_pow_self π (by omega)) hord

lemma redEndLin_comp_redMod {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ)
    (f : Module.End R (ExpModule π μ)) (x : ExpModule π μ) :
    redEndLin hπ μ f (redMod hπ μ x) = redMod hπ μ (f x) := by
  classical
  have hr : ∀ j : Fin ℓ, ∃ r : R, Ideal.Quotient.mk (Ideal.span {π ^ (μ j)}) r = x j :=
    fun j => Ideal.Quotient.mk_surjective (x j)
  choose r hr using hr
  have hx : x = ∑ j : Fin ℓ, r j • expGen π μ j := by
    rw [← expModule_eq_sum_gen π μ r]
    exact funext fun j => (hr j).symm
  conv_rhs => rw [hx, map_sum, map_sum]
  change ∑ j : Supp μ, redMod hπ μ x j • redMod hπ μ (f (expGen π μ j.1)) =
    ∑ j : Fin ℓ, redMod hπ μ (f (r j • expGen π μ j))
  have hterm : ∀ j : Fin ℓ, redMod hπ μ (f (r j • expGen π μ j)) =
      (IsLocalRing.residue R (r j)) • redMod hπ μ (f (expGen π μ j)) := by
    intro j
    rw [map_smul, map_smul]
    funext k
    rfl
  simp_rw [hterm]
  have hzero : ∀ j : Fin ℓ, ¬ 0 < μ j →
      (IsLocalRing.residue R (r j)) • redMod hπ μ (f (expGen π μ j)) = 0 := by
    intro j hj
    have h0 : μ j = 0 := by omega
    have hgen0 : expGen π μ j = 0 := by
      funext k
      by_cases hk : k = j
      · subst hk
        have : ∀ z : UniformizerQuotient π (μ k), z = 0 := by
          rw [h0]; intro z; exact uniformizerQuotient_zero_eq π z 0
        exact this _
      · simp [expGen, Pi.single_eq_of_ne hk]
    rw [hgen0, map_zero, map_zero, smul_zero]
  have hsum_sub : ∑ j : Fin ℓ, (IsLocalRing.residue R (r j)) • redMod hπ μ (f (expGen π μ j)) =
      ∑ j : Supp μ, (IsLocalRing.residue R (r j.1)) • redMod hπ μ (f (expGen π μ j.1)) := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : Fin ℓ => 0 < μ j)]
    have h0 : ∑ j : {j : Fin ℓ // ¬ 0 < μ j},
        (IsLocalRing.residue R (r j.1)) • redMod hπ μ (f (expGen π μ j.1)) = 0 :=
      Finset.sum_eq_zero fun j _ => hzero j.1 j.2
    rw [h0, add_zero]
  rw [hsum_sub]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change redCoord hπ (μ j.1) j.2 (x j.1) = IsLocalRing.residue R (r j.1)
  rw [← hr j.1, redCoord_mk]

noncomputable def redEnd {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    Module.End R (ExpModule π μ) →+ FlagEnd (Res R) μ where
  toFun f := ⟨redEndLin hπ μ f, redEndLin_mem_flag hπ μ f⟩
  map_zero' := by
    apply Subtype.ext
    apply LinearMap.ext; intro c
    change ∑ j : Supp μ, c j • redMod hπ μ ((0 : Module.End R (ExpModule π μ)) (expGen π μ j.1)) = 0
    simp
  map_add' f₁ f₂ := by
    apply Subtype.ext
    apply LinearMap.ext; intro c
    change ∑ j : Supp μ, c j • redMod hπ μ ((f₁ + f₂) (expGen π μ j.1)) =
      (∑ j : Supp μ, c j • redMod hπ μ (f₁ (expGen π μ j.1))) +
      (∑ j : Supp μ, c j • redMod hπ μ (f₂ (expGen π μ j.1)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.add_apply, map_add, smul_add]

lemma redEnd_surjective {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    Function.Surjective (redEnd hπ μ) := by
  classical
  intro g
  let v : Fin ℓ → ExpModule π μ := fun j i =>
    if hj : 0 < μ j then
      if hi : 0 < μ i then
        Ideal.Quotient.mk (Ideal.span {π ^ (μ i)}) (liftRes (g.1 (Pi.single ⟨j, hj⟩ 1) ⟨i, hi⟩))
      else 0
    else 0
  have hv_ord : ∀ j : Fin ℓ, π ^ (μ j) • v j = 0 := by
    intro j; funext i
    dsimp only [v, Pi.smul_apply, Pi.zero_apply]
    split_ifs with hj hi
    · by_cases hle : μ i ≤ μ j
      · change Ideal.Quotient.mk (Ideal.span {π ^ (μ i)})
          (π ^ (μ j) * liftRes (g.1 (Pi.single ⟨j, hj⟩ 1) ⟨i, hi⟩)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_left (pow_dvd_pow π hle) _
      · have hlt : μ j < μ i := lt_of_not_ge hle
        have hg0 : g.1 (Pi.single ⟨j, hj⟩ 1) ⟨i, hi⟩ = 0 := g.2 ⟨i, hi⟩ ⟨j, hj⟩ hlt
        rw [hg0, liftRes_zero, map_zero, smul_zero]
    · rw [smul_zero]
    · rw [smul_zero]
  let f : Module.End R (ExpModule π μ) := expLinearMap π μ v hv_ord
  refine ⟨f, Subtype.ext ?_⟩
  apply LinearMap.ext; intro c
  have hc : c = ∑ j : Supp μ, c j • Pi.single j (1 : Res R) := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hc]
  conv_rhs => rw [hc]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul]
  congr 1
  change redEndLin hπ μ f (Pi.single j 1) = g.1 (Pi.single j 1)
  rw [redEndLin_single]
  funext i
  change redCoord hπ (μ i.1) i.2 (f (expGen π μ j.1) i.1) = g.1 (Pi.single j 1) i
  rw [expLinearMap_gen]
  dsimp only [v]
  rw [dif_pos j.2, dif_pos i.2, redCoord_mk, residue_liftRes]

lemma bijective_iff_redEnd_bijective {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π)
    {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (μ : Fin ℓ → ℕ) (f : Module.End R (ExpModule π μ)) :
    Function.Bijective f ↔ Function.Bijective (redEnd hπ μ f).1 := by
  have _ : Finite (Res R) := Nat.finite_of_card_ne_zero (hR.trans_ne hq.ne')
  have _ : Finite (ExpModule π μ) := finite_expModule hπ hq hR μ
  have _ : Finite (Supp μ → Res R) := Pi.finite
  rw [← Finite.surjective_iff_bijective, ← Finite.surjective_iff_bijective]
  constructor
  · intro hf c
    obtain ⟨x, hx⟩ := redMod_surjective hπ μ c
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨redMod hπ μ y, ?_⟩
    change redEndLin hπ μ f (redMod hπ μ y) = c
    rw [redEndLin_comp_redMod, hx]
  · intro hg
    have hstep : ∀ x : ExpModule π μ, ∃ z y : ExpModule π μ, x = f z + π • y := by
      intro x
      obtain ⟨c, hc⟩ := hg (redMod hπ μ x)
      obtain ⟨z, hz⟩ := redMod_surjective hπ μ c
      have hdiff : redMod hπ μ (x - f z) = 0 := by
        rw [map_sub, ← redEndLin_comp_redMod, hz]
        change redMod hπ μ x - (redEnd hπ μ f).1 c = 0
        rw [hc, sub_self]
      obtain ⟨y, hy⟩ := (redMod_eq_zero_iff hπ μ _).mp hdiff
      exact ⟨z, y, by rw [← hy]; abel⟩
    have hpow : ∀ t : ℕ, ∀ x : ExpModule π μ, ∃ z y : ExpModule π μ, x = f z + π ^ t • y := by
      intro t
      induction t with
      | zero => intro x; exact ⟨0, x, by simp⟩
      | succ t ih =>
        intro x
        obtain ⟨z₁, y₁, hx₁⟩ := ih x
        obtain ⟨z₂, y₂, hy₁⟩ := hstep y₁
        refine ⟨z₁ + π ^ t • z₂, y₂, ?_⟩
        rw [hx₁, hy₁, smul_add, map_add, map_smul, ← mul_smul, pow_succ]
        abel
    intro x
    let P := Finset.univ.sup μ
    have hP : ∀ i : Fin ℓ, μ i ≤ P := fun i => Finset.le_sup (Finset.mem_univ i)
    obtain ⟨z, y, hxy⟩ := hpow P x
    rw [pi_pow_annihilates_expModule π μ hP y, add_zero] at hxy
    exact ⟨z, hxy.symm⟩

theorem card_aut_expModule {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 0 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    Nat.card (ExpModule π μ ≃ₗ[R] ExpModule π μ) =
      Nat.card (FlagAut (Res R) μ) *
        ∏ j : Fin ℓ, ∏ i : Fin ℓ, q ^ min (μ i - 1) (μ j) := by
  classical
  have _ : Finite (Res R) := Nat.finite_of_card_ne_zero (hR.trans_ne hq.ne')
  have _ : Finite (ExpModule π μ) := finite_expModule hπ hq hR μ
  have _ : Finite (Supp μ → Res R) := Pi.finite
  let sec : FlagEnd (Res R) μ → Module.End R (ExpModule π μ) :=
    fun g => Classical.choose (redEnd_surjective hπ μ g)
  have hsec : ∀ g, redEnd hπ μ (sec g) = g :=
    fun g => Classical.choose_spec (redEnd_surjective hπ μ g)
  let eProd : Module.End R (ExpModule π μ) ≃ FlagEnd (Res R) μ × (redEnd hπ μ).ker :=
    { toFun := fun f => (redEnd hπ μ f, ⟨f - sec (redEnd hπ μ f), by simp [map_sub, hsec]⟩)
      invFun := fun p => sec p.1 + p.2.1
      left_inv := fun f => by simp
      right_inv := fun ⟨g, ⟨z, hz⟩⟩ => by
        have hfg : redEnd hπ μ (sec g + z) = g := by
          rw [map_add, hsec, hz, add_zero]
        refine Prod.ext hfg (Subtype.ext ?_)
        dsimp only
        rw [hfg]
        abel }
  let eAut : (ExpModule π μ ≃ₗ[R] ExpModule π μ) ≃
      {f : Module.End R (ExpModule π μ) // Function.Bijective f} :=
    { toFun := fun φ => ⟨φ.toLinearMap, φ.bijective⟩
      invFun := fun f => LinearEquiv.ofBijective f.1 f.2
      left_inv := fun φ => by apply LinearEquiv.ext; intro x; rfl
      right_inv := fun f => by apply Subtype.ext; apply LinearMap.ext; intro x; rfl }
  let eFlagAut : FlagAut (Res R) μ ≃ {g : FlagEnd (Res R) μ // Function.Bijective g.1} :=
    { toFun := fun g => ⟨⟨g.1.toLinearMap, g.2⟩, g.1.bijective⟩
      invFun := fun g => ⟨LinearEquiv.ofBijective g.1.1 g.2, g.1.2⟩
      left_inv := fun g => by apply Subtype.ext; apply LinearEquiv.ext; intro c; rfl
      right_inv := fun g => by apply Subtype.ext; apply Subtype.ext; apply LinearMap.ext; intro c; rfl }
  let eBij : {f : Module.End R (ExpModule π μ) // Function.Bijective f} ≃
      {g : FlagEnd (Res R) μ // Function.Bijective g.1} × (redEnd hπ μ).ker :=
    { toFun := fun f =>
        (⟨(eProd f.1).1, (bijective_iff_redEnd_bijective hπ hq hR μ f.1).mp f.2⟩, (eProd f.1).2)
      invFun := fun p =>
        ⟨eProd.symm (p.1.1, p.2), by
          rw [bijective_iff_redEnd_bijective hπ hq hR μ]
          have h1 : redEnd hπ μ (eProd.symm (p.1.1, p.2)) = p.1.1 := by
            have := eProd.apply_symm_apply (p.1.1, p.2)
            exact congrArg Prod.fst this
          rw [h1]
          exact p.1.2⟩
      left_inv := fun f => Subtype.ext (eProd.symm_apply_apply f.1)
      right_inv := fun ⟨⟨g, hg⟩, k⟩ => by
        dsimp only
        have h1 : (eProd (eProd.symm (g, k))).1 = g := congrArg Prod.fst (eProd.apply_symm_apply (g, k))
        have h2 : (eProd (eProd.symm (g, k))).2 = k := congrArg Prod.snd (eProd.apply_symm_apply (g, k))
        exact Prod.ext (Subtype.ext h1) h2 }
  let eKer : (redEnd hπ μ).ker ≃
      ((j : Fin ℓ) → (i : Fin ℓ) →
        {x : UniformizerQuotient π (μ i) //
          (∃ y : UniformizerQuotient π (μ i), x = π • y) ∧ π ^ (μ j) • x = 0}) :=
    { toFun := fun f j i =>
        ⟨f.1 (expGen π μ j) i, by
          constructor
          · by_cases hj : 0 < μ j
            · have hf0 : redEndLin hπ μ f.1 = 0 := congrArg Subtype.val f.2
              have hrm0 : redMod hπ μ (f.1 (expGen π μ j)) = 0 := by
                rw [← redEndLin_single hπ μ f.1 ⟨j, hj⟩, hf0]; rfl
              obtain ⟨y, hy⟩ := (redMod_eq_zero_iff hπ μ _).mp hrm0
              exact ⟨y i, congrFun hy i⟩
            · have h0 : μ j = 0 := by omega
              have hgen0 : expGen π μ j = 0 := by
                funext k
                by_cases hk : k = j
                · subst hk
                  have : ∀ z : UniformizerQuotient π (μ k), z = 0 := by
                    rw [h0]; intro z; exact uniformizerQuotient_zero_eq π z 0
                  exact this _
                · simp [expGen, Pi.single_eq_of_ne hk]
              rw [hgen0, map_zero]
              exact ⟨0, by simp⟩
          · have h1 : f.1 (π ^ (μ j) • expGen π μ j) = 0 := by rw [expGen_pi_pow, map_zero]
            rw [map_smul] at h1
            exact congrFun h1 i⟩
      invFun := fun v =>
        ⟨expLinearMap π μ (fun j i => (v j i).1) (fun j => funext fun i => (v j i).2.2), by
          change redEnd hπ μ _ = 0
          apply Subtype.ext
          apply LinearMap.ext; intro c
          change ∑ j : Supp μ, c j •
              redMod hπ μ (expLinearMap π μ (fun j i => (v j i).1) _ (expGen π μ j.1)) = 0
          apply Finset.sum_eq_zero
          intro j _
          rw [expLinearMap_gen]
          have hrm0 : redMod hπ μ (fun i => (v j.1 i).1) = 0 := by
            rw [redMod_eq_zero_iff]
            have hc : ∀ i : Fin ℓ, ∃ y : UniformizerQuotient π (μ i), (v j.1 i).1 = π • y :=
              fun i => (v j.1 i).2.1
            choose y hy using hc
            exact ⟨y, funext hy⟩
          rw [hrm0, smul_zero]⟩
      left_inv := fun f => by
        apply Subtype.ext
        apply LinearMap.ext; intro x
        have hr : ∀ j : Fin ℓ, ∃ r : R, Ideal.Quotient.mk (Ideal.span {π ^ (μ j)}) r = x j :=
          fun j => Ideal.Quotient.mk_surjective (x j)
        choose r hr using hr
        have hx : x = ∑ j : Fin ℓ, r j • expGen π μ j := by
          rw [← expModule_eq_sum_gen π μ r]
          exact funext fun j => (hr j).symm
        rw [hx, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, expLinearMap_gen]
      right_inv := fun v => by
        funext j i
        apply Subtype.ext
        exact congrFun (expLinearMap_gen π μ (fun j i => (v j i).1) _ j) i }
  rw [Nat.card_congr (eAut.trans eBij), Nat.card_prod, ← Nat.card_congr eFlagAut,
    Nat.card_congr eKer, Nat.card_pi]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact card_pi_mul_torsion hπ hq hR (μ i) (μ j)

/-! ### Section 6: Master counting formula, finite-field transport, and OMA.solution -/

abbrev Profile (ℓ P : ℕ) := Fin P → Fin (ℓ + 1)

def profileVal {ℓ P : ℕ} (d : Profile ℓ P) : Fin P → ℕ := fun j => (d j).1

lemma levelMult_lt {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) : levelMult e m < ℓ + 1 := by
  unfold levelMult
  calc
    (Finset.univ.filter (fun i : Fin ℓ => e i = m)).card ≤ Finset.univ.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = ℓ := by simp
    _ < ℓ + 1 := Nat.lt_succ_self ℓ

noncomputable def socleProfile (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ)
    (W : Submodule K (Fin ℓ → K)) : Profile ℓ P :=
  fun j => ⟨socleJump K e P W j, lt_of_le_of_lt (socleJump_valid K e P W j) (levelMult_lt e _)⟩

noncomputable def cosocleProfile (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ)
    (W : Submodule K (Fin ℓ → K)) : Profile ℓ P :=
  fun j => ⟨cosocleJump K e P W j, lt_of_le_of_lt (cosocleJump_valid K e P W j) (levelMult_lt e _)⟩

lemma kerFinrank_congr {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) [AddCommGroup M] [Module R M]
    {K₁ K₂ : Submodule R M} (h : K₁ = K₂)
    (h₁ : ∀ x ∈ K₁, π • x = 0) (h₂ : ∀ x ∈ K₂, π • x = 0) :
    kerFinrank hπ K₁ h₁ = kerFinrank hπ K₂ h₂ := by
  subst h; rfl

def expModuleCongr {R : Type*} [CommRing R] (π : R) {ℓ : ℕ} {μ₁ μ₂ : Fin ℓ → ℕ}
    (h : μ₁ = μ₂) : ExpModule π μ₁ ≃ₗ[R] ExpModule π μ₂ := by
  subst h
  exact LinearEquiv.refl R _

lemma card_pairs_eq_sum_socle_cosocle {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 1 < q)
    (hR : Nat.card (Res R) = q) [AddCommGroup M] [Module R M] [Finite M]
    [Fintype (SocleSub π M)] [Fintype (CosocleSub π M)] :
    Nat.card {xy : Module.End R M × Module.End R M //
      xy.1 * xy.2 = π • 1 ∧ xy.2 * xy.1 = π • 1} =
    ∑ p : SocleSub π M × CosocleSub π M,
      Nat.card ((M ⧸ p.1.1) ≃ₗ[R] p.2.1) * q ^ (kerFinrank hπ p.1.1 p.1.2 ^ 2) := by
  classical
  have _ : Finite (Module.End R M) :=
    Finite.of_injective (fun f : Module.End R M => (f : M → M)) DFunLike.coe_injective
  let _ : Fintype (GoodEnd π M) := Fintype.ofFinite _
  have _ : ∀ p : SocleSub π M × CosocleSub π M, Finite ((M ⧸ p.1.1) ≃ₗ[R] p.2.1) := fun p => by
    have _ : Finite (M ⧸ p.1.1) := Finite.of_surjective p.1.1.mkQ (Submodule.mkQ_surjective p.1.1)
    exact Finite.of_injective (fun φ => (φ : (M ⧸ p.1.1) → p.2.1)) DFunLike.coe_injective
  let _ : ∀ p : SocleSub π M × CosocleSub π M, Fintype ((M ⧸ p.1.1) ≃ₗ[R] p.2.1) :=
    fun _ => Fintype.ofFinite _
  rw [card_pairs_eq_sum_goodEnd hπ hq hR, ← Equiv.sum_comp (goodEndEquivSigma π).symm,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∀ φ : ((M ⧸ p.1.1) ≃ₗ[R] p.2.1),
      q ^ (kerFinrank hπ (LinearMap.ker ((goodEndEquivSigma π).symm ⟨p, φ⟩).1)
        (fun x hx => ((goodEndEquivSigma π).symm ⟨p, φ⟩).2.2 x (LinearMap.mem_ker.mp hx)) ^ 2) =
      q ^ (kerFinrank hπ p.1.1 p.1.2 ^ 2) := by
    intro φ
    have hker : LinearMap.ker ((goodEndEquivSigma π).symm ⟨p, φ⟩).1 = p.1.1 := by
      ext x
      simp only [goodEndEquivSigma, Equiv.coe_fn_symm_mk, LinearMap.mem_ker,
        LinearMap.comp_apply, Submodule.coe_subtype, ZeroMemClass.coe_eq_zero,
        LinearEquiv.coe_coe, map_eq_zero_iff φ φ.injective, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
    rw [kerFinrank_congr hπ hker]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

lemma profileVal_socleProfile (K : Type*) [Field K] {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ)
    (W : Submodule K (Fin ℓ → K)) :
    profileVal (socleProfile K e P W) = socleJump K e P W := rfl

def linearEquivConj {R A B C : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (e₁ : A ≃ₗ[R] C) (e₂ : C ≃ₗ[R] B) : (A ≃ₗ[R] B) ≃ (C ≃ₗ[R] C) where
  toFun ψ := e₁.symm.trans (ψ.trans e₂.symm)
  invFun α := e₁.trans (α.trans e₂)
  left_inv ψ := by apply LinearEquiv.ext; intro x; simp
  right_inv α := by apply LinearEquiv.ext; intro x; simp

lemma sum_ite_pair_eq {β : Type*} [Fintype β] [DecidableEq β] (a b : β) (F : β → ℕ) :
    (∑ d : β, if a = d ∧ b = d then F d else 0) = if a = b then F a else 0 := by
  by_cases hab : a = b
  · rw [if_pos hab, Finset.sum_eq_single a]
    · rw [if_pos ⟨rfl, hab.symm⟩]
    · intro d _ hne; rw [if_neg (fun h => hne h.1.symm)]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  · rw [if_neg hab]
    apply Finset.sum_eq_zero
    intro d _
    rw [if_neg (fun h => hab (h.1.trans h.2.symm))]

lemma pair_summand_eq {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 1 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P)
    (K : SocleSub π (ExpModule π e)) (L : CosocleSub π (ExpModule π e)) :
    Nat.card ((ExpModule π e ⧸ K.1) ≃ₗ[R] L.1) * q ^ (kerFinrank hπ K.1 K.2 ^ 2) =
    ∑ d : Profile ℓ P,
      if socleProfile (Res R) e P (socleSubEquiv hπ e he K) = d ∧
          cosocleProfile (Res R) e P (cosocleSubEquiv hπ e he L) = d then
        (Nat.card (FlagAut (Res R) (muPart e P (profileVal d))) *
          ∏ j : Fin ℓ, ∏ i : Fin ℓ,
            q ^ min (muPart e P (profileVal d) i - 1) (muPart e P (profileVal d) j)) *
        q ^ ((∑ j : Fin P, (d j).1) ^ 2)
      else 0 := by
  classical
  have hq0 : 0 < q := by omega
  let W₁ := socleSubEquiv hπ e he K
  let W₂ := cosocleSubEquiv hπ e he L
  obtain ⟨φK⟩ := socle_quotient_equiv hπ hq0 hR e he hP K
  obtain ⟨φL⟩ := cosocle_sub_equiv hπ hq0 hR e he hP L
  rw [sum_ite_pair_eq (socleProfile (Res R) e P W₁) (cosocleProfile (Res R) e P W₂)]
  have hrank : kerFinrank hπ K.1 K.2 = ∑ j : Fin P, (socleProfile (Res R) e P W₁ j).1 := by
    rw [kerFinrank_socleSubEquiv hπ e he K, ← sum_socleJump (Res R) e he hP W₁]
    rfl
  by_cases hprof : socleProfile (Res R) e P W₁ = cosocleProfile (Res R) e P W₂
  · rw [if_pos hprof, profileVal_socleProfile]
    have hjump_eq : socleJump (Res R) e P W₁ = cosocleJump (Res R) e P W₂ := by
      funext j
      exact congrArg (fun p : Profile ℓ P => (p j).1) hprof
    have hmu_eq : muPart e P (socleJump (Res R) e P W₁) =
        muPart e P (cosocleJump (Res R) e P W₂) := by rw [hjump_eq]
    let eIso := linearEquivConj φK ((expModuleCongr π hmu_eq).trans φL)
    rw [Nat.card_congr eIso, card_aut_expModule hπ hq0 hR, hrank]
  · rw [if_neg hprof]
    have _ : IsEmpty ((ExpModule π e ⧸ K.1) ≃ₗ[R] L.1) := by
      refine ⟨fun ψ => hprof ?_⟩
      have hiso : ExpModule π (muPart e P (socleJump (Res R) e P W₁)) ≃ₗ[R]
          ExpModule π (muPart e P (cosocleJump (Res R) e P W₂)) :=
        φK.symm.trans (ψ.trans φL.symm)
      have hjeq : socleJump (Res R) e P W₁ = cosocleJump (Res R) e P W₂ :=
        muPart_unique_of_equiv hπ hq hR e he hP
          (socleJump_valid (Res R) e P W₁) (cosocleJump_valid (Res R) e P W₂) ⟨hiso⟩
      funext j
      exact Fin.ext (congrFun hjeq j)
    let _ : Fintype ((ExpModule π e ⧸ K.1) ≃ₗ[R] L.1) := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, zero_mul]

lemma sum_double_profile {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p₁ p₂ : α → β) (F : β → ℕ) :
    ∑ W : α × α, ∑ d : β, (if p₁ W.1 = d ∧ p₂ W.2 = d then F d else 0) =
    ∑ d : β, Nat.card {W : α // p₁ W = d} * Nat.card {W : α // p₂ W = d} * F d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  have hc1 : (∑ W₁ : α, if p₁ W₁ = d then 1 else 0) = Nat.card {W : α // p₁ W = d} := by
    rw [← Finset.card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc2 : (∑ W₂ : α, if p₂ W₂ = d then 1 else 0) = Nat.card {W : α // p₂ W = d} := by
    rw [← Finset.card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    ∑ W₁ : α, ∑ W₂ : α, (if p₁ W₁ = d ∧ p₂ W₂ = d then F d else 0) =
      ∑ W₁ : α, ∑ W₂ : α, (if p₁ W₁ = d then 1 else 0) * ((if p₂ W₂ = d then 1 else 0) * F d) := by
        refine Finset.sum_congr rfl fun W₁ _ => Finset.sum_congr rfl fun W₂ _ => ?_
        split_ifs <;> simp_all
    _ = (∑ W₁ : α, if p₁ W₁ = d then 1 else 0) * ((∑ W₂ : α, if p₂ W₂ = d then 1 else 0) * F d) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = Nat.card {W : α // p₁ W = d} * Nat.card {W : α // p₂ W = d} * F d := by
        rw [hc1, hc2, mul_assoc]

lemma card_pairs_expModule_aux {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 1 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P)
    [Finite (ExpModule π e)]
    [Fintype (SocleSub π (ExpModule π e))]
    [Fintype (CosocleSub π (ExpModule π e))]
    [Fintype (Submodule (Res R) (Fin ℓ → Res R))] :
    Nat.card {xy : Module.End R (ExpModule π e) × Module.End R (ExpModule π e) //
      xy.1 * xy.2 = π • 1 ∧ xy.2 * xy.1 = π • 1} =
    ∑ d : Profile ℓ P,
      Nat.card {W : Submodule (Res R) (Fin ℓ → Res R) // socleProfile (Res R) e P W = d} *
      Nat.card {W : Submodule (Res R) (Fin ℓ → Res R) // cosocleProfile (Res R) e P W = d} *
      (Nat.card (FlagAut (Res R) (muPart e P (profileVal d))) *
        ∏ j : Fin ℓ, ∏ i : Fin ℓ,
          q ^ min (muPart e P (profileVal d) i - 1) (muPart e P (profileVal d) j)) *
      q ^ ((∑ j : Fin P, (d j).1) ^ 2) := by
  classical
  rw [card_pairs_eq_sum_socle_cosocle hπ hq hR]
  let eSC : (SocleSub π (ExpModule π e) × CosocleSub π (ExpModule π e)) ≃
      (Submodule (Res R) (Fin ℓ → Res R) × Submodule (Res R) (Fin ℓ → Res R)) :=
    (socleSubEquiv hπ e he).prodCongr (cosocleSubEquiv hπ e he)
  rw [← Equiv.sum_comp eSC.symm]
  have hrew : ∀ W : Submodule (Res R) (Fin ℓ → Res R) × Submodule (Res R) (Fin ℓ → Res R),
      Nat.card ((ExpModule π e ⧸ (eSC.symm W).1.1) ≃ₗ[R] (eSC.symm W).2.1) *
        q ^ (kerFinrank hπ (eSC.symm W).1.1 (eSC.symm W).1.2 ^ 2) =
      ∑ d : Profile ℓ P,
        if socleProfile (Res R) e P W.1 = d ∧ cosocleProfile (Res R) e P W.2 = d then
          (Nat.card (FlagAut (Res R) (muPart e P (profileVal d))) *
            ∏ j : Fin ℓ, ∏ i : Fin ℓ,
              q ^ min (muPart e P (profileVal d) i - 1) (muPart e P (profileVal d) j)) *
          q ^ ((∑ j : Fin P, (d j).1) ^ 2)
        else 0 := fun W => by
    have h1 := pair_summand_eq hπ hq hR e he hP (eSC.symm W).1 (eSC.symm W).2
    have hW1 : socleSubEquiv hπ e he (eSC.symm W).1 = W.1 :=
      (socleSubEquiv hπ e he).apply_symm_apply W.1
    have hW2 : cosocleSubEquiv hπ e he (eSC.symm W).2 = W.2 :=
      (cosocleSubEquiv hπ e he).apply_symm_apply W.2
    rwa [hW1, hW2] at h1
  simp_rw [hrew]
  rw [sum_double_profile (socleProfile (Res R) e P) (cosocleProfile (Res R) e P)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_assoc]

theorem card_pairs_expModule {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {q : ℕ} (hq : 1 < q) (hR : Nat.card (Res R) = q)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) (he : ∀ i, 0 < e i) {P : ℕ} (hP : ∀ i, e i ≤ P) :
    Nat.card {xy : Module.End R (ExpModule π e) × Module.End R (ExpModule π e) //
      xy.1 * xy.2 = π • 1 ∧ xy.2 * xy.1 = π • 1} =
    ∑ d : Profile ℓ P,
      Nat.card {W : Submodule (Res R) (Fin ℓ → Res R) // socleProfile (Res R) e P W = d} *
      Nat.card {W : Submodule (Res R) (Fin ℓ → Res R) // cosocleProfile (Res R) e P W = d} *
      (Nat.card (FlagAut (Res R) (muPart e P (profileVal d))) *
        ∏ j : Fin ℓ, ∏ i : Fin ℓ,
          q ^ min (muPart e P (profileVal d) i - 1) (muPart e P (profileVal d) j)) *
      q ^ ((∑ j : Fin P, (d j).1) ^ 2) := by
  have hq0 : 0 < q := by omega
  have _ : Finite (Res R) := Nat.finite_of_card_ne_zero (hR.trans_ne hq0.ne')
  have _ : Finite (ExpModule π e) := finite_expModule hπ hq0 hR e
  have _ : Finite (Fin ℓ → Res R) := Pi.finite
  have _ : Finite (Submodule R (ExpModule π e)) :=
    Finite.of_injective (fun S : Submodule R (ExpModule π e) => (S : Set (ExpModule π e)))
      SetLike.coe_injective
  have _ : Finite (Submodule (Res R) (Fin ℓ → Res R)) :=
    Finite.of_injective (fun S : Submodule (Res R) (Fin ℓ → Res R) => (S : Set (Fin ℓ → Res R)))
      SetLike.coe_injective
  let _ : Fintype (Submodule (Res R) (Fin ℓ → Res R)) := Fintype.ofFinite _
  let _ : Fintype (SocleSub π (ExpModule π e)) := Fintype.ofFinite _
  let _ : Fintype (CosocleSub π (ExpModule π e)) := Fintype.ofFinite _
  exact card_pairs_expModule_aux hπ hq hR e he hP

/-! #### Finite-field isomorphism transport lemmas -/

def subMapRingEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) {ℓ : ℕ}
    (W : Submodule K₁ (Fin ℓ → K₁)) : Submodule K₂ (Fin ℓ → K₂) where
  carrier := (fun c : Fin ℓ → K₁ => fun i => φ (c i)) '' (W : Set (Fin ℓ → K₁))
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, W.add_mem ha hb, funext fun i => map_add φ (a i) (b i)⟩
  zero_mem' := ⟨0, W.zero_mem, funext fun _ => map_zero φ⟩
  smul_mem' := by
    rintro s _ ⟨a, ha, rfl⟩
    refine ⟨φ.symm s • a, W.smul_mem (φ.symm s) ha, funext fun i => ?_⟩
    change φ (φ.symm s * a i) = s * φ (a i)
    rw [map_mul, φ.apply_symm_apply]

lemma subMapRingEquiv_symm {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) {ℓ : ℕ}
    (W : Submodule K₁ (Fin ℓ → K₁)) :
    subMapRingEquiv φ.symm (subMapRingEquiv φ W) = W := by
  ext c
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hca⟩
    have : a = c := funext fun i => by simpa using congrFun hca i
    rwa [← this]
  · intro hc
    exact ⟨fun i => φ (c i), ⟨c, hc, rfl⟩, funext fun i => φ.symm_apply_apply (c i)⟩

lemma subMapRingEquiv_inf {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) {ℓ : ℕ}
    (W₁ W₂ : Submodule K₁ (Fin ℓ → K₁)) :
    subMapRingEquiv φ (W₁ ⊓ W₂) = subMapRingEquiv φ W₁ ⊓ subMapRingEquiv φ W₂ := by
  ext c
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨a, h1, rfl⟩, ⟨a, h2, rfl⟩⟩
  · rintro ⟨⟨a₁, h1, ha1⟩, ⟨a₂, h2, ha2⟩⟩
    have heq : a₁ = a₂ := funext fun i => φ.injective ((congrFun ha1 i).trans (congrFun ha2 i).symm)
    subst heq
    exact ⟨a₁, ⟨h1, h2⟩, ha1⟩

lemma subMapRingEquiv_apply_symm {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂) {ℓ : ℕ}
    (W : Submodule K₂ (Fin ℓ → K₂)) :
    subMapRingEquiv φ (subMapRingEquiv φ.symm W) = W :=
  subMapRingEquiv_symm φ.symm W

lemma subMapRingEquiv_socleFlag {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    subMapRingEquiv φ (socleFlag K₁ e m) = socleFlag K₂ e m := by
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩ i hi
    change φ (a i) = 0
    rw [ha i hi, map_zero]
  · intro hc
    refine ⟨fun i => φ.symm (c i), fun i hi => by dsimp only; rw [hc i hi, map_zero],
      funext fun i => φ.apply_symm_apply (c i)⟩

lemma subMapRingEquiv_cosocleFlag {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂)
    {ℓ : ℕ} (e : Fin ℓ → ℕ) (m : ℕ) :
    subMapRingEquiv φ (cosocleFlag K₁ e m) = cosocleFlag K₂ e m := by
  ext c
  constructor
  · rintro ⟨a, ha, rfl⟩ i hi
    change φ (a i) = 0
    rw [ha i hi, map_zero]
  · intro hc
    refine ⟨fun i => φ.symm (c i), fun i hi => by dsimp only; rw [hc i hi, map_zero],
      funext fun i => φ.apply_symm_apply (c i)⟩

lemma finrank_subMapRingEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Finite K₁] [Finite K₂] (φ : K₁ ≃+* K₂) {ℓ : ℕ}
    (W : Submodule K₁ (Fin ℓ → K₁)) :
    Module.finrank K₂ ↥(subMapRingEquiv φ W) = Module.finrank K₁ ↥W := by
  have _ : Finite (Fin ℓ → K₁) := Pi.finite
  have _ : Finite (Fin ℓ → K₂) := Pi.finite
  let eqv : ↥W ≃ ↥(subMapRingEquiv φ W) :=
    { toFun := fun x => ⟨fun i => φ (x.1 i), ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨fun i => φ.symm (y.1 i), by
        obtain ⟨a, ha, hay⟩ := y.2
        have : (fun i => φ.symm (y.1 i)) = a := funext fun i => by
          rw [← congrFun hay i, φ.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (funext fun i => φ.symm_apply_apply (x.1 i))
      right_inv := fun y => Subtype.ext (funext fun i => φ.apply_symm_apply (y.1 i)) }
  have hcard : Nat.card ↥(subMapRingEquiv φ W) = Nat.card ↥W := (Nat.card_congr eqv).symm
  have hK : Nat.card K₂ = Nat.card K₁ := (Nat.card_congr φ.toEquiv).symm
  have hK1 : 1 < Nat.card K₁ := Finite.one_lt_card
  rw [card_vecSpace (K := K₂) (V := ↥(subMapRingEquiv φ W)),
    card_vecSpace (K := K₁) (V := ↥W), hK] at hcard
  exact Nat.pow_right_injective hK1 hcard

lemma transport_socleProfile_card {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Finite K₁] [Finite K₂] (φ : K₁ ≃+* K₂) {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ) (d : Profile ℓ P) :
    Nat.card {W : Submodule K₁ (Fin ℓ → K₁) // socleProfile K₁ e P W = d} =
    Nat.card {W : Submodule K₂ (Fin ℓ → K₂) // socleProfile K₂ e P W = d} := by
  have hpres : ∀ (W : Submodule K₁ (Fin ℓ → K₁)),
      socleProfile K₂ e P (subMapRingEquiv φ W) = socleProfile K₁ e P W := by
    intro W; funext j; apply Fin.ext
    change socleJump K₂ e P (subMapRingEquiv φ W) j = socleJump K₁ e P W j
    unfold socleJump
    rw [← subMapRingEquiv_socleFlag φ e (j.1 + 1), ← subMapRingEquiv_socleFlag φ e (j.1 + 2),
      ← subMapRingEquiv_inf, ← subMapRingEquiv_inf,
      finrank_subMapRingEquiv, finrank_subMapRingEquiv]
  apply Nat.card_congr
  refine
    { toFun := fun W => ⟨subMapRingEquiv φ W.1, (hpres W.1).trans W.2⟩
      invFun := fun W => ⟨subMapRingEquiv φ.symm W.1, by
        have h1 := hpres (subMapRingEquiv φ.symm W.1)
        rw [subMapRingEquiv_apply_symm φ W.1] at h1
        exact h1.symm.trans W.2⟩
      left_inv := fun W => Subtype.ext (subMapRingEquiv_symm φ W.1)
      right_inv := fun W => Subtype.ext (subMapRingEquiv_apply_symm φ W.1) }

lemma transport_cosocleProfile_card {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [Finite K₁] [Finite K₂] (φ : K₁ ≃+* K₂) {ℓ : ℕ} (e : Fin ℓ → ℕ) (P : ℕ) (d : Profile ℓ P) :
    Nat.card {W : Submodule K₁ (Fin ℓ → K₁) // cosocleProfile K₁ e P W = d} =
    Nat.card {W : Submodule K₂ (Fin ℓ → K₂) // cosocleProfile K₂ e P W = d} := by
  have hpres : ∀ (W : Submodule K₁ (Fin ℓ → K₁)),
      cosocleProfile K₂ e P (subMapRingEquiv φ W) = cosocleProfile K₁ e P W := by
    intro W; funext j; apply Fin.ext
    change cosocleJump K₂ e P (subMapRingEquiv φ W) j = cosocleJump K₁ e P W j
    unfold cosocleJump
    rw [← subMapRingEquiv_cosocleFlag φ e (j.1 + 1), ← subMapRingEquiv_cosocleFlag φ e j.1,
      ← subMapRingEquiv_inf, ← subMapRingEquiv_inf,
      finrank_subMapRingEquiv, finrank_subMapRingEquiv]
  apply Nat.card_congr
  refine
    { toFun := fun W => ⟨subMapRingEquiv φ W.1, (hpres W.1).trans W.2⟩
      invFun := fun W => ⟨subMapRingEquiv φ.symm W.1, by
        have h1 := hpres (subMapRingEquiv φ.symm W.1)
        rw [subMapRingEquiv_apply_symm φ W.1] at h1
        exact h1.symm.trans W.2⟩
      left_inv := fun W => Subtype.ext (subMapRingEquiv_symm φ W.1)
      right_inv := fun W => Subtype.ext (subMapRingEquiv_apply_symm φ W.1) }

def conjFlagAut {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ ≃+* K₂)
    {ℓ : ℕ} (μ : Fin ℓ → ℕ) (g : FlagAut K₁ μ) : FlagAut K₂ μ :=
  ⟨{ toFun := fun c i => φ (g.1 (fun j => φ.symm (c j)) i)
     map_add' := fun c₁ c₂ => funext fun i => by
       have h : (fun j => φ.symm ((c₁ + c₂) j)) = (fun j => φ.symm (c₁ j)) + (fun j => φ.symm (c₂ j)) :=
         funext fun j => map_add φ.symm (c₁ j) (c₂ j)
       rw [h, map_add, Pi.add_apply, map_add]
       rfl
     map_smul' := fun s c => funext fun i => by
       have h : (fun j => φ.symm ((s • c) j)) = φ.symm s • (fun j => φ.symm (c j)) :=
         funext fun j => map_mul φ.symm s (c j)
       rw [h, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, φ.apply_symm_apply]
       rfl
     invFun := fun c i => φ (g.1.symm (fun j => φ.symm (c j)) i)
     left_inv := fun c => funext fun i => by
       dsimp only
       have h : (fun j => φ.symm (φ (g.1 (fun k => φ.symm (c k)) j))) = g.1 (fun k => φ.symm (c k)) :=
         funext fun j => φ.symm_apply_apply _
       rw [h, g.1.symm_apply_apply, φ.apply_symm_apply]
     right_inv := fun c => funext fun i => by
       dsimp only
       have h : (fun j => φ.symm (φ (g.1.symm (fun k => φ.symm (c k)) j))) = g.1.symm (fun k => φ.symm (c k)) :=
         funext fun j => φ.symm_apply_apply _
       rw [h, g.1.apply_symm_apply, φ.apply_symm_apply] },
   by
     classical
     intro i j hij
     change φ (g.1 (fun k => φ.symm ((Pi.single j (1 : K₂) : Supp μ → K₂) k)) i) = 0
     have hs : (fun k => φ.symm ((Pi.single j (1 : K₂) : Supp μ → K₂) k)) = Pi.single j (1 : K₁) := by
       funext k
       by_cases hk : k = j
       · subst hk; simp
       · simp [Pi.single_eq_of_ne hk]
     rw [hs, g.2 i j hij, map_zero]⟩

lemma transport_flagAut_card {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (φ : K₁ ≃+* K₂) {ℓ : ℕ} (μ : Fin ℓ → ℕ) :
    Nat.card (FlagAut K₁ μ) = Nat.card (FlagAut K₂ μ) := by
  apply Nat.card_congr
  refine
    { toFun := conjFlagAut φ μ
      invFun := conjFlagAut φ.symm μ
      left_inv := fun g => by
        apply Subtype.ext; apply LinearEquiv.ext; intro c; funext i
        change φ.symm (φ (g.1 (fun j => φ.symm (φ (c j))) i)) = g.1 c i
        have h : (fun j => φ.symm (φ (c j))) = c := funext fun j => φ.symm_apply_apply (c j)
        rw [h, φ.symm_apply_apply]
      right_inv := fun g => by
        apply Subtype.ext; apply LinearEquiv.ext; intro c; funext i
        change φ (φ.symm (g.1 (fun j => φ (φ.symm (c j))) i)) = g.1 c i
        have h : (fun j => φ (φ.symm (c j))) = c := funext fun j => φ.apply_symm_apply (c j)
        rw [h, φ.apply_symm_apply] }

end OMA.P_mo_487945_R1_H3

theorem OMA.solution : OMA.R_mo_487945_R1.H3 := by
  classical
  intro q hq n partition R S _ _ _ _ _ _ hR hS
  have hq1 : 1 < q := hq.one_lt
  have hq0 : q ≠ 0 := by omega
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨ρ₀, hρ₀⟩ := IsDiscreteValuationRing.exists_irreducible S
  refine ⟨π₀, ρ₀, hπ₀, hρ₀, ?_⟩
  let parts := partition.parts.sort (· ≤ ·)
  let e : Fin parts.length → ℕ := fun i => parts.get i
  have he : ∀ i : Fin parts.length, 0 < e i := fun i => by
    have hmem : parts.get i ∈ parts := List.get_mem parts i
    have hmem' : parts.get i ∈ partition.parts := (Multiset.mem_sort (· ≤ ·)).mp hmem
    exact partition.parts_pos hmem'
  let P : ℕ := Finset.univ.sup e
  have hP : ∀ i : Fin parts.length, e i ≤ P := fun i => Finset.le_sup (Finset.mem_univ i)
  have _ : Finite (OMA.P_mo_487945_R1_H3.Res R) :=
    Nat.finite_of_card_ne_zero (hR.trans_ne hq0)
  have _ : Finite (OMA.P_mo_487945_R1_H3.Res S) :=
    Nat.finite_of_card_ne_zero (hS.trans_ne hq0)
  let _ : Fintype (OMA.P_mo_487945_R1_H3.Res R) := Fintype.ofFinite _
  let _ : Fintype (OMA.P_mo_487945_R1_H3.Res S) := Fintype.ofFinite _
  have hcard : Fintype.card (OMA.P_mo_487945_R1_H3.Res R) =
      Fintype.card (OMA.P_mo_487945_R1_H3.Res S) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hR, hS]
  let φ : OMA.P_mo_487945_R1_H3.Res R ≃+* OMA.P_mo_487945_R1_H3.Res S :=
    FiniteField.ringEquivOfCardEq hcard
  change Nat.card {xy : Module.End R (OMA.P_mo_487945_R1_H3.ExpModule π₀ e) ×
      Module.End R (OMA.P_mo_487945_R1_H3.ExpModule π₀ e) //
      xy.1 * xy.2 = π₀ • 1 ∧ xy.2 * xy.1 = π₀ • 1} =
    Nat.card {xy : Module.End S (OMA.P_mo_487945_R1_H3.ExpModule ρ₀ e) ×
      Module.End S (OMA.P_mo_487945_R1_H3.ExpModule ρ₀ e) //
      xy.1 * xy.2 = ρ₀ • 1 ∧ xy.2 * xy.1 = ρ₀ • 1}
  rw [OMA.P_mo_487945_R1_H3.card_pairs_expModule hπ₀ hq1 hR e he hP,
    OMA.P_mo_487945_R1_H3.card_pairs_expModule hρ₀ hq1 hS e he hP]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [OMA.P_mo_487945_R1_H3.transport_socleProfile_card φ e P d,
    OMA.P_mo_487945_R1_H3.transport_cosocleProfile_card φ e P d,
    OMA.P_mo_487945_R1_H3.transport_flagAut_card φ]
