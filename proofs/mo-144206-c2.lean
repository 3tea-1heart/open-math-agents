import OMAStatements.S_mo_144206_c2

namespace OMA.P_mo_144206_c2

open CategoryTheory OMA.S_mo_144206_c2

universe v u

section General

theorem fgd_of_ringEquiv {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (h : FiniteGlobalDimension R) : FiniteGlobalDimension S := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun M => ?_⟩
  let _ : Module R M := Module.compHom M (e : R →+* S)
  have := hn (ModuleCat.of R M)
  let _ := RingHomInvPair.of_ringEquiv e
  let _ := RingHomInvPair.of_ringEquiv e.symm
  let e' : (ModuleCat.of R M) ≃ₛₗ[RingHomClass.toRingHom e] M :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e e' n

/-- The coresolution of `R` by the free module of rank one. -/
def coX {R : Type u} [Ring R] (T : ModuleCat.{u} R) : ℕ → ModuleCat.{u} R
  | 0 => T
  | _ + 1 => ModuleCat.of R PUnit

theorem isTilting_of_equiv {R : Type u} [Ring R] (T : ModuleCat.{u} R) (e : R ≃ₗ[R] T) :
    IsTilting T := by
  have : Module.Projective R T := Module.Projective.of_equiv e
  have : Projective T := (IsProjective.iff_projective T).mp inferInstance
  refine ⟨Module.Finite.equiv e, ⟨0, (projective_iff_hasProjectiveDimensionLE_zero _).mp ‹_›⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact Abelian.Ext.subsingleton_of_projective T T j
  · refine ⟨0, coX T, e.toLinearMap, fun i => 0, ?_, ?_, e.injective, ?_, ?_⟩
    · rintro (_ | i)
      · exact ⟨1, LinearMap.pi fun _ => LinearMap.id, LinearMap.proj 0, rfl⟩
      · exact ⟨0, 0, 0, LinearMap.ext fun x => rfl⟩
    · rintro (_ | i) hi
      · omega
      · exact inferInstanceAs (Subsingleton PUnit)
    · intro y
      exact ⟨fun _ => e.surjective y, fun _ => rfl⟩
    · intro i y
      exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩

/-- Dimension shifting for a self-extension `0 → T → P → T → 0`. -/
theorem not_fgd {R : Type u} [Ring R] (T : Type u) [AddCommGroup T] [Module R T]
    (i : T →ₗ[R] R) (p : R →ₗ[R] T) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : Function.Exact i p) (hT : ¬ Module.Projective R T) : ¬ FiniteGlobalDimension R := by
  rintro ⟨n, hn⟩
  have h0 : p.comp i = 0 := LinearMap.ext fun x => hex.apply_apply_eq_zero x
  have hS := ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero i p h0)
    hex hi hp
  have key : ∀ m : ℕ, HasProjectiveDimensionLT (ModuleCat.of R T) (m + 1) → False := by
    intro m
    induction m with
    | zero =>
      intro h
      apply hT
      exact (IsProjective.iff_projective (ModuleCat.of R T)).mpr
        (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    | succ m ih =>
      intro h
      apply ih
      have : Projective (ModuleCat.of R R) :=
        (IsProjective.iff_projective (ModuleCat.of R R)).mp inferInstance
      have h1 : HasProjectiveDimensionLT (ModuleCat.of R R) 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp ‹_›
      exact hS.hasProjectiveDimensionLT_X₁ (m + 1)
        (hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)) h
  exact key n (hn (ModuleCat.of R T))

end General

section Dual

variable (k : Type v) [Field k] (B : Type u) [Ring B] [Algebra k B]

/-- The algebra `B[ε]`. -/
abbrev D := TrivSqZeroExt B B

/-- The grading of `B[ε]` with `B` in degree `n` and `B ε` in degree `n + 1`. -/
def gS (n i : ℤ) : Submodule k (D B) where
  carrier := {x | (i ≠ n → x.fst = 0) ∧ (i ≠ n + 1 → x.snd = 0)}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun h => by simp [h1 h, h3 h], fun h => by simp [h2 h, h4 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨fun h => by simp [h1 h], fun h => by simp [h2 h]⟩

/-- The same as subgroups. -/
def gG (n i : ℤ) : AddSubgroup (D B) := (gS k B n i).toAddSubgroup

theorem mem_gS {n i : ℤ} {x : D B} :
    x ∈ gS k B n i ↔ (i ≠ n → x.fst = 0) ∧ (i ≠ n + 1 → x.snd = 0) := Iff.rfl

theorem mem_gG {n i : ℤ} {x : D B} :
    x ∈ gG k B n i ↔ (i ≠ n → x.fst = 0) ∧ (i ≠ n + 1 → x.snd = 0) := Iff.rfl

theorem decomp_aux {σ : Type*} [SetLike σ (D B)] [AddSubmonoidClass σ (D B)] (G : ℤ → σ) (n : ℤ)
    (hG : ∀ i x, x ∈ G i ↔ (i ≠ n → x.fst = 0) ∧ (i ≠ n + 1 → x.snd = 0)) :
    Nonempty (DirectSum.Decomposition G) := by
  have h1 : ∀ x : D B, TrivSqZeroExt.inl x.fst ∈ G n := fun x => by
    rw [hG]; exact ⟨fun h => absurd rfl h, fun _ => by simp⟩
  have h2 : ∀ x : D B, TrivSqZeroExt.inr x.snd ∈ G (n + 1) := fun x => by
    rw [hG]; exact ⟨fun _ => by simp, fun h => absurd rfl h⟩
  let f : D B →+ DirectSum ℤ fun i => G i :=
    { toFun := fun x => DirectSum.of (fun i => G i) n ⟨_, h1 x⟩ +
        DirectSum.of (fun i => G i) (n + 1) ⟨_, h2 x⟩
      map_zero' := by
        have e1 : (⟨_, h1 0⟩ : G n) = 0 := Subtype.ext (by simp)
        have e2 : (⟨_, h2 0⟩ : G (n + 1)) = 0 := Subtype.ext (by simp)
        rw [e1, e2, map_zero, map_zero, add_zero]
      map_add' := fun x y => by
        have e1 : (⟨_, h1 (x + y)⟩ : G n) = ⟨_, h1 x⟩ + ⟨_, h1 y⟩ := Subtype.ext (by simp)
        have e2 : (⟨_, h2 (x + y)⟩ : G (n + 1)) = ⟨_, h2 x⟩ + ⟨_, h2 y⟩ :=
          Subtype.ext (TrivSqZeroExt.inr_add B x.snd y.snd)
        rw [e1, e2, map_add, map_add]
        abel }
  refine ⟨DirectSum.Decomposition.ofAddHom _ f ?_ ?_⟩
  · refine AddMonoidHom.ext fun x => ?_
    change DirectSum.coeAddMonoidHom G (DirectSum.of (fun i => G i) n ⟨_, h1 x⟩ +
        DirectSum.of (fun i => G i) (n + 1) ⟨_, h2 x⟩) = x
    rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x
  · refine DirectSum.addHom_ext fun i y => ?_
    obtain ⟨y, hy⟩ := y
    have hy' := (hG i y).mp hy
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    change DirectSum.of (fun i => G i) n ⟨_, h1 y⟩ +
        DirectSum.of (fun i => G i) (n + 1) ⟨_, h2 y⟩ = _
    by_cases hi : i = n
    · subst hi
      have hs : y.snd = 0 := hy'.2 (by omega)
      have e1 : (⟨_, h1 y⟩ : G i) = ⟨y, hy⟩ :=
        Subtype.ext (TrivSqZeroExt.ext (by simp) (by simp [hs]))
      have e2 : (⟨_, h2 y⟩ : G (i + 1)) = 0 := Subtype.ext (by simp [hs])
      rw [e1, e2, map_zero, add_zero]
    · have hf : y.fst = 0 := hy'.1 hi
      have e1 : (⟨_, h1 y⟩ : G n) = 0 := Subtype.ext (by simp [hf])
      rw [e1, map_zero, zero_add]
      by_cases hi' : i = n + 1
      · subst hi'
        have e2 : (⟨_, h2 y⟩ : G (n + 1)) = ⟨y, hy⟩ :=
          Subtype.ext (TrivSqZeroExt.ext (by simp [hf]) (by simp))
        rw [e2]
      · have hs : y.snd = 0 := hy'.2 hi'
        have e2 : (⟨_, h2 y⟩ : G (n + 1)) = 0 := Subtype.ext (by simp [hs])
        have e3 : (⟨y, hy⟩ : G i) = 0 :=
          Subtype.ext (TrivSqZeroExt.ext (by simp [hf]) (by simp [hs]))
        rw [e2, e3, map_zero, map_zero]

theorem mul_mem_gS {n i j : ℤ} {x y : D B} (hx : x ∈ gS k B 0 i) (hy : y ∈ gS k B n j) :
    x * y ∈ gS k B n (i + j) := by
  rw [mem_gS] at *
  constructor
  · intro h
    rw [TrivSqZeroExt.fst_mul]
    by_cases hi : i = 0
    · rw [hy.1 (by omega), mul_zero]
    · rw [hx.1 hi, zero_mul]
  · intro h
    rw [TrivSqZeroExt.snd_mul]
    by_cases hi : i = 0
    · rw [hx.2 (by omega), hy.2 (by omega)]; simp
    · rw [hx.1 hi]
      by_cases hj : j = n
      · rw [hx.2 (by omega)]; simp
      · rw [hy.1 hj]; simp

noncomputable instance gA : GradedAlgebra (gS k B 0) :=
  { (decomp_aux B (gS k B 0) 0 fun _ _ => Iff.rfl).some with
    one_mem := ⟨fun h => absurd rfl h, fun _ => by simp⟩
    mul_mem := fun _ _ _ _ hx hy => mul_mem_gS k B hx hy }

/-- The free graded module of rank one with generator in degree `n`. -/
def free (n : ℤ) : GrMod (gS k B 0) where
  carrier := D B
  gr := gG k B n
  isInternal := by
    haveI := (decomp_aux B (gG k B n) n fun _ _ => Iff.rfl).some
    exact DirectSum.Decomposition.isInternal _
  smul_mem := fun ha hm => mul_mem_gS k B ha hm

/-- `B` as a module over `B[ε]`. -/
abbrev modB : Module (D B) B := Module.compHom B
  ({ toFun := TrivSqZeroExt.fst
     map_one' := rfl
     map_mul' := fun _ _ => rfl
     map_zero' := rfl
     map_add' := fun _ _ => rfl } : D B →+* B)

/-- `B` in degree zero. -/
def grB (i : ℤ) : AddSubgroup B where
  carrier := {x | i ≠ 0 → x = 0}
  add_mem' := fun {x y} hx hy h => by rw [hx h, hy h, add_zero]
  zero_mem' := fun _ => rfl
  neg_mem' := fun {x} hx h => by rw [hx h, neg_zero]

theorem internalB : DirectSum.IsInternal (grB B) := by
  have h1 : ∀ x : B, x ∈ grB B 0 := fun x h => absurd rfl h
  haveI : DirectSum.Decomposition (grB B) := by
    refine DirectSum.Decomposition.ofAddHom _
      ((DirectSum.of (fun i => grB B i) 0).comp
        ({ toFun := fun x => ⟨x, h1 x⟩
           map_zero' := rfl
           map_add' := fun _ _ => rfl } : B →+ grB B 0)) ?_ ?_
    · refine AddMonoidHom.ext fun x => ?_
      simp
    · refine DirectSum.addHom_ext fun i y => ?_
      obtain ⟨y, hy⟩ := y
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      change DirectSum.of (fun i => grB B i) 0 ⟨y, h1 y⟩ = _
      by_cases hi : i = 0
      · subst hi; rfl
      · have hy0 : y = 0 := hy hi
        subst hy0
        exact (map_zero (DirectSum.of (fun i => grB B i) 0)).trans
          (map_zero (DirectSum.of (fun i => grB B i) i)).symm
  exact DirectSum.Decomposition.isInternal _

/-- The graded module `T = B`, concentrated in degree zero. -/
def TB : GrMod (gS k B 0) :=
  letI := modB B
  { carrier := B
    gr := grB B
    isInternal := internalB B
    smul_mem := fun {i j a m} ha hm h => by
      change a.fst * m = 0
      by_cases hi : i = 0
      · rw [hm (by omega), mul_zero]
      · rw [ha.1 hi, zero_mul] }

/-- Multiplication by `ε`. -/
def epsMul : D B →ₗ[D B] D B where
  toFun := fun x => x * TrivSqZeroExt.inr 1
  map_add' := fun x y => add_mul x y _
  map_smul' := fun a x => mul_assoc a x _

theorem epsMul_fst (x : D B) : (epsMul B x).fst = 0 := by
  change (x * TrivSqZeroExt.inr 1).fst = 0
  simp

theorem epsMul_snd (x : D B) : (epsMul B x).snd = x.fst := by
  change (x * TrivSqZeroExt.inr 1).snd = x.fst
  simp

/-- The augmentation. -/
def aug : D B →ₗ[D B] (TB k B).carrier where
  toFun := TrivSqZeroExt.fst
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem exact_eps : Function.Exact (epsMul B) (epsMul B) := by
  intro y
  constructor
  · intro h
    have h2 := epsMul_snd B y
    rw [h] at h2
    exact ⟨TrivSqZeroExt.inl y.snd, TrivSqZeroExt.ext
      (by rw [epsMul_fst]; exact h2) (by rw [epsMul_snd]; simp)⟩
  · rintro ⟨x, rfl⟩
    exact TrivSqZeroExt.ext (by rw [epsMul_fst]; rfl) (by rw [epsMul_snd, epsMul_fst]; rfl)

theorem exact_aug : Function.Exact (epsMul B) (aug k B) := by
  intro y
  constructor
  · intro h
    have h2 : y.fst = 0 := h
    exact ⟨TrivSqZeroExt.inl y.snd, TrivSqZeroExt.ext
      (by rw [epsMul_fst]; exact h2.symm) (by rw [epsMul_snd]; simp)⟩
  · rintro ⟨x, rfl⟩
    exact epsMul_fst B x

/-- The linear resolution of `T`. -/
def res : GrRes (TB k B) where
  P := fun n => free k B n
  projective := fun n => inferInstanceAs (Module.Projective (D B) (D B))
  d := fun _ => epsMul B
  ε := aug k B
  d_gr := by
    intro n i m hm
    have hm' := (mem_gG k B).mp hm
    refine (mem_gG k B).mpr ⟨fun _ => epsMul_fst B m, fun h => ?_⟩
    exact (epsMul_snd B m).trans (hm'.1 (by push_cast at h; omega))
  ε_gr := fun i m hm h => ((mem_gG k B).mp hm).1 (by push_cast; omega)
  surjective := fun b => ⟨TrivSqZeroExt.inl b, rfl⟩
  exact_zero := exact_aug k B
  exact_succ := fun _ => exact_eps B

theorem hom_zero (n : ℕ) (j : ℤ) (h : (n : ℤ) ≠ j) (f : D B →ₗ[D B] (TB k B).carrier)
    (hf : IsGrHom (M := free k B n) (N := TB k B) j f) : f = 0 := by
  have h1 : f 1 = 0 := by
    refine hf n (1 : D B) ?_ (by omega)
    exact (mem_gG k B).mpr ⟨fun h => absurd rfl h, fun _ => by simp⟩
  refine LinearMap.ext fun x => ?_
  have h2 : f (x • (1 : D B)) = x • f 1 := f.map_smul x 1
  rw [h1, smul_zero, smul_eq_mul, mul_one] at h2
  exact h2

theorem selfOrth (i : ℕ) (j : ℤ) (h : (i : ℤ) ≠ j) : (res k B).ExtVanishes (TB k B) j i := by
  cases i with
  | zero => exact fun f hf _ => hom_zero k B 0 j h f hf
  | succ i =>
    intro f hf _
    refine ⟨0, fun a m _ => ?_, ?_⟩
    · exact AddSubgroup.zero_mem _
    · rw [LinearMap.zero_comp]
      exact hom_zero k B (i + 1) j h f hf

/-- The degree zero part is `B`. -/
noncomputable def zeroEquiv : gS k B 0 0 ≃ₐ[k] B :=
  AlgEquiv.ofBijective
    ({ toFun := fun x => x.1.fst
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl
       commutes' := fun _ => rfl } : gS k B 0 0 →ₐ[k] B)
    ⟨fun x y h => Subtype.ext (TrivSqZeroExt.ext h
        ((x.2.2 (by omega)).trans (y.2.2 (by omega)).symm)),
      fun b => ⟨⟨TrivSqZeroExt.inl b, fun h => absurd rfl h, fun _ => by simp⟩, rfl⟩⟩

/-- `T` is free of rank one over the degree zero part. -/
noncomputable def overZeroEquiv : gS k B 0 0 ≃ₗ[gS k B 0 0] (TB k B).overZero :=
  LinearEquiv.ofBijective
    ({ toFun := fun x => (x.1.fst : B)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : gS k B 0 0 →ₗ[gS k B 0 0] (TB k B).overZero)
    (zeroEquiv k B).bijective

theorem isKoszul [Module.Finite k B] (hB : FiniteGlobalDimension B) :
    IsKoszul (gS k B 0) (TB k B) where
  positive := fun i hi => by
    rw [eq_bot_iff]
    intro x hx
    exact TrivSqZeroExt.ext (hx.1 (by omega)) (hx.2 (by omega))
  locallyFinite := fun i => by
    haveI : Module.Finite k (D B) := inferInstanceAs (Module.Finite k (B × B))
    infer_instance
  gldim_zero := fgd_of_ringEquiv (zeroEquiv k B).symm.toRingEquiv hB
  concentrated := fun i hi => by
    rw [eq_bot_iff]
    intro x hx
    exact hx hi
  tilting := isTilting_of_equiv _ (overZeroEquiv k B)
  selfOrthogonal := ⟨res k B, selfOrth k B⟩

theorem inr_mul_aux (a : D B) (x : B) :
    (TrivSqZeroExt.inr (a.fst * x) : D B) = a * TrivSqZeroExt.inr x :=
  TrivSqZeroExt.ext (by simp) (by simp)

include k in
theorem not_fgd_D [Nontrivial B] : ¬ FiniteGlobalDimension (D B) := by
  let i : (TB k B).carrier →ₗ[D B] D B :=
    { toFun := fun b => TrivSqZeroExt.inr (b : B)
      map_add' := fun x y => TrivSqZeroExt.inr_add B x y
      map_smul' := fun a x => inr_mul_aux B a x }
  refine not_fgd (TB k B).carrier i (aug k B)
    (fun x y h => TrivSqZeroExt.inr_injective h) (fun b => ⟨TrivSqZeroExt.inl b, rfl⟩) ?_ ?_
  · intro y
    constructor
    · intro h
      have h2 : y.fst = 0 := h
      exact ⟨y.snd, TrivSqZeroExt.ext h2.symm rfl⟩
    · rintro ⟨x, rfl⟩
      rfl
  · intro hP
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (aug k B) LinearMap.id
      (fun b => ⟨TrivSqZeroExt.inl b, rfl⟩)
    let t : (TB k B).carrier := (1 : B)
    have h1 : (s t).fst = (1 : B) := LinearMap.congr_fun hs t
    have h0 : (TrivSqZeroExt.inr 1 : D B) • t = 0 := zero_mul (1 : B)
    have h2 : (TrivSqZeroExt.inr 1 : D B) * s t = 0 := by
      have h3 := s.map_smul (TrivSqZeroExt.inr 1 : D B) t
      rw [h0, map_zero] at h3
      exact h3.symm
    have h3 := congrArg TrivSqZeroExt.snd h2
    rw [TrivSqZeroExt.snd_mul, h1] at h3
    simp at h3

end Dual

theorem second (k : Type v) [Field k] (B : Type u) [Ring B] [Algebra k B] [Module.Finite k B]
    [Nontrivial B] (hB : FiniteGlobalDimension B) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (𝒜 : ℤ → Submodule k A)
      (_ : GradedAlgebra 𝒜) (T : GrMod 𝒜),
      Nonempty (𝒜 0 ≃ₐ[k] B) ∧ IsKoszul 𝒜 T ∧ ¬ FiniteGlobalDimension A :=
  ⟨D B, inferInstance, inferInstance, gS k B 0, gA k B, TB k B, ⟨zeroEquiv k B⟩,
    isKoszul k B hB, not_fgd_D k B⟩

theorem fgd_field (K : Type u) [Field K] : FiniteGlobalDimension K :=
  ⟨0, fun M => (projective_iff_hasProjectiveDimensionLE_zero _).mp
    ((IsProjective.iff_projective M).mp
      (Module.Projective.of_basis (Module.Basis.ofVectorSpace K M)))⟩

theorem first_aux (k : Type v) [Field k] (K : Type u) [Field K] (e : k ≃+* K) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (𝒜 : ℤ → Submodule k A)
      (_ : GradedAlgebra 𝒜) (T : GrMod 𝒜), IsKoszul 𝒜 T ∧ ¬ FiniteGlobalDimension A := by
  let _ : Algebra k K := e.toRingHom.toAlgebra
  have : Module.Finite k K := by
    refine ⟨⟨{1}, eq_top_iff.mpr fun y _ => ?_⟩⟩
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨e.symm y, ?_⟩
    rw [Algebra.smul_def, mul_one]
    exact e.apply_symm_apply y
  obtain ⟨A, i1, i2, 𝒜, i3, T, _, h⟩ := second k K (fgd_field K)
  exact ⟨A, i1, i2, 𝒜, i3, T, h⟩

theorem first : ¬ ∀ (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] (T : GrMod 𝒜),
    IsKoszul 𝒜 T → FiniteGlobalDimension A := by
  intro h
  obtain ⟨A, _, _, 𝒜, _, T, hK, hA⟩ := first_aux (ULift.{v} ℚ) (ULift.{u} ℚ)
    (ULift.ringEquiv.trans ULift.ringEquiv.symm)
  exact hA (h _ A 𝒜 T hK)

end OMA.P_mo_144206_c2

theorem OMA.solution : type_of% @OMA.S_mo_144206_c2.main :=
  ⟨OMA.P_mo_144206_c2.first, fun k _ B _ _ _ _ hB => OMA.P_mo_144206_c2.second k B hB⟩
