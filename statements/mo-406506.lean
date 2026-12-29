import Mathlib

/-!
# Unramified constituent of Weil representation of U(2)

Source: https://mathoverflow.net/questions/406506

Let `E / F` be an unramified quadratic extension of non-archimedean local fields of characteristic
zero, `ω` the unramified quadratic character of `Fˣ` attached to `E / F` by local class field
theory, `γ : Eˣ → ℂˣ` an unramified unitary character with `γ|_{Fˣ} = ω`, and `ψ : F → ℂ` an
unramified additive character of conductor `𝒪[F]`. Let `U(W₂) = U(1, 1)` be the quasi-split unitary
group of the two-dimensional hyperbolic skew-hermitian space over `E`, `B ⊂ U(W₂)` its Borel
subgroup, `K = U(W₂)(𝒪[E])` its hyperspecial maximal compact subgroup, `Ω_{2, γ}` the Weil
representation of `U(W₂)` on the Schwartz-Bruhat space `𝒮(E)`, and `Ind_B^{U(W₂)}(γ)` the smooth
normalized parabolic induction from `γ`.

We prove that the Weil representation `Ω_{2, γ}` exists and that its irreducible unramified
constituent is unique up to isomorphism and isomorphic as a `U(W₂)`-representation to the unique
irreducible unramified constituent of `Ind_B^{U(W₂)}(γ)`.
-/

namespace OMA.S_mo_406506

open ValuativeRel

/-- Normalized additive valuation `Kˣ → ℤ` of a non-archimedean local field, taking value `1` on a
uniformizer and `≥ 0` on `𝒪[K] \ {0}`. -/
noncomputable def valInt (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : Kˣ) : ℤ :=
  -Multiplicative.toAdd (WithZero.unzero (by
    have h0 : ValuativeRel.valuation K (x : K) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr x.ne_zero
    exact (map_ne_zero_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective).mpr h0))

/-- Normalized non-archimedean absolute value `|x|_K = q_K^{-v_K(x)}`. -/
noncomputable def absVal (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℝ :=
  open Classical in
  if hx : x = 0 then 0 else (Nat.card 𝓀[K] : ℝ) ^ (-valInt K (Units.mk0 x hx))

/-- The unramified quadratic character `ω_{E/F}(x) = (-1)^{v_F(x)}` of `Fˣ` attached to an
unramified quadratic extension `E / F` by local class field theory. -/
noncomputable def unramifiedQuadChar (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Fˣ →* ℂˣ where
  toFun x := (-1 : ℂˣ) ^ valInt F x
  map_one' := by
    have h1 : valInt F 1 = 0 := by
      simp [valInt]; rfl
    simp [h1]
  map_mul' x y := by
    have hmul : valInt F (x * y) = valInt F x + valInt F y := by
      have hcoe : (WithZero.coe (Multiplicative.ofAdd (-valInt F (x * y))) :
          WithZero (Multiplicative ℤ)) =
          WithZero.coe (Multiplicative.ofAdd (-valInt F x) * Multiplicative.ofAdd (-valInt F y)) := by
        simp only [valInt, neg_neg, ofAdd_toAdd, WithZero.coe_mul, WithZero.coe_unzero,
          Units.val_mul, map_mul]
      have h1 := Multiplicative.toAdd.congr_arg (WithZero.coe_inj.mp hcoe)
      simp only [toAdd_mul, toAdd_ofAdd] at h1
      linarith
    rw [hmul, zpow_add]

/-- The fractional ideal `ϖ^n 𝒪[K] = {x ∈ K | x = 0 ∨ n ≤ v_K(x)}` as an additive subgroup of `K`. -/
noncomputable def memBall (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℤ) : AddSubgroup K where
  carrier := { x : K | ∀ hx : x ≠ 0, n ≤ valInt K (Units.mk0 x hx) }
  zero_mem' hx := (hx rfl).elim
  add_mem' {a b} ha hb hab := by
    by_cases ha0 : a = 0
    · subst ha0; simpa using hb (by simpa using hab)
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha (by simpa using hab)
    have hle : ValuativeRel.valuation K (a + b) ≤
        max (ValuativeRel.valuation K a) (ValuativeRel.valuation K b) :=
      Valuation.map_add _ a b
    have hstep : ∀ c : K, (hc : c ≠ 0) →
        IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K c) =
          WithZero.coe (Multiplicative.ofAdd (-valInt K (Units.mk0 c hc))) := by
      intro c hc
      simp only [valInt, neg_neg, ofAdd_toAdd, WithZero.coe_unzero, Units.val_mk0]
    rcases le_max_iff.mp hle with h1 | h2
    · have h1m : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (a + b)) ≤
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K a) :=
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.monotone h1
      rw [hstep (a + b) hab, hstep a ha0] at h1m
      have h1' : -valInt K (Units.mk0 (a + b) hab) ≤ -valInt K (Units.mk0 a ha0) := by
        exact_mod_cast h1m
      linarith [ha ha0]
    · have h2m : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (a + b)) ≤
          IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K b) :=
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.monotone h2
      rw [hstep (a + b) hab, hstep b hb0] at h2m
      have h2' : -valInt K (Units.mk0 (a + b) hab) ≤ -valInt K (Units.mk0 b hb0) := by
        exact_mod_cast h2m
      linarith [hb hb0]
  neg_mem' {a} ha hna := by
    have ha0 : a ≠ 0 := by intro h; apply hna; simp [h]
    have hval : valInt K (Units.mk0 (-a) hna) = valInt K (Units.mk0 a ha0) := by
      simp [valInt]
    rw [hval]
    exact ha ha0

/-- The Schwartz-Bruhat space `𝒮(E)` of locally constant, compactly supported functions `E → ℂ`. -/
noncomputable def SchwartzSpace (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : Submodule ℂ (E → ℂ) where
  carrier := { φ : E → ℂ |
    (∃ M : ℕ, ∀ x : E, x ∉ memBall E (-(M : ℤ)) → φ x = 0) ∧
    (∃ N : ℕ, ∀ x y : E, y ∈ memBall E (N : ℤ) → φ (x + y) = φ x) }
  zero_mem' := ⟨⟨0, fun _ _ => rfl⟩, ⟨0, fun _ _ _ => rfl⟩⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    rcases h₁ with ⟨⟨M₁, hM₁⟩, ⟨N₁, hN₁⟩⟩
    rcases h₂ with ⟨⟨M₂, hM₂⟩, ⟨N₂, hN₂⟩⟩
    refine ⟨⟨max M₁ M₂, fun x hx => ?_⟩, ⟨max N₁ N₂, fun x y hy => ?_⟩⟩
    · have hx1 : x ∉ memBall E (-(M₁ : ℤ)) := fun h => hx fun hx0 =>
        le_trans (neg_le_neg (by exact_mod_cast le_max_left M₁ M₂)) (h hx0)
      have hx2 : x ∉ memBall E (-(M₂ : ℤ)) := fun h => hx fun hx0 =>
        le_trans (neg_le_neg (by exact_mod_cast le_max_right M₁ M₂)) (h hx0)
      simp [hM₁ x hx1, hM₂ x hx2]
    · have hy1 : y ∈ memBall E (N₁ : ℤ) := fun hy0 =>
        le_trans (by exact_mod_cast le_max_left N₁ N₂) (hy hy0)
      have hy2 : y ∈ memBall E (N₂ : ℤ) := fun hy0 =>
        le_trans (by exact_mod_cast le_max_right N₁ N₂) (hy hy0)
      simp [hN₁ x y hy1, hN₂ x y hy2]
  smul_mem' c {φ} h := by
    rcases h with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
    refine ⟨⟨M, fun x hx => by simp [hM x hx]⟩, ⟨N, fun x y hy => by simp [hN x y hy]⟩⟩

/-- Normalized Haar integral on `𝒮(E)` with `vol(𝒪[E]) = 1`. -/
noncomputable def haarInt (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (φ : E → ℂ) : ℂ :=
  open Classical in
  if h : φ ∈ SchwartzSpace E then
    let M : ℕ := h.1.choose
    let N : ℕ := h.2.choose
    let S : Set (E ⧸ memBall E (N : ℤ)) :=
      QuotientAddGroup.mk '' (memBall E (-(M : ℤ)) : Set E)
    ((Nat.card 𝓀[E] : ℂ) ^ (-(N : ℤ))) * ∑' q : S, φ (Quotient.out q.val)
  else 0

/-- The standard skew-hermitian form `J = !![0, 1; -1, 0]` on `W₂ = E²`. -/
def Jmat (E : Type*) [Field E] : Matrix (Fin 2) (Fin 2) E :=
  !![0, 1; -1, 0]

/-- Conjugate transpose of a `2 × 2` matrix over `E` with respect to the Galois involution `σ`. -/
def conjTransposeσ {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (M : Matrix (Fin 2) (Fin 2) E) : Matrix (Fin 2) (Fin 2) E :=
  Matrix.of fun i j => σ (M j i)

/-- The quasi-split unitary group `U(W₂) = U(1, 1)` preserving `J = !![0, 1; -1, 0]`. -/
def U2 (F E : Type*) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    Subgroup (GL (Fin 2) E) where
  carrier := { g : GL (Fin 2) E | conjTransposeσ σ g.val * Jmat E * g.val = Jmat E }
  one_mem' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTransposeσ, Jmat, Matrix.mul_apply, Fin.sum_univ_two]
  mul_mem' {g h} hg hh := by
    have hct : conjTransposeσ σ (g.val * h.val) =
        conjTransposeσ σ h.val * conjTransposeσ σ g.val := by
      ext i j
      simp [conjTransposeσ, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    change conjTransposeσ σ (g.val * h.val) * Jmat E * (g.val * h.val) = Jmat E
    calc conjTransposeσ σ (g.val * h.val) * Jmat E * (g.val * h.val)
        = conjTransposeσ σ h.val * (conjTransposeσ σ g.val * Jmat E * g.val) * h.val := by
          rw [hct]; simp only [Matrix.mul_assoc]
      _ = conjTransposeσ σ h.val * Jmat E * h.val := by rw [hg]
      _ = Jmat E := hh
  inv_mem' {g} hg := by
    have hct1 : conjTransposeσ σ (1 : Matrix (Fin 2) (Fin 2) E) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [conjTransposeσ]
    have hgi' : conjTransposeσ σ g⁻¹.val * conjTransposeσ σ g.val = 1 := by
      have hct' : conjTransposeσ σ (g.val * g⁻¹.val) =
          conjTransposeσ σ g⁻¹.val * conjTransposeσ σ g.val := by
        ext i j; simp [conjTransposeσ, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      rw [← hct', show g.val * g⁻¹.val = 1 from g.val_inv, hct1]
    change conjTransposeσ σ g⁻¹.val * Jmat E * g⁻¹.val = Jmat E
    calc conjTransposeσ σ g⁻¹.val * Jmat E * g⁻¹.val
        = conjTransposeσ σ g⁻¹.val * (conjTransposeσ σ g.val * Jmat E * g.val) * g⁻¹.val := by
          rw [hg]
      _ = (conjTransposeσ σ g⁻¹.val * conjTransposeσ σ g.val) * Jmat E * (g.val * g⁻¹.val) := by
          simp only [Matrix.mul_assoc]
      _ = Jmat E := by rw [hgi', show g.val * g⁻¹.val = 1 from g.val_inv, Matrix.one_mul,
          Matrix.mul_one]

/-- The upper-triangular Borel subgroup `B ⊂ U(W₂)`. -/
def borelSubgroup (F E : Type*) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    Subgroup (U2 F E σ) where
  carrier := { g : U2 F E σ | g.val.val 1 0 = 0 }
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change g.val.val 1 0 = 0 at hg
    change h.val.val 1 0 = 0 at hh
    change (g.val.val * h.val.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
  inv_mem' {g} hg := by
    change g.val.val 1 0 = 0 at hg
    change g⁻¹.val.val 1 0 = 0
    have h1 : (g.val.val * g⁻¹.val.val) 1 0 = 0 := by
      rw [show g.val.val * g⁻¹.val.val = 1 from g.val.val_inv]; simp
    have hdet : g.val.val 0 0 * g.val.val 1 1 ≠ 0 := by
      have hd : g.val.val.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
        (Units.isUnit g.val))
      rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hd
      exact hd
    have h11 : g.val.val 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    simp [Matrix.mul_apply, Fin.sum_univ_two, hg] at h1
    simpa using h1.resolve_left h11

/-- The hyperspecial maximal compact subgroup `K = U(W₂)(𝒪[E])`. -/
noncomputable def maxCompact (F E : Type*) [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] (σ : E ≃ₐ[F] E) :
    Subgroup (U2 F E σ) where
  carrier := { g : U2 F E σ |
    (∀ i j, g.val.val i j ∈ memBall E 0) ∧ (∀ i j, g⁻¹.val.val i j ∈ memBall E 0) }
  one_mem' := by
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [memBall, valInt] <;> exact le_refl _
    · fin_cases i <;> fin_cases j <;> simp [memBall, valInt] <;> exact le_refl _
  mul_mem' {g h} hg hh := by
    have hval_mul : ∀ x y : Eˣ, valInt E (x * y) = valInt E x + valInt E y := by
      intro x y
      have hcoe : (WithZero.coe (Multiplicative.ofAdd (-valInt E (x * y))) :
          WithZero (Multiplicative ℤ)) =
          WithZero.coe (Multiplicative.ofAdd (-valInt E x) * Multiplicative.ofAdd (-valInt E y)) := by
        simp only [valInt, neg_neg, ofAdd_toAdd, WithZero.coe_mul, WithZero.coe_unzero,
          Units.val_mul, map_mul]
      have h1 := Multiplicative.toAdd.congr_arg (WithZero.coe_inj.mp hcoe)
      simp only [toAdd_mul, toAdd_ofAdd] at h1
      linarith
    have hmul : ∀ A B : Matrix (Fin 2) (Fin 2) E,
        (∀ i j, A i j ∈ memBall E 0) → (∀ i j, B i j ∈ memBall E 0) →
        ∀ i j, (A * B) i j ∈ memBall E 0 := by
      intro A B hA hB i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine (memBall E 0).add_mem ?_ ?_
      · intro h0
        have ha : A i 0 ≠ 0 := left_ne_zero_of_mul h0
        have hb : B 0 j ≠ 0 := right_ne_zero_of_mul h0
        have hvm := hval_mul (Units.mk0 (A i 0) ha) (Units.mk0 (B 0 j) hb)
        have hmk : Units.mk0 (A i 0 * B 0 j) h0 = Units.mk0 (A i 0) ha * Units.mk0 (B 0 j) hb := by
          ext; rfl
        rw [hmk, hvm]; linarith [hA i 0 ha, hB 0 j hb]
      · intro h0
        have ha : A i 1 ≠ 0 := left_ne_zero_of_mul h0
        have hb : B 1 j ≠ 0 := right_ne_zero_of_mul h0
        have hvm := hval_mul (Units.mk0 (A i 1) ha) (Units.mk0 (B 1 j) hb)
        have hmk : Units.mk0 (A i 1 * B 1 j) h0 = Units.mk0 (A i 1) ha * Units.mk0 (B 1 j) hb := by
          ext; rfl
        rw [hmk, hvm]; linarith [hA i 1 ha, hB 1 j hb]
    exact ⟨hmul g.val.val h.val.val hg.1 hh.1,
      by simpa [mul_inv_rev] using hmul h⁻¹.val.val g⁻¹.val.val hh.2 hg.2⟩
  inv_mem' {g} hg := ⟨hg.2, by simpa using hg.1⟩

/-- The `n`-th principal congruence set `K_n = {k ∈ K | k ≡ 1 mod ϖ^n 𝒪[E]}`. -/
noncomputable def congruenceSet (F E : Type*) [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (n : ℕ) : Set (U2 F E σ) :=
  { k : U2 F E σ | k ∈ maxCompact F E σ ∧
    (∀ i j, k.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E (n : ℤ)) ∧
    (∀ i j, k⁻¹.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E (n : ℤ)) }

/-- Diagonal torus element `m(a) = diag(a, σ(a)⁻¹) ∈ U(W₂)`. -/
def torusElem {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (hσ_inv : ∀ x : E, σ (σ x) = x) (a : Eˣ) :
    U2 F E σ :=
  ⟨⟨!![(a : E), 0; 0, (σ (a⁻¹ : E))], !![(a⁻¹ : E), 0; 0, σ (a : E)],
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
   by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjTransposeσ, Jmat, Matrix.mul_apply, Fin.sum_univ_two, hσ_inv]⟩

/-- Upper unipotent element `n(b) = !![1, b; 0, 1] ∈ U(W₂)` for `b ∈ F`. -/
def unipElem {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (b : F) :
    U2 F E σ :=
  ⟨⟨!![1, algebraMap F E b; 0, 1], !![1, -algebraMap F E b; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
   by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjTransposeσ, Jmat, Matrix.mul_apply, Fin.sum_univ_two, σ.commutes]⟩

/-- Weyl element `w = !![0, 1; -1, 0] ∈ U(W₂)`. -/
def weylElem (F E : Type*) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) : U2 F E σ :=
  ⟨⟨!![0, 1; -1, 0], !![0, -1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
   by ext i j; fin_cases i <;> fin_cases j <;> simp [conjTransposeσ, Jmat, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Characterization of the Weil representation `Ω_{2, γ}` of `U(W₂)` on `𝒮(E)` via its action on
the Bruhat generators `m(a)`, `n(b)`, and `w`. -/
def IsWeilRep (F E : Type*) [Field F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (hσ_inv : ∀ x : E, σ (σ x) = x) (γ : Eˣ →* ℂˣ)
    (ψ : AddChar F ℂ) (Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E)) : Prop :=
  (∀ (a : Eˣ) (φ : SchwartzSpace E) (x : E),
    (Ω (torusElem σ hσ_inv a) φ).val x =
      (γ a : ℂ) * ((absVal E (a : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * φ.val (x * (a : E))) ∧
  (∀ (b : F) (φ : SchwartzSpace E) (x : E),
    (Ω (unipElem σ b) φ).val x = ψ (b * Algebra.norm F x) * φ.val x) ∧
  (∀ (φ : SchwartzSpace E) (x : E),
    (Ω (weylElem F E σ) φ).val x =
      haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * φ.val y))

/-- The normalized Borel character `b ↦ γ(a) |a|_E^{1/2}` on `B ⊂ U(W₂)`. -/
noncomputable def borelChar {F E : Type*} [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] {σ : E ≃ₐ[F] E}
    (γ : Eˣ →* ℂˣ) (b : borelSubgroup F E σ) : ℂ :=
  let ha : b.val.val.val 0 0 ≠ 0 := by
    have hd : b.val.val.val.det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit b.val.val))
    rw [Matrix.det_fin_two, b.prop, mul_zero, sub_zero] at hd
    exact left_ne_zero_of_mul hd
  (γ (Units.mk0 (b.val.val.val 0 0) ha) : ℂ) *
    ((absVal E (b.val.val.val 0 0) ^ (1 / 2 : ℝ) : ℝ) : ℂ)

/-- The underlying vector space of the smooth normalized parabolic induction `Ind_B^{U(W₂)}(γ)`. -/
noncomputable def parabolicIndSpace (F E : Type*) [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (γ : Eˣ →* ℂˣ) : Submodule ℂ (U2 F E σ → ℂ) where
  carrier := { f : U2 F E σ → ℂ |
    (∀ (b : borelSubgroup F E σ) (g : U2 F E σ), f (b.val * g) = borelChar γ b * f g) ∧
    (∃ n : ℕ, ∀ k ∈ congruenceSet F E σ n, ∀ g : U2 F E σ, f (g * k) = f g) }
  zero_mem' := ⟨fun _ _ => by simp, ⟨0, fun _ _ _ => rfl⟩⟩
  add_mem' {f₁ f₂} h₁ h₂ := by
    rcases h₁ with ⟨hb₁, ⟨n₁, hn₁⟩⟩
    rcases h₂ with ⟨hb₂, ⟨n₂, hn₂⟩⟩
    refine ⟨fun b g => by simp [hb₁, hb₂, mul_add], ⟨max n₁ n₂, fun k hk g => ?_⟩⟩
    have hk1 : k ∈ congruenceSet F E σ n₁ :=
      ⟨hk.1, fun i j h0 => le_trans (by exact_mod_cast le_max_left n₁ n₂) (hk.2.1 i j h0),
        fun i j h0 => le_trans (by exact_mod_cast le_max_left n₁ n₂) (hk.2.2 i j h0)⟩
    have hk2 : k ∈ congruenceSet F E σ n₂ :=
      ⟨hk.1, fun i j h0 => le_trans (by exact_mod_cast le_max_right n₁ n₂) (hk.2.1 i j h0),
        fun i j h0 => le_trans (by exact_mod_cast le_max_right n₁ n₂) (hk.2.2 i j h0)⟩
    simp [hn₁ k hk1 g, hn₂ k hk2 g]
  smul_mem' c {f} h := by
    rcases h with ⟨hb, ⟨n, hn⟩⟩
    refine ⟨fun b g => by simp [hb, mul_left_comm], ⟨n, fun k hk g => by simp [hn k hk g]⟩⟩

/-- Smooth normalized parabolic induction `Ind_B^{U(W₂)}(γ)` acting by right translation. -/
noncomputable def parabolicInd (F E : Type*) [Field F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] (σ : E ≃ₐ[F] E)
    (γ : Eˣ →* ℂˣ) : Representation ℂ (U2 F E σ) (parabolicIndSpace F E σ γ) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.val (x * g), by
        rcases f.prop with ⟨hb, ⟨n, hn⟩⟩
        refine ⟨fun b x => by dsimp only; rw [mul_assoc, hb], ?_⟩
        have hbd : ∃ m : ℕ, (∀ i j, g.val.val i j ∈ memBall E (-(m : ℤ))) ∧
            (∀ i j, g⁻¹.val.val i j ∈ memBall E (-(m : ℤ))) := by
          classical
          let S : Finset (Fin 2 × Fin 2) := Finset.univ
          let bound (M : Matrix (Fin 2) (Fin 2) E) : ℕ :=
            S.sup fun p => if h : M p.1 p.2 = 0 then 0 else Int.toNat (-valInt E (Units.mk0 _ h))
          refine ⟨max (bound g.val.val) (bound g⁻¹.val.val), fun i j h0 => ?_, fun i j h0 => ?_⟩
          · have h1 : Int.toNat (-valInt E (Units.mk0 (g.val.val i j) h0)) ≤ bound g.val.val := by
              have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 =>
                if h : g.val.val p.1 p.2 = 0 then 0 else Int.toNat (-valInt E (Units.mk0 _ h)))
                (Finset.mem_univ (i, j))
              rwa [dif_neg h0] at hle
            have h2 : (Int.toNat (-valInt E (Units.mk0 (g.val.val i j) h0)) : ℤ) ≤
                ((max (bound g.val.val) (bound g⁻¹.val.val) : ℕ) : ℤ) := by
              exact_mod_cast le_trans h1 (le_max_left _ _)
            linarith [Int.self_le_toNat (-valInt E (Units.mk0 (g.val.val i j) h0))]
          · have h1 : Int.toNat (-valInt E (Units.mk0 (g⁻¹.val.val i j) h0)) ≤ bound g⁻¹.val.val := by
              have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 =>
                if h : g⁻¹.val.val p.1 p.2 = 0 then 0 else Int.toNat (-valInt E (Units.mk0 _ h)))
                (Finset.mem_univ (i, j))
              rwa [dif_neg h0] at hle
            have h2 : (Int.toNat (-valInt E (Units.mk0 (g⁻¹.val.val i j) h0)) : ℤ) ≤
                ((max (bound g.val.val) (bound g⁻¹.val.val) : ℕ) : ℤ) := by
              exact_mod_cast le_trans h1 (le_max_right _ _)
            linarith [Int.self_le_toNat (-valInt E (Units.mk0 (g⁻¹.val.val i j) h0))]
        rcases hbd with ⟨m, hgm, hgim⟩
        refine ⟨n + 2 * m, fun k hk x => ?_⟩
        have hval_mul : ∀ x y : Eˣ, valInt E (x * y) = valInt E x + valInt E y := by
          intro x y
          have hcoe : (WithZero.coe (Multiplicative.ofAdd (-valInt E (x * y))) :
              WithZero (Multiplicative ℤ)) =
              WithZero.coe (Multiplicative.ofAdd (-valInt E x) * Multiplicative.ofAdd (-valInt E y)) := by
            simp only [valInt, neg_neg, ofAdd_toAdd, WithZero.coe_mul, WithZero.coe_unzero,
              Units.val_mul, map_mul]
          have h1 := Multiplicative.toAdd.congr_arg (WithZero.coe_inj.mp hcoe)
          simp only [toAdd_mul, toAdd_ofAdd] at h1
          linarith
        have hmul_ball : ∀ (a b : ℤ) (A B : Matrix (Fin 2) (Fin 2) E),
            (∀ i j, A i j ∈ memBall E a) → (∀ i j, B i j ∈ memBall E b) →
            ∀ i j, (A * B) i j ∈ memBall E (a + b) := by
          intro a b A B hA hB i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          refine (memBall E (a + b)).add_mem ?_ ?_
          · intro h0
            have ha : A i 0 ≠ 0 := left_ne_zero_of_mul h0
            have hb : B 0 j ≠ 0 := right_ne_zero_of_mul h0
            have hvm := hval_mul (Units.mk0 (A i 0) ha) (Units.mk0 (B 0 j) hb)
            have hmk : Units.mk0 (A i 0 * B 0 j) h0 = Units.mk0 (A i 0) ha * Units.mk0 (B 0 j) hb := by
              ext; rfl
            rw [hmk, hvm]; linarith [hA i 0 ha, hB 0 j hb]
          · intro h0
            have ha : A i 1 ≠ 0 := left_ne_zero_of_mul h0
            have hb : B 1 j ≠ 0 := right_ne_zero_of_mul h0
            have hvm := hval_mul (Units.mk0 (A i 1) ha) (Units.mk0 (B 1 j) hb)
            have hmk : Units.mk0 (A i 1 * B 1 j) h0 = Units.mk0 (A i 1) ha * Units.mk0 (B 1 j) hb := by
              ext; rfl
            rw [hmk, hvm]; linarith [hA i 1 ha, hB 1 j hb]
        have hconj_diff : ∀ (u : U2 F E σ),
            (∀ i j, u.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E ((n + 2 * m : ℕ) : ℤ)) →
            ∀ i j, (g⁻¹ * u * g).val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E (n : ℤ) := by
          intro u hu i j
          have heq : (g⁻¹ * u * g).val.val - 1 =
              g⁻¹.val.val * (u.val.val - 1) * g.val.val := by
            change g⁻¹.val.val * u.val.val * g.val.val - 1 = _
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, show g⁻¹.val.val * g.val.val = 1 from g.val.inv_val]
          have h1 := hmul_ball (-(m : ℤ)) ((n + 2 * m : ℕ) : ℤ) g⁻¹.val.val (u.val.val - 1) hgim hu
          have h2 := hmul_ball (-(m : ℤ) + ((n + 2 * m : ℕ) : ℤ)) (-(m : ℤ))
            (g⁻¹.val.val * (u.val.val - 1)) g.val.val h1 hgm i j
          have hval_eq : -(m : ℤ) + ((n + 2 * m : ℕ) : ℤ) + -(m : ℤ) = (n : ℤ) := by push_cast; ring
          rw [hval_eq] at h2
          have heq' : (g⁻¹ * u * g).val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j =
              (g⁻¹.val.val * (u.val.val - 1) * g.val.val) i j := congr_fun (congr_fun heq i) j
          rw [heq']
          exact h2
        have hconj_mem : g⁻¹ * k * g ∈ congruenceSet F E σ n := by
          have hd1 := hconj_diff k hk.2.1
          have hd2 := hconj_diff k⁻¹ hk.2.2
          have hinv : (g⁻¹ * k * g)⁻¹ = g⁻¹ * k⁻¹ * g := by group
          have hball0 : ∀ (A : Matrix (Fin 2) (Fin 2) E),
              (∀ i j, A i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E (n : ℤ)) →
              ∀ i j, A i j ∈ memBall E 0 := by
            intro A hA i j
            have h1 : (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E 0 := by
              fin_cases i <;> fin_cases j <;> simp [memBall, valInt] <;> exact le_refl _
            have h2 : A i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E 0 :=
              fun h0 => le_trans (Int.natCast_nonneg n) (hA i j h0)
            simpa using (memBall E 0).add_mem h2 h1
          exact ⟨⟨hball0 _ hd1, by rw [hinv]; exact hball0 _ hd2⟩, hd1, by rw [hinv]; exact hd2⟩
        dsimp only
        have hgx : x * k * g = (x * g) * (g⁻¹ * k * g) := by group
        rw [hgx]
        exact hn (g⁻¹ * k * g) hconj_mem (x * g)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

/-- The quotient representation `W / M` for subrepresentations `M ≤ W` of `ρ`. -/
def subquotientRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (W M : Subrepresentation ρ) (_hMW : M ≤ W) :
    Representation ℂ G (W.toSubmodule ⧸ M.toSubmodule.comap W.toSubmodule.subtype) where
  toFun g := Submodule.mapQ _ _ (W.toRepresentation g) (by
    intro v hv
    exact M.apply_mem_toSubmodule g hv)
  map_one' := by
    ext ⟨v, hv⟩
    exact congrArg (Submodule.Quotient.mk (p := M.toSubmodule.comap W.toSubmodule.subtype))
      (Subtype.ext (by simp [Subrepresentation.toRepresentation]))
  map_mul' g₁ g₂ := by
    ext ⟨v, hv⟩
    exact congrArg (Submodule.Quotient.mk (p := M.toSubmodule.comap W.toSubmodule.subtype))
      (Subtype.ext (by simp [Subrepresentation.toRepresentation]))

/-- A pair `(W, M)` of subrepresentations of `ρ` forms an irreducible unramified constituent
(with respect to `K ≤ G`) if `M ≤ W`, `W / M` is irreducible, and `(W / M)^K ≠ 0`. -/
def IsUnramifiedConstituent {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) (W M : Subrepresentation ρ) : Prop :=
  ∃ hMW : M ≤ W,
    (subquotientRep ρ W M hMW).IsIrreducible ∧
    ∃ v : W.toSubmodule ⧸ M.toSubmodule.comap W.toSubmodule.subtype,
      v ≠ 0 ∧ ∀ k : K, subquotientRep ρ W M hMW k.val v = v

/-- Main theorem (MO 406506): In the unramified setting for a quadratic extension `E / F` of
non-archimedean local fields of characteristic zero, the Weil representation `Ω_{2, γ}` of
`U(W₂) = U(1, 1)` exists, and its irreducible unramified constituent is unique up to isomorphism
and isomorphic as a `U(W₂)`-representation to the unique irreducible unramified constituent of
`Ind_B^{U(W₂)}(γ)`. -/
theorem main :
    ∀ (F E : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra F E]
      (σ : E ≃ₐ[F] E),
      Module.finrank F E = 2 →
      σ ≠ AlgEquiv.refl →
      ∀ (hσ_inv : ∀ x : E, σ (σ x) = x),
      (∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x) →
      ∀ (γ : Eˣ →* ℂˣ),
        (∀ u : Eˣ, ‖(γ u : ℂ)‖ = 1) →
        (∀ u : Eˣ, valInt E u = 0 → γ u = 1) →
        (∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = unramifiedQuadChar F x) →
      ∀ (ψ : AddChar F ℂ),
        (∀ x : F, ‖ψ x‖ = 1) →
        (∀ x : F, x ∈ memBall F 0 → ψ x = 1) →
        (∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1) →
      (∃ Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E), IsWeilRep F E σ hσ_inv γ ψ Ω) ∧
      (∀ Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E), IsWeilRep F E σ hσ_inv γ ψ Ω →
        (∃ W₁ M₁, IsUnramifiedConstituent Ω (maxCompact F E σ) W₁ M₁) ∧
        (∃ W₂ M₂, IsUnramifiedConstituent (parabolicInd F E σ γ) (maxCompact F E σ) W₂ M₂) ∧
        (∀ W₁ M₁ W₂ M₂
          (h₁ : IsUnramifiedConstituent Ω (maxCompact F E σ) W₁ M₁)
          (h₂ : IsUnramifiedConstituent (parabolicInd F E σ γ) (maxCompact F E σ) W₂ M₂),
          Nonempty (Representation.Equiv
            (subquotientRep Ω W₁ M₁ h₁.choose)
            (subquotientRep (parabolicInd F E σ γ) W₂ M₂ h₂.choose)))) := by
  sorry

end OMA.S_mo_406506
