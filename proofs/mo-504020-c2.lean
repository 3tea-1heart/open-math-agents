import OMAStatements.S_mo_504020_c2
open OMA.S_mo_504020_c2
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace OMA.P_mo_504020_c2

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

theorem exists_norm (f : C(Circle, ℂ)) : ∃ z, ‖f z‖ = ‖f‖ := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Circle))
    (f := fun z => ‖f z‖) (by fun_prop)
  refine ⟨z, le_antisymm (f.norm_coe_le_norm z) ?_⟩
  exact (ContinuousMap.norm_le f (norm_nonneg _)).2 fun x => hz (Set.mem_univ x)

noncomputable def zc : C(Circle, ℂ) := ⟨fun z => (z : ℂ), by fun_prop⟩

noncomputable def LS : ℂ × ℂ × ℂ →ₗ[ℂ] C(Circle, ℂ) where
  toFun p := p.1 • 1 + p.2.1 • zc + p.2.2 • star zc
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

noncomputable def LT : ℂ × ℂ × ℂ →ₗ[ℂ] M where
  toFun p := !![p.1, 2 * p.2.1; 2 * p.2.2, p.1]
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' r p := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]

theorem LS_apply (p : ℂ × ℂ × ℂ) (z : Circle) :
    LS p z = p.1 + p.2.1 * z + p.2.2 * star (z : ℂ) := by
  simp [LS, zc]
  rfl

theorem pos_iff (p : ℂ × ℂ × ℂ) : 0 ≤ LS p ↔ 0 ≤ LT p := by
  obtain ⟨a, b, c⟩ := p
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec, ContinuousMap.le_def]
  simp only [LS_apply, ContinuousMap.zero_apply]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    have h3 := h ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
    have him : ∀ z : Circle, (a + b * z + c * star (z : ℂ)).im = 0 := fun z =>
      ((Complex.le_def.1 (h z)).2).symm
    have h1' := him 1
    have h2' := him (-1)
    have h3' := him ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
    simp at h1' h2' h3'
    have ha : a.im = 0 := by linarith
    have hc : c = star b := by
      apply Complex.ext <;> simp <;> linarith
    have hb : 2 * ‖b‖ ≤ a.re := by
      by_cases hb0 : b = 0
      · have := (Complex.le_def.1 h1).1
        have h2r := (Complex.le_def.1 h2).1
        simp [hb0] at this h2r ⊢
        linarith
      · have hn : (‖b‖ : ℂ) ≠ 0 := by simpa using hb0
        have hz := (Complex.le_def.1 (h ⟨-(star b) / ‖b‖, by simp [Submonoid.unitSphere, hb0]⟩)).1
        have e : a + b * (-(star b) / ‖b‖) + c * star (-(star b) / (‖b‖ : ℂ)) = a - 2 * ‖b‖ := by
          have : b * star b = (‖b‖ : ℂ) ^ 2 := by simpa using Complex.mul_conj' b
          rw [hc]
          have e2 : star (-(star b) / (‖b‖ : ℂ)) = - b / ‖b‖ := by simp
          rw [e2]
          field_simp
          linear_combination (-2) * this
        simp only [e] at hz
        simp at hz
        linarith
    have haa : a = (a.re : ℂ) := by apply Complex.ext <;> simp [ha]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [LT, hc, Complex.conj_eq_iff_im.2 ha]
    · intro x
      have e : star x ⬝ᵥ (LT (a, b, c)).mulVec x =
          ((a.re * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 4 * (b * star (x 0) * x 1).re : ℝ) : ℂ) := by
        have h0 := Complex.mul_conj' (x 0)
        have h1 := Complex.mul_conj' (x 1)
        have h4 : ((2 * (b * star (x 0) * x 1).re : ℝ) : ℂ) = b * star (x 0) * x 1 + star (b * star (x 0) * x 1) := by
          rw [Complex.star_def, Complex.add_conj]
        push_cast at h4 ⊢
        simp only [star_mul', star_star] at h4
        simp [LT, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc] at h4 ⊢
        rw [← haa]
        linear_combination a * h0 + a * h1 - 2 * h4
      rw [e]
      have h5 : |(b * star (x 0) * x 1).re| ≤ ‖b‖ * ‖x 0‖ * ‖x 1‖ := by
        simpa using Complex.abs_re_le_norm (b * star (x 0) * x 1)
      have h6 := (abs_le.1 h5).1
      have h7 := two_mul_le_add_sq ‖x 0‖ ‖x 1‖
      have h8 : 0 ≤ ‖b‖ := norm_nonneg _
      have : 0 ≤ a.re * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + 4 * (b * star (x 0) * x 1).re := by
        have h9 := mul_le_mul_of_nonneg_left h7 h8
        have h10 := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
        nlinarith
      exact_mod_cast this
  · rintro ⟨-, h⟩ z
    have h1 := h ![1, (z : ℂ)]
    have hz : star (z : ℂ) * z = 1 := by 
      have := Complex.conj_mul' (z : ℂ)
      rw [Circle.norm_coe] at this
      simpa using this
    have e : star ![1, (z : ℂ)] ⬝ᵥ (LT (a, b, c)).mulVec ![1, (z : ℂ)] =
        2 * (a + b * z + c * star (z : ℂ)) := by
      simp [LT, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hz ⊢
      linear_combination a * hz
    rw [e] at h1
    have h2 := mul_nonneg (by norm_num [Complex.le_def] : (0 : ℂ) ≤ 1 / 2) h1
    rwa [← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul] at h2

theorem LS_inj : Function.Injective LS := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b, c⟩ h
  have hz : ∀ z : Circle, a + b * z + c * star (z : ℂ) = 0 := fun z => by
    rw [← LS_apply (a, b, c), h]; rfl
  have h1 := hz 1
  have h2 := hz (-1)
  have h3 := hz ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  simp at h1 h2 h3
  have ha : a = 0 := by linear_combination (h1 + h2) / 2
  have hb : b + c = 0 := by linear_combination (h1 - h2) / 2
  have hc : b - c = 0 := by linear_combination -Complex.I * h3 + Complex.I * ha + (b - c) * Complex.I_mul_I
  have hb' : b = 0 := by linear_combination (hb + hc) / 2
  have hc' : c = 0 := by linear_combination (hb - hc) / 2
  simp [ha, hb', hc']

theorem LT_inj : Function.Injective LT := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b, c⟩ h
  have h0 := congr_fun (congr_fun h 0) 0
  have h1 := congr_fun (congr_fun h 0) 1
  have h2 := congr_fun (congr_fun h 1) 0
  simp [LT] at h0 h1 h2
  simp [h0, h1, h2]

theorem LS_one : LS (1, 0, 0) = 1 := by ext z; simp [LS_apply]
theorem LT_one : LT (1, 0, 0) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LT]

theorem opS : IsOperatorSystem (LinearMap.range LS) where
  one_mem := ⟨_, LS_one⟩
  star_mem := by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    refine ⟨(star a, star c, star b), ?_⟩
    ext z
    simp [LS_apply]; ring
  closed := Submodule.closed_of_finiteDimensional _

theorem opT : IsOperatorSystem (LinearMap.range LT) where
  one_mem := ⟨_, LT_one⟩
  star_mem := by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    refine ⟨(star a, star c, star b), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [LT]
  closed := Submodule.closed_of_finiteDimensional _

theorem sep {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Submodule ℂ E)
    [FiniteDimensional ℂ S] : TopologicalSpace.SeparableSpace S := by
  have := FiniteDimensional.proper ℂ S
  infer_instance


/-- An order and unit preserving isomorphism gives an affine homeomorphism of state spaces. -/
theorem affHomeo {A B : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]
    (S : Submodule ℂ A) (T : Submodule ℂ B) (e : S ≃L[ℂ] T)
    (h1 : ∀ x : S, (x : A) = 1 ↔ (e x : B) = 1) (h2 : ∀ x : S, 0 ≤ (x : A) ↔ 0 ≤ (e x : B)) :
    AffinelyHomeomorphic (stateSpace S) (stateSpace T) := by
  let f : WeakDual ℂ S → WeakDual ℂ T := fun φ =>
    StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (e.symm : T →L[ℂ] S))
  let g : WeakDual ℂ T → WeakDual ℂ S := fun φ =>
    StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (e : S →L[ℂ] T))
  have hf : ∀ φ x, f φ x = φ (e.symm x) := fun φ x => rfl
  have hg : ∀ φ x, g φ x = φ (e x) := fun φ x => rfl
  have fc : Continuous f := WeakDual.continuous_of_continuous_eval fun x => by
    simp only [hf]; exact WeakDual.eval_continuous _
  have gc : Continuous g := WeakDual.continuous_of_continuous_eval fun x => by
    simp only [hg]; exact WeakDual.eval_continuous _
  have fm : ∀ φ ∈ stateSpace S, f φ ∈ stateSpace T := by
    rintro φ ⟨ha, hb⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hf]; exact ha _ ((h1 _).2 (by simpa using hx))
    · rw [hf]; exact hb _ ((h2 _).2 (by simpa using hx))
  have gm : ∀ φ ∈ stateSpace T, g φ ∈ stateSpace S := by
    rintro φ ⟨ha, hb⟩
    exact ⟨fun x hx => ha _ ((h1 _).1 hx), fun x hx => hb _ ((h2 _).1 hx)⟩
  refine ⟨{ toFun := fun φ => ⟨f φ, fm _ φ.2⟩
            invFun := fun φ => ⟨g φ, gm _ φ.2⟩
            left_inv := fun φ => Subtype.ext (DFunLike.ext _ _ fun x => by simp [hf, hg])
            right_inv := fun φ => Subtype.ext (DFunLike.ext _ _ fun x => by simp [hf, hg])
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, ?_⟩
  intro x y z t _ _ h
  refine DFunLike.ext _ _ fun w => ?_
  change (z : WeakDual ℂ S) (e.symm w) = _
  rw [h]
  rfl

theorem surj_of_finrank {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (i : E →ₗᵢ[ℂ] F) (h : Module.finrank ℂ E = Module.finrank ℂ F) : Function.Surjective i :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := i.toLinearMap) h).1 i.injective

/-- An isometry of the dual spaces gives an isometry of the finite dimensional spaces. -/
theorem predual {S T : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    (Φ : StrongDual ℂ S ≃ₗᵢ[ℂ] StrongDual ℂ T) : ∃ J : T →ₗ[ℂ] S, ∀ x, ‖J x‖ = ‖x‖ := by
  let iS := NormedSpace.inclusionInDoubleDualLi ℂ (E := S)
  let iT := NormedSpace.inclusionInDoubleDualLi ℂ (E := T)
  have fd : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ (StrongDual ℂ E) = Module.finrank ℂ E := fun E _ _ _ => by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := ℂ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  have hfin : Module.finrank ℂ S = Module.finrank ℂ (StrongDual ℂ (StrongDual ℂ S)) := by
    rw [fd, fd]
  have fdd : FiniteDimensional ℂ (StrongDual ℂ (StrongDual ℂ S)) := inferInstance
  have hsurj : Function.Surjective iS := by
    exact surj_of_finrank (E := S) (F := StrongDual ℂ (StrongDual ℂ S)) _ hfin
  let eS := LinearIsometryEquiv.ofSurjective iS hsurj
  let pre : StrongDual ℂ (StrongDual ℂ T) →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ S) :=
    { toFun := fun ψ => ψ.comp (Φ.toContinuousLinearEquiv : StrongDual ℂ S →L[ℂ] StrongDual ℂ T)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpre : ∀ ψ, ‖pre ψ‖ = ‖ψ‖ := fun ψ => ContinuousLinearMap.opNorm_comp_linearIsometryEquiv ψ Φ
  refine ⟨eS.symm.toLinearEquiv.toLinearMap ∘ₗ pre ∘ₗ iT.toLinearMap, fun x => ?_⟩
  change ‖eS.symm (pre (iT x))‖ = _
  rw [LinearIsometryEquiv.norm_map, hpre, LinearIsometry.norm_map]


theorem phase (w : ℂ) : ∃ α : ℂ, ‖α‖ = 1 ∧ α * w = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨1, by simp, by simp [h]⟩
  · have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using h
    refine ⟨star w / ‖w‖, by simp [h], ?_⟩
    have := Complex.conj_mul' w
    rw [Complex.star_def]
    field_simp
    linear_combination this

theorem unit_mul {α : ℂ} (h : ‖α‖ = 1) : star α * α = 1 := by
  have := Complex.conj_mul' α
  rw [h] at this
  simpa using this

theorem norm_sq_of {x : M} {r : ℝ} (hr : 0 ≤ r) (h : star x * x = (r : ℂ) • (1 : M)) :
    ‖x‖ ^ 2 = r := by
  rw [sq, ← CStarRing.norm_star_mul_self, h, norm_smul, norm_one, mul_one]
  simpa using abs_of_nonneg hr

theorem N1 {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) : ‖LT (0, α / 2, β / 2)‖ ^ 2 = 1 := by
  refine norm_sq_of zero_le_one ?_
  have h1 := unit_mul hα
  have h2 := unit_mul hβ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LT, Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀] at h1 h2 ⊢ <;> assumption

theorem N3 {ε : ℂ} (hε : ‖ε‖ = 1) (t : ℝ) :
    ‖LT (1, t * ε / 2, -(t * star ε) / 2)‖ ^ 2 = 1 + t ^ 2 := by
  refine norm_sq_of (by positivity) ?_
  have h1 := unit_mul hε
  have e1 : ∀ x : ℂ, 2 * (x / 2) = x := fun x => by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LT, Matrix.mul_apply, Fin.sum_univ_two, e1] at h1 ⊢ <;>
    first
    | ring1
    | linear_combination (t : ℂ) ^ 2 * h1

theorem N2 {ε : ℂ} (hε : ‖ε‖ = 1) : ‖LT (1, ε / 2, star ε / 2)‖ = 2 := by
  have h1 := unit_mul hε
  have e1 : ∀ x : ℂ, 2 * (x / 2) = x := fun x => by ring
  have h : star (LT (1, ε / 2, star ε / 2)) * LT (1, ε / 2, star ε / 2) =
      (2 : ℂ) • LT (1, ε / 2, star ε / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LT, Matrix.mul_apply, Fin.sum_univ_two, e1] at h1 ⊢ <;>
      first
      | ring1
      | linear_combination h1
  have h2 := CStarRing.norm_star_mul_self (x := LT (1, ε / 2, star ε / 2))
  rw [h, norm_smul] at h2
  have h3 : ‖LT (1, ε / 2, star ε / 2)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    have := congr_fun (congr_fun h0 0) 0
    simp [LT] at this
  have h4 := mul_right_cancel₀ h3 h2
  rw [← h4]; simp

theorem quad_finite (u w v : ℂ) (hw : w ≠ 0) :
    {ε : Circle | (ε : ℂ) ^ 2 * u - ε * w + v = 0}.Finite := by
  by_contra hinf
  have hinf : {ε : Circle | (ε : ℂ) ^ 2 * u - ε * w + v = 0}.Infinite := hinf
  let P : Polynomial ℂ := Polynomial.C u * Polynomial.X ^ 2 - Polynomial.C w * Polynomial.X +
    Polynomial.C v
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P
      ((hinf.image (Circle.coe_injective.injOn)).mono ?_)
    rintro _ ⟨ε, hε, rfl⟩
    have hε : (ε : ℂ) ^ 2 * u - ε * w + v = 0 := hε
    change P.eval (ε : ℂ) = 0
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination hε
  have := congr_arg (fun Q => Polynomial.coeff Q 1) hP
  simp [P, Polynomial.coeff_C] at this
  exact hw this

theorem circle_infinite : (Set.univ : Set Circle).Infinite := by
  have : (Set.Ioc (-Real.pi) Real.pi).Infinite :=
    Set.Ioc_infinite (by linarith [Real.pi_pos])
  refine (this.image (f := Circle.exp) ?_).mono (Set.subset_univ _)
  intro x hx y hy h
  rw [← Circle.arg_exp hx.1 hx.2, ← Circle.arg_exp hy.1 hy.2, h]

theorem noIso (K : ℂ × ℂ × ℂ →ₗ[ℂ] C(Circle, ℂ)) (hn : ∀ p, ‖K p‖ = ‖LT p‖)
    (hw : ∃ q, K (1, 0, 0) = LS q) : False := by
  obtain ⟨w, hwd⟩ : ∃ w, w = K (1, 0, 0) := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u, u = K (0, 1 / 2, 0) := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v, v = K (0, 0, 1 / 2) := ⟨_, rfl⟩
  have hK : ∀ (r α β : ℂ) (z : Circle), K (r, α / 2, β / 2) z = r * w z + α * u z + β * v z := by
    intro r α β z
    have : ((r, α / 2, β / 2) : ℂ × ℂ × ℂ) =
        r • ((1 : ℂ), (0 : ℂ), (0 : ℂ)) + α • ((0 : ℂ), (1 / 2 : ℂ), (0 : ℂ)) +
          β • ((0 : ℂ), (0 : ℂ), (1 / 2 : ℂ)) := by
      ext <;> simp <;> ring
    rw [this, map_add, map_add, map_smul, map_smul, map_smul, ← hwd, ← hud, ← hvd]
    simp
  have hle : ∀ (r α β : ℂ) (z : Circle),
      ‖r * w z + α * u z + β * v z‖ ≤ ‖LT (r, α / 2, β / 2)‖ := by
    intro r α β z
    rw [← hK, ← hn]
    exact ContinuousMap.norm_coe_le_norm _ z
  have ha : ∀ z, ‖u z‖ + ‖v z‖ ≤ 1 := by
    intro z
    obtain ⟨α, h1, h2⟩ := phase (u z)
    obtain ⟨β, h3, h4⟩ := phase (v z)
    have h5 := hle 0 α β z
    rw [h2, h4] at h5
    have h6 := N1 h1 h3
    have h7 : ‖LT (0, α / 2, β / 2)‖ ≤ 1 := by
      nlinarith [norm_nonneg (LT (0, α / 2, β / 2))]
    have h8 : ‖(0 : ℂ) * w z + (‖u z‖ : ℂ) + (‖v z‖ : ℂ)‖ = ‖u z‖ + ‖v z‖ := by
      rw [zero_mul, zero_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    linarith
  have hw1 : ∀ z, ‖w z‖ ≤ 1 := by
    intro z
    have h1 := hle 1 0 0 z
    simp only [zero_div, LT_one, norm_one, one_mul, zero_mul, add_zero] at h1
    exact h1
  obtain ⟨z0, hz0⟩ : ∃ z0, w z0 = 0 := by
    obtain ⟨z0, h0⟩ := exists_norm u
    have hu1 : ‖u‖ = 1 := by
      have h1 : ‖LT (0, 1 / 2, 0)‖ ^ 2 * 1 = 1 := by
        have e : star (LT (0, 1 / 2, 0)) * LT (0, 1 / 2, 0) = !![0, 0; 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [LT, Matrix.mul_apply]
        have e2 : star (!![0, 0; 0, 1] : M) * !![0, 0; 0, 1] = !![0, 0; 0, 1] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
        have h3 := CStarRing.norm_star_mul_self (x := (!![0, 0; 0, 1] : M))
        rw [e2] at h3
        have h4 : ‖(!![0, 0; 0, 1] : M)‖ ≠ 0 := by
          rw [norm_ne_zero_iff]
          intro h0
          have := congr_fun (congr_fun h0 1) 1
          simp at this
        have h5 : ‖(!![0, 0; 0, 1] : M)‖ = 1 := by
          apply mul_right_cancel₀ h4; rw [← h3, one_mul]
        rw [mul_one, sq, ← CStarRing.norm_star_mul_self, e, h5]
      rw [hud, hn]
      nlinarith [norm_nonneg (LT (0, 1 / 2, 0))]
    refine ⟨z0, ?_⟩
    by_contra hne
    have hv0 : v z0 = 0 := by
      have := ha z0
      rw [h0, hu1] at this
      exact norm_le_zero_iff.1 (by linarith)
    obtain ⟨α, h1, h2⟩ := phase (u z0)
    obtain ⟨β, h3, h4⟩ := phase (w z0)
    have hpos : 0 < ‖w z0‖ := norm_pos_iff.2 hne
    have hβ := unit_mul h3
    have h5 := hle 1 ((‖w z0‖⁻¹ : ℝ) * (α * star β)) (-((‖w z0‖⁻¹ : ℝ) * star (α * star β))) z0
    have h6 := N3 (ε := α * star β) (by simp [h1, h3]) ‖w z0‖⁻¹
    have h7 : ‖β * (1 * w z0 + (‖w z0‖⁻¹ : ℝ) * (α * star β) * u z0 +
        -((‖w z0‖⁻¹ : ℝ) * star (α * star β)) * v z0)‖ = ‖w z0‖ + ‖w z0‖⁻¹ := by
      have : β * (1 * w z0 + (‖w z0‖⁻¹ : ℝ) * (α * star β) * u z0 +
        -((‖w z0‖⁻¹ : ℝ) * star (α * star β)) * v z0) = ((‖w z0‖ + ‖w z0‖⁻¹ : ℝ) : ℂ) := by
        rw [h0, hu1] at h2
        rw [hv0, Complex.ofReal_add]
        push_cast at h2 ⊢
        linear_combination h4 + (‖w z0‖ : ℂ)⁻¹ * (star β * β) * h2 + (‖w z0‖ : ℂ)⁻¹ * hβ
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_mul, h3, one_mul] at h7
    rw [h7] at h5
    have h8 : ‖w z0‖ * ‖w z0‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have h9 : 0 < ‖w z0‖⁻¹ := by positivity
    have h10 := pow_le_pow_left₀ (by positivity) h5 2
    rw [h6] at h10
    nlinarith
  have hc : ∀ ε : Circle, ∃ z, ‖w z‖ = 1 ∧ (ε : ℂ) ^ 2 * u z - ε * w z + v z = 0 := by
    intro ε
    have hε : ‖(ε : ℂ)‖ = 1 := Circle.norm_coe ε
    obtain ⟨z, hz⟩ := exists_norm (K (1, (ε : ℂ) / 2, star (ε : ℂ) / 2))
    rw [hn, N2 hε, hK, one_mul, add_assoc] at hz
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (ε : ℂ) * u z + star (ε : ℂ) * v z := ⟨_, rfl⟩
    rw [← hY] at hz
    have h1 : ‖Y‖ ≤ 1 := by
      rw [hY]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, hε, one_mul, one_mul]
      exact ha z
    have h2 := hw1 z
    have h3 := norm_add_le (w z) Y
    have h4 := parallelogram_law_with_norm ℝ (w z) Y
    have h5 : ‖w z‖ = 1 := by linarith
    have h6 : ‖Y‖ = 1 := by linarith
    rw [hz, h5, h6] at h4
    have h7 : ‖w z - Y‖ = 0 := by nlinarith [norm_nonneg (w z - Y)]
    have h8 : w z = Y := sub_eq_zero.1 (norm_eq_zero.1 h7)
    refine ⟨z, h5, ?_⟩
    rw [h8, hY]
    linear_combination (-(v z)) * unit_mul hε
  have hZ : {z : Circle | ‖w z‖ = 1}.Infinite := by
    intro hfin
    refine circle_infinite ((hfin.biUnion (t := fun z => {ε : Circle | (ε : ℂ) ^ 2 * u z - ε * w z + v z = 0})
      fun z hz => quad_finite _ _ _ ?_).subset ?_)
    · intro h0
      have hz : ‖w z‖ = 1 := hz
      simp [h0] at hz
    · intro ε _
      obtain ⟨z, h1, h2⟩ := hc ε
      exact Set.mem_biUnion (show z ∈ {z : Circle | ‖w z‖ = 1} from h1) h2
  obtain ⟨⟨a, b, c⟩, hq⟩ := hw
  rw [← hwd] at hq
  let P : Polynomial ℂ := Polynomial.C (b * star c) * Polynomial.X ^ 4 +
    Polynomial.C (a * star c + b * star a) * Polynomial.X ^ 3 +
    Polynomial.C (a * star a + b * star b + c * star c - 1) * Polynomial.X ^ 2 +
    Polynomial.C (a * star b + c * star a) * Polynomial.X + Polynomial.C (c * star b)
  have hP : ∀ z : Circle, P.eval (z : ℂ) = (z : ℂ) ^ 2 * (w z * star (w z) - 1) := by
    intro z
    have h1 := unit_mul (Circle.norm_coe z)
    rw [hq, LS_apply]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, star_add, star_mul', star_star]
    generalize star (z : ℂ) = y at *
    generalize (z : ℂ) = x at *
    linear_combination (-((a * star b + c * star a) * x + (b * star b + c * star c) * x ^ 2 +
      c * star b * (1 + x * y))) * h1
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P
      ((hZ.image (Circle.coe_injective.injOn)).mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    have hz : ‖w z‖ = 1 := hz
    have h := hP z
    rw [mul_comm (w z), unit_mul hz, sub_self, mul_zero] at h
    exact h
  have h := hP z0
  rw [hP0, hz0] at h
  simp at h

end OMA.P_mo_504020_c2

open OMA.P_mo_504020_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504020_c2.main) := by
  intro H
  let e0 : LinearMap.range LS ≃ₗ[ℂ] LinearMap.range LT :=
    (LinearEquiv.ofInjective LS LS_inj).symm.trans (LinearEquiv.ofInjective LT LT_inj)
  let e : LinearMap.range LS ≃L[ℂ] LinearMap.range LT := e0.toContinuousLinearEquiv
  have he : ∀ p, (e ⟨LS p, p, rfl⟩ : M) = LT p := fun p => by
    have : (⟨LS p, p, rfl⟩ : LinearMap.range LS) = LinearEquiv.ofInjective LS LS_inj p := rfl
    rw [this]
    change ((LinearEquiv.ofInjective LT LT_inj) ((LinearEquiv.ofInjective LS LS_inj).symm _) : M) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  have h1 : ∀ x : LinearMap.range LS, (x : C(Circle, ℂ)) = 1 ↔ (e x : M) = 1 := by
    rintro ⟨_, p, rfl⟩
    rw [he]
    change LS p = 1 ↔ _
    rw [← LS_one, ← LT_one, LS_inj.eq_iff, LT_inj.eq_iff]
  have h2 : ∀ x : LinearMap.range LS, 0 ≤ (x : C(Circle, ℂ)) ↔ 0 ≤ (e x : M) := by
    rintro ⟨_, p, rfl⟩
    rw [he]
    exact pos_iff p
  obtain ⟨Φ⟩ := H C(Circle, ℂ) M (LinearMap.range LS) (LinearMap.range LT) opS opT (sep _) (sep _)
    (affHomeo _ _ e h1 h2)
  obtain ⟨J, hJ⟩ := predual Φ
  refine noIso ((LinearMap.range LS).subtype ∘ₗ J ∘ₗ LT.rangeRestrict) (fun p => hJ _) ?_
  obtain ⟨q, hq⟩ := (J (LT.rangeRestrict (1, 0, 0))).2
  exact ⟨q, hq.symm⟩
