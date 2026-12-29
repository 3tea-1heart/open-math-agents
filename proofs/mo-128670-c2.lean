import OMAStatements.S_mo_128670_c2

namespace OMA.P_mo_128670_c2
open OMA.S_mo_128670_c2

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

lemma congr_radical (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F)
    (hf : ∀ x : Fin 3 → V, (∃ i, σ (x i) = 0) → f x = 0) (x x' : Fin 3 → V)
    (h : ∀ i, σ (x i - x' i) = 0) : f x = f x' := by
  have step : ∀ (z : Fin 3 → V) (i : Fin 3) (a b : V), σ (a - b) = 0 →
      f (Function.update z i a) = f (Function.update z i b) := by
    intro z i a b hab
    rw [← sub_eq_zero, ← f.map_update_sub]
    exact hf _ ⟨i, by simpa using hab⟩
  have e0 : x = Function.update x 0 (x 0) := by simp
  have e1 : Function.update x 0 (x' 0) = Function.update (Function.update x 0 (x' 0)) 1 (x 1) := by
    ext i; fin_cases i <;> simp
  have e2 : Function.update (Function.update x 0 (x' 0)) 1 (x' 1) =
      Function.update (Function.update (Function.update x 0 (x' 0)) 1 (x' 1)) 2 (x 2) := by
    ext i; fin_cases i <;> simp
  have e3 : Function.update (Function.update (Function.update x 0 (x' 0)) 1 (x' 1)) 2 (x' 2)
      = x' := by
    ext i; fin_cases i <;> simp
  calc f x = f (Function.update x 0 (x 0)) := by rw [← e0]
    _ = f (Function.update x 0 (x' 0)) := step _ _ _ _ (h 0)
    _ = f (Function.update (Function.update x 0 (x' 0)) 1 (x 1)) := by rw [← e1]
    _ = f (Function.update (Function.update x 0 (x' 0)) 1 (x' 1)) := step _ _ _ _ (h 1)
    _ = f (Function.update (Function.update (Function.update x 0 (x' 0)) 1 (x' 1)) 2 (x 2)) := by
        rw [← e2]
    _ = f (Function.update (Function.update (Function.update x 0 (x' 0)) 1 (x' 1)) 2 (x' 2)) :=
        step _ _ _ _ (h 2)
    _ = f x' := by rw [e3]

lemma backward (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F) (hs : ∀ u v, σ u v = σ v u)
    (h3 : Module.finrank F (LinearMap.range σ) = 3)
    (hf : ∀ x : Fin 3 → V, (∃ i, σ (x i) = 0) → f x = 0) : HasConstant f σ := by
  have hfree : Module.Free F (LinearMap.range σ) :=
    Module.Free.of_divisionRing F (LinearMap.range σ)
  have hfin : FiniteDimensional F (LinearMap.range σ) := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq F (LinearMap.range σ) h3
  let φ : V →ₗ[F] (Fin 3 → F) := b.equivFun.toLinearMap ∘ₗ σ.rangeRestrict
  have hφs : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact b.equivFun.surjective.comp σ.surjective_rangeRestrict
  have hφ0 : ∀ v, φ v = 0 → σ v = 0 := by
    intro v hv
    have : σ.rangeRestrict v = 0 := b.equivFun.map_eq_zero_iff.1 hv
    exact congrArg Subtype.val this
  have hφ1 : ∀ v, σ v = 0 → φ v = 0 := by
    intro v hv
    have : σ.rangeRestrict v = 0 := Subtype.ext hv
    change b.equivFun (σ.rangeRestrict v) = 0
    rw [this, map_zero]
  obtain ⟨s, hs1⟩ := φ.exists_rightInverse_of_surjective hφs
  have hsφ : ∀ a, φ (s a) = a := fun a => LinearMap.congr_fun hs1 a
  have hk : ∀ v, σ (v - s (φ v)) = 0 := fun v => hφ0 _ (by rw [map_sub, hsφ, sub_self])
  have hl : ∀ u v, σ u v = σ (s (φ u)) (s (φ v)) := by
    intro u v
    have h1 := LinearMap.congr_fun (hk u) v
    have h2 := LinearMap.congr_fun (hk v) (s (φ u))
    simp only [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, sub_eq_zero] at h1 h2
    rw [h1, hs, h2, hs]
  let S : Matrix (Fin 3) (Fin 3) F :=
    Matrix.of fun i j => σ (s (Pi.single i 1)) (s (Pi.single j 1))
  have hexp : ∀ a : Fin 3 → F, s a = ∑ i, a i • s (Pi.single i 1) := by
    intro a
    conv_lhs => rw [pi_eq_sum_univ' a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  have hS : S.det ≠ 0 := by
    intro h0
    obtain ⟨a, ha, ha0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply ha
    rw [← hsφ a]
    apply hφ1
    ext v
    have h2 := hl (s a) v
    rw [hsφ, hexp (φ v), map_sum] at h2
    rw [h2, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h3 := congrFun ha0 j
    rw [map_smul, hexp a, map_sum, LinearMap.sum_apply]
    simp only [Matrix.vecMul, dotProduct, S, Matrix.of_apply, Pi.zero_apply] at h3
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [h3, mul_zero]
  let g := f.compLinearMap s
  have hg : ∀ x : Fin 3 → V, f x = g (Pi.basisFun F (Fin 3)) *
      Matrix.det (Matrix.of fun i j => φ (x i) j) := by
    intro x
    have h1 : f x = g (fun i => φ (x i)) := congr_radical f σ hf _ _ (fun i => hk (x i))
    rw [h1]
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det (Pi.basisFun F (Fin 3)) g]
    rw [AlternatingMap.smul_apply, smul_eq_mul, Pi.basisFun_det]
    rfl
  refine ⟨g (Pi.basisFun F (Fin 3)) ^ 2 / S.det, fun x y => ?_⟩
  have hM : (Matrix.of fun i j => σ (x i) (y j)) =
      (Matrix.of fun i j => φ (x i) j) * S * (Matrix.of fun i j => φ (y i) j).transpose := by
    ext i j
    rw [Matrix.of_apply, hl, hexp (φ (x i)), hexp (φ (y j))]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hg x, hg y]
  field_simp

lemma forward (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F) (hs : ∀ u v, σ u v = σ v u)
    (h : HasConstant f σ) (hf : f ≠ 0) :
    Module.finrank F (LinearMap.range σ) = 3 ∧
      ∀ x : Fin 3 → V, (∃ i, σ (x i) = 0) → f x = 0 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hf (AlternatingMap.ext hh)
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => σ (x i) (x j)
  have hcM : c * M.det ≠ 0 := by
    rw [← hc x x]; exact mul_ne_zero hx hx
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcM
  have hM : IsUnit M.det := (right_ne_zero_of_mul hcM).isUnit
  refine ⟨?_, ?_⟩
  · have hli : LinearIndependent F (fun i => σ (x i)) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have h1 : Matrix.vecMul a M = 0 := by
        ext j
        have := LinearMap.congr_fun ha (x j)
        simpa [Matrix.vecMul, dotProduct, M, LinearMap.sum_apply] using this
      have h2 := Matrix.eq_zero_of_vecMul_eq_zero (right_ne_zero_of_mul hcM) h1
      exact fun i => congrFun h2 i
    let e : Fin 3 → V := fun j => ∑ i, M⁻¹ i j • x i
    have he : ∀ k j, σ (x k) (e j) = (1 : Matrix (Fin 3) (Fin 3) F) k j := by
      intro k j
      rw [← Matrix.mul_nonsing_inv M hM]
      simp [e, Matrix.mul_apply, M, mul_comm]
    have hr : LinearMap.range σ = Submodule.span F (Set.range fun i => σ (x i)) := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        let a : Fin 3 → F := fun k => σ w (e k)
        let w' := w - ∑ k, a k • x k
        have hw : ∀ j, σ w' (e j) = 0 := by
          intro j
          simp [w', LinearMap.sum_apply, he, Matrix.one_apply, a]
        have hxe : ∀ i, x i = ∑ j, M i j • e j := by
          intro i
          have h1 := Matrix.mul_nonsing_inv M hM
          have h2 := Matrix.nonsing_inv_mul M hM
          have h3 : ∀ k, ∑ j, M i j * M⁻¹ k j = (1 : Matrix (Fin 3) (Fin 3) F) i k := by
            intro k
            have hsym : M.transpose = M := by ext p q; exact hs _ _
            rw [← h1, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            have : M⁻¹.transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
            rw [← congrFun (congrFun this k) j, Matrix.transpose_apply]
          simp only [e, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp only [← Finset.sum_smul, h3]
          simp [Matrix.one_apply]
        have hw2 : ∀ j, σ w' (x j) = 0 := by
          intro j
          rw [hxe j]; simp [hw]
        have hz : σ w' = 0 := by
          ext y
          have h1 : f ![w', x 1, x 2] = 0 := by
            have h2 := hc ![w', x 1, x 2] x
            rw [Matrix.det_eq_zero_of_row_eq_zero 0 (by intro j; simpa using hw2 j), mul_zero] at h2
            exact (mul_eq_zero.1 h2).resolve_right hx
          have h3 := hc ![w', x 1, x 2] ![y, e 1, e 2]
          rw [h1, zero_mul, Matrix.det_fin_three] at h3
          simp [he, hw, hc0] at h3
          simpa using h3
        have : σ w = ∑ k, a k • σ (x k) := by
          have := hz
          simp only [w', map_sub, map_sum, map_smul, sub_eq_zero] at this
          exact this
        rw [this]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨x i, rfl⟩
    rw [hr, finrank_span_eq_card hli, Fintype.card_fin]
  · rintro z ⟨i, hi⟩
    have h2 := hc z x
    rw [Matrix.det_eq_zero_of_row_eq_zero i (by intro j; simp [hi]), mul_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_right hx

lemma pair (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F) (hs : ∀ u v, σ u v = σ v u) :
    HasConstant f σ ↔
      f = 0 ∨ (Module.finrank F (LinearMap.range σ) = 3 ∧
        ∀ x : Fin 3 → V, (∃ i, σ (x i) = 0) → f x = 0) := by
  constructor
  · intro h
    by_cases hf : f = 0
    · exact Or.inl hf
    · exact Or.inr (forward f σ hs h hf)
  · rintro (rfl | ⟨h, h'⟩)
    · exact ⟨0, by simp⟩
    · exact backward f σ hs h h'

lemma dims [FiniteDimensional F V] (σ : V →ₗ[F] V →ₗ[F] F) (hs : ∀ u v, σ u v = σ v u)
    (hn : σ.Nondegenerate) :
    (∀ f : V [⋀^Fin 3]→ₗ[F] F, HasConstant f σ) ↔ Module.finrank F V ≤ 3 := by
  have hker : LinearMap.ker σ = ⊥ := LinearMap.separatingLeft_iff_ker_eq_bot.1 hn.1
  have hrk : Module.finrank F (LinearMap.range σ) = Module.finrank F V :=
    LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hker)
  constructor
  · intro h
    by_contra hlt
    have h4 : 3 ≤ Module.finrank F V := by omega
    let b := Module.finBasis F V
    let φ : V →ₗ[F] (Fin 3 → F) := LinearMap.pi fun i => b.coord (Fin.castLE h4 i)
    let f : V [⋀^Fin 3]→ₗ[F] F := Matrix.detRowAlternating.compLinearMap φ
    have hf1 : f (fun i => b (Fin.castLE h4 i)) = 1 := by
      have : (fun i => φ (b (Fin.castLE h4 i))) = (1 : Matrix (Fin 3) (Fin 3) F) := by
        ext i j
        simp [φ, Finsupp.single_apply, Matrix.one_apply]
      change Matrix.det (fun i => φ (b (Fin.castLE h4 i))) = 1
      rw [this, Matrix.det_one]
    have hf : f ≠ 0 := by
      intro h0
      rw [h0] at hf1
      simp at hf1
    have := (forward f σ hs (h f) hf).1
    omega
  · intro h f
    rw [pair f σ hs]
    by_cases h3 : Module.finrank F V = 3
    · refine Or.inr ⟨by omega, ?_⟩
      rintro x ⟨i, hi⟩
      have : x i ∈ LinearMap.ker σ := hi
      rw [hker, Submodule.mem_bot] at this
      exact f.map_coord_zero i this
    · left
      ext x
      rw [AlternatingMap.zero_apply]
      apply f.map_linearDependent
      intro hl
      have := hl.fintype_card_le_finrank
      rw [Fintype.card_fin] at this
      omega

lemma no : ¬ ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
        (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F),
        (∀ u v, σ u v = σ v u) → σ.Nondegenerate → HasConstant f σ := by
  intro h
  let σ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun u v => u ⬝ᵥ v) add_dotProduct smul_dotProduct dotProduct_add
      (fun c u v => dotProduct_smul c u v)
  have hs : ∀ u v, σ u v = σ v u := fun u v => dotProduct_comm u v
  have hl : σ.SeparatingLeft := fun u hu => dotProduct_eq_zero u hu
  have hn : σ.Nondegenerate := ⟨hl, fun v hv => hl v fun u => by rw [hs]; exact hv u⟩
  have := (dims σ hs hn).1 fun f => h ℚ _ f σ hs hn
  simp at this

end OMA.P_mo_128670_c2

theorem OMA.solution : type_of% @OMA.S_mo_128670_c2.main := by
  refine ⟨OMA.P_mo_128670_c2.no, ?_, ?_, ?_⟩
  · intro F _ V _ _ _ σ hs hn
    exact OMA.P_mo_128670_c2.dims σ hs hn
  · intro F _ V _ _ f σ hs
    exact OMA.P_mo_128670_c2.pair f σ hs
  · intro x y hx hy
    simp only [Matrix.trace_fin_two] at hx hy
    have h0 := fun i => eq_neg_of_add_eq_zero_right (hx i)
    have h1 := fun i => eq_neg_of_add_eq_zero_right (hy i)
    simp [Matrix.det_fin_three, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    ring
