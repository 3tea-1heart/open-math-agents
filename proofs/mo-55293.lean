import OMAStatements.S_mo_55293
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_55293
open TensorProduct MvPolynomial

theorem x55_counit_prim {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A] {x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    Coalgebra.counit (R := R) x = 0 := by
  have h := congr(TensorProduct.lid R R ((Coalgebra.counit (R := R)).lTensor R
    $(Coalgebra.rTensor_counit_comul (R := R) x)))
  simpa [hx] using h

theorem x55_antipode_prim {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A] {x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    HopfAlgebra.antipode R x = -x :=
  eq_neg_of_add_eq_zero_left (by
    simpa [hx, x55_counit_prim hx] using HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) x)

theorem x55_cocomm {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A]
    (h : Algebra.adjoin R {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x} = ⊤)
    (a : A) : TensorProduct.comm R A A (Coalgebra.comul (R := R) a) = Coalgebra.comul (R := R) a :=
  congr($(AlgHom.ext_of_adjoin_eq_top h
    (φ₁ := (Algebra.TensorProduct.comm R A A).toAlgHom.comp (Bialgebra.comulAlgHom R A))
    (φ₂ := Bialgebra.comulAlgHom R A) fun x (hx : _ = _) => by simp [hx, add_comm]) a)

abbrev x55R := MvPolynomial (Fin 2) ℤ

noncomputable def x55c (t : Bool) : x55R →ₐ[ℤ] x55R ⊗[ℤ] x55R :=
  aeval ![X 0 ⊗ₜ 1 + 1 ⊗ₜ X 0, X 1 ⊗ₜ 1 + cond t (X 0 ⊗ₜ X 0) 0 + 1 ⊗ₜ X 1]

noncomputable def x55S (t : Bool) : x55R →ₐ[ℤ] x55R := aeval ![-X 0, cond t (X 0 * X 0) 0 - X 1]

noncomputable def x55e : x55R →ₐ[ℤ] ℤ := aeval 0

noncomputable def x55H (t : Bool) : HopfAlgebra ℤ x55R :=
  letI := Bialgebra.ofAlgHom (x55c t) x55e
    (by cases t <;> ext i <;> fin_cases i <;>
      simp [x55c, tmul_add, add_tmul, Algebra.TensorProduct.one_def] <;> abel)
    (by cases t <;> ext i <;> fin_cases i <;> simp [x55c, x55e])
    (by cases t <;> ext i <;> fin_cases i <;> simp [x55c, x55e])
  HopfAlgebra.ofAlgHom (x55S t)
    (by
      ext1 i
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply]
      change Algebra.TensorProduct.lift _ _ _ (x55c t (X i)) = algebraMap ℤ x55R (x55e (X i))
      cases t <;> fin_cases i <;> simp [x55c, x55S, x55e] <;> abel)
    (by
      ext1 i
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, Bialgebra.counitAlgHom_apply]
      change Algebra.TensorProduct.lift _ _ _ (x55c t (X i)) = algebraMap ℤ x55R (x55e (X i))
      cases t <;> fin_cases i <;> simp [x55c, x55S, x55e] <;> abel)

noncomputable def x55ι : x55R →ₐ[ℤ] x55R := aeval ![X 0 + X 0, X 0 * X 0 + X 0 * X 0 + X 1]

theorem x55_inj : Function.Injective x55ι := fun a b h => by
  apply map_injective (Int.castRingHom ℚ) Int.cast_injective
  refine MvPolynomial.funext fun y => ?_
  have : (aeval ![y 0 / 2, y 1 - y 0 ^ 2 / 2]).comp x55ι = aeval y := by
    ext i; fin_cases i <;> simp [x55ι] <;> ring
  simpa [← this, eval_map, ← algebraMap_int_eq, ← aeval_def] using
    congr(aeval ![y 0 / 2, y 1 - y 0 ^ 2 / 2] $h)

theorem x55_comul_compat :
    (Algebra.TensorProduct.map x55ι x55ι).comp (x55c true) = (x55c false).comp x55ι := by
  ext i; fin_cases i <;> simp [x55c, x55ι, tmul_add, add_tmul, add_mul, mul_add] <;> abel

theorem x55_counit_compat : x55e.comp x55ι = x55e := by
  ext i; fin_cases i <;> simp [x55e, x55ι]

theorem x55_all : type_of% @OMA.S_mo_55293.main := by
  refine ⟨fun R A _ _ _ => ?_, fun R A B _ _ _ _ _ f hf => ?_, fun K _ h2 => ⟨fun A _ _ => ?_, ?_⟩,
    x55R, x55R, _, _, x55H false, x55H true, x55ι, x55_inj,
    fun b => congr($x55_comul_compat b), fun b => congr($x55_counit_compat b), ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    refine ⟨by simp, fun x hx y hy => ?_, fun r x hx => ?_, fun x hx y hy => ?_,
      fun x hx => ⟨x55_counit_prim hx, x55_antipode_prim hx⟩, x55_cocomm⟩
    all_goals simp [*, Bialgebra.comul_mul, add_mul, mul_add, tmul_add, add_tmul, sub_tmul,
      tmul_sub, smul_tmul'] <;> abel
  · intro PA PB
    refine (fun h1 : ∀ x ∈ PA, f x ∈ PB => ⟨h1, fun hs hA => top_le_iff.1 ?_⟩)
      fun x (hx : _ = _) => show _ = _ by simp [← hf, hx]
    rw [← (AlgHom.range_eq_top f).2 hs, ← Algebra.map_top, ← hA, AlgHom.map_adjoin]
    exact Algebra.adjoin_mono (Set.image_subset_iff.2 h1)
  · simp only [Set.mem_ofPred_eq]
    refine ⟨fun x hx => ?_, fun hP φ hφ a => ?_⟩
    · have : x ⊗ₜ[K] x + x ⊗ₜ[K] x = (0 : A ⊗[K] A) := by
        rw [← two_smul K, h2, zero_smul]
      simp [pow_two, Bialgebra.comul_mul, hx, add_mul, mul_add]
      linear_combination (norm := abel) this
    · have ha : a ∈ Submodule.span K (Submonoid.closure
          {x : A | Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x} : Set A) := by
        rw [← Algebra.adjoin_eq_span, hP]; trivial
      refine (Submodule.span_le (p := LinearMap.ker (LinearMap.mul' K K ∘ₗ
        TensorProduct.map φ φ ∘ₗ Coalgebra.comul))).2 (fun b hb => ?_) ha
      induction hb using Submonoid.closure_induction_left with
      | one => simp [hφ, Algebra.TensorProduct.one_def]
      | mul_left x hx y =>
        have e : (Algebra.TensorProduct.comm K A A) ((x ⊗ₜ 1) * Coalgebra.comul (R := K) y) =
            (1 ⊗ₜ x) * Coalgebra.comul y := by
          rw [map_mul]; exact congr_arg _ (x55_cocomm hP y)
        show LinearMap.mul' K K (TensorProduct.map φ φ (Coalgebra.comul (x * y))) = 0
        rw [Bialgebra.comul_mul, hx, add_mul, map_add, map_add, ← e]
        change _ + LinearMap.mul' K K (TensorProduct.map φ φ (TensorProduct.comm K A A _)) = 0
        rw [TensorProduct.map_comm, LinearMap.mul'_comm, ← two_mul, h2, zero_mul]
  · refine ⟨MonoidAlgebra K (Multiplicative ℤ), inferInstance, inferInstance,
      Coalgebra.comm_comul K, fun hP => ?_⟩
    have := congr($(AlgHom.ext_of_adjoin_eq_top hP (φ₁ := HopfAlgebra.antipodeAlgHom K _)
      (φ₂ := AlgHom.id K _) fun x hx => ?_)
      (MonoidAlgebra.single (Multiplicative.ofAdd (1:ℤ)) (1:K)))
    · simp [MonoidAlgebra.single_left_inj] at this
      exact absurd this (by decide)
    · show HopfAlgebra.antipode K x = x
      rw [x55_antipode_prim hx]
      exact neg_eq_of_add_eq_zero_left (by rw [← two_smul K, h2, zero_smul])
  · refine eq_top_iff.2 (adjoin_range_X.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨i, rfl⟩
    show x55c false (X i) = X i ⊗ₜ 1 + 1 ⊗ₜ X i
    fin_cases i <;> simp [x55c] <;> rfl
  · intro hP
    let g : x55R →ₐ[ℤ] ZMod 2 := aeval ![1, 0]
    have := congr($(AlgHom.ext_of_adjoin_eq_top hP (φ₁ := g.comp (x55S true)) (φ₂ := g)
      fun p hp => ?_) (X 1))
    · change g (x55S true (X 1)) = g (X 1) at this
      simp [g, x55S] at this
    · letI := x55H true
      change g (x55S true p) = g p
      rw [show x55S true p = -p from x55_antipode_prim hp, map_neg, CharTwo.neg_eq]

end OMA.S_mo_55293

theorem OMA.solution : type_of% @OMA.S_mo_55293.main := OMA.S_mo_55293.x55_all
