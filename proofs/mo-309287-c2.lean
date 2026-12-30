import OMAStatements.S_mo_309287_c2

namespace OMA.P_mo_309287_c2

open OMA.S_mo_309287_c2 TensorProduct CategoryTheory

universe u

section

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma pLin_iff : PIsLinear R S M N ↔
    ∀ (s : S) (f : S ⊗[R] M →ₗ[R] N) (v : S →ₗ[R] M),
      f (s ⊗ₜ[R] v 1) = f (1 ⊗ₜ[R] v s) := by
  have key : ∀ (s : S) (f : S ⊗[R] M →ₗ[R] N) (v : S →ₗ[R] M),
      (p R S M N (actSource s f) v = f (s ⊗ₜ[R] v 1)) ∧
      (actTarget s (p R S M N f) v = f (1 ⊗ₜ[R] v s)) := by
    intro s f v
    constructor
    · change f (s • ((1 : S) ⊗ₜ[R] v 1)) = _
      rw [smul_tmul', smul_eq_mul, mul_one]
    · change f (1 ⊗ₜ[R] v (s * 1)) = _
      rw [mul_one]
  constructor
  · intro h s f v
    have := LinearMap.congr_fun (h s f) v
    rwa [(key s f v).1, (key s f v).2] at this
  · intro h s f
    ext v
    rw [(key s f v).1, (key s f v).2, h]

lemma qLin_iff : QIsLinear R S M ↔
    ∀ (s : S) (v : S →ₗ[R] M), s ⊗ₜ[R] v 1 = (1 : S) ⊗ₜ[R] v s := by
  refine forall₂_congr fun s v => ?_
  change (1 : S) ⊗ₜ[R] v (s * 1) = s • ((1 : S) ⊗ₜ[R] v 1) ↔ _
  rw [mul_one, smul_tmul', smul_eq_mul, mul_one, eq_comm]

/-- If `f` equalises the two terms of every generator, it vanishes on their `S`-span. -/
lemma vanish (f : S ⊗[R] M →ₗ[R] N)
    (h : ∀ (s : S) (v : S →ₗ[R] M), f (s ⊗ₜ[R] v 1) = f (1 ⊗ₜ[R] v s)) :
    ∀ x ∈ D R S M, f x = 0 := by
  intro x hx
  have : ∀ t : S, f (t • x) = 0 := by
    refine Submodule.span_induction (p := fun x _ => ∀ t : S, f (t • x) = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, v, rfl⟩ t
      have h1 := h (t * s) v
      have h2 := h t (actHom s v)
      have e1 : actHom s v 1 = v s := by change v (s * 1) = _; rw [mul_one]
      have e2 : actHom s v t = v (t * s) := by change v (s * t) = _; rw [mul_comm]
      rw [e1, e2] at h2
      rw [smul_sub, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, map_sub, h1, h2,
        sub_self]
    · intro t; simp
    · intro x y _ _ hx hy t
      rw [smul_add, map_add, hx, hy, add_zero]
    · intro a x _ hx t
      rw [smul_smul]; exact hx _
  simpa using this 1

end

end OMA.P_mo_309287_c2

open OMA.S_mo_309287_c2 OMA.P_mo_309287_c2 TensorProduct CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_309287_c2.main := by
  refine ⟨?_, ?_⟩
  · intro R S _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro M N _ _ _ _
      rw [pLin_iff]
      constructor
      · intro h f
        exact vanish f fun s v => h s f v
      · intro h s f v
        have := h f _ (Submodule.subset_span ⟨s, v, rfl⟩)
        rwa [map_sub, sub_eq_zero] at this
    · intro M _ _
      rw [qLin_iff]
      constructor
      · intro h s v
        exact pLin_iff.1 (h (S ⊗[R] M)) s LinearMap.id v
      · intro h N _ _
        exact pLin_iff.2 fun s f v => by rw [h]
    · rw [CommRingCat.epi_iff_epi, Algebra.isEpi_iff_forall_one_tmul_eq]
      constructor
      · intro h s
        exact (pLin_iff.1 (h S (S ⊗[R] S)) s LinearMap.id LinearMap.id).symm
      · intro h M N _ _ _ _
        refine pLin_iff.2 fun s f v => ?_
        have := congrArg (LinearMap.lTensor S v) (h s)
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul] at this
        rw [this]
  · intro h
    have := pLin_iff.1 h (0, 1)
      ((LinearMap.snd ℤ ℤ ℤ) ∘ₗ (TensorProduct.rid ℤ (ℤ × ℤ)).toLinearMap) (LinearMap.fst ℤ ℤ ℤ)
    simp at this
