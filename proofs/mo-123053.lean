import OMAStatements.S_mo_123053

/-!
# A rank-four candidate for the Hopf–Borel question

Source https://mathoverflow.net/questions/123053

The algebra is `R[x,y]/(x² - t y, y²)` for `R = 𝔽₂[t]`. Its proposed
grading gives `x` degree two and `y` degree four. Here `x = ω` and `t = X`.
Maps out of it come from the universal property of the two quadratic
extensions, and its basis `1, x, y, xy` is the tower basis.
-/

namespace OMA.S_mo_123053

open Polynomial QuadraticAlgebra Algebra.TensorProduct
open TensorProduct
noncomputable section

abbrev R := Polynomial (ZMod 2)
abbrev B := QuadraticAlgebra R 0 0
abbrev A := QuadraticAlgebra B ⟨0, X⟩ 0
abbrev y : A := .C ω

@[simp] lemma y_sq : y * y = 0 := by ext <;> simp
@[simp] lemma x_sq : (ω : A) * ω = (X : R) • y := by ext <;> simp

def homogeneousBasis : Module.Basis (Fin 4) R A :=
  ((basis (0 : R) 0).smulTower (basis _ _)).reindex finProdFinEquiv

lemma repr_apply (z : A) (i : Fin 4) :
    homogeneousBasis.repr z i = ![z.re.re, z.im.re, z.re.im, z.im.im] i := by
  fin_cases i <;> simp [homogeneousBasis, Module.Basis.smulTower_repr] <;> rfl

lemma basis_apply (i : Fin 4) : homogeneousBasis i = ![1, ω, y, ω * y] i := by
  refine homogeneousBasis.apply_eq_iff.2 (Finsupp.ext fun j => ?_)
  rw [repr_apply]
  fin_cases i, j <;> simp

variable {C : Type} [CommRing C] [Algebra R C]

lemma algHom_ext {f g : A →ₐ[R] C} (hx : f ω = g ω) (hy : f y = g y) : f = g :=
  AlgHom.toLinearMap_injective (homogeneousBasis.ext fun i => by
    fin_cases i <;> simp [basis_apply, hx, hy])

section
variable (u v : C) (hu : u * u = (X : R) • v) (hv : v * v = 0)

/-- Evaluate with any two elements satisfying the two defining relations. -/
def evaluate : A →ₐ[R] C :=
  let g : B →ₐ[R] C := lift ⟨v, by simp [hv]⟩
  let := g.toRingHom.toAlgebra
  (lift ⟨u, by simp [← Algebra.algebraMap_eq_smul_one, RingHom.algebraMap_toAlgebra, g, hu]⟩ :
    A →ₐ[B] C).restrictScalars R

lemma evaluate_apply (z : A) : evaluate u v hu hv z =
    (z.re.re • 1 + z.re.im • v) * 1 + (z.im.re • 1 + z.im.im • v) * u := rfl

@[simp] lemma evaluate_x : evaluate u v hu hv ω = u := by simp [evaluate_apply]
@[simp] lemma evaluate_y : evaluate u v hu hv y = v := by simp [evaluate_apply]
end

lemma add_self_zero (u : C) : u + u = 0 := by
  simp [← two_smul R, CharTwo.two_eq_zero]

lemma add_mul_self (u v : C) : (u + v) * (u + v) = u * u + v * v := by
  linear_combination add_self_zero (u * v)

def primitive (u : A) : A ⊗[R] A := u ⊗ₜ[R] 1 + 1 ⊗ₜ[R] u

abbrev comultiplication : A →ₐ[R] A ⊗[R] A :=
  evaluate (primitive ω) (primitive y)
    (by simp [primitive, add_mul_self, smul_add, ← smul_tmul'])
    (by simp [primitive, add_mul_self])

abbrev augmentation : A →ₐ[R] R := evaluate 0 0 (by simp) (by simp)

instance : Algebra R (ZMod 2) := (evalRingHom 0).toAlgebra

lemma not_monogenic (u : A) : Algebra.adjoin R {u} ≠ ⊤ := by
  intro h
  obtain ⟨i, j, hne, hk⟩ := (by decide : ∀ a b : ZMod 2,
      ∃ i j : ZMod 2, (i = 1 ∨ j = 1) ∧ 0 = b * j + i * a) (u.im.re.eval 0) (u.re.im.eval 0)
  let f : A →ₐ[R] QuadraticAlgebra (ZMod 2) 0 0 :=
    evaluate (i • ω) (j • ω)
      (by ext <;> simp [RingHom.smul_toAlgebra]) (by ext <;> simp)
  have hle : Algebra.adjoin R {u} ≤ (Algebra.ofId R _).range.comap f :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨.C (f u).re, by
      ext <;> simp [f, evaluate_apply, Algebra.algebraMap_eq_smul_one, RingHom.smul_toAlgebra] <;>
        exact hk⟩)
  have hz (z : A) : (f z).im = 0 := by
    obtain ⟨r, hr⟩ := hle (h.ge trivial : z ∈ _)
    exact hr ▸ rfl
  rcases hne with rfl | rfl
  · simpa [f] using hz ω
  · simpa [f] using hz y

lemma augmented_idempotents (f : A →ₐ[R] A)
    (haug : augmentation.comp f = augmentation) (hid : f.comp f = f) :
    f = AlgHom.id R A ∨ f = (Algebra.ofId R A).comp augmentation := by
  have hff : f (f ω) = f ω := DFunLike.congr_fun hid ω
  obtain ⟨a, b, c, hx⟩ : ∃ a b c : R, f ω = a • ω + b • y + c • (ω * y) := by
    refine ⟨(f ω).im.re, (f ω).re.im, (f ω).im.im, ?_⟩
    have h0 : (f ω).re.re = 0 := by
      simpa [evaluate_apply] using DFunLike.congr_fun haug ω
    ext : 2 <;> simp [h0]
  have hfy : f y = (a * a) • y := by
    refine smul_right_injective A (X_ne_zero (R := ZMod 2)) ?_
    dsimp only
    rw [← map_smul, ← x_sq, map_mul, hx]
    ext : 2 <;> simp [mul_comm, mul_assoc, CharTwo.add_self_eq_zero]
  have hax : a * a = a := by
    simpa [hx, hfy] using congrArg (·.im.re) hff
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hax with rfl | rfl
  · have hy : f y = 0 := by simp [hfy]
    have h : f ω = 0 := by
      rw [← hff, hx]
      simp [hy, Algebra.smul_def]
    exact .inr (by apply algHom_ext <;> simp [h, hy])
  · have hy : f y = y := by simp [hfy]
    rw [one_smul, add_assoc] at hx
    rw [hx, map_add, show f (b • y + c • (ω * y)) = b • y + c • (ω * y) by
      rw [map_add, map_smul, map_smul, map_mul, hy, hx]
      ext : 2 <;> simp] at hff
    exact .inl (by apply algHom_ext <;> simp [add_right_cancel hff, hy])

/-- The projection onto a tensor factor is an idempotent whose image is
the factor embedded via the unit of the other factor. -/
lemma tensor_indecomposable : TensorIndecomposable R A augmentation := by
  intro B C _ _ _ _ augB augC e he
  let g := map (.id R B) ((Algebra.ofId R C).comp augC)
  let f : A →ₐ[R] A := .comp ↑e (g.comp ↑e.symm)
  have hg (w) : g (g w) = g w := DFunLike.congr_fun (show g.comp g = g by
    ext <;> simp [g, Algebra.algebraMap_eq_smul_one]) w
  have ha : augmentation.comp f = augmentation := by
    refine AlgHom.ext fun z => ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    simpa [f] using DFunLike.congr_fun (show
      (augmentation.comp ↑e).comp g = augmentation.comp ↑e by
        rw [he]; ext <;> simp [g]) w
  rcases augmented_idempotents f ha (AlgHom.ext fun z => by simp [f, hg]) with h | h
  · refine .inr fun c => ⟨augC c, ?_⟩
    simpa [f, g] using congrArg (productMap ((Algebra.ofId R C).comp augB) (.id R C))
      (congrArg e.symm (DFunLike.congr_fun h (e (1 ⊗ₜ c))))
  · refine .inl fun b => ⟨augB b, ?_⟩
    simp [AlgHom.ext_iff] at he
    simpa [f, g, he] using congrArg (productMap (.id R B) ((Algebra.ofId R B).comp augC))
      (congrArg e.symm (DFunLike.congr_fun h.symm (e (b ⊗ₜ 1))))

instance : Bialgebra R A := .ofAlgHom comultiplication augmentation
  (by apply algHom_ext <;> simp [primitive, add_tmul, tmul_add, add_assoc, one_def])
  (by apply algHom_ext <;> simp [primitive])
  (by apply algHom_ext <;> simp [primitive])

@[simp] lemma comul_algHom : Bialgebra.comulAlgHom R A = comultiplication := rfl
@[simp] lemma counit_algHom : Bialgebra.counitAlgHom R A = augmentation := rfl

lemma lift_id_tmul (u v : A) : lift (.id R A) (.id R A)
    (fun _ _ => .all _ _) (u ⊗ₜ[R] v) = u * v := rfl

instance : HopfAlgebra R A :=
  .ofAlgHom (AlgHom.id R A)
    (by apply algHom_ext <;> simp [primitive, lift_id_tmul, add_self_zero])
    (by apply algHom_ext <;> simp [primitive, add_self_zero])

instance : Coalgebra.IsCocomm R A :=
  ⟨congrArg AlgHom.toLinearMap (show
    (Algebra.TensorProduct.comm R A A).toAlgHom.comp comultiplication = comultiplication by
      apply algHom_ext <;> simp [primitive, add_comm])⟩

def connectedGrading : Grading R A where
  basis := homogeneousBasis
  one_eq := basis_apply 0
  mul_homogeneous i j k h := by
    fin_cases i, j, k <;> simp_all [basis_apply, repr_apply]
  comul_homogeneous i j k h := by
    show (homogeneousBasis.tensorProduct homogeneousBasis).repr (comultiplication _) _ = 0
    fin_cases i, j, k <;>
      simp_all [basis_apply, repr_apply, primitive, add_mul, mul_add, one_def]
  counit_homogeneous i h := by
    show augmentation _ = 0
    fin_cases i <;> simp_all [basis_apply]
  antipode_eq _ := rfl

def witness : Counterexample :=
  ⟨A, inferInstance, .of_basis homogeneousBasis, .of_basis homogeneousBasis, connectedGrading,
    not_monogenic, tensor_indecomposable⟩

end
end OMA.S_mo_123053

theorem OMA.solution : type_of% @OMA.S_mo_123053.main :=
  ⟨OMA.S_mo_123053.witness⟩
