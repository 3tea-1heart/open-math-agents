import OMAStatements.S_mo_133378
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_133378

universe u

lemma OMA.matrix_semisimple (k : Type u) [Field k] :
    IsSemisimpleRing (Matrix (Fin 2) (Fin 2) k) := by
  let A := Matrix (Fin 2) (Fin 2) k
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  infer_instance

lemma OMA.semiprojective {A : Type u} [Ring A] [IsSemisimpleRing A]
    (M : ModuleCat.{u} A) : Projective M := by
  have : Module.Projective A M := Module.Projective.of_lifting_property fun f g hf =>
    IsSemisimpleModule.lifting_property f hf g
  infer_instance

lemma OMA.ext_zero_finite (k : Type u) [Field k] {A : Type u} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (M N : ModuleCat.{u} A)
    [Module.Finite A M] [Module.Finite A N] : FiniteDimensional k (Ext M N 0) := by
  let := M.moduleOfAlgebraModule (k := k)
  let := N.moduleOfAlgebraModule (k := k)
  have := M.isScalarTower_of_algebra_moduleCat (k := k)
  have := N.isScalarTower_of_algebra_moduleCat (k := k)
  have : FiniteDimensional k M := Module.Finite.trans A M
  have : FiniteDimensional k N := Module.Finite.trans A N
  let f : (M ⟶ N) →ₗ[k] (M →ₗ[k] N) :=
    { toFun := fun g => g.hom.restrictScalars k
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply ModuleCat.hom_ext
    ext m
    exact LinearMap.congr_fun h m
  exact FiniteDimensional.of_injective (f.comp (Ext.linearEquiv₀ (R := k)).toLinearMap)
    (hf.comp (Ext.linearEquiv₀ (R := k)).injective)

theorem OMA.solution : type_of% @OMA.S_mo_133378.main := by
  intro k hk
  classical
  let A := Matrix (Fin 2) (Fin 2) k
  have : IsSemisimpleRing A := OMA.matrix_semisimple k
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro M N hM hN
  have := OMA.semiprojective M
  have := OMA.ext_zero_finite k M N
  let b := Module.finBasis k (Ext M N 0)
  refine ⟨_, fun _ => 0, b, ?_⟩
  intro U hb hcomp n
  apply top_unique
  intro x _
  cases n with
  | succ n =>
    rw [Ext.eq_zero_of_projective x]
    exact (U _).zero_mem
  | zero =>
    -- Scalar multiplication is composition with a scalar multiple of the identity.
    let V : Submodule k (Ext M N 0) :=
      { carrier := U 0
        add_mem' := (U 0).add_mem
        zero_mem' := (U 0).zero_mem
        smul_mem' := by
          intro c y hy
          change c • y ∈ U 0
          simpa only [Ext.smul_comp, Ext.mk₀_id_comp] using
            hcomp 0 0 (c • Ext.mk₀ (𝟙 M)) y hy }
    have leV : Submodule.span k (Set.range b) ≤ V := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hb i)
    rw [b.span_eq] at leV
    exact leV (Submodule.mem_top : x ∈ (⊤ : Submodule k (Ext M N 0)))
