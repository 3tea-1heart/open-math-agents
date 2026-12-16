import OMAStatements.S_mo_104584
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Algebraic.Integral

-- Problem: G-torsor whose ring of regular functions is a field.
-- Upstream: formal-conjectures statements/mo-104584.lean:0 (declaration OMA.S_mo_104584.main)

namespace OMA

lemma subalgebra_isField_of_faithfullyFlat {k F : Type} [Field k] [Field F]
    [Algebra k F] (S : Subalgebra k F) [Module.FaithfullyFlat S F] : IsField S := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  have hf : algebraMap S F a ≠ 0 := fun h => ha (Subtype.ext h)
  have hu : IsUnit a := isUnit_of_map_unit (algebraMap S F) a (isUnit_iff_ne_zero.mpr hf)
  exact isUnit_iff_exists_inv.mp hu

lemma algebraic_of_fg_isField {k F : Type} [Field k] [Field F] [Algebra k F]
    (S : Subalgebra k F) (hfg : S.FG) (hf : IsField S) (x : S) : IsAlgebraic k (x : F) := by
  letI : Field S := hf.toField
  letI : Algebra.FiniteType k S := S.fg_iff_finiteType.mp hfg
  letI : Module.Finite k S := finite_of_finite_type_of_isJacobsonRing k S
  exact (IsAlgebraic.of_finite k x).algHom S.val

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A hfg hflat hcover
  have hfield : ∀ i, IsField (A i) := fun i => by
    letI := hflat i
    exact OMA.subalgebra_isField_of_faithfullyFlat (A i)
  refine ⟨hfield, ⟨?_⟩⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact OMA.algebraic_of_fg_isField (A i) (hfg i) (hfield i) ⟨x, hi⟩
