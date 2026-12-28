import OMAReductions.R_mo_446704_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Specialize through the residue field at any maximal ideal. -/

private theorem specialization (K : Type) [Field K] [Algebra ℚ K] [Algebra.FiniteType ℚ K] :
    ∃ e : K →ₐ[ℚ] ℂ, ∀ k, IsAlgebraic ℚ (e k) := by
  have : Module.Finite ℚ K := finite_of_finite_type_of_isJacobsonRing ℚ K
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact ⟨e, fun k => IsAlgebraic.algHom e (Algebra.IsAlgebraic.isAlgebraic k)⟩

theorem OMA.solution : OMA.R_mo_446704_R1_H2_R1.H1 := by
  intro S
  let A := Algebra.adjoin ℚ (S : Set ℂ)
  have : Algebra.FiniteType ℚ A :=
    (Subalgebra.fg_iff_finiteType A).mp (Subalgebra.fg_adjoin_finset S)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  obtain ⟨e, he⟩ := specialization (A ⧸ m)
  exact ⟨e.comp (Ideal.Quotient.mkₐ ℚ m), fun z => he _⟩
