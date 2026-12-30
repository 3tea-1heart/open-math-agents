import OMAStatements.S_mo_366618

open Algebra Module
open scoped TensorProduct

namespace OMA.S_mo_366618

-- 乘法算子的迹与换基相容，因此判别式也与任意基变换相容。
private theorem discr_baseChange {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Free R S] (T : Type) [CommRing T] [Algebra R T]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι R S) :
    algebraMap R T (discr R b) = discr T (Algebra.TensorProduct.basis T b) := by
  rw [discr_def, discr_def, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp only [Matrix.map_apply, traceMatrix_apply, traceForm_apply,
    Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]

-- 分裂代数中，用第 i 个坐标幂等元配对即可读出第 i 个坐标。
private theorem trace_coordinate (K I : Type) [Field K] [Finite I] [DecidableEq I]
    (x : I → K) (i : I) :
    Algebra.trace K (I → K) (x * Pi.single i 1) = x i := by
  have h : Algebra.lmul K (I → K) (x * Pi.single i 1) =
      (LinearMap.proj i : (I → K) →ₗ[K] K).smulRight (Pi.single i (x i)) := by
    ext y j
    by_cases hj : j = i
    · subst j
      simp [mul_comm]
    · simp [Pi.single_eq_of_ne hj]
  rw [Algebra.trace_apply, h, LinearMap.trace_smulRight]
  simp

-- 代数闭域上，非退化迹型排除了幂零元，约化 Artin 代数分解成域的积。
private theorem etale_iff_discr_closed {K B : Type} [Field K] [IsAlgClosed K]
    [CommRing B] [Algebra K B] [Module.Finite K B]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K B) :
    Algebra.Etale K B ↔ discr K b ≠ 0 := by
  classical
  have : IsArtinianRing B := .of_finite K B
  rw [discr_def, traceMatrix_of_basis, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero,
    LinearMap.BilinForm.Nondegenerate,
    (traceForm_isSymm K (S := B)).isRefl.nondegenerate_iff_separatingLeft]
  constructor
  · intro h x hx
    let e := Algebra.FormallyEtale.equivPiOfIsSepClosed K B
    apply e.injective
    ext i
    rw [map_zero, Pi.zero_apply, ← trace_coordinate K _ (e x) i,
      ← e.apply_symm_apply (Pi.single i 1), ← map_mul, Algebra.trace_eq_of_algEquiv]
    exact hx _
  · intro h
    have : IsReduced B := by
      refine ⟨fun x hx ↦ h x fun y ↦ ?_⟩
      exact (Algebra.isNilpotent_trace_of_isNilpotent
        ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero
    refine ⟨?_, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    rw [Algebra.FormallyEtale.iff_of_equiv ((IsArtinianRing.equivPi B).restrictScalars K),
      Algebra.FormallyEtale.pi_iff]
    intro i
    letI : Field (B ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
    exact Algebra.FormallyEtale.of_isSeparable K (B ⧸ i.asIdeal)

private theorem etale_iff_discr {K B : Type} [Field K] [CommRing B] [Algebra K B]
    [Module.Finite K B] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K B) :
    Algebra.Etale K B ↔ discr K b ≠ 0 := by
  let L := AlgebraicClosure K
  have h : Algebra.Etale K B ↔ Algebra.Etale L (L ⊗[K] B) :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat L⟩
  rw [h, etale_iff_discr_closed (Algebra.TensorProduct.basis L b), ← discr_baseChange]
  exact (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective)

end OMA.S_mo_366618

open OMA.S_mo_366618

theorem OMA.solution : type_of% @OMA.S_mo_366618.main := by
  classical
  intro R S _ _ _ _ _ _ _ hgen
  let b := Module.Free.chooseBasis R S
  have bad (p : Ideal R) [p.IsPrime] :
      ¬ Algebra.Etale p.ResidueField (p.Fiber S) ↔ discr R b ∈ p := by
    rw [etale_iff_discr (Algebra.TensorProduct.basis p.ResidueField b),
      ← discr_baseChange, not_ne_iff, Ideal.algebraMap_residueField_eq_zero]
  have hd : discr R b ≠ 0 := by
    intro h
    exact (bad ⊥).mpr (Ideal.mem_bot.mpr h) hgen
  let J : Ideal R := Ideal.span {discr R b}
  refine ⟨J.minimalPrimes, J.finite_minimalPrimes_of_isNoetherianRing, ?_, ?_⟩
  · intro q hq
    have hn : q ≠ ⊥ := fun e ↦ hd (Ideal.span_singleton_eq_bot.mp
      (bot_unique (hq.le.trans_eq e)))
    exact ⟨hq.isPrime, le_antisymm
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq)
      (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hn))⟩
  · intro p hp
    rw [bad, ← Ideal.span_singleton_le_iff_mem]
    exact ⟨Ideal.exists_minimalPrimes_le, fun ⟨q, hq, hqp⟩ ↦ hq.le.trans hqp⟩
