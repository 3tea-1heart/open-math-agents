import OMAStatements.S_mo_487192_c2

open OMA.S_mo_487192_c2

namespace OMA.P_mo_487192_c2

/-- Applying an additive map entrywise preserves commutation with a zero-one matrix. -/
lemma comm_map {K P : Type*} [Field K] [CharZero K] [Fintype P] [DecidableEq P]
    (r : P → P → Prop) [DecidableRel r] (f : K →ₗ[ℚ] ℚ) (x : Matrix P P K)
    (h : (Matrix.of fun i j => if r i j then (1 : K) else 0) * x =
      x * (Matrix.of fun i j => if r i j then (1 : K) else 0)) :
    (Matrix.of fun i j => if r i j then (1 : ℚ) else 0) * x.map f =
      x.map f * (Matrix.of fun i j => if r i j then (1 : ℚ) else 0) := by
  ext i j
  have h1 := congrArg f (congrFun (congrFun h i) j)
  simpa [Matrix.mul_apply, map_sum, apply_ite f] using h1

lemma comm_cast {K P : Type*} [Field K] [CharZero K] [Fintype P] [DecidableEq P]
    (r : P → P → Prop) [DecidableRel r] (x : Matrix P P ℚ)
    (h : (Matrix.of fun i j => if r i j then (1 : ℚ) else 0) * x =
      x * (Matrix.of fun i j => if r i j then (1 : ℚ) else 0)) :
    (Matrix.of fun i j => if r i j then (1 : K) else 0) * x.map (algebraMap ℚ K) =
      x.map (algebraMap ℚ K) * (Matrix.of fun i j => if r i j then (1 : K) else 0) := by
  ext i j
  have h1 := congrArg (algebraMap ℚ K) (congrFun (congrFun h i) j)
  simpa [Matrix.mul_apply, map_sum, apply_ite (algebraMap ℚ K)] using h1

open scoped Classical in
lemma mem_iff {K P : Type*} [Field K] [PartialOrder P] [Fintype P] [DecidableEq P]
    (x : Matrix P P K) : x ∈ centraliserAlgebra K P ↔
      ((Matrix.of fun i j : P => if i ≤ j then (1 : K) else 0) * x =
        x * (Matrix.of fun i j : P => if i ≤ j then (1 : K) else 0)) ∧
      ((Matrix.of fun i j : P => if j ≤ i then (1 : K) else 0) * x =
        x * (Matrix.of fun i j : P => if j ≤ i then (1 : K) else 0)) := by
  have ht : (cartan K P).transpose = Matrix.of fun i j : P => if j ≤ i then (1 : K) else 0 := by
    ext i j; simp [cartan]
  simp only [centraliserAlgebra, Subalgebra.mem_centralizer_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, ht]
  rfl

lemma transpose_mem {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (x : Matrix P P ℚ) (hx : x ∈ centraliserAlgebra ℚ P) :
    x.transpose ∈ centraliserAlgebra ℚ P := by
  classical
  rw [mem_iff] at hx ⊢
  constructor
  · have := congrArg Matrix.transpose hx.2
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at this
    exact this.symm
  · have := congrArg Matrix.transpose hx.1
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at this
    exact this.symm

end OMA.P_mo_487192_c2

open OMA.P_mo_487192_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_487192_c2.main := by
  intro K _ _ P _ _ _
  classical
  have hart : IsArtinianRing (centraliserAlgebra K P) := IsArtinianRing.of_finite K _
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := centraliserAlgebra K P)
  have key : ∀ y : centraliserAlgebra K P,
      Matrix.trace ((x : Matrix P P K) * (y : Matrix P P K)) = 0 := by
    intro y
    have h1 : y * x ∈ Ring.jacobson (centraliserAlgebra K P) := Ideal.mul_mem_left _ _ hx
    have h2 : (y * x) ^ m = 0 := by
      have := Ideal.pow_mem_pow (Ideal.jacobson_bot (R := centraliserAlgebra K P) ▸ h1) m
      rw [hm] at this
      simpa using this
    have h3 : IsNilpotent ((y : Matrix P P K) * (x : Matrix P P K)) :=
      ⟨m, by simpa using congrArg Subtype.val h2⟩
    rw [Matrix.trace_mul_comm]
    exact (Matrix.isNilpotent_trace_of_isNilpotent h3).eq_zero
  have hxm := (mem_iff _).1 x.2
  have hz : ∀ (f : K →ₗ[ℚ] ℚ) (i j : P), f ((x : Matrix P P K) i j) = 0 := by
    intro f
    set X : Matrix P P ℚ := (x : Matrix P P K).map f with hX
    have hXm : X ∈ centraliserAlgebra ℚ P :=
      (mem_iff _).2 ⟨comm_map (fun i j => i ≤ j) f _ hxm.1, comm_map (fun i j => j ≤ i) f _ hxm.2⟩
    have hY := (mem_iff _).1 (transpose_mem X hXm)
    have hYm : (X.transpose).map (algebraMap ℚ K) ∈ centraliserAlgebra K P :=
      (mem_iff _).2 ⟨comm_cast (fun i j => i ≤ j) _ hY.1, comm_cast (fun i j => j ≤ i) _ hY.2⟩
    have h0 := congrArg f (key ⟨_, hYm⟩)
    have h1 : ∑ i, ∑ j, X i j * X i j = 0 := by
      rw [map_zero] at h0
      rw [← h0]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.map_apply, Matrix.transpose_apply, mul_comm ((x : Matrix P P K) i j),
        ← Algebra.smul_def, map_smul, smul_eq_mul]
      rfl
    intro i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X i j))).1 h1 i (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (X i j))).1 h2 j (Finset.mem_univ _)
    exact mul_self_eq_zero.1 h3
  have : (x : Matrix P P K) = 0 := by
    ext i j
    exact (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => hz f i j
  exact (Submodule.mem_bot _).2 (Subtype.ext this)
