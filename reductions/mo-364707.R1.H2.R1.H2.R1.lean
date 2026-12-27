import OMAReductions.R_mo_364707_R1_H2_R1
import Mathlib

-- Reduction mo-364707.R1.H2.R1.H2.R1 of step mo-364707.R1.H2.R1.H2
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/364707

/-!
Two tests for the mass product. For the upper bound the decompositions
need not stay in the given orthogonal subspaces, so use a Gram inequality
without any orthogonality assumption. For the lower bound allow a general
linear functional, not necessarily a product of two calibrations.
-/

namespace OMA.R_mo_364707_R1_H2_R1_H2_R1
open OMA.S_mo_364707 (simpleNorm mass IsPVectorOf)

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/97cc9afcbfb7d440821957b47defc206b498c2a5/proofs/mo-364707.R1.H2.R1.H1.lean#L221-L266 (via LTS Wiki)
-- Credit: @derek1403
private lemma ιMulti_congr {n m : ℕ} (h : n = m) (f : Fin n → V) (g : Fin m → V)
    (hfg : ∀ i : Fin n, f i = g (i.cast h)) :
    ExteriorAlgebra.ιMulti ℝ n f = ExteriorAlgebra.ιMulti ℝ m g := by
  subst h
  congr 1
  funext i
  exact hfg i

private lemma ιMulti_mul_ιMulti (p q : ℕ) (v : Fin p → V) (w : Fin q → V) :
    ExteriorAlgebra.ιMulti ℝ p v * ExteriorAlgebra.ιMulti ℝ q w =
      ExteriorAlgebra.ιMulti ℝ (p + q) (Fin.append v w) := by
  induction p with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_zero_apply, one_mul]
    exact (ιMulti_congr (Nat.zero_add q) (Fin.append v w) w (fun i => by
      simp [Fin.append, Fin.addCases])).symm
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail v)]
    have heq : (p + q) + 1 = (p + 1) + q := by omega
    have hstep : ExteriorAlgebra.ι ℝ (v 0) *
        ExteriorAlgebra.ιMulti ℝ (p + q) (Fin.append (Matrix.vecTail v) w) =
        ExteriorAlgebra.ιMulti ℝ ((p + q) + 1)
          (Fin.cons (v 0) (Fin.append (Matrix.vecTail v) w)) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      rfl
    rw [hstep]
    refine ιMulti_congr heq (Fin.cons (v 0) (Fin.append (Matrix.vecTail v) w)) (Fin.append v w) ?_
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.append, Fin.addCases]
      have hlt : (0 : ℕ) < p + 1 := Nat.succ_pos p
      simp [Fin.cast, hlt]
      rfl
    | succ j =>
      simp only [Fin.cons_succ]
      induction j using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left, Matrix.vecTail]
        have hlt : (j' : ℕ) + 1 < p + 1 := Nat.succ_lt_succ j'.isLt
        simp [Fin.append, Fin.addCases, Fin.cast, hlt]
        rfl
      | right j' =>
        simp only [Fin.append_right]
        have hge : ¬ ((p + j' : ℕ) + 1 < p + 1) := by omega
        simp [Fin.append, Fin.addCases, Fin.cast, hge]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/97cc9afcbfb7d440821957b47defc206b498c2a5/proofs/mo-364707.R1.H2.R1.H1.lean#L347-L348 (via LTS Wiki)
-- Credit: @derek1403
private lemma simpleNorm_nonneg {p : ℕ} (v : Fin p → V) : 0 ≤ simpleNorm v :=
  Real.sqrt_nonneg _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/97cc9afcbfb7d440821957b47defc206b498c2a5/proofs/mo-364707.R1.H2.R1.H1.lean#L630-L645 (via LTS Wiki)
-- Credit: @derek1403
private lemma mass_nonneg (p : ℕ) (ξ : ExteriorAlgebra ℝ V) : 0 ≤ mass p ξ := by
  unfold mass
  apply Real.sInf_nonneg
  rintro r ⟨m, c, v, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (simpleNorm_nonneg _)

private lemma mass_le_of_decomp {p m : ℕ} {ξ : ExteriorAlgebra ℝ V}
    (c : Fin m → ℝ) (v : Fin m → Fin p → V)
    (hξ : ξ = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k)) :
    mass p ξ ≤ ∑ k, |c k| * simpleNorm (v k) := by
  unfold mass
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨m', c', v', _, rfl⟩
    exact Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (simpleNorm_nonneg _)
  · exact ⟨m, c, v, hξ, rfl⟩

private lemma lower_inf_mul {A : Set ℝ} (hA : A.Nonempty) {b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ a ∈ A, c ≤ a * b) : c ≤ sInf A * b := by
  rcases hb.eq_or_lt with he | hp
  · obtain ⟨a,ha⟩ := hA
    simpa [← he] using h a ha
  · apply (div_le_iff₀ hp).mp
    exact le_csInf hA fun a ha => (div_le_iff₀ hp).mpr (h a ha)

private lemma costs {p : ℕ} {ξ : ExteriorAlgebra ℝ V} {S : Submodule ℝ V}
    (h : IsPVectorOf S p ξ) :
    ({r : ℝ | ∃ (m : ℕ) (c : Fin m → ℝ) (v : Fin m → Fin p → V),
      ξ = ∑ k, c k • ExteriorAlgebra.ιMulti ℝ p (v k) ∧
      r = ∑ k, |c k| * simpleNorm (v k)} : Set ℝ).Nonempty := by
  obtain ⟨m,c,v,_,e⟩ := h
  exact ⟨_,m,c,v,e,rfl⟩

private lemma wedge_sum {p q m n : ℕ}
    (c : Fin m → ℝ) (v : Fin m → Fin p → V)
    (d : Fin n → ℝ) (w : Fin n → Fin q → V)
    (e : Fin m × Fin n ≃ Fin (m * n)) :
    (∑ i, c i • ExteriorAlgebra.ιMulti ℝ p (v i)) *
    (∑ j, d j • ExteriorAlgebra.ιMulti ℝ q (w j)) =
      ∑ k, (c (e.symm k).1 * d (e.symm k).2) • ExteriorAlgebra.ιMulti ℝ (p + q)
        (Fin.append (v (e.symm k).1) (w (e.symm k).2)) := by
  rw [Finset.sum_mul_sum, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, smul_mul_smul_comm, ιMulti_mul_ιMulti]

private lemma upper {p q : ℕ} {ξ η : ExteriorAlgebra ℝ V} {S T : Submodule ℝ V}
    (hx : IsPVectorOf S p ξ) (hy : IsPVectorOf T q η)
    (h : ∀ (v : Fin p → V) (w : Fin q → V),
      simpleNorm (Fin.append v w) ≤ simpleNorm v * simpleNorm w) :
    mass (p + q) (ξ * η) ≤ mass p ξ * mass q η := by
  refine lower_inf_mul (costs hx) (mass_nonneg q η) ?_
  rintro a ⟨m,c,v,ex,rfl⟩
  rw [mul_comm (∑ i, |c i| * simpleNorm (v i))]
  refine lower_inf_mul (costs hy)
    (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (simpleNorm_nonneg _)) ?_
  rintro b ⟨n,d,w,ey,rfl⟩
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let C := fun k => c (e.symm k).1 * d (e.symm k).2
  let U := fun k => Fin.append (v (e.symm k).1) (w (e.symm k).2)
  refine (mass_le_of_decomp C U ?_).trans ?_
  · rw [ex, ey]
    exact wedge_sum c v d w e
  · rw [← e.sum_comp, Fintype.sum_prod_type, mul_comm (∑ j, |d j| * simpleNorm (w j)),
      Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [C, U, Equiv.symm_apply_apply, abs_mul]
    calc
      _ ≤ |c i| * |d j| * (simpleNorm (v i) * simpleNorm (w j)) :=
        mul_le_mul_of_nonneg_left (h (v i) (w j)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring

private lemma certificate {p : ℕ} {ξ : ExteriorAlgebra ℝ V}
    (L : ExteriorAlgebra ℝ V →ₗ[ℝ] ℝ)
    (hL : ∀ v : Fin p → V, |L (ExteriorAlgebra.ιMulti ℝ p v)| ≤ simpleNorm v)
    {S : Submodule ℝ V} (hξ : IsPVectorOf S p ξ) : L ξ ≤ mass p ξ := by
  apply le_csInf (costs hξ)
  rintro r ⟨m,c,v,rfl,rfl⟩
  rw [map_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _))

private lemma product_vector {p q : ℕ} {ξ η : ExteriorAlgebra ℝ V} {S T : Submodule ℝ V}
    (hx : IsPVectorOf S p ξ) (hy : IsPVectorOf T q η) :
    IsPVectorOf ⊤ (p + q) (ξ * η) := by
  obtain ⟨m,c,v,_,rfl⟩ := hx
  obtain ⟨n,d,w,_,rfl⟩ := hy
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  refine ⟨m*n, fun k => c (e.symm k).1 * d (e.symm k).2,
    fun k => Fin.append (v (e.symm k).1) (w (e.symm k).2), fun _ _ => Submodule.mem_top, ?_⟩
  exact wedge_sum c v d w e

end

/-- The Gram volume of a concatenated list is at most the product
of the two volumes. No orthogonality or independence is required. -/
def H1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (p q : ℕ) (v : Fin p → V) (w : Fin q → V),
    simpleNorm (Fin.append v w) ≤ simpleNorm v * simpleNorm w

/-- Find a linear lower certificate on the product using tests
on simple vectors only. The functional may mix bidegrees. -/
def H2 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S T : Submodule ℝ V), S ⟂ T →
    ∀ (p q : ℕ) (ξ η : ExteriorAlgebra ℝ V),
      IsPVectorOf S p ξ → IsPVectorOf T q η →
      (¬ ∃ (c : ℝ) (v : Fin p → V), (∀ i, v i ∈ S) ∧
          ξ = c • ExteriorAlgebra.ιMulti ℝ p v) →
      (¬ ∃ (d : ℝ) (w : Fin q → V), (∀ j, w j ∈ T) ∧
          η = d • ExteriorAlgebra.ιMulti ℝ q w) →
      ∃ L : ExteriorAlgebra ℝ V →ₗ[ℝ] ℝ,
        (∀ u : Fin (p + q) → V, |L (ExteriorAlgebra.ιMulti ℝ (p + q) u)| ≤ simpleNorm u) ∧
          mass p ξ * mass q η ≤ L (ξ * η)

theorem main : H1 → H2 → OMA.R_mo_364707_R1_H2_R1.H2 := by
  intro hf hc V _ _ _ S T hST p q ξ η hx hy ns nt
  obtain ⟨L,hL,h⟩ := hc V S T hST p q ξ η hx hy ns nt
  exact le_antisymm (upper hx hy (hf V p q))
    (h.trans (certificate L hL (product_vector hx hy)))

end OMA.R_mo_364707_R1_H2_R1_H2_R1
