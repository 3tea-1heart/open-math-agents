import OMAStatements.S_mo_453817
import Mathlib
open OMA.S_mo_453817

open scoped InnerProductSpace
open Filter Topology Submodule

namespace OMA.Aux453817

universe u

abbrev ι := ULift.{u} ℕ
noncomputable abbrev H := lp (fun _ : ι => ℂ) 2

noncomputable def b : HilbertBasis ι ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

instance sep : TopologicalSpace.SeparableSpace H := by
  have h := ((Set.countable_range b).isSeparable.span (R := ℂ)).closure
  rw [← topologicalClosure_coe, b.dense_span] at h
  exact TopologicalSpace.isSeparable_univ_iff.mp (by simpa using h)

def f (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem f_invol : Function.Involutive f := by
  intro n
  unfold f
  split_ifs <;> omega

theorem f_ne (n : ℕ) : f n ≠ n := by
  unfold f
  split_ifs <;> omega

def σ : ι ≃ ι :=
  (Equiv.ulift.trans (Function.Involutive.toPerm f f_invol)).trans Equiv.ulift.symm

theorem σ_ne (n : ι) : σ n ≠ n := fun h => f_ne _ (congrArg ULift.down h)

noncomputable def b' : HilbertBasis ι ℂ H :=
  HilbertBasis.mk (v := b ∘ σ) (b.orthonormal.comp σ σ.injective) (by
    rw [EquivLike.range_comp, b.dense_span])

noncomputable def a : B H := (b'.repr.trans b.repr.symm : H ≃ₗᵢ[ℂ] H)

theorem a_apply (n : ι) : a (b (σ n)) = b n := by
  change b.repr.symm (b'.repr _) = _
  rw [← show b' n = b (σ n) by simp [b', HilbertBasis.coe_mk], HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single]

noncomputable def R (n : ι) : H ≃ₗᵢ[ℂ] H := (ℂ ∙ b n)ᗮ.reflection

noncomputable def W (n : ι) : U H := Unitary.linearIsometryEquiv.symm (R n)

theorem R_sub (n : ι) (x : H) : R n x - x = -((2:ℂ) * ⟪b n, x⟫_ℂ) • b n := by
  rw [R, reflection_orthogonal_apply, reflection_singleton_apply,
    b.orthonormal.1 n]
  simp only [RCLike.ofReal_one, one_pow, div_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

theorem W_tendsto (x : H) : Tendsto (fun m : ℕ => (W ⟨m⟩ : H →L[ℂ] H) x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (b.orthonormal.inner_products_summable (x:=x)).tendsto_cofinite_zero
  have t : Tendsto (fun m : ℕ => (⟨m⟩ : ι)) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸ ULift.up_injective.tendsto_cofinite
  change Tendsto (fun m => ‖R ⟨m⟩ x - x‖) _ _
  simpa [Function.comp_def,R_sub,norm_smul,b.orthonormal.1,Real.sqrt_sq (norm_nonneg _)] using
    (((Real.continuous_sqrt.tendsto 0).comp (h.comp t)).const_mul 2)

theorem key (n : ι) : 2 ≤ ‖(project H (W n)).val a - a‖ := by
  let u : B H := W n
  have e : u (b (σ n)) = b (σ n) := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_right]
    exact b.orthonormal.2 (σ_ne n).symm
  have t : (star u) (b (σ n)) = b (σ n) := by
    rw [← e, show (star u) (u (b (σ n))) = b (σ n) from
      DFunLike.congr_fun (Unitary.coe_star_mul_self (W n)) _, e]
  have r : u (b n) = -b n := reflection_orthogonalComplement_singleton_eq_neg _
  have m := (u * a * star u - a).le_opNorm (b (σ n))
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, t,
    ContinuousLinearMap.mul_apply, a_apply, r, show -b n - b n = -(2:ℂ) • b n by module,
    norm_smul, b.orthonormal.1, b.orthonormal.1] at m
  simpa [project,conjugation,Unitary.conjStarAlgAut_apply,u] using m

end OMA.Aux453817

open OMA.Aux453817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453817.main) := by
  intro h
  letI : TopologicalSpace (U H) := strong H
  letI : TopologicalSpace (PU H) := quotientStrong H
  have hU : Tendsto (fun m : ℕ => W ⟨m⟩) atTop (𝓝 (1 : U H)) := by
    rw [nhds_induced, tendsto_comap_iff, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    exact W_tendsto
  have hq : Tendsto (fun m : ℕ => project H (W ⟨m⟩)) atTop (@nhds _ (quotientStrong H) (project H 1)) :=
    (continuous_coinduced_rng.tendsto 1).comp hU
  rw [← (h H).2.1] at hq
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff, Function.comp_def] at hq
  obtain ⟨N,p⟩ := Metric.tendsto_atTop.mp (hq a) 1 one_pos
  have := p N le_rfl
  rw [dist_eq_norm, show (project H 1).val a = a by simp [project,conjugation]] at this
  exact this.not_ge (one_le_two.trans (key _))
