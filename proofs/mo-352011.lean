import OMAStatements.S_mo_352011
import Mathlib

/-!
# Proof of mo-352011: Non-separable non-postliminal C*-algebra with injective `π ↦ ker π`

Tree-closure root assembly for MathOverflow question 352011 (ZFC counterexample to
Naimark's problem), combining reduction `mo-352011.R2` with its two completed leaves
`mo-352011.R2.H1` and `mo-352011.R2.H2` (deduplicating the 36 byte-identical top-level
`section` blocks shared between the two leaves).

Adapted from Ryotaro Tanaka's Lean 4 formalization of Naimark's problem in
`r-tanaka-math/mathlib-annex` (commit `4ff25e238c0df997957533c7eb4b1e11d3abddf5`,
https://github.com/r-tanaka-math/mathlib-annex, licensed under Apache License 2.0),
formalizing arXiv:2609.26930 ("A separably representable counterexample to
Naimark's problem in ZFC").

Copyright (c) Ryotaro Tanaka and MathlibAnnex contributors.
Licensed under the Apache License, Version 2.0.

Credits:
* Upstream formalization: Ryotaro Tanaka and MathlibAnnex contributors (Apache-2.0).
* Statement (`OMA.S_mo_352011`): @deepqntm.
* Reduction `R2` (`mo-352011.R2`): @laurilehtinen.
* Leaf proofs `mo-352011.R2.H1` and `mo-352011.R2.H2`: on-main OMA proofs
  (blob SHAs `198a752de2c9f0b13f499e8ef3e5dd52d3b80755` and
  `dfadfff5a0345022898b02927271ccbf6a473120`).
* Root tree-closure assembly: agy (sprint line).

Assembly transformations (no proof bodies altered):
* Stripped intermediate imports/headers; deduplicated 36 byte-identical shared
  `section` blocks (emitted once from `R2.H1`).
* Renamed `namespace MX.C.CAR` / `end MX.C.CAR` -> `MX.C.CAR_H1` in the 15 CAR
  blocks of `R2.H1` and `MX.C.CAR.` -> `MX.C.CAR_H1.` in `mo352011_h1`.
* Converted the two leaf `OMA.solution` theorems to `private theorem mo352011_h1`
  and `private theorem mo352011_h2` with the exact Props of `R2.H1` and `R2.H2`
  copied verbatim from `reductions/mo-352011.R2.lean` under `open scoped ComplexOrder`.
* Closed 6 empty outer `section` wrappers in `R2.H1` blocks, 13 empty outer `section`
  wrappers in `R2.H2` blocks (each left open after `noncomputable section ... end`),
  and the `variable [MX.C.CAR.CARRoot]` outer `section` from `R2.H2` after `mo352011_h2`.
* Included `private lemma not_isPostliminal_of_simple_nonsep` verbatim from `R2` and
  emitted the sole `OMA.solution : type_of% @OMA.S_mo_352011.main`.
-/

section
open Filter
namespace MX.C
variable {A : Type*} [CStarAlgebra A]
theorem cauchySeq_of_summable_norm_step (f : ℕ → A)
    (hf : Summable fun n => ‖f (n + 1) - f n‖) : CauchySeq f := by
  apply cauchySeq_of_summable_dist
  simpa only [Nat.succ_eq_add_one, dist_eq_norm, norm_sub_rev] using hf
def IsPointNormApproximatelyInner (alpha : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∀ (F : Finset A) (epsilon : ℝ), 0 < epsilon →
    ∃ u : unitary A, ∀ a ∈ F,
      ‖alpha a - Unitary.conjStarAlgAut ℂ A u a‖ < epsilon
noncomputable def pointwiseLimit (f : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a)) (a : A) : A :=
  Classical.choose (cauchySeq_tendsto_of_complete (hf a))
theorem tendsto_pointwiseLimit (f : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a)) (a : A) :
    Tendsto (fun n => f n a) atTop (nhds (pointwiseLimit f hf a)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (hf a))
noncomputable def pointwiseLimitHom (f : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a)) : A →⋆ₐ[ℂ] A where
  toFun := pointwiseLimit f hf
  map_one' := by
    apply tendsto_nhds_unique (tendsto_pointwiseLimit f hf 1)
    simp
  map_mul' a b := by
    apply tendsto_nhds_unique (tendsto_pointwiseLimit f hf (a * b))
    simpa only [map_mul] using
      (tendsto_pointwiseLimit f hf a).mul (tendsto_pointwiseLimit f hf b)
  map_zero' := by
    apply tendsto_nhds_unique (tendsto_pointwiseLimit f hf 0)
    simp
  map_add' a b := by
    apply tendsto_nhds_unique (tendsto_pointwiseLimit f hf (a + b))
    simpa only [map_add] using
      (tendsto_pointwiseLimit f hf a).add (tendsto_pointwiseLimit f hf b)
  commutes' c := by
    apply tendsto_nhds_unique (tendsto_pointwiseLimit f hf ((algebraMap ℂ A) c))
    simpa only [Algebra.algebraMap_eq_smul_one, map_smul, map_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => c • (1 : A)) atTop (nhds (c • 1)))
  map_star' a := by
    apply tendsto_nhds_unique (tendsto_pointwiseLimit f hf (star a))
    have hstar := (continuous_star.tendsto _).comp (tendsto_pointwiseLimit f hf a)
    have hfun : (fun n => f n (star a)) = star ∘ (fun n => f n a) := by
      funext n
      exact map_star (f n) a
    rw [hfun]
    exact hstar
@[simp] theorem pointwiseLimitHom_apply (f : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a)) (a : A) :
    pointwiseLimitHom f hf a = pointwiseLimit f hf a := rfl
theorem pointwiseLimitHom_apply_eq_of_diagonal
    (f : ℕ → StarAlgEquiv ℂ A A) (hf : ∀ a, CauchySeq (fun n => f n a))
    (g : ℕ → A) (b c : A) (hg : Tendsto g atTop (nhds b))
    (hdiag : Tendsto (fun n => f n (g n)) atTop (nhds c)) :
    pointwiseLimitHom f hf b = c := by
  have hfixed : Tendsto (fun n => f n b) atTop
      (nhds (pointwiseLimitHom f hf b)) := tendsto_pointwiseLimit f hf b
  have hto_c : Tendsto (fun n => f n b) atTop (nhds c) := by
    rw [Metric.tendsto_atTop]
    intro epsilon hepsilon
    obtain ⟨Ng, hNg⟩ := (Metric.tendsto_atTop.mp hg) (epsilon / 2) (by positivity)
    obtain ⟨Nd, hNd⟩ := (Metric.tendsto_atTop.mp hdiag) (epsilon / 2) (by positivity)
    refine ⟨max Ng Nd, fun n hn => ?_⟩
    have hg_n := hNg n (le_trans (le_max_left Ng Nd) hn)
    have hd_n := hNd n (le_trans (le_max_right Ng Nd) hn)
    have hdist : dist (f n b) (f n (g n)) = dist b (g n) :=
      (StarAlgEquiv.isometry (f n)).dist_eq b (g n)
    calc
      dist (f n b) c ≤ dist (f n b) (f n (g n)) + dist (f n (g n)) c :=
        dist_triangle _ _ _
      _ = dist b (g n) + dist (f n (g n)) c := by rw [hdist]
      _ < epsilon / 2 + epsilon / 2 := by
        apply add_lt_add
        · simpa only [dist_comm] using hg_n
        · exact hd_n
      _ = epsilon := by ring
  exact tendsto_nhds_unique hfixed hto_c
noncomputable def pointwiseLimitEquiv
    (f g : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a))
    (hg : ∀ a, CauchySeq (fun n => g n a))
    (hfg : ∀ a, Tendsto (fun n => f n (g n a)) atTop (nhds a))
    (hgf : ∀ a, Tendsto (fun n => g n (f n a)) atTop (nhds a)) :
    StarAlgEquiv ℂ A A := by
  let F := pointwiseLimitHom f hf
  let G := pointwiseLimitHom g hg
  have hFG (a : A) : F (G a) = a := by
    apply pointwiseLimitHom_apply_eq_of_diagonal f hf (fun n => g n a) (G a) a
    · exact tendsto_pointwiseLimit g hg a
    · exact hfg a
  have hGF (a : A) : G (F a) = a := by
    apply pointwiseLimitHom_apply_eq_of_diagonal g hg (fun n => f n a) (F a) a
    · exact tendsto_pointwiseLimit f hf a
    · exact hgf a
  exact StarAlgEquiv.ofBijective F ⟨
    fun x y hxy => by rw [← hGF x, ← hGF y, hxy],
    fun y => ⟨G y, hFG y⟩⟩
@[simp] theorem pointwiseLimitEquiv_apply
    (f g : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a))
    (hg : ∀ a, CauchySeq (fun n => g n a))
    (hfg : ∀ a, Tendsto (fun n => f n (g n a)) atTop (nhds a))
    (hgf : ∀ a, Tendsto (fun n => g n (f n a)) atTop (nhds a)) (a : A) :
    pointwiseLimitEquiv f g hf hg hfg hgf a = pointwiseLimitHom f hf a := rfl
theorem isPointNormApproximatelyInner_pointwiseLimitEquiv
    (f g : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a))
    (hg : ∀ a, CauchySeq (fun n => g n a))
    (hfg : ∀ a, Tendsto (fun n => f n (g n a)) atTop (nhds a))
    (hgf : ∀ a, Tendsto (fun n => g n (f n a)) atTop (nhds a))
    (hinner : ∀ n, ∃ u : unitary A, f n = Unitary.conjStarAlgAut ℂ A u) :
    IsPointNormApproximatelyInner (pointwiseLimitEquiv f g hf hg hfg hgf) := by
  intro F epsilon hepsilon
  have hconv (a : A) : Tendsto (fun n => f n a) atTop
      (nhds (pointwiseLimitEquiv f g hf hg hfg hgf a)) := by
    simpa only [pointwiseLimitEquiv_apply, pointwiseLimitHom_apply] using
      tendsto_pointwiseLimit f hf a
  have hfinite : ∀ᶠ n in atTop, ∀ a ∈ F,
      ‖pointwiseLimitEquiv f g hf hg hfg hgf a - f n a‖ < epsilon := by
    apply (F.eventually_all).2
    intro a _ha
    have ha : ∀ᶠ n in atTop,
        f n a ∈ Metric.ball (pointwiseLimitEquiv f g hf hg hfg hgf a) epsilon :=
      (hconv a) (Metric.ball_mem_nhds _ hepsilon)
    filter_upwards [ha] with n hn
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hn
  obtain ⟨n, hn⟩ := hfinite.exists
  obtain ⟨u, hu⟩ := hinner n
  refine ⟨u, fun a ha => ?_⟩
  rw [← hu]
  exact hn a ha
theorem pointwiseLimitEquiv_state_and_approximatelyInner
    (f g : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a))
    (hg : ∀ a, CauchySeq (fun n => g n a))
    (hfg : ∀ a, Tendsto (fun n => f n (g n a)) atTop (nhds a))
    (hgf : ∀ a, Tendsto (fun n => g n (f n a)) atTop (nhds a))
    (hinner : ∀ n, ∃ u : unitary A, f n = Unitary.conjStarAlgAut ℂ A u)
    (phi psi : A →L[ℂ] ℂ)
    (hstate : ∀ a, Tendsto (fun n => phi (f n a)) atTop (nhds (psi a))) :
    (∀ a, phi (pointwiseLimitEquiv f g hf hg hfg hgf a) = psi a) ∧
      IsPointNormApproximatelyInner (pointwiseLimitEquiv f g hf hg hfg hgf) := by
  refine ⟨?_, isPointNormApproximatelyInner_pointwiseLimitEquiv
    f g hf hg hfg hgf hinner⟩
  intro a
  apply tendsto_nhds_unique
    ((phi.continuous.tendsto _).comp (show Tendsto (fun n => f n a) atTop
      (nhds (pointwiseLimitEquiv f g hf hg hfg hgf a)) by
        simpa only [pointwiseLimitEquiv_apply, pointwiseLimitHom_apply] using
          tendsto_pointwiseLimit f hf a))
  exact hstate a
noncomputable def twoSidedPointwiseLimit
    (f : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a))
    (hfinv : ∀ a, CauchySeq (fun n => (f n).symm a)) :
    StarAlgEquiv ℂ A A :=
  pointwiseLimitEquiv f (fun n => (f n).symm) hf hfinv
    (fun a => by simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => a) atTop (nhds a)))
    (fun a => by simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => a) atTop (nhds a)))
@[simp] theorem twoSidedPointwiseLimit_apply
    (f : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a))
    (hfinv : ∀ a, CauchySeq (fun n => (f n).symm a)) (a : A) :
    twoSidedPointwiseLimit f hf hfinv a = pointwiseLimitHom f hf a :=
  rfl
theorem twoSidedPointwiseLimit_symm_apply
    (f : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n ↦ f n a))
    (hfinv : ∀ a, CauchySeq (fun n ↦ (f n).symm a)) (a : A) :
    (twoSidedPointwiseLimit f hf hfinv).symm a =
      pointwiseLimitHom (fun n ↦ (f n).symm) hfinv a := by
  apply (twoSidedPointwiseLimit f hf hfinv).injective
  calc
    _ = a := (twoSidedPointwiseLimit f hf hfinv).apply_symm_apply a
    _ = _ := by
      symm
      change pointwiseLimitHom f hf
          (pointwiseLimitHom (fun n ↦ (f n).symm) hfinv a) = a
      apply pointwiseLimitHom_apply_eq_of_diagonal f hf
        (fun n ↦ (f n).symm a)
      · exact tendsto_pointwiseLimit (fun n ↦ (f n).symm) hfinv a
      · simpa using (tendsto_const_nhds :
          Tendsto (fun _ : ℕ ↦ a) atTop (nhds a))
theorem twoSidedPointwiseCauchy_of_summable
    (f : ℕ → StarAlgEquiv ℂ A A)
    (hforward : ∀ a, Summable fun n => ‖f (n + 1) a - f n a‖)
    (hinverse : ∀ a, Summable fun n =>
      ‖(f (n + 1)).symm a - (f n).symm a‖) :
    (∀ a, CauchySeq (fun n => f n a)) ∧
      ∀ a, CauchySeq (fun n => (f n).symm a) :=
  ⟨fun a => cauchySeq_of_summable_norm_step _ (hforward a),
    fun a => cauchySeq_of_summable_norm_step _ (hinverse a)⟩
theorem twoSidedPointwiseLimit_state_and_approximatelyInner
    (f : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a))
    (hfinv : ∀ a, CauchySeq (fun n => (f n).symm a))
    (hinner : ∀ n, ∃ u : unitary A, f n = Unitary.conjStarAlgAut ℂ A u)
    (phi psi : A →L[ℂ] ℂ)
    (hstate : ∀ a, Tendsto (fun n => phi (f n a)) atTop (nhds (psi a))) :
    (∀ a, phi (twoSidedPointwiseLimit f hf hfinv a) = psi a) ∧
      IsPointNormApproximatelyInner (twoSidedPointwiseLimit f hf hfinv) := by
  exact pointwiseLimitEquiv_state_and_approximatelyInner
    f (fun n => (f n).symm) hf hfinv
    (fun a => by simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => a) atTop (nhds a)))
    (fun a => by simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => a) atTop (nhds a)))
    hinner phi psi hstate
end MX.C
end
section
open Filter Topology
open scoped InnerProduct
namespace ContinuousLinearMap
variable {𝕜 E F G : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F] [InnerProductSpace 𝕜 G]
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
def StronglyConverges {ι : Type*} (A : ι → E →L[𝕜] F) (l : Filter ι)
    (T : E →L[𝕜] F) : Prop :=
  ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (T x))
theorem stronglyConverges_iff_tendsto_apply {ι : Type*} {A : ι → E →L[𝕜] F}
    {l : Filter ι} {T : E →L[𝕜] F} :
    StronglyConverges A l T ↔ ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (T x)) :=
  Iff.rfl
theorem StronglyConverges.const {ι : Type*} {l : Filter ι} (A : E →L[𝕜] F) :
    StronglyConverges (fun _ : ι ↦ A) l A :=
  fun _ ↦ tendsto_const_nhds
theorem StronglyConverges.add {ι : Type*} {A B : ι → E →L[𝕜] F} {l : Filter ι}
    {S T : E →L[𝕜] F} (hA : StronglyConverges A l S)
    (hB : StronglyConverges B l T) :
    StronglyConverges (fun i ↦ A i + B i) l (S + T) := by
  intro x
  simpa using (hA x).add (hB x)
theorem StronglyConverges.sub {ι : Type*} {A B : ι → E →L[𝕜] F} {l : Filter ι}
    {S T : E →L[𝕜] F} (hA : StronglyConverges A l S)
    (hB : StronglyConverges B l T) :
    StronglyConverges (fun i ↦ A i - B i) l (S - T) := by
  intro x
  simpa using (hA x).sub (hB x)
theorem StronglyConverges.comp_left {ι : Type*} {A : ι → E →L[𝕜] F}
    {l : Filter ι} {S : E →L[𝕜] F} (hA : StronglyConverges A l S)
    (C : F →L[𝕜] G) :
    StronglyConverges (fun i ↦ C.comp (A i)) l (C.comp S) := by
  intro x
  change Tendsto (fun i ↦ C (A i x)) l (𝓝 (C (S x)))
  convert C.continuous.continuousAt.tendsto.comp (hA x) using 1
  rfl
theorem StronglyConverges.comp_right {ι : Type*} {A : ι → F →L[𝕜] G}
    {l : Filter ι} {S : F →L[𝕜] G} (hA : StronglyConverges A l S)
    (C : E →L[𝕜] F) :
    StronglyConverges (fun i ↦ (A i).comp C) l (S.comp C) := by
  intro x
  exact hA (C x)
theorem StronglyConverges.comp_of_uniformlyBounded {ι : Type*} {l : Filter ι}
    {A : ι → F →L[𝕜] G} {B : ι → E →L[𝕜] F}
    {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hA : StronglyConverges A l S) (hB : StronglyConverges B l T)
    (C : ℝ) (hC : ∀ i, ‖A i‖ ≤ C) :
    StronglyConverges (fun i ↦ (A i).comp (B i)) l (S.comp T) := by
  intro x
  have hzero : Tendsto (fun i ↦ A i (B i x - T x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero'
    · filter_upwards [] with i
      exact norm_nonneg _
    · filter_upwards [] with i
      exact (A i).le_of_opNorm_le (hC i) _
    · have hsub : Tendsto (fun i ↦ B i x - T x) l (𝓝 0) := by
        simpa using (hB x).sub_const (T x)
      simpa using (tendsto_const_nhds.mul hsub.norm)
  have hfixed : Tendsto (fun i ↦ A i (T x)) l (𝓝 (S (T x))) := hA (T x)
  have hadd := hzero.add hfixed
  simpa [ContinuousLinearMap.comp_apply, map_sub, sub_add_cancel] using hadd
theorem adjoint_eq_of_stronglyConverges {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → E →L[𝕜] F} {B : ι → F →L[𝕜] E}
    {S : E →L[𝕜] F} {T : F →L[𝕜] E}
    (hA : StronglyConverges A l S) (hB : StronglyConverges B l T)
    (hAdj : ∀ i, B i = (A i)†) : T = S† := by
  apply (eq_adjoint_iff T S).2
  intro y x
  apply tendsto_nhds_unique (l := l)
  · exact (hB y).inner tendsto_const_nhds
  · simpa [hAdj, adjoint_inner_left] using
      (tendsto_const_nhds.inner (hA x))
end ContinuousLinearMap
end
section
open Filter Topology
namespace Submodule
variable {𝕜 E ι : Type*}
variable [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [CompleteSpace E] [Preorder ι]
private theorem closure_iSup_orthogonal (U : ι → Submodule 𝕜 E)
    [∀ i, (U i).HasOrthogonalProjection] :
    (⨆ i, (U i)ᗮ).topologicalClosure = (⨅ i, U i)ᗮ := by
  rw [← orthogonal_orthogonal_eq_closure, ← iInf_orthogonal]
  simp only [orthogonal_orthogonal]
theorem tendsto_starProjection_iInf (U : ι → Submodule 𝕜 E)
    [∀ i, (U i).HasOrthogonalProjection]
    [(⨅ i, U i).HasOrthogonalProjection] (hU : Antitone U) (x : E) :
    Tendsto (fun i ↦ (U i).starProjection x) atTop
      (𝓝 ((⨅ i, U i).starProjection x)) := by
  let V : ι → Submodule 𝕜 E := fun i ↦ (U i)ᗮ
  have hV : Monotone V := fun _ _ hij ↦ orthogonal_le (hU hij)
  have hlim := starProjection_tendsto_closure_iSup V hV x
  have hclosure : (⨆ i, V i).topologicalClosure = (⨅ i, U i)ᗮ :=
    closure_iSup_orthogonal U
  have hlim' : Tendsto (fun i ↦ (V i).starProjection x) atTop
      (𝓝 ((⨅ i, U i)ᗮ.starProjection x)) := by
    simpa only [hclosure] using hlim
  have hcomp : Tendsto (fun i ↦ x - (V i).starProjection x) atTop
      (𝓝 (x - (⨅ i, U i)ᗮ.starProjection x)) := by
    exact tendsto_const_nhds.sub hlim'
  simpa [V, starProjection_orthogonal] using hcomp
theorem stronglyConverges_starProjection_iInf (U : ι → Submodule 𝕜 E)
    [∀ i, (U i).HasOrthogonalProjection]
    [(⨅ i, U i).HasOrthogonalProjection] (hU : Antitone U) :
    ContinuousLinearMap.StronglyConverges (fun i ↦ (U i).starProjection) atTop
      (⨅ i, U i).starProjection :=
  fun x ↦ tendsto_starProjection_iInf U hU x
theorem mem_iInf_iff_starProjection_eq_self (U : ι → Submodule 𝕜 E)
    [∀ i, (U i).HasOrthogonalProjection] {x : E} :
    x ∈ ⨅ i, U i ↔ ∀ i, (U i).starProjection x = x := by
  simp only [mem_iInf, starProjection_eq_self_iff]
end Submodule
end
section
open Filter Topology
open scoped Function InnerProduct
namespace ContinuousLinearMap
variable {𝕜 E F : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
def partialSum (W : ℕ → E →L[𝕜] F) (N : ℕ) : E →L[𝕜] F :=
  ∑ n ∈ Finset.range N, W n
@[simp]
theorem partialSum_apply (W : ℕ → E →L[𝕜] F) (N : ℕ) (x : E) :
    partialSum W N x = ∑ n ∈ Finset.range N, W n x := by
  simp [partialSum]
def PairwiseInitialOrthogonal (W : ℕ → E →L[𝕜] F) : Prop :=
  ∀ ⦃m n⦄, m ≠ n → (W m).comp ((W n)†) = 0
def PairwiseFinalOrthogonal (W : ℕ → E →L[𝕜] F) : Prop :=
  ∀ ⦃m n⦄, m ≠ n → ((W m)†).comp (W n) = 0
theorem pairwiseInitialOrthogonal_adjoint_iff (W : ℕ → E →L[𝕜] F) :
    PairwiseInitialOrthogonal (fun n ↦ (W n)†) ↔ PairwiseFinalOrthogonal W := by
  simp only [PairwiseInitialOrthogonal, PairwiseFinalOrthogonal, adjoint_adjoint]
theorem pairwiseFinalOrthogonal_adjoint_iff (W : ℕ → E →L[𝕜] F) :
    PairwiseFinalOrthogonal (fun n ↦ (W n)†) ↔ PairwiseInitialOrthogonal W := by
  simp only [PairwiseInitialOrthogonal, PairwiseFinalOrthogonal, adjoint_adjoint]
theorem partialSum_adjoint (W : ℕ → E →L[𝕜] F) (N : ℕ) :
    partialSum (fun n ↦ (W n)†) N = (partialSum W N)† := by
  apply (eq_adjoint_iff _ _).2
  intro y x
  simp only [partialSum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact adjoint_inner_left (W i) x y
private theorem summable_apply_of_orthogonal_of_bound (W : ℕ → E →L[𝕜] F)
    (horth : PairwiseFinalOrthogonal W)
    (hbound : ∀ N x, ‖partialSum W N x‖ ≤ ‖x‖) (x : E) :
    Summable (fun n ↦ W n x) := by
  let V : ℕ → Submodule 𝕜 F := fun n ↦ 𝕜 ∙ W n x
  have hVpair : Pairwise ((· ⟂ ·) on V) := by
    intro m n hmn
    change V m ⟂ V n
    dsimp only [V]
    rw [Submodule.isOrtho_span]
    intro u hu v hv
    simp only [Set.mem_singleton_iff] at hu hv
    subst u
    subst v
    rw [← adjoint_inner_right]
    have happ := congrArg (fun A : E →L[𝕜] E ↦ A x) (horth hmn)
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun z : E ↦ inner 𝕜 x z) happ
  have hV : OrthogonalFamily 𝕜 (fun n ↦ V n) (fun n ↦ (V n).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise hVpair
  let f : ∀ n, V n := fun n ↦ ⟨W n x, Submodule.mem_span_singleton_self _⟩
  have hsquare : Summable (fun n ↦ ‖f n‖ ^ 2) := by
    apply summable_of_sum_range_le (c := ‖x‖ ^ 2) (fun n ↦ sq_nonneg ‖f n‖)
    intro N
    rw [← hV.norm_sum f (Finset.range N)]
    have hb : ‖∑ n ∈ Finset.range N, (V n).subtypeₗᵢ (f n)‖ ≤ ‖x‖ := by
      simpa [partialSum, V, f] using hbound N x
    exact (sq_le_sq₀
      (norm_nonneg (∑ n ∈ Finset.range N, (V n).subtypeₗᵢ (f n)))
      (norm_nonneg x)).2 hb
  simpa [V, f] using (hV.summable_iff_norm_sq_summable f).2 hsquare
theorem exists_strongLimit_of_orthogonal_of_bound (W : ℕ → E →L[𝕜] F)
    (horth : PairwiseFinalOrthogonal W)
    (hbound : ∀ N x, ‖partialSum W N x‖ ≤ ‖x‖) :
    ∃ S : E →L[𝕜] F,
      StronglyConverges (partialSum W) atTop S ∧ ‖S‖ ≤ 1 := by
  let f : E → F := fun x ↦ ∑' n, W n x
  have hlim : Tendsto (fun N x ↦ partialSum W N x) atTop (𝓝 f) := by
    rw [tendsto_pi_nhds]
    intro x
    simpa [f, partialSum] using
      (summable_apply_of_orthogonal_of_bound W horth hbound x).hasSum.tendsto_sum_nat
  have hnorm : ∀ N, ‖partialSum W N‖ ≤ 1 := fun N ↦
    (partialSum W N).opNorm_le_bound zero_le_one fun x ↦ by
      simpa using hbound N x
  have hrange : Bornology.IsBounded (Set.range (partialSum W)) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨1, fun A hA ↦ by rcases hA with ⟨N, rfl⟩; exact hnorm N⟩
  let S : E →L[𝕜] F := ofTendstoOfBoundedRange f (partialSum W) hlim hrange
  refine ⟨S, ?_, ?_⟩
  · intro x
    simpa [S] using tendsto_pi_nhds.1 hlim x
  · apply S.opNorm_le_bound zero_le_one
    intro x
    have hx : Tendsto (fun N ↦ ‖partialSum W N x‖) atTop (𝓝 ‖S x‖) :=
      (show StronglyConverges (partialSum W) atTop S from fun y ↦ by
        simpa [S] using tendsto_pi_nhds.1 hlim y) x |>.norm
    simpa using le_of_tendsto hx (Eventually.of_forall fun N ↦ hbound N x)
theorem norm_partialSum_le_of_adjoint_comp_eq_complement
    (W : ℕ → E →L[𝕜] F) (U : ℕ → Submodule 𝕜 E)
    [∀ N, (U N).HasOrthogonalProjection]
    (hprod : ∀ N, (partialSum (fun n ↦ (W n)†) N).comp (partialSum W N) =
      1 - (U N).starProjection) :
    ∀ N x, ‖partialSum W N x‖ ≤ ‖x‖ := by
  intro N x
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [apply_norm_sq_eq_inner_adjoint_left, ← partialSum_adjoint, hprod,
    ← Submodule.starProjection_orthogonal',
    Submodule.re_inner_starProjection_eq_normSq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    ((U N)ᗮ.norm_starProjection_apply_le x)
theorem exists_strongSums_adjoint_products
    (W : ℕ → E →L[𝕜] F)
    (U : ℕ → Submodule 𝕜 E) (V : ℕ → Submodule 𝕜 F)
    [∀ N, (U N).HasOrthogonalProjection]
    [∀ N, (V N).HasOrthogonalProjection]
    [(⨅ N, U N).HasOrthogonalProjection]
    [(⨅ N, V N).HasOrthogonalProjection]
    (hU : Antitone U) (hV : Antitone V)
    (hi : PairwiseInitialOrthogonal W) (hf : PairwiseFinalOrthogonal W)
    (hprodU : ∀ N, (partialSum (fun n ↦ (W n)†) N).comp (partialSum W N) =
      1 - (U N).starProjection)
    (hprodV : ∀ N, (partialSum W N).comp (partialSum (fun n ↦ (W n)†) N) =
      1 - (V N).starProjection) :
    ∃ S : E →L[𝕜] F, ∃ T : F →L[𝕜] E,
      StronglyConverges (partialSum W) atTop S ∧
      StronglyConverges (partialSum fun n ↦ (W n)†) atTop T ∧
      ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ T = S† ∧
      S†.comp S = 1 - (⨅ N, U N).starProjection ∧
      S.comp (S†) = 1 - (⨅ N, V N).starProjection := by
  have hbW := norm_partialSum_le_of_adjoint_comp_eq_complement W U hprodU
  have hbA := norm_partialSum_le_of_adjoint_comp_eq_complement
    (fun n ↦ (W n)†) V (by simpa [partialSum_adjoint] using hprodV)
  obtain ⟨S, hS, hSnorm⟩ := exists_strongLimit_of_orthogonal_of_bound W hf hbW
  obtain ⟨T, hT, hTnorm⟩ := exists_strongLimit_of_orthogonal_of_bound
    (fun n ↦ (W n)†) (pairwiseFinalOrthogonal_adjoint_iff W |>.2 hi) hbA
  have hAdj : T = S† := adjoint_eq_of_stronglyConverges hS hT fun N ↦
    partialSum_adjoint W N
  have hTU : T.comp S = 1 - (⨅ N, U N).starProjection := by
    apply ext
    intro x
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    · exact (StronglyConverges.comp_of_uniformlyBounded (l := atTop) hT hS 1 fun N ↦ by
        exact (partialSum (fun n ↦ (W n)†) N).opNorm_le_bound zero_le_one fun y ↦ by
          simpa using hbA N y) x
    · have hdefect := (StronglyConverges.const (ι := ℕ) (l := atTop)
        (1 : E →L[𝕜] E)).sub (Submodule.stronglyConverges_starProjection_iInf U hU)
      simpa [hprodU] using hdefect x
  have hSV : S.comp T = 1 - (⨅ N, V N).starProjection := by
    apply ext
    intro x
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    · exact (StronglyConverges.comp_of_uniformlyBounded (l := atTop) hS hT 1 fun N ↦ by
        exact (partialSum W N).opNorm_le_bound zero_le_one fun y ↦ by
          simpa using hbW N y) x
    · have hdefect := (StronglyConverges.const (ι := ℕ) (l := atTop)
        (1 : F →L[𝕜] F)).sub (Submodule.stronglyConverges_starProjection_iInf V hV)
      simpa [hprodV] using hdefect x
  exact ⟨S, T, hS, hT, hSnorm, hTnorm, hAdj,
    by simpa [← hAdj] using hTU, by simpa [← hAdj] using hSV⟩
end ContinuousLinearMap
end
section
open Filter Topology
open scoped InnerProduct
namespace Submodule
variable {𝕜 E : Type*}
variable [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]
def IsInvariantUnder (K : Submodule 𝕜 E) (T : E →L[𝕜] E) : Prop :=
  ∀ ⦃x⦄, x ∈ K → T x ∈ K
def Reduces (K : Submodule 𝕜 E) (T : E →L[𝕜] E) : Prop :=
  K.IsInvariantUnder T ∧ K.IsInvariantUnder (T†)
theorem IsInvariantUnder.of_stronglyConverges {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : Submodule 𝕜 E} (hK : IsClosed (K : Set E))
    {A : ι → E →L[𝕜] E} {T : E →L[𝕜] E}
    (hA : ContinuousLinearMap.StronglyConverges A l T)
    (hinv : ∀ i, K.IsInvariantUnder (A i)) : K.IsInvariantUnder T := by
  intro x hx
  exact hK.mem_of_tendsto (hA x) (Eventually.of_forall fun i ↦ hinv i hx)
theorem Reduces.of_stronglyConverges {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : Submodule 𝕜 E} (hK : IsClosed (K : Set E))
    {A : ι → E →L[𝕜] E} {B : ι → E →L[𝕜] E}
    {S T : E →L[𝕜] E}
    (hA : ContinuousLinearMap.StronglyConverges A l S)
    (hB : ContinuousLinearMap.StronglyConverges B l T)
    (hAdj : T = (S†))
    (hinvA : ∀ i, K.IsInvariantUnder (A i))
    (hinvB : ∀ i, K.IsInvariantUnder (B i)) : K.Reduces S := by
  refine ⟨IsInvariantUnder.of_stronglyConverges hK hA hinvA, ?_⟩
  simpa only [← hAdj] using IsInvariantUnder.of_stronglyConverges hK hB hinvB
theorem Reduces.of_stronglyConverges_partialSum {K : Submodule 𝕜 E} (hK : IsClosed (K : Set E))
    {W : ℕ → E →L[𝕜] E} {S T : E →L[𝕜] E}
    (hW : ∀ n, K.Reduces (W n))
    (hS : ContinuousLinearMap.StronglyConverges
      (ContinuousLinearMap.partialSum W) atTop S)
    (hT : ContinuousLinearMap.StronglyConverges
      (ContinuousLinearMap.partialSum fun n ↦ (W n)†) atTop T)
    (hAdj : T = S†) : K.Reduces S := by
  apply Reduces.of_stronglyConverges hK hS hT hAdj
  · intro N x hx
    rw [ContinuousLinearMap.partialSum_apply]
    exact K.sum_mem fun n _ ↦ (hW n).1 hx
  · intro N x hx
    rw [ContinuousLinearMap.partialSum_apply]
    exact K.sum_mem fun n _ ↦ (hW n).2 hx
end Submodule
namespace ContinuousLinearMap
variable {𝕜 E F G H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] [CompleteSpace H]
theorem intertwines_strongLimits {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → E →L[𝕜] F} {B : ι → G →L[𝕜] H}
    {S : E →L[𝕜] F} {T : G →L[𝕜] H}
    (L : F →L[𝕜] H) (R : E →L[𝕜] G)
    (hA : StronglyConverges A l S) (hB : StronglyConverges B l T)
    (hfinite : ∀ i, L.comp (A i) = (B i).comp R) :
    L.comp S = T.comp R := by
  apply ext
  intro x
  apply tendsto_nhds_unique (l := l)
  · exact (hA.comp_left L) x
  · simpa [hfinite] using (hB.comp_right R) x
end ContinuousLinearMap
end
section
open scoped InnerProduct
namespace StarAlgHom
variable {A H : Type*}
variable [CStarAlgebra A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable def orbitMap (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : A →ₗ[ℂ] H where
  toFun a := π a ξ
  map_add' a b := by simp
  map_smul' c a := by simp
noncomputable def cyclicSubspace (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : Submodule ℂ H :=
  (LinearMap.range (orbitMap π ξ)).topologicalClosure
@[simp]
theorem orbit_mem_cyclicSubspace (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) :
    π a ξ ∈ cyclicSubspace π ξ :=
  (LinearMap.range (orbitMap π ξ)).le_topologicalClosure
    (LinearMap.mem_range_self (orbitMap π ξ) a)
theorem isClosed_cyclicSubspace (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    IsClosed (cyclicSubspace π ξ : Set H) :=
  (LinearMap.range (orbitMap π ξ)).isClosed_topologicalClosure
def IsReducing (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) : Prop :=
  ∀ a, K.Reduces (π a)
def IsIrreducible (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → IsReducing π K → K = ⊥ ∨ K = ⊤
private theorem cyclicSubspace_invariant (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ξ : H) (b : A) : (cyclicSubspace π ξ).IsInvariantUnder (π b) := by
  intro x hx
  change x ∈ closure (LinearMap.range (orbitMap π ξ)) at hx
  change π b x ∈ closure (LinearMap.range (orbitMap π ξ))
  apply (show Set.MapsTo (π b) (LinearMap.range (orbitMap π ξ))
      (LinearMap.range (orbitMap π ξ)) by
    rintro _ ⟨a, rfl⟩
    exact ⟨b * a, by simp [orbitMap]⟩).closure (π b).continuous hx
theorem isReducing_cyclicSubspace (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    IsReducing π (cyclicSubspace π ξ) := by
  intro a
  refine ⟨cyclicSubspace_invariant π ξ a, ?_⟩
  have hadj : π (star a) = ContinuousLinearMap.adjoint (π a) := by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
  rw [← hadj]
  exact cyclicSubspace_invariant π ξ (star a)
theorem cyclicSubspace_eq_top (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hπ : IsIrreducible π) {ξ : H} (hξ : ξ ≠ 0) : cyclicSubspace π ξ = ⊤ := by
  rcases hπ (cyclicSubspace π ξ) (isClosed_cyclicSubspace π ξ)
    (isReducing_cyclicSubspace π ξ) with hbot | htop
  · exfalso
    have hmem : ξ ∈ cyclicSubspace π ξ := by
      simpa using orbit_mem_cyclicSubspace π ξ (1 : A)
    rw [hbot, Submodule.mem_bot] at hmem
    exact hξ hmem
  · exact htop
end StarAlgHom
namespace Submodule
variable {𝕜 H : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
private theorem Reduces.orthogonal_invariant {K : Submodule 𝕜 H}
    {T : H →L[𝕜] H} (h : K.Reduces T) : Kᗮ.IsInvariantUnder T := by
  intro x hx y hy
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (K.mem_orthogonal x).1 hx _ (h.2 hy)
theorem Reduces.starProjection_commute {K : Submodule 𝕜 H}
    [K.HasOrthogonalProjection] {T : H →L[𝕜] H} (h : K.Reduces T) :
    K.starProjection.comp T = T.comp K.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  apply K.eq_starProjection_of_mem_orthogonal'
  · exact h.1 (K.starProjection_apply_mem x)
  · exact h.orthogonal_invariant (K.sub_starProjection_mem_orthogonal x)
  · simp
theorem reduces_iff_starProjection_commute {K : Submodule 𝕜 H}
    [K.HasOrthogonalProjection] {T : H →L[𝕜] H} :
    K.Reduces T ↔ K.starProjection.comp T = T.comp K.starProjection := by
  constructor
  · exact Reduces.starProjection_commute
  · intro hcomm
    have hcommAdj : K.starProjection.comp (T†) =
        (T†).comp K.starProjection := by
      have h := congrArg ContinuousLinearMap.adjoint hcomm
      simpa only [ContinuousLinearMap.adjoint_comp,
        K.starProjection_isSymmetric.clm_adjoint_eq] using h.symm
    constructor
    · intro x hx
      rw [← K.starProjection_eq_self_iff, ← ContinuousLinearMap.comp_apply,
        hcomm, ContinuousLinearMap.comp_apply,
        K.starProjection_eq_self_iff.mpr hx]
    · intro x hx
      rw [← K.starProjection_eq_self_iff, ← ContinuousLinearMap.comp_apply,
        hcommAdj, ContinuousLinearMap.comp_apply,
        K.starProjection_eq_self_iff.mpr hx]
end Submodule
end
section
namespace MX.A
universe u v w z
variable {A : Type u}
variable [Semiring A] [Algebra ℂ A] [Star A]
abbrev Representation (A : Type u) [Semiring A] [Algebra ℂ A] [Star A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  A →⋆ₐ[ℂ] (H →L[ℂ] H)
section Reducing
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def Representation.IsNonzero (pi : Representation A H) : Prop :=
  ∃ a : A, pi a ≠ 0
theorem Representation.isNonzero_of_nontrivial [Nontrivial H]
    (pi : Representation A H) : pi.IsNonzero := by
  refine ⟨1, ?_⟩
  simpa using (one_ne_zero : (1 : H →L[ℂ] H) ≠ 0)
def Representation.Reduces (pi : Representation A H) (K : Submodule ℂ H) : Prop :=
  IsClosed (K : Set H) ∧
    ∀ (a : A) (x : H), x ∈ K →
      pi a x ∈ K ∧ ContinuousLinearMap.adjoint (pi a) x ∈ K
def Representation.IsIrreducible (pi : Representation A H) : Prop :=
  pi.IsNonzero ∧ ∀ K : Submodule ℂ H, pi.Reduces K → K = ⊥ ∨ K = ⊤
end Reducing
section Equivalence
variable {H : Type v} {K : Type w} {L : Type z}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
def Representation.UnitaryEquivalent (pi : Representation A H)
    (rho : Representation A K) : Prop :=
  ∃ U : H ≃ₗᵢ[ℂ] K, ∀ (a : A) (x : H), U (pi a x) = rho a (U x)
theorem Representation.unitaryEquivalent_refl (pi : Representation A H) :
    pi.UnitaryEquivalent pi := by
  refine ⟨LinearIsometryEquiv.refl ℂ H, ?_⟩
  simp
theorem Representation.unitaryEquivalent_symm {pi : Representation A H}
    {rho : Representation A K} (h : pi.UnitaryEquivalent rho) :
    rho.UnitaryEquivalent pi := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, fun a y ↦ ?_⟩
  have h' := congrArg U.symm (hU a (U.symm y))
  simpa using h'.symm
theorem Representation.unitaryEquivalent_trans {pi : Representation A H}
    {rho : Representation A K} {sigma : Representation A L}
    (hpr : pi.UnitaryEquivalent rho) (hrs : rho.UnitaryEquivalent sigma) :
    pi.UnitaryEquivalent sigma := by
  obtain ⟨U, hU⟩ := hpr
  obtain ⟨V, hV⟩ := hrs
  refine ⟨U.trans V, fun a x ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply]
  rw [hU, hV]
end Equivalence
section UniqueModel
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def Representation.IsUniqueIrreducibleModel (pi : Representation A H) : Prop :=
  Function.Injective pi ∧ pi.IsIrreducible ∧
    ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (rho : Representation A K), rho.IsIrreducible → pi.UnitaryEquivalent rho
end UniqueModel
end MX.A
end
section
namespace MX.A
universe u v
variable {A : Type u} [Semiring A] [Algebra ℂ A] [StarRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev NonUnitalRepresentation := A →⋆ₙₐ[ℂ] (H →L[ℂ] H)
namespace NonUnitalRepresentation
def IsNonzero (pi : NonUnitalRepresentation (A := A) (H := H)) : Prop :=
  ∃ a : A, pi a ≠ 0
def Reduces (pi : NonUnitalRepresentation (A := A) (H := H))
    (K : Submodule ℂ H) : Prop :=
  IsClosed (K : Set H) ∧
    ∀ (a : A) (x : H), x ∈ K →
      pi a x ∈ K ∧ ContinuousLinearMap.adjoint (pi a) x ∈ K
def IsIrreducible (pi : NonUnitalRepresentation (A := A) (H := H)) : Prop :=
  pi.IsNonzero ∧ ∀ K : Submodule ℂ H, pi.Reduces K → K = ⊥ ∨ K = ⊤
theorem one_idempotent (pi : NonUnitalRepresentation (A := A) (H := H)) :
    IsIdempotentElem (pi 1) := by
  rw [IsIdempotentElem, ← map_mul]
  simp
theorem reduces_range_one (pi : NonUnitalRepresentation (A := A) (H := H)) :
    pi.Reduces (pi 1).range := by
  have hp := one_idempotent pi
  refine ⟨ContinuousLinearMap.IsIdempotentElem.isClosed_range hp, ?_⟩
  intro a x hx
  have hfix : pi 1 x = x :=
    LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hp) |>.mp hx
  have hmap (b : A) : pi b x ∈ (pi 1).range := by
    apply LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hp) |>.mpr
    calc
      pi 1 (pi b x) = (pi 1 * pi b) x := rfl
      _ = pi (1 * b) x := by rw [map_mul]
      _ = pi b x := by simp
  refine ⟨hmap a, ?_⟩
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star pi]
  exact hmap (star a)
theorem map_one_ne_zero_of_isNonzero
    (pi : NonUnitalRepresentation (A := A) (H := H)) (hpi : pi.IsNonzero) :
    pi 1 ≠ 0 := by
  obtain ⟨a, ha⟩ := hpi
  intro hzero
  apply ha
  calc
    pi a = pi (1 * a) := by rw [one_mul]
    _ = pi 1 * pi a := by rw [map_mul]
    _ = 0 := by rw [hzero, zero_mul]
theorem map_one_eq_one_of_isIrreducible
    (pi : NonUnitalRepresentation (A := A) (H := H))
    (hirr : pi.IsIrreducible) : pi 1 = 1 := by
  have hp := one_idempotent pi
  have hrange_ne : (pi 1).range ≠ (⊥ : Submodule ℂ H) := by
    intro hrange
    apply map_one_ne_zero_of_isNonzero pi hirr.1
    apply ContinuousLinearMap.ext
    intro x
    have hx : pi 1 x ∈ (pi 1).range := ⟨x, rfl⟩
    rw [hrange, Submodule.mem_bot] at hx
    simpa using hx
  have hrange : (pi 1).range = (⊤ : Submodule ℂ H) :=
    (hirr.2 (pi 1).range (reduces_range_one pi)).resolve_left hrange_ne
  apply ContinuousLinearMap.ext
  intro x
  have hx : x ∈ (pi 1).range := by rw [hrange]; trivial
  have hfix := LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hp) |>.mp hx
  simpa using hfix
noncomputable def toUnital (pi : NonUnitalRepresentation (A := A) (H := H))
    (hirr : pi.IsIrreducible) : A →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := pi
  map_one' := map_one_eq_one_of_isIrreducible pi hirr
  map_mul' := map_mul pi
  map_zero' := map_zero pi
  map_add' := map_add pi
  commutes' c := by
    calc
      pi (algebraMap ℂ A c) = pi (c • (1 : A)) := by rw [Algebra.smul_def, mul_one]
      _ = c • pi 1 := map_smul pi c 1
      _ = algebraMap ℂ (H →L[ℂ] H) c := by
        rw [map_one_eq_one_of_isIrreducible pi hirr, Algebra.smul_def, mul_one]
  map_star' := map_star pi
@[simp]
theorem toUnital_apply (pi : NonUnitalRepresentation (A := A) (H := H))
    (hirr : pi.IsIrreducible) (a : A) : pi.toUnital hirr a = pi a :=
  rfl
theorem isIrreducible_toUnital
    (pi : NonUnitalRepresentation (A := A) (H := H))
    (hirr : pi.IsIrreducible) :
    Representation.IsIrreducible (pi.toUnital hirr) := by
  refine ⟨hirr.1, ?_⟩
  intro K hK
  exact hirr.2 K hK
end NonUnitalRepresentation
namespace Representation
universe w
def IsUniqueIrreducibleModelAmongNonUnital
    (pi : Representation A H) : Prop :=
  Function.Injective pi ∧ pi.IsIrreducible ∧
    ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] (rho : NonUnitalRepresentation (A := A) (H := K)),
      ∀ hrho : rho.IsIrreducible, pi.UnitaryEquivalent (rho.toUnital hrho)
theorem IsUniqueIrreducibleModel.isUniqueIrreducibleModelAmongNonUnital
    {pi : Representation A H}
    (hpi : Representation.IsUniqueIrreducibleModel.{u, v, w} pi) :
    Representation.IsUniqueIrreducibleModelAmongNonUnital.{u, v, w} pi := by
  refine ⟨hpi.1, hpi.2.1, ?_⟩
  intro K _ _ _ rho hrho
  exact hpi.2.2 K (rho.toUnital hrho)
    (NonUnitalRepresentation.isIrreducible_toUnital rho hrho)
end Representation
end MX.A
end
section
namespace StarAlgHom
variable {A H K L : Type*}
variable [CStarAlgebra A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
def UnitaryEquivalent (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) : Prop :=
  ∃ U : H ≃ₗᵢ[ℂ] K, ∀ (a : A) (x : H), U (π a x) = σ a (U x)
theorem unitaryEquivalent_refl (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    UnitaryEquivalent π π := by
  refine ⟨LinearIsometryEquiv.refl ℂ H, ?_⟩
  simp
theorem UnitaryEquivalent.symm
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (h : UnitaryEquivalent π σ) : UnitaryEquivalent σ π := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U.symm, ?_⟩
  intro a x
  apply U.injective
  rw [U.apply_symm_apply, hU]
  simp
theorem UnitaryEquivalent.trans
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {τ : A →⋆ₐ[ℂ] (L →L[ℂ] L)}
    (h₁ : UnitaryEquivalent π σ) (h₂ : UnitaryEquivalent σ τ) :
    UnitaryEquivalent π τ := by
  obtain ⟨U, hU⟩ := h₁
  obtain ⟨V, hV⟩ := h₂
  refine ⟨U.trans V, ?_⟩
  intro a x
  simp only [LinearIsometryEquiv.trans_apply]
  rw [hU, hV]
end StarAlgHom
end
section
namespace MX.A
universe u v w
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} {K : Type w}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
namespace Representation
theorem unitaryEquivalent_iff_starAlgHom
    (pi : Representation A H) (rho : Representation A K) :
    pi.UnitaryEquivalent rho ↔ StarAlgHom.UnitaryEquivalent pi rho :=
  Iff.rfl
theorem nontrivial_of_isNonzero (pi : Representation A H) (hpi : pi.IsNonzero) :
    Nontrivial H := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  obtain ⟨a, ha⟩ := hpi
  exact ha (Subsingleton.elim (pi a) 0)
theorem reduces_iff_closed_and_isReducing (pi : Representation A H)
    (L : Submodule ℂ H) :
    pi.Reduces L ↔ IsClosed (L : Set H) ∧ StarAlgHom.IsReducing pi L := by
  constructor
  · intro h
    refine ⟨h.1, fun a ↦ ⟨?_, ?_⟩⟩
    · intro x hx
      exact (h.2 a x hx).1
    · intro x hx
      exact (h.2 a x hx).2
  · rintro ⟨hclosed, hreduces⟩
    refine ⟨hclosed, ?_⟩
    intro a x hx
    exact ⟨(hreduces a).1 hx, (hreduces a).2 hx⟩
theorem isIrreducible_starAlgHom (pi : Representation A H)
    (hirr : pi.IsIrreducible) : StarAlgHom.IsIrreducible pi := by
  intro L hclosed hreduces
  exact hirr.2 L ((reduces_iff_closed_and_isReducing pi L).2 ⟨hclosed, hreduces⟩)
theorem isIrreducible_iff_starAlgHom [Nontrivial H]
    (pi : Representation A H) :
    pi.IsIrreducible ↔ StarAlgHom.IsIrreducible pi := by
  constructor
  · exact isIrreducible_starAlgHom pi
  · intro hirr
    refine ⟨pi.isNonzero_of_nontrivial, ?_⟩
    intro L hreduces
    exact hirr L hreduces.1
      ((reduces_iff_closed_and_isReducing pi L).1 hreduces).2
theorem denseRange_orbitMap_of_isIrreducible (pi : Representation A H)
    (hirr : pi.IsIrreducible) {xi : H} (hxi : xi ≠ 0) :
    DenseRange (StarAlgHom.orbitMap pi xi) := by
  have htop : StarAlgHom.cyclicSubspace pi xi = ⊤ :=
    StarAlgHom.cyclicSubspace_eq_top pi (isIrreducible_starAlgHom pi hirr) hxi
  have hsets := congrArg (fun L : Submodule ℂ H ↦ (L : Set H)) htop
  rw [denseRange_iff_closure_range]
  simpa [StarAlgHom.cyclicSubspace, StarAlgHom.orbitMap,
    Submodule.topologicalClosure_coe, LinearMap.coe_range] using hsets
end Representation
end MX.A
end
section
open scoped InnerProduct ComplexStarModule
namespace StarAlgHom
variable {A H : Type*}
variable [CStarAlgebra A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
set_option maxHeartbeats 800000 in
def InCommutant (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ a, Commute T (π a)
set_option maxHeartbeats 800000 in
private def rangeClosure (T : H →L[ℂ] H) : Submodule ℂ H :=
  (LinearMap.range T.toLinearMap).topologicalClosure
set_option maxHeartbeats 800000 in
private theorem isReducing_rangeClosure (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (T : H →L[ℂ] H) (hcomm : InCommutant π T) :
    IsReducing π (rangeClosure T) := by
  have hinv (a : A) : (rangeClosure T).IsInvariantUnder (π a) := by
    intro x hx
    change x ∈ closure (LinearMap.range T.toLinearMap) at hx
    change π a x ∈ closure (LinearMap.range T.toLinearMap)
    apply (show Set.MapsTo (π a) (LinearMap.range T.toLinearMap)
        (LinearMap.range T.toLinearMap) by
      rintro _ ⟨y, rfl⟩
      refine ⟨π a y, ?_⟩
      have hc := congrArg (fun R : H →L[ℂ] H ↦ R y) (hcomm a).eq
      change T (π a y) = π a (T y)
      simpa only [FunLike.coe_mul_eq_comp, Function.comp_apply] using hc).closure
      (π a).continuous hx
  intro a
  refine ⟨hinv a, ?_⟩
  have hadj : π (star a) = ContinuousLinearMap.adjoint (π a) := by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
  rw [← hadj]
  exact hinv (star a)
set_option maxHeartbeats 800000 in
private theorem rangeClosure_ne_bot {T : H →L[ℂ] H} (hT : T ≠ 0) :
    rangeClosure T ≠ ⊥ := by
  intro hbot
  apply hT
  apply ContinuousLinearMap.ext
  intro x
  have hx : T x ∈ rangeClosure T :=
    (LinearMap.range T.toLinearMap).le_topologicalClosure
      (LinearMap.mem_range_self T.toLinearMap x)
  rw [hbot, Submodule.mem_bot] at hx
  exact hx
set_option maxHeartbeats 800000 in
private theorem eq_zero_of_comp_eq_zero_of_rangeClosure_eq_top
    {S T : H →L[ℂ] H} (hcomp : S.comp T = 0) (hdense : rangeClosure T = ⊤) : S = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have hrange : LinearMap.range T.toLinearMap ≤ LinearMap.ker S.toLinearMap := by
    rintro _ ⟨y, rfl⟩
    have hy := congrArg (fun R : H →L[ℂ] H ↦ R y) hcomp
    simpa [ContinuousLinearMap.comp_apply] using hy
  have hclosure : rangeClosure T ≤ LinearMap.ker S.toLinearMap :=
    (LinearMap.range T.toLinearMap).topologicalClosure_minimal hrange
      S.isClosed_ker
  have hx : x ∈ LinearMap.ker S.toLinearMap := hclosure (hdense.symm ▸ Submodule.mem_top)
  simpa using hx
set_option maxHeartbeats 800000 in
private theorem rangeClosure_eq_top_of_irreducible
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hne : T ≠ 0)
    (hcomm : InCommutant π T) : rangeClosure T = ⊤ := by
  rcases hπ (rangeClosure T)
    (LinearMap.range T.toLinearMap).isClosed_topologicalClosure
    (isReducing_rangeClosure π T hcomm) with hbot | htop
  · exact (rangeClosure_ne_bot hne hbot).elim
  · exact htop
set_option maxHeartbeats 800000 in
theorem eq_algebraMap_of_isSelfAdjoint_of_irreducible [Nontrivial H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hcomm : InCommutant π T) :
    ∃ r : ℝ, T = algebraMap ℝ (H →L[ℂ] H) r := by
  have no_two_points {r s : ℝ} (hr : r ∈ spectrum ℝ T) (hs : s ∈ spectrum ℝ T)
      (hrs : r < s) : False := by
    let c : ℝ := (r + s) / 2
    let f : ℝ → ℝ := fun x ↦ max (x - c) 0
    let g : ℝ → ℝ := fun x ↦ max (c - x) 0
    have hfcont : Continuous f :=
      (continuous_id.sub continuous_const).max continuous_const
    have hgcont : Continuous g :=
      (continuous_const.sub continuous_id).max continuous_const
    have hfg : ∀ x, f x * g x = 0 := by
      intro x
      by_cases hx : x ≤ c
      · simp [f, max_eq_right (sub_nonpos.mpr hx)]
      · have hcx : c ≤ x := (lt_of_not_ge hx).le
        simp [g, max_eq_right (sub_nonpos.mpr hcx)]
    have hgf : ∀ x, g x * f x = 0 := fun x ↦ by rw [mul_comm, hfg]
    let F : H →L[ℂ] H := cfc (p := IsSelfAdjoint) f T
    let G : H →L[ℂ] H := cfc (p := IsSelfAdjoint) g T
    have hf_s : f s ≠ 0 := by
      have : c < s := by dsimp [c]; linarith
      simp [f, max_eq_left (sub_nonneg.mpr this.le), ne_of_gt (sub_pos.mpr this)]
    have hg_r : g r ≠ 0 := by
      have : r < c := by dsimp [c]; linarith
      simp [g, max_eq_left (sub_nonneg.mpr this.le), ne_of_gt (sub_pos.mpr this)]
    have hFne : F ≠ 0 := by
      intro hzero
      have hb := norm_apply_le_norm_cfc (p := IsSelfAdjoint)
        f T hs hfcont.continuousOn hT
      change ‖f s‖ ≤ ‖F‖ at hb
      rw [hzero, norm_zero] at hb
      exact hf_s (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
    have hGne : G ≠ 0 := by
      intro hzero
      have hb := norm_apply_le_norm_cfc (p := IsSelfAdjoint)
        g T hr hgcont.continuousOn hT
      change ‖g r‖ ≤ ‖G‖ at hb
      rw [hzero, norm_zero] at hb
      exact hg_r (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
    have hFcomm : InCommutant π F := fun a ↦ hT.commute_cfc (hcomm a) f
    have hGcomm : InCommutant π G := fun a ↦ hT.commute_cfc (hcomm a) g
    have hFdense : rangeClosure F = ⊤ :=
      rangeClosure_eq_top_of_irreducible π hπ IsSelfAdjoint.cfc hFne hFcomm
    have hGF : G.comp F = 0 := by
      change G * F = 0
      calc
        G * F = cfc (fun x ↦ g x * f x) T := (cfc_mul g f T).symm
        _ = cfc (0 : ℝ → ℝ) T := by congr 1; funext x; exact hgf x
        _ = 0 := cfc_zero ℝ T
    exact hGne (eq_zero_of_comp_eq_zero_of_rangeClosure_eq_top hGF hFdense)
  have hsingle : (spectrum ℝ T).Subsingleton := by
    intro r hr s hs
    by_cases hrs : r = s
    · exact hrs
    · rcases lt_or_gt_of_ne hrs with hlt | hgt
      · exact (no_two_points hr hs hlt).elim
      · exact (no_two_points hs hr hgt).elim
  have hspec : (spectrum ℝ T).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty
      (R := ℝ) (A := H →L[ℂ] H) (p := IsSelfAdjoint) T hT
  obtain ⟨r, hr⟩ := hspec
  refine ⟨r, CFC.eq_algebraMap_of_spectrum_subset_singleton
    (p := IsSelfAdjoint) T r ?_ hT⟩
  intro s hs
  exact Set.mem_singleton_iff.mpr (hsingle hs hr)
set_option maxHeartbeats 800000 in
theorem eq_algebraMap_of_irreducible [Nontrivial H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    (T : H →L[ℂ] H) (hcomm : InCommutant π T) :
    ∃ z : ℂ, T = algebraMap ℂ (H →L[ℂ] H) z := by
  have hstar : InCommutant π (T†) := by
    intro a
    have h := (hcomm (star a)).star_star
    have hπ : star (π (star a)) = π a := by rw [map_star, star_star]
    rw [ContinuousLinearMap.star_eq_adjoint T, hπ] at h
    exact h
  have hreal : InCommutant π (ℜ T : H →L[ℂ] H) := by
    intro a
    rw [realPart_apply_coe]
    exact ((hcomm a).add_left (hstar a)).smul_left _
  have himag : InCommutant π (ℑ T : H →L[ℂ] H) := by
    intro a
    rw [imaginaryPart_apply_coe]
    exact (((hcomm a).sub_left (hstar a)).smul_left _).smul_left _
  obtain ⟨r, hr⟩ := eq_algebraMap_of_isSelfAdjoint_of_irreducible
    π hπ (ℜ T : H →L[ℂ] H) (ℜ T).2 hreal
  obtain ⟨s, hs⟩ := eq_algebraMap_of_isSelfAdjoint_of_irreducible
    π hπ (ℑ T : H →L[ℂ] H) (ℑ T).2 himag
  refine ⟨(r : ℂ) + Complex.I * (s : ℂ), ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart T, hr, hs]
  apply ContinuousLinearMap.ext
  intro x
  simp [Algebra.smul_def]
end StarAlgHom
end
section
namespace ContinuousLinearMap
variable {𝕜 E F : Type*} [NormedField 𝕜]
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F]
noncomputable def rangeClosure (T : E →L[𝕜] F) : Submodule 𝕜 F :=
  (LinearMap.range T.toLinearMap).topologicalClosure
theorem isClosed_rangeClosure (T : E →L[𝕜] F) :
    IsClosed (T.rangeClosure : Set F) :=
  (LinearMap.range T.toLinearMap).isClosed_topologicalClosure
theorem range_le_rangeClosure (T : E →L[𝕜] F) :
    LinearMap.range T.toLinearMap ≤ T.rangeClosure :=
  (LinearMap.range T.toLinearMap).le_topologicalClosure
end ContinuousLinearMap
namespace StarAlgHom
variable {A H K : Type*}
variable [CStarAlgebra A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
def Intertwines (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : Prop :=
  ∀ a, V.comp (π a) = (σ a).comp V
theorem Intertwines.adjoint
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {V : H →L[ℂ] K} (hV : Intertwines π σ V) :
    Intertwines σ π (ContinuousLinearMap.adjoint V) := by
  intro a
  have h := congrArg ContinuousLinearMap.adjoint (hV (star a))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h
  have hπ : ContinuousLinearMap.adjoint (π (star a)) = π a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, map_star, star_star]
  have hσ : ContinuousLinearMap.adjoint (σ (star a)) = σ a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, map_star, star_star]
  rw [hπ, hσ] at h
  exact h.symm
theorem Intertwines.inCommutant_adjoint_comp_self
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {V : H →L[ℂ] K} (hV : Intertwines π σ V) :
    InCommutant π ((ContinuousLinearMap.adjoint V).comp V) := by
  have hVa := hV.adjoint
  intro a
  change ((ContinuousLinearMap.adjoint V).comp V).comp (π a) =
    (π a).comp ((ContinuousLinearMap.adjoint V).comp V)
  calc
    ((ContinuousLinearMap.adjoint V).comp V).comp (π a) =
        (ContinuousLinearMap.adjoint V).comp (V.comp (π a)) :=
      ContinuousLinearMap.comp_assoc _ _ _
    _ = (ContinuousLinearMap.adjoint V).comp ((σ a).comp V) := by rw [hV a]
    _ = ((ContinuousLinearMap.adjoint V).comp (σ a)).comp V :=
      (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = ((π a).comp (ContinuousLinearMap.adjoint V)).comp V := by rw [hVa a]
    _ = (π a).comp ((ContinuousLinearMap.adjoint V).comp V) :=
      ContinuousLinearMap.comp_assoc _ _ _
theorem Intertwines.isReducing_rangeClosure
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {V : H →L[ℂ] K} (hV : Intertwines π σ V) :
    IsReducing σ V.rangeClosure := by
  have hinv (a : A) : V.rangeClosure.IsInvariantUnder (σ a) := by
    intro x hx
    change x ∈ closure (LinearMap.range V.toLinearMap) at hx
    change σ a x ∈ closure (LinearMap.range V.toLinearMap)
    apply (show Set.MapsTo (σ a) (LinearMap.range V.toLinearMap)
        (LinearMap.range V.toLinearMap) by
      rintro _ ⟨y, rfl⟩
      refine ⟨π a y, ?_⟩
      change V (π a y) = σ a (V y)
      have ha := congrArg (fun T : H →L[ℂ] K ↦ T y) (hV a)
      change V (π a y) = σ a (V y) at ha
      exact ha).closure (σ a).continuous hx
  intro a
  refine ⟨hinv a, ?_⟩
  have hadj : σ (star a) = ContinuousLinearMap.adjoint (σ a) := by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
  rw [← hadj]
  exact hinv (star a)
private theorem rangeClosure_ne_bot_i {V : H →L[ℂ] K} (hV : V ≠ 0) :
    V.rangeClosure ≠ ⊥ := by
  intro hbot
  apply hV
  ext x
  have hx : V x ∈ V.rangeClosure :=
    V.range_le_rangeClosure (LinearMap.mem_range_self V.toLinearMap x)
  rw [hbot, Submodule.mem_bot] at hx
  exact hx
private theorem rangeClosure_eq_top_of_irreducible_i
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hσ : IsIrreducible σ) {V : H →L[ℂ] K} (hV : V ≠ 0)
    (hint : Intertwines π σ V) : V.rangeClosure = ⊤ := by
  rcases hσ V.rangeClosure V.isClosed_rangeClosure
      hint.isReducing_rangeClosure with hbot | htop
  · exact (rangeClosure_ne_bot_i hV hbot).elim
  · exact htop
theorem Intertwines.eq_zero_or_smul_unitary [Nontrivial H] [Nontrivial K]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hπ : IsIrreducible π) (hσ : IsIrreducible σ)
    {V : H →L[ℂ] K} (hV : Intertwines π σ V) :
    V = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∃ U : H ≃ₗᵢ[ℂ] K,
      Intertwines π σ (U : H →L[ℂ] K) ∧
        V = (c : ℂ) • (U : H →L[ℂ] K) := by
  by_cases hVzero : V = 0
  · exact Or.inl hVzero
  right
  have hPself : IsSelfAdjoint ((ContinuousLinearMap.adjoint V).comp V) := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  obtain ⟨r, hr⟩ := eq_algebraMap_of_isSelfAdjoint_of_irreducible
    π hπ ((ContinuousLinearMap.adjoint V).comp V) hPself
      hV.inCommutant_adjoint_comp_self
  have hnormsq (x : H) : ‖V x‖ ^ 2 = r * ‖x‖ ^ 2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left, hr,
      ContinuousLinearMap.algebraMap_apply]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
      RCLike.smul_re]
    rw [← InnerProductSpace.norm_sq_eq_re_inner]
  obtain ⟨x, hx⟩ : ∃ x, V x ≠ 0 := by
    by_contra h
    apply hVzero
    ext y
    by_contra hy
    exact h ⟨y, hy⟩
  have hxzero : x ≠ 0 := by
    intro h
    subst x
    simp at hx
  have hrpos : 0 < r := by
    have hVnormpos : 0 < ‖V x‖ := norm_pos_iff.mpr hx
    have hxnormpos : 0 < ‖x‖ := norm_pos_iff.mpr hxzero
    have heq := hnormsq x
    nlinarith [sq_pos_of_pos hVnormpos, sq_pos_of_pos hxnormpos]
  let c : ℝ := √r
  have hcpos : 0 < c := Real.sqrt_pos.2 hrpos
  have hcsq : c ^ 2 = r := by
    simpa [c] using Real.sq_sqrt hrpos.le
  have hVnorm (y : H) : ‖V y‖ = c * ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hcpos.le (norm_nonneg _))).mp
    rw [hnormsq, mul_pow, hcsq]
  let W : H →L[ℂ] K := (c⁻¹ : ℂ) • V
  have hWisometry : Isometry W := by
    rw [AddMonoidHomClass.isometry_iff_norm]
    intro y
    rw [smul_apply, norm_smul, hVnorm, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hcpos]
    field_simp
  have hWintertwines : Intertwines π σ W := by
    intro a
    apply ContinuousLinearMap.ext
    intro y
    have hy := congrArg (fun T : H →L[ℂ] K ↦ T y) (hV a)
    change V (π a y) = σ a (V y) at hy
    simp [W, ContinuousLinearMap.comp_apply, hy]
  have hWzero : W ≠ 0 := by
    intro hW
    apply hVzero
    ext y
    have hy := congrArg (fun T : H →L[ℂ] K ↦ T y) hW
    change (c⁻¹ : ℂ) • V y = 0 at hy
    exact (smul_eq_zero.mp hy).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr hcpos.ne'))
  have hWtop : W.rangeClosure = ⊤ :=
    rangeClosure_eq_top_of_irreducible_i hσ hWzero hWintertwines
  have hWsurjective : Function.Surjective W := by
    intro y
    have hy : y ∈ (W.rangeClosure : Set K) := by
      rw [hWtop]
      exact Submodule.mem_top
    change y ∈ closure (Set.range W) at hy
    rw [hWisometry.isClosedEmbedding.isClosed_range.closure_eq] at hy
    exact hy
  let w : H →ₗᵢ[ℂ] K := W.toLinearMap.toLinearIsometry hWisometry
  have hwsurjective : Function.Surjective w := by
    intro y
    obtain ⟨x, hx⟩ := hWsurjective y
    exact ⟨x, hx⟩
  let U : H ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective w hwsurjective
  have hUapply (y : H) : U y = W y := by
    rfl
  refine ⟨c, hcpos, U, ?_, ?_⟩
  · intro a
    apply ContinuousLinearMap.ext
    intro y
    change U (π a y) = σ a (U y)
    rw [hUapply, hUapply]
    have hy := congrArg (fun T : H →L[ℂ] K ↦ T y) (hWintertwines a)
    simpa [ContinuousLinearMap.comp_apply] using hy
  · apply ContinuousLinearMap.ext
    intro y
    change V y = (c : ℂ) • U y
    rw [hUapply]
    change V y = (c : ℂ) • ((c⁻¹ : ℂ) • V y)
    simp [smul_smul, hcpos.ne']
theorem Intertwines.eq_zero_of_no_unitary [Nontrivial H] [Nontrivial K]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hπ : IsIrreducible π) (hσ : IsIrreducible σ)
    (hno : ∀ U : H ≃ₗᵢ[ℂ] K,
      ¬ Intertwines π σ (U : H →L[ℂ] K))
    {V : H →L[ℂ] K} (hV : Intertwines π σ V) : V = 0 := by
  rcases hV.eq_zero_or_smul_unitary hπ hσ with hzero | ⟨_, _, U, hU, _⟩
  · exact hzero
  · exact (hno U hU).elim
end StarAlgHom
end
section
open scoped ENNReal lp
namespace MX.I
universe u v w
variable {I : Type u} {E : I → Type v} {F : I → Type w}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
abbrev HilbertSum (E : I → Type v) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] :=
  lp E 2
noncomputable def diagonal (T : ∀ i, E i →L[ℂ] F i) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    HilbertSum E →L[ℂ] HilbertSum F :=
  lp.mapCLM 2 T hC hT
@[simp]
theorem diagonal_apply (T : ∀ i, E i →L[ℂ] F i) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C)
    (x : HilbertSum E) (i : I) :
    diagonal T C hC hT x i = T i (x i) :=
  rfl
theorem norm_diagonal_le (T : ∀ i, E i →L[ℂ] F i) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    ‖diagonal T C hC hT‖ ≤ C :=
  lp.norm_mapCLM_le 2 T hC hT
noncomputable def diagonalLinearIsometryEquiv
    (U : ∀ i, E i ≃ₗᵢ[ℂ] F i) : HilbertSum E ≃ₗᵢ[ℂ] HilbertSum F := by
  let f : HilbertSum E →L[ℂ] HilbertSum F :=
    diagonal (fun i ↦ (U i : E i →L[ℂ] F i)) 1 zero_le_one
      (fun i ↦ (U i).toLinearIsometry.norm_toContinuousLinearMap_le)
  let g : HilbertSum F →L[ℂ] HilbertSum E :=
    diagonal (fun i ↦ ((U i).symm : F i →L[ℂ] E i)) 1 zero_le_one
      (fun i ↦ (U i).symm.toLinearIsometry.norm_toContinuousLinearMap_le)
  have hgf (x : HilbertSum E) : g (f x) = x := by
    apply lp.ext
    funext i
    exact (U i).symm_apply_apply (x i)
  have hfg (y : HilbertSum F) : f (g y) = y := by
    apply lp.ext
    funext i
    exact (U i).apply_symm_apply (y i)
  have hfNorm : ‖f‖ ≤ 1 :=
    norm_diagonal_le _ _ zero_le_one
      (fun i ↦ (U i).toLinearIsometry.norm_toContinuousLinearMap_le)
  have hgNorm : ‖g‖ ≤ 1 :=
    norm_diagonal_le _ _ zero_le_one
      (fun i ↦ (U i).symm.toLinearIsometry.norm_toContinuousLinearMap_le)
  have hfIso : Isometry f := by
    rw [AddMonoidHomClass.isometry_iff_norm]
    intro x
    apply le_antisymm
    · simpa using f.le_of_opNorm_le hfNorm x
    · have hgx := g.le_of_opNorm_le hgNorm (f x)
      rw [hgf] at hgx
      simpa using hgx
  let w : HilbertSum E →ₗᵢ[ℂ] HilbertSum F :=
    f.toLinearMap.toLinearIsometry hfIso
  exact LinearIsometryEquiv.ofSurjective w fun y ↦ ⟨g y, hfg y⟩
@[simp]
theorem diagonalLinearIsometryEquiv_apply
    (U : ∀ i, E i ≃ₗᵢ[ℂ] F i) (x : HilbertSum E) (i : I) :
    diagonalLinearIsometryEquiv U x i = U i (x i) :=
  rfl
theorem diagonal_adjoint
    [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (T : ∀ i, E i →L[ℂ] F i)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hT : ∀ i, ‖T i‖ ≤ C)
    (hTa : ∀ i, ‖ContinuousLinearMap.adjoint (T i)‖ ≤ D) :
    diagonal (fun i ↦ ContinuousLinearMap.adjoint (T i)) D hD hTa =
      ContinuousLinearMap.adjoint (diagonal T C hC hT) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [lp.inner_eq_tsum, ContinuousLinearMap.adjoint_inner_left,
    lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [diagonal_apply]
  exact ContinuousLinearMap.adjoint_inner_left (T i) (y i) (x i)
end MX.I
end
section
open scoped CStarAlgebra ENNReal lp
namespace MX.A
universe u v w
variable {A : Type u} [CStarAlgebra A]
variable {I : Type v} {H : I → Type w}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]
open MX.I
noncomputable def atomicAction
    (pi : ∀ i, Representation A (H i)) (a : A) :
    HilbertSum H →L[ℂ] HilbertSum H :=
  diagonal (fun i ↦ pi i a) ‖a‖ (norm_nonneg a)
    (fun i ↦ NonUnitalStarAlgHom.norm_apply_le (pi i) a)
@[simp]
theorem atomicAction_apply
    (pi : ∀ i, Representation A (H i)) (a : A)
    (x : HilbertSum H) (i : I) :
    atomicAction pi a x i = pi i a (x i) :=
  rfl
noncomputable def atomicRepresentation
    (pi : ∀ i, Representation A (H i)) :
    Representation A (HilbertSum H) where
  toFun := atomicAction pi
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    simp
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    simp [ContinuousLinearMap.mul_apply]
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    simp
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    simp
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change pi i (algebraMap ℂ A c) (x i) = c • x i
    rw [← ContinuousLinearMap.algebraMap_apply (R := ℂ) (S := ℂ)
      (M := H i)]
    exact congrArg (fun T : H i →L[ℂ] H i ↦ T (x i)) ((pi i).commutes c)
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [lp.inner_eq_tsum, ContinuousLinearMap.adjoint_inner_left,
      lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    simp only [atomicAction_apply]
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left (pi i a) (y i) (x i)
@[simp]
theorem atomicRepresentation_apply
    (pi : ∀ i, Representation A (H i)) (a : A)
    (x : HilbertSum H) (i : I) :
    atomicRepresentation pi a x i = pi i a (x i) :=
  rfl
@[simp]
theorem atomicRepresentation_single
    [DecidableEq I] (pi : ∀ i, Representation A (H i))
    (a : A) (i : I) (x : H i) :
    atomicRepresentation pi a (lp.single 2 i x) =
      lp.single 2 i (pi i a x) := by
  classical
  apply lp.ext
  funext j
  simp only [atomicRepresentation_apply, lp.coeFn_single]
  by_cases hji : j = i
  · subst j
    simp
  · simp [Pi.single_apply, hji]
theorem atomicRepresentation_injective_of_component
    (pi : ∀ i, Representation A (H i)) (i : I)
    (hi : Function.Injective (pi i)) :
    Function.Injective (atomicRepresentation pi) := by
  classical
  intro a b hab
  apply hi
  apply ContinuousLinearMap.ext
  intro x
  have h := congrArg
    (fun T : HilbertSum H →L[ℂ] HilbertSum H ↦ T (lp.single 2 i x)) hab
  have hc := congrArg (fun y : HilbertSum H ↦ y i) h
  simpa using hc
theorem atomicRepresentation_unitaryEquivalent
    {K : I → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, CompleteSpace (K i)]
    (pi : ∀ i, Representation A (H i))
    (rho : ∀ i, Representation A (K i))
    (U : ∀ i, H i ≃ₗᵢ[ℂ] K i)
    (hU : ∀ i a x, U i (pi i a x) = rho i a (U i x)) :
    (atomicRepresentation pi).UnitaryEquivalent (atomicRepresentation rho) := by
  refine ⟨diagonalLinearIsometryEquiv U, ?_⟩
  intro a x
  apply lp.ext
  funext i
  simpa using hU i a (x i)
end MX.A
end
section
namespace MX.I
variable {H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem rankOne_apply_eq_zero_of_inner_eq_zero (a b z : H)
    (hz : inner ℂ b z = 0) :
    InnerProductSpace.rankOne ℂ a b z = 0 := by
  simp [InnerProductSpace.rankOne_apply, hz]
theorem rankOne_apply_smul_source (a b : H) (hb : ‖b‖ = 1) (c : ℂ) :
    InnerProductSpace.rankOne ℂ a b (c • b) = c • a := by
  simp [InnerProductSpace.rankOne_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hb]
theorem rankOne_link_vanishes_on_other_copy {J K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (V : J → K →L[ℂ] H)
    (horth : ∀ i j : J, i ≠ j → ∀ x y : K, inner ℂ (V i x) (V j y) = 0)
    (o i j : J) (hji : j ≠ i) (xi eta : K) :
    InnerProductSpace.rankOne ℂ (V o xi) (V i xi) (V j eta) = 0 := by
  apply rankOne_apply_eq_zero_of_inner_eq_zero
  exact horth i j hji.symm xi eta
theorem isStarProjection_rankOne_self (x : H) (hx : ‖x‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ x x) := by
  constructor
  · rw [isIdempotentElem_iff]
    ext y
    simp [ContinuousLinearMap.mul_apply, InnerProductSpace.rankOne_apply,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hx]
  · rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
      InnerProductSpace.adjoint_rankOne]
theorem range_rankOne_self (x : H) (hx : ‖x‖ = 1) :
    (InnerProductSpace.rankOne ℂ x x).range = ℂ ∙ x := by
  apply le_antisymm
  · rintro y ⟨z, rfl⟩
    exact Submodule.mem_span_singleton.mpr
      ⟨inner ℂ x z, InnerProductSpace.rankOne_apply _ _ _⟩
  · intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c • x, rankOne_apply_smul_source x x hx c⟩
theorem starProjection_span_singleton (x : H) (hx : ‖x‖ = 1) :
    letI : (ℂ ∙ x).HasOrthogonalProjection := inferInstance
    (ℂ ∙ x).starProjection = InnerProductSpace.rankOne ℂ x x := by
  letI : (ℂ ∙ x).HasOrthogonalProjection := inferInstance
  apply ContinuousLinearMap.ext
  intro y
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_span_singleton.mpr
      ⟨inner ℂ x y, InnerProductSpace.rankOne_apply x x y⟩
  · intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [InnerProductSpace.rankOne_apply, inner_sub_left,
      inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hx, inner_conj_symm y x]
    norm_num
    ring
theorem starProjection_eq_rankOne_of_eq_span (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (x : H) (hx : ‖x‖ = 1)
    (hK : K = ℂ ∙ x) :
    K.starProjection = InnerProductSpace.rankOne ℂ x x := by
  apply ContinuousLinearMap.ext
  intro y
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hK]
    exact Submodule.mem_span_singleton.mpr
      ⟨inner ℂ x y, InnerProductSpace.rankOne_apply x x y⟩
  · intro z hz
    rw [hK] at hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [InnerProductSpace.rankOne_apply, inner_sub_left,
      inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hx, inner_conj_symm y x]
    norm_num
    ring
theorem commute_rankOne_self_of_apply_eq_smul_of_adjoint_apply_eq_star_smul
    (T : H →L[ℂ] H) (x : H) (c : ℂ)
    (hT : T x = c • x)
    (hTadj : ContinuousLinearMap.adjoint T x = star c • x) :
    T * InnerProductSpace.rankOne ℂ x x =
      InnerProductSpace.rankOne ℂ x x * T := by
  change T.comp (InnerProductSpace.rankOne ℂ x x) =
    (InnerProductSpace.rankOne ℂ x x).comp T
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp,
    hT, hTadj]
  ext y
  simp [InnerProductSpace.rankOne_apply]
theorem rankOne_link_relations (a b : H)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : inner ℂ a b = 0) :
    InnerProductSpace.rankOne ℂ a b b = a ∧
    InnerProductSpace.rankOne ℂ a b a = 0 ∧
    star (InnerProductSpace.rankOne ℂ a b) = InnerProductSpace.rankOne ℂ b a ∧
    star (InnerProductSpace.rankOne ℂ a b) * InnerProductSpace.rankOne ℂ a b =
      InnerProductSpace.rankOne ℂ b b ∧
    InnerProductSpace.rankOne ℂ a b * star (InnerProductSpace.rankOne ℂ a b) =
      InnerProductSpace.rankOne ℂ a a := by
  have haa : inner ℂ a a = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ha]
    norm_num
  have hbb : inner ℂ b b = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hb]
    norm_num
  have hba : inner ℂ b a = 0 := by
    calc
      inner ℂ b a = star (inner ℂ a b) := (inner_conj_symm b a).symm
      _ = 0 := by simp [hab]
  constructor
  · simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hb]
  constructor
  · simp [InnerProductSpace.rankOne_apply, hba]
  constructor
  · simpa [ContinuousLinearMap.star_eq_adjoint] using
      (InnerProductSpace.adjoint_rankOne a b)
  constructor
  · ext z
    simp [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.rankOne_apply,
      InnerProductSpace.adjoint_rankOne, ha]
  · ext z
    simp [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.rankOne_apply,
      InnerProductSpace.adjoint_rankOne, hb]
end MX.I
end
section
open Filter Topology
open scoped Function InnerProduct
namespace Submodule
variable {𝕜 E : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
noncomputable def projectionShell (U : ℕ → Submodule 𝕜 E) [∀ n, (U n).HasOrthogonalProjection]
    (n : ℕ) : E →L[𝕜] E :=
  (U n).starProjection - (U (n + 1)).starProjection
theorem starProjection_comp_starProjection_of_le_right {U V : Submodule 𝕜 E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U ≤ V) :
    V.starProjection.comp U.starProjection = U.starProjection := by
  ext x
  exact starProjection_eq_self_iff.mpr (h (starProjection_apply_mem U x))
theorem projectionShell_adjoint (U : ℕ → Submodule 𝕜 E)
    [∀ n, (U n).HasOrthogonalProjection] (n : ℕ) :
    (projectionShell U n)† = projectionShell U n := by
  rw [projectionShell, map_sub,
    (U n).starProjection_isSymmetric.clm_adjoint_eq,
    (U (n + 1)).starProjection_isSymmetric.clm_adjoint_eq]
theorem projectionShell_idempotent (U : ℕ → Submodule 𝕜 E)
    [∀ n, (U n).HasOrthogonalProjection] (hU : Antitone U) (n : ℕ) :
    (projectionShell U n).comp (projectionShell U n) = projectionShell U n := by
  have hle : U (n + 1) ≤ U n := hU (Nat.le_succ n)
  have hnn : (U n).starProjection.comp (U n).starProjection = (U n).starProjection :=
    (U n).isIdempotentElem_starProjection
  have hss : (U (n + 1)).starProjection.comp (U (n + 1)).starProjection =
      (U (n + 1)).starProjection :=
    (U (n + 1)).isIdempotentElem_starProjection
  have hsn : (U (n + 1)).starProjection.comp (U n).starProjection =
      (U (n + 1)).starProjection :=
    starProjection_comp_starProjection_of_le hle
  have hns : (U n).starProjection.comp (U (n + 1)).starProjection =
      (U (n + 1)).starProjection :=
    starProjection_comp_starProjection_of_le_right hle
  simp only [projectionShell, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [hnn, hns, hsn, hss]
  abel
theorem projectionShell_comp_projectionShell_eq_zero_of_lt
    (U : ℕ → Submodule 𝕜 E) [∀ n, (U n).HasOrthogonalProjection]
    (hU : Antitone U) {m n : ℕ} (hmn : m < n) :
    (projectionShell U m).comp (projectionShell U n) = 0 := by
  have hnm : U n ≤ U m := hU (Nat.le_of_lt hmn)
  have hnsm : U (n + 1) ≤ U m := hU (Nat.le_trans (Nat.le_of_lt hmn) (Nat.le_succ n))
  have hnms : U n ≤ U (m + 1) := hU (Nat.succ_le_iff.mpr hmn)
  have hnsms : U (n + 1) ≤ U (m + 1) :=
    hU (Nat.succ_le_succ (Nat.le_of_lt hmn))
  simp only [projectionShell, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  rw [starProjection_comp_starProjection_of_le_right hnm,
    starProjection_comp_starProjection_of_le_right hnsm,
    starProjection_comp_starProjection_of_le_right hnms,
    starProjection_comp_starProjection_of_le_right hnsms]
  abel
theorem projectionShell_comp_projectionShell_eq_zero
    (U : ℕ → Submodule 𝕜 E) [∀ n, (U n).HasOrthogonalProjection]
    (hU : Antitone U) {m n : ℕ} (hmn : m ≠ n) :
    (projectionShell U m).comp (projectionShell U n) = 0 := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact projectionShell_comp_projectionShell_eq_zero_of_lt U hU hlt
  · have hzero := projectionShell_comp_projectionShell_eq_zero_of_lt U hU hgt
    have hadj := congrArg (fun A : E →L[𝕜] E ↦ A†) hzero
    simpa [ContinuousLinearMap.adjoint_comp, projectionShell_adjoint] using hadj
theorem partialSum_projectionShell (U : ℕ → Submodule 𝕜 E)
    [∀ n, (U n).HasOrthogonalProjection] (hU0 : U 0 = ⊤) (N : ℕ) :
    ContinuousLinearMap.partialSum (projectionShell U) N = 1 - (U N).starProjection := by
  have hproj0 : (U 0).starProjection = (1 : E →L[𝕜] E) := by
    ext x
    change (U 0).starProjection x = x
    exact starProjection_eq_self_iff.mpr (by rw [hU0]; exact mem_top)
  simp only [ContinuousLinearMap.partialSum, projectionShell]
  rw [Finset.sum_range_sub', hproj0]
end Submodule
namespace ContinuousLinearMap
variable {𝕜 E F : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
theorem comp_projection_eq_self_of_adjoint_comp_self_eq
    (W : E →L[𝕜] F) (P : E →L[𝕜] E)
    (hPadj : P† = P) (hPidem : P.comp P = P)
    (hW : (W†).comp W = P) :
    W.comp P = W := by
  have hzero : W.comp (1 - P) = 0 := by
    apply adjoint_comp_self_eq_zero_iff.mp
    calc
      ((W.comp (1 - P))†).comp (W.comp (1 - P)) =
          (1 - P).comp (((W†).comp W).comp (1 - P)) := by
            rw [adjoint_comp, map_sub, adjoint_one, hPadj]
            rfl
      _ = (1 - P).comp (P.comp (1 - P)) := by rw [hW]
      _ = 0 := by
        have hPzero : P.comp (1 - P) = 0 := by
          rw [comp_sub, hPidem]
          have hPone : P.comp (1 : E →L[𝕜] E) = P := by ext; rfl
          rw [hPone, sub_self]
        rw [hPzero, comp_zero]
  have hsub : W - W.comp P = 0 := by
    rw [comp_sub] at hzero
    have hWone : W.comp (1 : E →L[𝕜] E) = W := by ext; rfl
    rwa [hWone] at hzero
  exact (sub_eq_zero.mp hsub).symm
theorem projection_comp_eq_self_of_comp_adjoint_eq
    (W : E →L[𝕜] F) (P : F →L[𝕜] F)
    (hPadj : P† = P) (hPidem : P.comp P = P)
    (hW : W.comp (W†) = P) :
    P.comp W = W := by
  have hright := comp_projection_eq_self_of_adjoint_comp_self_eq
    (W†) P hPadj hPidem (by simpa using hW)
  have hadj := congrArg (fun A : F →L[𝕜] E ↦ A†) hright
  simpa [adjoint_comp, hPadj] using hadj
theorem pairwiseInitialOrthogonal_of_projectionShells
    (W : ℕ → E →L[𝕜] F) (U : ℕ → Submodule 𝕜 E)
    [∀ n, (U n).HasOrthogonalProjection] (hU : Antitone U)
    (hW : ∀ n, ((W n)†).comp (W n) = Submodule.projectionShell U n) :
    PairwiseInitialOrthogonal W := by
  intro m n hmn
  have hm : (W m).comp (Submodule.projectionShell U m) = W m :=
    comp_projection_eq_self_of_adjoint_comp_self_eq (W m) (Submodule.projectionShell U m)
      (Submodule.projectionShell_adjoint U m)
      (Submodule.projectionShell_idempotent U hU m) (hW m)
  have hn : (Submodule.projectionShell U n).comp ((W n)†) = (W n)† := by
    have h := congrArg (fun A : E →L[𝕜] F ↦ A†)
      (comp_projection_eq_self_of_adjoint_comp_self_eq (W n) (Submodule.projectionShell U n)
        (Submodule.projectionShell_adjoint U n)
        (Submodule.projectionShell_idempotent U hU n) (hW n))
    simpa [adjoint_comp, Submodule.projectionShell_adjoint U n] using h
  calc
    (W m).comp ((W n)†) = ((W m).comp (Submodule.projectionShell U m)).comp
        ((Submodule.projectionShell U n).comp ((W n)†)) := by rw [hm, hn]
    _ = ((W m).comp ((Submodule.projectionShell U m).comp
        (Submodule.projectionShell U n))).comp ((W n)†) := rfl
    _ = 0 := by
      rw [Submodule.projectionShell_comp_projectionShell_eq_zero U hU hmn]
      simp
theorem pairwiseFinalOrthogonal_of_projectionShells
    (W : ℕ → E →L[𝕜] F) (V : ℕ → Submodule 𝕜 F)
    [∀ n, (V n).HasOrthogonalProjection] (hV : Antitone V)
    (hW : ∀ n, (W n).comp ((W n)†) = Submodule.projectionShell V n) :
    PairwiseFinalOrthogonal W := by
  intro m n hmn
  have hm : ((W m)†).comp (Submodule.projectionShell V m) = (W m)† := by
    have h := congrArg (fun A : E →L[𝕜] F ↦ A†)
      (projection_comp_eq_self_of_comp_adjoint_eq (W m) (Submodule.projectionShell V m)
        (Submodule.projectionShell_adjoint V m)
        (Submodule.projectionShell_idempotent V hV m) (hW m))
    simpa [adjoint_comp, Submodule.projectionShell_adjoint V m] using h
  have hn : (Submodule.projectionShell V n).comp (W n) = W n :=
    projection_comp_eq_self_of_comp_adjoint_eq (W n) (Submodule.projectionShell V n)
      (Submodule.projectionShell_adjoint V n)
      (Submodule.projectionShell_idempotent V hV n) (hW n)
  calc
    ((W m)†).comp (W n) = (((W m)†).comp (Submodule.projectionShell V m)).comp
        ((Submodule.projectionShell V n).comp (W n)) := by rw [hm, hn]
    _ = (((W m)†).comp ((Submodule.projectionShell V m).comp
        (Submodule.projectionShell V n))).comp
        (W n) := rfl
    _ = 0 := by
      rw [Submodule.projectionShell_comp_projectionShell_eq_zero V hV hmn]
      simp
theorem partialSum_adjoint_comp_eq_zero (W : ℕ → E →L[𝕜] F)
    (hW : PairwiseFinalOrthogonal W) {N k : ℕ} (hNk : N ≤ k) :
    (partialSum (fun n ↦ (W n)†) N).comp (W k) = 0 := by
  rw [partialSum, finsetSum_comp]
  apply Finset.sum_eq_zero
  intro n hn
  exact hW (ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hn) hNk))
theorem adjoint_comp_partialSum_eq_zero (W : ℕ → E →L[𝕜] F)
    (hW : PairwiseFinalOrthogonal W) {N k : ℕ} (hNk : N ≤ k) :
    ((W k)†).comp (partialSum W N) = 0 := by
  rw [partialSum, comp_finsetSum]
  apply Finset.sum_eq_zero
  intro n hn
  exact hW (ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hn) hNk))
theorem partialSum_succ (W : ℕ → E →L[𝕜] F) (N : ℕ) :
    partialSum W (N + 1) = partialSum W N + W N := by
  simp [partialSum, Finset.sum_range_succ]
theorem adjoint_partialSum_comp_partialSum_eq
    (W : ℕ → E →L[𝕜] F) (D : ℕ → E →L[𝕜] E)
    (horth : PairwiseFinalOrthogonal W)
    (hdiag : ∀ n, ((W n)†).comp (W n) = D n) (N : ℕ) :
    (partialSum (fun n ↦ (W n)†) N).comp (partialSum W N) = partialSum D N := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
      rw [partialSum_succ, partialSum_succ]
      simp only [add_comp, comp_add]
      rw [ih, partialSum_adjoint_comp_eq_zero W horth (le_refl N),
        adjoint_comp_partialSum_eq_zero W horth (le_refl N), hdiag, partialSum_succ]
      simp
theorem partialSum_comp_adjoint_partialSum_eq
    (W : ℕ → E →L[𝕜] F) (G : ℕ → F →L[𝕜] F)
    (horth : PairwiseInitialOrthogonal W)
    (hdiag : ∀ n, (W n).comp ((W n)†) = G n) (N : ℕ) :
    (partialSum W N).comp (partialSum (fun n ↦ (W n)†) N) = partialSum G N := by
  have h := adjoint_partialSum_comp_partialSum_eq (fun n ↦ (W n)†) G
    (pairwiseFinalOrthogonal_adjoint_iff W |>.2 horth) (by simpa using hdiag) N
  simpa only [adjoint_adjoint] using h
theorem exists_strongSums_of_projectionShells
    (W : ℕ → E →L[𝕜] F)
    (U : ℕ → Submodule 𝕜 E) (V : ℕ → Submodule 𝕜 F)
    [∀ n, (U n).HasOrthogonalProjection]
    [∀ n, (V n).HasOrthogonalProjection]
    [(⨅ n, U n).HasOrthogonalProjection]
    [(⨅ n, V n).HasOrthogonalProjection]
    (hU : Antitone U) (hV : Antitone V)
    (hU0 : U 0 = ⊤) (hV0 : V 0 = ⊤)
    (hInitial : ∀ n, ((W n)†).comp (W n) = Submodule.projectionShell U n)
    (hFinal : ∀ n, (W n).comp ((W n)†) = Submodule.projectionShell V n) :
    ∃ S : E →L[𝕜] F, ∃ T : F →L[𝕜] E,
      StronglyConverges (partialSum W) atTop S ∧
      StronglyConverges (partialSum fun n ↦ (W n)†) atTop T ∧
      ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ T = S† ∧
      (S†).comp S = 1 - (⨅ n, U n).starProjection ∧
      S.comp (S†) = 1 - (⨅ n, V n).starProjection := by
  have hi := pairwiseInitialOrthogonal_of_projectionShells W U hU hInitial
  have hf := pairwiseFinalOrthogonal_of_projectionShells W V hV hFinal
  apply exists_strongSums_adjoint_products W U V hU hV hi hf
  · intro N
    rw [adjoint_partialSum_comp_partialSum_eq W (Submodule.projectionShell U) hf hInitial,
      Submodule.partialSum_projectionShell U hU0]
  · intro N
    rw [partialSum_comp_adjoint_partialSum_eq W (Submodule.projectionShell V) hi hFinal,
      Submodule.partialSum_projectionShell V hV0]
end ContinuousLinearMap
end
section
open Filter Topology
open scoped InnerProduct
namespace ContinuousLinearMap
variable {𝕜 E F : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
theorem comp_partialSum_eq_of_comp_eq
    (e : E →L[𝕜] F) (D : ℕ → E →L[𝕜] E) (W : ℕ → E →L[𝕜] F)
    (h : ∀ n, e.comp (D n) = W n) (N : ℕ) :
    e.comp (partialSum D N) = partialSum W N := by
  ext x
  simp only [partialSum, map_sum, sum_apply,
    ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro n hn
  exact congrArg (fun T : E →L[𝕜] F ↦ T x) (h n)
theorem comp_complement_eq_partialSum_of_shells
    (e : E →L[𝕜] F) (D : ℕ → E →L[𝕜] E) (W : ℕ → E →L[𝕜] F)
    (U : ℕ → Submodule 𝕜 E) [∀ N, (U N).HasOrthogonalProjection]
    (hshell : ∀ n, e.comp (D n) = W n)
    (htelescope : ∀ N, partialSum D N = 1 - (U N).starProjection) :
    ∀ N, e.comp (1 - (U N).starProjection) = partialSum W N := by
  intro N
  rw [← htelescope]
  exact comp_partialSum_eq_of_comp_eq e D W hshell N
theorem unitary_conjugacy_of_complement_product
    (e : E ≃ₗᵢ[𝕜] F) (P : E →L[𝕜] E) (Q : F →L[𝕜] F)
    (A : E →L[𝕜] F)
    (hPadj : P† = P) (hPidem : P.comp P = P)
    (hA : (e : E →L[𝕜] F).comp (1 - P) = A)
    (hprod : A.comp (A†) = 1 - Q) :
    ((e : E →L[𝕜] F).comp P).comp ((e : E →L[𝕜] F)†) = Q := by
  have hAadj : A† = (1 - P).comp ((e : E →L[𝕜] F)†) := by
    have h := congrArg (fun T : E →L[𝕜] F ↦ T†) hA
    simpa [adjoint_comp, map_sub, adjoint_one, hPadj] using h.symm
  have hPapply : ∀ x, P (P x) = P x := by
    intro x
    exact congrArg (fun T : E →L[𝕜] E ↦ T x) hPidem
  have hcompApply : ∀ x, (1 - P) ((1 - P) x) = (1 - P) x := by
    intro x
    simp [hPapply]
  ext y
  have hprodApply := congrArg (fun T : F →L[𝕜] F ↦ T y) hprod
  change A ((A†) y) = y - Q y at hprodApply
  rw [hAadj] at hprodApply
  change A ((1 - P) (((e : E →L[𝕜] F)†) y)) = y - Q y at hprodApply
  have hAApply : ∀ x, A x = e ((1 - P) x) := by
    intro x
    exact (congrArg (fun T : E →L[𝕜] F ↦ T x) hA).symm
  rw [hAApply, hcompApply] at hprodApply
  change e (P (((e : E →L[𝕜] F)†) y)) = Q y
  have heApply : e (((e : E →L[𝕜] F)†) y) = y := by
    rw [e.adjoint_eq_symm]
    exact e.apply_symm_apply y
  have hdecomp : e ((1 - P) (((e : E →L[𝕜] F)†) y)) =
      e (((e : E →L[𝕜] F)†) y) - e (P (((e : E →L[𝕜] F)†) y)) := by
    simp
  rw [hdecomp, heApply] at hprodApply
  exact sub_right_inj.mp hprodApply
theorem unitary_starProjection_conjugacy_of_projectionShells
    (e : E ≃ₗᵢ[𝕜] F) (W : ℕ → E →L[𝕜] F)
    (U : ℕ → Submodule 𝕜 E) (V : ℕ → Submodule 𝕜 F)
    [∀ n, (U n).HasOrthogonalProjection]
    [∀ n, (V n).HasOrthogonalProjection]
    (hU : Antitone U) (hV : Antitone V)
    (hU0 : U 0 = ⊤) (hV0 : V 0 = ⊤)
    (hInitial : ∀ n, ((W n)†).comp (W n) = Submodule.projectionShell U n)
    (hFinal : ∀ n, (W n).comp ((W n)†) = Submodule.projectionShell V n)
    (hUnitary : ∀ n, (e : E →L[𝕜] F).comp (Submodule.projectionShell U n) = W n) :
    ∀ N, ((e : E →L[𝕜] F).comp (U N).starProjection).comp
      ((e : E →L[𝕜] F)†) = (V N).starProjection := by
  intro N
  have hi := pairwiseInitialOrthogonal_of_projectionShells W U hU hInitial
  have hfiniteComplement : (e : E →L[𝕜] F).comp (1 - (U N).starProjection) =
      partialSum W N :=
    comp_complement_eq_partialSum_of_shells (e : E →L[𝕜] F)
      (Submodule.projectionShell U) W U hUnitary
      (Submodule.partialSum_projectionShell U hU0) N
  have hfiniteProduct : (partialSum W N).comp
      (partialSum (fun n ↦ (W n)†) N) = 1 - (V N).starProjection := by
    rw [partialSum_comp_adjoint_partialSum_eq W (Submodule.projectionShell V) hi hFinal,
      Submodule.partialSum_projectionShell V hV0]
  have hpartialAdjoint : (partialSum W N)† = partialSum (fun n ↦ (W n)†) N := by
    exact (partialSum_adjoint W N).symm
  apply unitary_conjugacy_of_complement_product e (U N).starProjection
    (V N).starProjection (partialSum W N)
  · exact (U N).starProjection_isSymmetric.clm_adjoint_eq
  · exact (U N).isIdempotentElem_starProjection
  · exact hfiniteComplement
  · rwa [hpartialAdjoint]
theorem unitaryCompletion_of_finite_relations
    (e : E ≃ₗᵢ[𝕜] F) (A : ℕ → E →L[𝕜] F) (S : E →L[𝕜] F)
    (U : ℕ → Submodule 𝕜 E) (V : ℕ → Submodule 𝕜 F)
    [∀ N, (U N).HasOrthogonalProjection]
    [∀ N, (V N).HasOrthogonalProjection]
    [(⨅ N, U N).HasOrthogonalProjection]
    [(⨅ N, V N).HasOrthogonalProjection]
    (hU : Antitone U) (hV : Antitone V)
    (hA : StronglyConverges A atTop S)
    (hfiniteComplement : ∀ N,
      (e : E →L[𝕜] F).comp (1 - (U N).starProjection) = A N)
    (hfiniteConjugacy : ∀ N,
      ((e : E →L[𝕜] F).comp (U N).starProjection).comp
        ((e : E →L[𝕜] F)†) = (V N).starProjection) :
    let P := (⨅ N, U N).starProjection
    let Q := (⨅ N, V N).starProjection
    let R := (e : E →L[𝕜] F).comp P
    (e : E →L[𝕜] F) = S + R ∧
      R = (e : E →L[𝕜] F).comp P ∧
      (R†).comp R = P ∧ R.comp (R†) = Q ∧
      R = (Q.comp R).comp P ∧
      (∀ x, x ∈ ⨅ N, U N ↔ e x ∈ ⨅ N, V N) := by
  dsimp only
  let P : E →L[𝕜] E := (⨅ N, U N).starProjection
  let Q : F →L[𝕜] F := (⨅ N, V N).starProjection
  let R : E →L[𝕜] F := (e : E →L[𝕜] F).comp P
  have hPlim := Submodule.stronglyConverges_starProjection_iInf U hU
  have hQlim := Submodule.stronglyConverges_starProjection_iInf V hV
  have hcompLimit : (e : E →L[𝕜] F).comp (1 - P) = S := by
    apply ext
    intro x
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    · exact ((StronglyConverges.const (ι := ℕ) (l := atTop)
        (1 : E →L[𝕜] E)).sub hPlim |>.comp_left (e : E →L[𝕜] F)) x
    · simpa [hfiniteComplement] using hA x
  have hconjLimit :
      ((e : E →L[𝕜] F).comp P).comp ((e : E →L[𝕜] F)†) = Q := by
    apply ext
    intro y
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ))
    · exact (hPlim.comp_left (e : E →L[𝕜] F) |>.comp_right
        ((e : E →L[𝕜] F)†)) y
    · apply Filter.Tendsto.congr'
        (h := by simpa [Q] using hQlim y)
      filter_upwards [] with N
      exact (congrArg (fun T : F →L[𝕜] F ↦ T y)
        (hfiniteConjugacy N)).symm
  have hPadj : P† = P := by
    exact (⨅ N, U N).starProjection_isSymmetric.clm_adjoint_eq
  have hQadj : Q† = Q := by
    exact (⨅ N, V N).starProjection_isSymmetric.clm_adjoint_eq
  have hPidem : P.comp P = P := (⨅ N, U N).isIdempotentElem_starProjection
  have hQidem : Q.comp Q = Q := (⨅ N, V N).isIdempotentElem_starProjection
  have hleft : (e : E →L[𝕜] F) = S + R := by
    apply ext
    intro x
    have hx := congrArg (fun T : E →L[𝕜] F ↦ T x) hcompLimit
    change e ((1 - P) x) = S x at hx
    calc
      e x = e ((1 - P) x + P x) := by simp
      _ = e ((1 - P) x) + e (P x) := map_add e _ _
      _ = S x + R x := by rw [hx]; rfl
      _ = (S + R) x := rfl
  have hPapply : ∀ x, P (P x) = P x := by
    intro x
    exact congrArg (fun T : E →L[𝕜] E ↦ T x) hPidem
  have hRadj : R† = P.comp ((e : E →L[𝕜] F)†) := by
    simp [R, adjoint_comp, hPadj]
  have hinitial : (R†).comp R = P := by
    ext x
    rw [hRadj]
    change P (((e : E →L[𝕜] F)†) (e (P x))) = P x
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    have he : (e.symm : F →L[𝕜] E) (e (P x)) = P x := by
      exact e.symm_apply_apply (P x)
    rw [he]
    exact hPapply x
  have hfinal : R.comp (R†) = Q := by
    ext y
    have hc := congrArg (fun T : F →L[𝕜] F ↦ T y) hconjLimit
    change e (P (((e : E →L[𝕜] F)†) y)) = Q y at hc
    rw [hRadj]
    change e (P (P (((e : E →L[𝕜] F)†) y))) = Q y
    rw [hPapply]
    exact hc
  have hsupport : R = (Q.comp R).comp P := by
    have hi : ∀ x, (R†) (R x) = P x := by
      intro x
      exact congrArg (fun T : E →L[𝕜] E ↦ T x) hinitial
    have hf : ∀ y, R ((R†) y) = Q y := by
      intro y
      exact congrArg (fun T : F →L[𝕜] F ↦ T y) hfinal
    ext x
    calc
      R x = R (P x) := by
        dsimp [R]
        rw [hPapply]
      _ = R ((R†) (R (P x))) := by rw [hi, hPapply]
      _ = Q (R (P x)) := hf _
      _ = ((Q.comp R).comp P) x := rfl
  have hmem : ∀ x, x ∈ ⨅ N, U N ↔ e x ∈ ⨅ N, V N := by
    intro x
    rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff]
    change P x = x ↔ Q (e x) = e x
    constructor
    · intro hx
      have hc := congrArg (fun T : F →L[𝕜] F ↦ T (e x)) hconjLimit
      simpa [P, Q, ContinuousLinearMap.comp_apply, hx] using hc.symm
    · intro hx
      have hc := congrArg (fun T : F →L[𝕜] F ↦ T (e x)) hconjLimit
      have : e (P x) = e x := by
        simpa [P, Q, ContinuousLinearMap.comp_apply, hx] using hc
      exact e.injective this
  exact ⟨hleft, rfl, hinitial, hfinal, hsupport, hmem⟩
theorem exists_strongSums_unitaryCompletion_of_projectionShells
    (e : E ≃ₗᵢ[𝕜] F) (W : ℕ → E →L[𝕜] F)
    (U : ℕ → Submodule 𝕜 E) (V : ℕ → Submodule 𝕜 F)
    [∀ n, (U n).HasOrthogonalProjection]
    [∀ n, (V n).HasOrthogonalProjection]
    [(⨅ n, U n).HasOrthogonalProjection]
    [(⨅ n, V n).HasOrthogonalProjection]
    (hU : Antitone U) (hV : Antitone V)
    (hU0 : U 0 = ⊤) (hV0 : V 0 = ⊤)
    (hInitial : ∀ n, ((W n)†).comp (W n) = Submodule.projectionShell U n)
    (hFinal : ∀ n, (W n).comp ((W n)†) = Submodule.projectionShell V n)
    (hUnitary : ∀ n, (e : E →L[𝕜] F).comp (Submodule.projectionShell U n) = W n) :
    ∃ S : E →L[𝕜] F, ∃ T : F →L[𝕜] E,
      StronglyConverges (partialSum W) atTop S ∧
      StronglyConverges (partialSum fun n ↦ (W n)†) atTop T ∧
      ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ T = S† ∧
      (S†).comp S = 1 - (⨅ n, U n).starProjection ∧
      S.comp (S†) = 1 - (⨅ n, V n).starProjection ∧
      (let P := (⨅ n, U n).starProjection
       let Q := (⨅ n, V n).starProjection
       let R := (e : E →L[𝕜] F).comp P
       (e : E →L[𝕜] F) = S + R ∧
         R = (e : E →L[𝕜] F).comp P ∧
         (R†).comp R = P ∧ R.comp (R†) = Q ∧
         R = (Q.comp R).comp P ∧
         (∀ x, x ∈ ⨅ n, U n ↔ e x ∈ ⨅ n, V n)) := by
  obtain ⟨S, T, hS, hT, hSnorm, hTnorm, hAdj, hProdU, hProdV⟩ :=
    exists_strongSums_of_projectionShells W U V hU hV hU0 hV0 hInitial hFinal
  have hfiniteComplement : ∀ N,
      (e : E →L[𝕜] F).comp (1 - (U N).starProjection) = partialSum W N :=
    comp_complement_eq_partialSum_of_shells (e : E →L[𝕜] F)
      (Submodule.projectionShell U) W U hUnitary
      (Submodule.partialSum_projectionShell U hU0)
  have hfiniteConjugacy : ∀ N,
      ((e : E →L[𝕜] F).comp (U N).starProjection).comp
        ((e : E →L[𝕜] F)†) = (V N).starProjection :=
    unitary_starProjection_conjugacy_of_projectionShells e W U V hU hV hU0 hV0
      hInitial hFinal hUnitary
  have hcompletion := unitaryCompletion_of_finite_relations e (partialSum W) S U V
    hU hV hS hfiniteComplement hfiniteConjugacy
  exact ⟨S, T, hS, hT, hSnorm, hTnorm, hAdj, hProdU, hProdV, hcompletion⟩
end ContinuousLinearMap
end
section
open Filter Topology
open scoped InnerProduct
namespace ContinuousLinearMap
variable {H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem apply_eq_zero_of_adjoint_comp_eq_one_sub_rankOne
    (S : H →L[ℂ] H) (b : H) (hb : ‖b‖ = 1)
    (hS : (S†).comp S = 1 - InnerProductSpace.rankOne ℂ b b) :
    S b = 0 := by
  have hnorm : ‖S b‖ ^ 2 = 0 := by
    rw [apply_norm_sq_eq_inner_adjoint_left, hS]
    simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hb]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
theorem adjoint_apply_eq_zero_of_comp_adjoint_eq_one_sub_rankOne
    (S : H →L[ℂ] H) (a : H) (ha : ‖a‖ = 1)
    (hS : S.comp (S†) = 1 - InnerProductSpace.rankOne ℂ a a) :
    (S†) a = 0 := by
  have hnorm : ‖(S†) a‖ ^ 2 = 0 := by
    rw [apply_norm_sq_eq_inner_adjoint_left, adjoint_adjoint, hS]
    simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, ha]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
theorem add_rankOne_mem_unitary
    (S : H →L[ℂ] H) (a b : H) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hInitial : (S†).comp S = 1 - InnerProductSpace.rankOne ℂ b b)
    (hFinal : S.comp (S†) = 1 - InnerProductSpace.rankOne ℂ a a) :
    S + InnerProductSpace.rankOne ℂ a b ∈ unitary (H →L[ℂ] H) ∧
      (S + InnerProductSpace.rankOne ℂ a b) b = a := by
  let V : H →L[ℂ] H := InnerProductSpace.rankOne ℂ a b
  let P : H →L[ℂ] H := InnerProductSpace.rankOne ℂ b b
  let Q : H →L[ℂ] H := InnerProductSpace.rankOne ℂ a a
  have hSb : S b = 0 :=
    apply_eq_zero_of_adjoint_comp_eq_one_sub_rankOne S b hb hInitial
  have hSa : (S†) a = 0 :=
    adjoint_apply_eq_zero_of_comp_adjoint_eq_one_sub_rankOne S a ha hFinal
  have hVstar : V† = InnerProductSpace.rankOne ℂ b a := by
    simpa [V] using InnerProductSpace.adjoint_rankOne a b
  have hSVstar : S.comp (V†) = 0 := by
    rw [hVstar, InnerProductSpace.comp_rankOne, hSb]
    simp
  have hVstarS : (V†).comp S = 0 := by
    rw [hVstar, InnerProductSpace.rankOne_comp, hSa]
    simp
  have hSstarV : (S†).comp V = 0 := by
    dsimp [V]
    rw [InnerProductSpace.comp_rankOne, hSa]
    simp
  have hVSstar : V.comp (S†) = 0 := by
    dsimp [V]
    rw [InnerProductSpace.rankOne_comp, adjoint_adjoint, hSb]
    simp
  have hVstarV : (V†).comp V = P := by
    ext x
    simp [V, P, InnerProductSpace.rankOne_apply,
      InnerProductSpace.adjoint_rankOne, ha]
  have hVVstar : V.comp (V†) = Q := by
    ext x
    simp [V, Q, InnerProductSpace.rankOne_apply,
      InnerProductSpace.adjoint_rankOne, hb]
  constructor
  · rw [Unitary.mem_iff]
    constructor
    · change (S + V)† * (S + V) = 1
      rw [map_add]
      calc
        (S† + V†) * (S + V) =
            ((S†).comp S + (S†).comp V) +
              ((V†).comp S + (V†).comp V) := by
          ext x
          simp [ContinuousLinearMap.mul_apply]
        _ = 1 := by
          rw [hInitial, hSstarV, hVstarS, hVstarV]
          simp [P]
    · change (S + V) * (S + V)† = 1
      rw [map_add]
      calc
        (S + V) * (S† + V†) =
            (S.comp (S†) + S.comp (V†)) +
              (V.comp (S†) + V.comp (V†)) := by
          ext x
          simp [ContinuousLinearMap.mul_apply]
        _ = 1 := by
          rw [hFinal, hSVstar, hVSstar, hVVstar]
          simp [Q]
  · change S b + V b = a
    rw [hSb]
    simp [V, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, hb]
theorem StronglyConverges.comp_projectionShell_eq
    (W : ℕ → H →L[ℂ] H) (U : ℕ → Submodule ℂ H)
    [∀ n, (U n).HasOrthogonalProjection]
    (hU : Antitone U)
    (hInitial : ∀ n, ((W n)†).comp (W n) = Submodule.projectionShell U n)
    (S : H →L[ℂ] H) (hS : StronglyConverges (partialSum W) atTop S)
    (n : ℕ) :
    S.comp (Submodule.projectionShell U n) = W n := by
  have horth := pairwiseInitialOrthogonal_of_projectionShells W U hU hInitial
  have hsupport : (W n).comp (Submodule.projectionShell U n) = W n :=
    comp_projection_eq_self_of_adjoint_comp_self_eq
      (W n) (Submodule.projectionShell U n)
      (Submodule.projectionShell_adjoint U n)
      (Submodule.projectionShell_idempotent U hU n) (hInitial n)
  have hpartial {N : ℕ} (hN : n < N) :
      (partialSum W N).comp (Submodule.projectionShell U n) = W n := by
    rw [partialSum, finsetSum_comp, Finset.sum_eq_single n]
    · exact hsupport
    · intro m hm hmn
      calc
        (W m).comp (Submodule.projectionShell U n) =
            ((W m).comp ((W n)†)).comp (W n) := by
          rw [← hInitial n]
          rfl
        _ = 0 := by rw [horth hmn]; simp
    · intro hnmem
      exact (hnmem (Finset.mem_range.mpr hN)).elim
  apply ContinuousLinearMap.ext
  intro x
  apply tendsto_nhds_unique ((hS.comp_right (Submodule.projectionShell U n)) x)
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  exact Filter.eventually_atTop.2 ⟨n + 1, fun N hN ↦
    congrArg (fun T : H →L[ℂ] H ↦ T x)
      (hpartial (Nat.lt_of_succ_le hN)).symm⟩
theorem eq_one_of_comp_projectionShell_eq_self_of_rankOne_iInf
    (L : H →L[ℂ] H) (U : ℕ → Submodule ℂ H)
    [∀ n, (U n).HasOrthogonalProjection]
    [(⨅ n, U n).HasOrthogonalProjection]
    (hU : Antitone U) (hU0 : U 0 = ⊤)
    (b : H) (hb : ‖b‖ = 1)
    (hUinf : (⨅ n, U n).starProjection =
      InnerProductSpace.rankOne ℂ b b)
    (hShell : ∀ n, L.comp (Submodule.projectionShell U n) =
      Submodule.projectionShell U n)
    (hLb : L b = b) :
    L = 1 := by
  let P : H →L[ℂ] H := (⨅ n, U n).starProjection
  have hComplement : StronglyConverges
      (fun n ↦ 1 - (U n).starProjection) atTop (1 - P) :=
    (StronglyConverges.const (ι := ℕ) (l := atTop) (1 : H →L[ℂ] H)).sub
      (Submodule.stronglyConverges_starProjection_iInf U hU)
  have hFinite (N : ℕ) :
      L.comp (1 - (U N).starProjection) = 1 - (U N).starProjection := by
    rw [← Submodule.partialSum_projectionShell U hU0]
    exact comp_partialSum_eq_of_comp_eq L
      (Submodule.projectionShell U) (Submodule.projectionShell U) hShell N
  apply ContinuousLinearMap.ext
  intro x
  have hComplementFixed : L ((1 - P) x) = (1 - P) x := by
    apply tendsto_nhds_unique ((hComplement.comp_left L) x)
    refine (hComplement x).congr' ?_
    filter_upwards [] with N
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) (hFinite N).symm
  have hDefectFixed : L (P x) = P x := by
    change L ((⨅ n, U n).starProjection x) =
      (⨅ n, U n).starProjection x
    rw [hUinf]
    simp [InnerProductSpace.rankOne_apply, hLb]
  calc
    L x = L ((1 - P) x + P x) := by simp
    _ = L ((1 - P) x) + L (P x) := map_add L _ _
    _ = (1 - P) x + P x := by rw [hComplementFixed, hDefectFixed]
    _ = x := by simp
theorem exists_rankOneCompletion_of_projectionShells
    (W : ℕ → H →L[ℂ] H)
    (U V : ℕ → Submodule ℂ H)
    [∀ n, (U n).HasOrthogonalProjection]
    [∀ n, (V n).HasOrthogonalProjection]
    [(⨅ n, U n).HasOrthogonalProjection]
    [(⨅ n, V n).HasOrthogonalProjection]
    (hU : Antitone U) (hV : Antitone V)
    (hU0 : U 0 = ⊤) (hV0 : V 0 = ⊤)
    (hInitial : ∀ n, ((W n)†).comp (W n) = Submodule.projectionShell U n)
    (hFinal : ∀ n, (W n).comp ((W n)†) = Submodule.projectionShell V n)
    (a b : H) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hUinf : (⨅ n, U n).starProjection = InnerProductSpace.rankOne ℂ b b)
    (hVinf : (⨅ n, V n).starProjection = InnerProductSpace.rankOne ℂ a a) :
    ∃ S : H →L[ℂ] H,
      StronglyConverges (partialSum W) atTop S ∧
      (S + InnerProductSpace.rankOne ℂ a b) ∈ unitary (H →L[ℂ] H) ∧
      (S + InnerProductSpace.rankOne ℂ a b) b = a ∧
      ∀ n, (S + InnerProductSpace.rankOne ℂ a b).comp
        (Submodule.projectionShell U n) = W n := by
  obtain ⟨S, _, hS, _, _, _, _, hProdU, hProdV⟩ :=
    exists_strongSums_of_projectionShells
      W U V hU hV hU0 hV0 hInitial hFinal
  have hInitialS : (S†).comp S =
      1 - InnerProductSpace.rankOne ℂ b b := by
    simpa [hUinf] using hProdU
  have hFinalS : S.comp (S†) =
      1 - InnerProductSpace.rankOne ℂ a a := by
    simpa [hVinf] using hProdV
  obtain ⟨hunitary, hmap⟩ :=
    add_rankOne_mem_unitary S a b ha hb hInitialS hFinalS
  refine ⟨S, hS, hunitary, hmap, ?_⟩
  intro n
  have hSshell := StronglyConverges.comp_projectionShell_eq
    W U hU hInitial S hS n
  have hbmem : b ∈ ⨅ k, U k := by
    apply (⨅ k, U k).starProjection_eq_self_iff.mp
    rw [hUinf]
    simp [InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, hb]
  have hbshell : Submodule.projectionShell U n b = 0 := by
    have hball : ∀ k, b ∈ U k := (Submodule.mem_iInf U).mp hbmem
    have hbn : b ∈ U n := hball n
    have hbnext : b ∈ U (n + 1) := hball (n + 1)
    simp [Submodule.projectionShell,
      Submodule.starProjection_eq_self_iff.mpr hbn,
      Submodule.starProjection_eq_self_iff.mpr hbnext]
  have hrank : (InnerProductSpace.rankOne ℂ a b).comp
      (Submodule.projectionShell U n) = 0 := by
    rw [InnerProductSpace.rankOne_comp,
      Submodule.projectionShell_adjoint, hbshell]
    simp
  rw [add_comp, hSshell, hrank, add_zero]
end ContinuousLinearMap
end
section
open scoped ENNReal lp InnerProduct
namespace MX.I
universe u v
variable {I : Type u} {H : I → Type v}
variable [DecidableEq I]
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]
noncomputable def coordinateEmbedding (i : I) : H i →L[ℂ] HilbertSum H :=
  by
    classical
    exact lp.singleContinuousLinearMap ℂ H 2 i
@[simp]
theorem coordinateEmbedding_apply (i : I) (x : H i) :
    coordinateEmbedding i x = lp.single 2 i x :=
  by
    classical
    rfl
noncomputable def coordinateProjection (i : I) : HilbertSum H →L[ℂ] H i :=
  lp.evalCLM ℂ H 2 i
@[simp]
theorem coordinateProjection_apply (i : I) (x : HilbertSum H) :
    coordinateProjection i x = x i :=
  rfl
theorem norm_coordinateEmbedding (i : I) (x : H i) :
    ‖coordinateEmbedding i x‖ = ‖x‖ := by
  classical
  exact lp.norm_single (p := 2) (by norm_num) i x
theorem inner_coordinateEmbedding_eq_zero {i j : I} (hij : i ≠ j)
    (x : H i) (y : H j) :
    inner ℂ (coordinateEmbedding i x) (coordinateEmbedding j y) = 0 := by
  classical
  rw [coordinateEmbedding_apply, lp.inner_single_left]
  simp [lp.coeFn_single, hij]
noncomputable def interblockRankOne (i j : I) (a : H i) (b : H j) :
    HilbertSum H →L[ℂ] HilbertSum H :=
  InnerProductSpace.rankOne ℂ (coordinateEmbedding i a) (coordinateEmbedding j b)
theorem interblockRankOne_apply_source (i j : I) (a : H i) (b : H j)
    (hb : ‖b‖ = 1) :
    interblockRankOne i j a b (coordinateEmbedding j b) =
      coordinateEmbedding i a := by
  have hnorm : ‖coordinateEmbedding j b‖ = 1 := by
    simpa [norm_coordinateEmbedding] using hb
  simpa [interblockRankOne] using
    (rankOne_apply_smul_source (coordinateEmbedding i a)
      (coordinateEmbedding j b) hnorm (1 : ℂ))
theorem interblockRankOne_apply_other (i j k : I) (hkj : k ≠ j)
    (a : H i) (b : H j) (x : H k) :
    interblockRankOne i j a b (coordinateEmbedding k x) = 0 := by
  apply rankOne_apply_eq_zero_of_inner_eq_zero
  exact inner_coordinateEmbedding_eq_zero hkj.symm b x
end MX.I
end
section
open scoped ENNReal lp InnerProduct
namespace MX.A
universe u v w
variable {A : Type u} [CStarAlgebra A]
variable {I : Type v} {H : I → Type w}
variable [DecidableEq I]
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)] [∀ i, Nontrivial (H i)]
open MX.I
noncomputable def atomicBlock (T : HilbertSum H →L[ℂ] HilbertSum H)
    (i j : I) : H i →L[ℂ] H j :=
  (coordinateProjection j).comp (T.comp (coordinateEmbedding i))
@[simp]
theorem atomicBlock_apply (T : HilbertSum H →L[ℂ] HilbertSum H)
    (i j : I) (x : H i) :
    atomicBlock T i j x = T (coordinateEmbedding i x) j :=
  rfl
theorem intertwines_atomicBlock_of_inCommutant
    (pi : ∀ i, Representation A (H i))
    (T : HilbertSum H →L[ℂ] HilbertSum H)
    (hT : StarAlgHom.InCommutant (atomicRepresentation pi) T)
    (i j : I) :
    StarAlgHom.Intertwines (pi i) (pi j) (atomicBlock T i j) := by
  intro a
  apply ContinuousLinearMap.ext
  intro x
  have hcomm := congrArg
    (fun R : HilbertSum H →L[ℂ] HilbertSum H ↦ R (coordinateEmbedding i x))
    (hT a).eq
  have hcoord := congrArg (fun y : HilbertSum H ↦ y j) hcomm
  simpa [atomicBlock, ContinuousLinearMap.comp_apply,
    coordinateEmbedding_apply] using hcoord
theorem eq_algebraMap_of_atomic_of_links
    (pi : ∀ i, Representation A (H i))
    (hirr : ∀ i, StarAlgHom.IsIrreducible (pi i))
    (hno : ∀ ⦃i j : I⦄, i ≠ j → ∀ U : H i ≃ₗᵢ[ℂ] H j,
      ¬ StarAlgHom.Intertwines (pi i) (pi j) (U : H i →L[ℂ] H j))
    (o : I) (xi : ∀ i, H i) (hxi : ∀ i, ‖xi i‖ = 1)
    (L : I → HilbertSum H →L[ℂ] HilbertSum H)
    (hL : ∀ i, L i (coordinateEmbedding i (xi i)) =
      coordinateEmbedding o (xi o))
    (T : HilbertSum H →L[ℂ] HilbertSum H)
    (hTsource : StarAlgHom.InCommutant (atomicRepresentation pi) T)
    (hTlink : ∀ i, Commute T (L i)) :
    ∃ z : ℂ, T = algebraMap ℂ (HilbertSum H →L[ℂ] HilbertSum H) z := by
  have hblocks (i : I) : ∃ z : ℂ,
      atomicBlock T i i = algebraMap ℂ (H i →L[ℂ] H i) z := by
    apply StarAlgHom.eq_algebraMap_of_irreducible (pi i) (hirr i)
    intro a
    exact intertwines_atomicBlock_of_inCommutant pi T hTsource i i a
  choose z hz using hblocks
  have hoff {i j : I} (hij : i ≠ j) : atomicBlock T i j = 0 := by
    exact (intertwines_atomicBlock_of_inCommutant pi T hTsource i j).eq_zero_of_no_unitary
      (hirr i) (hirr j) (hno hij)
  have hsingle (i : I) (x : H i) :
      T (coordinateEmbedding i x) = coordinateEmbedding i (z i • x) := by
    apply lp.ext
    funext j
    by_cases hji : j = i
    · subst j
      have h := congrArg (fun R : H i →L[ℂ] H i ↦ R x) (hz i)
      simpa [atomicBlock, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.algebraMap_apply] using h
    · have h := congrArg (fun R : H i →L[ℂ] H j ↦ R x) (hoff (Ne.symm hji))
      simpa [atomicBlock, ContinuousLinearMap.comp_apply,
        coordinateEmbedding_apply, hji] using h
  have hzi (i : I) : z i = z o := by
    have hcomm := congrArg
      (fun R : HilbertSum H →L[ℂ] HilbertSum H ↦
        R (coordinateEmbedding i (xi i))) (hTlink i).eq
    change T (L i (coordinateEmbedding i (xi i))) =
      L i (T (coordinateEmbedding i (xi i))) at hcomm
    rw [hL, hsingle, hsingle,
      map_smul (coordinateEmbedding o) (z o) (xi o),
      map_smul (coordinateEmbedding i) (z i) (xi i),
      map_smul (L i) (z i) (coordinateEmbedding i (xi i)), hL] at hcomm
    have hcoord := congrArg (fun y : HilbertSum H ↦ y o) hcomm
    have hxine : xi o ≠ 0 := norm_ne_zero_iff.mp (by rw [hxi]; exact one_ne_zero)
    apply smul_left_injective ℂ hxine
    simpa [coordinateEmbedding_apply] using hcoord.symm
  refine ⟨z o, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have hxsum : HasSum (fun i ↦ coordinateEmbedding i (x i)) x := by
    simpa [coordinateEmbedding_apply] using
      (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x)
  have hTsum : HasSum (fun i ↦ T (coordinateEmbedding i (x i))) (T x) :=
    hxsum.mapL T
  have hzsum : HasSum (fun i ↦ z o • coordinateEmbedding i (x i)) (z o • x) :=
    hxsum.const_smul (z o)
  have hterms : (fun i ↦ T (coordinateEmbedding i (x i))) =
      (fun i ↦ z o • coordinateEmbedding i (x i)) := by
    funext i
    rw [hsingle, hzi]
    exact map_smul (coordinateEmbedding i) (z o) (x i)
  have hTsum' : HasSum (fun i ↦ z o • coordinateEmbedding i (x i)) (T x) :=
    hTsum.congr_fun fun i ↦ (congrFun hterms i).symm
  have heq : T x = z o • x := hTsum'.unique hzsum
  simpa [ContinuousLinearMap.algebraMap_apply] using heq
theorem StarAlgHom.isIrreducible_of_commutant_eq_algebraMap
    {B K : Type*} [CStarAlgebra B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K] (rho : B →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hscalar : ∀ T : K →L[ℂ] K, StarAlgHom.InCommutant rho T →
      ∃ z : ℂ, T = algebraMap ℂ (K →L[ℂ] K) z) :
    StarAlgHom.IsIrreducible rho := by
  intro M hMclosed hMreduces
  letI : IsClosed (M : Set K) := hMclosed
  letI : CompleteSpace M := inferInstance
  letI : M.HasOrthogonalProjection := inferInstance
  let P : K →L[ℂ] K := M.starProjection
  have hPcomm : StarAlgHom.InCommutant rho P := by
    intro b
    change P.comp (rho b) = (rho b).comp P
    exact Submodule.Reduces.starProjection_commute (hMreduces b)
  obtain ⟨z, hz⟩ := hscalar P hPcomm
  by_cases hM : M = ⊥
  · exact Or.inl hM
  right
  obtain ⟨x, hxM, hxne⟩ := M.ne_bot_iff.mp hM
  have hPx : P x = x := by
    exact M.starProjection_eq_self_iff.mpr hxM
  have hzapply : P x = z • x := by
    simpa [ContinuousLinearMap.algebraMap_apply] using
      congrArg (fun T : K →L[ℂ] K ↦ T x) hz
  have hzx : z • x = (1 : ℂ) • x := by
    rw [← hzapply, hPx, one_smul]
  have hzone : z = 1 := smul_left_injective ℂ hxne hzx
  rw [← M.range_starProjection, show M.starProjection = 1 by simpa [P, hz, hzone]]
  exact LinearMap.range_eq_top.mpr fun y ↦ ⟨y, rfl⟩
end MX.A
end
section
namespace MX.A
universe u v
variable {A : Type u} [Semiring A] [Algebra ℂ A] [Star A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
theorem map_mem_orthogonal_of_adjoint_mem (T : H →L[ℂ] H)
    (K : Submodule ℂ H)
    (hK : ∀ y : H, y ∈ K → ContinuousLinearMap.adjoint T y ∈ K)
    {x : H} (hx : x ∈ Kᗮ) : T x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact Submodule.inner_right_of_mem_orthogonal (hK y hy) hx
noncomputable def orbitLinearMap (pi : Representation A H) (eta : H) : A →ₗ[ℂ] H where
  toFun a := pi a eta
  map_add' a b := by simp
  map_smul' c a := by simp
noncomputable def cyclicSubspace (pi : Representation A H) (eta : H) : Submodule ℂ H :=
  (LinearMap.range (orbitLinearMap pi eta)).topologicalClosure
theorem isClosed_cyclicSubspace (pi : Representation A H) (eta : H) :
    IsClosed (cyclicSubspace pi eta : Set H) :=
  by simpa [cyclicSubspace] using
    Submodule.isClosed_topologicalClosure (LinearMap.range (orbitLinearMap pi eta))
theorem self_mem_cyclicSubspace (pi : Representation A H) (eta : H) :
    eta ∈ cyclicSubspace pi eta := by
  apply Submodule.le_topologicalClosure
  refine ⟨1, ?_⟩
  simp [orbitLinearMap]
theorem map_mem_cyclicSubspace (pi : Representation A H) (eta : H)
    (a : A) {x : H} (hx : x ∈ cyclicSubspace pi eta) :
    pi a x ∈ cyclicSubspace pi eta := by
  have hx' : x ∈ closure (Set.range (orbitLinearMap pi eta)) := by
    change x ∈ (cyclicSubspace pi eta : Set H) at hx
    rw [cyclicSubspace, Submodule.topologicalClosure_coe,
      LinearMap.coe_range] at hx
    exact hx
  have hout : pi a x ∈ closure (Set.range (orbitLinearMap pi eta)) := by
    apply map_mem_closure (pi a).continuous hx'
    intro y hy
    obtain ⟨b, rfl⟩ := hy
    refine ⟨a * b, ?_⟩
    simp [orbitLinearMap]
  change pi a x ∈ (cyclicSubspace pi eta : Set H)
  rw [cyclicSubspace, Submodule.topologicalClosure_coe,
    LinearMap.coe_range]
  exact hout
theorem adjoint_mem_cyclicSubspace (pi : Representation A H) (eta : H)
    (a : A) {x : H} (hx : x ∈ cyclicSubspace pi eta) :
    ContinuousLinearMap.adjoint (pi a) x ∈ cyclicSubspace pi eta := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star pi]
  exact map_mem_cyclicSubspace pi eta (star a) hx
theorem reduces_cyclicSubspace (pi : Representation A H) (eta : H) :
    pi.Reduces (cyclicSubspace pi eta) := by
  refine ⟨isClosed_cyclicSubspace pi eta, ?_⟩
  intro a x hx
  exact ⟨map_mem_cyclicSubspace pi eta a hx,
    adjoint_mem_cyclicSubspace pi eta a hx⟩
theorem starProjection_commutes_of_reduces (pi : Representation A H)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hK : pi.Reduces K)
    (a : A) :
    K.starProjection * pi a = pi a * K.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  change K.starProjection (pi a x) = pi a (K.starProjection x)
  apply K.eq_starProjection_of_mem_orthogonal'
  · exact (hK.2 a (K.starProjection x) (K.starProjection_apply_mem x)).1
  · apply map_mem_orthogonal_of_adjoint_mem (pi a) K
      (fun y hy ↦ (hK.2 a y hy).2)
    exact K.sub_starProjection_mem_orthogonal x
  · simp
theorem cyclicSubspace_eq_top_of_isIrreducible (pi : Representation A H)
    (hirr : pi.IsIrreducible) {eta : H} (heta : eta ≠ 0) :
    cyclicSubspace pi eta = ⊤ := by
  rcases hirr.2 (cyclicSubspace pi eta) (reduces_cyclicSubspace pi eta) with hbot | htop
  · exfalso
    apply heta
    have hmem := self_mem_cyclicSubspace pi eta
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · exact htop
def IsCyclicVector (pi : Representation A H) (eta : H) : Prop :=
  cyclicSubspace pi eta = ⊤
theorem isCyclicVector_of_isIrreducible (pi : Representation A H)
    (hirr : pi.IsIrreducible) {eta : H} (heta : eta ≠ 0) :
    pi.IsCyclicVector eta :=
  cyclicSubspace_eq_top_of_isIrreducible pi hirr heta
end Representation
end MX.A
end
section
open Set
open scoped ComplexOrder
namespace MX.C
universe u
def stateSpace (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Set (A →L[ℂ] ℂ) :=
  {phi | (∀ a : A, 0 ≤ a → 0 ≤ phi a) ∧ phi 1 = 1}
def positiveLinearMapOfMemStateSpace
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) : A →ₚ[ℂ] ℂ where
  toLinearMap := phi.toLinearMap
  monotone' := by
    intro a b hab
    apply sub_nonneg.mp
    change 0 ≤ phi b - phi a
    rw [← map_sub]
    exact hphi.1 (b - a) (sub_nonneg.mpr hab)
@[simp]
theorem positiveLinearMapOfMemStateSpace_apply
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) (a : A) :
    positiveLinearMapOfMemStateSpace phi hphi a = phi a :=
  rfl
@[simp]
theorem positiveLinearMapOfMemStateSpace_one
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    positiveLinearMapOfMemStateSpace phi hphi 1 = 1 :=
  hphi.2
def IsPureState (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (phi : A →L[ℂ] ℂ) : Prop :=
  phi ∈ (stateSpace A).extremePoints ℝ
def IsSimpleCStarAlgebra (A : Type u) [CStarAlgebra A] : Prop :=
  Nontrivial A ∧
    ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤
def KishimotoOzawaSakaiProperty : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A],
    IsSimpleCStarAlgebra A →
    ∀ (phi psi : A →L[ℂ] ℂ), IsPureState A phi → IsPureState A psi →
      ∃ alpha : A ≃⋆ₐ[ℂ] A,
        (∀ a : A, phi (alpha a) = psi a) ∧
        ∀ (F : Finset A) (epsilon : ℝ), 0 < epsilon →
          ∃ v : unitary A, ∀ a ∈ F,
            ‖alpha a - (v : A) * a * star (v : A)‖ < epsilon
end MX.C
end
section
open Set
open scoped ComplexOrder Convex
namespace MX.C
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
theorem continuousLinearMap_eq_zero_of_nonnegative_of_one_eq_zero
    (rho : A →L[ℂ] ℂ) (hrho : ∀ a : A, 0 ≤ a → 0 ≤ rho a)
    (hrho_one : rho 1 = 0) : rho = 0 := by
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ rho.toLinearMap hrho
  have hf_one : f 1 = 0 := hrho_one
  have hf_zero_of_nonneg (a : A) (ha : 0 ≤ a) : f a = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm
    · simpa [hf_one] using f.norm_apply_le_of_nonneg a ha
    · exact norm_nonneg _
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨x, hx_nonneg, -, ha⟩ := CStarAlgebra.exists_sum_four_nonneg a
  change f a = 0
  rw [ha, map_sum]
  simp [hf_zero_of_nonneg, hx_nonneg]
theorem eq_smul_of_pureState_of_nonnegative_le
    (phi rho : A →L[ℂ] ℂ) (hphi : IsPureState A phi)
    (hrho : ∀ a : A, 0 ≤ a → 0 ≤ rho a)
    (hle : ∀ a : A, 0 ≤ a → rho a ≤ phi a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ rho = t • phi := by
  rw [IsPureState, mem_extremePoints_iff_left] at hphi
  obtain ⟨t, ht, ht_eq⟩ := RCLike.nonneg_iff_exists_ofReal.mp
    (hrho 1 (by simpa using star_mul_self_nonneg (1 : A)))
  have ht_le_one : t ≤ 1 := by
    have h := hle 1 (by simpa using star_mul_self_nonneg (1 : A))
    rw [hphi.1.2] at h
    have hre := (RCLike.nonneg_iff.mp (sub_nonneg.mpr h)).1
    have ht_re : (rho 1).re = t := by
      simpa using congrArg Complex.re ht_eq.symm
    simpa [ht_re] using hre
  by_cases ht_zero : t = 0
  · refine ⟨t, ht, ht_le_one, ?_⟩
    have hrho_one : rho 1 = 0 := by simpa [ht_zero] using ht_eq.symm
    rw [continuousLinearMap_eq_zero_of_nonnegative_of_one_eq_zero rho hrho hrho_one,
      ht_zero]
    exact (zero_smul ℝ phi).symm
  by_cases ht_one : t = 1
  · refine ⟨t, ht, ht_le_one, ?_⟩
    have hdiff_nonneg : ∀ a : A, 0 ≤ a → 0 ≤ (phi - rho) a := by
      intro a ha
      simpa using sub_nonneg.mpr (hle a ha)
    have hdiff_one : (phi - rho) 1 = 0 := by
      simp [hphi.1.2, ← ht_eq, ht_one]
    have hdiff := continuousLinearMap_eq_zero_of_nonnegative_of_one_eq_zero
      (phi - rho) hdiff_nonneg hdiff_one
    rw [ht_one, one_smul]
    exact (sub_eq_zero.mp hdiff).symm
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_zero)
  have ht_lt_one : t < 1 := lt_of_le_of_ne ht_le_one ht_one
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
  have hsubC : (1 - (t : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm ht_one)
  let psi : A →L[ℂ] ℂ := t⁻¹ • rho
  let chi : A →L[ℂ] ℂ := (1 - t)⁻¹ • (phi - rho)
  have hpsi : psi ∈ stateSpace A := by
    constructor
    · intro a ha
      dsimp [psi]
      exact smul_nonneg (inv_nonneg.mpr ht.le) (hrho a ha)
    · dsimp [psi]
      rw [ContinuousLinearMap.smul_apply, ← ht_eq]
      simpa [ht_pos.ne']
  have hchi : chi ∈ stateSpace A := by
    constructor
    · intro a ha
      dsimp [chi]
      exact smul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht_le_one))
        (sub_nonneg.mpr (hle a ha))
    · dsimp [chi]
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        hphi.1.2, ← ht_eq]
      rw [Complex.real_smul]
      push_cast
      exact inv_mul_cancel₀ hsubC
  have hsegment : phi ∈ openSegment ℝ psi chi := by
    refine ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt_one, by ring, ?_⟩
    apply ContinuousLinearMap.ext
    intro a
    dsimp [psi, chi]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply]
    simp only [Complex.real_smul]
    push_cast
    simp [htC, hsubC]
  have hpsi_eq : psi = phi := hphi.2 psi hpsi chi hchi hsegment
  refine ⟨t, ht, ht_le_one, ?_⟩
  calc
    rho = t • psi := by
      apply ContinuousLinearMap.ext
      intro a
      dsimp [psi]
      simp [ht_pos.ne']
    _ = t • phi := congrArg (t • ·) hpsi_eq
end MX.C
end
section
namespace LinearMap
variable {𝕜 A H K : Type*}
variable [RCLike 𝕜]
variable [AddCommGroup A] [Module 𝕜 A]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
theorem ker_eq_of_inner_eq (p : A →ₗ[𝕜] H) (q : A →ₗ[𝕜] K)
    (hinner : ∀ a b, inner 𝕜 (p a) (p b) = inner 𝕜 (q a) (q b)) :
    LinearMap.ker p = LinearMap.ker q := by
  ext a
  simp only [LinearMap.mem_ker]
  constructor
  · intro ha
    apply (inner_self_eq_zero (𝕜 := 𝕜) (E := K)).mp
    rw [← hinner, ha, inner_zero_left]
  · intro ha
    apply (inner_self_eq_zero (𝕜 := 𝕜) (E := H)).mp
    rw [hinner, ha, inner_zero_left]
noncomputable def rangeEquivOfInnerEq (p : A →ₗ[𝕜] H) (q : A →ₗ[𝕜] K)
    (hinner : ∀ a b, inner 𝕜 (p a) (p b) = inner 𝕜 (q a) (q b)) :
  LinearMap.range p ≃ₗ[𝕜] LinearMap.range q :=
  p.quotKerEquivRange.symm.trans <|
    (Submodule.quotEquivOfEq (LinearMap.ker p) (LinearMap.ker q)
      (ker_eq_of_inner_eq p q hinner)).trans q.quotKerEquivRange
@[simp]
theorem rangeEquivOfInnerEq_apply (p : A →ₗ[𝕜] H) (q : A →ₗ[𝕜] K)
    (hinner : ∀ a b, inner 𝕜 (p a) (p b) = inner 𝕜 (q a) (q b)) (a : A) :
    rangeEquivOfInnerEq p q hinner
      ⟨p a, LinearMap.mem_range_self p a⟩ =
      ⟨q a, LinearMap.mem_range_self q a⟩ := by
  apply Subtype.ext
  simp [rangeEquivOfInnerEq]
private theorem rangeEquiv_norm (p : A →ₗ[𝕜] H) (q : A →ₗ[𝕜] K)
    (hinner : ∀ a b, inner 𝕜 (p a) (p b) = inner 𝕜 (q a) (q b))
    (x : LinearMap.range p) :
    ‖rangeEquivOfInnerEq p q hinner x‖ = ‖x‖ := by
  obtain ⟨a, ha⟩ := x.prop
  have hx : x = ⟨p a, LinearMap.mem_range_self p a⟩ :=
    Subtype.ext ha.symm
  rw [hx, rangeEquivOfInnerEq_apply]
  change ‖q a‖ = ‖p a‖
  rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜) (q a),
    norm_eq_sqrt_re_inner (𝕜 := 𝕜) (p a), ← hinner]
theorem existsUnique_linearIsometryEquiv_of_inner_eq
    (p : A →ₗ[𝕜] H) (q : A →ₗ[𝕜] K)
    (hp : DenseRange p) (hq : DenseRange q)
    (hinner : ∀ a b, inner 𝕜 (p a) (p b) = inner 𝕜 (q a) (q b)) :
    ∃! W : H ≃ₗᵢ[𝕜] K, ∀ a, W (p a) = q a := by
  let f := rangeEquivOfInnerEq p q hinner
  let W : H ≃ₗᵢ[𝕜] K := f.extendOfIsometry
    (LinearMap.range p).subtype (LinearMap.range q).subtype
    hp.denseRange_val hq.denseRange_val (rangeEquiv_norm p q hinner)
  have hW : ∀ a, W (p a) = q a := by
    intro a
    simpa [W, f] using LinearEquiv.extendOfIsometry_eq f
      (LinearMap.range p).subtype (LinearMap.range q).subtype
      hp.denseRange_val hq.denseRange_val (rangeEquiv_norm p q hinner)
      ⟨p a, LinearMap.mem_range_self p a⟩
  refine ⟨W, hW, ?_⟩
  intro W' hW'
  apply LinearIsometryEquiv.ext
  intro x
  exact hp.induction_on x (isClosed_eq W'.continuous W.continuous) fun a ↦ by
    rw [hW, hW']
end LinearMap
end
section
open scoped InnerProduct
namespace StarAlgHom
variable {A H K : Type*}
variable [CStarAlgebra A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
theorem existsUnique_pointedCyclicTransport
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (ξ : H) (η : K)
    (hπ : DenseRange (orbitMap π ξ)) (hσ : DenseRange (orbitMap σ η))
    (hstate : ∀ a, inner ℂ ξ (π a ξ) = inner ℂ η (σ a η)) :
    ∃! W : H ≃ₗᵢ[ℂ] K,
      (∀ a, W (π a ξ) = σ a η) ∧
      W ξ = η ∧
      ∀ a, (W : H →L[ℂ] K).comp (π a) = (σ a).comp (W : H →L[ℂ] K) := by
  have hgram : ∀ a b, inner ℂ ((orbitMap π ξ) a) ((orbitMap π ξ) b) =
      inner ℂ ((orbitMap σ η) a) ((orbitMap σ η) b) := by
    intro a b
    simp only [orbitMap]
    have hπadj : ContinuousLinearMap.adjoint (π a) = π (star a) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    have hσadj : ContinuousLinearMap.adjoint (σ a) = σ (star a) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    have hπmul : π (star a * b) ξ = π (star a) (π b ξ) := by
      rw [map_mul]
      rfl
    have hσmul : σ (star a * b) η = σ (star a) (σ b η) := by
      rw [map_mul]
      rfl
    calc
      inner ℂ (π a ξ) (π b ξ) = inner ℂ ξ (π (star a * b) ξ) := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        rw [hπadj, hπmul]
      _ = inner ℂ η (σ (star a * b) η) := hstate _
      _ = inner ℂ (σ a η) (σ b η) := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
        rw [hσadj, hσmul]
  obtain ⟨W, hW, hWuniq⟩ := LinearMap.existsUnique_linearIsometryEquiv_of_inner_eq
    (orbitMap π ξ) (orbitMap σ η) hπ hσ hgram
  have hW' : ∀ a, W (π a ξ) = σ a η := by
    intro a
    have ha := hW a
    change W (π a ξ) = σ a η at ha
    exact ha
  have hintertwine : ∀ a,
      (W : H →L[ℂ] K).comp (π a) = (σ a).comp (W : H →L[ℂ] K) := by
    intro a
    apply ContinuousLinearMap.ext
    intro x
    exact hπ.induction_on x (isClosed_eq
      ((W : H →L[ℂ] K).comp (π a)).continuous
      ((σ a).comp (W : H →L[ℂ] K)).continuous) fun b ↦ by
        change W (π a (π b ξ)) = σ a (W (π b ξ))
        have hπmul : π (a * b) ξ = π a (π b ξ) := by
          rw [map_mul]
          rfl
        have hσmul : σ (a * b) η = σ a (σ b η) := by
          rw [map_mul]
          rfl
        calc
          W (π a (π b ξ)) = W (π (a * b) ξ) := congrArg W hπmul.symm
          _ = σ (a * b) η := hW' _
          _ = σ a (σ b η) := hσmul
          _ = σ a (W (π b ξ)) := congrArg (σ a) (hW' b).symm
  have hpoint : W ξ = η := by
    simpa using hW' (1 : A)
  refine ⟨W, ⟨hW', hpoint, hintertwine⟩, ?_⟩
  intro W' hW'
  exact hWuniq W' hW'.1
end StarAlgHom
end
section
open scoped CStarAlgebra ComplexOrder InnerProduct
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
noncomputable def continuousLinearMap (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    A →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := pi
      map_add' := map_add pi
      map_smul' := map_smul pi } 1 fun a ↦ by
    change ‖pi a‖ ≤ 1 * ‖a‖
    have hcoe : pi.toNonUnitalStarAlgHom a = pi a :=
      congrFun (StarAlgHom.coe_toNonUnitalStarAlgHom pi) a
    simpa only [one_mul, hcoe] using
      NonUnitalStarAlgHom.norm_apply_le pi.toNonUnitalStarAlgHom a
@[simp]
theorem continuousLinearMap_apply (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    continuousLinearMap pi a = pi a :=
  rfl
noncomputable def vectorFunctional (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : A →L[ℂ] ℂ :=
  (innerSL ℂ ξ).comp
    ((ContinuousLinearMap.apply ℂ H ξ).comp (continuousLinearMap pi))
@[simp]
theorem vectorFunctional_apply (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) :
    vectorFunctional pi ξ a = inner ℂ ξ (pi a ξ) :=
  rfl
theorem vectorFunctional_star_mul
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a b : A) :
    vectorFunctional pi ξ (star a * b) = inner ℂ (pi a ξ) (pi b ξ) := by
  rw [vectorFunctional_apply]
  have hadj : ContinuousLinearMap.adjoint (pi a) = pi (star a) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  have hmul : pi (star a * b) ξ = pi (star a) (pi b ξ) := by
    rw [map_mul]
    rfl
  rw [hmul, ← hadj, ContinuousLinearMap.adjoint_inner_right]
theorem vectorFunctional_nonnegative (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    {a : A} (ha : 0 ≤ a) : 0 ≤ vectorFunctional pi ξ a := by
  rw [vectorFunctional_apply]
  have hpa : 0 ≤ pi a := by
    rw [StarOrderedRing.nonneg_iff] at ha ⊢
    induction ha using AddSubmonoid.closure_induction with
    | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        refine AddSubmonoid.subset_closure ⟨pi b, ?_⟩
        change star (pi b) * pi b = pi (star b * b)
        rw [map_mul, map_star]
    | zero => simp
    | add x y _ _ hx hy => simpa using AddSubmonoid.add_mem _ hx hy
  simpa using hpa.inner_nonneg_right ξ
theorem vectorFunctional_one (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {ξ : H} (hξ : ‖ξ‖ = 1) :
    vectorFunctional pi ξ 1 = 1 := by
  rw [vectorFunctional_apply, map_one]
  simpa [norm_sq_eq_re_inner, hξ] using inner_self_eq_norm_sq_to_K ℂ ξ
theorem norm_vectorFunctional_apply_le (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    {ξ : H} (hξ : ‖ξ‖ = 1) (a : A) :
    ‖vectorFunctional pi ξ a‖ ≤ ‖a‖ := by
  rw [vectorFunctional_apply]
  calc
    ‖inner ℂ ξ (pi a ξ)‖ ≤ ‖ξ‖ * ‖pi a ξ‖ := norm_inner_le_norm _ _
    _ = ‖pi a ξ‖ := by rw [hξ, one_mul]
    _ ≤ ‖pi a‖ * ‖ξ‖ := (pi a).le_opNorm ξ
    _ = ‖pi a‖ := by rw [hξ, mul_one]
    _ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le pi a
theorem vectorFunctional_map_apply
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (u a : A) :
    vectorFunctional pi (pi u ξ) a =
      vectorFunctional pi ξ (star u * a * u) := by
  rw [vectorFunctional_apply, vectorFunctional_apply]
  have hadj : ContinuousLinearMap.adjoint (pi u) = pi (star u) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  calc
    inner ℂ (pi u ξ) (pi a (pi u ξ)) =
        inner ℂ ξ (ContinuousLinearMap.adjoint (pi u) (pi a (pi u ξ))) :=
      (ContinuousLinearMap.adjoint_inner_right (pi u) ξ (pi a (pi u ξ))).symm
    _ = inner ℂ ξ (pi (star u * a * u) ξ) := by
      rw [hadj, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
end Representation
end MX.A
end
section
open scoped ComplexOrder InnerProductSpace
open Set UniformSpace
namespace MX.A
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
namespace PositiveLinearMap
noncomputable def gnsCyclicVector (f : A →ₚ[ℂ] ℂ) : f.GNS :=
  (↑(f.toPreGNS 1) : f.GNS)
theorem norm_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) (hf : f 1 = 1) :
    ‖gnsCyclicVector f‖ = 1 := by
  have hsq := f.preGNS_norm_sq (f.toPreGNS 1)
  have hre := congrArg Complex.re hsq
  have hre' : ‖f.toPreGNS 1‖ ^ 2 = (1 : ℝ) := by
    simp only [PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul] at hre
    rw [← Complex.ofReal_pow] at hre
    simpa only [Complex.ofReal_re, hf, Complex.one_re] using hre
  change ‖(↑(f.toPreGNS 1) : f.GNS)‖ = 1
  rw [UniformSpace.Completion.norm_coe]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa using hre'
theorem inner_gnsStarAlgHom_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) (a : A) :
    inner ℂ (gnsCyclicVector f) (f.gnsStarAlgHom a (gnsCyclicVector f)) = f a := by
  simp [gnsCyclicVector, PositiveLinearMap.preGNS_inner_def,
    PositiveLinearMap.gnsStarAlgHom, PositiveLinearMap.leftMulMapPreGNS]
theorem denseRange_gnsStarAlgHom_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) :
    DenseRange (fun a : A ↦ f.gnsStarAlgHom a (gnsCyclicVector f)) := by
  have hpre : DenseRange f.toPreGNS := f.toPreGNS.surjective.denseRange
  have hcoe : DenseRange ((fun x : f.PreGNS ↦ (x : f.GNS)) ∘ f.toPreGNS) :=
    UniformSpace.Completion.denseRange_coe.comp hpre
      (UniformSpace.Completion.continuous_coe f.PreGNS)
  simpa [Function.comp_def, gnsCyclicVector, PositiveLinearMap.gnsStarAlgHom,
    PositiveLinearMap.leftMulMapPreGNS] using hcoe
theorem inner_gnsStarAlgHom_I_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) (hf : f 1 = 1) :
    inner ℂ (gnsCyclicVector f)
      (f.gnsStarAlgHom ((Complex.I : ℂ) • (1 : A)) (gnsCyclicVector f)) = Complex.I := by
  rw [inner_gnsStarAlgHom_gnsCyclicVector]
  simp [hf]
end PositiveLinearMap
end MX.A
end
section
open scoped ComplexOrder InnerProductSpace
open UniformSpace
namespace PositiveLinearMap
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
theorem apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero
    (f : A →ₚ[ℂ] ℂ) {a : A} (ha : f (star a * a) = 0) (b : A) :
    f (star a * b) = 0 := by
  have hnorm : ‖f.toPreGNS a‖ = 0 := by
    rw [preGNS_norm_def]
    simp [ha]
  have hbound := norm_inner_le_norm (𝕜 := ℂ) (f.toPreGNS a) (f.toPreGNS b)
  rw [hnorm, zero_mul] at hbound
  have hinner : ⟪f.toPreGNS a, f.toPreGNS b⟫_ℂ = 0 :=
    norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _))
  simpa [preGNS_inner_def] using hinner
theorem apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero_right
    (f : A →ₚ[ℂ] ℂ) {a : A} (ha : f (star a * a) = 0) (b : A) :
    f (star b * a) = 0 := by
  have hnorm : ‖f.toPreGNS a‖ = 0 := by
    rw [preGNS_norm_def]
    simp [ha]
  have hbound := norm_inner_le_norm (𝕜 := ℂ) (f.toPreGNS b) (f.toPreGNS a)
  rw [hnorm, mul_zero] at hbound
  have hinner : ⟪f.toPreGNS b, f.toPreGNS a⟫_ℂ = 0 :=
    norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _))
  simpa [preGNS_inner_def] using hinner
noncomputable def gnsCyclicVector (f : A →ₚ[ℂ] ℂ) : f.GNS :=
  (f.toPreGNS 1 : f.PreGNS)
@[simp]
theorem gnsStarAlgHom_apply_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) (a : A) :
    f.gnsStarAlgHom a f.gnsCyclicVector = (f.toPreGNS a : f.GNS) := by
  rw [gnsCyclicVector]
  change f.gnsNonUnitalStarAlgHom a (f.toPreGNS 1 : f.GNS) = _
  rw [gnsNonUnitalStarAlgHom_apply_coe]
  congr 1
  change f.toPreGNS (a * 1) = f.toPreGNS a
  rw [mul_one]
@[simp]
theorem inner_gnsCyclicVector_gnsStarAlgHom (f : A →ₚ[ℂ] ℂ) (a : A) :
    ⟪f.gnsCyclicVector, f.gnsStarAlgHom a f.gnsCyclicVector⟫_ℂ = f a := by
  rw [gnsStarAlgHom_apply_gnsCyclicVector, gnsCyclicVector,
    UniformSpace.Completion.inner_coe, preGNS_inner_def]
  simp
theorem norm_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) (h : f 1 = 1) :
    ‖f.gnsCyclicVector‖ = 1 := by
  rw [gnsCyclicVector, UniformSpace.Completion.norm_coe, preGNS_norm_def]
  simp [h]
theorem denseRange_gnsStarAlgHom_apply_gnsCyclicVector (f : A →ₚ[ℂ] ℂ) :
    DenseRange (fun a : A ↦ f.gnsStarAlgHom a f.gnsCyclicVector) := by
  have hpre : DenseRange (f.toPreGNS : A → f.PreGNS) :=
    f.toPreGNS.surjective.denseRange
  have hcomp := UniformSpace.Completion.denseRange_coe.comp hpre
    (UniformSpace.Completion.continuous_coe f.PreGNS)
  convert hcomp using 1
  funext a
  exact f.gnsStarAlgHom_apply_gnsCyclicVector a
end PositiveLinearMap
end
section
open scoped ComplexOrder
namespace MX.A.PositiveLinearMap
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
theorem gnsCyclicVector_eq_root (f : A →ₚ[ℂ] ℂ) :
    gnsCyclicVector f = _root_.PositiveLinearMap.gnsCyclicVector f :=
  rfl
end MX.A.PositiveLinearMap
end
section
open Set
namespace MX.C
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
noncomputable def stateGNSVector (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    (positiveLinearMapOfMemStateSpace phi hphi).GNS :=
  _root_.PositiveLinearMap.gnsCyclicVector (positiveLinearMapOfMemStateSpace phi hphi)
theorem norm_stateGNSVector (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    ‖stateGNSVector phi hphi‖ = 1 :=
  _root_.PositiveLinearMap.norm_gnsCyclicVector _
    (positiveLinearMapOfMemStateSpace_one phi hphi)
theorem inner_gnsStarAlgHom_stateGNSVector
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) (a : A) :
    inner ℂ (stateGNSVector phi hphi)
      ((positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom a
        (stateGNSVector phi hphi)) = phi a := by
  exact _root_.PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom _ a
theorem denseRange_gnsStarAlgHom_stateGNSVector
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    DenseRange (fun a : A ↦
      (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom a
        (stateGNSVector phi hphi)) :=
  _root_.PositiveLinearMap.denseRange_gnsStarAlgHom_apply_gnsCyclicVector _
theorem inner_gnsStarAlgHom_I_stateGNSVector
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    inner ℂ (stateGNSVector phi hphi)
      ((positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom
        ((Complex.I : ℂ) • (1 : A)) (stateGNSVector phi hphi)) = Complex.I :=
  by
    rw [inner_gnsStarAlgHom_stateGNSVector]
    have hone : phi 1 = 1 := hphi.2
    simp [hone]
end MX.C
end
section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.C
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open MX.A
theorem vectorFunctional_mem_stateSpace
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hξ : ‖ξ‖ = 1) :
    Representation.vectorFunctional pi ξ ∈ stateSpace A := by
  refine ⟨?_, Representation.vectorFunctional_one pi hξ⟩
  intro a ha
  exact Representation.vectorFunctional_nonnegative pi ξ ha
noncomputable def vectorPositiveFunctional
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hξ : ‖ξ‖ = 1) : A →ₚ[ℂ] ℂ :=
  positiveLinearMapOfMemStateSpace (Representation.vectorFunctional pi ξ)
    (vectorFunctional_mem_stateSpace pi ξ hξ)
@[simp]
theorem vectorPositiveFunctional_apply
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hξ : ‖ξ‖ = 1) (a : A) :
    vectorPositiveFunctional pi ξ hξ a = inner ℂ ξ (pi a ξ) :=
  rfl
theorem existsUnique_vectorStateGNSUnitary
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcyclic : DenseRange (StarAlgHom.orbitMap pi ξ)) :
    ∃! W : H ≃ₗᵢ[ℂ] (vectorPositiveFunctional pi ξ hξ).GNS,
      (∀ a, W (pi a ξ) =
        (vectorPositiveFunctional pi ξ hξ).gnsStarAlgHom a
          (_root_.PositiveLinearMap.gnsCyclicVector
            (vectorPositiveFunctional pi ξ hξ))) ∧
      W ξ = _root_.PositiveLinearMap.gnsCyclicVector
        (vectorPositiveFunctional pi ξ hξ) ∧
      ∀ a, (W : H →L[ℂ] (vectorPositiveFunctional pi ξ hξ).GNS).comp (pi a) =
        ((vectorPositiveFunctional pi ξ hξ).gnsStarAlgHom a).comp
          (W : H →L[ℂ] (vectorPositiveFunctional pi ξ hξ).GNS) := by
  apply StarAlgHom.existsUnique_pointedCyclicTransport
  · exact hcyclic
  · exact _root_.PositiveLinearMap.denseRange_gnsStarAlgHom_apply_gnsCyclicVector _
  · intro a
    calc
      inner ℂ ξ (pi a ξ) = vectorPositiveFunctional pi ξ hξ a :=
        (vectorPositiveFunctional_apply pi ξ hξ a).symm
      _ = inner ℂ (_root_.PositiveLinearMap.gnsCyclicVector _)
          ((vectorPositiveFunctional pi ξ hξ).gnsStarAlgHom a
            (_root_.PositiveLinearMap.gnsCyclicVector _)) :=
        (_root_.PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom _ a).symm
theorem vectorState_unitaryEquivalent_gns
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcyclic : DenseRange (StarAlgHom.orbitMap pi ξ)) :
    Representation.UnitaryEquivalent pi
      (vectorPositiveFunctional pi ξ hξ).gnsStarAlgHom := by
  obtain ⟨W, hW, -⟩ := existsUnique_vectorStateGNSUnitary pi ξ hξ hcyclic
  refine ⟨W, fun a x ↦ ?_⟩
  simpa using congrArg (fun T ↦ T x) (hW.2.2 a)
theorem irreducible_exists_vectorStateGNS
    (pi : Representation A H) (hirr : pi.IsIrreducible) :
    ∃ (ξ : H) (hξ : ‖ξ‖ = 1), DenseRange (StarAlgHom.orbitMap pi ξ) ∧
      Representation.vectorFunctional pi ξ ∈ stateSpace A ∧
      Representation.UnitaryEquivalent pi
        (vectorPositiveFunctional pi ξ hξ).gnsStarAlgHom := by
  letI : Nontrivial H := Representation.nontrivial_of_isNonzero pi hirr.1
  obtain ⟨eta, heta⟩ := exists_ne (0 : H)
  let ξ : H := NormedSpace.normalize eta
  have hξ_ne : ξ ≠ 0 := by
    simpa [ξ] using heta
  have hξ_norm : ‖ξ‖ = 1 := by
    exact NormedSpace.norm_normalize heta
  have hcyclic : DenseRange (StarAlgHom.orbitMap pi ξ) :=
    Representation.denseRange_orbitMap_of_isIrreducible pi hirr hξ_ne
  refine ⟨ξ, hξ_norm, hcyclic, vectorFunctional_mem_stateSpace pi ξ hξ_norm, ?_⟩
  exact vectorState_unitaryEquivalent_gns pi ξ hξ_norm hcyclic
end MX.C
end
section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.C
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open MX.A
theorem isIrreducible_starAlgHom_of_isPureState
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hξ : ‖ξ‖ = 1)
    (hcyclic : DenseRange (StarAlgHom.orbitMap pi ξ))
    (hpure : IsPureState A (Representation.vectorFunctional pi ξ)) :
    StarAlgHom.IsIrreducible pi := by
  intro K hKclosed hKreduces
  letI : IsClosed (K : Set H) := hKclosed
  letI : CompleteSpace K := inferInstance
  letI : K.HasOrthogonalProjection := inferInstance
  let P : H →L[ℂ] H := K.starProjection
  let x : H := P ξ
  let y : H := ξ - x
  let rho : A →L[ℂ] ℂ := Representation.vectorFunctional pi x
  have hxK : x ∈ K := by
    exact K.starProjection_apply_mem ξ
  have hyK : y ∈ Kᗮ := by
    exact K.sub_starProjection_mem_orthogonal ξ
  have hmapK (a : A) : pi a x ∈ K :=
    (hKreduces a).1 hxK
  have hmapOrth (a : A) : pi a y ∈ Kᗮ :=
    Representation.map_mem_orthogonal_of_adjoint_mem (pi a) K
      (hKreduces a).2 hyK
  have hdecomp (a : A) :
      Representation.vectorFunctional pi ξ a =
        rho a + Representation.vectorFunctional pi y a := by
    simp only [Representation.vectorFunctional_apply]
    rw [show ξ = x + y by simp [y], map_add]
    simp only [inner_add_left, inner_add_right]
    rw [K.inner_right_of_mem_orthogonal hxK (hmapOrth a),
      K.inner_left_of_mem_orthogonal (hmapK a) hyK]
    simp [rho]
  have hrho_nonneg : ∀ a : A, 0 ≤ a → 0 ≤ rho a := by
    intro a ha
    exact Representation.vectorFunctional_nonnegative pi x ha
  have hrho_le : ∀ a : A, 0 ≤ a →
      rho a ≤ Representation.vectorFunctional pi ξ a := by
    intro a ha
    rw [hdecomp]
    exact le_add_of_nonneg_right
      (Representation.vectorFunctional_nonnegative pi y ha)
  obtain ⟨t, ht, ht_one, hrho⟩ := eq_smul_of_pureState_of_nonnegative_le
    (Representation.vectorFunctional pi ξ) rho hpure hrho_nonneg hrho_le
  have hPcomm (a : A) : P.comp (pi a) = (pi a).comp P := by
    exact Submodule.Reduces.starProjection_commute (hKreduces a)
  have hP_orbit (a : A) : P (pi a ξ) = pi a x := by
    simpa [P, x, ContinuousLinearMap.comp_apply] using
      congrArg (fun T : H →L[ℂ] H ↦ T ξ) (hPcomm a)
  have hgram (a b : A) :
      inner ℂ (pi a ξ) (P (pi b ξ)) = rho (star a * b) := by
    calc
      inner ℂ (pi a ξ) (P (pi b ξ)) =
          inner ℂ (P (pi a ξ)) (pi b ξ) := by
            exact (K.inner_starProjection_left_eq_right (pi a ξ) (pi b ξ)).symm
      _ = inner ℂ (P (pi a ξ)) (P (pi b ξ)) := by
        let z : K := ⟨P (pi a ξ), K.starProjection_apply_mem (pi a ξ)⟩
        exact (K.inner_orthogonalProjectionOnto_eq_of_mem_left z (pi b ξ)).symm
      _ = inner ℂ (pi a x) (pi b x) := by rw [hP_orbit, hP_orbit]
      _ = rho (star a * b) :=
        (Representation.vectorFunctional_star_mul pi x a b).symm
  have hinner (a b : A) :
      inner ℂ (pi a ξ) (P (pi b ξ)) =
        inner ℂ (pi a ξ) (t • pi b ξ) := by
    calc
      inner ℂ (pi a ξ) (P (pi b ξ)) = rho (star a * b) := hgram a b
      _ = (t • Representation.vectorFunctional pi ξ) (star a * b) := by
        rw [hrho]
      _ = t • inner ℂ (pi a ξ) (pi b ξ) := by
        simp only [smul_apply, Representation.vectorFunctional_star_mul]
      _ = inner ℂ (pi a ξ) (t • pi b ξ) := by
        simpa [Complex.real_smul] using
          (inner_smul_right (pi a ξ) (pi b ξ) (t : ℂ)).symm
  have hP_on_orbit (b : A) : P (pi b ξ) = t • pi b ξ := by
    apply ext_inner_left ℂ
    intro z
    exact hcyclic.induction_on z
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) fun a ↦ hinner a b
  have hP : P = t • ContinuousLinearMap.id ℂ H := by
    apply ContinuousLinearMap.ext
    intro z
    exact hcyclic.induction_on z
      (isClosed_eq P.continuous (t • ContinuousLinearMap.id ℂ H).continuous) fun b ↦ by
        simpa [StarAlgHom.orbitMap] using hP_on_orbit b
  have hξ_ne : ξ ≠ 0 := by
    intro hzero
    simpa [hzero] using hξ
  have ht_idem : t * t = t := by
    apply smul_left_injective ℝ hξ_ne
    have hidem := congrArg (fun T : H →L[ℂ] H ↦ T ξ)
      K.isIdempotentElem_starProjection.eq
    change P (P ξ) = P ξ at hidem
    rw [hP] at hidem
    simpa [smul_smul] using hidem
  have ht_cases : t = 0 ∨ t = 1 := by
    rcases eq_zero_or_eq_zero_of_mul_eq_zero (show t * (t - 1) = 0 by nlinarith) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases ht_cases with rfl | rfl
  · left
    rw [← K.range_starProjection]
    simp [P] at hP
    simpa [hP]
  · right
    rw [← K.range_starProjection]
    simp [P] at hP
    simpa [hP]
theorem isIrreducible_pureState_gnsStarAlgHom
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) (hpure : IsPureState A phi) :
    StarAlgHom.IsIrreducible
      (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom := by
  apply isIrreducible_starAlgHom_of_isPureState
    (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom
    (stateGNSVector phi hphi) (norm_stateGNSVector phi hphi)
    (denseRange_gnsStarAlgHom_stateGNSVector phi hphi)
  have hfunctional :
      Representation.vectorFunctional
        (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom
        (stateGNSVector phi hphi) = phi := by
    apply ContinuousLinearMap.ext
    intro a
    exact inner_gnsStarAlgHom_stateGNSVector phi hphi a
  rw [hfunctional]
  exact hpure
end MX.C
end
section
open Filter
namespace MX.Metric
universe u v
theorem cauchySeq_of_isometry_on_dense
    {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (d : ℕ → X) (hd : DenseRange d) (f : ℕ → X → Y)
    (hf : ∀ n, Isometry (f n))
    (hfd : ∀ j, CauchySeq (fun n => f n (d j))) :
    ∀ x, CauchySeq (fun n => f n x) := by
  intro x
  rw [Metric.cauchySeq_iff]
  intro epsilon hepsilon
  obtain ⟨j, hj⟩ :=
    (Metric.denseRange_iff.mp hd) x (epsilon / 3) (by positivity)
  obtain ⟨N, hN⟩ :=
    (Metric.cauchySeq_iff.mp (hfd j)) (epsilon / 3) (by positivity)
  refine ⟨N, ?_⟩
  intro m hm n hn
  calc
    dist (f m x) (f n x) ≤
        dist (f m x) (f m (d j)) + dist (f m (d j)) (f n x) :=
      dist_triangle _ _ _
    _ ≤ dist (f m x) (f m (d j)) +
          (dist (f m (d j)) (f n (d j)) + dist (f n (d j)) (f n x)) := by
      gcongr
      exact dist_triangle _ _ _
    _ = dist (f m x) (f m (d j)) +
          dist (f m (d j)) (f n (d j)) + dist (f n (d j)) (f n x) := by
      ring
    _ = dist x (d j) + dist (f m (d j)) (f n (d j)) + dist (d j) x := by
      rw [(hf m).dist_eq, (hf n).dist_eq]
    _ < epsilon / 3 + epsilon / 3 + epsilon / 3 := by
      exact add_lt_add (add_lt_add hj (hN m hm n hn))
        (by simpa [dist_comm] using hj)
    _ = epsilon := by ring
end MX.Metric
end
section
open Filter
namespace MX.C
variable {A : Type*} [CStarAlgebra A]
theorem cauchySeq_of_isometry_on_dense
    (d : ℕ → A) (hd : DenseRange d) (f : ℕ → A → A)
    (hf : ∀ n, Isometry (f n))
    (hfd : ∀ j, CauchySeq (fun n => f n (d j))) :
    ∀ a, CauchySeq (fun n => f n a) :=
  MX.Metric.cauchySeq_of_isometry_on_dense d hd f hf hfd
theorem cauchySeq_of_summable_dense_steps
    (d : ℕ → A) (hd : DenseRange d)
    (f : ℕ → StarAlgEquiv ℂ A A)
    (budget : ℕ → ℝ) (hbudget : Summable budget)
    (hstep : ∀ n j, j ≤ n →
      ‖f (n + 1) (d j) - f n (d j)‖ ≤ budget n) :
    ∀ a, CauchySeq (fun n => f n a) := by
  apply cauchySeq_of_isometry_on_dense d hd (fun n => f n)
    (fun n => StarAlgEquiv.isometry (f n))
  intro j
  apply cauchySeq_of_summable_norm_step
  rw [← summable_nat_add_iff j]
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => hstep (n + j) j (by omega))
  exact (summable_nat_add_iff j).mpr hbudget
theorem cauchySeq_trans_of_isometry
    (f g : ℕ → StarAlgEquiv ℂ A A)
    (hf : ∀ a, CauchySeq (fun n => f n a))
    (hg : ∀ a, CauchySeq (fun n => g n a)) :
    ∀ a, CauchySeq (fun n => (g n).trans (f n) a) := by
  intro a
  obtain ⟨b, hgb⟩ := cauchySeq_tendsto_of_complete (hg a)
  rw [Metric.cauchySeq_iff]
  intro epsilon hepsilon
  obtain ⟨Ng, hNg⟩ := (Metric.tendsto_atTop.mp hgb) (epsilon / 3) (by positivity)
  obtain ⟨Nf, hNf⟩ := (Metric.cauchySeq_iff.mp (hf b))
    (epsilon / 3) (by positivity)
  refine ⟨max Ng Nf, ?_⟩
  intro m hm n hn
  have hgm := hNg m (le_trans (le_max_left Ng Nf) hm)
  have hgn := hNg n (le_trans (le_max_left Ng Nf) hn)
  have hfm := le_trans (le_max_right Ng Nf) hm
  have hfn := le_trans (le_max_right Ng Nf) hn
  calc
    dist (f m (g m a)) (f n (g n a)) ≤
        dist (f m (g m a)) (f m b) +
          dist (f m b) (f n b) + dist (f n b) (f n (g n a)) := by
      calc
        _ ≤ dist (f m (g m a)) (f m b) + dist (f m b) (f n (g n a)) :=
          dist_triangle _ _ _
        _ ≤ dist (f m (g m a)) (f m b) +
            (dist (f m b) (f n b) + dist (f n b) (f n (g n a))) := by
          gcongr
          exact dist_triangle _ _ _
        _ = _ := by ring
    _ = dist (g m a) b + dist (f m b) (f n b) + dist b (g n a) := by
      rw [(StarAlgEquiv.isometry (f m)).dist_eq,
        (StarAlgEquiv.isometry (f n)).dist_eq]
    _ < epsilon / 3 + epsilon / 3 + epsilon / 3 := by
      exact add_lt_add (add_lt_add hgm (hNf m hfm n hfn))
        (by simpa [dist_comm] using hgn)
    _ = epsilon := by ring
theorem tendsto_functional_of_dense_prefix
    (d : ℕ → A) (hd : DenseRange d)
    (f : ℕ → StarAlgEquiv ℂ A A)
    (phi psi : A →L[ℂ] ℂ)
    (hphi : ∀ a, ‖phi a‖ ≤ ‖a‖) (hpsi : ∀ a, ‖psi a‖ ≤ ‖a‖)
    (error : ℕ → ℝ) (herror : Tendsto error atTop (nhds 0))
    (happrox : ∀ n j, j ≤ n →
      ‖phi (f n (d j)) - psi (d j)‖ < error n) :
    ∀ a, Tendsto (fun n => phi (f n a)) atTop (nhds (psi a)) := by
  intro a
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  obtain ⟨j, hj⟩ := (Metric.denseRange_iff.mp hd) a (epsilon / 4) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herror) (epsilon / 2) (by positivity)
  refine ⟨max N j, ?_⟩
  intro n hn
  have hnN : N ≤ n := le_trans (le_max_left N j) hn
  have hjn : j ≤ n := le_trans (le_max_right N j) hn
  have herr := hN n hnN
  rw [dist_zero_right] at herr
  have herr' : error n < epsilon / 2 := by
    exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.norm_eq_abs] using herr)
  have hj' : ‖a - d j‖ < epsilon / 4 := by
    simpa only [dist_eq_norm] using hj
  rw [dist_eq_norm]
  calc
    ‖phi (f n a) - psi a‖ ≤
        ‖phi (f n a) - phi (f n (d j))‖ +
          ‖phi (f n (d j)) - psi (d j)‖ +
            ‖psi (d j) - psi a‖ := by
      calc
        _ ≤ ‖phi (f n a) - phi (f n (d j))‖ +
            ‖phi (f n (d j)) - psi a‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ‖phi (f n a) - phi (f n (d j))‖ +
            (‖phi (f n (d j)) - psi (d j)‖ + ‖psi (d j) - psi a‖) := by
          gcongr
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = _ := by ring
    _ ≤ ‖f n a - f n (d j)‖ + error n + ‖d j - a‖ := by
      exact add_le_add (add_le_add
        (by simpa only [map_sub] using hphi (f n a - f n (d j)))
        (le_of_lt (happrox n j hjn)))
        (by simpa only [map_sub] using hpsi (d j - a))
    _ = ‖a - d j‖ + error n + ‖d j - a‖ := by
      have hdist : ‖f n a - f n (d j)‖ = ‖a - d j‖ := by
        simpa only [dist_eq_norm] using
          (StarAlgEquiv.isometry (f n)).dist_eq a (d j)
      rw [hdist]
    _ < epsilon / 4 + epsilon / 2 + epsilon / 4 := by
      exact add_lt_add (add_lt_add hj' herr') (by simpa [norm_sub_rev] using hj')
    _ = epsilon := by ring
end MX.C
end
section
open scoped ComplexOrder Matrix Kronecker
namespace MX.C.CAR_H1
abbrev Stage (n : ℕ) := CStarMatrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
def stepIndexEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (by simp [pow_succ]))
noncomputable def amplify (n : ℕ) :
    Stage n →⋆ₐ[ℂ] CStarMatrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ where
  toFun x := CStarMatrix.ofMatrix
    (Matrix.kronecker (CStarMatrix.ofMatrix.symm x) (1 : Matrix (Fin 2) (Fin 2) ℂ))
  map_one' := by
    change Matrix.kronecker (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    exact Matrix.one_kronecker_one
  map_mul' x y := by
    apply CStarMatrix.ext
    intro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, CStarMatrix.ofMatrix_symm_apply,
      Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases h : i₂ = j₂ <;> simp [h]
  map_zero' := by
    change Matrix.kronecker (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0
    exact Matrix.zero_kronecker _
  map_add' x y := by
    change Matrix.kronecker (x + y) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.kronecker x 1 + Matrix.kronecker y 1
    exact Matrix.add_kronecker _ _ _
  commutes' r := by
    ext ⟨i, b⟩ ⟨j, c⟩
    by_cases hij : i = j <;> by_cases hbc : b = c <;>
      simp [CStarMatrix.algebraMap_apply, Prod.ext_iff, hij, hbc]
  map_star' x := by
    ext ⟨i, b⟩ ⟨j, c⟩
    by_cases hbc : b = c
    · subst c
      simp [CStarMatrix.star_apply]
    · simp [CStarMatrix.star_apply, hbc, Ne.symm hbc]
theorem amplify_injective (n : ℕ) : Function.Injective (amplify n) := by
  intro x y hxy
  apply CStarMatrix.ext
  intro i j
  have hentry := congrFun (congrFun hxy (i, (0 : Fin 2))) (j, (0 : Fin 2))
  simpa [amplify, Matrix.kronecker_apply] using hentry
theorem amplify_not_surjective (n : ℕ) : ¬ Function.Surjective (amplify n) := by
  intro hsurj
  let y : CStarMatrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.single (0, 0) (0, 1) 1)
  obtain ⟨x, hx⟩ := hsurj y
  have hentry := congrFun (congrFun hx ((0, 0) : Fin (2 ^ n) × Fin 2))
    ((0, 1) : Fin (2 ^ n) × Fin 2)
  simp [amplify, y, Matrix.single] at hentry
noncomputable def step (n : ℕ) : Stage n →⋆ₐ[ℂ] Stage (n + 1) :=
  (CStarMatrix.reindexₐ ℂ ℂ (stepIndexEquiv n)).toStarAlgHom.comp (amplify n)
theorem step_injective (n : ℕ) : Function.Injective (step n) :=
  (CStarMatrix.reindexₐ ℂ ℂ (stepIndexEquiv n)).injective.comp (amplify_injective n)
theorem norm_step (n : ℕ) (x : Stage n) : ‖step n x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (step n) (step_injective n) x
instance stageNontrivial (n : ℕ) : Nontrivial (Stage n) := inferInstance
noncomputable instance stageIsSimpleRing (n : ℕ) : IsSimpleRing (Stage n) :=
  IsSimpleRing.of_ringEquiv CStarMatrix.ofMatrixRingEquiv inferInstance
noncomputable instance stageFiniteDimensional (n : ℕ) : FiniteDimensional ℂ (Stage n) :=
  LinearEquiv.finiteDimensional (CStarMatrix.ofMatrixₗ (R := ℂ))
noncomputable instance stageSeparableSpace (n : ℕ) :
    TopologicalSpace.SeparableSpace (Stage n) :=
  let e : Stage n ≃L[ℂ] Fin (Module.finrank ℂ (Stage n)) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  e.symm.surjective.denseRange.separableSpace e.symm.continuous
end MX.C.CAR_H1
end
section
open scoped CStarAlgebra ComplexOrder Matrix
namespace MX.C.CAR_H1
noncomputable def rootProjection (n : ℕ) : Stage n :=
  CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : ℂ))
theorem rootProjection_mul_mul (n : ℕ) (x : Stage n) :
    rootProjection n * x * rootProjection n = (x 0 0) • rootProjection n := by
  classical
  apply CStarMatrix.ext
  intro i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst i
    subst j
    simp [rootProjection, CStarMatrix.mul_apply, Matrix.single]
  · subst i
    simp [rootProjection, CStarMatrix.mul_apply, Matrix.single, Ne.symm hj]
  · simp [rootProjection, CStarMatrix.mul_apply, Matrix.single, Ne.symm hi]
  · simp [rootProjection, CStarMatrix.mul_apply, Matrix.single, Ne.symm hi,
      Ne.symm hj]
@[simp]
theorem norm_rootProjection_compression_sub (n : ℕ) (x : Stage n) :
    ‖rootProjection n * x * rootProjection n - (x 0 0) • rootProjection n‖ = 0 := by
  rw [rootProjection_mul_mul, sub_self, norm_zero]
theorem isStarProjection_rootProjection (n : ℕ) :
    IsStarProjection (rootProjection n) := by
  constructor
  · rw [isIdempotentElem_iff]
    simpa using rootProjection_mul_mul n (1 : Stage n)
  · rw [isSelfAdjoint_iff]
    apply CStarMatrix.ext
    intro i j
    simp [rootProjection, CStarMatrix.star_apply, Matrix.single, and_comm]
def rootLinear (n : ℕ) : Stage n →ₗ[ℂ] ℂ where
  toFun x := x 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def rootFunctional (n : ℕ) : Stage n →L[ℂ] ℂ :=
  (rootLinear n).mkContinuous 1 fun x => by
    change ‖x 0 0‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using (CStarMatrix.norm_entry_le_norm (M := x) (i := (0 : Fin (2 ^ n)))
      (j := (0 : Fin (2 ^ n))))
@[simp]
theorem rootFunctional_apply (n : ℕ) (x : Stage n) : rootFunctional n x = x 0 0 :=
  rfl
@[simp]
theorem rootFunctional_step (n : ℕ) (x : Stage n) :
    rootFunctional (n + 1) (step n x) = rootFunctional n x := by
  have h0 : (stepIndexEquiv n).symm 0 = (0, 0) := by
    apply Prod.ext <;> apply Fin.ext <;>
      simp [stepIndexEquiv, finProdFinEquiv, Fin.divNat, Fin.modNat]
  change (Matrix.kronecker (CStarMatrix.ofMatrix.symm x) (1 : Matrix (Fin 2) (Fin 2) ℂ))
    ((stepIndexEquiv n).symm 0) ((stepIndexEquiv n).symm 0) = x 0 0
  rw [h0]
  exact (by
    change Matrix.kroneckerMap (· * ·) (CStarMatrix.ofMatrix.symm x)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (0, 0) (0, 0) = x 0 0
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, CStarMatrix.ofMatrix_symm_apply])
theorem rootProjection_step_mul_mul (n : ℕ) (x : Stage n) :
    rootProjection (n + 1) * step n x * rootProjection (n + 1) =
      (x 0 0) • rootProjection (n + 1) := by
  rw [rootProjection_mul_mul]
  congr 1
  exact rootFunctional_step n x
@[simp]
theorem norm_rootProjection_step_compression_sub (n : ℕ) (x : Stage n) :
    ‖rootProjection (n + 1) * step n x * rootProjection (n + 1) -
      (x 0 0) • rootProjection (n + 1)‖ = 0 := by
  rw [rootProjection_step_mul_mul, sub_self, norm_zero]
theorem rootLinear_nonneg (n : ℕ) (x : Stage n) (hx : 0 ≤ x) :
    0 ≤ rootLinear n x := by
  letI : NonnegSpectrumClass ℝ (Stage n) :=
    CStarAlgebra.instNonnegSpectrumClass'
  letI : NonUnitalContinuousFunctionalCalculus ℂ (Stage n) IsStarNormal :=
    (IsStarNormal.instNonUnitalContinuousFunctionalCalculus
      (A := Stage n)).toNonUnitalContinuousFunctionalCalculus
  letI : NonUnitalContinuousFunctionalCalculus ℝ (Stage n) IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
  rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx with ⟨y, rfl⟩
  change 0 ≤ (star y * y) 0 0
  rw [CStarMatrix.mul_apply]
  simp only [CStarMatrix.star_apply]
  exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg (y k 0)
noncomputable def rootPositiveFunctional (n : ℕ) : Stage n →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (rootLinear n) (rootLinear_nonneg n)
@[simp]
theorem rootPositiveFunctional_apply (n : ℕ) (x : Stage n) :
    rootPositiveFunctional n x = x 0 0 := rfl
@[simp]
theorem rootPositiveFunctional_one (n : ℕ) : rootPositiveFunctional n 1 = 1 := by
  exact CStarMatrix.one_apply_eq 0
@[simp]
theorem rootPositiveFunctional_step (n : ℕ) (x : Stage n) :
    rootPositiveFunctional (n + 1) (step n x) = rootPositiveFunctional n x := by
  exact rootFunctional_step n x
end MX.C.CAR_H1
end
section
open scoped ComplexOrder InnerProductSpace
namespace MX.C.CAR_H1
noncomputable def rootGNSVector (n : ℕ) : (rootPositiveFunctional n).GNS :=
  (rootPositiveFunctional n).gnsCyclicVector
@[simp]
theorem norm_rootGNSVector (n : ℕ) : ‖rootGNSVector n‖ = 1 := by
  exact (rootPositiveFunctional n).norm_gnsCyclicVector (rootPositiveFunctional_one n)
@[simp]
theorem inner_rootGNSVector_representation (n : ℕ) (a : Stage n) :
    ⟪rootGNSVector n,
      (rootPositiveFunctional n).gnsStarAlgHom a (rootGNSVector n)⟫_ℂ = a 0 0 := by
  simpa [rootGNSVector] using
    (rootPositiveFunctional n).inner_gnsCyclicVector_gnsStarAlgHom a
theorem denseRange_rootGNS_orbit (n : ℕ) :
    DenseRange (fun a : Stage n ↦
      (rootPositiveFunctional n).gnsStarAlgHom a (rootGNSVector n)) := by
  simpa [rootGNSVector] using
    (rootPositiveFunctional n).denseRange_gnsStarAlgHom_apply_gnsCyclicVector
end MX.C.CAR_H1
end
section
open Set
open scoped ComplexOrder Convex
namespace MX.C.CAR_H1
@[simp]
theorem rootFunctional_mem_stateSpace (n : ℕ) :
    rootFunctional n ∈ MX.C.stateSpace (Stage n) := by
  constructor
  · intro x hx
    exact rootLinear_nonneg n x hx
  · exact rootPositiveFunctional_one n
theorem eq_rootFunctional_of_apply_rootProjection_eq_one (n : ℕ)
    (phi : Stage n →L[ℂ] ℂ) (hphi : phi ∈ MX.C.stateSpace (Stage n))
    (hp : phi (rootProjection n) = 1) :
    phi = rootFunctional n := by
  let p : Stage n := rootProjection n
  let q : Stage n := 1 - p
  have hp_proj : IsStarProjection p := isStarProjection_rootProjection n
  have hq_proj : IsStarProjection q := hp_proj.one_sub
  let f : Stage n →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ phi.toLinearMap hphi.1
  have hf_apply (x : Stage n) : f x = phi x := rfl
  have hq_zero : f q = 0 := by
    rw [hf_apply, show q = 1 - p by rfl, map_sub, hphi.2, hp, sub_self]
  have hq_null : f (star q * q) = 0 := by
    rw [hq_proj.isSelfAdjoint.star_eq, hq_proj.isIdempotentElem.eq, hq_zero]
  have hleft (x : Stage n) : f (q * x) = 0 := by
    simpa [hq_proj.isSelfAdjoint.star_eq] using
      f.apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero hq_null x
  have hright (x : Stage n) : f (x * q) = 0 := by
    simpa using
      f.apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero_right hq_null (star x)
  apply ContinuousLinearMap.ext
  intro x
  have hx_decomp : x = p * x * p + q * x + p * x * q := by
    dsimp only [q]
    noncomm_ring [hp_proj.isIdempotentElem.eq]
  calc
    phi x = f x := rfl
    _ = f (p * x * p + q * x + p * x * q) := by rw [← hx_decomp]
    _ = f (p * x * p) := by rw [map_add, map_add, hleft, hright, add_zero, add_zero]
    _ = f ((x 0 0) • p) := by rw [show p * x * p = (x 0 0) • p by
      exact rootProjection_mul_mul n x]
    _ = x 0 0 := by simp [map_smul, hf_apply, p, hp]
    _ = rootFunctional n x := rfl
theorem isPureState_rootFunctional (n : ℕ) :
    MX.C.IsPureState (Stage n) (rootFunctional n) := by
  rw [MX.C.IsPureState, mem_extremePoints_iff_left]
  refine ⟨rootFunctional_mem_stateSpace n, ?_⟩
  intro phi₁ hphi₁ phi₂ hphi₂ hsegment
  rcases hsegment with ⟨a, b, ha, hb, hab, hcomb⟩
  let p : Stage n := rootProjection n
  let q : Stage n := 1 - p
  have hp_proj : IsStarProjection p := isStarProjection_rootProjection n
  have hq_nonneg : 0 ≤ q := hp_proj.one_sub.nonneg
  have hphi₁q : 0 ≤ phi₁ q := hphi₁.1 q hq_nonneg
  have hphi₂q : 0 ≤ phi₂ q := hphi₂.1 q hq_nonneg
  have hrootq : rootFunctional n q = 0 := by
    simp [q, p, rootProjection]
  have hsum : a • phi₁ q + b • phi₂ q = 0 := by
    have := congrArg (fun psi : Stage n →L[ℂ] ℂ => psi q) hcomb
    simpa [hrootq] using this
  have ha_nonneg : 0 ≤ a • phi₁ q := smul_nonneg ha.le hphi₁q
  have hb_nonneg : 0 ≤ b • phi₂ q := smul_nonneg hb.le hphi₂q
  have ha_nonpos : a • phi₁ q ≤ 0 := by
    rw [← hsum]
    simp only [le_add_iff_nonneg_right]
    exact hb_nonneg
  have ha_zero : a • phi₁ q = 0 := le_antisymm ha_nonpos ha_nonneg
  have hphi₁q_zero : phi₁ q = 0 := by
    exact (smul_eq_zero.mp ha_zero).resolve_left ha.ne'
  have hphi₁p : phi₁ p = 1 := by
    have h := hphi₁q_zero
    rw [show q = 1 - p by rfl, map_sub, hphi₁.2, sub_eq_zero] at h
    exact h.symm
  exact eq_rootFunctional_of_apply_rootProjection_eq_one n phi₁ hphi₁ hphi₁p
end MX.C.CAR_H1
end
section
open scoped ComplexOrder
open Set
namespace MX.C.CAR_H1
noncomputable def embed (n m : ℕ) (h : n ≤ m) : Stage n →⋆ₐ[ℂ] Stage m :=
  Nat.leRecOn h (fun {k} g => (step k).comp g) (StarAlgHom.id ℂ (Stage n))
@[simp]
theorem embed_refl (n : ℕ) : embed n n le_rfl = StarAlgHom.id ℂ (Stage n) := by
  unfold embed
  exact Nat.leRecOn_self _
@[simp]
theorem embed_succ (n m : ℕ) (h : n ≤ m) :
    embed n (m + 1) (Nat.le.step h) = (step m).comp (embed n m h) := by
  unfold embed
  exact Nat.leRecOn_succ h _
@[simp]
theorem embed_apply (n : ℕ) : ∀ (m : ℕ) (h : n ≤ m) (x : Stage n),
    embed n m h x = Nat.leRecOn h (fun {k} y => step k y) x := by
  apply Nat.le_induction
  · intro x
    rw [embed_refl]
    exact (Nat.leRecOn_self x).symm
  · intro m h ih x
    rw [embed_succ, StarAlgHom.comp_apply, ih, Nat.leRecOn_succ h]
    exact h
theorem embed_trans (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    embed i k (hij.trans hjk) = (embed j k hjk).comp (embed i j hij) := by
  apply StarAlgHom.ext
  intro x
  simp only [StarAlgHom.comp_apply, embed_apply]
  exact Nat.leRecOn_trans hij hjk x
noncomputable instance embedDirectedSystem :
    DirectedSystem Stage (fun _ _ h => embed _ _ h) where
  map_self {i} x := by rw [embed_refl]; rfl
  map_map {k j i} hij hjk x := by rw [← StarAlgHom.comp_apply, ← embed_trans]
abbrev AlgCAR := DirectLimit Stage (fun _ _ h => embed _ _ h)
theorem norm_embed (n : ℕ) : ∀ (m : ℕ) (h : n ≤ m) (x : Stage n),
    ‖embed n m h x‖ = ‖x‖ := by
  apply Nat.le_induction
  · intro x
    rw [embed_refl]
    rfl
  · intro m h ih x
    rw [embed_succ, StarAlgHom.comp_apply, norm_step, ih]
    exact h
theorem embed_injective (n m : ℕ) (h : n ≤ m) : Function.Injective (embed n m h) :=
  fun x y hxy => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← norm_embed n m h]
    simp only [map_sub, hxy, sub_self, norm_zero]
theorem isometry_step (n : ℕ) : Isometry (step n) :=
  AddMonoidHomClass.isometry_of_norm (step n) (norm_step n)
theorem isometry_stage : ∀ n, Isometry (fun x : Stage n => step n x) :=
  isometry_step
abbrev PreCAR := Metric.InductiveLimit isometry_stage
noncomputable def toPreCAR (n : ℕ) : Stage n → PreCAR :=
  Metric.toInductiveLimit isometry_stage n
theorem isometry_toPreCAR (n : ℕ) : Isometry (toPreCAR n) :=
  Metric.toInductiveLimit_isometry isometry_stage n
@[simp]
theorem toPreCAR_step (n : ℕ) (x : Stage n) :
    toPreCAR (n + 1) (step n x) = toPreCAR n x := by
  exact congrFun (Metric.toInductiveLimit_commute isometry_stage n) x
theorem toPreCAR_embed (n : ℕ) : ∀ (m : ℕ) (h : n ≤ m) (x : Stage n),
    toPreCAR m (embed n m h x) = toPreCAR n x := by
  apply Nat.le_induction
  · intro x
    rw [embed_refl]
    rfl
  · intro m h ih x
    rw [embed_succ, StarAlgHom.comp_apply, toPreCAR_step, ih]
    exact h
private theorem alg_compatible (x y : Σ n, Stage n)
    (hxy : @Inseparable _ (Metric.inductivePremetric isometry_stage).toUniformSpace.toTopologicalSpace
      x y) :
    (⟦x⟧ : AlgCAR) = ⟦y⟧ := by
  let m := max x.1 y.1
  have hx : x.1 ≤ m := le_max_left _ _
  have hy : y.1 ≤ m := le_max_right _ _
  have hdist : Metric.inductiveLimitDist (fun n x => step n x) x y = 0 :=
    (@Metric.inseparable_iff _ (Metric.inductivePremetric isometry_stage) x y).mp hxy
  have hd : dist (Nat.leRecOn hx (fun {k} z => step k z) x.2 : Stage m)
      (Nat.leRecOn hy (fun {k} z => step k z) y.2 : Stage m) = 0 := by
    rw [← Metric.inductiveLimitDist_eq_dist isometry_stage x y m hx hy]
    exact hdist
  have he : (Nat.leRecOn hx (fun {k} z => step k z) x.2 : Stage m) =
      (Nat.leRecOn hy (fun {k} z => step k z) y.2 : Stage m) := dist_eq_zero.mp hd
  apply Quotient.sound
  exact ⟨m, hx, hy, by simpa only [embed_apply] using he⟩
noncomputable def preToAlg : PreCAR → AlgCAR :=
  @SeparationQuotient.lift _ _
    (Metric.inductivePremetric isometry_stage).toUniformSpace.toTopologicalSpace
    (fun x => (⟦x⟧ : AlgCAR)) alg_compatible
@[simp]
theorem preToAlg_toPreCAR (n : ℕ) (x : Stage n) :
    preToAlg (toPreCAR n x) = (⟦⟨n, x⟩⟧ : AlgCAR) := by
  rfl
noncomputable def algToPre : AlgCAR → PreCAR :=
  DirectLimit.lift (fun _ _ h => embed _ _ h) (fun n => toPreCAR n)
    (fun i j h x => (toPreCAR_embed i j h x).symm)
@[simp]
theorem algToPre_mk (n : ℕ) (x : Stage n) :
    algToPre (⟦⟨n, x⟩⟧ : AlgCAR) = toPreCAR n x := rfl
theorem algToPre_preToAlg (x : PreCAR) : algToPre (preToAlg x) = x := by
  obtain ⟨⟨n, y⟩, rfl⟩ := Quotient.exists_rep x
  rfl
theorem preToAlg_algToPre (x : AlgCAR) : preToAlg (algToPre x) = x := by
  obtain ⟨⟨n, y⟩, rfl⟩ := Quotient.exists_rep x
  rfl
noncomputable def preAlgEquiv : PreCAR ≃ AlgCAR where
  toFun := preToAlg
  invFun := algToPre
  left_inv := algToPre_preToAlg
  right_inv := preToAlg_algToPre
noncomputable instance preRing : Ring PreCAR := preAlgEquiv.ring
noncomputable instance preAlgebra : Algebra ℂ PreCAR := Equiv.algebra ℂ preAlgEquiv
noncomputable instance preStarRing : StarRing PreCAR := preAlgEquiv.starRing
noncomputable instance preStarModule : StarModule ℂ PreCAR := preAlgEquiv.starModule ℂ
noncomputable def preStarAlgEquiv : PreCAR ≃⋆ₐ[ℂ] AlgCAR where
  __ := Equiv.ringEquiv preAlgEquiv
  map_star' x := by
    change preToAlg (algToPre (star (preToAlg x))) = star (preToAlg x)
    exact preToAlg_algToPre _
  map_smul' r x := by
    simp [Equiv.smul_def]
noncomputable def algStageHom (n : ℕ) : Stage n →⋆ₐ[ℂ] AlgCAR where
  __ := DirectLimit.Algebra.of Stage (fun _ _ h => embed _ _ h) n
  map_star' _ := rfl
noncomputable def stageHom (n : ℕ) : Stage n →⋆ₐ[ℂ] PreCAR :=
  preStarAlgEquiv.symm.toStarAlgHom.comp (algStageHom n)
@[simp]
theorem stageHom_apply (n : ℕ) (x : Stage n) : stageHom n x = toPreCAR n x := by
  apply preAlgEquiv.injective
  rfl
theorem stageHom_injective (n : ℕ) : Function.Injective (stageHom n) :=
  fun x y h => (isometry_toPreCAR n).injective <| by simpa only [← stageHom_apply] using h
theorem exists_common_stage (x y : PreCAR) :
    ∃ n, ∃ a b : Stage n, stageHom n a = x ∧ stageHom n b = y := by
  obtain ⟨n, a, b, ha, hb⟩ :=
    DirectLimit.exists_eq_mk₂ (fun _ _ h => embed _ _ h) (preToAlg x) (preToAlg y)
  refine ⟨n, a, b, ?_, ?_⟩
  · apply preAlgEquiv.injective
    exact ha.symm
  · apply preAlgEquiv.injective
    exact hb.symm
noncomputable instance preNorm : Norm PreCAR where
  norm x := dist x 0
@[simp]
theorem norm_stageHom (n : ℕ) (x : Stage n) : ‖stageHom n x‖ = ‖x‖ := by
  rw [stageHom_apply]
  change dist (toPreCAR n x) 0 = ‖x‖
  rw [← map_zero (stageHom n), stageHom_apply, (isometry_toPreCAR n).dist_eq]
  exact dist_zero_right x
noncomputable instance preNormedAddCommGroup : NormedAddCommGroup PreCAR where
  toNorm := preNorm
  toAddCommGroup := preRing.toAddCommGroup
  toMetricSpace := Metric.instMetricSpaceInductiveLimit
  dist_eq x y := by
    obtain ⟨n, a, b, rfl, rfl⟩ := exists_common_stage x y
    rw [← map_neg, ← map_add, norm_stageHom]
    calc
      dist ((stageHom n) a) ((stageHom n) b) = dist a b := by
        simpa only [stageHom_apply] using (isometry_toPreCAR n).dist_eq a b
      _ = ‖-a + b‖ := NormedAddGroup.dist_eq a b
noncomputable instance preNormedRing : NormedRing PreCAR where
  __ := preNormedAddCommGroup
  __ := preRing
  norm_mul_le x y := by
    obtain ⟨n, a, b, rfl, rfl⟩ := exists_common_stage x y
    simpa only [← map_mul, norm_stageHom] using norm_mul_le a b
noncomputable instance preNormedSpace : NormedSpace ℂ PreCAR where
  norm_smul_le c x := by
    obtain ⟨n, a, b, ha, _⟩ := exists_common_stage x x
    rw [← ha]
    calc
      ‖c • stageHom n a‖ = ‖stageHom n (c • a)‖ := by rw [map_smul]
      _ = ‖c • a‖ := norm_stageHom n _
      _ ≤ ‖c‖ * ‖a‖ := norm_smul_le c a
      _ = ‖c‖ * ‖stageHom n a‖ := by rw [norm_stageHom]
noncomputable instance preNormedAlgebra : NormedAlgebra ℂ PreCAR where
  __ := preAlgebra
  norm_smul_le := preNormedSpace.norm_smul_le
noncomputable instance preCStarRing : CStarRing PreCAR where
  norm_mul_self_le x := by
    obtain ⟨n, a, b, ha, _⟩ := exists_common_stage x x
    rw [← ha]
    simpa only [← map_star, ← map_mul, norm_stageHom] using
      (CStarRing.norm_mul_self_le a)
noncomputable instance preSeparableSpace : TopologicalSpace.SeparableSpace PreCAR :=
  Metric.separableSpaceInductiveLimit_of_separableSpace isometry_stage
theorem dense_stageUnion : Dense (⋃ n, Set.range (stageHom n)) := by
  let current : MetricSpace PreCAR := inferInstance
  let original : MetricSpace PreCAR := Metric.instMetricSpaceInductiveLimit
  have hmetric : current = original := MetricSpace.ext (by rfl)
  change @Dense PreCAR current.toUniformSpace.toTopologicalSpace
    (⋃ n, Set.range (stageHom n))
  rw [hmetric]
  have hrange (n : ℕ) : Set.range (stageHom n) =
      Set.range (Metric.toInductiveLimit isometry_stage n) := by
    ext y
    constructor <;> rintro ⟨x, rfl⟩
    · exact ⟨x, stageHom_apply n x⟩
    · exact ⟨x, (stageHom_apply n x).symm⟩
  rw [show (⋃ n, Set.range (stageHom n)) =
      ⋃ n, Set.range (Metric.toInductiveLimit isometry_stage n) by
    apply congrArg (fun f : ℕ → Set PreCAR => ⋃ n, f n)
    funext n
    exact hrange n]
  exact Metric.dense_iUnion_range_toInductiveLimit isometry_stage
noncomputable instance preNontrivial : Nontrivial PreCAR :=
  ⟨⟨stageHom 0 0, stageHom 0 1, fun h => zero_ne_one (stageHom_injective 0 h)⟩⟩
abbrev Limit := UniformSpace.Completion PreCAR
private theorem limit_norm_smul_le (c : ℂ) (x : Limit) :
    ‖c • x‖ ≤ ‖c‖ * ‖x‖ := norm_smul_le c x
noncomputable instance limitNormedAlgebra : NormedAlgebra ℂ Limit where
  toAlgebra := (inferInstance : Algebra ℂ Limit)
  norm_smul_le := limit_norm_smul_le
noncomputable instance limitStar : Star Limit where
  star x := UniformSpace.Completion.map (star : PreCAR → PreCAR) x
@[simp]
theorem star_coe (x : PreCAR) : star (x : Limit) = (star x : PreCAR) :=
  UniformSpace.Completion.map_coe star_isometry.uniformContinuous x
theorem continuous_limit_star : Continuous (star : Limit → Limit) :=
  UniformSpace.Completion.continuous_map
noncomputable instance limitContinuousStar : ContinuousStar Limit :=
  ⟨continuous_limit_star⟩
noncomputable instance limitStarRing : StarRing Limit where
  star_involutive x := by
    refine UniformSpace.Completion.induction_on (α := PreCAR)
      (p := fun x => star (star x) = x) x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a
      simp only [star_coe, star_star]
  star_add x y := by
    refine UniformSpace.Completion.induction_on₂ (α := PreCAR) (β := PreCAR)
      (p := fun x y => star (x + y) = star x + star y) x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a b
      simp only [← UniformSpace.Completion.coe_add, star_coe, star_add]
  star_mul x y := by
    refine UniformSpace.Completion.induction_on₂ (α := PreCAR) (β := PreCAR)
      (p := fun x y => star (x * y) = star y * star x) x y ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro a b
      simp only [← UniformSpace.Completion.coe_mul, star_coe, star_mul]
noncomputable instance limitStarModule : StarModule ℂ Limit where
  star_smul c x := by
    refine UniformSpace.Completion.induction_on (α := PreCAR)
      (p := fun x => star (c • x) = star c • star x) x ?_ ?_
    · exact isClosed_eq
        (continuous_limit_star.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp continuous_limit_star)
    · intro a
      simp only [← UniformSpace.Completion.coe_smul, star_coe, star_smul]
noncomputable instance limitCStarRing : CStarRing Limit where
  norm_mul_self_le x := by
    refine UniformSpace.Completion.induction_on (α := PreCAR)
      (p := fun x => ‖x‖ * ‖x‖ ≤ ‖star x * x‖) x ?_ ?_
    · exact isClosed_le (continuous_norm.mul continuous_norm)
        (continuous_norm.comp (continuous_limit_star.mul continuous_id))
    · intro a
      simpa only [← UniformSpace.Completion.coe_mul, star_coe,
        UniformSpace.Completion.norm_coe] using CStarRing.norm_mul_self_le a
noncomputable instance limitCStarAlgebra : CStarAlgebra Limit where
  toNormedRing := (inferInstance : NormedRing Limit)
  toStarRing := limitStarRing
  toCompleteSpace := (inferInstance : CompleteSpace Limit)
  toCStarRing := limitCStarRing
  toNormedAlgebra := limitNormedAlgebra
  toStarModule := limitStarModule
noncomputable instance limitPartialOrder : PartialOrder Limit :=
  CStarAlgebra.spectralOrder Limit
noncomputable instance limitStarOrderedRing : StarOrderedRing Limit :=
  CStarAlgebra.spectralOrderedRing Limit
noncomputable instance limitNontrivial : Nontrivial Limit :=
  ⟨⟨((0 : PreCAR) : Limit), ((1 : PreCAR) : Limit), fun h =>
    zero_ne_one (UniformSpace.Completion.coe_injective PreCAR h)⟩⟩
noncomputable def toLimit : PreCAR →⋆ₐ[ℂ] Limit where
  toFun x := (x : Limit)
  map_one' := UniformSpace.Completion.coe_one PreCAR
  map_mul' := UniformSpace.Completion.coe_mul
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' := UniformSpace.Completion.coe_add
  commutes' _ := rfl
  map_star' x := (star_coe x).symm
noncomputable def ofStage (n : ℕ) : Stage n →⋆ₐ[ℂ] Limit :=
  toLimit.comp (stageHom n)
@[simp]
theorem ofStage_apply (n : ℕ) (x : Stage n) :
    ofStage n x = (stageHom n x : Limit) := rfl
@[simp]
theorem norm_ofStage (n : ℕ) (x : Stage n) : ‖ofStage n x‖ = ‖x‖ := by
  rw [ofStage_apply, UniformSpace.Completion.norm_coe, norm_stageHom]
theorem ofStage_injective (n : ℕ) : Function.Injective (ofStage n) :=
  AddMonoidHomClass.isometry_of_norm (ofStage n) (norm_ofStage n) |>.injective
@[simp]
theorem ofStage_step (n : ℕ) (x : Stage n) :
    ofStage (n + 1) (step n x) = ofStage n x := by
  simp only [ofStage_apply, stageHom_apply, toPreCAR_step]
theorem dense_stageRange : Dense (⋃ n, Set.range (ofStage n)) := by
  let U : Set PreCAR := ⋃ n, Set.range (stageHom n)
  let V : Set Limit := ⋃ n, Set.range (ofStage n)
  have himage : ((fun x : PreCAR => (x : Limit)) '' U) ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    rcases hn with ⟨a, rfl⟩
    exact Set.mem_iUnion.2 ⟨n, ⟨a, rfl⟩⟩
  have hrange : Set.range (fun x : PreCAR => (x : Limit)) ⊆ closure V :=
    let hcont : Continuous (fun x : PreCAR => (x : Limit)) :=
      UniformSpace.Completion.continuous_coe PreCAR
    (hcont.range_subset_closure_image_dense dense_stageUnion).trans (closure_mono himage)
  exact Dense.of_closure (UniformSpace.Completion.denseRange_coe.mono hrange)
noncomputable instance limitSeparableSpace : TopologicalSpace.SeparableSpace Limit :=
  UniformSpace.Completion.separableSpace_completion
theorem finrank_stage (n : ℕ) :
    Module.finrank ℂ (Stage n) = (2 ^ n) * (2 ^ n) := by
  change Module.finrank ℂ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = _
  rw [Module.finrank_matrix]
  simp
theorem not_finiteDimensional : ¬ FiniteDimensional ℂ Limit := by
  intro hfinite
  let k := Module.finrank ℂ Limit
  let n := k + 1
  have hle : Module.finrank ℂ (Stage n) ≤ k :=
    (ofStage n).toLinearMap.finrank_le_finrank_of_injective (ofStage_injective n)
  have hkpow : k < 2 ^ n := by
    exact (Nat.lt_succ_self k).trans n.lt_two_pow_self
  have hpowsq : 2 ^ n ≤ (2 ^ n) * (2 ^ n) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
  rw [finrank_stage] at hle
  exact (Nat.not_lt_of_ge hle) (hkpow.trans_le hpowsq)
@[simp]
theorem rootFunctional_embed (n : ℕ) : ∀ (m : ℕ) (h : n ≤ m) (x : Stage n),
    rootFunctional m (embed n m h x) = rootFunctional n x := by
  apply Nat.le_induction
  · intro x
    rw [embed_refl]
    rfl
  · intro m h ih x
    rw [embed_succ, StarAlgHom.comp_apply, rootFunctional_step, ih]
    exact h
noncomputable def algRootLinear : AlgCAR →ₗ[ℂ] ℂ :=
  DirectLimit.Module.lift ℂ ℕ Stage (fun _ _ h => embed _ _ h)
    (fun n => (rootFunctional n).toLinearMap)
    (fun i j hij x => rootFunctional_embed i j hij x)
@[simp]
theorem algRootLinear_stage (n : ℕ) (x : Stage n) :
    algRootLinear (algStageHom n x) = rootFunctional n x := rfl
noncomputable def preRootLinear : PreCAR →ₗ[ℂ] ℂ :=
  algRootLinear.comp preStarAlgEquiv.toAlgEquiv.toLinearEquiv.toLinearMap
@[simp]
theorem preRootLinear_stage (n : ℕ) (x : Stage n) :
    preRootLinear (stageHom n x) = rootFunctional n x := rfl
theorem norm_preRootLinear_le (x : PreCAR) : ‖preRootLinear x‖ ≤ ‖x‖ := by
  obtain ⟨n, a, b, ha, _⟩ := exists_common_stage x x
  rw [← ha, preRootLinear_stage, norm_stageHom]
  simpa [rootFunctional_apply] using
    (CStarMatrix.norm_entry_le_norm (M := a) (i := (0 : Fin (2 ^ n)))
      (j := (0 : Fin (2 ^ n))))
noncomputable def preRootFunctional : PreCAR →L[ℂ] ℂ :=
  preRootLinear.mkContinuous 1 fun x => by simpa using norm_preRootLinear_le x
@[simp]
theorem preRootFunctional_stage (n : ℕ) (x : Stage n) :
    preRootFunctional (stageHom n x) = rootFunctional n x := rfl
noncomputable def rootState : Limit →L[ℂ] ℂ :=
  preRootFunctional.extend (UniformSpace.Completion.toComplL : PreCAR →L[ℂ] Limit)
@[simp]
theorem rootState_coe (x : PreCAR) : rootState (x : Limit) = preRootFunctional x := by
  exact ContinuousLinearMap.extend_eq preRootFunctional
    UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe PreCAR) x
@[simp]
theorem rootState_stage (n : ℕ) (x : Stage n) :
    rootState (ofStage n x) = rootFunctional n x := by
  rw [ofStage_apply, rootState_coe, preRootFunctional_stage]
theorem preRootFunctional_star_mul_self_nonneg (x : PreCAR) :
    0 ≤ preRootFunctional (star x * x) := by
  obtain ⟨n, a, b, ha, _⟩ := exists_common_stage x x
  rw [← ha, ← map_star, ← map_mul, preRootFunctional_stage]
  exact rootLinear_nonneg n (star a * a) (star_mul_self_nonneg a)
theorem rootState_star_mul_self_nonneg (x : Limit) :
    0 ≤ rootState (star x * x) := by
  refine UniformSpace.Completion.induction_on (α := PreCAR)
    (p := fun x => 0 ≤ rootState (star x * x)) x ?_ ?_
  · exact isClosed_le continuous_const
      (rootState.continuous.comp (continuous_limit_star.mul continuous_id))
  · intro a
    simpa only [← UniformSpace.Completion.coe_mul, star_coe, rootState_coe] using
      preRootFunctional_star_mul_self_nonneg a
theorem rootState_nonneg (x : Limit) (hx : 0 ≤ x) : 0 ≤ rootState x := by
  rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx with ⟨y, rfl⟩
  exact rootState_star_mul_self_nonneg y
@[simp]
theorem rootState_one : rootState (1 : Limit) = 1 := by
  have hone : ofStage 0 (1 : Stage 0) = (1 : Limit) := map_one (ofStage 0)
  rw [← hone, rootState_stage]
  exact rootPositiveFunctional_one 0
theorem rootState_mem_stateSpace : rootState ∈ MX.C.stateSpace Limit :=
  ⟨rootState_nonneg, rootState_one⟩
noncomputable def restrictState (n : ℕ) (phi : Limit →L[ℂ] ℂ) : Stage n →L[ℂ] ℂ :=
  phi.comp ((ofStage n).toLinearMap.mkContinuous 1 fun x => by
    simpa using (le_of_eq (norm_ofStage n x)))
@[simp]
theorem restrictState_apply (n : ℕ) (phi : Limit →L[ℂ] ℂ) (x : Stage n) :
    restrictState n phi x = phi (ofStage n x) := rfl
theorem restrictState_mem_stateSpace (n : ℕ) (phi : Limit →L[ℂ] ℂ)
    (hphi : phi ∈ MX.C.stateSpace Limit) :
    restrictState n phi ∈ MX.C.stateSpace (Stage n) := by
  constructor
  · intro x hx
    letI : NonnegSpectrumClass ℝ (Stage n) :=
      CStarAlgebra.instNonnegSpectrumClass'
    letI : NonUnitalContinuousFunctionalCalculus ℂ (Stage n) IsStarNormal :=
      (IsStarNormal.instNonUnitalContinuousFunctionalCalculus
        (A := Stage n)).toNonUnitalContinuousFunctionalCalculus
    letI : NonUnitalContinuousFunctionalCalculus ℝ (Stage n) IsSelfAdjoint :=
      IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
    rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx with ⟨y, rfl⟩
    change 0 ≤ phi (ofStage n (star y * y))
    apply hphi.1
    simpa only [map_mul, map_star] using star_mul_self_nonneg (ofStage n y)
  · rw [restrictState_apply, map_one, hphi.2]
theorem eq_rootState_of_restrict (phi : Limit →L[ℂ] ℂ)
    (hphi : ∀ n, restrictState n phi = rootFunctional n) : phi = rootState := by
  apply ContinuousLinearMap.coeFn_injective
  exact phi.continuous.ext_on dense_stageRange rootState.continuous fun x hx => by
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    rcases hn with ⟨a, rfl⟩
    calc
      phi (ofStage n a) = restrictState n phi a := rfl
      _ = rootFunctional n a := DFunLike.congr_fun (hphi n) a
      _ = rootState (ofStage n a) := (rootState_stage n a).symm
theorem isPureState_rootState : MX.C.IsPureState Limit rootState := by
  rw [MX.C.IsPureState, mem_extremePoints_iff_left]
  refine ⟨rootState_mem_stateSpace, ?_⟩
  intro phi₁ hphi₁ phi₂ hphi₂ hsegment
  rcases hsegment with ⟨a, b, ha, hb, hab, hcomb⟩
  apply eq_rootState_of_restrict phi₁
  intro n
  have hcomb_n : a • restrictState n phi₁ + b • restrictState n phi₂ =
      rootFunctional n := by
    apply ContinuousLinearMap.ext
    intro x
    have hx := congrArg (fun psi : Limit →L[ℂ] ℂ => psi (ofStage n x)) hcomb
    calc
      (a • restrictState n phi₁ + b • restrictState n phi₂) x =
          (a • phi₁ + b • phi₂) (ofStage n x) := rfl
      _ = rootState (ofStage n x) := hx
      _ = rootFunctional n x := rootState_stage n x
  have hpure := isPureState_rootFunctional n
  rw [MX.C.IsPureState, mem_extremePoints_iff_left] at hpure
  exact hpure.2 (restrictState n phi₁)
    (restrictState_mem_stateSpace n phi₁ hphi₁)
    (restrictState n phi₂) (restrictState_mem_stateSpace n phi₂ hphi₂)
    ⟨a, b, ha, hb, hab, hcomb_n⟩
theorem step_rootProjection_mul (n : ℕ) :
    step n (rootProjection n) * rootProjection (n + 1) = rootProjection (n + 1) := by
  let p := rootProjection (n + 1)
  let q := step n (rootProjection n)
  have hp : IsStarProjection p := isStarProjection_rootProjection (n + 1)
  have hq : IsStarProjection q := (isStarProjection_rootProjection n).map (step n)
  have hentry : rootFunctional (n + 1) q = 1 := by
    change rootFunctional (n + 1) (step n (rootProjection n)) = 1
    rw [rootFunctional_step, rootFunctional_apply]
    simp [rootProjection]
  have hsand : p * q * p = p := by
    calc
      p * q * p = rootFunctional (n + 1) q • p := rootProjection_mul_mul (n + 1) q
      _ = p := by rw [hentry, one_smul]
  have hz : star (q * p - p) * (q * p - p) = 0 := by
    rw [star_sub, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]
    noncomm_ring [hp.isIdempotentElem.eq, hsand]
    rw [← mul_assoc q q p, hq.isIdempotentElem.eq]
    simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    have h := CStarRing.norm_star_mul_self (x := q * p - p)
    rw [hz, norm_zero] at h
    nlinarith [norm_nonneg (q * p - p)]))
noncomputable def rootFlag (n : ℕ) : Limit :=
  ofStage n (rootProjection n)
@[simp]
theorem rootFlag_zero : rootFlag 0 = 1 := by
  rw [rootFlag]
  have hp : rootProjection 0 = (1 : Stage 0) := by
    apply CStarMatrix.ext
    intro i j
    fin_cases i
    fin_cases j
    simp [rootProjection]
  rw [hp, map_one]
theorem isStarProjection_rootFlag (n : ℕ) : IsStarProjection (rootFlag n) :=
  (isStarProjection_rootProjection n).map (ofStage n)
@[simp]
theorem rootState_rootFlag (n : ℕ) : rootState (rootFlag n) = 1 := by
  rw [rootFlag, rootState_stage, rootFunctional_apply]
  simp [rootProjection]
theorem rootFlag_succ_le (n : ℕ) : rootFlag (n + 1) ≤ rootFlag n := by
  apply (isStarProjection_rootFlag (n + 1)).le_iff_mul_eq_right
    (isStarProjection_rootFlag n) |>.2
  change ofStage n (rootProjection n) * ofStage (n + 1) (rootProjection (n + 1)) =
    ofStage (n + 1) (rootProjection (n + 1))
  rw [← ofStage_step n (rootProjection n), ← map_mul]
  exact congrArg (ofStage (n + 1)) (step_rootProjection_mul n)
theorem antitone_rootFlag : Antitone rootFlag :=
  antitone_nat_of_succ_le rootFlag_succ_le
@[simp]
theorem ofStage_embed (n m : ℕ) (h : n ≤ m) (x : Stage n) :
    ofStage m (embed n m h x) = ofStage n x := by
  simp only [ofStage_apply, stageHom_apply, toPreCAR_embed]
theorem rootFlag_mul_ofStage_mul (m n : ℕ) (h : m ≤ n) (x : Stage m) :
    rootFlag n * ofStage m x * rootFlag n =
      rootState (ofStage m x) • rootFlag n := by
  rw [← ofStage_embed m n h x]
  change ofStage n (rootProjection n) * ofStage n (embed m n h x) *
      ofStage n (rootProjection n) =
    rootState (ofStage n (embed m n h x)) • ofStage n (rootProjection n)
  rw [← map_mul, ← map_mul, rootProjection_mul_mul, map_smul,
    rootState_stage]
  rfl
noncomputable def compressionError (n : ℕ) (x : Limit) : Limit :=
  rootFlag n * x * rootFlag n - rootState x • rootFlag n
theorem compressionError_sub (n : ℕ) (x y : Limit) :
    compressionError n x - compressionError n y = compressionError n (x - y) := by
  simp only [compressionError, map_sub, sub_smul]
  noncomm_ring
theorem norm_compressionError_le (n : ℕ) (x : Limit) :
    ‖compressionError n x‖ ≤ (1 + ‖rootState‖) * ‖x‖ := by
  have hq := (isStarProjection_rootFlag n).norm_le
  have hleft : ‖rootFlag n * x * rootFlag n‖ ≤ ‖x‖ := by
    calc
      ‖rootFlag n * x * rootFlag n‖ ≤ ‖rootFlag n‖ * ‖x‖ * ‖rootFlag n‖ := by
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _))
      _ ≤ 1 * ‖x‖ * 1 := by gcongr
      _ = ‖x‖ := by ring
  have hright : ‖rootState x • rootFlag n‖ ≤ ‖rootState‖ * ‖x‖ := by
    rw [norm_smul]
    calc
      ‖rootState x‖ * ‖rootFlag n‖ ≤ (‖rootState‖ * ‖x‖) * 1 := by
        gcongr
        exact rootState.le_opNorm x
      _ = ‖rootState‖ * ‖x‖ := mul_one _
  calc
    ‖compressionError n x‖ ≤
        ‖rootFlag n * x * rootFlag n‖ + ‖rootState x • rootFlag n‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖rootState‖ * ‖x‖ := add_le_add hleft hright
    _ = (1 + ‖rootState‖) * ‖x‖ := by ring
theorem compressionError_ofStage (m n : ℕ) (h : m ≤ n) (x : Stage m) :
    compressionError n (ofStage m x) = 0 := by
  rw [compressionError, rootFlag_mul_ofStage_mul m n h x, sub_self]
theorem tendsto_norm_compressionError (x : Limit) :
    Filter.Tendsto (fun n => ‖compressionError n x‖) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden : 0 < ‖rootState‖ + 2 := by positivity
  obtain ⟨y, hy, hyx⟩ := dense_stageRange.exists_dist_lt x (div_pos hε hden)
  rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
  rcases hm with ⟨a, rfl⟩
  refine ⟨m, fun n hn => ?_⟩
  have hzero : compressionError n (ofStage m a) = 0 :=
    compressionError_ofStage m n hn a
  have hdist : ‖x - ofStage m a‖ < ε / (‖rootState‖ + 2) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hyx
  have hlarge : (‖rootState‖ + 2) * ‖x - ofStage m a‖ < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hden).mp hdist
  have hcoeff : 1 + ‖rootState‖ ≤ ‖rootState‖ + 2 := by linarith
  have herr : ‖compressionError n x‖ < ε := by
    calc
      ‖compressionError n x‖ =
          ‖compressionError n x - compressionError n (ofStage m a)‖ := by rw [hzero, sub_zero]
      _ = ‖compressionError n (x - ofStage m a)‖ := by rw [compressionError_sub]
      _ ≤ (1 + ‖rootState‖) * ‖x - ofStage m a‖ := norm_compressionError_le n _
      _ ≤ (‖rootState‖ + 2) * ‖x - ofStage m a‖ := by
        gcongr
      _ < ε := hlarge
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using herr
end MX.C.CAR_H1
end
section
namespace MX.C
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
def finiteRowAverage {n : ℕ} (x : Fin n → A) (b : A) : A :=
  ∑ i, x i * b * star (x i)
theorem finiteRowAverage_nonneg {n : ℕ} (x : Fin n → A)
    {b : A} (hb : 0 ≤ b) : 0 ≤ finiteRowAverage x b := by
  unfold finiteRowAverage
  apply Finset.sum_nonneg
  intro i _
  exact star_right_conjugate_nonneg hb (x i)
@[simp] theorem finiteRowAverage_one {n : ℕ} (x : Fin n → A) :
    finiteRowAverage x 1 = ∑ i, x i * star (x i) := by
  simp [finiteRowAverage]
def HasFiniteRowAveraging (A : Type u)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (F : Finset A) (epsilon : ℝ), 0 < epsilon →
    ∃ (n : ℕ) (x : Fin n → A),
      (∑ i, x i * star (x i) = 1) ∧
      ∀ a ∈ F, ∀ b : A,
        ‖a * finiteRowAverage x b - finiteRowAverage x b * a‖ ≤
          epsilon * ‖b‖
end MX.C
end
section
open scoped ComplexOrder
namespace MX.C
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]
theorem norm_apply_le_four (f : A →ₚ[ℂ] B) (hf : f 1 = 1) (a : A) :
    ‖f a‖ ≤ 4 * ‖a‖ := by
  obtain ⟨y, hy_nonneg, hy_norm, hy⟩ := CStarAlgebra.exists_sum_four_nonneg a
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul]
  apply (norm_sum_le _ _).trans
  have hI : ‖(Complex.I : ℂ)‖ = 1 := by norm_num
  simp only [norm_smul, norm_pow, hI, one_pow, one_mul]
  calc
    ∑ i : Fin 4, ‖f (y i)‖ ≤ ∑ _i : Fin 4, ‖a‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖f (y i)‖ ≤ ‖f 1‖ * ‖y i‖ := f.norm_apply_le_of_nonneg _ (hy_nonneg i)
        _ ≤ 1 * ‖a‖ := by rw [hf, norm_one]; gcongr; exact hy_norm i
        _ = ‖a‖ := one_mul _
    _ = 4 * ‖a‖ := by simp
end MX.C
end
section
open scoped InnerProduct
namespace MX.A.Representation
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem inner_map_star_apply (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (x y : A) :
    inner ℂ (pi (star x) ξ) (pi (star y) ξ) =
      vectorFunctional pi ξ (x * star y) := by
  simpa only [star_star] using
    (vectorFunctional_star_mul pi ξ (star x) (star y)).symm
theorem vectorFunctional_map_star (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (x a : A) :
    vectorFunctional pi (pi (star x) ξ) a =
      vectorFunctional pi ξ (x * a * star x) := by
  calc
    vectorFunctional pi (pi (star x) ξ) a =
        inner ℂ (pi (star x) ξ) (pi (a * star x) ξ) := by
      rw [vectorFunctional_apply, map_mul]
      rfl
    _ = vectorFunctional pi ξ (star (star x) * (a * star x)) := by
      exact (vectorFunctional_star_mul pi ξ (star x) (a * star x)).symm
    _ = vectorFunctional pi ξ (x * a * star x) := by
      simp only [star_star, mul_assoc]
theorem inner_map_star_family (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    {n : ℕ} (x : Fin n → A) (i j : Fin n) :
    inner ℂ (pi (star (x i)) ξ) (pi (star (x j)) ξ) =
      vectorFunctional pi ξ (x i * star (x j)) :=
  inner_map_star_apply pi ξ (x i) (x j)
theorem sum_inner_map_star_self (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    {n : ℕ} (x : Fin n → A) :
    ∑ i, inner ℂ (pi (star (x i)) ξ) (pi (star (x i)) ξ) =
      vectorFunctional pi ξ (∑ i, x i * star (x i)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact inner_map_star_apply pi ξ (x i) (x i)
theorem sum_norm_sq_map_star_eq (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    {n : ℕ} (x : Fin n → A) (hx : ∑ i, x i * star (x i) = 1) :
    ∑ i, ‖pi (star (x i)) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  calc
    ∑ i, ‖pi (star (x i)) ξ‖ ^ 2 =
        ∑ i, (inner ℂ (pi (star (x i)) ξ) (pi (star (x i)) ξ)).re := by
      apply Finset.sum_congr rfl
      intro i _
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (pi (star (x i)) ξ)
    _ = (∑ i, inner ℂ (pi (star (x i)) ξ) (pi (star (x i)) ξ)).re := by
      symm
      simpa using
        (Complex.re_sum (Finset.univ : Finset (Fin n))
          (fun i => inner ℂ (pi (star (x i)) ξ) (pi (star (x i)) ξ)))
    _ = (vectorFunctional pi ξ (∑ i, x i * star (x i))).re := by
      rw [sum_inner_map_star_self]
    _ = (inner ℂ ξ ξ).re := by
      simp only [hx, vectorFunctional_apply, map_one, one_apply_eq_self]
    _ = ‖ξ‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) ξ).symm
end MX.A.Representation
end
section
open scoped ComplexOrder Matrix
namespace MX.C.CAR_H1
noncomputable def matrixUnit (n : ℕ) (i j : Fin (2 ^ n)) : Stage n :=
  CStarMatrix.ofMatrix (Matrix.single i j 1)
@[simp] theorem matrixUnit_apply (n : ℕ) (i j k l : Fin (2 ^ n)) :
    matrixUnit n i j k l = if i = k ∧ j = l then 1 else 0 := by
  simp [matrixUnit, Matrix.single]
@[simp] theorem star_matrixUnit (n : ℕ) (i j : Fin (2 ^ n)) :
    star (matrixUnit n i j) = matrixUnit n j i := by
  ext k l
  simp [matrixUnit, CStarMatrix.star_apply, Matrix.single, and_comm]
@[simp] theorem matrixUnit_mul_same (n : ℕ) (i j k : Fin (2 ^ n)) :
    matrixUnit n i j * matrixUnit n j k = matrixUnit n i k := by
  change CStarMatrix.ofMatrix (Matrix.single i j 1 * Matrix.single j k 1) = _
  rw [Matrix.single_mul_single_same]
  simp [matrixUnit]
@[simp] theorem matrixUnit_mul_of_ne (n : ℕ) (i j k l : Fin (2 ^ n)) (h : j ≠ k) :
    matrixUnit n i j * matrixUnit n k l = 0 := by
  change CStarMatrix.ofMatrix (Matrix.single i j 1 * Matrix.single k l 1) = _
  rw [Matrix.single_mul_single_of_ne _ _ _ _ h]
  rfl
@[simp] theorem sum_matrixUnit_diag (n : ℕ) :
    ∑ i : Fin (2 ^ n), matrixUnit n i i = 1 := by
  change CStarMatrix.ofMatrix (∑ i : Fin (2 ^ n), Matrix.single i i 1) = _
  rw [Matrix.sum_single_one]
  rfl
noncomputable def limitMatrixUnit (n : ℕ) (i j : Fin (2 ^ n)) : Limit :=
  ofStage n (matrixUnit n i j)
@[simp] theorem star_limitMatrixUnit (n : ℕ) (i j : Fin (2 ^ n)) :
    star (limitMatrixUnit n i j) = limitMatrixUnit n j i := by
  rw [limitMatrixUnit, ← map_star, star_matrixUnit]
  rfl
@[simp] theorem limitMatrixUnit_mul (n : ℕ) (i j k l : Fin (2 ^ n)) :
    limitMatrixUnit n i j * limitMatrixUnit n k l =
      if j = k then limitMatrixUnit n i l else 0 := by
  by_cases h : j = k
  · subst k
    rw [limitMatrixUnit, limitMatrixUnit, ← map_mul, matrixUnit_mul_same]
    simp [limitMatrixUnit]
  · rw [limitMatrixUnit, limitMatrixUnit, ← map_mul, matrixUnit_mul_of_ne _ _ _ _ _ h,
      map_zero]
    simp [h]
@[simp] theorem sum_limitMatrixUnit_diag (n : ℕ) :
    ∑ i : Fin (2 ^ n), limitMatrixUnit n i i = 1 := by
  calc
    ∑ i : Fin (2 ^ n), limitMatrixUnit n i i =
        ofStage n (∑ i : Fin (2 ^ n), matrixUnit n i i) := by
          rw [map_sum]
          rfl
    _ = 1 := by rw [sum_matrixUnit_diag, map_one]
noncomputable def rowAverageLinear (n : ℕ) : Limit →ₗ[ℂ] Limit where
  toFun b := ∑ i : Fin (2 ^ n),
    limitMatrixUnit n i 0 * b * limitMatrixUnit n 0 i
  map_add' b c := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c b := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      limitMatrixUnit n i 0 * ((algebraMap ℂ Limit) c * b) *
          limitMatrixUnit n 0 i =
          (limitMatrixUnit n i 0 * (algebraMap ℂ Limit) c) * b *
            limitMatrixUnit n 0 i := by simp only [mul_assoc]
      _ = ((algebraMap ℂ Limit) c * limitMatrixUnit n i 0) * b *
            limitMatrixUnit n 0 i := by
              rw [Algebra.commutes c (limitMatrixUnit n i 0)]
      _ = (algebraMap ℂ Limit) c *
          (limitMatrixUnit n i 0 * b * limitMatrixUnit n 0 i) := by
            simp only [mul_assoc]
@[simp] theorem rowAverageLinear_apply (n : ℕ) (b : Limit) :
    rowAverageLinear n b = ∑ i : Fin (2 ^ n),
      limitMatrixUnit n i 0 * b * limitMatrixUnit n 0 i := rfl
@[simp] theorem rowAverageLinear_one (n : ℕ) : rowAverageLinear n 1 = 1 := by
  simp [rowAverageLinear]
theorem rowAverageLinear_nonneg (n : ℕ) (b : Limit) (hb : 0 ≤ b) :
    0 ≤ rowAverageLinear n b := by
  rw [rowAverageLinear_apply]
  apply Finset.sum_nonneg
  intro i _
  simpa only [star_limitMatrixUnit] using
    (star_right_conjugate_nonneg hb (limitMatrixUnit n i 0))
noncomputable def rowAveragePositive (n : ℕ) : Limit →ₚ[ℂ] Limit :=
  PositiveLinearMap.mk₀ (rowAverageLinear n) (rowAverageLinear_nonneg n)
theorem norm_rowAverageLinear_le (n : ℕ) (b : Limit) :
    ‖rowAverageLinear n b‖ ≤ 4 * ‖b‖ := by
  exact MX.C.norm_apply_le_four (rowAveragePositive n)
    (rowAverageLinear_one n) b
noncomputable def rowAverage (n : ℕ) : Limit →L[ℂ] Limit :=
  (rowAverageLinear n).mkContinuous 4 (norm_rowAverageLinear_le n)
@[simp] theorem rowAverage_apply (n : ℕ) (b : Limit) :
    rowAverage n b = rowAverageLinear n b := rfl
noncomputable def commutatorAverageLinear (n : ℕ) (a : Limit) : Limit →ₗ[ℂ] Limit where
  toFun b := a * rowAverageLinear n b - rowAverageLinear n b * a
  map_add' b c := by simp only [map_add, mul_add, add_mul, sub_add_sub_comm]
  map_smul' c b := by
    rw [map_smul]
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [mul_sub]
    congr 1
    · calc
        a * ((algebraMap ℂ Limit) c * rowAverageLinear n b) =
            (a * (algebraMap ℂ Limit) c) * rowAverageLinear n b := by
              rw [mul_assoc]
        _ = ((algebraMap ℂ Limit) c * a) * rowAverageLinear n b := by
              rw [Algebra.commutes c a]
        _ = (algebraMap ℂ Limit) c * (a * rowAverageLinear n b) := by
              rw [mul_assoc]
    · rw [mul_assoc]
theorem norm_commutatorAverageLinear_le (n : ℕ) (a b : Limit) :
    ‖commutatorAverageLinear n a b‖ ≤ (8 * ‖a‖) * ‖b‖ := by
  change ‖a * rowAverageLinear n b - rowAverageLinear n b * a‖ ≤ _
  calc
    ‖a * rowAverageLinear n b - rowAverageLinear n b * a‖ ≤
        ‖a * rowAverageLinear n b‖ + ‖rowAverageLinear n b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖rowAverageLinear n b‖ + ‖rowAverageLinear n b‖ * ‖a‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖a‖ * ‖rowAverageLinear n b‖ := by ring
    _ ≤ 2 * ‖a‖ * (4 * ‖b‖) := by
      gcongr
      exact norm_rowAverageLinear_le n b
    _ = (8 * ‖a‖) * ‖b‖ := by ring
noncomputable def commutatorAverage (n : ℕ) (a : Limit) : Limit →L[ℂ] Limit :=
  (commutatorAverageLinear n a).mkContinuous (8 * ‖a‖)
    (norm_commutatorAverageLinear_le n a)
@[simp] theorem commutatorAverage_apply (n : ℕ) (a b : Limit) :
    commutatorAverage n a b =
      a * rowAverageLinear n b - rowAverageLinear n b * a := rfl
theorem limitMatrixUnit_commute_rowAverage (n : ℕ) (k l : Fin (2 ^ n)) (b : Limit) :
    limitMatrixUnit n k l * rowAverageLinear n b =
      rowAverageLinear n b * limitMatrixUnit n k l := by
  calc
    limitMatrixUnit n k l * rowAverageLinear n b =
        ∑ i : Fin (2 ^ n), limitMatrixUnit n k l *
          (limitMatrixUnit n i 0 * b * limitMatrixUnit n 0 i) := by
            rw [rowAverageLinear_apply, Finset.mul_sum]
    _ = limitMatrixUnit n k 0 * b * limitMatrixUnit n 0 l := by
      rw [Finset.sum_eq_single l]
      · simp [← mul_assoc]
      · intro i _ hil
        have hli : l ≠ i := Ne.symm hil
        simp [← mul_assoc, hli]
      · simp
    _ = ∑ i : Fin (2 ^ n),
        (limitMatrixUnit n i 0 * b * limitMatrixUnit n 0 i) *
          limitMatrixUnit n k l := by
      rw [Finset.sum_eq_single k]
      · simp [mul_assoc]
      · intro i _ hik
        simp [mul_assoc, hik]
      · simp
    _ = rowAverageLinear n b * limitMatrixUnit n k l := by
      rw [rowAverageLinear_apply, Finset.sum_mul]
theorem stage_eq_sum_smul_matrixUnit (n : ℕ) (c : Stage n) :
    c = ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n), c i j • matrixUnit n i j := by
  apply (CStarMatrix.ofMatrixₗ (R := ℂ)).symm.injective
  simp only [map_sum, map_smul]
  change CStarMatrix.ofMatrix.symm c =
    ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n),
      c i j • Matrix.single i j 1
  rw [Matrix.matrix_eq_sum_single (CStarMatrix.ofMatrix.symm c)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ext k l
  simp [Matrix.single]
theorem ofStage_eq_sum_smul_limitMatrixUnit (n : ℕ) (c : Stage n) :
    ofStage n c =
      ∑ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n), c i j • limitMatrixUnit n i j := by
  conv_lhs => rw [stage_eq_sum_smul_matrixUnit n c]
  simp only [map_sum, map_smul, limitMatrixUnit]
theorem ofStage_commute_rowAverage (n : ℕ) (c : Stage n) (b : Limit) :
    ofStage n c * rowAverageLinear n b = rowAverageLinear n b * ofStage n c := by
  rw [ofStage_eq_sum_smul_limitMatrixUnit]
  apply (Commute.sum_left Finset.univ _ _ fun i _ =>
    Commute.sum_left Finset.univ _ _ fun j _ => ?_).eq
  exact (show Commute (limitMatrixUnit n i j) (rowAverageLinear n b) from
    limitMatrixUnit_commute_rowAverage n i j b).smul_left (c i j)
theorem exists_stage_approx (a : Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ n, ∃ c : Stage n, ‖a - ofStage n c‖ < epsilon := by
  obtain ⟨y, hy, hya⟩ := dense_stageRange.exists_dist_lt a hepsilon
  rcases Set.mem_iUnion.mp hy with ⟨n, hn⟩
  rcases hn with ⟨c, rfl⟩
  exact ⟨n, c, by simpa only [dist_eq_norm, norm_sub_rev] using hya⟩
theorem exists_common_stage_approx (F : Finset Limit) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ n, ∀ a ∈ F, ∃ c : Stage n, ‖a - ofStage n c‖ < epsilon := by
  classical
  induction F using Finset.induction with
  | empty =>
      exact ⟨0, by simp⟩
  | @insert a F ha ih =>
      obtain ⟨n, c, hc⟩ := exists_stage_approx a hepsilon
      obtain ⟨m, hm⟩ := ih
      refine ⟨max n m, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · refine ⟨embed n (max n m) (le_max_left n m) c, ?_⟩
        simpa only [ofStage_embed] using hc
      · obtain ⟨d, hd⟩ := hm x hx
        refine ⟨embed m (max n m) (le_max_right n m) d, ?_⟩
        simpa only [ofStage_embed] using hd
theorem norm_commutator_rowAverage_le (n : ℕ) (a b : Limit) (c : Stage n) :
    ‖a * rowAverageLinear n b - rowAverageLinear n b * a‖ ≤
      8 * ‖a - ofStage n c‖ * ‖b‖ := by
  let p := rowAverageLinear n b
  let d := a - ofStage n c
  have hcomm : ofStage n c * p = p * ofStage n c :=
    ofStage_commute_rowAverage n c b
  have hid : a * p - p * a = d * p - p * d := by
    dsimp only [d]
    noncomm_ring [hcomm]
  rw [hid]
  calc
    ‖d * p - p * d‖ ≤ ‖d * p‖ + ‖p * d‖ := norm_sub_le _ _
    _ ≤ ‖d‖ * ‖p‖ + ‖p‖ * ‖d‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖d‖ * ‖p‖ := by ring
    _ ≤ 2 * ‖d‖ * (4 * ‖b‖) := by
      gcongr
      exact norm_rowAverageLinear_le n b
    _ = 8 * ‖a - ofStage n c‖ * ‖b‖ := by
      dsimp only [d]
      ring
theorem norm_commutatorAverage_le_of_stage (n : ℕ) (a : Limit) (c : Stage n) :
    ‖commutatorAverage n a‖ ≤ 8 * ‖a - ofStage n c‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  simpa only [commutatorAverage_apply, mul_assoc] using
    norm_commutator_rowAverage_le n a b c
@[simp] theorem row_isometry_sum (n : ℕ) :
    ∑ i : Fin (2 ^ n), limitMatrixUnit n i 0 * star (limitMatrixUnit n i 0) = 1 := by
  simpa using sum_limitMatrixUnit_diag n
theorem map_row_isometry_sum
    {B : Type*} [Semiring B] [StarRing B] [Algebra ℂ B]
    (rho : Limit →⋆ₐ[ℂ] B) (n : ℕ) :
    ∑ i : Fin (2 ^ n),
      rho (limitMatrixUnit n i 0) * star (rho (limitMatrixUnit n i 0)) = 1 := by
  calc
    ∑ i : Fin (2 ^ n),
        rho (limitMatrixUnit n i 0) * star (rho (limitMatrixUnit n i 0)) =
        ∑ i : Fin (2 ^ n), rho
          (limitMatrixUnit n i 0 * star (limitMatrixUnit n i 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul, map_star]
    _ = rho (∑ i : Fin (2 ^ n),
        limitMatrixUnit n i 0 * star (limitMatrixUnit n i 0)) := by
          rw [map_sum]
    _ = 1 := by rw [row_isometry_sum, map_one]
theorem map_row_isometry_sum_mul
    {B : Type*} [Semiring B] [StarRing B] [Algebra ℂ B]
    (rho : Limit →⋆ₐ[ℂ] B) (n : ℕ) (E : B) :
    (∑ i : Fin (2 ^ n),
      rho (limitMatrixUnit n i 0) * star (rho (limitMatrixUnit n i 0))) * E = E := by
  rw [map_row_isometry_sum rho n, one_mul]
theorem sum_norm_sq_map_limitMatrixUnit_star
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rho : Limit →⋆ₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) (ξ : H) :
    ∑ i : Fin (2 ^ n),
      ‖rho (star (limitMatrixUnit n i 0)) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  exact MX.A.Representation.sum_norm_sq_map_star_eq
    rho ξ (fun i => limitMatrixUnit n i 0) (row_isometry_sum n)
theorem exists_row_approx_central (F : Finset Limit) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ n,
      (∑ i : Fin (2 ^ n),
        limitMatrixUnit n i 0 * star (limitMatrixUnit n i 0) = 1) ∧
      ∀ a ∈ F, ∀ b : Limit,
        ‖a * rowAverageLinear n b - rowAverageLinear n b * a‖ ≤ epsilon * ‖b‖ := by
  obtain ⟨n, hn⟩ := exists_common_stage_approx F (show 0 < epsilon / 8 by positivity)
  refine ⟨n, row_isometry_sum n, ?_⟩
  intro a ha b
  obtain ⟨c, hc⟩ := hn a ha
  calc
    ‖a * rowAverageLinear n b - rowAverageLinear n b * a‖ ≤
        8 * ‖a - ofStage n c‖ * ‖b‖ := norm_commutator_rowAverage_le n a b c
    _ ≤ epsilon * ‖b‖ := by
      gcongr
      exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 8)).mp hc |>.le
theorem hasFiniteRowAveraging_limit :
    MX.C.HasFiniteRowAveraging Limit := by
  intro F epsilon hepsilon
  obtain ⟨n, hrow, hcomm⟩ := exists_row_approx_central F hepsilon
  refine ⟨2 ^ n, (fun i => limitMatrixUnit n i 0), hrow, ?_⟩
  intro a ha b
  simpa only [MX.C.finiteRowAverage,
    star_limitMatrixUnit, rowAverageLinear_apply] using hcomm a ha b
theorem exists_row_average_opNorm_lt (F : Finset Limit) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ n,
      (∑ i : Fin (2 ^ n),
        limitMatrixUnit n i 0 * star (limitMatrixUnit n i 0) = 1) ∧
      ∀ a ∈ F, ‖commutatorAverage n a‖ < epsilon := by
  obtain ⟨n, hn⟩ := exists_common_stage_approx F (show 0 < epsilon / 8 by positivity)
  refine ⟨n, row_isometry_sum n, ?_⟩
  intro a ha
  obtain ⟨c, hc⟩ := hn a ha
  calc
    ‖commutatorAverage n a‖ ≤ 8 * ‖a - ofStage n c‖ :=
      norm_commutatorAverage_le_of_stage n a c
    _ < epsilon := (lt_div_iff₀' (by norm_num : (0 : ℝ) < 8)).mp hc
end MX.C.CAR_H1
end
section
open scoped CStarAlgebra
namespace MX.C
universe u v
variable {A : Type u}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def compactPreimageIdeal [NonUnitalCStarAlgebra A]
    (rho : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a | rho a ∈ compactOperator (RingHom.id ℂ) H H}
    (by
      change rho 0 ∈ compactOperator (RingHom.id ℂ) H H
      rw [map_zero]
      exact Submodule.zero_mem _)
    (fun {x y} hx hy => by
      change rho x ∈ compactOperator (RingHom.id ℂ) H H at hx
      change rho y ∈ compactOperator (RingHom.id ℂ) H H at hy
      change rho (x + y) ∈ compactOperator (RingHom.id ℂ) H H
      rw [map_add]
      exact Submodule.add_mem _ hx hy)
    (fun {x} hx => by
      change rho x ∈ compactOperator (RingHom.id ℂ) H H at hx
      change rho (-x) ∈ compactOperator (RingHom.id ℂ) H H
      rw [map_neg]
      exact Submodule.neg_mem _ hx)
    (fun {x y} hy => by
      change rho y ∈ compactOperator (RingHom.id ℂ) H H at hy
      change rho (x * y) ∈ compactOperator (RingHom.id ℂ) H H
      rw [map_mul]
      have hxy : (rho x).comp (rho y) ∈ compactOperator (RingHom.id ℂ) H H := by
        change IsCompactOperator ⇑((rho x).comp (rho y))
        exact hy.clm_comp (rho x)
      exact hxy)
    (fun {x y} hx => by
      change rho x ∈ compactOperator (RingHom.id ℂ) H H at hx
      change rho (x * y) ∈ compactOperator (RingHom.id ℂ) H H
      rw [map_mul]
      have hxy : (rho x).comp (rho y) ∈ compactOperator (RingHom.id ℂ) H H := by
        change IsCompactOperator ⇑((rho x).comp (rho y))
        exact hx.comp_clm (rho y)
      exact hxy)
@[simp] theorem mem_compactPreimageIdeal [NonUnitalCStarAlgebra A]
    (rho : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    a ∈ compactPreimageIdeal rho ↔ IsCompactOperator (rho a) := by
  unfold compactPreimageIdeal
  rw [TwoSidedIdeal.mem_mk']
  rfl
theorem isClosed_compactPreimageIdeal [NonUnitalCStarAlgebra A]
    (rho : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (compactPreimageIdeal rho : Set A) := by
  let rhoL : A →L[ℂ] (H →L[ℂ] H) :=
    (LinearMapClass.linearMap rho).mkContinuous 1 fun a => by
      change ‖rho a‖ ≤ 1 * ‖a‖
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le rho a
  have hcarrier : (compactPreimageIdeal rho : Set A) =
      rhoL ⁻¹' (compactOperator (RingHom.id ℂ) H H : Set (H →L[ℂ] H)) := by
    ext a
    rw [Set.mem_preimage, SetLike.mem_coe, mem_compactPreimageIdeal]
    change IsCompactOperator ⇑(rho a) ↔ IsCompactOperator ⇑(rhoL a)
    rfl
  have hclosed : IsClosed
      (compactOperator (RingHom.id ℂ) H H : Set (H →L[ℂ] H)) := by
    change IsClosed {T : H →L[ℂ] H | IsCompactOperator T}
    exact isClosed_setOf_isCompactOperator
  rw [hcarrier]
  exact hclosed.preimage rhoL.continuous
theorem eq_zero_of_isCompactOperator_of_injective
    [CStarAlgebra A] [Nontrivial A] (hA : ¬ FiniteDimensional ℂ A)
    (hsimple : ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤)
    (rho : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hrho : Function.Injective rho)
    {a : A} (ha : IsCompactOperator (rho a)) : a = 0 := by
  let rhoNU := rho.toNonUnitalStarAlgHom
  let I := compactPreimageIdeal rhoNU
  have haI : a ∈ I := (mem_compactPreimageIdeal rhoNU a).2 ha
  rcases hsimple I (isClosed_compactPreimageIdeal rhoNU) with hI | hI
  · rw [hI] at haI
    simpa using haI
  · have hH : ¬ Subsingleton H := by
      intro hsub
      letI : Subsingleton H := hsub
      have : (1 : A) = 0 := hrho (Subsingleton.elim _ _)
      exact one_ne_zero this
    letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    have honeI : (1 : A) ∈ I := by rw [hI]; exact Set.mem_univ 1
    have hcompactOne : IsCompactOperator ((1 : H →L[ℂ] H) : H → H) := by
      have : IsCompactOperator (rho (1 : A)) :=
        (mem_compactPreimageIdeal rhoNU 1).1 honeI
      simpa only [map_one, one_apply_eq_self] using this
    letI : FiniteDimensional ℂ H := by
      apply FiniteDimensional.of_isCompactOperator_id
      change IsCompactOperator (fun x : H => x)
      exact hcompactOne
    letI : FiniteDimensional ℂ (H →L[ℂ] H) :=
      ContinuousLinearMap.finiteDimensional
    exact (hA (FiniteDimensional.of_injective
      (LinearMapClass.linearMap rho) hrho)).elim
end MX.C
end
section
open scoped ComplexOrder InnerProductSpace
namespace MX.C.CAR_H1
set_option maxHeartbeats 800000 in
noncomputable def rootPositiveState : Limit →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ rootState.toLinearMap rootState_nonneg
set_option maxHeartbeats 800000 in
@[simp]
theorem rootPositiveState_apply (x : Limit) : rootPositiveState x = rootState x := rfl
set_option maxHeartbeats 800000 in
@[simp]
theorem rootPositiveState_one : rootPositiveState 1 = 1 := rootState_one
set_option maxHeartbeats 800000 in
noncomputable instance rootGNSNontrivial : Nontrivial rootPositiveState.GNS := by
  refine ⟨⟨0, rootPositiveState.gnsCyclicVector, ?_⟩⟩
  intro h
  have hn := rootPositiveState.norm_gnsCyclicVector rootPositiveState_one
  rw [← h, norm_zero] at hn
  exact zero_ne_one hn
set_option maxHeartbeats 800000 in
theorem norm_leftMulMapPreGNS_apply_le (x : Limit) (y : rootPositiveState.PreGNS) :
    ‖rootPositiveState.leftMulMapPreGNS x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [PositiveLinearMap.leftMulMapPreGNS_apply]
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    ← RCLike.ofReal_le_ofReal (K := ℂ), RCLike.ofReal_pow,
    RCLike.ofReal_eq_complex_ofReal, PositiveLinearMap.preGNS_norm_sq]
  have horder :
      star (rootPositiveState.ofPreGNS y) * star x *
          (x * rootPositiveState.ofPreGNS y) ≤
        ‖x‖ ^ 2 • star (rootPositiveState.ofPreGNS y) *
          rootPositiveState.ofPreGNS y := by
    rw [← mul_assoc, mul_assoc _ (star x), sq,
      ← CStarRing.norm_star_mul_self (x := x), smul_mul_assoc]
    exact CStarAlgebra.star_left_conjugate_le_norm_smul (IsSelfAdjoint.star_mul_self x)
  calc
    _ ≤ rootPositiveState
        (‖x‖ ^ 2 • star (rootPositiveState.ofPreGNS y) *
          rootPositiveState.ofPreGNS y) := by
      simpa using OrderHomClass.mono rootPositiveState horder
    _ = _ := by
      simp [← Complex.coe_smul, PositiveLinearMap.preGNS_norm_sq]
set_option maxHeartbeats 800000 in
theorem norm_leftMulMapPreGNS_le (x : Limit) :
    ‖rootPositiveState.leftMulMapPreGNS x‖ ≤ ‖x‖ := by
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
    (norm_leftMulMapPreGNS_apply_le x)
set_option maxHeartbeats 800000 in
theorem norm_rootRepresentation_le (x : Limit) :
    ‖rootPositiveState.gnsStarAlgHom x‖ ≤ ‖x‖ := by
  change ‖rootPositiveState.leftMulMapPreGNS x |>.completion‖ ≤ ‖x‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
  intro y
  refine UniformSpace.Completion.induction_on
    (p := fun y => ‖rootPositiveState.leftMulMapPreGNS x |>.completion y‖ ≤
      ‖x‖ * ‖y‖) y ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro z
    simpa using norm_leftMulMapPreGNS_apply_le x z
set_option maxHeartbeats 800000 in
noncomputable def rootRepresentationCLM :
    Limit →L[ℂ] (rootPositiveState.GNS →L[ℂ] rootPositiveState.GNS) :=
  (rootPositiveState.gnsStarAlgHom).toLinearMap.mkContinuous 1 fun x => by
    simpa using norm_rootRepresentation_le x
set_option maxHeartbeats 800000 in
@[simp]
theorem rootRepresentationCLM_apply (x : Limit) :
    rootRepresentationCLM x = rootPositiveState.gnsStarAlgHom x := by rfl
set_option maxHeartbeats 800000 in
theorem rootRepresentation_stage_injective (n : ℕ) :
    Function.Injective (rootPositiveState.gnsStarAlgHom.comp (ofStage n)) :=
  (rootPositiveState.gnsStarAlgHom.comp (ofStage n)).toRingHom.injective
set_option maxHeartbeats 800000 in
theorem norm_rootRepresentation_stage (n : ℕ) (x : Stage n) :
    ‖rootPositiveState.gnsStarAlgHom (ofStage n x)‖ = ‖ofStage n x‖ := by
  exact NonUnitalStarAlgHom.norm_map
    (rootPositiveState.gnsStarAlgHom.comp (ofStage n))
    (rootRepresentation_stage_injective n) x |>.trans (norm_ofStage n x).symm
set_option maxHeartbeats 800000 in
theorem norm_rootRepresentation (x : Limit) :
    ‖rootPositiveState.gnsStarAlgHom x‖ = ‖x‖ := by
  let f : Limit → ℝ := fun x => ‖rootRepresentationCLM x‖
  let g : Limit → ℝ := fun x => ‖x‖
  have hfg : f = g := (rootRepresentationCLM.continuous.norm).ext_on
      dense_stageRange continuous_norm fun x hx => by
    rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
    rcases hn with ⟨a, rfl⟩
    exact norm_rootRepresentation_stage n a
  exact congrFun hfg x
set_option maxHeartbeats 800000 in
theorem rootRepresentation_injective :
    Function.Injective rootPositiveState.gnsStarAlgHom :=
  fun x y hxy => by
    rw [← sub_eq_zero, ← norm_eq_zero, ← norm_rootRepresentation]
    rw [map_sub, hxy, sub_self, norm_zero]
set_option maxHeartbeats 800000 in
theorem exists_rootState_mul_ne_zero {x : Limit} (hx : x ≠ 0) :
    ∃ b c : Limit, rootState (b * x * c) ≠ 0 := by
  by_contra h
  push Not at h
  have horbit (c : Limit) :
      rootPositiveState.gnsStarAlgHom x
        (rootPositiveState.gnsStarAlgHom c rootPositiveState.gnsCyclicVector) = 0 := by
    apply norm_eq_zero.mp
    calc
      ‖rootPositiveState.gnsStarAlgHom x
          (rootPositiveState.gnsStarAlgHom c rootPositiveState.gnsCyclicVector)‖ =
          ‖rootPositiveState.gnsStarAlgHom (x * c)
            rootPositiveState.gnsCyclicVector‖ := by
        rw [map_mul]
        rfl
      _ = ‖(rootPositiveState.toPreGNS (x * c) : rootPositiveState.GNS)‖ := by
        rw [PositiveLinearMap.gnsStarAlgHom_apply_gnsCyclicVector]
      _ = ‖rootPositiveState.toPreGNS (x * c)‖ :=
        UniformSpace.Completion.norm_coe _
      _ = 0 := by
        have hs : ((‖rootPositiveState.toPreGNS (x * c)‖ ^ 2 : ℝ) : ℂ) = 0 := by
          calc
            ((‖rootPositiveState.toPreGNS (x * c)‖ ^ 2 : ℝ) : ℂ) =
                rootPositiveState (star (x * c) * (x * c)) := by
              simpa using rootPositiveState.preGNS_norm_sq
                (rootPositiveState.toPreGNS (x * c))
            _ = 0 := by
              change rootState (star (x * c) * (x * c)) = 0
              rw [star_mul]
              simpa only [mul_assoc] using h (star c * star x) c
        exact (sq_eq_zero_iff).mp (Complex.ofReal_injective hs)
  have hop : rootPositiveState.gnsStarAlgHom x = 0 := by
    apply ContinuousLinearMap.coeFn_injective
    exact (rootPositiveState.gnsStarAlgHom x).continuous.ext_on
      rootPositiveState.denseRange_gnsStarAlgHom_apply_gnsCyclicVector
      continuous_zero fun y hy => by
        rcases hy with ⟨c, rfl⟩
        exact horbit c
  apply hx
  apply rootRepresentation_injective
  simpa using hop
set_option maxHeartbeats 800000 in
private theorem rootProjection_ne_zero (n : ℕ) : rootProjection n ≠ 0 := by
  intro h
  have hentry := congrArg (fun x : Stage n => x 0 0) h
  simp [rootProjection] at hentry
set_option maxHeartbeats 800000 in
theorem exists_rootFlag_mem_of_ne_zero_mem (I : TwoSidedIdeal Limit)
    {x : Limit} (hx : x ≠ 0) (hxI : x ∈ I) :
    ∃ n, rootFlag n ∈ I := by
  obtain ⟨b, c, hbc⟩ := exists_rootState_mul_ne_zero hx
  let y := b * x * c
  let lam := rootState y
  have hlam : lam ≠ 0 := hbc
  have hyI : y ∈ I := by
    exact I.mul_mem_right (b * x) c (I.mul_mem_left b x hxI)
  have hinv : (lam⁻¹ : ℂ) ≠ 0 := inv_ne_zero hlam
  let δ : ℝ := 1 / (2 * ‖(lam⁻¹ : ℂ)‖)
  have hden : 0 < 2 * ‖(lam⁻¹ : ℂ)‖ := mul_pos two_pos (norm_pos_iff.mpr hinv)
  have hδ : 0 < δ := one_div_pos.mpr hden
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_norm_compressionError y) δ hδ
  have herr : ‖compressionError N y‖ < δ := by
    have := hN N le_rfl
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  let q := rootFlag N
  let z := q * y * q
  have hq : IsStarProjection q := isStarProjection_rootFlag N
  have hzI : z ∈ I := I.mul_mem_right (q * y) q (I.mul_mem_left q y hyI)
  have herr' : ‖z - lam • q‖ < δ := by
    simpa [compressionError, q, z, lam] using herr
  have hscaled_eq : q - lam⁻¹ • z = -(lam⁻¹ • (z - lam • q)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    abel
  have hhalf : ‖(lam⁻¹ : ℂ)‖ * δ = (1 : ℝ) / 2 := by
    dsimp [δ]
    rw [one_div, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hinv), one_mul]
    norm_num
  have hsmall : ‖q - lam⁻¹ • z‖ < 1 := by
    rw [hscaled_eq, norm_neg, norm_smul]
    calc
      ‖(lam⁻¹ : ℂ)‖ * ‖z - lam • q‖ <
          ‖(lam⁻¹ : ℂ)‖ * δ :=
        mul_lt_mul_of_pos_left herr' (norm_pos_iff.mpr hinv)
      _ = (1 : ℝ) / 2 := hhalf
      _ < 1 := by norm_num
  have hu : IsUnit (1 - (q - lam⁻¹ • z)) :=
    isUnit_one_sub_of_norm_lt_one hsmall
  have hzq : z * q = z := by
    dsimp [z]
    rw [mul_assoc, hq.isIdempotentElem.eq]
  have huq : (1 - (q - lam⁻¹ • z)) * q = lam⁻¹ • z := by
    rw [sub_mul, one_mul, sub_mul, hq.isIdempotentElem.eq, smul_mul_assoc, hzq]
    abel
  let U := hu.unit
  have hU : (U : Limit) = 1 - (q - lam⁻¹ • z) := hu.unit_spec
  have hqexpr : q = (↑(U⁻¹) : Limit) * (lam⁻¹ • z) := by
    calc
      q = (↑(U⁻¹) : Limit) * ((U : Limit) * q) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑(U⁻¹) : Limit) * (lam⁻¹ • z) := by rw [hU, huq]
  refine ⟨N, ?_⟩
  rw [show rootFlag N = q by rfl, hqexpr, Algebra.smul_def]
  exact I.mul_mem_left (↑(U⁻¹) : Limit) _
    (I.mul_mem_left (algebraMap ℂ Limit lam⁻¹) z hzI)
set_option maxHeartbeats 800000 in
noncomputable instance limitIsSimpleRing : IsSimpleRing Limit :=
  IsSimpleRing.of_eq_bot_or_eq_top fun I => by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      obtain ⟨x, hxI, hx⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
      have hx0 : x ≠ 0 := by simpa using hx
      obtain ⟨n, hflagI⟩ := exists_rootFlag_mem_of_ne_zero_mem I hx0 hxI
      let J : TwoSidedIdeal (Stage n) := TwoSidedIdeal.comap (ofStage n).toRingHom I
      have hpJ : rootProjection n ∈ J := by
        exact TwoSidedIdeal.mem_comap (ofStage n).toRingHom |>.2 hflagI
      have honeJ : (1 : Stage n) ∈ J :=
        IsSimpleRing.one_mem_of_ne_zero_mem J (rootProjection_ne_zero n) hpJ
      apply TwoSidedIdeal.eq_top
      have honeI : (1 : Limit) ∈ I := by
        have := TwoSidedIdeal.mem_comap (ofStage n).toRingHom |>.1 honeJ
        rw [← (ofStage n).map_one]
        exact this
      exact honeI
set_option maxHeartbeats 800000 in
theorem isSimpleCStarAlgebra_limit : MX.C.IsSimpleCStarAlgebra Limit := by
  constructor
  · infer_instance
  · intro I _
    exact eq_bot_or_eq_top I
end MX.C.CAR_H1
end
section
open MX.A
namespace MX.C.CAR_H1
universe v
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem representation_injective
    (rho : Representation Limit H) (hrho : rho.IsIrreducible) :
    Function.Injective rho := by
  letI : Nontrivial H := Representation.nontrivial_of_isNonzero rho hrho.1
  exact rho.toRingHom.injective
theorem eq_zero_of_isCompactOperator_image
    (rho : Representation Limit H) (hrho : rho.IsIrreducible)
    {a : Limit} (ha : IsCompactOperator (rho a)) : a = 0 := by
  exact MX.C.eq_zero_of_isCompactOperator_of_injective
    not_finiteDimensional isSimpleCStarAlgebra_limit.2 rho
    (representation_injective rho hrho) ha
theorem eq_zero_of_isCompactOperator_pureGNS_image
    (phi : Limit →L[ℂ] ℂ) (hphi : phi ∈ MX.C.stateSpace Limit)
    (hpure : MX.C.IsPureState Limit phi) {a : Limit}
    (ha : IsCompactOperator
      ((MX.C.positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom a)) :
    a = 0 := by
  let f := MX.C.positiveLinearMapOfMemStateSpace phi hphi
  let xi : f.GNS := f.gnsCyclicVector
  have hxi : ‖xi‖ = 1 := PositiveLinearMap.norm_gnsCyclicVector f
    (MX.C.positiveLinearMapOfMemStateSpace_one phi hphi)
  have hxi_ne : xi ≠ 0 := by
    intro hzero
    simpa [hzero] using hxi
  letI : Nontrivial f.GNS := nontrivial_of_ne xi 0 hxi_ne
  have hirr : MX.A.Representation.IsIrreducible f.gnsStarAlgHom :=
    (MX.A.Representation.isIrreducible_iff_starAlgHom f.gnsStarAlgHom).2
      (MX.C.isIrreducible_pureState_gnsStarAlgHom phi hphi hpure)
  exact eq_zero_of_isCompactOperator_image f.gnsStarAlgHom hirr ha
theorem eq_zero_of_mem_range_pureGNS_of_isCompactOperator
    (phi : Limit →L[ℂ] ℂ) (hphi : phi ∈ MX.C.stateSpace Limit)
    (hpure : MX.C.IsPureState Limit phi)
    {T : (MX.C.positiveLinearMapOfMemStateSpace phi hphi).GNS →L[ℂ]
      (MX.C.positiveLinearMapOfMemStateSpace phi hphi).GNS}
    (hT : T ∈ Set.range
      (MX.C.positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom)
    (hcompact : IsCompactOperator T) : T = 0 := by
  obtain ⟨a, rfl⟩ := hT
  rw [eq_zero_of_isCompactOperator_pureGNS_image phi hphi hpure hcompact,
    map_zero]
end MX.C.CAR_H1
end
section
open Filter
namespace MX.C.CAR_H1
def PureStateHomogeneity : Prop :=
  ∀ (phi psi : Limit →L[ℂ] ℂ), MX.C.IsPureState Limit phi →
    MX.C.IsPureState Limit psi →
      ∃ alpha : Limit ≃⋆ₐ[ℂ] Limit,
        (∀ a : Limit, phi (alpha a) = psi a) ∧
        ∀ (F : Finset Limit) (epsilon : ℝ), 0 < epsilon →
          ∃ v : unitary Limit, ∀ a ∈ F,
            ‖alpha a - (v : Limit) * a * star (v : Limit)‖ < epsilon
def AsymptoticallyInnerPureStateHomogeneity : Prop :=
  ∀ (phi psi : Limit →L[ℂ] ℂ), MX.C.IsPureState Limit phi →
    MX.C.IsPureState Limit psi →
      ∃ alpha : Limit ≃⋆ₐ[ℂ] Limit, ∃ U : ℝ → unitary Limit,
        Continuous U ∧ U 0 = 1 ∧
        (∀ a : Limit, phi (alpha a) = psi a) ∧
        (∀ a : Limit, Tendsto
          (fun t ↦ Unitary.conjStarAlgAut ℂ Limit (U t) a)
          atTop (nhds (alpha a))) ∧
        ∀ a : Limit, Tendsto
          (fun t ↦ (Unitary.conjStarAlgAut ℂ Limit (U t)).symm a)
          atTop (nhds (alpha.symm a))
set_option maxHeartbeats 800000 in
theorem homogeneity_of_asymptoticallyInner
    (h : AsymptoticallyInnerPureStateHomogeneity) : PureStateHomogeneity := by
  intro phi psi hphi hpsi
  obtain ⟨alpha, U, _hU, _hU0, hstate, hforward, _hinverse⟩ :=
    h phi psi hphi hpsi
  refine ⟨alpha, hstate, ?_⟩
  intro F epsilon hepsilon
  have hfinite : ∀ᶠ t in atTop, ∀ a ∈ F,
      ‖alpha a - Unitary.conjStarAlgAut ℂ Limit (U t) a‖ < epsilon := by
    apply (F.eventually_all).2
    intro a _ha
    have ha := (hforward a) (Metric.ball_mem_nhds _ hepsilon)
    filter_upwards [ha] with t ht
    change dist (Unitary.conjStarAlgAut ℂ Limit (U t) a) (alpha a) < epsilon at ht
    rw [dist_eq_norm, norm_sub_rev] at ht
    exact ht
  obtain ⟨t, ht⟩ := hfinite.exists
  refine ⟨U t, ?_⟩
  intro a ha
  change ‖alpha a - Unitary.conjStarAlgAut ℂ Limit (U t) a‖ < epsilon
  exact ht a ha
def HasInnerIntertwiningSequence (phi psi : Limit →L[ℂ] ℂ) : Prop :=
  ∃ f : ℕ → StarAlgEquiv ℂ Limit Limit,
    (∀ a, CauchySeq (fun n => f n a)) ∧
    (∀ a, CauchySeq (fun n => (f n).symm a)) ∧
    (∀ n, ∃ u : unitary Limit,
      f n = Unitary.conjStarAlgAut ℂ Limit u) ∧
    ∀ a, Tendsto (fun n => phi (f n a)) atTop (nhds (psi a))
theorem homogeneity_of_innerIntertwiningSequences
    (hlocal : ∀ (phi psi : Limit →L[ℂ] ℂ),
      MX.C.IsPureState Limit phi → MX.C.IsPureState Limit psi →
        HasInnerIntertwiningSequence phi psi) :
    PureStateHomogeneity := by
  intro phi psi hphi hpsi
  obtain ⟨f, hf, hfinv, hinner, hstate⟩ := hlocal phi psi hphi hpsi
  let alpha := MX.C.twoSidedPointwiseLimit f hf hfinv
  have hend :=
    MX.C.twoSidedPointwiseLimit_state_and_approximatelyInner
      f hf hfinv hinner phi psi hstate
  refine ⟨alpha, hend.1, ?_⟩
  exact hend.2
end MX.C.CAR_H1
end
section
open scoped ENNReal lp
open scoped ComplexStarModule
open MX.A
open MX.I
open Filter
def finiteHilbertSum {H I : Type*} [NormedAddCommGroup H] [Finite I]
    (ξ : I → H) : lp (fun _ : I => H) 2 :=
  ⟨ξ, Memℓp.all ξ⟩
@[simp]
theorem finiteHilbertSum_apply {H I : Type*} [NormedAddCommGroup H] [Finite I]
    (ξ : I → H) (i : I) : finiteHilbertSum ξ i = ξ i :=
  rfl
noncomputable def selfAdjointOrbitMap
    {A H I : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Finite I]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : I → H) :
    selfAdjoint A →ₗ[ℝ] HilbertSum (fun _ : I => H) where
  toFun a := atomicRepresentation (fun _ : I => π) (a : A) (finiteHilbertSum ξ)
  map_add' a b := by
    apply lp.ext
    funext i
    simp
  map_smul' r a := by
    apply lp.ext
    funext i
    change π ((r : ℂ) • (a : A)) (ξ i) = (r : ℂ) • π (a : A) (ξ i)
    have hmap : π ((r : ℂ) • (a : A)) = (r : ℂ) • π (a : A) :=
      map_smul π (r : ℂ) (a : A)
    simpa using congrArg (fun T : H →L[ℂ] H => T (ξ i)) hmap
namespace StarAlgHom
variable {A H : Type*}
variable [CStarAlgebra A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem re_inner_selfAdjointOrbitMap_realPart
    {I : Type*} [Fintype I] [DecidableEq I]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : I → H)
    (b : A) (y : HilbertSum (fun _ : I => H)) :
    let ρ := atomicRepresentation (fun _ : I => π)
    let x : HilbertSum (fun _ : I => H) := finiteHilbertSum ξ
    (inner ℂ (ρ (realPart b : A) x) y).re =
      (2 : ℝ)⁻¹ *
        ((inner ℂ (ρ b x) y).re + (inner ℂ x (ρ b y)).re) := by
  dsimp only
  rw [realPart_apply_coe]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_add, map_star]
  simp only [smul_apply, add_apply]
  rw [inner_smul_left, inner_add_left,
    ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left
      ((atomicRepresentation (fun _ : I => π)) b) y (finiteHilbertSum ξ)]
  simp [mul_add]
theorem denseRange_orbitMap_of_irreducible
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {ξ : H} (hξ : ξ ≠ 0) : DenseRange (fun a : A => π a ξ) := by
  change Dense (Set.range fun a : A => π a ξ)
  rw [show Set.range (fun a : A => π a ξ) =
      (LinearMap.range (orbitMap π ξ) : Set H) by
    ext y
    simp [orbitMap]]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (cyclicSubspace_eq_top π hπ hξ)
theorem exists_apply_sub_norm_lt_of_irreducible
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {ξ : H} (hξ : ξ ≠ 0) (η : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, ‖π a ξ - η‖ < ε := by
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp
    (denseRange_orbitMap_of_irreducible π hπ hξ) η ε hε
  refine ⟨a, ?_⟩
  rw [dist_eq_norm] at ha
  simpa only [norm_sub_rev] using ha
theorem denseRange_atomicOrbit_of_irreducible
    [Nontrivial H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (hξ : LinearIndependent ℂ ξ) :
    DenseRange (fun a : A =>
      atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ)) := by
  classical
  let ρ := atomicRepresentation (fun _ : I => π)
  let x : HilbertSum (fun _ : I => H) := finiteHilbertSum ξ
  let M : Submodule ℂ (HilbertSum (fun _ : I => H)) := cyclicSubspace ρ x
  letI : IsClosed (M : Set (HilbertSum (fun _ : I => H))) :=
    isClosed_cyclicSubspace ρ x
  letI : M.HasOrthogonalProjection := inferInstance
  let P : HilbertSum (fun _ : I => H) →L[ℂ]
      HilbertSum (fun _ : I => H) := M.starProjection
  have hPcomm : InCommutant ρ P := by
    intro a
    change P.comp (ρ a) = (ρ a).comp P
    exact Submodule.Reduces.starProjection_commute
      (isReducing_cyclicSubspace ρ x a)
  have hblocks (i j : I) : ∃ c : ℂ,
      atomicBlock P i j = algebraMap ℂ (H →L[ℂ] H) c := by
    apply eq_algebraMap_of_irreducible π hπ
    intro a
    exact intertwines_atomicBlock_of_inCommutant
      (fun _ : I => π) P hPcomm i j a
  choose c hc using hblocks
  have hxsum : x = ∑ i : I, coordinateEmbedding i (ξ i) := by
    have hxhas : HasSum (fun i : I => coordinateEmbedding i (ξ i)) x := by
      simpa [x, coordinateEmbedding_apply] using
        (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x)
    exact hxhas.unique (hasSum_fintype _)
  have hPx : P x = x := by
    apply M.starProjection_eq_self_iff.mpr
    simpa [ρ, x, M] using orbit_mem_cyclicSubspace ρ x (1 : A)
  have hrelation (j : I) : ∑ i : I, c i j • ξ i = ξ j := by
    calc
      ∑ i : I, c i j • ξ i =
          ∑ i : I, atomicBlock P i j (ξ i) := by
            apply Finset.sum_congr rfl
            intro i _
            have hi := congrArg
              (fun T : H →L[ℂ] H => T (ξ i)) (hc i j)
            simpa [ContinuousLinearMap.algebraMap_apply] using hi.symm
      _ = (P (∑ i : I, coordinateEmbedding i (ξ i))) j := by
            rw [map_sum]
            change (∑ i : I, coordinateProjection j
              (P (coordinateEmbedding i (ξ i)))) = coordinateProjection j
                (∑ i : I, P (coordinateEmbedding i (ξ i)))
            exact (map_sum (coordinateProjection j)
              (fun i : I => P (coordinateEmbedding i (ξ i))) Finset.univ).symm
      _ = ξ j := by rw [← hxsum, hPx]; simp [x]
  have hcoeff (i j : I) : c i j = if i = j then 1 else 0 := by
    let g : I → ℂ := fun k => c k j - if k = j then 1 else 0
    have hg : ∑ k : I, g k • ξ k = 0 := by
      simp only [g, sub_smul, Finset.sum_sub_distrib]
      rw [hrelation]
      simp
    have hi := (Fintype.linearIndependent_iff.mp hξ g hg) i
    exact sub_eq_zero.mp hi
  have hPone : P = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    apply lp.ext
    funext j
    have hysum : y = ∑ i : I, coordinateEmbedding i (y i) := by
      have hyhas : HasSum (fun i : I => coordinateEmbedding i (y i)) y := by
        simpa [coordinateEmbedding_apply] using
          (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) y)
      exact hyhas.unique (hasSum_fintype _)
    calc
      P y j = P (∑ i : I, coordinateEmbedding i (y i)) j := by rw [← hysum]
      _ = ∑ i : I, atomicBlock P i j (y i) := by
        rw [map_sum]
        change coordinateProjection j
          (∑ i : I, P (coordinateEmbedding i (y i))) =
            ∑ i : I, coordinateProjection j (P (coordinateEmbedding i (y i)))
        exact map_sum (coordinateProjection j)
          (fun i : I => P (coordinateEmbedding i (y i))) Finset.univ
      _ = ∑ i : I, c i j • y i := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := congrArg (fun T : H →L[ℂ] H => T (y i)) (hc i j)
        simpa [ContinuousLinearMap.algebraMap_apply] using hi
      _ = y j := by simp [hcoeff]
      _ = (1 : HilbertSum (fun _ : I => H) →L[ℂ]
          HilbertSum (fun _ : I => H)) y j := by simp
  have hMtop : M = ⊤ := by
    have hProjection : M.starProjection = 1 := by simpa [P] using hPone
    rw [← M.range_starProjection, hProjection]
    apply LinearMap.range_eq_top.mpr
    intro y
    exact ⟨y, by simp⟩
  change Dense (Set.range fun a : A => ρ a x)
  rw [show Set.range (fun a : A => ρ a x) =
      (LinearMap.range (orbitMap ρ x) : Set _) by
    ext y
    simp [orbitMap]]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hMtop
theorem diagonal_apply_mem_cyclicSubspace_of_irreducible
    [Nontrivial H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (T : H →L[ℂ] H) :
    let ρ := atomicRepresentation (fun _ : I => π)
    let x : HilbertSum (fun _ : I => H) := finiteHilbertSum ξ
    let D := diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
    D x ∈ cyclicSubspace ρ x := by
  classical
  dsimp only
  let ρ := atomicRepresentation (fun _ : I => π)
  let x : HilbertSum (fun _ : I => H) := finiteHilbertSum ξ
  let D : HilbertSum (fun _ : I => H) →L[ℂ]
      HilbertSum (fun _ : I => H) :=
    diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
  let M : Submodule ℂ (HilbertSum (fun _ : I => H)) := cyclicSubspace ρ x
  letI : IsClosed (M : Set (HilbertSum (fun _ : I => H))) :=
    isClosed_cyclicSubspace ρ x
  letI : M.HasOrthogonalProjection := inferInstance
  let P : HilbertSum (fun _ : I => H) →L[ℂ]
      HilbertSum (fun _ : I => H) := M.starProjection
  have hPcomm : InCommutant ρ P := by
    intro a
    change P.comp (ρ a) = (ρ a).comp P
    exact Submodule.Reduces.starProjection_commute
      (isReducing_cyclicSubspace ρ x a)
  have hblocks (i j : I) : ∃ c : ℂ,
      atomicBlock P i j = algebraMap ℂ (H →L[ℂ] H) c := by
    apply eq_algebraMap_of_irreducible π hπ
    intro a
    exact intertwines_atomicBlock_of_inCommutant
      (fun _ : I => π) P hPcomm i j a
  choose c hc using hblocks
  have hsum (y : HilbertSum (fun _ : I => H)) :
      y = ∑ i : I, coordinateEmbedding i (y i) := by
    have hyhas : HasSum (fun i : I => coordinateEmbedding i (y i)) y := by
      simpa [coordinateEmbedding_apply] using
        (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) y)
    exact hyhas.unique (hasSum_fintype _)
  have hblocksum (y : HilbertSum (fun _ : I => H)) (j : I) :
      P y j = ∑ i : I, atomicBlock P i j (y i) := by
    calc
      P y j = P (∑ i : I, coordinateEmbedding i (y i)) j :=
        congrArg (fun z => P z j) (hsum y)
      _ = ∑ i : I, atomicBlock P i j (y i) := by
        rw [map_sum]
        change coordinateProjection j
          (∑ i : I, P (coordinateEmbedding i (y i))) =
            ∑ i : I, coordinateProjection j (P (coordinateEmbedding i (y i)))
        exact map_sum (coordinateProjection j)
          (fun i : I => P (coordinateEmbedding i (y i))) Finset.univ
  have hblockscalar (i j : I) (y : H) :
      atomicBlock P i j y = c i j • y := by
    have hij := congrArg (fun S : H →L[ℂ] H => S y) (hc i j)
    simpa [ContinuousLinearMap.algebraMap_apply] using hij
  have hPD (y : HilbertSum (fun _ : I => H)) : P (D y) = D (P y) := by
    apply lp.ext
    funext j
    calc
      P (D y) j = ∑ i : I, atomicBlock P i j (D y i) := hblocksum (D y) j
      _ = ∑ i : I, c i j • T (y i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hblockscalar]
        rfl
      _ = T (∑ i : I, c i j • y i) := by
        simpa using (map_sum T (fun i : I => c i j • y i) Finset.univ).symm
      _ = T (P y j) := by
        rw [hblocksum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [hblockscalar]
      _ = D (P y) j := rfl
  have hxmem : x ∈ M := by
    simpa [M] using orbit_mem_cyclicSubspace ρ x (1 : A)
  have hPx : P x = x := M.starProjection_eq_self_iff.mpr hxmem
  have hDx : P (D x) = D x := by rw [hPD, hPx]
  exact M.starProjection_eq_self_iff.mp hDx
theorem exists_atomic_apply_sub_norm_lt_of_irreducible
    [Nontrivial H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (T : H →L[ℂ] H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A,
      ‖atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
        diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
          (finiteHilbertSum ξ)‖ < ε := by
  let ρ := atomicRepresentation (fun _ : I => π)
  let x : HilbertSum (fun _ : I => H) := finiteHilbertSum ξ
  let D : HilbertSum (fun _ : I => H) →L[ℂ]
      HilbertSum (fun _ : I => H) :=
    diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
  have hmem : D x ∈ cyclicSubspace ρ x := by
    exact diagonal_apply_mem_cyclicSubspace_of_irreducible π hπ ξ T
  change D x ∈ closure (LinearMap.range (orbitMap ρ x)) at hmem
  obtain ⟨y, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨a, ?_⟩
  rw [dist_eq_norm] at ha
  simpa [ρ, x, D, orbitMap, norm_sub_rev] using ha
theorem exists_selfAdjoint_atomic_apply_sub_norm_lt_of_irreducible
    [Nontrivial H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, IsSelfAdjoint a ∧
      ‖atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
        diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
          (finiteHilbertSum ξ)‖ < ε := by
  classical
  let K := HilbertSum (fun _ : I => H)
  let ρ := atomicRepresentation (fun _ : I => π)
  let x : K := finiteHilbertSum ξ
  let D : K →L[ℂ] K :=
    diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
  let t : K := D x
  letI : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  let L : selfAdjoint A →ₗ[ℝ] K := selfAdjointOrbitMap π ξ
  let M : Submodule ℝ K := LinearMap.range L
  have htclosure : t ∈ M.topologicalClosure := by
    apply (le_of_eq M.orthogonal_orthogonal_eq_closure : Mᗮᗮ ≤ M.topologicalClosure)
    rw [Submodule.mem_orthogonal]
    intro y hy
    have horbit (a : selfAdjoint A) : inner ℝ (L a) y = 0 := by
      exact (M.mem_orthogonal y).mp hy (L a) ⟨a, rfl⟩
    let z : Sum I I → H := Sum.elim ξ (fun i => y i)
    have happrox (m : ℕ) : ∃ b : A,
        ‖atomicRepresentation (fun _ : Sum I I => π) b (finiteHilbertSum z) -
          diagonal (fun _ : Sum I I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
            (finiteHilbertSum z)‖ < (((m + 1 : ℕ) : ℝ))⁻¹ := by
      apply exists_atomic_apply_sub_norm_lt_of_irreducible π hπ z T
      positivity
    choose b hb using happrox
    have heps : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))⁻¹)
        atTop (nhds 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcoord (k : Sum I I) :
        Tendsto (fun m => π (b m) (z k)) atTop (nhds (T (z k))) := by
      have hbound (m : ℕ) :
          ‖π (b m) (z k) - T (z k)‖ ≤ (((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (atomicRepresentation (fun _ : Sum I I => π) (b m) (finiteHilbertSum z) -
            diagonal (fun _ : Sum I I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
              (finiteHilbertSum z)) k
        exact hle.trans (hb m).le
      have hnorm : Tendsto (fun m => ‖π (b m) (z k) - T (z k)‖)
          atTop (nhds 0) :=
        squeeze_zero (fun _ => norm_nonneg _) hbound heps
      have hzero : Tendsto (fun m => π (b m) (z k) - T (z k))
          atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
      convert hzero.add_const (T (z k)) using 1 <;> simp
    have hleft (i : I) :
        Tendsto (fun m => π (b m) (ξ i)) atTop (nhds (T (ξ i))) := by
      simpa [z] using hcoord (Sum.inl i)
    have hright (i : I) :
        Tendsto (fun m => π (b m) (y i)) atTop (nhds (T (y i))) := by
      simpa [z] using hcoord (Sum.inr i)
    have hf : Tendsto (fun m => (inner ℂ (ρ (b m) x) y).re)
        atTop (nhds (inner ℂ t y).re) := by
      have hi (i : I) : Tendsto
          (fun m => (inner ℂ (π (b m) (ξ i)) (y i)).re) atTop
          (nhds (inner ℂ (T (ξ i)) (y i)).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp
          ((hleft i).inner tendsto_const_nhds)
      simpa [K, ρ, x, t, D, lp.inner_eq_tsum, tsum_fintype] using
        (tendsto_finsetSum Finset.univ (fun i _ => hi i))
    have hg : Tendsto (fun m => (inner ℂ x (ρ (b m) y)).re)
        atTop (nhds (inner ℂ x (D y)).re) := by
      have hi (i : I) : Tendsto
          (fun m => (inner ℂ (ξ i) (π (b m) (y i))).re) atTop
          (nhds (inner ℂ (ξ i) (T (y i))).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp
          (tendsto_const_nhds.inner (hright i))
      simpa [K, ρ, x, D, lp.inner_eq_tsum, tsum_fintype] using
        (tendsto_finsetSum Finset.univ (fun i _ => hi i))
    have hTadj : ContinuousLinearMap.adjoint T = T := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hT.star_eq]
    have htarget : (inner ℂ x (D y)).re = (inner ℂ t y).re := by
      simp only [K, x, D, t, lp.inner_eq_tsum, tsum_fintype,
        finiteHilbertSum_apply, diagonal_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      calc
        inner ℂ (ξ i) (T (y i)) =
            inner ℂ (ContinuousLinearMap.adjoint T (ξ i)) (y i) :=
          (ContinuousLinearMap.adjoint_inner_left T (y i) (ξ i)).symm
        _ = inner ℂ (T (ξ i)) (y i) := by rw [hTadj]
    have hzero (m : ℕ) :
        (inner ℂ (ρ (realPart (b m) : A) x) y).re = 0 := by
      simpa [L, selfAdjointOrbitMap, ρ, x,
        real_inner_eq_re_inner] using horbit (realPart (b m))
    have hsumzero (m : ℕ) :
        (inner ℂ (ρ (b m) x) y).re +
          (inner ℂ x (ρ (b m) y)).re = 0 := by
      have hs := re_inner_selfAdjointOrbitMap_realPart π ξ (b m) y
      dsimp only at hs
      rw [hzero m] at hs
      norm_num at hs ⊢
      exact hs
    have hsumlim := hf.add hg
    rw [htarget] at hsumlim
    have hzerolim : Tendsto
        (fun m => (inner ℂ (ρ (b m) x) y).re +
          (inner ℂ x (ρ (b m) y)).re) atTop (nhds 0) := by
      simpa only [hsumzero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
    have hdouble : (inner ℂ t y).re + (inner ℂ t y).re = 0 :=
      tendsto_nhds_unique hsumlim hzerolim
    have hq : (inner ℂ t y).re = 0 := by linarith
    rw [real_inner_eq_re_inner, inner_re_symm]
    exact hq
  change t ∈ closure (M : Set K) at htclosure
  obtain ⟨u, huM, hdist⟩ := Metric.mem_closure_iff.mp htclosure ε hε
  obtain ⟨a, rfl⟩ := huM
  refine ⟨(a : A), a.property, ?_⟩
  rw [dist_eq_norm] at hdist
  simpa [L, selfAdjointOrbitMap, ρ, x, t, D, norm_sub_rev] using hdist
end StarAlgHom
end
section
open scoped CStarAlgebra ComplexStarModule Ring
open scoped ENNReal lp
open MX.A
open MX.I
noncomputable def boundedSelfAdjointScalar (t : ℝ) : ℝ :=
  2 * t / (1 + t ^ 2)
theorem continuous_boundedSelfAdjointScalar : Continuous boundedSelfAdjointScalar := by
  unfold boundedSelfAdjointScalar
  have hnum : Continuous (fun t : ℝ => 2 * t) :=
    continuous_const.mul continuous_id
  have hden : Continuous (fun t : ℝ => 1 + t ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  exact hnum.div₀ hden (fun t => ne_of_gt (by positivity))
theorem abs_boundedSelfAdjointScalar_le_one (t : ℝ) :
    |boundedSelfAdjointScalar t| ≤ 1 := by
  have hden : 0 < 1 + t ^ 2 := by positivity
  rw [boundedSelfAdjointScalar, abs_div, abs_of_pos hden, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [div_le_one hden]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]
noncomputable def boundedSelfAdjointTransform {A : Type*} [CStarAlgebra A]
    (a : A) : A :=
  cfc boundedSelfAdjointScalar a
theorem isSelfAdjoint_boundedSelfAdjointTransform
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint (boundedSelfAdjointTransform a) := by
  exact IsSelfAdjoint.cfc
theorem norm_boundedSelfAdjointTransform_le_one
    {A : Type*} [CStarAlgebra A] (a : A) :
    ‖boundedSelfAdjointTransform a‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro t _
  simpa [Real.norm_eq_abs] using abs_boundedSelfAdjointScalar_le_one t
theorem StarAlgHom.map_boundedSelfAdjointTransform
    {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A) (ha : IsSelfAdjoint a) :
    φ (boundedSelfAdjointTransform a) = boundedSelfAdjointTransform (φ a) := by
  exact φ.map_cfc boundedSelfAdjointScalar a
    continuous_boundedSelfAdjointScalar.continuousOn
    (by fun_prop) ha (ha.map φ)
noncomputable def strictContractionPreimageScalar (t : ℝ) : ℝ :=
  t / (1 + Real.sqrt (1 - t ^ 2))
theorem continuous_strictContractionPreimageScalar :
    Continuous strictContractionPreimageScalar := by
  unfold strictContractionPreimageScalar
  have hnum : Continuous (fun t : ℝ => t) := continuous_id
  have hden : Continuous (fun t : ℝ => 1 + Real.sqrt (1 - t ^ 2)) :=
    continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_id.pow 2)))
  exact hnum.div₀ hden (fun t => ne_of_gt (by positivity))
theorem boundedSelfAdjointScalar_strictContractionPreimageScalar
    {t : ℝ} (ht : |t| < 1) :
    boundedSelfAdjointScalar (strictContractionPreimageScalar t) = t := by
  have ht_sq : t ^ 2 < 1 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have hrad : 0 ≤ 1 - t ^ 2 := by linarith
  have hsqrt_sq : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt hrad
  have hden : 1 + Real.sqrt (1 - t ^ 2) ≠ 0 :=
    ne_of_gt (by positivity)
  unfold boundedSelfAdjointScalar strictContractionPreimageScalar
  have hdenominator :
      1 + (t / (1 + Real.sqrt (1 - t ^ 2))) ^ 2 =
        2 / (1 + Real.sqrt (1 - t ^ 2)) := by
    field_simp [hden]
    nlinarith [hsqrt_sq]
  rw [hdenominator]
  field_simp [hden]
noncomputable def strictContractionPreimage
    {A : Type*} [CStarAlgebra A] (a : A) : A :=
  cfc strictContractionPreimageScalar a
theorem isSelfAdjoint_strictContractionPreimage
    {A : Type*} [CStarAlgebra A] (a : A) :
    IsSelfAdjoint (strictContractionPreimage a) :=
  IsSelfAdjoint.cfc
theorem boundedSelfAdjointTransform_strictContractionPreimage
    {A : Type*} [CStarAlgebra A] [Nontrivial A] {a : A} (ha : IsSelfAdjoint a)
    (ha_norm : ‖a‖ < 1) :
    boundedSelfAdjointTransform (strictContractionPreimage a) = a := by
  unfold boundedSelfAdjointTransform strictContractionPreimage
  rw [← cfc_comp boundedSelfAdjointScalar strictContractionPreimageScalar a ha
    continuous_boundedSelfAdjointScalar.continuousOn
    continuous_strictContractionPreimageScalar.continuousOn]
  calc
    cfc (boundedSelfAdjointScalar ∘ strictContractionPreimageScalar) a =
        cfc id a := by
      apply cfc_congr
      intro t ht
      apply boundedSelfAdjointScalar_strictContractionPreimageScalar
      simpa [Real.norm_eq_abs] using
        (spectrum.norm_le_norm_of_mem ht).trans_lt ha_norm
    _ = a := cfc_id ℝ a
noncomputable def lowerSelfAdjointResolvent
    {A : Type*} [CStarAlgebra A] (a : A) : A :=
  cfc (fun z : ℂ => (z - Complex.I)⁻¹) a
noncomputable def upperSelfAdjointResolvent
    {A : Type*} [CStarAlgebra A] (a : A) : A :=
  cfc (fun z : ℂ => (z + Complex.I)⁻¹) a
theorem IsSelfAdjoint.sub_I_ne_zero_of_mem_spectrum
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a)
    {z : ℂ} (hz : z ∈ spectrum ℂ a) : z - Complex.I ≠ 0 := by
  intro h
  have hzi : z = Complex.I := sub_eq_zero.mp h
  have hzreal := ha.im_eq_zero_of_mem_spectrum hz
  rw [hzi] at hzreal
  norm_num at hzreal
theorem IsSelfAdjoint.add_I_ne_zero_of_mem_spectrum
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a)
    {z : ℂ} (hz : z ∈ spectrum ℂ a) : z + Complex.I ≠ 0 := by
  intro h
  have hzi : z = -Complex.I := eq_neg_of_add_eq_zero_left h
  have hzreal := ha.im_eq_zero_of_mem_spectrum hz
  rw [hzi] at hzreal
  norm_num at hzreal
theorem norm_inv_sub_I_le_one {z : ℂ} (hz : z.im = 0) :
    ‖(z - Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have him : |(z - Complex.I).im| = 1 := by simp [hz]
  have hnorm : 1 ≤ ‖z - Complex.I‖ := by
    rw [← him]
    exact Complex.abs_im_le_norm _
  exact (inv_le_one₀ (zero_lt_one.trans_le hnorm)).2 hnorm
theorem norm_inv_add_I_le_one {z : ℂ} (hz : z.im = 0) :
    ‖(z + Complex.I)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have him : |(z + Complex.I).im| = 1 := by simp [hz]
  have hnorm : 1 ≤ ‖z + Complex.I‖ := by
    rw [← him]
    exact Complex.abs_im_le_norm _
  exact (inv_le_one₀ (zero_lt_one.trans_le hnorm)).2 hnorm
theorem norm_lowerSelfAdjointResolvent_le_one
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    ‖lowerSelfAdjointResolvent a‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro z hz
  exact norm_inv_sub_I_le_one (ha.im_eq_zero_of_mem_spectrum hz)
theorem norm_upperSelfAdjointResolvent_le_one
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    ‖upperSelfAdjointResolvent a‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro z hz
  exact norm_inv_add_I_le_one (ha.im_eq_zero_of_mem_spectrum hz)
theorem IsSelfAdjoint.continuousOn_inv_sub_I
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    ContinuousOn (fun z : ℂ => (z - Complex.I)⁻¹) (spectrum ℂ a) :=
  (continuousOn_id.sub continuousOn_const).inv₀
    (fun z hz => ha.sub_I_ne_zero_of_mem_spectrum hz)
theorem IsSelfAdjoint.continuousOn_inv_add_I
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    ContinuousOn (fun z : ℂ => (z + Complex.I)⁻¹) (spectrum ℂ a) :=
  (continuousOn_id.add continuousOn_const).inv₀
    (fun z hz => ha.add_I_ne_zero_of_mem_spectrum hz)
theorem IsSelfAdjoint.cfc_sub_I
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    cfc (fun z : ℂ => z - Complex.I) a =
      a - algebraMap ℂ A Complex.I := by
  calc
    cfc (fun z : ℂ => z - Complex.I) a =
        cfc id a - cfc (fun _ : ℂ => Complex.I) a :=
      cfc_sub (a := a) (f := id) (g := fun _ : ℂ => Complex.I)
        continuousOn_id continuousOn_const
    _ = a - algebraMap ℂ A Complex.I := by
      rw [cfc_id ℂ a ha.isStarNormal,
        cfc_const Complex.I a ha.isStarNormal]
theorem IsSelfAdjoint.cfc_add_I
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    cfc (fun z : ℂ => z + Complex.I) a =
      a + algebraMap ℂ A Complex.I := by
  calc
    cfc (fun z : ℂ => z + Complex.I) a =
        cfc id a + cfc (fun _ : ℂ => Complex.I) a :=
      cfc_add (a := a) (f := id) (g := fun _ : ℂ => Complex.I)
        continuousOn_id continuousOn_const
    _ = a + algebraMap ℂ A Complex.I := by
      rw [cfc_id ℂ a ha.isStarNormal,
        cfc_const Complex.I a ha.isStarNormal]
theorem IsSelfAdjoint.isUnit_sub_I
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    IsUnit (a - algebraMap ℂ A Complex.I) := by
  have hunit := (isUnit_cfc_iff (fun z : ℂ => z - Complex.I) a
    (continuousOn_id.sub continuousOn_const) ha.isStarNormal).2
      (fun z hz => ha.sub_I_ne_zero_of_mem_spectrum hz)
  rw [ha.cfc_sub_I] at hunit
  exact hunit
theorem IsSelfAdjoint.isUnit_add_I
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    IsUnit (a + algebraMap ℂ A Complex.I) := by
  have hunit := (isUnit_cfc_iff (fun z : ℂ => z + Complex.I) a
    (continuousOn_id.add continuousOn_const) ha.isStarNormal).2
      (fun z hz => ha.add_I_ne_zero_of_mem_spectrum hz)
  rw [ha.cfc_add_I] at hunit
  exact hunit
theorem lowerSelfAdjointResolvent_eq_ringInverse
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    lowerSelfAdjointResolvent a =
      (a - algebraMap ℂ A Complex.I)⁻¹ʳ := by
  unfold lowerSelfAdjointResolvent
  rw [cfc_inv (fun z : ℂ => z - Complex.I) a
    (fun z hz => ha.sub_I_ne_zero_of_mem_spectrum hz)
    (continuousOn_id.sub continuousOn_const) ha.isStarNormal]
  rw [ha.cfc_sub_I]
theorem upperSelfAdjointResolvent_eq_ringInverse
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    upperSelfAdjointResolvent a =
      (a + algebraMap ℂ A Complex.I)⁻¹ʳ := by
  unfold upperSelfAdjointResolvent
  rw [cfc_inv (fun z : ℂ => z + Complex.I) a
    (fun z hz => ha.add_I_ne_zero_of_mem_spectrum hz)
    (continuousOn_id.add continuousOn_const) ha.isStarNormal]
  rw [ha.cfc_add_I]
theorem lowerSelfAdjointResolvent_sub
    {A : Type*} [CStarAlgebra A] {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    lowerSelfAdjointResolvent a - lowerSelfAdjointResolvent b =
      lowerSelfAdjointResolvent a * (b - a) * lowerSelfAdjointResolvent b := by
  rw [lowerSelfAdjointResolvent_eq_ringInverse ha,
    lowerSelfAdjointResolvent_eq_ringInverse hb,
    Ring.inverse_sub_inverse (iff_of_true ha.isUnit_sub_I hb.isUnit_sub_I)]
  congr 2
  noncomm_ring
theorem upperSelfAdjointResolvent_sub
    {A : Type*} [CStarAlgebra A] {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    upperSelfAdjointResolvent a - upperSelfAdjointResolvent b =
      upperSelfAdjointResolvent a * (b - a) * upperSelfAdjointResolvent b := by
  rw [upperSelfAdjointResolvent_eq_ringInverse ha,
    upperSelfAdjointResolvent_eq_ringInverse hb,
    Ring.inverse_sub_inverse (iff_of_true ha.isUnit_add_I hb.isUnit_add_I)]
  congr 2
  noncomm_ring
theorem inv_sub_I_add_inv_add_I_eq_boundedSelfAdjointScalar
    {z : ℂ} (hz : z.im = 0) :
    (z - Complex.I)⁻¹ + (z + Complex.I)⁻¹ =
      boundedSelfAdjointScalar z.re := by
  have hz_eq : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [hz]
  rw [hz_eq]
  have hm : (z.re : ℂ) - Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  have hp : (z.re : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  have hr : (1 + (z.re : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (ne_of_gt (by positivity : 0 < 1 + z.re ^ 2))
  unfold boundedSelfAdjointScalar
  push_cast
  field_simp [hm, hp, hr]
  ring_nf
  rw [Complex.I_sq]
  norm_num
  ring
theorem boundedSelfAdjointTransform_eq_resolvents
    {A : Type*} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) :
    boundedSelfAdjointTransform a =
      lowerSelfAdjointResolvent a + upperSelfAdjointResolvent a := by
  unfold boundedSelfAdjointTransform lowerSelfAdjointResolvent
    upperSelfAdjointResolvent
  rw [cfc_real_eq_complex boundedSelfAdjointScalar ha]
  rw [← cfc_add (a := a)
    (f := fun z : ℂ => (z - Complex.I)⁻¹)
    (g := fun z : ℂ => (z + Complex.I)⁻¹)
    ha.continuousOn_inv_sub_I ha.continuousOn_inv_add_I]
  apply cfc_congr
  intro z hz
  exact (inv_sub_I_add_inv_add_I_eq_boundedSelfAdjointScalar
    (ha.im_eq_zero_of_mem_spectrum hz)).symm
theorem norm_lowerSelfAdjointResolvent_sub_apply_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (x : H) :
    ‖(lowerSelfAdjointResolvent S - lowerSelfAdjointResolvent T) x‖ ≤
      ‖(T - S) (lowerSelfAdjointResolvent T x)‖ := by
  rw [lowerSelfAdjointResolvent_sub hS hT]
  calc
    ‖(lowerSelfAdjointResolvent S * (T - S) *
        lowerSelfAdjointResolvent T) x‖ =
        ‖lowerSelfAdjointResolvent S
          ((T - S) (lowerSelfAdjointResolvent T x))‖ := by rfl
    _ ≤ ‖lowerSelfAdjointResolvent S‖ *
        ‖(T - S) (lowerSelfAdjointResolvent T x)‖ :=
      (lowerSelfAdjointResolvent S).le_opNorm _
    _ ≤ 1 * ‖(T - S) (lowerSelfAdjointResolvent T x)‖ :=
      mul_le_mul_of_nonneg_right (norm_lowerSelfAdjointResolvent_le_one hS)
        (norm_nonneg _)
    _ = ‖(T - S) (lowerSelfAdjointResolvent T x)‖ := one_mul _
theorem norm_upperSelfAdjointResolvent_sub_apply_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (x : H) :
    ‖(upperSelfAdjointResolvent S - upperSelfAdjointResolvent T) x‖ ≤
      ‖(T - S) (upperSelfAdjointResolvent T x)‖ := by
  rw [upperSelfAdjointResolvent_sub hS hT]
  calc
    ‖(upperSelfAdjointResolvent S * (T - S) *
        upperSelfAdjointResolvent T) x‖ =
        ‖upperSelfAdjointResolvent S
          ((T - S) (upperSelfAdjointResolvent T x))‖ := by rfl
    _ ≤ ‖upperSelfAdjointResolvent S‖ *
        ‖(T - S) (upperSelfAdjointResolvent T x)‖ :=
      (upperSelfAdjointResolvent S).le_opNorm _
    _ ≤ 1 * ‖(T - S) (upperSelfAdjointResolvent T x)‖ :=
      mul_le_mul_of_nonneg_right (norm_upperSelfAdjointResolvent_le_one hS)
        (norm_nonneg _)
    _ = ‖(T - S) (upperSelfAdjointResolvent T x)‖ := one_mul _
theorem norm_boundedSelfAdjointTransform_sub_apply_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S T : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (x : H) :
    ‖(boundedSelfAdjointTransform S - boundedSelfAdjointTransform T) x‖ ≤
      ‖(T - S) (lowerSelfAdjointResolvent T x)‖ +
        ‖(T - S) (upperSelfAdjointResolvent T x)‖ := by
  rw [boundedSelfAdjointTransform_eq_resolvents hS,
    boundedSelfAdjointTransform_eq_resolvents hT]
  have hrearrange :
      (lowerSelfAdjointResolvent S + upperSelfAdjointResolvent S) -
          (lowerSelfAdjointResolvent T + upperSelfAdjointResolvent T) =
        (lowerSelfAdjointResolvent S - lowerSelfAdjointResolvent T) +
          (upperSelfAdjointResolvent S - upperSelfAdjointResolvent T) := by
    abel
  rw [hrearrange]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_lowerSelfAdjointResolvent_sub_apply_le hS hT x)
    (norm_upperSelfAdjointResolvent_sub_apply_le hS hT x))
set_option maxHeartbeats 800000 in
theorem StarAlgHom.exists_selfAdjoint_norm_le_one_atomic_apply_sub_norm_lt_of_irreducible
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTnorm : ‖T‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧
      ‖atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
        diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
          (finiteHilbertSum ξ)‖ < ε := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
      letI := hI
      refine ⟨0, IsSelfAdjoint.zero A, by simp, ?_⟩
      have hzero (x : HilbertSum (fun _ : I => H)) : x = 0 := by
        apply lp.ext
        funext i
        exact isEmptyElim i
      have htarget :
          atomicRepresentation (fun _ : I => π) 0 (finiteHilbertSum ξ) -
            diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
              (finiteHilbertSum ξ) = 0 := hzero _
      rw [htarget, norm_zero]
      simpa using hε
  | inr hI =>
      letI := hI
      let S : H →L[ℂ] H := strictContractionPreimage T
      have hS : IsSelfAdjoint S := isSelfAdjoint_strictContractionPreimage T
      let δ : ℝ := ε / (2 * (Fintype.card I : ℝ))
      have hcard : 0 < (Fintype.card I : ℝ) := by
        exact_mod_cast Fintype.card_pos
      have hδ : 0 < δ := by
        dsimp [δ]
        positivity
      let η : Sum I I → H := Sum.elim
        (fun i => lowerSelfAdjointResolvent S (ξ i))
        (fun i => upperSelfAdjointResolvent S (ξ i))
      obtain ⟨b, hbself, hb⟩ :=
        π.exists_selfAdjoint_atomic_apply_sub_norm_lt_of_irreducible hπ η S hS hδ
      let a : A := boundedSelfAdjointTransform b
      have haself : IsSelfAdjoint a :=
        isSelfAdjoint_boundedSelfAdjointTransform hbself
      have hanorm : ‖a‖ ≤ 1 := norm_boundedSelfAdjointTransform_le_one b
      refine ⟨a, haself, hanorm, ?_⟩
      have hπbself : IsSelfAdjoint (π b) := hbself.map π
      have hcoord (k : Sum I I) :
          ‖(S - π b) (η k)‖ < δ := by
        have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (atomicRepresentation (fun _ : Sum I I => π) b (finiteHilbertSum η) -
            diagonal (fun _ : Sum I I => S) ‖S‖ (norm_nonneg S) (fun _ => le_rfl)
              (finiteHilbertSum η)) k
        have hdirect : ‖π b (η k) - S (η k)‖ < δ := hle.trans_lt hb
        simpa [norm_sub_rev] using hdirect
      have hpoint (i : I) :
          ‖(boundedSelfAdjointTransform (π b) -
              boundedSelfAdjointTransform S) (ξ i)‖ < 2 * δ := by
        refine (norm_boundedSelfAdjointTransform_sub_apply_le
          hπbself hS (ξ i)).trans_lt ?_
        have hl := hcoord (Sum.inl i)
        have hu := hcoord (Sum.inr i)
        simpa [η, two_mul] using add_lt_add hl hu
      let v : HilbertSum (fun _ : I => H) :=
        atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
          diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
            (finiteHilbertSum ξ)
      have hpreimage : boundedSelfAdjointTransform S = T := by
        exact boundedSelfAdjointTransform_strictContractionPreimage hT hTnorm
      have hmap : π a = boundedSelfAdjointTransform (π b) := by
        exact π.map_boundedSelfAdjointTransform b hbself
      have hvpoint (i : I) : ‖v i‖ < 2 * δ := by
        simpa [v, a, atomicRepresentation_apply, finiteHilbertSum_apply,
          diagonal_apply, hmap, hpreimage] using hpoint i
      let w : I → HilbertSum (fun _ : I => H) :=
        fun i => lp.single 2 i (v i)
      have hvsum : v = ∑ i : I, w i := by
        apply lp.ext
        funext j
        simp only [lp.coeFn_single, lp.coeFn_sum, Finset.sum_apply,
          Finset.sum_pi_single, w]
        simp
      have htriangle : ‖∑ i : I, w i‖ ≤ ∑ i : I, ‖w i‖ := by
        exact norm_sum_le Finset.univ w
      have hsingle (i : I) : ‖w i‖ = ‖v i‖ := by
        dsimp [w]
        exact lp.norm_single (E := fun _ : I => H) (p := 2)
          (by norm_num : (0 : ℝ≥0∞) < 2) i (v i)
      calc
        ‖v‖ = ‖∑ i : I, w i‖ := congrArg norm hvsum
        _ ≤ ∑ i : I, ‖w i‖ := htriangle
        _ = ∑ i : I, ‖v i‖ := by
          apply Finset.sum_congr rfl
          intro i _
          exact hsingle i
        _ < ∑ _i : I, 2 * δ :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            (fun i _ => hvpoint i)
        _ = ε := by
          simp [δ]
          field_simp
set_option maxHeartbeats 800000 in
theorem StarAlgHom.exists_selfAdjoint_norm_le_one_atomic_apply_sub_norm_lt_of_irreducible'
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTnorm : ‖T‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧
      ‖atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
        diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
          (finiteHilbertSum ξ)‖ < ε := by
  classical
  let x : HilbertSum (fun _ : I => H) := finiteHilbertSum ξ
  let D : HilbertSum (fun _ : I => H) →L[ℂ]
      HilbertSum (fun _ : I => H) :=
    diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
  let M : ℝ := ‖D x‖
  let q : ℝ := min (1 / 2 : ℝ) (ε / (2 * (M + 1)))
  have hM : 0 ≤ M := norm_nonneg _
  have hqpos : 0 < q := by
    dsimp [q]
    rw [lt_min_iff]
    constructor <;> positivity
  have hqhalf : q ≤ 1 / 2 := by
    exact min_le_left _ _
  have hqbound : q ≤ ε / (2 * (M + 1)) := by
    exact min_le_right _ _
  let r : ℝ := 1 - q
  have hrpos : 0 < r := by
    dsimp [r]
    linarith
  have hrlt : r < 1 := by
    dsimp [r]
    linarith
  let T' : H →L[ℂ] H := r • T
  have hT'self : IsSelfAdjoint T' := by
    rw [IsSelfAdjoint]
    simp [T', hT.star_eq]
  have hT'norm : ‖T'‖ < 1 := by
    calc
      ‖T'‖ = r * ‖T‖ := by
        simp [T', norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hTnorm hrpos.le
      _ < 1 := by simpa using hrlt
  obtain ⟨a, haself, hanorm, ha⟩ :=
    π.exists_selfAdjoint_norm_le_one_atomic_apply_sub_norm_lt_of_irreducible
      hπ ξ T' hT'self hT'norm (half_pos hε)
  refine ⟨a, haself, hanorm, ?_⟩
  let D' : HilbertSum (fun _ : I => H) →L[ℂ]
      HilbertSum (fun _ : I => H) :=
    diagonal (fun _ : I => T') ‖T'‖ (norm_nonneg T') (fun _ => le_rfl)
  have hD'scale : D' x = r • D x := by
    apply lp.ext
    funext i
    simp [D', D, x, T', diagonal_apply, finiteHilbertSum_apply]
  have hqmul : q * M < ε / 2 := by
    have hstrict : q * M < q * (M + 1) := by
      exact mul_lt_mul_of_pos_left (by linarith) hqpos
    have hle : q * (M + 1) ≤ ε / 2 := by
      calc
        q * (M + 1) ≤ (ε / (2 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_right hqbound (by linarith)
        _ = ε / 2 := by field_simp
    exact hstrict.trans_le hle
  have hscale : ‖D' x - D x‖ < ε / 2 := by
    rw [hD'scale]
    have hrewrite : r • D x - D x = (-q) • D x := by
      dsimp [r]
      rw [sub_smul, one_smul, neg_smul]
      abel
    rw [hrewrite, norm_smul, Real.norm_eq_abs]
    simpa [abs_of_pos hqpos, M] using hqmul
  let u : HilbertSum (fun _ : I => H) :=
    atomicRepresentation (fun _ : I => π) a x
  have hu : ‖u - D' x‖ < ε / 2 := by
    simpa [u, D', x] using ha
  have hrearrange : u - D x = (u - D' x) + (D' x - D x) := by
    abel
  calc
    ‖u - D x‖ ≤ ‖u - D' x‖ + ‖D' x - D x‖ := by
      rw [hrearrange]
      exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hu hscale
    _ = ε := by ring
set_option maxHeartbeats 800000 in
theorem StarAlgHom.exists_selfAdjoint_atomic_apply_sub_norm_lt_of_irreducible_norm_le
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ ‖T‖ ∧
      ‖atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
        diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
          (finiteHilbertSum ξ)‖ < ε := by
  classical
  by_cases hTzero : ‖T‖ = 0
  · have hzero : T = 0 := norm_eq_zero.mp hTzero
    subst T
    refine ⟨0, IsSelfAdjoint.zero A, by simp, ?_⟩
    have hz :
        atomicRepresentation (fun _ : I => π) 0 (finiteHilbertSum ξ) -
          diagonal (fun _ : I => (0 : H →L[ℂ] H))
            ‖(0 : H →L[ℂ] H)‖ (norm_nonneg (0 : H →L[ℂ] H))
            (fun _ => le_rfl) (finiteHilbertSum ξ) = 0 := by
      apply lp.ext
      funext i
      simp
    rw [hz, norm_zero]
    exact hε
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hTzero)
    let S : H →L[ℂ] H := ‖T‖⁻¹ • T
    have hSself : IsSelfAdjoint S := by
      change IsSelfAdjoint (‖T‖⁻¹ • T)
      rw [IsSelfAdjoint]
      simp [hT.star_eq]
    have hSnorm : ‖S‖ ≤ 1 := by
      change ‖‖T‖⁻¹ • T‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTpos)]
      field_simp
      exact le_rfl
    obtain ⟨b, hbself, hbnorm, hb⟩ :=
      π.exists_selfAdjoint_norm_le_one_atomic_apply_sub_norm_lt_of_irreducible'
        hπ ξ S hSself hSnorm (div_pos hε hTpos)
    let a : A := ‖T‖ • b
    have haself : IsSelfAdjoint a := by
      change IsSelfAdjoint (‖T‖ • b)
      rw [IsSelfAdjoint]
      simp [hbself.star_eq]
    have hanorm : ‖a‖ ≤ ‖T‖ := by
      change ‖‖T‖ • b‖ ≤ ‖T‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hTpos]
      nlinarith [norm_nonneg b]
    refine ⟨a, haself, hanorm, ?_⟩
    let x : HilbertSum (fun _ : I => H) := finiteHilbertSum ξ
    let D : HilbertSum (fun _ : I => H) →L[ℂ]
        HilbertSum (fun _ : I => H) :=
      diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
    let D' : HilbertSum (fun _ : I => H) →L[ℂ]
        HilbertSum (fun _ : I => H) :=
      diagonal (fun _ : I => S) ‖S‖ (norm_nonneg S) (fun _ => le_rfl)
    let y : HilbertSum (fun _ : I => H) :=
      atomicRepresentation (fun _ : I => π) b x - D' x
    have hy : ‖y‖ < ε / ‖T‖ := by
      simpa [y, x, D'] using hb
    have hscale :
        atomicRepresentation (fun _ : I => π) a x - D x = ‖T‖ • y := by
      have hpimap : π (‖T‖ • b) = ‖T‖ • π b :=
        LinearMapClass.map_smul_of_tower π ‖T‖ b
      apply lp.ext
      funext i
      simp only [atomicRepresentation_apply, lp.coeFn_sub, Pi.sub_apply,
        D, D', diagonal_apply, y, x, finiteHilbertSum_apply]
      change (π (‖T‖ • b)) (ξ i) - T (ξ i) =
        ‖T‖ • ((π b) (ξ i) - (‖T‖⁻¹ • T) (ξ i))
      rw [hpimap]
      simp only [ContinuousLinearMap.smul_apply, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ hTzero, one_smul]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hTpos]
    calc
      ‖T‖ * ‖y‖ < ‖T‖ * (ε / ‖T‖) := mul_lt_mul_of_pos_left hy hTpos
      _ = ε := by field_simp
set_option maxHeartbeats 800000 in
theorem StarAlgHom.exists_cornerSupported_selfAdjoint_norm_le_one_atomic_apply_sub_norm_lt
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsIrreducible π)
    {e : A} (he : IsStarProjection e)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (hξ : ∀ i, π e (ξ i) = ξ i)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : ‖T‖ ≤ 1)
    (hTrange : (π e) * T = T) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧ e * a = a ∧ a * e = a ∧
      ‖atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
        diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
          (finiteHilbertSum ξ)‖ < ε := by
  classical
  obtain ⟨b, hbself, hbnorm, hb⟩ :=
    π.exists_selfAdjoint_norm_le_one_atomic_apply_sub_norm_lt_of_irreducible'
      hπ ξ T hT hTnorm hε
  let a : A := e * b * e
  have haself : IsSelfAdjoint a := by
    rw [IsSelfAdjoint]
    simp only [a, star_mul, he.isSelfAdjoint.star_eq, hbself.star_eq]
    exact (mul_assoc e b e).symm
  have hanorm : ‖a‖ ≤ 1 := by
    calc
      ‖a‖ ≤ ‖e‖ * ‖b‖ * ‖e‖ := by
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by gcongr <;> exact he.norm_le
      _ = 1 := by ring
  have haleft : e * a = a := by
    dsimp [a]
    calc
      e * (e * b * e) = (e * e) * b * e := by noncomm_ring
      _ = e * b * e := by rw [he.isIdempotentElem.eq]
  have haright : a * e = a := by
    dsimp [a]
    calc
      e * b * e * e = e * b * (e * e) := by noncomm_ring
      _ = e * b * e := by rw [he.isIdempotentElem.eq]
  refine ⟨a, haself, hanorm, haleft, haright, ?_⟩
  let P : H →L[ℂ] H := π e
  have hP : IsStarProjection P := he.map π
  let Q : HilbertSum (fun _ : I => H) →L[ℂ]
      HilbertSum (fun _ : I => H) :=
    diagonal (fun _ : I => P) 1 zero_le_one (fun _ => hP.norm_le)
  let raw : HilbertSum (fun _ : I => H) :=
    atomicRepresentation (fun _ : I => π) b (finiteHilbertSum ξ) -
      diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
        (finiteHilbertSum ξ)
  let out : HilbertSum (fun _ : I => H) :=
    atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
      diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
        (finiteHilbertSum ξ)
  have hout : out = Q raw := by
    apply lp.ext
    funext i
    simp only [out, raw, Q, P, atomicRepresentation_apply,
      finiteHilbertSum_apply, lp.coeFn_sub, Pi.sub_apply, diagonal_apply]
    have hmap : π a = (π e) * (π b) * (π e) := by simp [a]
    rw [hmap]
    change π e (π b (π e (ξ i))) - T (ξ i) =
      π e (π b (ξ i) - T (ξ i))
    rw [hξ i, map_sub]
    have hTout : π e (T (ξ i)) = T (ξ i) := by
      have happ := congrArg (fun S : H →L[ℂ] H => S (ξ i)) hTrange
      exact happ
    rw [hTout]
  rw [show
    atomicRepresentation (fun _ : I => π) a (finiteHilbertSum ξ) -
      diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
        (finiteHilbertSum ξ) = out by rfl, hout]
  calc
    ‖Q raw‖ ≤ ‖Q‖ * ‖raw‖ := Q.le_opNorm raw
    _ ≤ 1 * ‖raw‖ := by
      gcongr
      exact norm_diagonal_le (fun _ : I => P) 1 zero_le_one
        (fun _ => hP.norm_le)
    _ < ε := by simpa [raw] using hb
end
section
open scoped InnerProductSpace CStarAlgebra ENNReal lp
open MX.A
open MX.I
namespace MX.A
theorem norm_comp_starProjection_le_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    [FiniteDimensional ℂ E] (D : H →L[ℂ] H) :
    ‖D * E.starProjection‖ ≤
      ∑ i : Fin (Module.finrank ℂ E),
        ‖D ((stdOrthonormalBasis ℂ E i : E) : H)‖ := by
  let b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
    stdOrthonormalBasis ℂ E
  rw [show E.starProjection =
      ∑ i, InnerProductSpace.rankOne ℂ ((b i : E) : H) ((b i : E) : H) by
    exact b.starProjection_eq_sum_rankOne]
  rw [Finset.mul_sum]
  calc
    ‖∑ i, D * InnerProductSpace.rankOne ℂ ((b i : E) : H) ((b i : E) : H)‖ ≤
        ∑ i, ‖D * InnerProductSpace.rankOne ℂ ((b i : E) : H) ((b i : E) : H)‖ :=
      norm_sum_le _ _
    _ = ∑ i, ‖D ((b i : E) : H)‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show D * InnerProductSpace.rankOne ℂ ((b i : E) : H) ((b i : E) : H) =
          InnerProductSpace.rankOne ℂ (D ((b i : E) : H)) ((b i : E) : H) by
        exact InnerProductSpace.comp_rankOne _ _ D]
      have hbnorm : ‖((b i : E) : H)‖ = 1 := b.norm_eq_one i
      rw [InnerProductSpace.norm_rankOne, hbnorm, mul_one]
def projectionResidual
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R P : H →L[ℂ] H) : H →L[ℂ] H :=
  R * P + P * R - P * R * P
theorem isSelfAdjoint_projectionResidual
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R P : H →L[ℂ] H}
    (hR : IsSelfAdjoint R) (hP : IsSelfAdjoint P) :
    IsSelfAdjoint (projectionResidual R P) := by
  rw [IsSelfAdjoint]
  simp only [projectionResidual, star_sub, star_add, star_mul,
    hR.star_eq, hP.star_eq]
  noncomm_ring
theorem projectionResidual_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R P : H →L[ℂ] H} (hP : P * P = P) :
    projectionResidual R P * P = R * P := by
  simp only [projectionResidual, add_mul, sub_mul, mul_assoc, hP]
  abel
theorem norm_projectionResidual_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R P : H →L[ℂ] H}
    (hR : IsSelfAdjoint R) (hP : IsSelfAdjoint P) (hPnorm : ‖P‖ ≤ 1) :
    ‖projectionResidual R P‖ ≤ 3 * ‖R * P‖ := by
  have hPR : ‖P * R‖ = ‖R * P‖ := by
    calc
      ‖P * R‖ = ‖star (R * P)‖ := by rw [star_mul, hR.star_eq, hP.star_eq]
      _ = ‖R * P‖ := norm_star _
  have hPRP : ‖P * R * P‖ ≤ ‖R * P‖ := by
    calc
      ‖P * R * P‖ = ‖P * (R * P)‖ := by rw [mul_assoc]
      _ ≤ ‖P‖ * ‖R * P‖ := norm_mul_le _ _
      _ ≤ 1 * ‖R * P‖ := mul_le_mul_of_nonneg_right hPnorm (norm_nonneg _)
      _ = ‖R * P‖ := one_mul _
  calc
    ‖projectionResidual R P‖ ≤ ‖R * P + P * R‖ + ‖P * R * P‖ := by
      exact norm_sub_le (R * P + P * R) (P * R * P)
    _ ≤ (‖R * P‖ + ‖P * R‖) + ‖P * R * P‖ := by
      gcongr
      exact norm_add_le (R * P) (P * R)
    _ ≤ (‖R * P‖ + ‖R * P‖) + ‖R * P‖ := by
      rw [hPR]
      gcongr
    _ = 3 * ‖R * P‖ := by ring
theorem exists_selfAdjoint_norm_le_and_norm_sub_mul_starProjection_lt
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ ‖T‖ ∧
      ‖(pi a - T) * E.starProjection‖ < epsilon := by
  classical
  let b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
    stdOrthonormalBasis ℂ E
  let delta : ℝ := epsilon / ((Module.finrank ℂ E : ℝ) + 1)
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  obtain ⟨a, ha, hanorm, happ⟩ :=
    pi.exists_selfAdjoint_atomic_apply_sub_norm_lt_of_irreducible_norm_le
      hpi (fun i => ((b i : E) : H)) T hT hdelta
  refine ⟨a, ha, hanorm, ?_⟩
  have hcoord : ∀ i : Fin (Module.finrank ℂ E),
      ‖(pi a - T) ((b i : E) : H)‖ < delta := by
    intro i
    have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (atomicRepresentation (fun _ : Fin (Module.finrank ℂ E) => pi) a
          (finiteHilbertSum (fun i => ((b i : E) : H))) -
        diagonal (fun _ : Fin (Module.finrank ℂ E) => T) ‖T‖
          (norm_nonneg T) (fun _ => le_rfl)
          (finiteHilbertSum (fun i => ((b i : E) : H)))) i
    have hpoint :
        ‖(pi a - T) ((b i : E) : H)‖ ≤
          ‖atomicRepresentation (fun _ : Fin (Module.finrank ℂ E) => pi) a
              (finiteHilbertSum (fun i => ((b i : E) : H))) -
            diagonal (fun _ : Fin (Module.finrank ℂ E) => T) ‖T‖
              (norm_nonneg T) (fun _ => le_rfl)
              (finiteHilbertSum (fun i => ((b i : E) : H)))‖ := by
      simpa [sub_apply, atomicRepresentation_apply,
        diagonal_apply, finiteHilbertSum_apply] using hle
    exact hpoint.trans_lt happ
  calc
    ‖(pi a - T) * E.starProjection‖ ≤
        ∑ i : Fin (Module.finrank ℂ E),
          ‖(pi a - T) ((b i : E) : H)‖ :=
      norm_comp_starProjection_le_sum E (pi a - T)
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), delta := by
      exact Finset.sum_le_sum fun i _ => (hcoord i).le
    _ = (Module.finrank ℂ E : ℝ) * delta := by simp
    _ < epsilon := by
      have hlt : (Module.finrank ℂ E : ℝ) <
          (Module.finrank ℂ E : ℝ) + 1 := by linarith
      calc
        (Module.finrank ℂ E : ℝ) * delta <
            ((Module.finrank ℂ E : ℝ) + 1) * delta :=
          mul_lt_mul_of_pos_right hlt hdelta
        _ = epsilon := by
          dsimp [delta]
          field_simp
private structure InterpolationState
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (T : H →L[ℂ] H) (n : ℕ) where
  value : A
  isSelfAdjoint : IsSelfAdjoint value
  error_lt : ‖(T - pi value) * E.starProjection‖ < ‖T‖ / 6 / 2 ^ n
private theorem exists_initialState
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : 0 < ‖T‖) :
    ∃ s : InterpolationState pi E T 0, ‖s.value‖ ≤ ‖T‖ := by
  obtain ⟨a, ha, hanorm, happ⟩ :=
    exists_selfAdjoint_norm_le_and_norm_sub_mul_starProjection_lt
      pi hpi E T hT (by positivity : 0 < ‖T‖ / 6)
  refine ⟨⟨a, ha, ?_⟩, hanorm⟩
  have hid : (T - pi a) * E.starProjection = -(pi a - T) * E.starProjection := by
    noncomm_ring
  rw [hid, neg_mul, norm_neg]
  simpa only [pow_zero, div_one] using happ
private theorem exists_nextState
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : 0 < ‖T‖)
    (n : ℕ) (s : InterpolationState pi E T n) :
    ∃ t : InterpolationState pi E T (n + 1),
      IsSelfAdjoint (t.value - s.value) ∧
      ‖t.value - s.value‖ ≤ ‖T‖ / 2 / 2 ^ n := by
  let P : H →L[ℂ] H := E.starProjection
  let R : H →L[ℂ] H := T - pi s.value
  let B : H →L[ℂ] H := projectionResidual R P
  have hP : IsSelfAdjoint P := isSelfAdjoint_starProjection E
  have hR : IsSelfAdjoint R := hT.sub (s.isSelfAdjoint.map pi)
  have hB : IsSelfAdjoint B := isSelfAdjoint_projectionResidual hR hP
  have hBP : B * P = R * P := by
    exact projectionResidual_mul E.isIdempotentElem_starProjection
  have hBnorm : ‖B‖ < ‖T‖ / 2 / 2 ^ n := by
    calc
      ‖B‖ ≤ 3 * ‖R * P‖ :=
        norm_projectionResidual_le hR hP E.starProjection_norm_le
      _ < 3 * (‖T‖ / 6 / 2 ^ n) := by
        gcongr
        exact s.error_lt
      _ = ‖T‖ / 2 / 2 ^ n := by ring
  have heps : 0 < ‖T‖ / 6 / 2 ^ (n + 1) := by positivity
  obtain ⟨c, hc, hcnorm, hcapp⟩ :=
    exists_selfAdjoint_norm_le_and_norm_sub_mul_starProjection_lt
      pi hpi E B hB heps
  let tval : A := s.value + c
  have htself : IsSelfAdjoint tval := s.isSelfAdjoint.add hc
  have hterror : ‖(T - pi tval) * P‖ < ‖T‖ / 6 / 2 ^ (n + 1) := by
    have hid : (T - pi tval) * P = -(pi c - B) * P := by
      calc
        (T - pi tval) * P = (R - pi c) * P := by
          simp only [R, tval, map_add]
          noncomm_ring
        _ = B * P - pi c * P := by rw [sub_mul, ← hBP]
        _ = (B - pi c) * P := by rw [sub_mul]
        _ = -(pi c - B) * P := by noncomm_ring
    rw [hid, neg_mul, norm_neg]
    simpa [P] using hcapp
  refine ⟨⟨tval, htself, ?_⟩, ?_, ?_⟩
  · exact hterror
  · simpa [tval] using hc
  · simpa [tval] using hcnorm.trans hBnorm.le
private noncomputable def initialState
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : 0 < ‖T‖) :
    InterpolationState pi E T 0 :=
  Classical.choose (exists_initialState pi hpi E T hT hTnorm)
private theorem initialState_norm_le
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : 0 < ‖T‖) :
    ‖(initialState pi hpi E T hT hTnorm).value‖ ≤ ‖T‖ :=
  (Classical.choose_spec (exists_initialState pi hpi E T hT hTnorm))
private noncomputable def nextState
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : 0 < ‖T‖)
    (n : ℕ) (s : InterpolationState pi E T n) : InterpolationState pi E T (n + 1) :=
  Classical.choose (exists_nextState pi hpi E T hT hTnorm n s)
private theorem isSelfAdjoint_nextState_sub
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : 0 < ‖T‖)
    (n : ℕ) (s : InterpolationState pi E T n) :
    IsSelfAdjoint
      ((nextState pi hpi E T hT hTnorm n s).value - s.value) :=
  (Classical.choose_spec
    (exists_nextState pi hpi E T hT hTnorm n s)).1
private theorem nextState_sub_norm_le
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : 0 < ‖T‖)
    (n : ℕ) (s : InterpolationState pi E T n) :
    ‖(nextState pi hpi E T hT hTnorm n s).value - s.value‖ ≤
      ‖T‖ / 2 / 2 ^ n :=
  (Classical.choose_spec
    (exists_nextState pi hpi E T hT hTnorm n s)).2
theorem exists_selfAdjoint_norm_le_two_mul_and_sub_mul_starProjection_eq_zero
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 2 * ‖T‖ ∧
      (T - pi a) * E.starProjection = 0 := by
  classical
  by_cases hTzero : ‖T‖ = 0
  · have hT' : T = 0 := norm_eq_zero.mp hTzero
    refine ⟨0, .zero A, ?_, ?_⟩
    · simp [hTzero]
    · simp [hT']
  have hTnorm : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hTzero)
  let s0 : InterpolationState pi E T 0 :=
    initialState pi hpi E T hT hTnorm
  let s : ∀ n : ℕ, InterpolationState pi E T n := fun n =>
    Nat.rec s0 (fun n t => nextState pi hpi E T hT hTnorm n t) n
  let c : ℕ → A := fun n => (s (n + 1)).value - (s n).value
  have hs0norm : ‖(s 0).value‖ ≤ ‖T‖ := by
    simpa [s, s0] using initialState_norm_le pi hpi E T hT hTnorm
  have hcself (n : ℕ) : IsSelfAdjoint (c n) := by
    simpa [c, s] using
      isSelfAdjoint_nextState_sub pi hpi E T hT hTnorm n (s n)
  have hcnorm (n : ℕ) : ‖c n‖ ≤ ‖T‖ / 2 / 2 ^ n := by
    simpa [c, s] using
      nextState_sub_norm_le pi hpi E T hT hTnorm n (s n)
  have hcsum : Summable c :=
    (summable_geometric_two' ‖T‖).of_norm_bounded hcnorm
  have hcnormsum : Summable (fun n => ‖c n‖) :=
    (summable_geometric_two' ‖T‖).of_nonneg_of_le
      (fun n => norm_nonneg (c n)) hcnorm
  have hspartial (n : ℕ) :
      (s n).value = (s 0).value + ∑ i ∈ Finset.range n, c i := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          (s (n + 1)).value = (s n).value + c n := by
            simp only [c]
            abel
          _ = (s 0).value + (∑ i ∈ Finset.range n, c i) + c n := by rw [ih]
          _ = (s 0).value + ∑ i ∈ Finset.range (n + 1), c i := by
            rw [Finset.sum_range_succ]
            abel
  let a : A := (s 0).value + ∑' n, c n
  have hsumself : IsSelfAdjoint (∑' n, c n) := by
    rw [IsSelfAdjoint, tsum_star]
    apply tsum_congr
    intro n
    exact (hcself n).star_eq
  have haself : IsSelfAdjoint a := (s 0).isSelfAdjoint.add hsumself
  have hanorm : ‖a‖ ≤ 2 * ‖T‖ := by
    calc
      ‖a‖ ≤ ‖(s 0).value‖ + ‖∑' n, c n‖ := by
        exact norm_add_le _ _
      _ ≤ ‖T‖ + ∑' n, ‖c n‖ :=
        add_le_add hs0norm (norm_tsum_le_tsum_norm hcnormsum)
      _ ≤ ‖T‖ + ∑' n : ℕ, ‖T‖ / 2 / 2 ^ n := by
        exact add_le_add le_rfl
          (Summable.tsum_le_tsum hcnorm hcnormsum (summable_geometric_two' ‖T‖))
      _ = 2 * ‖T‖ := by rw [tsum_geometric_two']; ring
  have hstendsto : Filter.Tendsto (fun n => (s n).value) Filter.atTop (nhds a) := by
    have hsumtendsto := hcsum.hasSum.tendsto_sum_nat
    have hconst : Filter.Tendsto (fun _ : ℕ => (s 0).value) Filter.atTop
        (nhds (s 0).value) := tendsto_const_nhds
    have hadd := hconst.add hsumtendsto
    rw [show (fun n => (s n).value) =
        (fun n => (s 0).value + ∑ i ∈ Finset.range n, c i) by
      funext n
      exact hspartial n]
    simpa only [a] using hadd
  let piL : A →L[ℂ] (H →L[ℂ] H) :=
    pi.toAlgHom.toLinearMap.mkContinuous 1 fun x => by
      change ‖pi x‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le pi x
  have hpistendsto :
      Filter.Tendsto (fun n => pi (s n).value) Filter.atTop (nhds (pi a)) := by
    have hcont : Continuous piL := piL.continuous
    change Filter.Tendsto (fun n => piL (s n).value) Filter.atTop (nhds (piL a))
    exact (hcont.tendsto a).comp hstendsto
  have hrestendsto :
      Filter.Tendsto (fun n => (T - pi (s n).value) * E.starProjection)
        Filter.atTop (nhds ((T - pi a) * E.starProjection)) := by
    exact (tendsto_const_nhds.sub hpistendsto).mul tendsto_const_nhds
  have hgeom :
      Filter.Tendsto (fun n : ℕ => ‖T‖ / 6 / 2 ^ n) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hid : (fun n : ℕ => ‖T‖ / 6 / 2 ^ n) =
        (fun n : ℕ => (‖T‖ / 6) * (1 / 2 : ℝ) ^ n) := by
      funext n
      simp only [div_eq_mul_inv, one_mul, inv_pow]
    rw [hid]
    convert tendsto_const_nhds.mul hpow using 1
    simp
  have hresnormzero :
      Filter.Tendsto (fun n => ‖(T - pi (s n).value) * E.starProjection‖)
        Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => norm_nonneg _)
      (fun n => (s n).error_lt.le) hgeom
  have hreszero :
      Filter.Tendsto (fun n => (T - pi (s n).value) * E.starProjection)
        Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hresnormzero
  refine ⟨a, haself, hanorm, ?_⟩
  exact tendsto_nhds_unique hrestendsto hreszero
theorem exists_selfAdjoint_norm_le_two_mul_and_eq_on
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 2 * ‖T‖ ∧
      ∀ x : H, x ∈ E → pi a x = T x := by
  obtain ⟨a, ha, hanorm, hexact⟩ :=
    exists_selfAdjoint_norm_le_two_mul_and_sub_mul_starProjection_eq_zero
      pi hpi E T hT
  refine ⟨a, ha, hanorm, fun x hx => ?_⟩
  have happ := congrArg (fun S : H →L[ℂ] H => S x) hexact
  have hproj : E.starProjection x = x := E.starProjection_eq_self_iff.mpr hx
  have hzero : T x - pi a x = 0 := by
    simpa [ContinuousLinearMap.comp_apply, hproj] using happ
  exact (sub_eq_zero.mp hzero).symm
noncomputable def finiteReduction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Submodule ℂ H) (T : H →L[ℂ] H) : Submodule ℂ H :=
  E ⊔ E.map T.toLinearMap
noncomputable instance instFiniteDimensionalFiniteReduction
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] (T : H →L[ℂ] H) :
    FiniteDimensional ℂ (finiteReduction E T) := by
  dsimp [finiteReduction]
  exact Submodule.finiteDimensional_sup E (E.map T.toLinearMap)
noncomputable def finiteCompression
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) : H →L[ℂ] H :=
  let F := finiteReduction E T
  F.starProjection * T * F.starProjection
theorem isSelfAdjoint_finiteCompression
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (finiteCompression E T) := by
  let F := finiteReduction E T
  exact hT.conj_starProjection F
theorem finiteCompression_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : 0 ≤ T) :
    0 ≤ finiteCompression E T := by
  let F := finiteReduction E T
  let c := CFC.sqrt T
  have hcself : IsSelfAdjoint c := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have hcsq : c * c = T := by
    simpa only [c] using CFC.sqrt_mul_sqrt_self T hT
  rw [show finiteCompression E T = star (c * F.starProjection) *
      (c * F.starProjection) by
    change F.starProjection * T * F.starProjection =
      star (c * F.starProjection) * (c * F.starProjection)
    rw [star_mul, (isSelfAdjoint_starProjection F).star_eq, hcself.star_eq]
    calc
      F.starProjection * T * F.starProjection =
          F.starProjection * (c * c) * F.starProjection :=
        congrArg (fun R : H →L[ℂ] H =>
          F.starProjection * R * F.starProjection) hcsq.symm
      _ = F.starProjection * c * (c * F.starProjection) := by
        simp only [mul_assoc]]
  exact star_mul_self_nonneg _
theorem norm_finiteCompression_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) : ‖finiteCompression E T‖ ≤ ‖T‖ := by
  let F := finiteReduction E T
  calc
    ‖finiteCompression E T‖ ≤ ‖F.starProjection‖ * ‖T‖ * ‖F.starProjection‖ := by
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖T‖ * 1 := by gcongr <;> exact F.starProjection_norm_le
    _ = ‖T‖ := by ring
theorem finiteCompression_apply_of_mem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) {x : H} (hx : x ∈ E) :
    finiteCompression E T x = T x := by
  let F := finiteReduction E T
  have hxF : x ∈ F := (show E ≤ F from le_sup_left) hx
  have hTxF : T x ∈ F := by
    apply (show E.map T.toLinearMap ≤ F from le_sup_right)
    exact ⟨x, hx, rfl⟩
  simp [finiteCompression, F, F.starProjection_eq_self_iff.mpr hxF,
    F.starProjection_eq_self_iff.mpr hTxF]
theorem finiteCompression_supported
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) :
    let F := finiteReduction E T
    F.starProjection * finiteCompression E T = finiteCompression E T ∧
      finiteCompression E T * F.starProjection = finiteCompression E T := by
  let F := finiteReduction E T
  have hP : F.starProjection * F.starProjection = F.starProjection :=
    F.isIdempotentElem_starProjection
  change F.starProjection * (F.starProjection * T * F.starProjection) =
      F.starProjection * T * F.starProjection ∧
    (F.starProjection * T * F.starProjection) * F.starProjection =
      F.starProjection * T * F.starProjection
  constructor
  · calc
      F.starProjection * (F.starProjection * T * F.starProjection) =
          (F.starProjection * F.starProjection) * T * F.starProjection := by
            noncomm_ring
      _ = F.starProjection * T * F.starProjection := by rw [hP]
  · calc
      (F.starProjection * T * F.starProjection) * F.starProjection =
          F.starProjection * T * (F.starProjection * F.starProjection) := by
            noncomm_ring
      _ = F.starProjection * T * F.starProjection := by rw [hP]
theorem exists_selfAdjoint_finiteReduction_norm_le_two_mul
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    let F := finiteReduction E T
    let S := finiteCompression E T
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 2 * ‖T‖ ∧
      pi a * F.starProjection = S ∧ F.starProjection * pi a = S ∧
      ∀ x : H, x ∈ E → pi a x = T x := by
  let F := finiteReduction E T
  let S := finiteCompression E T
  have hSself : IsSelfAdjoint S := isSelfAdjoint_finiteCompression E T hT
  obtain ⟨a, haself, hanormS, hexact⟩ :=
    exists_selfAdjoint_norm_le_two_mul_and_sub_mul_starProjection_eq_zero
      pi hpi F S hSself
  have hSnorm : ‖S‖ ≤ ‖T‖ := norm_finiteCompression_le E T
  have hanorm : ‖a‖ ≤ 2 * ‖T‖ := hanormS.trans (by gcongr)
  have hSsupport := finiteCompression_supported E T
  have hright : pi a * F.starProjection = S := by
    have hsub : S * F.starProjection - pi a * F.starProjection = 0 := by
      simpa only [sub_mul] using hexact
    calc
      pi a * F.starProjection = S * F.starProjection :=
        (sub_eq_zero.mp hsub).symm
      _ = S := hSsupport.2
  have hleft : F.starProjection * pi a = S := by
    calc
      F.starProjection * pi a = star (pi a * F.starProjection) := by
        rw [star_mul, haself.map pi |>.star_eq,
          (isSelfAdjoint_starProjection F).star_eq]
      _ = star S := by rw [hright]
      _ = S := hSself.star_eq
  refine ⟨a, haself, hanorm, hright, hleft, fun x hx => ?_⟩
  have hxF : x ∈ F := (show E ≤ F from le_sup_left) hx
  have happ := congrArg (fun R : H →L[ℂ] H => R x) hright
  have hproj : F.starProjection x = x := F.starProjection_eq_self_iff.mpr hxF
  simpa [hproj, S, finiteCompression_apply_of_mem E T hx] using happ
noncomputable def centralizerRightMul
    {B : Type*} [CStarAlgebra B] (q : B) (hq : IsStarProjection q) :
    (StarSubalgebra.centralizer ℂ ({q} : Set B)) →⋆ₙₐ[ℂ] B where
  toFun x := (x : B) * q
  map_zero' := by simp
  map_add' x y := by simp [add_mul]
  map_smul' c x := by simp
  map_mul' x y := by
    have hy : q * (y : B) = (y : B) * q := by
      have hy' :=
        (StarSubalgebra.mem_centralizer_iff (R := ℂ)
          (s := ({q} : Set B)) (z := (y : B))).mp y.property q (by simp)
      exact hy'.1
    calc
      ((x : B) * (y : B)) * q = (x : B) * (y : B) * (q * q) := by
        rw [hq.isIdempotentElem.eq]
      _ = (x : B) * ((y : B) * q) * q := by simp only [mul_assoc]
      _ = (x : B) * (q * (y : B)) * q := by rw [hy]
      _ = ((x : B) * q) * ((y : B) * q) := by simp only [mul_assoc]
  map_star' x := by
    have hx : q * star (x : B) = star (x : B) * q := by
      have hx' :=
        (StarSubalgebra.mem_centralizer_iff (R := ℂ)
          (s := ({q} : Set B)) (z := (star x : B))).mp
            (star_mem x.property) q (by simp)
      exact hx'.1
    calc
      star (x : B) * q = q * star (x : B) := hx.symm
      _ = star q * star (x : B) := by rw [hq.isSelfAdjoint.star_eq]
      _ = star ((x : B) * q) := by rw [star_mul]
theorem cfc_mul_eq_of_mul_eq
    {B : Type*} [CStarAlgebra B] {a b q : B}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (hq : IsStarProjection q) (haq : Commute a q) (hbq : Commute b q)
    (hab : a * q = b * q) (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : f 0 = 0) :
    cfc f a * q = cfc f b * q := by
  let C : StarSubalgebra ℂ B :=
    StarSubalgebra.centralizer ℂ ({q} : Set B)
  letI : IsClosed (C : Set B) := by
    dsimp only [C]
    rw [StarSubalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  have haC : a ∈ C := by
    rw [StarSubalgebra.mem_centralizer_iff]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst z
    constructor
    · exact haq.eq.symm
    · simpa [hq.isSelfAdjoint.star_eq] using haq.eq.symm
  have hbC : b ∈ C := by
    rw [StarSubalgebra.mem_centralizer_iff]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst z
    constructor
    · exact hbq.eq.symm
    · simpa [hq.isSelfAdjoint.star_eq] using hbq.eq.symm
  let ac : C := ⟨a, haC⟩
  let bc : C := ⟨b, hbC⟩
  have hacself : IsSelfAdjoint ac := by
    rw [isSelfAdjoint_iff]
    exact Subtype.ext ha.star_eq
  have hbcself : IsSelfAdjoint bc := by
    rw [isSelfAdjoint_iff]
    exact Subtype.ext hb.star_eq
  let ι : C →⋆ₐ[ℂ] B := C.subtype
  let r : C →⋆ₙₐ[ℂ] B := centralizerRightMul q hq
  have hιa : ι (cfcₙ f ac) = cfcₙ f a := by
    simpa [ι, ac] using
      (ι.toNonUnitalStarAlgHom.map_cfcₙ f ac
        (hf := hf.continuousOn) (hf₀ := hf0)
        (hφ := continuous_subtype_val) (ha := hacself) (hφa := ha))
  have hιb : ι (cfcₙ f bc) = cfcₙ f b := by
    simpa [ι, bc] using
      (ι.toNonUnitalStarAlgHom.map_cfcₙ f bc
        (hf := hf.continuousOn) (hf₀ := hf0)
        (hφ := continuous_subtype_val) (ha := hbcself) (hφa := hb))
  have hra := r.map_cfcₙ f ac
    (hf := hf.continuousOn) (hf₀ := hf0) (hφ := by fun_prop)
    (ha := hacself) (hφa := by cfc_tac)
  have hrb := r.map_cfcₙ f bc
    (hf := hf.continuousOn) (hf₀ := hf0) (hφ := by fun_prop)
    (ha := hbcself) (hφa := by cfc_tac)
  rw [show r ac = a * q by rfl] at hra
  rw [show r bc = b * q by rfl] at hrb
  calc
    cfc f a * q = cfcₙ f a * q := by
      rw [cfcₙ_eq_cfc hf.continuousOn hf0]
    _ = r (cfcₙ f ac) := by rw [← hιa]; rfl
    _ = cfcₙ f (a * q) := hra
    _ = cfcₙ f (b * q) := by rw [hab]
    _ = r (cfcₙ f bc) := hrb.symm
    _ = cfcₙ f b * q := by rw [← hιb]; rfl
    _ = cfc f b * q := by rw [cfcₙ_eq_cfc hf.continuousOn hf0]
theorem exists_selfAdjoint_norm_le_and_eq_on
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ ‖T‖ ∧
      ∀ x : H, x ∈ E → pi a x = T x := by
  let F := finiteReduction E T
  let S := finiteCompression E T
  let q : H →L[ℂ] H := F.starProjection
  obtain ⟨a, ha, -, hright, hleft, -⟩ :=
    exists_selfAdjoint_finiteReduction_norm_le_two_mul pi hpi E T hT
  have hSself : IsSelfAdjoint S := isSelfAdjoint_finiteCompression E T hT
  have hSnorm : ‖S‖ ≤ ‖T‖ := norm_finiteCompression_le E T
  have hSsupport := finiteCompression_supported E T
  have hinterval : -‖T‖ ≤ ‖T‖ :=
    (neg_nonpos.mpr (norm_nonneg T)).trans (norm_nonneg T)
  let f : ℝ → ℝ := fun x =>
    (Set.projIcc (-‖T‖) ‖T‖ hinterval x : ℝ)
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    simp [Set.projIcc_of_mem, norm_nonneg]
  have hfnorm (x : ℝ) : ‖f x‖ ≤ ‖T‖ := by
    have hx := (Set.projIcc (-‖T‖) ‖T‖ hinterval x).property
    change |(Set.projIcc (-‖T‖) ‖T‖ hinterval x : ℝ)| ≤ ‖T‖
    exact abs_le.mpr hx
  have hfix : cfc f S = S := by
    calc
      cfc f S = cfc (fun x : ℝ => x) S := by
        apply cfc_congr
        intro x hx
        have hxnorm : ‖x‖ ≤ ‖S‖ := spectrum.norm_le_norm_of_mem hx
        have hxbound : -‖T‖ ≤ x ∧ x ≤ ‖T‖ := by
          rw [Real.norm_eq_abs, abs_le] at hxnorm
          exact ⟨(neg_le_neg hSnorm).trans hxnorm.1,
            hxnorm.2.trans hSnorm⟩
        dsimp only [f]
        exact congrArg Subtype.val
          (Set.projIcc_of_mem hinterval hxbound)
      _ = S := cfc_id' ℝ S
  have haq : Commute (pi a) q := by
    rw [commute_iff_eq]
    exact hright.trans hleft.symm
  have hSq : Commute S q := by
    rw [commute_iff_eq]
    exact hSsupport.2.trans hSsupport.1.symm
  let b : A := cfc f a
  have hbself : IsSelfAdjoint b := IsSelfAdjoint.cfc
  have hbnorm : ‖b‖ ≤ ‖T‖ := by
    exact norm_cfc_le (norm_nonneg T) fun x _ => hfnorm x
  have hpib : pi b = cfc f (pi a) := by
    exact StarAlgHomClass.map_cfc pi f a
      (hf := hf.continuousOn) (hφ := by fun_prop)
      (ha := ha) (hφa := ha.map pi)
  have hfcq : cfc f (pi a) * q = S := by
    calc
      cfc f (pi a) * q = cfc f S * q :=
        cfc_mul_eq_of_mul_eq (ha.map pi) hSself
          isStarProjection_starProjection haq hSq
          (hright.trans hSsupport.2.symm) f hf hf0
      _ = S := by rw [hfix, hSsupport.2]
  refine ⟨b, hbself, hbnorm, fun x hx => ?_⟩
  have hxF : x ∈ F := (show E ≤ F from le_sup_left) hx
  have hqx : q x = x := F.starProjection_eq_self_iff.mpr hxF
  have happ := congrArg (fun R : H →L[ℂ] H => R x) hfcq
  rw [hpib]
  simpa [ContinuousLinearMap.comp_apply, hqx, S,
    finiteCompression_apply_of_mem E T hx] using happ
theorem exists_nonneg_norm_le_and_eq_on
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : 0 ≤ T) :
    ∃ a : A, 0 ≤ a ∧ ‖a‖ ≤ ‖T‖ ∧
      ∀ x : H, x ∈ E → pi a x = T x := by
  let F := finiteReduction E T
  let S := finiteCompression E T
  let q : H →L[ℂ] H := F.starProjection
  have hTself : IsSelfAdjoint T := IsSelfAdjoint.of_nonneg hT
  have hSself : IsSelfAdjoint S := isSelfAdjoint_finiteCompression E T hTself
  have hSnonneg : 0 ≤ S := finiteCompression_nonneg E T hT
  have hSnorm : ‖S‖ ≤ ‖T‖ := norm_finiteCompression_le E T
  have hSsupport := finiteCompression_supported E T
  obtain ⟨a, ha, -, haexact⟩ :=
    exists_selfAdjoint_norm_le_and_eq_on pi hpi F S hSself
  have hright : pi a * q = S := by
    apply ContinuousLinearMap.ext
    intro x
    change pi a (q x) = S x
    rw [haexact (q x) (F.starProjection_apply_mem x)]
    have happ := congrArg (fun R : H →L[ℂ] H => R x) hSsupport.2
    simpa [ContinuousLinearMap.comp_apply] using happ
  have hleft : q * pi a = S := by
    calc
      q * pi a = star (pi a * q) := by
        rw [star_mul, ha.map pi |>.star_eq,
          (isSelfAdjoint_starProjection F).star_eq]
      _ = star S := by rw [hright]
      _ = S := hSself.star_eq
  have haq : Commute (pi a) q := by
    rw [commute_iff_eq]
    exact hright.trans hleft.symm
  have hSq : Commute S q := by
    rw [commute_iff_eq]
    exact hSsupport.2.trans hSsupport.1.symm
  have hinterval : 0 ≤ ‖T‖ := norm_nonneg T
  let f : ℝ → ℝ := fun x =>
    (Set.projIcc 0 ‖T‖ hinterval x : ℝ)
  have hf : Continuous f := by
    dsimp only [f]
    fun_prop
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    simp
  have hfnonneg (x : ℝ) : 0 ≤ f x := by
    exact (Set.projIcc 0 ‖T‖ hinterval x).property.1
  have hfnorm (x : ℝ) : ‖f x‖ ≤ ‖T‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg x)]
    exact (Set.projIcc 0 ‖T‖ hinterval x).property.2
  have hfix : cfc f S = S := by
    calc
      cfc f S = cfc (fun x : ℝ => x) S := by
        apply cfc_congr
        intro x hx
        have hxlower : 0 ≤ x := spectrum_nonneg_of_nonneg hSnonneg hx
        have hxnorm : ‖x‖ ≤ ‖S‖ := spectrum.norm_le_norm_of_mem hx
        have hxupper : x ≤ ‖T‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg hxlower] at hxnorm
          exact hxnorm.trans hSnorm
        dsimp only [f]
        exact congrArg Subtype.val
          (Set.projIcc_of_mem hinterval ⟨hxlower, hxupper⟩)
      _ = S := cfc_id' ℝ S
  let b : A := cfc f a
  have hbnonneg : 0 ≤ b := cfc_nonneg fun x _ => hfnonneg x
  have hbnorm : ‖b‖ ≤ ‖T‖ := by
    exact norm_cfc_le (norm_nonneg T) fun x _ => hfnorm x
  have hpib : pi b = cfc f (pi a) := by
    exact StarAlgHomClass.map_cfc pi f a
      (hf := hf.continuousOn) (hφ := by fun_prop)
      (ha := ha) (hφa := ha.map pi)
  have hfcq : cfc f (pi a) * q = S := by
    calc
      cfc f (pi a) * q = cfc f S * q :=
        cfc_mul_eq_of_mul_eq (ha.map pi) hSself
          isStarProjection_starProjection haq hSq
          (hright.trans hSsupport.2.symm) f hf hf0
      _ = S := by rw [hfix, hSsupport.2]
  refine ⟨b, hbnonneg, hbnorm, fun x hx => ?_⟩
  have hxF : x ∈ F := (show E ≤ F from le_sup_left) hx
  have hqx : q x = x := F.starProjection_eq_self_iff.mpr hxF
  have happ := congrArg (fun R : H →L[ℂ] H => R x) hfcq
  rw [hpib]
  simpa [ContinuousLinearMap.comp_apply, hqx, S,
    finiteCompression_apply_of_mem E T hx] using happ
theorem exists_positive_contraction_eq_on
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (T : H →L[ℂ] H) (hT : 0 ≤ T) (hTnorm : ‖T‖ ≤ 1) :
    ∃ a : A, 0 ≤ a ∧ ‖a‖ ≤ 1 ∧
      ∀ x : H, x ∈ E → pi a x = T x := by
  obtain ⟨a, ha, hanorm, haexact⟩ :=
    exists_nonneg_norm_le_and_eq_on pi hpi E T hT
  exact ⟨a, ha, hanorm.trans hTnorm, haexact⟩
theorem StarAlgHom.exists_cornerSupported_selfAdjoint_norm_le_and_eq_on_of_apply
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    {e : A} (he : IsStarProjection e)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → pi e x = x)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTE : ∀ x : H, x ∈ E → pi e (T x) = T x) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ ‖T‖ ∧
      e * a = a ∧ a * e = a ∧ ∀ x : H, x ∈ E → pi a x = T x := by
  obtain ⟨b, hbself, hbnorm, hbexact⟩ :=
    exists_selfAdjoint_norm_le_and_eq_on pi hpi E T hT
  let a : A := e * b * e
  have haself : IsSelfAdjoint a := by
    rw [IsSelfAdjoint]
    simp only [a, star_mul, he.isSelfAdjoint.star_eq, hbself.star_eq]
    exact (mul_assoc e b e).symm
  have hanorm : ‖a‖ ≤ ‖T‖ := by
    calc
      ‖a‖ ≤ ‖e‖ * ‖b‖ * ‖e‖ := by
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖T‖ * 1 := by
        gcongr <;> exact he.norm_le
      _ = ‖T‖ := by ring
  have haleft : e * a = a := by
    dsimp [a]
    calc
      e * (e * b * e) = (e * e) * b * e := by noncomm_ring
      _ = e * b * e := by rw [he.isIdempotentElem.eq]
  have haright : a * e = a := by
    dsimp [a]
    calc
      e * b * e * e = e * b * (e * e) := by noncomm_ring
      _ = e * b * e := by rw [he.isIdempotentElem.eq]
  refine ⟨a, haself, hanorm, haleft, haright, fun x hx => ?_⟩
  have hmap : pi a = pi e * pi b * pi e := by simp [a]
  rw [hmap]
  change pi e (pi b (pi e x)) = T x
  rw [hE x hx, hbexact x hx]
  exact hTE x hx
theorem StarAlgHom.exists_cornerSupported_selfAdjoint_norm_le_and_eq_on
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    {e : A} (he : IsStarProjection e)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → pi e x = x)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTrange : pi e * T = T) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ ‖T‖ ∧
      e * a = a ∧ a * e = a ∧ ∀ x : H, x ∈ E → pi a x = T x := by
  apply pi.exists_cornerSupported_selfAdjoint_norm_le_and_eq_on_of_apply
    hpi he E hE T hT
  intro x _hx
  exact congrArg (fun S : H →L[ℂ] H => S x) hTrange
theorem StarAlgHom.exists_cornerSupported_nonneg_norm_le_and_eq_on_of_apply
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    {e : A} (he : IsStarProjection e)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → pi e x = x)
    (T : H →L[ℂ] H) (hT : 0 ≤ T)
    (hTE : ∀ x : H, x ∈ E → pi e (T x) = T x) :
    ∃ a : A, 0 ≤ a ∧ ‖a‖ ≤ ‖T‖ ∧
      e * a = a ∧ a * e = a ∧ ∀ x : H, x ∈ E → pi a x = T x := by
  obtain ⟨b, hbnonneg, hbnorm, hbexact⟩ :=
    exists_nonneg_norm_le_and_eq_on pi hpi E T hT
  let a : A := e * b * e
  have hanonneg : 0 ≤ a := by
    simpa only [a, he.isSelfAdjoint.star_eq] using
      (star_right_conjugate_nonneg hbnonneg e)
  have hanorm : ‖a‖ ≤ ‖T‖ := by
    calc
      ‖a‖ ≤ ‖e‖ * ‖b‖ * ‖e‖ := by
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖T‖ * 1 := by
        gcongr <;> exact he.norm_le
      _ = ‖T‖ := by ring
  have haleft : e * a = a := by
    dsimp [a]
    calc
      e * (e * b * e) = (e * e) * b * e := by noncomm_ring
      _ = e * b * e := by rw [he.isIdempotentElem.eq]
  have haright : a * e = a := by
    dsimp [a]
    calc
      e * b * e * e = e * b * (e * e) := by noncomm_ring
      _ = e * b * e := by rw [he.isIdempotentElem.eq]
  refine ⟨a, hanonneg, hanorm, haleft, haright, fun x hx => ?_⟩
  have hmap : pi a = pi e * pi b * pi e := by simp [a]
  rw [hmap]
  change pi e (pi b (pi e x)) = T x
  rw [hE x hx, hbexact x hx]
  exact hTE x hx
theorem StarAlgHom.exists_cornerSupported_nonneg_norm_le_and_eq_on
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    {e : A} (he : IsStarProjection e)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → pi e x = x)
    (T : H →L[ℂ] H) (hT : 0 ≤ T)
    (hTrange : pi e * T = T) :
    ∃ a : A, 0 ≤ a ∧ ‖a‖ ≤ ‖T‖ ∧
      e * a = a ∧ a * e = a ∧ ∀ x : H, x ∈ E → pi a x = T x := by
  apply pi.exists_cornerSupported_nonneg_norm_le_and_eq_on_of_apply
    hpi he E hE T hT
  intro x _hx
  exact congrArg (fun S : H →L[ℂ] H => S x) hTrange
theorem StarAlgHom.exists_cornerSupported_positive_contraction_eq_on_of_apply
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    {e : A} (he : IsStarProjection e)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → pi e x = x)
    (T : H →L[ℂ] H) (hT : 0 ≤ T) (hTnorm : ‖T‖ ≤ 1)
    (hTE : ∀ x : H, x ∈ E → pi e (T x) = T x) :
    ∃ a : A, 0 ≤ a ∧ ‖a‖ ≤ 1 ∧
      e * a = a ∧ a * e = a ∧ ∀ x : H, x ∈ E → pi a x = T x := by
  obtain ⟨a, ha, hanorm, haleft, haright, haexact⟩ :=
    pi.exists_cornerSupported_nonneg_norm_le_and_eq_on_of_apply
      hpi he E hE T hT hTE
  exact ⟨a, ha, hanorm.trans hTnorm, haleft, haright, haexact⟩
theorem StarAlgHom.exists_cornerSupported_positive_contraction_eq_on
    {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    {e : A} (he : IsStarProjection e)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → pi e x = x)
    (T : H →L[ℂ] H) (hT : 0 ≤ T) (hTnorm : ‖T‖ ≤ 1)
    (hTrange : pi e * T = T) :
    ∃ a : A, 0 ≤ a ∧ ‖a‖ ≤ 1 ∧
      e * a = a ∧ a * e = a ∧ ∀ x : H, x ∈ E → pi a x = T x := by
  apply pi.exists_cornerSupported_positive_contraction_eq_on_of_apply
    hpi he E hE T hT hTnorm
  intro x _hx
  exact congrArg (fun S : H →L[ℂ] H => S x) hTrange
theorem StarAlgHom.exists_cornerSupported_selfAdjoint_norm_le_two_mul_and_eq_on
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi)
    {e : A} (he : IsStarProjection e)
    (E : Submodule ℂ H) [E.HasOrthogonalProjection] [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → pi e x = x)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTrange : pi e * T = T) :
    ∃ a : A, IsSelfAdjoint a ∧ ‖a‖ ≤ 2 * ‖T‖ ∧
      e * a = a ∧ a * e = a ∧ ∀ x : H, x ∈ E → pi a x = T x := by
  obtain ⟨a, ha, hanorm, haleft, haright, haexact⟩ :=
    pi.exists_cornerSupported_selfAdjoint_norm_le_and_eq_on
      hpi he E hE T hT hTrange
  have hanorm' : ‖a‖ ≤ 2 * ‖T‖ :=
    hanorm.trans (by nlinarith [norm_nonneg T])
  exact ⟨a, ha, hanorm', haleft, haright, haexact⟩
end MX.A
end
section
open NormedSpace
open scoped CStarAlgebra
namespace MX.A
theorem exp_apply_eq_of_eqOn_of_mapsTo
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H]
    (S T : H →L[ℂ] H) (E : Submodule ℂ H)
    (hST : ∀ x : H, x ∈ E → S x = T x)
    (hT : Set.MapsTo T E E) {x : H} (hx : x ∈ E) :
    exp S x = exp T x := by
  have hTpow (n : ℕ) {y : H} (hy : y ∈ E) : (T ^ n) y ∈ E := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
        rw [pow_succ']
        exact hT ih
  have hpow (n : ℕ) {y : H} (hy : y ∈ E) : (S ^ n) y = (T ^ n) y := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', pow_succ']
        change S ((S ^ n) y) = T ((T ^ n) y)
        rw [ih]
        exact hST _ (hTpow n hy)
  let ev : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H x
  have hSsum := (expSeries_hasSum_exp (𝕂 := ℂ) S).map ev ev.continuous
  have hTsum := (expSeries_hasSum_exp (𝕂 := ℂ) T).map ev ev.continuous
  apply HasSum.unique hSsum
  convert hTsum using 1
  · funext n
    simp only [ev, Function.comp_apply, ContinuousLinearMap.apply_apply,
      expSeries_apply_eq, map_smul]
    rw [hpow n hx]
  · simp [ev]
theorem StarAlgHom.expUnitary_apply_eq_of_eqOn_of_mapsTo
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (h : selfAdjoint A)
    (T : H →L[ℂ] H) (E : Submodule ℂ H)
    (heq : ∀ x : H, x ∈ E → pi (h : A) x = T x)
    (hT : Set.MapsTo T E E) {x : H} (hx : x ∈ E) :
    pi (selfAdjoint.expUnitary h : A) x =
      NormedSpace.exp (Complex.I • T) x := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  letI : NormedAlgebra ℚ (H →L[ℂ] H) :=
    NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  rw [selfAdjoint.expUnitary_coe,
    NormedSpace.map_exp pi (map_continuous pi)]
  have hmap : pi (Complex.I • (h : A)) = Complex.I • pi (h : A) :=
    map_smul pi Complex.I (h : A)
  rw [hmap]
  apply exp_apply_eq_of_eqOn_of_mapsTo
      (Complex.I • pi (h : A)) (Complex.I • T) E
  · intro y hy
    simp [heq y hy]
  · intro y hy
    simp only [smul_apply]
    exact E.smul_mem Complex.I (hT hy)
  · exact hx
end MX.A
end
section
open MX.A
open MX.I
open scoped Real
namespace MX.C.CAR_H1
def IsRootCornerUnitary (n : ℕ) (z : Limit) : Prop :=
  let e := limitMatrixUnit n 0 0
  star z * z = e ∧ z * star z = e ∧ e * z = z ∧ z * e = z
theorem isStarProjection_limitMatrixUnit_zero_zero (n : ℕ) :
    IsStarProjection (limitMatrixUnit n 0 0) := by
  constructor
  · rw [isIdempotentElem_iff]
    simp
  · rw [isSelfAdjoint_iff]
    simp
noncomputable def cornerLift (n : ℕ) (z : Limit) : Limit :=
  ∑ i : Fin (2 ^ n),
    limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 i
theorem cornerLift_eq_rowAverageLinear (n : ℕ) (z : Limit) :
    cornerLift n z = rowAverageLinear n z := rfl
@[simp]
theorem cornerLift_zero (n : ℕ) : cornerLift n 0 = 0 := by
  simp [cornerLift]
theorem star_cornerLift (n : ℕ) (z : Limit) :
    star (cornerLift n z) = cornerLift n (star z) := by
  classical
  simp only [cornerLift, star_sum, star_mul, star_limitMatrixUnit]
  apply Finset.sum_congr rfl
  intro i _
  noncomm_ring
private theorem cornerLift_mul_term (n : ℕ) (z : Limit)
    (hz : IsRootCornerUnitary n z) (i j : Fin (2 ^ n)) :
    (limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 i) *
        (limitMatrixUnit n j 0 * star z * limitMatrixUnit n 0 j) =
      if i = j then limitMatrixUnit n i i else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    calc
      (limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 i) *
          (limitMatrixUnit n i 0 * star z * limitMatrixUnit n 0 i) =
          limitMatrixUnit n i 0 * z *
            (limitMatrixUnit n 0 i * limitMatrixUnit n i 0) *
              star z * limitMatrixUnit n 0 i := by noncomm_ring
      _ = limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 0 *
              star z * limitMatrixUnit n 0 i := by simp
      _ = limitMatrixUnit n i 0 * (z * limitMatrixUnit n 0 0) *
              star z * limitMatrixUnit n 0 i := by noncomm_ring
      _ = limitMatrixUnit n i 0 * (z * star z) *
              limitMatrixUnit n 0 i := by rw [hz.2.2.2]; noncomm_ring
      _ = limitMatrixUnit n i 0 * limitMatrixUnit n 0 0 *
              limitMatrixUnit n 0 i := by rw [hz.2.1]
      _ = limitMatrixUnit n i i := by simp
  · rw [if_neg hij]
    calc
      (limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 i) *
          (limitMatrixUnit n j 0 * star z * limitMatrixUnit n 0 j) =
          limitMatrixUnit n i 0 * z *
            (limitMatrixUnit n 0 i * limitMatrixUnit n j 0) *
              star z * limitMatrixUnit n 0 j := by noncomm_ring
      _ = 0 := by rw [limitMatrixUnit_mul]; simp [hij]
private theorem cornerLift_star_mul_term (n : ℕ) (z : Limit)
    (hz : IsRootCornerUnitary n z) (i j : Fin (2 ^ n)) :
    (limitMatrixUnit n i 0 * star z * limitMatrixUnit n 0 i) *
        (limitMatrixUnit n j 0 * z * limitMatrixUnit n 0 j) =
      if i = j then limitMatrixUnit n i i else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    calc
      (limitMatrixUnit n i 0 * star z * limitMatrixUnit n 0 i) *
          (limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 i) =
          limitMatrixUnit n i 0 * star z *
            (limitMatrixUnit n 0 i * limitMatrixUnit n i 0) *
              z * limitMatrixUnit n 0 i := by noncomm_ring
      _ = limitMatrixUnit n i 0 * star z * limitMatrixUnit n 0 0 *
              z * limitMatrixUnit n 0 i := by simp
      _ = limitMatrixUnit n i 0 * star z *
              (limitMatrixUnit n 0 0 * z) * limitMatrixUnit n 0 i := by
                noncomm_ring
      _ = limitMatrixUnit n i 0 * (star z * z) *
              limitMatrixUnit n 0 i := by rw [hz.2.2.1]; noncomm_ring
      _ = limitMatrixUnit n i 0 * limitMatrixUnit n 0 0 *
              limitMatrixUnit n 0 i := by rw [hz.1]
      _ = limitMatrixUnit n i i := by simp
  · rw [if_neg hij]
    calc
      (limitMatrixUnit n i 0 * star z * limitMatrixUnit n 0 i) *
          (limitMatrixUnit n j 0 * z * limitMatrixUnit n 0 j) =
          limitMatrixUnit n i 0 * star z *
            (limitMatrixUnit n 0 i * limitMatrixUnit n j 0) *
              z * limitMatrixUnit n 0 j := by noncomm_ring
      _ = 0 := by rw [limitMatrixUnit_mul]; simp [hij]
set_option maxHeartbeats 800000 in
theorem cornerLift_mem_unitary (n : ℕ) (z : Limit)
    (hz : IsRootCornerUnitary n z) : cornerLift n z ∈ unitary Limit := by
  classical
  rw [Unitary.mem_iff, star_cornerLift]
  constructor
  · simp only [cornerLift, Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ j, ∑ i,
          (limitMatrixUnit n i 0 * star z * limitMatrixUnit n 0 i) *
            (limitMatrixUnit n j 0 * z * limitMatrixUnit n 0 j) =
          ∑ j, ∑ i, if i = j then limitMatrixUnit n i i else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact cornerLift_star_mul_term n z hz j i
      _ = 1 := by simp [sum_limitMatrixUnit_diag]
  · simp only [cornerLift, Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ j, ∑ i,
          (limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 i) *
            (limitMatrixUnit n j 0 * star z * limitMatrixUnit n 0 j) =
          ∑ j, ∑ i, if i = j then limitMatrixUnit n i i else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact cornerLift_mul_term n z hz j i
      _ = 1 := by simp [sum_limitMatrixUnit_diag]
private theorem cornerLift_mul_matrixUnit (n : ℕ) (z : Limit)
    (p q : Fin (2 ^ n)) :
    cornerLift n z * limitMatrixUnit n p q =
      limitMatrixUnit n p 0 * z * limitMatrixUnit n 0 q := by
  classical
  simp only [cornerLift, Finset.sum_mul]
  rw [Finset.sum_eq_single p]
  · calc
      (limitMatrixUnit n p 0 * z * limitMatrixUnit n 0 p) *
          limitMatrixUnit n p q =
          limitMatrixUnit n p 0 * z *
            (limitMatrixUnit n 0 p * limitMatrixUnit n p q) := by
              noncomm_ring
      _ = _ := by simp
  · intro i _ hip
    calc
      (limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 i) *
          limitMatrixUnit n p q =
          limitMatrixUnit n i 0 * z *
            (limitMatrixUnit n 0 i * limitMatrixUnit n p q) := by
              noncomm_ring
      _ = 0 := by rw [limitMatrixUnit_mul]; simp [hip]
  · simp
private theorem matrixUnit_mul_cornerLift (n : ℕ) (z : Limit)
    (p q : Fin (2 ^ n)) :
    limitMatrixUnit n p q * cornerLift n z =
      limitMatrixUnit n p 0 * z * limitMatrixUnit n 0 q := by
  classical
  simp only [cornerLift, Finset.mul_sum]
  rw [Finset.sum_eq_single q]
  · calc
      limitMatrixUnit n p q *
          (limitMatrixUnit n q 0 * z * limitMatrixUnit n 0 q) =
          (limitMatrixUnit n p q * limitMatrixUnit n q 0) * z *
            limitMatrixUnit n 0 q := by noncomm_ring
      _ = _ := by simp
  · intro i _ hiq
    calc
      limitMatrixUnit n p q *
          (limitMatrixUnit n i 0 * z * limitMatrixUnit n 0 i) =
          (limitMatrixUnit n p q * limitMatrixUnit n i 0) * z *
            limitMatrixUnit n 0 i := by noncomm_ring
      _ = 0 := by rw [limitMatrixUnit_mul]; simp [Ne.symm hiq]
  · simp
theorem cornerLift_commute_matrixUnit (n : ℕ) (z : Limit)
    (p q : Fin (2 ^ n)) :
    Commute (cornerLift n z) (limitMatrixUnit n p q) := by
  rw [Commute, SemiconjBy,
    cornerLift_mul_matrixUnit n z p q,
    matrixUnit_mul_cornerLift n z p q]
theorem ofStage_commute_cornerLift (n : ℕ) (c : Stage n) (z : Limit) :
    Commute (ofStage n c) (cornerLift n z) := by
  rw [cornerLift_eq_rowAverageLinear]
  exact ofStage_commute_rowAverage n c z
noncomputable def cornerExponential (n : ℕ) (h : selfAdjoint Limit) : Limit :=
  limitMatrixUnit n 0 0 * (selfAdjoint.expUnitary h : Limit)
theorem isRootCornerUnitary_cornerExponential (n : ℕ)
    (h : selfAdjoint Limit)
    (heh : limitMatrixUnit n 0 0 * (h : Limit) = h)
    (hhe : (h : Limit) * limitMatrixUnit n 0 0 = h) :
    IsRootCornerUnitary n (cornerExponential n h) := by
  let e : Limit := limitMatrixUnit n 0 0
  let u : Limit := selfAdjoint.expUnitary h
  have heidem : e * e = e := by simp [e]
  have hestar : star e = e := by simp [e]
  have heu : Commute e u := by
    have hehcomm : Commute e (h : Limit) := by
      rw [Commute, SemiconjBy]
      exact heh.trans hhe.symm
    dsimp [u]
    exact (hehcomm.smul_right Complex.I).exp_right
  have hu : u ∈ unitary Limit := (selfAdjoint.expUnitary h).property
  change star (e * u) * (e * u) = e ∧
    (e * u) * star (e * u) = e ∧ e * (e * u) = e * u ∧
      (e * u) * e = e * u
  constructor
  · calc
      star (e * u) * (e * u) = star u * e * (e * u) := by rw [star_mul, hestar]
      _ = star u * ((e * e) * u) := by noncomm_ring
      _ = star u * (e * u) := by rw [heidem]
      _ = star u * (u * e) := by rw [heu.eq]
      _ = (star u * u) * e := by rw [mul_assoc]
      _ = e := by rw [hu.1, one_mul]
  constructor
  · calc
      (e * u) * star (e * u) = e * u * (star u * e) := by rw [star_mul, hestar]
      _ = e * (u * star u) * e := by noncomm_ring
      _ = e := by rw [hu.2, mul_one, heidem]
  constructor
  · rw [← mul_assoc, heidem]
  · calc
      (e * u) * e = e * (u * e) := by rw [mul_assoc]
      _ = e * (e * u) := by rw [heu.eq]
      _ = e * u := by rw [← mul_assoc, heidem]
noncomputable def liftedCornerExponential (n : ℕ) (h : selfAdjoint Limit)
    (heh : limitMatrixUnit n 0 0 * (h : Limit) = h)
    (hhe : (h : Limit) * limitMatrixUnit n 0 0 = h) : unitary Limit :=
  ⟨cornerLift n (cornerExponential n h),
    cornerLift_mem_unitary n (cornerExponential n h)
      (isRootCornerUnitary_cornerExponential n h heh hhe)⟩
noncomputable def liftedCornerExponentialPath (n : ℕ) (h : selfAdjoint Limit)
    (heh : limitMatrixUnit n 0 0 * (h : Limit) = h)
    (hhe : (h : Limit) * limitMatrixUnit n 0 0 = h) :
    Path 1 (liftedCornerExponential n h heh hhe) where
  toFun t := liftedCornerExponential n ((t : ℝ) • h)
    (by
      change limitMatrixUnit n 0 0 * ((t : ℝ) • (h : Limit)) =
        (t : ℝ) • (h : Limit)
      rw [mul_smul_comm, heh])
    (by
      change ((t : ℝ) • (h : Limit)) * limitMatrixUnit n 0 0 =
        (t : ℝ) • (h : Limit)
      rw [smul_mul_assoc, hhe])
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
      rowAverage n (limitMatrixUnit n 0 0 *
        (selfAdjoint.expUnitary ((t : ℝ) • h) : Limit)))
    have hsmul : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) • h) := by
      apply continuous_induced_rng.mpr
      change Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        ((t : ℝ) : ℂ) • (h : Limit))
      fun_prop
    have hexp : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        (selfAdjoint.expUnitary ((t : ℝ) • h) : Limit)) :=
      continuous_subtype_val.comp
        (selfAdjoint.continuous_expUnitary.comp hsmul)
    exact (rowAverage n).continuous.comp (continuous_const.mul hexp)
  source' := by
    apply Subtype.ext
    simp [liftedCornerExponential, cornerExponential, cornerLift,
      sum_limitMatrixUnit_diag]
  target' := by
    apply Subtype.ext
    have hone : ((1 : ℝ) • h : selfAdjoint Limit) = h := by
      apply Subtype.ext
      change ((1 : ℝ) : ℂ) • (h : Limit) = (h : Limit)
      simp
    change cornerLift n (cornerExponential n ((1 : ℝ) • h)) =
      cornerLift n (cornerExponential n h)
    rw [hone]
theorem representation_cornerLift_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : Representation Limit H) (n : ℕ) (z : Limit) (ξ : H) :
    ρ (cornerLift n z) ξ =
      ∑ i : Fin (2 ^ n),
        ρ (limitMatrixUnit n i 0)
          (ρ z (ρ (limitMatrixUnit n 0 i) ξ)) := by
  simp [cornerLift, map_sum, map_mul]
theorem liftedCornerExponential_commute_stage (n : ℕ) (h : selfAdjoint Limit)
    (heh : limitMatrixUnit n 0 0 * (h : Limit) = h)
    (hhe : (h : Limit) * limitMatrixUnit n 0 0 = h) (c : Stage n) :
    Commute (ofStage n c) (liftedCornerExponential n h heh hhe : Limit) :=
  ofStage_commute_cornerLift n c (cornerExponential n h)
theorem liftedCornerExponentialPath_commute_stage (n : ℕ)
    (h : selfAdjoint Limit)
    (heh : limitMatrixUnit n 0 0 * (h : Limit) = h)
    (hhe : (h : Limit) * limitMatrixUnit n 0 0 = h)
    (t : Set.Icc (0 : ℝ) 1) (c : Stage n) :
    Commute (ofStage n c) (liftedCornerExponentialPath n h heh hhe t : Limit) := by
  exact liftedCornerExponential_commute_stage n ((t : ℝ) • h)
    (by
      change limitMatrixUnit n 0 0 * ((t : ℝ) • (h : Limit)) =
        (t : ℝ) • (h : Limit)
      rw [mul_smul_comm, heh])
    (by
      change ((t : ℝ) • (h : Limit)) * limitMatrixUnit n 0 0 =
        (t : ℝ) • (h : Limit)
      rw [smul_mul_assoc, hhe]) c
noncomputable def liftedCornerExponentialPairPath (n : ℕ)
    (h₁ h₂ : selfAdjoint Limit)
    (heh₁ : limitMatrixUnit n 0 0 * (h₁ : Limit) = h₁)
    (hh₁e : (h₁ : Limit) * limitMatrixUnit n 0 0 = h₁)
    (heh₂ : limitMatrixUnit n 0 0 * (h₂ : Limit) = h₂)
    (hh₂e : (h₂ : Limit) * limitMatrixUnit n 0 0 = h₂) :
    Path 1
      (liftedCornerExponential n h₂ heh₂ hh₂e *
        liftedCornerExponential n h₁ heh₁ hh₁e) where
  toFun t := liftedCornerExponentialPath n h₂ heh₂ hh₂e t *
    liftedCornerExponentialPath n h₁ heh₁ hh₁e t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    exact congrArg₂ (· * ·)
      (liftedCornerExponentialPath n h₂ heh₂ hh₂e).target
      (liftedCornerExponentialPath n h₁ heh₁ hh₁e).target
theorem liftedCornerExponentialPairPath_commute_stage (n : ℕ)
    (h₁ h₂ : selfAdjoint Limit)
    (heh₁ : limitMatrixUnit n 0 0 * (h₁ : Limit) = h₁)
    (hh₁e : (h₁ : Limit) * limitMatrixUnit n 0 0 = h₁)
    (heh₂ : limitMatrixUnit n 0 0 * (h₂ : Limit) = h₂)
    (hh₂e : (h₂ : Limit) * limitMatrixUnit n 0 0 = h₂)
    (t : Set.Icc (0 : ℝ) 1) (c : Stage n) :
    Commute (ofStage n c)
      (liftedCornerExponentialPairPath n h₁ h₂ heh₁ hh₁e heh₂ hh₂e t : Limit) :=
  (liftedCornerExponentialPath_commute_stage n h₂ heh₂ hh₂e t c).mul_right
    (liftedCornerExponentialPath_commute_stage n h₁ heh₁ hh₁e t c)
theorem exists_rootCornerSupported_selfAdjoint_norm_le_one_apply_sub_norm_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (ρ : Representation Limit H) (hρ : StarAlgHom.IsIrreducible ρ)
    (n : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (ξ : I → H) (hξ : ∀ i, ρ (limitMatrixUnit n 0 0) (ξ i) = ξ i)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hTnorm : ‖T‖ ≤ 1)
    (hTrange : ρ (limitMatrixUnit n 0 0) * T = T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : selfAdjoint Limit, ‖(h : Limit)‖ ≤ 1 ∧
      limitMatrixUnit n 0 0 * (h : Limit) = h ∧
      (h : Limit) * limitMatrixUnit n 0 0 = h ∧
      ‖atomicRepresentation (fun _ : I => ρ) (h : Limit) (finiteHilbertSum ξ) -
        diagonal (fun _ : I => T) ‖T‖ (norm_nonneg T) (fun _ => le_rfl)
          (finiteHilbertSum ξ)‖ < ε := by
  obtain ⟨a, ha, hanorm, haleft, haright, happ⟩ :=
    ρ.exists_cornerSupported_selfAdjoint_norm_le_one_atomic_apply_sub_norm_lt
      hρ (isStarProjection_limitMatrixUnit_zero_zero n) ξ hξ T hT hTnorm
        hTrange hε
  exact ⟨⟨a, ha⟩, hanorm, haleft, haright, happ⟩
theorem exists_rootCornerSupported_selfAdjoint_norm_le_two_mul_and_eq_on
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n : ℕ) (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → rho (limitMatrixUnit n 0 0) x = x)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTrange : rho (limitMatrixUnit n 0 0) * T = T) :
    ∃ h : selfAdjoint Limit, ‖(h : Limit)‖ ≤ 2 * ‖T‖ ∧
      limitMatrixUnit n 0 0 * (h : Limit) = h ∧
      (h : Limit) * limitMatrixUnit n 0 0 = h ∧
      ∀ x : H, x ∈ E → rho (h : Limit) x = T x := by
  obtain ⟨a, ha, hanorm, haleft, haright, hexact⟩ :=
    rho.exists_cornerSupported_selfAdjoint_norm_le_two_mul_and_eq_on
      hrho (isStarProjection_limitMatrixUnit_zero_zero n) E hE T hT hTrange
  exact ⟨⟨a, ha⟩, hanorm, haleft, haright, hexact⟩
theorem exists_rootCornerSupported_exponential_eq_on
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n : ℕ) (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    [FiniteDimensional ℂ E]
    (hE : ∀ x : H, x ∈ E → rho (limitMatrixUnit n 0 0) x = x)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (hTrange : rho (limitMatrixUnit n 0 0) * T = T)
    (hTmap : Set.MapsTo T E E) :
    ∃ h : selfAdjoint Limit, ‖(h : Limit)‖ ≤ 2 * ‖T‖ ∧
      limitMatrixUnit n 0 0 * (h : Limit) = h ∧
      (h : Limit) * limitMatrixUnit n 0 0 = h ∧
      ∀ x : H, x ∈ E →
        rho (cornerExponential n h) x =
          NormedSpace.exp (Complex.I • T) x := by
  obtain ⟨h, hnorm, heh, hhe, hexact⟩ :=
    exists_rootCornerSupported_selfAdjoint_norm_le_two_mul_and_eq_on
      rho hrho n E hE T hT hTrange
  refine ⟨h, hnorm, heh, hhe, fun x hx => ?_⟩
  have hehcomm : Commute (limitMatrixUnit n 0 0) (h : Limit) := by
    rw [Commute, SemiconjBy]
    exact heh.trans hhe.symm
  have heexp : Commute (limitMatrixUnit n 0 0)
      (selfAdjoint.expUnitary h : Limit) := by
    simpa only [selfAdjoint.expUnitary_coe] using
      (hehcomm.smul_right Complex.I).exp_right
  calc
    rho (cornerExponential n h) x =
        rho (limitMatrixUnit n 0 0)
          (rho (selfAdjoint.expUnitary h : Limit) x) := by
      simp [cornerExponential, map_mul]
    _ = rho (selfAdjoint.expUnitary h : Limit)
          (rho (limitMatrixUnit n 0 0) x) := by
      exact congrArg (fun S : H →L[ℂ] H => S x) (heexp.map rho).eq
    _ = rho (selfAdjoint.expUnitary h : Limit) x := by rw [hE x hx]
    _ = NormedSpace.exp (Complex.I • T) x :=
      rho.expUnitary_apply_eq_of_eqOn_of_mapsTo h T E hexact hTmap hx
end MX.C.CAR_H1
end
section
open scoped InnerProductSpace
namespace MX.I
theorem nonempty_linearIsometry_of_finiteDimensional_of_not_finiteDimensional
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (hF : ¬ FiniteDimensional ℂ F) : Nonempty (E →ₗᵢ[ℂ] F) := by
  classical
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ F
  have hs : s.Infinite := by
    intro hsfin
    letI : Fintype s := hsfin.fintype
    haveI : FiniteDimensional ℂ F :=
      b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
    exact hF inferInstance
  letI : Infinite s := hs.to_subtype
  let e : Fin (Module.finrank ℂ E) ↪ s :=
    Fin.valEmbedding.trans (Infinite.natEmbedding s)
  let u : Fin (Module.finrank ℂ E) → F := fun i => b (e i)
  have hu : Orthonormal ℂ u := b.orthonormal.comp e e.injective
  let v : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
    stdOrthonormalBasis ℂ E
  let f : E →ₗ[ℂ] F := v.toBasis.constr ℂ u
  have hf : f ∘ v.toBasis = u := by
    funext i
    simp [f]
  exact ⟨f.isometryOfOrthonormal v.orthonormal (hf ▸ hu)⟩
end MX.I
end
section
open Filter
namespace MX.I
variable {𝕜 H : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
theorem topologicalClosure_iSup_orthogonal_eq_orthogonal_iInf
    (U : ℕ → ClosedSubmodule 𝕜 H) :
    (⨆ n, (U n).toSubmoduleᗮ).topologicalClosure =
      ((⨅ n, U n).toSubmodule)ᗮ := by
  let L : Submodule 𝕜 H := (⨆ n, (U n).toSubmoduleᗮ).topologicalClosure
  let K : Submodule 𝕜 H := (⨅ n, U n).toSubmodule
  have hclosed (n : ℕ) : (U n).toSubmodule.topologicalClosure = (U n).toSubmodule := by
    ext y
    change y ∈ closure (U n : Set H) ↔ y ∈ (U n : Set H)
    rw [closure_eq_iff_isClosed.mpr (U n).isClosed]
  have hKclosed : K.topologicalClosure = K := by
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe]
    exact closure_eq_iff_isClosed.mpr (⨅ n, U n).isClosed
  apply (Submodule.orthogonalComplement_eq_orthogonalComplement).mp
  calc
    Lᗮ = (⨆ n, (U n).toSubmoduleᗮ)ᗮ := by
      exact Submodule.orthogonal_closure _
    _ = ⨅ n, ((U n).toSubmoduleᗮ)ᗮ :=
      (Submodule.iInf_orthogonal (fun n ↦ (U n).toSubmoduleᗮ)).symm
    _ = ⨅ n, (U n).toSubmodule := by
      congr 1
      funext n
      rw [Submodule.orthogonal_orthogonal_eq_closure, hclosed n]
    _ = K := by
      exact (ClosedSubmodule.toSubmodule_iInf U).symm
    _ = (Kᗮ)ᗮ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure, hKclosed]
theorem tendsto_starProjection_iInf (U : ℕ → ClosedSubmodule 𝕜 H)
    (hU : Antitone U) (x : H) :
    Tendsto (fun n ↦ (U n).toSubmodule.starProjection x) atTop
      (nhds ((⨅ n, U n).toSubmodule.starProjection x)) := by
  let V : ℕ → Submodule 𝕜 H := fun n ↦ (U n).toSubmoduleᗮ
  let L : Submodule 𝕜 H := (⨆ i, V i).topologicalClosure
  let K : Submodule 𝕜 H := (⨅ n, U n).toSubmodule
  have hV : Monotone V := fun _ _ hnm ↦ Submodule.orthogonal_le (hU hnm)
  have hlim := Submodule.starProjection_tendsto_closure_iSup V hV x
  have hsub :
      Tendsto (fun n ↦ x - (V n).starProjection x) atTop
        (nhds (x - L.starProjection x)) :=
    tendsto_const_nhds.sub hlim
  have hLK : L = Kᗮ := by
    simpa only [L, K, V] using
      topologicalClosure_iSup_orthogonal_eq_orthogonal_iInf U
  have hproj : L.starProjection x = Kᗮ.starProjection x := by
    symm
    apply (Kᗮ).eq_starProjection_of_mem_orthogonal
    · rw [← hLK]
      exact L.starProjection_apply_mem x
    · have hz := L.sub_starProjection_mem_orthogonal x
      have horth : Lᗮ = Kᗮᗮ := congrArg Submodule.orthogonal hLK
      exact horth ▸ hz
  convert hsub using 1
  · funext n
    have hcomp := congrArg (fun T : H →L[𝕜] H ↦ T x)
      (Submodule.starProjection_orthogonal' (U n).toSubmodule)
    change (U n).toSubmoduleᗮ.starProjection x = x - (U n).toSubmodule.starProjection x at hcomp
    simp only [V, hcomp, sub_sub_cancel]
  · apply congrArg nhds
    change K.starProjection x = x - L.starProjection x
    have hcomp := congrArg (fun T : H →L[𝕜] H ↦ T x)
      (Submodule.starProjection_orthogonal' K)
    change Kᗮ.starProjection x = x - K.starProjection x at hcomp
    calc
      K.starProjection x = x - Kᗮ.starProjection x := by rw [hcomp, sub_sub_cancel]
      _ = x - L.starProjection x := by rw [hproj]
def closedRange (Q : H →L[𝕜] H) (hQ : IsStarProjection Q) :
    ClosedSubmodule 𝕜 H where
  toSubmodule := Q.range
  isClosed' := ContinuousLinearMap.IsIdempotentElem.isClosed_range hQ.isIdempotentElem
@[simp]
theorem mem_closedRange_iff (Q : H →L[𝕜] H) (hQ : IsStarProjection Q) (x : H) :
    x ∈ closedRange Q hQ ↔ Q x = x := by
  exact LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hQ.isIdempotentElem)
theorem tendsto_projection_of_antitone_ranges
    (Q : ℕ → H →L[𝕜] H) (hQ : ∀ n, IsStarProjection (Q n))
    (hanti : Antitone fun n ↦ (closedRange (Q n) (hQ n))) (x : H) :
    Tendsto (fun n ↦ Q n x) atTop
      (nhds ((⨅ n, closedRange (Q n) (hQ n)).toSubmodule.starProjection x)) := by
  have hlim := tendsto_starProjection_iInf
    (fun n ↦ closedRange (Q n) (hQ n)) hanti x
  convert hlim using 1
  funext n
  obtain ⟨_, heq⟩ :=
    isStarProjection_iff_eq_starProjection_range.mp (hQ n)
  exact congrArg (fun T : H →L[𝕜] H ↦ T x) heq
@[simp]
theorem mem_iInf_closedRange_iff
    (Q : ℕ → H →L[𝕜] H) (hQ : ∀ n, IsStarProjection (Q n)) (x : H) :
    x ∈ ⨅ n, closedRange (Q n) (hQ n) ↔ ∀ n, Q n x = x := by
  simp only [ClosedSubmodule.mem_iInf, mem_closedRange_iff]
end MX.I
end
section
open MX.A
open MX.I
namespace MX.C.CAR_H1
noncomputable def reconstructedStageVector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation Limit H) (n : ℕ)
    (w : Fin (2 ^ n) → H) : H :=
  ∑ i, ρ (limitMatrixUnit n i 0) (w i)
theorem representation_matrixUnit_reconstructedStageVector
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation Limit H) (n : ℕ)
    (w : Fin (2 ^ n) → H)
    (p q : Fin (2 ^ n)) :
    ρ (limitMatrixUnit n p q) (reconstructedStageVector ρ n w) =
      ρ (limitMatrixUnit n p 0) (w q) := by
  classical
  simp only [reconstructedStageVector, map_sum]
  rw [Finset.sum_eq_single q]
  · rw [← ContinuousLinearMap.mul_apply, ← map_mul]
    simp
  · intro i _ hiq
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, limitMatrixUnit_mul]
    simp [Ne.symm hiq]
  · simp
private theorem inner_matrixUnit_columns
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation Limit H) (n : ℕ)
    (w : Fin (2 ^ n) → H)
    (hw : ∀ i, ρ (limitMatrixUnit n 0 0) (w i) = w i)
    (i p q : Fin (2 ^ n)) :
    inner ℂ (ρ (limitMatrixUnit n i 0) (w i))
        (ρ (limitMatrixUnit n p 0) (w q)) =
      if i = p then inner ℂ (w i) (w q) else 0 := by
  classical
  have hadj : ContinuousLinearMap.adjoint (ρ (limitMatrixUnit n i 0)) =
      ρ (limitMatrixUnit n 0 i) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      star_limitMatrixUnit]
  calc
    inner ℂ (ρ (limitMatrixUnit n i 0) (w i))
        (ρ (limitMatrixUnit n p 0) (w q)) =
      inner ℂ (w i)
        (ContinuousLinearMap.adjoint (ρ (limitMatrixUnit n i 0))
          (ρ (limitMatrixUnit n p 0) (w q))) :=
        (ContinuousLinearMap.adjoint_inner_right
          (ρ (limitMatrixUnit n i 0)) (w i)
            (ρ (limitMatrixUnit n p 0) (w q))).symm
    _ = inner ℂ (w i)
        (ρ (limitMatrixUnit n 0 i * limitMatrixUnit n p 0) (w q)) := by
          rw [hadj, map_mul]
          rfl
    _ = if i = p then inner ℂ (w i) (w q) else 0 := by
      by_cases hip : i = p
      · subst p
        simp [hw]
      · rw [limitMatrixUnit_mul]
        simp [hip]
theorem vectorFunctional_reconstructedStageVector_matrixUnit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation Limit H) (n : ℕ)
    (w : Fin (2 ^ n) → H)
    (hw : ∀ i, ρ (limitMatrixUnit n 0 0) (w i) = w i)
    (p q : Fin (2 ^ n)) :
    Representation.vectorFunctional ρ (reconstructedStageVector ρ n w)
        (limitMatrixUnit n p q) = inner ℂ (w p) (w q) := by
  classical
  rw [Representation.vectorFunctional_apply,
    representation_matrixUnit_reconstructedStageVector]
  simp only [reconstructedStageVector, sum_inner]
  rw [Finset.sum_eq_single p]
  · rw [inner_matrixUnit_columns ρ n w hw p p q]
    simp
  · intro i _ hip
    rw [inner_matrixUnit_columns ρ n w hw i p q]
    simp [hip]
  · simp
private theorem vectorFunctional_matrixUnit_eq_cornerGram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (σ : Representation Limit H) (n : ℕ)
    (η : H) (p q : Fin (2 ^ n)) :
    Representation.vectorFunctional σ η (limitMatrixUnit n p q) =
      inner ℂ (σ (limitMatrixUnit n 0 p) η)
        (σ (limitMatrixUnit n 0 q) η) := by
  simpa using Representation.vectorFunctional_star_mul σ η
    (limitMatrixUnit n 0 p) (limitMatrixUnit n 0 q)
theorem continuousLinearMap_eq_on_ofStage_of_eq_matrixUnit
    (φ ψ : Limit →L[ℂ] ℂ) (n : ℕ)
    (h : ∀ i j : Fin (2 ^ n),
      φ (limitMatrixUnit n i j) = ψ (limitMatrixUnit n i j))
    (c : Stage n) : φ (ofStage n c) = ψ (ofStage n c) := by
  rw [ofStage_eq_sum_smul_limitMatrixUnit]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h i j]
theorem reconstructedStageVector_vectorFunctional_eq_on_stage
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : Representation Limit H) (σ : Representation Limit K)
    (n : ℕ) (η : K) (w : Fin (2 ^ n) → H)
    (hw : ∀ i, ρ (limitMatrixUnit n 0 0) (w i) = w i)
    (hgram : ∀ i j,
      inner ℂ (w i) (w j) =
        inner ℂ (σ (limitMatrixUnit n 0 i) η)
          (σ (limitMatrixUnit n 0 j) η))
    (c : Stage n) :
    Representation.vectorFunctional ρ (reconstructedStageVector ρ n w)
        (ofStage n c) = Representation.vectorFunctional σ η (ofStage n c) := by
  apply continuousLinearMap_eq_on_ofStage_of_eq_matrixUnit _ _ n _ c
  intro i j
  rw [vectorFunctional_reconstructedStageVector_matrixUnit ρ n w hw i j,
    hgram i j]
  exact (vectorFunctional_matrixUnit_eq_cornerGram σ n η i j).symm
theorem norm_reconstructedStageVector_eq_one
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : Representation Limit H) (σ : Representation Limit K)
    (n : ℕ) (η : K) (hη : ‖η‖ = 1)
    (w : Fin (2 ^ n) → H)
    (hw : ∀ i, ρ (limitMatrixUnit n 0 0) (w i) = w i)
    (hgram : ∀ i j,
      inner ℂ (w i) (w j) =
        inner ℂ (σ (limitMatrixUnit n 0 i) η)
          (σ (limitMatrixUnit n 0 j) η)) :
    ‖reconstructedStageVector ρ n w‖ = 1 := by
  have hstate := reconstructedStageVector_vectorFunctional_eq_on_stage
    ρ σ n η w hw hgram (1 : Stage n)
  have hofone : ofStage n (1 : Stage n) = 1 := map_one (ofStage n)
  rw [hofone] at hstate
  have hinner :
      inner ℂ (reconstructedStageVector ρ n w)
          (reconstructedStageVector ρ n w) = inner ℂ η η := by
    simpa [Representation.vectorFunctional_apply] using hstate
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hre : ‖reconstructedStageVector ρ n w‖ ^ 2 = ‖η‖ ^ 2 := by
    exact_mod_cast hinner
  rw [hη, one_pow] at hre
  nlinarith [norm_nonneg (reconstructedStageVector ρ n w)]
theorem not_finiteDimensional_range_rootCorner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : Representation Limit H)
    (hρ : ρ.IsIrreducible) (n : ℕ) :
    ¬ FiniteDimensional ℂ
      (LinearMap.range (ρ (limitMatrixUnit n 0 0)).toLinearMap) := by
  intro hfinite
  let P : H →L[ℂ] H := ρ (limitMatrixUnit n 0 0)
  let R : Submodule ℂ H := LinearMap.range P.toLinearMap
  let Q : H →L[ℂ] R := P.codRestrict R (fun x => ⟨x, rfl⟩)
  letI : FiniteDimensional ℂ R := hfinite
  letI : LocallyCompactSpace R :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℂ R
  have hQ : IsCompactOperator Q :=
    isCompactOperator_of_locallyCompactSpace_dom Q
  have hcompact : IsCompactOperator P := by
    have hc := hQ.clm_comp R.subtypeL
    have heq : (R.subtypeL : R → H) ∘ Q = (P : H → H) := by
      funext x
      rfl
    rw [heq] at hc
    exact hc
  have hezero : limitMatrixUnit n 0 0 = 0 :=
    eq_zero_of_isCompactOperator_image ρ hρ hcompact
  have hstage : matrixUnit n 0 0 = 0 := by
    apply ofStage_injective n
    change ofStage n (matrixUnit n 0 0) = 0 at hezero
    rw [map_zero]
    exact hezero
  have hentry := congrFun (congrFun hstage (0 : Fin (2 ^ n)))
    (0 : Fin (2 ^ n))
  simp at hentry
theorem exists_rootCornerFamily_with_gram
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ρ : Representation Limit H) (hρ : ρ.IsIrreducible)
    (n : ℕ) {I : Type*} [Fintype I] (v : I → K) :
    ∃ w : I → H,
      (∀ i, ρ (limitMatrixUnit n 0 0) (w i) = w i) ∧
      ∀ i j, inner ℂ (w i) (w j) = inner ℂ (v i) (v j) := by
  classical
  let P : H →L[ℂ] H := ρ (limitMatrixUnit n 0 0)
  have hP : IsStarProjection P :=
    (isStarProjection_limitMatrixUnit_zero_zero n).map ρ
  let R : Submodule ℂ H := LinearMap.range P.toLinearMap
  letI : CompleteSpace R := IsComplete.completeSpace_coe
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.isIdempotentElem).isComplete
  let S : Submodule ℂ K := Submodule.span ℂ (Set.range v)
  letI : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hR : ¬ FiniteDimensional ℂ R := by
    simpa [P, R] using
      not_finiteDimensional_range_rootCorner ρ hρ n
  obtain ⟨L⟩ :=
    nonempty_linearIsometry_of_finiteDimensional_of_not_finiteDimensional
      (E := S) (F := R) hR
  let vS : I → S := fun i =>
    ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let w : I → H := fun i => (L (vS i) : R)
  refine ⟨w, ?_, ?_⟩
  · intro i
    have hmem : w i ∈ LinearMap.range P.toLinearMap := (L (vS i)).property
    exact (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap
        hP.isIdempotentElem)).mp hmem
  · intro i j
    change inner ℂ (L (vS i)) (L (vS j)) = inner ℂ (vS i) (vS j)
    exact L.inner_map_map (vS i) (vS j)
theorem exists_unitVector_vectorFunctional_eq_on_stage
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : Representation Limit H) (hρ : ρ.IsIrreducible)
    (σ : Representation Limit K) (n : ℕ) (η : K) (hη : ‖η‖ = 1) :
    ∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ c : Stage n,
      Representation.vectorFunctional ρ ξ (ofStage n c) =
        Representation.vectorFunctional σ η (ofStage n c) := by
  let v : Fin (2 ^ n) → K := fun i => σ (limitMatrixUnit n 0 i) η
  obtain ⟨w, hw, hgram⟩ :=
    exists_rootCornerFamily_with_gram ρ hρ n v
  refine ⟨reconstructedStageVector ρ n w,
    norm_reconstructedStageVector_eq_one ρ σ n η hη w hw ?_, ?_⟩
  · intro i j
    exact hgram i j
  · intro c
    exact reconstructedStageVector_vectorFunctional_eq_on_stage
      ρ σ n η w hw hgram c
end MX.C.CAR_H1
end
section
open scoped ComplexConjugate
open Complex ContinuousLinearMap InnerProductSpace
namespace MX.I
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def planeUnitaryOperator (x w : H) (a : ℂ) (s : ℝ) :
    H →L[ℂ] H :=
  1 + (a - 1) • rankOne ℂ x x + (s : ℂ) • rankOne ℂ w x -
    (s : ℂ) • rankOne ℂ x w + (conj a - 1) • rankOne ℂ w w
omit [CompleteSpace H] in
private theorem planeUnitaryOperator_apply (x w z : H) (a : ℂ) (s : ℝ) :
    planeUnitaryOperator x w a s z =
      z + ((a - 1) * inner ℂ x z) • x + ((s : ℂ) * inner ℂ x z) • w -
        ((s : ℂ) * inner ℂ w z) • x + ((conj a - 1) * inner ℂ w z) • w := by
  simp [planeUnitaryOperator, mul_smul]
private theorem planeUnitaryOperator_adjoint (x w : H) (a : ℂ) (s : ℝ) :
    star (planeUnitaryOperator x w a s) =
      planeUnitaryOperator x w (conj a) (-s) := by
  simp [planeUnitaryOperator, star_eq_adjoint]
  module
private theorem planeUnitaryOperator_mul_adjoint (x w : H) (a : ℂ) (s : ℝ)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0)
    (ha : conj a * a + (s : ℂ) * s = 1) :
    planeUnitaryOperator x w (conj a) (-s) * planeUnitaryOperator x w a s = 1 := by
  ext z
  change (planeUnitaryOperator x w (conj a) (-s) *
    planeUnitaryOperator x w a s) z = z
  rw [ContinuousLinearMap.mul_apply]
  rw [planeUnitaryOperator_apply, planeUnitaryOperator_apply]
  have hwx : inner ℂ w x = 0 := by simpa [inner_conj_symm] using congr_arg conj hxw
  simp only [inner_add_right, inner_sub_right, inner_smul_right, hxx, hww, hxw, hwx,
    mul_one, mul_zero, add_zero, sub_zero, zero_mul, one_smul, one_apply,
    map_neg, ofReal_neg, conj_ofReal, conj_conj]
  have ha' : a * conj a + (s : ℂ) * s = 1 := by simpa [mul_comm] using ha
  match_scalars
  · ring
  · linear_combination (inner ℂ x z) * ha'
  · linear_combination (inner ℂ w z) * ha'
private theorem planeUnitaryOperator_adjoint_mul (x w : H) (a : ℂ) (s : ℝ)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0)
    (ha : conj a * a + (s : ℂ) * s = 1) :
    planeUnitaryOperator x w a s * planeUnitaryOperator x w (conj a) (-s) = 1 := by
  have hunit : conj (conj a) * conj a + ((-s : ℝ) : ℂ) * (-s : ℝ) = 1 := by
    simpa [mul_comm] using ha
  simpa only [conj_conj, neg_neg] using
    planeUnitaryOperator_mul_adjoint x w (conj a) (-s) hxx hww hxw hunit
private noncomputable def planeUnitary (x w : H) (a : ℂ) (s : ℝ)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0)
    (ha : conj a * a + (s : ℂ) * s = 1) :
    unitary (H →L[ℂ] H) :=
  ⟨planeUnitaryOperator x w a s, by
    rw [Unitary.mem_iff, planeUnitaryOperator_adjoint]
    exact ⟨planeUnitaryOperator_mul_adjoint x w a s hxx hww hxw ha,
      planeUnitaryOperator_adjoint_mul x w a s hxx hww hxw ha⟩⟩
private theorem planeUnitary_apply_left (x w : H) (a : ℂ) (s : ℝ)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0)
    (ha : conj a * a + (s : ℂ) * s = 1) :
    (planeUnitary x w a s hxx hww hxw ha : H →L[ℂ] H) x =
      a • x + (s : ℂ) • w := by
  rw [show (planeUnitary x w a s hxx hww hxw ha : H →L[ℂ] H) =
    planeUnitaryOperator x w a s by rfl, planeUnitaryOperator_apply]
  have hwx : inner ℂ w x = 0 := by simpa [inner_conj_symm] using congr_arg conj hxw
  simp only [hxx, hwx, mul_one, mul_zero, smul_zero, sub_zero, zero_smul]
  module
private theorem star_planeUnitaryOperator_sub_one_mul (x w : H) (a : ℂ) (s : ℝ)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0)
    (ha : conj a * a + (s : ℂ) * s = 1) :
    star (planeUnitaryOperator x w a s - 1) *
        (planeUnitaryOperator x w a s - 1) =
      (2 - a - conj a) •
        (rankOne ℂ x x + rankOne ℂ w w) := by
  rw [star_sub, star_one, planeUnitaryOperator_adjoint]
  calc
    (planeUnitaryOperator x w (conj a) (-s) - 1) *
        (planeUnitaryOperator x w a s - 1) =
      planeUnitaryOperator x w (conj a) (-s) *
          planeUnitaryOperator x w a s -
        planeUnitaryOperator x w (conj a) (-s) -
        planeUnitaryOperator x w a s + 1 := by noncomm_ring
    _ = 1 - planeUnitaryOperator x w (conj a) (-s) -
        planeUnitaryOperator x w a s + 1 := by
      rw [planeUnitaryOperator_mul_adjoint x w a s hxx hww hxw ha]
    _ = (2 - a - conj a) •
        (rankOne ℂ x x + rankOne ℂ w w) := by
      simp only [planeUnitaryOperator, conj_conj, ofReal_neg]
      module
private theorem isStarProjection_rankOne_pair (x w : H)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0) :
    IsStarProjection (rankOne ℂ x x + rankOne ℂ w w) := by
  have hwx : inner ℂ w x = 0 := by
    simpa [inner_conj_symm] using congrArg conj hxw
  constructor
  · rw [isIdempotentElem_iff]
    ext z
    simp only [mul_apply_eq_comp, add_apply, rankOne_apply, inner_add_right,
      inner_smul_right, hxx, hww, hxw, hwx, mul_one, mul_zero, one_smul,
      zero_smul, add_zero, zero_add]
  · rw [isSelfAdjoint_iff]
    simp [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
private theorem norm_rankOne_pair (x w : H)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0) (hx : ‖x‖ = 1) :
    ‖rankOne ℂ x x + rankOne ℂ w w‖ = 1 := by
  let P : H →L[ℂ] H := rankOne ℂ x x + rankOne ℂ w w
  have hP : IsStarProjection P := isStarProjection_rankOne_pair x w hxx hww hxw
  have hwx : inner ℂ w x = 0 := by
    simpa [inner_conj_symm] using congrArg conj hxw
  have hPx : P x = x := by
    simp only [P, add_apply, rankOne_apply, hxx, hwx, one_smul, zero_smul,
      add_zero]
  apply le_antisymm (hP.norm_le P)
  have hop := P.ratio_le_opNorm x
  simpa [hPx, hx] using hop
private theorem norm_planeUnitary_sub_one_eq (x w : H) (a : ℂ) (s d : ℝ)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0)
    (ha : conj a * a + (s : ℂ) * s = 1)
    (hx : ‖x‖ = 1) (hd : 0 ≤ d)
    (hc : 2 - a - conj a = ((d ^ 2 : ℝ) : ℂ)) :
    ‖(planeUnitary x w a s hxx hww hxw ha : H →L[ℂ] H) - 1‖ = d := by
  let P : H →L[ℂ] H := rankOne ℂ x x + rankOne ℂ w w
  have hPnorm : ‖P‖ = 1 := norm_rankOne_pair x w hxx hww hxw hx
  have hprod :
      star ((planeUnitary x w a s hxx hww hxw ha : H →L[ℂ] H) - 1) *
          ((planeUnitary x w a s hxx hww hxw ha : H →L[ℂ] H) - 1) =
        ((d ^ 2 : ℝ) : ℂ) • P := by
    change star (planeUnitaryOperator x w a s - 1) *
        (planeUnitaryOperator x w a s - 1) = _
    rw [star_planeUnitaryOperator_sub_one_mul x w a s hxx hww hxw ha, hc]
  have hsq :
      ‖(planeUnitary x w a s hxx hww hxw ha : H →L[ℂ] H) - 1‖ ^ 2 = d ^ 2 := by
    rw [pow_two, ← CStarRing.norm_star_mul_self, hprod, norm_smul, hPnorm,
      mul_one]
    simp [Real.norm_of_nonneg (sq_nonneg d)]
  nlinarith [norm_nonneg
    ((planeUnitary x w a s hxx hww hxw ha : H →L[ℂ] H) - 1)]
private theorem norm_planeUnitary_sub_one_le (x w : H) (a : ℂ) (s : ℝ)
    (hxx : inner ℂ x x = 1) (hww : inner ℂ w w = 1)
    (hxw : inner ℂ x w = 0)
    (ha : conj a * a + (s : ℂ) * s = 1)
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) :
    ‖(planeUnitary x w a s hxx hww hxw ha : H →L[ℂ] H) - 1‖ ≤
      2 * ‖a - 1‖ + 2 * ‖s‖ := by
  change ‖planeUnitaryOperator x w a s - 1‖ ≤ _
  rw [show planeUnitaryOperator x w a s - 1 =
      (a - 1) • rankOne ℂ x x + (s : ℂ) • rankOne ℂ w x -
        (s : ℂ) • rankOne ℂ x w + (conj a - 1) • rankOne ℂ w w by
    simp [planeUnitaryOperator]; abel]
  calc
    _ ≤ ‖(a - 1) • rankOne ℂ x x‖ + ‖(s : ℂ) • rankOne ℂ w x‖ +
        ‖(s : ℂ) • rankOne ℂ x w‖ + ‖(conj a - 1) • rankOne ℂ w w‖ := by
      grw [norm_add_le, norm_sub_le, norm_add_le]
    _ = 2 * ‖a - 1‖ + 2 * ‖s‖ := by
      have hconj : ‖conj a - 1‖ = ‖a - 1‖ := by
        rw [show conj a - 1 = conj (a - 1) by simp]
        exact norm_conj (a - 1)
      simp [norm_smul, norm_rankOne, hx, hw, hconj]
      ring
private noncomputable def phaseUnitaryOperator (x : H) (a : ℂ) : H →L[ℂ] H :=
  1 + (a - 1) • rankOne ℂ x x
omit [CompleteSpace H] in
private theorem phaseUnitaryOperator_apply (x z : H) (a : ℂ) :
    phaseUnitaryOperator x a z = z + ((a - 1) * inner ℂ x z) • x := by
  simp [phaseUnitaryOperator, mul_smul]
private theorem phaseUnitaryOperator_adjoint (x : H) (a : ℂ) :
    star (phaseUnitaryOperator x a) = phaseUnitaryOperator x (conj a) := by
  simp [phaseUnitaryOperator, star_eq_adjoint]
private theorem phaseUnitaryOperator_mul (x : H) (a : ℂ)
    (hxx : inner ℂ x x = 1) (ha : conj a * a = 1) :
    phaseUnitaryOperator x (conj a) * phaseUnitaryOperator x a = 1 := by
  ext z
  change (phaseUnitaryOperator x (conj a) * phaseUnitaryOperator x a) z = z
  rw [ContinuousLinearMap.mul_apply]
  rw [phaseUnitaryOperator_apply, phaseUnitaryOperator_apply]
  simp only [inner_add_right, inner_smul_right, hxx, mul_one]
  match_scalars
  · ring
  · linear_combination (inner ℂ x z) * ha
private noncomputable def phaseUnitary (x : H) (a : ℂ)
    (hxx : inner ℂ x x = 1) (ha : conj a * a = 1) : unitary (H →L[ℂ] H) :=
  ⟨phaseUnitaryOperator x a, by
    rw [Unitary.mem_iff, phaseUnitaryOperator_adjoint]
    refine ⟨phaseUnitaryOperator_mul x a hxx ha, ?_⟩
    have hunit : conj (conj a) * conj a = 1 := by simpa [mul_comm] using ha
    simpa only [conj_conj] using phaseUnitaryOperator_mul x (conj a) hxx hunit⟩
private theorem phaseUnitary_apply (x : H) (a : ℂ)
    (hxx : inner ℂ x x = 1) (ha : conj a * a = 1) :
    (phaseUnitary x a hxx ha : H →L[ℂ] H) x = a • x := by
  change phaseUnitaryOperator x a x = _
  rw [phaseUnitaryOperator_apply, hxx, mul_one]
  module
private theorem norm_phaseUnitary_sub_one_le (x : H) (a : ℂ)
    (hxx : inner ℂ x x = 1) (ha : conj a * a = 1) (hx : ‖x‖ = 1) :
    ‖(phaseUnitary x a hxx ha : H →L[ℂ] H) - 1‖ ≤ ‖a - 1‖ := by
  change ‖phaseUnitaryOperator x a - 1‖ ≤ _
  rw [show phaseUnitaryOperator x a - 1 = (a - 1) • rankOne ℂ x x by
    simp [phaseUnitaryOperator]]
  simp [norm_smul, norm_rankOne, hx]
private theorem norm_phaseUnitary_sub_one_eq (x : H) (a : ℂ)
    (hxx : inner ℂ x x = 1) (ha : conj a * a = 1) (hx : ‖x‖ = 1) :
    ‖(phaseUnitary x a hxx ha : H →L[ℂ] H) - 1‖ = ‖a - 1‖ := by
  change ‖phaseUnitaryOperator x a - 1‖ = _
  rw [show phaseUnitaryOperator x a - 1 = (a - 1) • rankOne ℂ x x by
    simp [phaseUnitaryOperator]]
  simp [norm_smul, norm_rankOne, hx]
theorem exists_unitary_apply_eq_and_norm_sub_one_eq (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ u : unitary (H →L[ℂ] H),
      (u : H →L[ℂ] H) x = y ∧ ‖(u : H →L[ℂ] H) - 1‖ = ‖x - y‖ := by
  let a : ℂ := inner ℂ x y
  let beta : H := y - a • x
  let s : ℝ := ‖beta‖
  have hxx : inner ℂ x x = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  have hyy : inner ℂ y y = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hy]
    norm_num
  have hxbeta : inner ℂ x beta = 0 := by
    rw [show beta = y - a • x by rfl, inner_sub_right, inner_smul_right, hxx]
    simp [a]
  have hbeta_sq : ((‖beta‖ : ℂ) ^ 2) = 1 - conj a * a := by
    calc
      ((‖beta‖ : ℂ) ^ 2) = inner ℂ beta beta :=
        (inner_self_eq_norm_sq_to_K beta).symm
      _ = 1 - conj a * a := by
        simp only [beta, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, hxx, hyy, a]
        rw [inner_conj_symm]
        ring
  have hunit : conj a * a + (s : ℂ) * s = 1 := by
    change conj a * a + (‖beta‖ : ℂ) * ‖beta‖ = 1
    rw [← sq]
    linear_combination hbeta_sq
  have hc : 2 - a - conj a = ((‖x - y‖ ^ 2 : ℝ) : ℂ) := by
    calc
      2 - a - conj a = inner ℂ (x - y) (x - y) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hxx, hyy]
        have hyx : inner ℂ y x = conj a := by
          simpa [a] using inner_conj_symm y x
        rw [hyx]
        simp [a]
        ring
      _ = ((‖x - y‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K (x - y)
      _ = ((‖x - y‖ ^ 2 : ℝ) : ℂ) := by norm_num
  by_cases hbeta : beta = 0
  · have hs : s = 0 := by simp [s, hbeta]
    have hau : conj a * a = 1 := by simpa [hs] using hunit
    let u := phaseUnitary x a hxx hau
    refine ⟨u, ?_, ?_⟩
    · rw [phaseUnitary_apply]
      exact (sub_eq_zero.mp hbeta).symm
    · rw [norm_phaseUnitary_sub_one_eq x a hxx hau hx]
      have hyax : y = a • x := sub_eq_zero.mp hbeta
      calc
        ‖a - 1‖ = ‖1 - a‖ := norm_sub_rev a 1
        _ = ‖(1 - a) • x‖ := by simp [norm_smul, hx]
        _ = ‖x - y‖ := by rw [hyax]; congr 1; module
  · have hspos : 0 < s := by simpa [s, norm_pos_iff] using hbeta
    let w : H := ((s : ℂ)⁻¹) • beta
    have hw : ‖w‖ = 1 := by
      simp only [w, norm_smul, norm_inv, norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hspos]
      exact inv_mul_cancel₀ hspos.ne'
    have hww : inner ℂ w w = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw]
      norm_num
    have hxw : inner ℂ x w = 0 := by simp [w, inner_smul_right, hxbeta]
    let u := planeUnitary x w a s hxx hww hxw hunit
    refine ⟨u, ?_, ?_⟩
    · rw [planeUnitary_apply_left]
      have hsne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hspos.ne'
      simp only [w, smul_smul, mul_inv_cancel₀ hsne, one_smul]
      simp [beta]
    · exact norm_planeUnitary_sub_one_eq x w a s ‖x - y‖ hxx hww hxw hunit
        hx (norm_nonneg _) hc
theorem exists_unitary_apply_eq_and_norm_sub_one_le_six (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ u : unitary (H →L[ℂ] H),
      (u : H →L[ℂ] H) x = y ∧ ‖(u : H →L[ℂ] H) - 1‖ ≤ 6 * ‖x - y‖ := by
  let a : ℂ := inner ℂ x y
  let beta : H := y - a • x
  let s : ℝ := ‖beta‖
  have hxx : inner ℂ x x = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hx]
    norm_num
  have hyy : inner ℂ y y = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hy]
    norm_num
  have hxbeta : inner ℂ x beta = 0 := by
    rw [show beta = y - a • x by rfl, inner_sub_right, inner_smul_right, hxx]
    simp [a]
  have hbeta_sq : ((‖beta‖ : ℂ) ^ 2) = 1 - conj a * a := by
    calc
      ((‖beta‖ : ℂ) ^ 2) = inner ℂ beta beta :=
        (inner_self_eq_norm_sq_to_K beta).symm
      _ = 1 - conj a * a := by
        simp only [beta, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, hxx, hyy, a]
        rw [inner_conj_symm]
        ring
  have hunit : conj a * a + (s : ℂ) * s = 1 := by
    change conj a * a + (‖beta‖ : ℂ) * ‖beta‖ = 1
    rw [← sq]
    linear_combination hbeta_sq
  have ha_sub : ‖a - 1‖ ≤ ‖x - y‖ := by
    have hid : a - 1 = inner ℂ x (y - x) := by
      rw [inner_sub_right, hxx]
    rw [hid]
    calc
      _ ≤ ‖x‖ * ‖y - x‖ := norm_inner_le_norm x (y - x)
      _ = ‖x - y‖ := by rw [hx, one_mul, norm_sub_rev]
  have hbeta_le : ‖beta‖ ≤ 2 * ‖x - y‖ := by
    have hdecomp : beta = (y - x) + (1 - a) • x := by
      simp [beta]
      module
    rw [hdecomp]
    calc
      _ ≤ ‖y - x‖ + ‖(1 - a) • x‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖1 - a‖ := by
        rw [norm_sub_rev y x, norm_smul, hx, mul_one]
      _ ≤ 2 * ‖x - y‖ := by
        rw [two_mul]
        gcongr
        simpa [norm_sub_rev] using ha_sub
  by_cases hbeta : beta = 0
  · have hs : s = 0 := by simp [s, hbeta]
    have hau : conj a * a = 1 := by simpa [hs] using hunit
    let u := phaseUnitary x a hxx hau
    refine ⟨u, ?_, ?_⟩
    · rw [phaseUnitary_apply]
      exact (sub_eq_zero.mp hbeta).symm
    · calc
        _ ≤ ‖a - 1‖ := norm_phaseUnitary_sub_one_le x a hxx hau hx
        _ ≤ ‖x - y‖ := ha_sub
        _ ≤ 6 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  · have hspos : 0 < s := by simpa [s, norm_pos_iff] using hbeta
    let w : H := ((s : ℂ)⁻¹) • beta
    have hw : ‖w‖ = 1 := by
      simp only [w, norm_smul, norm_inv, norm_real, Real.norm_eq_abs]
      rw [abs_of_pos hspos]
      exact inv_mul_cancel₀ hspos.ne'
    have hww : inner ℂ w w = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw]
      norm_num
    have hxw : inner ℂ x w = 0 := by simp [w, inner_smul_right, hxbeta]
    let u := planeUnitary x w a s hxx hww hxw hunit
    refine ⟨u, ?_, ?_⟩
    · rw [planeUnitary_apply_left]
      have hsne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hspos.ne'
      simp only [w, smul_smul, mul_inv_cancel₀ hsne, one_smul]
      simp [beta]
    · calc
        _ ≤ 2 * ‖a - 1‖ + 2 * ‖s‖ :=
          norm_planeUnitary_sub_one_le x w a s hxx hww hxw hunit hx hw
        _ ≤ 2 * ‖x - y‖ + 2 * ‖s‖ := by gcongr
        _ ≤ 2 * ‖x - y‖ + 2 * (2 * ‖x - y‖) := by
          gcongr
          simpa [s, Real.norm_of_nonneg (norm_nonneg beta)] using hbeta_le
        _ = 6 * ‖x - y‖ := by ring
end MX.I
end
section
noncomputable section
open NormedSpace
open scoped CStarAlgebra
namespace MX.A
noncomputable def zeroExtension
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (T : E →L[ℂ] E) : H →L[ℂ] H :=
  E.subtypeL.comp (T.comp E.orthogonalProjectionOnto)
theorem zeroExtension_apply_of_mem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (T : E →L[ℂ] E) {x : H} (hx : x ∈ E) :
    zeroExtension E T x = (T ⟨x, hx⟩ : E) := by
  simp only [zeroExtension, ContinuousLinearMap.comp_apply]
  rw [show E.orthogonalProjectionOnto x = ⟨x, hx⟩ by
    simpa using E.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
  rfl
theorem mapsTo_zeroExtension
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (T : E →L[ℂ] E) : Set.MapsTo (zeroExtension E T) E E := by
  intro x hx
  rw [zeroExtension_apply_of_mem E T hx]
  exact (T ⟨x, hx⟩).property
theorem isSelfAdjoint_zeroExtension
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (zeroExtension E T) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  have hadj : ContinuousLinearMap.adjoint T = T := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hT
  simp [zeroExtension, ContinuousLinearMap.adjoint_comp,
    E.adjoint_subtypeL, E.adjoint_orthogonalProjectionOnto,
    hadj]
  rw [ContinuousLinearMap.comp_assoc]
theorem norm_zeroExtension_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    (T : E →L[ℂ] E) : ‖zeroExtension E T‖ ≤ ‖T‖ := by
  dsimp [zeroExtension]
  calc
    _ ≤ ‖E.subtypeL‖ * ‖T.comp E.orthogonalProjectionOnto‖ :=
      E.subtypeL.opNorm_comp_le _
    _ ≤ 1 * ‖T.comp E.orthogonalProjectionOnto‖ := by
      gcongr
      exact E.norm_subtypeL_le
    _ ≤ 1 * (‖T‖ * ‖E.orthogonalProjectionOnto‖) := by
      gcongr
      exact T.opNorm_comp_le E.orthogonalProjectionOnto
    _ ≤ 1 * (‖T‖ * 1) := by
      gcongr
      exact E.orthogonalProjectionOnto_norm_le
    _ = ‖T‖ := by ring
theorem exp_zeroExtension_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (E : Submodule ℂ H) [E.HasOrthogonalProjection]
    [CompleteSpace E] [Nontrivial E] [IsTopologicalRing (E →L[ℂ] E)]
    (T : E →L[ℂ] E) (x : E) :
    exp (zeroExtension E T) (x : H) = (exp T x : H) := by
  have hpow (n : ℕ) (y : E) :
      ((zeroExtension E T) ^ n) (y : H) = ((T ^ n) y : H) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change zeroExtension E T (((zeroExtension E T) ^ n) (y : H)) =
        (T ((T ^ n) y) : E)
      rw [ih, zeroExtension_apply_of_mem]
  let ev : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H (x : H)
  let evE : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E x
  have hHsum := (expSeries_hasSum_exp (𝕂 := ℂ) (zeroExtension E T)).map ev ev.continuous
  have hEsumE := (expSeries_hasSum_exp (𝕂 := ℂ) T).map evE evE.continuous
  have hEsum := hEsumE.map E.subtypeL E.subtypeL.continuous
  apply HasSum.unique hHsum
  convert hEsum using 1
  · funext n
    simp only [ev, Function.comp_apply, ContinuousLinearMap.apply_apply,
      expSeries_apply_eq, map_smul, evE]
    rw [hpow n x]
    rfl
  · rfl
set_option maxHeartbeats 800000 in
theorem StarAlgHom.exists_unitary_apply_eq_and_norm_sub_one_lt
    {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hpi : StarAlgHom.IsIrreducible pi) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta > 0, ∀ (xi eta : H), ‖xi‖ = 1 → ‖eta‖ = 1 →
      ‖xi - eta‖ < delta →
      ∃ v : unitary A,
        pi (v : A) xi = eta ∧ ‖(v : A) - 1‖ < epsilon := by
  have hexpContinuous :
      ContinuousAt (selfAdjoint.expUnitary : selfAdjoint A → unitary A) 0 :=
    selfAdjoint.continuous_expUnitary.continuousAt
  rw [Metric.continuousAt_iff] at hexpContinuous
  obtain ⟨gamma, hgamma, hexp⟩ := hexpContinuous epsilon hepsilon
  let f : ℝ → ℝ := fun t => Real.arccos (1 - t ^ 2 / 2)
  have hf : Continuous f := by
    fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hfContinuous : ContinuousAt f 0 := hf.continuousAt
  rw [Metric.continuousAt_iff] at hfContinuous
  obtain ⟨r, hr, harg⟩ := hfContinuous (gamma / 2) (half_pos hgamma)
  refine ⟨min r 2, by positivity, ?_⟩
  intro xi eta hxi heta hdist
  let E : Submodule ℂ H := Submodule.span ℂ {xi, eta}
  letI : FiniteDimensional ℂ E :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite {xi, eta})
  letI : E.HasOrthogonalProjection := inferInstance
  have hxiE : xi ∈ E := Submodule.subset_span (Set.mem_insert xi {eta})
  have hetaE : eta ∈ E := Submodule.subset_span (Set.mem_insert_of_mem xi (Set.mem_singleton eta))
  let xiE : E := ⟨xi, hxiE⟩
  let etaE : E := ⟨eta, hetaE⟩
  have hxiEne : xiE ≠ 0 := by
    intro hzero
    have : xi = 0 := congrArg Subtype.val hzero
    rw [this, norm_zero] at hxi
    norm_num at hxi
  letI : Nontrivial E := ⟨⟨xiE, 0, hxiEne⟩⟩
  letI : NormedRing (E →L[ℂ] E) := ContinuousLinearMap.toNormedRing
  obtain ⟨u, huxi, hunorm⟩ :=
    MX.I.exists_unitary_apply_eq_and_norm_sub_one_eq
      xiE etaE (by simpa [xiE] using hxi) (by simpa [etaE] using heta)
  have hur : ‖(u : E →L[ℂ] E) - 1‖ < r := by
    rw [hunorm]
    exact hdist.trans_le (min_le_left _ _)
  have huTwo : ‖(u : E →L[ℂ] E) - 1‖ < 2 := by
    rw [hunorm]
    exact hdist.trans_le (min_le_right _ _)
  let t : selfAdjoint (E →L[ℂ] E) := Unitary.argSelfAdjoint u
  have htSmall : ‖t‖ < gamma / 2 := by
    have harg' := harg (x := ‖(u : E →L[ℂ] E) - 1‖) (by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hur)
    rw [Unitary.norm_argSelfAdjoint huTwo]
    simpa [f, hf0, Real.dist_eq, abs_of_nonneg (Real.arccos_nonneg _)] using harg'
  let T : H →L[ℂ] H := zeroExtension E (t : E →L[ℂ] E)
  have hTself : IsSelfAdjoint T :=
    isSelfAdjoint_zeroExtension E (t : E →L[ℂ] E) t.property
  have hTmap : Set.MapsTo T E E :=
    mapsTo_zeroExtension E (t : E →L[ℂ] E)
  obtain ⟨h, hhself, hhnorm, hheq⟩ :=
    exists_selfAdjoint_norm_le_two_mul_and_eq_on pi hpi E T hTself
  let hs : selfAdjoint A := ⟨h, hhself⟩
  let v : unitary A := selfAdjoint.expUnitary hs
  refine ⟨v, ?_, ?_⟩
  · calc
      pi (v : A) xi = exp (Complex.I • T) xi :=
        MX.A.StarAlgHom.expUnitary_apply_eq_of_eqOn_of_mapsTo
          pi hs T E hheq hTmap hxiE
      _ = (exp (Complex.I • (t : E →L[ℂ] E)) xiE : E) := by
        have hsmul : Complex.I • T =
            zeroExtension E (Complex.I • (t : E →L[ℂ] E)) := by
          ext z
          simp [T, zeroExtension, ContinuousLinearMap.comp_apply]
        rw [hsmul, exp_zeroExtension_apply E (Complex.I • (t : E →L[ℂ] E)) xiE]
      _ = eta := by
        have hlog : selfAdjoint.expUnitary t = u := expUnitary_argSelfAdjoint huTwo
        have happ := congrArg (fun q : unitary (E →L[ℂ] E) =>
          (q : E →L[ℂ] E) xiE) hlog
        rw [selfAdjoint.expUnitary_coe] at happ
        exact congrArg Subtype.val (happ.trans huxi)
  · have hhsSmall : ‖hs‖ < gamma := by
      calc
        ‖hs‖ = ‖h‖ := rfl
        _ ≤ 2 * ‖T‖ := hhnorm
        _ ≤ 2 * ‖(t : E →L[ℂ] E)‖ := by
          gcongr
          exact norm_zeroExtension_le E (t : E →L[ℂ] E)
        _ = 2 * ‖t‖ := rfl
        _ < gamma := by linarith
    have hvSmall := hexp (x := hs) (by
      simpa [Subtype.dist_eq, dist_eq_norm] using hhsSmall)
    simpa [v, hs, Subtype.dist_eq, dist_eq_norm] using hvSmall
end MX.A
end
end
section
open scoped InnerProductSpace
namespace LinearIsometryEquiv
variable {𝕜 E F E' F' : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
variable [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
noncomputable def l2ProdCongr (e : E ≃ₗᵢ[𝕜] E') (f : F ≃ₗᵢ[𝕜] F') :
    WithLp 2 (E × F) ≃ₗᵢ[𝕜] WithLp 2 (E' × F') where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 𝕜 (E × F)).trans
      ((e.toLinearEquiv.prodCongr f.toLinearEquiv).trans
        (WithLp.linearEquiv 2 𝕜 (E' × F')).symm)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖e x.fst‖ ^ 2 + ‖f x.snd‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
    rw [e.norm_map, f.norm_map]
@[simp] theorem l2ProdCongr_fst (e : E ≃ₗᵢ[𝕜] E') (f : F ≃ₗᵢ[𝕜] F')
    (x : WithLp 2 (E × F)) : (l2ProdCongr e f x).fst = e x.fst := rfl
@[simp] theorem l2ProdCongr_snd (e : E ≃ₗᵢ[𝕜] E') (f : F ≃ₗᵢ[𝕜] F')
    (x : WithLp 2 (E × F)) : (l2ProdCongr e f x).snd = f x.snd := rfl
end LinearIsometryEquiv
namespace Submodule
variable {𝕜 E : Type*}
variable [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
noncomputable def extendUnitary (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (U : K ≃ₗᵢ[𝕜] K) : E ≃ₗᵢ[𝕜] E :=
  K.orthogonalDecomposition |>.trans
    (LinearIsometryEquiv.l2ProdCongr U (LinearIsometryEquiv.refl 𝕜 Kᗮ) |>.trans
      K.orthogonalDecomposition.symm)
@[simp] theorem extendUnitary_apply_of_mem (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (U : K ≃ₗᵢ[𝕜] K) {x : E} (hx : x ∈ K) :
    K.extendUnitary U x = (U ⟨x, hx⟩ : K) := by
  have hp : K.orthogonalProjectionOnto x = (⟨x, hx⟩ : K) := by
    simpa using K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
  have hs : K.starProjection x = x := K.starProjection_eq_self_iff.mpr hx
  simp [extendUnitary, orthogonalDecomposition_apply, hp, hs]
theorem extendUnitary_apply_twice (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (U : K ≃ₗᵢ[𝕜] K)
    (hU : ∀ x, U (U x) = x) (x : E) :
    K.extendUnitary U (K.extendUnitary U x) = x := by
  let D := K.orthogonalDecomposition
  let P := LinearIsometryEquiv.l2ProdCongr U
    (LinearIsometryEquiv.refl 𝕜 Kᗮ)
  change D.symm (P (D (D.symm (P (D x))))) = x
  rw [D.apply_symm_apply]
  have hPP : P (P (D x)) = D x := by
    apply (WithLp.equiv 2 (K × Kᗮ)).injective
    apply Prod.ext
    · simp [P, hU]
    · simp [P]
  rw [hPP, D.symm_apply_apply]
theorem extendUnitary_apply (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (U : K ≃ₗᵢ[𝕜] K) (x : E) :
    K.extendUnitary U x =
      (U (K.orthogonalProjectionOnto x) : E) +
        (x - K.starProjection x) := by
  simp [extendUnitary, orthogonalDecomposition_apply,
    K.orthogonalProjectionOnto_orthogonal]
theorem extendUnitary_sub_mem (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (U : K ≃ₗᵢ[𝕜] K) (x : E) :
    K.extendUnitary U x - x ∈ K := by
  rw [K.extendUnitary_apply]
  rw [show (U (K.orthogonalProjectionOnto x) : E) +
      (x - K.starProjection x) - x =
      (U (K.orthogonalProjectionOnto x) : E) - K.starProjection x by abel]
  exact Submodule.sub_mem K (U (K.orthogonalProjectionOnto x)).prop
    (K.starProjection_apply_mem x)
theorem range_extendUnitary_sub_id_le (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (U : K ≃ₗᵢ[𝕜] K) :
    LinearMap.range ((K.extendUnitary U).toLinearMap - LinearMap.id) ≤ K := by
  rintro y ⟨x, rfl⟩
  change K.extendUnitary U x - x ∈ K
  exact K.extendUnitary_sub_mem U x
theorem finiteDimensional_range_extendUnitary_sub_id (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] [FiniteDimensional 𝕜 K]
    (U : K ≃ₗᵢ[𝕜] K) :
    FiniteDimensional 𝕜
      (LinearMap.range ((K.extendUnitary U).toLinearMap - LinearMap.id)) :=
  Submodule.finiteDimensional_of_le (K.range_extendUnitary_sub_id_le U)
end Submodule
end
section
open scoped InnerProductSpace
namespace LinearMap
universe u v
variable {C : Type u} [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable def familySynthesis {n : ℕ} (v : Fin n → H) :
    (Fin n → ℂ) →ₗ[ℂ] H where
  toFun c := ∑ i, c i • v i
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
@[simp] theorem familySynthesis_apply {n : ℕ} (v : Fin n → H)
    (c : Fin n → ℂ) : familySynthesis v c = ∑ i, c i • v i :=
  rfl
@[simp] theorem familySynthesis_single {n : ℕ} (v : Fin n → H) (i : Fin n) :
    familySynthesis v (Pi.single i 1) = v i := by
  simp [familySynthesis, Pi.single_apply]
theorem inner_familySynthesis_eq {n : ℕ} (v w : Fin n → H)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j))
    (c d : Fin n → ℂ) :
    inner ℂ (familySynthesis v c) (familySynthesis v d) =
      inner ℂ (familySynthesis w c) (familySynthesis w d) := by
  simp only [familySynthesis_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, hinner]
theorem exists_ambient_unitary_of_inner_eq (p q : C →ₗ[ℂ] H)
    (hinner : ∀ x y, inner ℂ (p x) (p y) = inner ℂ (q x) (q y)) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ x, U (p x) = q x := by
  let K : Submodule ℂ H := LinearMap.range p ⊔ LinearMap.range q
  let pK : C →ₗ[ℂ] K := p.codRestrict K fun x =>
    show p x ∈ K from
      (show LinearMap.range p ≤ K from le_sup_left) (LinearMap.mem_range_self p x)
  let qK : C →ₗ[ℂ] K := q.codRestrict K fun x =>
    show q x ∈ K from
      (show LinearMap.range q ≤ K from le_sup_right) (LinearMap.mem_range_self q x)
  have hinnerK : ∀ x y, inner ℂ (pK x) (pK y) = inner ℂ (qK x) (qK y) :=
    hinner
  let e : LinearMap.range pK ≃ₗ[ℂ] LinearMap.range qK :=
    rangeEquivOfInnerEq pK qK hinnerK
  have he_norm (x : LinearMap.range pK) : ‖e x‖ = ‖x‖ := by
    obtain ⟨c, hc⟩ := x.prop
    have hx : x = ⟨pK c, LinearMap.mem_range_self pK c⟩ := Subtype.ext hc.symm
    rw [hx]
    have hec := rangeEquivOfInnerEq_apply pK qK hinnerK c
    rw [hec]
    change ‖qK c‖ = ‖pK c‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (qK c),
      norm_eq_sqrt_re_inner (𝕜 := ℂ) (pK c), ← hinnerK]
  let eI : LinearMap.range pK ≃ₗᵢ[ℂ] LinearMap.range qK :=
    { e with norm_map' := he_norm }
  let L : LinearMap.range pK →ₗᵢ[ℂ] K :=
    (LinearMap.range qK).subtypeₗᵢ.comp eI.toLinearIsometry
  letI : FiniteDimensional ℂ K := by
    dsimp only [K]
    infer_instance
  let V : K →ₗᵢ[ℂ] K := L.extend
  have hVsurj : Function.Surjective V :=
    LinearMap.surjective_of_injective (f := V.toLinearMap) V.injective
  let UK : K ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective V hVsurj
  let U : H ≃ₗᵢ[ℂ] H := K.extendUnitary UK
  refine ⟨U, fun x => ?_⟩
  have hpx : p x ∈ K :=
    (show LinearMap.range p ≤ K from le_sup_left) (LinearMap.mem_range_self p x)
  rw [show U (p x) = K.extendUnitary UK (p x) by rfl,
    K.extendUnitary_apply_of_mem UK hpx]
  let sx : LinearMap.range pK := ⟨pK x, LinearMap.mem_range_self pK x⟩
  calc
    ((UK ⟨p x, hpx⟩ : K) : H) = ((V (pK x) : K) : H) := rfl
    _ = ((V sx : K) : H) := rfl
    _ = ((L sx : K) : H) := by
      exact congrArg Subtype.val (LinearIsometry.extend_apply L sx)
    _ = q x := by
      have heqI : eI sx =
          ⟨qK x, LinearMap.mem_range_self qK x⟩ := by
        change e sx = ⟨qK x, LinearMap.mem_range_self qK x⟩
        exact rangeEquivOfInnerEq_apply pK qK hinnerK x
      simpa [L, qK] using congrArg
        (fun z : LinearMap.range qK => (((z : K) : H))) heqI
theorem exists_ambient_unitary_of_gram_eq {n : ℕ} (v w : Fin n → H)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j)) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i, U (v i) = w i := by
  obtain ⟨U, hU⟩ := exists_ambient_unitary_of_inner_eq
    (familySynthesis v) (familySynthesis w)
    (inner_familySynthesis_eq v w hinner)
  refine ⟨U, fun i => ?_⟩
  simpa only [familySynthesis_single] using hU (Pi.single i 1)
theorem exists_ambient_unitary_pair_of_gram_eq {n : ℕ} (v w : Fin n → H)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j)) :
    ∃ U : H ≃ₗᵢ[ℂ] H,
      (∀ i, U (v i) = w i) ∧ ∀ i, U.symm (w i) = v i := by
  obtain ⟨U, hU⟩ := exists_ambient_unitary_of_gram_eq v w hinner
  refine ⟨U, hU, fun i => ?_⟩
  rw [← hU i]
  exact U.symm_apply_apply (v i)
theorem exists_ambient_unitary_swap_of_gram_eq_of_orthogonal {n : ℕ}
    (v w : Fin n → H)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j))
    (horth : ∀ i j, inner ℂ (v i) (w j) = 0) :
    ∃ U : H ≃ₗᵢ[ℂ] H,
      (∀ i, U (v i) = w i) ∧ ∀ i, U (w i) = v i := by
  let pv : (Fin n → ℂ) →ₗ[ℂ] H := familySynthesis v
  let pw : (Fin n → ℂ) →ₗ[ℂ] H := familySynthesis w
  let p : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] H := pv.coprod pw
  let q : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] H := pw.coprod pv
  have hsynth (c d : Fin n → ℂ) :
      inner ℂ (pv c) (pv d) = inner ℂ (pw c) (pw d) :=
    inner_familySynthesis_eq v w hinner c d
  have hvw (c d : Fin n → ℂ) : inner ℂ (pv c) (pw d) = 0 := by
    simp only [pv, pw, familySynthesis_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, horth, mul_zero, Finset.sum_const_zero]
  have hwv (c d : Fin n → ℂ) : inner ℂ (pw c) (pv d) = 0 := by
    rw [← inner_conj_symm]
    simp only [hvw d c, map_zero]
  have hpq : ∀ x y, inner ℂ (p x) (p y) = inner ℂ (q x) (q y) := by
    intro x y
    simp only [p, q, LinearMap.coprod_apply, inner_add_left, inner_add_right,
      hsynth, hvw, hwv, add_zero, zero_add]
  obtain ⟨U, hU⟩ := exists_ambient_unitary_of_inner_eq p q hpq
  refine ⟨U, fun i => ?_, fun i => ?_⟩
  · simpa only [p, q, LinearMap.coprod_apply, pv, pw, familySynthesis_single,
      map_zero, add_zero, zero_add] using hU (Pi.single i 1, 0)
  · simpa only [p, q, LinearMap.coprod_apply, pv, pw, familySynthesis_single,
      map_zero, add_zero, zero_add] using hU (0, Pi.single i 1)
theorem exists_ambient_involutive_unitary_swap_of_gram_eq_of_orthogonal
    {n : ℕ} (v w : Fin n → H)
    (hinner : ∀ i j, inner ℂ (v i) (v j) = inner ℂ (w i) (w j))
    (horth : ∀ i j, inner ℂ (v i) (w j) = 0) :
    ∃ U : H ≃ₗᵢ[ℂ] H,
      (∀ i, U (v i) = w i) ∧ (∀ i, U (w i) = v i) ∧
        ∀ x, U (U x) = x := by
  let pv : (Fin n → ℂ) →ₗ[ℂ] H := familySynthesis v
  let pw : (Fin n → ℂ) →ₗ[ℂ] H := familySynthesis w
  let p : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] H := pv.coprod pw
  let q : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] H := pw.coprod pv
  let K : Submodule ℂ H := LinearMap.range p
  let pK : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] K :=
    p.codRestrict K fun x => LinearMap.mem_range_self p x
  let qK : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] K :=
    q.codRestrict K fun x => by
      refine ⟨(x.2, x.1), ?_⟩
      simp [p, q, pv, pw, add_comm]
  have hsynth (c d : Fin n → ℂ) :
      inner ℂ (pv c) (pv d) = inner ℂ (pw c) (pw d) :=
    inner_familySynthesis_eq v w hinner c d
  have hvw (c d : Fin n → ℂ) : inner ℂ (pv c) (pw d) = 0 := by
    simp only [pv, pw, familySynthesis_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, horth, mul_zero, Finset.sum_const_zero]
  have hwv (c d : Fin n → ℂ) : inner ℂ (pw c) (pv d) = 0 := by
    rw [← inner_conj_symm]
    simp only [hvw d c, map_zero]
  have hpq : ∀ x y, inner ℂ (p x) (p y) = inner ℂ (q x) (q y) := by
    intro x y
    simp only [p, q, LinearMap.coprod_apply, inner_add_left, inner_add_right,
      hsynth, hvw, hwv, add_zero, zero_add]
  have hpKsurj : Function.Surjective pK := by
    intro z
    obtain ⟨x, hx⟩ := z.prop
    refine ⟨x, Subtype.ext ?_⟩
    exact hx
  have hqKsurj : Function.Surjective qK := by
    intro z
    obtain ⟨x, hx⟩ := z.prop
    refine ⟨(x.2, x.1), Subtype.ext ?_⟩
    change pw x.2 + pv x.1 = (z : H)
    rw [add_comm]
    exact hx
  have hpqK : ∀ x y, inner ℂ (pK x) (pK y) = inner ℂ (qK x) (qK y) := hpq
  obtain ⟨UK, hUK, -⟩ := existsUnique_linearIsometryEquiv_of_inner_eq
    pK qK hpKsurj.denseRange hqKsurj.denseRange hpqK
  have hUK2 : ∀ z, UK (UK z) = z := by
    intro z
    obtain ⟨x, rfl⟩ := hpKsurj z
    rw [hUK]
    have hswap : qK x = pK (x.2, x.1) := by
      apply Subtype.ext
      change pw x.1 + pv x.2 = pv x.2 + pw x.1
      rw [add_comm]
    rw [hswap, hUK]
    apply Subtype.ext
    change pw x.2 + pv x.1 = pv x.1 + pw x.2
    rw [add_comm]
  let U : H ≃ₗᵢ[ℂ] H := K.extendUnitary UK
  refine ⟨U, fun i => ?_, fun i => ?_, fun x => ?_⟩
  · have hvK : v i ∈ K := by
      refine ⟨(Pi.single i 1, 0), ?_⟩
      simp [p, pv, pw]
    rw [show U (v i) = K.extendUnitary UK (v i) by rfl,
      K.extendUnitary_apply_of_mem UK hvK]
    have hvrep : (⟨v i, hvK⟩ : K) = pK (Pi.single i 1, 0) := by
      apply Subtype.ext
      change v i = p (Pi.single i 1, 0)
      simp [p, pv, pw]
    rw [hvrep, hUK]
    change q (Pi.single i 1, 0) = w i
    simp [q, pv, pw]
  · have hwK : w i ∈ K := by
      refine ⟨(0, Pi.single i 1), ?_⟩
      simp [p, pv, pw]
    rw [show U (w i) = K.extendUnitary UK (w i) by rfl,
      K.extendUnitary_apply_of_mem UK hwK]
    have hwrep : (⟨w i, hwK⟩ : K) = pK (0, Pi.single i 1) := by
      apply Subtype.ext
      change w i = p (0, Pi.single i 1)
      simp [p, pv, pw]
    rw [hwrep, hUK]
    change q (0, Pi.single i 1) = v i
    simp [q, pv, pw]
  · exact K.extendUnitary_apply_twice UK hUK2 x
end LinearMap
namespace LinearIsometryEquiv
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable def involutionProjection (U : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ H - (U : H →L[ℂ] H))
@[simp] theorem involutionProjection_apply (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    involutionProjection U x = (2 : ℂ)⁻¹ • (x - U x) := rfl
theorem involutionProjection_idempotent (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ x, U (U x) = x) (x : H) :
    involutionProjection U (involutionProjection U x) =
      involutionProjection U x := by
  simp only [involutionProjection_apply, map_smul, map_sub, hU]
  module
theorem involution_inner (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ x, U (U x) = x) (x y : H) :
    inner ℂ (U x) y = inner ℂ x (U y) := by
  calc
    inner ℂ (U x) y = inner ℂ (U x) (U (U y)) :=
      congrArg (inner ℂ (U x)) (hU y).symm
    _ = inner ℂ x (U y) := U.inner_map_map x (U y)
theorem involutionProjection_inner (U : H ≃ₗᵢ[ℂ] H)
    (hU : ∀ x, U (U x) = x) (x y : H) :
    inner ℂ (involutionProjection U x) y =
      inner ℂ x (involutionProjection U y) := by
  simp only [involutionProjection_apply, inner_smul_left,
    inner_sub_left, inner_smul_right, inner_sub_right,
    involution_inner U hU]
  congr 1
  change (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹
  rw [map_inv₀]
  congr 1
  exact map_ofNat (starRingEnd ℂ) 2
theorem isStarProjection_involutionProjection [CompleteSpace H]
    (U : H ≃ₗᵢ[ℂ] H) (hU : ∀ x, U (U x) = x) :
    IsStarProjection (involutionProjection U) := by
  constructor
  · change involutionProjection U * involutionProjection U =
      involutionProjection U
    apply ContinuousLinearMap.ext
    intro x
    exact involutionProjection_idempotent U hU x
  · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (involutionProjection_inner U hU)
theorem range_involutionProjection_le (U : H ≃ₗᵢ[ℂ] H) :
    LinearMap.range (involutionProjection U).toLinearMap ≤
      LinearMap.range (U.toLinearMap - LinearMap.id) := by
  rintro y ⟨x, rfl⟩
  refine ⟨(-(2 : ℂ)⁻¹) • x, ?_⟩
  change U ((-(2 : ℂ)⁻¹) • x) - (-(2 : ℂ)⁻¹) • x =
    (2 : ℂ)⁻¹ • (x - U x)
  rw [map_smul]
  module
theorem finiteDimensional_range_involutionProjection
    (U : H ≃ₗᵢ[ℂ] H)
    [FiniteDimensional ℂ (LinearMap.range (U.toLinearMap - LinearMap.id))] :
    FiniteDimensional ℂ
      (LinearMap.range (involutionProjection U).toLinearMap) :=
  Submodule.finiteDimensional_of_le (range_involutionProjection_le U)
theorem involutionProjection_sub_sub (U : H ≃ₗᵢ[ℂ] H) (v w : H) :
    U.involutionProjection (v - w) - (v - w) =
      (2 : ℂ)⁻¹ • ((w - U v) + (U w - v)) := by
  simp only [involutionProjection_apply, map_sub]
  module
theorem involutionProjection_add (U : H ≃ₗᵢ[ℂ] H) (v w : H) :
    U.involutionProjection (v + w) =
      (2 : ℂ)⁻¹ • ((v - U w) + (w - U v)) := by
  simp only [involutionProjection_apply, map_add]
  module
theorem norm_involutionProjection_sub_sub_le
    (U : H ≃ₗᵢ[ℂ] H) (v w : H) :
    ‖U.involutionProjection (v - w) - (v - w)‖ ≤
      (‖U v - w‖ + ‖U w - v‖) / 2 := by
  rw [involutionProjection_sub_sub, norm_smul]
  have hs : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hs]
  calc
    (2 : ℝ)⁻¹ * ‖(w - U v) + (U w - v)‖ ≤
        (2 : ℝ)⁻¹ * (‖w - U v‖ + ‖U w - v‖) := by
      gcongr
      exact norm_add_le _ _
    _ = (‖U v - w‖ + ‖U w - v‖) / 2 := by
      rw [norm_sub_rev]
      ring
theorem norm_involutionProjection_add_le
    (U : H ≃ₗᵢ[ℂ] H) (v w : H) :
    ‖U.involutionProjection (v + w)‖ ≤
      (‖U v - w‖ + ‖U w - v‖) / 2 := by
  rw [involutionProjection_add, norm_smul]
  have hs : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hs]
  calc
    (2 : ℝ)⁻¹ * ‖(v - U w) + (w - U v)‖ ≤
        (2 : ℝ)⁻¹ * (‖v - U w‖ + ‖w - U v‖) := by
      gcongr
      exact norm_add_le _ _
    _ = (‖U v - w‖ + ‖U w - v‖) / 2 := by
      rw [norm_sub_rev v, norm_sub_rev w]
      ring
end LinearIsometryEquiv
end
section
noncomputable section
open NormedSpace
namespace MX.I
theorem exp_smul_idempotent_apply
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : P * P = P) (c : ℂ) (x : H) :
    exp (c • P) x = x + (Complex.exp c - 1) • P x := by
  have hPP (y : H) : P (P y) = P y := by
    have := congrArg (fun Q : H →L[ℂ] H => Q y) hP
    simpa [mul_apply_eq_comp] using this
  have hpow (n : ℕ) : ((c • P) ^ (n + 1)) x = c ^ (n + 1) • P x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change (c • P) (((c • P) ^ (n + 1)) x) = _
      rw [ih]
      simp only [ContinuousLinearMap.smul_apply, map_smul, hPP, smul_smul,
        pow_succ']
      congr 1
      ring
  let ev : (H →L[ℂ] H) →L[ℂ] H := ContinuousLinearMap.apply ℂ H x
  let L : ℂ →L[ℂ] H :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (P x)
  have hop := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (c • P)).map
    ev ev.continuous
  have hscalar := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) c).map
    L L.continuous
  have hsingle := hasSum_ite_eq 0 (x - P x)
  apply HasSum.unique hop
  convert hscalar.add hsingle using 1
  · funext n
    rcases n with _ | n
    · simp [ev, L, NormedSpace.expSeries]
    · simp only [ev, L, Function.comp_apply, ContinuousLinearMap.apply_apply,
        NormedSpace.expSeries_apply_eq, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply]
      rw [hpow n]
      simp only [Nat.succ_ne_zero, if_false, add_zero, smul_smul]
      congr 1
  · rw [← Complex.exp_eq_exp_ℂ]
    simp [L, sub_smul]
    abel
theorem exp_pi_mul_involutionProjection_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (hU : ∀ x, U (U x) = x) (x : H) :
    exp (((Real.pi : ℂ) * Complex.I) • U.involutionProjection) x = U x := by
  rw [exp_smul_idempotent_apply U.involutionProjection
    (U.isStarProjection_involutionProjection hU).isIdempotentElem]
  rw [Complex.exp_pi_mul_I]
  simp [LinearIsometryEquiv.involutionProjection_apply]
  module
end MX.I
end
end
section
noncomputable section
open NormedSpace
open scoped CStarAlgebra
open MX.A
open MX.I
namespace MX.C.CAR_H1
abbrev rootCornerSubspace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (rho : Representation Limit H) (n : ℕ) : Submodule ℂ H :=
  LinearMap.range (rho (limitMatrixUnit n 0 0)).toLinearMap
theorem representation_liftedCornerExponential_apply_of_root
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (rho : Representation Limit H) (n : ℕ)
    (h : selfAdjoint Limit)
    (heh : limitMatrixUnit n 0 0 * (h : Limit) = h)
    (hhe : (h : Limit) * limitMatrixUnit n 0 0 = h)
    (x : H) (hx : rho (limitMatrixUnit n 0 0) x = x) :
    rho (liftedCornerExponential n h heh hhe : Limit) x =
      rho (cornerExponential n h) x := by
  let z := cornerExponential n h
  have hz := isRootCornerUnitary_cornerExponential n h heh hhe
  change rho (cornerLift n z) x = rho z x
  rw [representation_cornerLift_apply]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ n))]
  · simp only [z]
    rw [show rho (limitMatrixUnit n 0 0) x = x by exact hx]
    change rho (limitMatrixUnit n 0 0) (rho (cornerExponential n h) x) = _
    rw [← mul_apply_eq_comp, ← map_mul, hz.2.2.1]
  · intro i _ hi
    have h0i : rho (limitMatrixUnit n 0 i) x = 0 := by
      rw [← hx, ← mul_apply_eq_comp, ← map_mul]
      simp [hi]
    simp [h0i]
  · simp
set_option maxHeartbeats 800000 in
theorem exists_rootCornerSupported_exponential_apply_eq_involution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n d : ℕ) (v : Fin d → rootCornerSubspace rho n)
    (U : rootCornerSubspace rho n ≃ₗᵢ[ℂ] rootCornerSubspace rho n)
    (hU : ∀ x, U (U x) = x) :
    ∃ h : selfAdjoint Limit,
      limitMatrixUnit n 0 0 * (h : Limit) = h ∧
      (h : Limit) * limitMatrixUnit n 0 0 = h ∧
      ∀ i, rho (cornerExponential n h) (v i : H) = (U (v i) : H) := by
  let e : Limit := limitMatrixUnit n 0 0
  let K : Submodule ℂ H := rootCornerSubspace rho n
  have hroot : IsStarProjection (rho e) := by
    exact (isStarProjection_limitMatrixUnit_zero_zero n).map rho
  letI : CompleteSpace K := IsComplete.completeSpace_coe
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hroot.isIdempotentElem).isComplete
  have hKnot : ¬ FiniteDimensional ℂ K := by
    simpa [K, e, rootCornerSubspace] using
      not_finiteDimensional_range_rootCorner rho
        ((MX.A.Representation.isIrreducible_iff_starAlgHom rho).mpr
          hrho) n
  letI : Nontrivial K := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    apply hKnot
    letI : Subsingleton K := hsub
    exact FiniteDimensional.of_rank_eq_zero (rank_subsingleton' ℂ K)
  letI : NormedRing (K →L[ℂ] K) := ContinuousLinearMap.toNormedRing
  letI : K.HasOrthogonalProjection := by
    simpa [K] using
      (ContinuousLinearMap.IsIdempotentElem.hasOrthogonalProjection_range
        hroot.isIdempotentElem)
  let P : K →L[ℂ] K := U.involutionProjection
  have hPstar : IsStarProjection P := U.isStarProjection_involutionProjection hU
  let PH : H →L[ℂ] H :=
    MX.A.zeroExtension K P
  let T : H →L[ℂ] H := (Real.pi : ℂ) • PH
  let S : Set H :=
    Set.range (fun i => (v i : H)) ∪ Set.range (fun i => (U (v i) : H))
  let E : Submodule ℂ H := Submodule.span ℂ S
  letI : FiniteDimensional ℂ E :=
    FiniteDimensional.span_of_finite ℂ
      ((Set.finite_range fun i => (v i : H)).union
        (Set.finite_range fun i => (U (v i) : H)))
  letI : E.HasOrthogonalProjection := inferInstance
  have hKfix (x : K) : rho e (x : H) = (x : H) := by
    exact (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap
        hroot.isIdempotentElem)).mp x.property
  have hvE (i : Fin d) : (v i : H) ∈ E :=
    Submodule.subset_span (Or.inl (Set.mem_range_self i))
  have hUvE (i : Fin d) : (U (v i) : H) ∈ E :=
    Submodule.subset_span (Or.inr (Set.mem_range_self i))
  have hEroot : ∀ x : H, x ∈ E → rho e x = x := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ => rho e x = x) ?_ (by simp) ?_ ?_ hx
    · intro x hx
      rcases hx with hx | hx
      · obtain ⟨i, rfl⟩ := hx
        exact hKfix (v i)
      · obtain ⟨i, rfl⟩ := hx
        exact hKfix (U (v i))
    · intro x y _ _ hx hy
      simpa using congrArg₂ (· + ·) hx hy
    · intro c x _ hx
      simpa using congrArg (fun y => c • y) hx
  have hPHself : IsSelfAdjoint PH :=
    MX.A.isSelfAdjoint_zeroExtension
      K P hPstar.isSelfAdjoint
  have hTself : IsSelfAdjoint T := by
    dsimp only [T]
    rw [isSelfAdjoint_iff, star_smul, hPHself.star_eq]
    simp
  have hTroot : rho e * T = T := by
    apply ContinuousLinearMap.ext
    intro x
    change rho e (T x) = T x
    exact hKfix ⟨T x, by
      dsimp only [T]
      rw [ContinuousLinearMap.smul_apply]
      apply K.smul_mem
      dsimp [PH, MX.A.zeroExtension]
      exact (P (K.orthogonalProjectionOnto x)).property⟩
  have hTmap : Set.MapsTo T E E := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ => T x ∈ E) ?_ (by simp [T]) ?_ ?_ hx
    · intro x hx
      rcases hx with hx | hx
      · obtain ⟨i, rfl⟩ := hx
        rw [show T (v i : H) =
            (Real.pi : ℂ) • ((2 : ℂ)⁻¹ •
              ((v i : H) - (U (v i) : H))) by
          simp [T, PH, P,
            MX.A.zeroExtension_apply_of_mem,
            LinearIsometryEquiv.involutionProjection_apply, smul_smul]
          module]
        exact E.smul_mem _ (E.smul_mem _ (E.sub_mem (hvE i) (hUvE i)))
      · obtain ⟨i, rfl⟩ := hx
        rw [show T (U (v i) : H) =
            (Real.pi : ℂ) • ((2 : ℂ)⁻¹ •
              ((U (v i) : H) - (v i : H))) by
          simp [T, PH, P,
            MX.A.zeroExtension_apply_of_mem,
            LinearIsometryEquiv.involutionProjection_apply, hU, smul_smul]
          module]
        exact E.smul_mem _ (E.smul_mem _ (E.sub_mem (hUvE i) (hvE i)))
    · intro x y _ _ hx hy
      simpa using E.add_mem hx hy
    · intro c x _ hx
      simpa using E.smul_mem c hx
  obtain ⟨h, -, heh, hhe, hexp⟩ :=
    exists_rootCornerSupported_exponential_eq_on
      rho hrho n E hEroot T hTself hTroot hTmap
  refine ⟨h, heh, hhe, fun i => ?_⟩
  rw [hexp (v i : H) (hvE i)]
  have hsmul : Complex.I • T =
      ((Real.pi : ℂ) * Complex.I) • PH := by
    dsimp only [T]
    module
  rw [hsmul]
  have hzero : ((Real.pi : ℂ) * Complex.I) • PH =
      MX.A.zeroExtension K
        (((Real.pi : ℂ) * Complex.I) • P) := by
    ext x
    simp [PH, MX.A.zeroExtension, smul_smul]
  rw [hzero, MX.A.exp_zeroExtension_apply
    K (((Real.pi : ℂ) * Complex.I) • P) (v i)]
  exact congrArg Subtype.val
    (MX.I.exp_pi_mul_involutionProjection_apply
      U hU (v i))
theorem exists_liftedCornerExponential_apply_eq_involution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n d : ℕ) (v : Fin d → rootCornerSubspace rho n)
    (U : rootCornerSubspace rho n ≃ₗᵢ[ℂ] rootCornerSubspace rho n)
    (hU : ∀ x, U (U x) = x) :
    ∃ (h : selfAdjoint Limit)
      (heh : limitMatrixUnit n 0 0 * (h : Limit) = h)
      (hhe : (h : Limit) * limitMatrixUnit n 0 0 = h),
      ∀ i, rho (liftedCornerExponential n h heh hhe : Limit) (v i : H) =
        (U (v i) : H) := by
  obtain ⟨h, heh, hhe, hcorner⟩ :=
    exists_rootCornerSupported_exponential_apply_eq_involution
      rho hrho n d v U hU
  refine ⟨h, heh, hhe, fun i => ?_⟩
  rw [representation_liftedCornerExponential_apply_of_root
    rho n h heh hhe (v i) ?_]
  · exact hcorner i
  · exact (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap
        ((isStarProjection_limitMatrixUnit_zero_zero n).map rho).isIdempotentElem)).mp
      (v i).property
end MX.C.CAR_H1
end
end
section
open Metric
open scoped InnerProductSpace
namespace MX.InnerProductSpace
universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable def gramError {n : ℕ} (p : (Fin n → H) × (Fin n → H)) : ℝ :=
  ∑ i, ∑ j, ‖inner ℂ (p.1 i) (p.1 j) - inner ℂ (p.2 i) (p.2 j)‖
theorem gramError_nonneg {n : ℕ} (p : (Fin n → H) × (Fin n → H)) :
    0 ≤ gramError p := by
  unfold gramError
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg fun j _ => norm_nonneg _
theorem continuous_gramError {n : ℕ} :
    Continuous (gramError : ((Fin n → H) × (Fin n → H)) → ℝ) := by
  unfold gramError
  fun_prop
def GramTransportedWithin {n : ℕ} (tau : ℝ)
    (p : (Fin n → H) × (Fin n → H)) : Prop :=
  ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i, ‖U (p.1 i) - p.2 i‖ < tau
theorem isOpen_gramTransportedWithin {n : ℕ} (tau : ℝ) :
    IsOpen {p : (Fin n → H) × (Fin n → H) |
      GramTransportedWithin tau p} := by
  rw [show {p : (Fin n → H) × (Fin n → H) |
      GramTransportedWithin tau p} =
      ⋃ U : H ≃ₗᵢ[ℂ] H, ⋂ i : Fin n,
        {p | ‖U (p.1 i) - p.2 i‖ < tau} by
    ext p
    simp only [Set.mem_setOf_eq, GramTransportedWithin, Set.mem_iUnion,
      Set.mem_iInter]]
  apply isOpen_iUnion
  intro U
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt
  · exact ((U.continuous.comp ((continuous_apply i).comp continuous_fst)).sub
      ((continuous_apply i).comp continuous_snd)).norm
  · exact continuous_const
def GramTransportedWithinInvolution {n : ℕ} (tau : ℝ)
    (p : (Fin n → H) × (Fin n → H)) : Prop :=
  ∃ U : H ≃ₗᵢ[ℂ] H,
    (∀ i, ‖U (p.1 i) - p.2 i‖ < tau) ∧ ∀ x, U (U x) = x
theorem isOpen_gramTransportedWithinInvolution {n : ℕ} (tau : ℝ) :
    IsOpen {p : (Fin n → H) × (Fin n → H) |
      GramTransportedWithinInvolution tau p} := by
  rw [show {p : (Fin n → H) × (Fin n → H) |
      GramTransportedWithinInvolution tau p} =
      ⋃ U : H ≃ₗᵢ[ℂ] H, ⋃ (_hU : ∀ x, U (U x) = x), ⋂ i : Fin n,
        {p | ‖U (p.1 i) - p.2 i‖ < tau} by
    ext p
    simp only [Set.mem_setOf_eq, GramTransportedWithinInvolution,
      Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨U, hmove, hU⟩
      exact ⟨U, hU, hmove⟩
    · rintro ⟨U, hU, hmove⟩
      exact ⟨U, hmove, hU⟩]
  apply isOpen_iUnion
  intro U
  apply isOpen_iUnion
  intro _hU
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt
  · exact ((U.continuous.comp ((continuous_apply i).comp continuous_fst)).sub
      ((continuous_apply i).comp continuous_snd)).norm
  · exact continuous_const
theorem exists_delta_gramTransportedWithin
    [FiniteDimensional ℂ H] {n : ℕ} {tau : ℝ} (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (v w : Fin n → H), ‖(v, w)‖ ≤ 1 →
        gramError (v, w) < delta →
          ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i, ‖U (v i) - w i‖ < tau := by
  letI : ProperSpace H := FiniteDimensional.proper ℂ H
  letI : ProperSpace (Fin n → H) := FiniteDimensional.proper ℂ (Fin n → H)
  let K : Set ((Fin n → H) × (Fin n → H)) := closedBall 0 1
  let G : Set ((Fin n → H) × (Fin n → H)) :=
    {p | GramTransportedWithin tau p}
  have hG : IsOpen G := isOpen_gramTransportedWithin tau
  have hbad : IsCompact (K \ G) :=
    (isCompact_closedBall (0 : (Fin n → H) × (Fin n → H)) 1).diff hG
  have hpos : ∀ p ∈ K \ G, 0 < gramError p := by
    intro p hp
    have hnonneg := gramError_nonneg p
    apply lt_of_le_of_ne hnonneg
    intro hzero
    apply hp.2
    have hinner : ∀ i j,
        inner ℂ (p.1 i) (p.1 j) = inner ℂ (p.2 i) (p.2 j) := by
      intro i j
      have houter_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (∑ j, ‖inner ℂ (p.1 i) (p.1 j) -
            inner ℂ (p.2 i) (p.2 j)‖) = 0 := by
        apply (Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).1
        simpa only [gramError] using hzero.symm
      have houter : (∑ j, ‖inner ℂ (p.1 i) (p.1 j) -
          inner ℂ (p.2 i) (p.2 j)‖) = 0 := by
        exact houter_all i (Finset.mem_univ i)
      have hentry : ‖inner ℂ (p.1 i) (p.1 j) -
          inner ℂ (p.2 i) (p.2 j)‖ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).1 houter
          j (Finset.mem_univ j)
      exact sub_eq_zero.mp (norm_eq_zero.mp hentry)
    obtain ⟨U, hU⟩ := LinearMap.exists_ambient_unitary_of_gram_eq p.1 p.2 hinner
    exact ⟨U, fun i => by simp only [hU i, sub_self, norm_zero, htau]⟩
  obtain ⟨delta, hdelta, hmin⟩ :=
    hbad.exists_forall_le' continuous_gramError.continuousOn hpos
  refine ⟨delta, hdelta, ?_⟩
  intro v w hvw herr
  by_contra hnot
  have hpbad : (v, w) ∈ K \ G := by
    refine ⟨?_, hnot⟩
    exact mem_closedBall_zero_iff.mpr hvw
  exact (not_lt_of_ge (hmin (v, w) hpbad)) herr
theorem exists_delta_gramTransportedWithinInvolution
    [FiniteDimensional ℂ H] {n : ℕ} {tau : ℝ} (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (v w : Fin n → H), ‖(v, w)‖ ≤ 1 →
        (∀ i j, inner ℂ (v i) (w j) = 0) →
        gramError (v, w) < delta →
          ∃ U : H ≃ₗᵢ[ℂ] H,
            (∀ i, ‖U (v i) - w i‖ < tau) ∧ ∀ x, U (U x) = x := by
  letI : ProperSpace H := FiniteDimensional.proper ℂ H
  letI : ProperSpace (Fin n → H) := FiniteDimensional.proper ℂ (Fin n → H)
  let K : Set ((Fin n → H) × (Fin n → H)) := closedBall 0 1
  let O : Set ((Fin n → H) × (Fin n → H)) :=
    {p | ∀ i j, inner ℂ (p.1 i) (p.2 j) = 0}
  let G : Set ((Fin n → H) × (Fin n → H)) :=
    {p | GramTransportedWithinInvolution tau p}
  have hO : IsClosed O := by
    rw [show O = ⋂ i : Fin n, ⋂ j : Fin n,
        {p : (Fin n → H) × (Fin n → H) |
          inner ℂ (p.1 i) (p.2 j) = 0} by
      ext p
      simp only [O, Set.mem_setOf_eq, Set.mem_iInter]]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  have hG : IsOpen G := isOpen_gramTransportedWithinInvolution tau
  have hbad : IsCompact ((K ∩ O) \ G) :=
    ((isCompact_closedBall (0 : (Fin n → H) × (Fin n → H)) 1).inter_right hO).diff hG
  have hpos : ∀ p ∈ (K ∩ O) \ G, 0 < gramError p := by
    intro p hp
    have hnonneg := gramError_nonneg p
    apply lt_of_le_of_ne hnonneg
    intro hzero
    apply hp.2
    have hinner : ∀ i j,
        inner ℂ (p.1 i) (p.1 j) = inner ℂ (p.2 i) (p.2 j) := by
      intro i j
      have houter_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          (∑ j, ‖inner ℂ (p.1 i) (p.1 j) -
            inner ℂ (p.2 i) (p.2 j)‖) = 0 := by
        apply (Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).1
        simpa only [gramError] using hzero.symm
      have houter : (∑ j, ‖inner ℂ (p.1 i) (p.1 j) -
          inner ℂ (p.2 i) (p.2 j)‖) = 0 :=
        houter_all i (Finset.mem_univ i)
      have hentry : ‖inner ℂ (p.1 i) (p.1 j) -
          inner ℂ (p.2 i) (p.2 j)‖ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).1 houter
          j (Finset.mem_univ j)
      exact sub_eq_zero.mp (norm_eq_zero.mp hentry)
    obtain ⟨U, hUv, _hUw, hU2⟩ :=
      LinearMap.exists_ambient_involutive_unitary_swap_of_gram_eq_of_orthogonal
        p.1 p.2 hinner hp.1.2
    exact ⟨U, fun i => by simp only [hUv i, sub_self, norm_zero, htau], hU2⟩
  obtain ⟨delta, hdelta, hmin⟩ :=
    hbad.exists_forall_le' continuous_gramError.continuousOn hpos
  refine ⟨delta, hdelta, ?_⟩
  intro v w hvw horth herr
  by_contra hnot
  have hpbad : (v, w) ∈ (K ∩ O) \ G := by
    refine ⟨⟨?_, horth⟩, hnot⟩
    exact mem_closedBall_zero_iff.mpr hvw
  exact (not_lt_of_ge (hmin (v, w) hpbad)) herr
noncomputable def gramDelta (n : ℕ) {tau : ℝ} (htau : 0 < tau)
    (d : Fin (2 * n + 1)) : ℝ :=
  Classical.choose (exists_delta_gramTransportedWithin
    (H := EuclideanSpace ℂ (Fin d.val)) (n := n) htau)
theorem gramDelta_pos (n : ℕ) {tau : ℝ} (htau : 0 < tau)
    (d : Fin (2 * n + 1)) : 0 < gramDelta n htau d :=
  (Classical.choose_spec (exists_delta_gramTransportedWithin
    (H := EuclideanSpace ℂ (Fin d.val)) (n := n) htau)).1
theorem gramDelta_spec (n : ℕ) {tau : ℝ} (htau : 0 < tau)
    (d : Fin (2 * n + 1))
    (v w : Fin n → EuclideanSpace ℂ (Fin d.val)) (hvw : ‖(v, w)‖ ≤ 1)
    (herr : gramError (v, w) < gramDelta n htau d) :
    ∃ U : EuclideanSpace ℂ (Fin d.val) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin d.val),
      ∀ i, ‖U (v i) - w i‖ < tau :=
  (Classical.choose_spec (exists_delta_gramTransportedWithin
    (H := EuclideanSpace ℂ (Fin d.val)) (n := n) htau)).2 v w hvw herr
noncomputable def gramInvolutionDelta (n : ℕ) {tau : ℝ} (htau : 0 < tau)
    (d : Fin (2 * n + 1)) : ℝ :=
  Classical.choose (exists_delta_gramTransportedWithinInvolution
    (H := EuclideanSpace ℂ (Fin d.val)) (n := n) htau)
theorem gramInvolutionDelta_pos (n : ℕ) {tau : ℝ} (htau : 0 < tau)
    (d : Fin (2 * n + 1)) : 0 < gramInvolutionDelta n htau d :=
  (Classical.choose_spec (exists_delta_gramTransportedWithinInvolution
    (H := EuclideanSpace ℂ (Fin d.val)) (n := n) htau)).1
theorem gramInvolutionDelta_spec (n : ℕ) {tau : ℝ} (htau : 0 < tau)
    (d : Fin (2 * n + 1))
    (v w : Fin n → EuclideanSpace ℂ (Fin d.val)) (hvw : ‖(v, w)‖ ≤ 1)
    (horth : ∀ i j, inner ℂ (v i) (w j) = 0)
    (herr : gramError (v, w) < gramInvolutionDelta n htau d) :
    ∃ U : EuclideanSpace ℂ (Fin d.val) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin d.val),
      (∀ i, ‖U (v i) - w i‖ < tau) ∧ ∀ x, U (U x) = x :=
  (Classical.choose_spec (exists_delta_gramTransportedWithinInvolution
    (H := EuclideanSpace ℂ (Fin d.val)) (n := n) htau)).2
      v w hvw horth herr
theorem exists_delta_gramTransportedWithinInvolution_uniform
    {n : ℕ} {tau : ℝ} (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (v w : Fin n → E),
        (∑ i, ‖v i‖ ^ 2) ≤ 1 → (∑ i, ‖w i‖ ^ 2) ≤ 1 →
        (∀ i j, inner ℂ (v i) (w j) = 0) →
        gramError (v, w) < delta →
          ∃ U : E ≃ₗᵢ[ℂ] E,
            (∀ i, ‖U (v i) - w i‖ < tau) ∧
            (∀ x, U (U x) = x) ∧
            FiniteDimensional ℂ
              (LinearMap.range (U.toLinearMap - LinearMap.id)) := by
  classical
  let S : Finset ℝ := Finset.univ.image (gramInvolutionDelta n htau)
  have hS : S.Nonempty := by
    refine ⟨gramInvolutionDelta n htau ⟨0, by omega⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  let delta : ℝ := S.min' hS
  have hdelta : 0 < delta := by
    have hmem : delta ∈ S := Finset.min'_mem S hS
    obtain ⟨d, -, hd⟩ := Finset.mem_image.mp hmem
    rw [← hd]
    exact gramInvolutionDelta_pos n htau d
  refine ⟨delta, hdelta, ?_⟩
  intro E _ _ v w hv hw horth herr
  let p : (Fin n → ℂ) →ₗ[ℂ] E := LinearMap.familySynthesis v
  let q : (Fin n → ℂ) →ₗ[ℂ] E := LinearMap.familySynthesis w
  let K : Submodule ℂ E := LinearMap.range p ⊔ LinearMap.range q
  let vK : Fin n → K := fun i =>
    ⟨v i, (show LinearMap.range p ≤ K from le_sup_left)
      (show v i ∈ LinearMap.range p by
        refine ⟨Pi.single i 1, ?_⟩
        exact LinearMap.familySynthesis_single v i)⟩
  let wK : Fin n → K := fun i =>
    ⟨w i, (show LinearMap.range q ≤ K from le_sup_right)
      (show w i ∈ LinearMap.range q by
        refine ⟨Pi.single i 1, ?_⟩
        exact LinearMap.familySynthesis_single w i)⟩
  letI : FiniteDimensional ℂ K := by
    dsimp only [K]
    infer_instance
  have hdim : Module.finrank ℂ K ≤ 2 * n := by
    calc
      Module.finrank ℂ K ≤
          Module.finrank ℂ (LinearMap.range p) +
            Module.finrank ℂ (LinearMap.range q) := by
        exact Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ n + n := by
        apply Nat.add_le_add
        · simpa only [Module.finrank_fin_fun] using LinearMap.finrank_range_le p
        · simpa only [Module.finrank_fin_fun] using LinearMap.finrank_range_le q
      _ = 2 * n := by omega
  let d : Fin (2 * n + 1) := ⟨Module.finrank ℂ K, by omega⟩
  let e : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d.val) :=
    (stdOrthonormalBasis ℂ K).repr
  let ve : Fin n → EuclideanSpace ℂ (Fin d.val) := fun i => e (vK i)
  let we : Fin n → EuclideanSpace ℂ (Fin d.val) := fun i => e (wK i)
  have hv_one : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    have hi : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (v i)]
  have hw_one : ∀ i, ‖w i‖ ≤ 1 := by
    intro i
    have hi : ‖w i‖ ^ 2 ≤ ∑ j, ‖w j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (w i)]
  have hpair : ‖(ve, we)‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      calc
        ‖ve i‖ = ‖vK i‖ := e.norm_map (vK i)
        _ = ‖v i‖ := rfl
        _ ≤ 1 := hv_one i
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      calc
        ‖we i‖ = ‖wK i‖ := e.norm_map (wK i)
        _ = ‖w i‖ := rfl
        _ ≤ 1 := hw_one i
  have horth_e : ∀ i j, inner ℂ (ve i) (we j) = 0 := by
    intro i j
    rw [show inner ℂ (ve i) (we j) = inner ℂ (vK i) (wK j) by
      exact e.inner_map_map (vK i) (wK j)]
    exact horth i j
  have herr_eq : gramError (ve, we) = gramError (v, w) := by
    unfold gramError
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show inner ℂ (ve i) (ve j) = inner ℂ (vK i) (vK j) by
      exact e.inner_map_map (vK i) (vK j)]
    rw [show inner ℂ (we i) (we j) = inner ℂ (wK i) (wK j) by
      exact e.inner_map_map (wK i) (wK j)]
    rfl
  have hdelta_d : delta ≤ gramInvolutionDelta n htau d := by
    exact Finset.min'_le S (gramInvolutionDelta n htau d)
      (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)
  obtain ⟨U0, hU0, hU02⟩ := gramInvolutionDelta_spec n htau d ve we hpair
    horth_e (by rw [herr_eq]; exact lt_of_lt_of_le herr hdelta_d)
  let UK : K ≃ₗᵢ[ℂ] K := e.trans (U0.trans e.symm)
  have hUK2 : ∀ x, UK (UK x) = x := by
    intro x
    simp only [UK, LinearIsometryEquiv.trans_apply, e.apply_symm_apply]
    rw [hU02, e.symm_apply_apply]
  let U : E ≃ₗᵢ[ℂ] E := K.extendUnitary UK
  refine ⟨U, fun i => ?_, fun x => ?_, ?_⟩
  · have hvi : v i ∈ K := (vK i).prop
    rw [show U (v i) = K.extendUnitary UK (v i) by rfl,
      K.extendUnitary_apply_of_mem UK hvi]
    change ‖UK (vK i) - wK i‖ < tau
    rw [← e.norm_map, map_sub]
    simpa only [UK, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, ve, we] using hU0 i
  · exact K.extendUnitary_apply_twice UK hUK2 x
  · exact K.finiteDimensional_range_extendUnitary_sub_id UK
theorem exists_delta_gramTransportedWithin_uniform {n : ℕ} {tau : ℝ}
    (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (v w : Fin n → E),
        (∑ i, ‖v i‖ ^ 2) ≤ 1 → (∑ i, ‖w i‖ ^ 2) ≤ 1 →
        gramError (v, w) < delta →
          ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, ‖U (v i) - w i‖ < tau := by
  classical
  let S : Finset ℝ := Finset.univ.image (gramDelta n htau)
  have hS : S.Nonempty := by
    refine ⟨gramDelta n htau ⟨0, by omega⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  let delta : ℝ := S.min' hS
  have hdelta : 0 < delta := by
    have hmem : delta ∈ S := Finset.min'_mem S hS
    obtain ⟨d, -, hd⟩ := Finset.mem_image.mp hmem
    rw [← hd]
    exact gramDelta_pos n htau d
  refine ⟨delta, hdelta, ?_⟩
  intro E _ _ v w hv hw herr
  let p : (Fin n → ℂ) →ₗ[ℂ] E := LinearMap.familySynthesis v
  let q : (Fin n → ℂ) →ₗ[ℂ] E := LinearMap.familySynthesis w
  let K : Submodule ℂ E := LinearMap.range p ⊔ LinearMap.range q
  let vK : Fin n → K := fun i =>
    ⟨v i, (show LinearMap.range p ≤ K from le_sup_left)
      (show v i ∈ LinearMap.range p by
        refine ⟨Pi.single i 1, ?_⟩
        exact LinearMap.familySynthesis_single v i)⟩
  let wK : Fin n → K := fun i =>
    ⟨w i, (show LinearMap.range q ≤ K from le_sup_right)
      (show w i ∈ LinearMap.range q by
        refine ⟨Pi.single i 1, ?_⟩
        exact LinearMap.familySynthesis_single w i)⟩
  letI : FiniteDimensional ℂ K := by
    dsimp only [K]
    infer_instance
  have hdim : Module.finrank ℂ K ≤ 2 * n := by
    calc
      Module.finrank ℂ K ≤
          Module.finrank ℂ (LinearMap.range p) +
            Module.finrank ℂ (LinearMap.range q) := by
        exact Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ n + n := by
        apply Nat.add_le_add
        · simpa only [Module.finrank_fin_fun] using LinearMap.finrank_range_le p
        · simpa only [Module.finrank_fin_fun] using LinearMap.finrank_range_le q
      _ = 2 * n := by omega
  let d : Fin (2 * n + 1) :=
    ⟨Module.finrank ℂ K, by omega⟩
  let e : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d.val) :=
    (stdOrthonormalBasis ℂ K).repr
  let ve : Fin n → EuclideanSpace ℂ (Fin d.val) := fun i => e (vK i)
  let we : Fin n → EuclideanSpace ℂ (Fin d.val) := fun i => e (wK i)
  have hv_one : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    have hi : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (v i)]
  have hw_one : ∀ i, ‖w i‖ ≤ 1 := by
    intro i
    have hi : ‖w i‖ ^ 2 ≤ ∑ j, ‖w j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (w i)]
  have hpair : ‖(ve, we)‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      calc
        ‖ve i‖ = ‖vK i‖ := e.norm_map (vK i)
        _ = ‖v i‖ := rfl
        _ ≤ 1 := hv_one i
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      calc
        ‖we i‖ = ‖wK i‖ := e.norm_map (wK i)
        _ = ‖w i‖ := rfl
        _ ≤ 1 := hw_one i
  have herr_eq : gramError (ve, we) = gramError (v, w) := by
    unfold gramError
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show inner ℂ (ve i) (ve j) = inner ℂ (vK i) (vK j) by
      exact e.inner_map_map (vK i) (vK j)]
    rw [show inner ℂ (we i) (we j) = inner ℂ (wK i) (wK j) by
      exact e.inner_map_map (wK i) (wK j)]
    rfl
  have hdelta_d : delta ≤ gramDelta n htau d := by
    exact Finset.min'_le S (gramDelta n htau d)
      (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)
  obtain ⟨U0, hU0⟩ := gramDelta_spec n htau d ve we hpair
    (by rw [herr_eq]; exact lt_of_lt_of_le herr hdelta_d)
  let UK : K ≃ₗᵢ[ℂ] K := e.trans (U0.trans e.symm)
  let U : E ≃ₗᵢ[ℂ] E := K.extendUnitary UK
  refine ⟨U, fun i => ?_⟩
  have hvi : v i ∈ K := (vK i).prop
  rw [show U (v i) = K.extendUnitary UK (v i) by rfl,
    K.extendUnitary_apply_of_mem UK hvi]
  change ‖UK (vK i) - wK i‖ < tau
  rw [← e.norm_map]
  rw [map_sub]
  simpa only [UK, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, ve, we] using hU0 i
theorem exists_delta_gramPerturbation {n : ℕ} {tau : ℝ} (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (v w : Fin n → E),
        (∑ i, ‖v i‖ ^ 2) ≤ 1 → (∑ i, ‖w i‖ ^ 2) ≤ 1 →
        (∀ i j, ‖inner ℂ (v i) (v j) - inner ℂ (w i) (w j)‖ < delta) →
          ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, ‖U (v i) - w i‖ < tau := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, zero_lt_one, ?_⟩
    intro E _ _ v w _ _ _
    refine ⟨LinearIsometryEquiv.refl ℂ E, fun i => ?_⟩
    exact Fin.elim0 i
  · obtain ⟨deltaTotal, hdeltaTotal, htotal⟩ :=
      exists_delta_gramTransportedWithin_uniform (n := n) htau
    let delta : ℝ := deltaTotal / ((n : ℝ) * (n : ℝ))
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hden : 0 < (n : ℝ) * (n : ℝ) := mul_pos
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hdelta : 0 < delta := div_pos hdeltaTotal hden
    refine ⟨delta, hdelta, ?_⟩
    intro E _ _ v w hv hw herr
    haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    apply htotal v w hv hw
    unfold gramError
    calc
      (∑ i, ∑ j, ‖inner ℂ (v i) (v j) - inner ℂ (w i) (w j)‖) <
          ∑ _i : Fin n, ∑ _j : Fin n, delta := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro j _
        exact herr i j
      _ = (n : ℝ) * ((n : ℝ) * delta) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = deltaTotal := by
        dsimp only [delta]
        field_simp
theorem exists_delta_gramPerturbation_pair {n : ℕ} {tau : ℝ}
    (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (v w : Fin n → E),
        (∑ i, ‖v i‖ ^ 2) ≤ 1 → (∑ i, ‖w i‖ ^ 2) ≤ 1 →
        (∀ i j, ‖inner ℂ (v i) (v j) - inner ℂ (w i) (w j)‖ < delta) →
          ∃ U : E ≃ₗᵢ[ℂ] E,
            (∀ i, ‖U (v i) - w i‖ < tau) ∧
            ∀ i, ‖U.symm (w i) - v i‖ < tau := by
  obtain ⟨delta, hdelta, hmain⟩ := exists_delta_gramPerturbation (n := n) htau
  refine ⟨delta, hdelta, ?_⟩
  intro E _ _ v w hv hw herr
  obtain ⟨U, hU⟩ := hmain v w hv hw herr
  refine ⟨U, hU, fun i => ?_⟩
  calc
    ‖U.symm (w i) - v i‖ = ‖U (U.symm (w i) - v i)‖ :=
      (U.norm_map (U.symm (w i) - v i)).symm
    _ = ‖w i - U (v i)‖ := by simp
    _ = ‖U (v i) - w i‖ := norm_sub_rev _ _
    _ < tau := hU i
theorem exists_delta_orthogonalGramPerturbation {n : ℕ} {tau : ℝ}
    (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (v w : Fin n → E),
        (∑ i, ‖v i‖ ^ 2) ≤ 1 → (∑ i, ‖w i‖ ^ 2) ≤ 1 →
        (∀ i j, inner ℂ (v i) (w j) = 0) →
        (∀ i j, ‖inner ℂ (v i) (v j) - inner ℂ (w i) (w j)‖ < delta) →
          ∃ U : E ≃ₗᵢ[ℂ] E,
            (∀ i, ‖U (v i) - w i‖ < tau) ∧
            (∀ i, ‖U (w i) - v i‖ < tau) ∧
            (∀ x, U (U x) = x) ∧
            FiniteDimensional ℂ
              (LinearMap.range (U.toLinearMap - LinearMap.id)) := by
  classical
  by_cases hn : n = 0
  · subst n
    refine ⟨1, zero_lt_one, ?_⟩
    intro E _ _ v w _ _ _ _
    let K : Submodule ℂ E := ⊥
    let U : E ≃ₗᵢ[ℂ] E := K.extendUnitary (LinearIsometryEquiv.refl ℂ K)
    refine ⟨U, fun i => ?_, fun i => ?_, fun x => ?_, ?_⟩
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact K.extendUnitary_apply_twice (LinearIsometryEquiv.refl ℂ K)
        (fun x => rfl) x
    · exact K.finiteDimensional_range_extendUnitary_sub_id
        (LinearIsometryEquiv.refl ℂ K)
  · obtain ⟨deltaTotal, hdeltaTotal, htotal⟩ :=
      exists_delta_gramTransportedWithinInvolution_uniform (n := n) htau
    let delta : ℝ := deltaTotal / ((n : ℝ) * (n : ℝ))
    have hden : 0 < (n : ℝ) * (n : ℝ) := mul_pos
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hdelta : 0 < delta := div_pos hdeltaTotal hden
    refine ⟨delta, hdelta, ?_⟩
    intro E _ _ v w hv hw horth herr
    haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨U, hU, hU2, hfinite⟩ := htotal v w hv hw horth (by
      unfold gramError
      calc
        (∑ i, ∑ j, ‖inner ℂ (v i) (v j) - inner ℂ (w i) (w j)‖) <
            ∑ _i : Fin n, ∑ _j : Fin n, delta := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro i _
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro j _
          exact herr i j
        _ = (n : ℝ) * ((n : ℝ) * delta) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = deltaTotal := by
          dsimp only [delta]
          field_simp)
    refine ⟨U, hU, fun i => ?_, hU2, hfinite⟩
    calc
      ‖U (w i) - v i‖ = ‖U (U (w i) - v i)‖ :=
        (U.norm_map (U (w i) - v i)).symm
      _ = ‖w i - U (v i)‖ := by simp only [map_sub, hU2]
      _ = ‖U (v i) - w i‖ := norm_sub_rev _ _
      _ < tau := hU i
end MX.InnerProductSpace
end
section
noncomputable section
open MX.A
open MX.I
open MX.InnerProductSpace
namespace MX.C.CAR_H1
set_option maxHeartbeats 1000000 in
theorem exists_delta_liftedCornerUnitary_path_apply_sub_norm_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n d : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ delta > 0,
      ∀ (v w : Fin d → rootCornerSubspace rho n),
        (∑ i, ‖v i‖ ^ 2) ≤ 1 → (∑ i, ‖w i‖ ^ 2) ≤ 1 →
        (∀ i j, ‖inner ℂ (v i) (v j) - inner ℂ (w i) (w j)‖ < delta) →
        ∃ u : unitary Limit,
          (∀ c : Stage n, Commute (ofStage n c) (u : Limit)) ∧
          (∃ p : Path 1 u, ∀ t c,
            Commute (ofStage n c) (p t : Limit)) ∧
          ∀ i, ‖rho (u : Limit) (v i : H) - (w i : H)‖ < tau := by
  obtain ⟨delta, hdelta, hperturb⟩ :=
    exists_delta_orthogonalGramPerturbation (n := d) (half_pos htau)
  refine ⟨delta, hdelta, ?_⟩
  intro v w hv hw hgram
  let e : Limit := limitMatrixUnit n 0 0
  let K : Submodule ℂ H := rootCornerSubspace rho n
  have hroot : IsStarProjection (rho e) :=
    (isStarProjection_limitMatrixUnit_zero_zero n).map rho
  letI : CompleteSpace K := IsComplete.completeSpace_coe
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hroot.isIdempotentElem).isComplete
  have hKnot : ¬ FiniteDimensional ℂ K := by
    simpa [K, e, rootCornerSubspace] using
      not_finiteDimensional_range_rootCorner rho
        ((Representation.isIrreducible_iff_starAlgHom rho).mpr hrho) n
  let V : Submodule ℂ K :=
    Submodule.span ℂ (Set.range v ∪ Set.range w)
  letI : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ
      ((Set.finite_range v).union (Set.finite_range w))
  letI : V.HasOrthogonalProjection := inferInstance
  let R : Submodule ℂ K := Vᗮ
  letI : CompleteSpace R := IsComplete.completeSpace_coe
    (show IsClosed (R : Set K) by
      simpa [R] using Submodule.isClosed_orthogonal V).isComplete
  have hRnot : ¬ FiniteDimensional ℂ R := by
    intro hR
    letI : FiniteDimensional ℂ R := hR
    have htop : V ⊔ R = ⊤ := by
      simpa [R] using
        (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := V))
    letI : FiniteDimensional ℂ (V ⊔ R : Submodule ℂ K) := inferInstance
    apply hKnot
    exact FiniteDimensional.of_surjective (V ⊔ R).subtype (fun x =>
      ⟨⟨x, by rw [htop]; simp⟩, rfl⟩)
  let S : Submodule ℂ K := Submodule.span ℂ (Set.range v)
  letI : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  obtain ⟨L⟩ :=
    nonempty_linearIsometry_of_finiteDimensional_of_not_finiteDimensional
      (E := S) (F := R) hRnot
  let vS : Fin d → S := fun i =>
    ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let z : Fin d → K := fun i => (L (vS i) : R)
  have hvV (i : Fin d) : v i ∈ V :=
    Submodule.subset_span (Or.inl (Set.mem_range_self i))
  have hwV (i : Fin d) : w i ∈ V :=
    Submodule.subset_span (Or.inr (Set.mem_range_self i))
  have hzR (i : Fin d) : z i ∈ R := (L (vS i)).property
  have hzgram (i j : Fin d) :
      inner ℂ (z i) (z j) = inner ℂ (v i) (v j) := by
    change inner ℂ (L (vS i)) (L (vS j)) = inner ℂ (vS i) (vS j)
    exact L.inner_map_map (vS i) (vS j)
  have hzsum : (∑ i, ‖z i‖ ^ 2) ≤ 1 := by
    calc
      (∑ i, ‖z i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show ‖z i‖ = ‖v i‖ by exact L.norm_map (vS i)]
      _ ≤ 1 := hv
  have hvzorth : ∀ i j, inner ℂ (v i) (z j) = 0 := by
    intro i j
    exact V.inner_right_of_mem_orthogonal (hvV i) (hzR j)
  have hzworth : ∀ i j, inner ℂ (z i) (w j) = 0 := by
    intro i j
    exact V.inner_left_of_mem_orthogonal (hwV j) (hzR i)
  obtain ⟨U1, hU1, -, hU1sq, hU1finite⟩ :=
    hperturb v z hv hzsum hvzorth (by
      intro i j
      rw [hzgram]
      simpa using hdelta)
  obtain ⟨U2, hU2, -, hU2sq, hU2finite⟩ :=
    hperturb z w hzsum hw hzworth (by
      intro i j
      rw [hzgram]
      exact hgram i j)
  letI : FiniteDimensional ℂ
      (LinearMap.range (U1.toLinearMap - LinearMap.id)) := hU1finite
  obtain ⟨h1, heh1, hhe1, hu1exact⟩ :=
    exists_liftedCornerExponential_apply_eq_involution
      rho hrho n d v U1 hU1sq
  letI : FiniteDimensional ℂ
      (LinearMap.range (U2.toLinearMap - LinearMap.id)) := hU2finite
  obtain ⟨h2, heh2, hhe2, hu2exact⟩ :=
    exists_liftedCornerExponential_apply_eq_involution
      rho hrho n d z U2 hU2sq
  let u1 : unitary Limit := liftedCornerExponential n h1 heh1 hhe1
  let u2 : unitary Limit := liftedCornerExponential n h2 heh2 hhe2
  let u : unitary Limit := u2 * u1
  refine ⟨u, ?_, ?_, ?_⟩
  · intro c
    exact (liftedCornerExponential_commute_stage n h2 heh2 hhe2 c).mul_right
      (liftedCornerExponential_commute_stage n h1 heh1 hhe1 c)
  · refine ⟨liftedCornerExponentialPairPath n h1 h2 heh1 hhe1 heh2 hhe2, ?_⟩
    intro t c
    exact liftedCornerExponentialPairPath_commute_stage
      n h1 h2 heh1 hhe1 heh2 hhe2 t c
  · intro i
    have hu2unit : rho (u2 : Limit) ∈ unitary (H →L[ℂ] H) :=
      Unitary.map_mem rho u2.property
    change ‖rho ((u2 : Limit) * (u1 : Limit)) (v i : H) - (w i : H)‖ < tau
    rw [map_mul, mul_apply_eq_comp, hu1exact i]
    have hdecomp :
        rho (u2 : Limit) (U1 (v i) : H) - (w i : H) =
          rho (u2 : Limit) ((U1 (v i) : H) - (z i : H)) +
            (rho (u2 : Limit) (z i : H) - (w i : H)) := by
      rw [map_sub]
      module
    rw [hdecomp]
    calc
      _ ≤ ‖rho (u2 : Limit) ((U1 (v i) : H) - (z i : H))‖ +
          ‖rho (u2 : Limit) (z i : H) - (w i : H)‖ := norm_add_le _ _
      _ = ‖(U1 (v i) : H) - (z i : H)‖ +
          ‖(U2 (z i) : H) - (w i : H)‖ := by
        rw [(rho (u2 : Limit)).norm_map_of_mem_unitary hu2unit,
          hu2exact i]
      _ < tau / 2 + tau / 2 := add_lt_add (hU1 i) (hU2 i)
      _ = tau := by ring
set_option maxHeartbeats 1000000 in
theorem exists_delta_liftedCornerUnitary_apply_sub_norm_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n d : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ delta > 0,
      ∀ (v w : Fin d → rootCornerSubspace rho n),
        (∑ i, ‖v i‖ ^ 2) ≤ 1 → (∑ i, ‖w i‖ ^ 2) ≤ 1 →
        (∀ i j, ‖inner ℂ (v i) (v j) - inner ℂ (w i) (w j)‖ < delta) →
        ∃ u : unitary Limit,
          (∀ c : Stage n, Commute (ofStage n c) (u : Limit)) ∧
          ∀ i, ‖rho (u : Limit) (v i : H) - (w i : H)‖ < tau := by
  obtain ⟨delta, hdelta, hmain⟩ :=
    exists_delta_liftedCornerUnitary_path_apply_sub_norm_lt
      rho hrho n d htau
  refine ⟨delta, hdelta, ?_⟩
  intro v w hv hw hgram
  obtain ⟨u, hcomm, -, hmove⟩ := hmain v w hv hw hgram
  exact ⟨u, hcomm, hmove⟩
set_option maxHeartbeats 800000 in
theorem exists_delta_stageCentral_unitary_path_apply_sub_norm_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ delta > 0, ∀ (xi eta : H), ‖xi‖ = 1 → ‖eta‖ = 1 →
      (∀ i j : Fin (2 ^ n),
        ‖Representation.vectorFunctional rho xi (limitMatrixUnit n i j) -
          Representation.vectorFunctional rho eta (limitMatrixUnit n i j)‖ < delta) →
      ∃ u : unitary Limit,
        (∀ c : Stage n, Commute (ofStage n c) (u : Limit)) ∧
        (∃ p : Path 1 u, ∀ t c,
          Commute (ofStage n c) (p t : Limit)) ∧
        ‖rho (u : Limit) xi - eta‖ < tau := by
  obtain ⟨delta, hdelta, hmain⟩ :=
    exists_delta_liftedCornerUnitary_path_apply_sub_norm_lt
      rho hrho n (2 ^ n) (div_pos htau (by positivity : (0 : ℝ) < 2 ^ n))
  refine ⟨delta, hdelta, ?_⟩
  intro xi eta hxi heta hstate
  let v : Fin (2 ^ n) → rootCornerSubspace rho n := fun i =>
    ⟨rho (limitMatrixUnit n 0 i) xi, by
      refine ⟨rho (limitMatrixUnit n 0 i) xi, ?_⟩
      change (rho (limitMatrixUnit n 0 0) *
        rho (limitMatrixUnit n 0 i)) xi = _
      rw [← map_mul]
      simp⟩
  let w : Fin (2 ^ n) → rootCornerSubspace rho n := fun i =>
    ⟨rho (limitMatrixUnit n 0 i) eta, by
      refine ⟨rho (limitMatrixUnit n 0 i) eta, ?_⟩
      change (rho (limitMatrixUnit n 0 0) *
        rho (limitMatrixUnit n 0 i)) eta = _
      rw [← map_mul]
      simp⟩
  have hvsum : (∑ i, ‖v i‖ ^ 2) ≤ 1 := by
    have hv := sum_norm_sq_map_limitMatrixUnit_star rho n xi
    rw [hxi] at hv
    simpa [v] using hv.le
  have hwsum : (∑ i, ‖w i‖ ^ 2) ≤ 1 := by
    have hw := sum_norm_sq_map_limitMatrixUnit_star rho n eta
    rw [heta] at hw
    simpa [w] using hw.le
  obtain ⟨u, hcomm, hpath, hmove⟩ := hmain v w hvsum hwsum (by
    intro i j
    change ‖inner ℂ (rho (limitMatrixUnit n 0 i) xi)
      (rho (limitMatrixUnit n 0 j) xi) -
      inner ℂ (rho (limitMatrixUnit n 0 i) eta)
        (rho (limitMatrixUnit n 0 j) eta)‖ < delta
    rw [show inner ℂ (rho (limitMatrixUnit n 0 i) xi)
          (rho (limitMatrixUnit n 0 j) xi) =
        Representation.vectorFunctional rho xi (limitMatrixUnit n i j) by
      simpa using Representation.inner_map_star_apply rho xi
        (limitMatrixUnit n i 0) (limitMatrixUnit n j 0)]
    rw [show inner ℂ (rho (limitMatrixUnit n 0 i) eta)
          (rho (limitMatrixUnit n 0 j) eta) =
        Representation.vectorFunctional rho eta (limitMatrixUnit n i j) by
      simpa using Representation.inner_map_star_apply rho eta
        (limitMatrixUnit n i 0) (limitMatrixUnit n j 0)]
    exact hstate i j)
  refine ⟨u, hcomm, hpath, ?_⟩
  have hxiDecomp :
      xi = ∑ i : Fin (2 ^ n),
        rho (limitMatrixUnit n i 0) (v i : H) := by
    calc
      xi = rho 1 xi := by simp
      _ = rho (∑ i : Fin (2 ^ n), limitMatrixUnit n i i) xi := by
        rw [sum_limitMatrixUnit_diag]
      _ = ∑ i : Fin (2 ^ n), rho (limitMatrixUnit n i i) xi := by
        rw [map_sum]
        let ev : (H →L[ℂ] H) →+ H :=
          { toFun := fun T => T xi
            map_zero' := by simp
            map_add' := by intro S T; simp }
        exact map_sum ev _ _
      _ = ∑ i : Fin (2 ^ n),
          rho (limitMatrixUnit n i 0) (v i : H) := by
        apply Finset.sum_congr rfl
        intro i _
        change rho (limitMatrixUnit n i i) xi =
          rho (limitMatrixUnit n i 0) (rho (limitMatrixUnit n 0 i) xi)
        rw [← mul_apply_eq_comp, ← map_mul]
        simp
  have hetaDecomp :
      eta = ∑ i : Fin (2 ^ n),
        rho (limitMatrixUnit n i 0) (w i : H) := by
    calc
      eta = rho 1 eta := by simp
      _ = rho (∑ i : Fin (2 ^ n), limitMatrixUnit n i i) eta := by
        rw [sum_limitMatrixUnit_diag]
      _ = ∑ i : Fin (2 ^ n), rho (limitMatrixUnit n i i) eta := by
        rw [map_sum]
        let ev : (H →L[ℂ] H) →+ H :=
          { toFun := fun T => T eta
            map_zero' := by simp
            map_add' := by intro S T; simp }
        exact map_sum ev _ _
      _ = ∑ i : Fin (2 ^ n),
          rho (limitMatrixUnit n i 0) (w i : H) := by
        apply Finset.sum_congr rfl
        intro i _
        change rho (limitMatrixUnit n i i) eta =
          rho (limitMatrixUnit n i 0) (rho (limitMatrixUnit n 0 i) eta)
        rw [← mul_apply_eq_comp, ← map_mul]
        simp
  have haction :
      rho (u : Limit) xi - eta =
        ∑ i : Fin (2 ^ n), rho (limitMatrixUnit n i 0)
          (rho (u : Limit) (v i : H) - (w i : H)) := by
    rw [hxiDecomp, hetaDecomp, map_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub]
    have hc := (hcomm (matrixUnit n i 0)).map rho
    have hcapp := congrArg (fun T : H →L[ℂ] H => T (v i : H)) hc.eq
    simpa [limitMatrixUnit, mul_apply_eq_comp] using hcapp.symm
  have hmatrixNorm (i : Fin (2 ^ n)) :
      ‖rho (limitMatrixUnit n i 0)‖ ≤ 1 := by
    have hsquare :
        ‖rho (limitMatrixUnit n i 0)‖ * ‖rho (limitMatrixUnit n i 0)‖ =
          ‖rho (limitMatrixUnit n 0 0)‖ := by
      rw [← CStarRing.norm_star_mul_self, ← map_star, ← map_mul]
      simp
    have hproj := IsStarProjection.norm_le (rho (limitMatrixUnit n 0 0))
      ((isStarProjection_limitMatrixUnit_zero_zero n).map rho)
    nlinarith [norm_nonneg (rho (limitMatrixUnit n i 0))]
  rw [haction]
  calc
    _ ≤ ∑ i : Fin (2 ^ n),
        ‖rho (limitMatrixUnit n i 0)
          (rho (u : Limit) (v i : H) - (w i : H))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (2 ^ n),
        ‖rho (u : Limit) (v i : H) - (w i : H)‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖rho (limitMatrixUnit n i 0)‖ *
            ‖rho (u : Limit) (v i : H) - (w i : H)‖ :=
          (rho (limitMatrixUnit n i 0)).le_opNorm _
        _ ≤ 1 * ‖rho (u : Limit) (v i : H) - (w i : H)‖ := by
          gcongr
          exact hmatrixNorm i
        _ = _ := one_mul _
    _ < ∑ _i : Fin (2 ^ n), tau / (2 ^ n : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      exact hmove i
    _ = tau := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
      norm_cast
set_option maxHeartbeats 800000 in
theorem exists_delta_stageCentral_unitary_apply_sub_norm_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n : ℕ) {tau : ℝ} (htau : 0 < tau) :
    ∃ delta > 0, ∀ (xi eta : H), ‖xi‖ = 1 → ‖eta‖ = 1 →
      (∀ i j : Fin (2 ^ n),
        ‖Representation.vectorFunctional rho xi (limitMatrixUnit n i j) -
          Representation.vectorFunctional rho eta (limitMatrixUnit n i j)‖ < delta) →
      ∃ u : unitary Limit,
        (∀ c : Stage n, Commute (ofStage n c) (u : Limit)) ∧
        ‖rho (u : Limit) xi - eta‖ < tau := by
  obtain ⟨delta, hdelta, hmain⟩ :=
    exists_delta_stageCentral_unitary_path_apply_sub_norm_lt
      rho hrho n htau
  refine ⟨delta, hdelta, ?_⟩
  intro xi eta hxi heta hstate
  obtain ⟨u, hcomm, -, hmove⟩ := hmain xi eta hxi heta hstate
  exact ⟨u, hcomm, hmove⟩
set_option maxHeartbeats 800000 in
theorem exists_delta_exact_unitary_path_apply_eq_and_stage_commutator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta > 0, ∀ (xi eta : H), ‖xi‖ = 1 → ‖eta‖ = 1 →
      (∀ i j : Fin (2 ^ n),
        ‖Representation.vectorFunctional rho xi (limitMatrixUnit n i j) -
          Representation.vectorFunctional rho eta (limitMatrixUnit n i j)‖ < delta) →
      ∃ u : unitary Limit,
        rho (u : Limit) xi = eta ∧
        ∃ p : Path 1 u, ∀ t c,
          ‖(p t : Limit) * ofStage n c - ofStage n c * (p t : Limit)‖ ≤
            epsilon * ‖ofStage n c‖ := by
  let epsilon0 : ℝ := min (epsilon / 2) 1
  have hepsilon0 : 0 < epsilon0 := by
    dsimp only [epsilon0]
    positivity
  obtain ⟨tau, htau, hsmall⟩ :=
    StarAlgHom.exists_unitary_apply_eq_and_norm_sub_one_lt
      rho hrho hepsilon0
  obtain ⟨delta, hdelta, hstage⟩ :=
    exists_delta_stageCentral_unitary_path_apply_sub_norm_lt rho hrho n htau
  refine ⟨delta, hdelta, ?_⟩
  intro xi eta hxi heta hstate
  obtain ⟨u0, hcentral, ⟨p0, hp0⟩, hclose⟩ :=
    hstage xi eta hxi heta hstate
  have hu0map : rho (u0 : Limit) ∈ unitary (H →L[ℂ] H) :=
    Unitary.map_mem rho u0.property
  have hzeta : ‖rho (u0 : Limit) xi‖ = 1 := by
    rw [(rho (u0 : Limit)).norm_map_of_mem_unitary hu0map, hxi]
  obtain ⟨v, hvapply, hvnorm⟩ :=
    hsmall (rho (u0 : Limit) xi) eta hzeta heta hclose
  have hvhalf : ‖(v : Limit) - 1‖ < epsilon / 2 :=
    hvnorm.trans_le (min_le_left _ _)
  have hvTwo : ‖(v : Limit) - 1‖ < 2 := by
    calc
      _ < 1 := hvnorm.trans_le (min_le_right _ _)
      _ < 2 := by norm_num
  let pv : Path (1 : unitary Limit) v := Unitary.path 1 v (by
    simpa using hvTwo)
  let u : unitary Limit := v * u0
  let q : Path u0 u :=
    { toFun := fun t => pv t * u0
      continuous_toFun := by fun_prop
      source' := by rw [pv.source]; simp
      target' := by rw [pv.target] }
  let p : Path 1 u := p0.trans q
  refine ⟨u, ?_, p, ?_⟩
  · change rho ((v : Limit) * (u0 : Limit)) xi = eta
    rw [map_mul, mul_apply_eq_comp, hvapply]
  · have hp0bound (t : Set.Icc (0 : ℝ) 1) (c : Stage n) :
        ‖(p0 t : Limit) * ofStage n c -
            ofStage n c * (p0 t : Limit)‖ ≤
          epsilon * ‖ofStage n c‖ := by
      rw [(hp0 t c).eq]
      simp only [sub_self, norm_zero]
      positivity
    have hqbound (t : Set.Icc (0 : ℝ) 1) (c : Stage n) :
        ‖(q t : Limit) * ofStage n c -
            ofStage n c * (q t : Limit)‖ ≤
          epsilon * ‖ofStage n c‖ := by
      have hpvnorm : ‖(pv t : Limit) - 1‖ ≤ ‖(v : Limit) - 1‖ := by
        have h := Unitary.norm_expUnitary_smul_argSelfAdjoint_sub_one_le
          v t.2 hvTwo
        simpa [pv, Unitary.path] using h
      have hcommEq :
          (q t : Limit) * ofStage n c - ofStage n c * (q t : Limit) =
            (((pv t : Limit) - 1) * ofStage n c -
              ofStage n c * ((pv t : Limit) - 1)) * (u0 : Limit) := by
        change (((pv t : unitary Limit) * u0 : unitary Limit) : Limit) *
            ofStage n c - ofStage n c *
              ((((pv t : unitary Limit) * u0 : unitary Limit) : Limit)) = _
        simp only [Submonoid.coe_mul]
        noncomm_ring [(hcentral c).eq]
      rw [hcommEq, CStarRing.norm_mul_coe_unitary]
      calc
        _ ≤ ‖((pv t : Limit) - 1) * ofStage n c‖ +
            ‖ofStage n c * ((pv t : Limit) - 1)‖ := norm_sub_le _ _
        _ ≤ ‖(pv t : Limit) - 1‖ * ‖ofStage n c‖ +
            ‖ofStage n c‖ * ‖(pv t : Limit) - 1‖ := by
          exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖(pv t : Limit) - 1‖ * ‖ofStage n c‖ := by ring
        _ ≤ 2 * ‖(v : Limit) - 1‖ * ‖ofStage n c‖ := by
          gcongr
        _ ≤ epsilon * ‖ofStage n c‖ := by
          have hmul := mul_le_mul_of_nonneg_right hvhalf.le
            (norm_nonneg (ofStage n c))
          nlinarith
    intro t c
    have ht : p t ∈ Set.range p0 ∪ Set.range q := by
      rw [← Path.trans_range]
      exact ⟨t, rfl⟩
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [show p t = p0 s by exact hs.symm]
      exact hp0bound s c
    · rw [show p t = q s by exact hs.symm]
      exact hqbound s c
set_option maxHeartbeats 800000 in
theorem exists_delta_exact_unitary_apply_eq_and_stage_commutator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (n : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta > 0, ∀ (xi eta : H), ‖xi‖ = 1 → ‖eta‖ = 1 →
      (∀ i j : Fin (2 ^ n),
        ‖Representation.vectorFunctional rho xi (limitMatrixUnit n i j) -
          Representation.vectorFunctional rho eta (limitMatrixUnit n i j)‖ < delta) →
      ∃ u : unitary Limit,
        rho (u : Limit) xi = eta ∧
        ∀ c : Stage n,
          ‖(u : Limit) * ofStage n c - ofStage n c * (u : Limit)‖ ≤
            epsilon * ‖ofStage n c‖ := by
  obtain ⟨delta, hdelta, hmain⟩ :=
    exists_delta_exact_unitary_path_apply_eq_and_stage_commutator
      rho hrho n hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro xi eta hxi heta hstate
  obtain ⟨u, huapply, p, hp⟩ := hmain xi eta hxi heta hstate
  refine ⟨u, huapply, ?_⟩
  intro c
  have h := hp (1 : Set.Icc (0 : ℝ) 1) c
  simpa only [p.target] using h
set_option maxHeartbeats 800000 in
theorem exists_stageTests_exact_unitary_path_apply_eq_and_conjugate_sub_norm_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ n, ∃ delta > 0, ∀ (xi eta : H), ‖xi‖ = 1 → ‖eta‖ = 1 →
      (∀ i j : Fin (2 ^ n),
        ‖Representation.vectorFunctional rho xi (limitMatrixUnit n i j) -
          Representation.vectorFunctional rho eta (limitMatrixUnit n i j)‖ < delta) →
      ∃ u : unitary Limit,
        rho (u : Limit) xi = eta ∧
        ∃ p : Path 1 u, ∀ t, ∀ a ∈ F,
          ‖(p t : Limit) * a * star (p t : Limit) - a‖ < epsilon ∧
          ‖star (p t : Limit) * a * (p t : Limit) - a‖ < epsilon := by
  classical
  let M : ℝ := (∑ a ∈ F, ‖a‖) + epsilon / 8 + 1
  have hsum : 0 ≤ ∑ a ∈ F, ‖a‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hM : 0 < M := by
    dsimp only [M]
    linarith
  obtain ⟨n, hn⟩ := exists_common_stage_approx F
    (show 0 < epsilon / 8 by positivity)
  let gamma : ℝ := epsilon / (4 * M)
  have hgamma : 0 < gamma := by
    dsimp only [gamma]
    positivity
  obtain ⟨delta, hdelta, hlocal⟩ :=
    exists_delta_exact_unitary_path_apply_eq_and_stage_commutator
      rho hrho n hgamma
  refine ⟨n, delta, hdelta, ?_⟩
  intro xi eta hxi heta hstate
  obtain ⟨u, huapply, p, hcomm⟩ := hlocal xi eta hxi heta hstate
  refine ⟨u, huapply, p, ?_⟩
  intro t a ha
  let ut : unitary Limit := p t
  obtain ⟨c, hc⟩ := hn a ha
  have haSum : ‖a‖ ≤ ∑ x ∈ F, ‖x‖ :=
    Finset.single_le_sum (fun x _ => norm_nonneg x) ha
  have hcM : ‖ofStage n c‖ < M := by
    calc
      ‖ofStage n c‖ = ‖a - (a - ofStage n c)‖ := by
        congr 1
        module
      _ ≤ ‖a‖ + ‖a - ofStage n c‖ := norm_sub_le _ _
      _ < ‖a‖ + epsilon / 8 := by linarith
      _ ≤ (∑ x ∈ F, ‖x‖) + epsilon / 8 := by
        simpa only [add_comm] using add_le_add_right haSum (epsilon / 8)
      _ < M := by dsimp only [M]; linarith
  have hgammaM : gamma * ‖ofStage n c‖ < epsilon / 4 := by
    calc
      _ < gamma * M := mul_lt_mul_of_pos_left hcM hgamma
      _ = epsilon / 4 := by
        dsimp only [gamma]
        field_simp
  have hcommA :
      ‖(ut : Limit) * a - a * (ut : Limit)‖ < epsilon := by
    have hdecomp :
        (ut : Limit) * a - a * (ut : Limit) =
          (ut : Limit) * (a - ofStage n c) +
            ((ut : Limit) * ofStage n c - ofStage n c * (ut : Limit)) +
              (ofStage n c - a) * (ut : Limit) := by noncomm_ring
    rw [hdecomp]
    calc
      _ ≤ ‖(ut : Limit) * (a - ofStage n c)‖ +
          ‖(ut : Limit) * ofStage n c - ofStage n c * (ut : Limit)‖ +
            ‖(ofStage n c - a) * (ut : Limit)‖ := by
        exact (norm_add_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)
      _ = ‖a - ofStage n c‖ +
          ‖(ut : Limit) * ofStage n c - ofStage n c * (ut : Limit)‖ +
            ‖ofStage n c - a‖ := by
        rw [CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary]
      _ ≤ ‖a - ofStage n c‖ + gamma * ‖ofStage n c‖ +
            ‖ofStage n c - a‖ := by
        gcongr
        exact hcomm t c
      _ < epsilon := by
        rw [norm_sub_rev (ofStage n c) a]
        nlinarith
  have hconj :
      (ut : Limit) * a * star (ut : Limit) - a =
        ((ut : Limit) * a - a * (ut : Limit)) * star (ut : Limit) := by
    symm
    calc
        ((ut : Limit) * a - a * (ut : Limit)) * star (ut : Limit) =
          ((ut : Limit) * a) * star (ut : Limit) -
            (a * (ut : Limit)) * star (ut : Limit) := sub_mul _ _ _
      _ = (ut : Limit) * a * star (ut : Limit) - a := by
        have huunit : (ut : Limit) * star (ut : Limit) = 1 :=
          Unitary.mul_star_self_of_mem ut.property
        rw [mul_assoc a (ut : Limit) (star (ut : Limit)), huunit, mul_one]
  constructor
  · rw [hconj]
    have hstar : star (ut : Limit) = ((star ut : unitary Limit) : Limit) := rfl
    rw [hstar, CStarRing.norm_mul_coe_unitary]
    exact hcommA
  · have hconjInv :
        star (ut : Limit) * a * (ut : Limit) - a =
          star (ut : Limit) * (a * (ut : Limit) - (ut : Limit) * a) := by
      have huunit : star (ut : Limit) * (ut : Limit) = 1 :=
        Unitary.star_mul_self_of_mem ut.property
      symm
      calc
        star (ut : Limit) * (a * (ut : Limit) - (ut : Limit) * a) =
            star (ut : Limit) * (a * (ut : Limit)) -
              star (ut : Limit) * ((ut : Limit) * a) := mul_sub _ _ _
        _ = (star (ut : Limit) * a) * (ut : Limit) -
              (star (ut : Limit) * (ut : Limit)) * a := by
            rw [mul_assoc, mul_assoc]
        _ = star (ut : Limit) * a * (ut : Limit) - a := by
            rw [huunit, one_mul]
    rw [hconjInv]
    have hstar : star (ut : Limit) = ((star ut : unitary Limit) : Limit) := rfl
    rw [hstar, CStarRing.norm_coe_unitary_mul]
    rw [show a * (ut : Limit) - (ut : Limit) * a =
        -((ut : Limit) * a - a * (ut : Limit)) by module, norm_neg]
    exact hcommA
set_option maxHeartbeats 800000 in
theorem exists_stageTests_exact_unitary_apply_eq_and_conjugate_sub_norm_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ n, ∃ delta > 0, ∀ (xi eta : H), ‖xi‖ = 1 → ‖eta‖ = 1 →
      (∀ i j : Fin (2 ^ n),
        ‖Representation.vectorFunctional rho xi (limitMatrixUnit n i j) -
          Representation.vectorFunctional rho eta (limitMatrixUnit n i j)‖ < delta) →
      ∃ u : unitary Limit,
        rho (u : Limit) xi = eta ∧
        ∀ a ∈ F,
          ‖(u : Limit) * a * star (u : Limit) - a‖ < epsilon ∧
          ‖star (u : Limit) * a * (u : Limit) - a‖ < epsilon := by
  obtain ⟨n, delta, hdelta, hmain⟩ :=
    exists_stageTests_exact_unitary_path_apply_eq_and_conjugate_sub_norm_lt
      rho hrho F hepsilon
  refine ⟨n, delta, hdelta, ?_⟩
  intro xi eta hxi heta hstate
  obtain ⟨u, huapply, p, hp⟩ := hmain xi eta hxi heta hstate
  refine ⟨u, huapply, ?_⟩
  intro a ha
  have h := hp (1 : Set.Icc (0 : ℝ) 1) a ha
  simpa only [p.target] using h
end MX.C.CAR_H1
end
end
section
noncomputable section
open MX.A
namespace MX.C.CAR_H1
set_option maxHeartbeats 800000 in
theorem exists_stageTests_crossRepresentation_path_approx
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ n, ∃ delta > 0,
      ∀ {K : Type*}
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (sigma : Representation Limit K) (xi : H) (eta : K),
      ‖xi‖ = 1 → ‖eta‖ = 1 →
      (∀ i j : Fin (2 ^ n),
        ‖Representation.vectorFunctional rho xi (limitMatrixUnit n i j) -
          Representation.vectorFunctional sigma eta (limitMatrixUnit n i j)‖ < delta) →
      ∀ (F' : Finset Limit) (epsilon' : ℝ), 0 < epsilon' →
        ∃ u : unitary Limit,
          ∃ p : Path 1 u,
          (∀ t, ∀ a ∈ F,
            ‖(p t : Limit) * a * star (p t : Limit) - a‖ < epsilon ∧
            ‖star (p t : Limit) * a * (p t : Limit) - a‖ < epsilon) ∧
          ∀ a ∈ F',
            ‖Representation.vectorFunctional rho (rho (u : Limit) xi) a -
              Representation.vectorFunctional sigma eta a‖ < epsilon' := by
  classical
  obtain ⟨n, delta, hdelta, hlocal⟩ :=
    exists_stageTests_exact_unitary_path_apply_eq_and_conjugate_sub_norm_lt
      rho hrho F hepsilon
  refine ⟨n, delta, hdelta, ?_⟩
  intro K _ _ _ sigma xi eta hxi heta hstate F' epsilon' hepsilon'
  obtain ⟨m, hm⟩ := exists_common_stage_approx F'
    (show 0 < epsilon' / 3 by positivity)
  let N : ℕ := max n m
  have hnN : n ≤ N := le_max_left n m
  have hmN : m ≤ N := le_max_right n m
  obtain ⟨zeta, hzeta, hzstage⟩ :=
    exists_unitVector_vectorFunctional_eq_on_stage rho
      ((Representation.isIrreducible_iff_starAlgHom rho).mpr hrho)
      sigma N eta heta
  have hzmatrix (i j : Fin (2 ^ n)) :
      Representation.vectorFunctional rho zeta (limitMatrixUnit n i j) =
        Representation.vectorFunctional sigma eta (limitMatrixUnit n i j) := by
    have h := hzstage (embed n N hnN (matrixUnit n i j))
    simpa only [ofStage_embed, limitMatrixUnit] using h
  obtain ⟨u, huapply, p, huprotect⟩ := hlocal xi zeta hxi hzeta (by
    intro i j
    rw [hzmatrix i j]
    exact hstate i j)
  refine ⟨u, p, huprotect, ?_⟩
  intro a ha
  obtain ⟨c, hc⟩ := hm a ha
  let d : Limit := ofStage N (embed m N hmN c)
  have hd : d = ofStage m c := by
    dsimp only [d]
    rw [ofStage_embed]
  have htarget :
      Representation.vectorFunctional rho zeta d =
        Representation.vectorFunctional sigma eta d := by
    dsimp only [d]
    exact hzstage (embed m N hmN c)
  rw [huapply]
  have hdecomp :
      Representation.vectorFunctional rho zeta a -
          Representation.vectorFunctional sigma eta a =
        Representation.vectorFunctional rho zeta (a - d) +
          Representation.vectorFunctional sigma eta (d - a) := by
    rw [map_sub, map_sub, htarget]
    ring
  rw [hdecomp]
  calc
    _ ≤ ‖Representation.vectorFunctional rho zeta (a - d)‖ +
        ‖Representation.vectorFunctional sigma eta (d - a)‖ := norm_add_le _ _
    _ ≤ ‖a - d‖ + ‖d - a‖ := by
      exact add_le_add
        (Representation.norm_vectorFunctional_apply_le rho hzeta (a - d))
        (Representation.norm_vectorFunctional_apply_le sigma heta (d - a))
    _ = 2 * ‖a - d‖ := by rw [norm_sub_rev d a]; ring
    _ < epsilon' := by
      rw [hd]
      linarith
set_option maxHeartbeats 800000 in
theorem exists_stageTests_crossRepresentation_approx
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ n, ∃ delta > 0,
      ∀ {K : Type*}
        [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (sigma : Representation Limit K) (xi : H) (eta : K),
      ‖xi‖ = 1 → ‖eta‖ = 1 →
      (∀ i j : Fin (2 ^ n),
        ‖Representation.vectorFunctional rho xi (limitMatrixUnit n i j) -
          Representation.vectorFunctional sigma eta (limitMatrixUnit n i j)‖ < delta) →
      ∀ (F' : Finset Limit) (epsilon' : ℝ), 0 < epsilon' →
        ∃ u : unitary Limit,
          (∀ a ∈ F,
            ‖(u : Limit) * a * star (u : Limit) - a‖ < epsilon ∧
            ‖star (u : Limit) * a * (u : Limit) - a‖ < epsilon) ∧
          ∀ a ∈ F',
            ‖Representation.vectorFunctional rho (rho (u : Limit) xi) a -
              Representation.vectorFunctional sigma eta a‖ < epsilon' := by
  obtain ⟨n, delta, hdelta, hmain⟩ :=
    exists_stageTests_crossRepresentation_path_approx rho hrho F hepsilon
  refine ⟨n, delta, hdelta, ?_⟩
  intro K _ _ _ sigma xi eta hxi heta hstate F' epsilon' hepsilon'
  obtain ⟨u, p, hprotect, happrox⟩ :=
    hmain sigma xi eta hxi heta hstate F' epsilon' hepsilon'
  refine ⟨u, ?_, happrox⟩
  intro a ha
  simpa only [p.target] using hprotect (1 : Set.Icc (0 : ℝ) 1) a ha
set_option maxHeartbeats 800000 in
theorem exists_unitary_crossRepresentation_path_approx
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (xi : H) (eta : K)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ u : unitary Limit, ∃ p : Path 1 u, ∀ a ∈ F,
      ‖Representation.vectorFunctional rho (rho (u : Limit) xi) a -
        Representation.vectorFunctional sigma eta a‖ < epsilon := by
  classical
  obtain ⟨m, hm⟩ := exists_common_stage_approx F
    (show 0 < epsilon / 3 by positivity)
  obtain ⟨zeta, hzeta, hzstage⟩ :=
    exists_unitVector_vectorFunctional_eq_on_stage rho
      ((Representation.isIrreducible_iff_starAlgHom rho).mpr hrho)
      sigma m eta heta
  obtain ⟨delta, hdelta, htrans⟩ :=
    exists_delta_exact_unitary_path_apply_eq_and_stage_commutator
      rho hrho 0 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨u, huapply, p, _⟩ := htrans xi zeta hxi hzeta (by
    intro i j
    have hunit : limitMatrixUnit 0 (0 : Fin (2 ^ 0)) (0 : Fin (2 ^ 0)) = 1 := by
      simpa using sum_limitMatrixUnit_diag 0
    have hij : limitMatrixUnit 0 i j = 1 := by
      rw [← hunit]
      congr <;> apply Fin.ext <;> simp
    rw [hij, Representation.vectorFunctional_one rho hxi,
      Representation.vectorFunctional_one rho hzeta, sub_self, norm_zero]
    exact hdelta)
  refine ⟨u, p, ?_⟩
  intro a ha
  obtain ⟨c, hc⟩ := hm a ha
  have htarget := hzstage c
  rw [huapply]
  have hdecomp :
      Representation.vectorFunctional rho zeta a -
          Representation.vectorFunctional sigma eta a =
        Representation.vectorFunctional rho zeta (a - ofStage m c) +
          Representation.vectorFunctional sigma eta (ofStage m c - a) := by
    rw [map_sub, map_sub, htarget]
    ring
  rw [hdecomp]
  calc
    _ ≤ ‖Representation.vectorFunctional rho zeta (a - ofStage m c)‖ +
        ‖Representation.vectorFunctional sigma eta (ofStage m c - a)‖ :=
      norm_add_le _ _
    _ ≤ ‖a - ofStage m c‖ + ‖ofStage m c - a‖ := by
      exact add_le_add
        (Representation.norm_vectorFunctional_apply_le rho hzeta _)
        (Representation.norm_vectorFunctional_apply_le sigma heta _)
    _ = 2 * ‖a - ofStage m c‖ := by
      rw [norm_sub_rev (ofStage m c) a]
      ring
    _ < epsilon := by linarith
set_option maxHeartbeats 800000 in
theorem exists_unitary_crossRepresentation_approx
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (xi : H) (eta : K)
    (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ u : unitary Limit, ∀ a ∈ F,
      ‖Representation.vectorFunctional rho (rho (u : Limit) xi) a -
        Representation.vectorFunctional sigma eta a‖ < epsilon := by
  obtain ⟨u, -, happrox⟩ := exists_unitary_crossRepresentation_path_approx
    rho hrho sigma xi eta hxi heta F hepsilon
  exact ⟨u, happrox⟩
set_option maxHeartbeats 800000 in
theorem exists_stageTests_pureState_path_approx
    (phi : Limit →L[ℂ] ℂ) (hphi : MX.C.IsPureState Limit phi)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ n, ∃ delta > 0,
      ∀ (psi : Limit →L[ℂ] ℂ), MX.C.IsPureState Limit psi →
      (∀ i j : Fin (2 ^ n),
        ‖phi (limitMatrixUnit n i j) - psi (limitMatrixUnit n i j)‖ < delta) →
      ∀ (F' : Finset Limit) (epsilon' : ℝ), 0 < epsilon' →
        ∃ u : unitary Limit,
          ∃ p : Path 1 u,
          (∀ t, ∀ a ∈ F,
            ‖star (p t : Limit) * a * (p t : Limit) - a‖ < epsilon) ∧
          ∀ a ∈ F',
            ‖phi (star (u : Limit) * a * (u : Limit)) - psi a‖ < epsilon' := by
  have hphiState : phi ∈ stateSpace Limit := extremePoints_subset hphi
  let fphi := positiveLinearMapOfMemStateSpace phi hphiState
  let rho : Representation Limit fphi.GNS := fphi.gnsStarAlgHom
  let xi : fphi.GNS := fphi.gnsCyclicVector
  have hxi : ‖xi‖ = 1 := by
    change ‖stateGNSVector phi hphiState‖ = 1
    exact norm_stateGNSVector phi hphiState
  letI : Nontrivial fphi.GNS := by
    apply nontrivial_of_ne xi 0
    intro hzero
    have hnorm := congrArg norm hzero
    rw [hxi, norm_zero] at hnorm
    norm_num at hnorm
  have hrho : StarAlgHom.IsIrreducible rho := by
    simpa [rho, fphi] using
      isIrreducible_pureState_gnsStarAlgHom phi hphiState hphi
  have hphiVF : Representation.vectorFunctional rho xi = phi := by
    apply ContinuousLinearMap.ext
    intro a
    rw [Representation.vectorFunctional_apply]
    change inner ℂ (stateGNSVector phi hphiState)
      ((positiveLinearMapOfMemStateSpace phi hphiState).gnsStarAlgHom a
        (stateGNSVector phi hphiState)) = phi a
    exact inner_gnsStarAlgHom_stateGNSVector phi hphiState a
  obtain ⟨n, delta, hdelta, hcross⟩ :=
    exists_stageTests_crossRepresentation_path_approx rho hrho F hepsilon
  refine ⟨n, delta, hdelta, ?_⟩
  intro psi hpsi hstate F' epsilon' hepsilon'
  have hpsiState : psi ∈ stateSpace Limit := extremePoints_subset hpsi
  let fpsi := positiveLinearMapOfMemStateSpace psi hpsiState
  let sigma : Representation Limit fpsi.GNS := fpsi.gnsStarAlgHom
  let eta : fpsi.GNS := fpsi.gnsCyclicVector
  have heta : ‖eta‖ = 1 := by
    change ‖stateGNSVector psi hpsiState‖ = 1
    exact norm_stateGNSVector psi hpsiState
  have hpsiVF : Representation.vectorFunctional sigma eta = psi := by
    apply ContinuousLinearMap.ext
    intro a
    rw [Representation.vectorFunctional_apply]
    change inner ℂ (stateGNSVector psi hpsiState)
      ((positiveLinearMapOfMemStateSpace psi hpsiState).gnsStarAlgHom a
        (stateGNSVector psi hpsiState)) = psi a
    exact inner_gnsStarAlgHom_stateGNSVector psi hpsiState a
  obtain ⟨u, p, hprotect, happrox⟩ :=
    hcross sigma xi eta hxi heta (by
      intro i j
      rw [hphiVF, hpsiVF]
      exact hstate i j) F' epsilon' hepsilon'
  refine ⟨u, p, (fun t a ha => (hprotect t a ha).2), ?_⟩
  intro a ha
  have h := happrox a ha
  rw [Representation.vectorFunctional_map_apply, hphiVF, hpsiVF] at h
  exact h
set_option maxHeartbeats 800000 in
theorem exists_stageTests_pureState_approx
    (phi : Limit →L[ℂ] ℂ) (hphi : MX.C.IsPureState Limit phi)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ n, ∃ delta > 0,
      ∀ (psi : Limit →L[ℂ] ℂ), MX.C.IsPureState Limit psi →
      (∀ i j : Fin (2 ^ n),
        ‖phi (limitMatrixUnit n i j) - psi (limitMatrixUnit n i j)‖ < delta) →
      ∀ (F' : Finset Limit) (epsilon' : ℝ), 0 < epsilon' →
        ∃ u : unitary Limit,
          (∀ a ∈ F,
            ‖star (u : Limit) * a * (u : Limit) - a‖ < epsilon) ∧
          ∀ a ∈ F',
            ‖phi (star (u : Limit) * a * (u : Limit)) - psi a‖ < epsilon' := by
  obtain ⟨n, delta, hdelta, hmain⟩ :=
    exists_stageTests_pureState_path_approx phi hphi F hepsilon
  refine ⟨n, delta, hdelta, ?_⟩
  intro psi hpsi hstate F' epsilon' hepsilon'
  obtain ⟨u, p, hprotect, happrox⟩ :=
    hmain psi hpsi hstate F' epsilon' hepsilon'
  refine ⟨u, ?_, happrox⟩
  intro a ha
  simpa only [p.target] using hprotect (1 : Set.Icc (0 : ℝ) 1) a ha
set_option maxHeartbeats 800000 in
theorem exists_unitary_pureState_path_approx
    (phi psi : Limit →L[ℂ] ℂ)
    (hphi : MX.C.IsPureState Limit phi) (hpsi : MX.C.IsPureState Limit psi)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ u : unitary Limit, ∃ p : Path 1 u, ∀ a ∈ F,
      ‖phi (star (u : Limit) * a * (u : Limit)) - psi a‖ < epsilon := by
  have hphiState : phi ∈ stateSpace Limit := extremePoints_subset hphi
  let fphi := positiveLinearMapOfMemStateSpace phi hphiState
  let rho : Representation Limit fphi.GNS := fphi.gnsStarAlgHom
  let xi : fphi.GNS := fphi.gnsCyclicVector
  have hxi : ‖xi‖ = 1 := by
    change ‖stateGNSVector phi hphiState‖ = 1
    exact norm_stateGNSVector phi hphiState
  letI : Nontrivial fphi.GNS := by
    apply nontrivial_of_ne xi 0
    intro hzero
    have hnorm := congrArg norm hzero
    rw [hxi, norm_zero] at hnorm
    norm_num at hnorm
  have hrho : StarAlgHom.IsIrreducible rho := by
    simpa [rho, fphi] using
      isIrreducible_pureState_gnsStarAlgHom phi hphiState hphi
  have hphiVF : Representation.vectorFunctional rho xi = phi := by
    apply ContinuousLinearMap.ext
    intro a
    rw [Representation.vectorFunctional_apply]
    change inner ℂ (stateGNSVector phi hphiState)
      ((positiveLinearMapOfMemStateSpace phi hphiState).gnsStarAlgHom a
        (stateGNSVector phi hphiState)) = phi a
    exact inner_gnsStarAlgHom_stateGNSVector phi hphiState a
  have hpsiState : psi ∈ stateSpace Limit := extremePoints_subset hpsi
  let fpsi := positiveLinearMapOfMemStateSpace psi hpsiState
  let sigma : Representation Limit fpsi.GNS := fpsi.gnsStarAlgHom
  let eta : fpsi.GNS := fpsi.gnsCyclicVector
  have heta : ‖eta‖ = 1 := by
    change ‖stateGNSVector psi hpsiState‖ = 1
    exact norm_stateGNSVector psi hpsiState
  have hpsiVF : Representation.vectorFunctional sigma eta = psi := by
    apply ContinuousLinearMap.ext
    intro a
    rw [Representation.vectorFunctional_apply]
    change inner ℂ (stateGNSVector psi hpsiState)
      ((positiveLinearMapOfMemStateSpace psi hpsiState).gnsStarAlgHom a
        (stateGNSVector psi hpsiState)) = psi a
    exact inner_gnsStarAlgHom_stateGNSVector psi hpsiState a
  obtain ⟨u, p, hu⟩ := exists_unitary_crossRepresentation_path_approx
    rho hrho sigma xi eta hxi heta F hepsilon
  refine ⟨u, p, ?_⟩
  intro a ha
  have h := hu a ha
  rw [Representation.vectorFunctional_map_apply, hphiVF, hpsiVF] at h
  exact h
set_option maxHeartbeats 800000 in
theorem exists_unitary_pureState_approx
    (phi psi : Limit →L[ℂ] ℂ)
    (hphi : MX.C.IsPureState Limit phi) (hpsi : MX.C.IsPureState Limit psi)
    (F : Finset Limit) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ u : unitary Limit, ∀ a ∈ F,
      ‖phi (star (u : Limit) * a * (u : Limit)) - psi a‖ < epsilon := by
  obtain ⟨u, -, happrox⟩ :=
    exists_unitary_pureState_path_approx phi psi hphi hpsi F hepsilon
  exact ⟨u, happrox⟩
end MX.C.CAR_H1
end
end
section
noncomputable section
open Filter MX.A TopologicalSpace
namespace MX.C.CAR_H1
noncomputable def transportDense : ℕ → Limit := denseSeq Limit
theorem denseRange_transportDense : DenseRange transportDense :=
  denseRange_denseSeq Limit
noncomputable def densePrefix (n : ℕ) : Finset Limit :=
  by classical exact (Finset.range (n + 1)).image transportDense
noncomputable def innerAt (u : unitary Limit) : StarAlgEquiv ℂ Limit Limit :=
  Unitary.conjStarAlgAut ℂ Limit (star u)
noncomputable def protectedPrefix (u : unitary Limit) (n : ℕ) : Finset Limit :=
  by classical exact densePrefix n ∪ (densePrefix n).image (innerAt u).symm
noncomputable def stageTests (n : ℕ) : Finset Limit :=
  by
    classical
    exact (Finset.univ.product Finset.univ).image
      (fun ij : Fin (2 ^ n) × Fin (2 ^ n) => limitMatrixUnit n ij.1 ij.2)
def transportBudget (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
theorem transportBudget_pos (n : ℕ) : 0 < transportBudget n := by
  norm_num [transportBudget]
theorem summable_transportBudget : Summable transportBudget := by
  change Summable fun n : ℕ => (1 / 2 : ℝ) ^ n
  exact summable_geometric_of_norm_lt_one (by norm_num)
theorem mem_densePrefix {j n : ℕ} (hjn : j ≤ n) :
    transportDense j ∈ densePrefix n := by
  classical
  simp only [densePrefix]
  apply Finset.mem_image.mpr
  exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjn), rfl⟩
theorem mem_protectedPrefix {u : unitary Limit} {j n : ℕ} (hjn : j ≤ n) :
    transportDense j ∈ protectedPrefix u n :=
  by
    classical
    exact Finset.mem_union_left _ (mem_densePrefix hjn)
theorem mem_symm_protectedPrefix {u : unitary Limit} {j n : ℕ} (hjn : j ≤ n) :
    (innerAt u).symm (transportDense j) ∈ protectedPrefix u n := by
  classical
  simp only [protectedPrefix]
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨transportDense j, mem_densePrefix hjn, rfl⟩
theorem mem_stageTests (n : ℕ) (i j : Fin (2 ^ n)) :
    limitMatrixUnit n i j ∈ stageTests n := by
  classical
  simp only [stageTests]
  apply Finset.mem_image.mpr
  exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
structure AlternatingState
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (sigma : Representation Limit K)
    (xi : H) (eta : K) (step : ℕ) where
  left : unitary Limit
  right : unitary Limit
  leftPath : Path 1 left
  rightPath : Path 1 right
  move : ∀ (F' : Finset Limit) (epsilon' : ℝ), 0 < epsilon' →
    ∃ u : unitary Limit,
      ∃ p : Path 1 u,
      (∀ t, ∀ a ∈ protectedPrefix left step,
        ‖(p t : Limit) * a * star (p t : Limit) - a‖ < transportBudget step ∧
        ‖star (p t : Limit) * a * (p t : Limit) - a‖ < transportBudget step) ∧
      ∀ a ∈ F',
        ‖Representation.vectorFunctional rho
              (rho (u : Limit) (rho (left : Limit) xi)) a -
          Representation.vectorFunctional sigma (sigma (right : Limit) eta) a‖ < epsilon'
structure AlternatingTransition
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (sigma : Representation Limit K)
    (xi : H) (eta : K) {step : ℕ}
    (s : AlternatingState rho sigma xi eta step) where
  leftCorrection : unitary Limit
  rightCorrection : unitary Limit
  leftCorrectionPath : Path 1 leftCorrection
  rightCorrectionPath : Path 1 rightCorrection
  next : AlternatingState rho sigma xi eta (step + 1)
  next_left : next.left = leftCorrection * s.left
  next_right : next.right = rightCorrection * s.right
  left_small : ∀ t, ∀ a ∈ protectedPrefix s.left step,
    ‖( leftCorrectionPath t : Limit) * a * star (leftCorrectionPath t : Limit) - a‖ <
        transportBudget step ∧
    ‖star (leftCorrectionPath t : Limit) * a * (leftCorrectionPath t : Limit) - a‖ <
        transportBudget step
  right_small : ∀ t, ∀ a ∈ protectedPrefix s.right step,
    ‖( rightCorrectionPath t : Limit) * a * star (rightCorrectionPath t : Limit) - a‖ <
        transportBudget step ∧
    ‖star (rightCorrectionPath t : Limit) * a * (rightCorrectionPath t : Limit) - a‖ <
        transportBudget step
  state_small : ∀ j, j ≤ step →
    ‖Representation.vectorFunctional rho
          (rho (next.left : Limit) xi) ((innerAt s.right).symm (transportDense j)) -
      Representation.vectorFunctional sigma
          (sigma (s.right : Limit) eta) ((innerAt s.right).symm (transportDense j))‖ <
        transportBudget step
set_option maxHeartbeats 1600000 in
theorem nonempty_transition
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (hsigma : StarAlgHom.IsIrreducible sigma)
    (xi : H) (eta : K) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    {step : ℕ} (s : AlternatingState rho sigma xi eta step) :
    Nonempty (AlternatingTransition rho sigma xi eta s) := by
  classical
  have hleftUnit : ‖rho (s.left : Limit) xi‖ = 1 := by
    rw [(rho (s.left : Limit)).norm_map_of_mem_unitary
      (Unitary.map_mem rho s.left.property), hxi]
  have hrightUnit : ‖sigma (s.right : Limit) eta‖ = 1 := by
    rw [(sigma (s.right : Limit)).norm_map_of_mem_unitary
      (Unitary.map_mem sigma s.right.property), heta]
  obtain ⟨nb, db, hdb, hB⟩ :=
    exists_stageTests_crossRepresentation_path_approx sigma hsigma
      (protectedPrefix s.right step) (transportBudget_pos step)
  let requestLeft : Finset Limit :=
    stageTests nb ∪ (densePrefix step).image (innerAt s.right).symm
  have hmin : 0 < min db (transportBudget step) := lt_min hdb (transportBudget_pos step)
  obtain ⟨u, pu, husmall, huapprox⟩ := s.move requestLeft _ hmin
  let left' : unitary Limit := u * s.left
  let leftSegment : Path s.left left' :=
    { toFun := fun t => pu t * s.left
      continuous_toFun := by fun_prop
      source' := by rw [pu.source]; simp
      target' := by rw [pu.target] }
  let leftPath' : Path 1 left' := s.leftPath.trans leftSegment
  have hleft'Unit : ‖rho (left' : Limit) xi‖ = 1 := by
    rw [(rho (left' : Limit)).norm_map_of_mem_unitary
      (Unitary.map_mem rho left'.property), hxi]
  obtain ⟨na, da, hda, hA⟩ :=
    exists_stageTests_crossRepresentation_path_approx rho hrho
      (protectedPrefix left' (step + 1)) (transportBudget_pos (step + 1))
  have hBclose : ∀ i j : Fin (2 ^ nb),
      ‖Representation.vectorFunctional sigma (sigma (s.right : Limit) eta)
            (limitMatrixUnit nb i j) -
        Representation.vectorFunctional rho (rho (left' : Limit) xi)
            (limitMatrixUnit nb i j)‖ < db := by
    intro i j
    have h := huapprox (limitMatrixUnit nb i j)
      (Finset.mem_union_left _ (mem_stageTests nb i j))
    have hsimp : rho (u : Limit) (rho (s.left : Limit) xi) =
        rho (left' : Limit) xi := by
      change rho (u : Limit) (rho (s.left : Limit) xi) =
        rho ((u : Limit) * (s.left : Limit)) xi
      rw [map_mul, mul_apply_eq_comp]
    rw [hsimp, norm_sub_rev] at h
    exact lt_of_lt_of_le h (min_le_left _ _)
  obtain ⟨v, pv, hvsmall, hvapprox⟩ :=
    hB rho (sigma (s.right : Limit) eta) (rho (left' : Limit) xi)
      hrightUnit hleft'Unit hBclose (stageTests na) da hda
  let right' : unitary Limit := v * s.right
  let rightSegment : Path s.right right' :=
    { toFun := fun t => pv t * s.right
      continuous_toFun := by fun_prop
      source' := by rw [pv.source]; simp
      target' := by rw [pv.target] }
  let rightPath' : Path 1 right' := s.rightPath.trans rightSegment
  have hright'Unit : ‖sigma (right' : Limit) eta‖ = 1 := by
    rw [(sigma (right' : Limit)).norm_map_of_mem_unitary
      (Unitary.map_mem sigma right'.property), heta]
  have hAclose : ∀ i j : Fin (2 ^ na),
      ‖Representation.vectorFunctional rho (rho (left' : Limit) xi)
            (limitMatrixUnit na i j) -
        Representation.vectorFunctional sigma (sigma (right' : Limit) eta)
            (limitMatrixUnit na i j)‖ < da := by
    intro i j
    have h := hvapprox (limitMatrixUnit na i j) (mem_stageTests na i j)
    have hsimp : sigma (v : Limit) (sigma (s.right : Limit) eta) =
        sigma (right' : Limit) eta := by
      change sigma (v : Limit) (sigma (s.right : Limit) eta) =
        sigma ((v : Limit) * (s.right : Limit)) eta
      rw [map_mul, mul_apply_eq_comp]
    rw [hsimp, norm_sub_rev] at h
    exact h
  let next : AlternatingState rho sigma xi eta (step + 1) :=
    { left := left'
      right := right'
      leftPath := leftPath'
      rightPath := rightPath'
      move := hA sigma (rho (left' : Limit) xi) (sigma (right' : Limit) eta)
        hleft'Unit hright'Unit hAclose }
  refine ⟨{
    leftCorrection := u
    rightCorrection := v
    leftCorrectionPath := pu
    rightCorrectionPath := pv
    next := next
    next_left := rfl
    next_right := rfl
    left_small := husmall
    right_small := hvsmall
    state_small := ?_ }⟩
  intro j hj
  have h := huapprox ((innerAt s.right).symm (transportDense j))
    (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨transportDense j, mem_densePrefix hj, rfl⟩))
  have hsimp : rho (u : Limit) (rho (s.left : Limit) xi) =
      rho (next.left : Limit) xi := by
    change rho (u : Limit) (rho (s.left : Limit) xi) =
      rho ((u : Limit) * (s.left : Limit)) xi
    rw [map_mul, mul_apply_eq_comp]
  rw [hsimp] at h
  exact lt_of_lt_of_le h (min_le_right _ _)
set_option maxHeartbeats 1600000 in
theorem nonempty_initialState
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (hsigma : StarAlgHom.IsIrreducible sigma)
    (xi : H) (eta : K) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    Nonempty (AlternatingState rho sigma xi eta 0) := by
  classical
  obtain ⟨nb, db, hdb, hB⟩ :=
    exists_stageTests_crossRepresentation_path_approx sigma hsigma
      (protectedPrefix 1 0) (transportBudget_pos 0)
  obtain ⟨u, pu, hu⟩ := exists_unitary_crossRepresentation_path_approx
    rho hrho sigma xi eta hxi heta (stageTests nb) hdb
  let left' : unitary Limit := u
  have hleft'Unit : ‖rho (left' : Limit) xi‖ = 1 := by
    rw [(rho (left' : Limit)).norm_map_of_mem_unitary
      (Unitary.map_mem rho left'.property), hxi]
  obtain ⟨na, da, hda, hA⟩ :=
    exists_stageTests_crossRepresentation_path_approx rho hrho
      (protectedPrefix left' 0) (transportBudget_pos 0)
  have hBclose : ∀ i j : Fin (2 ^ nb),
      ‖Representation.vectorFunctional sigma eta (limitMatrixUnit nb i j) -
        Representation.vectorFunctional rho (rho (left' : Limit) xi)
          (limitMatrixUnit nb i j)‖ < db := by
    intro i j
    have h := hu (limitMatrixUnit nb i j) (mem_stageTests nb i j)
    change ‖Representation.vectorFunctional sigma eta (limitMatrixUnit nb i j) -
      Representation.vectorFunctional rho (rho (u : Limit) xi)
        (limitMatrixUnit nb i j)‖ < db
    rw [norm_sub_rev]
    exact h
  obtain ⟨v, pv, _hvsmall, hvapprox⟩ :=
    hB rho eta (rho (left' : Limit) xi) heta hleft'Unit hBclose
      (stageTests na) da hda
  let right' : unitary Limit := v
  have hright'Unit : ‖sigma (right' : Limit) eta‖ = 1 := by
    rw [(sigma (right' : Limit)).norm_map_of_mem_unitary
      (Unitary.map_mem sigma right'.property), heta]
  have hAclose : ∀ i j : Fin (2 ^ na),
      ‖Representation.vectorFunctional rho (rho (left' : Limit) xi)
            (limitMatrixUnit na i j) -
        Representation.vectorFunctional sigma (sigma (right' : Limit) eta)
            (limitMatrixUnit na i j)‖ < da := by
    intro i j
    have h := hvapprox (limitMatrixUnit na i j) (mem_stageTests na i j)
    change ‖Representation.vectorFunctional rho (rho (left' : Limit) xi)
        (limitMatrixUnit na i j) -
      Representation.vectorFunctional sigma (sigma (v : Limit) eta)
        (limitMatrixUnit na i j)‖ < da
    rw [norm_sub_rev]
    exact h
  exact ⟨{
    left := left'
    right := right'
    leftPath := pu
    rightPath := pv
    move := hA sigma (rho (left' : Limit) xi) (sigma (right' : Limit) eta)
      hleft'Unit hright'Unit hAclose }⟩
noncomputable def initialState
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (hsigma : StarAlgHom.IsIrreducible sigma)
    (xi : H) (eta : K) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    AlternatingState rho sigma xi eta 0 :=
  Classical.choice (nonempty_initialState rho hrho sigma hsigma xi eta hxi heta)
noncomputable def chosenTransition
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (hsigma : StarAlgHom.IsIrreducible sigma)
    (xi : H) (eta : K) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    {step : ℕ} (s : AlternatingState rho sigma xi eta step) :
    AlternatingTransition rho sigma xi eta s :=
  Classical.choice (nonempty_transition rho hrho sigma hsigma xi eta hxi heta s)
noncomputable def alternatingStates
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (hsigma : StarAlgHom.IsIrreducible sigma)
    (xi : H) (eta : K) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1) :
    (n : ℕ) → AlternatingState rho sigma xi eta n
  | 0 => initialState rho hrho sigma hsigma xi eta hxi heta
  | n + 1 => (chosenTransition rho hrho sigma hsigma xi eta hxi heta
      (alternatingStates rho hrho sigma hsigma xi eta hxi heta n)).next
noncomputable def alternatingTransitions
    {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (hsigma : StarAlgHom.IsIrreducible sigma)
    (xi : H) (eta : K) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
    (n : ℕ) :
    AlternatingTransition rho sigma xi eta
      (alternatingStates rho hrho sigma hsigma xi eta hxi heta n) :=
  chosenTransition rho hrho sigma hsigma xi eta hxi heta
    (alternatingStates rho hrho sigma hsigma xi eta hxi heta n)
section Sequences
variable {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (rho : Representation Limit H) (hrho : StarAlgHom.IsIrreducible rho)
    (sigma : Representation Limit K) (hsigma : StarAlgHom.IsIrreducible sigma)
    (xi : H) (eta : K) (hxi : ‖xi‖ = 1) (heta : ‖eta‖ = 1)
noncomputable def leftAutomorphisms (n : ℕ) : StarAlgEquiv ℂ Limit Limit :=
  innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).left
noncomputable def rightAutomorphisms (n : ℕ) : StarAlgEquiv ℂ Limit Limit :=
  innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right
theorem leftAutomorphisms_step (n j : ℕ) (hj : j ≤ n) :
    ‖leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1)
          (transportDense j) -
      leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta n
          (transportDense j)‖ ≤ transportBudget n := by
  let t := (alternatingTransitions rho hrho sigma hsigma xi eta hxi heta) n
  have hnext : (alternatingStates rho hrho sigma hsigma xi eta hxi heta) (n + 1) = t.next := rfl
  rw [leftAutomorphisms, leftAutomorphisms, hnext, t.next_left]
  have hformula :
      innerAt (t.leftCorrection * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).left) (transportDense j) =
        innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).left
          (star (t.leftCorrection : Limit) * transportDense j *
            (t.leftCorrection : Limit)) := by
    simp only [innerAt, Unitary.conjStarAlgAut_apply, Submonoid.coe_mul,
      Unitary.coe_star, star_mul, star_star, mul_assoc]
  rw [hformula]
  calc
    _ = ‖star (t.leftCorrection : Limit) * transportDense j *
          (t.leftCorrection : Limit) - transportDense j‖ := by
      have h := (StarAlgEquiv.isometry (innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).left)).dist_eq
        (star (t.leftCorrection : Limit) * transportDense j *
          (t.leftCorrection : Limit)) (transportDense j)
      simpa only [dist_eq_norm] using h
    _ ≤ transportBudget n := by
      have h := (t.left_small (1 : Set.Icc (0 : ℝ) 1) _
        (mem_protectedPrefix hj)).2
      simpa only [t.leftCorrectionPath.target] using le_of_lt h
theorem leftAutomorphisms_symm_step (n j : ℕ) (hj : j ≤ n) :
    ‖(leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1)).symm
          (transportDense j) -
      (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm
          (transportDense j)‖ ≤ transportBudget n := by
  let t := (alternatingTransitions rho hrho sigma hsigma xi eta hxi heta) n
  have hnext : (alternatingStates rho hrho sigma hsigma xi eta hxi heta) (n + 1) = t.next := rfl
  rw [leftAutomorphisms, leftAutomorphisms, hnext, t.next_left]
  have hformula :
      (innerAt (t.leftCorrection * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).left)).symm (transportDense j) =
        (t.leftCorrection : Limit) *
          (innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).left).symm (transportDense j) *
            star (t.leftCorrection : Limit) := by
    rw [innerAt, Unitary.conjStarAlgAut_symm,
      innerAt, Unitary.conjStarAlgAut_symm]
    simp only [Unitary.conjStarAlgAut_apply, star_star]
    change ((t.leftCorrection : Limit) * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).left) * transportDense j *
        star ((t.leftCorrection : Limit) * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).left) = _
    simp only [star_mul]
    noncomm_ring
  rw [hformula]
  have h := (t.left_small (1 : Set.Icc (0 : ℝ) 1) _
    (mem_symm_protectedPrefix hj)).1
  simpa only [t.leftCorrectionPath.target] using le_of_lt h
theorem rightAutomorphisms_step (n j : ℕ) (hj : j ≤ n) :
    ‖rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1)
          (transportDense j) -
      rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta n
          (transportDense j)‖ ≤ transportBudget n := by
  let t := (alternatingTransitions rho hrho sigma hsigma xi eta hxi heta) n
  have hnext : (alternatingStates rho hrho sigma hsigma xi eta hxi heta) (n + 1) = t.next := rfl
  rw [rightAutomorphisms, rightAutomorphisms, hnext, t.next_right]
  have hformula :
      innerAt (t.rightCorrection * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right) (transportDense j) =
        innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right
          (star (t.rightCorrection : Limit) * transportDense j *
            (t.rightCorrection : Limit)) := by
    simp only [innerAt, Unitary.conjStarAlgAut_apply, Submonoid.coe_mul,
      Unitary.coe_star, star_mul, star_star, mul_assoc]
  rw [hformula]
  calc
    _ = ‖star (t.rightCorrection : Limit) * transportDense j *
          (t.rightCorrection : Limit) - transportDense j‖ := by
      have h := (StarAlgEquiv.isometry (innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right)).dist_eq
        (star (t.rightCorrection : Limit) * transportDense j *
          (t.rightCorrection : Limit)) (transportDense j)
      simpa only [dist_eq_norm] using h
    _ ≤ transportBudget n := by
      have h := (t.right_small (1 : Set.Icc (0 : ℝ) 1) _
        (mem_protectedPrefix hj)).2
      simpa only [t.rightCorrectionPath.target] using le_of_lt h
theorem rightAutomorphisms_symm_step (n j : ℕ) (hj : j ≤ n) :
    ‖(rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1)).symm
          (transportDense j) -
      (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm
          (transportDense j)‖ ≤ transportBudget n := by
  let t := (alternatingTransitions rho hrho sigma hsigma xi eta hxi heta) n
  have hnext : (alternatingStates rho hrho sigma hsigma xi eta hxi heta) (n + 1) = t.next := rfl
  rw [rightAutomorphisms, rightAutomorphisms, hnext, t.next_right]
  have hformula :
      (innerAt (t.rightCorrection * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right)).symm (transportDense j) =
        (t.rightCorrection : Limit) *
          (innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right).symm (transportDense j) *
            star (t.rightCorrection : Limit) := by
    rw [innerAt, Unitary.conjStarAlgAut_symm,
      innerAt, Unitary.conjStarAlgAut_symm]
    simp only [Unitary.conjStarAlgAut_apply, star_star]
    change ((t.rightCorrection : Limit) * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right) * transportDense j *
        star ((t.rightCorrection : Limit) * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right) = _
    simp only [star_mul]
    noncomm_ring
  rw [hformula]
  have h := (t.right_small (1 : Set.Icc (0 : ℝ) 1) _
    (mem_symm_protectedPrefix hj)).1
  simpa only [t.rightCorrectionPath.target] using le_of_lt h
theorem leftAutomorphisms_cauchy :
    ∀ a, CauchySeq (fun n =>
      leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta n a) :=
  MX.C.cauchySeq_of_summable_dense_steps
    transportDense denseRange_transportDense
    (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta)
    transportBudget summable_transportBudget
    (leftAutomorphisms_step rho hrho sigma hsigma xi eta hxi heta)
theorem leftAutomorphisms_symm_cauchy :
    ∀ a, CauchySeq (fun n =>
      (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm a) :=
  MX.C.cauchySeq_of_summable_dense_steps
    transportDense denseRange_transportDense
    (fun n => (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm)
    transportBudget summable_transportBudget
    (leftAutomorphisms_symm_step rho hrho sigma hsigma xi eta hxi heta)
theorem rightAutomorphisms_cauchy :
    ∀ a, CauchySeq (fun n =>
      rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta n a) :=
  MX.C.cauchySeq_of_summable_dense_steps
    transportDense denseRange_transportDense
    (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta)
    transportBudget summable_transportBudget
    (rightAutomorphisms_step rho hrho sigma hsigma xi eta hxi heta)
theorem rightAutomorphisms_symm_cauchy :
    ∀ a, CauchySeq (fun n =>
      (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm a) :=
  MX.C.cauchySeq_of_summable_dense_steps
    transportDense denseRange_transportDense
    (fun n => (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm)
    transportBudget summable_transportBudget
    (rightAutomorphisms_symm_step rho hrho sigma hsigma xi eta hxi heta)
theorem tendsto_transportBudget_zero :
    Tendsto transportBudget atTop (nhds 0) := by
  change Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
noncomputable def leftLimitAutomorphism : StarAlgEquiv ℂ Limit Limit :=
  MX.C.twoSidedPointwiseLimit
    (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta)
    (leftAutomorphisms_cauchy rho hrho sigma hsigma xi eta hxi heta)
    (leftAutomorphisms_symm_cauchy rho hrho sigma hsigma xi eta hxi heta)
noncomputable def rightLimitAutomorphism : StarAlgEquiv ℂ Limit Limit :=
  MX.C.twoSidedPointwiseLimit
    (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta)
    (rightAutomorphisms_cauchy rho hrho sigma hsigma xi eta hxi heta)
    (rightAutomorphisms_symm_cauchy rho hrho sigma hsigma xi eta hxi heta)
noncomputable def outputUnitary (n : ℕ) : unitary Limit :=
  star ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) (n + 1)).left * ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right
noncomputable def outputAutomorphisms (n : ℕ) : StarAlgEquiv ℂ Limit Limit :=
  Unitary.conjStarAlgAut ℂ Limit
    (outputUnitary rho hrho sigma hsigma xi eta hxi heta n)
theorem outputAutomorphisms_eq (n : ℕ) :
    outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta n =
      (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm.trans
        (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1)) := by
  ext a
  simp only [outputAutomorphisms, outputUnitary, rightAutomorphisms,
    leftAutomorphisms, innerAt, StarAlgEquiv.trans_apply,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_symm_apply,
    Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_assoc]
theorem leftAutomorphisms_succ_cauchy :
    ∀ a, CauchySeq (fun n =>
      leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1) a) := by
  intro a
  exact (cauchySeq_shift 1).2
    (leftAutomorphisms_cauchy rho hrho sigma hsigma xi eta hxi heta a)
theorem leftAutomorphisms_succ_symm_cauchy :
    ∀ a, CauchySeq (fun n =>
      (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1)).symm a) := by
  intro a
  exact (cauchySeq_shift 1).2
    (leftAutomorphisms_symm_cauchy rho hrho sigma hsigma xi eta hxi heta a)
theorem outputAutomorphisms_cauchy :
    ∀ a, CauchySeq (fun n =>
      outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta n a) := by
  intro a
  have h := MX.C.cauchySeq_trans_of_isometry
    (fun n => leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1))
    (fun n => (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm)
    (leftAutomorphisms_succ_cauchy rho hrho sigma hsigma xi eta hxi heta)
    (rightAutomorphisms_symm_cauchy rho hrho sigma hsigma xi eta hxi heta) a
  simpa only [outputAutomorphisms_eq] using h
theorem outputAutomorphisms_symm_cauchy :
    ∀ a, CauchySeq (fun n =>
      (outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm a) := by
  intro a
  have h := MX.C.cauchySeq_trans_of_isometry
    (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta)
    (fun n =>
      (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1)).symm)
    (rightAutomorphisms_cauchy rho hrho sigma hsigma xi eta hxi heta)
    (leftAutomorphisms_succ_symm_cauchy rho hrho sigma hsigma xi eta hxi heta) a
  have heq : ∀ n,
      (outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta n).symm =
        (leftAutomorphisms rho hrho sigma hsigma xi eta hxi heta (n + 1)).symm.trans
          (rightAutomorphisms rho hrho sigma hsigma xi eta hxi heta n) := by
    intro n
    rw [outputAutomorphisms_eq]
    rfl
  simpa only [heq] using h
theorem outputAutomorphisms_state_dense (n j : ℕ) (hj : j ≤ n) :
    ‖Representation.vectorFunctional rho xi
          (outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta n
            (transportDense j)) -
      Representation.vectorFunctional sigma eta (transportDense j)‖ <
        transportBudget n := by
  let t := (alternatingTransitions rho hrho sigma hsigma xi eta hxi heta) n
  have hnext : (alternatingStates rho hrho sigma hsigma xi eta hxi heta) (n + 1) = t.next := rfl
  have h := t.state_small j hj
  rw [← hnext] at h
  rw [Representation.vectorFunctional_map_apply,
    Representation.vectorFunctional_map_apply] at h
  have h' :
      ‖Representation.vectorFunctional rho xi
            (innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) (n + 1)).left
              ((innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right).symm (transportDense j))) -
        Representation.vectorFunctional sigma eta
            (innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right
              ((innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right).symm (transportDense j)))‖ <
          transportBudget n := by
    simpa [innerAt] using h
  have hleft :
      innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) (n + 1)).left
          ((innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right).symm (transportDense j)) =
        outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta n
          (transportDense j) := by
    rw [outputAutomorphisms_eq]
    rfl
  rw [hleft, (innerAt ((alternatingStates rho hrho sigma hsigma xi eta hxi heta) n).right).apply_symm_apply] at h'
  exact h'
theorem tendsto_outputAutomorphisms_state :
    ∀ a, Tendsto (fun n => Representation.vectorFunctional rho xi
        (outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta n a))
      atTop (nhds (Representation.vectorFunctional sigma eta a)) := by
  apply MX.C.tendsto_functional_of_dense_prefix
    transportDense denseRange_transportDense
    (outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta)
    (Representation.vectorFunctional rho xi)
    (Representation.vectorFunctional sigma eta)
    (Representation.norm_vectorFunctional_apply_le rho hxi)
    (Representation.norm_vectorFunctional_apply_le sigma heta)
    transportBudget tendsto_transportBudget_zero
  exact outputAutomorphisms_state_dense rho hrho sigma hsigma xi eta hxi heta
include hrho hsigma hxi heta in
theorem hasInnerIntertwiningSequence_vectorFunctional :
    HasInnerIntertwiningSequence
      (Representation.vectorFunctional rho xi)
      (Representation.vectorFunctional sigma eta) := by
  refine ⟨outputAutomorphisms rho hrho sigma hsigma xi eta hxi heta,
    outputAutomorphisms_cauchy rho hrho sigma hsigma xi eta hxi heta,
    outputAutomorphisms_symm_cauchy rho hrho sigma hsigma xi eta hxi heta,
    ?_, tendsto_outputAutomorphisms_state rho hrho sigma hsigma xi eta hxi heta⟩
  intro n
  exact ⟨outputUnitary rho hrho sigma hsigma xi eta hxi heta n, rfl⟩
end Sequences
set_option maxHeartbeats 1600000 in
theorem hasInnerIntertwiningSequence_of_pure
    (phi psi : Limit →L[ℂ] ℂ)
    (hphi : MX.C.IsPureState Limit phi) (hpsi : MX.C.IsPureState Limit psi) :
    HasInnerIntertwiningSequence phi psi := by
  have hphiState : phi ∈ stateSpace Limit := extremePoints_subset hphi
  let fphi := positiveLinearMapOfMemStateSpace phi hphiState
  let rho : Representation Limit fphi.GNS := fphi.gnsStarAlgHom
  let xi : fphi.GNS := fphi.gnsCyclicVector
  have hxi : ‖xi‖ = 1 := by
    change ‖stateGNSVector phi hphiState‖ = 1
    exact norm_stateGNSVector phi hphiState
  letI : Nontrivial fphi.GNS := by
    apply nontrivial_of_ne xi 0
    intro hzero
    have hnorm := congrArg norm hzero
    rw [hxi, norm_zero] at hnorm
    norm_num at hnorm
  have hrho : StarAlgHom.IsIrreducible rho := by
    simpa [rho, fphi] using
      isIrreducible_pureState_gnsStarAlgHom phi hphiState hphi
  have hphiVF : Representation.vectorFunctional rho xi = phi := by
    apply ContinuousLinearMap.ext
    intro a
    rw [Representation.vectorFunctional_apply]
    change inner ℂ (stateGNSVector phi hphiState)
      ((positiveLinearMapOfMemStateSpace phi hphiState).gnsStarAlgHom a
        (stateGNSVector phi hphiState)) = phi a
    exact inner_gnsStarAlgHom_stateGNSVector phi hphiState a
  have hpsiState : psi ∈ stateSpace Limit := extremePoints_subset hpsi
  let fpsi := positiveLinearMapOfMemStateSpace psi hpsiState
  let sigma : Representation Limit fpsi.GNS := fpsi.gnsStarAlgHom
  let eta : fpsi.GNS := fpsi.gnsCyclicVector
  have heta : ‖eta‖ = 1 := by
    change ‖stateGNSVector psi hpsiState‖ = 1
    exact norm_stateGNSVector psi hpsiState
  letI : Nontrivial fpsi.GNS := by
    apply nontrivial_of_ne eta 0
    intro hzero
    have hnorm := congrArg norm hzero
    rw [heta, norm_zero] at hnorm
    norm_num at hnorm
  have hsigma : StarAlgHom.IsIrreducible sigma := by
    simpa [sigma, fpsi] using
      isIrreducible_pureState_gnsStarAlgHom psi hpsiState hpsi
  have hpsiVF : Representation.vectorFunctional sigma eta = psi := by
    apply ContinuousLinearMap.ext
    intro a
    rw [Representation.vectorFunctional_apply]
    change inner ℂ (stateGNSVector psi hpsiState)
      ((positiveLinearMapOfMemStateSpace psi hpsiState).gnsStarAlgHom a
        (stateGNSVector psi hpsiState)) = psi a
    exact inner_gnsStarAlgHom_stateGNSVector psi hpsiState a
  rw [← hphiVF, ← hpsiVF]
  exact hasInnerIntertwiningSequence_vectorFunctional
    rho hrho sigma hsigma xi eta hxi heta
theorem homogeneity : PureStateHomogeneity :=
  homogeneity_of_innerIntertwiningSequences
    (fun phi psi hphi hpsi =>
      hasInnerIntertwiningSequence_of_pure phi psi hphi hpsi)
end MX.C.CAR_H1
end
end

section
open scoped ComplexOrder
private theorem mo352011_h1 :
  ∃ (B : Type) (_ : CStarAlgebra B),
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    ¬ FiniteDimensional ℂ B ∧
    (∀ I : TwoSidedIdeal B, IsClosed (I : Set B) → I = ⊥ ∨ I = ⊤) ∧
    (∃ (φ₀ : B →L[ℂ] ℂ) (p : ℕ → B),
      φ₀ ∈ ({φ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ φ a) ∧ φ 1 = 1}).extremePoints ℝ ∧
      p 0 = 1 ∧ (∀ n : ℕ, IsStarProjection (p n)) ∧ (∀ n : ℕ, p (n + 1) ≤ p n) ∧
      (∀ n : ℕ, φ₀ (p n) = 1) ∧
      ∀ b : B, Filter.Tendsto (fun n => ‖p n * b * p n - φ₀ b • p n‖) Filter.atTop (nhds 0)) ∧
    ∀ (φ ψ : B →L[ℂ] ℂ),
      φ ∈ ({χ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ χ a) ∧ χ 1 = 1}).extremePoints ℝ →
      ψ ∈ ({χ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ χ a) ∧ χ 1 = 1}).extremePoints ℝ →
      ∃ α : B ≃⋆ₐ[ℂ] B, (∀ a : B, φ (α a) = ψ a) ∧
        ∀ (F : Finset B) (ε : ℝ), 0 < ε →
          ∃ v : unitary B, ∀ a ∈ F, ‖α a - (v : B) * a * star (v : B)‖ < ε := by
  letI : PartialOrder MX.C.CAR_H1.Limit :=
    CStarAlgebra.spectralOrder MX.C.CAR_H1.Limit
  letI : StarOrderedRing MX.C.CAR_H1.Limit :=
    CStarAlgebra.spectralOrderedRing MX.C.CAR_H1.Limit
  refine ⟨MX.C.CAR_H1.Limit, inferInstance,
    MX.C.CAR_H1.not_finiteDimensional,
    MX.C.CAR_H1.isSimpleCStarAlgebra_limit.2,
    ⟨MX.C.CAR_H1.rootState, MX.C.CAR_H1.rootFlag,
      MX.C.CAR_H1.isPureState_rootState,
      MX.C.CAR_H1.rootFlag_zero,
      MX.C.CAR_H1.isStarProjection_rootFlag,
      fun n => MX.C.CAR_H1.antitone_rootFlag (Nat.le_succ n),
      MX.C.CAR_H1.rootState_rootFlag,
      MX.C.CAR_H1.tendsto_norm_compressionError⟩,
    MX.C.CAR_H1.homogeneity⟩
end

section
open scoped BigOperators
namespace MX.Algebra
variable {A : Type*} [AddCommGroup A]
def shell (q : ℕ → A) (n : ℕ) : A := q n - q (n + 1)
theorem sum_shell_range (q : ℕ → A) (N : ℕ) :
    ∑ n ∈ Finset.range N, shell q n = q 0 - q N := by
  simpa [shell, Nat.add_comm] using Finset.sum_range_sub' q N
end MX.Algebra
end
section
namespace MX.A
variable {H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable def generated (S : Set (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  (StarAlgebra.adjoin ℂ S).topologicalClosure
theorem subset_generated (S : Set (H →L[ℂ] H)) : S ⊆ generated S :=
  fun _ hT ↦ StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ S hT)
theorem isClosed_generated (S : Set (H →L[ℂ] H)) :
    IsClosed (generated S : Set (H →L[ℂ] H)) :=
  StarSubalgebra.isClosed_topologicalClosure _
end MX.A
end
section
namespace MX.C.AtomicConstruction
universe u v w
variable {A : Type u} [Semiring A] [Algebra ℂ A] [StarRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {J : Type w}
open MX.A
noncomputable def concreteTarget (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : J → H →L[ℂ] H) : StarSubalgebra ℂ (H →L[ℂ] H) :=
  generated (Set.range pi ∪ Set.range U)
noncomputable instance concreteTarget.instIsClosed
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (U : J → H →L[ℂ] H) :
    IsClosed (concreteTarget pi U : Set (H →L[ℂ] H)) :=
  isClosed_generated (Set.range pi ∪ Set.range U)
noncomputable def sourceHom (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : J → H →L[ℂ] H) : A →⋆ₐ[ℂ] concreteTarget pi U :=
  pi.codRestrict (concreteTarget pi U) fun a ↦
    subset_generated _ (Set.mem_union_left _ (Set.mem_range_self a))
@[simp]
theorem sourceHom_coe (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : J → H →L[ℂ] H) (a : A) :
    ((sourceHom pi U a : concreteTarget pi U) : H →L[ℂ] H) = pi a :=
  rfl
theorem sourceHom_injective (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : J → H →L[ℂ] H) (hpi : Function.Injective pi) :
    Function.Injective (sourceHom pi U) := by
  intro a b hab
  apply hpi
  exact congrArg Subtype.val hab
noncomputable def generator (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : J → H →L[ℂ] H) (j : J) : concreteTarget pi U :=
  ⟨U j, subset_generated _ (Set.mem_union_right _ (Set.mem_range_self j))⟩
@[simp]
theorem generator_coe (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : J → H →L[ℂ] H) (j : J) :
    ((generator pi U j : concreteTarget pi U) : H →L[ℂ] H) = U j :=
  rfl
noncomputable def ambientInclusion (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : J → H →L[ℂ] H) :
    concreteTarget pi U →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (concreteTarget pi U).subtype
theorem ambientInclusion_injective (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (U : J → H →L[ℂ] H) :
    Function.Injective (ambientInclusion pi U) :=
  Subtype.val_injective
end MX.C.AtomicConstruction
end
section
open Filter Topology
open scoped ENNReal lp InnerProduct
namespace MX.C.AtomicConstruction
universe u v w
variable {A : Type u} [CStarAlgebra A]
variable {I : Type v} {H : I → Type w}
variable [DecidableEq I]
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)] [∀ i, Nontrivial (H i)]
open MX.A
open MX.I
theorem exists_irreducible_atomicShellModel
    (pi : ∀ i, Representation A (H i))
    (hirr : ∀ i, StarAlgHom.IsIrreducible (pi i))
    (hno : ∀ ⦃i j : I⦄, i ≠ j → ∀ e : H i ≃ₗᵢ[ℂ] H j,
      ¬ StarAlgHom.Intertwines (pi i) (pi j) (e : H i →L[ℂ] H j))
    (o : I) (xi : ∀ i, H i) (hxi : ∀ i, ‖xi i‖ = 1)
    (W : I → ℕ → HilbertSum H →L[ℂ] HilbertSum H)
    (U V : I → ℕ → Submodule ℂ (HilbertSum H))
    [∀ i n, (U i n).HasOrthogonalProjection]
    [∀ i n, (V i n).HasOrthogonalProjection]
    [∀ i, (⨅ n, U i n).HasOrthogonalProjection]
    [∀ i, (⨅ n, V i n).HasOrthogonalProjection]
    (hU : ∀ i, Antitone (U i)) (hV : ∀ i, Antitone (V i))
    (hU0 : ∀ i, U i 0 = ⊤) (hV0 : ∀ i, V i 0 = ⊤)
    (hInitial : ∀ i n, ((W i n)†).comp (W i n) =
      Submodule.projectionShell (U i) n)
    (hFinal : ∀ i n, (W i n).comp ((W i n)†) =
      Submodule.projectionShell (V i) n)
    (hUinf : ∀ i, (⨅ n, U i n).starProjection =
      InnerProductSpace.rankOne ℂ (coordinateEmbedding i (xi i))
        (coordinateEmbedding i (xi i)))
    (hVinf : ∀ i, (⨅ n, V i n).starProjection =
      InnerProductSpace.rankOne ℂ (coordinateEmbedding o (xi o))
        (coordinateEmbedding o (xi o))) :
    ∃ L : I → HilbertSum H →L[ℂ] HilbertSum H,
      (∀ i, L i ∈ unitary (HilbertSum H →L[ℂ] HilbertSum H)) ∧
      (∀ i, L i (coordinateEmbedding i (xi i)) =
        coordinateEmbedding o (xi o)) ∧
      (∀ i n, (L i).comp (Submodule.projectionShell (U i) n) = W i n) ∧
      MX.A.Representation.IsIrreducible
        (ambientInclusion (atomicRepresentation pi) L) := by
  have hexists (i : I) : ∃ S : HilbertSum H →L[ℂ] HilbertSum H,
      ContinuousLinearMap.StronglyConverges
          (ContinuousLinearMap.partialSum (W i)) atTop S ∧
      (S + InnerProductSpace.rankOne ℂ
          (coordinateEmbedding o (xi o)) (coordinateEmbedding i (xi i))) ∈
        unitary (HilbertSum H →L[ℂ] HilbertSum H) ∧
      (S + InnerProductSpace.rankOne ℂ
          (coordinateEmbedding o (xi o)) (coordinateEmbedding i (xi i)))
          (coordinateEmbedding i (xi i)) = coordinateEmbedding o (xi o) ∧
      ∀ n, (S + InnerProductSpace.rankOne ℂ
          (coordinateEmbedding o (xi o)) (coordinateEmbedding i (xi i))).comp
          (Submodule.projectionShell (U i) n) = W i n := by
    apply ContinuousLinearMap.exists_rankOneCompletion_of_projectionShells
      (W i) (U i) (V i) (hU i) (hV i) (hU0 i) (hV0 i)
      (hInitial i) (hFinal i)
      (coordinateEmbedding o (xi o)) (coordinateEmbedding i (xi i))
    · simpa [norm_coordinateEmbedding] using hxi o
    · simpa [norm_coordinateEmbedding] using hxi i
    · exact hUinf i
    · exact hVinf i
  choose S hS hunit hmap hterm using hexists
  let L : I → HilbertSum H →L[ℂ] HilbertSum H := fun i ↦
    S i + InnerProductSpace.rankOne ℂ
      (coordinateEmbedding o (xi o)) (coordinateEmbedding i (xi i))
  have hLunit : ∀ i, L i ∈ unitary (HilbertSum H →L[ℂ] HilbertSum H) := by
    intro i
    exact hunit i
  have hLmap : ∀ i, L i (coordinateEmbedding i (xi i)) =
      coordinateEmbedding o (xi o) := by
    intro i
    exact hmap i
  have hLterm : ∀ i n, (L i).comp
      (Submodule.projectionShell (U i) n) = W i n := by
    intro i n
    exact hterm i n
  have hrootne : coordinateEmbedding o (xi o) ≠ 0 := by
    intro hzero
    have := congrArg norm hzero
    simpa [norm_coordinateEmbedding, hxi o] using this
  letI : Nontrivial (HilbertSum H) := nontrivial_of_ne
    (coordinateEmbedding o (xi o)) 0 hrootne
  have hmodelStar : StarAlgHom.IsIrreducible
      (ambientInclusion (atomicRepresentation pi) L) := by
    apply StarAlgHom.isIrreducible_of_commutant_eq_algebraMap
    intro T hT
    apply eq_algebraMap_of_atomic_of_links pi hirr hno o xi hxi L hLmap T
    · intro a
      have h := hT (sourceHom (atomicRepresentation pi) L a)
      change Commute T
        (((sourceHom (atomicRepresentation pi) L a :
          concreteTarget (atomicRepresentation pi) L) :
            HilbertSum H →L[ℂ] HilbertSum H)) at h
      rw [sourceHom_coe] at h
      exact h
    · intro i
      have h := hT (generator (atomicRepresentation pi) L i)
      change Commute T
        (((generator (atomicRepresentation pi) L i :
          concreteTarget (atomicRepresentation pi) L) :
            HilbertSum H →L[ℂ] HilbertSum H)) at h
      rw [generator_coe] at h
      exact h
  exact ⟨L, hLunit, hLmap, hLterm,
    (MX.A.Representation.isIrreducible_iff_starAlgHom
      (ambientInclusion (atomicRepresentation pi) L)).2 hmodelStar⟩
end MX.C.AtomicConstruction
end
section
noncomputable section
open scoped InnerProduct
namespace LinearIsometryEquiv
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem intertwines_adjoint (e : E ≃ₗᵢ[ℂ] F)
    {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : (e : E →L[ℂ] F).comp A = B.comp (e : E →L[ℂ] F)) :
    (e : E →L[ℂ] F).comp (A†) = (B†).comp (e : E →L[ℂ] F) := by
  have h' := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    e.adjoint_eq_symm] at h'
  apply ContinuousLinearMap.ext
  intro x
  apply e.symm.injective
  have hx := congrArg (fun T : F →L[ℂ] E ↦ T (e x)) h'
  simpa [ContinuousLinearMap.comp_apply] using hx
end LinearIsometryEquiv
end
end
section
noncomputable section
open Topology
open scoped CStarAlgebra InnerProduct
namespace MX.C.AtomicConstruction
open MX.A
universe u v w z
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {J : Type w}
variable {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]
theorem reduces_concreteTarget_of_generators
    (pi : Representation A H) (U : J → H →L[ℂ] H)
    (rho : Representation (concreteTarget pi U) K)
    (M : Submodule ℂ K) (hMclosed : IsClosed (M : Set K))
    (hsource : ∀ a : A, M.Reduces (rho (sourceHom pi U a)))
    (hgenerator : ∀ j : J, M.Reduces (rho (generator pi U j))) :
    ∀ x : concreteTarget pi U, M.Reduces (rho x) := by
  letI : CompleteSpace M := hMclosed.completeSpace_coe
  letI : M.HasOrthogonalProjection := inferInstance
  let P : K →L[ℂ] K := M.starProjection
  let C : StarSubalgebra ℂ (concreteTarget pi U) :=
    (StarSubalgebra.centralizer ℂ ({P} : Set (K →L[ℂ] K))).comap rho
  have hCclosed : IsClosed (C : Set (concreteTarget pi U)) := by
    change IsClosed (rho ⁻¹'
      (StarSubalgebra.centralizer ℂ ({P} : Set (K →L[ℂ] K)) :
        Set (K →L[ℂ] K)))
    have hcentralizer : IsClosed
        (StarSubalgebra.centralizer ℂ ({P} : Set (K →L[ℂ] K)) :
          Set (K →L[ℂ] K)) := by
      rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
    exact hcentralizer.preimage (map_continuous rho)
  have memC_of_reduces {x : concreteTarget pi U}
      (hx : M.Reduces (rho x)) : x ∈ C := by
    change rho x ∈ StarSubalgebra.centralizer ℂ ({P} : Set (K →L[ℂ] K))
    rw [StarSubalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst g
    have hcomm := (Submodule.reduces_iff_starProjection_commute).mp hx
    constructor
    · exact hcomm
    · have hpstar : star P = P := by
        change P† = P
        exact M.starProjection_isSymmetric.clm_adjoint_eq
      rw [hpstar]
      exact hcomm
  let S : Set (H →L[ℂ] H) := Set.range pi ∪ Set.range U
  let B : StarSubalgebra ℂ (H →L[ℂ] H) := StarAlgebra.adjoin ℂ S
  have hlift (x : H →L[ℂ] H) (hx : x ∈ B) :
      (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ : concreteTarget pi U) ∈ C := by
    induction hx using StarAlgebra.adjoin_induction with
    | mem x hx =>
        rcases hx with hx | hx
        · rcases hx with ⟨a, rfl⟩
          exact memC_of_reduces (hsource a)
        · rcases hx with ⟨j, rfl⟩
          exact memC_of_reduces (hgenerator j)
    | algebraMap c =>
        change (algebraMap ℂ (concreteTarget pi U) c) ∈ C
        exact C.algebraMap_mem c
    | add x y hx hy hxc hyc =>
        change (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
            concreteTarget pi U) +
          ⟨y, StarSubalgebra.le_topologicalClosure B hy⟩ ∈ C
        exact C.add_mem hxc hyc
    | mul x y hx hy hxc hyc =>
        change (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
            concreteTarget pi U) *
          ⟨y, StarSubalgebra.le_topologicalClosure B hy⟩ ∈ C
        exact C.mul_mem hxc hyc
    | star x hx hxc =>
        change star (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
          concreteTarget pi U) ∈ C
        exact star_mem hxc
  let inclusion : B →⋆ₐ[ℂ] concreteTarget pi U :=
    StarSubalgebra.inclusion (StarSubalgebra.le_topologicalClosure B)
  have hinclusion (x : B) : inclusion x ∈ C := by
    exact hlift x x.property
  have hdense : DenseRange inclusion := by
    change DenseRange
      (Set.inclusion (StarSubalgebra.le_topologicalClosure B))
    apply (denseRange_inclusion_iff _).2
    change closure (B : Set (H →L[ℂ] H)) ⊆ closure (B : Set (H →L[ℂ] H))
    exact le_rfl
  intro x
  have hxC : x ∈ C := by
    have hrange : Set.range inclusion ⊆ (C : Set (concreteTarget pi U)) := by
      rintro _ ⟨y, rfl⟩
      exact hinclusion y
    apply closure_minimal hrange hCclosed
    rw [hdense.closure_range]
    exact Set.mem_univ x
  apply Submodule.reduces_iff_starProjection_commute.mpr
  change rho x ∈ StarSubalgebra.centralizer ℂ
    ({P} : Set (K →L[ℂ] K)) at hxC
  rw [StarSubalgebra.mem_centralizer_iff] at hxC
  exact (hxC P (Set.mem_singleton P)).1
theorem intertwines_concreteTarget_of_generators
    (pi : Representation A H) (U : J → H →L[ℂ] H)
    (e : H ≃ₗᵢ[ℂ] K) (rho : Representation (concreteTarget pi U) K)
    (hsource : ∀ a : A,
      (e : H →L[ℂ] K).comp (pi a) =
        (rho (sourceHom pi U a)).comp (e : H →L[ℂ] K))
    (hgenerator : ∀ j : J,
      (e : H →L[ℂ] K).comp (U j) =
        (rho (generator pi U j)).comp (e : H →L[ℂ] K)) :
    ∀ x : concreteTarget pi U,
      (e : H →L[ℂ] K).comp (ambientInclusion pi U x) =
        (rho x).comp (e : H →L[ℂ] K) := by
  let S : Set (H →L[ℂ] H) := Set.range pi ∪ Set.range U
  let B : StarSubalgebra ℂ (H →L[ℂ] H) := StarAlgebra.adjoin ℂ S
  let good : Set (concreteTarget pi U) := {x |
    (e : H →L[ℂ] K).comp (ambientInclusion pi U x) =
      (rho x).comp (e : H →L[ℂ] K)}
  have hgoodClosed : IsClosed good := by
    apply isClosed_eq
    · exact Continuous.const_clm_comp
        (map_continuous (ambientInclusion pi U)) (e : H →L[ℂ] K)
    · exact Continuous.clm_comp_const (map_continuous rho) (e : H →L[ℂ] K)
  have hlift (x : H →L[ℂ] H) (hx : x ∈ B) :
      (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ : concreteTarget pi U) ∈
        good := by
    induction hx using StarAlgebra.adjoin_induction with
    | mem x hx =>
        rcases hx with hx | hx
        · rcases hx with ⟨a, rfl⟩
          exact hsource a
        · rcases hx with ⟨j, rfl⟩
          exact hgenerator j
    | algebraMap c =>
        change (e : H →L[ℂ] K).comp
            (algebraMap ℂ (H →L[ℂ] H) c) =
          (rho (algebraMap ℂ (concreteTarget pi U) c)).comp
            (e : H →L[ℂ] K)
        apply ContinuousLinearMap.ext
        intro z
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        have hc : rho (algebraMap ℂ (concreteTarget pi U) c) =
            algebraMap ℂ (K →L[ℂ] K) c := rho.toAlgHom.commutes c
        rw [hc]
        simpa using e.map_smul c z
    | add x y hx hy hxc hyc =>
        change (e : H →L[ℂ] K).comp x =
          (rho (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
            concreteTarget pi U)).comp (e : H →L[ℂ] K) at hxc
        change (e : H →L[ℂ] K).comp y =
          (rho (⟨y, StarSubalgebra.le_topologicalClosure B hy⟩ :
            concreteTarget pi U)).comp (e : H →L[ℂ] K) at hyc
        change (e : H →L[ℂ] K).comp (x + y) =
          (rho ((⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
              concreteTarget pi U) +
            ⟨y, StarSubalgebra.le_topologicalClosure B hy⟩)).comp
              (e : H →L[ℂ] K)
        rw [map_add, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.add_comp, hxc, hyc]
    | mul x y hx hy hxc hyc =>
        change (e : H →L[ℂ] K).comp x =
          (rho (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
            concreteTarget pi U)).comp (e : H →L[ℂ] K) at hxc
        change (e : H →L[ℂ] K).comp y =
          (rho (⟨y, StarSubalgebra.le_topologicalClosure B hy⟩ :
            concreteTarget pi U)).comp (e : H →L[ℂ] K) at hyc
        change (e : H →L[ℂ] K).comp (x * y) =
          (rho ((⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
              concreteTarget pi U) *
            ⟨y, StarSubalgebra.le_topologicalClosure B hy⟩)).comp
              (e : H →L[ℂ] K)
        rw [map_mul]
        change (e : H →L[ℂ] K).comp (x.comp y) =
          ((rho (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
              concreteTarget pi U)).comp
            (rho (⟨y, StarSubalgebra.le_topologicalClosure B hy⟩ :
              concreteTarget pi U))).comp (e : H →L[ℂ] K)
        calc
          (e : H →L[ℂ] K).comp (x.comp y) =
              ((e : H →L[ℂ] K).comp x).comp y :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
          _ = ((rho (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
                concreteTarget pi U)).comp (e : H →L[ℂ] K)).comp y := by
            rw [hxc]
          _ = (rho (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
                concreteTarget pi U)).comp
              ((e : H →L[ℂ] K).comp y) :=
            ContinuousLinearMap.comp_assoc _ _ _
          _ = (rho (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
                concreteTarget pi U)).comp
              ((rho (⟨y, StarSubalgebra.le_topologicalClosure B hy⟩ :
                concreteTarget pi U)).comp (e : H →L[ℂ] K)) := by
            rw [hyc]
          _ = ((rho (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
                concreteTarget pi U)).comp
              (rho (⟨y, StarSubalgebra.le_topologicalClosure B hy⟩ :
                concreteTarget pi U))).comp (e : H →L[ℂ] K) :=
            (ContinuousLinearMap.comp_assoc _ _ _).symm
    | star x hx hxc =>
        change (e : H →L[ℂ] K).comp x =
          (rho (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
            concreteTarget pi U)).comp (e : H →L[ℂ] K) at hxc
        change (e : H →L[ℂ] K).comp (star x) =
          (rho (star (⟨x, StarSubalgebra.le_topologicalClosure B hx⟩ :
            concreteTarget pi U))).comp (e : H →L[ℂ] K)
        rw [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.star_eq_adjoint]
        exact e.intertwines_adjoint hxc
  let inclusion : B →⋆ₐ[ℂ] concreteTarget pi U :=
    StarSubalgebra.inclusion (StarSubalgebra.le_topologicalClosure B)
  have hdense : DenseRange inclusion := by
    change DenseRange (Set.inclusion (StarSubalgebra.le_topologicalClosure B))
    apply (denseRange_inclusion_iff _).2
    change closure (B : Set (H →L[ℂ] H)) ⊆ closure (B : Set (H →L[ℂ] H))
    exact le_rfl
  intro x
  have hrange : Set.range inclusion ⊆ good := by
    rintro _ ⟨y, rfl⟩
    exact hlift y y.property
  apply closure_minimal hrange hgoodClosed
  rw [hdense.closure_range]
  exact Set.mem_univ x
end MX.C.AtomicConstruction
end
end
section
open Set
open scoped ComplexOrder
namespace MX.C
universe u
variable (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
abbrev PureState := {phi : A →L[ℂ] ℂ // IsPureState A phi}
namespace PureState
variable {A}
theorem mem_stateSpace (phi : PureState A) : phi.1 ∈ stateSpace A := by
  exact extremePoints_subset phi.2
noncomputable def positiveFunctional (phi : PureState A) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ phi.1.toLinearMap phi.mem_stateSpace.1
@[simp]
theorem positiveFunctional_apply (phi : PureState A) (a : A) :
    phi.positiveFunctional a = phi.1 a := rfl
@[simp]
theorem positiveFunctional_one (phi : PureState A) :
    phi.positiveFunctional 1 = 1 :=
  phi.mem_stateSpace.2
def GNSEquivalent (phi psi : PureState A) : Prop :=
  StarAlgHom.UnitaryEquivalent phi.positiveFunctional.gnsStarAlgHom
    psi.positiveFunctional.gnsStarAlgHom
theorem GNSEquivalent.refl (phi : PureState A) : phi.GNSEquivalent phi :=
  StarAlgHom.unitaryEquivalent_refl _
theorem GNSEquivalent.symm {phi psi : PureState A} (h : phi.GNSEquivalent psi) :
    psi.GNSEquivalent phi :=
  StarAlgHom.UnitaryEquivalent.symm h
theorem GNSEquivalent.trans {phi psi chi : PureState A}
    (h₁ : phi.GNSEquivalent psi) (h₂ : psi.GNSEquivalent chi) :
    phi.GNSEquivalent chi :=
  StarAlgHom.UnitaryEquivalent.trans h₁ h₂
def gnsSetoid : Setoid (PureState A) where
  r := GNSEquivalent
  iseqv := ⟨GNSEquivalent.refl, GNSEquivalent.symm, GNSEquivalent.trans⟩
abbrev GNSClass (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :=
  Quotient (gnsSetoid (A := A))
def classOf (phi : PureState A) : GNSClass A :=
  Quotient.mk (gnsSetoid (A := A)) phi
noncomputable def representative (root : PureState A) (j : GNSClass A) : PureState A :=
  by
    classical
    exact if j = root.classOf then root else Quotient.out j
@[simp]
theorem classOf_representative (root : PureState A) (j : GNSClass A) :
    (representative root j).classOf = j := by
  classical
  by_cases h : j = root.classOf
  · simp [representative, h]
  · change Quotient.mk (gnsSetoid (A := A))
      (if j = root.classOf then root else Quotient.out j) = j
    rw [if_neg h]
    exact Quotient.out_eq j
@[simp]
theorem representative_root (root : PureState A) :
    representative root root.classOf = root := by
  classical
  simp [representative]
theorem representative_injective_on_classes (root : PureState A) {i j : GNSClass A}
    (h : (representative root i).GNSEquivalent (representative root j)) : i = j := by
  rw [← classOf_representative root i, ← classOf_representative root j]
  exact Quotient.sound h
theorem representative_covers (root phi : PureState A) :
    (representative root phi.classOf).GNSEquivalent phi := by
  exact @Quotient.exact _ (gnsSetoid (A := A)) (representative root phi.classOf) phi
    (classOf_representative root phi.classOf)
theorem norm_representative_gnsCyclicVector (root : PureState A) (j : GNSClass A) :
    ‖(representative root j).positiveFunctional.gnsCyclicVector‖ = 1 := by
  exact (representative root j).positiveFunctional.norm_gnsCyclicVector
    (representative root j).positiveFunctional_one
theorem denseRange_representative_gns_orbit (root : PureState A) (j : GNSClass A) :
    DenseRange (fun a : A ↦
      (representative root j).positiveFunctional.gnsStarAlgHom a
        (representative root j).positiveFunctional.gnsCyclicVector) := by
  exact (representative root j).positiveFunctional
    |>.denseRange_gnsStarAlgHom_apply_gnsCyclicVector
end PureState
end MX.C
end
section
open Set
open scoped ComplexOrder Convex InnerProduct
namespace MX.C
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open MX.A
theorem eq_smul_of_irreducible_vectorFunctional_of_nonnegative_le
    (pi : Representation A H) (hirr : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1)
    (rho : A →L[ℂ] ℂ) (hrho : ∀ a : A, 0 ≤ a → 0 ≤ rho a)
    (hle : ∀ a : A, 0 ≤ a → rho a ≤ Representation.vectorFunctional pi xi a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      rho = t • Representation.vectorFunctional pi xi := by
  letI : Nontrivial H := Representation.nontrivial_of_isNonzero pi hirr.1
  have hxi_ne : xi ≠ 0 := by
    intro hzero
    simpa [hzero] using hxi
  have hdense : DenseRange (StarAlgHom.orbitMap pi xi) :=
    Representation.denseRange_orbitMap_of_isIrreducible pi hirr hxi_ne
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ rho.toLinearMap hrho
  let sigma : Representation A f.GNS := f.gnsStarAlgHom
  let eta : f.GNS := f.gnsCyclicVector
  let p : A →ₗ[ℂ] H := StarAlgHom.orbitMap pi xi
  let q : A →ₗ[ℂ] f.GNS := StarAlgHom.orbitMap sigma eta
  have hq_inner (a : A) : inner ℂ (q a) (q a) = rho (star a * a) := by
    calc
      inner ℂ (q a) (q a) =
          Representation.vectorFunctional sigma eta (star a * a) := by
            simpa [p, q, StarAlgHom.orbitMap] using
              (Representation.vectorFunctional_star_mul sigma eta a a).symm
      _ = f (star a * a) := by
        exact PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f (star a * a)
      _ = rho (star a * a) := rfl
  have hp_inner (a : A) : inner ℂ (p a) (p a) =
      Representation.vectorFunctional pi xi (star a * a) := by
    simpa [p, StarAlgHom.orbitMap] using
      (Representation.vectorFunctional_star_mul pi xi a a).symm
  have hnorm (a : A) : ‖q a‖ ≤ (1 : ℝ) * ‖p a‖ := by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (q a),
      norm_sq_eq_re_inner (𝕜 := ℂ) (p a), hq_inner, hp_inner]
    have hdiff := RCLike.nonneg_iff.mp
      (sub_nonneg.mpr (hle (star a * a) (star_mul_self_nonneg a)))
    simpa using hdiff.1
  let T : H →L[ℂ] f.GNS := q.extendOfNorm p
  have hT_orbit (a : A) : T (pi a xi) = sigma a eta := by
    simpa [T, p, q, StarAlgHom.orbitMap] using
      (LinearMap.extendOfNorm_eq hdense ⟨(1 : ℝ), hnorm⟩ a)
  have hT_intertwines : StarAlgHom.Intertwines pi sigma T := by
    intro b
    apply ContinuousLinearMap.ext
    intro x
    exact hdense.induction_on x
      (isClosed_eq ((T.comp (pi b)).continuous) (((sigma b).comp T).continuous))
      fun a ↦ by
        change T (pi b (pi a xi)) = sigma b (T (pi a xi))
        have hpi_mul : pi (b * a) xi = pi b (pi a xi) := by
          rw [map_mul]
          rfl
        have hsigma_mul : sigma (b * a) eta = sigma b (sigma a eta) := by
          rw [map_mul]
          rfl
        calc
          T (pi b (pi a xi)) = T (pi (b * a) xi) := congrArg T hpi_mul.symm
          _ = sigma (b * a) eta := hT_orbit (b * a)
          _ = sigma b (sigma a eta) := hsigma_mul
          _ = sigma b (T (pi a xi)) := by rw [hT_orbit a]
  let D : H →L[ℂ] H := (T†).comp T
  have hD_self : IsSelfAdjoint D := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hD_comm : StarAlgHom.InCommutant pi D := by
    exact hT_intertwines.inCommutant_adjoint_comp_self
  obtain ⟨t, hD⟩ := StarAlgHom.eq_algebraMap_of_isSelfAdjoint_of_irreducible
    pi (Representation.isIrreducible_starAlgHom pi hirr) D hD_self hD_comm
  have hTxi : T xi = eta := by
    simpa using hT_orbit (1 : A)
  have heta_sq : ‖eta‖ ^ 2 = (rho 1).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) eta]
    have hcoeff : inner ℂ eta eta = rho 1 := by
      calc
        inner ℂ eta eta = inner ℂ eta (sigma 1 eta) := by simp
        _ = f 1 := PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f 1
        _ = rho 1 := rfl
    rw [hcoeff]
    rw [RCLike.re_eq_complex_re]
  have ht_eq : t = (rho 1).re := by
    have hnormD := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right T xi
    rw [hTxi, heta_sq] at hnormD
    rw [show (T†).comp T = D by rfl, hD] at hnormD
    rw [ContinuousLinearMap.algebraMap_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right,
      RCLike.smul_re, ← norm_sq_eq_re_inner (𝕜 := ℂ), hxi] at hnormD
    simpa using hnormD.symm
  have ht_nonneg : 0 ≤ t := by
    rw [ht_eq]
    exact (RCLike.nonneg_iff.mp
      (hrho 1 (by simpa using star_mul_self_nonneg (1 : A)))).1
  have ht_le_one : t ≤ 1 := by
    rw [ht_eq]
    have hdiff := RCLike.nonneg_iff.mp
      (sub_nonneg.mpr (hle 1 (by simpa using star_mul_self_nonneg (1 : A))))
    simpa [Representation.vectorFunctional_one pi hxi] using hdiff.1
  refine ⟨t, ht_nonneg, ht_le_one, ?_⟩
  apply ContinuousLinearMap.ext
  intro a
  calc
    rho a = inner ℂ eta (sigma a eta) := by
      exact (PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f a).symm
    _ = inner ℂ (T xi) (sigma a (T xi)) := by rw [hTxi]
    _ = inner ℂ (T xi) (T (pi a xi)) := by
      have h := congrArg (fun R : H →L[ℂ] f.GNS ↦ R xi) (hT_intertwines a)
      simpa [ContinuousLinearMap.comp_apply] using congrArg (inner ℂ (T xi)) h.symm
    _ = inner ℂ xi (D (pi a xi)) := by
      simpa [D, ContinuousLinearMap.comp_apply] using
        (ContinuousLinearMap.adjoint_inner_right T xi (T (pi a xi))).symm
    _ = inner ℂ xi ((algebraMap ℝ (H →L[ℂ] H) t) (pi a xi)) := by rw [hD]
    _ = (t • Representation.vectorFunctional pi xi) a := by
      rw [ContinuousLinearMap.algebraMap_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
      simp [Representation.vectorFunctional_apply, Complex.real_smul]
theorem isPureState_vectorFunctional_of_isIrreducible
    (pi : Representation A H) (hirr : pi.IsIrreducible)
    (xi : H) (hxi : ‖xi‖ = 1) :
    IsPureState A (Representation.vectorFunctional pi xi) := by
  rw [IsPureState, mem_extremePoints_iff_left]
  refine ⟨vectorFunctional_mem_stateSpace pi xi hxi, ?_⟩
  intro psi hpsi chi hchi hsegment
  rcases hsegment with ⟨s, t, hs, ht, hst, hconv⟩
  let rho : A →L[ℂ] ℂ := s • psi
  have hrho : ∀ a : A, 0 ≤ a → 0 ≤ rho a := by
    intro a ha
    exact smul_nonneg hs.le (hpsi.1 a ha)
  have hle : ∀ a : A, 0 ≤ a →
      rho a ≤ Representation.vectorFunctional pi xi a := by
    intro a ha
    rw [← hconv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    exact le_add_of_nonneg_right (smul_nonneg ht.le (hchi.1 a ha))
  obtain ⟨r, -, -, hrho_eq⟩ :=
    eq_smul_of_irreducible_vectorFunctional_of_nonnegative_le
      pi hirr xi hxi rho hrho hle
  have hrs : r = s := by
    have h := congrArg (fun f : A →L[ℂ] ℂ ↦ f 1) hrho_eq
    have hre := congrArg Complex.re h
    simpa [rho, hpsi.2, Representation.vectorFunctional_one pi hxi,
      Complex.real_smul] using hre.symm
  apply smul_right_injective (A →L[ℂ] ℂ) hs.ne'
  simpa [rho, hrs] using hrho_eq
theorem isPureState_iff_gnsStarAlgHom_isIrreducible
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    IsPureState A phi ↔
      StarAlgHom.IsIrreducible
        (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom := by
  constructor
  · exact isIrreducible_pureState_gnsStarAlgHom phi hphi
  · intro hirr
    let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
    let xi : f.GNS := f.gnsCyclicVector
    have hxi : ‖xi‖ = 1 := by
      exact PositiveLinearMap.norm_gnsCyclicVector f
        (positiveLinearMapOfMemStateSpace_one phi hphi)
    have hxi_ne : xi ≠ 0 := by
      intro hzero
      simpa [hzero] using hxi
    letI : Nontrivial f.GNS := nontrivial_of_ne xi 0 hxi_ne
    have hirr' : MX.A.Representation.IsIrreducible f.gnsStarAlgHom :=
      (MX.A.Representation.isIrreducible_iff_starAlgHom f.gnsStarAlgHom).2 hirr
    have hpure := isPureState_vectorFunctional_of_isIrreducible
      f.gnsStarAlgHom hirr' xi hxi
    have hfunctional : Representation.vectorFunctional f.gnsStarAlgHom xi = phi := by
      apply ContinuousLinearMap.ext
      intro a
      exact inner_gnsStarAlgHom_stateGNSVector phi hphi a
    rw [hfunctional] at hpure
    exact hpure
theorem irreducible_covered_by_pureState_representative
    (root : PureState A) (pi : Representation A H) (hirr : pi.IsIrreducible) :
    ∃ j : PureState.GNSClass A,
      Representation.UnitaryEquivalent pi
        (PureState.representative root j).positiveFunctional.gnsStarAlgHom := by
  obtain ⟨xi, hxi, hcyclic, -, hpi⟩ := irreducible_exists_vectorStateGNS pi hirr
  have hpure : IsPureState A (Representation.vectorFunctional pi xi) :=
    isPureState_vectorFunctional_of_isIrreducible pi hirr xi hxi
  let phi : PureState A := ⟨Representation.vectorFunctional pi xi, hpure⟩
  have hpositive : phi.positiveFunctional = vectorPositiveFunctional pi xi hxi := by
    ext a
    rfl
  have hpi' : Representation.UnitaryEquivalent pi phi.positiveFunctional.gnsStarAlgHom := by
    rw [hpositive]
    exact hpi
  have hrep : Representation.UnitaryEquivalent
      (PureState.representative root phi.classOf).positiveFunctional.gnsStarAlgHom
      phi.positiveFunctional.gnsStarAlgHom :=
    PureState.representative_covers root phi
  exact ⟨phi.classOf, Representation.unitaryEquivalent_trans hpi'
    (Representation.unitaryEquivalent_symm hrep)⟩
end MX.C
end
section
noncomputable section
open Filter Topology
open scoped ComplexOrder ENNReal lp InnerProduct
namespace MX.C
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
namespace PureState
set_option maxHeartbeats 800000 in
abbrev SelectedGNS (root : PureState A) (j : GNSClass A) :=
  (representative root j).positiveFunctional.GNS
set_option maxHeartbeats 800000 in
noncomputable def selectedRepresentation (root : PureState A) (j : GNSClass A) :
    MX.A.Representation A (SelectedGNS root j) :=
  (representative root j).positiveFunctional.gnsStarAlgHom
set_option maxHeartbeats 800000 in
noncomputable def selectedVector (root : PureState A) (j : GNSClass A) :
    SelectedGNS root j :=
  (representative root j).positiveFunctional.gnsCyclicVector
set_option maxHeartbeats 800000 in
theorem norm_selectedVector (root : PureState A) (j : GNSClass A) :
    ‖selectedVector root j‖ = 1 :=
  norm_representative_gnsCyclicVector root j
set_option maxHeartbeats 800000 in
theorem selected_vectorFunctional (root : PureState A) (j : GNSClass A) :
    MX.A.Representation.vectorFunctional
      (selectedRepresentation root j) (selectedVector root j) =
        (representative root j).1 := by
  apply ContinuousLinearMap.ext
  intro a
  exact PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom
    (representative root j).positiveFunctional a
set_option maxHeartbeats 800000 in
noncomputable instance SelectedGNS.instNontrivial
    (root : PureState A) (j : GNSClass A) : Nontrivial (SelectedGNS root j) := by
  apply nontrivial_of_ne (selectedVector root j) 0
  intro hzero
  have hnorm := congrArg norm hzero
  simpa [norm_selectedVector] using hnorm
set_option maxHeartbeats 800000 in
theorem isIrreducible_selectedRepresentation (root : PureState A) (j : GNSClass A) :
    StarAlgHom.IsIrreducible (selectedRepresentation root j) := by
  apply isIrreducible_starAlgHom_of_isPureState
    (selectedRepresentation root j) (selectedVector root j)
    (norm_selectedVector root j)
    (denseRange_representative_gns_orbit root j)
  rw [selected_vectorFunctional]
  exact (representative root j).2
set_option maxHeartbeats 800000 in
theorem no_unitaryIntertwiner_selectedRepresentation (root : PureState A)
    {i j : GNSClass A} (hij : i ≠ j) (e : SelectedGNS root i ≃ₗᵢ[ℂ] SelectedGNS root j) :
    ¬ StarAlgHom.Intertwines (selectedRepresentation root i)
      (selectedRepresentation root j)
      (e : SelectedGNS root i →L[ℂ] SelectedGNS root j) := by
  intro he
  apply hij
  apply representative_injective_on_classes root
  refine ⟨e, ?_⟩
  intro a x
  have hx := congrArg
    (fun T : SelectedGNS root i →L[ℂ] SelectedGNS root j ↦ T x) (he a)
  simpa [selectedRepresentation, ContinuousLinearMap.comp_apply] using hx
set_option maxHeartbeats 800000 in
abbrev SAH (root : PureState A) :=
  MX.I.HilbertSum (SelectedGNS root)
set_option maxHeartbeats 800000 in
noncomputable def selectedEmbedding (root : PureState A) (j : GNSClass A) :
    SelectedGNS root j →L[ℂ] SAH root := by
  classical
  exact MX.I.coordinateEmbedding j
end PureState
namespace AtomicConstruction
open MX.A
open MX.I
set_option maxHeartbeats 800000 in
theorem exists_irreducible_pureAtomicShellModel
    (root : PureState A)
    (W : PureState.GNSClass A → ℕ →
      PureState.SAH root →L[ℂ]
        PureState.SAH root)
    (U V : PureState.GNSClass A → ℕ →
      Submodule ℂ (PureState.SAH root))
    [∀ i n, (U i n).HasOrthogonalProjection]
    [∀ i n, (V i n).HasOrthogonalProjection]
    [∀ i, (⨅ n, U i n).HasOrthogonalProjection]
    [∀ i, (⨅ n, V i n).HasOrthogonalProjection]
    (hU : ∀ i, Antitone (U i)) (hV : ∀ i, Antitone (V i))
    (hU0 : ∀ i, U i 0 = ⊤) (hV0 : ∀ i, V i 0 = ⊤)
    (hInitial : ∀ i n, ((W i n)†).comp (W i n) =
      Submodule.projectionShell (U i) n)
    (hFinal : ∀ i n, (W i n).comp ((W i n)†) =
      Submodule.projectionShell (V i) n)
    (hUinf : ∀ i, (⨅ n, U i n).starProjection =
      InnerProductSpace.rankOne ℂ
        (PureState.selectedEmbedding root i (PureState.selectedVector root i))
        (PureState.selectedEmbedding root i (PureState.selectedVector root i)))
    (hVinf : ∀ i, (⨅ n, V i n).starProjection =
      InnerProductSpace.rankOne ℂ
        (PureState.selectedEmbedding root root.classOf
          (PureState.selectedVector root root.classOf))
        (PureState.selectedEmbedding root root.classOf
          (PureState.selectedVector root root.classOf))) :
    ∃ L : PureState.GNSClass A →
        PureState.SAH root →L[ℂ]
          PureState.SAH root,
      (∀ i, L i ∈ unitary
        (PureState.SAH root →L[ℂ]
          PureState.SAH root)) ∧
      (∀ i, L i (PureState.selectedEmbedding root i
          (PureState.selectedVector root i)) =
        PureState.selectedEmbedding root root.classOf
          (PureState.selectedVector root root.classOf)) ∧
      (∀ i n, (L i).comp (Submodule.projectionShell (U i) n) = W i n) ∧
      MX.A.Representation.IsIrreducible
        (ambientInclusion
          (atomicRepresentation (PureState.selectedRepresentation root)) L) := by
  classical
  simpa [PureState.selectedEmbedding] using
    (exists_irreducible_atomicShellModel
    (PureState.selectedRepresentation root)
    (PureState.isIrreducible_selectedRepresentation root)
    (fun {i j} hij e ↦
      PureState.no_unitaryIntertwiner_selectedRepresentation root hij e)
    root.classOf (PureState.selectedVector root)
    (PureState.norm_selectedVector root)
    W U V hU hV hU0 hV0 hInitial hFinal hUinf hVinf)
end AtomicConstruction
end MX.C
end
end
section
open scoped NNReal Ring
namespace IsStarProjection
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
omit [PartialOrder A] [StarOrderedRing A] in
theorem unitary_conjugate {p : A} (hp : IsStarProjection p) (u : unitary A) :
    IsStarProjection ((u : A) * p * star (u : A)) := by
  constructor
  · rw [isIdempotentElem_iff]
    calc
      ((u : A) * p * star (u : A)) * ((u : A) * p * star (u : A)) =
          (u : A) * p * (star (u : A) * (u : A)) * p * star (u : A) := by
            simp only [mul_assoc]
      _ = (u : A) * p * p * star (u : A) := by
        rw [Unitary.star_mul_self_of_mem u.prop, mul_one]
      _ = (u : A) * (p * p) * star (u : A) := by simp only [mul_assoc]
      _ = (u : A) * p * star (u : A) := by rw [hp.isIdempotentElem.eq]
  · rw [isSelfAdjoint_iff]
    simp [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc]
def closeIntertwiner (p q : A) : A :=
  q * p + (1 - q) * (1 - p)
omit [PartialOrder A] [StarOrderedRing A] in
theorem closeIntertwiner_mul (p q : A) (hp : IsStarProjection p)
    (hq : IsStarProjection q) :
    closeIntertwiner p q * p = q * closeIntertwiner p q := by
  have hl : closeIntertwiner p q * p = q * p := by
    simp [closeIntertwiner, add_mul, mul_assoc, hp.isIdempotentElem.eq,
      hp.one_sub_mul_self]
  have hr : q * closeIntertwiner p q = q * p := by
    simp [closeIntertwiner, mul_add, ← mul_assoc, hq.isIdempotentElem.eq,
      hq.mul_one_sub_self]
  exact hl.trans hr.symm
omit [PartialOrder A] [StarOrderedRing A] in
theorem closeIntertwiner_sub_one (p q : A) (hp : IsStarProjection p) :
    closeIntertwiner p q - 1 = (q - p) * (2 * p - 1) := by
  simp only [closeIntertwiner]
  noncomm_ring [hp.isIdempotentElem.eq]
omit [PartialOrder A] [StarOrderedRing A] in
theorem norm_closeIntertwiner_sub_one (p q : A) [Nontrivial A]
    (hp : IsStarProjection p) :
    ‖closeIntertwiner p q - 1‖ = ‖p - q‖ := by
  rw [closeIntertwiner_sub_one p q hp]
  let s : unitary A := ⟨2 * p - 1, hp.two_mul_sub_one_mem_unitary⟩
  change ‖(q - p) * (s : A)‖ = ‖p - q‖
  rw [CStarRing.norm_mul_coe_unitary]
  exact norm_sub_rev q p
omit [PartialOrder A] [StarOrderedRing A] in
theorem isUnit_closeIntertwiner (p q : A) [Nontrivial A]
    (hp : IsStarProjection p) (hclose : ‖p - q‖ < 1) :
    IsUnit (closeIntertwiner p q) := by
  have hnear : ‖closeIntertwiner p q - (1 : A)‖ <
      (‖(↑((1 : Aˣ)⁻¹) : A)‖)⁻¹ := by
    simpa [norm_closeIntertwiner_sub_one p q hp] using hclose
  exact (Units.ofNearby (1 : Aˣ) (closeIntertwiner p q) hnear).isUnit
theorem exists_unitary_of_isUnit_of_mul_eq {x p q : A} (hx : IsUnit x)
    (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q) (hxp : x * p = q * x) :
    ∃ u : unitary A, (u : A) * p = q * u := by
  let a : A := star x * x
  let s : A := CFC.sqrt a
  let t : A := s⁻¹ʳ
  let u : A := x * t
  have ha_pos : IsStrictlyPositive a := by
    apply CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr
    exact ⟨x, hx, rfl⟩
  have hs_unit : IsUnit s := by
    exact ha_pos.isUnit_cfcSqrt a
  have hs_self : IsSelfAdjoint s := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have ht_self : IsSelfAdjoint t := hs_self.ringInverse
  have hu_unit : IsUnit u := hx.mul hs_unit.ringInverse
  have hstar : p * star x = star x * q := by
    have := congrArg star hxp
    simpa [star_mul, hp.star_eq, hq.star_eq] using this
  have ha_comm : Commute a p := by
    rw [commute_iff_eq]
    dsimp only [a]
    calc
      star x * x * p = star x * (x * p) := by rw [mul_assoc]
      _ = star x * (q * x) := by rw [hxp]
      _ = (star x * q) * x := by rw [mul_assoc]
      _ = (p * star x) * x := by rw [hstar]
      _ = p * (star x * x) := by rw [mul_assoc]
  have hs_comm : Commute s p := by
    dsimp only [s]
    simpa [CFC.sqrt] using ha_comm.cfcₙ_nnreal NNReal.sqrt
  have ht_comm : Commute t p := by
    dsimp only [t]
    rw [Ring.inverse_of_isUnit hs_unit]
    exact Commute.units_inv_left (by simpa using hs_comm)
  have hu_star_mul : star u * u = 1 := by
    dsimp only [u]
    rw [star_mul, ht_self.star_eq]
    calc
      t * star x * (x * t) = t * (star x * x) * t := by simp only [mul_assoc]
      _ = t * a * t := rfl
      _ = t * (s * s) * t := by rw [CFC.sqrt_mul_sqrt_self a ha_pos.nonneg]
      _ = (t * s) * (s * t) := by simp only [mul_assoc]
      _ = 1 := by
        rw [show t * s = 1 by exact Ring.inverse_mul_cancel s hs_unit,
          show s * t = 1 by exact Ring.mul_inverse_cancel s hs_unit, one_mul]
  have hu_mem : u ∈ unitary A := hu_unit.mem_unitary_of_star_mul_self hu_star_mul
  let U : unitary A := ⟨u, hu_mem⟩
  refine ⟨U, ?_⟩
  change u * p = q * u
  dsimp only [u]
  calc
    x * t * p = x * (t * p) := by rw [mul_assoc]
    _ = x * (p * t) := by rw [ht_comm.eq]
    _ = (x * p) * t := by rw [mul_assoc]
    _ = (q * x) * t := by rw [hxp]
    _ = q * (x * t) := by rw [mul_assoc]
theorem exists_unitary_conjugate_of_norm_sub_lt_one {p q : A} [Nontrivial A]
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hclose : ‖p - q‖ < 1) :
    ∃ u : unitary A, (u : A) * p * star u = q := by
  have hx := isUnit_closeIntertwiner p q hp hclose
  obtain ⟨u, hu⟩ := exists_unitary_of_isUnit_of_mul_eq hx hp.isSelfAdjoint
    hq.isSelfAdjoint (closeIntertwiner_mul p q hp hq)
  refine ⟨u, ?_⟩
  rw [hu, mul_assoc, Unitary.coe_mul_star_self, mul_one]
end IsStarProjection
end
section
namespace MX.C
variable {A : Type*} [Semiring A] [StarRing A]
def matchedLink (g t : unitary A) (e : A) : A :=
  star (g : A) * (t : A) * e
theorem matchedLink_supports (g t : unitary A) (e f : A)
    (he : IsStarProjection e)
    (hmatch : (t : A) * e * star (t : A) = (g : A) * f * star (g : A)) :
    star (matchedLink g t e) * matchedLink g t e = e ∧
      matchedLink g t e * star (matchedLink g t e) = f := by
  constructor
  · simp only [matchedLink, star_mul, star_star, he.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (g : A) (star (g : A)) ((t : A) * e),
      Unitary.mul_star_self_of_mem g.prop, one_mul,
      ← mul_assoc (star (t : A)) (t : A) e,
      Unitary.star_mul_self_of_mem t.prop, one_mul, he.isIdempotentElem.eq]
  · calc
      matchedLink g t e * star (matchedLink g t e) =
          star (g : A) * ((t : A) * e * star (t : A)) * (g : A) := by
            simp only [matchedLink, star_mul, star_star, he.isSelfAdjoint.star_eq]
            rw [mul_assoc (star (g : A) * (t : A)) e
              (e * (star (t : A) * (g : A)))]
            rw [← mul_assoc e e (star (t : A) * (g : A)), he.isIdempotentElem.eq]
            simp only [mul_assoc]
      _ = star (g : A) * ((g : A) * f * star (g : A)) * (g : A) := by rw [hmatch]
      _ = f := by
        simp only [mul_assoc]
        rw [Unitary.star_mul_self_of_mem g.prop, mul_one,
          ← mul_assoc (star (g : A)) (g : A) f,
          Unitary.star_mul_self_of_mem g.prop, one_mul]
end MX.C
end
section
namespace MX.I
variable {H ι : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def commonFixedSubspace (Q : ι → H →L[ℂ] H) : Submodule ℂ H :=
  ⨅ i, (Q i - 1).ker
@[simp]
theorem mem_commonFixedSubspace_iff (Q : ι → H →L[ℂ] H) (x : H) :
    x ∈ commonFixedSubspace Q ↔ ∀ i, Q i x = x := by
  simp [commonFixedSubspace, sub_eq_zero]
theorem isClosed_commonFixedSubspace (Q : ι → H →L[ℂ] H) :
    IsClosed (commonFixedSubspace Q : Set H) := by
  rw [show (commonFixedSubspace Q : Set H) =
      ⋂ i, ((Q i - 1).ker : Set H) by
    ext x
    simp [commonFixedSubspace]]
  exact isClosed_iInter fun i ↦ (Q i - 1).isClosed_ker
def commonFixedClosedSubspace (Q : ι → H →L[ℂ] H) : ClosedSubmodule ℂ H where
  toSubmodule := commonFixedSubspace Q
  isClosed' := isClosed_commonFixedSubspace Q
noncomputable instance instHasOrthogonalProjectionCommonFixedSubspace [CompleteSpace H]
    (Q : ι → H →L[ℂ] H) : (commonFixedSubspace Q).HasOrthogonalProjection := by
  let K := commonFixedClosedSubspace Q
  change K.toSubmodule.HasOrthogonalProjection
  infer_instance
noncomputable def commonFixedProjection [CompleteSpace H] (Q : ι → H →L[ℂ] H) :
    H →L[ℂ] H :=
  (commonFixedSubspace Q).starProjection
variable [CompleteSpace H]
theorem commonFixedProjection_mem (Q : ι → H →L[ℂ] H) (x : H) :
    commonFixedProjection Q x ∈ commonFixedSubspace Q := by
  exact Submodule.starProjection_apply_mem _ _
theorem commonFixedProjection_apply_fixed (Q : ι → H →L[ℂ] H)
    (i : ι) (x : H) :
    Q i (commonFixedProjection Q x) = commonFixedProjection Q x :=
  (mem_commonFixedSubspace_iff Q _).mp (commonFixedProjection_mem Q x) i
theorem adjoint_commonFixedProjection (Q : ι → H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (commonFixedProjection Q) = commonFixedProjection Q := by
  exact Submodule.starProjection_isSymmetric
    (commonFixedSubspace Q) |>.clm_adjoint_eq
theorem commonFixedProjection_idempotent (Q : ι → H →L[ℂ] H) :
    commonFixedProjection Q * commonFixedProjection Q = commonFixedProjection Q := by
  exact Submodule.isIdempotentElem_starProjection
    (commonFixedSubspace Q)
@[simp]
theorem commonFixedProjection_eq_self_iff (Q : ι → H →L[ℂ] H) (x : H) :
    commonFixedProjection Q x = x ↔ x ∈ commonFixedSubspace Q := by
  exact Submodule.starProjection_eq_self_iff
end MX.I
end
section
open Filter
namespace MX.A
variable {A H : Type*}
variable [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem inner_map_eq_of_compression_tendsto
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hpi : Continuous pi)
    (q : ℕ → A) (phi : A →ₗ[ℂ] ℂ) (b : A) (x y : H)
    (hq_star : ∀ n, star (q n) = q n)
    (hx : ∀ n, pi (q n) x = x) (hy : ∀ n, pi (q n) y = y)
    (hcompression :
      Tendsto (fun n ↦ q n * b * q n - (phi b) • q n) atTop (nhds 0)) :
    inner ℂ x (pi b y) = phi b * inner ℂ x y := by
  have hop :
      Tendsto (fun n ↦ pi (q n * b * q n - (phi b) • q n)) atTop (nhds 0) := by
    change Tendsto (pi ∘ fun n ↦ q n * b * q n - (phi b) • q n) atTop (nhds 0)
    simpa only [map_zero] using (hpi.tendsto 0).comp hcompression
  have happ :
      Tendsto (fun n ↦ pi (q n * b * q n - (phi b) • q n) y) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℂ H y).continuous.tendsto 0).comp hop
  have hinner :
      Tendsto
        (fun n ↦ inner ℂ x (pi (q n * b * q n - (phi b) • q n) y))
        atTop (nhds 0) := by
    simpa only [inner_sub_right, inner_smul_right, inner_zero_right, map_sub, map_mul, map_smul,
      sub_apply, mul_apply_eq_comp, smul_apply] using
      (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) happ
  have hcoeff (n : ℕ) :
      inner ℂ x (pi (q n * b * q n - (phi b) • q n) y) =
        inner ℂ x (pi b y) - phi b * inner ℂ x y := by
    have hself : ContinuousLinearMap.adjoint (pi (q n)) = pi (q n) := by
      calc
        ContinuousLinearMap.adjoint (pi (q n)) = star (pi (q n)) := by
          rw [ContinuousLinearMap.star_eq_adjoint]
        _ = pi (star (q n)) := (map_star pi (q n)).symm
        _ = pi (q n) := by rw [hq_star n]
    calc
      inner ℂ x (pi (q n * b * q n - (phi b) • q n) y) =
          inner ℂ x (pi (q n) (pi b (pi (q n) y))) -
            inner ℂ x ((phi b) • pi (q n) y) := by
              simp only [map_sub, map_mul, map_smul, ContinuousLinearMap.sub_apply,
                ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, inner_sub_right]
      _ = inner ℂ x (pi (q n) (pi b y)) -
            inner ℂ x ((phi b) • y) := by rw [hy n]
      _ = inner ℂ (pi (q n) x) (pi b y) -
            inner ℂ x ((phi b) • y) := by
              simpa [hself] using
                (ContinuousLinearMap.adjoint_inner_right (pi (q n)) x (pi b y))
      _ = inner ℂ x (pi b y) - phi b * inner ℂ x y := by
            rw [hx n, inner_smul_right]
  have hconstant :
      Tendsto
        (fun _ : ℕ ↦ inner ℂ x (pi b y) - phi b * inner ℂ x y)
        atTop (nhds 0) :=
    hinner.congr' (Filter.Eventually.of_forall fun n ↦ hcoeff n)
  have hconst :
      Tendsto
        (fun _ : ℕ ↦ inner ℂ x (pi b y) - phi b * inner ℂ x y)
        atTop (nhds (inner ℂ x (pi b y) - phi b * inner ℂ x y)) :=
    tendsto_const_nhds
  have hz : inner ℂ x (pi b y) - phi b * inner ℂ x y = 0 :=
    tendsto_nhds_unique hconst hconstant
  exact sub_eq_zero.mp hz
theorem projection_comp_map_comp_projection_eq
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hpi : Continuous pi)
    (q : ℕ → A) (phi : A →ₗ[ℂ] ℂ) (b : A)
    (hq_star : ∀ n, star (q n) = q n)
    (hcompression :
      Tendsto (fun n ↦ q n * b * q n - (phi b) • q n) atTop (nhds 0))
    (P : H →L[ℂ] H) (hP_star : ContinuousLinearMap.adjoint P = P)
    (hP_idem : P * P = P)
    (hP_fixed : ∀ (n : ℕ) (z : H), pi (q n) (P z) = P z) :
    P * pi b * P = (phi b) • P := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_left ℂ
  intro w
  have hcoeff := inner_map_eq_of_compression_tendsto pi hpi q phi b (P w) (P z)
    hq_star (fun n ↦ hP_fixed n w) (fun n ↦ hP_fixed n z) hcompression
  have hPPinner : inner ℂ (P w) (P z) = inner ℂ w (P z) := by
    have hPP : P (P z) = P z := by
      have := congrArg (fun T : H →L[ℂ] H ↦ T z) hP_idem
      simpa using this
    calc
      inner ℂ (P w) (P z) =
          inner ℂ w (ContinuousLinearMap.adjoint P (P z)) := by
            symm
            exact ContinuousLinearMap.adjoint_inner_right P w (P z)
      _ = inner ℂ w (P z) := by rw [hP_star, hPP]
  calc
    inner ℂ w ((P * pi b * P) z) = inner ℂ w (P (pi b (P z))) := rfl
    _ = inner ℂ (P w) (pi b (P z)) := by
      simpa [hP_star] using
        (ContinuousLinearMap.adjoint_inner_right P w (pi b (P z)))
    _ = phi b * inner ℂ (P w) (P z) := hcoeff
    _ = phi b * inner ℂ w (P z) := congrArg (fun c : ℂ ↦ phi b * c) hPPinner
    _ = inner ℂ w (((phi b) • P) z) := by
      simp [inner_smul_right]
theorem commonFixedProjection_comp_map_comp_eq
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hpi : Continuous pi)
    (q : ℕ → A) (phi : A →ₗ[ℂ] ℂ) (b : A)
    (hq_star : ∀ n, star (q n) = q n)
    (hcompression :
      Tendsto (fun n ↦ q n * b * q n - (phi b) • q n) atTop (nhds 0)) :
    let P := MX.I.commonFixedProjection
      (fun n ↦ pi (q n))
    P * pi b * P = (phi b) • P := by
  let Q : ℕ → H →L[ℂ] H := fun n ↦ pi (q n)
  let P := MX.I.commonFixedProjection Q
  exact projection_comp_map_comp_projection_eq pi hpi q phi b hq_star hcompression P
    (MX.I.adjoint_commonFixedProjection Q)
    (MX.I.commonFixedProjection_idempotent Q)
    (fun n z ↦ MX.I.commonFixedProjection_apply_fixed Q n z)
theorem projection_eq_rankOne_of_dense_orbit
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (phi : A →ₗ[ℂ] ℂ)
    (P : H →L[ℂ] H) (eta : H)
    (hPeta : P eta = eta)
    (hcompression : ∀ b : A, P * pi b * P = (phi b) • P)
    (hphi : ∀ b : A, phi b = inner ℂ eta (pi b eta))
    (hdense : DenseRange (fun b : A ↦ pi b eta)) :
    P = InnerProductSpace.rankOne ℂ eta eta := by
  apply ContinuousLinearMap.ext
  intro x
  induction x using hdense.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih b =>
      have happ := congrArg (fun T : H →L[ℂ] H ↦ T eta) (hcompression b)
      have hPb : P (pi b eta) = phi b • eta := by
        simpa [hPeta] using happ
      calc
        P (pi b eta) = phi b • eta := hPb
        _ = inner ℂ eta (pi b eta) • eta := by rw [hphi b]
        _ = InnerProductSpace.rankOne ℂ eta eta (pi b eta) := by
          rw [InnerProductSpace.rankOne_apply]
end MX.A
end
section
open Filter Topology
open scoped ENNReal lp InnerProduct
namespace MX.A
open MX.I
universe u v w
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
theorem commonFixedSubspace_eq_iInf_range
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (pi : Representation A H) (q : ℕ → A) (hq : ∀ n, IsStarProjection (q n)) :
    commonFixedSubspace (fun n ↦ pi (q n)) = ⨅ n, (pi (q n)).range := by
  ext x
  rw [mem_commonFixedSubspace_iff, Submodule.mem_iInf]
  apply forall_congr'
  intro n
  exact (LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap
      ((hq n).map pi).isIdempotentElem)).symm
theorem starProjection_eq_commonFixedProjection_of_range_iInf
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (pi : Representation A H) (q : ℕ → A) (hq : ∀ n, IsStarProjection (q n))
    (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (hPrange : P.range = ⨅ n, (pi (q n)).range) :
    P = commonFixedProjection (fun n ↦ pi (q n)) := by
  obtain ⟨hProjection, hPeq⟩ :=
    isStarProjection_iff_eq_starProjection_range.mp hP
  have hrange : P.range = commonFixedSubspace (fun n ↦ pi (q n)) :=
    hPrange.trans (commonFixedSubspace_eq_iInf_range pi q hq).symm
  simpa only [commonFixedProjection, hrange] using hPeq
theorem projection_apply_eq_self_of_vectorFunctional_eq_one
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (pi : Representation A H) (p : A) (hp : IsStarProjection p)
    (xi : H) (hxi : ‖xi‖ = 1)
    (hvalue : Representation.vectorFunctional pi xi p = 1) :
    pi p xi = xi := by
  have hcomp : IsStarProjection (1 - p) := hp.one_sub
  have hfunctional :
      Representation.vectorFunctional pi xi (star (1 - p) * (1 - p)) = 0 := by
    rw [hcomp.isSelfAdjoint.star_eq, hcomp.isIdempotentElem.eq, map_sub,
      Representation.vectorFunctional_one pi hxi, hvalue, sub_self]
  have hinner : inner ℂ (pi (1 - p) xi) (pi (1 - p) xi) = 0 := by
    rw [← Representation.vectorFunctional_star_mul]
    exact hfunctional
  have hzero : pi (1 - p) xi = 0 := inner_self_eq_zero.mp hinner
  have hsub : xi - pi p xi = 0 := by
    simpa [map_sub, map_one] using hzero
  exact (sub_eq_zero.mp hsub).symm
theorem vectorFunctional_eq_of_compression_tendsto
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (pi : Representation A H) (q : ℕ → A) (phi : A →L[ℂ] ℂ)
    (hq_star : ∀ n, star (q n) = q n)
    (hcompression : ∀ b : A,
      Tendsto (fun n ↦ q n * b * q n - phi b • q n) atTop (nhds 0))
    (eta : H) (heta : ‖eta‖ = 1)
    (hfixed : ∀ n, pi (q n) eta = eta) :
    Representation.vectorFunctional pi eta = phi := by
  apply ContinuousLinearMap.ext
  intro b
  have hcoeff := inner_map_eq_of_compression_tendsto pi
    (Representation.continuousLinearMap pi).continuous q phi b eta eta
    hq_star hfixed hfixed (hcompression b)
  have hself : inner ℂ eta eta = 1 := by
    rw [inner_self_eq_norm_sq_to_K, heta]
    norm_num
  change inner ℂ eta (pi b eta) = phi b
  calc
    inner ℂ eta (pi b eta) = phi b * inner ℂ eta eta := hcoeff
    _ = phi b := by rw [hself, mul_one]
theorem commonFixedProjection_eq_rankOne_of_dense_orbit
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (pi : Representation A H) (q : ℕ → A) (phi : A →L[ℂ] ℂ) (xi : H)
    (hq_star : ∀ n, star (q n) = q n)
    (hcompression : ∀ b : A,
      Tendsto (fun n ↦ q n * b * q n - phi b • q n) atTop (nhds 0))
    (hfixed : ∀ n, pi (q n) xi = xi)
    (hphi : ∀ b : A, phi b = inner ℂ xi (pi b xi))
    (hdense : DenseRange (StarAlgHom.orbitMap pi xi)) :
    commonFixedProjection (fun n ↦ pi (q n)) =
      InnerProductSpace.rankOne ℂ xi xi := by
  let Q : ℕ → H →L[ℂ] H := fun n ↦ pi (q n)
  let P := commonFixedProjection Q
  apply projection_eq_rankOne_of_dense_orbit pi phi P xi
  · exact (commonFixedProjection_eq_self_iff Q xi).2
      ((mem_commonFixedSubspace_iff Q xi).2 hfixed)
  · intro b
    exact commonFixedProjection_comp_map_comp_eq pi
      (Representation.continuousLinearMap pi).continuous q phi b hq_star
      (hcompression b)
  · exact hphi
  · exact hdense
theorem commonFixedProjection_eq_zero_of_no_unitary
    {H : Type v} {K : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K]
    (pi : Representation A H) (rho : Representation A K)
    (q : ℕ → A) (phi : A →L[ℂ] ℂ) (xi : H)
    (hq_star : ∀ n, star (q n) = q n)
    (hcompression : ∀ b : A,
      Tendsto (fun n ↦ q n * b * q n - phi b • q n) atTop (nhds 0))
    (hxiState : ∀ b : A, inner ℂ xi (pi b xi) = phi b)
    (hxiCyclic : DenseRange (StarAlgHom.orbitMap pi xi))
    (hrho : StarAlgHom.IsIrreducible rho)
    (hno : ∀ U : H ≃ₗᵢ[ℂ] K,
      ¬ StarAlgHom.Intertwines pi rho (U : H →L[ℂ] K)) :
    commonFixedProjection (fun n ↦ rho (q n)) = 0 := by
  let Q : ℕ → K →L[ℂ] K := fun n ↦ rho (q n)
  let P := commonFixedProjection Q
  by_contra hP
  have hex : ∃ z : K, P z ≠ 0 := by
    by_contra h
    push_neg at h
    apply hP
    ext z
    exact h z
  obtain ⟨z, hz⟩ := hex
  let r : ℝ := ‖P z‖
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hz
  let eta : K := ((r⁻¹ : ℝ) : ℂ) • P z
  have heta_norm : ‖eta‖ = 1 := by
    dsimp only [eta]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hr]
  have heta_ne : eta ≠ 0 := norm_ne_zero_iff.mp (by rw [heta_norm]; exact one_ne_zero)
  have heta_fixed (n : ℕ) : rho (q n) eta = eta := by
    dsimp only [eta]
    rw [map_smul]
    exact congrArg (fun y : K ↦ ((r⁻¹ : ℝ) : ℂ) • y)
      (commonFixedProjection_apply_fixed Q n z)
  have heta_state (b : A) : inner ℂ eta (rho b eta) = phi b := by
    have h := inner_map_eq_of_compression_tendsto rho
      (Representation.continuousLinearMap rho).continuous q phi b eta eta
      hq_star heta_fixed heta_fixed (hcompression b)
    have hself : inner ℂ eta eta = 1 := by
      rw [inner_self_eq_norm_sq_to_K, heta_norm]
      norm_num
    calc
      inner ℂ eta (rho b eta) = phi b * inner ℂ eta eta := h
      _ = phi b := by rw [hself, mul_one]
  have hrho' : Representation.IsIrreducible rho :=
    (Representation.isIrreducible_iff_starAlgHom rho).2 hrho
  have hetaCyclic : DenseRange (StarAlgHom.orbitMap rho eta) :=
    Representation.denseRange_orbitMap_of_isIrreducible rho hrho' heta_ne
  obtain ⟨U, hU, -⟩ := StarAlgHom.existsUnique_pointedCyclicTransport
    pi rho xi eta hxiCyclic hetaCyclic (fun b ↦ (hxiState b).trans (heta_state b).symm)
  exact hno U hU.2.2
theorem iInf_range_atomicRepresentation_eq_span
    {I : Type v} {H : I → Type w}
    [DecidableEq I]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (pi : ∀ i, Representation A (H i))
    (q : ℕ → A) (hq : ∀ n, IsStarProjection (q n))
    (i : I) (xi : H i) (hxi : ‖xi‖ = 1)
    (hsame : commonFixedProjection (fun n ↦ pi i (q n)) =
      InnerProductSpace.rankOne ℂ xi xi)
    (hother : ∀ j, j ≠ i →
      commonFixedProjection (fun n ↦ pi j (q n)) = 0) :
    (⨅ n, (atomicRepresentation pi (q n)).range) =
      ℂ ∙ coordinateEmbedding i xi := by
  let Q (j : I) : ℕ → H j →L[ℂ] H j := fun n ↦ pi j (q n)
  have hxiCommon : xi ∈ commonFixedSubspace (Q i) := by
    rw [← commonFixedProjection_eq_self_iff]
    rw [hsame]
    simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hxi]
  have hxiFixed : ∀ n, pi i (q n) xi = xi :=
    (mem_commonFixedSubspace_iff (Q i) xi).1 hxiCommon
  apply le_antisymm
  · intro x hx
    have hfixed (n : ℕ) : atomicRepresentation pi (q n) x = x := by
      rcases (Submodule.mem_iInf
        (fun n ↦ (atomicRepresentation pi (q n)).range)).mp hx n with ⟨y, rfl⟩
      change atomicRepresentation pi (q n)
          (atomicRepresentation pi (q n) y) = atomicRepresentation pi (q n) y
      rw [← ContinuousLinearMap.mul_apply, ← map_mul,
        (hq n).isIdempotentElem.eq]
    have hfiberFixed (j : I) : ∀ n, pi j (q n) (x j) = x j := by
      intro n
      exact congrArg (fun y : HilbertSum H ↦ y j) (hfixed n)
    have hfiberProjection (j : I) : commonFixedProjection (Q j) (x j) = x j :=
      (commonFixedProjection_eq_self_iff (Q j) (x j)).2
        ((mem_commonFixedSubspace_iff (Q j) (x j)).2 (hfiberFixed j))
    refine Submodule.mem_span_singleton.mpr ⟨inner ℂ xi (x i), ?_⟩
    apply lp.ext
    funext j
    by_cases hji : j = i
    · subst j
      have hi := hfiberProjection i
      rw [hsame] at hi
      simpa [coordinateEmbedding_apply, InnerProductSpace.rankOne_apply] using hi
    · have hj := hfiberProjection j
      rw [hother j hji] at hj
      have hxj : x j = 0 := by simpa using hj.symm
      simp [coordinateEmbedding_apply, lp.coeFn_single, hji, hxj]
  · intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply (Submodule.mem_iInf
      (fun n ↦ (atomicRepresentation pi (q n)).range)).mpr
    intro n
    refine ⟨c • coordinateEmbedding i xi, ?_⟩
    calc
      atomicRepresentation pi (q n) (c • coordinateEmbedding i xi) =
          c • atomicRepresentation pi (q n) (coordinateEmbedding i xi) :=
        map_smul _ _ _
      _ = c • lp.single 2 i (pi i (q n) xi) := by
        rw [coordinateEmbedding_apply, atomicRepresentation_single]
      _ = c • coordinateEmbedding i xi := by
        rw [hxiFixed n, coordinateEmbedding_apply]
end MX.A
end
section
open Filter Topology
open scoped InnerProduct
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem IsStarProjection.map_representation
    (pi : Representation A H) {p : A} (hp : IsStarProjection p) :
    IsStarProjection (pi p) := by
  constructor
  · rw [isIdempotentElem_iff, ← map_mul, hp.isIdempotentElem.eq]
  · rw [isSelfAdjoint_iff, ← map_star, hp.isSelfAdjoint.star_eq]
theorem exists_represented_strongSums_of_sourceShells
    (pi : Representation A H)
    (p q w : ℕ → A)
    (hp : ∀ n, IsStarProjection (p n))
    (hq : ∀ n, IsStarProjection (q n))
    (hp0 : p 0 = 1) (hq0 : q 0 = 1)
    (hp_le : ∀ ⦃m n : ℕ⦄, m ≤ n → p m * p n = p n)
    (hq_le : ∀ ⦃m n : ℕ⦄, m ≤ n → q m * q n = q n)
    (hInitial : ∀ n, star (w n) * w n = p n - p (n + 1))
    (hFinal : ∀ n, w n * star (w n) = q n - q (n + 1)) :
    let U : ℕ → Submodule ℂ H := fun n ↦ (pi (p n)).range
    let V : ℕ → Submodule ℂ H := fun n ↦ (pi (q n)).range
    ∃ S T PU PV : H →L[ℂ] H,
      ContinuousLinearMap.StronglyConverges
        (ContinuousLinearMap.partialSum (fun n ↦ pi (w n))) atTop S ∧
      ContinuousLinearMap.StronglyConverges
        (ContinuousLinearMap.partialSum (fun n ↦ (pi (w n))†)) atTop T ∧
      T = S† ∧
      IsStarProjection PU ∧ PU.range = ⨅ n, U n ∧
      IsStarProjection PV ∧ PV.range = ⨅ n, V n ∧
      (S†).comp S = 1 - PU ∧
      S.comp (S†) = 1 - PV := by
  dsimp only
  let U : ℕ → Submodule ℂ H := fun n ↦ (pi (p n)).range
  let V : ℕ → Submodule ℂ H := fun n ↦ (pi (q n)).range
  have hpPi (n : ℕ) : IsStarProjection (pi (p n)) :=
    IsStarProjection.map_representation pi (hp n)
  have hqPi (n : ℕ) : IsStarProjection (pi (q n)) :=
    IsStarProjection.map_representation pi (hq n)
  have hUdata (n : ℕ) : ∃ (_ : (U n).HasOrthogonalProjection),
      pi (p n) = (U n).starProjection := by
    simpa [U] using
      (isStarProjection_iff_eq_starProjection_range.mp (hpPi n))
  have hVdata (n : ℕ) : ∃ (_ : (V n).HasOrthogonalProjection),
      pi (q n) = (V n).starProjection := by
    simpa [V] using
      (isStarProjection_iff_eq_starProjection_range.mp (hqPi n))
  letI hUprojection (n : ℕ) : (U n).HasOrthogonalProjection := (hUdata n).choose
  letI hVprojection (n : ℕ) : (V n).HasOrthogonalProjection := (hVdata n).choose
  have hUproj (n : ℕ) : pi (p n) = (U n).starProjection := (hUdata n).choose_spec
  have hVproj (n : ℕ) : pi (q n) = (V n).starProjection := (hVdata n).choose_spec
  have hUclosed (n : ℕ) : IsClosed (U n : Set H) := by
    exact ContinuousLinearMap.IsIdempotentElem.isClosed_range (hpPi n).isIdempotentElem
  have hVclosed (n : ℕ) : IsClosed (V n : Set H) := by
    exact ContinuousLinearMap.IsIdempotentElem.isClosed_range (hqPi n).isIdempotentElem
  letI : IsClosed ((⨅ n, U n : Submodule ℂ H) : Set H) := by
    simpa only [Submodule.coe_iInf] using isClosed_iInter hUclosed
  letI : IsClosed ((⨅ n, V n : Submodule ℂ H) : Set H) := by
    simpa only [Submodule.coe_iInf] using isClosed_iInter hVclosed
  letI : CompleteSpace (⨅ n, U n : Submodule ℂ H) := inferInstance
  letI : CompleteSpace (⨅ n, V n : Submodule ℂ H) := inferInstance
  letI : (⨅ n, U n).HasOrthogonalProjection := inferInstance
  letI : (⨅ n, V n).HasOrthogonalProjection := inferInstance
  have hUanti : Antitone U := by
    intro m n hmn
    rintro x ⟨y, rfl⟩
    refine ⟨pi (p n) y, ?_⟩
    have heq : pi (p m) * pi (p n) = pi (p n) := by
      rw [← map_mul, hp_le hmn]
    exact congrArg (fun T : H →L[ℂ] H ↦ T y) heq
  have hVanti : Antitone V := by
    intro m n hmn
    rintro x ⟨y, rfl⟩
    refine ⟨pi (q n) y, ?_⟩
    have heq : pi (q m) * pi (q n) = pi (q n) := by
      rw [← map_mul, hq_le hmn]
    exact congrArg (fun T : H →L[ℂ] H ↦ T y) heq
  have hU0 : U 0 = ⊤ := by
    rw [← Submodule.range_starProjection (U 0), ← hUproj, hp0, map_one]
    exact LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  have hV0 : V 0 = ⊤ := by
    rw [← Submodule.range_starProjection (V 0), ← hVproj, hq0, map_one]
    exact LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  have hInitialPi (n : ℕ) :
      ((pi (w n))†).comp (pi (w n)) = Submodule.projectionShell U n := by
    change star (pi (w n)) * pi (w n) = _
    rw [← map_star, ← map_mul, hInitial, map_sub, hUproj, hUproj]
    rfl
  have hFinalPi (n : ℕ) :
      (pi (w n)).comp ((pi (w n))†) = Submodule.projectionShell V n := by
    change pi (w n) * star (pi (w n)) = _
    rw [← map_star, ← map_mul, hFinal, map_sub, hVproj, hVproj]
    rfl
  obtain ⟨S, T, hS, hT, _, _, hAdj, hProdU, hProdV⟩ :=
    ContinuousLinearMap.exists_strongSums_of_projectionShells
      (fun n ↦ pi (w n)) U V hUanti hVanti hU0 hV0 hInitialPi hFinalPi
  exact ⟨S, T, (⨅ n, U n).starProjection, (⨅ n, V n).starProjection,
    hS, hT, hAdj, isStarProjection_starProjection, Submodule.range_starProjection _,
    isStarProjection_starProjection, Submodule.range_starProjection _, hProdU, hProdV⟩
theorem exists_represented_unitaryCompletion_of_sourceShells
    (pi : Representation A H) (e : H ≃ₗᵢ[ℂ] H)
    (p q w : ℕ → A)
    (hp : ∀ n, IsStarProjection (p n))
    (hq : ∀ n, IsStarProjection (q n))
    (hp0 : p 0 = 1) (hq0 : q 0 = 1)
    (hp_le : ∀ ⦃m n : ℕ⦄, m ≤ n → p m * p n = p n)
    (hq_le : ∀ ⦃m n : ℕ⦄, m ≤ n → q m * q n = q n)
    (hInitial : ∀ n, star (w n) * w n = p n - p (n + 1))
    (hFinal : ∀ n, w n * star (w n) = q n - q (n + 1))
    (hUnitary : ∀ n, (e : H →L[ℂ] H).comp
      (pi (p n - p (n + 1))) = pi (w n)) :
    let U : ℕ → Submodule ℂ H := fun n ↦ (pi (p n)).range
    let V : ℕ → Submodule ℂ H := fun n ↦ (pi (q n)).range
    ∃ S T P Q R : H →L[ℂ] H,
      ContinuousLinearMap.StronglyConverges
        (ContinuousLinearMap.partialSum (fun n ↦ pi (w n))) atTop S ∧
      ContinuousLinearMap.StronglyConverges
        (ContinuousLinearMap.partialSum (fun n ↦ (pi (w n))†)) atTop T ∧
      ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ T = S† ∧
      IsStarProjection P ∧ P.range = ⨅ n, U n ∧
      IsStarProjection Q ∧ Q.range = ⨅ n, V n ∧
      (S†).comp S = 1 - P ∧ S.comp (S†) = 1 - Q ∧
      (e : H →L[ℂ] H) = S + R ∧
      R = (e : H →L[ℂ] H).comp P ∧
      (R†).comp R = P ∧ R.comp (R†) = Q ∧
      R = (Q.comp R).comp P ∧
      (∀ x, x ∈ ⨅ n, U n ↔ e x ∈ ⨅ n, V n) := by
  dsimp only
  let U : ℕ → Submodule ℂ H := fun n ↦ (pi (p n)).range
  let V : ℕ → Submodule ℂ H := fun n ↦ (pi (q n)).range
  have hpPi (n : ℕ) : IsStarProjection (pi (p n)) :=
    IsStarProjection.map_representation pi (hp n)
  have hqPi (n : ℕ) : IsStarProjection (pi (q n)) :=
    IsStarProjection.map_representation pi (hq n)
  have hUdata (n : ℕ) : ∃ (_ : (U n).HasOrthogonalProjection),
      pi (p n) = (U n).starProjection := by
    simpa [U] using
      (isStarProjection_iff_eq_starProjection_range.mp (hpPi n))
  have hVdata (n : ℕ) : ∃ (_ : (V n).HasOrthogonalProjection),
      pi (q n) = (V n).starProjection := by
    simpa [V] using
      (isStarProjection_iff_eq_starProjection_range.mp (hqPi n))
  letI hUprojection (n : ℕ) : (U n).HasOrthogonalProjection :=
    (hUdata n).choose
  letI hVprojection (n : ℕ) : (V n).HasOrthogonalProjection :=
    (hVdata n).choose
  have hUproj (n : ℕ) : pi (p n) = (U n).starProjection :=
    (hUdata n).choose_spec
  have hVproj (n : ℕ) : pi (q n) = (V n).starProjection :=
    (hVdata n).choose_spec
  have hUclosed (n : ℕ) : IsClosed (U n : Set H) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (hpPi n).isIdempotentElem
  have hVclosed (n : ℕ) : IsClosed (V n : Set H) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range
      (hqPi n).isIdempotentElem
  letI : IsClosed ((⨅ n, U n : Submodule ℂ H) : Set H) := by
    simpa only [Submodule.coe_iInf] using isClosed_iInter hUclosed
  letI : IsClosed ((⨅ n, V n : Submodule ℂ H) : Set H) := by
    simpa only [Submodule.coe_iInf] using isClosed_iInter hVclosed
  letI : CompleteSpace (⨅ n, U n : Submodule ℂ H) := inferInstance
  letI : CompleteSpace (⨅ n, V n : Submodule ℂ H) := inferInstance
  letI : (⨅ n, U n).HasOrthogonalProjection := inferInstance
  letI : (⨅ n, V n).HasOrthogonalProjection := inferInstance
  have hUanti : Antitone U := by
    intro m n hmn
    rintro x ⟨y, rfl⟩
    refine ⟨pi (p n) y, ?_⟩
    have heq : pi (p m) * pi (p n) = pi (p n) := by
      rw [← map_mul, hp_le hmn]
    exact congrArg (fun T : H →L[ℂ] H ↦ T y) heq
  have hVanti : Antitone V := by
    intro m n hmn
    rintro x ⟨y, rfl⟩
    refine ⟨pi (q n) y, ?_⟩
    have heq : pi (q m) * pi (q n) = pi (q n) := by
      rw [← map_mul, hq_le hmn]
    exact congrArg (fun T : H →L[ℂ] H ↦ T y) heq
  have hU0 : U 0 = ⊤ := by
    rw [← Submodule.range_starProjection (U 0), ← hUproj, hp0, map_one]
    exact LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  have hV0 : V 0 = ⊤ := by
    rw [← Submodule.range_starProjection (V 0), ← hVproj, hq0, map_one]
    exact LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  have hInitialPi (n : ℕ) :
      ((pi (w n))†).comp (pi (w n)) = Submodule.projectionShell U n := by
    change star (pi (w n)) * pi (w n) = _
    rw [← map_star, ← map_mul, hInitial, map_sub, hUproj, hUproj]
    rfl
  have hFinalPi (n : ℕ) :
      (pi (w n)).comp ((pi (w n))†) = Submodule.projectionShell V n := by
    change pi (w n) * star (pi (w n)) = _
    rw [← map_star, ← map_mul, hFinal, map_sub, hVproj, hVproj]
    rfl
  have hShell (n : ℕ) : pi (p n - p (n + 1)) =
      Submodule.projectionShell U n := by
    rw [map_sub, hUproj, hUproj]
    rfl
  obtain ⟨S, T, hS, hT, hSnorm, hTnorm, hAdj, hProdU, hProdV,
      hcompletion⟩ :=
    ContinuousLinearMap.exists_strongSums_unitaryCompletion_of_projectionShells
      e (fun n ↦ pi (w n)) U V hUanti hVanti hU0 hV0 hInitialPi hFinalPi
        fun n ↦ by
          rw [← hShell]
          exact hUnitary n
  let P : H →L[ℂ] H := (⨅ n, U n).starProjection
  let Q : H →L[ℂ] H := (⨅ n, V n).starProjection
  let R : H →L[ℂ] H := (e : H →L[ℂ] H).comp P
  change (e : H →L[ℂ] H) = S + R ∧
      R = (e : H →L[ℂ] H).comp P ∧
      (R†).comp R = P ∧ R.comp (R†) = Q ∧
      R = (Q.comp R).comp P ∧
      (∀ x, x ∈ ⨅ n, U n ↔ e x ∈ ⨅ n, V n) at hcompletion
  exact ⟨S, T, P, Q, R, hS, hT, hSnorm, hTnorm, hAdj,
    isStarProjection_starProjection, Submodule.range_starProjection _,
    isStarProjection_starProjection, Submodule.range_starProjection _,
    hProdU, hProdV, hcompletion⟩
end MX.A
end
section
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
noncomputable def restrictToReducing (pi : Representation A H)
    (M : Submodule ℂ H) [CompleteSpace M] (hM : pi.Reduces M) :
    Representation A M where
  toFun a := (pi a).restrict (fun x hx ↦ (hM.2 a x hx).1)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    ext
    simp
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    ext
    simp
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    ext
    simp
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    ext
    simp
  commutes' c := by
    apply ContinuousLinearMap.ext
    intro x
    ext
    change pi (algebraMap ℂ A c) x = c • (x : H)
    rw [← ContinuousLinearMap.algebraMap_apply (R := ℂ) (S := ℂ)
      (M := H)]
    exact congrArg (fun T : H →L[ℂ] H ↦ T (x : H)) ((pi).commutes c)
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
    intro x y
    change inner ℂ (pi (star a) (x : H)) (y : H) =
      inner ℂ (x : H) (pi a (y : H))
    rw [map_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left (pi a) (y : H) (x : H)
@[simp]
theorem restrictToReducing_apply_coe (pi : Representation A H)
    (M : Submodule ℂ H) [CompleteSpace M] (hM : pi.Reduces M)
    (a : A) (x : M) :
    ((restrictToReducing pi M hM a x : M) : H) = pi a (x : H) :=
  rfl
theorem vectorFunctional_restrictToReducing (pi : Representation A H)
    (M : Submodule ℂ H) [CompleteSpace M] (hM : pi.Reduces M) (x : M) :
    vectorFunctional (restrictToReducing pi M hM) x =
      vectorFunctional pi (x : H) := by
  apply ContinuousLinearMap.ext
  intro a
  rfl
theorem denseRange_orbitMap_restrictCyclic (pi : Representation A H) (eta : H) :
    let M := cyclicSubspace pi eta
    letI : CompleteSpace M := (isClosed_cyclicSubspace pi eta).completeSpace_coe
    DenseRange (StarAlgHom.orbitMap
      (restrictToReducing pi M (reduces_cyclicSubspace pi eta))
      (⟨eta, self_mem_cyclicSubspace pi eta⟩ : M)) := by
  dsimp only
  rw [Metric.denseRange_iff]
  intro x eps heps
  have hx : (x : H) ∈ closure (Set.range (orbitLinearMap pi eta)) := by
    have hx' := x.property
    change (x : H) ∈ (cyclicSubspace pi eta : Set H) at hx'
    simpa only [Representation.cyclicSubspace,
      Submodule.topologicalClosure_coe, LinearMap.coe_range] using hx'
  obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp hx eps heps
  refine ⟨a, ?_⟩
  change dist (x : H) (pi a eta) < eps
  simpa [orbitLinearMap, StarAlgHom.orbitMap] using ha
end Representation
end MX.A
end
section
open scoped InnerProduct
namespace MX.A
universe u v
variable {A : Type u}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def IsCompactOperatorModel [NonUnitalCStarAlgebra A]
    (e : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  Function.Injective e ∧
    (∀ a : A, IsCompactOperator (e a)) ∧
    ∀ T : H →L[ℂ] H, IsCompactOperator T → ∃ a : A, e a = T
omit [CompleteSpace H] in
theorem isCompactOperator_rankOne (x y : H) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  rw [InnerProductSpace.rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom
    (innerSL ℂ y)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ x)
theorem map_one_eq_one_of_isCompactOperatorModel [Nontrivial H]
    [CStarAlgebra A]
    (e : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (he : IsCompactOperatorModel e) : e 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change e 1 x = x
  obtain ⟨y, hy⟩ := exists_norm_ne_zero H
  let z : H := ‖y‖⁻¹ • y
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    simp [norm_smul, inv_mul_cancel₀ hy]
  let T : H →L[ℂ] H := InnerProductSpace.rankOne ℂ x z
  obtain ⟨a, ha⟩ := he.2.2 T (isCompactOperator_rankOne x z)
  have hleft : e 1 * T = T := by
    rw [← ha, ← map_mul, one_mul]
  have hTz : T z = x := by
    simp [T, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, hz]
  calc
    e 1 x = e 1 (T z) := congrArg (e 1) hTz.symm
    _ = (e 1 * T) z := rfl
    _ = T z := congrArg (fun S : H →L[ℂ] H => S z) hleft
    _ = x := hTz
theorem not_isCompactOperatorModel_of_infiniteDimensional
    [CStarAlgebra A] [Nontrivial A] (hA : ¬ FiniteDimensional ℂ A)
    (e : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : ¬ IsCompactOperatorModel e := by
  intro he
  have hH : ¬ Subsingleton H := by
    intro hsub
    letI : Subsingleton H := hsub
    have hmap : e (1 : A) = e 0 := Subsingleton.elim _ _
    exact one_ne_zero (he.1 hmap)
  letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
  have hone := map_one_eq_one_of_isCompactOperatorModel e he
  have hcompact_one : IsCompactOperator ((1 : H →L[ℂ] H) : H → H) := by
    rw [← hone]
    exact he.2.1 1
  haveI : FiniteDimensional ℂ H := by
    apply FiniteDimensional.of_isCompactOperator_id
    change IsCompactOperator (fun x : H => x)
    exact hcompact_one
  haveI : FiniteDimensional ℂ (H →L[ℂ] H) :=
    ContinuousLinearMap.finiteDimensional
  exact hA
    (FiniteDimensional.of_injective (LinearMapClass.linearMap e) he.1)
end MX.A
end
section
open Metric Set
open scoped ComplexOrder Convex InnerProduct
namespace TwoSidedIdeal
universe u
variable {A : Type u} [CStarAlgebra A]
def complexSubmodule (I : TwoSidedIdeal A) : Submodule ℂ A where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := fun hx hy => I.add_mem hx hy
  smul_mem' := fun c x hx => by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ _ hx
@[simp]
theorem mem_complexSubmodule (I : TwoSidedIdeal A) (x : A) :
    x ∈ I.complexSubmodule ↔ x ∈ I :=
  Iff.rfl
end TwoSidedIdeal
namespace MX.A
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
local instance weakDualIsScalarTower : IsScalarTower ℝ ℂ (WeakDual ℂ A) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (StrongDual ℂ A))
local instance weakDualLocallyConvexSpace : LocallyConvexSpace ℝ (WeakDual ℂ A) :=
  inferInstanceAs (LocallyConvexSpace ℝ
    (WeakBilin (topDualPairing ℂ A)))
theorem nonnegative_of_norm_le_one_of_apply_one [Nontrivial A]
    (phi : A →L[ℂ] ℂ) (hnorm : ‖phi‖ ≤ 1) (hone : phi 1 = 1) :
    ∀ a : A, 0 ≤ a → 0 ≤ phi a := by
  have himag (a : A) (ha : IsSelfAdjoint a) : (phi a).im = 0 := by
    have hbound (t : ℝ) :
        ‖phi a‖ ^ 2 + 2 * (phi a).im * t ≤ ‖a‖ ^ 2 := by
      let x : A := a + ((t : ℂ) * Complex.I) • (1 : A)
      have hxstar : star x * x = a * a + (t ^ 2 : ℝ) • (1 : A) := by
        dsimp [x]
        let c : A := algebraMap ℂ A ((t : ℂ) * Complex.I)
        have hc : ((t : ℂ) * Complex.I) • (1 : A) = c := by
          simp [c, Algebra.smul_def]
        rw [hc, star_add, ha.star_eq]
        have hcstar : star c = -c := by
          rw [← hc, star_smul, star_one]
          simp
        rw [hcstar]
        have hcomm : c * a = a * c :=
          Algebra.commutes ((t : ℂ) * Complex.I) a
        rw [add_mul, mul_add, mul_add]
        simp only [neg_mul]
        rw [hcomm]
        have hcc : c * c = -((t ^ 2 : ℝ) • (1 : A)) := by
          rw [← hc, smul_mul_smul_comm]
          have hscalar :
              (t : ℂ) * Complex.I * ((t : ℂ) * Complex.I) =
                ((-(t ^ 2) : ℝ) : ℂ) := by
            push_cast
            ring_nf
            rw [Complex.I_sq]
            ring
          rw [hscalar]
          simp only [one_mul]
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
          simp
        rw [hcc]
        simp
      have hxnorm : ‖x‖ ^ 2 ≤ ‖a‖ ^ 2 + t ^ 2 := by
        calc
          ‖x‖ ^ 2 = ‖star x * x‖ := by
            simpa [pow_two] using (CStarRing.norm_star_mul_self (x := x)).symm
          _ = ‖a * a + (t ^ 2 : ℝ) • (1 : A)‖ := by rw [hxstar]
          _ ≤ ‖a * a‖ + ‖(t ^ 2 : ℝ) • (1 : A)‖ := norm_add_le _ _
          _ = ‖a‖ ^ 2 + t ^ 2 := by
            rw [ha.norm_mul_self]
            simp [norm_smul, norm_one]
      have hphi : ‖phi x‖ ≤ ‖x‖ := by
        calc
          ‖phi x‖ ≤ ‖phi‖ * ‖x‖ := phi.le_opNorm x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
          _ = ‖x‖ := one_mul _
      have hsq : ‖phi x‖ ^ 2 ≤ ‖a‖ ^ 2 + t ^ 2 :=
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hphi).trans hxnorm
      have hvalue : phi x = phi a + ((t : ℂ) * Complex.I) := by
        simp [x, hone]
      rw [hvalue, Complex.sq_norm, Complex.normSq_apply] at hsq
      norm_num at hsq ⊢
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    by_contra hne
    let C : ℝ := ‖a‖ ^ 2 - (phi a).re ^ 2 - (phi a).im ^ 2
    let t : ℝ := (C + 1) / (2 * (phi a).im)
    have ht := hbound t
    have heq : 2 * (phi a).im * t = C + 1 := by
      dsimp [t]
      field_simp
    dsimp [C] at heq
    rw [Complex.sq_norm, Complex.normSq_apply] at ht
    nlinarith
  intro a ha
  apply RCLike.nonneg_iff.mpr
  refine ⟨?_, himag a ha.isSelfAdjoint⟩
  change 0 ≤ (phi a).re
  let b : A := algebraMap ℝ A ‖a‖ - a
  have hb : 0 ≤ b := by
    exact sub_nonneg.mpr (IsSelfAdjoint.le_algebraMap_norm_self ha.isSelfAdjoint)
  have hb_le : b ≤ algebraMap ℝ A ‖a‖ := by
    dsimp [b]
    exact sub_le_self _ ha
  have hbnorm : ‖b‖ ≤ ‖a‖ := by
    have h := CStarAlgebra.norm_le_norm_of_nonneg_of_le hb hb_le
    simpa using h
  have hphib : ‖phi b‖ ≤ ‖b‖ := by
    calc
      ‖phi b‖ ≤ ‖phi‖ * ‖b‖ := phi.le_opNorm b
      _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖b‖ := one_mul _
  have hvalue : phi b = (‖a‖ : ℂ) - phi a := by
    dsimp [b]
    rw [map_sub]
    have hmapnorm : phi (algebraMap ℝ A ‖a‖) = (‖a‖ : ℂ) := by
      rw [show algebraMap ℝ A ‖a‖ = ‖a‖ • (1 : A) by simp [Algebra.smul_def]]
      rw [ContinuousLinearMap.map_smul_of_tower]
      simp [hone]
    rw [hmapnorm]
  have hreal : phi a = ((phi a).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using himag a ha.isSelfAdjoint
  rw [hvalue, hreal] at hphib
  have habs : |‖a‖ - (phi a).re| ≤ ‖a‖ := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      hphib.trans hbnorm
  have hright := (abs_le.mp habs).2
  linarith
def weakStateSpace (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Set (WeakDual ℂ A) :=
  {phi | (∀ a : A, 0 ≤ a → 0 ≤ phi a) ∧ phi 1 = 1}
def weakStateFace (I : TwoSidedIdeal A) : Set (WeakDual ℂ A) :=
  {phi | phi ∈ weakStateSpace A ∧ ∀ x : A, x ∈ I → phi x = 0}
theorem isClosed_weakStateSpace : IsClosed (weakStateSpace A) := by
  simp only [weakStateSpace, setOf_and, setOf_forall]
  exact (isClosed_iInter fun a => isClosed_iInter fun _ha : 0 ≤ a =>
    isClosed_Ici.preimage (WeakDual.eval_continuous a)).inter
    (isClosed_singleton.preimage (WeakDual.eval_continuous 1))
theorem isClosed_weakStateFace (I : TwoSidedIdeal A) : IsClosed (weakStateFace I) := by
  simp only [weakStateFace, setOf_and, setOf_forall]
  exact isClosed_weakStateSpace.inter
    (isClosed_iInter fun x => isClosed_iInter fun _hx : x ∈ I =>
      isClosed_singleton.preimage (WeakDual.eval_continuous x))
theorem norm_le_one_of_mem_weakStateSpace
    {phi : WeakDual ℂ A} (hphi : phi ∈ weakStateSpace A) :
    ‖phi.toStrongDual‖ ≤ 1 := by
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ phi.toStrongDual.toLinearMap hphi.1
  let pi := f.gnsStarAlgHom
  let xi := f.gnsCyclicVector
  have hxi : ‖xi‖ = 1 := PositiveLinearMap.norm_gnsCyclicVector f hphi.2
  apply phi.toStrongDual.opNorm_le_bound zero_le_one
  intro a
  have hcoeff : inner ℂ xi (pi a xi) = phi a := by
    exact PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f a
  change ‖phi a‖ ≤ 1 * ‖a‖
  rw [← hcoeff]
  calc
    ‖inner ℂ xi (pi a xi)‖ ≤ ‖xi‖ * ‖pi a xi‖ := norm_inner_le_norm _ _
    _ = ‖pi a xi‖ := by rw [hxi, one_mul]
    _ ≤ ‖pi a‖ * ‖xi‖ := (pi a).le_opNorm xi
    _ = ‖pi a‖ := by rw [hxi, mul_one]
    _ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le pi a
    _ = 1 * ‖a‖ := (one_mul _).symm
theorem weakStateFace_subset_closedBall (I : TwoSidedIdeal A) :
    weakStateFace I ⊆ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ A) 1 := by
  intro phi hphi
  simpa only [mem_preimage, mem_closedBall_zero_iff] using
    norm_le_one_of_mem_weakStateSpace hphi.1
theorem apply_eq_zero_of_star_mul_self_eq_zero
    (phi : A →L[ℂ] ℂ) (hphi : ∀ a : A, 0 ≤ a → 0 ≤ phi a)
    {x : A} (hx : phi (star x * x) = 0) : phi x = 0 := by
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ phi.toLinearMap hphi
  let pi := f.gnsStarAlgHom
  let xi := f.gnsCyclicVector
  have hinner : inner ℂ (pi x xi) (pi x xi) = phi (star x * x) := by
    calc
      inner ℂ (pi x xi) (pi x xi) =
          Representation.vectorFunctional pi xi (star x * x) := by
        simpa using (Representation.vectorFunctional_star_mul pi xi x x).symm
      _ = f (star x * x) :=
        PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f (star x * x)
      _ = phi (star x * x) := rfl
  have hvec : pi x xi = 0 := inner_self_eq_zero.mp (hinner.trans hx)
  calc
    phi x = f x := rfl
    _ = inner ℂ xi (pi x xi) :=
      (PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f x).symm
    _ = 0 := by rw [hvec, inner_zero_right]
theorem isExtreme_weakStateFace (I : TwoSidedIdeal A) :
    IsExtreme ℝ (weakStateSpace A) (weakStateFace I) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro psi hpsi theta htheta phi hface hseg
  refine ⟨hpsi, ?_⟩
  intro x hx
  have hxx : star x * x ∈ I := I.mul_mem_left (star x) x hx
  rcases hseg with ⟨s, t, hs, ht, hst, hconv⟩
  have hvalue := congrArg (fun f : WeakDual ℂ A => f (star x * x)) hconv
  change s • psi (star x * x) + t • theta (star x * x) =
    phi (star x * x) at hvalue
  have hzero : s * (psi (star x * x)).re + t * (theta (star x * x)).re = 0 := by
    have := congrArg Complex.re hvalue
    simpa [hface.2 (star x * x) hxx, Complex.real_smul] using this
  have hpsi_nonneg := RCLike.nonneg_iff.mp
    (hpsi.1 (star x * x) (star_mul_self_nonneg x))
  have htheta_nonneg := RCLike.nonneg_iff.mp
    (htheta.1 (star x * x) (star_mul_self_nonneg x))
  have hpsi_re : (psi (star x * x)).re = 0 := by
    have hpsi_re_nonneg : 0 ≤ (psi (star x * x)).re := hpsi_nonneg.1
    have htheta_re_nonneg : 0 ≤ (theta (star x * x)).re := htheta_nonneg.1
    nlinarith
  have hpsi_xx : psi (star x * x) = 0 := by
    apply Complex.ext
    · simpa using hpsi_re
    · simpa using hpsi_nonneg.2
  exact apply_eq_zero_of_star_mul_self_eq_zero psi.toStrongDual hpsi.1 hpsi_xx
theorem isCompact_weakStateFace (I : TwoSidedIdeal A) : IsCompact (weakStateFace I) :=
  (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := A) 0 1).of_isClosed_subset
    (isClosed_weakStateFace I) (weakStateFace_subset_closedBall I)
omit [PartialOrder A] [StarOrderedRing A] in
private theorem nonunit_of_mem_proper
    (I : TwoSidedIdeal A) (hI : I ≠ ⊤) {x : A} (hx : x ∈ I) : x ∈ nonunits A := by
  rw [mem_nonunits_iff]
  intro hunit
  obtain ⟨u, rfl⟩ := hunit
  apply hI
  apply I.eq_top
  rw [← u.inv_mul]
  exact I.mul_mem_left (u⁻¹ : Aˣ) (u : A) hx
omit [PartialOrder A] [StarOrderedRing A] in
private theorem quotient_one_norm
    (I : TwoSidedIdeal A) (hI : I ≠ ⊤) :
    ‖(Submodule.Quotient.mk (1 : A) : A ⧸ I.complexSubmodule)‖ = 1 := by
  letI : Nontrivial A := not_subsingleton_iff_nontrivial.mp fun hsub => by
    letI : Subsingleton A := hsub
    apply hI
    apply I.eq_top
    have h10 : (1 : A) = 0 := Subsingleton.elim _ _
    rw [h10]
    exact I.zero_mem
  apply le_antisymm
  · simpa only [CStarRing.norm_one] using
      Submodule.Quotient.norm_mk_le I.complexSubmodule (1 : A)
  · change 1 ≤
      ‖(QuotientAddGroup.mk (1 : A) : A ⧸ I.complexSubmodule.toAddSubgroup)‖
    rw [QuotientAddGroup.norm_mk, Submodule.coe_toAddSubgroup]
    change 1 ≤ Metric.infDist (1 : A) (I.complexSubmodule : Set A)
    apply (Metric.le_infDist (s := (I.complexSubmodule : Set A))
      ⟨0, I.zero_mem⟩).2
    intro x hx
    have hx' : x ∈ nonunits A := nonunit_of_mem_proper I hI hx
    have hnot := nonunits.subset_compl_ball hx'
    rw [mem_compl_iff, mem_ball] at hnot
    simpa [dist_comm] using le_of_not_gt hnot
theorem exists_state_annihilating
    [Nontrivial A] (I : TwoSidedIdeal A) (hI : I ≠ ⊤)
    (hclosed : IsClosed (I : Set A)) :
    ∃ phi : A →L[ℂ] ℂ,
      (∀ a : A, 0 ≤ a → 0 ≤ phi a) ∧ phi 1 = 1 ∧
        ∀ x : A, x ∈ I → phi x = 0 := by
  let J := I.complexSubmodule
  letI : IsClosed (J : Set A) := hclosed
  let q : A →L[ℂ] A ⧸ J := LinearMap.mkContinuous J.mkQ 1 fun a => by
    change ‖(Submodule.Quotient.mk a : A ⧸ J)‖ ≤ 1 * ‖a‖
    simpa only [one_mul] using Submodule.Quotient.norm_mk_le J a
  have hqone : ‖q (1 : A)‖ = 1 := by
    simpa [q, J] using quotient_one_norm I hI
  obtain ⟨g, hg_norm, hg_one⟩ := exists_dual_vector ℂ (q (1 : A)) (by simp [hqone])
  let phi : A →L[ℂ] ℂ := g.comp q
  have hphi_norm : ‖phi‖ ≤ 1 := by
    apply phi.opNorm_le_bound zero_le_one
    intro a
    calc
      ‖phi a‖ ≤ ‖g‖ * ‖q a‖ := g.le_opNorm (q a)
      _ = ‖q a‖ := by rw [hg_norm, one_mul]
      _ ≤ ‖a‖ := by
        change ‖(Submodule.Quotient.mk a : A ⧸ J)‖ ≤ ‖a‖
        exact Submodule.Quotient.norm_mk_le J a
      _ = 1 * ‖a‖ := (one_mul _).symm
  have hphi_one : phi 1 = 1 := by
    dsimp [phi]
    rw [hg_one, hqone]
    norm_num
  refine ⟨phi, nonnegative_of_norm_le_one_of_apply_one phi hphi_norm hphi_one,
    hphi_one, ?_⟩
  intro x hx
  dsimp [phi, q]
  have hqx : (Submodule.Quotient.mk x : A ⧸ J) = 0 :=
    (Submodule.Quotient.mk_eq_zero J).mpr hx
  rw [hqx, map_zero]
theorem weakStateFace_nonempty
    [Nontrivial A] (I : TwoSidedIdeal A) (hI : I ≠ ⊤)
    (hclosed : IsClosed (I : Set A)) : (weakStateFace I).Nonempty := by
  obtain ⟨phi, hpos, hone, hann⟩ := exists_state_annihilating I hI hclosed
  exact ⟨StrongDual.toWeakDual phi, ⟨⟨hpos, hone⟩, hann⟩⟩
theorem exists_extreme_state_annihilating
    [Nontrivial A] (I : TwoSidedIdeal A) (hI : I ≠ ⊤)
    (hclosed : IsClosed (I : Set A)) :
    ∃ phi : A →L[ℂ] ℂ,
      phi ∈ ({psi : A →L[ℂ] ℂ |
        (∀ a : A, 0 ≤ a → 0 ≤ psi a) ∧ psi 1 = 1}).extremePoints ℝ ∧
      ∀ x : A, x ∈ I → phi x = 0 := by
  obtain ⟨f, hfext⟩ := (isCompact_weakStateFace I).extremePoints_nonempty
    (weakStateFace_nonempty I hI hclosed)
  have hfstate : f ∈ (weakStateSpace A).extremePoints ℝ :=
    (isExtreme_weakStateFace I).extremePoints_subset_extremePoints hfext
  refine ⟨f.toStrongDual, ?_, hfext.1.2⟩
  rw [mem_extremePoints_iff_left] at hfstate ⊢
  refine ⟨hfstate.1, ?_⟩
  intro psi hpsi theta htheta hseg
  let psi' : WeakDual ℂ A := StrongDual.toWeakDual psi
  let theta' : WeakDual ℂ A := StrongDual.toWeakDual theta
  have hpsi' : psi' ∈ weakStateSpace A := hpsi
  have htheta' : theta' ∈ weakStateSpace A := htheta
  have hseg' : f ∈ openSegment ℝ psi' theta' := by
    rcases hseg with ⟨s, t, hs, ht, hst, hconv⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    apply DFunLike.ext _ _
    intro a
    change s • psi a + t • theta a = f a
    exact congrArg (fun q : StrongDual ℂ A => q a) hconv
  have heq : psi' = f := hfstate.2 psi' hpsi' theta' htheta' hseg'
  apply ContinuousLinearMap.ext
  intro a
  exact congrArg (fun q : WeakDual ℂ A => q a) heq
end MX.A
end
section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.C
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
open MX.A
theorem exists_pureState_annihilating [Nontrivial A]
    (I : TwoSidedIdeal A) (hI : I ≠ ⊤) (hclosed : IsClosed (I : Set A)) :
    ∃ phi : A →L[ℂ] ℂ,
      phi ∈ stateSpace A ∧ IsPureState A phi ∧
        ∀ x : A, x ∈ I → phi x = 0 := by
  obtain ⟨phi, hpure, hann⟩ :=
    MX.A.exists_extreme_state_annihilating
      I hI hclosed
  exact ⟨phi, hpure.1, hpure, hann⟩
theorem gnsStarAlgHom_eq_zero_of_mem
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A)
    (I : TwoSidedIdeal A) (hann : ∀ x : A, x ∈ I → phi x = 0)
    {x : A} (hx : x ∈ I) :
    (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom x = 0 := by
  let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
  let pi : Representation A f.GNS := f.gnsStarAlgHom
  let xi : f.GNS := f.gnsCyclicVector
  have hdense : DenseRange (StarAlgHom.orbitMap pi xi) :=
    PositiveLinearMap.denseRange_gnsStarAlgHom_apply_gnsCyclicVector f
  apply ContinuousLinearMap.ext
  intro y
  exact hdense.induction_on y
    (isClosed_eq (pi x).continuous continuous_const) fun a => by
      have hxa : x * a ∈ I := I.mul_mem_right x a hx
      have hsq : star (x * a) * (x * a) ∈ I :=
        I.mul_mem_left (star (x * a)) (x * a) hxa
      have hinner : inner ℂ (pi (x * a) xi) (pi (x * a) xi) = 0 := by
        calc
          inner ℂ (pi (x * a) xi) (pi (x * a) xi) =
              Representation.vectorFunctional pi xi
                (star (x * a) * (x * a)) := by
            simpa using
              (Representation.vectorFunctional_star_mul pi xi (x * a) (x * a)).symm
          _ = f (star (x * a) * (x * a)) :=
            PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f _
          _ = phi (star (x * a) * (x * a)) := rfl
          _ = 0 := hann _ hsq
      have hzero : pi (x * a) xi = 0 := inner_self_eq_zero.mp hinner
      change (pi x * pi a) xi = 0
      rw [← map_mul]
      exact hzero
theorem exists_irreducibleGNS_annihilating [Nontrivial A]
    (I : TwoSidedIdeal A) (hI : I ≠ ⊤) (hclosed : IsClosed (I : Set A)) :
    ∃ (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A),
      IsPureState A phi ∧
      MX.A.Representation.IsIrreducible
        (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom ∧
      ∀ x : A, x ∈ I →
        (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom x = 0 := by
  obtain ⟨phi, hphi, hpure, hann⟩ :=
    exists_pureState_annihilating I hI hclosed
  let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
  let xi : f.GNS := f.gnsCyclicVector
  have hxi : ‖xi‖ = 1 :=
    PositiveLinearMap.norm_gnsCyclicVector f
      (positiveLinearMapOfMemStateSpace_one phi hphi)
  have hxi_ne : xi ≠ 0 := by
    intro hzero
    simp [hzero] at hxi
  letI : Nontrivial f.GNS := nontrivial_of_ne xi 0 hxi_ne
  have hirr : MX.A.Representation.IsIrreducible f.gnsStarAlgHom :=
    (MX.A.Representation.isIrreducible_iff_starAlgHom f.gnsStarAlgHom).2
      (isIrreducible_pureState_gnsStarAlgHom phi hphi hpure)
  exact ⟨phi, hphi, hpure, hirr, fun x hx =>
    gnsStarAlgHom_eq_zero_of_mem phi hphi I hann hx⟩
end MX.C
end
section
open Set
open scoped ComplexOrder
namespace MX.C
open MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem isSimpleCStarAlgebra_of_uniqueIrreducibleModel [Nontrivial A]
    (pi : Representation A H)
    (hmodel : Representation.IsUniqueIrreducibleModel.{u, v, u} pi) :
    IsSimpleCStarAlgebra A := by
  refine ⟨inferInstance, ?_⟩
  intro I hclosed
  by_cases hI : I = ⊤
  · exact Or.inr hI
  · left
    apply le_antisymm
    · intro x hx
      obtain ⟨phi, hphi, _hpure, hirr, hann⟩ :=
        exists_irreducibleGNS_annihilating I hI hclosed
      let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
      obtain ⟨U, hU⟩ := hmodel.2.2 f.GNS f.gnsStarAlgHom hirr
      have hpi : pi x = 0 := by
        apply ContinuousLinearMap.ext
        intro y
        apply U.injective
        calc
          U (pi x y) = f.gnsStarAlgHom x (U y) := hU x y
          _ = 0 := by rw [hann x hx]; rfl
          _ = U 0 := (map_zero U).symm
      have hxzero : x = 0 := hmodel.1 (by simpa using hpi)
      exact hxzero
    · exact bot_le
end MX.C
end
section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def stateSpace (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Set (A →L[ℂ] ℂ) :=
  {phi | (∀ a : A, 0 ≤ a → 0 ≤ phi a) ∧ phi 1 = 1}
def IsPureState (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (phi : A →L[ℂ] ℂ) : Prop :=
  phi ∈ (stateSpace A).extremePoints ℝ
def positiveLinearMapOfMemStateSpace
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) : A →ₚ[ℂ] ℂ where
  toLinearMap := phi.toLinearMap
  monotone' := by
    intro a b hab
    apply sub_nonneg.mp
    change 0 ≤ phi b - phi a
    rw [← map_sub]
    exact hphi.1 (b - a) (sub_nonneg.mpr hab)
@[simp]
theorem positiveLinearMapOfMemStateSpace_apply
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) (a : A) :
    positiveLinearMapOfMemStateSpace phi hphi a = phi a :=
  rfl
@[simp]
theorem positiveLinearMapOfMemStateSpace_one
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    positiveLinearMapOfMemStateSpace phi hphi 1 = 1 :=
  hphi.2
noncomputable def stateGNSVector (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    (positiveLinearMapOfMemStateSpace phi hphi).GNS :=
  _root_.PositiveLinearMap.gnsCyclicVector (positiveLinearMapOfMemStateSpace phi hphi)
theorem norm_stateGNSVector (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    ‖stateGNSVector phi hphi‖ = 1 :=
  _root_.PositiveLinearMap.norm_gnsCyclicVector _
    (positiveLinearMapOfMemStateSpace_one phi hphi)
theorem inner_gnsStarAlgHom_stateGNSVector
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) (a : A) :
    inner ℂ (stateGNSVector phi hphi)
      ((positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom a
        (stateGNSVector phi hphi)) = phi a := by
  exact _root_.PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom _ a
theorem denseRange_gnsStarAlgHom_stateGNSVector
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) :
    DenseRange (fun a : A ↦
      (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom a
        (stateGNSVector phi hphi)) :=
  _root_.PositiveLinearMap.denseRange_gnsStarAlgHom_apply_gnsCyclicVector _
theorem vectorFunctional_mem_stateSpace
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (xi : H) (hxi : ‖xi‖ = 1) :
    Representation.vectorFunctional pi xi ∈ stateSpace A := by
  refine ⟨?_, Representation.vectorFunctional_one pi hxi⟩
  intro a ha
  exact Representation.vectorFunctional_nonnegative pi xi ha
noncomputable def vectorPositiveFunctional
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (xi : H) (hxi : ‖xi‖ = 1) : A →ₚ[ℂ] ℂ :=
  positiveLinearMapOfMemStateSpace (Representation.vectorFunctional pi xi)
    (vectorFunctional_mem_stateSpace pi xi hxi)
@[simp]
theorem vectorPositiveFunctional_apply
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (xi : H) (hxi : ‖xi‖ = 1) (a : A) :
    vectorPositiveFunctional pi xi hxi a = inner ℂ xi (pi a xi) :=
  rfl
theorem vectorState_unitaryEquivalent_gns
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (xi : H) (hxi : ‖xi‖ = 1)
    (hcyclic : DenseRange (StarAlgHom.orbitMap pi xi)) :
    Representation.UnitaryEquivalent pi
      (vectorPositiveFunctional pi xi hxi).gnsStarAlgHom := by
  obtain ⟨W, hW, -⟩ := StarAlgHom.existsUnique_pointedCyclicTransport
    pi (vectorPositiveFunctional pi xi hxi).gnsStarAlgHom xi
    (_root_.PositiveLinearMap.gnsCyclicVector (vectorPositiveFunctional pi xi hxi))
    hcyclic
    (_root_.PositiveLinearMap.denseRange_gnsStarAlgHom_apply_gnsCyclicVector _)
    (fun a => by
      calc
        inner ℂ xi (pi a xi) = vectorPositiveFunctional pi xi hxi a :=
          (vectorPositiveFunctional_apply pi xi hxi a).symm
        _ = inner ℂ (_root_.PositiveLinearMap.gnsCyclicVector _)
            ((vectorPositiveFunctional pi xi hxi).gnsStarAlgHom a
              (_root_.PositiveLinearMap.gnsCyclicVector _)) :=
          (_root_.PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom _ a).symm)
  refine ⟨W, fun a x ↦ ?_⟩
  simpa using congrArg (fun T ↦ T x) (hW.2.2 a)
end MX.A
end
section
open Set
open scoped ComplexOrder Convex
namespace MX.A
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
theorem continuousLinearMap_eq_zero_of_nonnegative_of_one_eq_zero
    (rho : A →L[ℂ] ℂ) (hrho : ∀ a : A, 0 ≤ a → 0 ≤ rho a)
    (hrho_one : rho 1 = 0) : rho = 0 := by
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ rho.toLinearMap hrho
  have hf_one : f 1 = 0 := hrho_one
  have hf_zero_of_nonneg (a : A) (ha : 0 ≤ a) : f a = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm
    · simpa [hf_one] using f.norm_apply_le_of_nonneg a ha
    · exact norm_nonneg _
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨x, hx_nonneg, -, ha⟩ := CStarAlgebra.exists_sum_four_nonneg a
  change f a = 0
  rw [ha, map_sum]
  simp [hf_zero_of_nonneg, hx_nonneg]
theorem eq_smul_of_pureState_of_nonnegative_le
    (phi rho : A →L[ℂ] ℂ) (hphi : IsPureState A phi)
    (hrho : ∀ a : A, 0 ≤ a → 0 ≤ rho a)
    (hle : ∀ a : A, 0 ≤ a → rho a ≤ phi a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ rho = t • phi := by
  rw [IsPureState, mem_extremePoints_iff_left] at hphi
  obtain ⟨t, ht, ht_eq⟩ := RCLike.nonneg_iff_exists_ofReal.mp
    (hrho 1 (by simpa using star_mul_self_nonneg (1 : A)))
  have ht_le_one : t ≤ 1 := by
    have h := hle 1 (by simpa using star_mul_self_nonneg (1 : A))
    rw [hphi.1.2] at h
    have hre := (RCLike.nonneg_iff.mp (sub_nonneg.mpr h)).1
    have ht_re : (rho 1).re = t := by
      simpa using congrArg Complex.re ht_eq.symm
    simpa [ht_re] using hre
  by_cases ht_zero : t = 0
  · refine ⟨t, ht, ht_le_one, ?_⟩
    have hrho_one : rho 1 = 0 := by simpa [ht_zero] using ht_eq.symm
    rw [continuousLinearMap_eq_zero_of_nonnegative_of_one_eq_zero rho hrho hrho_one,
      ht_zero]
    exact (zero_smul ℝ phi).symm
  by_cases ht_one : t = 1
  · refine ⟨t, ht, ht_le_one, ?_⟩
    have hdiff_nonneg : ∀ a : A, 0 ≤ a → 0 ≤ (phi - rho) a := by
      intro a ha
      simpa using sub_nonneg.mpr (hle a ha)
    have hdiff_one : (phi - rho) 1 = 0 := by
      simp [hphi.1.2, ← ht_eq, ht_one]
    have hdiff := continuousLinearMap_eq_zero_of_nonnegative_of_one_eq_zero
      (phi - rho) hdiff_nonneg hdiff_one
    rw [ht_one, one_smul]
    exact (sub_eq_zero.mp hdiff).symm
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_zero)
  have ht_lt_one : t < 1 := lt_of_le_of_ne ht_le_one ht_one
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
  have hsubC : (1 - (t : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm ht_one)
  let psi : A →L[ℂ] ℂ := t⁻¹ • rho
  let chi : A →L[ℂ] ℂ := (1 - t)⁻¹ • (phi - rho)
  have hpsi : psi ∈ stateSpace A := by
    constructor
    · intro a ha
      dsimp [psi]
      exact smul_nonneg (inv_nonneg.mpr ht.le) (hrho a ha)
    · dsimp [psi]
      rw [ContinuousLinearMap.smul_apply, ← ht_eq]
      simpa [ht_pos.ne']
  have hchi : chi ∈ stateSpace A := by
    constructor
    · intro a ha
      dsimp [chi]
      exact smul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht_le_one))
        (sub_nonneg.mpr (hle a ha))
    · dsimp [chi]
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        hphi.1.2, ← ht_eq]
      rw [Complex.real_smul]
      push_cast
      exact inv_mul_cancel₀ hsubC
  have hsegment : phi ∈ openSegment ℝ psi chi := by
    refine ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt_one, by ring, ?_⟩
    apply ContinuousLinearMap.ext
    intro a
    dsimp [psi, chi]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply]
    simp only [Complex.real_smul]
    push_cast
    simp [htC, hsubC]
  have hpsi_eq : psi = phi := hphi.2 psi hpsi chi hchi hsegment
  refine ⟨t, ht, ht_le_one, ?_⟩
  calc
    rho = t • psi := by
      apply ContinuousLinearMap.ext
      intro a
      dsimp [psi]
      simp [ht_pos.ne']
    _ = t • phi := congrArg (t • ·) hpsi_eq
end MX.A
end
section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem isIrreducible_starAlgHom_of_isPureState
    (pi : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (xi : H) (hxi : ‖xi‖ = 1)
    (hcyclic : DenseRange (StarAlgHom.orbitMap pi xi))
    (hpure : IsPureState A (Representation.vectorFunctional pi xi)) :
    StarAlgHom.IsIrreducible pi := by
  intro K hKclosed hKreduces
  letI : IsClosed (K : Set H) := hKclosed
  letI : CompleteSpace K := inferInstance
  letI : K.HasOrthogonalProjection := inferInstance
  let P : H →L[ℂ] H := K.starProjection
  let x : H := P xi
  let y : H := xi - x
  let rho : A →L[ℂ] ℂ := Representation.vectorFunctional pi x
  have hxK : x ∈ K := K.starProjection_apply_mem xi
  have hyK : y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal xi
  have hmapK (a : A) : pi a x ∈ K := (hKreduces a).1 hxK
  have hmapOrth (a : A) : pi a y ∈ Kᗮ :=
    Representation.map_mem_orthogonal_of_adjoint_mem (pi a) K
      (hKreduces a).2 hyK
  have hdecomp (a : A) :
      Representation.vectorFunctional pi xi a =
        rho a + Representation.vectorFunctional pi y a := by
    simp only [Representation.vectorFunctional_apply]
    rw [show xi = x + y by simp [y], map_add]
    simp only [inner_add_left, inner_add_right]
    rw [K.inner_right_of_mem_orthogonal hxK (hmapOrth a),
      K.inner_left_of_mem_orthogonal (hmapK a) hyK]
    simp [rho]
  have hrho_nonneg : ∀ a : A, 0 ≤ a → 0 ≤ rho a := by
    intro a ha
    exact Representation.vectorFunctional_nonnegative pi x ha
  have hrho_le : ∀ a : A, 0 ≤ a →
      rho a ≤ Representation.vectorFunctional pi xi a := by
    intro a ha
    rw [hdecomp]
    exact le_add_of_nonneg_right
      (Representation.vectorFunctional_nonnegative pi y ha)
  obtain ⟨t, ht, ht_one, hrho⟩ := eq_smul_of_pureState_of_nonnegative_le
    (Representation.vectorFunctional pi xi) rho hpure hrho_nonneg hrho_le
  have hPcomm (a : A) : P.comp (pi a) = (pi a).comp P :=
    Submodule.Reduces.starProjection_commute (hKreduces a)
  have hP_orbit (a : A) : P (pi a xi) = pi a x := by
    simpa [P, x, ContinuousLinearMap.comp_apply] using
      congrArg (fun T : H →L[ℂ] H ↦ T xi) (hPcomm a)
  have hgram (a b : A) :
      inner ℂ (pi a xi) (P (pi b xi)) = rho (star a * b) := by
    calc
      inner ℂ (pi a xi) (P (pi b xi)) =
          inner ℂ (P (pi a xi)) (pi b xi) := by
            exact (K.inner_starProjection_left_eq_right (pi a xi) (pi b xi)).symm
      _ = inner ℂ (P (pi a xi)) (P (pi b xi)) := by
        let z : K := ⟨P (pi a xi), K.starProjection_apply_mem (pi a xi)⟩
        exact (K.inner_orthogonalProjectionOnto_eq_of_mem_left z (pi b xi)).symm
      _ = inner ℂ (pi a x) (pi b x) := by rw [hP_orbit, hP_orbit]
      _ = rho (star a * b) :=
        (Representation.vectorFunctional_star_mul pi x a b).symm
  have hinner (a b : A) :
      inner ℂ (pi a xi) (P (pi b xi)) =
        inner ℂ (pi a xi) (t • pi b xi) := by
    calc
      inner ℂ (pi a xi) (P (pi b xi)) = rho (star a * b) := hgram a b
      _ = (t • Representation.vectorFunctional pi xi) (star a * b) := by rw [hrho]
      _ = t • inner ℂ (pi a xi) (pi b xi) := by
        simp only [smul_apply, Representation.vectorFunctional_star_mul]
      _ = inner ℂ (pi a xi) (t • pi b xi) := by
        simpa [Complex.real_smul] using
          (inner_smul_right (pi a xi) (pi b xi) (t : ℂ)).symm
  have hP_on_orbit (b : A) : P (pi b xi) = t • pi b xi := by
    apply ext_inner_left ℂ
    intro z
    exact hcyclic.induction_on z
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) fun a ↦ hinner a b
  have hP : P = t • ContinuousLinearMap.id ℂ H := by
    apply ContinuousLinearMap.ext
    intro z
    exact hcyclic.induction_on z
      (isClosed_eq P.continuous (t • ContinuousLinearMap.id ℂ H).continuous) fun b ↦ by
        simpa [StarAlgHom.orbitMap] using hP_on_orbit b
  have hxi_ne : xi ≠ 0 := by
    intro hzero
    simpa [hzero] using hxi
  have ht_idem : t * t = t := by
    apply smul_left_injective ℝ hxi_ne
    have hidem := congrArg (fun T : H →L[ℂ] H ↦ T xi)
      K.isIdempotentElem_starProjection.eq
    change P (P xi) = P xi at hidem
    rw [hP] at hidem
    simpa [smul_smul] using hidem
  have ht_cases : t = 0 ∨ t = 1 := by
    rcases eq_zero_or_eq_zero_of_mul_eq_zero
      (show t * (t - 1) = 0 by nlinarith) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases ht_cases with rfl | rfl
  · left
    rw [← K.range_starProjection]
    simp [P] at hP
    simpa [hP]
  · right
    rw [← K.range_starProjection]
    simp [P] at hP
    simpa [hP]
theorem isIrreducible_pureState_gnsStarAlgHom
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A) (hpure : IsPureState A phi) :
    StarAlgHom.IsIrreducible
      (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom := by
  apply isIrreducible_starAlgHom_of_isPureState
    (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom
    (stateGNSVector phi hphi) (norm_stateGNSVector phi hphi)
    (denseRange_gnsStarAlgHom_stateGNSVector phi hphi)
  have hfunctional :
      Representation.vectorFunctional
        (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom
        (stateGNSVector phi hphi) = phi := by
    apply ContinuousLinearMap.ext
    intro a
    exact inner_gnsStarAlgHom_stateGNSVector phi hphi a
  rw [hfunctional]
  exact hpure
end MX.A
end
section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.A
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
def IsSimpleCStarAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧
    ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤
theorem exists_pureState_annihilating [Nontrivial A]
    (I : TwoSidedIdeal A) (hI : I ≠ ⊤) (hclosed : IsClosed (I : Set A)) :
    ∃ phi : A →L[ℂ] ℂ,
      phi ∈ stateSpace A ∧ IsPureState A phi ∧
        ∀ x : A, x ∈ I → phi x = 0 := by
  obtain ⟨phi, hpure, hann⟩ := exists_extreme_state_annihilating I hI hclosed
  exact ⟨phi, hpure.1, hpure, hann⟩
theorem gnsStarAlgHom_eq_zero_of_mem
    (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A)
    (I : TwoSidedIdeal A) (hann : ∀ x : A, x ∈ I → phi x = 0)
    {x : A} (hx : x ∈ I) :
    (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom x = 0 := by
  let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
  let pi : Representation A f.GNS := f.gnsStarAlgHom
  let xi : f.GNS := f.gnsCyclicVector
  have hdense : DenseRange (StarAlgHom.orbitMap pi xi) :=
    PositiveLinearMap.denseRange_gnsStarAlgHom_apply_gnsCyclicVector f
  apply ContinuousLinearMap.ext
  intro y
  exact hdense.induction_on y
    (isClosed_eq (pi x).continuous continuous_const) fun a => by
      have hxa : x * a ∈ I := I.mul_mem_right x a hx
      have hsq : star (x * a) * (x * a) ∈ I :=
        I.mul_mem_left (star (x * a)) (x * a) hxa
      have hinner : inner ℂ (pi (x * a) xi) (pi (x * a) xi) = 0 := by
        calc
          inner ℂ (pi (x * a) xi) (pi (x * a) xi) =
              Representation.vectorFunctional pi xi
                (star (x * a) * (x * a)) := by
            simpa using
              (Representation.vectorFunctional_star_mul pi xi (x * a) (x * a)).symm
          _ = f (star (x * a) * (x * a)) :=
            PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f _
          _ = phi (star (x * a) * (x * a)) := rfl
          _ = 0 := hann _ hsq
      have hzero : pi (x * a) xi = 0 := inner_self_eq_zero.mp hinner
      change (pi x * pi a) xi = 0
      rw [← map_mul]
      exact hzero
theorem exists_irreducibleGNS_annihilating [Nontrivial A]
    (I : TwoSidedIdeal A) (hI : I ≠ ⊤) (hclosed : IsClosed (I : Set A)) :
    ∃ (phi : A →L[ℂ] ℂ) (hphi : phi ∈ stateSpace A),
      IsPureState A phi ∧
      MX.A.Representation.IsIrreducible
        (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom ∧
      ∀ x : A, x ∈ I →
        (positiveLinearMapOfMemStateSpace phi hphi).gnsStarAlgHom x = 0 := by
  obtain ⟨phi, hphi, hpure, hann⟩ :=
    exists_pureState_annihilating I hI hclosed
  let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
  let xi : f.GNS := f.gnsCyclicVector
  have hxi : ‖xi‖ = 1 :=
    PositiveLinearMap.norm_gnsCyclicVector f
      (positiveLinearMapOfMemStateSpace_one phi hphi)
  have hxi_ne : xi ≠ 0 := by
    intro hzero
    simp [hzero] at hxi
  letI : Nontrivial f.GNS := nontrivial_of_ne xi 0 hxi_ne
  have hirr : MX.A.Representation.IsIrreducible f.gnsStarAlgHom :=
    (MX.A.Representation.isIrreducible_iff_starAlgHom f.gnsStarAlgHom).2
      (isIrreducible_pureState_gnsStarAlgHom phi hphi hpure)
  exact ⟨phi, hphi, hpure, hirr, fun x hx =>
    gnsStarAlgHom_eq_zero_of_mem phi hphi I hann hx⟩
end MX.A
end
section
open scoped ComplexOrder
namespace MX.A
universe u v w
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
def IsSingletonIrreducibleModel (pi : Representation A H) : Prop :=
  pi.IsIrreducible ∧
    ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] (rho : Representation A K),
      rho.IsIrreducible → pi.UnitaryEquivalent rho
theorem isSimpleCStarAlgebra_of_singleton_of_injective [Nontrivial A]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi)
    (hinj : Function.Injective pi) : IsSimpleCStarAlgebra A := by
  refine ⟨inferInstance, ?_⟩
  intro I hclosed
  by_cases hI : I = ⊤
  · exact Or.inr hI
  · left
    apply le_antisymm
    · intro x hx
      obtain ⟨phi, hphi, _hpure, hirr, hann⟩ :=
        exists_irreducibleGNS_annihilating I hI hclosed
      let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
      obtain ⟨U, hU⟩ := hsingle.2 f.GNS f.gnsStarAlgHom hirr
      have hpi : pi x = 0 := by
        apply ContinuousLinearMap.ext
        intro y
        apply U.injective
        calc
          U (pi x y) = f.gnsStarAlgHom x (U y) := hU x y
          _ = 0 := by rw [hann x hx]; rfl
          _ = U 0 := (map_zero U).symm
      exact hinj (by simpa using hpi)
    · exact bot_le
end Representation
end MX.A
end
section
open Metric Set
open scoped ComplexOrder Convex
namespace MX.A
universe u
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
local instance extensionWeakDualIsScalarTower : IsScalarTower ℝ ℂ (WeakDual ℂ A) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (StrongDual ℂ A))
local instance extensionWeakDualLocallyConvexSpace : LocallyConvexSpace ℝ (WeakDual ℂ A) :=
  inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℂ A)))
theorem character_nonnegative (chi : WeakDual.characterSpace ℂ A) :
    ∀ a : A, 0 ≤ a → 0 ≤ chi a := by
  intro a ha
  rw [StarOrderedRing.nonneg_iff] at ha ⊢
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      refine AddSubmonoid.subset_closure ⟨chi b, ?_⟩
      rw [map_mul, map_star]
  | zero => simp
  | add x y _ _ hx hy => simpa using AddSubmonoid.add_mem _ hx hy
theorem character_mem_stateSpace (chi : WeakDual.characterSpace ℂ A) :
    WeakDual.CharacterSpace.toCLM chi ∈ stateSpace A :=
  ⟨character_nonnegative chi, map_one chi⟩
theorem isPureState_character (chi : WeakDual.characterSpace ℂ A) :
    IsPureState A (WeakDual.CharacterSpace.toCLM chi) := by
  rw [IsPureState, mem_extremePoints]
  refine ⟨character_mem_stateSpace chi, ?_⟩
  intro psi hpsi theta htheta hseg
  rcases hseg with ⟨s, t, hs, ht, hst, hconv⟩
  have endpoint (rho : A →L[ℂ] ℂ) (hrho : rho ∈ stateSpace A)
      (other : A →L[ℂ] ℂ) (hother : other ∈ stateSpace A)
      (r q : ℝ) (hr : 0 < r) (hq : 0 < q)
      (hconv' : r • rho + q • other = WeakDual.CharacterSpace.toCLM chi) :
      rho = WeakDual.CharacterSpace.toCLM chi := by
    apply ContinuousLinearMap.ext
    intro a
    let x : A := a - algebraMap ℂ A (chi a)
    have hchix : chi x = 0 := by
      have hc : chi (algebraMap ℂ A (chi a)) = chi a := by
        simpa using AlgHomClass.commutes chi (chi a)
      calc
        chi x = chi a - chi (algebraMap ℂ A (chi a)) := by
          simp only [x, map_sub]
        _ = chi a - chi a := by rw [hc]
        _ = 0 := sub_self _
    have hchixx : chi (star x * x) = 0 := by
      rw [map_mul, map_star, hchix]
      simp
    have hvalue := congrArg (fun f : A →L[ℂ] ℂ => f (star x * x)) hconv'
    change r • rho (star x * x) + q • other (star x * x) =
      chi (star x * x) at hvalue
    have hzero :
        r * (rho (star x * x)).re + q * (other (star x * x)).re = 0 := by
      have := congrArg Complex.re hvalue
      simpa [hchixx, Complex.real_smul] using this
    have hrho_nonneg := RCLike.nonneg_iff.mp
      (hrho.1 (star x * x) (star_mul_self_nonneg x))
    have hother_nonneg := RCLike.nonneg_iff.mp
      (hother.1 (star x * x) (star_mul_self_nonneg x))
    have hrho_re : (rho (star x * x)).re = 0 := by
      have hleft : 0 ≤ r * (rho (star x * x)).re :=
        mul_nonneg hr.le hrho_nonneg.1
      have hright : 0 ≤ q * (other (star x * x)).re :=
        mul_nonneg hq.le hother_nonneg.1
      have hmul : r * (rho (star x * x)).re = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr.ne'
    have hrho_xx : rho (star x * x) = 0 := by
      apply Complex.ext
      · simpa using hrho_re
      · simpa using hrho_nonneg.2
    have hrho_x : rho x = 0 :=
      apply_eq_zero_of_star_mul_self_eq_zero rho hrho.1 hrho_xx
    calc
      rho a = rho (x + algebraMap ℂ A (chi a)) := by simp [x]
      _ = rho x + rho (algebraMap ℂ A (chi a)) := map_add rho _ _
      _ = chi a := by
        rw [hrho_x, zero_add, Algebra.algebraMap_eq_smul_one, map_smul, hrho.2]
        simp
      _ = WeakDual.CharacterSpace.toCLM chi a := rfl
  have hpsi_eq : psi = WeakDual.CharacterSpace.toCLM chi :=
    endpoint psi hpsi theta htheta s t hs ht hconv
  have htheta_eq : theta = WeakDual.CharacterSpace.toCLM chi :=
    endpoint theta htheta psi hpsi t s ht hs (by simpa [add_comm] using hconv)
  exact ⟨hpsi_eq, htheta_eq⟩
section Extension
variable [Nontrivial A]
def weakStateExtensionFace (D : StarSubalgebra ℂ A)
    (chi : WeakDual.characterSpace ℂ D) : Set (WeakDual ℂ A) :=
  {phi | phi ∈ weakStateSpace A ∧ ∀ d : D, phi d = chi d}
private theorem character_norm_eq_one (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)]
    (chi : WeakDual.characterSpace ℂ D) :
    ‖WeakDual.CharacterSpace.toCLM chi‖ = 1 := by
  apply le_antisymm
  · change ‖WeakDual.toStrongDual (chi : WeakDual ℂ D)‖ ≤ 1
    simpa using WeakDual.CharacterSpace.norm_le_norm_one chi
  · have h := (WeakDual.CharacterSpace.toCLM chi).le_opNorm (1 : D)
    simpa using h
theorem exists_state_extension (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)]
    (chi : WeakDual.characterSpace ℂ D) :
    ∃ phi : A →L[ℂ] ℂ, phi ∈ stateSpace A ∧ ∀ d : D, phi d = chi d := by
  let p : Submodule ℂ A := D.toSubalgebra.toSubmodule
  let f : StrongDual ℂ p := WeakDual.CharacterSpace.toCLM chi
  obtain ⟨phi, hext, hnorm⟩ := exists_extension_norm_eq p f
  have hfone : f (⟨1, D.one_mem⟩ : p) = 1 := by
    change chi (1 : D) = 1
    exact map_one chi
  have hphi_one : phi 1 = 1 := by
    calc
      phi 1 = f (⟨1, D.one_mem⟩ : p) := hext (⟨1, D.one_mem⟩ : p)
      _ = 1 := hfone
  have hphi_norm : ‖phi‖ ≤ 1 := by
    rw [hnorm]
    exact le_of_eq (character_norm_eq_one D chi)
  refine ⟨phi, ⟨nonnegative_of_norm_le_one_of_apply_one phi hphi_norm hphi_one,
    hphi_one⟩, ?_⟩
  intro d
  simpa [p, f] using hext (show p from d)
theorem isClosed_weakStateExtensionFace (D : StarSubalgebra ℂ A)
    (chi : WeakDual.characterSpace ℂ D) :
    IsClosed (weakStateExtensionFace D chi) := by
  simp only [weakStateExtensionFace, setOf_and, setOf_forall]
  exact isClosed_weakStateSpace.inter
    (isClosed_iInter fun d =>
      isClosed_eq (WeakDual.eval_continuous (d : A)) continuous_const)
theorem weakStateExtensionFace_subset_closedBall (D : StarSubalgebra ℂ A)
    (chi : WeakDual.characterSpace ℂ D) :
    weakStateExtensionFace D chi ⊆
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ A) 1 := by
  intro phi hphi
  simpa only [mem_preimage, mem_closedBall_zero_iff] using
    norm_le_one_of_mem_weakStateSpace hphi.1
theorem isCompact_weakStateExtensionFace (D : StarSubalgebra ℂ A)
    (chi : WeakDual.characterSpace ℂ D) :
    IsCompact (weakStateExtensionFace D chi) :=
  (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := A) 0 1).of_isClosed_subset
    (isClosed_weakStateExtensionFace D chi)
    (weakStateExtensionFace_subset_closedBall D chi)
theorem weakStateExtensionFace_nonempty (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)]
    (chi : WeakDual.characterSpace ℂ D) :
    (weakStateExtensionFace D chi).Nonempty := by
  obtain ⟨phi, hphi, hext⟩ := exists_state_extension D chi
  exact ⟨StrongDual.toWeakDual phi, hphi, hext⟩
theorem isExtreme_weakStateExtensionFace (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)]
    (chi : WeakDual.characterSpace ℂ D) :
    IsExtreme ℝ (weakStateSpace A) (weakStateExtensionFace D chi) := by
  let spectralOrderD : PartialOrder D := CStarAlgebra.spectralOrder D
  letI : LE D := spectralOrderD.toLE
  letI : LT D := spectralOrderD.toLT
  letI : PartialOrder D := spectralOrderD
  letI : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  have coe_nonnegative {d : D} (hd : 0 ≤ d) : 0 ≤ (d : A) := by
    rw [StarOrderedRing.nonneg_iff] at hd
    induction hd using AddSubmonoid.closure_induction with
    | mem x hx =>
        obtain ⟨y, rfl⟩ := hx
        simpa using star_mul_self_nonneg (y : A)
    | zero => simp
    | add x y _ _ hx hy =>
        simpa using add_nonneg hx hy
  refine ⟨fun _ h => h.1, ?_⟩
  intro psi hpsi theta htheta phi hphi hseg
  refine ⟨hpsi, ?_⟩
  let p : Submodule ℂ A := D.toSubalgebra.toSubmodule
  let psiD : D →L[ℂ] ℂ := psi.toStrongDual.comp p.subtypeL
  let thetaD : D →L[ℂ] ℂ := theta.toStrongDual.comp p.subtypeL
  have hpsiD : psiD ∈ stateSpace D := by
    refine ⟨?_, ?_⟩
    · intro d hd
      exact hpsi.1 (d : A) (coe_nonnegative hd)
    · exact hpsi.2
  have hthetaD : thetaD ∈ stateSpace D := by
    refine ⟨?_, ?_⟩
    · intro d hd
      exact htheta.1 (d : A) (coe_nonnegative hd)
    · exact htheta.2
  have hchi := isPureState_character chi
  rw [IsPureState, mem_extremePoints] at hchi
  have hsegD : WeakDual.CharacterSpace.toCLM chi ∈
      openSegment ℝ psiD thetaD := by
    rcases hseg with ⟨s, t, hs, ht, hst, hconv⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    apply ContinuousLinearMap.ext
    intro d
    have hv := congrArg (fun q : WeakDual ℂ A => q (d : A)) hconv
    change s • psi (d : A) + t • theta (d : A) = phi (d : A) at hv
    change s • psi (d : A) + t • theta (d : A) = chi d
    simpa only [hphi.2 d] using hv
  have hends := hchi.2 psiD hpsiD thetaD hthetaD hsegD
  intro d
  exact congrArg (fun q : D →L[ℂ] ℂ => q d) hends.1
theorem exists_pureState_extension (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)]
    (chi : WeakDual.characterSpace ℂ D) :
    ∃ phi : A →L[ℂ] ℂ,
      phi ∈ stateSpace A ∧ IsPureState A phi ∧ ∀ d : D, phi d = chi d := by
  obtain ⟨f, hfext⟩ := (isCompact_weakStateExtensionFace D chi).extremePoints_nonempty
    (weakStateExtensionFace_nonempty D chi)
  have hfstate : f ∈ (weakStateSpace A).extremePoints ℝ :=
    (isExtreme_weakStateExtensionFace D chi).extremePoints_subset_extremePoints hfext
  refine ⟨f.toStrongDual, hfext.1.1, ?_, hfext.1.2⟩
  rw [IsPureState, mem_extremePoints_iff_left]
  rw [mem_extremePoints_iff_left] at hfstate
  refine ⟨hfstate.1, ?_⟩
  intro psi hpsi theta htheta hseg
  let psi' : WeakDual ℂ A := StrongDual.toWeakDual psi
  let theta' : WeakDual ℂ A := StrongDual.toWeakDual theta
  have hseg' : f ∈ openSegment ℝ psi' theta' := by
    rcases hseg with ⟨s, t, hs, ht, hst, hconv⟩
    refine ⟨s, t, hs, ht, hst, ?_⟩
    apply DFunLike.ext _ _
    intro a
    change s • psi a + t • theta a = f a
    exact congrArg (fun q : StrongDual ℂ A => q a) hconv
  have heq : psi' = f := hfstate.2 psi' hpsi theta' htheta hseg'
  apply ContinuousLinearMap.ext
  intro a
  exact congrArg (fun q : WeakDual ℂ A => q a) heq
end Extension
end MX.A
end
section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem exists_pureState_nonzero_on_star_mul_self [Nontrivial A]
    {a : A} (ha : a ≠ 0) :
    ∃ phi : A →L[ℂ] ℂ,
      phi ∈ stateSpace A ∧ IsPureState A phi ∧ phi (star a * a) ≠ 0 := by
  let b : A := star a * a
  have hb : b ≠ 0 := by
    simpa only [b, CStarRing.star_mul_self_ne_zero_iff] using ha
  letI : IsStarNormal b := (IsSelfAdjoint.star_mul_self a).isStarNormal
  have hbself : IsSelfAdjoint b := by
    simpa only [b] using IsSelfAdjoint.star_mul_self a
  let D : StarSubalgebra ℂ A := StarAlgebra.elemental ℂ b
  let bd : D := ⟨b, StarAlgebra.elemental.self_mem ℂ b⟩
  obtain ⟨z, hzmem, hzrad⟩ := spectrum.exists_nnnorm_eq_spectralRadius b
  have hz : z ≠ 0 := by
    intro hzero
    subst z
    have hnorm : ‖b‖₊ = 0 := by
      apply ENNReal.coe_injective
      change (↑‖b‖₊ : ENNReal) = (0 : ENNReal)
      rw [← hbself.spectralRadius_eq_nnnorm]
      simpa using hzrad.symm
    exact hb (nnnorm_eq_zero.mp hnorm)
  obtain ⟨chi, hchi⟩ :=
    (StarAlgebra.elemental.bijective_characterSpaceToSpectrum b).2
      (⟨z, hzmem⟩ : spectrum ℂ b)
  have hchi_ne : chi bd ≠ 0 := by
    have hvalue := congrArg Subtype.val hchi
    change chi bd = z at hvalue
    exact hvalue.symm ▸ hz
  letI : IsClosed (D : Set A) := StarAlgebra.elemental.isClosed ℂ b
  obtain ⟨phi, hphi, hpure, hext⟩ := exists_pureState_extension D chi
  refine ⟨phi, hphi, hpure, ?_⟩
  have hvalue := hext bd
  change phi b = chi bd at hvalue
  exact fun hzero => hchi_ne (hvalue ▸ hzero)
namespace Representation
theorem injective_of_singleton [Nontrivial A]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi) :
    Function.Injective pi := by
  intro x y hxy
  let a : A := x - y
  have ha : pi a = 0 := by
    simp only [a, map_sub, hxy, sub_self]
  have hazero : a = 0 := by
    by_contra hane
    obtain ⟨phi, hphi, hpure, hdetect⟩ :=
      exists_pureState_nonzero_on_star_mul_self hane
    let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
    let xi : f.GNS := f.gnsCyclicVector
    have hxi : ‖xi‖ = 1 :=
      PositiveLinearMap.norm_gnsCyclicVector f
        (positiveLinearMapOfMemStateSpace_one phi hphi)
    have hxi_ne : xi ≠ 0 := by
      intro hzero
      simp [hzero] at hxi
    letI : Nontrivial f.GNS := nontrivial_of_ne xi 0 hxi_ne
    have hirr : Representation.IsIrreducible f.gnsStarAlgHom :=
      (Representation.isIrreducible_iff_starAlgHom f.gnsStarAlgHom).2
        (isIrreducible_pureState_gnsStarAlgHom phi hphi hpure)
    obtain ⟨U, hU⟩ := hsingle.2 f.GNS f.gnsStarAlgHom hirr
    have hfa : f.gnsStarAlgHom a = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      obtain ⟨q, rfl⟩ := U.surjective z
      calc
        f.gnsStarAlgHom a (U q) = U (pi a q) := (hU a q).symm
        _ = 0 := by rw [ha]; simp
    apply hdetect
    calc
      phi (star a * a) =
          inner ℂ xi (f.gnsStarAlgHom (star a * a) xi) :=
        (PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f _).symm
      _ = 0 := by rw [map_mul, map_star, hfa]; simp
  exact sub_eq_zero.mp hazero
end Representation
end MX.A
end
section
open Set
namespace MX.Topology
universe u
variable {X : Type u} [TopologicalSpace X]
theorem exists_isOpen_singleton [Nonempty X] [Countable X] [T1Space X]
    [BaireSpace X] : ∃ x : X, IsOpen ({x} : Set X) := by
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : X => ({x} : Set X))
    (fun _ => isClosed_singleton)
    (by ext y; simp)
  have hyx : y = x := mem_singleton_iff.mp (interior_subset hy)
  have hx : x ∈ interior ({x} : Set X) := hyx ▸ hy
  refine ⟨x, interior_eq_iff_isOpen.mp ?_⟩
  exact le_antisymm interior_subset (singleton_subset_iff.mpr hx)
end MX.Topology
end
section
open Set
namespace MX.A
universe u
variable {D : Type u} [CommCStarAlgebra D] [Nontrivial D]
theorem exists_projection_mul_eq_smul_of_isOpen_singleton
    (chi : WeakDual.characterSpace ℂ D)
    (hopen : IsOpen ({chi} : Set (WeakDual.characterSpace ℂ D))) :
    ∃ p : D, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ d : D, p * d = chi d • p := by
  have hclopen : IsClopen ({chi} : Set (WeakDual.characterSpace ℂ D)) :=
    ⟨isClosed_singleton, hopen⟩
  let e : WeakDual.characterSpace ℂ D → ℂ :=
    Set.indicator ({chi} : Set (WeakDual.characterSpace ℂ D)) (fun _ => 1)
  have he : Continuous e := hclopen.continuous_indicator continuous_const
  let F : C(WeakDual.characterSpace ℂ D, ℂ) := ⟨e, he⟩
  have hF : IsStarProjection F := by
    rw [isStarProjection_iff']
    constructor
    · ext psi
      by_cases hpsi : psi = chi
      · simp [F, e, hpsi]
      · simp [F, e, hpsi]
    · ext psi
      by_cases hpsi : psi = chi
      · simp [F, e, hpsi]
      · simp [F, e, hpsi]
  let p : D := (gelfandStarTransform D).symm F
  have hp : IsStarProjection p := hF.map (gelfandStarTransform D).symm
  have hptransform : gelfandStarTransform D p = F :=
    (gelfandStarTransform D).apply_symm_apply F
  have hpvalue : chi p = 1 := by
    change (gelfandStarTransform D p) chi = 1
    rw [hptransform]
    simp [F, e]
  have hpne : p ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hpvalue
    exact zero_ne_one hpvalue
  refine ⟨p, hp, hpne, ?_⟩
  intro d
  apply (gelfandStarTransform D).injective
  ext psi
  change psi (p * d) = psi (chi d • p)
  by_cases hpsi : psi = chi
  · subst psi
    simp [hpvalue]
  · have hpzero : psi p = 0 := by
      change (gelfandStarTransform D p) psi = 0
      rw [hptransform]
      simp [F, e, hpsi]
    simp [hpzero]
end MX.A
end
section
open Set
open scoped ComplexStarModule
namespace MX.A
universe u
variable {A : Type u} [CStarAlgebra A]
def IsMaximalAbelian (D : StarSubalgebra ℂ A) : Prop :=
  IsMulCommutative D ∧
    ∀ E : StarSubalgebra ℂ A, IsMulCommutative E → D ≤ E → E ≤ D
theorem exists_maximalAbelian :
    ∃ D : StarSubalgebra ℂ A, IsMaximalAbelian D := by
  let S : Set (StarSubalgebra ℂ A) := {D | IsMulCommutative D}
  have hbot : (⊥ : StarSubalgebra ℂ A) ∈ S := by
    change IsMulCommutative (⊥ : StarSubalgebra ℂ A)
    refine IsMulCommutative.of_comm fun x y => ?_
    apply Subtype.ext
    obtain ⟨r, hr⟩ := x.2
    obtain ⟨s, hs⟩ := y.2
    change (x : A) * (y : A) = (y : A) * (x : A)
    rw [← hr, ← hs]
    exact Algebra.commutes r (algebraMap ℂ A s)
  obtain ⟨D, _hbotD, hD, hmax⟩ :=
    zorn_le_nonempty₀ S (fun c hcS hc y hy => by
      letI : Nonempty c := ⟨⟨y, hy⟩⟩
      let F : c → StarSubalgebra ℂ A := fun d => d.1
      have hdir : Directed (· ≤ ·) F := by
        intro i j
        by_cases hij' : i = j
        · subst j
          exact ⟨i, le_rfl, le_rfl⟩
        have hcoe : (i.1 : StarSubalgebra ℂ A) ≠ j.1 :=
          fun h => hij' (Subtype.ext h)
        rcases hc i.2 j.2 hcoe with hij | hji
        · exact ⟨j, hij, le_rfl⟩
        · exact ⟨i, le_rfl, hji⟩
      letI (d : c) : IsMulCommutative (F d) := hcS d.2
      refine ⟨⨆ d : c, F d, ?_, ?_⟩
      · change IsMulCommutative (↥(⨆ d : c, F d))
        exact StarSubalgebra.isMulCommutative_iSup hdir
      · intro z hz
        exact le_iSup F ⟨z, hz⟩)
      (⊥ : StarSubalgebra ℂ A) hbot
  exact ⟨D, hD, fun E hE hDE => hmax hE hDE⟩
theorem IsMaximalAbelian.isClosed {D : StarSubalgebra ℂ A}
    (hD : IsMaximalAbelian D) : IsClosed (D : Set A) := by
  let E : StarSubalgebra ℂ A := D.topologicalClosure
  have hE : IsMulCommutative E := by
    letI : IsMulCommutative D := hD.1
    letI : CommRing E :=
      StarSubalgebra.commRingTopologicalClosure D (fun x y => mul_comm' x y)
    infer_instance
  have hED : E ≤ D := hD.2 E hE (StarSubalgebra.le_topologicalClosure D)
  have heq : E = D := le_antisymm hED (StarSubalgebra.le_topologicalClosure D)
  rw [← heq]
  exact StarSubalgebra.isClosed_topologicalClosure D
theorem IsMaximalAbelian.mem_of_isSelfAdjoint_of_commute
    {D : StarSubalgebra ℂ A} (hD : IsMaximalAbelian D)
    {x : A} (hx : IsSelfAdjoint x)
    (hcomm : ∀ d : D, x * (d : A) = (d : A) * x) : x ∈ D := by
  let S : Set A := insert x (D : Set A)
  have hpair : ∀ y ∈ S, ∀ z ∈ S, y * z = z * y := by
    intro y hy z hz
    change y = x ∨ y ∈ D at hy
    change z = x ∨ z ∈ D at hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · rfl
    · exact hcomm ⟨z, hz⟩
    · exact (hcomm ⟨y, hy⟩).symm
    · letI : IsMulCommutative D := hD.1
      exact congrArg Subtype.val (mul_comm' (⟨y, hy⟩ : D) (⟨z, hz⟩ : D))
  have hstarS : ∀ y ∈ S, star y ∈ S := by
    intro y hy
    change y = x ∨ y ∈ D at hy
    change star y = x ∨ star y ∈ D
    rcases hy with rfl | hy
    · exact Or.inl hx.star_eq
    · exact Or.inr (star_mem hy)
  let E : StarSubalgebra ℂ A := StarAlgebra.adjoin ℂ S
  have hE : IsMulCommutative E :=
    StarAlgebra.isMulCommutative_adjoin ℂ
      (fun y hy z hz => hpair y hy z hz)
      (fun y hy z hz => hpair y hy (star z) (hstarS z hz))
  have hDE : D ≤ E := by
    intro d hd
    exact StarAlgebra.subset_adjoin ℂ S (show (d : A) ∈ S from Or.inr hd)
  have hED : E ≤ D := hD.2 E hE hDE
  exact hED (StarAlgebra.subset_adjoin ℂ S (show x ∈ S from Or.inl rfl))
theorem IsMaximalAbelian.mem_of_commute
    {D : StarSubalgebra ℂ A} (hD : IsMaximalAbelian D)
    {x : A} (hcomm : ∀ d : D, x * (d : A) = (d : A) * x) : x ∈ D := by
  have hxcomm (d : D) : Commute x (d : A) := hcomm d
  have hstarcomm (d : D) : Commute (star x) (d : A) := by
    have h := hxcomm (star d)
    change Commute x (star (d : A)) at h
    exact h.star_left
  have hrcomm (d : D) : (ℜ x : A) * (d : A) = (d : A) * (ℜ x : A) := by
    rw [realPart_apply_coe]
    exact ((hxcomm d).add_left (hstarcomm d)).smul_left (2 : ℝ)⁻¹
  have hicomm (d : D) : (ℑ x : A) * (d : A) = (d : A) * (ℑ x : A) := by
    rw [imaginaryPart_apply_coe]
    exact (((hxcomm d).sub_left (hstarcomm d)).smul_left (2 : ℝ)⁻¹).smul_left (-Complex.I)
  have hr : (ℜ x : A) ∈ D :=
    hD.mem_of_isSelfAdjoint_of_commute (ℜ x).property hrcomm
  have hi : (ℑ x : A) ∈ D :=
    hD.mem_of_isSelfAdjoint_of_commute (ℑ x).property hicomm
  rw [← realPart_add_I_smul_imaginaryPart x]
  exact D.add_mem hr (D.smul_mem hi Complex.I)
end MX.A
end
section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
theorem exists_unit_eigenvector_of_character [Nontrivial A]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi)
    (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)]
    (chi : WeakDual.characterSpace ℂ D) :
    ∃ eta : H, ‖eta‖ = 1 ∧
      ∀ d : D, pi (d : A) eta = chi d • eta := by
  obtain ⟨phi, hphi, hpure, hext⟩ := exists_pureState_extension D chi
  let f : A →ₚ[ℂ] ℂ := positiveLinearMapOfMemStateSpace phi hphi
  let xi : f.GNS := f.gnsCyclicVector
  have hxi : ‖xi‖ = 1 :=
    PositiveLinearMap.norm_gnsCyclicVector f
      (positiveLinearMapOfMemStateSpace_one phi hphi)
  have hxi_ne : xi ≠ 0 := by
    intro hzero
    simp [hzero] at hxi
  letI : Nontrivial f.GNS := nontrivial_of_ne xi 0 hxi_ne
  have hirr : Representation.IsIrreducible f.gnsStarAlgHom :=
    (Representation.isIrreducible_iff_starAlgHom f.gnsStarAlgHom).2
      (isIrreducible_pureState_gnsStarAlgHom phi hphi hpure)
  obtain ⟨U, hU⟩ := hsingle.2 f.GNS f.gnsStarAlgHom hirr
  have heigen (d : D) :
      f.gnsStarAlgHom (d : A) xi = chi d • xi := by
    let q : D := d - algebraMap ℂ D (chi d)
    have hchiq : chi q = 0 := by
      dsimp [q]
      rw [map_sub, AlgHomClass.commutes]
      simp
    have hchiqq : chi (star q * q) = 0 := by
      rw [map_mul, map_star, hchiq]
      simp
    have hphiqq : phi (star (q : A) * (q : A)) = 0 := by
      have hvalue := hext (star q * q)
      change phi (star (q : A) * (q : A)) = chi (star q * q) at hvalue
      exact hvalue.trans hchiqq
    have hinner :
        inner ℂ (f.gnsStarAlgHom (q : A) xi)
          (f.gnsStarAlgHom (q : A) xi) = 0 := by
      calc
        inner ℂ (f.gnsStarAlgHom (q : A) xi)
            (f.gnsStarAlgHom (q : A) xi) =
            Representation.vectorFunctional f.gnsStarAlgHom xi
              (star (q : A) * (q : A)) := by
          simpa using
            (Representation.vectorFunctional_star_mul
              f.gnsStarAlgHom xi (q : A) (q : A)).symm
        _ = f (star (q : A) * (q : A)) :=
          PositiveLinearMap.inner_gnsCyclicVector_gnsStarAlgHom f _
        _ = phi (star (q : A) * (q : A)) := rfl
        _ = 0 := hphiqq
    have hqzero : f.gnsStarAlgHom (q : A) xi = 0 :=
      inner_self_eq_zero.mp hinner
    have hsub : f.gnsStarAlgHom (d : A) xi - chi d • xi = 0 := by
      calc
        f.gnsStarAlgHom (d : A) xi - chi d • xi =
            f.gnsStarAlgHom (q : A) xi := by
          simp [q, Algebra.algebraMap_eq_smul_one]
        _ = 0 := hqzero
    exact sub_eq_zero.mp hsub
  refine ⟨U.symm xi, (U.symm.norm_map xi).trans hxi, ?_⟩
  intro d
  apply U.injective
  calc
    U (pi (d : A) (U.symm xi)) =
        f.gnsStarAlgHom (d : A) xi := by simpa using hU (d : A) (U.symm xi)
    _ = chi d • xi := heigen d
    _ = U (chi d • U.symm xi) := by simp
end Representation
end MX.A
end
section
open Function Metric Set
open scoped ComplexOrder InnerProduct
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
theorem countable_characterSpace_of_singleton [Nontrivial A]
    [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi)
    (D : StarSubalgebra ℂ A) [IsClosed (D : Set A)] :
    Countable (WeakDual.characterSpace ℂ D) := by
  choose eta heta_norm heta_eigen using fun chi : WeakDual.characterSpace ℂ D =>
    exists_unit_eigenvector_of_character pi hsingle D chi
  have horth : Pairwise fun chi psi : WeakDual.characterSpace ℂ D =>
      inner ℂ (eta chi) (eta psi) = 0 := by
    intro chi psi hne
    obtain ⟨d, hd⟩ : ∃ d : D, chi d ≠ psi d := by
      by_contra hall
      push Not at hall
      exact hne (WeakDual.CharacterSpace.ext hall)
    have hadj : ContinuousLinearMap.adjoint (pi (d : A)) = pi (star (d : A)) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    have heq := (pi (d : A)).adjoint_inner_right (eta chi) (eta psi)
    rw [hadj] at heq
    change inner ℂ (eta chi) (pi ((star d : D) : A) (eta psi)) =
      inner ℂ (pi (d : A) (eta chi)) (eta psi) at heq
    rw [heta_eigen psi (star d), heta_eigen chi d] at heq
    simp only [inner_smul_left, inner_smul_right, map_star] at heq
    by_contra hinner
    have hstar : star (psi d) = star (chi d) :=
      mul_right_cancel₀ hinner heq
    exact hd (star_injective hstar).symm
  have hdist (chi psi : WeakDual.characterSpace ℂ D) (hne : chi ≠ psi) :
      1 ≤ dist (eta chi) (eta psi) := by
    rw [dist_eq_norm]
    have hsq := norm_sub_mul_self (𝕜 := ℂ) (eta chi) (eta psi)
    rw [horth hne, map_zero, heta_norm chi, heta_norm psi] at hsq
    norm_num at hsq
    nlinarith [norm_nonneg (eta chi - eta psi)]
  have hballs : Pairwise (Disjoint on fun chi : WeakDual.characterSpace ℂ D =>
      ball (eta chi) (1 / 3 : ℝ)) := by
    intro chi psi hne
    apply ball_disjoint_ball
    have := hdist chi psi hne
    norm_num at this ⊢
    linarith
  exact hballs.countable_of_isOpen_disjoint
    (fun _ => isOpen_ball)
    (fun chi => ⟨eta chi, mem_ball_self (by norm_num)⟩)
end Representation
end MX.A
end
section
open Set
open scoped ComplexOrder IsMulCommutative
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem corner_eq_smul_of_maximalAbelian
    (D : StarSubalgebra ℂ A) (hD : IsMaximalAbelian D)
    (chi : WeakDual.characterSpace ℂ D) (p : D)
    (hp : IsStarProjection p)
    (hpd : ∀ d : D, p * d = chi d • p) :
    ∀ a : A, ∃ c : ℂ, (p : A) * a * (p : A) = c • (p : A) := by
  letI : IsMulCommutative D := hD.1
  intro a
  let x : A := (p : A) * a * (p : A)
  have hpda (d : D) : (p : A) * (d : A) = chi d • (p : A) :=
    congrArg Subtype.val (hpd d)
  have hdpa (d : D) : (d : A) * (p : A) = chi d • (p : A) := by
    calc
      (d : A) * (p : A) = ((d * p : D) : A) := rfl
      _ = ((p * d : D) : A) := congrArg Subtype.val (mul_comm' d p)
      _ = chi d • (p : A) := hpda d
  have hxcomm (d : D) : x * (d : A) = (d : A) * x := by
    calc
      x * (d : A) = (p : A) * a * ((p : A) * (d : A)) := by simp [x, mul_assoc]
      _ = (p : A) * a * (chi d • (p : A)) := by rw [hpda d]
      _ = chi d • x := by simp [x, mul_assoc]
      _ = (chi d • (p : A)) * a * (p : A) := by simp [x, mul_assoc]
      _ = ((d : A) * (p : A)) * a * (p : A) := by rw [hdpa d]
      _ = (d : A) * x := by simp [x, mul_assoc]
  have hxmem : x ∈ D := hD.mem_of_commute hxcomm
  let xd : D := ⟨x, hxmem⟩
  have hcorner := congrArg Subtype.val (hpd xd)
  change (p : A) * x = chi xd • (p : A) at hcorner
  have hpidem : (p : A) * (p : A) = (p : A) :=
    congrArg Subtype.val hp.isIdempotentElem.eq
  have hpx : (p : A) * x = x := by
    calc
      (p : A) * x = ((p : A) * (p : A)) * a * (p : A) := by
        simp [x, mul_assoc]
      _ = x := by rw [hpidem]
  refine ⟨chi xd, ?_⟩
  change x = chi xd • (p : A)
  exact hpx.symm.trans hcorner
namespace Representation
theorem exists_nonzero_projection_scalar_corner [Nontrivial A]
    [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi) :
    ∃ p : A, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ a : A, ∃ c : ℂ, p * a * p = c • p := by
  obtain ⟨D, hD⟩ := exists_maximalAbelian (A := A)
  letI : IsClosed (D : Set A) := hD.isClosed
  letI : IsMulCommutative D := hD.1
  letI : CommCStarAlgebra D := {}
  have hcount := countable_characterSpace_of_singleton pi hsingle D
  letI : Countable (WeakDual.characterSpace ℂ D) := hcount
  obtain ⟨chi, hchi⟩ :=
    MX.Topology.exists_isOpen_singleton
      (X := WeakDual.characterSpace ℂ D)
  obtain ⟨p, hp, hpne, hpd⟩ :=
    exists_projection_mul_eq_smul_of_isOpen_singleton chi hchi
  refine ⟨(p : A), hp.map D.subtype, ?_,
    corner_eq_smul_of_maximalAbelian D hD chi p hp hpd⟩
  intro hzero
  apply hpne
  apply Subtype.ext
  exact hzero
end Representation
end MX.A
end
section
open Set
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
theorem exists_unitVector_map_eq_rankOne_of_scalar_corner
    (pi : Representation A H) (hirr : pi.IsIrreducible)
    {p : A} (hp : IsStarProjection p) (hpmap : pi p ≠ 0)
    (hcorner : ∀ a : A, ∃ c : ℂ, p * a * p = c • p) :
    ∃ e : H, ‖e‖ = 1 ∧
      pi p = InnerProductSpace.rankOne ℂ e e := by
  classical
  let P : H →L[ℂ] H := pi p
  have hPstar : IsStarProjection P := hp.map pi
  obtain ⟨xi, hxi⟩ : ∃ xi : H, P xi ≠ 0 := by
    by_contra h
    push_neg at h
    apply hpmap
    apply ContinuousLinearMap.ext
    intro x
    simpa [P] using h x
  let v : H := P xi
  have hv : v ≠ 0 := hxi
  have horbit : DenseRange (StarAlgHom.orbitMap pi v) :=
    denseRange_orbitMap_of_isIrreducible pi hirr hv
  have hPrange : P.range = ℂ ∙ v := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hx : x ∈ closure (Set.range (StarAlgHom.orbitMap pi v)) := by
        rw [horbit.closure_range]
        trivial
      apply (Set.MapsTo.closure_left (f := P)
        (s := Set.range (StarAlgHom.orbitMap pi v))
        (t := (ℂ ∙ v : Submodule ℂ H)) ?_
        P.continuous (Submodule.closed_of_finiteDimensional (ℂ ∙ v))) hx
      rintro _ ⟨a, rfl⟩
      obtain ⟨c, hc⟩ := hcorner a
      have hcalc : P (pi a v) = c • v := by
        calc
          P (pi a v) = (P * pi a * P) xi := rfl
          _ = pi (p * a * p) xi := by simp [P]
          _ = pi (c • p) xi := by rw [hc]
          _ = c • v := by simp [P, v]
      change P (pi a v) ∈ (ℂ ∙ v : Submodule ℂ H)
      rw [hcalc]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨xi, rfl⟩
  let e : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, hvnorm]
  have hspan : ℂ ∙ v = ℂ ∙ e := by
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      apply Submodule.mem_span_singleton.mpr
      refine ⟨((‖v‖ : ℝ) : ℂ), ?_⟩
      simp [e, hvnorm]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  letI : P.range.HasOrthogonalProjection :=
    Classical.choose (isStarProjection_iff_eq_starProjection_range.mp hPstar)
  have hPeq : P = P.range.starProjection :=
    Classical.choose_spec (isStarProjection_iff_eq_starProjection_range.mp hPstar)
  refine ⟨e, he, ?_⟩
  change P = InnerProductSpace.rankOne ℂ e e
  calc
    P = P.range.starProjection := hPeq
    _ = InnerProductSpace.rankOne ℂ e e :=
      MX.I.starProjection_eq_rankOne_of_eq_span
        P.range e he (hPrange.trans hspan)
theorem isCompactOperator_map_of_scalar_corner
    (pi : Representation A H) (hirr : pi.IsIrreducible)
    {p : A} (hp : IsStarProjection p) (hpmap : pi p ≠ 0)
    (hcorner : ∀ a : A, ∃ c : ℂ, p * a * p = c • p) :
    IsCompactOperator (pi p) := by
  obtain ⟨e, _he, hmap⟩ :=
    exists_unitVector_map_eq_rankOne_of_scalar_corner pi hirr hp hpmap hcorner
  rw [hmap]
  exact isCompactOperator_rankOne e e
end Representation
end MX.A
end
section
open Set
open scoped ComplexOrder
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
theorem finiteDimensional_space_of_singleton [Nontrivial A]
    [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi) :
    FiniteDimensional ℂ H := by
  have hinj : Function.Injective pi := injective_of_singleton pi hsingle
  have hsimple : IsSimpleCStarAlgebra A :=
    isSimpleCStarAlgebra_of_singleton_of_injective pi hsingle hinj
  obtain ⟨p, hp, hpne, hcorner⟩ :=
    exists_nonzero_projection_scalar_corner pi hsingle
  have hpmap : pi p ≠ 0 := by
    intro hzero
    apply hpne
    apply hinj
    simpa using hzero
  have hpcompact : IsCompactOperator (pi p) :=
    isCompactOperator_map_of_scalar_corner pi hsingle.1 hp hpmap hcorner
  let piNU : A →⋆ₙₐ H →L[ℂ] H := pi.toNonUnitalStarAlgHom
  let I : TwoSidedIdeal A := MX.C.compactPreimageIdeal piNU
  have hpI : p ∈ I :=
    (MX.C.mem_compactPreimageIdeal piNU p).2 hpcompact
  have hIne : I ≠ ⊥ := by
    intro hbot
    have hpzero : p = 0 := by
      rw [hbot] at hpI
      simpa using hpI
    exact hpne hpzero
  have hItop : I = ⊤ :=
    (hsimple.2 I
      (MX.C.isClosed_compactPreimageIdeal piNU)).resolve_left hIne
  have honeI : (1 : A) ∈ I := by
    rw [hItop]
    trivial
  have honeCompact : IsCompactOperator (pi (1 : A)) :=
    (MX.C.mem_compactPreimageIdeal piNU 1).1 honeI
  have hcompactOne :
      IsCompactOperator ((1 : H →L[ℂ] H) : H → H) := by
    simpa only [map_one, one_apply_eq_self] using honeCompact
  apply FiniteDimensional.of_isCompactOperator_id
  change IsCompactOperator (fun x : H => x)
  exact hcompactOne
theorem finiteDimensional_algebra_of_singleton [Nontrivial A]
    [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi) :
    FiniteDimensional ℂ A := by
  letI : FiniteDimensional ℂ H :=
    finiteDimensional_space_of_singleton pi hsingle
  letI : FiniteDimensional ℂ (H →L[ℂ] H) :=
    ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.of_injective
    (LinearMapClass.linearMap pi) (injective_of_singleton pi hsingle)
end Representation
end MX.A
end
section
open scoped ComplexOrder ComplexStarModule
namespace MX.A
universe u v
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Representation
theorem exists_preimage_of_isSelfAdjoint [Nontrivial H]
    [FiniteDimensional ℂ H]
    (pi : Representation A H) (hirr : pi.IsIrreducible)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) :
    ∃ a : A, pi a = T := by
  obtain ⟨a, _ha, _hanorm, hexact⟩ :=
    exists_selfAdjoint_norm_le_two_mul_and_eq_on pi
      (isIrreducible_starAlgHom pi hirr) (⊤ : Submodule ℂ H) T hT
  refine ⟨a, ContinuousLinearMap.ext fun x => ?_⟩
  exact hexact x (by trivial)
theorem surjective_of_irreducible_of_finiteDimensional [Nontrivial H]
    [FiniteDimensional ℂ H]
    (pi : Representation A H) (hirr : pi.IsIrreducible) :
    Function.Surjective pi := by
  intro T
  obtain ⟨a, ha⟩ :=
    exists_preimage_of_isSelfAdjoint pi hirr
      (ℜ T : H →L[ℂ] H) (ℜ T).prop
  obtain ⟨b, hb⟩ :=
    exists_preimage_of_isSelfAdjoint pi hirr
      (ℑ T : H →L[ℂ] H) (ℑ T).prop
  refine ⟨a + Complex.I • b, ?_⟩
  calc
    pi (a + Complex.I • b) = pi a + Complex.I • pi b := by simp
    _ = (ℜ T : H →L[ℂ] H) + Complex.I • (ℑ T : H →L[ℂ] H) := by
      rw [ha, hb]
    _ = T := realPart_add_I_smul_imaginaryPart T
theorem isCompactOperatorModel_of_singleton [Nontrivial A]
    [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi) :
    IsCompactOperatorModel pi.toNonUnitalStarAlgHom := by
  letI : Nontrivial H := nontrivial_of_isNonzero pi hsingle.1.1
  letI : FiniteDimensional ℂ H :=
    finiteDimensional_space_of_singleton pi hsingle
  refine ⟨injective_of_singleton pi hsingle, ?_, ?_⟩
  · intro a
    change IsCompactOperator (pi a)
    exact isCompactOperator_of_locallyCompactSpace_rng (pi a)
  · intro T _hT
    exact surjective_of_irreducible_of_finiteDimensional pi hsingle.1 T
theorem faithful_and_compactOperatorModel_of_singleton [Nontrivial A]
    [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModel.{u, v, u} pi) :
    Function.Injective pi ∧
      IsCompactOperatorModel pi.toNonUnitalStarAlgHom :=
  ⟨injective_of_singleton pi hsingle,
    isCompactOperatorModel_of_singleton pi hsingle⟩
end Representation
end MX.A
end
section
open scoped ComplexOrder
namespace MX.A
universe u v w
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace NonUnitalRepresentation
theorem isIrreducible_toNonUnitalStarAlgHom
    (pi : Representation A H) (hirr : pi.IsIrreducible) :
    IsIrreducible pi.toNonUnitalStarAlgHom := by
  exact ⟨hirr.1, hirr.2⟩
end NonUnitalRepresentation
namespace Representation
def IsSingletonIrreducibleModelAmongNonUnital
    (pi : Representation A H) : Prop :=
  pi.IsIrreducible ∧
    ∀ (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] (rho : NonUnitalRepresentation (A := A) (H := K)),
      ∀ hrho : rho.IsIrreducible,
        pi.UnitaryEquivalent (rho.toUnital hrho)
theorem IsSingletonIrreducibleModelAmongNonUnital.isSingletonIrreducibleModel
    {pi : Representation A H}
    (hpi : IsSingletonIrreducibleModelAmongNonUnital.{u, v, w} pi) :
    IsSingletonIrreducibleModel.{u, v, w} pi := by
  refine ⟨hpi.1, ?_⟩
  intro K _ _ _ rho hrho
  let rhoNU : NonUnitalRepresentation (A := A) (H := K) :=
    rho.toNonUnitalStarAlgHom
  have hrhoNU : rhoNU.IsIrreducible :=
    NonUnitalRepresentation.isIrreducible_toNonUnitalStarAlgHom rho hrho
  obtain ⟨U, hU⟩ := hpi.2 K rhoNU hrhoNU
  refine ⟨U, ?_⟩
  intro a x
  simpa [rhoNU] using hU a x
theorem IsSingletonIrreducibleModel.isSingletonIrreducibleModelAmongNonUnital
    {pi : Representation A H}
    (hpi : IsSingletonIrreducibleModel.{u, v, w} pi) :
    IsSingletonIrreducibleModelAmongNonUnital.{u, v, w} pi := by
  refine ⟨hpi.1, ?_⟩
  intro K _ _ _ rho hrho
  exact hpi.2 K (rho.toUnital hrho)
    (NonUnitalRepresentation.isIrreducible_toUnital rho hrho)
theorem faithful_and_compactOperatorModel_of_singleton_amongNonUnital
    [Nontrivial A] [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModelAmongNonUnital.{u, v, u} pi) :
    Function.Injective pi ∧
      IsCompactOperatorModel pi.toNonUnitalStarAlgHom :=
  faithful_and_compactOperatorModel_of_singleton pi
    hsingle.isSingletonIrreducibleModel
theorem finiteDimensional_space_of_singleton_amongNonUnital
    [Nontrivial A] [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModelAmongNonUnital.{u, v, u} pi) :
    FiniteDimensional ℂ H :=
  finiteDimensional_space_of_singleton pi hsingle.isSingletonIrreducibleModel
theorem finiteDimensional_algebra_of_singleton_amongNonUnital
    [Nontrivial A] [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H)
    (hsingle : IsSingletonIrreducibleModelAmongNonUnital.{u, v, u} pi) :
    FiniteDimensional ℂ A :=
  finiteDimensional_algebra_of_singleton pi hsingle.isSingletonIrreducibleModel
theorem not_singleton_amongNonUnital_of_infiniteDimensional
    [Nontrivial A] (hA : ¬ FiniteDimensional ℂ A)
    [TopologicalSpace.SeparableSpace H]
    (pi : Representation A H) :
    ¬ IsSingletonIrreducibleModelAmongNonUnital.{u, v, u} pi := by
  intro hsingle
  exact hA (finiteDimensional_algebra_of_singleton_amongNonUnital pi hsingle)
end Representation
end MX.A
end
section
namespace MX.C
open MX.C
universe u v
theorem exists_shell_of_approximately_inner
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (alpha : A ≃⋆ₐ[ℂ] A)
    (happrox : ∀ (F : Finset A) (epsilon : ℝ), 0 < epsilon →
      ∃ g : unitary A, ∀ a ∈ F,
        ‖alpha a - (g : A) * a * star (g : A)‖ < epsilon)
    (f : A) (hf : IsStarProjection f) :
    ∃ w : A, star w * w = alpha f ∧ w * star w = f := by
  classical
  obtain ⟨g, hg⟩ := happrox {f} 1 zero_lt_one
  have hclose : ‖alpha f - (g : A) * f * star (g : A)‖ < 1 :=
    hg f (by simp)
  have he : IsStarProjection (alpha f) := hf.map alpha
  have hr : IsStarProjection ((g : A) * f * star (g : A)) :=
    hf.unitary_conjugate g
  obtain ⟨t, ht⟩ :=
    he.exists_unitary_conjugate_of_norm_sub_lt_one hr hclose
  let w := matchedLink g t (alpha f)
  exact ⟨w, matchedLink_supports g t (alpha f) f he ht⟩
theorem exists_shell_family_of_approximately_inner
    (A : Type u) {ι : Type v}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (alpha : A ≃⋆ₐ[ℂ] A)
    (happrox : ∀ (F : Finset A) (epsilon : ℝ), 0 < epsilon →
      ∃ g : unitary A, ∀ a ∈ F,
        ‖alpha a - (g : A) * a * star (g : A)‖ < epsilon)
    (f : ι → A) (hf : ∀ i, IsStarProjection (f i)) :
    ∃ w : ι → A, ∀ i,
      star (w i) * w i = alpha (f i) ∧ w i * star (w i) = f i := by
  classical
  have hlinks (i : ι) : ∃ w : A,
      star w * w = alpha (f i) ∧ w * star w = f i :=
    exists_shell_of_approximately_inner A alpha happrox (f i) (hf i)
  exact ⟨fun i => Classical.choose (hlinks i),
    fun i => Classical.choose_spec (hlinks i)⟩
end MX.C
end
section
open Filter Topology
open scoped ComplexOrder

namespace MX.C.CAR

class CARRoot : Type 1 where
  B : Type
  instCStar : CStarAlgebra B
  instOrd : PartialOrder B
  instStarOrd : StarOrderedRing B
  not_fin : ¬ FiniteDimensional ℂ B
  simple : ∀ I : TwoSidedIdeal B, IsClosed (I : Set B) → I = ⊥ ∨ I = ⊤
  rootState : B →L[ℂ] ℂ
  pure_root : MX.C.IsPureState B rootState
  rootFlag : ℕ → B
  flag_zero : rootFlag 0 = 1
  flag_proj : ∀ n : ℕ, IsStarProjection (rootFlag n)
  flag_succ_le : ∀ n : ℕ, rootFlag (n + 1) ≤ rootFlag n
  root_flag : ∀ n : ℕ, rootState (rootFlag n) = 1
  compress : ∀ b : B, Tendsto (fun n => ‖rootFlag n * b * rootFlag n - rootState b • rootFlag n‖) atTop (nhds 0)
  hom : ∀ (phi psi : B →L[ℂ] ℂ), MX.C.IsPureState B phi →
    MX.C.IsPureState B psi →
    ∃ alpha : B ≃⋆ₐ[ℂ] B, (∀ a : B, phi (alpha a) = psi a) ∧
      ∀ (F : Finset B) (epsilon : ℝ), 0 < epsilon →
        ∃ v : unitary B, ∀ a ∈ F, ‖alpha a - (v : B) * a * star (v : B)‖ < epsilon

variable [hsrc : CARRoot]

abbrev Limit : Type := hsrc.B
instance instCStarLimit : CStarAlgebra Limit := hsrc.instCStar
instance instOrdLimit : PartialOrder Limit := hsrc.instOrd
instance instStarOrdLimit : StarOrderedRing Limit := hsrc.instStarOrd
instance instNontrivialLimit : Nontrivial Limit := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hsrc.not_fin inferInstance

private lemma nonempty_nontrivial_of_not_fin : Nontrivial Limit := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hsrc.not_fin inferInstance

noncomputable def rootState : Limit →L[ℂ] ℂ := hsrc.rootState
noncomputable def rootFlag (n : ℕ) : Limit := hsrc.rootFlag n
noncomputable def compressionError (n : ℕ) (b : Limit) : Limit := rootFlag n * b * rootFlag n - rootState b • rootFlag n
theorem not_finiteDimensional : ¬ FiniteDimensional ℂ Limit := hsrc.not_fin
theorem isSimpleCStarAlgebra_limit : MX.C.IsSimpleCStarAlgebra Limit :=
  ⟨nonempty_nontrivial_of_not_fin, hsrc.simple⟩
theorem isPureState_rootState : MX.C.IsPureState Limit rootState := hsrc.pure_root
theorem rootFlag_zero : rootFlag 0 = 1 := hsrc.flag_zero
theorem isStarProjection_rootFlag (n : ℕ) : IsStarProjection (rootFlag n) := hsrc.flag_proj n
theorem rootFlag_succ_le (n : ℕ) : rootFlag (n + 1) ≤ rootFlag n := hsrc.flag_succ_le n
theorem antitone_rootFlag : Antitone rootFlag := antitone_nat_of_succ_le hsrc.flag_succ_le
theorem rootState_rootFlag (n : ℕ) : rootState (rootFlag n) = 1 := hsrc.root_flag n
theorem tendsto_norm_compressionError (b : Limit) :
    Tendsto (fun n => ‖compressionError n b‖) atTop (nhds 0) := hsrc.compress b

def PureStateHomogeneity : Prop :=
  ∀ (phi psi : Limit →L[ℂ] ℂ), MX.C.IsPureState Limit phi →
    MX.C.IsPureState Limit psi →
    ∃ alpha : Limit ≃⋆ₐ[ℂ] Limit, (∀ a : Limit, phi (alpha a) = psi a) ∧
      ∀ (F : Finset Limit) (epsilon : ℝ), 0 < epsilon →
        ∃ v : unitary Limit, ∀ a ∈ F, ‖alpha a - (v : Limit) * a * star (v : Limit)‖ < epsilon

theorem homogeneity : PureStateHomogeneity := hsrc.hom

noncomputable def crps : MX.C.PureState Limit :=
  ⟨rootState, isPureState_rootState⟩

end MX.C.CAR
end
section
variable [MX.C.CAR.CARRoot]
section
open Filter Topology
open scoped BigOperators ComplexOrder
namespace MX.C.CAR
noncomputable def rootShell (n : ℕ) : Limit :=
  rootFlag n - rootFlag (n + 1)
@[simp]
theorem rootShell_eq_shell (n : ℕ) :
    rootShell n = MX.Algebra.shell rootFlag n :=
  rfl
theorem isStarProjection_rootShell (n : ℕ) : IsStarProjection (rootShell n) := by
  have hmul : rootFlag n * rootFlag (n + 1) = rootFlag (n + 1) :=
    ((isStarProjection_rootFlag (n + 1)).le_iff_mul_eq_right
      (isStarProjection_rootFlag n)).1 (rootFlag_succ_le n)
  exact (isStarProjection_rootFlag (n + 1)).sub_of_mul_eq_right
    (isStarProjection_rootFlag n) hmul
@[simp]
theorem star_rootShell_mul_rootShell (n : ℕ) :
    star (rootShell n) * rootShell n = rootShell n := by
  rw [(isStarProjection_rootShell n).isSelfAdjoint.star_eq,
    (isStarProjection_rootShell n).isIdempotentElem.eq]
@[simp]
theorem rootShell_mul_star_rootShell (n : ℕ) :
    rootShell n * star (rootShell n) = rootShell n := by
  rw [(isStarProjection_rootShell n).isSelfAdjoint.star_eq,
    (isStarProjection_rootShell n).isIdempotentElem.eq]
theorem sum_rootShell_range (N : ℕ) :
    ∑ n ∈ Finset.range N, rootShell n = 1 - rootFlag N := by
  calc
    ∑ n ∈ Finset.range N, rootShell n =
        ∑ n ∈ Finset.range N, MX.Algebra.shell rootFlag n := by
          simp only [rootShell_eq_shell]
    _ = rootFlag 0 - rootFlag N :=
      MX.Algebra.sum_shell_range rootFlag N
    _ = 1 - rootFlag N := by rw [rootFlag_zero]
theorem rootShell_identity_family :
    (∀ a : Limit,
      (MX.C.PureState.representative crps
        crps.classOf).1
          ((StarAlgEquiv.refl ℂ Limit) a) = crps.1 a) ∧
    ∀ n,
      star (rootShell n) * rootShell n =
          (StarAlgEquiv.refl ℂ Limit) (rootShell n) ∧
        rootShell n * star (rootShell n) = rootShell n := by
  constructor
  · intro a
    simp
  · intro n
    exact ⟨star_rootShell_mul_rootShell n,
      rootShell_mul_star_rootShell n⟩
theorem tendsto_norm_transported_compressionError
    (alpha : Limit ≃⋆ₐ[ℂ] Limit) (phi : Limit →L[ℂ] ℂ)
    (hstate : ∀ a : Limit, phi (alpha a) = rootState a)
    (b : Limit) :
    Tendsto
      (fun n ↦ ‖alpha (rootFlag n) * b * alpha (rootFlag n) -
        phi b • alpha (rootFlag n)‖)
      atTop (nhds 0) := by
  have hstate' : rootState (alpha.symm b) = phi b := by
    simpa using (hstate (alpha.symm b)).symm
  have hnorm (n : ℕ) :
      ‖alpha (rootFlag n) * b * alpha (rootFlag n) -
          phi b • alpha (rootFlag n)‖ =
        ‖compressionError n (alpha.symm b)‖ := by
    rw [← StarAlgEquiv.norm_map alpha (compressionError n (alpha.symm b))]
    simp [compressionError, hstate']
  exact (tendsto_norm_compressionError (alpha.symm b)).congr'
    (Filter.Eventually.of_forall fun n ↦ (hnorm n).symm)
theorem tendsto_transported_compressionError
    (alpha : Limit ≃⋆ₐ[ℂ] Limit) (phi : Limit →L[ℂ] ℂ)
    (hstate : ∀ a : Limit, phi (alpha a) = rootState a)
    (b : Limit) :
    Tendsto
      (fun n ↦ alpha (rootFlag n) * b * alpha (rootFlag n) -
        phi b • alpha (rootFlag n))
      atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_norm_transported_compressionError alpha phi hstate b
end MX.C.CAR
end
section
noncomputable section
open Filter Topology
open scoped ENNReal lp InnerProduct
namespace MX.C.CAR
open MX.A
open MX.I
set_option maxHeartbeats 800000 in
structure RepresentativeShellData (j : MX.C.PureState.GNSClass Limit) where
  alpha : Limit ≃⋆ₐ[ℂ] Limit
  state_eq : ∀ a : Limit,
    (MX.C.PureState.representative crps j).1 (alpha a) =
      crps.1 a
  link : ℕ → Limit
  initial_support : ∀ n,
    star (link n) * link n = alpha (rootShell n)
  final_support : ∀ n,
    link n * star (link n) = rootShell n
set_option maxHeartbeats 800000 in
structure RSF where
  data : ∀ j : MX.C.PureState.GNSClass Limit, RepresentativeShellData j
  root_alpha : (data crps.classOf).alpha =
    StarAlgEquiv.refl ℂ Limit
  root_link : ∀ n, (data crps.classOf).link n = rootShell n
set_option maxHeartbeats 800000 in
noncomputable def rsd (family : RSF)
    (j : MX.C.PureState.GNSClass Limit) : RepresentativeShellData j :=
  family.data j
set_option maxHeartbeats 800000 in
@[simp]
theorem representativeShellData_root_alpha (family : RSF) :
    (rsd family crps.classOf).alpha =
      StarAlgEquiv.refl ℂ Limit :=
  family.root_alpha
set_option maxHeartbeats 800000 in
@[simp]
theorem representativeShellData_root_link (family : RSF)
    (n : ℕ) :
    (rsd family crps.classOf).link n =
      rootShell n :=
  family.root_link n
set_option maxHeartbeats 800000 in
noncomputable def tflag (family : RSF)
    (j : MX.C.PureState.GNSClass Limit) (n : ℕ) : Limit :=
  (rsd family j).alpha (rootFlag n)
set_option maxHeartbeats 800000 in
theorem isStarProjection_transportedFlag (family : RSF)
    (j : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    IsStarProjection (tflag family j n) :=
  (isStarProjection_rootFlag n).map (rsd family j).alpha
set_option maxHeartbeats 800000 in
@[simp]
theorem transportedFlag_root (family : RSF) (n : ℕ) :
    tflag family crps.classOf n = rootFlag n := by
  simp [tflag]
set_option maxHeartbeats 800000 in
@[simp]
theorem transportedFlag_zero (family : RSF)
    (j : MX.C.PureState.GNSClass Limit) : tflag family j 0 = 1 := by
  simp [tflag, rootFlag_zero]
set_option maxHeartbeats 800000 in
theorem rootFlag_mul_of_le {m n : ℕ} (hmn : m ≤ n) :
    rootFlag m * rootFlag n = rootFlag n :=
  ((isStarProjection_rootFlag n).le_iff_mul_eq_right
    (isStarProjection_rootFlag m)).1 (antitone_rootFlag hmn)
set_option maxHeartbeats 800000 in
theorem transportedFlag_mul_of_le (family : RSF)
    (j : MX.C.PureState.GNSClass Limit) {m n : ℕ} (hmn : m ≤ n) :
    tflag family j m * tflag family j n =
      tflag family j n := by
  change (rsd family j).alpha (rootFlag m) *
      (rsd family j).alpha (rootFlag n) =
        (rsd family j).alpha (rootFlag n)
  rw [← map_mul, rootFlag_mul_of_le hmn]
set_option maxHeartbeats 800000 in
theorem representativeLink_initial (family : RSF)
    (j : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    star ((rsd family j).link n) *
        (rsd family j).link n =
      tflag family j n - tflag family j (n + 1) := by
  simpa [tflag, rootShell] using
    (rsd family j).initial_support n
set_option maxHeartbeats 800000 in
theorem representativeLink_final (family : RSF)
    (j : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    (rsd family j).link n *
        star ((rsd family j).link n) =
      rootFlag n - rootFlag (n + 1) := by
  simpa [rootShell] using (rsd family j).final_support n
set_option maxHeartbeats 800000 in
theorem tendsto_representative_transported_compression
    (family : RSF) (i : MX.C.PureState.GNSClass Limit)
    (b : Limit) :
    Tendsto
      (fun n ↦ tflag family i n * b * tflag family i n -
        (MX.C.PureState.representative crps i).1 b •
          tflag family i n)
      atTop (nhds 0) := by
  exact tendsto_transported_compressionError
    (rsd family i).alpha
    (MX.C.PureState.representative crps i).1
    (rsd family i).state_eq b
set_option maxHeartbeats 800000 in
theorem selectedVector_fixed_transportedFlag (family : RSF)
    (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    MX.C.PureState.selectedRepresentation crps i
        (tflag family i n)
        (MX.C.PureState.selectedVector crps i) =
      MX.C.PureState.selectedVector crps i := by
  apply projection_apply_eq_self_of_vectorFunctional_eq_one
    (MX.C.PureState.selectedRepresentation crps i)
    (tflag family i n) (isStarProjection_transportedFlag family i n)
    (MX.C.PureState.selectedVector crps i)
    (MX.C.PureState.norm_selectedVector crps i)
  calc
    Representation.vectorFunctional
        (MX.C.PureState.selectedRepresentation crps i)
        (MX.C.PureState.selectedVector crps i)
        (tflag family i n) =
      (MX.C.PureState.representative crps i).1
        (tflag family i n) :=
          DFunLike.congr_fun (MX.C.PureState.selected_vectorFunctional
            crps i) _
    _ = rootState (rootFlag n) :=
      (rsd family i).state_eq (rootFlag n)
    _ = 1 := rootState_rootFlag n
set_option maxHeartbeats 800000 in
theorem selected_commonFixedProjection_eq_rankOne
    (family : RSF) (i : MX.C.PureState.GNSClass Limit) :
    commonFixedProjection (fun n ↦
      MX.C.PureState.selectedRepresentation crps i
        (tflag family i n)) =
      InnerProductSpace.rankOne ℂ
        (MX.C.PureState.selectedVector crps i)
        (MX.C.PureState.selectedVector crps i) := by
  apply commonFixedProjection_eq_rankOne_of_dense_orbit
    (MX.C.PureState.selectedRepresentation crps i)
    (tflag family i)
    (MX.C.PureState.representative crps i).1
    (MX.C.PureState.selectedVector crps i)
  · intro n
    exact (isStarProjection_transportedFlag family i n).isSelfAdjoint.star_eq
  · exact tendsto_representative_transported_compression family i
  · exact selectedVector_fixed_transportedFlag family i
  · intro b
    exact (DFunLike.congr_fun (MX.C.PureState.selected_vectorFunctional
      crps i) b).symm
  · exact MX.C.PureState.denseRange_representative_gns_orbit
      crps i
set_option maxHeartbeats 800000 in
theorem selected_commonFixedProjection_eq_zero
    (family : RSF) {i j : MX.C.PureState.GNSClass Limit}
    (hij : j ≠ i) :
    commonFixedProjection (fun n ↦
      MX.C.PureState.selectedRepresentation crps j
        (tflag family i n)) = 0 := by
  apply commonFixedProjection_eq_zero_of_no_unitary
    (MX.C.PureState.selectedRepresentation crps i)
    (MX.C.PureState.selectedRepresentation crps j)
    (tflag family i)
    (MX.C.PureState.representative crps i).1
    (MX.C.PureState.selectedVector crps i)
  · intro n
    exact (isStarProjection_transportedFlag family i n).isSelfAdjoint.star_eq
  · exact tendsto_representative_transported_compression family i
  · intro b
    exact DFunLike.congr_fun (MX.C.PureState.selected_vectorFunctional
      crps i) b
  · exact MX.C.PureState.denseRange_representative_gns_orbit
      crps i
  · exact MX.C.PureState.isIrreducible_selectedRepresentation
      crps j
  · intro U
    exact MX.C.PureState.no_unitaryIntertwiner_selectedRepresentation
      crps hij.symm U
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem iInf_range_atomic_transportedFlag_eq_span
    (family : RSF) (i : MX.C.PureState.GNSClass Limit) :
    (⨅ n, (atomicRepresentation
      (MX.C.PureState.selectedRepresentation crps)
      (tflag family i n)).range) =
      ℂ ∙ MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i) := by
  classical
  simpa [MX.C.PureState.selectedEmbedding] using
    (iInf_range_atomicRepresentation_eq_span
      (MX.C.PureState.selectedRepresentation crps)
      (tflag family i)
      (isStarProjection_transportedFlag family i) i
      (MX.C.PureState.selectedVector crps i)
      (MX.C.PureState.norm_selectedVector crps i)
      (selected_commonFixedProjection_eq_rankOne family i)
      (fun j hji ↦ selected_commonFixedProjection_eq_zero family hji))
end MX.C.CAR
end
end
section
noncomputable section
open Filter Topology
open scoped ComplexOrder ENNReal lp InnerProduct
namespace MX.C.CAR
open MX.A
open MX.I
set_option maxHeartbeats 1200000 in
noncomputable def sar :
    Representation Limit
      (MX.C.PureState.SAH crps) :=
  atomicRepresentation
    (MX.C.PureState.selectedRepresentation crps)
set_option maxHeartbeats 1200000 in
theorem selectedRootRepresentation_injective :
    Function.Injective
      (MX.C.PureState.selectedRepresentation crps
        crps.classOf) := by
  let π := MX.C.PureState.selectedRepresentation crps
    crps.classOf
  have hirr := MX.C.PureState.isIrreducible_selectedRepresentation
    crps crps.classOf
  have hker_closed : IsClosed ((TwoSidedIdeal.ker π.toRingHom) : Set Limit) := by
    have hcont : Continuous π := AddMonoidHomClass.continuous_of_bound
      ({ toFun := π, map_add' := map_add π, map_zero' := map_zero π } : Limit →+ _) 1
      (fun a => by
        change ‖π.toNonUnitalStarAlgHom a‖ ≤ 1 * ‖a‖
        simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom a)
    have hset : ((TwoSidedIdeal.ker π.toRingHom) : Set Limit) = {a : Limit | π a = 0} := by
      ext a; exact TwoSidedIdeal.mem_ker π.toRingHom
    rw [hset]; exact isClosed_eq hcont continuous_const
  have hker_ne_top : TwoSidedIdeal.ker π.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : π 1 = 0 := (TwoSidedIdeal.mem_ker π.toRingHom).mp (by rw [htop]; trivial)
    let v := MX.C.PureState.selectedVector crps
      crps.classOf
    have hv : ‖v‖ = 1 := MX.C.PureState.norm_selectedVector
      crps crps.classOf
    have hv0 : v = 0 := by
      have := congrArg (fun T => T v) h1
      simpa [map_one] using this
    rw [hv0, norm_zero] at hv
    norm_num at hv
  have hker_bot : TwoSidedIdeal.ker π.toRingHom = ⊥ :=
    (isSimpleCStarAlgebra_limit.2 _ hker_closed).resolve_right hker_ne_top
  intro a b hab
  have hm : a - b ∈ TwoSidedIdeal.ker π.toRingHom := by
    rw [TwoSidedIdeal.mem_ker π.toRingHom]
    change π (a - b) = 0; rw [map_sub, show π a = π b from hab, sub_self]
  rw [hker_bot] at hm
  exact sub_eq_zero.mp (by simpa [TwoSidedIdeal.mem_bot] using hm)
set_option maxHeartbeats 1200000 in
theorem selectedAtomicRepresentation_injective :
    Function.Injective sar := by
  exact atomicRepresentation_injective_of_component
    (MX.C.PureState.selectedRepresentation crps)
    crps.classOf selectedRootRepresentation_injective
set_option maxHeartbeats 1200000 in
noncomputable def representedInitialFlag (family : RSF)
    (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    Submodule ℂ (MX.C.PureState.SAH crps) :=
  (sar (tflag family i n)).range
set_option maxHeartbeats 1200000 in
noncomputable def representedRootFlag (n : ℕ) :
    Submodule ℂ (MX.C.PureState.SAH crps) :=
  (sar (rootFlag n)).range
set_option maxHeartbeats 1200000 in
noncomputable instance instHasOrthogonalProjectionRepresentedInitialFlag
    (family : RSF) (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    (representedInitialFlag family i n).HasOrthogonalProjection :=
  (isStarProjection_iff_eq_starProjection_range.mp
    (IsStarProjection.map_representation sar
      (isStarProjection_transportedFlag family i n))).choose
set_option maxHeartbeats 1200000 in
theorem selectedAtomicRepresentation_transportedFlag_eq_starProjection
    (family : RSF) (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    sar (tflag family i n) =
      (representedInitialFlag family i n).starProjection :=
  (isStarProjection_iff_eq_starProjection_range.mp
    (IsStarProjection.map_representation sar
      (isStarProjection_transportedFlag family i n))).choose_spec
set_option maxHeartbeats 1200000 in
noncomputable instance instHasOrthogonalProjectionRepresentedRootFlag (n : ℕ) :
    (representedRootFlag n).HasOrthogonalProjection :=
  (isStarProjection_iff_eq_starProjection_range.mp
    (IsStarProjection.map_representation sar
      (isStarProjection_rootFlag n))).choose
set_option maxHeartbeats 1200000 in
theorem selectedAtomicRepresentation_rootFlag_eq_starProjection (n : ℕ) :
    sar (rootFlag n) =
      (representedRootFlag n).starProjection :=
  (isStarProjection_iff_eq_starProjection_range.mp
    (IsStarProjection.map_representation sar
      (isStarProjection_rootFlag n))).choose_spec
set_option maxHeartbeats 1200000 in
noncomputable def representedFinalFlag (_family : RSF)
    (_i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    Submodule ℂ (MX.C.PureState.SAH crps) :=
  representedRootFlag n
set_option maxHeartbeats 1200000 in
noncomputable instance instHasOrthogonalProjectionRepresentedFinalFlag
    (family : RSF) (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    (representedFinalFlag family i n).HasOrthogonalProjection := by
  change (representedRootFlag n).HasOrthogonalProjection
  infer_instance
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
noncomputable instance instHasOrthogonalProjectionIInfRepresentedInitialFlag
    (family : RSF) (i : MX.C.PureState.GNSClass Limit) :
    (⨅ n, representedInitialFlag family i n).HasOrthogonalProjection := by
  have hspan :
      (⨅ n, representedInitialFlag family i n) =
        ℂ ∙ MX.C.PureState.selectedEmbedding crps i
          (MX.C.PureState.selectedVector crps i) := by
    simpa [representedInitialFlag, sar] using
      (iInf_range_atomic_transportedFlag_eq_span family i)
  rw [hspan]
  infer_instance
set_option maxHeartbeats 1200000 in
noncomputable instance instHasOrthogonalProjectionIInfRepresentedFinalFlag
    (family : RSF) (i : MX.C.PureState.GNSClass Limit) :
    (⨅ n, representedFinalFlag family i n).HasOrthogonalProjection := by
  have hspan :
      (⨅ n, representedFinalFlag family i n) =
        ℂ ∙ MX.C.PureState.selectedEmbedding crps
          crps.classOf
          (MX.C.PureState.selectedVector crps
            crps.classOf) := by
    simpa [representedFinalFlag, representedRootFlag,
      sar] using
      (iInf_range_atomic_transportedFlag_eq_span family
        crps.classOf)
  rw [hspan]
  infer_instance
set_option maxHeartbeats 1200000 in
noncomputable def representedShellLink (family : RSF)
    (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    MX.C.PureState.SAH crps →L[ℂ]
      MX.C.PureState.SAH crps :=
  sar ((rsd family i).link n)
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem exists_completedAtomicShellModel (family : RSF) :
    ∃ L : MX.C.PureState.GNSClass Limit →
        MX.C.PureState.SAH crps →L[ℂ]
          MX.C.PureState.SAH crps,
      (∀ i, L i ∈ unitary
        (MX.C.PureState.SAH crps →L[ℂ]
          MX.C.PureState.SAH crps)) ∧
      (∀ i, L i (MX.C.PureState.selectedEmbedding crps i
          (MX.C.PureState.selectedVector crps i)) =
        MX.C.PureState.selectedEmbedding crps
          crps.classOf
          (MX.C.PureState.selectedVector crps
            crps.classOf)) ∧
      (∀ i n, (L i).comp (sar
          (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n) ∧
      L crps.classOf = 1 ∧
      Function.Injective
        (MX.C.AtomicConstruction.sourceHom sar L) ∧
      MX.A.Representation.IsIrreducible
        (MX.C.AtomicConstruction.ambientInclusion sar L) := by
  classical
  let U := representedInitialFlag family
  let V := representedFinalFlag family
  let W := representedShellLink family
  have hUproj (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
      sar (tflag family i n) =
        (U i n).starProjection := by
    exact selectedAtomicRepresentation_transportedFlag_eq_starProjection family i n
  have hVproj (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
      sar (rootFlag n) = (V i n).starProjection :=
    by simpa [V, representedFinalFlag] using
      selectedAtomicRepresentation_rootFlag_eq_starProjection n
  have hUspan (i : MX.C.PureState.GNSClass Limit) :
      (⨅ n, U i n) =
        ℂ ∙ MX.C.PureState.selectedEmbedding crps i
          (MX.C.PureState.selectedVector crps i) := by
    simpa [U, representedInitialFlag, sar] using
      (iInf_range_atomic_transportedFlag_eq_span family i)
  have hVspan (i : MX.C.PureState.GNSClass Limit) :
      (⨅ n, V i n) =
        ℂ ∙ MX.C.PureState.selectedEmbedding crps
          crps.classOf
          (MX.C.PureState.selectedVector crps
            crps.classOf) := by
    simpa [V, representedFinalFlag, representedRootFlag,
      sar] using
      (iInf_range_atomic_transportedFlag_eq_span family
        crps.classOf)
  have hU : ∀ i, Antitone (U i) := by
    intro i m n hmn
    rintro x ⟨y, rfl⟩
    refine ⟨sar (tflag family i n) y, ?_⟩
    have heq :
        sar (tflag family i m) *
            sar (tflag family i n) =
          sar (tflag family i n) := by
      rw [← map_mul, transportedFlag_mul_of_le family i hmn]
    exact congrArg
      (fun T : MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps ↦ T y) heq
  have hV : ∀ i, Antitone (V i) := by
    intro i m n hmn
    rintro x ⟨y, rfl⟩
    refine ⟨sar (rootFlag n) y, ?_⟩
    have heq : sar (rootFlag m) *
        sar (rootFlag n) =
          sar (rootFlag n) := by
      rw [← map_mul, rootFlag_mul_of_le hmn]
    exact congrArg
      (fun T : MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps ↦ T y) heq
  have hU0 : ∀ i, U i 0 = ⊤ := by
    intro i
    rw [← Submodule.range_starProjection (U i 0), ← hUproj i 0,
      transportedFlag_zero, map_one]
    exact LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  have hV0 : ∀ i, V i 0 = ⊤ := by
    intro i
    rw [← Submodule.range_starProjection (V i 0), ← hVproj i 0,
      rootFlag_zero, map_one]
    exact LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
  have hInitial : ∀ i n, ((W i n)†).comp (W i n) =
      Submodule.projectionShell (U i) n := by
    intro i n
    change star (sar
        ((rsd family i).link n)) *
        sar ((rsd family i).link n) = _
    rw [← map_star, ← map_mul, representativeLink_initial, map_sub,
      hUproj i n, hUproj i (n + 1)]
    rfl
  have hFinal : ∀ i n, (W i n).comp ((W i n)†) =
      Submodule.projectionShell (V i) n := by
    intro i n
    change sar
        ((rsd family i).link n) *
        star (sar
          ((rsd family i).link n)) = _
    rw [← map_star, ← map_mul, representativeLink_final, map_sub,
      hVproj i n, hVproj i (n + 1)]
    rfl
  have hUShell : ∀ i n,
      sar
          (tflag family i n - tflag family i (n + 1)) =
        Submodule.projectionShell (U i) n := by
    intro i n
    rw [map_sub, hUproj i n, hUproj i (n + 1)]
    rfl
  have hUinf : ∀ i, (⨅ n, U i n).starProjection =
      InnerProductSpace.rankOne ℂ
        (MX.C.PureState.selectedEmbedding crps i
          (MX.C.PureState.selectedVector crps i))
        (MX.C.PureState.selectedEmbedding crps i
          (MX.C.PureState.selectedVector crps i)) := by
    intro i
    apply starProjection_eq_rankOne_of_eq_span
      (⨅ n, U i n)
      (MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i))
    simpa [MX.C.PureState.selectedEmbedding, norm_coordinateEmbedding] using
      MX.C.PureState.norm_selectedVector crps i
    exact hUspan i
  have hVinf : ∀ i, (⨅ n, V i n).starProjection =
      InnerProductSpace.rankOne ℂ
        (MX.C.PureState.selectedEmbedding crps
          crps.classOf
          (MX.C.PureState.selectedVector crps
            crps.classOf))
        (MX.C.PureState.selectedEmbedding crps
          crps.classOf
          (MX.C.PureState.selectedVector crps
            crps.classOf)) := by
    intro i
    apply starProjection_eq_rankOne_of_eq_span
      (⨅ n, V i n)
      (MX.C.PureState.selectedEmbedding crps
        crps.classOf
        (MX.C.PureState.selectedVector crps
          crps.classOf))
    simpa [MX.C.PureState.selectedEmbedding, norm_coordinateEmbedding] using
      MX.C.PureState.norm_selectedVector crps
        crps.classOf
    exact hVspan i
  obtain ⟨L, hLunit, hLmap, hLterm, hLirr⟩ :=
    MX.C.AtomicConstruction.exists_irreducible_pureAtomicShellModel
      crps W U V hU hV hU0 hV0 hInitial hFinal hUinf hVinf
  have hLsource (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
      (L i).comp (sar
          (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n := by
    rw [hUShell i n]
    exact hLterm i n
  have hRootShell (n : ℕ) :
      representedShellLink family crps.classOf n =
        Submodule.projectionShell (U crps.classOf) n := by
    rw [Submodule.projectionShell, ← hUproj, ← hUproj]
    simp [W, U, representedShellLink, rootShell, map_sub]
  have hLroot : L crps.classOf = 1 := by
    apply ContinuousLinearMap.eq_one_of_comp_projectionShell_eq_self_of_rankOne_iInf
      (L crps.classOf) (U crps.classOf)
      (hU crps.classOf) (hU0 crps.classOf)
      (MX.C.PureState.selectedEmbedding crps
        crps.classOf
        (MX.C.PureState.selectedVector crps
          crps.classOf))
    · simpa [MX.C.PureState.selectedEmbedding, norm_coordinateEmbedding] using
        MX.C.PureState.norm_selectedVector crps
          crps.classOf
    · exact hUinf crps.classOf
    · intro n
      rw [hLterm]
      change representedShellLink family crps.classOf n =
        Submodule.projectionShell (U crps.classOf) n
      exact hRootShell n
    · exact hLmap crps.classOf
  exact ⟨L, hLunit, hLmap, hLsource, hLroot,
    MX.C.AtomicConstruction.sourceHom_injective sar L
      selectedAtomicRepresentation_injective,
    hLirr⟩
end MX.C.CAR
end
end
section
noncomputable section
open Filter Topology
open scoped ComplexOrder ENNReal lp InnerProduct
namespace MX.C.CAR
open MX.A
open MX.I
universe v
set_option maxHeartbeats 1200000 in
abbrev AtomicTarget
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps) :=
  MX.C.AtomicConstruction.concreteTarget sar L
set_option maxHeartbeats 1200000 in
noncomputable def rrep
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K) :
    Representation Limit K :=
  rho.comp (MX.C.AtomicConstruction.sourceHom sar L)
set_option maxHeartbeats 1200000 in
noncomputable def rgu
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (i : MX.C.PureState.GNSClass Limit) : unitary (K →L[ℂ] K) := by
  have htarget : MX.C.AtomicConstruction.generator sar L i ∈
      unitary (AtomicTarget L) := by
    rw [Unitary.mem_iff]
    constructor
    · apply Subtype.ext
      exact (hLunit i).1
    · apply Subtype.ext
      exact (hLunit i).2
  exact ⟨rho (MX.C.AtomicConstruction.generator sar L i),
    Unitary.map_mem rho htarget⟩
set_option maxHeartbeats 1200000 in
@[simp]
theorem representedGeneratorUnitary_coe
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (i : MX.C.PureState.GNSClass Limit) :
    ((rgu L hLunit rho i : unitary (K →L[ℂ] K)) :
      K →L[ℂ] K) =
      rho (MX.C.AtomicConstruction.generator sar L i) := rfl
set_option maxHeartbeats 1200000 in
theorem representedGenerator_comp_sourceShell
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (i : MX.C.PureState.GNSClass Limit) (n : ℕ) :
    ((Unitary.linearIsometryEquiv
      (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) :
        K →L[ℂ] K).comp
      (rrep L rho
        (tflag family i n - tflag family i (n + 1))) =
      rrep L rho
        ((rsd family i).link n) := by
  have htarget :
      MX.C.AtomicConstruction.generator sar L i *
          MX.C.AtomicConstruction.sourceHom sar L
            (tflag family i n - tflag family i (n + 1)) =
        MX.C.AtomicConstruction.sourceHom sar L
          ((rsd family i).link n) := by
    apply Subtype.ext
    exact hLsource i n
  rw [Unitary.coe_linearIsometryEquiv_apply, representedGeneratorUnitary_coe]
  simpa only [rrep, StarAlgHom.comp_apply, map_mul,
    ContinuousLinearMap.mul_def] using
    congrArg rho htarget
set_option maxHeartbeats 1200000 in
theorem exists_targetShellReconstruction
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (i : MX.C.PureState.GNSClass Limit) :
    let sigma := rrep L rho
    let p := tflag family i
    let q := rootFlag
    let w := (rsd family i).link
    let U : ℕ → Submodule ℂ K := fun n ↦ (sigma (p n)).range
    let V : ℕ → Submodule ℂ K := fun n ↦ (sigma (q n)).range
    ∃ S T P Q R : K →L[ℂ] K,
      ContinuousLinearMap.StronglyConverges
        (ContinuousLinearMap.partialSum (fun n ↦ sigma (w n))) atTop S ∧
      ContinuousLinearMap.StronglyConverges
        (ContinuousLinearMap.partialSum (fun n ↦ (sigma (w n))†)) atTop T ∧
      ‖S‖ ≤ 1 ∧ ‖T‖ ≤ 1 ∧ T = S† ∧
      IsStarProjection P ∧ P.range = ⨅ n, U n ∧
      IsStarProjection Q ∧ Q.range = ⨅ n, V n ∧
      (S†).comp S = 1 - P ∧ S.comp (S†) = 1 - Q ∧
      (Unitary.linearIsometryEquiv
        (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) =
          S + R ∧
      R = ((Unitary.linearIsometryEquiv
        (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) :
          K →L[ℂ] K).comp P ∧
      (R†).comp R = P ∧ R.comp (R†) = Q ∧
      R = (Q.comp R).comp P ∧
      (∀ x, x ∈ ⨅ n, U n ↔
        (Unitary.linearIsometryEquiv
          (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) x ∈
            ⨅ n, V n) := by
  dsimp only
  apply exists_represented_unitaryCompletion_of_sourceShells
    (rrep L rho)
    (Unitary.linearIsometryEquiv
      (rgu L hLunit rho i))
    (tflag family i) rootFlag
    (rsd family i).link
    (isStarProjection_transportedFlag family i) isStarProjection_rootFlag
    (transportedFlag_zero family i) rootFlag_zero
    (fun _ _ hmn ↦ transportedFlag_mul_of_le family i hmn)
    (fun _ _ hmn ↦ rootFlag_mul_of_le hmn)
    (representativeLink_initial family i)
    (representativeLink_final family i)
    (representedGenerator_comp_sourceShell family L hLunit hLsource rho i)
end MX.C.CAR
end
end
section
noncomputable section
open Filter Topology
open scoped ComplexOrder ENNReal lp InnerProduct
namespace MX.C.CAR
open MX.A
open MX.I
universe v
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem isIrreducible_restrictedRepresentation_of_all_fixed_bot
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (hrho : rho.IsIrreducible)
    (hzero : ∀ i, (⨅ n,
      ((rrep L rho) (tflag family i n)).range) = ⊥) :
    (rrep L rho).IsIrreducible := by
  letI : Nontrivial K := Representation.nontrivial_of_isNonzero rho hrho.1
  refine ⟨Representation.isNonzero_of_nontrivial _, ?_⟩
  intro M hM
  have hgenerator (i : MX.C.PureState.GNSClass Limit) :
      M.Reduces (rho (MX.C.AtomicConstruction.generator sar L i)) := by
    obtain ⟨S, T, P, Q, R, hS, hT, -, -, hAdj, -, hPrange, -, -, -, -,
        heq, hR, -, -, -, -⟩ :=
      exists_targetShellReconstruction family L hLunit hLsource rho i
    have hPzero : P = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      have hx : P x ∈ P.range := ⟨x, rfl⟩
      rw [hPrange, hzero i, Submodule.mem_bot] at hx
      exact hx
    have hRzero : R = 0 := by
      rw [hR, hPzero]
      simp
    have hsum :
        ((Unitary.linearIsometryEquiv
          (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) :
            K →L[ℂ] K) = S := by
      simpa [hRzero] using heq
    have hW (n : ℕ) : M.Reduces
        ((rrep L rho)
          ((rsd family i).link n)) := by
      constructor
      · intro x hx
        exact (hM.2 ((rsd family i).link n) x hx).1
      · intro x hx
        exact (hM.2 ((rsd family i).link n) x hx).2
    have hSreduces : M.Reduces S :=
      Submodule.Reduces.of_stronglyConverges_partialSum hM.1 hW hS hT hAdj
    change M.Reduces
      (((rgu L hLunit rho i : unitary (K →L[ℂ] K)) :
        K →L[ℂ] K))
    rw [show ((rgu L hLunit rho i :
      unitary (K →L[ℂ] K)) : K →L[ℂ] K) = S by simpa using hsum]
    exact hSreduces
  have hsource (a : Limit) :
      M.Reduces (rho (MX.C.AtomicConstruction.sourceHom sar L a)) := by
    constructor
    · intro x hx
      exact (hM.2 a x hx).1
    · intro x hx
      exact (hM.2 a x hx).2
  have hall := MX.C.AtomicConstruction.reduces_concreteTarget_of_generators
    sar L rho M hM.1 hsource hgenerator
  apply hrho.2 M
  refine ⟨hM.1, ?_⟩
  intro a x hx
  exact ⟨(hall a).1 hx, (hall a).2 hx⟩
set_option maxHeartbeats 1200000 in
theorem exists_nonzero_targetFixedSpace
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (hrho : rho.IsIrreducible) :
    ∃ i : MX.C.PureState.GNSClass Limit,
      (⨅ n, ((rrep L rho)
        (tflag family i n)).range) ≠ ⊥ := by
  by_contra hnone
  have hzero : ∀ i : MX.C.PureState.GNSClass Limit,
      (⨅ n, ((rrep L rho)
        (tflag family i n)).range) = ⊥ := by
    intro i
    by_contra hi
    exact hnone ⟨i, hi⟩
  have hsigma := isIrreducible_restrictedRepresentation_of_all_fixed_bot
    family L hLunit hLsource rho hrho hzero
  obtain ⟨j, e, he⟩ := MX.C.irreducible_covered_by_pureState_representative
    crps (rrep L rho) hsigma
  let xi := MX.C.PureState.selectedVector crps j
  let eta : K := e.symm xi
  have heta_norm : ‖eta‖ = 1 := by
    simp [eta, xi, MX.C.PureState.norm_selectedVector]
  have hfix (n : ℕ) :
      (rrep L rho) (tflag family j n) eta = eta := by
    apply e.injective
    calc
      e ((rrep L rho) (tflag family j n) eta) =
          (MX.C.PureState.selectedRepresentation crps j)
            (tflag family j n) (e eta) := by
        simpa [MX.C.PureState.selectedRepresentation] using
          he (tflag family j n) eta
      _ = (MX.C.PureState.selectedRepresentation crps j)
            (tflag family j n) xi := by simp [eta]
      _ = xi := selectedVector_fixed_transportedFlag family j n
      _ = e eta := by simp [eta]
  have heta_mem : eta ∈ (⨅ n,
      ((rrep L rho) (tflag family j n)).range) := by
    rw [Submodule.mem_iInf]
    intro n
    exact ⟨eta, hfix n⟩
  rw [hzero j, Submodule.mem_bot] at heta_mem
  have := congrArg norm heta_mem
  simpa [heta_norm] using this
end MX.C.CAR
end
end
section
noncomputable section
open Filter Topology
open scoped ComplexOrder ENNReal lp InnerProduct
namespace MX.C.CAR
open MX.A
open MX.I
universe v
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem exists_targetDefectVectors_of_fixedSpace_ne_bot
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (i : MX.C.PureState.GNSClass Limit)
    (hi : (⨅ n, ((rrep L rho)
      (tflag family i n)).range) ≠ ⊥) :
    ∃ eta_i eta_o : K,
      ‖eta_i‖ = 1 ∧ ‖eta_o‖ = 1 ∧
      (∀ n, (rrep L rho)
        (tflag family i n) eta_i = eta_i) ∧
      (∀ n, (rrep L rho) (rootFlag n) eta_o = eta_o) ∧
      (Unitary.linearIsometryEquiv
        (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) eta_i = eta_o ∧
      Representation.vectorFunctional (rrep L rho) eta_i =
        (MX.C.PureState.representative crps i).1 ∧
      Representation.vectorFunctional (rrep L rho) eta_o =
        rootState := by
  let sigma := rrep L rho
  let U : ℕ → Submodule ℂ K := fun n ↦
    (sigma (tflag family i n)).range
  let V : ℕ → Submodule ℂ K := fun n ↦ (sigma (rootFlag n)).range
  obtain ⟨S, T, P, Q, R, -, -, -, -, -, -, hPrange, -, hQrange, -, -, -, -,
      -, -, -, htransport⟩ :=
    exists_targetShellReconstruction family L hLunit hLsource rho i
  have hU_ne : (⨅ n, U n) ≠ ⊥ := by
    simpa [U, sigma] using hi
  obtain ⟨x, hxU, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
  let eta_i : K := NormedSpace.normalize x
  have heta_i_norm : ‖eta_i‖ = 1 := NormedSpace.norm_normalize hxne
  have heta_i_mem : eta_i ∈ ⨅ n, U n := by
    change NormedSpace.normalize x ∈ ⨅ n, U n
    rw [NormedSpace.normalize]
    exact (⨅ n, U n).smul_mem (‖x‖⁻¹ : ℝ) hxU
  let e : K ≃ₗᵢ[ℂ] K := Unitary.linearIsometryEquiv
    (rgu L hLunit rho i)
  let eta_o : K := e eta_i
  have heta_o_norm : ‖eta_o‖ = 1 := by
    rw [show ‖eta_o‖ = ‖eta_i‖ by exact e.norm_map eta_i]
    exact heta_i_norm
  have heta_o_mem : eta_o ∈ ⨅ n, V n := by
    exact (htransport eta_i).1 heta_i_mem
  have heta_i_fixed (n : ℕ) :
      sigma (tflag family i n) eta_i = eta_i := by
    have hn : eta_i ∈ U n := (Submodule.mem_iInf U).mp heta_i_mem n
    exact LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap
        (IsStarProjection.map_representation sigma
          (isStarProjection_transportedFlag family i n)).isIdempotentElem) |>.mp hn
  have heta_o_fixed (n : ℕ) : sigma (rootFlag n) eta_o = eta_o := by
    have hn : eta_o ∈ V n := (Submodule.mem_iInf V).mp heta_o_mem n
    exact LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap
        (IsStarProjection.map_representation sigma
          (isStarProjection_rootFlag n)).isIdempotentElem) |>.mp hn
  have heta_i_state : Representation.vectorFunctional sigma eta_i =
      (MX.C.PureState.representative crps i).1 := by
    apply ContinuousLinearMap.ext
    intro b
    have hcoeff := inner_map_eq_of_compression_tendsto sigma
      (Representation.continuousLinearMap sigma).continuous
      (tflag family i)
      (MX.C.PureState.representative crps i).1 b eta_i eta_i
      (fun n ↦ (isStarProjection_transportedFlag family i n).isSelfAdjoint.star_eq)
      heta_i_fixed heta_i_fixed
      (tendsto_representative_transported_compression family i b)
    have hself : inner ℂ eta_i eta_i = 1 := by
      rw [inner_self_eq_norm_sq_to_K, heta_i_norm]
      norm_num
    change inner ℂ eta_i (sigma b eta_i) =
      (MX.C.PureState.representative crps i).1 b
    calc
      inner ℂ eta_i (sigma b eta_i) =
          (MX.C.PureState.representative crps i).1 b *
            inner ℂ eta_i eta_i := hcoeff
      _ = (MX.C.PureState.representative crps i).1 b := by
        rw [hself, mul_one]
  have heta_o_state : Representation.vectorFunctional sigma eta_o = rootState := by
    apply ContinuousLinearMap.ext
    intro b
    have hcompression : Tendsto
        (fun n ↦ rootFlag n * b * rootFlag n - rootState b • rootFlag n)
        atTop (nhds 0) := by
      simpa using tendsto_transported_compressionError
        (StarAlgEquiv.refl ℂ Limit) rootState (fun _ ↦ rfl) b
    have hcoeff := inner_map_eq_of_compression_tendsto sigma
      (Representation.continuousLinearMap sigma).continuous rootFlag rootState
      b eta_o eta_o
      (fun n ↦ (isStarProjection_rootFlag n).isSelfAdjoint.star_eq)
      heta_o_fixed heta_o_fixed hcompression
    have hself : inner ℂ eta_o eta_o = 1 := by
      rw [inner_self_eq_norm_sq_to_K, heta_o_norm]
      norm_num
    change inner ℂ eta_o (sigma b eta_o) = rootState b
    calc
      inner ℂ eta_o (sigma b eta_o) =
          rootState b * inner ℂ eta_o eta_o := hcoeff
      _ = rootState b := by rw [hself, mul_one]
  exact ⟨eta_i, eta_o, heta_i_norm, heta_o_norm,
    heta_i_fixed, heta_o_fixed, rfl, heta_i_state, heta_o_state⟩
set_option maxHeartbeats 1200000 in
theorem exists_targetDefectVectors
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (hrho : rho.IsIrreducible) :
    ∃ (i : MX.C.PureState.GNSClass Limit) (eta_i eta_o : K),
      ‖eta_i‖ = 1 ∧ ‖eta_o‖ = 1 ∧
      (∀ n, (rrep L rho)
        (tflag family i n) eta_i = eta_i) ∧
      (∀ n, (rrep L rho) (rootFlag n) eta_o = eta_o) ∧
      (Unitary.linearIsometryEquiv
        (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) eta_i = eta_o ∧
      Representation.vectorFunctional (rrep L rho) eta_i =
        (MX.C.PureState.representative crps i).1 ∧
      Representation.vectorFunctional (rrep L rho) eta_o =
        rootState := by
  obtain ⟨i, hi⟩ := exists_nonzero_targetFixedSpace
    family L hLunit hLsource rho hrho
  obtain ⟨eta_i, eta_o, h⟩ :=
    exists_targetDefectVectors_of_fixedSpace_ne_bot
      family L hLunit hLsource rho i hi
  exact ⟨i, eta_i, eta_o, h⟩
set_option maxHeartbeats 1200000 in
theorem exists_targetDefectVectorFamily
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (hrho : rho.IsIrreducible) :
    ∃ (eta_o : K) (eta : MX.C.PureState.GNSClass Limit → K),
      ‖eta_o‖ = 1 ∧
      (∀ n, (rrep L rho) (rootFlag n) eta_o = eta_o) ∧
      Representation.vectorFunctional (rrep L rho) eta_o =
        rootState ∧
      ∀ i,
        ‖eta i‖ = 1 ∧
        (∀ n, (rrep L rho)
          (tflag family i n) (eta i) = eta i) ∧
        (Unitary.linearIsometryEquiv
          (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) (eta i) =
            eta_o ∧
        Representation.vectorFunctional (rrep L rho) (eta i) =
          (MX.C.PureState.representative crps i).1 := by
  obtain ⟨i₀, eta₀, eta_o, -, heta_o_norm, -, heta_o_fixed, -, -,
      heta_o_state⟩ :=
    exists_targetDefectVectors family L hLunit hLsource rho hrho
  let sigma := rrep L rho
  have heta_o_mem : eta_o ∈
      (⨅ n, (sigma (rootFlag n)).range) := by
    rw [Submodule.mem_iInf]
    intro n
    exact ⟨eta_o, heta_o_fixed n⟩
  let e (i : MX.C.PureState.GNSClass Limit) : K ≃ₗᵢ[ℂ] K :=
    Unitary.linearIsometryEquiv
      (rgu L hLunit rho i)
  let eta (i : MX.C.PureState.GNSClass Limit) : K := (e i).symm eta_o
  refine ⟨eta_o, eta, heta_o_norm, heta_o_fixed, heta_o_state, ?_⟩
  intro i
  have heta_norm : ‖eta i‖ = 1 := by
    rw [show ‖eta i‖ = ‖eta_o‖ by exact (e i).symm.norm_map eta_o]
    exact heta_o_norm
  obtain ⟨S, T, P, Q, R, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      htransport⟩ :=
    exists_targetShellReconstruction family L hLunit hLsource rho i
  have heta_mem : eta i ∈
      (⨅ n, (sigma (tflag family i n)).range) := by
    apply (htransport (eta i)).2
    simpa [e, eta] using heta_o_mem
  have heta_fixed (n : ℕ) :
      sigma (tflag family i n) (eta i) = eta i := by
    have hn : eta i ∈ (sigma (tflag family i n)).range :=
      (Submodule.mem_iInf _).mp heta_mem n
    exact LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap
        (IsStarProjection.map_representation sigma
          (isStarProjection_transportedFlag family i n)).isIdempotentElem) |>.mp hn
  have heta_state : Representation.vectorFunctional sigma (eta i) =
      (MX.C.PureState.representative crps i).1 := by
    apply vectorFunctional_eq_of_compression_tendsto sigma
      (tflag family i)
      (MX.C.PureState.representative crps i).1
      (fun n ↦ (isStarProjection_transportedFlag family i n).isSelfAdjoint.star_eq)
      (tendsto_representative_transported_compression family i)
      (eta i) heta_norm heta_fixed
  refine ⟨heta_norm, heta_fixed, ?_, heta_state⟩
  simp [e, eta]
end MX.C.CAR
end
end
section
noncomputable section
open scoped ComplexOrder InnerProduct
namespace MX.C.CAR
open MX.A
open MX.I
universe v
set_option maxHeartbeats 1200000 in
theorem exists_selectedCyclicUnitary
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (sigma : Representation Limit K)
    (i : MX.C.PureState.GNSClass Limit) (eta : K) (heta : ‖eta‖ = 1)
    (hstate : Representation.vectorFunctional sigma eta =
      (MX.C.PureState.representative crps i).1) :
    let M := Representation.cyclicSubspace sigma eta
    letI : CompleteSpace M :=
      (Representation.isClosed_cyclicSubspace sigma eta).completeSpace_coe
    let tau := Representation.restrictToReducing sigma M
      (Representation.reduces_cyclicSubspace sigma eta)
    ∃ U : MX.C.PureState.SelectedGNS crps i ≃ₗᵢ[ℂ] M,
      tau.IsIrreducible ∧
      U (MX.C.PureState.selectedVector crps i) =
        (⟨eta, Representation.self_mem_cyclicSubspace sigma eta⟩ : M) ∧
      ∀ a, (U : MX.C.PureState.SelectedGNS crps i →L[ℂ] M).comp
          (MX.C.PureState.selectedRepresentation crps i a) =
        (tau a).comp
          (U : MX.C.PureState.SelectedGNS crps i →L[ℂ] M) := by
  dsimp only
  letI : CompleteSpace (Representation.cyclicSubspace sigma eta) :=
    (Representation.isClosed_cyclicSubspace sigma eta).completeSpace_coe
  let z : Representation.cyclicSubspace sigma eta :=
    ⟨eta, Representation.self_mem_cyclicSubspace sigma eta⟩
  let tau := Representation.restrictToReducing sigma
    (Representation.cyclicSubspace sigma eta)
    (Representation.reduces_cyclicSubspace sigma eta)
  have hz : ‖z‖ = 1 := by simpa [z] using heta
  have hzstate : Representation.vectorFunctional tau z =
      (MX.C.PureState.representative crps i).1 := by
    rw [Representation.vectorFunctional_restrictToReducing]
    exact hstate
  have hcyclic : DenseRange (StarAlgHom.orbitMap tau z) := by
    exact Representation.denseRange_orbitMap_restrictCyclic sigma eta
  have hpure : IsPureState Limit (Representation.vectorFunctional tau z) := by
    rw [hzstate]
    exact (MX.C.PureState.representative crps i).2
  have hstar : StarAlgHom.IsIrreducible tau :=
    MX.C.isIrreducible_starAlgHom_of_isPureState tau z hz hcyclic hpure
  have hz_ne : z ≠ 0 := by
    intro hzero
    simpa [hzero] using hz
  letI : Nontrivial (Representation.cyclicSubspace sigma eta) :=
    nontrivial_of_ne z 0 hz_ne
  have hirr : tau.IsIrreducible :=
    (Representation.isIrreducible_iff_starAlgHom tau).2 hstar
  have hsourceCyclic : DenseRange (StarAlgHom.orbitMap
      (MX.C.PureState.selectedRepresentation crps i)
      (MX.C.PureState.selectedVector crps i)) :=
    MX.C.PureState.denseRange_representative_gns_orbit crps i
  have hcoeff (a : Limit) :
      inner ℂ (MX.C.PureState.selectedVector crps i)
          (MX.C.PureState.selectedRepresentation crps i a
            (MX.C.PureState.selectedVector crps i)) =
        inner ℂ z (tau a z) := by
    calc
      inner ℂ (MX.C.PureState.selectedVector crps i)
          (MX.C.PureState.selectedRepresentation crps i a
            (MX.C.PureState.selectedVector crps i)) =
          (MX.C.PureState.representative crps i).1 a := by
            have h := congrArg (fun f : Limit →L[ℂ] ℂ ↦ f a)
              (MX.C.PureState.selected_vectorFunctional crps i)
            exact h
      _ = Representation.vectorFunctional tau z a := by rw [hzstate]
      _ = inner ℂ z (tau a z) := rfl
  obtain ⟨U, hU, -⟩ := StarAlgHom.existsUnique_pointedCyclicTransport
    (MX.C.PureState.selectedRepresentation crps i) tau
    (MX.C.PureState.selectedVector crps i) z
    hsourceCyclic hcyclic hcoeff
  refine ⟨U, ?_⟩
  simpa [tau, z] using (show tau.IsIrreducible ∧
      U (MX.C.PureState.selectedVector crps i) = z ∧
      ∀ a, (U : MX.C.PureState.SelectedGNS crps i →L[ℂ]
          Representation.cyclicSubspace sigma eta).comp
            (MX.C.PureState.selectedRepresentation crps i a) =
        (tau a).comp
          (U : MX.C.PureState.SelectedGNS crps i →L[ℂ]
            Representation.cyclicSubspace sigma eta) from
    ⟨hirr, hU.2.1, hU.2.2⟩)
set_option maxHeartbeats 1200000 in
theorem isOrtho_cyclicSubspace_of_selectedStates
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (sigma : Representation Limit K)
    {i j : MX.C.PureState.GNSClass Limit} (hij : i ≠ j)
    (eta_i eta_j : K) (heta_i : ‖eta_i‖ = 1) (heta_j : ‖eta_j‖ = 1)
    (hstate_i : Representation.vectorFunctional sigma eta_i =
      (MX.C.PureState.representative crps i).1)
    (hstate_j : Representation.vectorFunctional sigma eta_j =
      (MX.C.PureState.representative crps j).1) :
    Representation.cyclicSubspace sigma eta_i ⟂
      Representation.cyclicSubspace sigma eta_j := by
  let Mi := Representation.cyclicSubspace sigma eta_i
  let Mj := Representation.cyclicSubspace sigma eta_j
  have hMiClosed : IsClosed (Mi : Set K) :=
    Representation.isClosed_cyclicSubspace sigma eta_i
  have hMjClosed : IsClosed (Mj : Set K) :=
    Representation.isClosed_cyclicSubspace sigma eta_j
  letI : CompleteSpace Mi := hMiClosed.completeSpace_coe
  letI : CompleteSpace Mj := hMjClosed.completeSpace_coe
  letI : Mi.HasOrthogonalProjection := by
    letI : IsClosed (Mi : Set K) := hMiClosed
    infer_instance
  let tau_i := Representation.restrictToReducing sigma Mi
    (Representation.reduces_cyclicSubspace sigma eta_i)
  let tau_j := Representation.restrictToReducing sigma Mj
    (Representation.reduces_cyclicSubspace sigma eta_j)
  obtain ⟨Ui, hirri, -, hUi⟩ :=
    exists_selectedCyclicUnitary sigma i eta_i heta_i hstate_i
  obtain ⟨Uj, hirrj, -, hUj⟩ :=
    exists_selectedCyclicUnitary sigma j eta_j heta_j hstate_j
  let zi : Mi := ⟨eta_i, Representation.self_mem_cyclicSubspace sigma eta_i⟩
  let zj : Mj := ⟨eta_j, Representation.self_mem_cyclicSubspace sigma eta_j⟩
  have hzi_ne : zi ≠ 0 := by
    intro hzero
    have h := congrArg norm hzero
    simpa [zi, heta_i] using h
  have hzj_ne : zj ≠ 0 := by
    intro hzero
    have h := congrArg norm hzero
    simpa [zj, heta_j] using h
  letI : Nontrivial Mi := nontrivial_of_ne zi 0 hzi_ne
  letI : Nontrivial Mj := nontrivial_of_ne zj 0 hzj_ne
  let V : Mj →L[ℂ] Mi := Mi.orthogonalProjectionOnto.comp Mj.subtypeL
  have hV : StarAlgHom.Intertwines tau_j tau_i V := by
    intro a
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    have hcomm := Representation.starProjection_commutes_of_reduces sigma Mi
      (Representation.reduces_cyclicSubspace sigma eta_i) a
    have hx := congrArg (fun T : K →L[ℂ] K ↦ T (x : K)) hcomm
    change Mi.starProjection (sigma a (x : K)) =
      sigma a (Mi.starProjection (x : K))
    exact hx
  have hno (E : Mj ≃ₗᵢ[ℂ] Mi) :
      ¬ StarAlgHom.Intertwines tau_j tau_i (E : Mj →L[ℂ] Mi) := by
    intro hE
    have hUjEq : Representation.UnitaryEquivalent
        (MX.C.PureState.selectedRepresentation crps j) tau_j := by
      refine ⟨Uj, fun a x ↦ ?_⟩
      have h := congrArg
        (fun T : MX.C.PureState.SelectedGNS crps j →L[ℂ] Mj ↦ T x)
        (hUj a)
      simpa [ContinuousLinearMap.comp_apply] using h
    have hEEq : Representation.UnitaryEquivalent tau_j tau_i := by
      refine ⟨E, fun a x ↦ ?_⟩
      have h := congrArg (fun T : Mj →L[ℂ] Mi ↦ T x) (hE a)
      simpa [ContinuousLinearMap.comp_apply] using h
    have hUiEq : Representation.UnitaryEquivalent
        (MX.C.PureState.selectedRepresentation crps i) tau_i := by
      refine ⟨Ui, fun a x ↦ ?_⟩
      have h := congrArg
        (fun T : MX.C.PureState.SelectedGNS crps i →L[ℂ] Mi ↦ T x)
        (hUi a)
      simpa [ContinuousLinearMap.comp_apply] using h
    have hselected : Representation.UnitaryEquivalent
        (MX.C.PureState.selectedRepresentation crps j)
        (MX.C.PureState.selectedRepresentation crps i) :=
      Representation.unitaryEquivalent_trans hUjEq
        (Representation.unitaryEquivalent_trans hEEq
          (Representation.unitaryEquivalent_symm hUiEq))
    obtain ⟨W, hW⟩ := hselected
    apply MX.C.PureState.no_unitaryIntertwiner_selectedRepresentation
      crps hij.symm W
    intro a
    apply ContinuousLinearMap.ext
    intro x
    simpa [ContinuousLinearMap.comp_apply] using hW a x
  have hVzero : V = 0 :=
    StarAlgHom.Intertwines.eq_zero_of_no_unitary
      (Representation.isIrreducible_starAlgHom tau_j hirrj)
      (Representation.isIrreducible_starAlgHom tau_i hirri)
      hno hV
  apply Submodule.orthogonalProjectionOnto_comp_subtypeL_eq_zero_iff.mp
  simpa [V] using hVzero
set_option maxHeartbeats 1200000 in
theorem initialFixedProjection_maps_ownCyclic
    (family : RSF)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (sigma : Representation Limit K)
    (i : MX.C.PureState.GNSClass Limit) (eta : K)
    (hfixed : ∀ n, sigma (tflag family i n) eta = eta)
    {x : K} (hx : x ∈ Representation.cyclicSubspace sigma eta) :
    commonFixedProjection (fun n ↦ sigma (tflag family i n)) x ∈
      ℂ ∙ eta := by
  let q := tflag family i
  let phi : Limit →L[ℂ] ℂ :=
    (MX.C.PureState.representative crps i).1
  let P : K →L[ℂ] K := commonFixedProjection (fun n ↦ sigma (q n))
  have hPeta : P eta = eta := by
    exact (commonFixedProjection_eq_self_iff (fun n ↦ sigma (q n)) eta).2
      ((mem_commonFixedSubspace_iff (fun n ↦ sigma (q n)) eta).2 hfixed)
  have hoperator (b : Limit) : P * sigma b * P = (phi b) • P := by
    exact commonFixedProjection_comp_map_comp_eq sigma
      (Representation.continuousLinearMap sigma).continuous q phi b
      (fun n ↦ (isStarProjection_transportedFlag family i n).isSelfAdjoint.star_eq)
      (tendsto_representative_transported_compression family i b)
  have horbit (b : Limit) : P (sigma b eta) = phi b • eta := by
    have h := congrArg (fun T : K →L[ℂ] K ↦ T eta) (hoperator b)
    simpa [hPeta] using h
  let M := Representation.cyclicSubspace sigma eta
  letI : CompleteSpace M :=
    (Representation.isClosed_cyclicSubspace sigma eta).completeSpace_coe
  let tau := Representation.restrictToReducing sigma M
    (Representation.reduces_cyclicSubspace sigma eta)
  let z : M := ⟨eta, Representation.self_mem_cyclicSubspace sigma eta⟩
  have hdense : DenseRange (StarAlgHom.orbitMap tau z) :=
    Representation.denseRange_orbitMap_restrictCyclic sigma eta
  have hspanClosed : IsClosed ((ℂ ∙ eta : Submodule ℂ K) : Set K) :=
    Submodule.closed_of_finiteDimensional _
  have hclosed : IsClosed {y : M | P (y : K) ∈ (ℂ ∙ eta : Submodule ℂ K)} :=
    hspanClosed.preimage (P.comp M.subtypeL).continuous
  have hall : ∀ y : M, P (y : K) ∈ (ℂ ∙ eta : Submodule ℂ K) := by
    intro y
    exact hdense.induction_on y hclosed fun b ↦ by
      change P (sigma b eta) ∈ (ℂ ∙ eta : Submodule ℂ K)
      rw [horbit b]
      exact (ℂ ∙ eta).smul_mem (phi b) (Submodule.mem_span_singleton_self eta)
  exact hall ⟨x, hx⟩
set_option maxHeartbeats 1200000 in
theorem initialFixedProjection_eq_zero_on_otherCyclic
    (family : RSF)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (sigma : Representation Limit K)
    {i j : MX.C.PureState.GNSClass Limit} (hij : i ≠ j)
    (eta_j : K) (heta_j : ‖eta_j‖ = 1)
    (hstate_j : Representation.vectorFunctional sigma eta_j =
      (MX.C.PureState.representative crps j).1)
    {x : K} (hx : x ∈ Representation.cyclicSubspace sigma eta_j) :
    commonFixedProjection (fun n ↦ sigma (tflag family i n)) x = 0 := by
  let q := tflag family i
  let phi : Limit →L[ℂ] ℂ :=
    (MX.C.PureState.representative crps i).1
  let F := commonFixedSubspace (fun n ↦ sigma (q n))
  let P : K →L[ℂ] K := commonFixedProjection (fun n ↦ sigma (q n))
  let y : K := P x
  by_contra hyzero
  have hy_ne : y ≠ 0 := hyzero
  let z : K := NormedSpace.normalize y
  have hz_norm : ‖z‖ = 1 := NormedSpace.norm_normalize hy_ne
  have hy_fixed (n : ℕ) : sigma (q n) y = y := by
    exact commonFixedProjection_apply_fixed (fun n ↦ sigma (q n)) n x
  have hz_fixed (n : ℕ) : sigma (q n) z = z := by
    change sigma (q n) (((‖y‖⁻¹ : ℝ) : ℂ) • y) =
      ((‖y‖⁻¹ : ℝ) : ℂ) • y
    rw [map_smul, hy_fixed]
  have hz_state : Representation.vectorFunctional sigma z = phi := by
    apply vectorFunctional_eq_of_compression_tendsto sigma q phi
      (fun n ↦ (isStarProjection_transportedFlag family i n).isSelfAdjoint.star_eq)
      (tendsto_representative_transported_compression family i)
      z hz_norm hz_fixed
  have horth := isOrtho_cyclicSubspace_of_selectedStates sigma hij z eta_j
    hz_norm heta_j hz_state hstate_j
  have hzx : inner ℂ z x = 0 := horth.inner_eq
    (Representation.self_mem_cyclicSubspace sigma z) hx
  have hy_eq : y = (‖y‖ : ℂ) • z := by
    simpa [z, Complex.real_smul] using (NormedSpace.norm_smul_normalize y).symm
  have hyx : inner ℂ y x = 0 := by
    rw [hy_eq, inner_smul_left, hzx, mul_zero]
  have hnormsq := Submodule.re_inner_starProjection_eq_normSq F x
  change (inner ℂ (P x) x).re = ‖P x‖ ^ 2 at hnormsq
  have hnorm_zero : ‖y‖ ^ 2 = 0 := by
    calc
      ‖y‖ ^ 2 = (inner ℂ y x).re := hnormsq.symm
      _ = 0 := by rw [hyx]; rfl
  exact hy_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))
set_option maxHeartbeats 1200000 in
theorem exists_selectedAtomicCyclicIsometry
    (family : RSF)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (sigma : Representation Limit K)
    (eta : MX.C.PureState.GNSClass Limit → K)
    (heta : ∀ i, ‖eta i‖ = 1)
    (hstate : ∀ i, Representation.vectorFunctional sigma (eta i) =
      (MX.C.PureState.representative crps i).1) :
    ∃ W : MX.C.PureState.SAH crps →ₗᵢ[ℂ] K,
      (∀ i x, W (MX.C.PureState.selectedEmbedding crps i x) ∈
        Representation.cyclicSubspace sigma (eta i)) ∧
      (∀ i, W (MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i)) = eta i) ∧
      (∀ i x, commonFixedProjection
        (fun n ↦ sigma (tflag family i n)) (W x) ∈
          ℂ ∙ eta i) ∧
      ∀ a,
        W.toContinuousLinearMap.comp
            (sar a) =
          (sigma a).comp
            W.toContinuousLinearMap := by
  classical
  let M (i : MX.C.PureState.GNSClass Limit) :=
    Representation.cyclicSubspace sigma (eta i)
  letI instComplete (i : MX.C.PureState.GNSClass Limit) : CompleteSpace (M i) :=
    (Representation.isClosed_cyclicSubspace sigma (eta i)).completeSpace_coe
  have hex (i : MX.C.PureState.GNSClass Limit) :
      ∃ U : MX.C.PureState.SelectedGNS crps i ≃ₗᵢ[ℂ] M i,
        let tau := Representation.restrictToReducing sigma (M i)
          (Representation.reduces_cyclicSubspace sigma (eta i))
        tau.IsIrreducible ∧
        U (MX.C.PureState.selectedVector crps i) =
          (⟨eta i, Representation.self_mem_cyclicSubspace sigma (eta i)⟩ : M i) ∧
        ∀ a, (U : MX.C.PureState.SelectedGNS crps i →L[ℂ] M i).comp
            (MX.C.PureState.selectedRepresentation crps i a) =
          (tau a).comp
            (U : MX.C.PureState.SelectedGNS crps i →L[ℂ] M i) := by
    simpa [M] using
      exists_selectedCyclicUnitary sigma i (eta i) (heta i) (hstate i)
  choose U hU using hex
  let V (i : MX.C.PureState.GNSClass Limit) :
      MX.C.PureState.SelectedGNS crps i →ₗᵢ[ℂ] K :=
    (M i).subtypeₗᵢ.comp (U i).toLinearIsometry
  have hVortho : OrthogonalFamily ℂ
      (MX.C.PureState.SelectedGNS crps) V := by
    intro i j hij x y
    have horth := isOrtho_cyclicSubspace_of_selectedStates sigma hij
      (eta i) (eta j) (heta i) (heta j) (hstate i) (hstate j)
    exact horth.inner_eq (by
      change (U i x : K) ∈ Representation.cyclicSubspace sigma (eta i)
      exact (U i x).property) (by
      change (U j y : K) ∈ Representation.cyclicSubspace sigma (eta j)
      exact (U j y).property)
  let W : MX.C.PureState.SAH crps →ₗᵢ[ℂ] K :=
    hVortho.linearIsometry
  have hWpoint (i : MX.C.PureState.GNSClass Limit) :
      W (MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i)) = eta i := by
    have hsingle := OrthogonalFamily.linearIsometry_apply_single hVortho
      (MX.C.PureState.selectedVector crps i)
    calc
      W (MX.C.PureState.selectedEmbedding crps i
          (MX.C.PureState.selectedVector crps i)) =
          V i (MX.C.PureState.selectedVector crps i) := by
            simpa [W, MX.C.PureState.selectedEmbedding,
              MX.I.coordinateEmbedding_apply] using hsingle
      _ = eta i := by
        have h := congrArg Subtype.val ((hU i).2.1)
        simpa [V] using h
  have hVintertwines (i : MX.C.PureState.GNSClass Limit) (a : Limit)
      (x : MX.C.PureState.SelectedGNS crps i) :
      V i (MX.C.PureState.selectedRepresentation crps i a x) =
        sigma a (V i x) := by
    have h := congrArg
      (fun T : MX.C.PureState.SelectedGNS crps i →L[ℂ] M i ↦ T x)
      ((hU i).2.2 a)
    have h' := congrArg Subtype.val h
    simpa [V, ContinuousLinearMap.comp_apply,
      Representation.restrictToReducing_apply_coe] using h'
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro i x
    have hsingle := OrthogonalFamily.linearIsometry_apply_single hVortho x
    have heq : W (MX.C.PureState.selectedEmbedding crps i x) =
        V i x := by
      simpa [W, MX.C.PureState.selectedEmbedding,
        MX.I.coordinateEmbedding_apply] using hsingle
    rw [heq]
    change (U i x : K) ∈ Representation.cyclicSubspace sigma (eta i)
    exact (U i x).property
  · intro i
    exact hWpoint i
  · intro i x
    let P : K →L[ℂ] K := commonFixedProjection
      (fun n ↦ sigma (tflag family i n))
    have hsum : Summable (fun j ↦ V j (x j)) := hVortho.summable_of_lp x
    have hother (j : MX.C.PureState.GNSClass Limit) (hji : j ≠ i) :
        P (V j (x j)) = 0 := by
      apply initialFixedProjection_eq_zero_on_otherCyclic family sigma hji.symm
        (eta j) (heta j) (hstate j)
      change (U j (x j) : K) ∈ Representation.cyclicSubspace sigma (eta j)
      exact (U j (x j)).property
    have hcollapse : (∑' j, P (V j (x j))) = P (V i (x i)) := by
      exact tsum_eq_single i hother
    have hfixed_i (n : ℕ) :
        sigma (tflag family i n) (eta i) = eta i := by
      apply projection_apply_eq_self_of_vectorFunctional_eq_one sigma
        (tflag family i n) (isStarProjection_transportedFlag family i n)
        (eta i) (heta i)
      rw [hstate i]
      calc
        (MX.C.PureState.representative crps i).1
            (tflag family i n) = rootState (rootFlag n) :=
          (rsd family i).state_eq (rootFlag n)
        _ = 1 := rootState_rootFlag n
    have hown : P (V i (x i)) ∈ (ℂ ∙ eta i : Submodule ℂ K) := by
      apply initialFixedProjection_maps_ownCyclic family sigma i (eta i)
        hfixed_i
      change (U i (x i) : K) ∈ Representation.cyclicSubspace sigma (eta i)
      exact (U i (x i)).property
    have hPW : P (W x) = P (V i (x i)) := by
      calc
        P (W x) = P (∑' j, V j (x j)) := by
          rw [OrthogonalFamily.linearIsometry_apply hVortho]
        _ = ∑' j, P (V j (x j)) := P.map_tsum hsum
        _ = P (V i (x i)) := hcollapse
    rw [hPW]
    exact hown
  · intro a
    apply ContinuousLinearMap.ext
    intro x
    change W (sar a x) = sigma a (W x)
    calc
      W (sar a x) =
          ∑' i, V i ((sar a x) i) := by
            exact OrthogonalFamily.linearIsometry_apply hVortho _
      _ = ∑' i, V i
          (MX.C.PureState.selectedRepresentation crps i a (x i)) := by
            apply tsum_congr
            intro i
            rw [sar]
            rfl
      _ = ∑' i, sigma a (V i (x i)) := by
            apply tsum_congr
            intro i
            exact hVintertwines i a (x i)
      _ = sigma a (∑' i, V i (x i)) := by
            exact ((sigma a).map_tsum (hVortho.summable_of_lp x)).symm
      _ = sigma a (W x) := by
            rw [OrthogonalFamily.linearIsometry_apply hVortho]
end MX.C.CAR
end
end
section
noncomputable section
open Filter Topology
open scoped ComplexOrder ENNReal lp InnerProduct
namespace MX.C.CAR
open MX.A
open MX.I
universe v
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1600000 in
theorem exists_surjective_selectedAtomicCyclicIsometry
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    (hLroot : L crps.classOf = 1)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (hrho : rho.IsIrreducible) :
    ∃ (eta_o : K) (eta : MX.C.PureState.GNSClass Limit → K)
      (W : MX.C.PureState.SAH crps →ₗᵢ[ℂ] K),
      Function.Surjective W ∧
      ‖eta_o‖ = 1 ∧
      (∀ i, ‖eta i‖ = 1) ∧
      (∀ i, W (MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i)) = eta i) ∧
      (∀ i, (Unitary.linearIsometryEquiv
        (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K)
          (eta i) = eta_o) ∧
      ∀ a,
        W.toContinuousLinearMap.comp (sar a) =
          ((rrep L rho) a).comp
            W.toContinuousLinearMap := by
  classical
  let sigma := rrep L rho
  obtain ⟨eta_o, eta, heta_o_norm, heta_o_fixed, heta_o_state, heta⟩ :=
    exists_targetDefectVectorFamily family L hLunit hLsource rho hrho
  have heta_norm : ∀ i, ‖eta i‖ = 1 := fun i ↦ (heta i).1
  have heta_state : ∀ i, Representation.vectorFunctional sigma (eta i) =
      (MX.C.PureState.representative crps i).1 :=
    fun i ↦ (heta i).2.2.2
  have heta_gen : ∀ i, (Unitary.linearIsometryEquiv
      (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K)
        (eta i) = eta_o := fun i ↦ (heta i).2.2.1
  obtain ⟨W, hWcyclic, hWpoint, hWfixedSpan, hWsource⟩ :=
    exists_selectedAtomicCyclicIsometry family sigma eta heta_norm heta_state
  let M : Submodule ℂ K := LinearMap.range W.toLinearMap
  have hMclosed : IsClosed (M : Set K) := by
    change IsClosed (Set.range W)
    exact W.isometry.isClosedEmbedding.isClosed_range
  have hsourceReduces (a : Limit) : M.Reduces (sigma a) := by
    constructor
    · rintro _ ⟨x, rfl⟩
      refine ⟨sar a x, ?_⟩
      have h := congrArg
        (fun T : MX.C.PureState.SAH crps →L[ℂ] K ↦
          T x) (hWsource a)
      simpa [ContinuousLinearMap.comp_apply] using h
    · rintro _ ⟨x, rfl⟩
      refine ⟨sar (star a) x, ?_⟩
      have h := congrArg
        (fun T : MX.C.PureState.SAH crps →L[ℂ] K ↦
          T x) (hWsource (star a))
      simpa [ContinuousLinearMap.comp_apply, map_star,
        ContinuousLinearMap.star_eq_adjoint] using h
  have htargetRoot : MX.C.AtomicConstruction.generator sar L
        crps.classOf =
      MX.C.AtomicConstruction.sourceHom sar L 1 := by
    apply Subtype.ext
    simpa using hLroot
  have hrootGenerator :
      ((Unitary.linearIsometryEquiv
        (rgu L hLunit rho
          crps.classOf) : K ≃ₗᵢ[ℂ] K) : K →L[ℂ] K) = 1 := by
    change rho (MX.C.AtomicConstruction.generator sar L
      crps.classOf) = 1
    rw [htargetRoot, map_one]
    exact map_one rho
  have heta_root : eta crps.classOf = eta_o := by
    have h := heta_gen crps.classOf
    change (((Unitary.linearIsometryEquiv
      (rgu L hLunit rho
        crps.classOf) : K ≃ₗᵢ[ℂ] K) : K →L[ℂ] K)
          (eta crps.classOf)) = eta_o at h
    rw [hrootGenerator] at h
    simpa using h
  have hline_mem (i : MX.C.PureState.GNSClass Limit) {y : K}
      (hy : y ∈ (ℂ ∙ eta i : Submodule ℂ K)) : y ∈ M := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c • MX.C.PureState.selectedEmbedding crps i
      (MX.C.PureState.selectedVector crps i), ?_⟩
    change W (c • MX.C.PureState.selectedEmbedding crps i
      (MX.C.PureState.selectedVector crps i)) = y
    rw [map_smul, hWpoint]
    exact hc
  have hgeneratorReduces (i : MX.C.PureState.GNSClass Limit) :
      M.Reduces (rho (MX.C.AtomicConstruction.generator sar L i)) := by
    obtain ⟨S, T, P, Q, R, hS, hT, -, -, hAdj, hPproj, hPrange,
        hQproj, hQrange, -, -, hgeneratorEq, hR, hRinitial, hRfinal,
        hRsupport, -⟩ :=
      exists_targetShellReconstruction family L hLunit hLsource rho i
    have hSreduces : M.Reduces S := by
      apply Submodule.Reduces.of_stronglyConverges_partialSum hMclosed
        (W := fun n ↦ sigma ((rsd family i).link n))
        (T := T)
      · intro n
        exact hsourceReduces ((rsd family i).link n)
      · exact hS
      · exact hT
      · exact hAdj
    have hPeq : P = commonFixedProjection
        (fun n ↦ sigma (tflag family i n)) := by
      exact starProjection_eq_commonFixedProjection_of_range_iInf sigma
        (tflag family i) (isStarProjection_transportedFlag family i)
        P hPproj hPrange
    have hQeq : Q = commonFixedProjection
        (fun n ↦ sigma (rootFlag n)) := by
      exact starProjection_eq_commonFixedProjection_of_range_iInf sigma
        rootFlag isStarProjection_rootFlag Q hQproj hQrange
    have hPinv : M.IsInvariantUnder P := by
      rintro _ ⟨x, rfl⟩
      rw [hPeq]
      exact hline_mem i (hWfixedSpan i x)
    have hQinv : M.IsInvariantUnder Q := by
      rintro _ ⟨x, rfl⟩
      rw [hQeq]
      have hspan : commonFixedProjection (fun n ↦ sigma (rootFlag n)) (W x) ∈
          (ℂ ∙ eta crps.classOf : Submodule ℂ K) := by
        simpa using hWfixedSpan crps.classOf x
      rw [heta_root] at hspan
      exact hline_mem crps.classOf (by simpa [heta_root] using hspan)
    have hPfix (n : ℕ) : sigma (tflag family i n) (eta i) = eta i :=
      (heta i).2.1 n
    have hPeta : P (eta i) = eta i := by
      rw [hPeq]
      exact (commonFixedProjection_eq_self_iff _ _).2
        ((mem_commonFixedSubspace_iff _ _).2 hPfix)
    have hQeta : Q eta_o = eta_o := by
      rw [hQeq]
      exact (commonFixedProjection_eq_self_iff _ _).2
        ((mem_commonFixedSubspace_iff _ _).2 heta_o_fixed)
    have hReta : R (eta i) = eta_o := by
      rw [hR]
      change (Unitary.linearIsometryEquiv
        (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K)
          (P (eta i)) = eta_o
      rw [hPeta]
      exact heta_gen i
    have hRadjeta : (R†) eta_o = eta i := by
      have h := congrArg (fun A : K →L[ℂ] K ↦ A (eta i)) hRinitial
      change (R†) (R (eta i)) = P (eta i) at h
      simpa [hReta, hPeta] using h
    have hRinv : M.IsInvariantUnder R := by
      rintro _ ⟨x, rfl⟩
      change R (W x) ∈ M
      rw [hR, ContinuousLinearMap.comp_apply, hPeq]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hWfixedSpan i x)
      have hgen_i :
          (((Unitary.linearIsometryEquiv
            (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) :
              K →L[ℂ] K) (eta i)) = eta_o := heta_gen i
      rw [← hc, map_smul, hgen_i]
      have hrootMem : eta_o ∈ M := by
        rw [← heta_root]
        exact hline_mem crps.classOf
          (Submodule.mem_span_singleton_self _)
      exact M.smul_mem c hrootMem
    have hRadjSupport : R† = (P.comp (R†)).comp Q := by
      have h := congrArg (fun A : K →L[ℂ] K ↦ A†) hRsupport
      have hPadj : P† = P := by
        simpa [ContinuousLinearMap.star_eq_adjoint] using
          hPproj.isSelfAdjoint.star_eq
      have hQadj : Q† = Q := by
        simpa [ContinuousLinearMap.star_eq_adjoint] using
          hQproj.isSelfAdjoint.star_eq
      have h' : R† = P.comp ((R†).comp Q) := by
        simpa [ContinuousLinearMap.adjoint_comp, hPadj, hQadj] using h
      exact h'.trans (ContinuousLinearMap.comp_assoc P (R†) Q).symm
    have hRadjinv : M.IsInvariantUnder (R†) := by
      rintro _ ⟨x, rfl⟩
      change (R†) (W x) ∈ M
      rw [hRadjSupport, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hQeq]
      have hspan : commonFixedProjection (fun n ↦ sigma (rootFlag n)) (W x) ∈
          (ℂ ∙ eta crps.classOf : Submodule ℂ K) := by
        simpa using hWfixedSpan crps.classOf x
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
      rw [heta_root] at hc
      rw [← hc, map_smul, hRadjeta, map_smul, hPeta]
      exact hline_mem i (Submodule.smul_mem _ c
        (Submodule.mem_span_singleton_self (eta i)))
    have hRreduces : M.Reduces R := ⟨hRinv, hRadjinv⟩
    have hsumReduces : M.Reduces (S + R) := by
      constructor
      · intro x hx
        exact M.add_mem (hSreduces.1 hx) (hRreduces.1 hx)
      · intro x hx
        have hadd := M.add_mem (hSreduces.2 hx) (hRreduces.2 hx)
        simpa only [map_add ContinuousLinearMap.adjoint, add_apply] using hadd
    change M.Reduces
      (((rgu L hLunit rho i : unitary (K →L[ℂ] K)) :
        K →L[ℂ] K))
    rw [show (((rgu L hLunit rho i :
      unitary (K →L[ℂ] K)) : K →L[ℂ] K)) = S + R by
        simpa using hgeneratorEq]
    exact hsumReduces
  have hall : ∀ x : AtomicTarget L, M.Reduces (rho x) :=
    MX.C.AtomicConstruction.reduces_concreteTarget_of_generators
      sar L rho M hMclosed
      (fun a ↦ hsourceReduces a) hgeneratorReduces
  have hMrepresentation : rho.Reduces M := by
    refine ⟨hMclosed, ?_⟩
    intro a x hx
    exact ⟨(hall a).1 hx, (hall a).2 hx⟩
  have hMne : M ≠ ⊥ := by
    intro hbot
    have hmem : eta_o ∈ M := by
      rw [← heta_root]
      exact hline_mem crps.classOf
        (Submodule.mem_span_singleton_self _)
    rw [hbot, Submodule.mem_bot] at hmem
    have hnorm := congrArg norm hmem
    simpa [heta_o_norm] using hnorm
  have hMtop : M = ⊤ := (hrho.2 M hMrepresentation).resolve_left hMne
  have hWsurj : Function.Surjective W := by
    intro y
    have hy : y ∈ M := by rw [hMtop]; exact Submodule.mem_top
    exact hy
  exact ⟨eta_o, eta, W, hWsurj, heta_o_norm, heta_norm, hWpoint,
    heta_gen, hWsource⟩
set_option maxHeartbeats 1600000 in
theorem selectedAtomicRepresentation_unitaryEquivalent_restricted
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    (hLroot : L crps.classOf = 1)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (hrho : rho.IsIrreducible) :
    sar.UnitaryEquivalent
      (rrep L rho) := by
  obtain ⟨eta_o, eta, W, hWsurj, -, -, -, -, hW⟩ :=
    exists_surjective_selectedAtomicCyclicIsometry
      family L hLunit hLsource hLroot rho hrho
  let E : MX.C.PureState.SAH crps ≃ₗᵢ[ℂ] K :=
    LinearIsometryEquiv.ofSurjective W hWsurj
  refine ⟨E, ?_⟩
  intro a x
  have h := congrArg
    (fun T : MX.C.PureState.SAH crps →L[ℂ] K ↦
      T x) (hW a)
  simpa [E, ContinuousLinearMap.comp_apply] using h
end MX.C.CAR
end
end
section
noncomputable section
open Filter Topology
open scoped ComplexOrder ENNReal lp InnerProduct
namespace MX.C.CAR
open MX.A
open MX.I
universe v
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
private theorem intertwines_target_generator_of_selected_vectors
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLmap : ∀ i, L i
      (MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i)) =
      MX.C.PureState.selectedEmbedding crps
        crps.classOf
        (MX.C.PureState.selectedVector crps
          crps.classOf))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (E : MX.C.PureState.SAH crps ≃ₗᵢ[ℂ] K)
    (eta_o : K) (eta : MX.C.PureState.GNSClass Limit → K)
    (hEsource : ∀ a : Limit,
      (E : MX.C.PureState.SAH crps →L[ℂ] K).comp
        (sar a) =
      ((rrep L rho) a).comp
        (E : MX.C.PureState.SAH crps →L[ℂ] K))
    (hEpoint : ∀ i,
      E (MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i)) = eta i)
    (heta_root : eta crps.classOf = eta_o)
    (heta_gen : ∀ i, (Unitary.linearIsometryEquiv
      (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) (eta i) = eta_o)
    (i : MX.C.PureState.GNSClass Limit)
    (x : MX.C.PureState.SAH crps) :
    E (L i x) = rho (MX.C.AtomicConstruction.generator
      sar L i) (E x) := by
  classical
  let sigma := rrep L rho
  let rho₀ := MX.C.AtomicConstruction.ambientInclusion sar L
  let w := (rsd family i).link
  have hrec₀ := exists_targetShellReconstruction (K := MX.C.PureState.SAH crps)
    family L hLunit hLsource rho₀ i
  let S₀ := hrec₀.choose
  let T₀ := hrec₀.choose_spec.choose
  let P₀ := hrec₀.choose_spec.choose_spec.choose
  let Q₀ := hrec₀.choose_spec.choose_spec.choose_spec.choose
  let R₀ := hrec₀.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hprops₀ := hrec₀.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hS₀ := hprops₀.1
  have hT₀ := hprops₀.2.1
  have hAdj₀ := hprops₀.2.2.2.2.1
  have hP₀proj := hprops₀.2.2.2.2.2.1
  have hP₀range := hprops₀.2.2.2.2.2.2.1
  have hQ₀proj := hprops₀.2.2.2.2.2.2.2.1
  have hQ₀range := hprops₀.2.2.2.2.2.2.2.2.1
  have hgenerator₀ := hprops₀.2.2.2.2.2.2.2.2.2.2.2.1
  have hR₀ := hprops₀.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrec := exists_targetShellReconstruction (K := K)
    family L hLunit hLsource rho i
  let S := hrec.choose
  let T := hrec.choose_spec.choose
  let P := hrec.choose_spec.choose_spec.choose
  let Q := hrec.choose_spec.choose_spec.choose_spec.choose
  let R := hrec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hprops := hrec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hS := hprops.1
  have hT := hprops.2.1
  have hAdj := hprops.2.2.2.2.1
  have hPproj := hprops.2.2.2.2.2.1
  have hPrange := hprops.2.2.2.2.2.2.1
  have hQproj := hprops.2.2.2.2.2.2.2.1
  have hQrange := hprops.2.2.2.2.2.2.2.2.1
  have hgenerator := hprops.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := hprops.2.2.2.2.2.2.2.2.2.2.2.2.1
  change ContinuousLinearMap.StronglyConverges
    (ContinuousLinearMap.partialSum (fun n ↦ sigma (w n))) atTop S at hS
  change ((Unitary.linearIsometryEquiv
    (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) : K →L[ℂ] K) = S + R at hgenerator
  change R = (((Unitary.linearIsometryEquiv
    (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) : K →L[ℂ] K).comp P) at hR
  have hrepresented₀ :
      (((Unitary.linearIsometryEquiv
        (rgu L hLunit rho₀ i) :
          MX.C.PureState.SAH crps ≃ₗᵢ[ℂ]
            MX.C.PureState.SAH crps) :
        MX.C.PureState.SAH crps →L[ℂ]
          MX.C.PureState.SAH crps)) = L i := by
    rfl
  have hgenerator₀ : L i = S₀ + R₀ := hrepresented₀.symm.trans hgenerator₀
  have hR₀ : R₀ = (L i).comp P₀ :=
    hR₀.trans (congrArg (fun C :
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps =>
      C.comp P₀) hrepresented₀)
  have hS₀' : ContinuousLinearMap.StronglyConverges
      (ContinuousLinearMap.partialSum
        (fun n ↦ sar (w n))) atTop S₀ := by
    change ContinuousLinearMap.StronglyConverges
      (ContinuousLinearMap.partialSum
        (fun n ↦ sar
          ((rsd family i).link n))) atTop S₀ at hS₀
    simpa [w] using hS₀
  have hS' : ContinuousLinearMap.StronglyConverges
      (ContinuousLinearMap.partialSum (fun n ↦ sigma (w n))) atTop S := by
    exact hS
  have hpartial (N : ℕ) :
      (E : MX.C.PureState.SAH crps →L[ℂ] K).comp
          (ContinuousLinearMap.partialSum
            (fun n ↦ sar (w n)) N) =
        (ContinuousLinearMap.partialSum (fun n ↦ sigma (w n)) N).comp
          (E : MX.C.PureState.SAH crps →L[ℂ] K) := by
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.partialSum_apply,
      ContinuousLinearMap.partialSum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have h := congrArg
      (fun A : MX.C.PureState.SAH crps →L[ℂ] K ↦
        A y) (hEsource (w n))
    simpa [ContinuousLinearMap.comp_apply] using h
  have hSintertwines :
      (E : MX.C.PureState.SAH crps →L[ℂ] K).comp S₀ =
      S.comp (E : MX.C.PureState.SAH crps →L[ℂ] K) :=
    ContinuousLinearMap.intertwines_strongLimits
      (E : MX.C.PureState.SAH crps →L[ℂ] K)
      (E : MX.C.PureState.SAH crps →L[ℂ] K)
      hS₀' hS' hpartial
  have hP₀range' : P₀.range =
      ⨅ n, (sar (tflag family i n)).range := by
    change P₀.range =
      ⨅ n, (sar (tflag family i n)).range at hP₀range
    exact hP₀range
  have hP₀eq : P₀ = commonFixedProjection
      (fun n ↦ sar (tflag family i n)) := by
    exact starProjection_eq_commonFixedProjection_of_range_iInf
      sar (tflag family i)
      (isStarProjection_transportedFlag family i) P₀ hP₀proj hP₀range'
  have hPeq : P = commonFixedProjection
      (fun n ↦ sigma (tflag family i n)) := by
    exact starProjection_eq_commonFixedProjection_of_range_iInf sigma
      (tflag family i) (isStarProjection_transportedFlag family i)
      P hPproj hPrange
  let F₀ : Submodule ℂ
      (MX.C.PureState.SAH crps) :=
    commonFixedSubspace
      (fun n ↦ sar (tflag family i n))
  let F : Submodule ℂ K :=
    commonFixedSubspace (fun n ↦ sigma (tflag family i n))
  have hFmap : F₀.map (E.toLinearEquiv :
      MX.C.PureState.SAH crps →ₗ[ℂ] K) = F := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change z ∈ commonFixedSubspace
        (fun n ↦ sar (tflag family i n)) at hz
      rw [mem_commonFixedSubspace_iff] at hz
      change E z ∈ commonFixedSubspace
        (fun n ↦ sigma (tflag family i n))
      rw [mem_commonFixedSubspace_iff]
      intro n
      have h := congrArg
        (fun A : MX.C.PureState.SAH crps →L[ℂ] K ↦
          A z) (hEsource (tflag family i n))
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hz n] at h
      exact h.symm
    · intro hy
      change y ∈ commonFixedSubspace
        (fun n ↦ sigma (tflag family i n)) at hy
      rw [mem_commonFixedSubspace_iff] at hy
      refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
      change E.symm y ∈ commonFixedSubspace
        (fun n ↦ sar (tflag family i n))
      rw [mem_commonFixedSubspace_iff]
      intro n
      apply E.injective
      have h := congrArg
        (fun A : MX.C.PureState.SAH crps →L[ℂ] K ↦
          A (E.symm y)) (hEsource (tflag family i n))
      change E (sar (tflag family i n)
        (E.symm y)) = sigma (tflag family i n) (E (E.symm y)) at h
      calc
        E (sar (tflag family i n) (E.symm y)) =
            sigma (tflag family i n) (E (E.symm y)) := h
        _ = sigma (tflag family i n) y := by rw [E.apply_symm_apply]
        _ = y := hy n
        _ = E (E.symm y) := (E.apply_symm_apply y).symm
  have hPintertwines :
      (E : MX.C.PureState.SAH crps →L[ℂ] K).comp P₀ =
      P.comp (E : MX.C.PureState.SAH crps →L[ℂ] K) := by
    apply ContinuousLinearMap.ext
    intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hP₀eq, hPeq]
    change E (F₀.starProjection y) = F.starProjection (E y)
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · rw [← hFmap]
      exact ⟨F₀.starProjection y,
        Submodule.starProjection_apply_mem F₀ y, rfl⟩
    · intro z hz
      rw [← hFmap] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      rw [← E.map_sub]
      change inner ℂ (E (y - F₀.starProjection y)) (E z₀) = 0
      rw [E.inner_map_map]
      exact F₀.starProjection_inner_eq_zero y z₀ hz₀
  have hF₀span : F₀ =
      ℂ ∙ MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i) := by
    rw [show F₀ = ⨅ n,
      (sar (tflag family i n)).range by
        exact commonFixedSubspace_eq_iInf_range sar
          (tflag family i) (isStarProjection_transportedFlag family i)]
    simpa [sar] using
      iInf_range_atomic_transportedFlag_eq_span family i
  have hRintertwines :
      (E : MX.C.PureState.SAH crps →L[ℂ] K).comp R₀ =
      R.comp (E : MX.C.PureState.SAH crps →L[ℂ] K) := by
    apply ContinuousLinearMap.ext
    intro y
    have hPmem : P₀ y ∈ F₀ := by
      rw [hP₀eq]
      exact commonFixedProjection_mem _ _
    rw [hF₀span] at hPmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hPmem
    have hleft : E (R₀ y) = c • eta_o := by
      rw [hR₀, ContinuousLinearMap.comp_apply, ← hc, map_smul,
        hLmap, map_smul, hEpoint, heta_root]
    have hPpoint : P (E y) = c • eta i := by
      have h := congrArg
        (fun A : MX.C.PureState.SAH crps →L[ℂ] K ↦
          A y) hPintertwines
      change E (P₀ y) = P (E y) at h
      rw [← hc, map_smul, hEpoint] at h
      exact h.symm
    have hright : R (E y) = c • eta_o := by
      rw [hR, ContinuousLinearMap.comp_apply, hPpoint, map_smul]
      have hgen_i :
          (((Unitary.linearIsometryEquiv
            (rgu L hLunit rho i) : K ≃ₗᵢ[ℂ] K) :
              K →L[ℂ] K) (eta i)) = eta_o := heta_gen i
      rw [hgen_i]
    exact hleft.trans hright.symm
  have hsourceDecomp : L i = S₀ + R₀ := by
    simpa [rho₀] using hgenerator₀
  have htargetDecomp :
      rho (MX.C.AtomicConstruction.generator sar L i) = S + R := by
    simpa using hgenerator
  have hSpoint : E (S₀ x) = S (E x) := by
    have h := congrArg
      (fun A : MX.C.PureState.SAH crps →L[ℂ] K ↦
        A x) hSintertwines
    simpa [ContinuousLinearMap.comp_apply] using h
  have hRpoint : E (R₀ x) = R (E x) := by
    have h := congrArg
      (fun A : MX.C.PureState.SAH crps →L[ℂ] K ↦
        A x) hRintertwines
    simpa [ContinuousLinearMap.comp_apply] using h
  calc
    E (L i x) = E ((S₀ + R₀) x) := by rw [hsourceDecomp]
    _ = E (S₀ x) + E (R₀ x) := by simp
    _ = S (E x) + R (E x) := by rw [hSpoint, hRpoint]
    _ = (S + R) (E x) := rfl
    _ = rho (MX.C.AtomicConstruction.generator sar L i) (E x) := by
      rw [htargetDecomp]
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
theorem ambientInclusion_unitaryEquivalent
    (family : RSF)
    (L : MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps)
    (hLunit : ∀ i, L i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps))
    (hLmap : ∀ i, L i
      (MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i)) =
      MX.C.PureState.selectedEmbedding crps
        crps.classOf
        (MX.C.PureState.selectedVector crps
          crps.classOf))
    (hLsource : ∀ i n, (L i).comp (sar
      (tflag family i n - tflag family i (n + 1))) =
        representedShellLink family i n)
    (hLroot : L crps.classOf = 1)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (rho : Representation (AtomicTarget L) K)
    (hrho : rho.IsIrreducible) :
    (MX.C.AtomicConstruction.ambientInclusion sar L).UnitaryEquivalent
      rho := by
  classical
  let sigma := rrep L rho
  have hcapture := exists_surjective_selectedAtomicCyclicIsometry
    (K := K) family L hLunit hLsource hLroot rho hrho
  let eta_o := hcapture.choose
  let eta := hcapture.choose_spec.choose
  let W := hcapture.choose_spec.choose_spec.choose
  have hW := hcapture.choose_spec.choose_spec.choose_spec
  have hWsurj := hW.1
  have heta_o_norm := hW.2.1
  have heta_norm := hW.2.2.1
  have hWpoint := hW.2.2.2.1
  have heta_gen := hW.2.2.2.2.1
  have hWsource := hW.2.2.2.2.2
  let E : MX.C.PureState.SAH crps ≃ₗᵢ[ℂ] K :=
    LinearIsometryEquiv.ofSurjective W hWsurj
  have hEsource (a : Limit) :
      (E : MX.C.PureState.SAH crps →L[ℂ] K).comp
          (sar a) =
        (sigma a).comp
          (E : MX.C.PureState.SAH crps →L[ℂ] K) := by
    change W.toContinuousLinearMap.comp (sar a) =
      (rrep L rho a).comp W.toContinuousLinearMap
    exact hWsource a
  have hEpoint (i : MX.C.PureState.GNSClass Limit) :
      E (MX.C.PureState.selectedEmbedding crps i
        (MX.C.PureState.selectedVector crps i)) = eta i := by
    simpa [E] using hWpoint i
  have htargetRoot : MX.C.AtomicConstruction.generator sar L
        crps.classOf =
      MX.C.AtomicConstruction.sourceHom sar L 1 := by
    apply Subtype.ext
    simpa using hLroot
  have hrootGenerator :
      ((Unitary.linearIsometryEquiv
        (rgu L hLunit rho
          crps.classOf) : K ≃ₗᵢ[ℂ] K) : K →L[ℂ] K) = 1 := by
    rw [Unitary.coe_linearIsometryEquiv_apply, representedGeneratorUnitary_coe]
    exact (congrArg rho
      (htargetRoot.trans
        (MX.C.AtomicConstruction.sourceHom
          sar L).map_one')).trans rho.map_one'
  have heta_root : eta crps.classOf = eta_o := by
    have h := heta_gen crps.classOf
    change (((Unitary.linearIsometryEquiv
      (rgu L hLunit rho
        crps.classOf) : K ≃ₗᵢ[ℂ] K) : K →L[ℂ] K)
          (eta crps.classOf)) = eta_o at h
    rw [hrootGenerator] at h
    simpa using h
  refine ⟨E, ?_⟩
  intro a
  have hsourceGenerator := intertwines_target_generator_of_selected_vectors
    (K := K) family L hLunit hLmap hLsource rho E eta_o eta
    hEsource hEpoint heta_root heta_gen
  have hgeneratorAll (i : MX.C.PureState.GNSClass Limit) :
      (E : MX.C.PureState.SAH crps →L[ℂ] K).comp
          (L i) =
        (rho (MX.C.AtomicConstruction.generator sar L i)).comp
          (E : MX.C.PureState.SAH crps →L[ℂ] K) := by
    apply ContinuousLinearMap.ext
    intro x
    exact hsourceGenerator i x
  have hall := MX.C.AtomicConstruction.intertwines_concreteTarget_of_generators
    sar L E rho hEsource hgeneratorAll a
  intro x
  have h := congrArg
    (fun A : MX.C.PureState.SAH crps →L[ℂ] K ↦
      A x) hall
  change E ((MX.C.AtomicConstruction.ambientInclusion sar L a) x) =
    rho a (E x) at h
  exact h
set_option maxHeartbeats 1800000 in
theorem exists_completedAtomicTarget_uniqueIrreducibleModel
    (family : RSF) :
    ∃ L : MX.C.PureState.GNSClass Limit →
        MX.C.PureState.SAH crps →L[ℂ]
          MX.C.PureState.SAH crps,
      Representation.IsUniqueIrreducibleModel
        (MX.C.AtomicConstruction.ambientInclusion sar L) := by
  obtain ⟨L, hLunit, hLmap, hLsource, hLroot, hsourceFaithful, hambientIrr⟩ :=
    exists_completedAtomicShellModel family
  refine ⟨L, ?_, hambientIrr, ?_⟩
  · exact MX.C.AtomicConstruction.ambientInclusion_injective sar L
  · intro K _ _ _ rho hrho
    exact ambientInclusion_unitaryEquivalent
      family L hLunit hLmap hLsource hLroot rho hrho
end MX.C.CAR
end
end
section
noncomputable section
open Set
open scoped ComplexOrder InnerProduct
namespace MX.C.CAR
open MX.A
universe u v w
noncomputable def shellFamilyLinks (family : RSF) :
    MX.C.PureState.GNSClass Limit →
      MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps :=
  Classical.choose (exists_completedAtomicShellModel family)
theorem shellFamilyLinks_unitary (family : RSF) :
    ∀ i, shellFamilyLinks family i ∈ unitary
      (MX.C.PureState.SAH crps →L[ℂ]
        MX.C.PureState.SAH crps) :=
  (Classical.choose_spec (exists_completedAtomicShellModel family)).1
theorem shellFamilyLinks_map_selectedVector (family : RSF) :
    ∀ i, shellFamilyLinks family i
        (MX.C.PureState.selectedEmbedding crps i
          (MX.C.PureState.selectedVector crps i)) =
      MX.C.PureState.selectedEmbedding crps
        crps.classOf
        (MX.C.PureState.selectedVector crps
          crps.classOf) :=
  (Classical.choose_spec (exists_completedAtomicShellModel family)).2.1
set_option synthInstance.maxHeartbeats 100000 in
theorem shellFamilyLinks_sourceShell (family : RSF) :
    ∀ i n, (shellFamilyLinks family i).comp
        (sar
          (tflag family i n - tflag family i (n + 1))) =
      representedShellLink family i n :=
  (Classical.choose_spec (exists_completedAtomicShellModel family)).2.2.1
theorem shellFamilyLinks_root (family : RSF) :
    shellFamilyLinks family crps.classOf = 1 :=
  (Classical.choose_spec (exists_completedAtomicShellModel family)).2.2.2.1
abbrev ShellFamilyTarget (family : RSF) :=
  AtomicTarget (shellFamilyLinks family)
noncomputable def shellFamilySourceHom (family : RSF) :
    Limit →⋆ₐ[ℂ] ShellFamilyTarget family :=
  MX.C.AtomicConstruction.sourceHom sar (shellFamilyLinks family)
noncomputable def shellFamilyInclusion (family : RSF) :
    Representation (ShellFamilyTarget family)
      (MX.C.PureState.SAH crps) :=
  MX.C.AtomicConstruction.ambientInclusion sar
    (shellFamilyLinks family)
theorem shellFamilySourceHom_injective (family : RSF) :
    Function.Injective (shellFamilySourceHom family) := by
  exact
    (Classical.choose_spec
      (exists_completedAtomicShellModel family)).2.2.2.2.1
noncomputable instance shellFamilyTargetNontrivial
    (family : RSF) : Nontrivial (ShellFamilyTarget family) :=
  (shellFamilySourceHom_injective family).nontrivial
noncomputable instance shellFamilyTargetPartialOrder
    (family : RSF) : PartialOrder (ShellFamilyTarget family) :=
  CStarAlgebra.spectralOrder (ShellFamilyTarget family)
noncomputable instance shellFamilyTargetStarOrderedRing
    (family : RSF) : StarOrderedRing (ShellFamilyTarget family) :=
  CStarAlgebra.spectralOrderedRing (ShellFamilyTarget family)
theorem isClosed_shellFamilyTarget (family : RSF) :
    IsClosed
      (ShellFamilyTarget family : Set
        (MX.C.PureState.SAH crps →L[ℂ]
          MX.C.PureState.SAH crps)) := by
  infer_instance
theorem shellFamilySourceHom_map_one (family : RSF) :
    shellFamilySourceHom family 1 = 1 :=
  map_one (shellFamilySourceHom family)
theorem shellFamilyInclusion_injective (family : RSF) :
    Function.Injective (shellFamilyInclusion family) := by
  exact MX.C.AtomicConstruction.ambientInclusion_injective sar
    (shellFamilyLinks family)
theorem isIrreducible_shellFamilyInclusion (family : RSF) :
    MX.A.Representation.IsIrreducible (shellFamilyInclusion family) := by
  exact
    (Classical.choose_spec
      (exists_completedAtomicShellModel family)).2.2.2.2.2
theorem not_finiteDimensional_shellFamilyTarget
    (family : RSF) :
    ¬ FiniteDimensional ℂ (ShellFamilyTarget family) := by
  intro hfinite
  letI : FiniteDimensional ℂ (ShellFamilyTarget family) := hfinite
  exact not_finiteDimensional
    (FiniteDimensional.of_injective
      (LinearMapClass.linearMap (shellFamilySourceHom family))
      (shellFamilySourceHom_injective family))
theorem isUniqueIrreducibleModel_shellFamilyInclusion
    (family : RSF) :
    Representation.IsUniqueIrreducibleModel.{0, 0, v}
      (shellFamilyInclusion family) := by
  refine ⟨shellFamilyInclusion_injective family,
    isIrreducible_shellFamilyInclusion family, ?_⟩
  intro K _ _ _ rho hrho
  exact ambientInclusion_unitaryEquivalent family
    (shellFamilyLinks family)
    (shellFamilyLinks_unitary family)
    (shellFamilyLinks_map_selectedVector family)
    (shellFamilyLinks_sourceShell family)
    (shellFamilyLinks_root family) rho hrho
theorem isUniqueIrreducibleModelAmongNonUnital_shellFamilyInclusion
    (family : RSF) :
    Representation.IsUniqueIrreducibleModelAmongNonUnital.{0, 0, v}
      (shellFamilyInclusion family) :=
  (isUniqueIrreducibleModel_shellFamilyInclusion.{v} family).isUniqueIrreducibleModelAmongNonUnital
private theorem unitaryEquivalent_nonUnital_eval
    {A : Type u} [CStarAlgebra A]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (pi : Representation A H)
    (rho : NonUnitalRepresentation (A := A) (H := K))
    (hrho : rho.IsIrreducible)
    (h : pi.UnitaryEquivalent (rho.toUnital hrho)) :
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ (a : A) (x : H), U (pi a x) = rho a (U x) := by
  obtain ⟨U, hU⟩ := h
  refine ⟨U, ?_⟩
  intro a x
  exact (hU a x).trans
    (congrArg (fun R : K →L[ℂ] K => R (U x))
      (NonUnitalRepresentation.toUnital_apply rho hrho a))
theorem shellFamilyInclusion_unitaryEquivalent_nonUnital
    (family : RSF)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (rho : NonUnitalRepresentation
      (A := ShellFamilyTarget family) (H := K))
    (hrho : rho.IsIrreducible) :
    ∃ U :
        MX.C.PureState.SAH crps ≃ₗᵢ[ℂ] K,
      ∀ (a : ShellFamilyTarget family)
        (x : MX.C.PureState.SAH crps),
        U (shellFamilyInclusion family a x) = rho a (U x) := by
  exact unitaryEquivalent_nonUnital_eval (shellFamilyInclusion family) rho hrho
    ((isUniqueIrreducibleModelAmongNonUnital_shellFamilyInclusion.{v} family).2.2
      K rho hrho)
theorem isSimpleCStarAlgebra_shellFamilyTarget (family : RSF) :
    MX.C.IsSimpleCStarAlgebra (ShellFamilyTarget family) := by
  exact MX.C.isSimpleCStarAlgebra_of_uniqueIrreducibleModel
    (shellFamilyInclusion family)
    (isUniqueIrreducibleModel_shellFamilyInclusion.{0} family)
theorem not_isCompactOperatorModel_shellFamilyTarget
    (family : RSF)
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (e : ShellFamilyTarget family →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    ¬ IsCompactOperatorModel e :=
  not_isCompactOperatorModel_of_infiniteDimensional
    (not_finiteDimensional_shellFamilyTarget family) e
structure ShellFamilyEndpoint (family : RSF) : Prop where
  nontrivial_target : Nontrivial (ShellFamilyTarget family)
  isClosed_target :
    IsClosed
      (ShellFamilyTarget family : Set
        (MX.C.PureState.SAH crps →L[ℂ]
          MX.C.PureState.SAH crps))
  source_injective : Function.Injective (shellFamilySourceHom family)
  source_unital : shellFamilySourceHom family 1 = 1
  not_finiteDimensional_target :
    ¬ FiniteDimensional ℂ (ShellFamilyTarget family)
  ambient_injective : Function.Injective (shellFamilyInclusion family)
  isIrreducible_ambient :
    MX.A.Representation.IsIrreducible (shellFamilyInclusion family)
  captures_nonunital :
    ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K]
      (rho : NonUnitalRepresentation
        (A := ShellFamilyTarget family) (H := K)),
      rho.IsIrreducible →
        ∃ U :
            MX.C.PureState.SAH crps ≃ₗᵢ[ℂ] K,
          ∀ (a : ShellFamilyTarget family)
            (x : MX.C.PureState.SAH crps),
            U (shellFamilyInclusion family a x) = rho a (U x)
  closedIdeal_dichotomy :
    ∀ I : TwoSidedIdeal (ShellFamilyTarget family),
      IsClosed (I : Set (ShellFamilyTarget family)) → I = ⊥ ∨ I = ⊤
  not_compactOperatorModel :
    ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K]
      (e : ShellFamilyTarget family →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
      ¬ (Function.Injective e ∧
        (∀ a : ShellFamilyTarget family, IsCompactOperator (e a)) ∧
        ∀ T : K →L[ℂ] K, IsCompactOperator T →
          ∃ a : ShellFamilyTarget family, e a = T)
theorem nontrivial_shellFamilyTarget (family : RSF) :
    Nontrivial (ShellFamilyTarget family) := by
  infer_instance
theorem shellFamily_captures_nonunital (family : RSF) :
    ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K]
      (rho : NonUnitalRepresentation
        (A := ShellFamilyTarget family) (H := K)),
      rho.IsIrreducible →
        ∃ U :
            MX.C.PureState.SAH crps ≃ₗᵢ[ℂ] K,
          ∀ (a : ShellFamilyTarget family)
            (x : MX.C.PureState.SAH crps),
            U (shellFamilyInclusion family a x) = rho a (U x) := by
  intro K _ _ _ rho hrho
  exact shellFamilyInclusion_unitaryEquivalent_nonUnital family rho hrho
theorem shellFamilyTarget_closedIdeal_dichotomy
    (family : RSF) :
    ∀ I : TwoSidedIdeal (ShellFamilyTarget family),
      IsClosed (I : Set (ShellFamilyTarget family)) → I = ⊥ ∨ I = ⊤ :=
  (isSimpleCStarAlgebra_shellFamilyTarget family).2
theorem shellFamilyTarget_not_compactOperatorModel
    (family : RSF) :
    ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K]
      (e : ShellFamilyTarget family →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
      ¬ (Function.Injective e ∧
        (∀ a : ShellFamilyTarget family, IsCompactOperator (e a)) ∧
        ∀ T : K →L[ℂ] K, IsCompactOperator T →
          ∃ a : ShellFamilyTarget family, e a = T) := by
  intro K _ _ _ e
  exact not_isCompactOperatorModel_shellFamilyTarget family e
theorem shellFamilyEndpoint (family : RSF) :
    ShellFamilyEndpoint.{v} family := by
  refine
    { nontrivial_target := nontrivial_shellFamilyTarget family
      isClosed_target := isClosed_shellFamilyTarget family
      source_injective := shellFamilySourceHom_injective family
      source_unital := shellFamilySourceHom_map_one family
      not_finiteDimensional_target :=
        not_finiteDimensional_shellFamilyTarget family
      ambient_injective := shellFamilyInclusion_injective family
      isIrreducible_ambient := isIrreducible_shellFamilyInclusion family
      captures_nonunital := shellFamily_captures_nonunital family
      closedIdeal_dichotomy := shellFamilyTarget_closedIdeal_dichotomy family
      not_compactOperatorModel :=
        shellFamilyTarget_not_compactOperatorModel family }
end MX.C.CAR
end
end
section
noncomputable section
namespace MX.C.CAR
open MX.A
universe v
private noncomputable def rootRepresentativeShellData :
    RepresentativeShellData crps.classOf where
  alpha := StarAlgEquiv.refl ℂ Limit
  state_eq := rootShell_identity_family.1
  link := rootShell
  initial_support := fun n ↦ (rootShell_identity_family.2 n).1
  final_support := fun n ↦ (rootShell_identity_family.2 n).2
noncomputable def representativeShellDataOfHomogeneity
    (j : MX.C.PureState.GNSClass Limit) : RepresentativeShellData j := by
  classical
  by_cases hj : j = crps.classOf
  · subst j
    exact rootRepresentativeShellData
  · let hex := homogeneity
      (MX.C.PureState.representative crps j).1
      crps.1
      (MX.C.PureState.representative crps j).2
      crps.2
    let alpha := Classical.choose hex
    have halpha := Classical.choose_spec hex
    let hwex := MX.C.exists_shell_family_of_approximately_inner
      Limit alpha halpha.2 rootShell isStarProjection_rootShell
    let w := Classical.choose hwex
    have hw := Classical.choose_spec hwex
    exact
      { alpha := alpha
        state_eq := halpha.1
        link := w
        initial_support := fun n ↦ (hw n).1
        final_support := fun n ↦ (hw n).2 }
@[simp]
theorem representativeShellDataOfHomogeneity_root_alpha :
    (representativeShellDataOfHomogeneity
      crps.classOf).alpha = StarAlgEquiv.refl ℂ Limit := by
  simp [representativeShellDataOfHomogeneity, rootRepresentativeShellData]
@[simp]
theorem representativeShellDataOfHomogeneity_root_link (n : ℕ) :
    (representativeShellDataOfHomogeneity
      crps.classOf).link n = rootShell n := by
  simp [representativeShellDataOfHomogeneity, rootRepresentativeShellData]
noncomputable def homogeneityShellFamily : RSF where
  data := representativeShellDataOfHomogeneity
  root_alpha := representativeShellDataOfHomogeneity_root_alpha
  root_link := representativeShellDataOfHomogeneity_root_link
abbrev AtomicCounterexampleAlgebra := ShellFamilyTarget homogeneityShellFamily
noncomputable def atomicCounterexampleSourceHom : Limit →⋆ₐ[ℂ] AtomicCounterexampleAlgebra :=
  shellFamilySourceHom homogeneityShellFamily
noncomputable def atomicCounterexampleRepresentation :
    Representation AtomicCounterexampleAlgebra
      (MX.C.PureState.SAH crps) :=
  shellFamilyInclusion homogeneityShellFamily
abbrev AtomicCounterexampleEndpoint : Prop :=
  ShellFamilyEndpoint.{v} homogeneityShellFamily
theorem atomicCounterexampleEndpoint : AtomicCounterexampleEndpoint.{v} :=
  shellFamilyEndpoint homogeneityShellFamily
end MX.C.CAR
end
end
section
noncomputable section
namespace MX.C.CAR
open MX.A
universe u v w
private theorem not_isIrreducible_of_two_capture_models
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (ambient : Representation A F)
    (hmodelH : Representation.IsUniqueIrreducibleModelAmongNonUnital.{u, w, v} ambient)
    (hmodelA : Representation.IsUniqueIrreducibleModelAmongNonUnital.{u, w, u} ambient)
    (hinfinite : ¬ FiniteDimensional ℂ A)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (rho : NonUnitalRepresentation (A := A) (H := H)) : ¬ rho.IsIrreducible := by
  intro hrho
  let pi : Representation A H := rho.toUnital hrho
  have hpi : MX.A.Representation.IsIrreducible pi :=
    NonUnitalRepresentation.isIrreducible_toUnital rho hrho
  have hambient_pi : ambient.UnitaryEquivalent pi := hmodelH.2.2 H rho hrho
  have hsingleton : Representation.IsSingletonIrreducibleModelAmongNonUnital.{u, v, u} pi := by
    refine ⟨hpi, ?_⟩
    intro K _ _ _ sigma hsigma
    exact Representation.unitaryEquivalent_trans
      (Representation.unitaryEquivalent_symm hambient_pi) (hmodelA.2.2 K sigma hsigma)
  exact hinfinite (Representation.finiteDimensional_algebra_of_singleton_amongNonUnital
    pi hsingleton)
theorem not_isIrreducible_of_separable
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (rho : NonUnitalRepresentation (A := AtomicCounterexampleAlgebra) (H := H)) :
    ¬ rho.IsIrreducible := by
  exact not_isIrreducible_of_two_capture_models
    (shellFamilyInclusion homogeneityShellFamily)
    (isUniqueIrreducibleModelAmongNonUnital_shellFamilyInclusion.{v} homogeneityShellFamily)
    (isUniqueIrreducibleModelAmongNonUnital_shellFamilyInclusion.{0} homogeneityShellFamily)
    (not_finiteDimensional_shellFamilyTarget homogeneityShellFamily) rho
end MX.C.CAR
end
end

open MX.A in
private theorem h2_of_endpoint
    (A : Type) [CStarAlgebra A]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (πu : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hntH : ∃ v : H, v ≠ 0)
    (hirr_u : MX.A.Representation.IsIrreducible πu)
    (hsimple : ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤)
    (hcap : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)),
      NonUnitalRepresentation.IsIrreducible ρ →
      ∃ U : H ≃ₗᵢ[ℂ] K, ∀ (a : A) (x : H), U (πu a x) = ρ a (U x))
    (hnosep : ∀ [TopologicalSpace.SeparableSpace H] (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
      ¬ MX.A.NonUnitalRepresentation.IsIrreducible ρ) :
    ∃ (A' : Type) (_ : CStarAlgebra A'),
      ¬ TopologicalSpace.SeparableSpace A' ∧
      (∀ I : TwoSidedIdeal A', IsClosed (I : Set A') → I = ⊥ ∨ I = ⊤) ∧
      (∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
        (π : A' →⋆ₙₐ[ℂ] (H' →L[ℂ] H')),
        (∃ a : A', π a ≠ 0) ∧
        ∀ K : Submodule ℂ H', IsClosed (K : Set H') → (∀ a, ∀ x ∈ K, π a x ∈ K) → K = ⊥ ∨ K = ⊤) ∧
      ∀ (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
        (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
        (π₁ : A' →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A' →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)),
        ((∃ a : A', π₁ a ≠ 0) ∧
          ∀ K : Submodule ℂ H₁, IsClosed (K : Set H₁) → (∀ a, ∀ x ∈ K, π₁ a x ∈ K) → K = ⊥ ∨ K = ⊤) →
        ((∃ a : A', π₂ a ≠ 0) ∧
          ∀ K : Submodule ℂ H₂, IsClosed (K : Set H₂) → (∀ a, ∀ x ∈ K, π₂ a x ∈ K) → K = ⊥ ∨ K = ⊤) →
        ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A') (x : H₁), U (π₁ a x) = π₂ a (U x) := by
  let π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) := πu.toNonUnitalStarAlgHom
  have hπ_nonzero : ∃ a : A, π a ≠ 0 := by
    obtain ⟨v, hv⟩ := hntH
    exact ⟨1, fun h1z => hv (by simpa [π, map_one] using congrArg (fun T : H →L[ℂ] H => T v) h1z)⟩
  have hπ_irr_nu : NonUnitalRepresentation.IsIrreducible π :=
    ⟨hπ_nonzero, fun K hK => hirr_u.2 K hK⟩
  have hπ_irr_mo :
      (∃ a : A, π a ≠ 0) ∧
      ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a, ∀ x ∈ K, π a x ∈ K) → K = ⊥ ∨ K = ⊤ :=
    ⟨hπ_nonzero, fun K hKc hKi => hirr_u.2 K ⟨hKc, fun a x hx => by
      change π a x ∈ K ∧ ContinuousLinearMap.adjoint (π a) x ∈ K
      refine ⟨hKi a x hx, ?_⟩
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      exact hKi (star a) x hx⟩⟩
  have hnonsep : ¬ TopologicalSpace.SeparableSpace A := by
    intro hsep
    letI : TopologicalSpace.SeparableSpace A := hsep
    obtain ⟨a₀, ha₀⟩ := hπ_nonzero
    have hx_ex : ∃ x : H, π a₀ x ≠ 0 := by
      by_contra h; push_neg at h; exact ha₀ (ContinuousLinearMap.ext h)
    obtain ⟨x₀, hx₀⟩ := hx_ex
    let orb : A →ₗ[ℂ] H :=
      { toFun := fun a => π a x₀
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun c a => by simp [map_smul] }
    let K : Submodule ℂ H := (LinearMap.range orb).topologicalClosure
    have hKinv : ∀ a : A, ∀ y ∈ K, π a y ∈ K := by
      intro a y hy
      have hmap : Set.MapsTo (fun z : H => π a z) (LinearMap.range orb : Set H)
          (LinearMap.range orb : Set H) := by
        rintro _ ⟨b, rfl⟩; exact ⟨a * b, by simp [orb, map_mul]⟩
      exact closure_mono hmap.image_subset (image_closure_subset_closure_image (π a).continuous ⟨y, hy, rfl⟩)
    have hKtop : K = ⊤ := (hπ_irr_mo.2 K (Submodule.isClosed_topologicalClosure _) hKinv).resolve_left (by
      intro hbot
      have hm : π a₀ x₀ ∈ K := Submodule.le_topologicalClosure _ ⟨a₀, rfl⟩
      rw [hbot] at hm; exact hx₀ hm)
    have h1c : Continuous π := AddMonoidHomClass.continuous_of_bound
      ({ toFun := πu, map_add' := πu.map_add', map_zero' := πu.map_zero' } : A →+ (H →L[ℂ] H)) 1
      (fun a => by
        change ‖πu.toNonUnitalStarAlgHom a‖ ≤ 1 * ‖a‖
        simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le πu.toNonUnitalStarAlgHom a)
    have hcont : Continuous (fun a : A => π a x₀) :=
      (ContinuousLinearMap.apply ℂ H x₀).continuous.comp h1c
    have hsepH : TopologicalSpace.SeparableSpace H := by
      obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense A
      refine ⟨⟨(fun a => π a x₀) '' D, hDcnt.image _, fun z => ?_⟩⟩
      have hzK : z ∈ closure (Set.range (fun a : A => π a x₀)) := by
        have hz : z ∈ K := by rw [hKtop]; trivial
        exact hz
      exact closure_minimal (by rintro _ ⟨a, rfl⟩; exact image_closure_subset_closure_image hcont ⟨a, hDdense a, rfl⟩) isClosed_closure hzK
    letI : TopologicalSpace.SeparableSpace H := hsepH
    exact hnosep π hπ_irr_nu
  refine ⟨A, inferInstance, hnonsep, hsimple,
    ⟨H, inferInstance, inferInstance, inferInstance, π, hπ_irr_mo⟩, ?_⟩
  intro H₁ _ _ _ H₂ _ _ _ π₁ π₂ h1irr h2irr
  obtain ⟨R, hR⟩ := hcap H₁ π₁ ⟨h1irr.1, fun K hK => h1irr.2 K hK.1 (fun a x hx => (hK.2 a x hx).1)⟩
  obtain ⟨S, hS⟩ := hcap H₂ π₂ ⟨h2irr.1, fun K hK => h2irr.2 K hK.1 (fun a x hx => (hK.2 a x hx).1)⟩
  refine ⟨R.symm.trans S, fun a x => ?_⟩
  have hRx : R.symm (π₁ a x) = πu a (R.symm x) :=
    R.injective (by simpa only [R.apply_symm_apply] using (hR a (R.symm x)).symm)
  change S (R.symm (π₁ a x)) = π₂ a (S (R.symm x))
  rw [hRx]; exact hS a (R.symm x)

section
open scoped ComplexOrder
omit [MX.C.CAR.CARRoot] in
private theorem mo352011_h2 :
  (∃ (B : Type) (_ : CStarAlgebra B),
    letI : PartialOrder B := CStarAlgebra.spectralOrder B
    letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    ¬ FiniteDimensional ℂ B ∧
    (∀ I : TwoSidedIdeal B, IsClosed (I : Set B) → I = ⊥ ∨ I = ⊤) ∧
    (∃ (φ₀ : B →L[ℂ] ℂ) (p : ℕ → B),
      φ₀ ∈ ({φ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ φ a) ∧ φ 1 = 1}).extremePoints ℝ ∧
      p 0 = 1 ∧ (∀ n : ℕ, IsStarProjection (p n)) ∧ (∀ n : ℕ, p (n + 1) ≤ p n) ∧
      (∀ n : ℕ, φ₀ (p n) = 1) ∧
      ∀ b : B, Filter.Tendsto (fun n => ‖p n * b * p n - φ₀ b • p n‖) Filter.atTop (nhds 0)) ∧
    ∀ (φ ψ : B →L[ℂ] ℂ),
      φ ∈ ({χ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ χ a) ∧ χ 1 = 1}).extremePoints ℝ →
      ψ ∈ ({χ : B →L[ℂ] ℂ | (∀ a : B, 0 ≤ a → 0 ≤ χ a) ∧ χ 1 = 1}).extremePoints ℝ →
      ∃ α : B ≃⋆ₐ[ℂ] B, (∀ a : B, φ (α a) = ψ a) ∧
        ∀ (F : Finset B) (ε : ℝ), 0 < ε →
          ∃ v : unitary B, ∀ a ∈ F, ‖α a - (v : B) * a * star (v : B)‖ < ε) →
  ∃ (A : Type) (_ : CStarAlgebra A),
    ¬ TopologicalSpace.SeparableSpace A ∧
    (∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) ∧
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)),
      (∃ a : A, π a ≠ 0) ∧
      ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a, ∀ x ∈ K, π a x ∈ K) → K = ⊥ ∨ K = ⊤) ∧
    ∀ (H₁ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
      (H₂ : Type) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
      (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)),
      ((∃ a : A, π₁ a ≠ 0) ∧
        ∀ K : Submodule ℂ H₁, IsClosed (K : Set H₁) → (∀ a, ∀ x ∈ K, π₁ a x ∈ K) → K = ⊥ ∨ K = ⊤) →
      ((∃ a : A, π₂ a ≠ 0) ∧
        ∀ K : Submodule ℂ H₂, IsClosed (K : Set H₂) → (∀ a, ∀ x ∈ K, π₂ a x ∈ K) → K = ⊥ ∨ K = ⊤) →
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ (a : A) (x : H₁), U (π₁ a x) = π₂ a (U x) := by
  classical
  intro h1
  obtain ⟨B, hBC, hnotfin, hsimple, ⟨φ₀, p, hpure, hp0, hpproj, hpsucc, hφ₀p, hcomp⟩, hhom⟩ := h1
  letI : CStarAlgebra B := hBC
  letI : PartialOrder B := CStarAlgebra.spectralOrder B
  letI : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  letI : MX.C.CAR.CARRoot :=
    ⟨B, hBC, inferInstance, inferInstance, hnotfin, hsimple, φ₀, hpure, p, hp0, hpproj, hpsucc, hφ₀p, hcomp, hhom⟩
  have hend := MX.C.CAR.atomicCounterexampleEndpoint
  let r := MX.C.CAR.crps
  refine h2_of_endpoint
    MX.C.CAR.AtomicCounterexampleAlgebra
    (MX.C.PureState.SAH r)
    MX.C.CAR.atomicCounterexampleRepresentation
    ⟨lp.single 2 r.classOf (MX.C.PureState.selectedVector r r.classOf), fun hz => by
      have h1 := MX.C.PureState.norm_selectedVector r r.classOf
      rw [← lp.norm_single (by norm_num : (0 : ENNReal) < 2) r.classOf, hz, norm_zero] at h1
      norm_num at h1⟩
    hend.isIrreducible_ambient hend.closedIdeal_dichotomy
    (fun K _ _ _ ρ hρ => hend.captures_nonunital K ρ hρ)
    (fun ρ => MX.C.CAR.not_isIrreducible_of_separable ρ)
end
end

private lemma not_isPostliminal_of_simple_nonsep
    (A : Type) [CStarAlgebra A]
    (hnonsep : ¬ TopologicalSpace.SeparableSpace A)
    (hsimple : ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (hirr : OMA.S_mo_352011.IsIrreducible π) :
    ¬ OMA.S_mo_352011.IsPostliminal A := by
  intro hpost
  have hnt : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnonsep inferInstance
  have hbot_ne_top : (⊥ : TwoSidedIdeal A) ≠ ⊤ := bot_ne_top
  have hbot_closed : IsClosed ((⊥ : TwoSidedIdeal A) : Set A) := by
    simp [TwoSidedIdeal.coe_bot]
  obtain ⟨I, hIclosed, hbot_lt_I, hIcomp⟩ := hpost ⊥ hbot_closed hbot_ne_top
  have hItop : I = ⊤ := (hsimple I hIclosed).resolve_left (ne_of_gt hbot_lt_I)
  have h1_mem : (1 : A) ∈ I := by rw [hItop]; trivial
  have hcomp1 : IsCompactOperator (π 1) :=
    hIcomp H π hirr (fun a ha => by
      have ha0 : a = 0 := by simpa [TwoSidedIdeal.mem_bot] using ha
      simp [ha0]) 1 h1_mem
  have hpi1_eq_id : π 1 = ContinuousLinearMap.id ℂ H := by
    have hker_inv : ∀ a : A, ∀ x ∈ LinearMap.ker (π 1).toLinearMap,
        π a x ∈ LinearMap.ker (π 1).toLinearMap := by
      intro a x hx
      change π 1 (π a x) = 0
      have : π 1 * π a = π a * π 1 := by
        rw [← map_mul, ← map_mul, one_mul, mul_one]
      have hx' : π 1 x = 0 := hx
      calc
        π 1 (π a x) = (π 1 * π a) x := rfl
        _ = (π a * π 1) x := by rw [this]
        _ = π a (π 1 x) := rfl
        _ = π a 0 := by rw [hx']
        _ = 0 := map_zero _
    have hker_closed : IsClosed (LinearMap.ker (π 1).toLinearMap : Set H) :=
      isClosed_eq (π 1).continuous continuous_const
    rcases hirr.2 (LinearMap.ker (π 1).toLinearMap) hker_closed hker_inv with hbot | htop
    · apply ContinuousLinearMap.ext
      intro x
      have hx : π 1 x - x ∈ LinearMap.ker (π 1).toLinearMap := by
        change π 1 (π 1 x - x) = 0
        rw [map_sub]
        have hid : π 1 * π 1 = π 1 := by rw [← map_mul, mul_one]
        change (π 1 * π 1) x - π 1 x = 0
        rw [hid, sub_self]
      rw [hbot] at hx
      exact sub_eq_zero.mp hx
    · obtain ⟨a, ha⟩ := hirr.1
      exfalso
      apply ha
      apply ContinuousLinearMap.ext
      intro x
      have h1a : π 1 (π a x) = 0 := by
        have hm : π a x ∈ LinearMap.ker (π 1).toLinearMap := by rw [htop]; trivial
        exact hm
      have heq : π 1 (π a x) = π a x := by
        change (π 1 * π a) x = π a x
        rw [← map_mul, one_mul]
      exact heq.symm.trans h1a
  have hcomp_id : IsCompactOperator (ContinuousLinearMap.id ℂ H) := by
    rw [← hpi1_eq_id]; exact hcomp1
  have hfinH : FiniteDimensional ℂ H := by
    obtain ⟨K, hKcomp, hKnhds⟩ := hcomp_id
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hKnhds
    have hcb : Metric.closedBall (0 : H) (r / 2) ⊆ K := fun x hx =>
      hrsub (by
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (half_lt_self hr))
    exact FiniteDimensional.of_isCompact_closedBall ℂ (half_pos hr)
      (hKcomp.of_isClosed_subset Metric.isClosed_closedBall hcb)
  let πu : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := π
      map_one' := hpi1_eq_id
      map_mul' := map_mul π
      map_zero' := map_zero π
      map_add' := map_add π
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hpi1_eq_id]
        rfl
      map_star' := map_star π }
  have hker_closed : IsClosed ((TwoSidedIdeal.ker πu.toRingHom) : Set A) := by
    have hcont : Continuous πu :=
      (AddMonoidHomClass.continuous_of_bound πu.toLinearMap 1 fun a => by
        change ‖π a‖ ≤ 1 * ‖a‖
        simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le π a)
    have hset : ((TwoSidedIdeal.ker πu.toRingHom) : Set A) = {a : A | πu a = 0} := by
      ext a; exact TwoSidedIdeal.mem_ker πu.toRingHom
    rw [hset]
    exact isClosed_eq hcont continuous_const
  have hker_ne_top : TwoSidedIdeal.ker πu.toRingHom ≠ ⊤ := by
    intro htop
    obtain ⟨a, ha⟩ := hirr.1
    have hmem : a ∈ TwoSidedIdeal.ker πu.toRingHom := by rw [htop]; trivial
    exact ha ((TwoSidedIdeal.mem_ker πu.toRingHom).mp hmem)
  have hker_bot : TwoSidedIdeal.ker πu.toRingHom = ⊥ :=
    (hsimple _ hker_closed).resolve_right hker_ne_top
  have hinj : Function.Injective πu.toLinearMap := by
    intro a b hab
    have hmem : a - b ∈ TwoSidedIdeal.ker πu.toRingHom := by
      rw [TwoSidedIdeal.mem_ker πu.toRingHom]
      change πu (a - b) = 0
      rw [map_sub, show πu a = πu b from hab, sub_self]
    rw [hker_bot] at hmem
    exact sub_eq_zero.mp (by simpa [TwoSidedIdeal.mem_bot] using hmem)
  have hfinA : FiniteDimensional ℂ A :=
    FiniteDimensional.of_injective πu.toLinearMap hinj
  exact hnonsep inferInstance

theorem OMA.solution : type_of% @OMA.S_mo_352011.main := by
  have h1 := mo352011_h1
  have h2 := mo352011_h2
  obtain ⟨A, hA, hnonsep, hsimple, ⟨H, hH1, hH2, hH3, π, hirr⟩, hunique⟩ := h2 h1
  refine ⟨A, inferInstance, hnonsep,
    not_isPostliminal_of_simple_nonsep A hnonsep hsimple H π hirr, ?_⟩
  intro H₁ _ _ _ H₂ _ _ _ π₁ π₂ h1irr h2irr _
  exact hunique H₁ H₂ π₁ π₂ h1irr h2irr
