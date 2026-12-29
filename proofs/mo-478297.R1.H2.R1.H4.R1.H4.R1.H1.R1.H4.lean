import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
Reduction of the free compression and Hankel form lemma to four parts (Section 5 of the preprint
`Kadison's similarity theorem through uniform derivation estimates`, OpenAI, 23 September 2026).

`main` takes trigonometric polynomials `f_n` that approximate the centered indicator function of an arc,
bounds the corner elements `e f_n(d s) e`, computes their entries and passes to a weak limit.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

/-- A projection of trace `1 / N` in `D` lies under a projection of trace `1 / 2`; `d` is the symmetry of
that projection. -/
def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    ∃ d ∈ D, star d = d ∧ d * d = 1 ∧ ⟪d Ω, Ω⟫_ℂ = 0 ∧ d * e = e

/-- Free compression: norm bound for `e f(d s) e` with `f` an even real trigonometric polynomial without
constant term, by the sup norm and the `L^2` norm of `f`. -/
def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e s d : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    d ∈ D → star d = d → d * d = 1 → ⟪d Ω, Ω⟫_ℂ = 0 → d * e = e →
    ∀ (m : ℕ) (c : ℕ → ℝ) (B : ℝ),
      (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) →
      ‖∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e)‖ ≤
        2 * Real.sqrt (2 / N) * Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) + 2 / N * B

/-- Matrix entries of `e (d s)^(l+1) e` on the words `e (s d)^k`, and orthogonality of those words. -/
def H3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L D A : StarSubalgebra ℂ (E →L[ℂ] E)) (F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (N : ℕ) (e s d : E →L[ℂ] E),
    ‖Ω‖ = 1 → (∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    Dense {ξ : E | ∃ x ∈ L, ξ = x Ω} →
    Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L →
    Monotone F → (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) →
    Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D →
    Set.centralizer (Set.centralizer (A : Set (E →L[ℂ] E))) = A →
    (∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0) →
    2 ≤ N → e ∈ D → IsStarProjection e → ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ) →
    s ∈ A → star s = s → s * s = 1 → ⟪s Ω, Ω⟫_ℂ = 0 →
    d ∈ D → star d = d → d * d = 1 → ⟪d Ω, Ω⟫_ℂ = 0 → d * e = e →
    (∀ a ∈ A, ‖(∑ k ∈ Finset.range N, e * (s * d) ^ k) (a Ω)‖ ≤ ‖a Ω‖) ∧
      ∀ (l j k : ℕ), ∀ a ∈ A, ∀ b ∈ A,
        ⟪(e * (d * s) ^ (l + 1) * e) ((e * (s * d) ^ k) (a Ω)), (e * (s * d) ^ j) (b Ω)⟫_ℂ =
          1 / (N : ℂ) ^ 2 * ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
            (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ)

/-- Fejer means of the centered indicator function of the arc `|α| ≤ 1 / (2 N)`. -/
def H4 : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (c : ℕ → ℝ), M ≤ m ∧
    (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ 1) ∧
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) ∧
    ∀ l < M, |c l - Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))| ≤ ε

section Helpers

noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma exists_weak_limit (h : ℕ → H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖h n‖ ≤ r) :
    ∃ K : H →L[ℂ] H, ‖K‖ ≤ r ∧ ∀ ξ η, Filter.Tendsto (fun n => ⟪h n ξ, η⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪K ξ, η⟫_ℂ) := by
  have hc := isCompact_closedBall_wot (0 : H →L[ℂ] H) hr
  obtain ⟨_, ⟨K, hK, rfl⟩, hle⟩ := hc.ultrafilter_le_nhds
    ((Filter.hyperfilter ℕ).map fun n => ContinuousLinearMapWOT.ofCLM (h n)) (by
      rw [Filter.le_principal_iff]
      refine Filter.mem_map.mpr (Filter.univ_mem' fun n => ?_)
      exact ⟨h n, by simpa [Metric.mem_closedBall] using hb n, rfl⟩)
  refine ⟨K, by simpa [Metric.mem_closedBall] using hK, fun ξ η => ?_⟩
  have h1 : Filter.Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (h n))
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds (ContinuousLinearMapWOT.ofCLM K)) := hle
  have h2 := ((ContinuousLinearMapWOT.continuous_dual_apply ξ (innerSL ℂ η)).tendsto
    (ContinuousLinearMapWOT.ofCLM K)).comp h1
  have h3 := (Complex.continuous_conj.tendsto _).comp h2
  have e1 : ∀ T : H →L[ℂ] H, (starRingEnd ℂ) ⟪η, T ξ⟫_ℂ = ⟪T ξ, η⟫_ℂ := fun T => inner_conj_symm _ _
  have e2 : (fun n => ⟪h n ξ, η⟫_ℂ) = fun n => (starRingEnd ℂ) ⟪η, h n ξ⟫_ℂ := by
    funext n; exact (e1 _).symm
  rw [e2, ← e1 K]
  exact h3

private lemma limit_identity {h : ℕ → H →L[ℂ] H} {K : H →L[ℂ] H}
    (hK : ∀ ξ η, Filter.Tendsto (fun n => ⟪h n ξ, η⟫_ℂ)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds ⟪K ξ, η⟫_ℂ))
    (P Q P' Q' : H →L[ℂ] H) (hn : ∀ n, P * h n * Q = P' * h n * Q') : P * K * Q = P' * K * Q' := by
  ext ξ
  refine ext_inner_right ℂ fun η => ?_
  have e : ∀ P Q T : H →L[ℂ] H, ⟪(P * T * Q) ξ, η⟫_ℂ = ⟪T (Q ξ), (star P) η⟫_ℂ := by
    intro P Q T
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [e, e]
  have h1 := hK (Q ξ) ((star P) η)
  have h2 := hK (Q' ξ) ((star P') η)
  have h3 : (fun n => ⟪h n (Q ξ), (star P) η⟫_ℂ) = fun n => ⟪h n (Q' ξ), (star P') η⟫_ℂ := by
    funext n; rw [← e, ← e, hn]
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

private lemma sum_pick (m : ℕ) (c : ℕ → ℝ) (p : ℕ) (hp : p < m) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ l, P l ↔ l = p) (z : ℂ) :
    ∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) * ((if P l then 1 else 0) * z) =
      ((2 * c p : ℝ) : ℂ) * z := by
  rw [Finset.sum_eq_single p]
  · rw [if_pos ((hP p).mpr rfl), one_mul]
  · intro l _ hl
    rw [if_neg fun h => hl ((hP l).mp h)]; simp
  · intro h; exact absurd (Finset.mem_range.mpr hp) h

end

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4
  intro E _ _ _ L D A F Ω N e s hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ hsA hss hs2 hs0
  obtain ⟨d, hdD, hds, hd2, hd0, hde⟩ :=
    h1 E L D A F Ω N e hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
  obtain ⟨g1, g2⟩ := h3 E L D A F Ω N e s d hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
    hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  have hnorm := h2 E L D A F Ω N e s d hΩ htr hcyc hL hF hFm hD hA hfree hN heD hep heτ
    hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  refine ⟨d, hdD, hds, hd2, hd0, hde, g1, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  choose m c hm hsup hl2 hcf using fun n : ℕ => h4 N hN n (1 / ((n : ℝ) + 1)) (by positivity)
  set h : ℕ → E →L[ℂ] E := fun n =>
    ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e) with hh
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hb : ∀ n, ‖h n‖ ≤ 6 / (N : ℝ) := by
    intro n
    refine (hnorm (m n) (c n) 1 (hsup n)).trans ?_
    have h5 : Real.sqrt (∑ l ∈ Finset.range (m n), 2 * c n l ^ 2) ≤ Real.sqrt (2 / N) :=
      Real.sqrt_le_sqrt (hl2 n)
    have h6 : Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / N) = 2 / N :=
      Real.mul_self_sqrt (by positivity)
    calc _ ≤ 2 * Real.sqrt (2 / (N : ℝ)) * Real.sqrt (2 / N) + 2 / N * 1 := by gcongr
      _ = 2 * (2 / (N : ℝ)) + 2 / N * 1 := by rw [mul_assoc, h6]
      _ = _ := by ring
  obtain ⟨K, hKn, hK⟩ := exists_weak_limit h (by positivity : 0 ≤ 6 / (N : ℝ)) hb
  have hsub : ((D : Set (E →L[ℂ] E)) ∪ A) ⊆ L := by
    rw [← hL]; exact Set.subset_centralizer_centralizer
  have heL : e ∈ L := hsub (Or.inl heD)
  have hhL : ∀ n, h n ∈ L := by
    intro n
    refine sum_mem fun l _ => L.smul_mem ?_ _
    exact mul_mem (mul_mem heL (pow_mem (mul_mem (hsub (Or.inl hdD)) (hsub (Or.inr hsA))) _)) heL
  have hKL : K ∈ L := by
    rw [← SetLike.mem_coe, ← hL]
    intro g hg
    have h5 := limit_identity hK g 1 1 g fun n => by
      rw [mul_one, one_mul]
      have h6 : h n ∈ Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) := by
        rw [hL]; exact hhL n
      exact h6 g hg
    rwa [mul_one, one_mul] at h5
  have heh : ∀ n, e * h n = h n := by
    intro n
    rw [hh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hee]
  have hhe : ∀ n, h n * e = h n := by
    intro n
    rw [hh, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, mul_assoc, hee]
  refine ⟨K, hKL, ?_, ?_, hKn, ?_⟩
  · have h5 := limit_identity hK e 1 1 1 fun n => by rw [heh, one_mul]
    rwa [mul_one, one_mul, mul_one] at h5
  · have h5 := limit_identity hK 1 e 1 1 fun n => by rw [one_mul, hhe, mul_one]
    rwa [one_mul, mul_one] at h5
  intro j k a ha b hb'
  -- convergence of the coefficients
  set γ : ℕ → ℝ := fun l => Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1)) with hγ
  have hU : (Filter.hyperfilter ℕ : Filter ℕ) ≤ Filter.atTop := Nat.hyperfilter_le_atTop
  have hcl : ∀ l, Filter.Tendsto (fun n => c n l) (Filter.hyperfilter ℕ : Filter ℕ) (nhds (γ l)) := by
    intro l
    refine Filter.Tendsto.mono_left ?_ hU
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [Filter.eventually_gt_atTop l] with n hn
    exact hcf n l hn
  set α := ⟪a Ω, b Ω⟫_ℂ with hα
  set β := ⟪(s * a) Ω, b Ω⟫_ℂ with hβ
  set X : E := (e * (s * d) ^ k) (a Ω) with hX
  set Z : E := (e * (s * d) ^ j) (b Ω) with hZ
  have hform : ∀ n, ⟪h n X, Z⟫_ℂ = 1 / (N : ℂ) ^ 2 *
      (∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α) +
        ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) * ((if l = j + k then 1 else 0) * β)) := by
    intro n
    rw [hh, ContinuousLinearMap.sum_apply, sum_inner, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal, hX, hZ,
      g2 l j k a ha b hb']
    ring
  have hsecond : ∀ n, j + k < n → ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
      ((if l = j + k then 1 else 0) * β) = ((2 * c n (j + k) : ℝ) : ℂ) * β := fun n hn =>
    sum_pick (m n) (c n) (j + k) (lt_of_lt_of_le hn (hm n)) (fun l => l = j + k) (fun l => Iff.rfl) β
  have hlimc : ∀ (l : ℕ) (z : ℂ), Filter.Tendsto (fun n => ((2 * c n l : ℝ) : ℂ) * z)
      (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * γ l : ℝ) : ℂ) * z)) := by
    intro l z
    exact ((Complex.continuous_ofReal.tendsto _).comp ((hcl l).const_mul 2)).mul_const z
  -- the first sum
  obtain ⟨G, hG, hfirst⟩ : ∃ G : ℝ,
      G = Real.sin (((j : ℝ) - k) / (2 * N)) / (Real.pi * ((j : ℝ) - k)) ∧
      Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α))
        (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * G : ℝ) : ℂ) * α)) := by
    have hev : ∀ p : ℕ, p ≤ j + k → (∀ l, (j = k + (l + 1) ∨ k = j + (l + 1)) ↔ l = p) →
        Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α))
        (Filter.hyperfilter ℕ : Filter ℕ) (nhds (((2 * γ p : ℝ) : ℂ) * α)) := by
      intro p hp hP
      refine (hlimc p α).congr' (Filter.Eventually.filter_mono hU ?_)
      filter_upwards [Filter.eventually_gt_atTop (j + k)] with n hn
      exact (sum_pick (m n) (c n) p (by have := hm n; omega) _ hP α).symm
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      refine ⟨γ p, ?_, hev p (by omega) fun l => by omega⟩
      have e1 : ((j : ℝ) - ((j + p + 1 : ℕ) : ℝ)) = -((p : ℝ) + 1) := by push_cast; ring
      rw [e1, neg_div, Real.sin_neg, mul_neg, neg_div_neg_eq]
    · refine ⟨0, by rw [hjk]; simp, ?_⟩
      have e1 : ∀ n, ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
          ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * α) = 0 := by
        intro n
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [if_neg (by omega)]; simp
      simp_rw [e1]
      simp
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      refine ⟨γ p, ?_, hev p (by omega) fun l => by omega⟩
      have e1 : (((k + p + 1 : ℕ) : ℝ) - (k : ℝ)) = (p : ℝ) + 1 := by push_cast; ring
      rw [e1]
  have hsec : Filter.Tendsto (fun n => ∑ l ∈ Finset.range (m n), ((2 * c n l : ℝ) : ℂ) *
      ((if l = j + k then 1 else 0) * β)) (Filter.hyperfilter ℕ : Filter ℕ)
      (nhds (((2 * γ (j + k) : ℝ) : ℂ) * β)) := by
    refine (hlimc (j + k) β).congr' (Filter.Eventually.filter_mono hU ?_)
    filter_upwards [Filter.eventually_gt_atTop (j + k)] with n hn
    exact (hsecond n hn).symm
  have hlim := (hfirst.add hsec).const_mul (1 / (N : ℂ) ^ 2)
  have huniq := tendsto_nhds_unique (hK X Z) (hlim.congr fun n => (hform n).symm)
  change ⟪K X, Z⟫_ℂ = _
  rw [huniq, ← hG]
  have e3 : Real.sin (((j : ℝ) + k + 1) / (2 * N)) / (Real.pi * ((j : ℝ) + k + 1)) = γ (j + k) := by
    rw [hγ]; push_cast; rfl
  rw [e3]
  push_cast
  ring

end OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1

namespace Child0

/-!
A projection of trace one half above `e` in a hyperfinite tracial algebra. Zorn's lemma gives a maximal
projection above `e` of trace at most one half. If its trace were smaller, the right support of a small
diagonal matrix unit times the complement could be added.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma adjL (x : E →L[ℂ] E) (ξ η : E) : ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma adjR (x : E →L[ℂ] E) (ξ η : E) : ⟪ξ, x η⟫_ℂ = ⟪(star x) ξ, η⟫_ℂ := by
  rw [adjL, star_star]

/-- A closed subspace that is invariant under `g` and `star g` has a projection that commutes with `g`. -/
private lemma proj_commute (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (g : E →L[ℂ] E)
    (h1 : ∀ z ∈ Z, g z ∈ Z) (h2 : ∀ z ∈ Z, (star g) z ∈ Z) :
    g * Z.starProjection = Z.starProjection * g := by
  ext ξ
  change g (Z.starProjection ξ) = Z.starProjection (g ξ)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, adjL]
    exact Submodule.starProjection_inner_eq_zero ξ _ (h2 w hw)

private lemma insq (ξ : E) : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- The right support of `c = q c` has trace at most the trace of `q`. -/
private lemma right_support {L : StarSubalgebra ℂ (E →L[ℂ] E)} {S : Set (E →L[ℂ] E)} {Ω : E}
    (hS : ∀ g ∈ S, star g ∈ S) (hL : Set.centralizer S = L)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {c q : E →L[ℂ] E} (hc : c ∈ L) (hqp : IsStarProjection q) (hqc : q * c = c) :
    ∃ r ∈ L, IsStarProjection r ∧ c * r = c ∧ (∀ g : E →L[ℂ] E, c * g = 0 → r * g = 0) ∧
      (⟪r Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
  have hcomm : ∀ x ∈ L, ∀ g ∈ S, g * x = x * g := by
    intro x hx g hg
    have hx' : x ∈ Set.centralizer S := by rw [hL]; exact hx
    exact hx' g hg
  set B : E →L[ℂ] E := star c * c with hB
  have hBL : B ∈ L := mul_mem (star_mem hc) hc
  have hBc : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪c ξ, c η⟫_ℂ := by
    intro ξ η; rw [hB, mul_apply_eq_comp, adjL, star_star]
  have hBs : ∀ ξ η, ⟪B ξ, η⟫_ℂ = ⟪ξ, B η⟫_ℂ := by
    intro ξ η; rw [hBc, hB, mul_apply_eq_comp, adjL c, ]
  set Z : Submodule ℂ E := (LinearMap.ker (B : E →ₗ[ℂ] E))ᗮ with hZ
  set r := Z.starProjection with hr
  have hker : ∀ ξ, B ξ = 0 → c ξ = 0 := by
    intro ξ h
    have := hBc ξ ξ
    rw [h, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  have hkc : IsClosed ((LinearMap.ker (B : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    B.isClosed_ker
  haveI : CompleteSpace (LinearMap.ker (B : E →ₗ[ℂ] E)) := hkc.completeSpace_coe
  have hBr : ∀ ξ, B (r ξ) = B ξ := by
    intro ξ
    have h1 : ξ - r ξ ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    rw [hZ, Submodule.orthogonal_orthogonal] at h1
    have h2 : B (ξ - r ξ) = 0 := h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have hcr : c * r = c := by
    ext ξ
    have h1 : c (ξ - r ξ) = 0 := hker _ (by rw [map_sub, hBr, sub_self])
    rw [map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hrL : r ∈ L := by
    rw [← SetLike.mem_coe, ← hL]
    intro g hg
    refine proj_commute Z g ?_ ?_
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B ((star g) u) = 0
      have h1 := hcomm B hBL (star g) (hS g hg)
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
    · intro z hz
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
      rw [adjR, star_star]
      refine (Submodule.mem_orthogonal _ _).mp hz _ ?_
      change B (g u) = 0
      have h1 := hcomm B hBL g hg
      rw [← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, show B u = 0 from hu, map_zero]
  have hrg : ∀ g : E →L[ℂ] E, c * g = 0 → r * g = 0 := by
    intro g hg
    ext ξ
    have h1 : c (g ξ) = 0 := by
      have := congrArg (fun f : E →L[ℂ] E => f ξ) hg
      simpa using this
    have h2 : g ξ ∈ Zᗮ := by
      rw [hZ, Submodule.orthogonal_orthogonal]
      change B (g ξ) = 0
      rw [hB, mul_apply_eq_comp, h1, map_zero]
    change Z.starProjection (g ξ) = 0
    exact (Submodule.starProjection_apply_eq_zero_iff Z).mpr h2
  refine ⟨r, hrL, isStarProjection_starProjection, hcr, hrg, ?_⟩
  -- the resolvent estimate
  have hpos : ∀ ξ, 0 ≤ (⟪B ξ, ξ⟫_ℂ).re := by
    intro ξ; rw [hBc]; exact inner_self_nonneg (𝕜 := ℂ)
  have hres : ∀ ε : ℝ, 0 < ε → ∃ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) ∧
      (∀ ξ, R (B ξ) = B (R ξ)) := by
    intro ε hε
    have hBp : (0 : E →L[ℂ] E) ≤ B := star_mul_self_nonneg c
    have hu : IsUnit (B + (ε : ℂ) • (1 : E →L[ℂ] E)) := by
      have h1 : ((ε : ℝ) • (1 : E →L[ℂ] E)) ≤ B + (ε : ℂ) • (1 : E →L[ℂ] E) := by
        have : ((ε : ℂ) • (1 : E →L[ℂ] E)) = ((ε : ℝ) • (1 : E →L[ℂ] E)) := by
          ext; simp
        rw [this]; exact le_add_of_nonneg_left hBp
      refine CStarAlgebra.isUnit_of_le _ h1 ?_
      exact IsStrictlyPositive.smul hε isStrictlyPositive_one
    obtain ⟨u, hu⟩ := hu
    have huL : ∀ g ∈ S, g * (u : E →L[ℂ] E) = u * g := by
      intro g hg
      rw [hu, mul_add, add_mul, hcomm B hBL g hg]
      simp
    have huB : B * (u : E →L[ℂ] E) = u * B := by
      rw [hu, mul_add, add_mul]; simp
    have hinv : ∀ g : E →L[ℂ] E, g * (u : E →L[ℂ] E) = u * g →
        g * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = (u⁻¹ : (E →L[ℂ] E)ˣ) * g := by
      intro g hg
      exact (Commute.units_inv_right (show Commute g (u : E →L[ℂ] E) from hg)).eq
    refine ⟨((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E), ?_, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← hL]
      intro g hg
      exact hinv g (huL g hg)
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) u.mul_inv
      rw [hu] at h1
      simpa using h1
    · intro ξ
      have h1 := congrArg (fun f : E →L[ℂ] E => f ξ) (hinv B huB)
      simpa using h1.symm
  have hcontr : ∀ ε : ℝ, 0 < ε → ∀ w : E, ‖B w‖ ≤ ‖B w + (ε : ℂ) • w‖ := by
    intro ε hε w
    have h1 := norm_add_sq (𝕜 := ℂ) (B w) ((ε : ℂ) • w)
    rw [inner_smul_right] at h1
    have h2 : 0 ≤ RCLike.re ((ε : ℂ) * ⟪B w, w⟫_ℂ) := by
      change 0 ≤ ((ε : ℂ) * ⟪B w, w⟫_ℂ).re
      rw [Complex.re_ofReal_mul]; exact mul_nonneg hε.le (hpos w)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖(ε : ℂ) • w‖])
  have htrace : ∀ ε : ℝ, 0 < ε → ∀ R ∈ L, (∀ ξ, B (R ξ) + (ε : ℂ) • R ξ = ξ) →
      (⟪(B * R) Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re := by
    intro ε hε R hR hRe
    have h1 : ⟪(B * R) Ω, Ω⟫_ℂ = ⟪(c * R * star c) Ω, Ω⟫_ℂ := by
      rw [hB, mul_assoc, htr _ (star_mem hc) _ (mul_mem hc hR)]
    set ζ := R ((star c) Ω) with hζ
    have h2 := hRe ((star c) Ω)
    rw [← hζ] at h2
    have h3 : ⟪(c * R * star c) Ω, Ω⟫_ℂ = ⟪c ζ, Ω⟫_ℂ := rfl
    have h4 : c ζ = q (c ζ) := by
      conv_lhs => rw [← hqc]
      rfl
    have h5 : ⟪c ζ, Ω⟫_ℂ = ⟪c ζ, q Ω⟫_ℂ := by
      conv_lhs => rw [h4, adjL, hqp.isSelfAdjoint.star_eq]
    have h6 : ⟪c ζ, Ω⟫_ℂ = ⟪ζ, B ζ⟫_ℂ + (ε : ℂ) * ⟪ζ, ζ⟫_ℂ := by
      rw [adjL, ← h2, inner_add_right, inner_smul_right]
    have h7 : ‖c ζ‖ ^ 2 ≤ (⟪c ζ, Ω⟫_ℂ).re := by
      rw [h6, ← hBs, hBc, insq, insq]
      have : (((‖c ζ‖ ^ 2 : ℝ) : ℂ) + (ε : ℂ) * ((‖ζ‖ ^ 2 : ℝ) : ℂ)) =
        ((‖c ζ‖ ^ 2 + ε * ‖ζ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      refine le_of_le_of_eq ?_ (congrArg Complex.re this).symm
      rw [Complex.ofReal_re]
      nlinarith [sq_nonneg ‖ζ‖]
    have h8 : (⟪c ζ, Ω⟫_ℂ).re ≤ ‖c ζ‖ * ‖q Ω‖ := by
      rw [h5]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h9 : (⟪q Ω, Ω⟫_ℂ).re = ‖q Ω‖ ^ 2 := by
      have : ⟪q Ω, Ω⟫_ℂ = ⟪q Ω, q Ω⟫_ℂ := by
        conv_rhs => rw [adjL, hqp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          hqp.isIdempotentElem.eq]
        rw [adjL, hqp.isSelfAdjoint.star_eq]
      rw [this, insq, Complex.ofReal_re]
    rw [h1, h3, h9]
    nlinarith [sq_nonneg (‖c ζ‖ - ‖q Ω‖), norm_nonneg (c ζ), norm_nonneg (q Ω)]
  -- the resolvents converge to the support
  have hrZ : r Ω ∈ closure (Set.range B) := by
    have h1 : r Ω ∈ Z := Submodule.starProjection_apply_mem _ _
    have h2 : Zᗮ = LinearMap.ker (B : E →ₗ[ℂ] E) := Submodule.orthogonal_orthogonal _
    have h3 : (LinearMap.range (B : E →ₗ[ℂ] E))ᗮ ≤ Zᗮ := by
      rw [h2]
      intro w hw
      change B w = 0
      have := (Submodule.mem_orthogonal _ _).mp hw (B (B w)) ⟨B w, rfl⟩
      rw [hBs] at this
      exact inner_self_eq_zero.mp this
    have h4 := Submodule.orthogonal_le h3
    have h5 := h4 (Submodule.le_orthogonal_orthogonal Z h1)
    rw [Submodule.orthogonal_orthogonal_eq_closure] at h5
    exact h5
  apply le_of_forall_pos_le_add
  intro η hη
  set M := ‖Ω‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨_, ⟨ζ, rfl⟩, hζ⟩ := Metric.mem_closure_iff.mp hrZ (η / (4 * M)) (by positivity)
  rw [dist_eq_norm] at hζ
  set ε := η / (4 * M * (‖ζ‖ + 1)) with hεd
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR, hRe, hRB⟩ := hres ε hε
  have hBR : ∀ ξ, ‖B (R ξ)‖ ≤ ‖ξ‖ := fun ξ => by
    have := hcontr ε hε (R ξ); rwa [hRe] at this
  have e1 : B (R Ω) = B (R (r Ω)) := by rw [← hRB, ← hRB, hBr]
  have e2 : B (R (B ζ)) - B ζ = -((ε : ℂ) • B (R ζ)) := by
    have h1 := hRe (B ζ)
    rw [hRB ζ] at h1 ⊢
    rw [eq_neg_iff_add_eq_zero]
    rw [← sub_eq_zero] at h1
    rw [← h1]; abel
  have e3 : ‖r Ω - B (R Ω)‖ ≤ 3 * η / (4 * M) := by
    have h1 : r Ω - B (R Ω) = (r Ω - B ζ) - B (R (r Ω - B ζ)) - (B (R (B ζ)) - B ζ) := by
      rw [e1, map_sub, map_sub]; abel
    rw [h1, e2, sub_neg_eq_add]
    have h2 : ‖(ε : ℂ) • B (R ζ)‖ ≤ η / (4 * M) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      calc ε * ‖B (R ζ)‖ ≤ ε * (‖ζ‖ + 1) := by
            gcongr; linarith [hBR ζ]
        _ = _ := by rw [hεd]; field_simp
    calc _ ≤ ‖r Ω - B ζ‖ + ‖B (R (r Ω - B ζ))‖ + ‖(ε : ℂ) • B (R ζ)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ η / (4 * M) + η / (4 * M) + η / (4 * M) :=
          add_le_add (add_le_add hζ.le ((hBR _).trans hζ.le)) h2
      _ = _ := by ring
  have e4 : (⟪r Ω, Ω⟫_ℂ).re = (⟪(B * R) Ω, Ω⟫_ℂ).re + (⟪r Ω - B (R Ω), Ω⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re, mul_apply_eq_comp]; ring
  have e5 : (⟪r Ω - B (R Ω), Ω⟫_ℂ).re ≤ η := by
    refine ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    calc _ ≤ 3 * η / (4 * M) * M := by
            gcongr; simp [M]
      _ ≤ η := by
            have : 3 * η / (4 * M) * M = 3 * η / 4 := by field_simp
            rw [this]; linarith
  rw [e4]
  exact add_le_add (htrace ε hε R hR hRe) e5

/-- Diagonal matrices of arbitrarily large size inside `D`, with the normalized trace. -/
private lemma exists_diag {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ 0 < n ∧ ∃ Δ : (Fin n → ℂ) → (E →L[ℂ] E), (∀ g, Δ g ∈ D) ∧
      (∀ g h, Δ (g * h) = Δ g * Δ h) ∧ (∀ g, Δ (star g) = star (Δ g)) ∧ (∀ (a : ℂ) g, Δ (a • g) = a • Δ g) ∧
      (∀ g, ⟪(Δ g) Ω, Ω⟫_ℂ = starRingEnd ℂ ((∑ i, g i) / n)) ∧
      ∀ x : E →L[ℂ] E, (∀ i, Δ (Pi.single i 1) * x = 0) → x = 0 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hFm (n₀ + 1)
  have hn0 : 0 < n := by omega
  have hFD : ∀ x ∈ F (n₀ + 1), x ∈ D := by
    intro x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
  have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ (φ.symm X).2
  have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
  have hψa : ∀ X Y, ψ (X + Y) = ψ X + ψ Y := by intro X Y; simp [ψ]
  have hψs : ∀ (a : ℂ) X, ψ (a • X) = a • ψ X := by intro a X; simp [ψ]
  have hψst : ∀ X, ψ (star X) = star (ψ X) := by
    intro X; change ((φ.symm (star X) : F (n₀ + 1)) : E →L[ℂ] E) = _; rw [map_star]; rfl
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => ⟪Ω, (ψ X) Ω⟫_ℂ
      map_add' := by intro X Y; rw [hψa, ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro a X; rw [hψs, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
  have hfc : ∀ X, ⟪(ψ X) Ω, Ω⟫_ℂ = starRingEnd ℂ (f X) := by
    intro X; exact (inner_conj_symm _ _).symm
  have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
    intro X Y
    have h1 := htr _ (hψD X) _ (hψD Y)
    rw [← hψm, ← hψm, hfc, hfc] at h1
    exact (starRingEnd ℂ).injective h1
  have hf1 : f 1 = 1 := by
    change ⟪Ω, (ψ 1) Ω⟫_ℂ = 1
    rw [hψ1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
    intro a b
    have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
    simpa using h1
  have hdiag : ∀ g : Fin n → ℂ, Matrix.diagonal g = ∑ i, g i • Matrix.single i i (1 : ℂ) := by
    intro g
    rw [← Matrix.sum_single_eq_diagonal]
    simp
  let a₀ : Fin n := ⟨0, hn0⟩
  have hfd : ∀ g : Fin n → ℂ, f (Matrix.diagonal g) = (∑ i, g i) * f (Matrix.single a₀ a₀ 1) := by
    intro g
    rw [hdiag, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hdd i a₀]
  have hval : f (Matrix.single a₀ a₀ 1) = 1 / n := by
    have h1 := hfd (fun _ => 1)
    rw [show (Matrix.diagonal (fun _ : Fin n => (1 : ℂ))) = 1 from Matrix.diagonal_one, hf1] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [eq_div_iff this, mul_comm]; exact h1.symm
  refine ⟨n, by omega, hn0, fun g => ψ (Matrix.diagonal g), fun g => hψD _, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [← hψm, Matrix.diagonal_mul_diagonal]; rfl
  · intro g
    rw [← hψst, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  · intro a g
    rw [← hψs, ← Matrix.diagonal_smul]
  · intro g
    rw [hfc, hfd, hval, mul_one_div]
  · intro x hx
    have h1 : ψ (∑ i : Fin n, Matrix.diagonal (Pi.single i (1 : ℂ))) = 1 := by
      rw [← hψ1]; congr 1
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal_apply_eq, Pi.single_apply]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have h2 : ∀ s : Finset (Fin n), ψ (∑ i ∈ s, Matrix.diagonal (Pi.single i (1 : ℂ))) * x = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [ψ]
      | insert a s ha ih => rw [Finset.sum_insert ha, hψa, add_mul, ih, add_zero]; exact hx a
    have h3 := h2 Finset.univ
    rwa [h1, one_mul] at h3


private lemma tr_proj {p : E →L[ℂ] E} (hp : IsStarProjection p) (Ω : E) :
    ⟪p Ω, Ω⟫_ℂ = ((‖p Ω‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : p (p Ω) = p Ω := by
    rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  rw [← insq]
  conv_rhs => rw [adjR, hp.isSelfAdjoint.star_eq, h1]

/-- Upper bounds of chains of projections: the projection onto the closed union of the ranges. -/
private lemma chain_sup {D : StarSubalgebra ℂ (E →L[ℂ] E)} {S : Set (E →L[ℂ] E)} {Ω : E}
    (hS : ∀ g ∈ S, star g ∈ S) (hD : Set.centralizer S = D)
    (c : Set (E →L[ℂ] E)) (hne : c.Nonempty) (hcD : ∀ p ∈ c, p ∈ D)
    (hdir : ∀ p ∈ c, ∀ q ∈ c, q * p = p ∨ p * q = q) (K : ℝ) (hK : ∀ p ∈ c, IsStarProjection p ∧ ‖p Ω‖ ≤ K) :
    ∃ P ∈ D, IsStarProjection P ∧ (∀ p ∈ c, P * p = p) ∧ ‖P Ω‖ ≤ K := by
  have hcomm : ∀ x ∈ D, ∀ g ∈ S, g * x = x * g := by
    intro x hx g hg
    have hx' : x ∈ Set.centralizer S := by rw [hD]; exact hx
    exact hx' g hg
  let Y : Submodule ℂ E :=
    { carrier := {ξ | ∃ p ∈ c, p ξ = ξ}
      zero_mem' := by obtain ⟨p, hp⟩ := hne; exact ⟨p, hp, map_zero p⟩
      add_mem' := by
        rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
        rcases hdir p hp q hq with h | h
        · refine ⟨q, hq, ?_⟩
          have : q a = a := by rw [← ha, ← mul_apply_eq_comp, h]
          rw [map_add, this, hb]
        · refine ⟨p, hp, ?_⟩
          have : p b = b := by rw [← hb, ← mul_apply_eq_comp, h]
          rw [map_add, this, ha]
      smul_mem' := by
        rintro a b ⟨p, hp, hb⟩
        exact ⟨p, hp, by rw [map_smul, hb]⟩ }
  set Z := Y.topologicalClosure with hZ
  haveI : CompleteSpace Z := Y.isClosed_topologicalClosure.completeSpace_coe
  have hinv : ∀ g ∈ S, ∀ z ∈ Z, g z ∈ Z := by
    intro g hg z hz
    have h1 : Set.MapsTo g (Y : Set E) (Y : Set E) := by
      rintro ξ ⟨p, hp, h⟩
      refine ⟨p, hp, ?_⟩
      rw [← mul_apply_eq_comp, ← hcomm p (hcD p hp) g hg, mul_apply_eq_comp, h]
    exact h1.closure g.continuous hz
  have hYZ : ∀ p ∈ c, ∀ ξ, p ξ ∈ Z := by
    intro p hp ξ
    refine Y.le_topologicalClosure ⟨p, hp, ?_⟩
    rw [← mul_apply_eq_comp, (hK p hp).1.isIdempotentElem.eq]
  refine ⟨Z.starProjection, ?_, isStarProjection_starProjection, ?_, ?_⟩
  · rw [← SetLike.mem_coe, ← hD]
    intro g hg
    exact proj_commute Z g (hinv g hg) (hinv _ (hS g hg))
  · intro p hp
    ext ξ
    change Z.starProjection (p ξ) = p ξ
    exact Submodule.starProjection_eq_self_iff.mpr (hYZ p hp ξ)
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h1 : Z.starProjection Ω ∈ closure (Y : Set E) := Submodule.starProjection_apply_mem Z Ω
    obtain ⟨ζ, ⟨p, hp, hζp⟩, hζ⟩ := Metric.mem_closure_iff.mp h1 δ hδ
    rw [dist_eq_norm] at hζ
    have hpp := (hK p hp).1
    -- the inner product with vectors in the range of `p` only sees `p Ω`
    have hsub : Ω - Z.starProjection Ω ∈ Zᗮ := Submodule.sub_starProjection_mem_orthogonal Ω
    have hpP : p (Z.starProjection Ω) = p Ω := by
      have h2 : p (Ω - Z.starProjection Ω) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ), adjR, hpp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp,
          hpp.isIdempotentElem.eq]
        exact (Submodule.mem_orthogonal _ _).mp hsub _ (hYZ p hp _)
      rw [map_sub, sub_eq_zero] at h2
      exact h2.symm
    set v := Z.starProjection Ω with hv
    have hort : ⟪p v, v - p v⟫_ℂ = 0 := by
      rw [adjL, hpp.isSelfAdjoint.star_eq, map_sub, ← mul_apply_eq_comp p p,
        hpp.isIdempotentElem.eq, sub_self, inner_zero_right]
    have hdist : ‖v - p v‖ ≤ ‖v - ζ‖ := by
      have h3 : v - ζ = (v - p v) + p (v - ζ) := by rw [map_sub, hζp]; abel
      have h4 : ⟪v - p v, p (v - ζ)⟫_ℂ = 0 := by
        rw [adjR, hpp.isSelfAdjoint.star_eq, map_sub, ← mul_apply_eq_comp p p,
          hpp.isIdempotentElem.eq, sub_self, inner_zero_left]
      have h5 := norm_add_sq (𝕜 := ℂ) (v - p v) (p (v - ζ))
      rw [h4, ← h3] at h5
      simp only [map_zero, mul_zero, add_zero] at h5
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖p (v - ζ)‖])
    calc ‖v‖ = ‖p v + (v - p v)‖ := by congr 1; abel
      _ ≤ ‖p v‖ + ‖v - p v‖ := norm_add_le _ _
      _ ≤ K + δ := add_le_add (by rw [hpP]; exact (hK p hp).2) (hdist.trans hζ.le)

private theorem half_trace {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {S : Set (E →L[ℂ] E)} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (hS : ∀ g ∈ S, star g ∈ S) (hDS : Set.centralizer S = D)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    {N : ℕ} (hN : 2 ≤ N) {e : E →L[ℂ] E} (heD : e ∈ D) (hep : IsStarProjection e)
    (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ)) :
    ∃ d ∈ D, star d = d ∧ d * d = 1 ∧ ⟪d Ω, Ω⟫_ℂ = 0 ∧ d * e = e := by
  set K : ℝ := Real.sqrt (1 / 2) with hKd
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hK2 : K ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have heK : ‖e Ω‖ ≤ K := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := tr_proj hep Ω
    rw [heτ] at h1
    have h2 : (1 / (N : ℝ)) = ‖e Ω‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [← h1]; push_cast; rfl
    rw [← h2]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_div_le_one_div_of_le (by norm_num) this
  let T := {p : E →L[ℂ] E // p ∈ D ∧ IsStarProjection p ∧ p * e = e ∧ ‖p Ω‖ ≤ K}
  let r : T → T → Prop := fun p q => q.1 * p.1 = p.1
  have hzorn : ∃ m : T, ∀ a, r m a → r a m := by
    refine exists_maximal_of_chains_bounded (r := r) ?_ ?_
    · intro c hc
      by_cases hne : c.Nonempty
      · have hdir : ∀ p ∈ Subtype.val '' c, ∀ q ∈ Subtype.val '' c, q * p = p ∨ p * q = q := by
          rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
          by_cases hpq : p = q
          · subst hpq; exact Or.inl p.2.2.1.isIdempotentElem.eq
          · exact hc hp hq hpq
        obtain ⟨P, hPD, hPp, hPc, hPK⟩ := chain_sup (Ω := Ω) hS hDS (Subtype.val '' c) (hne.image _)
          (by rintro _ ⟨p, _, rfl⟩; exact p.2.1) hdir K
          (by rintro _ ⟨p, _, rfl⟩; exact ⟨p.2.2.1, p.2.2.2.2⟩)
        obtain ⟨p₀, hp₀⟩ := hne
        refine ⟨⟨P, hPD, hPp, ?_, hPK⟩, fun a ha => hPc _ ⟨a, ha, rfl⟩⟩
        rw [← p₀.2.2.2.1, ← mul_assoc, hPc _ ⟨p₀, hp₀, rfl⟩]
      · exact ⟨⟨e, heD, hep, hep.isIdempotentElem.eq, heK⟩, fun a ha => (hne ⟨a, ha⟩).elim⟩
    · intro a b c hab hbc
      change c.1 * a.1 = a.1
      have hab' : b.1 * a.1 = a.1 := hab
      have hbc' : c.1 * b.1 = b.1 := hbc
      rw [← hab', ← mul_assoc, hbc']
  obtain ⟨⟨m, hmD, hmp, hme, hmK⟩, hmax⟩ := hzorn
  have hmm : m * m = m := hmp.isIdempotentElem.eq
  have hms : star m = m := hmp.isSelfAdjoint.star_eq
  have hmeq : ‖m Ω‖ ^ 2 = 1 / 2 := by
    by_contra hne
    have hlt : ‖m Ω‖ ^ 2 < 1 / 2 := by
      refine lt_of_le_of_ne ?_ hne
      rw [← hK2]; exact pow_le_pow_left₀ (norm_nonneg _) hmK 2
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / (1 / 2 - ‖m Ω‖ ^ 2))
    obtain ⟨n, hn, hn0, Δ, hΔD, hΔm, hΔs, hΔsm, hΔt, hΔ0⟩ := exists_diag hΩ htr hFm hD n₀
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnl : 1 / (n : ℝ) ≤ 1 / 2 - ‖m Ω‖ ^ 2 := by
      have h1 : 1 / (1 / 2 - ‖m Ω‖ ^ 2) < n := hn₀.trans_le (by exact_mod_cast hn)
      have h0 : 0 < 1 / 2 - ‖m Ω‖ ^ 2 := by linarith
      rw [div_lt_iff₀ h0] at h1
      rw [div_le_iff₀ hnR]; nlinarith
    have h1m : (1 : E →L[ℂ] E) - m ≠ 0 := by
      intro h
      have h2 : m = 1 := (sub_eq_zero.mp h).symm
      rw [h2, one_apply_eq_self, hΩ] at hlt
      norm_num at hlt
    obtain ⟨i, hi⟩ : ∃ i, Δ (Pi.single i 1) * (1 - m) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact h1m (hΔ0 _ hcon)
    have hfp : IsStarProjection (Δ (Pi.single i 1)) := by
      refine ⟨?_, ?_⟩
      · change Δ _ * Δ _ = Δ _
        rw [← hΔm]; congr 1; ext l; by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
      · change star (Δ _) = Δ _
        rw [← hΔs]; congr 1; ext l; by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
    obtain ⟨g, hgD, hgp, hcg, hg0, hgt⟩ := right_support hS hDS htr
      (mul_mem (hΔD (Pi.single i 1)) (sub_mem (one_mem D) hmD)) hfp
      (by rw [← mul_assoc, hfp.isIdempotentElem.eq])
    have hgm : g * m = 0 := by
      apply hg0
      rw [mul_assoc, sub_mul, one_mul, hmm, sub_self, mul_zero]
    have hgs : star g = g := hgp.isSelfAdjoint.star_eq
    have hgg : g * g = g := hgp.isIdempotentElem.eq
    have hmg : m * g = 0 := by
      have := congrArg star hgm
      rwa [star_mul, hms, hgs, star_zero] at this
    have hsp : IsStarProjection (m + g) := by
      refine ⟨?_, ?_⟩
      · change (m + g) * (m + g) = m + g
        rw [mul_add, add_mul, add_mul, hmm, hgm, hmg, hgg]; simp
      · change star (m + g) = m + g
        rw [star_add, hms, hgs]
    have hgn : ‖g Ω‖ ^ 2 ≤ 1 / n := by
      rw [tr_proj hgp, Complex.ofReal_re, hΔt] at hgt
      have h5 : (∑ l, (Pi.single i (1 : ℂ) : Fin n → ℂ) l) = 1 := by simp
      rw [h5] at hgt
      have h6 : starRingEnd ℂ ((1 : ℂ) / n) = ((1 / n : ℝ) : ℂ) := by
        have : ((1 : ℂ) / n) = ((1 / n : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.conj_ofReal]
      rwa [h6, Complex.ofReal_re] at hgt
    have hsum : ‖(m + g) Ω‖ ^ 2 = ‖m Ω‖ ^ 2 + ‖g Ω‖ ^ 2 := by
      have h7 := tr_proj hsp Ω
      rw [ContinuousLinearMap.add_apply, inner_add_left, tr_proj hmp, tr_proj hgp] at h7
      exact_mod_cast h7.symm
    have hsK : ‖(m + g) Ω‖ ≤ K := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hsum]; linarith
    have hge : g * e = 0 := by rw [← hme, ← mul_assoc, hgm, zero_mul]
    have h8 := hmax ⟨m + g, add_mem hmD hgD, hsp, by rw [add_mul, hme, hge, add_zero], hsK⟩
      (show (m + g) * m = m by rw [add_mul, hmm, hgm, add_zero])
    have h9 : m * (m + g) = m + g := h8
    rw [mul_add, hmm, hmg, add_zero] at h9
    have h10 : g = 0 := by simpa using h9
    rw [h10, mul_zero] at hcg
    exact hi hcg.symm
  refine ⟨(2 : ℂ) • m - 1, sub_mem (D.smul_mem hmD 2) (one_mem D), ?_, ?_, ?_, ?_⟩
  · rw [star_sub, star_smul, hms, star_one]; simp
  · rw [mul_sub, sub_mul, smul_mul_smul_comm, hmm, mul_one, one_mul]
    module
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_left, inner_smul_left,
      tr_proj hmp, hmeq, one_apply_eq_self, insq, hΩ]
    have h2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    rw [h2]
    norm_num
  · rw [sub_mul, smul_mul_assoc, hme, one_mul]
    module

end Kit

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem result : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1
  intro E _ _ _ L D A F Ω N e hΩ htr _ hL _ hFm hD _ _ hN heD hep heτ
  have hDL : ∀ x ∈ D, x ∈ L := by
    intro x hx
    rw [← SetLike.mem_coe, ← hL]
    exact Set.subset_centralizer_centralizer (Or.inl hx)
  refine OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1.half_trace (S := Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) hΩ ?_ hD
    (fun x hx y hy => htr x (hDL x hx) y (hDL y hy)) hFm hD hN heD hep heτ
  intro g hg x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  have h1 := hg (star x) (Set.mem_iUnion.mpr ⟨j, star_mem (show x ∈ F j from hj)⟩)
  have h2 := congrArg star h1
  rw [star_mul, star_mul, star_star] at h2
  exact h2.symm

end Child0

namespace Child1

/-!
Norm bound for the free compression `e f(d s) e`, by reduced-word geometry only (Section 5 of the preprint
`Kadison's similarity theorem through uniform derivation estimates`, OpenAI, 23 September 2026).

`V` is the closed span of the words that start with a letter of `D` orthogonal to `1` and `d`. On the complement
of `V` the projection `e` has norm at most `sqrt (2 / N)`. On `V` the operator `f(d s)` is a multiple of an
isometry, by the `L^2` norm of `f`, and it maps `V` into the complement of `V`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma adjL (x : E →L[ℂ] E) (ξ η : E) : ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma adjR (x : E →L[ℂ] E) (ξ η : E) : ⟪ξ, x η⟫_ℂ = ⟪(star x) ξ, η⟫_ℂ := by
  rw [adjL, star_star]

/-- A closed subspace that is invariant under `g` and `star g` has a projection that commutes with `g`. -/
private lemma proj_commute (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (g : E →L[ℂ] E)
    (h1 : ∀ z ∈ Z, g z ∈ Z) (h2 : ∀ z ∈ Z, (star g) z ∈ Z) :
    g * Z.starProjection = Z.starProjection * g := by
  ext ξ
  change g (Z.starProjection ξ) = Z.starProjection (g ξ)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, adjL]
    exact Submodule.starProjection_inner_eq_zero ξ _ (h2 w hw)

private lemma insq (ξ : E) : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Alternating words of centered letters. -/
private def Good (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (l : List (Bool × (E →L[ℂ] E))) :
    Prop :=
  l.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ a ∈ l, a.2 ∈ Y a.1 ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0

private def wv (Ω : E) (l : List (Bool × (E →L[ℂ] E))) : E := (l.map Prod.snd).prod Ω

/-- Closed span of the words that do not start with a letter of colour `c`. -/
private def US (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∀ a ∈ l.head?, a.1 ≠ c) ∧ ξ = wv Ω l}).topologicalClosure

/-- Closed span of the words that start with a letter of colour `c`. -/
private def VS (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∃ a ∈ l.head?, a.1 = c) ∧ ξ = wv Ω l}).topologicalClosure

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

private lemma clspan_map {S : Set E} {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (x : E →L[ℂ] E)
    (h : ∀ ξ ∈ S, x ξ ∈ W) {ξ : E} (hξ : ξ ∈ (Submodule.span ℂ S).topologicalClosure) : x ξ ∈ W := by
  have h1 : Submodule.span ℂ S ≤ W.comap (x : E →ₗ[ℂ] E) := Submodule.span_le.mpr h
  have h2 : IsClosed ((W.comap (x : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    hW.preimage x.continuous
  exact Submodule.topologicalClosure_minimal _ h1 h2 hξ

private lemma wv_mem_U {c : Bool} {l} (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) :
    wv Ω l ∈ US Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma wv_mem_V {c : Bool} {l} (h : Good Y Ω l) (h' : ∃ a ∈ l.head?, a.1 = c) :
    wv Ω l ∈ VS Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma good_nil : Good Y Ω [] := ⟨List.isChain_nil, by simp⟩

private lemma vac_mem_U (c : Bool) : Ω ∈ US Y Ω c := by
  have h := wv_mem_U (Y := Y) (Ω := Ω) (c := c) (l := []) good_nil (by simp)
  have e : wv Ω [] = Ω := by simp [wv]
  rwa [e] at h

private lemma good_cons {c : Bool} {x : E →L[ℂ] E} {l} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0)
    (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) : Good Y Ω ((c, x) :: l) := by
  refine ⟨List.isChain_cons.mpr ⟨fun a ha => (h' a ha).symm, h.1⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hx, h0⟩
  · exact h.2 a ha

private lemma mul_U {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0) {u : E}
    (hu : u ∈ US Y Ω c) : x u ∈ VS Y Ω c := by
  refine clspan_map (Submodule.isClosed_topologicalClosure _) x ?_ hu
  rintro _ ⟨l, hl, hl', rfl⟩
  have h := wv_mem_V (good_cons hx h0 hl hl') ⟨(c, x), by simp, rfl⟩
  have e : wv Ω ((c, x) :: l) = x (wv Ω l) := by simp [wv]
  rwa [e] at h

private lemma V_le_U {c c' : Bool} (h : c ≠ c') : VS Y Ω c ≤ US Y Ω c' := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨l, hl, ⟨a, ha, hac⟩, rfl⟩
  refine ⟨l, hl, ?_, rfl⟩
  intro b hb
  have : a = b := Option.mem_unique ha hb
  rw [← this, hac]; exact h

private lemma center_zero (hΩ : ‖Ω‖ = 1) (x : E →L[ℂ] E) :
    ⟪(x - (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) • (1 : E →L[ℂ] E)) Ω, Ω⟫_ℂ = 0 := by
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, insq, hΩ]
  simp

private lemma center_mem {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (t : ℂ) :
    x - t • (1 : E →L[ℂ] E) ∈ Y c :=
  sub_mem hx ((Y c).smul_mem (one_mem _) t)

private lemma wv_star (l : List (Bool × (E →L[ℂ] E))) :
    ((l.map fun a => (a.1, star a.2)).reverse.map Prod.snd).prod = star (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.prod_cons,
      star_mul, List.map_nil, List.prod_nil, mul_one]
    rw [ih]

private lemma words_orth (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {l m} (hl : Good Y Ω l) (hl' : ∀ a ∈ l.head?, a.1 ≠ c) (hm : Good Y Ω m)
    (hm' : ∃ a ∈ m.head?, a.1 = c) : ⟪wv Ω l, wv Ω m⟫_ℂ = 0 := by
  have key := hfree ((m.map fun a => (a.1, star a.2)).reverse ++ l) ?_ ⟨?_, ?_⟩
  · unfold wv at key ⊢
    rw [List.map_append, List.prod_append, wv_star, mul_apply_eq_comp, adjL, star_star] at key
    exact key
  · obtain ⟨a, ha, -⟩ := hm'
    intro h
    have h2 := (List.append_eq_nil_iff.mp h).1
    simp only [List.reverse_eq_nil_iff, List.map_eq_nil_iff] at h2
    subst h2; simp at ha
  · rw [List.isChain_append]
    refine ⟨?_, hl.1, ?_⟩
    · rw [List.isChain_reverse, List.isChain_map]
      exact hm.1.imp fun a b h => h.symm
    · intro x hx y hy
      obtain ⟨a, ha, hac⟩ := hm'
      rw [List.getLast?_reverse, List.head?_map] at hx
      rw [Option.mem_def] at ha
      rw [ha] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      rw [← hx]
      change a.1 ≠ y.1
      rw [hac]; exact (hl' y hy).symm
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      refine ⟨star_mem (hm.2 b hb).1, ?_⟩
      change ⟪(star b.2) Ω, Ω⟫_ℂ = 0
      rw [adjL, star_star]
      exact inner_eq_zero_symm.mp (hm.2 b hb).2
    · exact hl.2 a ha

private lemma U_orth_V (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {u v : E} (hu : u ∈ US Y Ω c) (hv : v ∈ VS Y Ω c) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : VS Y Ω c ≤ (US Y Ω c)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨m, hm, hm', rfl⟩
    rw [US, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨l, hl, hl', rfl⟩ := hx; exact words_orth hfree hl hl' hm hm'
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) u hu

/-- All words together. -/
private lemma words_dense {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L) :
    (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure = ⊤ := by
  set Z := (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ l, Good Y Ω l → wv Ω l ∈ Z := fun l hl =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  have hinv : ∀ c, ∀ x ∈ Y c, ∀ z ∈ Z, x z ∈ Z := by
    intro c x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨l, hl, rfl⟩
    have gen : ∀ (y : E →L[ℂ] E), y ∈ Y c → ∀ m, Good Y Ω m → (∀ a ∈ m.head?, a.1 ≠ c) →
        y (wv Ω m) ∈ Z := by
      intro y hy m hm hm'
      set t := (starRingEnd ℂ ⟪y Ω, Ω⟫_ℂ)
      have h1 := hmem _ (good_cons (center_mem hy t) (center_zero hΩ y) hm hm')
      have h2 := Z.add_mem h1 (Z.smul_mem t (hmem m hm))
      have h3 : wv Ω ((c, y - t • (1 : E →L[ℂ] E)) :: m) + t • wv Ω m = y (wv Ω m) := by
        simp [wv, sub_mul]
      rwa [h3] at h2
    cases l with
    | nil => exact gen x hx [] good_nil (by simp)
    | cons a m =>
      by_cases hac : a.1 = c
      · obtain ⟨c', y⟩ := a
        simp only at hac
        subst hac
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have := gen (x * y) (mul_mem hx (hl.2 (c', y) (by simp)).1) m hgm
          (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have e : (x * y) (wv Ω m) = x (wv Ω ((c', y) :: m)) := by simp [wv]
        rwa [e] at this
      · exact gen x hx (a :: m) hl (by simpa using hac)
  have hcom : ∀ g ∈ (Y true : Set (E →L[ℂ] E)) ∪ Y false,
      g * Z.starProjection = Z.starProjection * g := by
    rintro g (hg | hg)
    · exact proj_commute Z g (hinv true g hg) (hinv true _ (star_mem hg))
    · exact proj_commute Z g (hinv false g hg) (hinv false _ (star_mem hg))
  have hΩZ : Ω ∈ Z := by
    have h := hmem [] good_nil
    have e : wv Ω [] = Ω := by simp [wv]
    rwa [e] at h
  have hsub : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ (Z : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
      rw [hL]; exact hx
    have h1 := hx' Z.starProjection (fun g hg => hcom g hg)
    have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) h1
    simp only [mul_apply_eq_comp] at h2
    rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
    rw [← h2]
    exact Submodule.starProjection_apply_mem _ _
  rw [eq_top_iff]
  intro ξ _
  exact hZc.closure_subset_iff.mpr hsub (hcyc ξ)


section Trig

private lemma trig_norm {w : E →L[ℂ] E} (hw : w ∈ unitary (E →L[ℂ] E)) (m : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hB : ∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) :
    ‖∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1))‖ ≤ B := by
  haveI hn : IsStarNormal w := ⟨by
    rw [Commute, SemiconjBy, (Unitary.mem_iff.mp hw).1, (Unitary.mem_iff.mp hw).2]⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have e1 : ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1)) =
      cfc (fun z : ℂ => ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1))) w := by
    have h := cfc_sum (R := ℂ) (a := w) (fun l => fun z : ℂ => (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)))
      (Finset.range m) (fun l _ => by fun_prop)
    have h2 : (∑ l ∈ Finset.range m, fun z : ℂ => (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1))) =
        fun z : ℂ => ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)) := by
      funext z; simp
    rw [h2] at h
    rw [h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cfc_smul (R := ℂ) (c l : ℂ) (fun z : ℂ => z ^ (l + 1) + (star z) ^ (l + 1)) w (by fun_prop),
      cfc_add (R := ℂ) (a := w) (fun z : ℂ => z ^ (l + 1)) (fun z : ℂ => (star z) ^ (l + 1)) (by fun_prop)
        (by fun_prop), cfc_pow (R := ℂ) (fun z : ℂ => z) (l + 1) w (by fun_prop),
      cfc_pow (R := ℂ) (fun z : ℂ => star z) (l + 1) w (by fun_prop), cfc_star (fun z : ℂ => z) w,
      cfc_id' ℂ w]
  rw [e1]
  refine norm_cfc_le hB0 fun z hz => ?_
  have hz1 : ‖z‖ = 1 := by
    have := spectrum.subset_circle_of_unitary hw hz
    simpa using this
  have hz2 : z = Complex.exp (z.arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1] at this; simpa using this.symm
  have e2 : ∑ l ∈ Finset.range m, (c l : ℂ) • (z ^ (l + 1) + (star z) ^ (l + 1)) =
      ((∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * z.arg) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : z ^ (l + 1) = Complex.exp ((((l : ℝ) + 1) * z.arg : ℝ) * Complex.I) := by
      conv_lhs => rw [hz2]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : z ^ (l + 1) + (star z) ^ (l + 1) = ((2 * (z ^ (l + 1)).re : ℝ) : ℂ) := by
      rw [← star_pow]; exact Complex.add_conj _
    rw [h4, h3, Complex.exp_ofReal_mul_I_re, smul_eq_mul]
    push_cast; ring
  rw [e2, Complex.norm_real]
  exact hB _

end Trig

/-- Words that start with a letter of `D` orthogonal to `1` and `d`. -/
private def VV (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (d : E →L[ℂ] E) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ x ∈ Y true, ⟪x Ω, Ω⟫_ℂ = 0 ∧ ⟪(d * x) Ω, Ω⟫_ℂ = 0 ∧
    ∃ u ∈ US Y Ω true, ξ = x u}).topologicalClosure

/-- The complement: `u` and `d u`, where `u` does not start with a letter of `D`. -/
private def ZZ (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (d : E →L[ℂ] E) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ u ∈ US Y Ω true, ξ = u ∨ ξ = d u}).topologicalClosure

private lemma Z_orth_V {d : E →L[ℂ] E} (hdD : d ∈ Y true) (hds : star d = d)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {z v : E} (hz : z ∈ ZZ Y Ω d)
    (hv : v ∈ VV Y Ω d) : ⟪z, v⟫_ℂ = 0 := by
  have h1 : VV Y Ω d ≤ (ZZ Y Ω d)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨x, hx, hx0, hx1, u', hu', rfl⟩
    rw [ZZ, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, hu, rfl | rfl⟩ := hy
      · exact U_orth_V hfree hu (mul_U hx hx0 hu')
      · rw [adjL, hds, ← mul_apply_eq_comp]
        exact U_orth_V hfree hu (mul_U (mul_mem hdD hx) hx1 hu')
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) z hz

private lemma Vperp_le_Z {L : StarSubalgebra ℂ (E →L[ℂ] E)} {d : E →L[ℂ] E} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0)
    (hdD : d ∈ Y true) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) :
    (VV Y Ω d)ᗮ ≤ ZZ Y Ω d := by
  intro z hz
  have hZc : IsClosed (ZZ Y Ω d : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (ZZ Y Ω d) := hZc.completeSpace_coe
  set v := (ZZ Y Ω d).starProjection z with hv
  have hvZ : v ∈ ZZ Y Ω d := Submodule.starProjection_apply_mem _ _
  have hZ : ∀ w ∈ ZZ Y Ω d, ⟪z - v, w⟫_ℂ = 0 := fun w hw =>
    Submodule.starProjection_inner_eq_zero z _ hw
  have hV : ∀ w ∈ VV Y Ω d, ⟪z - v, w⟫_ℂ = 0 := fun w hw => by
    rw [inner_sub_left, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hw),
      Z_orth_V hdD hds hfree hvZ hw, sub_zero]
  have hUZ : ∀ u ∈ US Y Ω true, u ∈ ZZ Y Ω d := fun u hu =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, Or.inl rfl⟩)
  have hdUZ : ∀ u ∈ US Y Ω true, d u ∈ ZZ Y Ω d := fun u hu =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, Or.inr rfl⟩)
  have h1 : ∀ w ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure,
      w ∈ (Submodule.span ℂ {z - v})ᗮ := by
    refine fun w hw => Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    by_cases h : ∀ a ∈ l.head?, a.1 ≠ true
    · exact hZ _ (hUZ _ (wv_mem_U hl h))
    · cases l with
      | nil => simp at h
      | cons a m =>
        obtain ⟨b, x⟩ := a
        have hb : b = true := by simpa using h
        subst hb
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have hu := wv_mem_U (c := true) hgm (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have hx := hl.2 (true, x) (by simp)
        simp only at hx
        set u := wv Ω m with hudef
        set t := (starRingEnd ℂ ⟪(d * x) Ω, Ω⟫_ℂ) with ht
        have hin : (x - t • d) u ∈ VV Y Ω d := by
          refine Submodule.le_topologicalClosure _ (Submodule.subset_span
            ⟨x - t • d, sub_mem hx.1 ((Y true).smul_mem hdD t), ?_, ?_, u, hu, rfl⟩)
          · rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
              inner_smul_left, hx.2, hd0]; simp
          · rw [mul_sub, mul_smul_comm, hd2, ContinuousLinearMap.sub_apply, inner_sub_left,
              ContinuousLinearMap.smul_apply, inner_smul_left, one_apply_eq_self, insq, hΩ, ht]
            simp
        have e : wv Ω ((true, x) :: m) = (x - t • d) u + t • d u := by simp [wv, hudef]
        rw [e, inner_add_right, inner_smul_right, hV _ hin, hZ _ (hdUZ u hu)]; simp
  rw [words_dense hΩ hcyc hL] at h1
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (z - v) trivial)
  have h3 : z = v := sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  rw [h3]; exact hvZ

private lemma sum_norm_sq (g : ℕ → E) (q : ℝ) (hg : ∀ i j, ⟪g i, g j⟫_ℂ = if i = j then ((q : ℝ) : ℂ) else 0)
    (m : ℕ) (c : ℕ → ℝ) :
    ⟪∑ l ∈ Finset.range m, (c l : ℂ) • g l, ∑ l ∈ Finset.range m, (c l : ℂ) • g l⟫_ℂ =
      (((∑ l ∈ Finset.range m, c l ^ 2) * q : ℝ) : ℂ) := by
  rw [sum_inner, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, hg, if_pos rfl, Complex.conj_ofReal]; push_cast; ring
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, hg, if_neg (Ne.symm hj)]; simp
  · exact fun h => absurd hi h

private theorem compress {L D A : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {N : ℕ} {e s d : E →L[ℂ] E}
    (hΩ : ‖Ω‖ = 1) (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((D : Set (E →L[ℂ] E)) ∪ A)) = L)
    (hfree : ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0)
    (hN : 2 ≤ N) (heD : e ∈ D) (hep : IsStarProjection e) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ))
    (hsA : s ∈ A) (hss : star s = s) (hs2 : s * s = 1) (hs0 : ⟪s Ω, Ω⟫_ℂ = 0)
    (hdD : d ∈ D) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) (hde : d * e = e)
    (m : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hB : ∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ B) :
    ‖∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * (d * s) ^ (l + 1) * e)‖ ≤
      2 * Real.sqrt (2 / N) * Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) + 2 / N * B := by
  set Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => if c then D else A with hY
  have hfree' : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0 := by
    intro l hl hg
    refine hfree l hl hg.1 fun a ha => ?_
    have h1 := hg.2 a ha
    refine ⟨fun h => ?_, fun h => ?_, h1.2⟩
    · have := h1.1; rw [h] at this; exact this
    · have := h1.1; rw [h] at this; exact this
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hes : star e = e := hep.isSelfAdjoint.star_eq
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hed : e * d = e := by
    have := congrArg star hde
    rwa [star_mul, hes, hds] at this
  set w : E →L[ℂ] E := d * s with hw
  have hws : star w = s * d := by rw [hw, star_mul, hss, hds]
  have hwu1 : star w * w = 1 := by
    rw [hws, hw, mul_assoc, ← mul_assoc d d s, hd2, one_mul, hs2]
  have hwu2 : w * star w = 1 := by
    rw [hws, hw, mul_assoc, ← mul_assoc s s d, hs2, one_mul, hd2]
  have hwu : w ∈ unitary (E →L[ℂ] E) := Unitary.mem_iff.mpr ⟨hwu1, hwu2⟩
  set T : E →L[ℂ] E := ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1) + (star w) ^ (l + 1)) with hT
  have hTB : ‖T‖ ≤ B := trig_norm hwu m c B hB
  have hTs : star T = T := by
    rw [hT, star_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_smul, star_add, star_pow, star_pow, star_star, add_comm]
    congr 1
    exact Complex.conj_ofReal _
  -- corner form
  have hflip : ∀ n : ℕ, e * (star w) ^ n * e = e * w ^ n * e := by
    intro n
    have h1 : ∀ n : ℕ, d * w ^ n * d = (star w) ^ n := by
      intro n
      induction n with
      | zero => simp [hd2]
      | succ n ih =>
        rw [pow_succ, pow_succ, ← ih, hws, hw]
        have : d * (d * s) ^ n * d * (s * d) = d * ((d * s) ^ n * (d * s)) * d := by
          simp only [mul_assoc]
        rw [this]
    rw [← h1 n]
    calc e * (d * w ^ n * d) * e = (e * d) * w ^ n * (d * e) := by simp only [mul_assoc]
      _ = _ := by rw [hed, hde]
  have hcorner : ∑ l ∈ Finset.range m, ((2 * c l : ℝ) : ℂ) • (e * w ^ (l + 1) * e) = e * T * e := by
    rw [hT, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hflip, ← two_smul ℂ, smul_smul]
    congr 1; push_cast; ring
  rw [hcorner]
  -- the two subspaces
  have hdY : d ∈ Y true := hdD
  have heY : e ∈ Y true := heD
  have hsY : s ∈ Y false := hsA
  have hVcl : IsClosed (VV Y Ω d : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (VV Y Ω d) := hVcl.completeSpace_coe
  have hperp := Vperp_le_Z (Y := Y) hΩ hcyc hL hfree' hdY hds hd2 hd0
  have hV1 : ∀ v ∈ VV Y Ω d, v ∈ VS Y Ω true := fun v hv => by
    have := clspan_map (W := VS Y Ω true) (Submodule.isClosed_topologicalClosure _) (1 : E →L[ℂ] E)
      (by rintro _ ⟨x, hx, hx0, -, u, hu, rfl⟩; exact mul_U hx hx0 hu) hv
    simpa using this
  have hV2 : ∀ v ∈ VV Y Ω d, d v ∈ VS Y Ω true := fun v hv =>
    clspan_map (W := VS Y Ω true) (Submodule.isClosed_topologicalClosure _) d
      (by rintro _ ⟨x, hx, -, hx1, u, hu, rfl⟩
          rw [← mul_apply_eq_comp]; exact mul_U (mul_mem hdY hx) hx1 hu) hv
  have hVU : VS Y Ω false ≤ US Y Ω true := V_le_U (by decide)
  have hVU' : VS Y Ω true ≤ US Y Ω false := V_le_U (by decide)
  have hsV : ∀ ζ ∈ VS Y Ω true, s ζ ∈ US Y Ω true := fun ζ hζ =>
    hVU (mul_U (Y := Y) (c := false) hsY hs0 (hVU' hζ))
  have hpowV : ∀ n : ℕ, ∀ v ∈ VS Y Ω true, (w ^ n) v ∈ VS Y Ω true := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ', mul_apply_eq_comp, hw, mul_apply_eq_comp]
      exact mul_U hdY hd0 (hsV _ (ih v hv))
  have horth : ∀ n : ℕ, ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪(w ^ (n + 1)) v, v'⟫_ℂ = 0 := by
    intro n v hv v' hv'
    rw [pow_succ', mul_apply_eq_comp, hw, mul_apply_eq_comp, adjL d, hds]
    exact U_orth_V hfree' (hsV _ (hpowV n v (hV1 v hv))) (hV2 v' hv')
  have horth' : ∀ n : ℕ, ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪((star w) ^ (n + 1)) v, v'⟫_ℂ = 0 := by
    intro n v hv v' hv'
    rw [adjL, star_pow, star_star]
    exact inner_eq_zero_symm.mp (horth n v' hv' v hv)
  have hTV : ∀ v ∈ VV Y Ω d, ∀ v' ∈ VV Y Ω d, ⟪T v, v'⟫_ℂ = 0 := by
    intro v hv v' hv'
    rw [hT, ContinuousLinearMap.sum_apply, sum_inner]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_left, ContinuousLinearMap.add_apply,
      inner_add_left, horth l v hv v' hv', horth' l v hv v' hv']; simp
  have hiso : ∀ n : ℕ, ∀ ξ η, ⟪(w ^ n) ξ, (w ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n ξ η
    have : star (w ^ n) * w ^ n = 1 := (Unitary.mem_iff.mp (pow_mem hwu n)).1
    rw [adjR, ← mul_apply_eq_comp, this, one_apply_eq_self]
  have hiso' : ∀ n : ℕ, ∀ ξ η, ⟪((star w) ^ n) ξ, ((star w) ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n ξ η
    have : star ((star w) ^ n) * (star w) ^ n = 1 :=
      (Unitary.mem_iff.mp (pow_mem (Unitary.star_mem hwu) n)).1
    rw [adjR, ← mul_apply_eq_comp, this, one_apply_eq_self]
  have hgram : ∀ v ∈ VV Y Ω d, ∀ i j : ℕ, ⟪(w ^ (i + 1)) v, (w ^ (j + 1)) v⟫_ℂ =
      if i = j then ((‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro v hv i j
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show i + p + 1 + 1 = (i + 1) + (p + 1) by ring, pow_add w (i + 1),
        mul_apply_eq_comp, hiso]
      exact inner_eq_zero_symm.mp (horth p v hv v hv)
    · subst h; rw [if_pos rfl, hiso, insq]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show j + p + 1 + 1 = (j + 1) + (p + 1) by ring, pow_add w (j + 1),
        mul_apply_eq_comp, hiso]
      exact horth p v hv v hv
  have hgram' : ∀ v ∈ VV Y Ω d, ∀ i j : ℕ, ⟪((star w) ^ (i + 1)) v, ((star w) ^ (j + 1)) v⟫_ℂ =
      if i = j then ((‖v‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro v hv i j
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show i + p + 1 + 1 = (i + 1) + (p + 1) by ring,
        pow_add (star w) (i + 1), mul_apply_eq_comp, hiso']
      exact inner_eq_zero_symm.mp (horth' p v hv v hv)
    · subst h; rw [if_pos rfl, hiso', insq]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), show j + p + 1 + 1 = (j + 1) + (p + 1) by ring,
        pow_add (star w) (j + 1), mul_apply_eq_comp, hiso']
      exact horth' p v hv v hv
  set S := Real.sqrt (∑ l ∈ Finset.range m, 2 * c l ^ 2) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S ^ 2 = ∑ l ∈ Finset.range m, 2 * c l ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)
  have hTn : ∀ v ∈ VV Y Ω d, ‖T v‖ = S * ‖v‖ := by
    intro v hv
    set g := ∑ l ∈ Finset.range m, (c l : ℂ) • (w ^ (l + 1)) v with hg
    set g' := ∑ l ∈ Finset.range m, (c l : ℂ) • ((star w) ^ (l + 1)) v with hg'
    have e1 : T v = g + g' := by
      rw [hT, ContinuousLinearMap.sum_apply, hg, hg', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_add]
    have e2 : ⟪g, g'⟫_ℂ = 0 := by
      rw [hg, hg', sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, adjR, star_pow, star_star, ← mul_apply_eq_comp,
        ← pow_add, show j + 1 + (i + 1) = (j + i + 1) + 1 by ring, horth _ v hv v hv]
      simp
    have h1 := sum_norm_sq _ _ (hgram v hv) m c
    have h2 := sum_norm_sq _ _ (hgram' v hv) m c
    have h3 : ⟪T v, T v⟫_ℂ = (((S * ‖v‖) ^ 2 : ℝ) : ℂ) := by
      rw [e1, inner_add_left, inner_add_right, inner_add_right, e2, inner_eq_zero_symm.mp e2,
        h1, h2, mul_pow, hSS, ← Finset.mul_sum]
      push_cast; ring
    rw [insq] at h3
    have h4 : ‖T v‖ ^ 2 = (S * ‖v‖) ^ 2 := by exact_mod_cast h3
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h4
  -- `e` on the complement
  set r := Real.sqrt (2 / N) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = 2 / N := Real.sq_sqrt (by positivity)
  set b : E →L[ℂ] E := e - (1 / (N : ℂ)) • (1 + d) with hb
  have hconj : (starRingEnd ℂ) (1 / (N : ℂ)) = 1 / (N : ℂ) := by simp
  have hbY : b ∈ Y true :=
    sub_mem heY ((Y true).smul_mem (add_mem (one_mem _) hdY) _)
  have hb0 : ⟪b Ω, Ω⟫_ℂ = 0 := by
    rw [hb, ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
      inner_smul_left, ContinuousLinearMap.add_apply, inner_add_left, one_apply_eq_self, insq, hΩ,
      hd0, heτ, hconj]
    simp
  have hdb : d * b = b := by
    rw [hb, mul_sub, mul_smul_comm, mul_add, hd2, mul_one, hde, add_comm d 1]
  have hbd : b * d = b := by
    rw [hb, sub_mul, smul_mul_assoc, add_mul, hd2, one_mul, hed, add_comm d 1]
  have hbZ : ∀ z ∈ ZZ Y Ω d, b z ∈ VV Y Ω d := by
    intro z hz
    refine clspan_map hVcl b ?_ hz
    have key : ∀ u ∈ US Y Ω true, b u ∈ VV Y Ω d := fun u hu =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨b, hbY, hb0, by rw [hdb]; exact hb0, u, hu, rfl⟩)
    rintro _ ⟨u, hu, rfl | rfl⟩
    · exact key _ hu
    · rw [← mul_apply_eq_comp, hbd]; exact key u hu
  have hdn : ∀ z, ‖d z‖ = ‖z‖ := by
    intro z
    have h1 : ⟪d z, d z⟫_ℂ = ⟪z, z⟫_ℂ := by
      rw [adjR, hds, ← mul_apply_eq_comp, hd2, one_apply_eq_self]
    rw [insq, insq] at h1
    have h2 : ‖d z‖ ^ 2 = ‖z‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  have heZ : ∀ z ∈ ZZ Y Ω d, ‖e z‖ ≤ r * ‖z‖ := by
    intro z hz
    have h1 : ⟪e z, e z⟫_ℂ = ⟪z, e z⟫_ℂ := by
      rw [adjL, hes, ← mul_apply_eq_comp, hee]
    have h2 : e z = b z + (1 / (N : ℂ)) • (z + d z) := by
      rw [hb]; simp
    have h3 : ⟪z, e z⟫_ℂ = 1 / (N : ℂ) * ⟪z, z + d z⟫_ℂ := by
      conv_lhs => rw [h2]
      rw [inner_add_right, Z_orth_V hdY hds hfree' hz (hbZ z hz), zero_add, inner_smul_right]
    have h4 : ‖e z‖ ^ 2 ≤ 1 / N * (‖z‖ * (‖z‖ + ‖z‖)) := by
      have h5 : ‖⟪e z, e z⟫_ℂ‖ = ‖e z‖ ^ 2 := by
        rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [← h5, h1, h3, norm_mul]
      have h6 : ‖(1 / (N : ℂ))‖ = 1 / N := by simp
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_add_le _ _).trans (by rw [hdn])
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hrr]
    refine h4.trans (le_of_eq ?_); ring
  have hen : ∀ ξ, ‖e ξ‖ ≤ ‖ξ‖ := by
    intro ξ
    have h1 : ⟪e ξ, e ξ⟫_ℂ = ⟪ξ, e ξ⟫_ℂ := by
      rw [adjL, hes, ← mul_apply_eq_comp, hee]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) ξ (e ξ)
    rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg ξ]
  -- splitting of `e ξ`
  have hsplit : ∀ ξ, ∃ a0 a1 : E, e ξ = a0 + a1 ∧ a1 ∈ VV Y Ω d ∧ ‖a0‖ ≤ r * ‖ξ‖ ∧ ‖a1‖ ≤ ‖ξ‖ := by
    intro ξ
    set a1 := (VV Y Ω d).starProjection (e ξ) with ha1
    have hm1 : a1 ∈ VV Y Ω d := Submodule.starProjection_apply_mem _ _
    have hort : ∀ v ∈ VV Y Ω d, ⟪e ξ - a1, v⟫_ℂ = 0 := fun v hv =>
      Submodule.starProjection_inner_eq_zero _ _ hv
    have hm0 : e ξ - a1 ∈ ZZ Y Ω d := hperp ((Submodule.mem_orthogonal _ _).mpr fun v hv =>
      inner_eq_zero_symm.mp (hort v hv))
    refine ⟨e ξ - a1, a1, by abel, hm1, ?_, ?_⟩
    · set a0 := e ξ - a1 with ha0
      have h1 : ⟪a0, a0⟫_ℂ = ⟪e a0, ξ⟫_ℂ := by
        conv_lhs => rw [ha0]
        rw [← ha0, ha0, inner_sub_right, hort a1 hm1, sub_zero, ← ha0, adjL e, hes]
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (e a0) ξ
      rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
      have h3 := heZ a0 hm0
      by_contra h
      push_neg at h
      have h4 : 0 < ‖a0‖ := lt_of_le_of_lt (by positivity) h
      have h5 : ‖e a0‖ * ‖ξ‖ ≤ r * ‖a0‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      nlinarith
    · exact ((VV Y Ω d).norm_starProjection_apply_le _).trans (hen ξ)
  set K := 2 * r * S + 2 / N * B with hK
  have hK0 : 0 ≤ K := by positivity
  have hbil : ∀ ξ η, ‖⟪T (e ξ), e η⟫_ℂ‖ ≤ K * (‖ξ‖ * ‖η‖) := by
    intro ξ η
    obtain ⟨a0, a1, ha, ha1, han0, han1⟩ := hsplit ξ
    obtain ⟨b0, b1, hb', hb1, hbn0, hbn1⟩ := hsplit η
    have e1 : ⟪T (e ξ), e η⟫_ℂ = ⟪T a0, b0⟫_ℂ + ⟪a0, T b1⟫_ℂ + ⟪T a1, b0⟫_ℂ := by
      rw [ha, hb', map_add, inner_add_left, inner_add_right, inner_add_right, hTV a1 ha1 b1 hb1,
        adjR T a0 b1, hTs]
      ring
    have h1 : ‖⟪T a0, b0⟫_ℂ‖ ≤ (B * (r * ‖ξ‖)) * (r * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hbn0 (norm_nonneg _) (by positivity))
      exact (T.le_opNorm _).trans (mul_le_mul hTB han0 (norm_nonneg _) hB0)
    have h2 : ‖⟪a0, T b1⟫_ℂ‖ ≤ (r * ‖ξ‖) * (S * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul han0 ?_ (norm_nonneg _) (by positivity))
      rw [hTn b1 hb1]; exact mul_le_mul_of_nonneg_left hbn1 hS0
    have h3 : ‖⟪T a1, b0⟫_ℂ‖ ≤ (S * ‖ξ‖) * (r * ‖η‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ hbn0 (norm_nonneg _) (by positivity))
      rw [hTn a1 ha1]; exact mul_le_mul_of_nonneg_left han1 hS0
    rw [e1]
    refine (norm_add₃_le).trans ((add_le_add_three h1 h2 h3).trans (le_of_eq ?_))
    rw [hK, ← hrr]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun ξ => ?_
  set x := (e * T * e) ξ with hx
  have h1 : ⟪x, x⟫_ℂ = ⟪T (e ξ), e x⟫_ℂ := by
    conv_lhs => rw [hx, mul_apply_eq_comp, mul_apply_eq_comp, adjL e, hes]
    rfl
  have h2 := hbil ξ x
  rw [← h1, insq, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  by_contra h
  push_neg at h
  have h4 : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) h
  nlinarith

end Kit

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem result : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2
  intro E _ _ _ L D A F Ω N e s d hΩ _ hcyc hL _ _ _ _ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde m c B hB
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2.compress hΩ hcyc hL hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde m c B hB

end Child1

namespace Child2

/-!
Entries of the corner words on the alternating words of a free pair, by reduced-word geometry only.
Follows formula (32) of the preprint `Kadison's similarity theorem through uniform derivation estimates`
(OpenAI, 23 September 2026), without the conditional expectations used there.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

section Kit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma adjL (x : E →L[ℂ] E) (ξ η : E) : ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma adjR (x : E →L[ℂ] E) (ξ η : E) : ⟪ξ, x η⟫_ℂ = ⟪(star x) ξ, η⟫_ℂ := by
  rw [adjL, star_star]

/-- A closed subspace that is invariant under `g` and `star g` has a projection that commutes with `g`. -/
private lemma proj_commute (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (g : E →L[ℂ] E)
    (h1 : ∀ z ∈ Z, g z ∈ Z) (h2 : ∀ z ∈ Z, (star g) z ∈ Z) :
    g * Z.starProjection = Z.starProjection * g := by
  ext ξ
  change g (Z.starProjection ξ) = Z.starProjection (g ξ)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, adjL]
    exact Submodule.starProjection_inner_eq_zero ξ _ (h2 w hw)

private lemma insq (ξ : E) : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Alternating words of centered letters. -/
private def Good (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (l : List (Bool × (E →L[ℂ] E))) :
    Prop :=
  l.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ a ∈ l, a.2 ∈ Y a.1 ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0

private def wv (Ω : E) (l : List (Bool × (E →L[ℂ] E))) : E := (l.map Prod.snd).prod Ω

/-- Closed span of the words that do not start with a letter of colour `c`. -/
private def US (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∀ a ∈ l.head?, a.1 ≠ c) ∧ ξ = wv Ω l}).topologicalClosure

/-- Closed span of the words that start with a letter of colour `c`. -/
private def VS (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∃ a ∈ l.head?, a.1 = c) ∧ ξ = wv Ω l}).topologicalClosure

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

private lemma clspan_map {S : Set E} {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (x : E →L[ℂ] E)
    (h : ∀ ξ ∈ S, x ξ ∈ W) {ξ : E} (hξ : ξ ∈ (Submodule.span ℂ S).topologicalClosure) : x ξ ∈ W := by
  have h1 : Submodule.span ℂ S ≤ W.comap (x : E →ₗ[ℂ] E) := Submodule.span_le.mpr h
  have h2 : IsClosed ((W.comap (x : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    hW.preimage x.continuous
  exact Submodule.topologicalClosure_minimal _ h1 h2 hξ

private lemma wv_mem_U {c : Bool} {l} (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) :
    wv Ω l ∈ US Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma wv_mem_V {c : Bool} {l} (h : Good Y Ω l) (h' : ∃ a ∈ l.head?, a.1 = c) :
    wv Ω l ∈ VS Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma good_nil : Good Y Ω [] := ⟨List.isChain_nil, by simp⟩

private lemma vac_mem_U (c : Bool) : Ω ∈ US Y Ω c := by
  have h := wv_mem_U (Y := Y) (Ω := Ω) (c := c) (l := []) good_nil (by simp)
  have e : wv Ω [] = Ω := by simp [wv]
  rwa [e] at h

private lemma good_cons {c : Bool} {x : E →L[ℂ] E} {l} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0)
    (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) : Good Y Ω ((c, x) :: l) := by
  refine ⟨List.isChain_cons.mpr ⟨fun a ha => (h' a ha).symm, h.1⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hx, h0⟩
  · exact h.2 a ha

private lemma mul_U {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0) {u : E}
    (hu : u ∈ US Y Ω c) : x u ∈ VS Y Ω c := by
  refine clspan_map (Submodule.isClosed_topologicalClosure _) x ?_ hu
  rintro _ ⟨l, hl, hl', rfl⟩
  have h := wv_mem_V (good_cons hx h0 hl hl') ⟨(c, x), by simp, rfl⟩
  have e : wv Ω ((c, x) :: l) = x (wv Ω l) := by simp [wv]
  rwa [e] at h

private lemma V_le_U {c c' : Bool} (h : c ≠ c') : VS Y Ω c ≤ US Y Ω c' := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨l, hl, ⟨a, ha, hac⟩, rfl⟩
  refine ⟨l, hl, ?_, rfl⟩
  intro b hb
  have : a = b := Option.mem_unique ha hb
  rw [← this, hac]; exact h

private lemma center_zero (hΩ : ‖Ω‖ = 1) (x : E →L[ℂ] E) :
    ⟪(x - (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) • (1 : E →L[ℂ] E)) Ω, Ω⟫_ℂ = 0 := by
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, insq, hΩ]
  simp

private lemma center_mem {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (t : ℂ) :
    x - t • (1 : E →L[ℂ] E) ∈ Y c :=
  sub_mem hx ((Y c).smul_mem (one_mem _) t)

private lemma wv_star (l : List (Bool × (E →L[ℂ] E))) :
    ((l.map fun a => (a.1, star a.2)).reverse.map Prod.snd).prod = star (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.prod_cons,
      star_mul, List.map_nil, List.prod_nil, mul_one]
    rw [ih]

private lemma words_orth (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {l m} (hl : Good Y Ω l) (hl' : ∀ a ∈ l.head?, a.1 ≠ c) (hm : Good Y Ω m)
    (hm' : ∃ a ∈ m.head?, a.1 = c) : ⟪wv Ω l, wv Ω m⟫_ℂ = 0 := by
  have key := hfree ((m.map fun a => (a.1, star a.2)).reverse ++ l) ?_ ⟨?_, ?_⟩
  · unfold wv at key ⊢
    rw [List.map_append, List.prod_append, wv_star, mul_apply_eq_comp, adjL, star_star] at key
    exact key
  · obtain ⟨a, ha, -⟩ := hm'
    intro h
    have h2 := (List.append_eq_nil_iff.mp h).1
    simp only [List.reverse_eq_nil_iff, List.map_eq_nil_iff] at h2
    subst h2; simp at ha
  · rw [List.isChain_append]
    refine ⟨?_, hl.1, ?_⟩
    · rw [List.isChain_reverse, List.isChain_map]
      exact hm.1.imp fun a b h => h.symm
    · intro x hx y hy
      obtain ⟨a, ha, hac⟩ := hm'
      rw [List.getLast?_reverse, List.head?_map] at hx
      rw [Option.mem_def] at ha
      rw [ha] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      rw [← hx]
      change a.1 ≠ y.1
      rw [hac]; exact (hl' y hy).symm
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      refine ⟨star_mem (hm.2 b hb).1, ?_⟩
      change ⟪(star b.2) Ω, Ω⟫_ℂ = 0
      rw [adjL, star_star]
      exact inner_eq_zero_symm.mp (hm.2 b hb).2
    · exact hl.2 a ha

private lemma U_orth_V (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {u v : E} (hu : u ∈ US Y Ω c) (hv : v ∈ VS Y Ω c) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : VS Y Ω c ≤ (US Y Ω c)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨m, hm, hm', rfl⟩
    rw [US, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨l, hl, hl', rfl⟩ := hx; exact words_orth hfree hl hl' hm hm'
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) u hu

/-- All words together. -/
private lemma words_dense {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L) :
    (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure = ⊤ := by
  set Z := (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ l, Good Y Ω l → wv Ω l ∈ Z := fun l hl =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  have hinv : ∀ c, ∀ x ∈ Y c, ∀ z ∈ Z, x z ∈ Z := by
    intro c x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨l, hl, rfl⟩
    have gen : ∀ (y : E →L[ℂ] E), y ∈ Y c → ∀ m, Good Y Ω m → (∀ a ∈ m.head?, a.1 ≠ c) →
        y (wv Ω m) ∈ Z := by
      intro y hy m hm hm'
      set t := (starRingEnd ℂ ⟪y Ω, Ω⟫_ℂ)
      have h1 := hmem _ (good_cons (center_mem hy t) (center_zero hΩ y) hm hm')
      have h2 := Z.add_mem h1 (Z.smul_mem t (hmem m hm))
      have h3 : wv Ω ((c, y - t • (1 : E →L[ℂ] E)) :: m) + t • wv Ω m = y (wv Ω m) := by
        simp [wv, sub_mul]
      rwa [h3] at h2
    cases l with
    | nil => exact gen x hx [] good_nil (by simp)
    | cons a m =>
      by_cases hac : a.1 = c
      · obtain ⟨c', y⟩ := a
        simp only at hac
        subst hac
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have := gen (x * y) (mul_mem hx (hl.2 (c', y) (by simp)).1) m hgm
          (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have e : (x * y) (wv Ω m) = x (wv Ω ((c', y) :: m)) := by simp [wv]
        rwa [e] at this
      · exact gen x hx (a :: m) hl (by simpa using hac)
  have hcom : ∀ g ∈ (Y true : Set (E →L[ℂ] E)) ∪ Y false,
      g * Z.starProjection = Z.starProjection * g := by
    rintro g (hg | hg)
    · exact proj_commute Z g (hinv true g hg) (hinv true _ (star_mem hg))
    · exact proj_commute Z g (hinv false g hg) (hinv false _ (star_mem hg))
  have hΩZ : Ω ∈ Z := by
    have h := hmem [] good_nil
    have e : wv Ω [] = Ω := by simp [wv]
    rwa [e] at h
  have hsub : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ (Z : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
      rw [hL]; exact hx
    have h1 := hx' Z.starProjection (fun g hg => hcom g hg)
    have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) h1
    simp only [mul_apply_eq_comp] at h2
    rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
    rw [← h2]
    exact Submodule.starProjection_apply_mem _ _
  rw [eq_top_iff]
  intro ξ _
  exact hZc.closure_subset_iff.mpr hsub (hcyc ξ)

private lemma Uperp_le_V {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) (c : Bool) :
    (US Y Ω c)ᗮ ≤ VS Y Ω c := by
  intro z hz
  have hVc : IsClosed (VS Y Ω c : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (VS Y Ω c) := hVc.completeSpace_coe
  set v := (VS Y Ω c).starProjection z with hv
  have hvV : v ∈ VS Y Ω c := Submodule.starProjection_apply_mem _ _
  have h1 : ∀ w ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure,
      w ∈ (Submodule.span ℂ {z - v})ᗮ := by
    refine fun w hw => Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    by_cases h : ∃ a ∈ l.head?, a.1 = c
    · exact Submodule.starProjection_inner_eq_zero z _ (wv_mem_V hl h)
    · push_neg at h
      have hu := wv_mem_U hl h
      rw [inner_sub_left, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hu),
        inner_eq_zero_symm.mp (U_orth_V hfree hu hvV), sub_zero]
  rw [words_dense hΩ hcyc hL] at h1
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (z - v) trivial)
  have h3 : z = v := sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  rw [h3]; exact hvV

/-- Slicing: a letter of colour `c` acts on `US c` by its trace, up to orthogonal terms. -/
private lemma slice (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u w : E} (hu : u ∈ US Y Ω c) (hw : w ∈ US Y Ω c) :
    ⟪x u, w⟫_ℂ = ⟪x Ω, Ω⟫_ℂ * ⟪u, w⟫_ℂ := by
  set t := (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) with ht
  have h1 := mul_U (center_mem hx t) (center_zero hΩ x) hu
  have h2 := inner_eq_zero_symm.mp (U_orth_V hfree hw h1)
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, sub_eq_zero] at h2
  rw [h2, ht, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma slice_norm (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u : E} (hu : u ∈ US Y Ω c) : ‖x u‖ = ‖x Ω‖ * ‖u‖ := by
  have h1 := slice hΩ hfree (mul_mem (star_mem hx) hx) hu hu
  rw [mul_apply_eq_comp, mul_apply_eq_comp, adjL (star x), adjL (star x), star_star, insq,
    insq, insq] at h1
  have h2 : ‖x u‖ ^ 2 = ‖x Ω‖ ^ 2 * ‖u‖ ^ 2 := by exact_mod_cast h1
  rw [← mul_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- Bessel inequality for the vacuum slices of an orthonormal family of letters. -/
private lemma slice_bessel (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {ι : Type} [Fintype ι]
    [DecidableEq ι] (x : ι → E →L[ℂ] E) (hx : ∀ i, x i ∈ Y c)
    (ho : ∀ i j, ⟪(x j * star (x i)) Ω, Ω⟫_ℂ = if i = j then 1 else 0) (y : E)
    (z : ι → E) (hz : ∀ i, z i ∈ US Y Ω c) (hzz : ∀ i, ⟪z i, x i y⟫_ℂ = ⟪z i, z i⟫_ℂ) :
    ∑ i, ‖z i‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set w := ∑ i, (star (x i)) (z i) with hw
  have h1 : ⟪w, y⟫_ℂ = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjL, star_star, hzz, insq]
  have h2 : ⟪w, w⟫_ℂ = ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hw, sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [adjR, star_star, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (hx i) (star_mem (hx i)))
        (hz i) (hz i), ho, if_pos rfl, one_mul, insq]
    · intro j _ hj
      rw [adjR, star_star, ← mul_apply_eq_comp, slice hΩ hfree (mul_mem (hx j) (star_mem (hx i)))
        (hz i) (hz j), ho, if_neg (Ne.symm hj), zero_mul]
    · simp
  rw [insq] at h2
  have h3 : ‖w‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by exact_mod_cast h2
  have h4 := norm_inner_le_norm (𝕜 := ℂ) w y
  have h5 : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  rw [h1, Complex.norm_real, Real.norm_of_nonneg h5] at h4
  rw [← h3] at h4 ⊢
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; nlinarith [sq_nonneg ‖y‖]
  · have : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    have : ‖w‖ ≤ ‖y‖ := by nlinarith
    gcongr

private lemma norm_sum_orth (R : ℕ → E) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ k, ‖R k‖ ^ 2 ≤ C ^ 2 / N) (hN : 0 < N)
    (ho : ∀ j k, j ≠ k → ⟪R j, R k⟫_ℂ = 0) : ‖∑ k ∈ Finset.range N, R k‖ ≤ C := by
  have h1 : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, R k‖ ^ 2 ≤ n * (C ^ 2 / N) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 : ⟪∑ k ∈ Finset.range n, R k, R n⟫_ℂ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun k hk => ho k n (by have := Finset.mem_range.mp hk; omega)
      have h2 := norm_add_sq (𝕜 := ℂ) (∑ k ∈ Finset.range n, R k) (R n)
      rw [h0] at h2
      simp only [map_zero, mul_zero, add_zero] at h2
      rw [h2]
      push_cast
      nlinarith [hR n]
  have h2 := h1 N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mul_div_cancel₀ _ hN'.ne'] at h2
  exact (sq_le_sq₀ (norm_nonneg _) hC).mp h2

private theorem entries {D A : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {N : ℕ} {e s d : E →L[ℂ] E}
    (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l : List (Bool × (E →L[ℂ] E)), l ≠ [] → l.IsChain (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, (a.1 = true → a.2 ∈ D) ∧ (a.1 = false → a.2 ∈ A) ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0) →
      ⟪(l.map Prod.snd).prod Ω, Ω⟫_ℂ = 0)
    (hN : 2 ≤ N) (heD : e ∈ D) (hep : IsStarProjection e) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ))
    (hsA : s ∈ A) (hss : star s = s) (hs2 : s * s = 1) (hs0 : ⟪s Ω, Ω⟫_ℂ = 0)
    (hdD : d ∈ D) (hds : star d = d) (hd2 : d * d = 1) (hd0 : ⟪d Ω, Ω⟫_ℂ = 0) (hde : d * e = e) :
    (∀ a ∈ A, ‖(∑ k ∈ Finset.range N, e * (s * d) ^ k) (a Ω)‖ ≤ ‖a Ω‖) ∧
      ∀ (l j k : ℕ), ∀ a ∈ A, ∀ b ∈ A,
        ⟪(e * (d * s) ^ (l + 1) * e) ((e * (s * d) ^ k) (a Ω)), (e * (s * d) ^ j) (b Ω)⟫_ℂ =
          1 / (N : ℂ) ^ 2 * ((if j = k + (l + 1) ∨ k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
            (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ) := by
  set Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => if c then D else A with hY
  have hfree' : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0 := by
    intro l hl hg
    refine hfree l hl hg.1 fun a ha => ?_
    have h1 := hg.2 a ha
    refine ⟨fun h => ?_, fun h => ?_, h1.2⟩
    · have := h1.1; rw [h] at this; exact this
    · have := h1.1; rw [h] at this; exact this
  have hVU : VS Y Ω false ≤ US Y Ω true := V_le_U (by decide)
  have hVU' : VS Y Ω true ≤ US Y Ω false := V_le_U (by decide)
  have hbase : ∀ v ∈ A, v Ω ∈ US Y Ω true := by
    intro v hv
    set c := (starRingEnd ℂ ⟪v Ω, Ω⟫_ℂ)
    have h2 : (v - c • (1 : E →L[ℂ] E)) Ω ∈ VS Y Ω false :=
      mul_U (center_mem (Y := Y) (c := false) hv c) (center_zero hΩ v) (vac_mem_U _)
    have h3 : v Ω = (v - c • (1 : E →L[ℂ] E)) Ω + c • Ω := by simp
    rw [h3]
    exact Submodule.add_mem _ (hVU h2) (Submodule.smul_mem _ _ (vac_mem_U _))
  have hdU : ∀ ζ ∈ US Y Ω true, d ζ ∈ VS Y Ω true := fun ζ hζ =>
    mul_U (Y := Y) (c := true) hdD hd0 hζ
  have hsV : ∀ ζ ∈ VS Y Ω true, s ζ ∈ US Y Ω true := fun ζ hζ =>
    hVU (mul_U (Y := Y) (c := false) hsA hs0 (hVU' hζ))
  set u : E →L[ℂ] E := s * d with hu
  have hpow : ∀ n, ∀ ζ ∈ US Y Ω true, (u ^ n) ζ ∈ US Y Ω true := by
    intro n
    induction n with
    | zero => intro ζ hζ; simpa using hζ
    | succ n ih =>
      intro ζ hζ
      rw [pow_succ', mul_apply_eq_comp]
      exact hsV _ (hdU _ (ih ζ hζ))
  have huinv : d * s * u = 1 := by
    rw [hu, mul_assoc, ← mul_assoc s s d, hs2, one_mul, hd2]
  have huiso : ∀ n, ∀ ξ η, ⟪(u ^ n) ξ, (u ^ n) η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro n
    induction n with
    | zero => intro ξ η; simp
    | succ n ih =>
      intro ξ η
      have hp : ∀ ζ, (u ^ (n + 1)) ζ = (u ^ n) (u ζ) := fun ζ => by rw [pow_succ]; rfl
      rw [hp, hp, ih, adjL, ← mul_apply_eq_comp]
      have : star u * u = 1 := by rw [hu, star_mul, hss, hds, ← hu, huinv]
      rw [this, one_apply_eq_self]
  -- words that start with `s d` or `s V` are orthogonal to the base
  have horth : ∀ ζ ∈ VS Y Ω true, ∀ b ∈ A, ⟪s ζ, b Ω⟫_ℂ = 0 := by
    intro ζ hζ b hb
    rw [adjL, hss]
    exact inner_eq_zero_symm.mp (U_orth_V hfree' (hbase (s * b) (mul_mem hsA hb)) hζ)
  have hoff : ∀ n, ∀ ζ ∈ VS Y Ω true, ∀ b ∈ A, ⟪(u ^ n) (s ζ), b Ω⟫_ℂ = 0 := by
    intro n ζ hζ b hb
    cases n with
    | zero => simpa using horth ζ hζ b hb
    | succ n =>
      rw [pow_succ', mul_apply_eq_comp]
      exact horth _ (hdU _ (hpow n _ (hsV _ hζ))) b hb
  have hoff' : ∀ n, ∀ a ∈ A, ∀ b ∈ A, ⟪(u ^ (n + 1)) (a Ω), b Ω⟫_ℂ = 0 := by
    intro n a ha b hb
    rw [pow_succ', mul_apply_eq_comp]
    exact horth _ (hdU _ (hpow n _ (hbase a ha))) b hb
  have hin : ∀ k j, ∀ a ∈ A, ∀ b ∈ A, ⟪(u ^ k) (a Ω), (u ^ j) (b Ω)⟫_ℂ =
      if k = j then ⟪a Ω, b Ω⟫_ℂ else 0 := by
    intro k j a ha b hb
    rcases lt_trichotomy k j with h | h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), add_assoc, pow_add, mul_apply_eq_comp, huiso]
      exact inner_eq_zero_symm.mp (hoff' p b hb a ha)
    · rw [if_pos h, h, huiso]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega), add_assoc, pow_add, mul_apply_eq_comp, huiso]
      exact hoff' p a ha b hb
  have hes : star e = e := hep.isSelfAdjoint.star_eq
  have hee : e * e = e := hep.isIdempotentElem.eq
  have hee' : ∀ ξ, e (e ξ) = e ξ := fun ξ => by rw [← mul_apply_eq_comp, hee]
  have hed : e * d = e := by
    have := congrArg star hde
    rwa [star_mul, hes, hds] at this
  set τ : ℂ := 1 / (N : ℂ) with hτ
  have hsl : ∀ ζ ∈ US Y Ω true, ∀ ζ' ∈ US Y Ω true, ⟪e ζ, ζ'⟫_ℂ = τ * ⟪ζ, ζ'⟫_ℂ := by
    intro ζ hζ ζ' hζ'
    rw [slice (Y := Y) (c := true) hΩ hfree' heD hζ hζ', heτ]
  have hτr : (starRingEnd ℂ) τ = τ := by rw [hτ]; simp
  have hein : ∀ ζ ∈ US Y Ω true, ∀ ζ' ∈ US Y Ω true, ⟪e ζ, e ζ'⟫_ℂ = τ * ⟪ζ, ζ'⟫_ℂ := by
    intro ζ hζ ζ' hζ'
    rw [adjR, hes, hee', hsl ζ hζ ζ' hζ']
  constructor
  · intro a ha
    rw [ContinuousLinearMap.sum_apply]
    refine norm_sum_orth _ N _ (norm_nonneg _) (fun k => ?_) (by omega) fun j k hjk => ?_
    · have h1 := hein _ (hpow k _ (hbase a ha)) _ (hpow k _ (hbase a ha))
      rw [huiso, insq, insq] at h1
      have h2 : ((‖e ((u ^ k) (a Ω))‖ ^ 2 : ℝ) : ℂ) = ((‖a Ω‖ ^ 2 / N : ℝ) : ℂ) := by
        rw [h1, hτ]; push_cast; ring
      exact (Complex.ofReal_injective h2).le
    · change ⟪e ((u ^ j) (a Ω)), e ((u ^ k) (a Ω))⟫_ℂ = 0
      rw [hein _ (hpow j _ (hbase a ha)) _ (hpow k _ (hbase a ha)), hin j k a ha a ha, if_neg hjk,
        mul_zero]
  intro l j k a ha b hb
  set X := (u ^ k) (a Ω) with hX
  set Z := (u ^ j) (b Ω) with hZ
  have hXU : X ∈ US Y Ω true := hpow k _ (hbase a ha)
  have hZU : Z ∈ US Y Ω true := hpow j _ (hbase b hb)
  -- `(d s)^(l+1) = d (s d)^l s`
  have hw : ∀ n : ℕ, (d * s) ^ (n + 1) = d * (u ^ n * s) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ih, pow_succ', hu]; simp only [mul_assoc]
  have hwu : ∀ n : ℕ, (d * s) ^ n * u ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (d * s) u, huinv, one_mul, ih]
  set e₀ : E →L[ℂ] E := e - τ • (1 : E →L[ℂ] E) with he₀
  have he₀D : e₀ ∈ D := sub_mem heD (D.smul_mem (one_mem _) τ)
  have he₀0 : ⟪e₀ Ω, Ω⟫_ℂ = 0 := by
    have := center_zero hΩ e
    rwa [heτ, hτr] at this
  have he₀X : e₀ X ∈ VS Y Ω true := mul_U (Y := Y) (c := true) he₀D he₀0 hXU
  have hsplit : e X = e₀ X + τ • X := by simp [he₀]
  have hL : ⟪(e * (d * s) ^ (l + 1) * e) ((e * u ^ k) (a Ω)), (e * u ^ j) (b Ω)⟫_ℂ =
      ⟪e (((d * s) ^ (l + 1)) (e₀ X)), Z⟫_ℂ + τ * ⟪e (((d * s) ^ (l + 1)) X), Z⟫_ℂ := by
    have h1 : (e * (d * s) ^ (l + 1) * e) ((e * u ^ k) (a Ω)) = e (((d * s) ^ (l + 1)) (e X)) := by
      change e (((d * s) ^ (l + 1)) (e (e X))) = _
      rw [hee']
    have h2 : (e * u ^ j) (b Ω) = e Z := rfl
    rw [h1, h2, adjR e, hes, hee', hsplit, map_add, map_add, map_smul, map_smul, inner_add_left,
      inner_smul_left, hτr]
  have hedξ : ∀ ξ, e (d ξ) = e ξ := fun ξ => by rw [← mul_apply_eq_comp, hed]
  -- the part with the centered endpoint
  have hA : ⟪e (((d * s) ^ (l + 1)) (e₀ X)), Z⟫_ℂ =
      τ ^ 2 * ((if j = k + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ) := by
    have h1 : e (((d * s) ^ (l + 1)) (e₀ X)) = e ((u ^ l) (s (e₀ X))) := by
      rw [hw]; exact hedξ _
    rw [h1, hsl _ (hpow l _ (hsV _ he₀X)) _ hZU]
    rcases lt_or_ge l j with h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h2 : Z = (u ^ l) (s (d ((u ^ p) (b Ω)))) := by
        rw [hZ, add_assoc, pow_add, pow_succ']; rfl
      have h3 : ⟪e₀ X, d ((u ^ p) (b Ω))⟫_ℂ = τ * ⟪X, (u ^ p) (b Ω)⟫_ℂ := by
        rw [adjR, hds, ← mul_apply_eq_comp,
          slice (Y := Y) (c := true) hΩ hfree' (mul_mem hdD he₀D) hXU (hpow p _ (hbase b hb))]
        congr 1
        have h4 : d * e₀ = e - τ • d := by rw [he₀, mul_sub, hde, mul_smul_comm, mul_one]
        rw [h4, ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
          inner_smul_left, hd0, heτ, mul_zero, sub_zero]
      rw [h2, huiso, adjR s, hss, ← mul_apply_eq_comp s s, hs2, one_apply_eq_self, h3, hX,
        hin k p a ha b hb]
      by_cases hkp : k = p
      · rw [if_pos hkp, if_pos (by omega)]; ring
      · rw [if_neg hkp, if_neg (by omega)]; ring
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hZ, pow_add, mul_apply_eq_comp, huiso, hoff p _ he₀X b hb, if_neg (by omega)]
      ring
  have hB : ⟪e (((d * s) ^ (l + 1)) X), Z⟫_ℂ =
      τ * ((if k = j + (l + 1) then 1 else 0) * ⟪a Ω, b Ω⟫_ℂ +
        (if l = j + k then 1 else 0) * ⟪(s * a) Ω, b Ω⟫_ℂ) := by
    rcases lt_or_ge l k with h | h
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h
      have h2 : ((d * s) ^ (l + 1)) X = (u ^ p) (a Ω) := by
        rw [hX, show l + p + 1 = (l + 1) + p by ring, pow_add u (l + 1) p, mul_apply_eq_comp,
          ← mul_apply_eq_comp ((d * s) ^ (l + 1)), hwu, one_apply_eq_self]
      rw [h2, hsl _ (hpow p _ (hbase a ha)) _ hZU, hZ, hin p j a ha b hb,
        if_neg (by omega : ¬ l = j + (l + p + 1))]
      by_cases hpj : p = j
      · rw [if_pos hpj, if_pos (by omega)]; ring
      · rw [if_neg hpj, if_neg (by omega)]; ring
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
      have h2 : ((d * s) ^ (k + p + 1)) X = d ((u ^ p) ((s * a) Ω)) := by
        rw [hX, show k + p + 1 = (p + 1) + k by ring, pow_add (d * s) (p + 1) k, mul_apply_eq_comp,
          ← mul_apply_eq_comp ((d * s) ^ k), hwu, one_apply_eq_self, hw]
        rfl
      have hsa : s * a ∈ A := mul_mem hsA ha
      rw [h2, hedξ, hsl _ (hpow p _ (hbase _ hsa)) _ hZU, hZ, hin p j _ hsa b hb,
        if_neg (by omega : ¬ k = j + (k + p + 1))]
      by_cases hpj : p = j
      · rw [if_pos hpj, if_pos (by omega)]; ring
      · rw [if_neg hpj, if_neg (by omega)]; ring
  rw [hL, hA, hB]
  have hN2 : 1 / (N : ℂ) ^ 2 = τ ^ 2 := by rw [hτ, div_pow, one_pow]
  rw [hN2]
  by_cases h1 : j = k + (l + 1)
  · rw [if_pos h1, if_neg (by omega : ¬ k = j + (l + 1)), if_pos (Or.inl h1)]; ring
  · by_cases h2 : k = j + (l + 1)
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)]; ring
    · rw [if_neg h1, if_neg h2, if_neg (not_or.mpr ⟨h1, h2⟩)]; ring

end Kit

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem result : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3
  intro E _ _ _ L D A F Ω N e s d hΩ _ _ _ _ _ _ _ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3.entries hΩ hfree hN heD hep heτ hsA hss hs2 hs0 hdD hds hd2 hd0 hde

end Child2

namespace Child3

/-!
Fejer means of the centered indicator function of a short arc. The sup bound uses the monotone primitive
of the Fejer kernel, and the square sum bound is a telescoping estimate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4

open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

private lemma fejer_nonneg (m : ℕ) (t : ℝ) :
    (m : ℝ) + ∑ l ∈ Finset.range m, 2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) =
      (∑ j ∈ Finset.range m, Real.cos ((j : ℝ) * t)) ^ 2 +
        (∑ j ∈ Finset.range m, Real.sin ((j : ℝ) * t)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ l ∈ Finset.range m, Real.cos (((l : ℝ) + 1) * t) =
        ∑ j ∈ Finset.range m, (Real.cos ((j : ℝ) * t) * Real.cos ((m : ℝ) * t) +
          Real.sin ((j : ℝ) * t) * Real.sin ((m : ℝ) * t)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have e1 : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [e1, show ((m : ℝ) - 1 - j + 1) * t = (m : ℝ) * t - (j : ℝ) * t by ring, Real.cos_sub]
      ring
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h1
    have h2 := Real.sin_sq_add_cos_sq ((m : ℝ) * t)
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j : ℕ => Real.cos ((j : ℝ) * t)),
      Finset.sum_range_succ (fun j : ℕ => Real.sin ((j : ℝ) * t))]
    have h3 : ∑ l ∈ Finset.range m,
        2 * (((m + 1 : ℕ) : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) =
        ∑ l ∈ Finset.range m, 2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t) +
          2 * ∑ l ∈ Finset.range m, Real.cos (((l : ℝ) + 1) * t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast; ring
    rw [h3, h1]
    push_cast
    linear_combination ih + (-1 : ℝ) * h2

private lemma fejer_sup (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (θ : ℝ) :
    |∑ l ∈ Finset.range m, 2 * ((1 - ((l : ℝ) + 1) / m) *
      (Real.sin (((l : ℝ) + 1) * a) / (Real.pi * ((l : ℝ) + 1)))) *
        Real.cos (((l : ℝ) + 1) * θ)| ≤ 1 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set S := ∑ l ∈ Finset.range m, 2 * ((1 - ((l : ℝ) + 1) / m) *
      (Real.sin (((l : ℝ) + 1) * a) / (Real.pi * ((l : ℝ) + 1)))) *
        Real.cos (((l : ℝ) + 1) * θ) with hS
  let Φ : ℝ → ℝ := fun t => t + ∑ l ∈ Finset.range m,
    2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * t) / ((l : ℝ) + 1))
  have hder : ∀ t, HasDerivAt Φ (1 + ∑ l ∈ Finset.range m,
      2 * (1 - ((l : ℝ) + 1) / m) * Real.cos (((l : ℝ) + 1) * t)) t := by
    intro t
    refine (hasDerivAt_id t).add (HasDerivAt.fun_sum fun l _ => ?_)
    refine HasDerivAt.const_mul _ ?_
    have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
    have h1 := (((hasDerivAt_id t).const_mul ((l : ℝ) + 1)).sin).div_const ((l : ℝ) + 1)
    convert h1 using 1
    simp only [id, mul_one]
    field_simp
    try rfl
  have hmono : Monotone Φ := by
    refine monotone_of_deriv_nonneg (fun t => (hder t).differentiableAt) fun t => ?_
    rw [(hder t).deriv]
    have h1 := fejer_nonneg m t
    have h2 : 1 + ∑ l ∈ Finset.range m,
        2 * (1 - ((l : ℝ) + 1) / m) * Real.cos (((l : ℝ) + 1) * t) =
        ((m : ℝ) + ∑ l ∈ Finset.range m,
          2 * ((m : ℝ) - ((l : ℝ) + 1)) * Real.cos (((l : ℝ) + 1) * t)) / m := by
      rw [add_div, div_self hmR.ne', Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [h2, h1]; positivity
  have hper : ∀ t, Φ (t + 2 * Real.pi) = Φ t + 2 * Real.pi := by
    intro t
    have h1 : ∀ l : ℕ, Real.sin (((l : ℝ) + 1) * (t + 2 * Real.pi)) =
        Real.sin (((l : ℝ) + 1) * t) := by
      intro l
      have := Real.sin_add_nat_mul_two_pi (((l : ℝ) + 1) * t) (l + 1)
      rw [← this]; congr 1; push_cast; ring
    simp only [Φ, h1]; ring
  have hdiff : Φ (θ + a) - Φ (θ - a) = 2 * a + 2 * Real.pi * S := by
    have h1 : ∀ l : ℕ, Real.sin (((l : ℝ) + 1) * (θ + a)) - Real.sin (((l : ℝ) + 1) * (θ - a)) =
        2 * Real.sin (((l : ℝ) + 1) * a) * Real.cos (((l : ℝ) + 1) * θ) := by
      intro l
      rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]; ring
    have h2 : Φ (θ + a) - Φ (θ - a) = 2 * a + ∑ l ∈ Finset.range m,
        2 * (1 - ((l : ℝ) + 1) / m) * ((Real.sin (((l : ℝ) + 1) * (θ + a)) -
          Real.sin (((l : ℝ) + 1) * (θ - a))) / ((l : ℝ) + 1)) := by
      have : ∀ l : ℕ, 2 * (1 - ((l : ℝ) + 1) / m) * ((Real.sin (((l : ℝ) + 1) * (θ + a)) -
          Real.sin (((l : ℝ) + 1) * (θ - a))) / ((l : ℝ) + 1)) =
          2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * (θ + a)) / ((l : ℝ) + 1)) -
          2 * (1 - ((l : ℝ) + 1) / m) * (Real.sin (((l : ℝ) + 1) * (θ - a)) / ((l : ℝ) + 1)) := by
        intro l; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib]
      simp only [Φ]; ring
    rw [h2, hS, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h1]
    have hl : ((l : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hlow : 0 ≤ Φ (θ + a) - Φ (θ - a) := sub_nonneg.mpr (hmono (by linarith))
  have hup : Φ (θ + a) - Φ (θ - a) ≤ 2 * Real.pi := by
    have h1 := hmono (show θ + a ≤ (θ - a) + 2 * Real.pi by linarith)
    rw [hper] at h1; linarith
  rw [hdiff] at hlow hup
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    nlinarith
  · by_contra hc
    push_neg at hc
    nlinarith

private lemma l2_bound (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (c : ℕ → ℝ)
    (hc : ∀ l, |c l| ≤ |Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))|) :
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpi3 := Real.pi_gt_three
  have hterm : ∀ l : ℕ, 2 * c l ^ 2 ≤
      (2 / ((l : ℝ) + 2 * N) - 2 / (((l + 1 : ℕ) : ℝ) + 2 * N)) := by
    intro l
    have hl : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    set x := (l : ℝ) + 1 with hx
    set b := (2 : ℝ) * N with hb
    have hb0 : 0 < b := by positivity
    have h1 : c l ^ 2 ≤ (Real.sin (x / b) / (Real.pi * x)) ^ 2 := sq_le_sq.mpr (hc l)
    have hs1 : Real.sin (x / b) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x / b), sq_nonneg (Real.cos (x / b))]
    have hs2 : Real.sin (x / b) ^ 2 ≤ (x / b) ^ 2 := by
      have h5 := Real.abs_sin_le_abs (x := x / b)
      exact sq_le_sq.mpr h5
    have h2 : Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ 4 * x ^ 2 := by
      rcases le_total x b with h | h
      · calc Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ (x / b) ^ 2 * (2 * b) ^ 2 := by
              gcongr; linarith
          _ = 4 * x ^ 2 := by field_simp; ring
      · calc Real.sin (x / b) ^ 2 * (x + b) ^ 2 ≤ 1 * (2 * x) ^ 2 := by
              gcongr; linarith
          _ = 4 * x ^ 2 := by ring
    have h3 : (Real.sin (x / b) / (Real.pi * x)) ^ 2 ≤ 1 / (x + b) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_pow]
      have : 4 * x ^ 2 ≤ Real.pi ^ 2 * x ^ 2 := by gcongr; nlinarith
      linarith
    have h4 : 2 / ((l : ℝ) + b) - 2 / (((l + 1 : ℕ) : ℝ) + b) =
        2 / (((l : ℝ) + b) * (x + b)) := by
      rw [hx]; push_cast; field_simp; ring
    rw [h4]
    calc 2 * c l ^ 2 ≤ 2 * (1 / (x + b) ^ 2) := by linarith [h1.trans h3]
      _ = 2 / ((x + b) * (x + b)) := by ring
      _ ≤ 2 / (((l : ℝ) + b) * (x + b)) := by gcongr; linarith
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  have := Finset.sum_range_sub' (fun l : ℕ => 2 / ((l : ℝ) + 2 * N)) m
  rw [this]
  have h6 : 0 ≤ 2 / ((m : ℝ) + 2 * N) := by positivity
  have h7 : 2 / (((0 : ℕ) : ℝ) + 2 * N) ≤ 2 / (N : ℝ) := by
    push_cast; rw [zero_add]; gcongr; linarith
  linarith

private theorem fejer_main : ∀ (N : ℕ), 2 ≤ N → ∀ (M : ℕ) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (c : ℕ → ℝ), M ≤ m ∧
    (∀ θ : ℝ, |∑ l ∈ Finset.range m, 2 * c l * Real.cos (((l : ℝ) + 1) * θ)| ≤ 1) ∧
    ∑ l ∈ Finset.range m, 2 * c l ^ 2 ≤ 2 / (N : ℝ) ∧
    ∀ l < M, |c l - Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1))| ≤ ε := by
  intro N hN M ε hε
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi3 := Real.pi_gt_three
  obtain ⟨n, hn⟩ := exists_nat_gt (M / ε)
  set m := M + n + 1 with hm
  have hmR : (0 : ℝ) < m := by rw [hm]; positivity
  have hmε : (M : ℝ) ≤ ε * m := by
    rw [div_lt_iff₀ hε] at hn
    have : (n : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    nlinarith
  set g : ℕ → ℝ := fun l => Real.sin (((l : ℝ) + 1) / (2 * N)) / (Real.pi * ((l : ℝ) + 1)) with hg
  have hg1 : ∀ l, |g l| ≤ 1 := by
    intro l
    have hl : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    rw [hg]
    simp only
    rw [abs_div, div_le_one (by positivity)]
    refine (Real.abs_sin_le_one _).trans ?_
    rw [abs_of_pos (by positivity)]
    nlinarith
  refine ⟨m, fun l => if l < m then (1 - ((l : ℝ) + 1) / m) * g l else 0, by omega, ?_, ?_, ?_⟩
  · intro θ
    have h1 := fejer_sup m (by omega) (1 / (2 * N)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith) θ
    refine le_of_eq_of_le ?_ h1
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [if_pos (Finset.mem_range.mp hl), hg, mul_one_div]
  · refine l2_bound N hN m _ fun l => ?_
    split_ifs with hl
    · rw [abs_mul]
      have h2 : ((l : ℝ) + 1) / m ≤ 1 := by
        rw [div_le_one hmR]; exact_mod_cast hl
      have h3 : 0 ≤ ((l : ℝ) + 1) / m := by positivity
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; exact abs_nonneg _
  · intro l hl
    change |(if l < m then (1 - ((l : ℝ) + 1) / m) * g l else 0) - g l| ≤ ε
    rw [if_pos (by omega)]
    have h1 : (1 - ((l : ℝ) + 1) / m) * g l - g l = -(((l : ℝ) + 1) / m * g l) := by ring
    rw [h1, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : ((l : ℝ) + 1) / m ≤ ε := by
      rw [div_le_iff₀ hmR]
      have : (l : ℝ) + 1 ≤ M := by exact_mod_cast hl
      linarith
    calc _ ≤ ((l : ℝ) + 1) / m * 1 := by gcongr; exact hg1 l
      _ ≤ ε := by linarith


end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4

open scoped InnerProductSpace ComplexOrder BigOperators in
theorem result : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  unfold OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4
  exact OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4.fejer_main

end Child3

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 :=
  OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.main Child0.result Child1.result Child2.result Child3.result
