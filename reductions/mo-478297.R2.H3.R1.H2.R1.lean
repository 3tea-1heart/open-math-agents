import OMAReductions.R_mo_478297_R2_H3_R1
import Mathlib

/- 
本文件改编自 lefttosolve2/open-math-agents 的 mo-478297.R1 系列（@bigdegenenergy，
Apache-2.0），合并依赖并重组归约。下列部分沿用原证明中的数学构造。
https://github.com/lefttosolve2/open-math-agents/tree/2ba9582
-/
/-
本文件改编自 OpenAI Math，Apache-2.0，版本 0364b3e06d1c3b91010358658966a9ae79491f15。
https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis
已按定理依赖精简、整合源码，并适配 Lean 4.33.1。
-/
/- 先构造迹模型与递增矩阵子代数，再对相对交换子取平均。 -/

namespace MatrixTower

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

section Model

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private abbrev TracialModel (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : Prop :=
  ‖Ω‖ = 1 ∧
  (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
  Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} ∧
  Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P ∧
  (∀ x ∈ P, (∀ y ∈ P, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
  (¬ ∃ p ∈ P, IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p) ∧
  (∀ v ∈ P, star v * v = 1 → v * star v = 1)

private abbrev MatrixCorner (P U : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (m : ℕ) (e : E →L[ℂ] E) : Prop :=
  U ≤ P ∧ 1 ≤ m ∧
  ∃ α : Matrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] U,
    ∃ i : Fin m, e = (α (Matrix.single i i 1) : E →L[ℂ] E) ∧
      e ∈ U ∧ IsStarProjection e ∧ (⟪e Ω, Ω⟫_ℂ).re = 1 / (m : ℝ)

end Model

private def Claim1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
    (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
    (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
    (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
    ∀ (T : K →L[ℂ] K) (δ : ℝ), 0 ≤ δ → (∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ δ * ‖Y‖) →
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
      (B Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
      (∀ i j, X i j ∈ M) → (∀ w i, B w i = T (w i)) → (∀ w i, Q w i = ∑ j, X i j (w j)) →
    ∀ (w z : PiLp 2 (fun _ : Fin n => K)) (ε : ℝ), 0 < ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (P U : StarSubalgebra ℂ (E →L[ℂ] E))
      (Ω ξ η : E) (m : ℕ) (G e s : E →L[ℂ] E),
      TracialModel E P Ω ∧ MatrixCorner E P U Ω m e ∧
      (∀ x ∈ U, G * x = x * G) ∧
      (∀ x ∈ P, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ δ * ‖x‖) ∧
      (∀ x ∈ P, x ∈ Set.centralizer (U : Set (E →L[ℂ] E)) →
        ‖G * x - x * G‖ ≤ δ * ‖x‖) ∧
      s ∈ P ∧ star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ‖ξ‖ ≤ ‖Q‖ * ‖w‖ ∧ ‖η‖ ≤ ‖z‖ ∧
      ‖⟪(B * Q - Q * B) w, z⟫_ℂ‖ ≤ ‖⟪(G * s - s * G) ξ, η⟫_ℂ‖ + ε

private def Claim2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (P U : StarSubalgebra ℂ (E →L[ℂ] E))
    (Ω : E) (m : ℕ) (e : E →L[ℂ] E),
    TracialModel E P Ω → MatrixCorner E P U Ω m e →
    ∃ (R : StarSubalgebra ℂ (E →L[ℂ] E))
      (F C : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)),
      R ≤ P ∧ Monotone F ∧
      (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) ∧
      Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R ∧
      (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
      Monotone C ∧ (∀ j, FiniteDimensional ℂ (C j)) ∧
      (∀ j, C j ≤ P) ∧
      (∀ j, (C j : Set (E →L[ℂ] E)) ⊆ Set.centralizer (U : Set (E →L[ℂ] E))) ∧
      (∀ S : E →L[ℂ] E,
        S ∈ Set.centralizer (U : Set (E →L[ℂ] E)) →
        (∀ j, S ∈ Set.centralizer (C j : Set (E →L[ℂ] E))) →
        S ∈ Set.centralizer (R : Set (E →L[ℂ] E))) ∧
      (∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
        ∃ v ∈ R, star v * v = 1 ∧ v * star v = 1 ∧
          e * (star v * f * v) = star v * f * v ∧
          (star v * f * v) * e = star v * f * v)

private def Claim3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : StarSubalgebra ℂ (E →L[ℂ] E)) (C : ℕ → StarSubalgebra ℂ (E →L[ℂ] E))
    (G : E →L[ℂ] E) (δ : ℝ), 0 ≤ δ →
    Monotone C → (∀ j, FiniteDimensional ℂ (C j)) →
    (∀ j, (C j : Set (E →L[ℂ] E)) ⊆ Set.centralizer (U : Set (E →L[ℂ] E))) →
    G ∈ Set.centralizer (U : Set (E →L[ℂ] E)) →
    (∀ j, ∀ x ∈ C j, ‖G * x - x * G‖ ≤ δ * ‖x‖) →
    ∃ S : E →L[ℂ] E, S ∈ Set.centralizer (U : Set (E →L[ℂ] E)) ∧
      (∀ j, S ∈ Set.centralizer (C j : Set (E →L[ℂ] E))) ∧ ‖G - S‖ ≤ δ

section Estimates

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma norm_comm_le (a x : E →L[ℂ] E) :
    ‖a * x - x * a‖ ≤ 2 * ‖a‖ * ‖x‖ := by
  calc
    _ ≤ ‖a * x‖ + ‖x * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖x‖ + ‖x‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private lemma norm_comm_change (a b x : E →L[ℂ] E) :
    ‖a * x - x * a‖ ≤ ‖b * x - x * b‖ + 2 * ‖a - b‖ * ‖x‖ := by
  have h : a * x - x * a = (b * x - x * b) + ((a - b) * x - x * (a - b)) := by
    noncomm_ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_comm_le (a - b) x))

private lemma corner_transport (S v x : E →L[ℂ] E)
    (hv : v ∈ unitary (E →L[ℂ] E)) (hc : S * v = v * S)
    (hcs : S * star v = star v * S) :
    ‖S * (star v * x * v) - (star v * x * v) * S‖ = ‖S * x - x * S‖ := by
  have heq : S * (star v * x * v) - (star v * x * v) * S =
      star v * (S * x - x * S) * v := by
    have hleft : S * (star v * x * v) = star v * (S * x) * v := by
      calc
        _ = (S * star v) * x * v := by simp only [mul_assoc]
        _ = _ := by rw [hcs, mul_assoc (star v) S x]
    have hright : (star v * x * v) * S = star v * (x * S) * v := by
      calc
        _ = (star v * x) * (v * S) := mul_assoc _ _ _
        _ = _ := by rw [← hc]; simp only [mul_assoc]
    rw [hleft, hright, mul_sub, sub_mul]
  rw [heq, CStarRing.norm_mul_mem_unitary _ hv,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hv)]

private lemma inner_comm_change (a b s : E →L[ℂ] E) (ξ η : E) (δ : ℝ)
    (hab : ‖a - b‖ ≤ δ) (hs : ‖s‖ ≤ 1) :
    ‖⟪(a * s - s * a) ξ, η⟫_ℂ‖ ≤
      ‖⟪(b * s - s * b) ξ, η⟫_ℂ‖ + 2 * δ * ‖ξ‖ * ‖η‖ := by
  have hδ : 0 ≤ δ := (norm_nonneg (a - b)).trans hab
  have hnorm : ‖(a - b) * s - s * (a - b)‖ ≤ 2 * δ := by
    calc
      _ ≤ 2 * ‖a - b‖ * ‖s‖ := norm_comm_le _ _
      _ ≤ 2 * δ * 1 := by gcongr
      _ = _ := mul_one _
  have heq : a * s - s * a = (b * s - s * b) + ((a - b) * s - s * (a - b)) := by
    noncomm_ring
  rw [heq, add_apply, inner_add_left]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ‖((a - b) * s - s * (a - b)) ξ‖ * ‖η‖ := norm_inner_le_norm _ _
    _ ≤ (‖(a - b) * s - s * (a - b)‖ * ‖ξ‖) * ‖η‖ := by
      exact mul_le_mul_of_nonneg_right (((a - b) * s - s * (a - b)).le_opNorm ξ) (norm_nonneg η)
    _ ≤ _ := by gcongr

end Estimates

theorem combine : Claim1 → Claim2 → Claim3 → OMA.R_mo_478297_R2_H3_R1.H2 := by
  intro h1 h2 h3
  intro K _ _ _ _ _ M hM hfac hdif hfin T δ hδ hT n X B Q hX hB hQ w z ε hε
  obtain ⟨E, i1, i2, i3, i4, P, U, Ω, ξ, η, m, G, e, s, hmodel, he,
    hGU, hGe, hGrel, hsP, hss, hs2, hs0, hξ, hη, htest⟩ :=
    h1 K M hM hfac hdif hfin T δ hδ hT n X B Q hX hB hQ w z ε hε
  obtain ⟨R, F, C, hRP, hFmono, hFsize, hFgen, hRirr,
    hCmono, hCfd, hCP, hCU, hgen, hcompare⟩ := h2 E P U Ω m e hmodel he
  obtain ⟨S, hSU, hSC, hGS⟩ := h3 E U C G δ hδ hCmono hCfd hCU
    (fun x hx => (hGU x hx).symm) (fun j x hx => hGrel x (hCP j hx) (hCU j hx))
  have hSR := hgen S hSU hSC
  have hSG : ‖S - G‖ ≤ δ := by simpa only [norm_sub_rev] using hGS
  have hcorner : ∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
      ∀ x ∈ P, f * x = x → x * f = x → ‖S * x - x * S‖ ≤ 3 * δ * ‖x‖ := by
    intro f hf hfp htr x hx hfx hxf
    obtain ⟨v, hv, hv1, hv2, hel, her⟩ := hcompare f hf hfp htr
    have hvU : v ∈ unitary (E →L[ℂ] E) := Unitary.mem_iff.mpr ⟨hv1, hv2⟩
    have hsvU : star v ∈ unitary (E →L[ℂ] E) := Unitary.star_mem hvU
    let y := star v * x * v
    have hvP : v ∈ P := hRP hv
    have hyP : y ∈ P := P.mul_mem (P.mul_mem (P.star_mem' hvP) hx) hvP
    have hfac' : (star v * f * v) * y = y := by
      calc
        _ = star v * f * (v * star v) * x * v := by simp only [y, mul_assoc]
        _ = _ := by rw [hv2, mul_one, mul_assoc (star v) f x, hfx]
    have hfac'' : y * (star v * f * v) = y := by
      calc
        _ = star v * x * (v * star v) * f * v := by simp only [y, mul_assoc]
        _ = _ := by rw [hv2, mul_one, mul_assoc (star v) x f, hxf]
    have hey : e * y = y := calc
      _ = e * ((star v * f * v) * y) := congrArg (e * ·) hfac'.symm
      _ = _ := by rw [← mul_assoc, hel, hfac']
    have hye : y * e = y := calc
      _ = (y * (star v * f * v)) * e := congrArg (· * e) hfac''.symm
      _ = _ := by rw [mul_assoc, her, hfac'']
    have hyn : ‖y‖ = ‖x‖ := by
      dsimp only [y]
      rw [CStarRing.norm_mul_mem_unitary _ hvU, CStarRing.norm_mem_unitary_mul _ hsvU]
    have hcomm : ‖S * y - y * S‖ = ‖S * x - x * S‖ :=
      corner_transport S v x hvU (hSR v hv).symm (hSR (star v) (star_mem hv)).symm
    rw [← hcomm, ← hyn]
    calc
      _ ≤ ‖G * y - y * G‖ + 2 * ‖S - G‖ * ‖y‖ := norm_comm_change _ _ _
      _ ≤ δ * ‖y‖ + 2 * δ * ‖y‖ := by gcongr; exact hGe y hyP hey hye
      _ = _ := by ring
  obtain ⟨hΩ, htrace, hcyc, hP, _, _, _⟩ := hmodel
  have hsU : s ∈ unitary (E →L[ℂ] E) := by
    rw [Unitary.mem_iff, hss]
    exact ⟨hs2, hs2⟩
  have hsn : ‖s‖ ≤ 1 := calc
    _ = ‖s * (1 : E →L[ℂ] E)‖ := by rw [mul_one]
    _ = ‖(1 : E →L[ℂ] E)‖ := CStarRing.norm_mem_unitary_mul _ hsU
    _ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  refine ⟨E, i1, i2, i3, i4, P, R, F, Ω, ξ, η, m, S, s,
    hΩ, htrace, hcyc, hP, hRP, hFmono, hFsize, hFgen, hRirr,
    fun x hx => (hSR x hx).symm, he.2.1, hcorner,
    hsP, hss, hs2, hs0, hξ, hη, ?_⟩
  calc
    _ ≤ ‖⟪(G * s - s * G) ξ, η⟫_ℂ‖ + ε := htest
    _ ≤ (‖⟪(S * s - s * S) ξ, η⟫_ℂ‖ + 2 * δ * ‖ξ‖ * ‖η‖) + ε :=
      add_le_add (inner_comm_change G S s ξ η δ hGS hsn) le_rfl
    _ ≤ _ := by gcongr

end MatrixTower

section
namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

open scoped InnerProductSpace
open ContinuousLinearMap MeasureTheory

noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma norm_one_le_one : ‖(1 : K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)

private lemma norm_le_one_of_star_mul_eq_one {u : K →L[ℂ] K} (hu : star u * u = 1) :
    ‖u‖ ≤ 1 := by
  have hsq : ‖u‖ * ‖u‖ ≤ 1 := by
    calc ‖u‖ * ‖u‖ = ‖star u * u‖ := (CStarRing.norm_star_mul_self (x := u)).symm
      _ = ‖(1 : K →L[ℂ] K)‖ := by rw [hu]
      _ ≤ 1 := norm_one_le_one
  nlinarith [norm_nonneg u]

private lemma isClosed_centralizer_wot (S : Set (K →L[ℂ] K)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S : Set (K →WOT[ℂ] K)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer S : Set (K →WOT[ℂ] K)) =
      ⋂ Y ∈ S, ⋂ a : K, ⋂ b : K,
        {A : K →WOT[ℂ] K |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : K →L[ℂ] K => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : K →L[ℂ] K) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (K →WOT[ℂ] K)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (K →WOT[ℂ] K)) =
      (fun A : K →WOT[ℂ] K => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : K →L[ℂ] K) r) := by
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
  set K0 : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : K →L[ℂ] K) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) K K
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := K) (F := K)).isCompact_iff]
  set B : Set ((K × StrongDual ℂ K) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K0 ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K0) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((K × StrongDual ℂ K) → ℂ) → ℂ), Continuous F →
        (∀ A : K →L[ℂ] K, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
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
      have hcl : IsClosed {ψ : (K × StrongDual ℂ K) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (K × StrongDual ℂ K) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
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
    let lfun : K → StrongDual ℂ K := fun x =>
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
    let Af : K → K := fun x => (InnerProductSpace.toDual ℂ K).symm (lfun x)
    have hAf_inner : ∀ x z : K, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : K →L[ℂ] K := LinearMap.mkContinuous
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
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ K).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : K := (InnerProductSpace.toDual ℂ K).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma commute_units (F : StarSubalgebra ℂ (K →L[ℂ] K))
    [FiniteDimensional ℂ F] (X : K →L[ℂ] K)
    (hX : ∀ u : unitary F, X * (u.1 : K →L[ℂ] K) = (u.1 : K →L[ℂ] K) * X) :
    X ∈ Set.centralizer (F : Set (K →L[ℂ] K)) := by
  letI : CStarAlgebra F := StarSubalgebra.cstarAlgebra F
    (h_closed := F.toSubalgebra.toSubmodule.closed_of_finiteDimensional)
  let comm : F →ₗ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun y => (y : K →L[ℂ] K) * X - X * (y : K →L[ℂ] K)
      map_add' := fun y z => by
        change ((y : K →L[ℂ] K) + z) * X - X * ((y : K →L[ℂ] K) + z) =
          ((y : K →L[ℂ] K) * X - X * y) + ((z : K →L[ℂ] K) * X - X * z)
        rw [add_mul, mul_add]; abel
      map_smul' := fun c y => by
        change (c • (y : K →L[ℂ] K)) * X - X * (c • (y : K →L[ℂ] K)) =
          c • ((y : K →L[ℂ] K) * X - X * y)
        rw [smul_mul_assoc, mul_smul_comm, smul_sub] }
  have hspan : Submodule.span ℂ (unitary F : Set F) ≤ LinearMap.ker comm := by
    apply Submodule.span_le.mpr
    intro u hu
    exact sub_eq_zero.mpr (hX ⟨u, hu⟩).symm
  rw [CStarAlgebra.span_unitary F] at hspan
  intro y hy
  exact sub_eq_zero.mp (hspan (show (⟨y, hy⟩ : F) ∈ ⊤ from trivial))

private lemma average_stage (F U : StarSubalgebra ℂ (K →L[ℂ] K))
    [FiniteDimensional ℂ F]
    (hFU : (F : Set (K →L[ℂ] K)) ⊆ Set.centralizer (U : Set (K →L[ℂ] K)))
    (T : K →L[ℂ] K) (r : ℝ) (hr : 0 ≤ r)
    (hT : T ∈ Set.centralizer (U : Set (K →L[ℂ] K)))
    (hbound : ∀ x ∈ F, ‖T * x - x * T‖ ≤ r * ‖x‖) :
    ∃ X ∈ Set.centralizer (F : Set (K →L[ℂ] K)),
      X ∈ Set.centralizer (U : Set (K →L[ℂ] K)) ∧ ‖T - X‖ ≤ r := by
  have : ProperSpace F := ProperSpace.of_locallyCompactSpace ℂ
  have hU_closed : IsClosed (unitary F : Set F) := by
    have heq : (unitary F : Set F) =
        {u : F | star u * u = 1} ∩ {u : F | u * star u = 1} := by
      ext u; exact Unitary.mem_iff
    rw [heq]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have hU_sub : (unitary F : Set F) ⊆ Metric.closedBall (0 : F) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsu : star (u : K →L[ℂ] K) * (u : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp hu).1
    exact norm_le_one_of_star_mul_eq_one hsu
  have hU_compact : IsCompact (unitary F : Set F) :=
    (isCompact_closedBall (0 : F) 1).of_isClosed_subset hU_closed hU_sub
  have : CompactSpace (unitary F) := isCompact_iff_compactSpace.mp hU_compact
  have : IsTopologicalGroup (unitary F) :=
    { continuous_mul := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
      continuous_inv := continuous_induced_rng.mpr
        (continuous_star.comp continuous_subtype_val) }
  let : MeasurableSpace (unitary F) := borel (unitary F)
  have : BorelSpace (unitary F) := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts (unitary F) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure (unitary F) := Measure.haarMeasure K0
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let f : unitary F → (K →L[ℂ] K) := fun u => (u.1 : K →L[ℂ] K) * T * star (u.1 : K →L[ℂ] K)
  have hval_cont : Continuous (fun u : unitary F => (u.1 : K →L[ℂ] K)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hf_cont : Continuous f :=
    (hval_cont.mul continuous_const).mul (continuous_star.comp hval_cont)
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let X : K →L[ℂ] K := ∫ u, f u ∂μ
  have hX_unitary : ∀ v : unitary F, X * (v.1 : K →L[ℂ] K) = (v.1 : K →L[ℂ] K) * X := by
    intro v
    let v₀ : K →L[ℂ] K := v.1
    let conj := ContinuousLinearMap.mulLeftRight ℂ (K →L[ℂ] K) v₀ (star v₀)
    have hconj : (v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K) = X := by
      calc (v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K)
          = conj (∫ u, f u ∂μ) := rfl
        _ = ∫ u, conj (f u) ∂μ :=
            (conj.integral_comp_comm hf_int).symm
        _ = ∫ u, f (v * u) ∂μ := by
            congr 1
            funext u
            change (v.1 : K →L[ℂ] K) * ((u.1 : K →L[ℂ] K) * T * star (u.1 : K →L[ℂ] K)) *
                star (v.1 : K →L[ℂ] K) =
              ((v.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K)) * T *
                star ((v.1 : K →L[ℂ] K) * (u.1 : K →L[ℂ] K))
            rw [star_mul]
            simp only [mul_assoc]
        _ = ∫ u, f u ∂μ := MeasureTheory.integral_mul_left_eq_self f v
        _ = X := rfl
    have hv_star : star (v.1 : K →L[ℂ] K) * (v.1 : K →L[ℂ] K) = 1 :=
      congrArg Subtype.val (Unitary.mem_iff.mp v.2).1
    calc X * (v.1 : K →L[ℂ] K)
        = ((v.1 : K →L[ℂ] K) * X * star (v.1 : K →L[ℂ] K)) * (v.1 : K →L[ℂ] K) := by rw [hconj]
      _ = (v.1 : K →L[ℂ] K) * X * (star (v.1 : K →L[ℂ] K) * (v.1 : K →L[ℂ] K)) := by
          simp only [mul_assoc]
      _ = (v.1 : K →L[ℂ] K) * X := by rw [hv_star, mul_one]

  refine ⟨X, commute_units F X hX_unitary, ?_, ?_⟩
  · intro y hy
    let L := ContinuousLinearMap.mul ℂ (K →L[ℂ] K) y
    let R := (ContinuousLinearMap.mul ℂ (K →L[ℂ] K)).flip y
    change L (∫ u, f u ∂μ) = R (∫ u, f u ∂μ)
    rw [← L.integral_comp_comm hf_int, ← R.integral_comp_comm hf_int]
    congr 1
    funext u
    let a : K →L[ℂ] K := u.1
    have hya : y * a = a * y := hFU u.1.2 y hy
    have hyas : y * star a = star a * y := hFU (star_mem u.1.2) y hy
    change y * (a * T * star a) = (a * T * star a) * y
    calc
      _ = (y * a) * T * star a := by simp only [mul_assoc]
      _ = a * (y * T) * star a := by rw [hya, mul_assoc a y T]
      _ = a * T * (y * star a) := by simp only [hT y hy, mul_assoc]
      _ = _ := by rw [hyas, ← mul_assoc]
  · have hT_int : ∫ _ : unitary F, T ∂μ = T := by simp
    have hdiff_eq : T - X = ∫ u, (T - f u) ∂μ := by
      rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const T) hf_int, hT_int]
    have hpt_le : ∀ u : unitary F, ‖T - f u‖ ≤ r := by
      intro u
      let a : K →L[ℂ] K := u.1
      have hu_left : a * star a = 1 :=
        congrArg Subtype.val (Unitary.mem_iff.mp u.2).2
      have hu_right : star a * a = 1 :=
        congrArg Subtype.val (Unitary.mem_iff.mp u.2).1
      have haU : a ∈ unitary (K →L[ℂ] K) := Unitary.mem_iff.mpr ⟨hu_right, hu_left⟩
      have hrew : T - f u = (T * a - a * T) * star a := by
        change T - a * T * star a = _
        rw [sub_mul, mul_assoc T, hu_left, mul_one]
      rw [hrew, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem haU)]
      exact (hbound a u.1.2).trans (by
        simpa using mul_le_mul_of_nonneg_left (norm_le_one_of_star_mul_eq_one hu_right) hr)
    have hint_norm : Integrable (fun u : unitary F => ‖T - f u‖) μ :=
      ((continuous_const.sub hf_cont).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hdiff_eq]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hint_norm (integrable_const r) hpt_le).trans (by simp))

end

end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3

open OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3 in
theorem MatrixTower.step3 : MatrixTower.Claim3 := by
  intro K _ _ _ U C T r hr hmono hfd hCU hT hbound
  have happrox : ∀ j, ∃ X ∈ Set.centralizer (C j : Set (K →L[ℂ] K)),
      X ∈ Set.centralizer (U : Set (K →L[ℂ] K)) ∧ ‖T - X‖ ≤ r := by
    intro j
    let _ := hfd j
    exact average_stage (C j) U (hCU j) T r hr hT (hbound j)
  choose X hXC hXU hXnorm using happrox
  let seq : ℕ → (K →WOT[ℂ] K) := fun j => ContinuousLinearMapWOT.ofCLM (X j)
  let ball : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r
  have hseq : Filter.map seq Filter.atTop ≤ Filter.principal ball := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards with j
    refine ⟨X j, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hXnorm j
  obtain ⟨A, ⟨S, hSball, rfl⟩, hclust⟩ :=
    (isCompact_closedBall_wot T hr).exists_mapClusterPt hseq
  have closed_of_eventual (D : Set (K →L[ℂ] K))
      (hD : ∀ᶠ j in Filter.atTop, X j ∈ Set.centralizer D) : S ∈ Set.centralizer D := by
    let Z : Set (K →WOT[ℂ] K) := ContinuousLinearMapWOT.ofCLM '' Set.centralizer D
    have hZ : Z ∈ Filter.map seq Filter.atTop := by
      rw [Filter.mem_map]
      filter_upwards [hD] with j hj
      exact ⟨X j, hj, rfl⟩
    have hmem : ContinuousLinearMapWOT.ofCLM S ∈ closure Z := by
      rw [mem_closure_iff_clusterPt]
      exact ClusterPt.mono hclust (Filter.le_principal_iff.mpr hZ)
    rw [(isClosed_centralizer_wot D).closure_eq] at hmem
    obtain ⟨Y, hY, hYS⟩ := hmem
    have heq : Y = S := congrArg ContinuousLinearMapWOT.toCLM hYS
    simpa only [heq] using hY
  refine ⟨S, closed_of_eventual U (Filter.Eventually.of_forall hXU), ?_, ?_⟩
  · intro k
    apply closed_of_eventual (C k)
    filter_upwards [Filter.eventually_ge_atTop k] with j hj
    intro y hy
    exact hXC j y (hmono hj hy)
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hSball
    exact hSball

end

namespace OMA.R_mo_478297_R2_H3_R1_H2_R1
open scoped InnerProductSpace ComplexOrder BigOperators
open ContinuousLinearMap
def H1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
    (∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)) →
    (¬ ∃ p ∈ M, IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) →
    (∀ v ∈ M, star v * v = 1 → v * star v = 1) →
    ∀ (T : K →L[ℂ] K) (δ : ℝ), 0 ≤ δ → (∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ δ * ‖Y‖) →
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
      (B Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
      (∀ i j, X i j ∈ M) → (∀ w i, B w i = T (w i)) → (∀ w i, Q w i = ∑ j, X i j (w j)) →
    ∀ (w z : PiLp 2 (fun _ : Fin n => K)) (ε : ℝ), 0 < ε →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.SeparableSpace E) (P U : StarSubalgebra ℂ (E →L[ℂ] E))
      (Ω ξ η : E) (m : ℕ) (G e s : E →L[ℂ] E),
      MatrixTower.TracialModel E P Ω ∧ MatrixTower.MatrixCorner E P U Ω m e ∧
      (∀ x ∈ U, G * x = x * G) ∧
      (∀ x ∈ P, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ δ * ‖x‖) ∧
      (∀ x ∈ P, x ∈ Set.centralizer (U : Set (E →L[ℂ] E)) →
        ‖G * x - x * G‖ ≤ δ * ‖x‖) ∧
      s ∈ P ∧ star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ‖ξ‖ ≤ ‖Q‖ * ‖w‖ ∧ ‖η‖ ≤ ‖z‖ ∧
      ‖⟪(B * Q - Q * B) w, z⟫_ℂ‖ ≤ ‖⟪(G * s - s * G) ξ, η⟫_ℂ‖ + ε

def H2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (P U : StarSubalgebra ℂ (E →L[ℂ] E))
    (Ω : E) (m : ℕ) (e : E →L[ℂ] E),
    MatrixTower.TracialModel E P Ω → MatrixTower.MatrixCorner E P U Ω m e →
    ∃ (R : StarSubalgebra ℂ (E →L[ℂ] E))
      (F C : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)),
      R ≤ P ∧ Monotone F ∧
      (∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ)) ∧
      Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = R ∧
      (∀ x ∈ P, (∀ y ∈ R, y * x = x * y) → ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
      Monotone C ∧ (∀ j, FiniteDimensional ℂ (C j)) ∧
      (∀ j, C j ≤ P) ∧
      (∀ j, (C j : Set (E →L[ℂ] E)) ⊆ Set.centralizer (U : Set (E →L[ℂ] E))) ∧
      (∀ S : E →L[ℂ] E,
        S ∈ Set.centralizer (U : Set (E →L[ℂ] E)) →
        (∀ j, S ∈ Set.centralizer (C j : Set (E →L[ℂ] E))) →
        S ∈ Set.centralizer (R : Set (E →L[ℂ] E))) ∧
      (∀ f ∈ R, IsStarProjection f → (⟪f Ω, Ω⟫_ℂ).re ≤ 1 / (m : ℝ) →
        ∃ v ∈ R, star v * v = 1 ∧ v * star v = 1 ∧
          e * (star v * f * v) = star v * f * v ∧
          (star v * f * v) * e = star v * f * v)

theorem main : H1 → H2 → OMA.R_mo_478297_R2_H3_R1.H2 := by
  intro model tower
  exact MatrixTower.combine model tower MatrixTower.step3
end OMA.R_mo_478297_R2_H3_R1_H2_R1
