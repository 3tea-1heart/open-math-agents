import OMAReductions.R_mo_478297_R2_H3_R1_H2_R1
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
/- 先在循环迹表示中实现向量泛函，再把矩阵检验转移到所构造的空间。 -/

namespace TraceMatrix

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

noncomputable section

private abbrev Rows (n : ℕ) := Bool × Bool × Option (Fin n)

private abbrev Vectors (ι L : Type) := PiLp 2 (fun _ : ι => L)

section

variable {ι K L : Type} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

private def liftCLM (J : K →L[ℂ] L) : Vectors ι K →L[ℂ] Vectors ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      J.comp (PiLp.proj 2 (fun _ : ι => K) i))

lemma lift_apply (J : K →L[ℂ] L) (w : Vectors ι K) (i : ι) :
    liftCLM J w i = J (w i) := rfl

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def DiffuseFiniteFactor (P : StarSubalgebra ℂ (E →L[ℂ] E)) : Prop :=
  Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P ∧
  (∀ x ∈ P, x ∈ Set.centralizer (P : Set (E →L[ℂ] E)) →
    ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
  (¬ ∃ p ∈ P, IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p) ∧
  (∀ v ∈ P, star v * v = 1 → v * star v = 1)

private def TracialModel (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : Prop :=
  ‖Ω‖ = 1 ∧
  (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
  Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} ∧
  DiffuseFiniteFactor P

private def MatrixCorner (P U : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (m : ℕ) (e : E →L[ℂ] E) : Prop :=
  U ≤ P ∧ 1 ≤ m ∧
  ∃ α : Matrix (Fin m) (Fin m) ℂ ≃⋆ₐ[ℂ] U,
    ∃ i : Fin m, e = (α (Matrix.single i i 1) : E →L[ℂ] E) ∧
      e ∈ U ∧ IsStarProjection e ∧ (⟪e Ω, Ω⟫_ℂ).re = 1 / (m : ℝ)

end

section

variable {ι L : Type} [Fintype ι] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

private def Acts (X : Matrix ι ι (L →L[ℂ] L)) (Q : Vectors ι L →L[ℂ] Vectors ι L) : Prop :=
  ∀ w i, Q w i = ∑ j, X i j (w j)

end

section

variable {n : ℕ} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private def ScalarAction (U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)) : Prop :=
  ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L,
    A ∈ U ↔ ∃ C : Matrix (Rows n) (Rows n) ℂ, ∀ w i, A w i = ∑ j, C i j • w j

private def MatrixAction (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (P : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)) : Prop :=
  ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L,
    A ∈ P ↔ ∃ C : Matrix (Rows n) (Rows n) (L →L[ℂ] L), (∀ i j, C i j ∈ N) ∧ Acts C A

private def PackedModel (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (P U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (Ω : Vectors (Rows n) L) (e : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) : Prop :=
  TracialModel P Ω ∧ MatrixCorner P U Ω (Fintype.card (Rows n)) e ∧
  ScalarAction U ∧ MatrixAction N P ∧
  (∀ x i, e x i = if i = (false, false, none) then x i else 0) ∧
  (∀ x ∈ P, x ∈ Set.centralizer (U : Set (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)) →
    ∃ y ∈ N, x = liftCLM y)

end

private def Claim1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    DiffuseFiniteFactor M →
    ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
      (Q : Vectors (Fin n) K →L[ℂ] Vectors (Fin n) K),
      (∀ i j, X i j ∈ M) → Acts X Q →
    ∀ w z : Vectors (Fin n) K,
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (_ : TopologicalSpace.SeparableSpace L)
      (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L)
      (ρ : M ≃⋆ₐ[ℂ] N) (J : K →L[ℂ] Vectors (Rows n) L)
      (Q' : Vectors (Fin n) (Vectors (Rows n) L) →L[ℂ] Vectors (Fin n) (Vectors (Rows n) L))
      (Y : Matrix (Fin n) (Fin n) M),
      TracialModel N Ω ∧
      (∀ x : M, ‖(ρ x : L →L[ℂ] L)‖ = ‖(x : K →L[ℂ] K)‖) ∧
      (∀ i j, (Y i j : K →L[ℂ] K) = X i j) ∧
      Acts (fun i j => liftCLM (ρ (Y i j) : L →L[ℂ] L)) Q' ∧ ‖Q'‖ ≤ ‖Q‖ ∧ ‖J‖ ≤ 1 ∧
      (∀ (x : M) k, liftCLM (ρ x : L →L[ℂ] L) (J k) = J ((x : K →L[ℂ] K) k)) ∧
      (∀ i, J.adjoint (J (w i)) = w i) ∧ (∀ i, J.adjoint (J (z i)) = z i) ∧
      Q'.comp (liftCLM J) = (liftCLM J).comp Q ∧
      Q'.adjoint.comp (liftCLM J) = (liftCLM J).comp Q.adjoint

private def Claim2 : Prop :=
  ∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [TopologicalSpace.SeparableSpace L] (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L),
    TracialModel N Ω → ∀ n : ℕ,
    ∃ (D : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
      (α : N ≃⋆ₐ[ℂ] D)
      (P U : StarSubalgebra ℂ
        (Vectors (Rows n) (Vectors (Rows n) L) →L[ℂ] Vectors (Rows n) (Vectors (Rows n) L)))
      (Ω' : Vectors (Rows n) (Vectors (Rows n) L))
      (e : Vectors (Rows n) (Vectors (Rows n) L) →L[ℂ] Vectors (Rows n) (Vectors (Rows n) L)),
      (∀ x : N, (α x : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) =
        liftCLM (x : L →L[ℂ] L)) ∧
      (∀ x : N, ‖(α x : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ = ‖(x : L →L[ℂ] L)‖) ∧
      PackedModel D P U Ω' e

private def Claim3 : Prop :=
  ∀ (L : Type) [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (N : StarSubalgebra ℂ (L →L[ℂ] L)) (n : ℕ),
    ∀ (P U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
      (Ω : Vectors (Rows n) L) (e : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L),
    PackedModel N P U Ω e →
    ∀ (T : L →L[ℂ] L) (X : Matrix (Fin n) (Fin n) (L →L[ℂ] L))
      (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L),
    (∀ i j, X i j ∈ N) → Acts X Q → ∀ w z : Vectors (Fin n) L,
    ∃ (a v u : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) (ξ η : Vectors (Rows n) L),
      a ∈ P ∧ star a = a ∧ ‖a‖ ≤ 1 ∧ v ∈ U ∧ u ∈ U ∧
      star v = v ∧ star u = u ∧ v * v = 1 ∧ u * u = 1 ∧
      v * u = -(u * v) ∧ Commute a v ∧ Commute a u ∧ v ξ = ξ ∧ v η = η ∧
      ‖ξ‖ ≤ ‖Q‖ * ‖w‖ ∧ ‖η‖ ≤ ‖z‖ ∧
      ⟪(liftCLM (ι := Rows n) T * a - a * liftCLM (ι := Rows n) T) ξ, η⟫_ℂ =
        ⟪(liftCLM (ι := Fin n) T * Q - Q * liftCLM (ι := Fin n) T) w, z⟫_ℂ

private def Claim4 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω ξ η : E),
    Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P →
    (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) →
    ∀ (G a v u : E →L[ℂ] E), a ∈ P → star a = a → ‖a‖ ≤ 1 → v ∈ P → u ∈ P →
    star v = v → star u = u → v * v = 1 → u * u = 1 →
    v * u = -(u * v) → Commute a v → Commute a u →
    Commute G v → Commute G u → v ξ = ξ → v η = η →
    ∃ s ∈ P, star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ⟪(G * s - s * G) ξ, η⟫_ℂ = ⟪(G * a - a * G) ξ, η⟫_ℂ
section
variable {ι K L : Type} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

lemma lift_bound (J : K →L[ℂ] L) (w : Vectors ι K) :
    ‖liftCLM J w‖ ≤ ‖J‖ * ‖w‖ := by
  have hs : ‖liftCLM J w‖ ^ 2 ≤ (‖J‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [lift_apply, ← mul_pow]
    gcongr
    exact J.le_opNorm (w i)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hs

lemma lift_opNorm (J : K →L[ℂ] L) : ‖(liftCLM J : Vectors ι K →L[ℂ] Vectors ι L)‖ ≤ ‖J‖ :=
  opNorm_le_bound _ (norm_nonneg _) (lift_bound J)

variable [CompleteSpace K] [CompleteSpace L]

lemma lift_inner_adjoint (J : K →L[ℂ] L) (w : Vectors ι K) (z : Vectors ι L) :
    ⟪liftCLM J w, z⟫_ℂ = ⟪w, liftCLM J.adjoint z⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [lift_apply, lift_apply, adjoint_inner_right]

lemma transferred_commutator
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (ρ : M ≃⋆ₐ[ℂ] N) (J : K →L[ℂ] L)
    (hJ : ∀ (Y : M) x, (ρ Y : L →L[ℂ] L) (J x) = J ((Y : K →L[ℂ] K) x))
    (T : K →L[ℂ] K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ Y ∈ M, ‖T * Y - Y * T‖ ≤ δ * ‖Y‖) (hJn : ‖J‖ ≤ 1)
    (hρ : ∀ Y : M, ‖(ρ Y : L →L[ℂ] L)‖ = ‖(Y : K →L[ℂ] K)‖) :
    ∀ Y ∈ N,
      ‖((J.comp T).comp J.adjoint) * Y - Y * ((J.comp T).comp J.adjoint)‖ ≤ δ * ‖Y‖ := by
  intro Y hY
  let x := ρ.symm ⟨Y, hY⟩
  have hx : (ρ x : L →L[ℂ] L) = Y := congrArg Subtype.val (ρ.apply_symm_apply ⟨Y, hY⟩)
  have hleft : Y.comp J = J.comp (x : K →L[ℂ] K) := by
    ext z
    simpa only [comp_apply, hx] using hJ x z
  have hstar : (star Y).comp J = J.comp (star (x : K →L[ℂ] K)) := by
    ext z
    have hyx : (ρ (star x) : L →L[ℂ] L) = star Y := by
      rw [map_star]
      exact congrArg star hx
    change star Y (J z) = J (((star x : M) : K →L[ℂ] K) z)
    rw [← hyx]
    exact hJ (star x) z
  have hright : J.adjoint.comp Y = (x : K →L[ℂ] K).comp J.adjoint := by
    have ha := congrArg adjoint hstar
    simpa only [adjoint_comp, star_eq_adjoint, adjoint_adjoint] using ha
  have hcomm :
      ((J.comp T).comp J.adjoint) * Y - Y * ((J.comp T).comp J.adjoint) =
        (J.comp (T * (x : K →L[ℂ] K) - (x : K →L[ℂ] K) * T)).comp J.adjoint := by
    ext z
    have h₁ := DFunLike.congr_fun hleft (T (J.adjoint z))
    have h₂ := DFunLike.congr_fun hright z
    simp only [comp_apply] at h₁ h₂
    simp only [sub_apply, ContinuousLinearMap.mul_def, comp_apply, map_sub, h₁, h₂]
  rw [hcomm, ← hx, hρ]
  calc
    _ ≤ ‖J.comp (T * (x : K →L[ℂ] K) - (x : K →L[ℂ] K) * T)‖ * ‖J.adjoint‖ :=
      opNorm_comp_le _ _
    _ ≤ (‖J‖ * ‖T * (x : K →L[ℂ] K) - (x : K →L[ℂ] K) * T‖) * ‖J.adjoint‖ :=
      mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ δ * ‖(x : K →L[ℂ] K)‖ := by
      rw [adjoint.norm_map]
      calc
        _ ≤ 1 * (δ * ‖(x : K →L[ℂ] K)‖) * 1 := by
          gcongr
          exact hT _ x.property
        _ = _ := by simp

lemma transferred_pair
    (J : K →L[ℂ] L)
    (T : K →L[ℂ] K)
    (Q : Vectors ι K →L[ℂ] Vectors ι K) (Q' : Vectors ι L →L[ℂ] Vectors ι L)
    (hQ : Q'.comp (liftCLM J) = (liftCLM J).comp Q)
    (hQa : Q'.adjoint.comp (liftCLM J) = (liftCLM J).comp Q.adjoint)
    (w z : Vectors ι K) (hw : ∀ i, J.adjoint (J (w i)) = w i)
    (hz : ∀ i, J.adjoint (J (z i)) = z i) :
    ⟪(liftCLM (ι := ι) ((J.comp T).comp J.adjoint) * Q' -
      Q' * liftCLM (ι := ι) ((J.comp T).comp J.adjoint)) (liftCLM J w), liftCLM J z⟫_ℂ =
    ⟪(liftCLM (ι := ι) T * Q - Q * liftCLM (ι := ι) T) w, z⟫_ℂ := by
  have hw₁ : liftCLM J.adjoint (liftCLM J w) = w := by ext i; exact hw i
  have hz₁ : liftCLM J.adjoint (liftCLM J z) = z := by ext i; exact hz i
  have hQw : Q' (liftCLM J w) = liftCLM J (Q w) := DFunLike.congr_fun hQ w
  have hQz : Q'.adjoint (liftCLM J z) = liftCLM J (Q.adjoint z) :=
    DFunLike.congr_fun hQa z
  have hadj : (liftCLM (ι := ι) J).adjoint = liftCLM (ι := ι) J.adjoint := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℂ
    intro x
    rw [adjoint_inner_left, lift_inner_adjoint, adjoint_adjoint]
  have hfix₁ : (liftCLM J.adjoint).comp Q' = Q.comp (liftCLM J.adjoint) := by
    simpa only [adjoint_comp, adjoint_adjoint, hadj] using congrArg adjoint hQa
  have hfix₂ : (liftCLM J.adjoint).comp Q'.adjoint = Q.adjoint.comp (liftCLM J.adjoint) := by
    simpa only [adjoint_comp, hadj] using congrArg adjoint hQ
  have hQw₁ : liftCLM J.adjoint (liftCLM J (Q w)) = Q w := by
    rw [← hQw]
    exact (DFunLike.congr_fun hfix₁ (liftCLM J w)).trans (congrArg Q hw₁)
  have hQz₁ : liftCLM J.adjoint (liftCLM J (Q.adjoint z)) = Q.adjoint z := by
    rw [← hQz]
    exact (DFunLike.congr_fun hfix₂ (liftCLM J z)).trans (congrArg (Q.adjoint) hz₁)
  have hD : ∀ x : Vectors ι L,
      liftCLM ((J.comp T).comp J.adjoint) x =
        liftCLM J (liftCLM T (liftCLM J.adjoint x)) := by
    intro x
    ext i
    rfl
  simp only [sub_apply, ContinuousLinearMap.mul_def, comp_apply, inner_sub_left]
  congr 1
  · rw [hQw, hD, hQw₁, lift_inner_adjoint, hz₁]
  · rw [← adjoint_inner_right Q', ← adjoint_inner_right Q, hQz, hD, hw₁,
      lift_inner_adjoint, hQz₁]

end

section Diagonal

variable {n : ℕ} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma scalar_commute
    (U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (hU : ScalarAction U) (T : L →L[ℂ] L) (x : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)
    (hx : x ∈ U) : Commute (liftCLM T) x := by
  obtain ⟨C, hC⟩ := (hU x).mp hx
  show liftCLM T * x = x * liftCLM T
  ext w i
  change T (x w i) = x (liftCLM T w) i
  rw [hC, hC, map_sum]
  simp only [lift_apply, map_smul]

set_option maxHeartbeats 800000 in
private lemma diag_bounds
    (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (P U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (Ω : Vectors (Rows n) L) (e : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)
    (h : PackedModel N P U Ω e) (T : L →L[ℂ] L) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ y ∈ N, ‖T * y - y * T‖ ≤ δ * ‖y‖) :
    (∀ x ∈ P, e * x = x → x * e = x →
      ‖liftCLM T * x - x * liftCLM T‖ ≤ δ * ‖x‖) ∧
    (∀ x ∈ P, x ∈ Set.centralizer (U : Set (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)) →
      ‖liftCLM T * x - x * liftCLM T‖ ≤ δ * ‖x‖) := by
  classical
  obtain ⟨_, _, _, hP, he, hrel⟩ := h
  let i₀ : Rows n := (false, false, none)
  constructor
  · intro x hx hl hr
    obtain ⟨C, hCN, hC⟩ := (hP x).mp hx
    have he' : ∀ w, e w = PiLp.single 2 i₀ (w i₀) := by
      intro w
      ext i
      rw [he, PiLp.single_apply]
      change (if i = i₀ then w i else 0) = (if i = i₀ then w i₀ else 0)
      by_cases hi : i = i₀ <;> simp [hi]
    have hsingle : ∀ z : L, x (PiLp.single 2 i₀ z) i₀ = C i₀ i₀ z := by
      intro z
      rw [hC]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        rw [PiLp.single_eq_of_ne 2 hj, map_zero]
      · simp
    have hform : ∀ w, x w = PiLp.single 2 i₀ (C i₀ i₀ (w i₀)) := by
      intro w
      have hlw : e (x w) = x w := DFunLike.congr_fun hl w
      have hrw : x (e w) = x w := DFunLike.congr_fun hr w
      rw [he'] at hlw hrw
      have hval : x w i₀ = C i₀ i₀ (w i₀) := by rw [← hrw, hsingle]
      rw [← hval]
      exact hlw.symm
    have hn : ‖C i₀ i₀‖ ≤ ‖x‖ := by
      apply opNorm_le_bound _ (norm_nonneg _)
      intro z
      rw [← hsingle]
      calc
        _ ≤ ‖x (PiLp.single 2 i₀ z)‖ := PiLp.norm_apply_le (p := 2) (β := fun _ : Rows n => L) _ _
        _ ≤ ‖x‖ * ‖(PiLp.single 2 i₀ z : Vectors (Rows n) L)‖ := x.le_opNorm _
        _ = _ := by exact congrArg _ (PiLp.norm_single 2 (fun _ : Rows n => L) i₀ _)
    have hm : ∀ w : Vectors (Rows n) L, (liftCLM (ι := Rows n) T * x - x * liftCLM (ι := Rows n) T) w =
        PiLp.single 2 i₀ ((T * C i₀ i₀ - C i₀ i₀ * T) (w i₀)) := by
      intro w
      ext i
      simp only [sub_apply, PiLp.sub_apply, ContinuousLinearMap.mul_def, comp_apply, lift_apply, hform, PiLp.single_apply]
      by_cases hi : i = i₀
      · subst i
        simp
      · simp [hi]
    apply opNorm_le_bound _ (by positivity)
    intro w
    rw [hm, PiLp.norm_single 2 (fun _ : Rows n => L) i₀]
    calc
      _ ≤ ‖T * C i₀ i₀ - C i₀ i₀ * T‖ * ‖w i₀‖ := le_opNorm _ _
      _ ≤ (δ * ‖x‖) * ‖w‖ := by
        exact mul_le_mul ((hT _ (hCN i₀ i₀)).trans
          (mul_le_mul_of_nonneg_left hn hδ)) (PiLp.norm_apply_le (p := 2) (β := fun _ : Rows n => L) _ _) (norm_nonneg _) (by positivity)
  · intro x hx hU
    obtain ⟨y, hy, rfl⟩ := hrel x hx hU
    have hcomm : liftCLM T * liftCLM y - liftCLM y * liftCLM T =
        (liftCLM (T * y - y * T) : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) := by
      ext w i
      rfl
    have hn : ‖y‖ ≤ ‖(liftCLM y : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ := by
      apply opNorm_le_bound _ (norm_nonneg _)
      intro z
      calc
        _ = ‖liftCLM y (PiLp.single 2 i₀ z) i₀‖ := by simp [lift_apply]
        _ ≤ ‖liftCLM y (PiLp.single 2 i₀ z)‖ := PiLp.norm_apply_le (p := 2) (β := fun _ : Rows n => L) _ _
        _ ≤ ‖(liftCLM y : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ *
            ‖(PiLp.single 2 i₀ z : Vectors (Rows n) L)‖ := le_opNorm _ _
        _ = _ := by exact congrArg _ (PiLp.norm_single 2 (fun _ : Rows n => L) i₀ _)
    rw [hcomm]
    exact (lift_opNorm _).trans ((hT _ hy).trans (mul_le_mul_of_nonneg_left hn hδ))

end Diagonal

theorem combine : Claim1 → Claim2 → Claim3 → Claim4 →
    OMA.R_mo_478297_R2_H3_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  intro K _ _ _ _ _ M hM hfac hdif hfin T δ hδ hT n X B Q hX hB hQ w z ε hε
  have hData : DiffuseFiniteFactor M := ⟨hM, hfac, hdif, hfin⟩
  obtain ⟨L, i₁, i₂, i₃, i₄, N, Ω, ρ, J, Q', Y, hN, hρnorm, hY, hQ', hQnorm, hJnorm,
    hJ, hJw, hJz, hIQ, hIQa⟩ := h₁ K M hData n X Q hX hQ w z
  obtain ⟨D, α, P, U, Ω', e, hα, hαnorm, hmodel⟩ := h₂ L N Ω hN n
  let σ : M ≃⋆ₐ[ℂ] D := ρ.trans α
  have hσ : ∀ (y : M) k, (σ y : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) (J k) =
      J ((y : K →L[ℂ] K) k) := by
    intro y k
    change (α (ρ y) : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) (J k) = _
    rw [hα]
    exact hJ y k
  have hσnorm : ∀ y : M,
      ‖(σ y : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ = ‖(y : K →L[ℂ] K)‖ := by
    intro y
    change ‖(α (ρ y) : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L)‖ = _
    rw [hαnorm]
    exact hρnorm y
  let T' := (J.comp T).comp J.adjoint
  have hT' : ∀ y ∈ D, ‖T' * y - y * T'‖ ≤ δ * ‖y‖ :=
    transferred_commutator M D σ J hσ T δ hδ hT hJnorm hσnorm
  let X' : Matrix (Fin n) (Fin n) (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) :=
    fun i j => σ (Y i j)
  have hX' : ∀ i j, X' i j ∈ D := fun i j => (σ (Y i j)).property
  have hActs : Acts X' Q' := by
    intro x i
    rw [hQ' x i]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L => A (x j)) (hα (ρ (Y i j))).symm
  obtain ⟨a, v, u, ξ, η, haP, ha, han, hvU, huU, hv, hu, hv₂, hu₂, hvu, hav, hau,
    hξ, hη, hξn, hηn, htest⟩ :=
    h₃ (Vectors (Rows n) L) D n P U Ω' e hmodel T' X' Q' hX' hActs (liftCLM J w) (liftCLM J z)
  have hcorner := hmodel.2.1
  have hcomm := scalar_commute U hmodel.2.2.1 T'
  have hbounds := diag_bounds D P U Ω' e hmodel T' δ hδ hT'
  obtain ⟨s, hsP, hs, hs₂, hs₀, hscomm⟩ :=
    h₄ _ P Ω' ξ η hmodel.1.2.2.2.1 hmodel.1.2.1 (liftCLM T') a v u
      haP ha han (hcorner.1 hvU) (hcorner.1 huU) hv hu hv₂ hu₂ hvu hav hau
      (hcomm v hvU) (hcomm u huU) hξ hη
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    P, U, Ω', ξ, η, Fintype.card (Rows n), liftCLM T', e, s, ?_, hcorner,
    fun x hx => (hcomm x hx).eq, hbounds.1, hbounds.2, hsP, hs, hs₂, hs₀, ?_, ?_, ?_⟩
  · obtain ⟨hΩ, ht, hc, hb, hf, hd, hi⟩ := hmodel.1
    exact ⟨hΩ, ht, hc, hb, fun x hx hcx => hf x hx hcx, hd, hi⟩
  · refine hξn.trans (mul_le_mul hQnorm ?_ (norm_nonneg _) (norm_nonneg _))
    exact (lift_bound J w).trans (by simpa using mul_le_mul_of_nonneg_right hJnorm (norm_nonneg w))
  · exact hηn.trans ((lift_bound J z).trans
      (by simpa using mul_le_mul_of_nonneg_right hJnorm (norm_nonneg z)))
  · have hB' : B = liftCLM T := by
      ext x i
      exact hB x i
    rw [hscomm, htest, transferred_pair J T Q Q' hIQ hIQa w z hJw hJz, hB']
    exact le_add_of_nonneg_right hε.le

end

end TraceMatrix

namespace TraceRowModel

section
open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

noncomputable section

private abbrev V (ι L : Type) := PiLp 2 (fun _ : ι => L)
private abbrev Op (L : Type) [NormedAddCommGroup L] [NormedSpace ℂ L] := L →L[ℂ] L

section MatrixOperators
variable {ι L : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private def act (A : Matrix ι ι (Op L)) : Op (V ι L) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j : ι, (A i j).comp (PiLp.proj 2 (fun _ : ι => L) j))

private lemma act_apply (A : Matrix ι ι (Op L)) (w : V ι L) (i : ι) :
    act A w i = ∑ j, A i j (w j) := by
  change (∑ j : ι, (A i j).comp (PiLp.proj 2 (fun _ : ι => L) j)) w = _
  simp only [_root_.sum_apply, comp_apply]
  <;> rfl

private lemma act_single_input (A : Matrix ι ι (Op L)) (i j : ι) (x : L) :
    act A (PiLp.single 2 j x) i = A i j x := by
  rw [act_apply, Finset.sum_eq_single j]
  · rw [PiLp.single_eq_same]
  · intro k _ hk
    rw [PiLp.single_eq_of_ne 2 hk, map_zero]
  · simp

private def col (j : ι) : L →L[ℂ] V ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : ι => if i = j then (1 : Op L) else 0))

private lemma col_apply (j : ι) (x : L) : col j x = PiLp.single 2 j x := by
  ext i
  change (if i = j then (1 : Op L) else 0) x = (PiLp.single 2 j x : V ι L) i
  by_cases h : i = j <;> simp [h]

private lemma coord_sum {κ : Type} (s : Finset κ) (f : κ → V ι L) (i : ι) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i :=
  map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => L) i) _ _

private def entry (T : Op (V ι L)) (i j : ι) : Op L :=
  (PiLp.proj 2 (fun _ : ι => L) i).comp (T.comp (col j))

private lemma entry_apply (T : Op (V ι L)) (i j : ι) (x : L) :
    entry T i j x = T (PiLp.single 2 j x) i := by
  change T (col j x) i = _
  rw [col_apply]

private lemma sum_coord (w : V ι L) : ∑ j : ι, PiLp.single 2 j (w j) = w := by
  ext i
  rw [coord_sum, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj.symm]
  · simp

private lemma act_entry (T : Op (V ι L)) : act (Matrix.of (entry T)) = T := by
  ext w i
  rw [act_apply]
  simp only [Matrix.of_apply, entry_apply]
  rw [← coord_sum, ← map_sum, sum_coord]

private lemma act_injective : Function.Injective (act (ι := ι) (L := L)) := by
  intro A B h
  ext i j x
  simpa only [act_single_input] using congrArg (fun T : Op (V ι L) => T (PiLp.single 2 j x) i) h

private def actHom : Matrix ι ι (Op L) →⋆ₐ[ℂ] Op (V ι L) where
  toFun := act
  map_zero' := by ext w i; simp [act_apply]
  map_one' := by
    ext w i
    rw [act_apply, Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro j _ hj
      simp [Matrix.one_apply, hj.symm]
    · simp
  map_add' A B := by
    ext w i
    simp [act_apply, Finset.sum_add_distrib]
  map_mul' A B := by
    ext w i
    change act (A * B) w i = act A (act B w) i
    simp only [act_apply, Matrix.mul_apply, _root_.sum_apply, map_sum,
      ContinuousLinearMap.mul_apply]
    exact Finset.sum_comm
  commutes' c := by
    ext w i
    rw [Algebra.algebraMap_eq_smul_one (A := Op (V ι L))]
    change act (algebraMap ℂ (Matrix ι ι (Op L)) c) w i = c • w i
    rw [act_apply, Finset.sum_eq_single i]
    · simp [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one]
    · intro j _ hj
      simp [Matrix.algebraMap_matrix_apply, hj.symm]
    · simp
  map_star' A := by
    apply ContinuousLinearMap.ext
    intro w
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]
    simp only [PiLp.inner_apply, act_apply, sum_inner, inner_sum, Matrix.star_apply,
      ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]
    exact Finset.sum_comm

private def entryHom {A B : Type} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] [StarModule ℂ A] [StarModule ℂ B]
    (f : A →⋆ₐ[ℂ] B) : Matrix ι ι A →⋆ₐ[ℂ] Matrix ι ι B :=
  { f.toAlgHom.mapMatrix with
    map_star' := by intro X; ext i j; exact map_star f (X j i) }

private def ampHom (N : StarSubalgebra ℂ (Op L)) : Matrix ι ι N →⋆ₐ[ℂ] Op (V ι L) :=
  actHom.comp (entryHom N.subtype)

private def amp (N : StarSubalgebra ℂ (Op L)) : StarSubalgebra ℂ (Op (V ι L)) :=
  (ampHom (ι := ι) N).range

private lemma amp_mem (N : StarSubalgebra ℂ (Op L)) (x : Op (V ι L)) :
    x ∈ amp N ↔ ∀ i j, entry x i j ∈ N := by
  constructor
  · rintro ⟨A, rfl⟩ i j
    have h : entry (ampHom N A) i j = (A i j : Op L) := by
      ext z
      rw [entry_apply]
      exact act_single_input _ i j z
    change entry (ampHom N A) i j ∈ N
    rw [h]
    exact (A i j).property
  · intro h
    exact ⟨Matrix.of fun i j => ⟨entry x i j, h i j⟩, act_entry x⟩

private lemma matrix_action (N : StarSubalgebra ℂ (Op L)) (x : Op (V ι L)) :
    x ∈ amp N ↔ ∃ A : Matrix ι ι (Op L), (∀ i j, A i j ∈ N) ∧
      ∀ (w : V ι L) i, x w i = ∑ j, A i j (w j) := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.map Subtype.val, fun i j => (A i j).property, act_apply _⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨Matrix.of fun i j => ⟨A i j, hA i j⟩, ?_⟩
    ext w i
    exact (act_apply _ w i).trans (h w i).symm

end MatrixOperators

section Amplification
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma entry_act (A : Matrix ι ι (Op L)) (i j : ι) :
    entry (act A) i j = A i j :=
  ContinuousLinearMap.ext fun x => (entry_apply _ i j x).trans (act_single_input A i j x)

private def diagHom : Op L →⋆ₐ[ℂ] Op (V ι L) :=
  actHom.comp
    { Matrix.scalarAlgHom ι ℂ with
      map_star' := by
        intro x
        ext i j
        simp only [Matrix.star_apply, Matrix.scalarAlgHom_apply, Matrix.scalar_apply]
        by_cases h : i = j <;> simp [h, eq_comm] }

private lemma diag_apply (T : Op L) (w : V ι L) (i : ι) : diagHom (ι := ι) (L := L) T w i = T (w i) := by
  change act (Matrix.scalar ι T) w i = _
  rw [act_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Matrix.scalar_apply, h.symm]
  · simp

private lemma diag_injective : Function.Injective (diagHom (ι := ι) (L := L)) := by
  intro x y h
  let i : ι := Classical.choice inferInstance
  ext z
  simpa only [diag_apply, PiLp.single_eq_same] using
    congrArg (fun T : Op (V ι L) => T (PiLp.single 2 i z) i) h

private def diagonal (N : StarSubalgebra ℂ (Op L)) : StarSubalgebra ℂ (Op (V ι L)) :=
  (diagHom.comp N.subtype).range

private def diagIso (N : StarSubalgebra ℂ (Op L)) : N ≃⋆ₐ[ℂ] diagonal (ι := ι) N :=
  StarAlgEquiv.ofInjective (diagHom.comp N.subtype) (diag_injective.comp Subtype.val_injective)

private lemma diag_mul_act (y : Op L) (A : Matrix ι ι (Op L)) :
    diagHom (ι := ι) (L := L) y * act A = act (Matrix.of fun i j => y * A i j) := by
  change actHom (ι := ι) (L := L) (Matrix.scalar ι y) * actHom (ι := ι) (L := L) A = actHom (ι := ι) (L := L) _
  rw [← map_mul]
  apply congrArg (actHom (ι := ι) (L := L))
  apply Matrix.ext
  intro i j
  exact Matrix.diagonal_mul (fun _ : ι => y) A i j

private lemma act_mul_diag (A : Matrix ι ι (Op L)) (y : Op L) :
    act A * diagHom (ι := ι) (L := L) y = act (Matrix.of fun i j => A i j * y) := by
  change actHom (ι := ι) (L := L) A * actHom (ι := ι) (L := L) (Matrix.scalar ι y) = actHom (ι := ι) (L := L) _
  rw [← map_mul]
  apply congrArg (actHom (ι := ι) (L := L))
  apply Matrix.ext
  intro i j
  exact Matrix.mul_diagonal (fun _ : ι => y) A i j

private lemma diag_commutes (N : StarSubalgebra ℂ (Op L)) (y : Op L)
    (hy : y ∈ Set.centralizer (N : Set (Op L))) :
    diagHom (ι := ι) (L := L) y ∈ Set.centralizer (amp (ι := ι) N : Set (Op (V ι L))) := by
  rintro x ⟨A, rfl⟩
  change act (A.map Subtype.val) * diagHom (ι := ι) (L := L) y = diagHom (ι := ι) (L := L) y * act (A.map Subtype.val)
  rw [act_mul_diag, diag_mul_act]
  apply congrArg act
  apply Matrix.ext
  intro i j
  exact hy (A i j : Op L) (A i j).property

private lemma amp_bicomm (N : StarSubalgebra ℂ (Op L))
    (hN : Set.centralizer (Set.centralizer (N : Set (Op L))) = N) :
    Set.centralizer (Set.centralizer (amp (ι := ι) N : Set (Op (V ι L)))) = (amp (ι := ι) N : Set (Op (V ι L))) := by
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro x hx
  rw [SetLike.mem_coe, amp_mem]
  intro i j
  rw [← SetLike.mem_coe, ← hN]
  intro y hy
  have h := hx (diagHom (ι := ι) (L := L) y) (diag_commutes N y hy)
  rw [← act_entry x] at h
  rw [diag_mul_act, act_mul_diag] at h
  exact congrArg (fun A : Matrix ι ι (Op L) => A i j) (act_injective h)

private def scalarHom : Matrix ι ι ℂ →⋆ₐ[ℂ] Op (V ι L) :=
  actHom.comp (entryHom (StarAlgHom.ofId ℂ (Op L)))

private def scalars : StarSubalgebra ℂ (Op (V ι L)) := (scalarHom (ι := ι) (L := L)).range

private lemma scalar_apply (A : Matrix ι ι ℂ) (w : V ι L) (i : ι) :
    scalarHom (ι := ι) (L := L) A w i = ∑ j, A i j • w j := by
  rw [show scalarHom (ι := ι) (L := L) A = act (A.map (algebraMap ℂ (Op L))) from rfl, act_apply]
  simp [Algebra.algebraMap_eq_smul_one]

private lemma scalars_le_amp (N : StarSubalgebra ℂ (Op L)) :
    scalars (ι := ι) (L := L) ≤ amp N := by
  rintro x ⟨A, rfl⟩
  rw [amp_mem]
  intro i j
  change entry (act (A.map (algebraMap ℂ (Op L)))) i j ∈ N
  rw [entry_act]
  exact N.algebraMap_mem _

private lemma scalar_action (x : Op (V ι L)) :
    x ∈ scalars (ι := ι) (L := L) ↔ ∃ A : Matrix ι ι ℂ, ∀ (w : V ι L) i, x w i = ∑ j, A i j • w j := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A, scalar_apply A⟩
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    ext w i
    exact (scalar_apply A w i).trans (hA w i).symm

private lemma unit_matrix_eq (i j : ι) :
    scalarHom (L := L) (Matrix.single i j (1 : ℂ)) =
      act (Matrix.single i j (1 : Op L)) := by
  apply congrArg act
  apply Matrix.ext
  intro k l
  change algebraMap ℂ (Op L) (Matrix.single i j (1 : ℂ) k l) = _
  by_cases hk : k = i <;> by_cases hl : l = j <;>
    simp [Matrix.single, hk, hl, eq_comm]

private lemma matrix_units_commute_iff (A : Matrix ι ι (Op L)) (i₀ : ι)
    (h : ∀ i j, Matrix.single i j 1 * A = A * Matrix.single i j 1) :
    A = Matrix.scalar ι (A i₀ i₀) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.scalar_apply, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same]
      using (congrArg (fun B : Matrix ι ι (Op L) => B i i₀) (h i i₀)).symm
  · have hz : (A * Matrix.single i i (1 : Op L)) i j = 0 := by
      simp [Matrix.mul_apply, Matrix.single, hij]
    simpa [Matrix.scalar_apply, hij, Matrix.single_mul_apply_same, hz] using
      congrArg (fun B : Matrix ι ι (Op L) => B i j) (h i i)

private lemma amp_relative (N : StarSubalgebra ℂ (Op L)) (x : Op (V ι L)) (hx : x ∈ amp N)
    (hc : x ∈ Set.centralizer (scalars (ι := ι) (L := L) : Set (Op (V ι L)))) :
    ∃ y ∈ N, x = diagHom (ι := ι) (L := L) y := by
  let i₀ : ι := Classical.choice inferInstance
  let A := Matrix.of (entry x)
  have hxA : x = act A := (act_entry x).symm
  refine ⟨entry x i₀ i₀, (amp_mem N x).mp hx i₀ i₀, ?_⟩
  have h i j : act (Matrix.single i j (1 : Op L)) * act A =
      act A * act (Matrix.single i j (1 : Op L)) := by
    rw [← hxA, ← unit_matrix_eq]
    exact hc _ ⟨Matrix.single i j 1, rfl⟩
  have hA := matrix_units_commute_iff A i₀ (fun i j => by
    apply act_injective
    exact (map_mul (actHom (ι := ι) (L := L)) _ _).trans ((h i j).trans (map_mul (actHom (ι := ι) (L := L)) _ _).symm))
  exact hxA.trans (congrArg act hA)

private lemma amp_center (N : StarSubalgebra ℂ (Op L))
    (hN : ∀ x ∈ N, x ∈ Set.centralizer (N : Set (Op L)) → ∃ c : ℂ, x = c • (1 : Op L))
    (x : Op (V ι L)) (hx : x ∈ amp N) (hc : x ∈ Set.centralizer (amp (ι := ι) N : Set (Op (V ι L)))) :
    ∃ c : ℂ, x = c • (1 : Op (V ι L)) := by
  obtain ⟨y, hy, rfl⟩ := amp_relative N x hx (fun t ht => hc t (scalars_le_amp N ht))
  have hyc : y ∈ Set.centralizer (N : Set (Op L)) := by
    intro t ht
    change t ∈ N at ht
    apply diag_injective (ι := ι)
    rw [map_mul, map_mul]
    apply hc
    change diagHom (ι := ι) (L := L) t ∈ amp N
    rw [amp_mem]
    intro i j
    change entry (act (Matrix.scalar ι t)) i j ∈ N
    rw [entry_act]
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h, ht]
  obtain ⟨c, rfl⟩ := hN y hy hyc
  exact ⟨c, by rw [map_smul, map_one]⟩

end Amplification

section TracialAmplification
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma diag_bicomm (N : StarSubalgebra ℂ (Op L))
    (hN : Set.centralizer (Set.centralizer (N : Set (Op L))) = N) :
    Set.centralizer (Set.centralizer (diagonal (ι := ι) N : Set (Op (V ι L)))) = (diagonal (ι := ι) N : Set (Op (V ι L))) := by
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro x hx
  have hxU : x ∈ Set.centralizer (scalars (ι := ι) (L := L) : Set (Op (V ι L))) := by
    rintro s ⟨A, rfl⟩
    apply hx
    rintro t ⟨y, rfl⟩
    ext w i
    change diagHom (ι := ι) (L := L) (y : Op L) (scalarHom (ι := ι) (L := L) A w) i = scalarHom (ι := ι) (L := L) A (diagHom (ι := ι) (L := L) (y : Op L) w) i
    simp only [diag_apply, scalar_apply, map_sum, map_smul]
  obtain ⟨y, _, rfl⟩ := amp_relative (⊤ : StarSubalgebra ℂ (Op L)) x
    ((amp_mem _ _).mpr (fun _ _ => trivial)) hxU
  have hy : y ∈ N := by
    rw [← SetLike.mem_coe, ← hN]
    intro z hz
    apply diag_injective (ι := ι)
    rw [map_mul, map_mul]
    apply hx
    rintro t ⟨a, rfl⟩
    change diagHom (ι := ι) (L := L) (a : Op L) * diagHom (ι := ι) (L := L) z = diagHom (ι := ι) (L := L) z * diagHom (ι := ι) (L := L) (a : Op L)
    rw [← map_mul, ← map_mul, hz _ a.property]
  exact ⟨⟨y, hy⟩, rfl⟩

private lemma diag_center (N : StarSubalgebra ℂ (Op L))
    (hN : ∀ x ∈ N, x ∈ Set.centralizer (N : Set (Op L)) → ∃ c : ℂ, x = c • (1 : Op L))
    (x : Op (V ι L)) (hx : x ∈ diagonal N)
    (hc : x ∈ Set.centralizer (diagonal (ι := ι) N : Set (Op (V ι L)))) :
    ∃ c : ℂ, x = c • (1 : Op (V ι L)) := by
  obtain ⟨y, rfl⟩ := hx
  have hy : (y : Op L) ∈ Set.centralizer (N : Set (Op L)) := by
    intro t ht
    apply diag_injective (ι := ι)
    rw [map_mul, map_mul]
    exact hc (diagHom (ι := ι) (L := L) t) ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨c, h⟩ := hN y y.property hy
  exact ⟨c, by change diagHom (ι := ι) (L := L) (y : Op L) = _; rw [h, map_smul, map_one]⟩

private def pack (N : StarSubalgebra ℂ (Op L)) : Matrix ι ι N →⋆ₐ[ℂ] Op (V ι (V ι L)) :=
  (ampHom (diagonal N)).comp (entryHom ((diagHom.comp N.subtype).rangeRestrict))

private lemma pack_range (N : StarSubalgebra ℂ (Op L)) :
    (pack (ι := ι) N).range = amp (diagonal (ι := ι) N) := by
  ext x
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨B, rfl⟩
    refine ⟨Matrix.of fun i j => (diagIso N).symm (B i j), ?_⟩
    let F := ampHom (ι := ι) (L := V ι L) (diagonal N)
    change F (Matrix.of fun i j => diagIso N ((diagIso N).symm (B i j))) = F B
    apply congrArg F
    apply Matrix.ext
    intro i j
    exact (diagIso N).apply_symm_apply (B i j)

private def rawVector (Ω : L) : V ι (V ι L) :=
  WithLp.toLp 2 fun i => PiLp.single 2 i Ω

private lemma pack_apply_raw (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (A : Matrix ι ι N) (i j : ι) :
    pack (ι := ι) N A (rawVector Ω) i j = (A i j : Op L) Ω := by
  change act (Matrix.of fun i j => diagHom (ι := ι) (L := L) (A i j : Op L)) (rawVector Ω) i j = _
  rw [act_apply, coord_sum]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [diag_apply]
    simp [rawVector]
  · intro k _ hk
    rw [diag_apply]
    change (A i k : Op L) ((PiLp.single 2 k Ω : V ι L) j) = 0
    rw [PiLp.single_eq_of_ne 2 hk.symm, map_zero]
  · simp

private lemma inner_single_coord (x : V ι L) (i : ι) (Ω : L) :
    ⟪x, PiLp.single 2 i Ω⟫_ℂ = ⟪x i, Ω⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, inner_zero_right]
  · simp

private lemma raw_trace_formula (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (A : Matrix ι ι N) :
    ⟪pack (ι := ι) N A (rawVector Ω), rawVector Ω⟫_ℂ = ∑ i, ⟪(A i i : Op L) Ω, Ω⟫_ℂ := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪pack (ι := ι) N A (rawVector Ω) i, PiLp.single 2 i Ω⟫_ℂ = _
  rw [inner_single_coord, pack_apply_raw]

private lemma raw_tracial (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (htr : ∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (x : Op (V ι (V ι L))) (hx : x ∈ amp (diagonal N))
    (y : Op (V ι (V ι L))) (hy : y ∈ amp (diagonal N)) :
    ⟪(x * y) (rawVector Ω), rawVector Ω⟫_ℂ = ⟪(y * x) (rawVector Ω), rawVector Ω⟫_ℂ := by
  rw [← pack_range] at hx hy
  obtain ⟨A, rfl⟩ := hx
  obtain ⟨B, rfl⟩ := hy
  let F := pack (ι := ι) N
  change ⟪(F A * F B) (rawVector Ω), rawVector Ω⟫_ℂ =
    ⟪(F B * F A) (rawVector Ω), rawVector Ω⟫_ℂ
  rw [← map_mul, ← map_mul]
  change ⟪pack (ι := ι) N (A * B) (rawVector Ω), rawVector Ω⟫_ℂ =
    ⟪pack (ι := ι) N (B * A) (rawVector Ω), rawVector Ω⟫_ℂ
  rw [raw_trace_formula, raw_trace_formula]
  have hsum (g : ι → N) :
      ⟪((∑ j, g j : N) : Op L) Ω, Ω⟫_ℂ = ∑ j, ⟪(g j : Op L) Ω, Ω⟫_ℂ := by
    change ⟪N.subtype (∑ j, g j) Ω, Ω⟫_ℂ = _
    rw [map_sum, _root_.sum_apply, sum_inner]
    rfl
  simp only [Matrix.mul_apply, hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact htr _ (A i j).property _ (B j i).property

private lemma raw_cyclic (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (hc : Dense {ξ : L | ∃ x ∈ N, ξ = x Ω}) :
    DenseRange (fun A : Matrix ι ι N => pack (ι := ι) N A (rawVector Ω)) := by
  have hd : DenseRange (fun x : N => (x : Op L) Ω) := by
    apply hc.mono
    rintro ξ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let f : (ι → N) → V ι L := fun a => WithLp.toLp 2 fun i => (a i : Op L) Ω
  have hf : DenseRange f :=
    (PiLp.homeomorph 2 (fun _ : ι => L)).symm.surjective.denseRange.comp
      (DenseRange.piMap (fun _ : ι => hd)) (PiLp.homeomorph 2 (fun _ : ι => L)).symm.continuous
  have hg : DenseRange (fun a : ι → ι → N => WithLp.toLp 2 fun i => f (a i)) :=
    (PiLp.homeomorph 2 (fun _ : ι => V ι L)).symm.surjective.denseRange.comp
      (DenseRange.piMap (fun _ : ι => hf))
      (PiLp.homeomorph 2 (fun _ : ι => V ι L)).symm.continuous
  apply hg.mono
  rintro _ ⟨a, rfl⟩
  refine ⟨Matrix.of a, ?_⟩
  ext i j
  exact pack_apply_raw N Ω (Matrix.of a) i j

private def traceScale (ι : Type) [Fintype ι] : ℂ := ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ)

private def traceVector (Ω : L) : V ι (V ι L) := traceScale ι • rawVector Ω

private lemma traceScale_ne : traceScale ι ≠ 0 := by
  have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  simp [traceScale, (Real.sqrt_pos.2 h).ne']

private lemma traceVector_norm (Ω : L) (hΩ : ‖Ω‖ = 1) :
    ‖(traceVector Ω : V ι (V ι L))‖ = 1 := by
  have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hraw : ‖(rawVector Ω : V ι (V ι L))‖ = Real.sqrt (Fintype.card ι : ℝ) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq h.le (norm_nonneg _)).2
    symm
    rw [PiLp.norm_sq_eq_of_L2]
    simp [rawVector, PiLp.norm_single, hΩ]
  rw [traceVector, norm_smul, hraw, traceScale, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne']

private lemma traceVector_tracial (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (htr : ∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (x : Op (V ι (V ι L))) (hx : x ∈ amp (diagonal N))
    (y : Op (V ι (V ι L))) (hy : y ∈ amp (diagonal N)) :
    ⟪(x * y) (traceVector Ω), traceVector Ω⟫_ℂ =
      ⟪(y * x) (traceVector Ω), traceVector Ω⟫_ℂ := by
  simp only [traceVector, map_smul, inner_smul_left, inner_smul_right, raw_tracial N Ω htr x hx y hy]

private lemma traceVector_cyclic (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (hc : Dense {ξ : L | ∃ x ∈ N, ξ = x Ω}) :
    Dense {ξ : V ι (V ι L) | ∃ x ∈ amp (diagonal N), ξ = x (traceVector Ω)} := by
  let e : V ι (V ι L) ≃ₜ V ι (V ι L) :=
    Homeomorph.smulOfNeZero (traceScale ι) (traceScale_ne (ι := ι))
  have hd := e.surjective.denseRange.comp (raw_cyclic (ι := ι) N Ω hc) e.continuous
  apply hd.mono
  rintro _ ⟨A, rfl⟩
  refine ⟨pack (ι := ι) N A, ?_, ?_⟩
  · rw [← pack_range]
    exact ⟨A, rfl⟩
  · exact (map_smul (pack (ι := ι) N A) _ _).symm

end TracialAmplification

section MinimalInProjections

open scoped ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def MinimalIn (P : StarSubalgebra ℂ (Op E)) (p : Op E) : Prop :=
  ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p

private lemma kerProjection_commutes (a y : Op E) (hy : Commute a y)
    (hys : Commute a (star y)) :
    letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
    Commute y a.ker.starProjection := by
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have hinv (t : Op E) (ht : Commute a t) (w : E) (hw : w ∈ a.ker) :
      t w ∈ a.ker := by
    change a (t w) = 0
    have he : a (t w) = t (a w) := DFunLike.congr_fun ht.eq w
    rw [he, show a w = 0 from hw, map_zero]
  change y * a.ker.starProjection = a.ker.starProjection * y
  ext w
  change y (a.ker.starProjection w) = a.ker.starProjection (y w)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hinv y hy _ (a.ker.starProjection_apply_mem _))
  intro v hv
  rw [← map_sub, ← adjoint_inner_right]
  exact Submodule.starProjection_inner_eq_zero _ _ (hinv (star y) hys _ hv)

private def suppOp (a : Op E) : Op E := a.kerᗮ.starProjection

private lemma suppOp_proj (a : Op E) : IsStarProjection (suppOp a) :=
  isStarProjection_starProjection

private lemma suppOp_mem (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P) (a : Op E) (ha : a ∈ P) :
    suppOp a ∈ P := by
  rw [← SetLike.mem_coe, ← hP]
  intro y hy
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have hys := Set.star_mem_centralizer' (fun _ hz => P.star_mem' hz) hy
  have h := kerProjection_commutes a y (hy a ha) (hys a ha)
  change y * a.kerᗮ.starProjection = a.kerᗮ.starProjection * y
  rw [Submodule.starProjection_orthogonal, ← ContinuousLinearMap.one_def, mul_sub, sub_mul, mul_one, one_mul, h.eq]

private lemma suppOp_kill (a : Op E) (w : E) (hw : a w = 0) : suppOp a w = 0 := by
  exact (Submodule.starProjection_apply_eq_zero_iff a.kerᗮ).2 (Submodule.le_orthogonal_orthogonal _ hw)

private lemma mul_suppOp (a : Op E) : a * suppOp a = a := by
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have h : a * a.ker.starProjection = 0 := by
    ext w
    exact a.ker.starProjection_apply_mem w
  change a * a.kerᗮ.starProjection = a
  rw [Submodule.starProjection_orthogonal, ← ContinuousLinearMap.one_def, mul_sub, mul_one, h, sub_zero]

private lemma suppOp_ne (a : Op E) (ha : a ≠ 0) : suppOp a ≠ 0 := by
  intro h
  apply ha
  simpa [h] using (mul_suppOp a).symm

private lemma suppOp_mul (a p : Op E) (hp : a * p = a) : suppOp a * p = suppOp a := by
  ext w
  have h : a (p w - w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hp w
  have hk := suppOp_kill a (p w - w) h
  rw [map_sub, sub_eq_zero] at hk
  exact hk

private lemma minimal_support (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hm : MinimalIn P p) (a : Op E) (ha : a ∈ P) (han : a ≠ 0) (hap : a * p = a) :
    suppOp a = p :=
  (hm _ (suppOp_mem P hP a ha) (suppOp_proj a) (suppOp_mul a p hap)).resolve_left (suppOp_ne a han)

private def supportedAlgebra (P : StarSubalgebra ℂ (Op E)) (p : Op E)
    (hp : IsSelfAdjoint p) : NonUnitalStarSubalgebra ℝ (Op E) where
  carrier := {a | a ∈ P ∧ p * a = a ∧ a * p = a}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, hpa, hap⟩ ⟨hb, hpb, hbp⟩
    exact ⟨P.add_mem ha hb, by rw [mul_add, hpa, hpb], by rw [add_mul, hap, hbp]⟩
  mul_mem' := by
    rintro a b ⟨ha, hpa, hap⟩ ⟨hb, hpb, hbp⟩
    exact ⟨P.mul_mem ha hb, by rw [← mul_assoc, hpa], by rw [mul_assoc, hbp]⟩
  smul_mem' := by
    rintro c a ⟨ha, hpa, hap⟩
    refine ⟨?_, by rw [mul_smul_comm, hpa], by rw [smul_mul_assoc, hap]⟩
    exact P.smul_mem ha (c : ℂ)
  star_mem' := by
    rintro a ⟨ha, hpa, hap⟩
    refine ⟨P.star_mem' ha, ?_, ?_⟩
    · simpa only [star_mul, hp.star_eq] using congrArg star hap
    · simpa only [star_mul, hp.star_eq] using congrArg star hpa

private lemma cfc_supported (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hp : IsSelfAdjoint p) (a : Op E) (ha : IsSelfAdjoint a)
    (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) (f : ℝ → ℝ) :
    cfcₙ f a ∈ supportedAlgebra P p hp := by
  have hclosedP : IsClosed (P : Set (Op E)) := hP ▸ Set.isClosed_centralizer _
  have hcl : IsClosed (supportedAlgebra P p hp : Set (Op E)) := by
    exact hclosedP.inter ((isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id))
  apply NonUnitalStarAlgebra.elemental.le_of_mem hcl (show a ∈ supportedAlgebra P p hp from ⟨haP, hal, har⟩)
  exact range_cfcₙ_subset ℝ ha ⟨f, rfl⟩

private lemma minimal_sign (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hpp : IsStarProjection p) (hm : MinimalIn P p)
    (a : Op E) (ha : IsSelfAdjoint a) (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) :
    0 ≤ a ∨ 0 ≤ -a := by
  let b := cfcₙ ((·⁺ : ℝ → ℝ)) a
  let c := cfcₙ ((·⁻ : ℝ → ℝ)) a
  have hbdef : b = a⁺ := rfl
  have hcdef : c = a⁻ := rfl
  have hb : b ∈ supportedAlgebra P p hpp.isSelfAdjoint :=
    cfc_supported P hP p hpp.isSelfAdjoint a ha haP hal har _
  have hc : c ∈ supportedAlgebra P p hpp.isSelfAdjoint :=
    cfc_supported P hP p hpp.isSelfAdjoint a ha haP hal har _
  change b ∈ P ∧ p * b = b ∧ b * p = b at hb
  change c ∈ P ∧ p * c = c ∧ c * p = c at hc
  by_cases hbz : b = 0
  · right
    rw [← CFC.posPart_sub_negPart a ha, ← hbdef, ← hcdef, hbz, zero_sub, neg_neg, hcdef]
    exact CFC.negPart_nonneg _
  · left
    have h := minimal_support P hP p hm b hb.1 hbz hb.2.2
    have hbc : b * c = 0 := by rw [hbdef, hcdef, CFC.posPart_mul_negPart]
    have hcz : c = 0 := by
      ext w
      have hk : b (c w) = 0 := DFunLike.congr_fun hbc w
      have hs := suppOp_kill b (c w) hk
      rw [h] at hs
      exact (DFunLike.congr_fun hc.2.1 w).symm.trans hs
    rw [← CFC.posPart_sub_negPart a ha, ← hbdef, ← hcdef, hcz, sub_zero, hbdef]
    exact CFC.posPart_nonneg _

private lemma positive_kill (a : Op E) (h : 0 ≤ a) (w : E)
    (hw : (⟪a w, w⟫_ℂ).re = 0) : a w = 0 := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  change (⟪b.adjoint (b w), w⟫_ℂ).re = 0 at hw
  rw [adjoint_inner_left] at hw
  change RCLike.re (K := ℂ) ⟪b w, b w⟫_ℂ = 0 at hw
  rw [inner_self_eq_norm_sq] at hw
  have hz : b w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b w)])
  change b.adjoint (b w) = 0
  rw [hz, map_zero]

private lemma minimal_scalar (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hpP : p ∈ P) (hpp : IsStarProjection p) (hpn : p ≠ 0) (hm : MinimalIn P p)
    (a : Op E) (ha : IsSelfAdjoint a) (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) :
    ∃ r : ℝ, a = (r : ℂ) • p := by
  have hp2 : p * p = p := hpp.isIdempotentElem
  have hex : ∃ t, p t ≠ 0 := by
    by_contra! h
    exact hpn (ContinuousLinearMap.ext h)
  obtain ⟨t, ht⟩ := hex
  let w := p t
  have hw : w ≠ 0 := ht
  have hpw : p w = w := DFunLike.congr_fun hp2 t
  let r := (⟪a w, w⟫_ℂ).re / ‖w‖ ^ 2
  let b := a - (r : ℂ) • p
  have hb : IsSelfAdjoint b := by
    exact ha.sub (by
      show star ((r : ℂ) • p) = _
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, hpp.isSelfAdjoint.star_eq])
  have hbP : b ∈ P := P.sub_mem haP (P.smul_mem hpP _)
  have hbl : p * b = b := by dsimp [b]; rw [mul_sub, mul_smul_comm, hal, hp2]
  have hbr : b * p = b := by dsimp [b]; rw [sub_mul, smul_mul_assoc, har, hp2]
  have hbw : (⟪b w, w⟫_ℂ).re = 0 := by
    dsimp [b]
    rw [sub_apply, smul_apply, hpw, inner_sub_left]
    change (⟪a w, w⟫_ℂ - ⟪(r : ℂ) • w, w⟫_ℂ).re = 0
    rw [inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re]
    rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (⟪a w, w⟫_ℂ).re - r * RCLike.re (K := ℂ) ⟪w, w⟫_ℂ = 0
    rw [inner_self_eq_norm_sq]
    apply sub_eq_zero.mpr
    symm
    exact (eq_div_iff_mul_eq (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))).mp rfl
  have hk : b w = 0 := by
    rcases minimal_sign P hP p hpp hm b hb hbP hbl hbr with h | h
    · exact positive_kill b h w hbw
    · have hn : (⟪(-b) w, w⟫_ℂ).re = 0 := by simp [hbw]
      simpa using positive_kill (-b) h w hn
  refine ⟨r, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hs := suppOp_kill b w hk
  rw [minimal_support P hP p hm b hbP hn hbr, hpw] at hs
  exact hw hs

end MinimalInProjections

section Corners
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma star_single_matrix {A : Type} [AddMonoid A] [StarAddMonoid A]
    (i j : ι) (a : A) : star (Matrix.single i j a) = Matrix.single j i (star a) := by
  exact Matrix.conjTranspose_single _ _ _

private def place (i : ι) (x : Op L) : Op (V ι L) := actHom (ι := ι) (L := L) (Matrix.single i i x)

private lemma place_inj (i : ι) : Function.Injective (place (L := L) i) := by
  intro a b h
  simpa using congrArg (fun X : Matrix ι ι (Op L) => X i i) (act_injective h)

private lemma place_zero (i : ι) : place (L := L) i 0 = 0 := by
  simp [place]

private lemma place_mul (i : ι) (x y : Op L) : place i (x * y) = place i x * place i y := by
  rw [place, place, place, ← map_mul, Matrix.single_mul_single_same]

private lemma place_star (i : ι) (x : Op L) : place i (star x) = star (place i x) := by
  rw [place, place, ← map_star, star_single_matrix]

private lemma place_proj (i : ι) {x : Op L} : IsStarProjection (place i x) ↔ IsStarProjection x := by
  constructor
  · intro h
    exact ⟨place_inj i (by rw [place_mul]; exact h.isIdempotentElem),
      place_inj i (by rw [place_star]; exact h.isSelfAdjoint.star_eq)⟩
  · intro h
    exact ⟨by change place i x * place i x = place i x; rw [← place_mul, h.isIdempotentElem.eq],
      by change star (place i x) = place i x; rw [← place_star, h.isSelfAdjoint.star_eq]⟩

private lemma place_mem (N : StarSubalgebra ℂ (Op L)) (i : ι) (x : Op L) (hx : x ∈ N) :
    place i x ∈ amp N := by
  rw [amp_mem]
  intro k l
  change entry (act (Matrix.single i i x)) k l ∈ N
  rw [entry_act]
  simp only [Matrix.single_apply]
  split
  · exact hx
  · exact N.zero_mem

private lemma place_apply (i : ι) (w : V ι L) (k : ι) :
    place i (1 : Op L) w k = if k = i then w k else 0 := by
  change act (Matrix.single i i (1 : Op L)) w k = _
  rw [act_apply]
  by_cases hk : k = i
  · subst k
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.single, Ne.symm hj]
    · simp
  · simp [Matrix.single, hk, Ne.symm hk]

private lemma place_extract (i : ι) (q : Op (V ι L))
    (hl : place i (1 : Op L) * q = q) (hr : q * place i (1 : Op L) = q) :
    q = place i (entry q i i) := by
  have heq : place i (1 : Op L) * q * place i (1 : Op L) = q := by rw [hl, hr]
  have h : place i (1 : Op L) * q * place i (1 : Op L) = place i (entry q i i) := by
    conv_lhs => rw [← act_entry q]
    change actHom (ι := ι) (L := L) (Matrix.single i i 1) * actHom (ι := ι) (L := L) (Matrix.of (entry q)) *
      actHom (ι := ι) (L := L) (Matrix.single i i 1) = actHom (ι := ι) (L := L) (Matrix.single i i (entry q i i))
    rw [← map_mul, ← map_mul, Matrix.single_mul_mul_single, one_mul, mul_one]
    rfl
  exact heq.symm.trans h

private lemma min_corner_transfer (P : StarSubalgebra ℂ (Op L)) (p x : Op L)
    (hmin : MinimalIn P p) (hx : x ∈ P)
    (hxp : x * p = x) (hpx : p * star x = star x)
    (r : ℝ) (hr : r ≠ 0) (hxx : star x * x = (r : ℂ) • p) :
    let q := (r : ℂ)⁻¹ • (x * star x)
    q ∈ P ∧ IsStarProjection q ∧ MinimalIn P q ∧ (p ≠ 0 → q ≠ 0) := by
  intro q
  let c : ℂ := (r : ℂ)⁻¹
  let y := c • star x
  have hc : star c = c := by simp [c, Complex.star_def]
  have hy : y ∈ P := P.smul_mem (P.star_mem' hx) _
  have hyx : y * x = p := by
    rw [show y * x = c • (star x * x) by simp [y, smul_mul_assoc],
      hxx, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hr), one_smul]
  have hxy : x * y = q := by simp [y, q, c, mul_smul_comm]
  have hyq : p * y = y := by simp [y, mul_smul_comm, hpx]
  have hqs : star q = q := by
    change star (c • (x * star x)) = _
    rw [star_smul, hc, star_mul, star_star]
  have hq2 : q * q = q := by
    rw [← hxy, mul_assoc, ← mul_assoc y x y, hyx, hyq]
  refine ⟨hxy ▸ P.mul_mem hx hy, ⟨hq2, hqs⟩, ?_, ?_⟩
  · intro t ht htp htq
    have hqt : q * t = t := by
      simpa only [star_mul, hqs, htp.isSelfAdjoint.star_eq] using congrArg star htq
    let u := y * t * x
    have hus : star u = u := by
      simp [u, y, star_mul, star_smul, hc, htp.isSelfAdjoint.star_eq,
        smul_mul_assoc, mul_smul_comm, mul_assoc]
    have hu2 : u * u = u := by
      change (y * t * x) * (y * t * x) = y * t * x
      calc
        _ = y * (t * (x * y) * t) * x := by noncomm_ring
        _ = _ := by rw [hxy, htq, htp.isIdempotentElem.eq]
    have hup : u * p = u := by dsimp only [u]; rw [mul_assoc, hxp]
    have hre : x * u * y = t := by
      calc
        _ = (x * y) * t * (x * y) := by dsimp [u]; noncomm_ring
        _ = t := by rw [hxy, hqt, htq]
    rcases hmin u (P.mul_mem (P.mul_mem hy ht) hx) ⟨hu2, hus⟩ hup with huz | hup
    · left
      simpa [huz] using hre.symm
    · right
      rw [hup, hxp, hxy] at hre
      exact hre.symm
  · intro hpn hqz
    have : y * q * x = p := by
      rw [← hxy, ← mul_assoc y x y, hyx, hyq, hyx]
    rw [hqz, mul_zero, zero_mul] at this
    exact hpn this.symm

private lemma amp_diffuse (N : StarSubalgebra ℂ (Op L))
    (hN : Set.centralizer (Set.centralizer (N : Set (Op L))) = N)
    (hn : ¬ ∃ p ∈ N, IsStarProjection p ∧ p ≠ 0 ∧ MinimalIn N p) :
    ¬ ∃ p ∈ amp (ι := ι) N, IsStarProjection p ∧ p ≠ 0 ∧ MinimalIn (amp N) p := by
  rintro ⟨p, hpP, hp, hpn, hmin⟩
  have hex : ∃ i : ι, place i (1 : Op L) * p ≠ 0 := by
    by_contra! h
    apply hpn
    ext w i
    simpa only [ContinuousLinearMap.mul_def, comp_apply, place_apply, if_pos rfl, ite_true, zero_apply] using
      congrArg (fun T : Op (V ι L) => T w i) (h i)
  obtain ⟨i, hi⟩ := hex
  let P := amp (ι := ι) N
  let e := place i (1 : Op L)
  let x := e * p
  have h1 : IsStarProjection (1 : Op L) :=
    ⟨by change (1 : Op L) * 1 = 1; exact mul_one _, IsSelfAdjoint.one _⟩
  have he : IsStarProjection e := (place_proj i).2 h1
  have hx : x ∈ P := P.mul_mem (place_mem N i 1 N.one_mem) hpP
  have hxp : x * p = x := by dsimp only [x]; rw [mul_assoc, hp.isIdempotentElem.eq]
  have hpx : p * star x = star x := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hxp
  have hpstar : IsSelfAdjoint (star x * x) := by simp [IsSelfAdjoint, star_mul]
  have hxxr : (star x * x) * p = star x * x := by rw [mul_assoc, hxp]
  have hxxl : p * (star x * x) = star x * x := by rw [← mul_assoc, hpx]
  obtain ⟨r, hr⟩ := minimal_scalar P (amp_bicomm N hN) p hpP hp hpn hmin
    (star x * x) hpstar (P.mul_mem (P.star_mem' hx) hx) hxxl hxxr
  have hrn : r ≠ 0 := by
    intro hz
    have hz' : star x * x = 0 := by simp [hr, hz]
    exact hi ((CStarRing.star_mul_self_eq_zero_iff x).1 hz')
  let q := (r : ℂ)⁻¹ • (x * star x)
  obtain ⟨hqP, hq, hqm, hqn⟩ := min_corner_transfer P p x hmin hx hxp hpx r hrn hr
  change q ∈ P at hqP
  change IsStarProjection q at hq
  change MinimalIn P q at hqm
  change p ≠ 0 → q ≠ 0 at hqn
  have hex' : e * x = x := by dsimp only [x]; rw [← mul_assoc, he.isIdempotentElem.eq]
  have hel : e * q = q := by dsimp only [q]; rw [mul_smul_comm, ← mul_assoc, hex']
  have her : q * e = q := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hel
  have hrepr : q = place i (entry q i i) := place_extract i q hel her
  let a := entry q i i
  have haP : a ∈ N := (amp_mem N q).1 hqP i i
  have hap : IsStarProjection a := (place_proj i).1 (hrepr ▸ hq)
  have han : a ≠ 0 := by
    intro hz
    apply hqn hpn
    rw [hrepr, show entry q i i = 0 from hz, place_zero]
  apply hn
  refine ⟨a, haP, hap, han, ?_⟩
  intro b hb hbp hba
  have hh : place i b * q = place i b := by rw [hrepr, ← place_mul, hba]
  rcases hqm (place i b) (place_mem N i b hb) ((place_proj i).2 hbp) hh with h | h
  · exact Or.inl (place_inj i (h.trans (place_zero i).symm))
  · exact Or.inr (place_inj i (h.trans hrepr))

private lemma diag_diffuse (N : StarSubalgebra ℂ (Op L))
    (hn : ¬ ∃ p ∈ N, IsStarProjection p ∧ p ≠ 0 ∧ MinimalIn N p) :
    ¬ ∃ p ∈ diagonal (ι := ι) N, IsStarProjection p ∧ p ≠ 0 ∧ MinimalIn (diagonal N) p := by
  rintro ⟨p, ⟨a, rfl⟩, hp, hpn, hm⟩
  change IsStarProjection (diagHom (ι := ι) (L := L) (a : Op L)) at hp
  apply hn
  refine ⟨a, a.property, ⟨?_, ?_⟩, ?_, ?_⟩
  · change (a : Op L) * a = a
    exact diag_injective (ι := ι) ((map_mul (diagHom (ι := ι) (L := L)) _ _).trans hp.isIdempotentElem.eq)
  · exact diag_injective (ι := ι) ((map_star (diagHom (ι := ι) (L := L)) _).trans hp.isSelfAdjoint.star_eq)
  · intro hz
    apply hpn
    change diagHom (ι := ι) (L := L) (a : Op L) = 0
    rw [hz, map_zero]
  · intro b hb hbp hba
    have hbp' : IsStarProjection (diagHom (ι := ι) (L := L) b) :=
      ⟨by change diagHom (ι := ι) (L := L) b * diagHom (ι := ι) (L := L) b = diagHom (ι := ι) (L := L) b; rw [← map_mul, hbp.isIdempotentElem.eq],
       by change star (diagHom (ι := ι) (L := L) b) = diagHom (ι := ι) (L := L) b; rw [← map_star, hbp.isSelfAdjoint.star_eq]⟩
    have heq : diagHom (ι := ι) (L := L) b * diagHom (ι := ι) (L := L) (a : Op L) = diagHom (ι := ι) (L := L) b := by rw [← map_mul, hba]
    rcases hm (diagHom (ι := ι) (L := L) b) ⟨⟨b, hb⟩, rfl⟩ hbp' heq with h | h
    · exact Or.inl (diag_injective (ι := ι) (h.trans (map_zero (diagHom (ι := ι) (L := L))).symm))
    · exact Or.inr (diag_injective (ι := ι) h)

end Corners

section FinalModel
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma star_action_norm (P : StarSubalgebra ℂ (Op E)) (Ω : E)
    (ht : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (a : Op E) (ha : a ∈ P) : ‖star a Ω‖ = ‖a Ω‖ := by
  have h := ht (star a) (P.star_mem' ha) a ha
  have h₁ : ⟪(star a * a) Ω, Ω⟫_ℂ = ⟪a Ω, a Ω⟫_ℂ := adjoint_inner_left a Ω (a Ω)
  have h₂ : ⟪(a * star a) Ω, Ω⟫_ℂ = ⟪star a Ω, star a Ω⟫_ℂ := by
    simpa only [star_star] using
      (show ⟪(star (star a) * star a) Ω, Ω⟫_ℂ = _ from
        adjoint_inner_left (star a) Ω (star a Ω))
  rw [h₁, h₂] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [inner_self_eq_norm_sq] using (congrArg (RCLike.re (K := ℂ)) h).symm

private lemma cyclic_tracial_finite (P : StarSubalgebra ℂ (Op E)) (Ω : E)
    (ht : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hd : Dense {ξ : E | ∃ x ∈ P, ξ = x Ω}) :
    ∀ v ∈ P, star v * v = 1 → v * star v = 1 := by
  intro v hv h₁
  let a : Op E := 1 - v * star v
  have ha : a ∈ P := P.sub_mem P.one_mem (P.mul_mem hv (P.star_mem' hv))
  have hnorm : ‖star v Ω‖ = ‖Ω‖ :=
    (star_action_norm P Ω ht v hv).trans ((v.norm_map_iff_adjoint_comp_self.mpr h₁) Ω)
  have ha2 : star a * a = a := by
    have h : v * star v * (v * star v) = v * star v := by
      rw [mul_assoc, ← mul_assoc (star v) v (star v), h₁, one_mul]
    have hs : star a = a := by simp [a, star_sub, star_mul]
    rw [hs]
    change (1 - v * star v) * (1 - v * star v) = 1 - v * star v
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, h, sub_self, sub_zero]
  have haΩ : a Ω = 0 := by
    have h : ⟪a Ω, a Ω⟫_ℂ = ⟪a Ω, Ω⟫_ℂ := by
      have he : ⟪(star a * a) Ω, Ω⟫_ℂ = ⟪a Ω, a Ω⟫_ℂ := adjoint_inner_left a Ω (a Ω)
      rw [ha2] at he
      exact he.symm
    have hz : ⟪a Ω, Ω⟫_ℂ = 0 := by
      rw [show a Ω = Ω - v (star v Ω) by rfl, inner_sub_left, ← adjoint_inner_right v, ← ContinuousLinearMap.star_eq_adjoint,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm, sub_self]
    exact inner_self_eq_zero.mp (h.trans hz)
  have hstarΩ : star a Ω = 0 :=
    norm_eq_zero.mp (by rw [star_action_norm P Ω ht a ha, haΩ, norm_zero])
  have hkill : ∀ x ∈ P, a (x Ω) = 0 := by
    intro x hx
    have h := star_action_norm P Ω ht (a * x) (P.mul_mem ha hx)
    rw [star_mul] at h
    change ‖star x (star a Ω)‖ = ‖a (x Ω)‖ at h
    rw [hstarΩ, map_zero, norm_zero] at h
    exact norm_eq_zero.mp h.symm
  have hz : a = 0 := by
    ext w
    change a w = 0
    have hm : w ∈ closure {ξ : E | ∃ x ∈ P, ξ = x Ω} := by
      rw [hd.closure_eq]
      trivial
    refine closure_minimal (t := {ξ : E | a ξ = 0}) ?_ (isClosed_eq a.continuous continuous_const) hm
    rintro _ ⟨x, hx, rfl⟩
    exact hkill x hx
  exact (sub_eq_zero.mp hz).symm

end FinalModel

section ScalarCorner
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma scalar_injective (u : L) (hu : u ≠ 0) :
    Function.Injective (scalarHom (ι := ι) (L := L)) := by
  intro A B h
  ext i j
  apply smul_left_injective ℂ hu
  have hAt (C : Matrix ι ι ℂ) : scalarHom (ι := ι) (L := L) C (PiLp.single 2 j u) i = C i j • u := by
    rw [scalar_apply, Finset.sum_eq_single j]
    · rw [PiLp.single_eq_same]
    · intro k _ hk
      rw [PiLp.single_eq_of_ne 2 hk, smul_zero]
    · simp
  change A i j • u = B i j • u
  rw [← hAt, ← hAt, h]

private def matrixReindex {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : κ ≃ ι) : Matrix κ κ ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ f with
    map_smul' := map_smul (Matrix.reindexAlgEquiv ℂ ℂ f)
    map_star' := by intro A; ext i j; rfl }

private lemma reindex_single_diag {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ ≃ ι) (j : κ) :
    matrixReindex f (Matrix.single j j (1 : ℂ)) = Matrix.single (f j) (f j) 1 := by
  ext a b
  change Matrix.single j j (1 : ℂ) (f.symm a) (f.symm b) = _
  have he (i : ι) : j = f.symm i ↔ f j = i := by
    exact (Equiv.apply_eq_iff_eq f).symm.trans (by rw [f.apply_symm_apply])
  simp only [Matrix.single, Matrix.of_apply, he]

private lemma corner_trace (Ω : L) (hΩ : ‖Ω‖ = 1) (i : ι) :
    (⟪place i (1 : Op (V ι L)) (traceVector Ω), traceVector Ω⟫_ℂ).re = 1 / (Fintype.card ι : ℝ) := by
  have hraw : ⟪place i (1 : Op (V ι L)) (rawVector Ω), rawVector Ω⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · rw [place_apply, if_pos rfl, inner_self_eq_norm_sq_to_K]
      change ((‖(PiLp.single 2 i Ω : V ι L)‖ : ℝ) : ℂ) ^ 2 = _
      simp [PiLp.norm_single, hΩ]
    · intro j _ hj
      rw [place_apply, if_neg hj, inner_zero_left]
    · simp
  have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  rw [traceVector, map_smul, inner_smul_left, inner_smul_right, hraw, mul_one]
  let r : ℝ := (Real.sqrt (Fintype.card ι : ℝ))⁻¹
  change (star (r : ℂ) * (r : ℂ)).re = _
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  change (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * (Real.sqrt (Fintype.card ι : ℝ))⁻¹ = _
  rw [← mul_inv, ← pow_two, Real.sq_sqrt h.le, one_div]

end ScalarCorner

private abbrev Rows (n : ℕ) := Bool × Bool × Option (Fin n)

set_option maxHeartbeats 2000000 in
theorem step2 : TraceMatrix.Claim2 := by
  classical
  intro L _ _ _ _ N Ω h n
  obtain ⟨hΩ, ht, hd, hb, hf, hm, _⟩ := h
  let ι := Rows n
  let i₀ : ι := (false, false, none)
  letI : Nonempty ι := ⟨i₀⟩
  let D : StarSubalgebra ℂ (Op (V ι L)) := diagonal N
  let P : StarSubalgebra ℂ (Op (V ι (V ι L))) := amp D
  let U : StarSubalgebra ℂ (Op (V ι (V ι L))) := scalars
  let e : Op (V ι (V ι L)) := place i₀ 1
  let α : N ≃⋆ₐ[ℂ] D := diagIso N
  let ω : V ι (V ι L) := traceVector Ω
  have hα : ∀ x : N, (α x : Op (V ι L)) = diagHom (ι := ι) (L := L) (x : Op L) := fun _ => rfl
  have hNorm (x : N) : ‖(α x : Op (V ι L))‖ = ‖(x : Op L)‖ := by
    rw [hα]
    apply le_antisymm
    · apply opNorm_le_bound _ (norm_nonneg _)
      intro w
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [diag_apply, ← mul_pow]
      gcongr
      exact (x : Op L).le_opNorm (w i)
    · apply opNorm_le_bound _ (norm_nonneg _)
      intro w
      calc
        ‖(x : Op L) w‖ = ‖diagHom (ι := ι) (L := L) (x : Op L) (PiLp.single 2 i₀ w) i₀‖ := by simp [diag_apply]
        _ ≤ ‖(diagHom (ι := ι) (L := L) (x : Op L) : Op (V ι L)) (PiLp.single 2 i₀ w)‖ :=
          PiLp.norm_apply_le (p := 2) (β := fun _ : ι => L) _ _
        _ ≤ ‖(diagHom (ι := ι) (L := L) (x : Op L) : Op (V ι L))‖ * ‖(PiLp.single 2 i₀ w : V ι L)‖ := le_opNorm _ _
        _ = _ := by rw [PiLp.norm_single 2 (fun _ : ι => L) i₀]
  have hbD := diag_bicomm (ι := ι) N hb
  have htr := traceVector_tracial (ι := ι) N Ω ht
  have hcyc := traceVector_cyclic (ι := ι) N Ω hd
  have huv : (PiLp.single 2 i₀ Ω : V ι L) ≠ 0 := by
    intro h
    have hz := congrArg (fun v : V ι L => v i₀) h
    simp only [PiLp.single_eq_same, PiLp.zero_apply] at hz
    simp [hz] at hΩ
  let ρ := Fintype.equivFin ι
  let j := ρ i₀
  let β : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ ≃⋆ₐ[ℂ] U :=
    (matrixReindex ρ.symm).trans (StarAlgEquiv.ofInjective (scalarHom (ι := ι) (L := V ι L)) (scalar_injective _ huv))
  have heβ : (β (Matrix.single j j 1) : Op (V ι (V ι L))) = e := by
    change scalarHom (ι := ι) (L := V ι L) (matrixReindex ρ.symm (Matrix.single j j 1)) = place i₀ 1
    rw [reindex_single_diag, unit_matrix_eq]
    simp [j, place, actHom]
  refine ⟨D, α, P, U, ω, e, ?_, hNorm, ?_⟩
  · intro x
    rw [hα]
    ext w i : 2
    exact (diag_apply _ _ _).trans
      (TraceMatrix.lift_apply _ _ _).symm
  refine ⟨?_, ?_, scalar_action, matrix_action D, ?_, ?_⟩
  · exact ⟨traceVector_norm Ω hΩ, htr, hcyc, amp_bicomm D hbD,
      amp_center D (diag_center N hf), amp_diffuse D hbD (diag_diffuse N hm),
      cyclic_tracial_finite P ω htr hcyc⟩
  · exact ⟨scalars_le_amp D, Fintype.card_pos, β, j, heβ.symm, heβ ▸ (β (Matrix.single j j 1)).property,
      (place_proj i₀).2 ⟨by change (1 : Op (V ι L)) * 1 = 1; exact mul_one _, IsSelfAdjoint.one _⟩, corner_trace Ω hΩ i₀⟩
  · intro w i
    exact place_apply i₀ w i
  · intro x hx hu
    obtain ⟨y, hy, rfl⟩ := amp_relative D x hx hu
    refine ⟨y, hy, ?_⟩
    ext w i : 2
    exact (diag_apply _ _ _).trans
      (TraceMatrix.lift_apply _ _ _).symm

end

end
end TraceRowModel

namespace TraceRowTest

section
open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

noncomputable section

private abbrev Rows (n : ℕ) := Bool × Bool × Option (Fin n)

private abbrev Vectors (ι L : Type) := PiLp 2 (fun _ : ι => L)

section

variable {ι K L : Type} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

private def liftCLM (J : K →L[ℂ] L) : Vectors ι K →L[ℂ] Vectors ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      J.comp (PiLp.proj 2 (fun _ : ι => K) i))

private lemma lift_apply (J : K →L[ℂ] L) (w : Vectors ι K) (i : ι) :
    liftCLM J w i = J (w i) := rfl

private def Acts (X : Matrix ι ι (L →L[ℂ] L)) (Q : Vectors ι L →L[ℂ] Vectors ι L) : Prop :=
  ∀ w i, Q w i = ∑ j, X i j (w j)

variable [CompleteSpace L]

variable {n : ℕ}

private def rowCut (p q : Bool) : Vectors (Rows n) L →L[ℂ] Vectors (Fin n) L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      PiLp.proj 2 (fun _ : Rows n => L) (p, q, some i))

private lemma rowCut_apply (p q : Bool) (v : Vectors (Rows n) L) (i : Fin n) :
    rowCut p q v i = v (p, q, some i) := rfl

private def rowPut (p q : Bool) : Vectors (Fin n) L →L[ℂ] Vectors (Rows n) L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ⟨b, c, j⟩ =>
      if b = p ∧ c = q then j.elim 0 (PiLp.proj 2 (fun _ : Fin n => L)) else 0)

private lemma rowPut_apply (p q b c : Bool) (j : Option (Fin n)) (v : Vectors (Fin n) L) :
    rowPut p q v (b, c, j) =
      if b = p ∧ c = q then j.elim 0 (fun i => v i) else 0 := by
  change ((if b = p ∧ c = q then j.elim 0 (PiLp.proj 2 (fun _ : Fin n => L)) else 0) :
    Vectors (Fin n) L →L[ℂ] L) v = _
  rcases j with _ | i <;> by_cases h : b = p ∧ c = q <;> simp [h]

private lemma rowPut_inner (p q : Bool) (v : Vectors (Fin n) L) (w : Vectors (Rows n) L) :
    ⟪rowPut p q v, w⟫_ℂ = ⟪v, rowCut p q w⟫_ℂ := by
  classical
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_option, rowPut_apply,
    Option.elim, rowCut_apply]
  cases p <;> cases q <;> simp [Fintype.sum_bool]

private lemma rowPut_norm (p q : Bool) (v : Vectors (Fin n) L) : ‖rowPut p q v‖ = ‖v‖ := by
  have he : rowCut p q (rowPut p q v) = v := by
    ext i
    simp [rowCut_apply, rowPut_apply]
  have hh := rowPut_inner p q v (rowPut p q v)
  rw [he, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hh
  have hrs : ‖rowPut p q v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hh
  exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hrs.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hrs.ge)

private lemma rowPut_adjoint (p q : Bool) :
    (rowPut p q : Vectors (Fin n) L →L[ℂ] Vectors (Rows n) L).adjoint = rowCut p q := by
  symm
  apply (eq_adjoint_iff _ _).2
  intro x y
  calc
    _ = star (⟪y, rowCut p q x⟫_ℂ) := (inner_conj_symm _ _).symm
    _ = star (⟪rowPut p q y, x⟫_ℂ) := congrArg star (rowPut_inner p q y x).symm
    _ = _ := inner_conj_symm _ _

private lemma rowCut_total (v : Vectors (Rows n) L) :
    (∑ p : Bool, ∑ q : Bool, ‖rowCut p q v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, rowCut_apply, Fintype.sum_prod_type, Fintype.sum_option]
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  exact le_add_of_nonneg_left (sq_nonneg _)

private def rowFlip : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Rows n => PiLp.proj 2 (fun _ : Rows n => L) (!i.1, i.2))

private lemma rowFlip_apply (v : Vectors (Rows n) L) (i : Rows n) :
    rowFlip v i = v (!i.1, i.2) := rfl

private def rowSign (b : Bool) : ℂ := if b then -1 else 1

private def rowGrading : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Rows n =>
      rowSign i.1 • PiLp.proj 2 (fun _ : Rows n => L) i)

private lemma rowGrading_apply (v : Vectors (Rows n) L) (i : Rows n) :
    rowGrading v i = rowSign i.1 • v i := rfl

private lemma rowCut_rowPut (p q r s : Bool) (x : Vectors (Fin n) L) :
    rowCut p q (rowPut r s x) = if p = r ∧ q = s then x else 0 := by
  ext i
  by_cases h : p = r ∧ q = s <;> simp [rowCut_apply, rowPut_apply, h]

private lemma rowCut_lift (p q : Bool) (T : L →L[ℂ] L) (x : Vectors (Rows n) L) :
    rowCut p q (liftCLM T x) = liftCLM T (rowCut p q x) := by
  ext i
  rfl

private lemma lift_rowPut (p q : Bool) (T : L →L[ℂ] L) (x : Vectors (Fin n) L) :
    liftCLM T (rowPut p q x) = rowPut p q (liftCLM T x) := by
  ext ⟨b, c, j⟩
  rcases j with _ | i <;> by_cases h : b = p ∧ c = q <;> simp [lift_apply, rowPut_apply, h]

private def upperBlock (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) :
    Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L :=
  ∑ p : Bool, (rowPut p false).comp (Q.comp (rowCut p true))

private def hermitianBlock (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) :
    Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L :=
  upperBlock Q + star (upperBlock Q)

private lemma upperBlock_apply (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L)
    (v : Vectors (Rows n) L) (b c : Bool) (i : Option (Fin n)) :
    upperBlock Q v (b, c, i) =
      if c then 0 else i.elim 0 (fun j => Q (rowCut b true v) j) := by
  cases b <;> cases c <;> cases i <;>
    simp [upperBlock, Fintype.sum_bool, rowPut_apply, add_apply, comp_apply, PiLp.add_apply]

private lemma lowerBlock_apply (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L)
    (v : Vectors (Rows n) L) (b c : Bool) (i : Option (Fin n)) :
    (star (upperBlock Q)) v (b, c, i) =
      if c then i.elim 0 (fun j => Q.adjoint (rowCut b false v) j) else 0 := by
  have hid : star (upperBlock Q) =
      ∑ p : Bool, (rowPut p true).comp (Q.adjoint.comp (rowCut p false)) := by
    rw [upperBlock, star_eq_adjoint, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hcut : (rowCut p true : Vectors (Rows n) L →L[ℂ] Vectors (Fin n) L).adjoint =
        rowPut p true := by rw [← rowPut_adjoint, adjoint_adjoint]
    rw [adjoint_comp, adjoint_comp, rowPut_adjoint, hcut, comp_assoc]
  rw [hid]
  cases b <;> cases c <;> cases i <;>
    simp [Fintype.sum_bool, rowPut_apply, add_apply, comp_apply, PiLp.add_apply]

private lemma hermitianBlock_apply (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L)
    (v : Vectors (Rows n) L) (b c : Bool) (i : Option (Fin n)) :
    hermitianBlock Q v (b, c, i) =
      if c then i.elim 0 (fun j => Q.adjoint (rowCut b false v) j)
      else i.elim 0 (fun j => Q (rowCut b true v) j) := by
  cases c <;> simp [hermitianBlock, add_apply, PiLp.add_apply, upperBlock_apply, lowerBlock_apply]

private lemma upperBlock_mem
    (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (P : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (hP : ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L,
      A ∈ P ↔ ∃ C : Matrix (Rows n) (Rows n) (L →L[ℂ] L), (∀ i j, C i j ∈ N) ∧ Acts C A)
    (X : Matrix (Fin n) (Fin n) (L →L[ℂ] L))
    (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) (hX : ∀ i j, X i j ∈ N) (hQ : Acts X Q) :
    upperBlock Q ∈ P := by
  have hqa : ∀ w i, Q w i = ∑ j, X i j (w j) := hQ
  let C : Matrix (Rows n) (Rows n) (L →L[ℂ] L) :=
    fun ⟨b, c, i⟩ ⟨p, q, j⟩ =>
      if p = b ∧ c = false ∧ q = true then
        i.elim 0 (fun r => j.elim 0 (fun s => X r s)) else 0
  refine (hP _).mpr ⟨C, ?_, ?_⟩
  · rintro ⟨b,c,i⟩ ⟨p,q,j⟩
    dsimp only [C]
    split_ifs <;> cases i <;> cases j <;> simp [hX, N.zero_mem]
  · rintro v ⟨b,c,i⟩
    rw [upperBlock_apply]
    cases b <;> cases c <;> cases i <;>
      simp [C, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, hqa, rowCut_apply]

private lemma hermitianBlock_bound (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) :
    ‖hermitianBlock Q‖ ≤ ‖Q‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro w
  have hsum : ‖hermitianBlock Q w‖ ^ 2 =
      ∑ p : Bool, (‖Q (rowCut p true w)‖ ^ 2 + ‖Q.adjoint (rowCut p false w)‖ ^ 2) := by
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option,
      hermitianBlock_apply]
    abel
  have hle : ∀ p : Bool,
      ‖Q (rowCut p true w)‖ ^ 2 + ‖Q.adjoint (rowCut p false w)‖ ^ 2 ≤
        ‖Q‖ ^ 2 * (∑ q : Bool, ‖rowCut p q w‖ ^ 2) := by
    intro p
    rw [Fintype.sum_bool, mul_add, ← mul_pow, ← mul_pow]
    apply add_le_add
    · gcongr
      exact Q.le_opNorm _
    · gcongr
      simpa only [LinearIsometryEquiv.norm_map] using Q.adjoint.le_opNorm (rowCut p false w)
  have hsq : ‖hermitianBlock Q w‖ ^ 2 ≤ (‖Q‖ * ‖w‖) ^ 2 := by
    rw [hsum, mul_pow]
    refine (Finset.sum_le_sum (fun p _ => hle p)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rowCut_total w) (sq_nonneg _)
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma rowGrading_square :
    (rowGrading : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) * rowGrading = 1 := by
  ext w ⟨b,c,i⟩
  cases b <;> simp [ContinuousLinearMap.mul_def, comp_apply, rowGrading_apply, rowSign]

private lemma rowFlip_square :
    (rowFlip : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) * rowFlip = 1 := by
  ext w ⟨b,c,i⟩
  cases b <;> simp [ContinuousLinearMap.mul_def, comp_apply, rowFlip_apply]

private lemma rowGrading_star :
    star (rowGrading : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) = rowGrading := by
  rw [eq_comm, star_eq_adjoint, eq_adjoint_iff]
  intro w z
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool, rowGrading_apply,
    rowSign, Bool.false_eq_true, if_false, if_true, one_smul, neg_one_smul, inner_neg_left, inner_neg_right]

private lemma rowFlip_star :
    star (rowFlip : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) = rowFlip := by
  rw [eq_comm, star_eq_adjoint, eq_adjoint_iff]
  intro w z
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_bool, rowFlip_apply]
  exact add_comm _ _

private lemma rowGrading_anticommutes :
    (rowGrading : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) * rowFlip =
      -(rowFlip * rowGrading) := by
  ext w ⟨b,c,i⟩
  cases b <;> simp [ContinuousLinearMap.mul_def, comp_apply, neg_apply, rowGrading_apply, rowFlip_apply, rowSign]

private lemma hermitianBlock_commutes_flip
    (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) : Commute (hermitianBlock Q) rowFlip := by
  show hermitianBlock Q * rowFlip = rowFlip * hermitianBlock Q
  ext w ⟨p,q,i⟩
  have hc : ∀ b c, rowCut b c (rowFlip w) = rowCut (!b) c w := by
    intro b c
    ext j
    rfl
  cases q <;> cases i <;> simp [ContinuousLinearMap.mul_def, comp_apply, hermitianBlock_apply, rowFlip_apply, hc]

private lemma hermitianBlock_commutes_grading
    (Q : Vectors (Fin n) L →L[ℂ] Vectors (Fin n) L) : Commute (hermitianBlock Q) rowGrading := by
  show hermitianBlock Q * rowGrading = rowGrading * hermitianBlock Q
  ext w ⟨p,q,i⟩
  have hc : ∀ b c, rowCut b c (rowGrading w) = rowSign b • rowCut b c w := by
    intro b c
    ext j
    rfl
  cases q <;> cases i <;>
    simp [ContinuousLinearMap.mul_def, comp_apply, hermitianBlock_apply, rowGrading_apply, hc, map_smul, PiLp.smul_apply]

private lemma rowGrading_mem
    (U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (hU : ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L, A ∈ U ↔
      ∃ C : Matrix (Rows n) (Rows n) ℂ, ∀ w i, A w i = ∑ j, C i j • w j) : rowGrading ∈ U := by
  classical
  refine (hU _).mpr ⟨fun i j => if i = j then rowSign i.1 else 0, ?_⟩
  intro w i
  rw [rowGrading_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h, Ne.symm h]
  · simp

private lemma rowFlip_mem
    (U : StarSubalgebra ℂ (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L))
    (hU : ∀ A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L, A ∈ U ↔
      ∃ C : Matrix (Rows n) (Rows n) ℂ, ∀ w i, A w i = ∑ j, C i j • w j) : rowFlip ∈ U := by
  classical
  refine (hU _).mpr ⟨fun i j => if j = (!i.1, i.2) then 1 else 0, ?_⟩
  intro w i
  rw [rowFlip_apply, Finset.sum_eq_single (!i.1, i.2)]
  · simp
  · intro j _ h
    simp [h]
  · simp

end

open TraceMatrix

set_option maxHeartbeats 800000 in
theorem step3 : TraceMatrix.Claim3 := by
  intro L _ _ _ N n P U Ω e hmodel T X Q hX hQ w z
  obtain ⟨_, _, hU, hP, _, _⟩ := hmodel
  let v : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L := rowGrading
  let u : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L := rowFlip
  let A : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L := hermitianBlock Q
  let r : ℂ := (‖Q‖ : ℂ)
  let a := r⁻¹ • A
  let ξ := r • rowPut false true w
  let η := rowPut false false z
  have hA : A ∈ P := by
    have h := upperBlock_mem N P hP X Q hX hQ
    exact P.add_mem h (P.star_mem' h)
  have hAs : star A = A := (IsSelfAdjoint.add_star_self (upperBlock Q)).star_eq
  have hr : ‖r‖ = ‖Q‖ := Complex.norm_of_nonneg (norm_nonneg Q)
  refine ⟨a, v, u, ξ, η, P.smul_mem hA _, ?_, ?_,
    rowGrading_mem U hU, rowFlip_mem U hU, rowGrading_star, rowFlip_star,
    rowGrading_square, rowFlip_square, rowGrading_anticommutes,
    ?_, ?_, ?_, ?_, ?_, (rowPut_norm false false z).le, ?_⟩
  · simp [a, r, star_smul, hAs]
  · rw [show a = r⁻¹ • A from rfl, norm_smul, norm_inv, hr]
    by_cases hzero : ‖Q‖ = 0
    · simp [hzero]
    · exact (mul_le_mul_of_nonneg_left (hermitianBlock_bound Q) (by positivity)).trans
        (le_of_eq (inv_mul_cancel₀ hzero))
  · exact (hermitianBlock_commutes_grading Q).smul_left _
  · exact (hermitianBlock_commutes_flip Q).smul_left _
  · ext ⟨b,c,i⟩
    cases b <;> simp [v, ξ, rowGrading_apply, rowSign, rowPut_apply, PiLp.smul_apply]
  · ext ⟨b,c,i⟩
    cases b <;> simp [v, η, rowGrading_apply, rowSign, rowPut_apply]
  · change ‖r • rowPut false true w‖ ≤ _
    rw [norm_smul, hr, rowPut_norm]
  · by_cases hzero : r = 0
    · have hq : Q = 0 := norm_eq_zero.mp (by rw [← hr, hzero, norm_zero])
      simp [ξ, hzero, hq]
    have hc : liftCLM (ι := Rows n) T * a - a * liftCLM (ι := Rows n) T =
        r⁻¹ • (liftCLM (ι := Rows n) T * A - A * liftCLM (ι := Rows n) T) := by
      dsimp only [a]
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    have hcut : ∀ x : Vectors (Fin n) L,
        rowCut false false (A (rowPut false true x)) = Q x := by
      intro x
      ext i
      simp [A, rowCut_apply, hermitianBlock_apply, rowCut_rowPut]
    have htest : ∀ x : Vectors (Fin n) L,
        rowCut false false ((liftCLM (ι := Rows n) T * A - A * liftCLM (ι := Rows n) T) (rowPut false true x)) =
          (liftCLM (ι := Fin n) T * Q - Q * liftCLM (ι := Fin n) T) x := by
      intro x
      simp only [sub_apply, ContinuousLinearMap.mul_def, comp_apply, map_sub, rowCut_lift, lift_rowPut, hcut]
    change ⟪(liftCLM (ι := Rows n) T * a - a * liftCLM (ι := Rows n) T) ξ, η⟫_ℂ =
      ⟪(liftCLM (ι := Fin n) T * Q - Q * liftCLM (ι := Fin n) T) w, z⟫_ℂ
    rw [hc]
    change ⟪r⁻¹ • ((liftCLM (ι := Rows n) T * A - A * liftCLM (ι := Rows n) T) (r • rowPut false true w)),
      rowPut false false z⟫_ℂ = _
    rw [map_smul, smul_smul, inv_mul_cancel₀ hzero, one_smul,
      ← adjoint_inner_left, rowPut_adjoint, htest]

end
end
end TraceRowTest

namespace MatrixSymmetry

section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma defect_sqrt (P : StarSubalgebra ℂ (E →L[ℂ] E))
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P)
    (a : E →L[ℂ] E) (haP : a ∈ P) (ha : star a = a) (han : ‖a‖ ≤ 1) :
    ∃ b ∈ P, star b = b ∧ b * b = 1 - a * a ∧
      ∀ c : E →L[ℂ] E, Commute a c → Commute b c := by
  letI := CStarAlgebra.spectralOrder (E →L[ℂ] E)
  letI := CStarAlgebra.spectralOrderedRing (E →L[ℂ] E)
  have hpos : 0 ≤ a * a := by
    have h := star_mul_self_nonneg a
    rwa [ha] at h
  have hn : ‖a * a‖ ≤ 1 := (norm_mul_le _ _).trans
    (by nlinarith [norm_nonneg a])
  have hd : 0 ≤ 1 - a * a :=
    sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hpos).mp hn)
  let b := CFC.sqrt (1 - a * a)
  have hc : ∀ c : E →L[ℂ] E, Commute a c → Commute b c := by
    intro c hac
    exact Commute.cfcₙ_nnreal ((Commute.one_left c).sub_left (hac.mul_left hac)) NNReal.sqrt
  refine ⟨b, ?_, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
    CFC.sqrt_mul_sqrt_self _ hd, hc⟩
  change b ∈ (P : Set (E →L[ℂ] E))
  rw [← hP]
  intro c h
  exact (hc c (h a haP)).eq.symm

private lemma vector_trace_zero (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E)
    (htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    {r x : E →L[ℂ] E} (hr : r ∈ P) (hx : x ∈ P)
    (hr2 : r * r = 1) (hneg : r * x = -(x * r)) :
    ⟪x Ω, Ω⟫_ℂ = 0 := by
  have heq : r * (x * r) = -x := by
    rw [← mul_assoc, hneg, neg_mul, mul_assoc, hr2, mul_one]
  have heq' : x * r * r = x := by rw [mul_assoc, hr2, mul_one]
  have h := htr r hr (x * r) (P.mul_mem hx hr)
  rw [heq, heq', neg_apply, inner_neg_left] at h
  linear_combination -(1 / 2 : ℂ) * h

private lemma completeSymmetry (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω ξ η : E)
    (hP : Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P)
    (htr : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (G a v u : E →L[ℂ] E)
    (haP : a ∈ P) (ha : star a = a) (han : ‖a‖ ≤ 1)
    (hvP : v ∈ P) (huP : u ∈ P)
    (hv : star v = v) (hu : star u = u) (hv2 : v * v = 1) (hu2 : u * u = 1)
    (hvu : v * u = -(u * v)) (hav : Commute a v) (hau : Commute a u)
    (hGv : Commute G v) (hGu : Commute G u) (hξ : v ξ = ξ) (hη : v η = η) :
    ∃ s ∈ P, star s = s ∧ s * s = 1 ∧ ⟪s Ω, Ω⟫_ℂ = 0 ∧
      ⟪(G * s - s * G) ξ, η⟫_ℂ = ⟪(G * a - a * G) ξ, η⟫_ℂ := by
  obtain ⟨b, hbP, hb, hb2, hc⟩ := defect_sqrt P hP a haP ha han
  have hba := (hc a (Commute.refl a)).eq
  have hbv := (hc v hav).eq
  have hbu := (hc u hau).eq
  let s := a * v + b * u
  refine ⟨s, P.add_mem (P.mul_mem haP hvP) (P.mul_mem hbP huP), ?_, ?_, ?_, ?_⟩
  · simp only [s, star_add, star_mul, ha, hv, hb, hu, ← hav.eq, ← hbu]
  · dsimp only [s]
    calc
      _ = a * a * (v * v) + b * b * (u * u) +
          (a * b * (v * u) + b * a * (u * v)) := by
        calc
          _ = a * (v * a) * v + b * (u * b) * u +
              (a * (v * b) * u + b * (u * a) * v) := by noncomm_ring
          _ = _ := by
            rw [← hav.eq, ← hbv, ← hau.eq, ← hbu]
            noncomm_ring
      _ = 1 := by
        rw [hv2, hu2, mul_one, mul_one, ← hba, hvu, mul_neg, neg_add_cancel, add_zero, hb2]
        abel
  · have huv : u * v = -(v * u) := by rw [hvu, neg_neg]
    have t1 := vector_trace_zero P Ω htr huP (P.mul_mem haP hvP) hu2 (show
        u * (a * v) = -(a * v * u) by
      rw [← mul_assoc, ← hau.eq, mul_assoc, huv, mul_neg, mul_assoc])
    have t2 := vector_trace_zero P Ω htr hvP (P.mul_mem hbP huP) hv2 (show
        v * (b * u) = -(b * u * v) by
      rw [← mul_assoc, ← hbv, mul_assoc, hvu, mul_neg, mul_assoc])
    rw [show s Ω = (a * v) Ω + (b * u) Ω from rfl, inner_add_left, t1, t2, add_zero]
  · have heq : G * s - s * G = (G * a - a * G) * v + u * (G * b - b * G) := by
      dsimp only [s]
      calc
        _ = G * a * v - a * (v * G) + (G * (b * u) - b * (u * G)) := by noncomm_ring
        _ = G * a * v - a * (G * v) + (G * (u * b) - b * (G * u)) := by
          rw [← hGv.eq, ← hGu.eq, hbu]
        _ = _ := by
          calc
            _ = G * a * v - a * G * v + ((G * u) * b - (b * G) * u) := by noncomm_ring
            _ = G * a * v - a * G * v + ((u * G) * b - b * (u * G)) := by
              rw [hGu.eq, mul_assoc b G u, hGu.eq]
            _ = _ := by rw [← mul_assoc b u G, hbu]; noncomm_ring
    let y := (G * b - b * G) ξ
    have hy : v y = y := by
      have hcomm : Commute v (G * b - b * G) :=
        (hGv.symm.mul_right (show Commute v b from hbv.symm)).sub_right
          ((show Commute v b from hbv.symm).mul_right hGv.symm)
      change (v * (G * b - b * G)) ξ = _
      rw [hcomm.eq]
      change (G * b - b * G) (v ξ) = _
      rw [hξ]
    have hneg : v (u y) = -(u y) := by
      change (v * u) y = _
      rw [hvu, neg_apply]
      change -(u (v y)) = _
      rw [hy]
    have horth : ⟪u y, η⟫_ℂ = 0 := by
      have hvadj : v.adjoint = v := hv
      have hh := adjoint_inner_left v η (u y)
      rw [hvadj, hneg, hη, inner_neg_left] at hh
      linear_combination -(1 / 2 : ℂ) * hh
    rw [heq, add_apply, inner_add_left]
    change ⟪(G * a - a * G) (v ξ), η⟫_ℂ + ⟪u y, η⟫_ℂ = _
    rw [hξ, horth, add_zero]

end

theorem step4 : TraceMatrix.Claim4 := by
  intro E _ _ _
  exact completeSymmetry

end
end MatrixSymmetry
namespace TraceVector

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap

noncomputable section

private abbrev Rows (n : ℕ) := Bool × Bool × Option (Fin n)

private abbrev Vectors (ι L : Type) := PiLp 2 (fun _ : ι => L)

section

variable {ι K L : Type} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

private def liftCLM (J : K →L[ℂ] L) : Vectors ι K →L[ℂ] Vectors ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      J.comp (PiLp.proj 2 (fun _ : ι => K) i))

omit [Fintype ι] in
private lemma lift_apply (J : K →L[ℂ] L) (w : Vectors ι K) (i : ι) :
    liftCLM J w i = J (w i) := rfl

end

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def DiffuseFiniteFactor (P : StarSubalgebra ℂ (E →L[ℂ] E)) : Prop :=
  Set.centralizer (Set.centralizer (P : Set (E →L[ℂ] E))) = P ∧
  (∀ x ∈ P, x ∈ Set.centralizer (P : Set (E →L[ℂ] E)) →
    ∃ c : ℂ, x = c • (1 : E →L[ℂ] E)) ∧
  (¬ ∃ p ∈ P, IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p) ∧
  (∀ v ∈ P, star v * v = 1 → v * star v = 1)

private def TracialModel (P : StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) : Prop :=
  ‖Ω‖ = 1 ∧
  (∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
  Dense {ξ : E | ∃ x ∈ P, ξ = x Ω} ∧
  DiffuseFiniteFactor P

end

section
variable {ι A K L : Type} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private def pack (B : ι → K →L[ℂ] L) : K →L[ℂ] Vectors ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi B)

omit [Fintype ι] [DecidableEq ι] [CompleteSpace K] [CompleteSpace L] in
private lemma pack_apply (B : ι → K →L[ℂ] L) (k : K) (i : ι) :
    pack B k i = B i k := rfl

omit [DecidableEq ι] in
private lemma pack_adjoint_self (B : ι → K →L[ℂ] L) :
    (pack B).adjoint.comp (pack B) = ∑ i, (B i).adjoint.comp (B i) := by
  ext k : 1
  apply ext_inner_right ℂ
  intro t
  simp only [comp_apply, adjoint_inner_left, PiLp.inner_apply, pack_apply, sum_apply, sum_inner]

private def SingleTransfer (f : A → K →L[ℂ] K) (g : A → L →L[ℂ] L) : Prop :=
  ∀ (p : K →L[ℂ] K), IsStarProjection p → (∀ a, Commute p (f a)) →
    ∀ v : K, p v = 0 →
    ∃ (B : K →L[ℂ] L) (q : K →L[ℂ] K),
      IsStarProjection q ∧ p * q = 0 ∧ q * p = 0 ∧ (∀ a, Commute q (f a)) ∧
      B.adjoint.comp B = q ∧ q v = v ∧ (∀ a k, g a (B k) = B (f a k))

private lemma finite_transfer (f : A → K →L[ℂ] K) (g : A → L →L[ℂ] L)
    (h : SingleTransfer f g) (v : ι → K) :
    ∃ (J : K →L[ℂ] Vectors ι L), ‖J‖ ≤ 1 ∧
      (∀ a k i, J (f a k) i = g a (J k i)) ∧
      (∀ i, J.adjoint (J (v i)) = v i) := by
  have build (s : Finset ι) :
      ∃ (B : ι → K →L[ℂ] L) (p : K →L[ℂ] K),
        IsStarProjection p ∧ (∀ a, Commute p (f a)) ∧
        (∑ i, (B i).adjoint.comp (B i)) = p ∧
        (∀ i ∈ s, p (v i) = v i) ∧ (∀ i ∉ s, B i = 0) ∧
        (∀ i a k, g a (B i k) = B i (f a k)) := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ => 0, 0, by simp, fun a => Commute.zero_left _, by simp,
          by simp, by simp, ?_⟩
        simp
    | @insert i s hi ih =>
        obtain ⟨B, p, hp, hpc, hsum, hfix, hB0, hB⟩ := ih
        have hBi : B i = 0 := hB0 i hi
        have hpid : p * p = p := hp.isIdempotentElem
        have hv : p (v i - p (v i)) = 0 := by
          rw [map_sub, ← mul_apply_eq_comp, hpid, sub_self]
        obtain ⟨C, q, hq, hpq, hqp, hqc, hCq, hqv, hC⟩ := h p hp hpc _ hv
        let D := Function.update B i C
        have hDsum : (∑ j, (D j).adjoint.comp (D j)) = p + q := by
          have eqF (j : ι) : (D j).adjoint.comp (D j) =
              (B j).adjoint.comp (B j) + (if j = i then q else 0) := by
            by_cases hj : j = i
            · subst j
              simp [D, hBi, hCq]
            · simp [D, hj]
          simp [eqF, Finset.sum_add_distrib, hsum]
        refine ⟨D, p + q, hp.add hq hpq, fun a => (hpc a).add_left (hqc a), hDsum, ?_, ?_, ?_⟩
        · intro j hj
          have hqp_apply (x : K) : q (p x) = 0 := by
            rw [← mul_apply_eq_comp, hqp, zero_apply]
          rcases Finset.mem_insert.mp hj with hji | hj
          · subst j
            have hqr : q (v i) = v i - p (v i) := by
              rwa [map_sub, hqp_apply, sub_zero] at hqv
            rw [add_apply, hqr]
            abel
          · have hqj : q (v j) = 0 := (congrArg q (hfix j hj).symm).trans (hqp_apply _)
            rw [add_apply, hqj, add_zero, hfix j hj]
        · intro j hj
          have hji : j ≠ i := fun he => hj (he ▸ Finset.mem_insert_self i s)
          exact (Function.update_of_ne hji C B).trans
            (hB0 j fun hjs => hj (Finset.mem_insert_of_mem hjs))
        · intro j a k
          by_cases hji : j = i
          · subst j
            simpa [D] using hC a k
          · simpa [D, Function.update_of_ne hji] using hB j a k
  obtain ⟨B, p, hp, _, hsum, hfix, _, hB⟩ := build Finset.univ
  let J := pack B
  have hJp : J.adjoint.comp J = p := (pack_adjoint_self B).trans hsum
  refine ⟨J, ?_, fun a k i => (hB i a k).symm, ?_⟩
  · apply opNorm_le_bound _ zero_le_one
    intro k
    rw [one_mul]
    have hinner : ⟪J k, J k⟫_ℂ = ⟪p k, k⟫_ℂ := by
      rw [← adjoint_inner_left, ← comp_apply, hJp]
    have hpbound : ‖p k‖ ≤ ‖k‖ := (p.le_opNorm k).trans (by nlinarith [IsStarProjection.norm_le p hp, norm_nonneg k])
    have hs : ‖J k‖ ^ 2 ≤ ‖k‖ ^ 2 := calc
      _ = ‖⟪J k, J k⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
      _ = ‖⟪p k, k⟫_ℂ‖ := congrArg norm hinner
      _ ≤ ‖p k‖ * ‖k‖ := norm_inner_le_norm _ _
      _ ≤ _ := by simpa [pow_two] using mul_le_mul_of_nonneg_right hpbound (norm_nonneg k)
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hs
  · intro i
    rw [← comp_apply, hJp]
    exact hfix i (Finset.mem_univ _)
end
section
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def blockOp (X : Matrix ι ι (E →L[ℂ] E)) : Vectors ι E →L[ℂ] Vectors ι E :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j, (X i j).comp (PiLp.proj 2 (fun _ : ι => E) j))

omit [DecidableEq ι] [CompleteSpace E] in
private lemma block_apply (X : Matrix ι ι (E →L[ℂ] E)) (w : Vectors ι E) (i : ι) :
    blockOp X w i = ∑ j, X i j (w j) := by
  change (∑ j, (X i j).comp (PiLp.proj 2 (fun _ : ι => E) j)) w = _
  simp

omit [DecidableEq ι] in
private lemma block_star (X : Matrix ι ι (E →L[ℂ] E)) :
    blockOp (star X) = (blockOp X).adjoint := by
  apply (eq_adjoint_iff _ _).mpr
  intro w z
  simp only [PiLp.inner_apply, block_apply, sum_inner, inner_sum,
    Matrix.star_apply, star_eq_adjoint, adjoint_inner_left]
  exact Finset.sum_comm

private def blockMat {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (X : CStarMatrix ι ι A) :
    Matrix ι ι (E →L[ℂ] E) :=
  (CStarMatrix.ofMatrix.symm X).map f

private def blockRep {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₐ[ℂ] (E →L[ℂ] E)) : CStarMatrix ι ι A →⋆ₐ[ℂ] (Vectors ι E →L[ℂ] Vectors ι E) where
  toFun X := blockOp (blockMat f X)
  map_zero' := by
    ext w i
    change blockOp (blockMat f 0) w i = 0
    rw [block_apply]
    simp [blockMat]
  map_add' X Y := by
    ext w i
    change blockOp (blockMat f (X + Y)) w i =
      blockOp (blockMat f X) w i + blockOp (blockMat f Y) w i
    simp [block_apply, blockMat, Finset.sum_add_distrib]
  map_one' := by
    ext w i
    change blockOp (blockMat f 1) w i = w i
    rw [block_apply]
    rw [Finset.sum_eq_single i]
    · simp [blockMat]
    · intro j _ hji
      simp [blockMat, Ne.symm hji]
    · simp
  map_mul' X Y := by
    ext w i
    change blockOp (blockMat f (X * Y)) w i =
      blockOp (blockMat f X) (blockOp (blockMat f Y) w) i
    simp only [block_apply, blockMat, Matrix.map_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.mul_apply, map_sum, map_mul, mul_apply_eq_comp, sum_apply]
    rw [Finset.sum_comm]
  commutes' c := by
    ext w i
    change blockOp (blockMat f (algebraMap ℂ (CStarMatrix ι ι A) c)) w i = c • w i
    rw [block_apply]
    simp only [blockMat, Matrix.map_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.algebraMap_apply]
    rw [Finset.sum_eq_single i]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  map_star' X := by
    change blockOp (blockMat f (star X)) = (blockOp (blockMat f X)).adjoint
    rw [← block_star]
    congr 1
    apply Matrix.ext
    intro i j
    exact map_star f (X j i)

private lemma blockRep_injective {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    (f : A →⋆ₐ[ℂ] (E →L[ℂ] E)) (hf : Function.Injective f) :
    Function.Injective (blockRep (ι := ι) f) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply hf
  ext z
  have hz := congrArg (fun T : Vectors ι E →L[ℂ] Vectors ι E => T (PiLp.single 2 j z) i) h
  change blockOp (blockMat f X) (PiLp.single 2 j z) i =
    blockOp (blockMat f Y) (PiLp.single 2 j z) i at hz
  simpa [block_apply, PiLp.single_apply, apply_ite, blockMat] using hz

end

section

variable {A K L : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private def orbit (f : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (v : K) : A →ₗ[ℂ] K where
  toFun a := f a v
  map_add' a b := by simp
  map_smul' c a := by simp

private lemma orbit_norm (f : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (g : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (v : K) (u : L)
    (h : ∀ a, ⟪f a v, v⟫_ℂ = ⟪g a u, u⟫_ℂ) (a : A) :
    ‖orbit g u a‖ = ‖orbit f v a‖ := by
  have hsq := h (star a * a)
  simp only [map_mul, map_star, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_left] at hsq
  have hr := congrArg (RCLike.re : ℂ → ℝ) hsq
  simp only [← norm_sq_eq_re_inner] at hr
  change ‖g a u‖ = ‖f a v‖
  nlinarith [norm_nonneg (f a v), norm_nonneg (g a u)]

private lemma vector_state_transfer (f : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (g : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (h : ∀ v : K, ∃ u : L, ∀ a, ⟪f a v, v⟫_ℂ = ⟪g a u, u⟫_ℂ) :
    SingleTransfer f g := by
  intro p hp hpc v hpv
  obtain ⟨u, hu⟩ := h v
  let F := orbit f v
  let G := orbit g u
  let V := (LinearMap.range F).topologicalClosure
  let e : A →ₗ[ℂ] V := F.codRestrict V fun a =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self F a)
  have he : DenseRange e := by
    apply Subtype.dense_iff.mpr
    rw [← Set.range_comp]
    exact fun _ hx => hx
  have hnorm (a : A) : ‖G a‖ = ‖e a‖ := orbit_norm f g v u hu a
  let D := G.extendOfNorm e
  have hD (a : A) : D (e a) = G a :=
    LinearMap.extendOfNorm_eq he ⟨1, fun a => by rw [one_mul, hnorm]⟩ a
  have hDn (x : V) : ‖D x‖ = ‖x‖ :=
    he.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      (fun a => (congrArg norm (hD a)).trans (hnorm a))
  let Dlin : V →ₗᵢ[ℂ] L := ⟨D.toLinearMap, hDn⟩
  let q := V.starProjection
  have hq : IsStarProjection q :=
    ⟨V.isIdempotentElem_starProjection, isSelfAdjoint_iff_isSymmetric.mpr V.starProjection_isSymmetric⟩
  have hpf (x : V) : p x = 0 := by
    refine he.induction_on x (isClosed_eq (by fun_prop) continuous_const) ?_
    intro a
    change p (f a v) = 0
    have hc := DFunLike.congr_fun (hpc a).eq v
    simpa [mul_apply_eq_comp, hpv] using hc
  have hpq : p * q = 0 := by
    ext x
    exact hpf (V.orthogonalProjectionOnto x)
  have hqp : q * p = 0 := by
    simpa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hpq
  have hv : v ∈ V := by
    have hv' : (e 1 : K) ∈ V := (e 1).property
    change f 1 v ∈ V at hv'
    simpa using hv'
  have hinv (a : A) (x : V) : f a x ∈ V := by
    refine he.induction_on x ((LinearMap.range F).isClosed_topologicalClosure.preimage (by fun_prop)) ?_
    intro b
    have hx := (e (a * b)).property
    change f (a * b) v ∈ V at hx
    change f a (f b v) ∈ V
    simpa only [map_mul, mul_apply_eq_comp] using hx
  let fV (a : A) : V →L[ℂ] V :=
    ((f a).comp V.subtypeL).codRestrict V (hinv a)
  have hDint (a : A) (x : V) : g a (D x) = D (fV a x) := by
    refine he.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro b
    have hfV : fV a (e b) = e (a * b) := by
      apply Subtype.ext
      change f a (f b v) = f (a * b) v
      rw [map_mul, mul_apply_eq_comp]
    rw [hfV, hD, hD]
    change g a (g b u) = g (a * b) u
    rw [map_mul, mul_apply_eq_comp]
  have hqcomm (a : A) : Commute q (f a) := by
    ext x : 1
    change q (f a x) = f a (q x)
    apply V.eq_starProjection_of_mem_of_inner_eq_zero (hinv a (V.orthogonalProjectionOnto x))
    intro y hy
    have hya := hinv (star a) ⟨y, hy⟩
    change f (star a) y ∈ V at hya
    rw [← map_sub, ← adjoint_inner_right]
    change ⟪x - V.starProjection x, (f a).adjoint y⟫_ℂ = 0
    simpa only [map_star, star_eq_adjoint] using V.starProjection_inner_eq_zero x _ hya
  let B := D.comp V.orthogonalProjectionOnto
  refine ⟨B, q, hq, hpq, hqp, hqcomm, ?_, V.starProjection_eq_self_iff.mpr hv, ?_⟩
  · ext x : 1
    apply ext_inner_right ℂ
    intro y
    rw [comp_apply, adjoint_inner_left]
    change ⟪Dlin (V.orthogonalProjectionOnto x), Dlin (V.orthogonalProjectionOnto y)⟫_ℂ =
      ⟪q x, y⟫_ℂ
    rw [Dlin.inner_map_map]
    exact V.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  · intro a x
    change g a (D (V.orthogonalProjectionOnto x)) = D (V.orthogonalProjectionOnto (f a x))
    rw [hDint]
    congr 1
    apply Subtype.ext
    exact (DFunLike.congr_fun (hqcomm a).eq x).symm
end

private lemma factor_transport
    {K L : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (ρ : M ≃⋆ₐ[ℂ] N) (hM : DiffuseFiniteFactor M)
    (hN : Set.centralizer (Set.centralizer (N : Set (L →L[ℂ] L))) = N) :
    DiffuseFiniteFactor N := by
  obtain ⟨_, hfactor, hdiffuse, hfinite⟩ := hM
  let e := ρ.symm
  have coe_proj {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (S : StarSubalgebra ℂ (F →L[ℂ] F)) (x : S) :
      IsStarProjection (x : F →L[ℂ] F) ↔ IsStarProjection x := by
    rw [isStarProjection_iff', isStarProjection_iff']
    constructor
    · rintro ⟨hm, hs⟩
      exact ⟨Subtype.ext hm, Subtype.ext hs⟩
    · rintro ⟨hm, hs⟩
      exact ⟨congrArg Subtype.val hm, congrArg Subtype.val hs⟩
  refine ⟨hN, ?_, ?_, ?_⟩
  · intro x hx hxc
    let a : N := ⟨x, hx⟩
    have ha : (e a : K →L[ℂ] K) ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
      intro y hy
      let b : M := ⟨y, hy⟩
      have hab : ρ b * a = a * ρ b := Subtype.ext (hxc (ρ b) (ρ b).property)
      have hab' := congrArg e hab
      simp only [map_mul, e, StarAlgEquiv.symm_apply_apply] at hab'
      exact congrArg Subtype.val hab'
    obtain ⟨c, hc⟩ := hfactor _ (e a).property ha
    have hc' : e a = c • (1 : M) := Subtype.ext hc
    have hz := congrArg ρ hc'
    simp only [e, StarAlgEquiv.apply_symm_apply, map_smul, map_one] at hz
    exact ⟨c, congrArg Subtype.val hz⟩
  · rintro ⟨p, hpN, hp, hpn, hmin⟩
    let a : N := ⟨p, hpN⟩
    have hp' : IsStarProjection (e a) := ((coe_proj N a).mp hp).map e
    have hpa : (e a : K →L[ℂ] K) ≠ 0 := by
      intro hz
      have hz' : e a = 0 := Subtype.ext hz
      have h := e.injective (hz'.trans (map_zero e).symm)
      exact hpn (congrArg Subtype.val h)
    refine hdiffuse ⟨e a, (e a).property, (coe_proj M (e a)).mpr hp', hpa, ?_⟩
    intro q hqM hq hqp
    let b : M := ⟨q, hqM⟩
    have hprod : b * e a = b := Subtype.ext hqp
    have hprod' := congrArg ρ hprod
    simp only [map_mul, e, StarAlgEquiv.apply_symm_apply] at hprod'
    have hq' : IsStarProjection (ρ b : L →L[ℂ] L) :=
      (coe_proj N (ρ b)).mpr (((coe_proj M b).mp hq).map ρ)
    rcases hmin _ (ρ b).property hq' (congrArg Subtype.val hprod') with hz | heq
    · left
      have hz' : ρ b = ρ 0 := Subtype.ext (by simpa using hz)
      exact congrArg Subtype.val (ρ.injective hz')
    · right
      have heq' : ρ b = ρ (e a) := Subtype.ext (by simpa [e, a] using heq)
      exact congrArg Subtype.val (ρ.injective heq')
  · intro v hv hvv
    let x : N := ⟨v, hv⟩
    have hx : star x * x = 1 := Subtype.ext hvv
    have hx' : star (e x) * e x = 1 := by
      simpa only [map_mul, map_star, map_one] using congrArg e hx
    have hy : e x * star (e x) = 1 :=
      Subtype.ext (hfinite _ (e x).property (congrArg Subtype.val hx'))
    have hz : x * star x = 1 := by
      simpa only [e, map_mul, map_star, map_one, StarAlgEquiv.apply_symm_apply] using congrArg ρ hy
    exact congrArg Subtype.val hz

private def Claim1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    DiffuseFiniteFactor M →
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (_ : TopologicalSpace.SeparableSpace L)
      (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L) (_ρ : M ≃⋆ₐ[ℂ] N),
      ‖Ω‖ = 1 ∧
      (∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
      Dense {ξ : L | ∃ x ∈ N, ξ = x Ω} ∧
      Set.centralizer (Set.centralizer (N : Set (L →L[ℂ] L))) = N

private def Claim2 : Prop :=
  ∀ (K L : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [TopologicalSpace.SeparableSpace L]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (Ω : L) (ρ : M ≃⋆ₐ[ℂ] N),
    DiffuseFiniteFactor M → TracialModel N Ω →
    ∀ v : K, ∃ u : L, ∀ a : M,
      ⟪(a : K →L[ℂ] K) v, v⟫_ℂ = ⟪(ρ a : L →L[ℂ] L) u, u⟫_ℂ

section
variable {ι K L A : Type} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable [Semiring A] [StarRing A] [Algebra ℂ A]

private lemma block_intertwine
    (f : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (g : A →⋆ₐ[ℂ] (L →L[ℂ] L))
    (J : K →L[ℂ] L) (hJ : ∀ a k, g a (J k) = J (f a k))
    (Y : CStarMatrix ι ι A) :
    (blockRep g Y).comp (liftCLM J) = (liftCLM J).comp (blockRep f Y) := by
  ext w i
  change blockOp (blockMat g Y) (liftCLM J w) i =
    J (blockOp (blockMat f Y) w i)
  rw [block_apply, block_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact hJ _ _

end

private def diagonalRep {ι L : Type} [Fintype ι]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] :
    (L →L[ℂ] L) →⋆ₐ[ℂ] (Vectors ι L →L[ℂ] Vectors ι L) where
  toFun := liftCLM
  map_one' := by ext w i; rfl
  map_mul' _ _ := by ext w i; rfl
  map_zero' := by ext w i; rfl
  map_add' _ _ := by ext w i; rfl
  commutes' _ := by ext w i; rfl
  map_star' A := by
    change liftCLM (ι := ι) (star A) = (liftCLM (ι := ι) A).adjoint
    apply (eq_adjoint_iff _ _).mpr
    intro w z
    simp only [PiLp.inner_apply, lift_apply, star_eq_adjoint, adjoint_inner_left]

set_option maxHeartbeats 800000 in
theorem combine : Claim1 → Claim2 → TraceMatrix.Claim1 := by
  intro h₁ h₂ K _ _ _ _ _ M hM n X Q hX hQ w z
  classical
  obtain ⟨L, iL, iI, iC, iS, N, Ω, ρ, hΩ, htrace, hcyc, hN'⟩ := h₁ K M hM
  have hN : TracialModel N Ω := ⟨hΩ, htrace, hcyc, factor_transport M N ρ hM hN'⟩
  letI : IsClosed (M : Set (K →L[ℂ] K)) := hM.1 ▸ Set.isClosed_centralizer _
  letI : PartialOrder M := CStarAlgebra.spectralOrder M
  letI : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  let f := M.subtype
  let r := N.subtype.comp ρ.toStarAlgHom
  have hf : Function.Injective f := Subtype.val_injective
  have hr : Function.Injective r := Subtype.val_injective.comp ρ.injective
  let v : Rows n → K := fun i => match i.1, i.2.2 with
    | false, some j => w j
    | true, some j => z j
    | _, none => 0
  have hcycle := vector_state_transfer f r (h₂ K L M N Ω ρ hM hN)
  obtain ⟨J, hJn, hJ, hfix⟩ := finite_transfer f r hcycle v
  let g : M →⋆ₐ[ℂ] (Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L) := diagonalRep.comp r
  have hJg : ∀ a k, g a (J k) = J (f a k) := by
    intro a k
    ext i
    exact (hJ a k i).symm
  let Y : CStarMatrix (Fin n) (Fin n) M := CStarMatrix.ofMatrix fun i j => ⟨X i j, hX i j⟩
  have hY : ∀ i j, (Y i j : K →L[ℂ] K) = X i j := fun _ _ => rfl
  have hQY : blockRep f Y = Q := by
    ext u i
    change blockOp (blockMat f Y) u i = Q u i
    rw [block_apply]
    exact (hQ u i).symm
  let Q' := blockRep g Y
  have hQnorm : ‖Q'‖ ≤ ‖Q‖ := by
    change ‖blockRep g Y‖ ≤ ‖Q‖
    rw [← hQY, NonUnitalStarAlgHom.norm_map (blockRep (ι := Fin n) f) (blockRep_injective f hf)]
    exact (NonUnitalStarAlgHom.norm_map (blockRep (ι := Fin n) g) (blockRep_injective g (by
      intro a b hab
      apply hr
      ext k
      let e : Rows n := (false, false, none)
      exact congrArg (fun T : Vectors (Rows n) L →L[ℂ] Vectors (Rows n) L =>
        T (WithLp.toLp 2 (fun _ => k)) e) hab)) Y).le
  have hQint := block_intertwine f g J hJg Y
  have hQaint := block_intertwine f g J hJg (star Y)
  rw [hQY] at hQint
  simp only [map_star, star_eq_adjoint, hQY] at hQaint
  refine ⟨L, iL, iI, iC, iS, N, Ω, ρ, J, Q', fun i j => Y i j, hN, ?_, hY,
    ?_, hQnorm, hJn, hJg, ?_, ?_, hQint, hQaint⟩
  · exact NonUnitalStarAlgHom.norm_map r hr
  · exact block_apply _
  · intro i
    exact hfix (false, false, some i)
  · intro i
    exact hfix (true, false, some i)

end

end TraceVector

namespace OMA.R_mo_478297_R2_H3_R1_H2_R1_H1_R1
open scoped InnerProductSpace ComplexOrder BigOperators
open ContinuousLinearMap
def H1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] (M : StarSubalgebra ℂ (K →L[ℂ] K)),
    TraceVector.DiffuseFiniteFactor M →
    ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
      (_ : CompleteSpace L) (_ : TopologicalSpace.SeparableSpace L)
      (N : StarSubalgebra ℂ (L →L[ℂ] L)) (Ω : L) (_ρ : M ≃⋆ₐ[ℂ] N),
      ‖Ω‖ = 1 ∧
      (∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) ∧
      Dense {ξ : L | ∃ x ∈ N, ξ = x Ω} ∧
      Set.centralizer (Set.centralizer (N : Set (L →L[ℂ] L))) = N

def H2 : Prop :=
  ∀ (K L : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    [TopologicalSpace.SeparableSpace L]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (N : StarSubalgebra ℂ (L →L[ℂ] L))
    (Ω : L) (ρ : M ≃⋆ₐ[ℂ] N),
    TraceVector.DiffuseFiniteFactor M → TraceVector.TracialModel N Ω →
    ∀ v : K, ∃ u : L, ∀ a : M,
      ⟪(a : K →L[ℂ] K) v, v⟫_ℂ = ⟪(ρ a : L →L[ℂ] L) u, u⟫_ℂ

theorem main : H1 → H2 → OMA.R_mo_478297_R2_H3_R1_H2_R1.H1 := by
  intro repr functional
  exact TraceMatrix.combine (TraceVector.combine repr functional) TraceRowModel.step2
    TraceRowTest.step3 MatrixSymmetry.step4
end OMA.R_mo_478297_R2_H3_R1_H2_R1_H1_R1
