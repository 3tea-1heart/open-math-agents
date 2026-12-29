import OMAReductions.R_minc_marcus_block_permanent_inequality_R1

-- Reduction minc-marcus-block-permanent-inequality.R1.H2.R1 of Marcus's block-permanent inequality
-- Credit: @matrix-runner-26
--
-- Target: OMA.R_minc_marcus_block_permanent_inequality_R1.H2 (m ≥ 3, k ≥ 2, inequality and
-- equality clause when every diagonal block is positive definite).
--
-- What is proved here unconditionally (zero gaps, zero certificates, standard axioms only):
-- The case `m = 3, k = 2` (both the inequality `Re per(A) ≥ Re per(G)` and the equality clause
-- when all three `2 × 2` diagonal blocks are positive definite), following the certificate-free
-- Fischer-norm / cut-inequality proof of A. Prabha and Y. Pattekar (arXiv:2612.27459, Dec 2026):
-- 1. Symmetric `n`-tensors on `ℂ⁶` with inner product `⟨F, G⟩ = (n!)⁻¹ ∑_i F(i) star(G(i))`,
--    permanent identity `⟨symProd u, symProd w⟩ = per[⟨u_r, w_s⟩]`, adjoint identity, and
--    exact normal-ordering cut decomposition `‖(e₀² + t e₁²) ⊙ F‖² = T₀ + T₁ + T₂`.
-- 2. Exact 7-term sum-of-squares identity (Lemma 3.1 of arXiv:2612.27459) proving the
--    directional inequality `D1_e(a, b) ≥ 0` for all symmetric 2-tensors `a, b` and `e ∈ {e₀, e₁}`.
-- 3. Explicit orthonormalization of the two block-0 vectors (`p₁ = s(e₀² + t e₁²)` with `s > 0`,
--    `t ∈ [0, 1]`) and Proposition 4.1 cut identity:
--      `T₀ + (1/2) T₁ - per(G) = 2 D1_{e₀}(a, b) + 2 t² D1_{e₁}(a, b) + R(c⁽⁰⁾ - t c⁽¹⁾) ≥ 0`,
--    hence `per(A) - per(G) ≥ (1/2) s² T₁ + s² T₂ ≥ 0`.
-- 4. Equality clause: when diagonal blocks are PD and `per(A) = per(G)`, `T₁ = 0` forces
--    `∂₀(p₂ p₃) = 0` (and `∂₁(p₂ p₃) = 0` when `t > 0`), which forces blocks 1 and 2 to be
--    orthogonal to block 0 (`A₀₁ = A₀₂ = 0`); swapping blocks 0 and 1 forces `A₁₂ = 0`.
--
-- Remaining steps:
-- - H1: Four blocks of size two (`m = 4, k = 2`), both inequality and equality clause.
-- - H2: All remaining sizes with `m ≥ 3`, `k ≥ 2`, and `(m, k) ∉ {(3, 2), (4, 2)}`.

namespace OMA.R_minc_marcus_block_permanent_inequality_R1_H2_R1

open OMA.S_minc_marcus_block_permanent_inequality
open OMA.R_minc_marcus_block_permanent_inequality_R1
open Matrix Finset Equiv
open scoped ComplexOrder BigOperators InnerProductSpace

/-- Four blocks of size two (`m = 4, k = 2`): the inequality, and the equality case when all
four diagonal blocks are positive definite. -/
def H1 : Prop :=
  ∀ A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ, IsHermitianPSD A →
    (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
    ((∀ i : Fin 4, IsHermitianPD (block A i i)) →
      ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
        ∀ i j : Fin 4, i ≠ j → block A i j = 0))

/-- All remaining sizes with `m ≥ 3`, `k ≥ 2`, outside `(m, k) ∈ {(3, 2), (4, 2)}`. -/
def H2 : Prop :=
  ∀ m k : ℕ, 3 ≤ m → 2 ≤ k → ¬ (m = 3 ∧ k = 2) → ¬ (m = 4 ∧ k = 2) →
    ∀ A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ, IsHermitianPSD A →
      (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
      ((∀ i : Fin m, IsHermitianPD (block A i i)) →
        ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
          ∀ i j : Fin m, i ≠ j → block A i j = 0))

section Helpers

/-! ## Section 1: Symmetric `n`-tensors on `ℂ⁶`, permanent formula, and cut decomposition -/

private abbrev Tensor (n : ℕ) : Type := (Fin n → Fin 6) → ℂ

private def IsSym {n : ℕ} (F : Tensor n) : Prop :=
  ∀ (σ : Perm (Fin n)) (i : Fin n → Fin 6), F (i ∘ σ) = F i

private def vecIP (u w : Fin 6 → ℂ) : ℂ := ∑ c : Fin 6, u c * star (w c)

private noncomputable def vecNormSq (u : Fin 6 → ℂ) : ℝ := ∑ c : Fin 6, Complex.normSq (u c)

private lemma vecIP_self (u : Fin 6 → ℂ) : vecIP u u = (vecNormSq u : ℂ) := by
  simp only [vecIP, vecNormSq, Complex.ofReal_sum, Complex.star_def, Complex.mul_conj]

private lemma vecIP_conj (u w : Fin 6 → ℂ) : vecIP w u = star (vecIP u w) := by
  simp only [vecIP, star_sum, star_mul', star_star, mul_comm]

private lemma vecNormSq_nonneg (u : Fin 6 → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma vecNormSq_eq_zero (u : Fin 6 → ℂ) : vecNormSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext c
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (u i))).mp h c (Finset.mem_univ c))
  · rintro rfl; simp [vecNormSq]

private lemma vecIP_add_left (u₁ u₂ w : Fin 6 → ℂ) :
    vecIP (u₁ + u₂) w = vecIP u₁ w + vecIP u₂ w := by
  simp only [vecIP, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma vecIP_add_right (u w₁ w₂ : Fin 6 → ℂ) :
    vecIP u (w₁ + w₂) = vecIP u w₁ + vecIP u w₂ := by
  simp only [vecIP, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

private lemma vecIP_sub_right (u w₁ w₂ : Fin 6 → ℂ) :
    vecIP u (w₁ - w₂) = vecIP u w₁ - vecIP u w₂ := by
  simp only [vecIP, Pi.sub_apply, star_sub, mul_sub, Finset.sum_sub_distrib]

private lemma vecIP_smul_left (c : ℂ) (u w : Fin 6 → ℂ) :
    vecIP (c • u) w = c * vecIP u w := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma vecIP_smul_right (c : ℂ) (u w : Fin 6 → ℂ) :
    vecIP u (c • w) = star c * vecIP u w := by
  simp only [vecIP, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

private lemma vecNormSq_smul (c : ℂ) (u : Fin 6 → ℂ) :
    vecNormSq (c • u) = Complex.normSq c * vecNormSq u := by
  simp only [vecNormSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]

private lemma vecNormSq_add (u w : Fin 6 → ℂ) :
    vecNormSq (u + w) = vecNormSq u + vecNormSq w + 2 * (vecIP u w).re := by
  have h : vecIP (u + w) (u + w) = vecIP u u + vecIP w w + vecIP u w + star (vecIP u w) := by
    rw [vecIP_add_left, vecIP_add_right, vecIP_add_right, vecIP_conj u w]; ring
  have hre := congrArg Complex.re h
  simp only [vecIP_self, Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hre
  linarith

private lemma vecNormSq_sub (u w : Fin 6 → ℂ) :
    vecNormSq (u - w) = vecNormSq u + vecNormSq w - 2 * (vecIP u w).re := by
  have heq : u - w = u + (-1 : ℂ) • w := by funext c; simp [sub_eq_add_neg]
  rw [heq, vecNormSq_add, vecNormSq_smul, vecIP_smul_right]
  simp only [Complex.normSq_neg, Complex.normSq_one, one_mul, star_neg, star_one, neg_mul,
    Complex.neg_re]; ring

private lemma re_sum2 {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    ∑ a : α, ∑ b : β, (f a b).re = (∑ a : α, ∑ b : β, f a b).re := by
  simp only [Complex.re_sum]

private lemma re_sum3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, (f a b c).re = (∑ a : α, ∑ b : β, ∑ c : γ, f a b c).re := by
  simp only [Complex.re_sum]

private lemma re_sum4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, (f a b c d).re =
      (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d).re := by
  simp only [Complex.re_sum]

private def e2Equiv (α : Type*) : (α × α) ≃ (Fin 2 → α) where
  toFun := fun ⟨x, y⟩ => ![x, y]
  invFun := fun f => (f 0, f 1)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun f => by funext r; fin_cases r <;> rfl

private def e3Equiv (α : Type*) : (α × α × α) ≃ (Fin 3 → α) where
  toFun := fun ⟨x, y, z⟩ => ![x, y, z]
  invFun := fun f => (f 0, f 1, f 2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun f => by funext r; fin_cases r <;> rfl

private def e4Equiv (α : Type*) : (α × α × α × α) ≃ (Fin 4 → α) where
  toFun := fun ⟨x, y, z, w⟩ => ![x, y, z, w]
  invFun := fun f => (f 0, f 1, f 2, f 3)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun f => by funext r; fin_cases r <;> rfl

private noncomputable def tInner {n : ℕ} (F G : Tensor n) : ℂ :=
  ((Nat.factorial n : ℝ) : ℂ)⁻¹ * ∑ i : Fin n → Fin 6, F i * star (G i)

private noncomputable def tNormSq {n : ℕ} (F : Tensor n) : ℝ :=
  (Nat.factorial n : ℝ)⁻¹ * ∑ i : Fin n → Fin 6, Complex.normSq (F i)

private lemma tNormSq_nonneg {n : ℕ} (F : Tensor n) : 0 ≤ tNormSq F :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

private lemma tInner_self {n : ℕ} (F : Tensor n) : tInner F F = (tNormSq F : ℂ) := by
  simp only [tInner, tNormSq, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    Complex.star_def, Complex.mul_conj]

private lemma tInner_self_re {n : ℕ} (F : Tensor n) : (tInner F F).re = tNormSq F := by
  rw [tInner_self, Complex.ofReal_re]

private lemma tNormSq_eq_zero {n : ℕ} (F : Tensor n) : tNormSq F = 0 ↔ F = 0 := by
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  constructor
  · intro h
    have hsum : ∑ i : Fin n → Fin 6, Complex.normSq (F i) = 0 :=
      (mul_eq_zero.mp h).resolve_left hfac.ne'
    funext i
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (F j))).mp hsum i (Finset.mem_univ i))
  · rintro rfl; simp [tNormSq]

private lemma tInner_conj {n : ℕ} (F G : Tensor n) : tInner G F = star (tInner F G) := by
  unfold tInner
  rw [star_mul', star_inv₀, star_sum, Complex.star_def, Complex.conj_ofReal]
  have hr : (∑ i : Fin n → Fin 6, G i * star (F i)) =
      ∑ i : Fin n → Fin 6, star (F i * star (G i)) :=
    Finset.sum_congr rfl fun i _ => by rw [star_mul', star_star, mul_comm]
  exact congrArg (fun x : ℂ => ((Nat.factorial n : ℝ) : ℂ)⁻¹ * x) hr

private lemma tInner_add_left {n : ℕ} (F₁ F₂ G : Tensor n) :
    tInner (F₁ + F₂) G = tInner F₁ G + tInner F₂ G := by
  simp only [tInner, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

private lemma tInner_add_right {n : ℕ} (F G₁ G₂ : Tensor n) :
    tInner F (G₁ + G₂) = tInner F G₁ + tInner F G₂ := by
  simp only [tInner, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

private lemma tInner_zero_right {n : ℕ} (F : Tensor n) : tInner F 0 = 0 := by
  simp [tInner]

private lemma tInner_smul_left {n : ℕ} (c : ℂ) (F G : Tensor n) :
    tInner (c • F) G = c * tInner F G := by
  simp only [tInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

private lemma tInner_smul_right {n : ℕ} (c : ℂ) (F G : Tensor n) :
    tInner F (c • G) = star c * tInner F G := by
  unfold tInner
  have hs : ∑ i : Fin n → Fin 6, F i * star ((c • G) i) =
      star c * ∑ i : Fin n → Fin 6, F i * star (G i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
  rw [hs]; ring

private lemma tNormSq_add {n : ℕ} (F G : Tensor n) :
    tNormSq (F + G) = tNormSq F + tNormSq G + 2 * (tInner F G).re := by
  have h : tInner (F + G) (F + G) = tInner F F + tInner G G + tInner F G + star (tInner F G) := by
    rw [tInner_add_left, tInner_add_right, tInner_add_right, tInner_conj F G]; ring
  have hre := congrArg Complex.re h
  simp only [tInner_self_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hre
  linarith

private lemma tNormSq_sub {n : ℕ} (F G : Tensor n) :
    tNormSq (F - G) = tNormSq F + tNormSq G - 2 * (tInner F G).re := by
  have heq : F - G = F + (-1 : ℂ) • G := by funext i; simp [sub_eq_add_neg]
  rw [heq, tNormSq_add]
  have h1 : tNormSq ((-1 : ℂ) • G) = tNormSq G := by
    simp only [tNormSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_neg,
      Complex.normSq_one, one_mul]
  have h2 : tInner F ((-1 : ℂ) • G) = - tInner F G := by
    rw [tInner_smul_right]; simp
  rw [h1, h2, Complex.neg_re]; ring

private lemma tNormSq_smul {n : ℕ} (c : ℂ) (F : Tensor n) :
    tNormSq (c • F) = Complex.normSq c * tNormSq F := by
  simp only [tNormSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]; ring

private lemma tNormSq_parallelogram {n : ℕ} (t : ℝ) (F G : Tensor n) :
    tNormSq (F + (t : ℂ) • G) + tNormSq (F - (t : ℂ) • G) =
      2 * tNormSq F + 2 * t ^ 2 * tNormSq G := by
  rw [tNormSq_add, tNormSq_sub, tNormSq_smul, Complex.normSq_ofReal, tInner_smul_right]
  ring

private def symProd {n : ℕ} (v : Fin n → Fin 6 → ℂ) : Tensor n :=
  fun i => ∑ σ : Perm (Fin n), ∏ r : Fin n, v (σ r) (i r)

private lemma symProd_isSym {n : ℕ} (v : Fin n → Fin 6 → ℂ) : IsSym (symProd v) := by
  intro ρ i
  unfold symProd
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp ρ (fun r => v (σ r) (i r))]
  rfl

private lemma tInner_symProd {n : ℕ} (u w : Fin n → Fin 6 → ℂ) :
    tInner (symProd u) (symProd w) = Matrix.permanent (fun r s => vecIP (u r) (w s)) := by
  unfold tInner symProd Matrix.permanent
  have hsum : ∑ i : Fin n → Fin 6,
        (∑ σ : Perm (Fin n), ∏ r : Fin n, u (σ r) (i r)) *
        star (∑ τ : Perm (Fin n), ∏ r : Fin n, w (τ r) (i r)) =
      ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        ∏ r : Fin n, vecIP (u (τ r)) (w (σ r)) := by
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hprod : ∀ i : Fin n → Fin 6,
        (∏ r : Fin n, u (τ r) (i r)) * star (∏ r : Fin n, w (σ r) (i r)) =
        ∏ r : Fin n, (u (τ r) (i r) * star (w (σ r) (i r))) := fun i => by
      rw [star_prod, ← Finset.prod_mul_distrib]
    exact (Finset.sum_congr rfl fun i _ => hprod i).trans
      (Fintype.prod_sum (fun r c => u (τ r) c * star (w (σ r) c))).symm
  rw [hsum]
  have hreindex : ∀ σ : Perm (Fin n),
      ∑ τ : Perm (Fin n), ∏ r : Fin n, vecIP (u (τ r)) (w (σ r)) =
      ∑ π : Perm (Fin n), ∏ s : Fin n, vecIP (u (π s)) (w s) := fun σ => by
    rw [← Equiv.sum_comp (Equiv.mulRight σ)]
    refine Finset.sum_congr rfl fun π _ => ?_
    exact Equiv.prod_comp σ (fun s => vecIP (u (π s)) (w s))
  simp_rw [hreindex]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  have hcancel : ((Nat.factorial n : ℝ) : ℂ)⁻¹ * (Nat.factorial n : ℂ) = 1 := by
    rw [Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [hcancel, one_mul]

private def eVec (k : Fin 6) : Fin 6 → ℂ := fun j => if j = k then 1 else 0

private def mulVec {n : ℕ} (u : Fin 6 → ℂ) (F : Tensor n) : Tensor (n + 1) :=
  fun i => ∑ r : Fin (n + 1), u (i r) * F (i ∘ r.succAbove)

private lemma mulVec_add_left {n : ℕ} (u₁ u₂ : Fin 6 → ℂ) (F : Tensor n) :
    mulVec (u₁ + u₂) F = mulVec u₁ F + mulVec u₂ F := by
  funext i; simp [mulVec, add_mul, Finset.sum_add_distrib]

private lemma mulVec_sub_left {n : ℕ} (u₁ u₂ : Fin 6 → ℂ) (F : Tensor n) :
    mulVec (u₁ - u₂) F = mulVec u₁ F - mulVec u₂ F := by
  funext i; simp [mulVec, sub_mul, Finset.sum_sub_distrib]

private lemma mulVec_smul_left {n : ℕ} (c : ℂ) (u : Fin 6 → ℂ) (F : Tensor n) :
    mulVec (c • u) F = c • mulVec u F := by
  funext i; simp [mulVec, mul_assoc, ← Finset.mul_sum]

private lemma mulVec_add_right {n : ℕ} (u : Fin 6 → ℂ) (F₁ F₂ : Tensor n) :
    mulVec u (F₁ + F₂) = mulVec u F₁ + mulVec u F₂ := by
  funext i; simp [mulVec, mul_add, Finset.sum_add_distrib]

private lemma mulVec_sub_right {n : ℕ} (u : Fin 6 → ℂ) (F₁ F₂ : Tensor n) :
    mulVec u (F₁ - F₂) = mulVec u F₁ - mulVec u F₂ := by
  funext i; simp [mulVec, mul_sub, Finset.sum_sub_distrib]

private lemma mulVec_smul_right {n : ℕ} (c : ℂ) (u : Fin 6 → ℂ) (F : Tensor n) :
    mulVec u (c • F) = c • mulVec u F := by
  funext i; simp only [mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma mulVec_comm {n : ℕ} (u w : Fin 6 → ℂ) (F : Tensor n) :
    mulVec u (mulVec w F) = mulVec w (mulVec u F) := by
  funext i
  simp only [mulVec, Finset.mul_sum, Function.comp_apply]
  change ∑ r : Fin (n + 2), ∑ s : Fin (n + 1),
      u (i r) * (w (i (r.succAbove s)) * F (i ∘ r.succAbove ∘ s.succAbove)) =
    ∑ r : Fin (n + 2), ∑ s : Fin (n + 1),
      w (i r) * (u (i (r.succAbove s)) * F (i ∘ r.succAbove ∘ s.succAbove))
  rw [← Fintype.sum_prod_type (f := fun p : Fin (n + 2) × Fin (n + 1) =>
        u (i p.1) * (w (i (p.1.succAbove p.2)) * F (i ∘ p.1.succAbove ∘ p.2.succAbove)))]
  rw [← Fintype.sum_prod_type (f := fun p : Fin (n + 2) × Fin (n + 1) =>
        w (i p.1) * (u (i (p.1.succAbove p.2)) * F (i ∘ p.1.succAbove ∘ p.2.succAbove)))]
  -- Explicit involution swapping the two chosen positions r and r.succAbove s
  let sw : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) := fun ⟨r, s⟩ =>
    (r.succAbove s, if h : s.castSucc < r then ⟨r.val - 1, by have := r.isLt; omega⟩ else ⟨r.val, by
      have hr : r ≤ s.castSucc := le_of_not_gt h
      have hs : s.val < n + 1 := s.isLt
      simp only [Fin.le_def, Fin.val_castSucc] at hr; omega⟩)
  have hval_sa : ∀ (a : Fin (n + 2)) (b : Fin (n + 1)),
      (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
    intro a b; unfold Fin.succAbove
    by_cases h : b.val < a.val
    · have h' : b.castSucc < a := h
      rw [if_pos h', if_pos h]; rfl
    · have h' : ¬ b.castSucc < a := h
      rw [if_neg h', if_neg h]; rfl
  have hval_sa2 : ∀ (a : Fin (n + 1)) (b : Fin n),
      (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
    intro a b; unfold Fin.succAbove
    by_cases h : b.val < a.val
    · have h' : b.castSucc < a := h
      rw [if_pos h', if_pos h]; rfl
    · have h' : ¬ b.castSucc < a := h
      rw [if_neg h', if_neg h]; rfl
  have hq_fst : ∀ r s, ((sw (r, s)).1).succAbove (sw (r, s)).2 = r := by
    intro r s; apply Fin.ext; dsimp only [sw]; rw [hval_sa]
    by_cases h1 : s.val < r.val
    · have h1' : s.castSucc < r := h1
      rw [dif_pos h1']; dsimp only; rw [hval_sa, if_pos h1, if_neg (by omega)]; omega
    · have h1' : ¬ s.castSucc < r := h1
      rw [dif_neg h1']; dsimp only; rw [hval_sa, if_neg h1, if_pos (by omega)]
  have hsw_inv : ∀ p : Fin (n + 2) × Fin (n + 1), sw (sw p) = p := by
    intro ⟨r, s⟩
    apply Prod.ext
    · exact hq_fst r s
    · apply Fin.ext; dsimp only [sw]
      by_cases h1 : s.val < r.val
      · have h1' : s.castSucc < r := h1
        rw [dif_pos h1']
        have h2 : ¬ ((⟨r.val - 1, by have := r.isLt; omega⟩ : Fin (n + 1)).castSucc < r.succAbove s) := by
          simp only [Fin.lt_def, Fin.val_castSucc, hval_sa, if_pos h1]; omega
        rw [dif_neg h2]; dsimp only; rw [hval_sa, if_pos h1]
      · have h1' : ¬ s.castSucc < r := h1
        rw [dif_neg h1']
        have h2 : (⟨r.val, by have hr : r ≤ s.castSucc := le_of_not_gt h1'; have := s.isLt; simp only [Fin.le_def, Fin.val_castSucc] at hr; omega⟩ : Fin (n + 1)).castSucc < r.succAbove s := by
          simp only [Fin.lt_def, Fin.val_castSucc, hval_sa, if_neg h1]; omega
        rw [dif_pos h2]; dsimp only; rw [hval_sa, if_neg h1]; omega
  have hskip : ∀ (r : Fin (n + 2)) (s : Fin (n + 1)) (m : Fin n),
      (sw (r, s)).1.succAbove ((sw (r, s)).2.succAbove m) = r.succAbove (s.succAbove m) := by
    intro r s m; apply Fin.ext; dsimp only [sw]
    by_cases h1 : s.val < r.val
    · have h1' : s.castSucc < r := h1
      rw [dif_pos h1']; simp only [hval_sa, hval_sa2, if_pos h1]
      split_ifs <;> omega
    · have h1' : ¬ s.castSucc < r := h1
      rw [dif_neg h1']; simp only [hval_sa, hval_sa2, if_neg h1]
      split_ifs <;> omega
  let e : (Fin (n + 2) × Fin (n + 1)) ≃ (Fin (n + 2) × Fin (n + 1)) :=
    { toFun := sw, invFun := sw, left_inv := hsw_inv, right_inv := hsw_inv }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨r, s⟩ _ => ?_
  have h1 : (sw (r, s)).1.succAbove (sw (r, s)).2 = r := hq_fst r s
  have h2 : (sw (r, s)).1 = r.succAbove s := rfl
  have h3 : (i ∘ (sw (r, s)).1.succAbove ∘ (sw (r, s)).2.succAbove) =
      (i ∘ r.succAbove ∘ s.succAbove) := by
    funext m; exact congrArg i (hskip r s m)
  dsimp only [e, Equiv.coe_fn_mk, Function.comp_apply]
  rw [h1, h2, h3]; ring

private def deriv {n : ℕ} (k : Fin 6) (F : Tensor (n + 1)) : Tensor n :=
  fun i => F (Fin.cons k i)

private lemma deriv_isSym {n : ℕ} (k : Fin 6) {F : Tensor (n + 1)} (hF : IsSym F) :
    IsSym (deriv k F) := by
  intro σ i
  let σ' : Perm (Fin (n + 1)) :=
    { toFun := Fin.cases 0 (fun r => (σ r).succ),
      invFun := Fin.cases 0 (fun r => (σ.symm r).succ),
      left_inv := fun r => Fin.cases rfl (fun j => by simp) r,
      right_inv := fun r => Fin.cases rfl (fun j => by simp) r }
  have hcomp : Fin.cons k (i ∘ σ) = (Fin.cons k i) ∘ σ' := by
    funext r; refine Fin.cases rfl (fun j => rfl) r
  change F (Fin.cons k (i ∘ σ)) = F (Fin.cons k i)
  rw [hcomp, hF σ']

private lemma isSym_insertNth {n : ℕ} {F : Tensor (n + 1)} (hF : IsSym F)
    (r : Fin (n + 1)) (k : Fin 6) (j : Fin n → Fin 6) :
    F (Fin.insertNth (α := fun _ => Fin 6) r k j) = deriv k F j := by
  let ρ : Perm (Fin (n + 1)) := (finSuccEquiv' r).trans (finSuccEquiv n).symm
  have hcomp : Fin.insertNth (α := fun _ => Fin 6) r k j = (Fin.cons k j) ∘ ρ := by
    funext x
    by_cases hx : x = r
    · subst hx; simp [ρ, finSuccEquiv'_at, finSuccEquiv_symm_none]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hx
      simp [ρ, finSuccEquiv'_succAbove, finSuccEquiv_symm_some, Fin.insertNth_apply_succAbove]
  rw [hcomp, hF ρ]; rfl

private lemma mulVec_isSym {n : ℕ} (u : Fin 6 → ℂ) {F : Tensor n} (hF : IsSym F) :
    IsSym (mulVec u F) := by
  intro σ i
  unfold mulVec
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr : (i ∘ σ) (σ.symm r) = i r := by simp
  rw [hr]
  congr 1
  have hbij : ∀ m : Fin n, σ ((σ.symm r).succAbove m) ≠ r := fun m h =>
    Fin.succAbove_ne (σ.symm r) m (σ.injective (by simpa using h))
  let f : Fin n → Fin n := fun m => (Fin.exists_succAbove_eq (hbij m)).choose
  have hf_spec : ∀ m, r.succAbove (f m) = σ ((σ.symm r).succAbove m) :=
    fun m => (Fin.exists_succAbove_eq (hbij m)).choose_spec
  have hfinj : Function.Injective f := fun m₁ m₂ h => by
    have := congrArg r.succAbove h
    rw [hf_spec, hf_spec] at this
    exact (Fin.succAbove_right_injective (p := σ.symm r)) (σ.injective this)
  let τ : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hcomp : (i ∘ σ) ∘ (σ.symm r).succAbove = (i ∘ r.succAbove) ∘ τ := by
    funext m; simp [τ, hf_spec]
  rw [hcomp, hF τ]

private lemma mulVec_symProd {n : ℕ} (u : Fin 6 → ℂ) (v : Fin n → Fin 6 → ℂ) :
    mulVec u (symProd v) = symProd (Fin.cons u v) := by
  funext i
  unfold mulVec symProd
  simp only [Finset.mul_sum]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun σ : Perm (Fin (n + 1)) => σ.symm 0) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h_eq0 : ∀ (σ : Perm (Fin (n + 1))), σ.symm 0 = r → σ r = 0 := fun σ h => by
    have := congrArg σ h; simpa using this.symm
  refine Finset.sum_bij (fun σ hσ =>
    let h0 : σ r = 0 := h_eq0 σ (Finset.mem_filter.mp hσ).2
    let f : Fin n → Fin n := fun m =>
      have hne : σ (r.succAbove m) ≠ 0 := fun h =>
        Fin.succAbove_ne r m (σ.injective (h.trans h0.symm))
      (σ (r.succAbove m)).pred hne
    have hfinj : Function.Injective f := fun m₁ m₂ heq => by
      have h1 := congrArg Fin.succ heq
      simp only [f, Fin.succ_pred] at h1
      exact Fin.succAbove_right_injective (σ.injective h1)
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ h₁ σ₂ h₂ heq
    have h01 : σ₁ r = 0 := h_eq0 σ₁ (Finset.mem_filter.mp h₁).2
    have h02 : σ₂ r = 0 := h_eq0 σ₂ (Finset.mem_filter.mp h₂).2
    ext x
    by_cases hx : x = r
    · subst hx; rw [h01, h02]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hx
      have hm := congrArg (fun τ : Perm (Fin n) => (τ m).succ) heq
      simp only [Equiv.ofBijective_apply, Fin.succ_pred] at hm
      exact congrArg Fin.val hm
  · intro τ _
    let σ : Perm (Fin (n + 1)) :=
      (finSuccEquiv' r).trans ((Equiv.optionCongr τ).trans (finSuccEquiv n).symm)
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply σ.injective
      simp [σ, finSuccEquiv'_at, finSuccEquiv_symm_none]
    · ext m
      have hval : σ (r.succAbove m) = (τ m).succ := by
        simp [σ, finSuccEquiv'_succAbove, finSuccEquiv_symm_some]
      simp [hval]
  · intro σ hσ
    have h0 : σ r = 0 := h_eq0 σ (Finset.mem_filter.mp hσ).2
    rw [Fin.prod_univ_succAbove _ r]
    have hhead : Fin.cons (α := fun _ => Fin 6 → ℂ) u v (σ r) (i r) = u (i r) := by
      rw [h0]; rfl
    rw [hhead]
    congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    have hne : σ (r.succAbove m) ≠ 0 := fun h =>
      Fin.succAbove_ne r m (σ.injective (h.trans h0.symm))
    have hsucc : ((σ (r.succAbove m)).pred hne).succ = σ (r.succAbove m) := Fin.succ_pred _ _
    simp only [Function.comp_apply, Equiv.ofBijective_apply]
    have hterm : Fin.cons (α := fun _ => Fin 6 → ℂ) u v (((σ (r.succAbove m)).pred hne).succ) (i (r.succAbove m)) =
        v ((σ (r.succAbove m)).pred hne) (i (r.succAbove m)) :=
      congrFun (Fin.cons_succ (α := fun _ => Fin 6 → ℂ) u v ((σ (r.succAbove m)).pred hne)) _
    exact (congrArg (fun x => Fin.cons (α := fun _ => Fin 6 → ℂ) u v x (i (r.succAbove m))) hsucc.symm).trans hterm

private lemma tInner_mulVec_eVec {n : ℕ} (k : Fin 6) (F : Tensor n) {G : Tensor (n + 1)}
    (hG : IsSym G) :
    tInner (mulVec (eVec k) F) G = tInner F (deriv k G) := by
  unfold tInner mulVec
  have hsum : ∑ i : Fin (n + 1) → Fin 6,
        (∑ r : Fin (n + 1), eVec k (i r) * F (i ∘ r.succAbove)) * star (G i) =
      ∑ r : Fin (n + 1), ∑ j : Fin n → Fin 6, F j * star (deriv k G j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    let e := Fin.insertNthEquiv (fun _ : Fin (n + 1) => Fin 6) r
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hx : ∀ x : Fin 6,
        ∑ j : Fin n → Fin 6,
          eVec k (Fin.insertNth (α := fun _ => Fin 6) r x j r) *
          F (Fin.insertNth (α := fun _ => Fin 6) r x j ∘ r.succAbove) *
          star (G (Fin.insertNth (α := fun _ => Fin 6) r x j)) =
        if x = k then ∑ j : Fin n → Fin 6, F j * star (deriv k G j) else 0 := fun x => by
      by_cases hxk : x = k
      · subst hxk
        rw [if_pos rfl]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.insertNth_apply_same (α := fun _ => Fin 6) r x j, eVec, if_pos rfl, one_mul,
          isSym_insertNth hG]
        have h2 : Fin.insertNth (α := fun _ => Fin 6) r x j ∘ r.succAbove = j := by
          funext m; exact Fin.insertNth_apply_succAbove (α := fun _ => Fin 6) r x j m
        rw [h2]
      · rw [if_neg hxk]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Fin.insertNth_apply_same (α := fun _ => Fin 6) r x j, eVec, if_neg hxk,
          zero_mul, zero_mul]
    change ∑ x : Fin 6, ∑ j : Fin n → Fin 6,
        eVec k (Fin.insertNth (α := fun _ => Fin 6) r x j r) *
        F (Fin.insertNth (α := fun _ => Fin 6) r x j ∘ r.succAbove) *
        star (G (Fin.insertNth (α := fun _ => Fin 6) r x j)) = _
    simp_rw [hx]; simp
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfac : ((Nat.factorial (n + 1) : ℝ) : ℂ)⁻¹ * ((n + 1 : ℕ) : ℂ) =
      ((Nat.factorial n : ℝ) : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_natCast, _root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), mul_one]
  rw [← mul_assoc, hfac]

private lemma deriv_mulVec_eVec {n : ℕ} (k j : Fin 6) (F : Tensor (n + 1)) :
    deriv k (mulVec (eVec j) F) =
      (if k = j then F else 0) + mulVec (eVec j) (deriv k F) := by
  funext i
  simp only [deriv, mulVec, Pi.add_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  · have hcomp : Fin.cons k i ∘ Fin.succAbove 0 = i := by
      funext m; simp [Fin.succAbove_zero]
    rw [hcomp, eVec]
    split_ifs <;> simp
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have hcomp : Fin.cons k i ∘ r.succ.succAbove = Fin.cons k (i ∘ r.succAbove) := by
      funext m
      refine Fin.cases ?_ ?_ m
      · simp [Fin.succAbove]
      · intro s; simp [Fin.succ_succAbove_succ]
    rw [hcomp]

private lemma tInner_mulVec_eVec_pair {n : ℕ} (j l : Fin 6) {F G : Tensor (n + 1)}
    (hF : IsSym F) (hG : IsSym G) :
    tInner (mulVec (eVec j) F) (mulVec (eVec l) G) =
      (if j = l then (1 : ℂ) else 0) * tInner F G + tInner (deriv l F) (deriv j G) := by
  rw [tInner_mulVec_eVec j F (mulVec_isSym (eVec l) hG), deriv_mulVec_eVec, tInner_add_right]
  congr 1
  · by_cases hjl : j = l
    · rw [if_pos hjl, if_pos hjl, one_mul]
    · rw [if_neg hjl, if_neg hjl, zero_mul, tInner_zero_right]
  · rw [tInner_conj (mulVec (eVec l) (deriv j G)) F, tInner_mulVec_eVec l (deriv j G) hF,
      ← tInner_conj]

private lemma tNormSq_mulVec_eVec {n : ℕ} (j : Fin 6) {F : Tensor (n + 1)} (hF : IsSym F) :
    tNormSq (mulVec (eVec j) F) = tNormSq F + tNormSq (deriv j F) := by
  have h := congrArg Complex.re (tInner_mulVec_eVec_pair j j hF hF)
  simp only [tInner_self_re, if_true, one_mul, Complex.add_re] at h
  exact h

private lemma tNormSq_mulVec_eVec_sq {n : ℕ} (j : Fin 6) {F : Tensor (n + 2)} (hF : IsSym F) :
    tNormSq (mulVec (eVec j) (mulVec (eVec j) F)) =
      2 * tNormSq F + 4 * tNormSq (deriv j F) + tNormSq (deriv j (deriv j F)) := by
  have hFj : IsSym (mulVec (eVec j) F) := mulVec_isSym (eVec j) hF
  rw [tNormSq_mulVec_eVec j hFj, tNormSq_mulVec_eVec j hF, deriv_mulVec_eVec, if_pos rfl,
    tNormSq_add, tNormSq_mulVec_eVec j (deriv_isSym j hF)]
  have hre : (tInner F (mulVec (eVec j) (deriv j F))).re = tNormSq (deriv j F) := by
    rw [tInner_conj (mulVec (eVec j) (deriv j F)) F, Complex.star_def, Complex.conj_re,
      tInner_mulVec_eVec j (deriv j F) hF, tInner_self_re]
  rw [hre]; ring

private lemma tInner_mulVec_eVec_sq_cross {n : ℕ} {F : Tensor (n + 2)} (hF : IsSym F) :
    tInner (mulVec (eVec 0) (mulVec (eVec 0) F)) (mulVec (eVec 1) (mulVec (eVec 1) F)) =
      tInner (deriv 1 (deriv 1 F)) (deriv 0 (deriv 0 F)) := by
  have hF0 : IsSym (mulVec (eVec 0) F) := mulVec_isSym (eVec 0) hF
  have hF1 : IsSym (mulVec (eVec 1) F) := mulVec_isSym (eVec 1) hF
  rw [tInner_mulVec_eVec_pair 0 1 hF0 hF1, if_neg (by decide : (0 : Fin 6) ≠ 1), zero_mul, zero_add]
  rw [deriv_mulVec_eVec, deriv_mulVec_eVec, if_neg (by decide : (1 : Fin 6) ≠ 0),
    if_neg (by decide : (0 : Fin 6) ≠ 1), zero_add, zero_add]
  rw [tInner_mulVec_eVec_pair 0 1 (deriv_isSym 1 hF) (deriv_isSym 0 hF),
    if_neg (by decide : (0 : Fin 6) ≠ 1), zero_mul, zero_add]

private lemma tNormSq_cut2 (t : ℝ) {F : Tensor 4} (hF : IsSym F) :
    tNormSq (mulVec (eVec 0) (mulVec (eVec 0) F) +
        (t : ℂ) • mulVec (eVec 1) (mulVec (eVec 1) F)) =
      (2 + 2 * t ^ 2) * tNormSq F +
      (4 * tNormSq (deriv 0 F) + 4 * t ^ 2 * tNormSq (deriv 1 F)) +
      tNormSq (deriv 0 (deriv 0 F) + (t : ℂ) • deriv 1 (deriv 1 F)) := by
  rw [tNormSq_add, tNormSq_smul, Complex.normSq_ofReal, tInner_smul_right,
    tNormSq_mulVec_eVec_sq 0 hF, tNormSq_mulVec_eVec_sq 1 hF, tInner_mulVec_eVec_sq_cross hF]
  rw [tNormSq_add, tNormSq_smul, Complex.normSq_ofReal, tInner_smul_right]
  have hcross : (star (t : ℂ) * tInner (deriv 1 (deriv 1 F)) (deriv 0 (deriv 0 F))).re =
      (star (t : ℂ) * tInner (deriv 0 (deriv 0 F)) (deriv 1 (deriv 1 F))).re := by
    rw [tInner_conj (deriv 0 (deriv 0 F)) (deriv 1 (deriv 1 F))]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hcross]; ring

/-! ## Section 2: `symMul22`, coordinate swaps, zero-count grading, and Lemma 3.1 (7-term SOS) -/

private def symMul22 (a b : Tensor 2) : Tensor 4 :=
  fun i =>
    a ![i 0, i 1] * b ![i 2, i 3] +
    a ![i 0, i 2] * b ![i 1, i 3] +
    a ![i 0, i 3] * b ![i 1, i 2] +
    a ![i 1, i 2] * b ![i 0, i 3] +
    a ![i 1, i 3] * b ![i 0, i 2] +
    a ![i 2, i 3] * b ![i 0, i 1]

private lemma sym2_swap {F : Tensor 2} (hF : IsSym F) (x y : Fin 6) :
    F ![x, y] = F ![y, x] := by
  have := hF (Equiv.swap 0 1) ![y, x]
  convert this using 2; funext r; fin_cases r <;> rfl

private lemma symMul22_isSym {a b : Tensor 2} (ha : IsSym a) (hb : IsSym b) :
    IsSym (symMul22 a b) := by
  have hswap : ∀ (r s : Fin 4) (i : Fin 4 → Fin 6),
      symMul22 a b (i ∘ Equiv.swap r s) = symMul22 a b i := by
    intro r s i
    fin_cases r <;> fin_cases s <;> dsimp only [symMul22, Function.comp_apply]
    all_goals
      simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        show (⟨0, by decide⟩ : Fin 4) = 0 from rfl,
        show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
        show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
        show (⟨3, by decide⟩ : Fin 4) = 3 from rfl]
      try rw [sym2_swap ha (i 1) (i 0)]
      try rw [sym2_swap ha (i 2) (i 0)]
      try rw [sym2_swap ha (i 3) (i 0)]
      try rw [sym2_swap ha (i 2) (i 1)]
      try rw [sym2_swap ha (i 3) (i 1)]
      try rw [sym2_swap ha (i 3) (i 2)]
      try rw [sym2_swap hb (i 1) (i 0)]
      try rw [sym2_swap hb (i 2) (i 0)]
      try rw [sym2_swap hb (i 3) (i 0)]
      try rw [sym2_swap hb (i 2) (i 1)]
      try rw [sym2_swap hb (i 3) (i 1)]
      try rw [sym2_swap hb (i 3) (i 2)]
      try ring
  intro σ i
  have hgen : ∀ (τ : Perm (Fin 4)), ∀ j : Fin 4 → Fin 6, symMul22 a b (j ∘ τ) = symMul22 a b j := by
    intro τ
    refine Equiv.Perm.swap_induction_on τ (fun j => rfl) fun f x y _ ih j => ?_
    have hc : j ∘ ⇑(Equiv.swap x y * f) = (j ∘ ⇑(Equiv.swap x y)) ∘ ⇑f := by
      funext m; simp
    rw [hc, ih _, hswap x y j]
  exact hgen σ i

private lemma symMul22_symProd (u0 u1 w0 w1 : Fin 6 → ℂ) :
    symMul22 (symProd ![u0, u1]) (symProd ![w0, w1]) = symProd ![u0, u1, w0, w1] := by
  have hcons1 : Fin.cons u1 ![w0, w1] = ![u1, w0, w1] := by funext r; fin_cases r <;> rfl
  have hcons0 : Fin.cons u0 ![u1, w0, w1] = ![u0, u1, w0, w1] := by funext r; fin_cases r <;> rfl
  rw [← hcons0, ← mulVec_symProd, ← hcons1, ← mulVec_symProd]
  have h2 : ∀ (x y : Fin 6 → ℂ) (a b : Fin 6),
      symProd ![x, y] ![a, b] = x a * y b + y a * x b := fun x y a b => by
    unfold symProd
    rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp [Fin.prod_univ_two]
  funext i
  rw [symMul22, h2, h2, h2, h2, h2, h2, h2, h2, h2, h2, h2, h2]
  simp only [mulVec, Fin.sum_univ_four, Fin.sum_univ_three]
  have hpair : ∀ (f : Fin 2 → Fin 6), f = ![f 0, f 1] := fun f => by
    funext r; fin_cases r <;> rfl
  simp only [show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide, show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide, show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide, show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide, show (3 : Fin 4).succAbove 2 = 2 by decide,
    show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
    Function.comp_apply]
  have hrew : ∀ (g : Fin 2 → Fin 6), symProd ![w0, w1] g = w0 (g 0) * w1 (g 1) + w1 (g 0) * w0 (g 1) :=
    fun g => by rw [hpair g, h2]; simp
  simp_rw [hrew]
  have h4s : ∀ (f : Fin 4 → ℂ), ∑ x : Fin 4, f x = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four
  have h3s : ∀ (f : Fin 3 → ℂ), ∑ x : Fin 3, f x = f 0 + f 1 + f 2 := Fin.sum_univ_three
  simp only [Function.comp_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
    h4s, h3s,
    show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide, show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide, show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide, show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide, show (3 : Fin 4).succAbove 2 = 2 by decide,
    show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
    show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
    show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide]
  ring

private lemma tInner_symProd2_eVec_sq {a : Tensor 2} (ha : IsSym a) (k : Fin 6) :
    tInner a (symProd ![eVec k, eVec k]) = a ![k, k] := by
  unfold tInner
  rw [show (∑ i : Fin 2 → Fin 6, a i * star (symProd ![eVec k, eVec k] i)) =
      ∑ x : Fin 6, ∑ y : Fin 6, a ![x, y] * star (symProd ![eVec k, eVec k] ![x, y]) by
    rw [← Equiv.sum_comp (e2Equiv (Fin 6)), Fintype.sum_prod_type]; rfl]
  have h2 : ∀ x y : Fin 6, symProd ![eVec k, eVec k] ![x, y] =
      if x = k ∧ y = k then (2 : ℂ) else 0 := fun x y => by
    unfold symProd
    rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one, eVec]
    by_cases hx : x = k <;> by_cases hy : y = k <;> simp [hx, hy]; norm_num
  simp_rw [h2]
  have hsum : ∑ x : Fin 6, ∑ y : Fin 6, a ![x, y] * star (if x = k ∧ y = k then (2 : ℂ) else 0) =
      2 * a ![k, k] := by
    have : ∀ x : Fin 6, ∑ y : Fin 6, a ![x, y] * star (if x = k ∧ y = k then (2 : ℂ) else 0) =
        if x = k then 2 * a ![k, k] else 0 := fun x => by
      by_cases hx : x = k
      · subst hx; simp only [true_and, ↓reduceIte]
        rw [Finset.sum_eq_single x]
        · simp [mul_comm]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hx]
    simp_rw [this]; simp
  rw [hsum]; norm_num [Nat.factorial]; ring

private def permT {n : ℕ} (π : Perm (Fin 6)) (F : Tensor n) : Tensor n :=
  fun i => F (π ∘ i)

private lemma permT_isSym {n : ℕ} (π : Perm (Fin 6)) {F : Tensor n} (hF : IsSym F) :
    IsSym (permT π F) := fun σ i => hF σ (π ∘ i)

private lemma tInner_permT {n : ℕ} (π : Perm (Fin 6)) (F G : Tensor n) :
    tInner (permT π F) (permT π G) = tInner F G := by
  unfold tInner permT
  congr 1
  exact Equiv.sum_comp (Equiv.piCongrRight fun _ => π) (fun i => F i * star (G i))

private lemma tNormSq_permT {n : ℕ} (π : Perm (Fin 6)) (F : Tensor n) :
    tNormSq (permT π F) = tNormSq F := by
  unfold tNormSq permT
  congr 1
  exact Equiv.sum_comp (Equiv.piCongrRight fun _ => π) (fun i => Complex.normSq (F i))

private lemma permT_mulVec_eVec {n : ℕ} (π : Perm (Fin 6)) (k : Fin 6) (F : Tensor n) :
    permT π (mulVec (eVec k) F) = mulVec (eVec (π.symm k)) (permT π F) := by
  funext i
  change ∑ r : Fin (n + 1), eVec k (π (i r)) * F ((π ∘ i) ∘ r.succAbove) =
    ∑ r : Fin (n + 1), eVec (π.symm k) (i r) * F (π ∘ (i ∘ r.succAbove))
  refine Finset.sum_congr rfl fun r _ => ?_
  have he : eVec k (π (i r)) = eVec (π.symm k) (i r) := by
    unfold eVec
    by_cases h : i r = π.symm k
    · rw [if_pos (by rw [h, π.apply_symm_apply]), if_pos h]
    · rw [if_neg (fun hp => h (by rw [← hp, π.symm_apply_apply])), if_neg h]
  rw [he]; rfl

private lemma permT_symMul22 (π : Perm (Fin 6)) (a b : Tensor 2) :
    permT π (symMul22 a b) = symMul22 (permT π a) (permT π b) := by
  have h2 : ∀ (F : Tensor 2) (x y : Fin 6), permT π F ![x, y] = F ![π x, π y] := fun F x y => by
    change F (π ∘ ![x, y]) = F ![π x, π y]
    congr 1; funext r; fin_cases r <;> rfl
  funext i
  change symMul22 a b (π ∘ i) = symMul22 (permT π a) (permT π b) i
  simp only [symMul22, Function.comp_apply, h2]

private lemma permT_eval_diag (π : Perm (Fin 6)) (k : Fin 6) (F : Tensor 2) :
    permT π F ![π.symm k, π.symm k] = F ![k, k] := by
  change F (π ∘ ![π.symm k, π.symm k]) = F ![k, k]
  congr 1; funext r; fin_cases r <;> simp

-- Zero-count grading helper for symmetric tensors on `Fin 6`
private def padZero {n : ℕ} (c : ℕ) (j : Fin (n - c) → Fin 5) (r : Fin n) : Fin 6 :=
  if h : r.val < c then 0 else (j ⟨r.val - c, by omega⟩).succ

private lemma exists_perm_map_finset_nat {n : ℕ} (S : Finset (Fin n)) :
    ∃ π : Perm (Fin n), ∀ r : Fin n, π r ∈ S ↔ r.val < S.card := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter fun r => r.val < S.card
  have hTcard : T.card = S.card := by
    have hbij : T.card = (Finset.range S.card).card := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < S.card := Finset.mem_range.mp hm
        have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
        exact ⟨⟨m, lt_of_lt_of_le hm' hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    rw [hbij, Finset.card_range]
  let e1 : { a : Fin n // a ∈ T } ≃ { a : Fin n // a ∈ S } :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hTcard])
  let e2 : { a : Fin n // a ∉ T } ≃ { a : Fin n // a ∉ S } :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, hTcard])
  let π : Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨π, fun r => ?_⟩
  by_cases hr : r ∈ T
  · have hπ : π r = (e1 ⟨r, hr⟩).val := by simp [π, Equiv.sumCompl_symm_apply_of_pos hr]
    rw [hπ]
    exact ⟨fun _ => (Finset.mem_filter.mp hr).2, fun _ => (e1 ⟨r, hr⟩).prop⟩
  · have hπ : π r = (e2 ⟨r, hr⟩).val := by simp [π, Equiv.sumCompl_symm_apply_of_neg hr]
    rw [hπ]
    refine ⟨fun h => absurd h (e2 ⟨r, hr⟩).prop, fun h => ?_⟩
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩) hr

private lemma sym_sum_by_zeros {n : ℕ} {H : Tensor n} (hH : IsSym H) (f : ℂ → ℝ) :
    ∑ i : Fin n → Fin 6, f (H i) =
      ∑ c ∈ Finset.range (n + 1),
        (Nat.choose n c : ℝ) * ∑ j : Fin (n - c) → Fin 5, f (H (padZero c j)) := by
  classical
  let zeros : (Fin n → Fin 6) → Finset (Fin n) := fun i => Finset.univ.filter fun r => i r = 0
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := zeros) (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun S : Finset (Fin n) => S.card)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hS_sum : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = c),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n → Fin 6 => zeros i = S), f (H i) =
      ∑ j : Fin (n - c) → Fin 5, f (H (padZero c j)) := by
    intro S hS
    have hSc : S.card = c := (Finset.mem_filter.mp hS).2
    obtain ⟨π, hπ⟩ := exists_perm_map_finset_nat S
    rw [hSc] at hπ
    refine Finset.sum_bij (fun i hi => fun m : Fin (n - c) =>
      let r : Fin n := ⟨c + m.val, by omega⟩
      have hne : i (π r) ≠ 0 := by
        intro h0
        have hmem : π r ∈ S := by
          rw [← (Finset.mem_filter.mp hi).2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        have := (hπ r).mp hmem; dsimp [r] at this; omega
      (i (π r)).pred hne)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      funext x
      have hx := π.apply_symm_apply x
      rw [← hx]
      set r := π.symm x
      by_cases hrc : r.val < c
      · have hm : π r ∈ S := (hπ r).mpr hrc
        have h1 : i₁ (π r) = 0 := by
          have hz : zeros i₁ = S := (Finset.mem_filter.mp hi₁).2
          have : π r ∈ zeros i₁ := hz.symm ▸ hm
          exact (Finset.mem_filter.mp this).2
        have h2 : i₂ (π r) = 0 := by
          have hz : zeros i₂ = S := (Finset.mem_filter.mp hi₂).2
          have : π r ∈ zeros i₂ := hz.symm ▸ hm
          exact (Finset.mem_filter.mp this).2
        rw [h1, h2]
      · let m : Fin (n - c) := ⟨r.val - c, by omega⟩
        have hrm : (⟨c + m.val, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [m]; omega)
        have hm := congrArg Fin.succ (congrFun heq m)
        simp only [Fin.succ_pred] at hm
        simpa [hrm] using hm
    · intro j _
      let i : Fin n → Fin 6 := padZero c j ∘ π.symm
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext x; simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and, i, Function.comp_apply]
        have hx : x ∈ S ↔ (π.symm x).val < c := by
          have := hπ (π.symm x); rwa [π.apply_symm_apply] at this
        rw [hx]
        unfold padZero
        by_cases h : (π.symm x).val < c
        · simp [h]
        · simp [h, Fin.succ_ne_zero]
      · funext m
        have hge : ¬ (c + m.val < c) := by omega
        have hm : (⟨c + m.val - c, by omega⟩ : Fin (n - c)) = m := Fin.ext (by dsimp; omega)
        have hi : i (π ⟨c + m.val, by omega⟩) = (j m).succ := by
          simp only [i, Function.comp_apply, π.symm_apply_apply, padZero, dif_neg hge, hm]
        simp [hi]
    · intro i hi
      congr 1
      have hcomp : i ∘ π = padZero c (fun m : Fin (n - c) =>
        let r : Fin n := ⟨c + m.val, by omega⟩
        have hne : i (π r) ≠ 0 := by
          intro h0
          have hmem : π r ∈ S := by
            rw [← (Finset.mem_filter.mp hi).2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          have := (hπ r).mp hmem; dsimp [r] at this; omega
        (i (π r)).pred hne) := by
        funext r
        simp only [Function.comp_apply, padZero]
        by_cases hrc : r.val < c
        · rw [dif_pos hrc]
          have hm : π r ∈ zeros i := by rw [(Finset.mem_filter.mp hi).2]; exact (hπ r).mpr hrc
          exact (Finset.mem_filter.mp hm).2
        · rw [dif_neg hrc]
          have hrm : (⟨c + (r.val - c), by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
          simp [hrm, Fin.succ_pred]
      rw [← hH π i, hcomp]
  rw [Finset.sum_congr rfl hS_sum, Finset.sum_const]
  have hcard : (Finset.univ.filter fun S : Finset (Fin n) => S.card = c).card = Nat.choose n c := by
    rw [show (Finset.univ.filter fun S : Finset (Fin n) => S.card = c) =
        Finset.powersetCard c (Finset.univ : Finset (Fin n)) by
      ext S; simp [Finset.mem_powersetCard]]
    simp [Finset.card_powersetCard]
  rw [hcard, nsmul_eq_mul]

private lemma normSq_add_re (z w : ℂ) :
    Complex.normSq (z + w) = Complex.normSq z + Complex.normSq w + 2 * (z * star w).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma fin2_grade_normSq {a : Tensor 2} (ha : IsSym a) :
    tNormSq a = (1 / 2 : ℝ) * Complex.normSq (a ![0, 0]) +
      (∑ j : Fin 5, Complex.normSq (a ![0, j.succ])) +
      (1 / 2 : ℝ) * ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (a ![j.succ, l.succ]) := by
  unfold tNormSq
  rw [show (∑ i : Fin 2 → Fin 6, Complex.normSq (a i)) =
      ∑ x : Fin 6, ∑ y : Fin 6, Complex.normSq (a ![x, y]) by
    rw [← Equiv.sum_comp (e2Equiv (Fin 6)), Fintype.sum_prod_type]; rfl]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ, sym2_swap ha _ 0, Finset.sum_add_distrib]
  norm_num [Nat.factorial]; ring

private lemma fin2_grade_inner {a b : Tensor 2} (ha : IsSym a) (hb : IsSym b) :
    tInner a b = (1 / 2 : ℂ) * (a ![0, 0] * star (b ![0, 0])) +
      (∑ j : Fin 5, a ![0, j.succ] * star (b ![0, j.succ])) +
      (1 / 2 : ℂ) * ∑ j : Fin 5, ∑ l : Fin 5, a ![j.succ, l.succ] * star (b ![j.succ, l.succ]) := by
  unfold tInner
  rw [show (∑ i : Fin 2 → Fin 6, a i * star (b i)) =
      ∑ x : Fin 6, ∑ y : Fin 6, a ![x, y] * star (b ![x, y]) by
    rw [← Equiv.sum_comp (e2Equiv (Fin 6)), Fintype.sum_prod_type]; rfl]
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ, sym2_swap ha _ 0, sym2_swap hb _ 0, Finset.sum_add_distrib]
  norm_num [Nat.factorial]; ring

-- Clean Fin 5 algebraic helper lemmas for Lemma 3.1
private lemma fin5_sum_P0 (A0 B0 : Fin 5 → Fin 5 → ℂ)
    (hAsym : ∀ j l, A0 j l = A0 l j) (hBsym : ∀ j l, B0 j l = B0 l j) :
    let S_A := ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (A0 j l)
    let S_B := ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (B0 j l)
    let ω := (1 / 2 : ℂ) * ∑ j : Fin 5, ∑ l : Fin 5, A0 j l * star (B0 j l)
    let M_AB := fun j l : Fin 5 => ∑ r : Fin 5, star (A0 j r) * B0 r l
    ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, ∑ p : Fin 5,
      Complex.normSq (A0 j l * B0 m p + A0 j m * B0 l p + A0 j p * B0 l m +
                      A0 l m * B0 j p + A0 l p * B0 j m + A0 m p * B0 j l) =
      6 * S_A * S_B + 24 * Complex.normSq ω +
      24 * ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (M_AB j l) := by
  intro S_A S_B ω M_AB
  let p6 : Fin 6 → (Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ) := fun k j l m p =>
    match k with
    | 0 => A0 j l * B0 m p | 1 => A0 j m * B0 l p | 2 => A0 j p * B0 l m
    | 3 => A0 l m * B0 j p | 4 => A0 l p * B0 j m | 5 => A0 m p * B0 j l
  let Q : Fin 6 → Fin 6 → ℝ := fun k1 k2 =>
    ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, ∑ p : Fin 5,
      (p6 k1 j l m p * star (p6 k2 j l m p)).re
  let M2 : ℝ := ∑ r : Fin 5, ∑ s : Fin 5, Complex.normSq (M_AB r s)
  have hexp : ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, ∑ p : Fin 5,
      Complex.normSq (A0 j l * B0 m p + A0 j m * B0 l p + A0 j p * B0 l m +
                      A0 l m * B0 j p + A0 l p * B0 j m + A0 m p * B0 j l) =
      ∑ k1 : Fin 6, ∑ k2 : Fin 6, Q k1 k2 := by
    have ht : ∀ j l m p,
        Complex.normSq (A0 j l * B0 m p + A0 j m * B0 l p + A0 j p * B0 l m +
                        A0 l m * B0 j p + A0 l p * B0 j m + A0 m p * B0 j l) =
        ∑ k1 : Fin 6, ∑ k2 : Fin 6, (p6 k1 j l m p * star (p6 k2 j l m p)).re := fun j l m p => by
      have hs : A0 j l * B0 m p + A0 j m * B0 l p + A0 j p * B0 l m +
                A0 l m * B0 j p + A0 l p * B0 j m + A0 m p * B0 j l =
                ∑ k : Fin 6, p6 k j l m p := by simp [Fin.sum_univ_six, p6]
      rw [hs, show Complex.normSq (∑ k : Fin 6, p6 k j l m p) =
          ((∑ k : Fin 6, p6 k j l m p) * star (∑ k : Fin 6, p6 k j l m p)).re by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]]
      simp only [star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_comm
    simp_rw [ht]; simp only [Q]
    trans ∑ j, ∑ l, ∑ m, ∑ k1, ∑ k2, ∑ p, (p6 k1 j l m p * star (p6 k2 j l m p)).re
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
    trans ∑ j, ∑ l, ∑ k1, ∑ k2, ∑ m, ∑ p, (p6 k1 j l m p * star (p6 k2 j l m p)).re
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
    trans ∑ j, ∑ k1, ∑ k2, ∑ l, ∑ m, ∑ p, (p6 k1 j l m p * star (p6 k2 j l m p)).re
    · refine Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
  have hD : ∑ x, ∑ y, ∑ z, ∑ w, (A0 x y * B0 z w * star (A0 x y * B0 z w)).re = S_A * S_B := by
    have hd : ∀ x y z w, (A0 x y * B0 z w * star (A0 x y * B0 z w)).re =
        Complex.normSq (A0 x y) * Complex.normSq (B0 z w) := fun x y z w => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_mul]
    simp_rw [hd, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [S_A, S_B]
  have hO : ∑ x, ∑ y, ∑ z, ∑ w, (A0 x y * B0 z w * star (A0 z w * B0 x y)).re =
      4 * Complex.normSq ω := by
    rw [re_sum4]
    have hs : ∑ x, ∑ y, ∑ z, ∑ w, A0 x y * B0 z w * star (A0 z w * B0 x y) =
        (2 * ω) * star (2 * ω) := by
      have h1 : 2 * ω = ∑ x, ∑ y, A0 x y * star (B0 x y) := by simp [ω]
      have h2 : star (2 * ω) = ∑ z, ∑ w, star (A0 z w) * B0 z w := by
        rw [h1]; simp [star_sum, star_mul', mul_comm]
      calc ∑ x, ∑ y, ∑ z, ∑ w, A0 x y * B0 z w * star (A0 z w * B0 x y)
          = ∑ x, ∑ y, ∑ z, ∑ w, (A0 x y * star (B0 x y)) * (B0 z w * star (A0 z w)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by
                rw [star_mul']; ring
        _ = (∑ x, ∑ y, A0 x y * star (B0 x y)) * (∑ z, ∑ w, B0 z w * star (A0 z w)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
        _ = (2 * ω) * star (2 * ω) := by
            rw [← h1, ← show star (2 * ω) = ∑ z, ∑ w, B0 z w * star (A0 z w) by
              rw [h2]; exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => mul_comm _ _]
    rw [hs, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_mul,
      Complex.normSq_ofNat]; ring
  have hA : ∑ j, ∑ l, ∑ m, ∑ p, (A0 j l * B0 m p * star (A0 j m * B0 l p)).re = M2 := by
    rw [re_sum4]
    have hs : ∑ r : Fin 5, ∑ s : Fin 5, M_AB r s * star (M_AB r s) =
        ∑ j, ∑ l, ∑ m, ∑ p, A0 j l * B0 m p * star (A0 j m * B0 l p) := by
      simp only [M_AB, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul', star_star]
      have hswap : ∀ (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℂ),
          ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d := fun f =>
        Finset.sum_congr rfl fun a _ =>
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans <|
            Finset.sum_comm.trans <|
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun s _ => by ring
    rw [← hs]; simp only [M2, Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hsum4 : ∀ (f g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
      (e : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5)),
      (∀ t, f (e t).1 (e t).2.1 (e t).2.2.1 (e t).2.2.2 = g t.1 t.2.1 t.2.2.1 t.2.2.2) →
      ∑ j, ∑ l, ∑ m, ∑ p, f j l m p = ∑ j, ∑ l, ∑ m, ∑ p, g j l m p := by
    intro f g e h
    have hL : ∑ j, ∑ l, ∑ m, ∑ p, f j l m p =
        ∑ t : Fin 5 × Fin 5 × Fin 5 × Fin 5, f t.1 t.2.1 t.2.2.1 t.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    have hR : ∑ j, ∑ l, ∑ m, ∑ p, g j l m p =
        ∑ t : Fin 5 × Fin 5 × Fin 5 × Fin 5, g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
      simp only [Fintype.sum_prod_type]
    rw [hL, hR, ← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun t _ => h t
  have mkP : ∀ (σ : Perm (Fin 4)), (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
    fun σ => (e4Equiv (Fin 5)).trans ((Equiv.piCongrLeft (fun _ : Fin 4 => Fin 5) σ).trans (e4Equiv (Fin 5)).symm)
  have mk4 : (Fin 5 → Fin 5 → Fin 5 → Fin 5) → (Fin 5 → Fin 5 → Fin 5 → Fin 5) := fun f => f
  have hQ_sym : ∀ k1 k2, Q k1 k2 = Q k2 k1 := fun k1 k2 =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => by
        rw [← Complex.conj_re (p6 k1 j l m p * star (p6 k2 j l m p)), ← Complex.star_def,
          star_mul', star_star, mul_comm]
  have hQ_le : ∀ a b : Fin 6, a ≤ b →
      Q a b = if a = b then S_A * S_B
              else if a.val + b.val = 5 then 4 * Complex.normSq ω
              else M2 := by
    let e_0123 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) := Equiv.refl _
    let e_0132 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (j,l,p,m), invFun := fun ⟨j,l,p,m⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_0213 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (j,m,l,p), invFun := fun ⟨j,m,l,p⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_0312 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (j,m,p,l), invFun := fun ⟨j,m,p,l⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_1023 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (l,j,m,p), invFun := fun ⟨l,j,m,p⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_1032 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (l,j,p,m), invFun := fun ⟨l,j,p,m⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_1203 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (l,m,j,p), invFun := fun ⟨l,m,j,p⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_1302 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (l,p,j,m), invFun := fun ⟨l,p,j,m⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_2013 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (m,j,l,p), invFun := fun ⟨m,j,l,p⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_2301 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (m,p,j,l), invFun := fun ⟨m,p,j,l⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_3012 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (p,j,l,m), invFun := fun ⟨p,j,l,m⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_3021 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (p,j,m,l), invFun := fun ⟨p,j,m,l⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_2130 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (m,l,p,j), invFun := fun ⟨m,l,p,j⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_3120 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (p,l,m,j), invFun := fun ⟨p,l,m,j⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_0231 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (j,m,p,l), invFun := fun ⟨j,m,p,l⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_2031 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (m,j,p,l), invFun := fun ⟨m,j,p,l⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    let e_1230 : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
      { toFun := fun ⟨j,l,m,p⟩ => (l,m,p,j), invFun := fun ⟨l,m,p,j⟩ => (j,l,m,p),
        left_inv := fun ⟨_,_,_,_⟩ => rfl, right_inv := fun ⟨_,_,_,_⟩ => rfl }
    have hre_comm : ∀ x y : ℂ, (x * star y).re = (y * star x).re := fun x y => by
      rw [← Complex.conj_re (x * star y), ← Complex.star_def, star_mul', star_star, mul_comm]
    intro a b hab
    fin_cases a <;> fin_cases b <;> try (exact absurd hab (by decide))
    all_goals simp only [Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
      show (5 : Fin 6).val = 5 by rfl]
    all_goals try norm_num
    all_goals simp only [Q, p6]
    · exact hD
    · exact hA
    · rw [← hA]; exact (hsum4 _ _ e_0132 (fun ⟨j,l,m,p⟩ => by dsimp only [e_0132, Equiv.coe_fn_mk]; rw [hBsym p m])).symm
    · rw [← hA]; exact (hsum4 _ _ e_1023 (fun ⟨j,l,m,p⟩ => by dsimp only [e_1023, Equiv.coe_fn_mk]; rw [hAsym l j])).symm
    · rw [← hA]; exact (hsum4 _ _ e_1032 (fun ⟨j,l,m,p⟩ => by dsimp only [e_1032, Equiv.coe_fn_mk]; rw [hAsym l j, hBsym p m])).symm
    · exact hO
    · rw [← hD]; exact (hsum4 _ _ e_0213 (fun ⟨_,_,_,_⟩ => rfl)).symm
    · rw [← hA]; exact (hsum4 _ _ e_0231 (fun ⟨j,l,m,p⟩ => by dsimp only [e_0231, Equiv.coe_fn_mk]; rw [hBsym p l, hBsym m l])).symm
    · rw [← hA]; exact (hsum4 _ _ e_2013 (fun ⟨j,l,m,p⟩ => by dsimp only [e_2013, Equiv.coe_fn_mk]; rw [hAsym m j, hAsym m l])).symm
    · rw [← hO]; exact (hsum4 _ _ e_0213 (fun ⟨_,_,_,_⟩ => rfl)).symm
    · rw [← hA]; exact (hsum4 _ _ e_2031 (fun ⟨j,l,m,p⟩ => by dsimp only [e_2031, Equiv.coe_fn_mk]; rw [hAsym m j, hBsym p l])).symm
    · rw [← hD]; exact hsum4 _ _ e_0312 (fun ⟨_,_,_,_⟩ => rfl)
    · rw [← hO]; exact hsum4 _ _ e_0312 (fun ⟨_,_,_,_⟩ => rfl)
    · rw [← hA]; exact (hsum4 _ _ e_3012 (fun ⟨j,l,m,p⟩ => by dsimp only [e_3012, Equiv.coe_fn_mk]; rw [hAsym p j, hAsym p l])).symm
    · rw [← hA]; exact (hsum4 _ _ e_3021 (fun ⟨j,l,m,p⟩ => by dsimp only [e_3021, Equiv.coe_fn_mk]; rw [hAsym p j, hBsym m l, hAsym p m])).symm
    · rw [← hD]; exact (hsum4 _ _ e_1203 (fun ⟨_,_,_,_⟩ => rfl)).symm
    · rw [← hA]; exact (hsum4 _ _ e_1230 (fun ⟨j,l,m,p⟩ => by dsimp only [e_1230, Equiv.coe_fn_mk]; rw [hBsym p j, hBsym m j])).symm
    · rw [← hA]; exact (hsum4 _ _ e_2130 (fun ⟨j,l,m,p⟩ => by dsimp only [e_2130, Equiv.coe_fn_mk]; rw [hAsym m l, hBsym p j, hBsym l j])).symm
    · rw [← hD]; exact (hsum4 _ _ e_1302 (fun ⟨_,_,_,_⟩ => rfl)).symm
    · rw [← hA]; exact (hsum4 _ _ e_3120 (fun ⟨j,l,m,p⟩ => by dsimp only [e_3120, Equiv.coe_fn_mk]; rw [hAsym p l, hBsym m j, hAsym p m, hBsym l j])).symm
    · rw [← hD]; exact (hsum4 _ _ e_2301 (fun ⟨_,_,_,_⟩ => rfl)).symm
  have hQ_val : ∀ k1 k2 : Fin 6,
      Q k1 k2 = if k1 = k2 then S_A * S_B
                else if k1.val + k2.val = 5 then 4 * Complex.normSq ω
                else M2 := fun k1 k2 => by
    by_cases hle : k1 ≤ k2
    · exact hQ_le k1 k2 hle
    · rw [hQ_sym, hQ_le k2 k1 (le_of_not_ge hle)]
      simp only [eq_comm, Nat.add_comm]
  rw [hexp]; simp_rw [hQ_val, Fin.sum_univ_six]
  simp only [Fin.reduceEq, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 6).val = 3 by rfl, show (4 : Fin 6).val = 4 by rfl,
    show (5 : Fin 6).val = 5 by rfl, M2]
  norm_num; ring

private lemma fin5_sum_MN (α β : ℂ) (ε γ : Fin 5 → ℂ) (A0 B0 : Fin 5 → Fin 5 → ℂ)
    (hAsym : ∀ j l, A0 j l = A0 l j) (hBsym : ∀ j l, B0 j l = B0 l j) :
    let S_e := ∑ j : Fin 5, Complex.normSq (ε j)
    let S_g := ∑ j : Fin 5, Complex.normSq (γ j)
    let S_A := ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (A0 j l)
    let S_B := ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (B0 j l)
    let ξ := α * star β
    let η := ∑ j : Fin 5, ε j * star (γ j)
    let ω := (1 / 2 : ℂ) * ∑ j : Fin 5, ∑ l : Fin 5, A0 j l * star (B0 j l)
    let φ := fun j : Fin 5 => ∑ l : Fin 5, B0 j l * star (ε l)
    let ψ := fun j : Fin 5 => ∑ l : Fin 5, A0 j l * star (γ l)
    ∑ j : Fin 5, ∑ l : Fin 5,
      Complex.normSq ((α * B0 j l + β * A0 j l) + (ε j * γ l + ε l * γ j)) =
      (Complex.normSq α * S_B + Complex.normSq β * S_A + 4 * (ξ * star ω).re) +
      2 * (S_e * S_g + Complex.normSq η) +
      4 * (α * ∑ j : Fin 5, φ j * star (γ j) + β * ∑ j : Fin 5, ψ j * star (ε j)).re := by
  intro S_e S_g S_A S_B ξ η ω φ ψ
  have hSeSg : ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (ε j) * Complex.normSq (γ l) = S_e * S_g := by
    simp_rw [← Finset.mul_sum]; exact (Finset.sum_mul ..).symm
  have hre_xi_om : (∑ j : Fin 5, ∑ l : Fin 5, (ξ * (star (A0 j l) * B0 j l)).re) =
      2 * (ξ * star ω).re := by
    rw [re_sum2]
    have hsum : ∑ j : Fin 5, ∑ l : Fin 5, ξ * (star (A0 j l) * B0 j l) = 2 * (ξ * star ω) := by
      simp_rw [← Finset.mul_sum]
      simp only [ω, star_mul', star_sum, Complex.star_def, Complex.conj_conj,
        star_div₀, star_one, Complex.conj_ofNat]; ring
    rw [hsum]; simp [Complex.mul_re]
  have hMN : ∀ j l : Fin 5,
      Complex.normSq ((α * B0 j l + β * A0 j l) + (ε j * γ l + ε l * γ j)) =
      Complex.normSq (α * B0 j l + β * A0 j l) +
      Complex.normSq (ε j * γ l + ε l * γ j) +
      2 * ((α * B0 j l + β * A0 j l) * star (ε j * γ l + ε l * γ j)).re := fun j l =>
    normSq_add_re _ _
  simp_rw [hMN, Finset.sum_add_distrib, ← Finset.mul_sum]
  have p1 : ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (α * B0 j l + β * A0 j l) =
      Complex.normSq α * S_B + Complex.normSq β * S_A + 4 * (ξ * star ω).re := by
    have ht : ∀ j l, Complex.normSq (α * B0 j l + β * A0 j l) =
        Complex.normSq α * Complex.normSq (B0 j l) + Complex.normSq β * Complex.normSq (A0 j l) +
        2 * (ξ * (star (A0 j l) * B0 j l)).re := fun j l => by
      rw [normSq_add_re, Complex.normSq_mul, Complex.normSq_mul]
      congr 2; congr 1; simp only [ξ, star_mul']; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hre_xi_om]; ring
  have p2 : ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (ε j * γ l + ε l * γ j) =
      2 * (S_e * S_g + Complex.normSq η) := by
    have ht : ∀ j l, Complex.normSq (ε j * γ l + ε l * γ j) =
        Complex.normSq (ε j) * Complex.normSq (γ l) + Complex.normSq (ε l) * Complex.normSq (γ j) +
        2 * ((ε j * star (γ j)) * star (ε l * star (γ l))).re := fun j l => by
      rw [normSq_add_re, Complex.normSq_mul, Complex.normSq_mul]
      congr 2; congr 1; simp only [star_mul', star_star]; ring
    simp_rw [ht, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (ε j) * Complex.normSq (γ l) = S_e * S_g := hSeSg
    have hgs : ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (ε l) * Complex.normSq (γ j) = S_e * S_g :=
      Finset.sum_comm.trans hSeSg
    have heta : ∑ j : Fin 5, ∑ l : Fin 5, ((ε j * star (γ j)) * star (ε l * star (γ l))).re =
        Complex.normSq η := by
      rw [re_sum2]
      have hs : ∑ j, ∑ l, (ε j * star (γ j)) * star (ε l * star (γ l)) = η * star η := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; simp [η, star_sum]
      rw [hs, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [h1, hgs]; simp_rw [← Finset.mul_sum]; rw [heta]; ring
  have p3 : ∑ j : Fin 5, ∑ l : Fin 5, ((α * B0 j l + β * A0 j l) * star (ε j * γ l + ε l * γ j)).re =
      2 * (α * ∑ j : Fin 5, φ j * star (γ j) + β * ∑ j : Fin 5, ψ j * star (ε j)).re := by
    rw [re_sum2]
    have hsplit : ∑ j : Fin 5, ∑ l : Fin 5, (α * B0 j l + β * A0 j l) * star (ε j * γ l + ε l * γ j) =
        2 * (α * ∑ j : Fin 5, φ j * star (γ j) + β * ∑ j : Fin 5, ψ j * star (ε j)) := by
      simp_rw [star_add, add_mul, mul_add, Finset.sum_add_distrib]
      have t1 : ∑ j : Fin 5, ∑ l : Fin 5, α * B0 j l * star (ε l * γ j) =
          α * ∑ j : Fin 5, φ j * star (γ j) := by
        simp only [φ, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
          rw [star_mul']; ring
      have t2 : ∑ j : Fin 5, ∑ l : Fin 5, α * B0 j l * star (ε j * γ l) =
          α * ∑ j : Fin 5, φ j * star (γ j) :=
        Finset.sum_comm.trans (by
          rw [← t1]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
            rw [hBsym j l])
      have t3 : ∑ j : Fin 5, ∑ l : Fin 5, β * A0 j l * star (ε j * γ l) =
          β * ∑ j : Fin 5, ψ j * star (ε j) := by
        simp only [ψ, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
          rw [star_mul']; ring
      have t4 : ∑ j : Fin 5, ∑ l : Fin 5, β * A0 j l * star (ε l * γ j) =
          β * ∑ j : Fin 5, ψ j * star (ε j) :=
        Finset.sum_comm.trans (by
          rw [← t3]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
            rw [hAsym j l])
      rw [t1, t2, t3, t4]; ring
    rw [hsplit]; simp [Complex.mul_re]
  rw [p1, p2, p3]; ring

private lemma fin5_sum_K (ε γ : Fin 5 → ℂ) (A0 B0 : Fin 5 → Fin 5 → ℂ)
    (hAsym : ∀ j l, A0 j l = A0 l j) (hBsym : ∀ j l, B0 j l = B0 l j) :
    let S_e := ∑ j : Fin 5, Complex.normSq (ε j)
    let S_g := ∑ j : Fin 5, Complex.normSq (γ j)
    let S_A := ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (A0 j l)
    let S_B := ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (B0 j l)
    let η := ∑ j : Fin 5, ε j * star (γ j)
    let ω := (1 / 2 : ℂ) * ∑ j : Fin 5, ∑ l : Fin 5, A0 j l * star (B0 j l)
    let φ := fun j : Fin 5 => ∑ l : Fin 5, B0 j l * star (ε l)
    let ψ := fun j : Fin 5 => ∑ l : Fin 5, A0 j l * star (γ l)
    let M_AB := fun j l : Fin 5 => ∑ r : Fin 5, star (A0 j r) * B0 r l
    let χ := ∑ j : Fin 5, ∑ l : Fin 5, ε j * star (γ l) * M_AB j l
    ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      Complex.normSq (ε j * B0 l m + ε l * B0 j m + ε m * B0 j l +
                      γ j * A0 l m + γ l * A0 j m + γ m * A0 j l) =
      3 * S_e * S_B + 3 * S_g * S_A + 12 * (η * star ω).re +
      6 * (∑ j : Fin 5, Complex.normSq (φ j)) + 6 * (∑ j : Fin 5, Complex.normSq (ψ j)) +
      12 * χ.re := by
  intro S_e S_g S_A S_B η ω φ ψ M_AB χ
  have hSB : ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      Complex.normSq (ε j) * Complex.normSq (B0 l m) = S_e * S_B := by
    simp_rw [← Finset.mul_sum]; exact (Finset.sum_mul ..).symm
  have hSA : ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      Complex.normSq (γ j) * Complex.normSq (A0 l m) = S_g * S_A := by
    simp_rw [← Finset.mul_sum]; exact (Finset.sum_mul ..).symm
  have hre_eta_om : (∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      ((ε j * star (γ j)) * (B0 l m * star (A0 l m))).re) = 2 * (η * star ω).re := by
    rw [re_sum3]
    have hs : ∑ j, ∑ l, ∑ m, (ε j * star (γ j)) * (B0 l m * star (A0 l m)) = 2 * (η * star ω) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp only [η, ω, star_mul', star_sum, Complex.star_def, Complex.conj_conj,
        star_div₀, star_one, Complex.conj_ofNat]
      have hcomm : ∑ l : Fin 5, ∑ m : Fin 5, B0 l m * (starRingEnd ℂ) (A0 l m) =
          ∑ l : Fin 5, ∑ m : Fin 5, (starRingEnd ℂ) (A0 l m) * B0 l m :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
      rw [hcomm]; ring
    rw [hs]; simp [Complex.mul_re]
  let u : Fin 5 → Fin 5 → Fin 5 → ℂ := fun j l m => ε j * B0 l m + γ j * A0 l m
  have hKeq : ∀ j l m,
      ε j * B0 l m + ε l * B0 j m + ε m * B0 j l +
      γ j * A0 l m + γ l * A0 j m + γ m * A0 j l =
      u j l m + u l j m + u m j l := fun j l m => by simp [u]; ring
  have hnorm3 : ∀ x y z : ℂ,
      Complex.normSq (x + y + z) = Complex.normSq x + Complex.normSq y + Complex.normSq z +
        2 * (x * star y).re + 2 * (x * star z).re + 2 * (y * star z).re := fun x y z => by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hKeq, hnorm3, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hU1 : ∑ j, ∑ l, ∑ m, Complex.normSq (u j l m) =
      S_e * S_B + S_g * S_A + 4 * (η * star ω).re := by
    have ht : ∀ j l m, Complex.normSq (u j l m) =
        Complex.normSq (ε j) * Complex.normSq (B0 l m) +
        Complex.normSq (γ j) * Complex.normSq (A0 l m) +
        2 * ((ε j * star (γ j)) * (B0 l m * star (A0 l m))).re := fun j l m => by
      simp only [u, normSq_add_re, Complex.normSq_mul, star_mul']; congr 2; congr 1; ring
    simp_rw [ht, Finset.sum_add_distrib]
    rw [hSB, hSA]; simp_rw [← Finset.mul_sum]; rw [hre_eta_om]; ring
  have hU2 : ∑ j, ∑ l, ∑ m, Complex.normSq (u l j m) = ∑ j, ∑ l, ∑ m, Complex.normSq (u j l m) :=
    Finset.sum_comm
  have hU3 : ∑ j, ∑ l, ∑ m, Complex.normSq (u m j l) = ∑ j, ∑ l, ∑ m, Complex.normSq (u j l m) := by
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hC12 : ∑ j, ∑ l, ∑ m, (u j l m * star (u l j m)).re =
      (∑ j, Complex.normSq (φ j)) + (∑ j, Complex.normSq (ψ j)) + 2 * χ.re := by
    rw [re_sum3]
    have hcs : ∑ j, ∑ l, ∑ m, u j l m * star (u l j m) =
        (∑ m, φ m * star (φ m)) + (∑ m, ψ m * star (ψ m)) + χ + star χ := by
      simp only [u, star_add, add_mul, mul_add, Finset.sum_add_distrib]
      have t1 : ∑ j, ∑ l, ∑ m, ε j * B0 l m * star (ε l * B0 j m) = ∑ m, φ m * star (φ m) := by
        trans ∑ m, ∑ j, ∑ l, (B0 m l * star (ε l)) * star (B0 m j * star (ε j))
        · conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l _ => by
              simp only [star_mul', Complex.star_def, Complex.conj_conj, hBsym l m, hBsym j m]; ring
        · exact Finset.sum_congr rfl fun m _ => by
            simp only [φ, star_sum, Finset.sum_mul, Finset.mul_sum]
      have t2 : ∑ j, ∑ l, ∑ m, γ j * A0 l m * star (γ l * A0 j m) = ∑ m, ψ m * star (ψ m) := by
        trans ∑ m, ∑ j, ∑ l, (A0 m l * star (γ l)) * star (A0 m j * star (γ j))
        · conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l _ => by
              simp only [star_mul', Complex.star_def, Complex.conj_conj, hAsym l m, hAsym j m]; ring
        · exact Finset.sum_congr rfl fun m _ => by
            simp only [ψ, star_sum, Finset.sum_mul, Finset.mul_sum]
      have t3 : ∑ j, ∑ l, ∑ m, ε j * B0 l m * star (γ l * A0 j m) = χ := by
        simp only [χ, M_AB, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun m _ => by simp only [star_mul', hAsym j m, hBsym l m]; ring
      have t4 : ∑ j, ∑ l, ∑ m, γ j * A0 l m * star (ε l * B0 j m) = star χ := by
        have : ∑ j, ∑ l, ∑ m, γ j * A0 l m * star (ε l * B0 j m) =
            star (∑ j, ∑ l, ∑ m, ε j * B0 l m * star (γ l * A0 j m)) := by
          rw [Finset.sum_comm]; simp only [star_sum, star_mul', Complex.star_def, Complex.conj_conj]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun m _ => by ring
        rw [this, t3]
      rw [t1, t2, t3, t4]; ring
    rw [hcs]
    simp only [Complex.add_re, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.conj_re]; ring
  have hC13 : ∑ j, ∑ l, ∑ m, (u j l m * star (u m j l)).re =
      ∑ j, ∑ l, ∑ m, (u j l m * star (u l j m)).re :=
    Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by
        simp only [u, hAsym l m, hBsym l m])
  have hC23 : ∑ j, ∑ l, ∑ m, (u l j m * star (u m j l)).re =
      ∑ j, ∑ l, ∑ m, (u j l m * star (u l j m)).re := by
    rw [Finset.sum_comm]
    trans ∑ j, ∑ l, ∑ m, (u j l m * star (u m j l)).re
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun m _ => by
          simp only [u, hAsym l j, hBsym l j]
    · exact hC13
  rw [hU2, hU3, hU1, hC13, hC23, hC12]; ring

private lemma D1_S4 {a b : Tensor 2} (ha : IsSym a) (hb : IsSym b) :
    let α := a ![0, 0] / 2
    let β := b ![0, 0] / 2
    let ε := fun j : Fin 5 => a ![0, j.succ]
    let γ := fun j : Fin 5 => b ![0, j.succ]
    let S_e := ∑ j : Fin 5, Complex.normSq (ε j)
    let S_g := ∑ j : Fin 5, Complex.normSq (γ j)
    let ξ := α * star β
    let η := ∑ j : Fin 5, ε j * star (γ j)
    ∑ j : Fin 1 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 4 j)) =
      576 * (Complex.normSq α * S_g + Complex.normSq β * S_e + 2 * (ξ * star η).re) := by
  intro α β ε γ S_e S_g ξ η
  have ha00 : a ![0, 0] = 2 * α := by dsimp only [α]; ring
  have hb00 : b ![0, 0] = 2 * β := by dsimp only [β]; ring
  have hre_xi_eta : (∑ j : Fin 5, (ξ * (star (ε j) * γ j)).re) = (ξ * star η).re := by
    rw [← Complex.re_sum, ← Finset.mul_sum]
    congr 2; simp only [η, star_sum, star_mul', star_star]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 5)).symm]
  have ht : ∀ j : Fin 5,
      mulVec (eVec 0) (symMul22 a b) (padZero 4 (fun _ => j)) = 24 * (α * γ j + β * ε j) := fun j => by
    have hp : ∀ r : Fin 5, padZero 4 (fun _ => j) r = if r = 4 then j.succ else 0 := fun r => by
      fin_cases r <;> simp [padZero]
    have hsa : ∀ (r : Fin 5) (c : Fin 4), padZero 4 (fun _ => j) (r.succAbove c) =
        if r = 4 then 0 else if c = 3 then j.succ else 0 := fun r c => by
      fin_cases r <;> fin_cases c <;> simp [hp, Fin.succAbove]
    unfold mulVec symMul22
    rw [Fin.sum_univ_five]
    simp only [eVec, Function.comp_apply, hp, hsa, Fin.reduceEq, ↓reduceIte,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
      show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      one_mul, zero_mul, add_zero, zero_add, ha00, hb00, ε, γ, Fin.succ_ne_zero,
      sym2_swap ha j.succ 0, sym2_swap hb j.succ 0]
    ring
  have hval : ∀ j : Fin 5, Complex.normSq (24 * (α * γ j + β * ε j)) =
      576 * (Complex.normSq α * Complex.normSq (γ j) + Complex.normSq β * Complex.normSq (ε j) +
        2 * (ξ * (star (ε j) * γ j)).re) := fun j => by
    rw [Complex.normSq_mul, Complex.normSq_ofNat, normSq_add_re, Complex.normSq_mul, Complex.normSq_mul]
    have hm : (α * γ j * star (β * ε j)).re = (ξ * (star (ε j) * γ j)).re := by
      rw [show α * γ j * star (β * ε j) = ξ * (star (ε j) * γ j) by
        simp only [ξ, star_mul']; ring]
    rw [hm]; ring
  change ∑ j : Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 4 (fun _ => j))) = _
  simp_rw [ht, hval, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hre_xi_eta]

private lemma D1_S3 {a b : Tensor 2} (ha : IsSym a) (hb : IsSym b) :
    let α := a ![0, 0] / 2
    let β := b ![0, 0] / 2
    let ε := fun j : Fin 5 => a ![0, j.succ]
    let γ := fun j : Fin 5 => b ![0, j.succ]
    let A0 := fun j l : Fin 5 => a ![j.succ, l.succ]
    let B0 := fun j l : Fin 5 => b ![j.succ, l.succ]
    ∑ j : Fin 2 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 3 j)) =
      36 * ∑ j : Fin 5, ∑ l : Fin 5,
        Complex.normSq ((α * B0 j l + β * A0 j l) + (ε j * γ l + ε l * γ j)) := by
  intro α β ε γ A0 B0
  have ha00 : a ![0, 0] = 2 * α := by dsimp only [α]; ring
  have hb00 : b ![0, 0] = 2 * β := by dsimp only [β]; ring
  rw [← Equiv.sum_comp (e2Equiv (Fin 5)), Fintype.sum_prod_type]
  have ht : ∀ j l : Fin 5,
      mulVec (eVec 0) (symMul22 a b) (padZero 3 (e2Equiv (Fin 5) (j, l))) =
      6 * ((α * B0 j l + β * A0 j l) + (ε j * γ l + ε l * γ j)) := fun j l => by
    have hp : ∀ r : Fin 5, padZero 3 (e2Equiv (Fin 5) (j, l)) r =
        match r with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => j.succ | 4 => l.succ := fun r => by
      fin_cases r <;> rfl
    have hsa : ∀ (r : Fin 5) (c : Fin 4), padZero 3 (e2Equiv (Fin 5) (j, l)) (r.succAbove c) =
        match r, c with
        | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => j.succ | 0, 3 => l.succ
        | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => j.succ | 1, 3 => l.succ
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => j.succ | 2, 3 => l.succ
        | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => l.succ
        | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0 | 4, 3 => j.succ := fun r c => by
      fin_cases r <;> fin_cases c <;> simp [hp, Fin.succAbove]
    unfold mulVec symMul22
    rw [Fin.sum_univ_five]
    simp only [eVec, Function.comp_apply, hp, hsa, Fin.succ_ne_zero, ↓reduceIte,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
      show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      one_mul, zero_mul, add_zero, zero_add, ha00, hb00, ε, γ, A0, B0,
      sym2_swap ha j.succ 0, sym2_swap ha l.succ 0,
      sym2_swap hb j.succ 0, sym2_swap hb l.succ 0]
    ring
  simp_rw [ht, Complex.normSq_mul, Complex.normSq_ofNat, ← Finset.mul_sum]; norm_num

private lemma D1_S2 {a b : Tensor 2} (ha : IsSym a) (hb : IsSym b) :
    let ε := fun j : Fin 5 => a ![0, j.succ]
    let γ := fun j : Fin 5 => b ![0, j.succ]
    let A0 := fun j l : Fin 5 => a ![j.succ, l.succ]
    let B0 := fun j l : Fin 5 => b ![j.succ, l.succ]
    ∑ j : Fin 3 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 2 j)) =
      4 * ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
        Complex.normSq (ε j * B0 l m + ε l * B0 j m + ε m * B0 j l +
                        γ j * A0 l m + γ l * A0 j m + γ m * A0 j l) := by
  intro ε γ A0 B0
  rw [← Equiv.sum_comp (e3Equiv (Fin 5)), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have ht : ∀ j l m : Fin 5,
      mulVec (eVec 0) (symMul22 a b) (padZero 2 (e3Equiv (Fin 5) (j, l, m))) =
      2 * (ε j * B0 l m + ε l * B0 j m + ε m * B0 j l +
           γ j * A0 l m + γ l * A0 j m + γ m * A0 j l) := fun j l m => by
    have hp : ∀ r : Fin 5, padZero 2 (e3Equiv (Fin 5) (j, l, m)) r =
        match r with | 0 => 0 | 1 => 0 | 2 => j.succ | 3 => l.succ | 4 => m.succ := fun r => by
      fin_cases r <;> rfl
    have hsa : ∀ (r : Fin 5) (c : Fin 4), padZero 2 (e3Equiv (Fin 5) (j, l, m)) (r.succAbove c) =
        match r, c with
        | 0, 0 => 0 | 0, 1 => j.succ | 0, 2 => l.succ | 0, 3 => m.succ
        | 1, 0 => 0 | 1, 1 => j.succ | 1, 2 => l.succ | 1, 3 => m.succ
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => l.succ | 2, 3 => m.succ
        | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => j.succ | 3, 3 => m.succ
        | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => j.succ | 4, 3 => l.succ := fun r c => by
      fin_cases r <;> fin_cases c <;> simp [hp, Fin.succAbove]
    unfold mulVec symMul22
    rw [Fin.sum_univ_five]
    simp only [eVec, Function.comp_apply, hp, hsa, Fin.succ_ne_zero, ↓reduceIte,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
      show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      one_mul, zero_mul, add_zero, zero_add, ε, γ, A0, B0,
      sym2_swap ha j.succ 0, sym2_swap ha l.succ 0, sym2_swap ha m.succ 0,
      sym2_swap hb j.succ 0, sym2_swap hb l.succ 0, sym2_swap hb m.succ 0]
    ring
  simp_rw [ht, Complex.normSq_mul, Complex.normSq_ofNat, ← Finset.mul_sum]; norm_num

private lemma D1_S1 (a b : Tensor 2) :
    let A0 := fun j l : Fin 5 => a ![j.succ, l.succ]
    let B0 := fun j l : Fin 5 => b ![j.succ, l.succ]
    ∑ j : Fin 4 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 1 j)) =
      ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, ∑ p : Fin 5,
        Complex.normSq (A0 j l * B0 m p + A0 j m * B0 l p + A0 j p * B0 l m +
                        A0 l m * B0 j p + A0 l p * B0 j m + A0 m p * B0 j l) := by
  intro A0 B0
  rw [← Equiv.sum_comp (e4Equiv (Fin 5)), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
  congr 1; unfold mulVec symMul22
  have hp : ∀ r : Fin 5, padZero 1 (e4Equiv (Fin 5) (j, l, m, p)) r =
      match r with | 0 => 0 | 1 => j.succ | 2 => l.succ | 3 => m.succ | 4 => p.succ := fun r => by
    fin_cases r <;> rfl
  have hsa : ∀ (r : Fin 5) (c : Fin 4), padZero 1 (e4Equiv (Fin 5) (j, l, m, p)) (r.succAbove c) =
      match r, c with
      | 0, 0 => j.succ | 0, 1 => l.succ | 0, 2 => m.succ | 0, 3 => p.succ
      | 1, 0 => 0 | 1, 1 => l.succ | 1, 2 => m.succ | 1, 3 => p.succ
      | 2, 0 => 0 | 2, 1 => j.succ | 2, 2 => m.succ | 2, 3 => p.succ
      | 3, 0 => 0 | 3, 1 => j.succ | 3, 2 => l.succ | 3, 3 => p.succ
      | 4, 0 => 0 | 4, 1 => j.succ | 4, 2 => l.succ | 4, 3 => m.succ := fun r c => by
    fin_cases r <;> fin_cases c <;> simp [hp, Fin.succAbove]
  rw [Fin.sum_univ_five]
  simp only [eVec, Function.comp_apply, hp, hsa, Fin.succ_ne_zero, ↓reduceIte,
    show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
    show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
    show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
    show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
    show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
    show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
    show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
    show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
    show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
    show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
    one_mul, zero_mul, add_zero, zero_add, A0, B0]

/-- Lemma 3.1 of Prabha & Pattekar (`arXiv:2612.27459`): exact 7-term sum-of-squares proof
of `D1_{e₀}(a, b) ≥ 0` for all symmetric 2-tensors `a, b`. -/
private lemma D1_zero_nonneg {a b : Tensor 2} (ha : IsSym a) (hb : IsSym b) :
    0 ≤ tNormSq (mulVec (eVec 0) (symMul22 a b)) - tNormSq a * tNormSq b -
      Complex.normSq (tInner a b) - tNormSq (a ![0, 0] • b + b ![0, 0] • a) := by
  let α : ℂ := a ![0, 0] / 2
  let β : ℂ := b ![0, 0] / 2
  let ε : Fin 5 → ℂ := fun j => a ![0, j.succ]
  let γ : Fin 5 → ℂ := fun j => b ![0, j.succ]
  let A0 : Fin 5 → Fin 5 → ℂ := fun j l => a ![j.succ, l.succ]
  let B0 : Fin 5 → Fin 5 → ℂ := fun j l => b ![j.succ, l.succ]
  have ha00 : a ![0, 0] = 2 * α := by dsimp only [α]; ring
  have hb00 : b ![0, 0] = 2 * β := by dsimp only [β]; ring
  have hAsym : ∀ j l, A0 j l = A0 l j := fun j l => sym2_swap ha j.succ l.succ
  have hBsym : ∀ j l, B0 j l = B0 l j := fun j l => sym2_swap hb j.succ l.succ
  have hH_sym : IsSym (mulVec (eVec 0) (symMul22 a b)) :=
    mulVec_isSym (eVec 0) (symMul22_isSym ha hb)
  let S_e : ℝ := ∑ j : Fin 5, Complex.normSq (ε j)
  let S_g : ℝ := ∑ j : Fin 5, Complex.normSq (γ j)
  let S_A : ℝ := ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (A0 j l)
  let S_B : ℝ := ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (B0 j l)
  let ξ : ℂ := α * star β
  let η : ℂ := ∑ j : Fin 5, ε j * star (γ j)
  let ω : ℂ := (1 / 2 : ℂ) * ∑ j : Fin 5, ∑ l : Fin 5, A0 j l * star (B0 j l)
  let φ : Fin 5 → ℂ := fun j => ∑ l : Fin 5, B0 j l * star (ε l)
  let ψ : Fin 5 → ℂ := fun j => ∑ l : Fin 5, A0 j l * star (γ l)
  let M_AB : Fin 5 → Fin 5 → ℂ := fun j l => ∑ r : Fin 5, star (A0 j r) * B0 r l
  let χ : ℂ := ∑ j : Fin 5, ∑ l : Fin 5, ε j * star (γ l) * M_AB j l
  have hna : tNormSq a = 2 * Complex.normSq α + S_e + (1 / 2 : ℝ) * S_A := by
    rw [fin2_grade_normSq ha, ha00, Complex.normSq_mul, Complex.normSq_ofNat]; ring
  have hnb : tNormSq b = 2 * Complex.normSq β + S_g + (1 / 2 : ℝ) * S_B := by
    rw [fin2_grade_normSq hb, hb00, Complex.normSq_mul, Complex.normSq_ofNat]; ring
  have hab : tInner a b = 2 * ξ + η + ω := by
    rw [fin2_grade_inner ha hb, ha00, hb00, star_mul']
    simp only [ξ, η, ω, ε, γ, A0, B0, Complex.star_def, Complex.conj_ofNat]; ring
  have hre_xi_eta : (∑ j : Fin 5, (ξ * (star (ε j) * γ j)).re) = (ξ * star η).re := by
    rw [← Complex.re_sum, ← Finset.mul_sum]
    congr 2; simp only [η, star_sum, star_mul', star_star]
  have hre_xi_om : (∑ j : Fin 5, ∑ l : Fin 5, (ξ * (star (A0 j l) * B0 j l)).re) =
      2 * (ξ * star ω).re := by
    rw [re_sum2]
    have hsum : ∑ j : Fin 5, ∑ l : Fin 5, ξ * (star (A0 j l) * B0 j l) = 2 * (ξ * star ω) := by
      simp_rw [← Finset.mul_sum]
      simp only [ω, star_mul', star_sum, Complex.star_def, Complex.conj_conj,
        star_div₀, star_one, Complex.conj_ofNat]; ring
    rw [hsum]; simp [Complex.mul_re]
  have hre_eta_om : (∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      ((ε j * star (γ j)) * (B0 l m * star (A0 l m))).re) = 2 * (η * star ω).re := by
    rw [re_sum3]
    have hs : ∑ j, ∑ l, ∑ m, (ε j * star (γ j)) * (B0 l m * star (A0 l m)) = 2 * (η * star ω) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp only [η, ω, star_mul', star_sum, Complex.star_def, Complex.conj_conj,
        star_div₀, star_one, Complex.conj_ofNat]
      have hcomm : ∑ l : Fin 5, ∑ m : Fin 5, B0 l m * (starRingEnd ℂ) (A0 l m) =
          ∑ l : Fin 5, ∑ m : Fin 5, (starRingEnd ℂ) (A0 l m) * B0 l m :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => mul_comm _ _
      rw [hcomm]; ring
    rw [hs]; simp [Complex.mul_re]
  have hSeSg : ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (ε j) * Complex.normSq (γ l) = S_e * S_g := by
    simp_rw [← Finset.mul_sum]; exact (Finset.sum_mul ..).symm
  have hSB : ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      Complex.normSq (ε j) * Complex.normSq (B0 l m) = S_e * S_B := by
    simp_rw [← Finset.mul_sum]; exact (Finset.sum_mul ..).symm
  have hSA : ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      Complex.normSq (γ j) * Complex.normSq (A0 l m) = S_g * S_A := by
    simp_rw [← Finset.mul_sum]; exact (Finset.sum_mul ..).symm
  have hu_sym : IsSym (a ![0, 0] • b + b ![0, 0] • a) := fun σ i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha σ i, hb σ i]
  have hnu : tNormSq (a ![0, 0] • b + b ![0, 0] • a) =
      32 * Complex.normSq ξ +
      4 * (Complex.normSq α * S_g + Complex.normSq β * S_e + 2 * (ξ * star η).re) +
      4 * ((1 / 2 : ℝ) * (Complex.normSq α * S_B + Complex.normSq β * S_A) + 2 * (ξ * star ω).re) := by
    rw [fin2_grade_normSq hu_sym]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha00, hb00]
    have h0 : Complex.normSq (2 * α * (2 * β) + 2 * β * (2 * α)) = 64 * Complex.normSq ξ := by
      rw [show 2 * α * (2 * β) + 2 * β * (2 * α) = (8 : ℂ) * (α * β) by ring,
        Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofNat]
      simp only [ξ, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]; norm_num
    have h1 : ∑ j : Fin 5, Complex.normSq (2 * α * γ j + 2 * β * ε j) =
        4 * (Complex.normSq α * S_g + Complex.normSq β * S_e + 2 * (ξ * star η).re) := by
      have ht : ∀ j : Fin 5, Complex.normSq (2 * α * γ j + 2 * β * ε j) =
          4 * Complex.normSq α * Complex.normSq (γ j) + 4 * Complex.normSq β * Complex.normSq (ε j) +
          8 * (ξ * (star (ε j) * γ j)).re := fun j => by
        rw [normSq_add_re, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
          Complex.normSq_mul, Complex.normSq_ofNat]
        have hm : (2 * α * γ j * star (2 * β * ε j)).re = 4 * (ξ * (star (ε j) * γ j)).re := by
          rw [show 2 * α * γ j * star (2 * β * ε j) = 4 * (ξ * (star (ε j) * γ j)) by
            simp only [ξ, star_mul', Complex.star_def, Complex.conj_ofNat]; ring]
          simp [Complex.mul_re]
        rw [hm]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hre_xi_eta]; ring
    have h2 : ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (2 * α * B0 j l + 2 * β * A0 j l) =
        8 * ((1 / 2 : ℝ) * (Complex.normSq α * S_B + Complex.normSq β * S_A) + 2 * (ξ * star ω).re) := by
      have ht : ∀ j l : Fin 5, Complex.normSq (2 * α * B0 j l + 2 * β * A0 j l) =
          4 * Complex.normSq α * Complex.normSq (B0 j l) + 4 * Complex.normSq β * Complex.normSq (A0 j l) +
          8 * (ξ * (star (A0 j l) * B0 j l)).re := fun j l => by
        rw [normSq_add_re, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
          Complex.normSq_mul, Complex.normSq_ofNat]
        have hm : (2 * α * B0 j l * star (2 * β * A0 j l)).re =
            4 * (ξ * (star (A0 j l) * B0 j l)).re := by
          rw [show 2 * α * B0 j l * star (2 * β * A0 j l) = 4 * (ξ * (star (A0 j l) * B0 j l)) by
            simp only [ξ, star_mul', Complex.star_def, Complex.conj_ofNat]; ring]
          simp [Complex.mul_re]
        rw [hm]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hre_xi_om]; ring
    rw [h0, h1, h2]; ring
  have hgrade5 : tNormSq (mulVec (eVec 0) (symMul22 a b)) =
      (1 / 120 : ℝ) * ∑ j : Fin 0 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 5 j)) +
      (1 / 24 : ℝ) * ∑ j : Fin 1 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 4 j)) +
      (1 / 12 : ℝ) * ∑ j : Fin 2 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 3 j)) +
      (1 / 12 : ℝ) * ∑ j : Fin 3 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 2 j)) +
      (1 / 24 : ℝ) * ∑ j : Fin 4 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 1 j)) := by
    unfold tNormSq
    rw [sym_sum_by_zeros hH_sym Complex.normSq, show Finset.range 6 = {0, 1, 2, 3, 4, 5} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0 : ∀ j : Fin 5 → Fin 5, mulVec (eVec 0) (symMul22 a b) (padZero 0 j) = 0 := fun j => by
      unfold mulVec; exact Finset.sum_eq_zero fun r _ => by simp [padZero, eVec, Fin.succ_ne_zero]
    simp only [h0, Complex.normSq_zero, Finset.sum_const_zero, mul_zero, zero_add]
    simp only [Nat.factorial, Nat.choose, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hS5 : ∑ j : Fin 0 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 5 j)) =
      14400 * Complex.normSq ξ := by
    rw [show (Finset.univ : Finset (Fin 0 → Fin 5)) = {Fin.elim0} by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext r; exact Fin.elim0 r,
      Finset.sum_singleton]
    have hv : mulVec (eVec 0) (symMul22 a b) (padZero 5 Fin.elim0) = 120 * (α * β) := by
      unfold mulVec symMul22
      rw [Fin.sum_univ_five]
      simp only [padZero, eVec, Function.comp_apply]
      have h0 : ∀ x : Fin 5, x.val < 5 := fun x => x.isLt
      simp only [h0, ↓reduceDIte, ↓reduceIte, one_mul, ha00, hb00]
      ring
    rw [hv, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofNat]
    simp only [ξ, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]; norm_num
  have hS4 : ∑ j : Fin 1 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 4 j)) =
      576 * (Complex.normSq α * S_g + Complex.normSq β * S_e + 2 * (ξ * star η).re) :=
    D1_S4 ha hb
  have hsum_MN : ∑ j : Fin 5, ∑ l : Fin 5,
      Complex.normSq ((α * B0 j l + β * A0 j l) + (ε j * γ l + ε l * γ j)) =
      (Complex.normSq α * S_B + Complex.normSq β * S_A + 4 * (ξ * star ω).re) +
      2 * (S_e * S_g + Complex.normSq η) +
      4 * (α * ∑ j : Fin 5, φ j * star (γ j) + β * ∑ j : Fin 5, ψ j * star (ε j)).re :=
    fin5_sum_MN α β ε γ A0 B0 hAsym hBsym
  have hS3 : ∑ j : Fin 2 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 3 j)) =
      36 * ∑ j : Fin 5, ∑ l : Fin 5,
        Complex.normSq ((α * B0 j l + β * A0 j l) + (ε j * γ l + ε l * γ j)) :=
    D1_S3 ha hb
  have hsum_K : ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      Complex.normSq (ε j * B0 l m + ε l * B0 j m + ε m * B0 j l +
                      γ j * A0 l m + γ l * A0 j m + γ m * A0 j l) =
      3 * S_e * S_B + 3 * S_g * S_A + 12 * (η * star ω).re +
      6 * (∑ j : Fin 5, Complex.normSq (φ j)) + 6 * (∑ j : Fin 5, Complex.normSq (ψ j)) +
      12 * χ.re :=
    fin5_sum_K ε γ A0 B0 hAsym hBsym
  have hS2 : ∑ j : Fin 3 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 2 j)) =
      4 * ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
        Complex.normSq (ε j * B0 l m + ε l * B0 j m + ε m * B0 j l +
                        γ j * A0 l m + γ l * A0 j m + γ m * A0 j l) :=
    D1_S2 ha hb
  have hsum_P0 : ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, ∑ p : Fin 5,
      Complex.normSq (A0 j l * B0 m p + A0 j m * B0 l p + A0 j p * B0 l m +
                      A0 l m * B0 j p + A0 l p * B0 j m + A0 m p * B0 j l) =
      6 * S_A * S_B + 24 * Complex.normSq ω +
      24 * ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (M_AB j l) :=
    fin5_sum_P0 A0 B0 hAsym hBsym
  have hS1 : ∑ j : Fin 4 → Fin 5, Complex.normSq (mulVec (eVec 0) (symMul22 a b) (padZero 1 j)) =
      ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, ∑ p : Fin 5,
        Complex.normSq (A0 j l * B0 m p + A0 j m * B0 l p + A0 j p * B0 l m +
                        A0 l m * B0 j p + A0 l p * B0 j m + A0 m p * B0 j l) :=
    D1_S1 a b
  have hD1_eq : tNormSq (mulVec (eVec 0) (symMul22 a b)) - tNormSq a * tNormSq b -
      Complex.normSq (tInner a b) - tNormSq (a ![0, 0] • b + b ![0, 0] • a) =
      2 * (∑ j : Fin 5, Complex.normSq (φ j + 3 * star α * γ j)) +
      2 * (∑ j : Fin 5, Complex.normSq (ψ j + 3 * star β * ε j)) +
      5 * Complex.normSq (η + (18 / 5 : ℂ) * ξ) +
      (76 / 5 : ℝ) * Complex.normSq ξ +
      S_e * S_g +
      (1 / 2 : ℝ) * (∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
        Complex.normSq (ε j * B0 l m + γ j * A0 l m)) +
      ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (2 * star (ε j) * γ l + M_AB j l) := by
    have hT1 : ∑ j : Fin 5, Complex.normSq (φ j + 3 * star α * γ j) =
        (∑ j : Fin 5, Complex.normSq (φ j)) + 9 * Complex.normSq α * S_g +
        6 * (α * ∑ j : Fin 5, φ j * star (γ j)).re := by
      have ht : ∀ j, Complex.normSq (φ j + 3 * star α * γ j) =
          Complex.normSq (φ j) + 9 * Complex.normSq α * Complex.normSq (γ j) +
          6 * (α * (φ j * star (γ j))).re := fun j => by
        rw [normSq_add_re, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofNat,
          Complex.star_def, Complex.normSq_conj]
        have hm : (φ j * star (3 * star α * γ j)).re = 3 * (α * (φ j * star (γ j))).re := by
          rw [show φ j * star (3 * star α * γ j) = 3 * (α * (φ j * star (γ j))) by
            simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofNat]; ring]
          simp [Complex.mul_re]
        rw [show (φ j * (starRingEnd ℂ) (3 * (starRingEnd ℂ) α * γ j)).re =
            (φ j * star (3 * star α * γ j)).re from rfl, hm]
        simp only [Complex.star_def]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Complex.re_sum, ← Finset.mul_sum]
    have hT2 : ∑ j : Fin 5, Complex.normSq (ψ j + 3 * star β * ε j) =
        (∑ j : Fin 5, Complex.normSq (ψ j)) + 9 * Complex.normSq β * S_e +
        6 * (β * ∑ j : Fin 5, ψ j * star (ε j)).re := by
      have ht : ∀ j, Complex.normSq (ψ j + 3 * star β * ε j) =
          Complex.normSq (ψ j) + 9 * Complex.normSq β * Complex.normSq (ε j) +
          6 * (β * (ψ j * star (ε j))).re := fun j => by
        rw [normSq_add_re, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofNat,
          Complex.star_def, Complex.normSq_conj]
        have hm : (ψ j * star (3 * star β * ε j)).re = 3 * (β * (ψ j * star (ε j))).re := by
          rw [show ψ j * star (3 * star β * ε j) = 3 * (β * (ψ j * star (ε j))) by
            simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofNat]; ring]
          simp [Complex.mul_re]
        rw [show (ψ j * (starRingEnd ℂ) (3 * (starRingEnd ℂ) β * ε j)).re =
            (ψ j * star (3 * star β * ε j)).re from rfl, hm]
        simp only [Complex.star_def]; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← Complex.re_sum, ← Finset.mul_sum]
    have hT3 : Complex.normSq (η + (18 / 5 : ℂ) * ξ) =
        Complex.normSq η + (324 / 25 : ℝ) * Complex.normSq ξ + (36 / 5 : ℝ) * (ξ * star η).re := by
      rw [normSq_add_re, Complex.normSq_mul, show Complex.normSq (18 / 5 : ℂ) = 324 / 25 by
        norm_num [Complex.normSq_apply]]
      have hm : (η * star ((18 / 5 : ℂ) * ξ)).re = (18 / 5 : ℝ) * (ξ * star η).re := by
        rw [← Complex.conj_re (η * star ((18 / 5 : ℂ) * ξ)), ← Complex.star_def,
          show star (η * star ((18 / 5 : ℂ) * ξ)) = (18 / 5 : ℂ) * (ξ * star η) by
            simp only [star_mul', Complex.star_def, Complex.conj_conj, star_div₀, Complex.conj_ofNat]; ring]
        simp [Complex.mul_re]
      rw [hm]; ring
    have hT6 : ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, Complex.normSq (ε j * B0 l m + γ j * A0 l m) =
        S_e * S_B + S_g * S_A + 4 * (η * star ω).re := by
      have ht : ∀ j l m, Complex.normSq (ε j * B0 l m + γ j * A0 l m) =
          Complex.normSq (ε j) * Complex.normSq (B0 l m) +
          Complex.normSq (γ j) * Complex.normSq (A0 l m) +
          2 * ((ε j * star (γ j)) * (B0 l m * star (A0 l m))).re := fun j l m => by
        simp only [normSq_add_re, Complex.normSq_mul, star_mul']; congr 2; congr 1; ring
      simp_rw [ht, Finset.sum_add_distrib]
      rw [hSB, hSA]; simp_rw [← Finset.mul_sum]; rw [hre_eta_om]; ring
    have hT7 : ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (2 * star (ε j) * γ l + M_AB j l) =
        4 * S_e * S_g + (∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (M_AB j l)) + 4 * χ.re := by
      have ht : ∀ j l, Complex.normSq (2 * star (ε j) * γ l + M_AB j l) =
          4 * Complex.normSq (ε j) * Complex.normSq (γ l) + Complex.normSq (M_AB j l) +
          4 * (ε j * star (γ l) * M_AB j l).re := fun j l => by
        rw [normSq_add_re, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofNat,
          Complex.star_def, Complex.normSq_conj]
        have hm : (2 * star (ε j) * γ l * star (M_AB j l)).re =
            2 * (ε j * star (γ l) * M_AB j l).re := by
          rw [← Complex.conj_re (2 * star (ε j) * γ l * star (M_AB j l)), ← Complex.star_def,
            show star (2 * star (ε j) * γ l * star (M_AB j l)) = 2 * (ε j * star (γ l) * M_AB j l) by
              simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofNat]; ring]
          simp [Complex.mul_re]
        rw [show (2 * (starRingEnd ℂ) (ε j) * γ l * (starRingEnd ℂ) (M_AB j l)).re =
            (2 * star (ε j) * γ l * star (M_AB j l)).re from rfl, hm]
        simp only [Complex.star_def]; ring
      simp_rw [ht, Finset.sum_add_distrib]
      have h4 : ∑ j : Fin 5, ∑ l : Fin 5, 4 * Complex.normSq (ε j) * Complex.normSq (γ l) =
          4 * S_e * S_g := by
        calc ∑ j : Fin 5, ∑ l : Fin 5, 4 * Complex.normSq (ε j) * Complex.normSq (γ l)
            = 4 * ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (ε j) * Complex.normSq (γ l) := by
              simp_rw [Finset.mul_sum, mul_assoc]
          _ = 4 * (S_e * S_g) := by rw [hSeSg]
          _ = 4 * S_e * S_g := by ring
      rw [h4]; simp_rw [← Finset.mul_sum]; rw [re_sum2]
    have hnorm_hab : Complex.normSq (2 * ξ + η + ω) =
        4 * Complex.normSq ξ + Complex.normSq η + Complex.normSq ω +
        4 * (ξ * star η).re + 4 * (ξ * star ω).re + 2 * (η * star ω).re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
      ring
    have hxi_ab : Complex.normSq α * Complex.normSq β = Complex.normSq ξ := by
      simp [ξ, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
    rw [hgrade5, hS5, hS4, hS3, hsum_MN, hS2, hsum_K, hS1, hsum_P0, hna, hnb, hab, hnorm_hab, hnu,
      hT1, hT2, hT3, hT6, hT7]
    simp only [Complex.add_re]
    ring_nf
    rw [show Complex.normSq α * Complex.normSq β = Complex.normSq ξ from hxi_ab]
    ring
  rw [hD1_eq]
  have hSe : 0 ≤ S_e := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hSg : 0 ≤ S_g := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hn1 : 0 ≤ ∑ j : Fin 5, Complex.normSq (φ j + 3 * star α * γ j) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hn2 : 0 ≤ ∑ j : Fin 5, Complex.normSq (ψ j + 3 * star β * ε j) :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hn3 : 0 ≤ Complex.normSq (η + (18 / 5 : ℂ) * ξ) := Complex.normSq_nonneg _
  have hn4 : 0 ≤ Complex.normSq ξ := Complex.normSq_nonneg _
  have hn6 : 0 ≤ ∑ j : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      Complex.normSq (ε j * B0 l m + γ j * A0 l m) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _
  have hn7 : 0 ≤ ∑ j : Fin 5, ∑ l : Fin 5, Complex.normSq (2 * star (ε j) * γ l + M_AB j l) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  nlinarith

private lemma D1_nonneg (k : Fin 6) {a b : Tensor 2} (ha : IsSym a) (hb : IsSym b) :
    0 ≤ tNormSq (mulVec (eVec k) (symMul22 a b)) - tNormSq a * tNormSq b -
      Complex.normSq (tInner a b) - tNormSq (a ![k, k] • b + b ![k, k] • a) := by
  let π : Perm (Fin 6) := Equiv.swap 0 k
  have h := D1_zero_nonneg (permT_isSym π ha) (permT_isSym π hb)
  have hsmul : ∀ (c : ℂ) (F : Tensor 2), permT π (c • F) = c • permT π F := fun _ _ => rfl
  have hadd : ∀ (F G : Tensor 2), permT π (F + G) = permT π F + permT π G := fun _ _ => rfl
  rw [← permT_symMul22, show (0 : Fin 6) = π.symm k by simp [π], ← permT_mulVec_eVec,
    tNormSq_permT, tNormSq_permT, tNormSq_permT, tInner_permT,
    permT_eval_diag, permT_eval_diag, ← hsmul, ← hsmul, ← hadd, tNormSq_permT] at h
  exact h

/-! ## Section 3: Proposition 4.1 cut identity and vanishing-derivative lemma -/

private lemma cut_ineq_m3 (t : ℝ) {a b : Tensor 2} (ha : IsSym a) (hb : IsSym b) :
    let P := symMul22 a b
    let p1 := symProd ![eVec 0, eVec 0] + (t : ℂ) • symProd ![eVec 1, eVec 1]
    let Q := mulVec (eVec 0) (mulVec (eVec 0) P) + (t : ℂ) • mulVec (eVec 1) (mulVec (eVec 1) P)
    let G : Matrix (Fin 3) (Fin 3) ℂ := fun i j => tInner (![p1, a, b] i) (![p1, a, b] j)
    2 * tNormSq (deriv 0 P) + 2 * t ^ 2 * tNormSq (deriv 1 P) +
      tNormSq (deriv 0 (deriv 0 P) + (t : ℂ) • deriv 1 (deriv 1 P)) ≤
      tNormSq Q - G.permanent.re := by
  intro P p1 Q G
  have hP : IsSym P := symMul22_isSym ha hb
  have hcut := tNormSq_cut2 t hP
  have hG00 : G 0 0 = ((2 + 2 * t ^ 2 : ℝ) : ℂ) := by
    change tInner p1 p1 = _
    rw [tInner_self]; congr 1
    rw [tNormSq_add, tNormSq_smul, Complex.normSq_ofReal, tInner_smul_right]
    have h00 : tNormSq (symProd ![eVec 0, eVec 0]) = 2 := by
      rw [← tInner_self_re, tInner_symProd2_eVec_sq (symProd_isSym _) 0]
      unfold symProd
      rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
        Finset.sum_pair (by decide)]
      simp [Fin.prod_univ_two, eVec]; norm_num
    have h11 : tNormSq (symProd ![eVec 1, eVec 1]) = 2 := by
      rw [← tInner_self_re, tInner_symProd2_eVec_sq (symProd_isSym _) 1]
      unfold symProd
      rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
        Finset.sum_pair (by decide)]
      simp [Fin.prod_univ_two, eVec]; norm_num
    have h01 : tInner (symProd ![eVec 0, eVec 0]) (symProd ![eVec 1, eVec 1]) = 0 := by
      rw [tInner_symProd2_eVec_sq (symProd_isSym _) 1]
      unfold symProd
      rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
        Finset.sum_pair (by decide)]
      simp [Fin.prod_univ_two, eVec]
    rw [h00, h11, h01]; simp; ring
  have hGa : tInner a p1 = a ![0, 0] + (t : ℂ) * a ![1, 1] := by
    change tInner a (symProd ![eVec 0, eVec 0] + (t : ℂ) • symProd ![eVec 1, eVec 1]) = _
    rw [tInner_add_right, tInner_smul_right, tInner_symProd2_eVec_sq ha 0,
      tInner_symProd2_eVec_sq ha 1, Complex.star_def, Complex.conj_ofReal]
  have hGb : tInner b p1 = b ![0, 0] + (t : ℂ) * b ![1, 1] := by
    change tInner b (symProd ![eVec 0, eVec 0] + (t : ℂ) • symProd ![eVec 1, eVec 1]) = _
    rw [tInner_add_right, tInner_smul_right, tInner_symProd2_eVec_sq hb 0,
      tInner_symProd2_eVec_sq hb 1, Complex.star_def, Complex.conj_ofReal]
  let F0 : Tensor 2 := a ![0, 0] • b + b ![0, 0] • a
  let F1 : Tensor 2 := a ![1, 1] • b + b ![1, 1] • a
  have hperG : G.permanent.re =
      (2 + 2 * t ^ 2) * (tNormSq a * tNormSq b + Complex.normSq (tInner a b)) +
      tNormSq (F0 + (t : ℂ) • F1) := by
    have hp : G.permanent =
        G 0 0 * (G 1 1 * G 2 2 + G 1 2 * G 2 1) +
        (G 1 0 * star (G 1 0) * G 2 2 + G 2 0 * star (G 2 0) * G 1 1 +
         G 1 0 * star (G 2 0) * G 2 1 + star (G 1 0 * star (G 2 0) * G 2 1)) := by
      unfold Matrix.permanent
      have hG01 : G 0 1 = star (G 1 0) := tInner_conj (a) (p1)
      have hG02 : G 0 2 = star (G 2 0) := tInner_conj (b) (p1)
      have hG12 : G 1 2 = star (G 2 1) := tInner_conj (b) (a)
      let p3 : List (Perm (Fin 3)) :=
        [1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
         Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2]
      have hnd : p3.Nodup := by decide
      have hm : ∀ σ : Perm (Fin 3), σ ∈ p3 := by decide
      rw [show ∑ σ : Perm (Fin 3), ∏ i : Fin 3, G (σ i) i =
          (p3.map fun σ => ∏ i : Fin 3, G (σ i) i).sum by
        rw [← List.sum_toFinset _ hnd]; congr 1; ext σ; simp [hm σ]]
      simp only [p3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Fin.prod_univ_three, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      simp only [Fin.reduceEq, ↓reduceIte, hG01, hG02, hG12, star_mul', star_star]
      ring
    have hR : tNormSq (F0 + (t : ℂ) • F1) =
        (G 1 0 * star (G 1 0) * G 2 2 + G 2 0 * star (G 2 0) * G 1 1 +
         G 1 0 * star (G 2 0) * G 2 1 + star (G 1 0 * star (G 2 0) * G 2 1)).re := by
      have heq : F0 + (t : ℂ) • F1 = G 1 0 • b + G 2 0 • a := by
        change F0 + (t : ℂ) • F1 = tInner a p1 • b + tInner b p1 • a
        rw [hGa, hGb]; funext i; simp only [F0, F1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq, tNormSq_add, tNormSq_smul, tNormSq_smul, tInner_smul_left, tInner_smul_right]
      have h1 : G 1 1 = (tNormSq a : ℂ) := tInner_self a
      have h2 : G 2 2 = (tNormSq b : ℂ) := tInner_self b
      have h12 : G 2 1 = tInner b a := rfl
      rw [h1, h2, h12]
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.normSq_apply, mul_zero, sub_zero]
      ring
    have h11 : G 1 1 = (tNormSq a : ℂ) := tInner_self a
    have h22 : G 2 2 = (tNormSq b : ℂ) := tInner_self b
    have h12 : G 1 2 * G 2 1 = (Complex.normSq (tInner a b) : ℂ) := by
      change tInner a b * tInner b a = _
      rw [tInner_conj a b, Complex.star_def, Complex.mul_conj]
    rw [hp, Complex.add_re, hG00, h11, h22, h12]
    change _ = _
    rw [← show (G 1 0 * star (G 1 0) * G 2 2 + G 2 0 * star (G 2 0) * G 1 1 +
        G 1 0 * star (G 2 0) * G 2 1 + star (G 1 0 * star (G 2 0) * G 2 1)).re =
        tNormSq (F0 + (t : ℂ) • F1) from hR.symm]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, sq,
      h11, h22]
  have hd0 := D1_nonneg 0 ha hb
  have hd1 := D1_nonneg 1 ha hb
  have hpar := tNormSq_parallelogram t F0 F1
  have hP0 := tNormSq_mulVec_eVec 0 hP
  have hP1 := tNormSq_mulVec_eVec 1 hP
  have hRm : 0 ≤ tNormSq (F0 - (t : ℂ) • F1) := tNormSq_nonneg _
  rw [hcut, hperG]
  nlinarith [sq_nonneg t]

-- Elementary vanishing-derivative lemma (no Polynomial/UFD needed!)
private lemma exists_nonvanishing_vec_aux (S : List (Fin 6 → ℂ)) (hS : ∀ w ∈ S, w ≠ 0) :
    ∃ x : Fin 6 → ℂ, ∀ w ∈ S, (∑ c : Fin 6, w c * x c) ≠ 0 := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons u rest ih =>
    obtain ⟨x, hx⟩ := ih (fun w hw => hS w (List.mem_cons_of_mem _ hw))
    have hu : u ≠ 0 := hS u List.mem_cons_self
    have hex_c : ∃ c : Fin 6, u c ≠ 0 := by
      by_contra h; push_neg at h; exact hu (funext h)
    obtain ⟨c, hc⟩ := hex_c
    let y : Fin 6 → ℂ := eVec c
    have hyu : ∑ j : Fin 6, u j * y j ≠ 0 := by
      simp [y, eVec, hc]
    let bad : Finset ℂ := (u :: rest).toFinset.image fun w =>
      -(∑ j : Fin 6, w j * x j) / (∑ j : Fin 6, w j * y j)
    obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset bad
    refine ⟨x + lam • y, fun w hw hzero => ?_⟩
    have heval : (∑ j : Fin 6, w j * x j) + lam * (∑ j : Fin 6, w j * y j) = 0 := by
      have : ∑ j : Fin 6, w j * (x j + lam * y j) =
          (∑ j : Fin 6, w j * x j) + lam * (∑ j : Fin 6, w j * y j) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, this] using hzero
    by_cases hwy : ∑ j : Fin 6, w j * y j = 0
    · rw [hwy, mul_zero, add_zero] at heval
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact hyu hwy
      · exact hx w hwr heval
    · have hlam_eq : lam = -(∑ j : Fin 6, w j * x j) / (∑ j : Fin 6, w j * y j) := by
        field_simp [hwy]; linear_combination heval
      exact hlam (Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, hlam_eq.symm⟩)

private def evalP (P : Tensor 4) (x : Fin 6 → ℂ) : ℂ :=
  ∑ i : Fin 4 → Fin 6, P i * ∏ r : Fin 4, x (i r)

private lemma evalP_symProd (w : Fin 4 → Fin 6 → ℂ) (x : Fin 6 → ℂ) :
    evalP (symProd w) x = 24 * ∏ r : Fin 4, ∑ c : Fin 6, w r c * x c := by
  unfold evalP symProd
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hσ : ∀ σ : Perm (Fin 4),
      ∑ i : Fin 4 → Fin 6, (∏ r : Fin 4, w (σ r) (i r)) * (∏ r : Fin 4, x (i r)) =
      ∏ s : Fin 4, ∑ c : Fin 6, w s c * x c := fun σ => by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun r c => w (σ r) c * x c)]
    exact Equiv.prod_comp σ (fun s => ∑ c : Fin 6, w s c * x c)
  simp_rw [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num [Nat.factorial]

private lemma evalP_shift_eq_of_deriv_zero {P : Tensor 4} (hP : IsSym P) (k : Fin 6)
    (hk : deriv k P = 0) (x : Fin 6 → ℂ) (lam : ℂ) :
    evalP P (x + lam • eVec k) = evalP P x := by
  unfold evalP
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hmem : ∃ r : Fin 4, i r = k
  · obtain ⟨r, hr⟩ := hmem
    have hPi : P i = 0 := by
      let ρ : Perm (Fin 4) := (finSuccEquiv' r).trans (finSuccEquiv 3).symm
      have hi : i = Fin.cons k (fun m => i (r.succAbove m)) ∘ ρ := by
        funext x
        by_cases hx : x = r
        · subst hx; simp [ρ, finSuccEquiv'_at, finSuccEquiv_symm_none, hr]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hx
          simp [ρ, finSuccEquiv'_succAbove, finSuccEquiv_symm_some]
      rw [hi, hP ρ]; exact congrFun hk (fun m => i (r.succAbove m))
    rw [hPi, zero_mul, zero_mul]
  · push_neg at hmem
    congr 1; refine Finset.prod_congr rfl fun r _ => ?_
    simp [Pi.add_apply, Pi.smul_apply, eVec, hmem r]

private lemma coord_zero_of_deriv_zero (w : Fin 4 → Fin 6 → ℂ) (hw : ∀ r, w r ≠ 0)
    (k : Fin 6) (hk : deriv k (symProd w) = 0) :
    ∀ r : Fin 4, w r k = 0 := by
  let L : List (Fin 6 → ℂ) := [w 0, w 1, w 2, w 3]
  obtain ⟨x, hx⟩ := exists_nonvanishing_vec_aux L (fun u hu => by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> exact hw _)
  have hx_all : ∀ r : Fin 4, ∑ c : Fin 6, w r c * x c ≠ 0 := fun r => by
    fin_cases r <;> exact hx _ (by simp [L])
  intro m
  by_contra hmk
  let lam : ℂ := -(∑ c : Fin 6, w m c * x c) / w m k
  have heq := evalP_shift_eq_of_deriv_zero (symProd_isSym w) k hk x lam
  rw [evalP_symProd, evalP_symProd] at heq
  have hzero : ∏ r : Fin 4, ∑ c : Fin 6, w r c * (x + lam • eVec k) c = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    have : ∑ c : Fin 6, w m c * (x + lam • eVec k) c =
        (∑ c : Fin 6, w m c * x c) + lam * w m k := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        eVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [this]; dsimp only [lam]; field_simp [hmk]; ring
  rw [hzero, mul_zero] at heq
  have hne : (24 : ℂ) * ∏ r : Fin 4, ∑ c : Fin 6, w r c * x c ≠ 0 :=
    mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun r _ => hx_all r)
  exact hne heq.symm

/-! ## Section 4: Spectral factorization, Takagi pair orthonormalization, and `m = 3, k = 2` -/

private lemma posSemidef_of_isHermitianPSD {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : IsHermitianPSD A) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.1, fun x => ?_⟩
  rw [Complex.le_def]
  constructor
  · simpa [dotProduct, Matrix.mulVec] using hA.2 x
  · have hstar : star (dotProduct (star x) (A *ᵥ x)) = dotProduct (star x) (A *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hA.1.apply i j]
      change star (star (x j)) * (A i j * star (x i)) = star (x i) * (A i j * x j)
      rw [star_star]; ring
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.zero_im]; linarith

private lemma exists_gram_of_psd (A : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
    (hA : IsHermitianPSD A) :
    ∃ v : Fin 3 → Fin 2 → Fin 6 → ℂ,
      ∀ (i j : Fin 3) (r s : Fin 2), vecIP (v i r) (v j s) = A (i, r) (j, s) := by
  have hPSD := posSemidef_of_isHermitianPSD hA
  let e6 : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
  let U : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ := hA.1.eigenvectorUnitary
  let ev : Fin 3 × Fin 2 → ℝ := hA.1.eigenvalues
  have hev : ∀ c, 0 ≤ ev c := hPSD.eigenvalues_nonneg
  let v : Fin 3 → Fin 2 → Fin 6 → ℂ := fun i r c =>
    U (i, r) (e6.symm c) * (Real.sqrt (ev (e6.symm c)) : ℂ)
  refine ⟨v, fun i j r s => ?_⟩
  unfold vecIP
  rw [← Equiv.sum_comp e6]
  have hspec := hA.1.spectral_theorem
  have hentry : A (i, r) (j, s) =
      ∑ c : Fin 3 × Fin 2, U (i, r) c * (ev c : ℂ) * star (U (j, s) c) := by
    have := congrFun (congrFun hspec (i, r)) (j, s)
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [ev, U, Finset.sum_ite_eq']
  rw [hentry]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [v, e6.symm_apply_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (ev c) : ℂ) * (Real.sqrt (ev c) : ℂ)) = (ev c : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hev c)
  calc U (i, r) c * (Real.sqrt (ev c) : ℂ) * ((starRingEnd ℂ) (U (j, s) c) * (Real.sqrt (ev c) : ℂ))
      = U (i, r) c * ((Real.sqrt (ev c) : ℂ) * (Real.sqrt (ev c) : ℂ)) * (starRingEnd ℂ) (U (j, s) c) := by ring
    _ = U (i, r) c * (ev c : ℂ) * (starRingEnd ℂ) (U (j, s) c) := by rw [hsq]

private lemma vecIP_cauchy_schwarz (u w : Fin 6 → ℂ) :
    Complex.normSq (vecIP u w) ≤ vecNormSq u * vecNormSq w := by
  have h := vecNormSq_nonneg
  by_cases hw : vecNormSq w = 0
  · have : w = 0 := (vecNormSq_eq_zero w).mp hw
    subst this; simp [vecIP, vecNormSq]
  · have hwpos : 0 < vecNormSq w := lt_of_le_of_ne (vecNormSq_nonneg w) (Ne.symm hw)
    have hnn := vecNormSq_nonneg ((vecNormSq w : ℂ) • u - vecIP u w • w)
    have hexp : vecNormSq ((vecNormSq w : ℂ) • u - vecIP u w • w) =
        vecNormSq w * (vecNormSq u * vecNormSq w - Complex.normSq (vecIP u w)) := by
      rw [vecNormSq_sub, vecNormSq_smul, vecNormSq_smul, vecIP_smul_left, vecIP_smul_right,
        Complex.normSq_ofReal]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.normSq_apply, mul_zero, sub_zero]
      ring
    rw [hexp] at hnn
    linarith [(mul_nonneg_iff_of_pos_left hwpos).mp hnn]

private lemma vecIP_onb (b : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    (x y : Fin 6 → ℂ) :
    vecIP (fun k => ⟪b k, WithLp.toLp 2 x⟫_ℂ) (fun k => ⟪b k, WithLp.toLp 2 y⟫_ℂ) = vecIP x y := by
  unfold vecIP
  have h1 : ∑ k : Fin 6, ⟪b k, WithLp.toLp 2 x⟫_ℂ * star ⟪b k, WithLp.toLp 2 y⟫_ℂ =
      ∑ k : Fin 6, ⟪WithLp.toLp 2 y, b k⟫_ℂ * ⟪b k, WithLp.toLp 2 x⟫_ℂ :=
    Finset.sum_congr rfl fun k _ => by
      rw [mul_comm]; congr 1
      change (starRingEnd ℂ) ⟪b k, WithLp.toLp 2 y⟫_ℂ = ⟪WithLp.toLp 2 y, b k⟫_ℂ
      exact inner_conj_symm _ _
  rw [h1, b.sum_inner_mul_inner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm]

private lemma onb_pair_coords (b : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)))
    (e0 e1 : EuclideanSpace ℂ (Fin 6)) (h0 : b 0 = e0) (h1 : b 1 = e1) (k : Fin 6) :
    ⟪b k, e0⟫_ℂ = eVec 0 k ∧ ⟪b k, e1⟫_ℂ = eVec 1 k := by
  constructor
  · rw [← h0, b.inner_eq_ite]; simp [eVec, eq_comm]
  · rw [← h1, b.inner_eq_ite]; simp [eVec, eq_comm]

private lemma takagi_pair (u w : Fin 6 → ℂ) (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ (phase : ℂ) (b : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6))) (s t : ℝ),
      Complex.normSq phase = 1 ∧ 0 < s ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (let w0 : Fin 6 → ℂ := fun k => ⟪b k, WithLp.toLp 2 (phase • u)⟫_ℂ
       let w1 : Fin 6 → ℂ := fun k => ⟪b k, WithLp.toLp 2 w⟫_ℂ
       symProd ![w0, w1] =
         (s : ℂ) • (symProd ![eVec 0, eVec 0] + (t : ℂ) • symProd ![eVec 1, eVec 1]) ∧
       (∀ F : Tensor 4, mulVec w0 (mulVec w1 F) =
         (s : ℂ) • (mulVec (eVec 0) (mulVec (eVec 0) F) + (t : ℂ) • mulVec (eVec 1) (mulVec (eVec 1) F))) ∧
       (t = 0 → ∀ k : Fin 6, k ≠ 0 → w0 k = 0 ∧ w1 k = 0) ∧
       (∀ k : Fin 6, k ≠ 0 → k ≠ 1 → w0 k = 0 ∧ w1 k = 0)) := by
  have hun : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm (mt (vecNormSq_eq_zero u).mp hu))
  have hwn : 0 < vecNormSq w := lt_of_le_of_ne (vecNormSq_nonneg w) (Ne.symm (mt (vecNormSq_eq_zero w).mp hw))
  let nu : ℝ := Real.sqrt (vecNormSq u)
  let nw : ℝ := Real.sqrt (vecNormSq w)
  have hnu : 0 < nu := Real.sqrt_pos.mpr hun
  have hnw : 0 < nw := Real.sqrt_pos.mpr hwn
  let ut : Fin 6 → ℂ := ((nu⁻¹ : ℝ) : ℂ) • u
  let wt : Fin 6 → ℂ := ((nw⁻¹ : ℝ) : ℂ) • w
  have hut1 : vecNormSq ut = 1 := by
    rw [vecNormSq_smul, Complex.normSq_ofReal]
    have : nu * nu = vecNormSq u := Real.mul_self_sqrt hun.le
    field_simp [hnu.ne']; linarith
  have hwt1 : vecNormSq wt = 1 := by
    rw [vecNormSq_smul, Complex.normSq_ofReal]
    have : nw * nw = vecNormSq w := Real.mul_self_sqrt hwn.le
    field_simp [hnw.ne']; linarith
  let ip : ℂ := vecIP ut wt
  let phase : ℂ := if ip = 0 then 1 else star ip / (Real.sqrt (Complex.normSq ip) : ℂ)
  have hphase1 : Complex.normSq phase = 1 := by
    dsimp only [phase]
    split_ifs with hip
    · simp
    · rw [Complex.normSq_div, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal,
        Real.mul_self_sqrt (Complex.normSq_nonneg ip)]
      exact div_self (mt Complex.normSq_eq_zero.mp hip)
  let ut' : Fin 6 → ℂ := phase • ut
  have hut'1 : vecNormSq ut' = 1 := by rw [vecNormSq_smul, hphase1, one_mul, hut1]
  let r : ℝ := Real.sqrt (Complex.normSq ip)
  have hrip : vecIP ut' wt = (r : ℂ) := by
    rw [show ut' = phase • ut from rfl, vecIP_smul_left]
    dsimp only [phase, ip, r]
    split_ifs with hip
    · simp [hip]
    · have hpos : 0 < Real.sqrt (Complex.normSq ip) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (Complex.normSq_nonneg ip) (Ne.symm (mt Complex.normSq_eq_zero.mp hip)))
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
      have : (Complex.normSq ip : ℂ) = (Real.sqrt (Complex.normSq ip) : ℂ) * (Real.sqrt (Complex.normSq ip) : ℂ) := by
        exact_mod_cast (Real.mul_self_sqrt (Complex.normSq_nonneg ip)).symm
      have hsq : ((‖ip‖ : ℂ) ^ 2) = (Complex.normSq ip : ℂ) := by
        exact_mod_cast (Complex.normSq_eq_norm_sq ip).symm
      rw [hsq, this, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  have hrip_sym : vecIP wt ut' = (r : ℂ) := by
    rw [vecIP_conj ut' wt, hrip, Complex.star_def, Complex.conj_ofReal]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    have hcs := vecIP_cauchy_schwarz ut wt
    rw [hut1, hwt1, one_mul] at hcs
    exact (Real.sqrt_le_left zero_le_one).mpr (by linarith)
  have hsym_eq : ∀ (a b : Fin 6 → ℂ) (x y : Fin 6 → ℂ),
      (∀ k, a k = x k) → (∀ k, b k = y k) → symProd ![a, b] = symProd ![x, y] := by
    intro a b x y ha hb; congr 1; funext j; fin_cases j <;> (funext k; first | exact ha k | exact hb k)
  have hinner_lp : ∀ x y : Fin 6 → ℂ, ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = vecIP y x := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, vecIP, Pi.star_apply, Complex.star_def, mul_comm]
  have hrank : Module.finrank ℂ (EuclideanSpace ℂ (Fin 6)) = Fintype.card (Fin 6) :=
    finrank_euclideanSpace
  by_cases hreq : r = 1
  · -- Rank-1 case: wt = ut'
    have hdiff : vecNormSq (ut' - wt) = 0 := by
      rw [vecNormSq_sub, hut'1, hwt1, hrip, Complex.ofReal_re, hreq]; norm_num
    have hweq : wt = ut' := (sub_eq_zero.mp ((vecNormSq_eq_zero _).mp hdiff)).symm
    let e0 : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 ut'
    have he0 : Orthonormal ℂ (({0} : Set (Fin 6)).domRestrict (fun _ => e0)) := by
      rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨b, hb⟩
      have ha0 : a = 0 := ha; have hb0 : b = 0 := hb; subst ha0 hb0
      simp only [Set.domRestrict_apply, ↓reduceIte, e0, hinner_lp, vecIP_self, hut'1, Complex.ofReal_one]
    obtain ⟨b, hb⟩ := he0.exists_orthonormalBasis_extension_of_card_eq hrank
    have hb0 : b 0 = e0 := hb 0 rfl
    have hpu : phase • u = (nu : ℂ) • ut' := by
      funext c; simp only [ut', Pi.smul_apply, smul_eq_mul]
      have : (nu : ℂ) * ((nu⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnu.ne'
      calc phase * u c = phase * ((nu : ℂ) * ((nu⁻¹ : ℝ) : ℂ) * u c) := by rw [this, one_mul]
        _ = (nu : ℂ) * (phase * (((nu⁻¹ : ℝ) : ℂ) * u c)) := by ring
    have hw_eq : w = (nw : ℂ) • ut' := by
      rw [← hweq]; funext c; simp only [wt, Pi.smul_apply, smul_eq_mul]
      have : (nw : ℂ) * ((nw⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnw.ne'
      calc w c = (nw : ℂ) * ((nw⁻¹ : ℝ) : ℂ) * w c := by rw [this, one_mul]
        _ = (nw : ℂ) * (((nw⁻¹ : ℝ) : ℂ) * w c) := by ring
    refine ⟨phase, b, nu * nw, 0, hphase1, mul_pos hnu hnw, le_refl 0, zero_le_one, ?_, ?_, ?_, ?_⟩
    · dsimp only
      have hc0 : ∀ k, ⟪b k, WithLp.toLp 2 (phase • u)⟫_ℂ = (nu : ℂ) * eVec 0 k := fun k => by
        rw [hpu, WithLp.toLp_smul, inner_smul_right]; change (nu : ℂ) * ⟪b k, e0⟫_ℂ = _
        rw [← hb0, b.inner_eq_ite]; simp [eVec]
      have hc1 : ∀ k, ⟪b k, WithLp.toLp 2 w⟫_ℂ = (nw : ℂ) * eVec 0 k := fun k => by
        rw [hw_eq, WithLp.toLp_smul, inner_smul_right]; change (nw : ℂ) * ⟪b k, e0⟫_ℂ = _
        rw [← hb0, b.inner_eq_ite]; simp [eVec]
      rw [hsym_eq _ _ ((nu : ℂ) • eVec 0) ((nw : ℂ) • eVec 0) hc0 hc1]
      funext i
      have hsym_sq : ∀ (e : Fin 6 → ℂ), symProd ![e, e] i = 2 * e (i 0) * e (i 1) := fun e => by
        unfold symProd
        rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
          Finset.sum_pair (by decide)]
        simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero, hsym_sq]
      unfold symProd
      rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
        Finset.sum_pair (by decide)]
      simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    · intro F
      have hc0 : (fun k => ⟪b k, WithLp.toLp 2 (phase • u)⟫_ℂ) = (nu : ℂ) • eVec 0 := by
        funext k; rw [hpu, WithLp.toLp_smul, inner_smul_right]; change (nu : ℂ) * ⟪b k, e0⟫_ℂ = _
        rw [← hb0, b.inner_eq_ite]; simp [eVec]
      have hc1 : (fun k => ⟪b k, WithLp.toLp 2 w⟫_ℂ) = (nw : ℂ) • eVec 0 := by
        funext k; rw [hw_eq, WithLp.toLp_smul, inner_smul_right]; change (nw : ℂ) * ⟪b k, e0⟫_ℂ = _
        rw [← hb0, b.inner_eq_ite]; simp [eVec]
      rw [hc0, hc1, mulVec_smul_left, mulVec_smul_left, mulVec_smul_right, smul_smul]
      simp [Complex.ofReal_mul]
    · intro _ k hk
      constructor
      · dsimp only; rw [hpu, WithLp.toLp_smul, inner_smul_right]; change (nu : ℂ) * ⟪b k, e0⟫_ℂ = 0
        rw [← hb0, b.inner_eq_ite, if_neg hk, mul_zero]
      · dsimp only; rw [hw_eq, WithLp.toLp_smul, inner_smul_right]; change (nw : ℂ) * ⟪b k, e0⟫_ℂ = 0
        rw [← hb0, b.inner_eq_ite, if_neg hk, mul_zero]
    · intro k hk0 _
      constructor
      · dsimp only; rw [hpu, WithLp.toLp_smul, inner_smul_right]; change (nu : ℂ) * ⟪b k, e0⟫_ℂ = 0
        rw [← hb0, b.inner_eq_ite, if_neg hk0, mul_zero]
      · dsimp only; rw [hw_eq, WithLp.toLp_smul, inner_smul_right]; change (nw : ℂ) * ⟪b k, e0⟫_ℂ = 0
        rw [← hb0, b.inner_eq_ite, if_neg hk0, mul_zero]
  · -- Rank-2 case: 0 ≤ r < 1
    have hrlt : r < 1 := lt_of_le_of_ne hr1 hreq
    let d0 : ℝ := Real.sqrt (2 * (1 + r))
    let d1 : ℝ := Real.sqrt (2 * (1 - r))
    have hd0 : 0 < d0 := Real.sqrt_pos.mpr (by linarith)
    have hd1 : 0 < d1 := Real.sqrt_pos.mpr (by linarith)
    let e0v : Fin 6 → ℂ := ((d0⁻¹ : ℝ) : ℂ) • (ut' + wt)
    let e1v : Fin 6 → ℂ := (-Complex.I * ((d1⁻¹ : ℝ) : ℂ)) • (ut' - wt)
    have he0n : vecIP e0v e0v = 1 := by
      rw [vecIP_self, vecNormSq_smul, Complex.normSq_ofReal, vecNormSq_add, hut'1, hwt1, hrip,
        Complex.ofReal_re]
      have : d0 * d0 = 2 * (1 + r) := Real.mul_self_sqrt (by linarith)
      exact_mod_cast (by field_simp [hd0.ne']; linarith : d0⁻¹ * d0⁻¹ * (1 + 1 + 2 * r) = 1)
    have he1n : vecIP e1v e1v = 1 := by
      rw [vecIP_self, vecNormSq_smul, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I,
        one_mul, Complex.normSq_ofReal, vecNormSq_sub, hut'1, hwt1, hrip, Complex.ofReal_re]
      have : d1 * d1 = 2 * (1 - r) := Real.mul_self_sqrt (by linarith)
      exact_mod_cast (by field_simp [hd1.ne']; linarith : d1⁻¹ * d1⁻¹ * (1 + 1 - 2 * r) = 1)
    have he01 : vecIP e0v e1v = 0 := by
      rw [vecIP_smul_left, vecIP_smul_right, vecIP_add_left, vecIP_sub_right, vecIP_sub_right,
        vecIP_self, vecIP_self, hut'1, hwt1, hrip, hrip_sym]
      ring
    have he10 : vecIP e1v e0v = 0 := by rw [vecIP_conj e0v e1v, he01, star_zero]
    let e0 : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 e0v
    let e1 : EuclideanSpace ℂ (Fin 6) := WithLp.toLp 2 e1v
    let ev : Fin 6 → EuclideanSpace ℂ (Fin 6) := fun j => if j = 0 then e0 else e1
    have horth : Orthonormal ℂ (({0, 1} : Set (Fin 6)).domRestrict ev) := by
      rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      have hnorm1 : ∀ x : Fin 6 → ℂ, vecIP x x = 1 → ⟪WithLp.toLp 2 x, WithLp.toLp 2 x⟫_ℂ = 1 :=
        fun x hx => by rw [hinner_lp, hx]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simpa [Set.domRestrict_apply, ev, e0] using hnorm1 e0v he0n
      · simp [Set.domRestrict_apply, ev, e0, e1, hinner_lp, he10]
      · simp [Set.domRestrict_apply, ev, e0, e1, hinner_lp, he01]
      · simpa [Set.domRestrict_apply, ev, e1] using hnorm1 e1v he1n
    obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hrank
    have hb0 : b 0 = e0 := by simpa [ev] using hb 0 (by simp)
    have hb1 : b 1 = e1 := by simpa [ev] using hb 1 (by simp)
    let c0 : ℝ := Real.sqrt (nu * nw * (1 + r) / 2)
    let c1 : ℝ := Real.sqrt (nu * nw * (1 - r) / 2)
    let s : ℝ := nu * nw * (1 + r) / 2
    let t : ℝ := (1 - r) / (1 + r)
    have hs : 0 < s := by positivity
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hut'_exp : ut' = ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) • e0v +
        (Complex.I * ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ)) • e1v := by
      have ha : Real.sqrt ((1 + r) / 2) * d0⁻¹ = 1 / 2 := by
        have h1 : d0 = 2 * Real.sqrt ((1 + r) / 2) := by
          dsimp only [d0]; rw [show 2 * (1 + r) = 4 * ((1 + r) / 2) by ring, Real.sqrt_mul (by norm_num)]
          norm_num
        rw [h1]; have hp : 0 < Real.sqrt ((1 + r) / 2) := Real.sqrt_pos.mpr (by linarith)
        field_simp [hp.ne']
      have hb' : Real.sqrt ((1 - r) / 2) * d1⁻¹ = 1 / 2 := by
        have h1 : d1 = 2 * Real.sqrt ((1 - r) / 2) := by
          dsimp only [d1]; rw [show 2 * (1 - r) = 4 * ((1 - r) / 2) by ring, Real.sqrt_mul (by norm_num)]
          norm_num
        rw [h1]; have hp : 0 < Real.sqrt ((1 - r) / 2) := Real.sqrt_pos.mpr (by linarith)
        field_simp [hp.ne']
      funext c; simp only [e0v, e1v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have haC : ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) * ((d0⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, ha]; norm_num
      have hbC : ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ) * ((d1⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, hb']; norm_num
      calc ut' c = (1 / 2 : ℂ) * (ut' c + wt c) + (1 / 2 : ℂ) * (ut' c - wt c) := by ring
        _ = ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) * (((d0⁻¹ : ℝ) : ℂ) * (ut' c + wt c)) +
            (Complex.I * ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ)) *
              ((-Complex.I * ((d1⁻¹ : ℝ) : ℂ)) * (ut' c - wt c)) := by
            rw [← mul_assoc, haC]
            have hI : (Complex.I * ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ)) *
                (-Complex.I * ((d1⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
              calc _ = (- (Complex.I * Complex.I)) *
                    (((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ) * ((d1⁻¹ : ℝ) : ℂ)) := by ring
                _ = 1 * (1 / 2) := by rw [Complex.I_mul_I, neg_neg, hbC]
                _ = 1 / 2 := one_mul _
            rw [← mul_assoc, hI]
    have hwt_exp : wt = ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) • e0v -
        (Complex.I * ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ)) • e1v := by
      have ha : Real.sqrt ((1 + r) / 2) * d0⁻¹ = 1 / 2 := by
        have h1 : d0 = 2 * Real.sqrt ((1 + r) / 2) := by
          dsimp only [d0]; rw [show 2 * (1 + r) = 4 * ((1 + r) / 2) by ring, Real.sqrt_mul (by norm_num)]
          norm_num
        rw [h1]; have hp : 0 < Real.sqrt ((1 + r) / 2) := Real.sqrt_pos.mpr (by linarith)
        field_simp [hp.ne']
      have hb' : Real.sqrt ((1 - r) / 2) * d1⁻¹ = 1 / 2 := by
        have h1 : d1 = 2 * Real.sqrt ((1 - r) / 2) := by
          dsimp only [d1]; rw [show 2 * (1 - r) = 4 * ((1 - r) / 2) by ring, Real.sqrt_mul (by norm_num)]
          norm_num
        rw [h1]; have hp : 0 < Real.sqrt ((1 - r) / 2) := Real.sqrt_pos.mpr (by linarith)
        field_simp [hp.ne']
      funext c; simp only [e0v, e1v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have haC : ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) * ((d0⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, ha]; norm_num
      have hbC : ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ) * ((d1⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, hb']; norm_num
      calc wt c = (1 / 2 : ℂ) * (ut' c + wt c) - (1 / 2 : ℂ) * (ut' c - wt c) := by ring
        _ = ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) * (((d0⁻¹ : ℝ) : ℂ) * (ut' c + wt c)) -
            (Complex.I * ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ)) *
              ((-Complex.I * ((d1⁻¹ : ℝ) : ℂ)) * (ut' c - wt c)) := by
            rw [← mul_assoc, haC]
            have hI : (Complex.I * ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ)) *
                (-Complex.I * ((d1⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
              calc _ = (- (Complex.I * Complex.I)) *
                    (((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ) * ((d1⁻¹ : ℝ) : ℂ)) := by ring
                _ = 1 * (1 / 2) := by rw [Complex.I_mul_I, neg_neg, hbC]
                _ = 1 / 2 := one_mul _
            rw [← mul_assoc, hI]
    have hpu : phase • u = (nu : ℂ) • ut' := by
      funext c; simp only [ut', Pi.smul_apply, smul_eq_mul]
      have : (nu : ℂ) * ((nu⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnu.ne'
      calc phase * u c = phase * ((nu : ℂ) * ((nu⁻¹ : ℝ) : ℂ) * u c) := by rw [this, one_mul]
        _ = (nu : ℂ) * (phase * (((nu⁻¹ : ℝ) : ℂ) * u c)) := by ring
    have hw_eq : w = (nw : ℂ) • wt := by
      funext c; simp only [wt, Pi.smul_apply, smul_eq_mul]
      have : (nw : ℂ) * ((nw⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hnw.ne'
      calc w c = (nw : ℂ) * ((nw⁻¹ : ℝ) : ℂ) * w c := by rw [this, one_mul]
        _ = (nw : ℂ) * (((nw⁻¹ : ℝ) : ℂ) * w c) := by ring
    let α0 : ℝ := Real.sqrt ((1 + r) / 2)
    let α1 : ℝ := Real.sqrt ((1 - r) / 2)
    have hcoord0 : ∀ k, ⟪b k, WithLp.toLp 2 (phase • u)⟫_ℂ =
        (nu : ℂ) * ((α0 : ℂ) * eVec 0 k + Complex.I * (α1 : ℂ) * eVec 1 k) := fun k => by
      have ⟨he0k, he1k⟩ := onb_pair_coords b e0 e1 hb0 hb1 k
      have h0e : ((d0⁻¹ : ℝ) : ℂ) * ⟪b k, WithLp.toLp 2 (ut' + wt)⟫_ℂ = eVec 0 k := by
        rw [← inner_smul_right, ← WithLp.toLp_smul]; exact he0k
      have h1e : (-Complex.I * ((d1⁻¹ : ℝ) : ℂ)) * ⟪b k, WithLp.toLp 2 (ut' - wt)⟫_ℂ = eVec 1 k := by
        rw [← inner_smul_right, ← WithLp.toLp_smul]; exact he1k
      rw [hpu, hut'_exp, WithLp.toLp_smul, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul,
        inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
      dsimp only [α0, α1, e0v, e1v]
      rw [WithLp.toLp_smul, WithLp.toLp_smul, inner_smul_right, inner_smul_right, h0e, h1e]
    have hcoord1 : ∀ k, ⟪b k, WithLp.toLp 2 w⟫_ℂ =
        (nw : ℂ) * ((α0 : ℂ) * eVec 0 k - Complex.I * (α1 : ℂ) * eVec 1 k) := fun k => by
      have ⟨he0k, he1k⟩ := onb_pair_coords b e0 e1 hb0 hb1 k
      have h0e : ((d0⁻¹ : ℝ) : ℂ) * ⟪b k, WithLp.toLp 2 (ut' + wt)⟫_ℂ = eVec 0 k := by
        rw [← inner_smul_right, ← WithLp.toLp_smul]; exact he0k
      have h1e : (-Complex.I * ((d1⁻¹ : ℝ) : ℂ)) * ⟪b k, WithLp.toLp 2 (ut' - wt)⟫_ℂ = eVec 1 k := by
        rw [← inner_smul_right, ← WithLp.toLp_smul]; exact he1k
      rw [hw_eq, hwt_exp, WithLp.toLp_smul, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_smul,
        inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
      dsimp only [α0, α1, e0v, e1v]
      rw [WithLp.toLp_smul, WithLp.toLp_smul, inner_smul_right, inner_smul_right, h0e, h1e]
    refine ⟨phase, b, s, t, hphase1, hs, ht0, ht1, ?_, ?_, ?_, ?_⟩
    · dsimp only
      have hα0 : (α0 : ℂ) * (α0 : ℂ) = (((1 + r) / 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ (1 + r) / 2)
      have hα1 : (α1 : ℂ) * (α1 : ℂ) = (((1 - r) / 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ (1 - r) / 2)
      have hs0 : (nu : ℂ) * (nw : ℂ) * ((α0 : ℂ) * (α0 : ℂ)) = (s : ℂ) := by
        rw [hα0]; push_cast [s]; ring
      have hs1 : (nu : ℂ) * (nw : ℂ) * ((α1 : ℂ) * (α1 : ℂ)) = (s : ℂ) * (t : ℂ) := by
        rw [hα1]; push_cast [s, t]; field_simp [show (1 + r : ℂ) ≠ 0 by exact_mod_cast (by linarith : 1 + r ≠ 0)]
      have hsym_sq : ∀ (e : Fin 6 → ℂ) (i : Fin 2 → Fin 6),
          symProd ![e, e] i = 2 * e (i 0) * e (i 1) := fun e i => by
        unfold symProd
        rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
          Finset.sum_pair (by decide)]
        simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsym_sq]
      unfold symProd
      rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
        Finset.sum_pair (by decide)]
      simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one, hcoord0, hcoord1]
      linear_combination
        (2 * eVec 0 (i 0) * eVec 0 (i 1)) * hs0 +
        (2 * eVec 1 (i 0) * eVec 1 (i 1)) * hs1 -
        (2 * (nu : ℂ) * (nw : ℂ) * (α1 : ℂ) * (α1 : ℂ) * eVec 1 (i 0) * eVec 1 (i 1)) * Complex.I_mul_I
    · intro F
      have hα0 : (α0 : ℂ) * (α0 : ℂ) = (((1 + r) / 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ (1 + r) / 2)
      have hα1 : (α1 : ℂ) * (α1 : ℂ) = (((1 - r) / 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ (1 - r) / 2)
      have hs0 : (nu : ℂ) * (nw : ℂ) * ((α0 : ℂ) * (α0 : ℂ)) = (s : ℂ) := by
        rw [hα0]; push_cast [s]; ring
      have hs1 : (nu : ℂ) * (nw : ℂ) * ((α1 : ℂ) * (α1 : ℂ)) = (s : ℂ) * (t : ℂ) := by
        rw [hα1]; push_cast [s, t]; field_simp [show (1 + r : ℂ) ≠ 0 by exact_mod_cast (by linarith : 1 + r ≠ 0)]
      have hc0 : (fun k => ⟪b k, WithLp.toLp 2 (phase • u)⟫_ℂ) =
          (nu : ℂ) • ((α0 : ℂ) • eVec 0 + (Complex.I * (α1 : ℂ)) • eVec 1) := by
        funext k; rw [hcoord0]; simp [mul_assoc]
      have hc1 : (fun k => ⟪b k, WithLp.toLp 2 w⟫_ℂ) =
          (nw : ℂ) • ((α0 : ℂ) • eVec 0 - (Complex.I * (α1 : ℂ)) • eVec 1) := by
        funext k; rw [hcoord1]; simp [mul_assoc]
      rw [hc0, hc1, mulVec_smul_left, mulVec_smul_left, mulVec_smul_right, smul_smul,
        mulVec_add_left, mulVec_sub_left, mulVec_sub_right, mulVec_sub_right]
      simp_rw [mulVec_smul_left, mulVec_smul_right]
      have hcomm10 : mulVec (eVec 1) (mulVec (eVec 0) F) = mulVec (eVec 0) (mulVec (eVec 1) F) :=
        mulVec_comm (eVec 1) (eVec 0) F
      funext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        congrFun hcomm10 i]
      linear_combination
        (mulVec (eVec 0) (mulVec (eVec 0) F) i) * hs0 +
        (mulVec (eVec 1) (mulVec (eVec 1) F) i) * hs1 -
        ((nu : ℂ) * (nw : ℂ) * (α1 : ℂ) * (α1 : ℂ) * mulVec (eVec 1) (mulVec (eVec 1) F) i) * Complex.I_mul_I
    · intro ht_zero; exfalso; have : 0 < t := div_pos (by linarith) (by linarith); linarith
    · intro k hk0 hk1
      constructor
      · dsimp only; rw [hcoord0]; simp [eVec, hk0, hk1]
      · dsimp only; rw [hcoord1]; simp [eVec, hk0, hk1]

private lemma marcus32_block0_orth (A : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
    (hA : IsHermitianPSD A) :
    (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
    ((∀ i : Fin 3, IsHermitianPD (block A i i)) →
      (Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re →
      ∀ j : Fin 3, j ≠ 0 → block A 0 j = 0 ∧ block A j 0 = 0) := by
  obtain ⟨v, hv⟩ := exists_gram_of_psd A hA
  have hdiag_norm : ∀ i r, (A (i, r) (i, r)).re = vecNormSq (v i r) := fun i r => by
    rw [← hv, vecIP_self, Complex.ofReal_re]
  by_cases h0z : v 0 0 = 0 ∨ v 0 1 = 0
  · -- Degenerate block 0: row (0, r₀) of A and row 0 of G are zero
    have hperA : Matrix.permanent A = 0 := by
      rcases h0z with hz | hz
      · exact Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ (0, 0)) (by
          rw [← hv, hz]; simp [vecIP])
      · exact Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ (0, 1)) (by
          rw [← hv, hz]; simp [vecIP])
    have hperG : Matrix.permanent (blockPermanentMatrix A) = 0 :=
      Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by
        unfold blockPermanentMatrix block Matrix.permanent
        rcases h0z with hz | hz
        · exact Finset.sum_eq_zero fun τ _ => Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) (by
            dsimp only; rw [← hv, hz]; simp [vecIP])
        · exact Finset.sum_eq_zero fun τ _ => Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 2)) (by
            dsimp only; rw [← hv, hz]; simp [vecIP]))
    refine ⟨by simp [hperA, hperG], fun hPD _ => ?_⟩
    exfalso
    rcases h0z with hz | hz
    · have hp := hPD 0 |>.2 ![1, 0] (by intro h; have := congrFun h 0; simp at this)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero,
        one_mul, zero_mul, mul_one, mul_zero, add_zero, block] at hp
      rw [hdiag_norm, hz] at hp; simp [vecNormSq] at hp
    · have hp := hPD 0 |>.2 ![0, 1] (by intro h; have := congrFun h 1; simp at this)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero,
        one_mul, zero_mul, mul_one, mul_zero, add_zero, zero_add, block] at hp
      rw [hdiag_norm, hz] at hp; simp [vecNormSq] at hp
  · push_neg at h0z
    obtain ⟨phase, b, s, t, hphase1, hs, ht0, ht1, hp1_eq, hmul_eq, hsupp0, hsupp01⟩ :=
      takagi_pair (v 0 0) (v 0 1) h0z.1 h0z.2
    let w : Fin 3 → Fin 2 → Fin 6 → ℂ := fun i r k =>
      ⟪b k, WithLp.toLp 2 (if i = 0 ∧ r = 0 then phase • v 0 0 else v i r)⟫_ℂ
    have hw_ip : ∀ (i j : Fin 3) (r s : Fin 2),
        vecIP (w i r) (w j s) =
          (if i = 0 ∧ r = 0 then phase else 1) *
          star (if j = 0 ∧ s = 0 then phase else 1) * A (i, r) (j, s) := fun i j r s => by
      dsimp only [w]
      rw [vecIP_onb, ← hv]
      by_cases h1 : i = 0 ∧ r = 0 <;> by_cases h2 : j = 0 ∧ s = 0
      · simp [h1, h2, vecIP_smul_left, vecIP_smul_right]; ring
      · simp [h1, h2, vecIP_smul_left]
      · simp [h1, h2, vecIP_smul_right]
      · simp [h1, h2]
    let e6 : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
    let allW : Fin 6 → Fin 6 → ℂ := ![w 0 0, w 0 1, w 1 0, w 1 1, w 2 0, w 2 1]
    have hperA_eq : (Matrix.permanent A).re = tNormSq (symProd allW) := by
      rw [← tInner_self_re, tInner_symProd]
      let eP : Fin 6 ≃ Fin 3 × Fin 2 :=
        { toFun := ![((0 : Fin 3), 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)],
          invFun := fun ⟨i, r⟩ => ⟨i.val * 2 + r.val, by omega⟩,
          left_inv := fun k => by fin_cases k <;> rfl,
          right_inv := fun ⟨i, r⟩ => by fin_cases i <;> fin_cases r <;> rfl }
      have hmat : (fun p q : Fin 6 => vecIP (allW p) (allW q)) =
          fun p q => (if p = 0 then phase else 1) * star (if q = 0 then phase else 1) * A (eP p) (eP q) := by
        funext p q; fin_cases p <;> fin_cases q <;> simp [allW, eP, hw_ip]
      rw [hmat]
      have hdiag : Matrix.permanent (fun p q : Fin 6 =>
            (if p = 0 then phase else 1) * star (if q = 0 then phase else 1) * A (eP p) (eP q)) =
          Matrix.permanent (fun p q : Fin 6 => A (eP p) (eP q)) := by
        unfold Matrix.permanent
        refine Finset.sum_congr rfl fun σ _ => ?_
        dsimp only
        have hfac : (∏ p : Fin 6, (if σ p = 0 then phase else 1) * star (if p = 0 then phase else 1) * A (eP (σ p)) (eP p)) =
            (∏ p : Fin 6, (if σ p = 0 then phase else 1)) *
            (∏ p : Fin 6, star (if p = 0 then phase else 1)) *
            (∏ p : Fin 6, A (eP (σ p)) (eP p)) := by
          simp_rw [← Finset.prod_mul_distrib]
        rw [hfac]
        have hp1 : ∏ p : Fin 6, (if σ p = 0 then phase else 1) = phase := by
          rw [Equiv.prod_comp σ (fun q : Fin 6 => if q = 0 then phase else 1)]; simp
        have hp2 : ∏ p : Fin 6, star (if p = 0 then phase else 1) = star phase := by
          rw [Finset.prod_eq_single (0 : Fin 6)]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hp1, hp2, Complex.star_def, Complex.mul_conj, hphase1, Complex.ofReal_one, one_mul]
      rw [hdiag]
      exact (congrArg Complex.re (per_reindex eP A)).symm
    let p1u : Tensor 2 := symProd ![eVec 0, eVec 0] + (t : ℂ) • symProd ![eVec 1, eVec 1]
    let p0 : Tensor 2 := symProd ![w 0 0, w 0 1]
    let aT : Tensor 2 := symProd ![w 1 0, w 1 1]
    let bT : Tensor 2 := symProd ![w 2 0, w 2 1]
    let P : Tensor 4 := symMul22 aT bT
    have hp0_eq : p0 = (s : ℂ) • p1u := by
      simpa only [p0, p1u, w, ↓reduceIte, true_and, Fin.reduceEq, false_and] using hp1_eq
    have hP_eq : P = symProd ![w 1 0, w 1 1, w 2 0, w 2 1] := symMul22_symProd _ _ _ _
    have hQ_eq : symProd allW =
        (s : ℂ) • (mulVec (eVec 0) (mulVec (eVec 0) P) +
                   (t : ℂ) • mulVec (eVec 1) (mulVec (eVec 1) P)) := by
      have hc1 : Fin.cons (w 0 1) ![w 1 0, w 1 1, w 2 0, w 2 1] =
          ![w 0 1, w 1 0, w 1 1, w 2 0, w 2 1] := by funext r; fin_cases r <;> rfl
      have hc0 : Fin.cons (w 0 0) ![w 0 1, w 1 0, w 1 1, w 2 0, w 2 1] = allW := by
        funext r; fin_cases r <;> rfl
      rw [← hc0, ← mulVec_symProd, ← hc1, ← mulVec_symProd, ← hP_eq]
      exact hmul_eq P
    let Q : Tensor 4 → Tensor 6 := fun F =>
      mulVec (eVec 0) (mulVec (eVec 0) F) + (t : ℂ) • mulVec (eVec 1) (mulVec (eVec 1) F)
    let G0 : Matrix (Fin 3) (Fin 3) ℂ := fun i j => tInner (![p1u, aT, bT] i) (![p1u, aT, bT] j)
    have hperG_eq : (Matrix.permanent (blockPermanentMatrix A)).re = s ^ 2 * G0.permanent.re := by
      have hG_entry : ∀ i j : Fin 3,
          blockPermanentMatrix A i j =
            (if i = 0 then (s : ℂ) else 1) * (if j = 0 then (s : ℂ) else 1) *
            (if i = 0 then phase else 1)⁻¹ * (star (if j = 0 then phase else 1))⁻¹ * G0 i j := by
        intro i j
        have hph : ∀ x : ℂ, Complex.normSq x = 1 → x⁻¹ = star x := fun x hx => by
          apply inv_eq_of_mul_eq_one_right
          rw [Complex.star_def, Complex.mul_conj, hx, Complex.ofReal_one]
        unfold blockPermanentMatrix block G0
        rw [show tInner (![p1u, aT, bT] i) (![p1u, aT, bT] j) =
            ((if i = 0 then (s : ℂ) else 1)⁻¹ * (if j = 0 then (s : ℂ) else 1)⁻¹) *
            tInner (symProd ![w i 0, w i 1]) (symProd ![w j 0, w j 1]) by
          have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Fin.reduceEq, ↓reduceIte, inv_one, one_mul, mul_one,
              show symProd ![w 0 0, w 0 1] = (s : ℂ) • p1u from hp0_eq,
              show symProd ![w 1 0, w 1 1] = aT from rfl,
              show symProd ![w 2 0, w 2 1] = bT from rfl,
              tInner_smul_left, tInner_smul_right, Complex.star_def, Complex.conj_ofReal] <;>
            (try field_simp [hsne]) <;>
            (try ring)]
        rw [tInner_symProd]
        have hrow : Matrix.permanent (fun r s' : Fin 2 => vecIP (w i r) (w j s')) =
            (if i = 0 then phase else 1) * star (if j = 0 then phase else 1) *
            Matrix.permanent (fun r s' : Fin 2 => A (i, r) (j, s')) := by
          unfold Matrix.permanent
          rw [show (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
            Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
          fin_cases i <;> fin_cases j <;>
            simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.prod_univ_two,
              Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
              hw_ip, Fin.reduceEq, ↓reduceIte, true_and, false_and,
              and_true, star_one, map_one, one_mul, mul_one, Complex.star_def] <;> ring
        have hmul_rhs :
            (if i = 0 then (s : ℂ) else 1) * (if j = 0 then (s : ℂ) else 1) *
            (if i = 0 then phase else 1)⁻¹ * (star (if j = 0 then phase else 1))⁻¹ *
            ((if i = 0 then (s : ℂ) else 1)⁻¹ * (if j = 0 then (s : ℂ) else 1)⁻¹ *
              ((if i = 0 then phase else 1) * star (if j = 0 then phase else 1) *
                Matrix.permanent (fun r s' : Fin 2 => A (i, r) (j, s')))) =
            Matrix.permanent (fun r s' : Fin 2 => A (i, r) (j, s')) := by
          have hsn : (if i = 0 then (s : ℂ) else 1) ≠ 0 := by
            split_ifs
            · exact Complex.ofReal_ne_zero.mpr hs.ne'
            · exact one_ne_zero
          have hsn' : (if j = 0 then (s : ℂ) else 1) ≠ 0 := by
            split_ifs
            · exact Complex.ofReal_ne_zero.mpr hs.ne'
            · exact one_ne_zero
          have hphn : (if i = 0 then phase else 1) ≠ 0 := by
            split_ifs
            · intro h; simp [h] at hphase1
            · exact one_ne_zero
          have hphn' : star (if j = 0 then phase else 1) ≠ 0 := by
            split_ifs
            · intro h; have := congrArg star h; simp at this; simp [this] at hphase1
            · simp
          field_simp [hsn, hsn', hphn, hphn']
        have hweq : (fun r s => vecIP (![w i 0, w i 1] r) (![w j 0, w j 1] s)) =
            fun r s => vecIP (w i r) (w j s) := by
          funext r s; fin_cases r <;> fin_cases s <;> rfl
        rw [hweq, hrow]; exact hmul_rhs.symm
      have hperm : Matrix.permanent (blockPermanentMatrix A) = (s : ℂ) ^ 2 * G0.permanent := by
        unfold Matrix.permanent
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hterm : ∏ i : Fin 3, blockPermanentMatrix A (σ i) i =
            ∏ i : Fin 3, (if σ i = 0 then (s : ℂ) else 1) * (if i = 0 then (s : ℂ) else 1) *
              (if σ i = 0 then phase else 1)⁻¹ * (star (if i = 0 then phase else 1))⁻¹ * G0 (σ i) i :=
          Finset.prod_congr rfl fun i _ => hG_entry (σ i) i
        rw [hterm]
        have hsc : (∏ i : Fin 3, (if σ i = 0 then (s : ℂ) else 1)) = (s : ℂ) := by
          rw [Equiv.prod_comp σ (fun q : Fin 3 => if q = 0 then (s : ℂ) else 1)]; simp
        have hsc' : (∏ i : Fin 3, (if i = 0 then (s : ℂ) else 1)) = (s : ℂ) := by simp
        have hpc : (∏ i : Fin 3, (if σ i = 0 then phase else 1)⁻¹) = phase⁻¹ := by
          rw [Equiv.prod_comp σ (fun q : Fin 3 => (if q = 0 then phase else 1)⁻¹)]; simp
        have hpc' : (∏ i : Fin 3, (star (if i = 0 then phase else 1))⁻¹) = (star phase)⁻¹ := by
          rw [Finset.prod_eq_single (0 : Fin 3)]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hph : phase⁻¹ * (star phase)⁻¹ = 1 := by
          rw [← _root_.mul_inv_rev, mul_comm, Complex.star_def, Complex.mul_conj, hphase1]; simp
        have hsplit : (∏ i : Fin 3, (if σ i = 0 then (s : ℂ) else 1) * (if i = 0 then (s : ℂ) else 1) *
              (if σ i = 0 then phase else 1)⁻¹ * (star (if i = 0 then phase else 1))⁻¹ * G0 (σ i) i) =
            (∏ i : Fin 3, (if σ i = 0 then (s : ℂ) else 1)) *
            (∏ i : Fin 3, (if i = 0 then (s : ℂ) else 1)) *
            (∏ i : Fin 3, (if σ i = 0 then phase else 1)⁻¹) *
            (∏ i : Fin 3, (star (if i = 0 then phase else 1))⁻¹) *
            (∏ i : Fin 3, G0 (σ i) i) := by simp_rw [← Finset.prod_mul_distrib]
        rw [hsplit, hsc, hsc', hpc, hpc']
        calc (s : ℂ) * (s : ℂ) * phase⁻¹ * (star phase)⁻¹ * ∏ i, G0 (σ i) i
            = (s : ℂ) ^ 2 * (phase⁻¹ * (star phase)⁻¹) * ∏ i, G0 (σ i) i := by ring
          _ = (s : ℂ) ^ 2 * ∏ i, G0 (σ i) i := by rw [hph, mul_one]
      rw [hperm, show (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hcut := cut_ineq_m3 t (symProd_isSym ![w 1 0, w 1 1]) (symProd_isSym ![w 2 0, w 2 1])
    have hperA_s : (Matrix.permanent A).re = s ^ 2 * tNormSq (Q P) := by
      rw [hperA_eq, hQ_eq, tNormSq_smul, Complex.normSq_ofReal]; ring
    have hgap : (Matrix.permanent A).re - (Matrix.permanent (blockPermanentMatrix A)).re ≥
        s ^ 2 * (2 * tNormSq (deriv 0 P) + 2 * t ^ 2 * tNormSq (deriv 1 P)) := by
      rw [hperA_s, hperG_eq]
      have hT2 := tNormSq_nonneg (deriv 0 (deriv 0 P) + (t : ℂ) • deriv 1 (deriv 1 P))
      nlinarith [sq_nonneg s]
    have hnn_gap : 0 ≤ s ^ 2 * (2 * tNormSq (deriv 0 P) + 2 * t ^ 2 * tNormSq (deriv 1 P)) :=
      mul_nonneg (sq_nonneg s) (add_nonneg (mul_nonneg (by norm_num) (tNormSq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) (tNormSq_nonneg _)))
    refine ⟨by linarith, fun hPD heq => ?_⟩
    have hT1_zero : 2 * tNormSq (deriv 0 P) + 2 * t ^ 2 * tNormSq (deriv 1 P) = 0 := by
      have hpos : 0 < s ^ 2 := sq_pos_of_pos hs
      nlinarith [tNormSq_nonneg (deriv 0 P), tNormSq_nonneg (deriv 1 P), sq_nonneg t]
    have hd0_zero : deriv 0 P = 0 :=
      (tNormSq_eq_zero _).mp (by nlinarith [tNormSq_nonneg (deriv 0 P), tNormSq_nonneg (deriv 1 P), sq_nonneg t])
    have hw_nz : ∀ r : Fin 4, ![w 1 0, w 1 1, w 2 0, w 2 1] r ≠ 0 := fun r => by
      have hne_of_pd : ∀ (i : Fin 3) (q : Fin 2), w i q ≠ 0 := fun i q h0 => by
        have hpos := (hPD i).2 (fun x => if x = q then 1 else 0) (by
          intro h; have := congrFun h q; simp at this)
        simp only [block] at hpos
        have hsum : (∑ a : Fin 2, star (if a = q then (1 : ℂ) else 0) *
            ∑ b : Fin 2, A (i, a) (i, b) * (if b = q then 1 else 0)).re = (A (i, q) (i, q)).re := by
          simp
        rw [hsum, ← hv] at hpos
        have hn : vecNormSq (w i q) = vecNormSq (v i q) := by
          rw [← Complex.ofReal_inj, ← vecIP_self, ← vecIP_self, hw_ip]
          by_cases h : i = 0 ∧ q = 0
          · simp only [h, and_self, ↓reduceIte, Complex.star_def, Complex.mul_conj, hphase1,
              Complex.ofReal_one, one_mul, hv]
          · simp only [h, ↓reduceIte, star_one, one_mul, hv]
        have : (vecIP (v i q) (v i q)).re = vecNormSq (v i q) := by rw [vecIP_self, Complex.ofReal_re]
        rw [this, ← hn, h0] at hpos; simp [vecNormSq] at hpos
      fin_cases r <;> exact hne_of_pd _ _
    have hc0 : ∀ r : Fin 4, ![w 1 0, w 1 1, w 2 0, w 2 1] r 0 = 0 :=
      coord_zero_of_deriv_zero _ hw_nz 0 (by rwa [← hP_eq])
    have hc1 : t > 0 → ∀ r : Fin 4, ![w 1 0, w 1 1, w 2 0, w 2 1] r 1 = 0 := fun htpos =>
      coord_zero_of_deriv_zero _ hw_nz 1 (by
        rw [← hP_eq]
        exact (tNormSq_eq_zero _).mp (by nlinarith [tNormSq_nonneg (deriv 0 P), tNormSq_nonneg (deriv 1 P), sq_pos_of_pos htpos]))
    have hc0_w : ∀ (j : Fin 3) (s' : Fin 2), j ≠ 0 → w j s' 0 = 0 := fun j s' hj => by
      fin_cases j <;> fin_cases s'
      · exact absurd rfl hj
      · exact absurd rfl hj
      · exact hc0 0
      · exact hc0 1
      · exact hc0 2
      · exact hc0 3
    have hc1_w : t > 0 → ∀ (j : Fin 3) (s' : Fin 2), j ≠ 0 → w j s' 1 = 0 := fun htpos j s' hj => by
      fin_cases j <;> fin_cases s'
      · exact absurd rfl hj
      · exact absurd rfl hj
      · exact hc1 htpos 0
      · exact hc1 htpos 1
      · exact hc1 htpos 2
      · exact hc1 htpos 3
    have horth : ∀ (r s' : Fin 2) (j : Fin 3), j ≠ 0 → A (0, r) (j, s') = 0 := fun r s' j hj => by
      have hip := hw_ip 0 j r s'
      have hzero : vecIP (w 0 r) (w j s') = 0 := by
        unfold vecIP
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk0 : k = 0
        · subst hk0; rw [hc0_w j s' hj, star_zero, mul_zero]
        · by_cases hk1 : k = 1
          · subst hk1
            rcases ht0.lt_or_eq with htpos | hteq
            · rw [hc1_w htpos j s' hj, star_zero, mul_zero]
            · have hz := hsupp0 hteq.symm 1 hk0
              fin_cases r
              · exact mul_eq_zero_of_left hz.1 _
              · exact mul_eq_zero_of_left hz.2 _
          · have hz := hsupp01 k hk0 hk1
            fin_cases r
            · exact mul_eq_zero_of_left hz.1 _
            · exact mul_eq_zero_of_left hz.2 _
      rw [hzero] at hip
      fin_cases r
      · simp only [true_and, and_true, hj, false_and, ↓reduceIte, star_one, mul_one] at hip
        have hph_ne : phase ≠ 0 := fun h => by simp [h] at hphase1
        exact (mul_eq_zero.mp hip.symm).resolve_left hph_ne
      · simp only [Fin.mk_one, true_and, and_true, hj, false_and, Fin.reduceEq, ↓reduceIte,
          star_one, one_mul] at hip
        exact hip.symm
    intro j hj
    constructor
    · funext r s'; exact horth r s' j hj
    · funext r s'
      change A (j, r) (0, s') = 0
      rw [← hA.1.apply (j, r) (0, s'), horth s' r j hj, star_zero]

private lemma marcus32_of_blockDiag (A : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
    (hbd : ∀ i j : Fin 3, i ≠ j → block A i j = 0) :
    Matrix.permanent A = Matrix.permanent (blockPermanentMatrix A) := by
  have hdiag : ∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, A (i, r) (j, s) = 0 := fun i j hij r s =>
    congrFun (congrFun (hbd i j hij) r) s
  have hG_bd : ∀ i j : Fin 3, i ≠ j → blockPermanentMatrix A i j = 0 := fun i j hij => by
    unfold blockPermanentMatrix Matrix.permanent
    exact Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
      (hdiag i j hij (σ 0) 0)
  have hperG : Matrix.permanent (blockPermanentMatrix A) =
      ∏ i : Fin 3, Matrix.permanent (block A i i) := by
    unfold Matrix.permanent
    rw [Finset.sum_eq_single (1 : Perm (Fin 3))]
    · rfl
    · intro σ _ hne
      have hex : ∃ i : Fin 3, σ i ≠ i := by
        by_contra h; push_neg at h; exact hne (Equiv.ext h)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hG_bd (σ i) i hi)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hperG]
  unfold Matrix.permanent
  have hfilt : ∑ σ : Perm (Fin 3 × Fin 2), ∏ p : Fin 3 × Fin 2, A (σ p) p =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 3 × Fin 2) => ∀ p : Fin 3 × Fin 2, (σ p).1 = p.1),
        ∏ p : Fin 3 × Fin 2, A (σ p) p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Perm (Fin 3 × Fin 2) => ∀ p : Fin 3 × Fin 2, (σ p).1 = p.1)]
    have hz : ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin 3 × Fin 2) => ¬ ∀ p, (σ p).1 = p.1),
        ∏ p : Fin 3 × Fin 2, A (σ p) p = 0 := by
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hnot := (Finset.mem_filter.mp hσ).2; push_neg at hnot
      obtain ⟨p, hp⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ p) (hdiag (σ p).1 p.1 hp (σ p).2 p.2)
    rw [hz, add_zero]
  rw [hfilt, Fintype.prod_sum]
  refine Finset.sum_bij (fun τ _ =>
    { toFun := fun ⟨i, r⟩ => (i, τ i r),
      invFun := fun ⟨i, r⟩ => (i, (τ i).symm r),
      left_inv := fun ⟨i, r⟩ => by simp,
      right_inv := fun ⟨i, r⟩ => by simp }) ?_ ?_ ?_ ?_ |>.symm
  · intro τ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  · intro τ₁ _ τ₂ _ h; funext i; ext r
    exact congrArg (fun σ : Perm (Fin 3 × Fin 2) => (σ (i, r)).2.val) h
  · intro σ hσ
    have hfst := (Finset.mem_filter.mp hσ).2
    let τ : Fin 3 → Perm (Fin 2) := fun i =>
      { toFun := fun r => (σ (i, r)).2,
        invFun := fun r => (σ.symm (i, r)).2,
        left_inv := fun r => by
          dsimp only
          have : (σ (i, r)).1 = i := hfst (i, r)
          have hpair : σ (i, r) = (i, (σ (i, r)).2) := Prod.ext this rfl
          rw [← hpair, σ.symm_apply_apply],
        right_inv := fun r => by
          dsimp only
          have h1 : (σ (σ.symm (i, r))).1 = (σ.symm (i, r)).1 := hfst _
          rw [σ.apply_symm_apply] at h1
          have hpair : σ.symm (i, r) = (i, (σ.symm (i, r)).2) := Prod.ext h1.symm rfl
          rw [← hpair, σ.apply_symm_apply] }
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext ⟨i, r⟩ <;> simp [τ, hfst (i, r)]
  · intro τ _
    rw [Fintype.prod_prod_type]
    rfl

private lemma marcus32 (A : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) (hA : IsHermitianPSD A) :
    (Matrix.permanent A).re ≥ (Matrix.permanent (blockPermanentMatrix A)).re ∧
    ((∀ i : Fin 3, IsHermitianPD (block A i i)) →
      ((Matrix.permanent A).re = (Matrix.permanent (blockPermanentMatrix A)).re ↔
        ∀ i j : Fin 3, i ≠ j → block A i j = 0)) := by
  have h0 := marcus32_block0_orth A hA
  refine ⟨h0.1, fun hPD => ⟨fun heq => ?_, fun hbd => congrArg Complex.re (marcus32_of_blockDiag A hbd)⟩⟩
  have h0z := h0.2 hPD heq
  -- Swap blocks 0 and 1 to deduce block A 1 2 = 0 and block A 2 1 = 0!
  let π : Perm (Fin 3) := Equiv.swap 0 1
  let e : (Fin 3 × Fin 2) ≃ (Fin 3 × Fin 2) := Equiv.prodCongr π (Equiv.refl (Fin 2))
  let B : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ := A.submatrix e e
  have hB : IsHermitianPSD B := by
    refine ⟨?_, fun x => ?_⟩
    · ext p q; simp only [B, Matrix.conjTranspose_apply, Matrix.submatrix_apply, hA.1.apply]
    · have hx := hA.2 (x ∘ e.symm)
      have heq : (∑ p : Fin 3 × Fin 2, star (x p) * ∑ q : Fin 3 × Fin 2, B p q * x q) =
          (∑ p : Fin 3 × Fin 2, star ((x ∘ e.symm) p) * ∑ q : Fin 3 × Fin 2, A p q * (x ∘ e.symm) q) := by
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [Function.comp_apply, B, Matrix.submatrix_apply]
        rw [e.apply_symm_apply]
        congr 1
        rw [← Equiv.sum_comp e.symm]
        exact Finset.sum_congr rfl fun q _ => by
          change A p (e (e.symm q)) * x (e.symm q) = A p q * x (e.symm q)
          rw [e.apply_symm_apply]
      rw [heq]; exact hx
  have hB_PD : ∀ i : Fin 3, IsHermitianPD (block B i i) := fun i => hPD (π i)
  have hperB : Matrix.permanent B = Matrix.permanent A := per_reindex e A
  have hGB : blockPermanentMatrix B = (blockPermanentMatrix A).submatrix π π := rfl
  have hperGB : Matrix.permanent (blockPermanentMatrix B) = Matrix.permanent (blockPermanentMatrix A) := by
    rw [hGB, per_reindex]
  have h1z := (marcus32_block0_orth B hB).2 hB_PD (by rw [hperB, hperGB]; exact heq) 2 (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (h0z 1 (by decide)).1
  · exact (h0z 2 (by decide)).1
  · exact (h0z 1 (by decide)).2
  · exact absurd rfl hij
  · exact h1z.1
  · exact (h0z 2 (by decide)).2
  · exact h1z.2
  · exact absurd rfl hij

end Helpers

theorem main : H1 → H2 → OMA.R_minc_marcus_block_permanent_inequality_R1.H2 := by
  intro h1 h2 m k hm hk A hA
  by_cases h32 : m = 3 ∧ k = 2
  · rcases h32 with ⟨rfl, rfl⟩; exact marcus32 A hA
  by_cases h42 : m = 4 ∧ k = 2
  · rcases h42 with ⟨rfl, rfl⟩; exact h1 A hA
  exact h2 m k hm hk h32 h42 A hA

end OMA.R_minc_marcus_block_permanent_inequality_R1_H2_R1
