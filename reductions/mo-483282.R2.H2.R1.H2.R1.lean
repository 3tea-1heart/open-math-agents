import OMAReductions.R_mo_483282_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_483282_R2_H2_R1_H2_R1

open OMA.S_mo_483282 (Point Coefficients partialAt christoffel IndexOne)
open Set Filter
open scoped ContDiff BigOperators Topology Matrix

/--
Open step H1: purely real-analytic local Cauchy-Kovalevskaya existence for the
tangential Gaussian-normal Ricci system with analytic initial data `flat5` and
`2 * boostedQ a t` on `x 4 = 0`.

Why H1 is strictly easier than the target:
The target requires a non-analytic smooth 5D vacuum metric that is flat on
`x 1 < 0`, has Lorentz signature `IndexOne 4`, and matches non-analytic
`expNegInvGlue` data on `x 4 = 0`. Here H2 (proved: contracted second Bianchi
identity and Ricci symmetry), main (proved: Gauss-Codazzi initial verification
and analytic constraint propagation to full Ricci flatness), and H3 (proved:
Hadamard factorization, diagonal null-boost invariance, analytic uniqueness,
`expNegInvGlue` smooth gluing, and Sylvester `IndexOne 4` perturbation) eliminate
all non-analytic gluing, Lorentz signature, null boosts, and normal Ricci
constraints. H1 asks only for standard real-analytic Cauchy-Kovalevskaya
existence for the tangential 4x4 evolution equations near the origin.
-/
def H1 : Prop :=
  let flat : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  let ric (g : Coefficients 5) (x : Point 5) (i j : Fin 5) : ℝ :=
    ∑ k, (partialAt (fun y => christoffel g y k i j) x k -
      partialAt (fun y => christoffel g y k k j) x i +
      ∑ l, (christoffel g x k k l * christoffel g x l i j -
        christoffel g x k i l * christoffel g x l k j))
  let q (a t : ℝ) (p : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
    let f₀ : ℝ → ℝ := fun u => a * Real.exp (u / (1 + t * u))
    let f₁ := deriv f₀
    let f₂ := deriv f₁
    let f₃ := deriv f₂
    !![f₀ (p 1), 0, -p 2 * f₁ (p 1), 0;
       0, 0, 0, -(p 2)^2 * p 3 * f₃ (p 1) / 2;
       -p 2 * f₁ (p 1), 0, 0, 0;
       0, -(p 2)^2 * p 3 * f₃ (p 1) / 2, 0, -(p 2)^2 * f₂ (p 1) / 2]
  ∃ (ε : ℝ) (_ : 0 < ε) (G : ℝ → ℝ → Coefficients 5),
    (∀ i j, AnalyticOnNhd ℝ (fun p : (ℝ × ℝ) × Point 5 => G p.1.1 p.1.2 p.2 i j)
      ((Metric.ball 0 ε ×ˢ Metric.ball 0 ε) ×ˢ Metric.ball 0 ε)) ∧
    ∀ a ∈ Metric.ball (0 : ℝ) ε, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      (∀ x ∈ Metric.ball (0 : Point 5) ε, (G a t x).IsSymm) ∧
      (∀ x ∈ Metric.ball (0 : Point 5) ε, G a t x 4 4 = 1 ∧ ∀ i : Fin 4, G a t x i.castSucc 4 = 0) ∧
      (∀ x ∈ Metric.ball (0 : Point 5) ε, ∀ i j, partialAt (fun y => G a t y i j) x 0 = 0) ∧
      (∀ x ∈ Metric.ball (0 : Point 5) ε, ∀ i j : Fin 4, ric (G a t) x i.castSucc j.castSucc = 0) ∧
      ∀ x ∈ Metric.ball (0 : Point 5) ε, x 4 = 0 →
        G a t x = flat ∧
        ∀ i j : Fin 4, partialAt (fun y => G a t y i.castSucc j.castSucc) x 4 =
          2 * q a t (fun k => x k.castSucc) i j

/-- Proved step H2: symmetry of the Ricci tensor and the contracted second Bianchi
identity for any smooth symmetric nondegenerate metric on an open set in `ℝ^n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Ω : Set (Point n)) (g : Coefficients n),
    let ric (x : Point n) (i j : Fin n) : ℝ :=
      ∑ k, (partialAt (fun y => christoffel g y k i j) x k -
        partialAt (fun y => christoffel g y k k j) x i +
        ∑ l, (christoffel g x k k l * christoffel g x l i j -
          christoffel g x k i l * christoffel g x l k j))
    let E (x : Point n) (i j : Fin n) : ℝ :=
      ric x i j - (∑ a, ∑ b, (g x)⁻¹ a b * ric x a b) * g x i j / 2
    IsOpen Ω →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω) →
    (∀ x ∈ Ω, (g x).IsSymm) →
    (∀ x ∈ Ω, IsUnit (g x).det) →
    (∀ x ∈ Ω, ∀ i j, ric x i j = ric x j i) ∧
    ∀ x ∈ Ω, ∀ c : Fin n,
      (∑ a, ∑ b, (g x)⁻¹ a b *
        (partialAt (fun y => E y b c) x a -
          ∑ d, christoffel g x d a b * E x d c -
          ∑ d, christoffel g x d a c * E x b d)) = 0

/-- Proved step H3: from a real-analytic Gaussian-normal Ricci-flat family
matching the boosted initial data, Hadamard factorization, null-boost gluing with
`expNegInvGlue`, analytic uniqueness, and Sylvester perturbation yield a smooth
Ricci-flat Lorentzian metric on a ball matching the `expNegInvGlue` data. -/
def H3 : Prop :=
  let flat : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  let ric (g : Coefficients 5) (x : Point 5) (i j : Fin 5) : ℝ :=
    let Γ := christoffel g
    ∑ k, (partialAt (fun y => Γ y k i j) x k - partialAt (fun y => Γ y k k j) x i +
      ∑ l, (Γ x k k l * Γ x l i j - Γ x k i l * Γ x l k j))
  let mkQ (f₀ : ℝ → ℝ) (p : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
    let f₁ := deriv f₀; let f₂ := deriv f₁; let f₃ := deriv f₂
    !![f₀ (p 1), 0, -p 2 * f₁ (p 1), 0;
       0, 0, 0, -(p 2)^2 * p 3 * f₃ (p 1) / 2;
       -p 2 * f₁ (p 1), 0, 0, 0;
       0, -(p 2)^2 * p 3 * f₃ (p 1) / 2, 0, -(p 2)^2 * f₂ (p 1) / 2]
  (∃ (ε : ℝ) (_ : 0 < ε) (G : ℝ → ℝ → Coefficients 5),
    let I := Metric.ball (0 : ℝ) ε; let E := Metric.ball (0 : Point 5) ε
    (∀ i j, AnalyticOnNhd ℝ (fun p : (ℝ × ℝ) × Point 5 => G p.1.1 p.1.2 p.2 i j) ((I ×ˢ I) ×ˢ E)) ∧
    ∀ a ∈ I, ∀ t ∈ I,
      (∀ x ∈ E, (G a t x).IsSymm) ∧
      (∀ x ∈ E, G a t x 4 4 = 1 ∧ ∀ i : Fin 4, G a t x i.castSucc 4 = 0) ∧
      (∀ x ∈ E, ∀ i j, partialAt (fun y => G a t y i j) x 0 = 0) ∧
      (∀ x ∈ E, ∀ i j, ric (G a t) x i j = 0) ∧
      ∀ x ∈ E, x 4 = 0 →
        G a t x = flat ∧
        ∀ i j : Fin 4, partialAt (fun y => G a t y i.castSucc j.castSucc) x 4 =
          2 * mkQ (fun u => a * Real.exp (u / (1 + t * u))) (fun k => x k.castSucc) i j) →
  ∃ (r : ℝ) (_ : 0 < r) (g : Coefficients 5),
    let B := Metric.ball (0 : Point 5) r
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) B) ∧
    (∀ x ∈ B, IndexOne 4 (g x)) ∧
    (∀ x ∈ B, ∀ i j, partialAt (fun y => g y i j) x 0 = 0) ∧
    (∀ x ∈ B, ∀ i j, ric g x i j = 0) ∧
    (∀ x ∈ B, x 1 < 0 → g x = flat) ∧
    ∀ x ∈ B, x 4 = 0 →
      g x = flat ∧
      ∀ i j : Fin 4, partialAt (fun y => g y i.castSucc j.castSucc) x 4 =
        2 * mkQ expNegInvGlue (fun k => x k.castSucc) i j

section

private def flat5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 0, 0, 0;
     1, 0, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

private noncomputable def ricci {n : ℕ} (g : Coefficients n) (x : Point n) (i j : Fin n) : ℝ :=
  ∑ k, (partialAt (fun y => christoffel g y k i j) x k -
    partialAt (fun y => christoffel g y k k j) x i +
    ∑ l, (christoffel g x k k l * christoffel g x l i j -
      christoffel g x k i l * christoffel g x l k j))

private noncomputable def scalarCurv {n : ℕ} (g : Coefficients n) (x : Point n) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * ricci g x a b

private noncomputable def einstein {n : ℕ} (g : Coefficients n) (x : Point n) (i j : Fin n) : ℝ :=
  ricci g x i j - scalarCurv g x * g x i j / 2

private noncomputable def boostedProfile (a t u : ℝ) : ℝ :=
  a * Real.exp (u / (1 + t * u))

private noncomputable def boostedQ (a t : ℝ) (p : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let f₀ : ℝ → ℝ := boostedProfile a t
  let f₁ : ℝ → ℝ := deriv f₀
  let f₂ : ℝ → ℝ := deriv f₁
  let f₃ : ℝ → ℝ := deriv f₂
  !![f₀ (p 1), 0, -p 2 * f₁ (p 1), 0;
     0, 0, 0, -(p 2)^2 * p 3 * f₃ (p 1) / 2;
     -p 2 * f₁ (p 1), 0, 0, 0;
     0, -(p 2)^2 * p 3 * f₃ (p 1) / 2, 0, -(p 2)^2 * f₂ (p 1) / 2]

-- Private helpers for Gauss-Codazzi initial verification and Bianchi propagation

private def snoc5 (y : Point 4) (w : ℝ) : Point 5 :=
  fun i => Fin.lastCases w y i

private lemma snoc5_castSucc (y : Point 4) (w : ℝ) (i : Fin 4) :
    snoc5 y w i.castSucc = y i := by simp [snoc5]

private lemma snoc5_last (y : Point 4) (w : ℝ) :
    snoc5 y w 4 = w := by
  change Fin.lastCases w y (Fin.last 4) = w
  exact Fin.lastCases_last

private lemma snoc5_last' (y : Point 4) (w : ℝ) :
    snoc5 y w (Fin.last 4) = w := Fin.lastCases_last

private lemma snoc5_mem_ball {ε : ℝ} {y : Point 4} {w : ℝ}
    (hy : y ∈ Metric.ball (0 : Point 4) ε) (hw : |w| < ε) :
    snoc5 y w ∈ Metric.ball (0 : Point 5) ε := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hw
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] at hy ⊢
  intro i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snoc5_last] using hw
  · simpa [snoc5_castSucc] using hy j

private lemma partialAt_add_aux {n : ℕ} {f₁ f₂ : Point n → ℝ} {x : Point n} {i : Fin n}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialAt (fun y => f₁ y + f₂ y) x i = partialAt f₁ x i + partialAt f₂ x i := by
  unfold partialAt
  have h := (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  change fderiv ℝ (f₁ + f₂) x (Pi.single i 1) = _; rw [h]; rfl

private lemma partialAt_sub_aux {n : ℕ} {f₁ f₂ : Point n → ℝ} {x : Point n} {i : Fin n}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialAt (fun y => f₁ y - f₂ y) x i = partialAt f₁ x i - partialAt f₂ x i := by
  unfold partialAt
  have h := (h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv
  change fderiv ℝ (f₁ - f₂) x (Pi.single i 1) = _; rw [h]; rfl

private lemma partialAt_mul_aux {n : ℕ} {f₁ f₂ : Point n → ℝ} {x : Point n} {i : Fin n}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialAt (fun y => f₁ y * f₂ y) x i =
      partialAt f₁ x i * f₂ x + f₁ x * partialAt f₂ x i := by
  unfold partialAt
  have h := (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  change fderiv ℝ (f₁ * f₂) x (Pi.single i 1) = _; rw [h]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma partialAt_sum_aux {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Point n → ℝ)
    {x : Point n} {i : Fin n} (h : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    partialAt (fun y => ∑ a ∈ s, f a y) x i = ∑ a ∈ s, partialAt (f a) x i := by
  classical
  induction s using Finset.induction with
  | empty => simp [partialAt]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [partialAt_add_aux (h a (Finset.mem_insert_self _ _))
      (DifferentiableAt.fun_sum fun b hb => h b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb => h b (Finset.mem_insert_of_mem hb))]

private lemma contDiffOn_partialAt_aux {n : ℕ} {Ω : Set (Point n)} {f : Point n → ℝ} {i : Fin n}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fun y => partialAt f y i) Ω := by
  intro x hx; unfold partialAt
  have h1 := (hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x h1).contDiffWithinAt

private lemma partialAt_comm_aux {n : ℕ} {f : Point n → ℝ} {x : Point n} {i j : Fin n}
    (hf : ContDiffAt ℝ ∞ f x) :
    partialAt (fun y => partialAt f y j) x i = partialAt (fun y => partialAt f y i) x j := by
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have h1 : ∀ a b : Fin n, partialAt (fun y => partialAt f y b) x a =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b; unfold partialAt
    let ev : (Point n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hcomp := (ev.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (Pi.single a 1) = _; rw [hcomp]; rfl
  rw [h1 i j, h1 j i]; exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

private lemma hasDerivAt_snoc (y : Point 4) (w : ℝ) :
    HasDerivAt (fun t : ℝ => snoc5 y t) (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) w := by
  rw [hasDerivAt_pi]; intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have heq : (fun t : ℝ => snoc5 y t (Fin.last 4)) = id := by ext t; exact snoc5_last' y t
    have hs : (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) (Fin.last 4) = 1 := by
      simp [Pi.single_apply]
    rw [heq, hs]; exact hasDerivAt_id w
  · have heq : (fun t : ℝ => snoc5 y t j.castSucc) = fun _ => y j := by ext t; exact snoc5_castSucc y t j
    have hne : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
    have hs : (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) j.castSucc = 0 := by
      simp [Pi.single_apply, hne]
    rw [heq, hs]; exact hasDerivAt_const w (y j)

private lemma hasFDerivAt_snoc_left (w : ℝ) (y : Point 4) :
    HasFDerivAt (fun z : Point 4 => snoc5 z w)
      (ContinuousLinearMap.pi fun i => Fin.lastCases (0 : Point 4 →L[ℝ] ℝ)
        (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) i) y := by
  rw [hasFDerivAt_pi]; intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have heq : (fun z : Point 4 => snoc5 z w (Fin.last 4)) = fun _ => w := by ext z; exact snoc5_last' z w
    rw [heq, Fin.lastCases_last]; exact hasFDerivAt_const w y
  · have heq : (fun z : Point 4 => snoc5 z w j.castSucc) = fun z => z j := by ext z; exact snoc5_castSucc z w j
    rw [heq, Fin.lastCases_castSucc]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt

private lemma partialAt_four_eq_deriv {f : Point 5 → ℝ} {y : Point 4} {w : ℝ}
    (hf : DifferentiableAt ℝ f (snoc5 y w)) :
    partialAt f (snoc5 y w) 4 = deriv (fun t => f (snoc5 y t)) w := by
  unfold partialAt
  exact (hf.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_snoc y w)).deriv.symm

private lemma partialAt_castSucc_eq_snoc {f : Point 5 → ℝ} {y : Point 4} {w : ℝ}
    (hf : DifferentiableAt ℝ f (snoc5 y w)) (c : Fin 4) :
    partialAt f (snoc5 y w) c.castSucc = partialAt (fun z => f (snoc5 z w)) y c := by
  unfold partialAt
  have hcomp := (hf.hasFDerivAt.comp y (hasFDerivAt_snoc_left w y)).fderiv
  change _ = fderiv ℝ (f ∘ fun z => snoc5 z w) y (Pi.single c 1)
  rw [hcomp]
  have hv : (ContinuousLinearMap.pi fun i => Fin.lastCases (0 : Point 4 →L[ℝ] ℝ)
        (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) i)
      (Pi.single (M := fun _ : Fin 4 => ℝ) c 1) = Pi.single (M := fun _ : Fin 5 => ℝ) c.castSucc (1 : ℝ) := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [ContinuousLinearMap.pi_apply, Fin.lastCases_last, ContinuousLinearMap.zero_apply,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last c).symm]
    · simp only [ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc,
        ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.castSucc_inj]
  simp [hv]

private lemma gn_inv_last {M : Matrix (Fin 5) (Fin 5) ℝ} (hsym : M.IsSymm) (hdet : IsUnit M.det)
    (h44 : M 4 4 = 1) (h4i : ∀ i : Fin 4, M i.castSucc 4 = 0) :
    M⁻¹ 4 4 = 1 ∧ (∀ i : Fin 4, M⁻¹ 4 i.castSucc = 0) ∧ (∀ i : Fin 4, M⁻¹ i.castSucc 4 = 0) := by
  have hrow : ∀ i : Fin 4, M 4 i.castSucc = 0 := by
    intro i; rw [← hsym.apply 4 i.castSucc]; exact h4i i
  have hmul := Matrix.mul_nonsing_inv M hdet
  have h4 : ∀ j : Fin 5, M⁻¹ 4 j = if 4 = j then 1 else 0 := by
    intro j
    have h := congrFun (congrFun hmul 4) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Fin.sum_univ_castSucc] at h
    have hsum0 : ∑ i : Fin 4, M 4 i.castSucc * M⁻¹ i.castSucc j = 0 := by
      apply Finset.sum_eq_zero; intro i _; simp [hrow i]
    rw [hsum0, zero_add] at h
    change M 4 4 * M⁻¹ 4 j = _ at h
    rw [h44, one_mul] at h; exact h
  have hsym_inv : (M⁻¹).IsSymm := by
    change (M⁻¹)ᵀ = M⁻¹; rw [Matrix.transpose_nonsing_inv, hsym.eq]
  refine ⟨by simpa using h4 4, fun i => ?_, fun i => ?_⟩
  · have hne : (4 : Fin 5) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simpa [hne] using h4 i.castSucc
  · rw [← hsym_inv.apply i.castSucc 4]
    have hne : (4 : Fin 5) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simpa [hne] using h4 i.castSucc

private lemma flat5_inv : flat5⁻¹ = flat5 := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [flat5, Matrix.mul_apply, Fin.sum_univ_five]

private lemma boostedQ_constraints {a t : ℝ} (ht : |t| < 1 / 2) {y : Point 4} (hy : |y 1| < 1 / 2) :
    let q := boostedQ a t
    let raised (p : Point 4) (i j : Fin 4) : ℝ := q p (![1, 0, 2, 3] i) j
    let tr (p : Point 4) : ℝ := ∑ i, raised p i i
    (tr y) ^ 2 = ∑ i, ∑ j, raised y i j * raised y j i ∧
    ∀ j : Fin 4, (∑ i : Fin 4, partialAt (fun z => raised z i j) y i) = partialAt tr y j := by
  have hden_open : IsOpen {u : ℝ | 1 + t * u ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have hmem : y 1 ∈ {u : ℝ | 1 + t * u ≠ 0} := by
    change 1 + t * y 1 ≠ 0
    have h1 : |t * y 1| < 1 / 4 := by
      rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg (y 1)]
    linarith [(abs_lt.mp h1).1]
  have hf₀_cd : ContDiffOn ℝ 4 (boostedProfile a t) {u : ℝ | 1 + t * u ≠ 0} := by
    intro u hu
    exact (contDiffAt_const.mul (contDiffAt_id.div
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hu).exp).contDiffWithinAt
  have hf₁_cd : ContDiffOn ℝ 3 (deriv (boostedProfile a t)) {u : ℝ | 1 + t * u ≠ 0} :=
    hf₀_cd.deriv_of_isOpen hden_open (m := 3) (by norm_num)
  have hf₂_cd : ContDiffOn ℝ 2 (deriv (deriv (boostedProfile a t))) {u : ℝ | 1 + t * u ≠ 0} :=
    hf₁_cd.deriv_of_isOpen hden_open (m := 2) (by norm_num)
  have hf₃_cd : ContDiffOn ℝ 1 (deriv (deriv (deriv (boostedProfile a t)))) {u : ℝ | 1 + t * u ≠ 0} :=
    hf₂_cd.deriv_of_isOpen hden_open (m := 1) (by norm_num)
  have hd0 : DifferentiableAt ℝ (boostedProfile a t) (y 1) :=
    (hf₀_cd.contDiffAt (hden_open.mem_nhds hmem)).differentiableAt (by norm_num)
  have hd1 : DifferentiableAt ℝ (deriv (boostedProfile a t)) (y 1) :=
    (hf₁_cd.contDiffAt (hden_open.mem_nhds hmem)).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv (deriv (boostedProfile a t))) (y 1) :=
    (hf₂_cd.contDiffAt (hden_open.mem_nhds hmem)).differentiableAt (by norm_num)
  have hd3 : DifferentiableAt ℝ (deriv (deriv (deriv (boostedProfile a t)))) (y 1) :=
    (hf₃_cd.contDiffAt (hden_open.mem_nhds hmem)).differentiableAt (by norm_num)
  have hp_coord : ∀ (k i : Fin 4), partialAt (fun z : Point 4 => z k) y i = if i = k then 1 else 0 := by
    intro k i; unfold partialAt
    let L : Point 4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k
    change fderiv ℝ L y (Pi.single i 1) = _
    rw [L.hasFDerivAt.fderiv]
    simp [L, Pi.single_apply, eq_comm]
  have hp_comp1 : ∀ {φ : ℝ → ℝ}, DifferentiableAt ℝ φ (y 1) → ∀ i : Fin 4,
      partialAt (fun z : Point 4 => φ (z 1)) y i = if i = 1 then deriv φ (y 1) else 0 := by
    intro φ hφ i; unfold partialAt
    let L : Point 4 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1
    have hc := hφ.hasDerivAt.hasFDerivAt.comp y L.hasFDerivAt
    change fderiv ℝ (φ ∘ L) y (Pi.single i 1) = _
    rw [hc.fderiv]; simp [L, Pi.single_apply, eq_comm]
  constructor
  · simp [boostedQ, Fin.sum_univ_four]; ring
  · intro j
    have hdiff_c : ∀ k : Fin 4, DifferentiableAt ℝ (fun z : Point 4 => z k) y := fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).differentiableAt
    have hdiff_f : ∀ {φ : ℝ → ℝ}, DifferentiableAt ℝ φ (y 1) →
        DifferentiableAt ℝ (fun z : Point 4 => φ (z 1)) y := fun hφ => hφ.comp y (hdiff_c 1)
    have hp_neg : ∀ {φ : Point 4 → ℝ} {i : Fin 4}, DifferentiableAt ℝ φ y →
        partialAt (fun z => -φ z) y i = -partialAt φ y i := by
      intro φ i hφ; unfold partialAt
      change fderiv ℝ (-φ) y (Pi.single i 1) = _
      rw [hφ.hasFDerivAt.neg.fderiv]; rfl
    have hp_div2 : ∀ {φ : Point 4 → ℝ} {i : Fin 4}, DifferentiableAt ℝ φ y →
        partialAt (fun z => φ z / 2) y i = partialAt φ y i / 2 := by
      intro φ i hφ; simp only [div_eq_mul_inv]
      rw [partialAt_mul_aux hφ (differentiableAt_const _)]; simp [partialAt]
    have hp_sq : ∀ i : Fin 4, partialAt (fun z : Point 4 => (z 2) ^ 2) y i =
        if i = 2 then 2 * y 2 else 0 := by
      intro i; simp_rw [sq]; rw [partialAt_mul_aux (hdiff_c 2) (hdiff_c 2), hp_coord]
      split_ifs <;> ring
    have htr_eq : (fun z : Point 4 => ∑ i : Fin 4, boostedQ a t z (![1, 0, 2, 3] i) i) =
        fun z => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2 := by
      ext z; simp [boostedQ, Fin.sum_univ_four]
    rw [htr_eq, Fin.sum_univ_four]
    have hdiff_sq2 : DifferentiableAt ℝ (fun z : Point 4 => (z 2) ^ 2) y := by
      simpa only [sq] using (hdiff_c 2).fun_mul (hdiff_c 2)
    have hdiff_nsq2 : DifferentiableAt ℝ (fun z : Point 4 => -(z 2) ^ 2) y := hdiff_sq2.fun_neg
    have hdiff_nc2 : DifferentiableAt ℝ (fun z : Point 4 => -(z 2)) y := (hdiff_c 2).fun_neg
    match j with
    | 0 =>
      change partialAt (fun _ : Point 4 => (0 : ℝ)) y 0 +
        partialAt (fun z : Point 4 => boostedProfile a t (z 1)) y 1 +
        partialAt (fun z : Point 4 => -(z 2) * deriv (boostedProfile a t) (z 1)) y 2 +
        partialAt (fun _ : Point 4 => (0 : ℝ)) y 3 =
        partialAt (fun z : Point 4 => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2) y 0
      have hz0 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 0 = 0 := by simp [partialAt]
      have hz3 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 3 = 0 := by simp [partialAt]
      have h1 : partialAt (fun z : Point 4 => boostedProfile a t (z 1)) y 1 = deriv (boostedProfile a t) (y 1) := by
        simpa using hp_comp1 hd0 1
      have h2 : partialAt (fun z : Point 4 => -(z 2) * deriv (boostedProfile a t) (z 1)) y 2 =
          -deriv (boostedProfile a t) (y 1) := by
        rw [partialAt_mul_aux hdiff_nc2 (hdiff_f hd1), hp_neg (hdiff_c 2), hp_coord, hp_comp1 hd1]
        simp
      have hr : partialAt (fun z : Point 4 => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2) y 0 = 0 := by
        rw [hp_div2 (hdiff_sq2.fun_mul (hdiff_f hd2)).fun_neg,
            hp_neg (hdiff_sq2.fun_mul (hdiff_f hd2)),
            partialAt_mul_aux hdiff_sq2 (hdiff_f hd2), hp_sq, hp_comp1 hd2]
        simp
      rw [hz0, h1, h2, hz3, hr]; ring
    | 1 =>
      change partialAt (fun _ : Point 4 => (0 : ℝ)) y 0 +
        partialAt (fun _ : Point 4 => (0 : ℝ)) y 1 +
        partialAt (fun _ : Point 4 => (0 : ℝ)) y 2 +
        partialAt (fun z : Point 4 => -(z 2) ^ 2 * z 3 * deriv (deriv (deriv (boostedProfile a t))) (z 1) / 2) y 3 =
        partialAt (fun z : Point 4 => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2) y 1
      have hz0 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 0 = 0 := by simp [partialAt]
      have hz1 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 1 = 0 := by simp [partialAt]
      have hz2 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 2 = 0 := by simp [partialAt]
      have h3 : partialAt (fun z : Point 4 => -(z 2) ^ 2 * z 3 * deriv (deriv (deriv (boostedProfile a t))) (z 1) / 2) y 3 =
          -(y 2) ^ 2 * deriv (deriv (deriv (boostedProfile a t))) (y 1) / 2 := by
        rw [hp_div2 ((hdiff_nsq2.fun_mul (hdiff_c 3)).fun_mul (hdiff_f hd3)),
            partialAt_mul_aux (hdiff_nsq2.fun_mul (hdiff_c 3)) (hdiff_f hd3),
            partialAt_mul_aux hdiff_nsq2 (hdiff_c 3),
            hp_neg hdiff_sq2, hp_sq, hp_coord, hp_comp1 hd3]
        simp
      have hr : partialAt (fun z : Point 4 => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2) y 1 =
          -(y 2) ^ 2 * deriv (deriv (deriv (boostedProfile a t))) (y 1) / 2 := by
        rw [hp_div2 (hdiff_sq2.fun_mul (hdiff_f hd2)).fun_neg,
            hp_neg (hdiff_sq2.fun_mul (hdiff_f hd2)),
            partialAt_mul_aux hdiff_sq2 (hdiff_f hd2), hp_sq, hp_comp1 hd2]
        simp
      rw [hz0, hz1, hz2, h3, hr]; ring
    | 2 =>
      change partialAt (fun _ : Point 4 => (0 : ℝ)) y 0 +
        partialAt (fun z : Point 4 => -(z 2) * deriv (boostedProfile a t) (z 1)) y 1 +
        partialAt (fun _ : Point 4 => (0 : ℝ)) y 2 +
        partialAt (fun _ : Point 4 => (0 : ℝ)) y 3 =
        partialAt (fun z : Point 4 => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2) y 2
      have hz0 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 0 = 0 := by simp [partialAt]
      have hz2 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 2 = 0 := by simp [partialAt]
      have hz3 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 3 = 0 := by simp [partialAt]
      have h1 : partialAt (fun z : Point 4 => -(z 2) * deriv (boostedProfile a t) (z 1)) y 1 =
          -y 2 * deriv (deriv (boostedProfile a t)) (y 1) := by
        rw [partialAt_mul_aux hdiff_nc2 (hdiff_f hd1), hp_neg (hdiff_c 2), hp_coord, hp_comp1 hd1]
        simp
      have hr : partialAt (fun z : Point 4 => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2) y 2 =
          -y 2 * deriv (deriv (boostedProfile a t)) (y 1) := by
        rw [hp_div2 (hdiff_sq2.fun_mul (hdiff_f hd2)).fun_neg,
            hp_neg (hdiff_sq2.fun_mul (hdiff_f hd2)),
            partialAt_mul_aux hdiff_sq2 (hdiff_f hd2), hp_sq, hp_comp1 hd2]
        simp; ring
      rw [hz0, h1, hz2, hz3, hr]; ring
    | 3 =>
      change partialAt (fun z : Point 4 => -(z 2) ^ 2 * z 3 * deriv (deriv (deriv (boostedProfile a t))) (z 1) / 2) y 0 +
        partialAt (fun _ : Point 4 => (0 : ℝ)) y 1 +
        partialAt (fun _ : Point 4 => (0 : ℝ)) y 2 +
        partialAt (fun z : Point 4 => -(z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1) / 2) y 3 =
        partialAt (fun z : Point 4 => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2) y 3
      have hz1 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 1 = 0 := by simp [partialAt]
      have hz2 : partialAt (fun _ : Point 4 => (0 : ℝ)) y 2 = 0 := by simp [partialAt]
      have h0 : partialAt (fun z : Point 4 => -(z 2) ^ 2 * z 3 * deriv (deriv (deriv (boostedProfile a t))) (z 1) / 2) y 0 = 0 := by
        rw [hp_div2 ((hdiff_nsq2.fun_mul (hdiff_c 3)).fun_mul (hdiff_f hd3)),
            partialAt_mul_aux (hdiff_nsq2.fun_mul (hdiff_c 3)) (hdiff_f hd3),
            partialAt_mul_aux hdiff_nsq2 (hdiff_c 3),
            hp_neg hdiff_sq2, hp_sq, hp_coord, hp_comp1 hd3]
        simp
      have heq3 : (fun z : Point 4 => -(z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1) / 2) =
          fun z => -((z 2) ^ 2 * deriv (deriv (boostedProfile a t)) (z 1)) / 2 := by ext z; ring
      rw [h0, hz1, hz2, heq3]; ring

private lemma contDiffOn_finset_prod_r1 {Ω : Set (Point 5)} {ι : Type*} (s : Finset ι)
    (g : ι → Point 5 → ℝ) (hg : ∀ b ∈ s, ContDiffOn ℝ ∞ (g b) Ω) :
    ContDiffOn ℝ ∞ (fun x => ∏ b ∈ s, g b x) Ω := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiffOn_const
  | @insert c t hc ih =>
    simp_rw [Finset.prod_insert hc]
    exact (hg c (Finset.mem_insert_self _ _)).mul (ih (fun b hb => hg b (Finset.mem_insert_of_mem hb)))

private lemma contDiffOn_inv_r1 {Ω : Set (Point 5)} {g : Coefficients 5}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i j) Ω := by
  have hdet_cd : ContDiffOn ℝ ∞ (fun x => (g x).det) Ω := by
    have h : (fun x => (g x).det) = fun x => ∑ σ : Equiv.Perm (Fin 5),
        (Equiv.Perm.sign σ : ℝ) * ∏ a, g x (σ a) a := by
      ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
    exact contDiffOn_finset_prod_r1 Finset.univ _ (fun a _ => hg (σ a) a)
  have hadj_cd : ContDiffOn ℝ ∞ (fun x => (g x).adjugate i j) Ω := by
    have h : (fun x => (g x).adjugate i j) = fun x => ∑ σ : Equiv.Perm (Fin 5),
        (Equiv.Perm.sign σ : ℝ) * ∏ c, (g x).updateRow j (Pi.single i 1) (σ c) c := by
      ext x; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
    refine contDiffOn_finset_prod_r1 Finset.univ _ (fun c _ => ?_)
    by_cases hc : σ c = j
    · simp [hc, Matrix.updateRow_self]; exact contDiffOn_const
    · simp [Matrix.updateRow_ne hc]; exact hg (σ c) c
  exact ((hdet_cd.inv (fun x hx => (hdet x hx).ne_zero)).mul hadj_cd).congr
    (fun x _ => by simp [Matrix.inv_def, Ring.inverse_eq_inv'])

private lemma contDiffOn_christoffel_r1 {Ω : Set (Point 5)} (hΩ : IsOpen Ω) {g : Coefficients 5}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (l i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => christoffel g x l i j) Ω := by
  unfold christoffel
  refine (ContDiffOn.sum fun k _ => (contDiffOn_inv_r1 hg hdet l k).mul
    (((contDiffOn_partialAt_aux hΩ (hg j k)).add (contDiffOn_partialAt_aux hΩ (hg i k))).sub
      (contDiffOn_partialAt_aux hΩ (hg i j)))).div_const 2

private lemma contDiffOn_ricci_r1 {Ω : Set (Point 5)} (hΩ : IsOpen Ω) {g : Coefficients 5}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x => ricci g x i j) Ω := by
  unfold ricci
  have hΓ := contDiffOn_christoffel_r1 hΩ hg hdet
  apply ContDiffOn.sum; intro k _
  refine ((contDiffOn_partialAt_aux hΩ (hΓ k i j)).sub (contDiffOn_partialAt_aux hΩ (hΓ k k j))).add ?_
  apply ContDiffOn.sum; intro l _
  exact ((hΓ k k l).mul (hΓ l i j)).sub ((hΓ k i l).mul (hΓ l k j))

private lemma analyticOnNhd_inv_r1 {Ω : Set (Point 5)} {g : Coefficients 5}
    (hg : ∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (i j : Fin 5) :
    AnalyticOnNhd ℝ (fun x => (g x)⁻¹ i j) Ω := by
  have hdet_an : AnalyticOnNhd ℝ (fun x => (g x).det) Ω := by
    have h : (fun x => (g x).det) = fun x => ∑ σ : Equiv.Perm (Fin 5),
        (Equiv.Perm.sign σ : ℝ) * ∏ a, g x (σ a) a := by
      ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [h]; apply Finset.analyticOnNhd_fun_sum; intro σ _
    refine analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun a _ => hg (σ a) a)
  have hadj_an : AnalyticOnNhd ℝ (fun x => (g x).adjugate i j) Ω := by
    have h : (fun x => (g x).adjugate i j) = fun x => ∑ σ : Equiv.Perm (Fin 5),
        (Equiv.Perm.sign σ : ℝ) * ∏ c, (g x).updateRow j (Pi.single i 1) (σ c) c := by
      ext x; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [h]; apply Finset.analyticOnNhd_fun_sum; intro σ _
    refine analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod _ fun c _ => ?_)
    by_cases hc : σ c = j
    · simp [hc, Matrix.updateRow_self]; exact analyticOnNhd_const
    · simp [Matrix.updateRow_ne hc]; exact hg (σ c) c
  intro x hx
  have h1 := ((hdet_an x hx).inv (hdet x hx).ne_zero).mul (hadj_an x hx)
  exact h1.congr (Filter.Eventually.of_forall fun y => by simp [Matrix.inv_def, Ring.inverse_eq_inv'])

private lemma analyticOnNhd_partialAt_r1 {Ω : Set (Point 5)} (hΩ : IsOpen Ω) {f : Point 5 → ℝ}
    (hf : AnalyticOnNhd ℝ f Ω) (i : Fin 5) :
    AnalyticOnNhd ℝ (fun y => partialAt f y i) Ω := by
  intro x hx; unfold partialAt
  have h1 : AnalyticAt ℝ (fderiv ℝ f) x := (hf x hx).fderiv
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).analyticAt (fderiv ℝ f x)).comp h1

private lemma analyticOnNhd_ricci_r1 {Ω : Set (Point 5)} (hΩ : IsOpen Ω) {g : Coefficients 5}
    (hg : ∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (i j : Fin 5) :
    AnalyticOnNhd ℝ (fun x => ricci g x i j) Ω := by
  have hΓ : ∀ l a b, AnalyticOnNhd ℝ (fun x => christoffel g x l a b) Ω := by
    intro l a b; unfold christoffel
    refine (Finset.analyticOnNhd_fun_sum _ fun k _ =>
      (analyticOnNhd_inv_r1 hg hdet l k).mul
        (((analyticOnNhd_partialAt_r1 hΩ (hg b k) a).add
          (analyticOnNhd_partialAt_r1 hΩ (hg a k) b)).sub
          (analyticOnNhd_partialAt_r1 hΩ (hg a b) k))).div analyticOnNhd_const (fun _ _ => by norm_num)
  unfold ricci
  apply Finset.analyticOnNhd_fun_sum; intro k _
  refine ((analyticOnNhd_partialAt_r1 hΩ (hΓ k i j) k).sub
    (analyticOnNhd_partialAt_r1 hΩ (hΓ k k j) i)).add ?_
  apply Finset.analyticOnNhd_fun_sum; intro l _
  exact ((hΓ k k l).mul (hΓ l i j)).sub ((hΓ k i l).mul (hΓ l k j))

private lemma contDiffOn_slice_r1 {ε : ℝ} {f : Point 5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ε)) {y : Point 4} (hy : y ∈ Metric.ball (0 : Point 4) ε) :
    ContDiffOn ℝ ∞ (fun w => f (snoc5 y w)) (Metric.ball 0 ε) := by
  have hsnoc : ContDiff ℝ ∞ (fun w : ℝ => snoc5 y w) := by
    apply contDiff_pi.mpr; intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : (fun w : ℝ => snoc5 y w (Fin.last 4)) = id := by ext w; exact snoc5_last' y w
      rw [this]; exact contDiff_id
    · have : (fun w : ℝ => snoc5 y w j.castSucc) = fun _ => y j := by ext w; exact snoc5_castSucc y w j
      rw [this]; exact contDiff_const
  exact hf.comp hsnoc.contDiffOn (fun w hw => snoc5_mem_ball hy (by simpa [Metric.mem_ball] using hw))

private lemma iteratedDeriv_partialAt_four_r1 {ε : ℝ} (hε : 0 < ε) {f : Point 5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ε)) {y : Point 4} (hy : y ∈ Metric.ball (0 : Point 4) ε) (k : ℕ) :
    iteratedDeriv k (fun w => partialAt f (snoc5 y w) 4) 0 =
      iteratedDeriv (k + 1) (fun w => f (snoc5 y w)) 0 := by
  have hev : (fun w => partialAt f (snoc5 y w) 4) =ᶠ[𝓝 (0 : ℝ)] deriv (fun w => f (snoc5 y w)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
    exact partialAt_four_eq_deriv ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds
      (snoc5_mem_ball hy (by simpa [Metric.mem_ball] using hw)))).differentiableAt (by simp))
  rw [hev.iteratedDeriv_eq k, ← iteratedDeriv_succ']

private lemma iteratedDeriv_partialAt_tang_r1 {ε : ℝ} (hε : 0 < ε) (c : Fin 4) :
    ∀ (k : ℕ) {f : Point 5 → ℝ}, ContDiffOn ℝ ∞ f (Metric.ball 0 ε) →
      ∀ y ∈ Metric.ball (0 : Point 4) ε,
        iteratedDeriv k (fun w => partialAt f (snoc5 y w) c.castSucc) 0 =
        partialAt (fun z => iteratedDeriv k (fun w => f (snoc5 z w)) 0) y c := by
  intro k
  induction k with
  | zero =>
    intro f hf y hy; simp only [iteratedDeriv_zero]
    exact partialAt_castSucc_eq_snoc ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds
      (snoc5_mem_ball hy (by simpa using hε)))).differentiableAt (by simp)) c
  | succ k ih =>
    intro f hf y hy
    have hfc := contDiffOn_partialAt_aux Metric.isOpen_ball hf (i := c.castSucc)
    have hf4 := contDiffOn_partialAt_aux Metric.isOpen_ball hf (i := 4)
    rw [← iteratedDeriv_partialAt_four_r1 hε hfc hy k]
    have hcomm_ev : (fun w => partialAt (fun x => partialAt f x c.castSucc) (snoc5 y w) 4) =ᶠ[𝓝 (0 : ℝ)]
        (fun w => partialAt (fun x => partialAt f x 4) (snoc5 y w) c.castSucc) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
      exact partialAt_comm_aux (hf.contDiffAt (Metric.isOpen_ball.mem_nhds
        (snoc5_mem_ball hy (by simpa [Metric.mem_ball] using hw))))
    rw [hcomm_ev.iteratedDeriv_eq k, ih hf4 y hy]
    have hcongr : (fun z => iteratedDeriv k (fun w => partialAt f (snoc5 z w) 4) 0) =ᶠ[𝓝 y]
        (fun z => iteratedDeriv (k + 1) (fun w => f (snoc5 z w)) 0) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      exact iteratedDeriv_partialAt_four_r1 hε hf hz k
    change fderiv ℝ (fun z => iteratedDeriv k (fun w => partialAt f (snoc5 z w) 4) 0) y (Pi.single c 1) =
      fderiv ℝ (fun z => iteratedDeriv (k + 1) (fun w => f (snoc5 z w)) 0) y (Pi.single c 1)
    rw [hcongr.fderiv_eq]

private def ZeroToOrder (ε : ℝ) (N : ℕ) (f : Point 5 → ℝ) : Prop :=
  ∀ k ≤ N, ∀ y ∈ Metric.ball (0 : Point 4) ε, iteratedDeriv k (fun w => f (snoc5 y w)) 0 = 0

private lemma zeroToOrder_add {ε : ℝ} (hε : 0 < ε) {N : ℕ} {f g : Point 5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ε)) (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 ε))
    (hzf : ZeroToOrder ε N f) (hzg : ZeroToOrder ε N g) :
    ZeroToOrder ε N (fun x => f x + g x) := by
  intro k hk y hy
  have h1 := ((contDiffOn_slice_r1 hf hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  have h2 := ((contDiffOn_slice_r1 hg hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  rw [iteratedDeriv_fun_add h1 h2, hzf k hk y hy, hzg k hk y hy, add_zero]

private lemma zeroToOrder_sub {ε : ℝ} (hε : 0 < ε) {N : ℕ} {f g : Point 5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ε)) (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 ε))
    (hzf : ZeroToOrder ε N f) (hzg : ZeroToOrder ε N g) :
    ZeroToOrder ε N (fun x => f x - g x) := by
  intro k hk y hy
  have h1 := ((contDiffOn_slice_r1 hf hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  have h2 := ((contDiffOn_slice_r1 hg hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  rw [iteratedDeriv_fun_sub h1 h2, hzf k hk y hy, hzg k hk y hy, sub_zero]

private lemma zeroToOrder_neg {ε : ℝ} (hε : 0 < ε) {N : ℕ} {f : Point 5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ε)) (hzf : ZeroToOrder ε N f) :
    ZeroToOrder ε N (fun x => -f x) := by
  intro k hk y hy
  rw [iteratedDeriv_fun_neg, hzf k hk y hy, neg_zero]

private lemma zeroToOrder_mul_right {ε : ℝ} (hε : 0 < ε) {N : ℕ} {a f : Point 5 → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Metric.ball 0 ε)) (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ε))
    (hzf : ZeroToOrder ε N f) :
    ZeroToOrder ε N (fun x => a x * f x) := by
  intro k hk y hy
  have h1 := ((contDiffOn_slice_r1 ha hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  have h2 := ((contDiffOn_slice_r1 hf hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).of_le
    (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))
  change iteratedDeriv k ((fun w => a (snoc5 y w)) * (fun w => f (snoc5 y w))) 0 = 0
  rw [iteratedDeriv_mul h1 h2]
  apply Finset.sum_eq_zero; intro i _
  rw [hzf (k - i) ((Nat.sub_le k i).trans hk) y hy, mul_zero]

private lemma zeroToOrder_sum {ε : ℝ} (hε : 0 < ε) {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Point 5 → ℝ)
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) (Metric.ball 0 ε))
    (hz : ∀ i ∈ s, ZeroToOrder ε N (f i)) :
    ZeroToOrder ε N (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => intro k _ y _; simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact zeroToOrder_add hε (hf a (Finset.mem_insert_self _ _))
      (ContDiffOn.sum fun b hb => hf b (Finset.mem_insert_of_mem hb))
      (hz a (Finset.mem_insert_self _ _))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (fun b hb => hz b (Finset.mem_insert_of_mem hb)))

private lemma zeroToOrder_tang {ε : ℝ} (hε : 0 < ε) {N : ℕ} {f : Point 5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ε)) (hzf : ZeroToOrder ε N f) (c : Fin 4) :
    ZeroToOrder ε N (fun x => partialAt f x c.castSucc) := by
  intro k hk y hy
  rw [iteratedDeriv_partialAt_tang_r1 hε c k hf y hy]
  have hcongr : (fun z => iteratedDeriv k (fun w => f (snoc5 z w)) 0) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz; exact hzf k hk z hz
  unfold partialAt; rw [hcongr.fderiv_eq]; simp

end

theorem main : H1 → H2 → H3 → OMA.R_mo_483282_R2_H2_R1.H2 := by
  intro h1 h2 h3 _hc
  obtain ⟨ε, hε, G, hGan, hGprop⟩ := h1
  -- Shrink ε so det (G a t x) ≠ 0 and ε₁ ≤ 1/2
  have hdet_flat5 : flat5.det = -1 := by
    have hperm : flat5 = (Equiv.swap (0 : Fin 5) 1).permMatrix ℝ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flat5, Equiv.Perm.permMatrix, Equiv.swap_apply_def]
    rw [hperm, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]; norm_num
  have hG_det_cont : ContinuousAt (fun p : (ℝ × ℝ) × Point 5 => (G p.1.1 p.1.2 p.2).det) 0 := by
    have hdet_eq : (fun p : (ℝ × ℝ) × Point 5 => (G p.1.1 p.1.2 p.2).det) =
        fun p => ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * ∏ i, G p.1.1 p.1.2 p.2 (σ i) i := by
      ext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    exact tendsto_finset_sum _ fun σ _ => tendsto_const_nhds.mul
      (tendsto_finset_prod _ fun i _ =>
        (hGan (σ i) i 0 ⟨⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩, Metric.mem_ball_self hε⟩).continuousAt)
  have hG00 : G 0 0 0 = flat5 :=
    ((hGprop 0 (Metric.mem_ball_self hε) 0 (Metric.mem_ball_self hε)).2.2.2.2 0 (Metric.mem_ball_self hε) rfl).1
  obtain ⟨ε₀, hε₀_pos, hε₀_det⟩ := Metric.eventually_nhds_iff.mp
    (hG_det_cont.eventually_ne (by change (G 0 0 0).det ≠ 0; rw [hG00, hdet_flat5]; norm_num))
  let ε₁ : ℝ := min (1 / 2) (min ε ε₀)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (lt_min hε hε₀_pos)
  have hε₁_le_half : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε₁_le_ε : ε₁ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_le_ε₀ : ε₁ ≤ ε₀ := (min_le_right _ _).trans (min_le_right _ _)
  -- Apply H3 on ball 0 ε₁ after upgrading tangential Ricci flatness to full Ricci flatness!
  apply h3
  refine ⟨ε₁, hε₁_pos, G, ?_, ?_⟩
  · intro i j
    exact (hGan i j).mono (Set.prod_mono (Set.prod_mono (Metric.ball_subset_ball hε₁_le_ε)
      (Metric.ball_subset_ball hε₁_le_ε)) (Metric.ball_subset_ball hε₁_le_ε))
  · intro a ha t ht
    have ha' : a ∈ Metric.ball (0 : ℝ) ε := Metric.ball_subset_ball hε₁_le_ε ha
    have ht' : t ∈ Metric.ball (0 : ℝ) ε := Metric.ball_subset_ball hε₁_le_ε ht
    have hGp := hGprop a ha' t ht'
    let g : Coefficients 5 := G a t
    have hg_an : ∀ i j, AnalyticOnNhd ℝ (fun x => g x i j) (Metric.ball 0 ε₁) := by
      intro i j x hx
      have hpair : AnalyticAt ℝ (fun w : Point 5 => ((a, t), w)) x := by
        have heq : (fun w : Point 5 => ((a, t), w)) = fun w => ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Point 5) w + ((a, t), 0) := by
          ext w <;> simp
        rw [heq]; exact ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Point 5)).analyticAt x).add analyticAt_const
      exact (hGan i j ((a, t), x) ⟨⟨ha', ht'⟩, Metric.ball_subset_ball hε₁_le_ε hx⟩).comp hpair
    have hg_cd : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 ε₁) := fun i j =>
      ((hg_an i j).contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le (WithTop.coe_le_coe.mpr le_top)
    have hg_sym : ∀ x ∈ Metric.ball (0 : Point 5) ε₁, (g x).IsSymm := fun x hx =>
      hGp.1 x (Metric.ball_subset_ball hε₁_le_ε hx)
    have hg_gn : ∀ x ∈ Metric.ball (0 : Point 5) ε₁, g x 4 4 = 1 ∧ ∀ i : Fin 4, g x i.castSucc 4 = 0 := fun x hx =>
      hGp.2.1 x (Metric.ball_subset_ball hε₁_le_ε hx)
    have hg_det : ∀ x ∈ Metric.ball (0 : Point 5) ε₁, IsUnit (g x).det := by
      intro x hx
      have hm : ((a, t), x) ∈ Metric.ball (0 : (ℝ × ℝ) × Point 5) ε₁ := by
        simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at ha ht hx ⊢
        exact ⟨⟨ha, ht⟩, hx⟩
      exact IsUnit.mk0 _ (hε₀_det (Metric.mem_ball.mp (Metric.ball_subset_ball hε₁_le_ε₀ hm)))
    have hg_ric_tang : ∀ x ∈ Metric.ball (0 : Point 5) ε₁, ∀ i j : Fin 4, ricci g x i.castSucc j.castSucc = 0 :=
      fun x hx i j => hGp.2.2.2.1 x (Metric.ball_subset_ball hε₁_le_ε hx) i j
    have hg_init : ∀ x ∈ Metric.ball (0 : Point 5) ε₁, x 4 = 0 →
        g x = flat5 ∧ ∀ i j : Fin 4,
          partialAt (fun y => g y i.castSucc j.castSucc) x 4 = 2 * boostedQ a t (fun k => x k.castSucc) i j :=
      fun x hx hx4 => hGp.2.2.2.2 x (Metric.ball_subset_ball hε₁_le_ε hx) hx4
    obtain ⟨hric_symm, hbianchi⟩ := h2 5 (Metric.ball 0 ε₁) g Metric.isOpen_ball hg_cd hg_sym hg_det
    change ∀ x ∈ Metric.ball (0 : Point 5) ε₁, ∀ i j, ricci g x i j = ricci g x j i at hric_symm
    change ∀ x ∈ Metric.ball (0 : Point 5) ε₁, ∀ c : Fin 5,
      (∑ a, ∑ b, (g x)⁻¹ a b *
        (partialAt (fun y => einstein g y b c) x a -
          ∑ d, christoffel g x d a b * einstein g x d c -
          ∑ d, christoffel g x d a c * einstein g x b d)) = 0 at hbianchi
    -- Core claim: ricci g x 4 c = 0 on ball 0 ε₁ for all c : Fin 5
    have hric_norm : ∀ x ∈ Metric.ball (0 : Point 5) ε₁, ∀ c : Fin 5, ricci g x 4 c = 0 := by
      -- Step 1: Initial vanishing at w = 0 via Gauss-Codazzi constraints
      have hinit_ric4 : ∀ y ∈ Metric.ball (0 : Point 4) ε₁, ∀ c : Fin 5, ricci g (snoc5 y 0) 4 c = 0 := by
        intro y hy c
        have hx : snoc5 y 0 ∈ Metric.ball (0 : Point 5) ε₁ := snoc5_mem_ball hy (by simpa using hε₁_pos)
        have hgx : g (snoc5 y 0) = flat5 := (hg_init _ hx (snoc5_last y 0)).1
        have hginvx : (g (snoc5 y 0))⁻¹ = flat5 := by rw [hgx, flat5_inv]
        have hgx_d4 : ∀ i j : Fin 4, partialAt (fun z => g z i.castSucc j.castSucc) (snoc5 y 0) 4 =
            2 * boostedQ a t y i j := by
          intro i j
          have h := (hg_init _ hx (snoc5_last y 0)).2 i j
          have hy_eq : (fun k : Fin 4 => snoc5 y 0 k.castSucc) = y := by ext k; exact snoc5_castSucc y 0 k
          rwa [hy_eq] at h
        have htang_g0 : ∀ p q : Fin 5, ∀ d : Fin 4, partialAt (fun z => g z p q) (snoc5 y 0) d.castSucc = 0 := by
          intro p q d
          rw [partialAt_castSucc_eq_snoc ((hg_cd p q).contDiffAt (Metric.isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp)) d]
          have hc : (fun z => g (snoc5 z 0) p q) =ᶠ[𝓝 y] fun _ => flat5 p q := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
            rw [(hg_init _ (snoc5_mem_ball hz (by simpa using hε₁_pos)) (snoc5_last z 0)).1]
          unfold partialAt; rw [hc.fderiv_eq]; simp
        have hg4_d0 : ∀ x' ∈ Metric.ball (0 : Point 5) ε₁, ∀ p : Fin 5, ∀ d : Fin 5,
            partialAt (fun z => g z p 4) x' d = 0 ∧ partialAt (fun z => g z 4 p) x' d = 0 := by
          intro x' hx' p d
          refine Fin.lastCases ?_ (fun i => ?_) p
          · have hc : (fun z => g z 4 4) =ᶠ[𝓝 x'] fun _ => (1 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with z hz; exact (hg_gn z hz).1
            constructor <;> (change partialAt (fun z => g z 4 4) x' d = 0; unfold partialAt; rw [hc.fderiv_eq]; simp)
          · have hc1 : (fun z => g z i.castSucc 4) =ᶠ[𝓝 x'] fun _ => (0 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with z hz; exact (hg_gn z hz).2 i
            have hc2 : (fun z => g z 4 i.castSucc) =ᶠ[𝓝 x'] fun _ => (0 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with z hz
              rw [← (hg_sym z hz).apply 4 i.castSucc]; exact (hg_gn z hz).2 i
            constructor
            · change partialAt (fun z => g z i.castSucc 4) x' d = 0; unfold partialAt; rw [hc1.fderiv_eq]; simp
            · change partialAt (fun z => g z 4 i.castSucc) x' d = 0; unfold partialAt; rw [hc2.fderiv_eq]; simp
        have hΓ_44_all : ∀ x' ∈ Metric.ball (0 : Point 5) ε₁, ∀ l : Fin 5, christoffel g x' l 4 4 = 0 := by
          intro x' hx' l; unfold christoffel
          have : ∑ k : Fin 5, (g x')⁻¹ l k * (partialAt (fun z => g z 4 k) x' 4 +
              partialAt (fun z => g z 4 k) x' 4 - partialAt (fun z => g z 4 4) x' k) = 0 := by
            apply Finset.sum_eq_zero; intro k _
            rw [(hg4_d0 x' hx' k 4).2, (hg4_d0 x' hx' 4 k).1]; ring
          rw [this, zero_div]
        have hΓ_4a_all : ∀ x' ∈ Metric.ball (0 : Point 5) ε₁, ∀ p : Fin 5,
            christoffel g x' 4 4 p = 0 ∧ christoffel g x' 4 p 4 = 0 := by
          intro x' hx' p
          have hinv := gn_inv_last (hg_sym x' hx') (hg_det x' hx') (hg_gn x' hx').1 (hg_gn x' hx').2
          have h1 : christoffel g x' 4 4 p = 0 := by
            unfold christoffel; rw [Fin.sum_univ_castSucc]
            have h0 : ∑ k : Fin 4, (g x')⁻¹ 4 k.castSucc *
                (partialAt (fun z => g z p k.castSucc) x' 4 + partialAt (fun z => g z 4 k.castSucc) x' p -
                  partialAt (fun z => g z 4 p) x' k.castSucc) = 0 := by
              apply Finset.sum_eq_zero; intro k _; simp [hinv.2.1 k]
            rw [h0, zero_add]
            change ((g x')⁻¹ 4 4 * (partialAt (fun z => g z p 4) x' 4 +
              partialAt (fun z => g z 4 4) x' p - partialAt (fun z => g z 4 p) x' 4)) / 2 = 0
            rw [(hg4_d0 x' hx' p 4).1, (hg4_d0 x' hx' 4 p).1, (hg4_d0 x' hx' p 4).2]; ring
          have h2 : christoffel g x' 4 p 4 = 0 := by
            unfold christoffel; rw [Fin.sum_univ_castSucc]
            have h0 : ∑ k : Fin 4, (g x')⁻¹ 4 k.castSucc *
                (partialAt (fun z => g z 4 k.castSucc) x' p + partialAt (fun z => g z p k.castSucc) x' 4 -
                  partialAt (fun z => g z p 4) x' k.castSucc) = 0 := by
              apply Finset.sum_eq_zero; intro k _; simp [hinv.2.1 k]
            rw [h0, zero_add]
            change ((g x')⁻¹ 4 4 * (partialAt (fun z => g z 4 4) x' p +
              partialAt (fun z => g z p 4) x' 4 - partialAt (fun z => g z p 4) x' 4)) / 2 = 0
            rw [(hg4_d0 x' hx' 4 p).1]; ring
          exact ⟨h1, h2⟩
        have hΓ_k4j_all : ∀ x' ∈ Metric.ball (0 : Point 5) ε₁, ∀ k j : Fin 4,
            christoffel g x' k.castSucc 4 j.castSucc =
              (∑ r : Fin 4, (g x')⁻¹ k.castSucc r.castSucc * partialAt (fun z => g z j.castSucc r.castSucc) x' 4) / 2 ∧
            christoffel g x' k.castSucc j.castSucc 4 =
              (∑ r : Fin 4, (g x')⁻¹ k.castSucc r.castSucc * partialAt (fun z => g z j.castSucc r.castSucc) x' 4) / 2 := by
          intro x' hx' k j
          have hinv := gn_inv_last (hg_sym x' hx') (hg_det x' hx') (hg_gn x' hx').1 (hg_gn x' hx').2
          constructor
          · unfold christoffel; rw [Fin.sum_univ_castSucc]
            change ((∑ r : Fin 4, _) + (g x')⁻¹ k.castSucc 4 * _) / 2 = _
            rw [hinv.2.2 k, zero_mul, add_zero]; congr 1
            apply Finset.sum_congr rfl; intro r _
            rw [(hg4_d0 x' hx' r.castSucc j.castSucc).2, (hg4_d0 x' hx' j.castSucc r.castSucc).2]; ring
          · unfold christoffel; rw [Fin.sum_univ_castSucc]
            change ((∑ r : Fin 4, _) + (g x')⁻¹ k.castSucc 4 * _) / 2 = _
            rw [hinv.2.2 k, zero_mul, add_zero]; congr 1
            apply Finset.sum_congr rfl; intro r _
            rw [(hg4_d0 x' hx' r.castSucc j.castSucc).2, (hg4_d0 x' hx' j.castSucc r.castSucc).1]; ring
        have hΓ_4ij_all : ∀ x' ∈ Metric.ball (0 : Point 5) ε₁, ∀ i j : Fin 4,
            christoffel g x' 4 i.castSucc j.castSucc = -partialAt (fun z => g z i.castSucc j.castSucc) x' 4 / 2 := by
          intro x' hx' i j
          have hinv := gn_inv_last (hg_sym x' hx') (hg_det x' hx') (hg_gn x' hx').1 (hg_gn x' hx').2
          unfold christoffel; rw [Fin.sum_univ_castSucc]
          have h0 : ∑ r : Fin 4, (g x')⁻¹ 4 r.castSucc *
              (partialAt (fun z => g z j.castSucc r.castSucc) x' i.castSucc +
                partialAt (fun z => g z i.castSucc r.castSucc) x' j.castSucc -
                partialAt (fun z => g z i.castSucc j.castSucc) x' r.castSucc) = 0 := by
            apply Finset.sum_eq_zero; intro r _; simp [hinv.2.1 r]
          rw [h0, zero_add]
          change ((g x')⁻¹ 4 4 * (partialAt (fun z => g z j.castSucc 4) x' i.castSucc +
            partialAt (fun z => g z i.castSucc 4) x' j.castSucc -
            partialAt (fun z => g z i.castSucc j.castSucc) x' 4)) / 2 = _
          rw [hinv.1, (hg4_d0 x' hx' j.castSucc i.castSucc).1, (hg4_d0 x' hx' i.castSucc j.castSucc).1]; ring
        have hflat4_apply : ∀ k r : Fin 4, flat5 k.castSucc r.castSucc = if r = ![1, 0, 2, 3] k then 1 else 0 := by
          intro k r; fin_cases k <;> fin_cases r <;> rfl
        have hΓ_k4j_init : ∀ z ∈ Metric.ball (0 : Point 4) ε₁, ∀ k j : Fin 4,
            christoffel g (snoc5 z 0) k.castSucc 4 j.castSucc = boostedQ a t z (![1, 0, 2, 3] k) j ∧
            christoffel g (snoc5 z 0) k.castSucc j.castSucc 4 = boostedQ a t z (![1, 0, 2, 3] k) j := by
          intro z hz k j
          have hzx : snoc5 z 0 ∈ Metric.ball (0 : Point 5) ε₁ := snoc5_mem_ball hz (by simpa using hε₁_pos)
          have h1 := hΓ_k4j_all _ hzx k j
          have hinvz : (g (snoc5 z 0))⁻¹ = flat5 := by rw [(hg_init _ hzx (snoc5_last z 0)).1, flat5_inv]
          have hd4z : ∀ i l : Fin 4, partialAt (fun u => g u i.castSucc l.castSucc) (snoc5 z 0) 4 =
              2 * boostedQ a t z i l := by
            intro i l; have h := (hg_init _ hzx (snoc5_last z 0)).2 i l
            have hz_eq : (fun m : Fin 4 => snoc5 z 0 m.castSucc) = z := by ext m; exact snoc5_castSucc z 0 m
            rwa [hz_eq] at h
          have hqsym : ∀ i l : Fin 4, boostedQ a t z i l = boostedQ a t z l i := by
            intro i l; fin_cases i <;> fin_cases l <;> rfl
          have hsum : (∑ r : Fin 4, (g (snoc5 z 0))⁻¹ k.castSucc r.castSucc *
              partialAt (fun u => g u j.castSucc r.castSucc) (snoc5 z 0) 4) / 2 =
              boostedQ a t z (![1, 0, 2, 3] k) j := by
            simp_rw [hinvz, hflat4_apply, hd4z, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
            simp [hqsym]
          rw [h1.1, h1.2, hsum]; exact ⟨rfl, rfl⟩
        have hΓ_tang0 : ∀ z ∈ Metric.ball (0 : Point 4) ε₁, ∀ k i j : Fin 4,
            christoffel g (snoc5 z 0) k.castSucc i.castSucc j.castSucc = 0 := by
          intro z hz k i j
          have hzx : snoc5 z 0 ∈ Metric.ball (0 : Point 5) ε₁ := snoc5_mem_ball hz (by simpa using hε₁_pos)
          have hinv := gn_inv_last (hg_sym _ hzx) (hg_det _ hzx) (hg_gn _ hzx).1 (hg_gn _ hzx).2
          have htz : ∀ p q : Fin 5, ∀ d : Fin 4, partialAt (fun u => g u p q) (snoc5 z 0) d.castSucc = 0 := by
            intro p q d
            rw [partialAt_castSucc_eq_snoc ((hg_cd p q).contDiffAt (Metric.isOpen_ball.mem_nhds hzx) |>.differentiableAt (by simp)) d]
            have hc : (fun u => g (snoc5 u 0) p q) =ᶠ[𝓝 z] fun _ => flat5 p q := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [(hg_init _ (snoc5_mem_ball hu (by simpa using hε₁_pos)) (snoc5_last u 0)).1]
            unfold partialAt; rw [hc.fderiv_eq]; simp
          unfold christoffel; rw [Fin.sum_univ_castSucc]
          change ((∑ r : Fin 4, _) + (g (snoc5 z 0))⁻¹ k.castSucc 4 * _) / 2 = 0
          rw [hinv.2.2 k, zero_mul, add_zero]
          have h0 : ∑ r : Fin 4, (g (snoc5 z 0))⁻¹ k.castSucc r.castSucc *
              (partialAt (fun u => g u j.castSucc r.castSucc) (snoc5 z 0) i.castSucc +
                partialAt (fun u => g u i.castSucc r.castSucc) (snoc5 z 0) j.castSucc -
                partialAt (fun u => g u i.castSucc j.castSucc) (snoc5 z 0) r.castSucc) = 0 := by
            apply Finset.sum_eq_zero; intro r _
            rw [htz _ _ i, htz _ _ j, htz _ _ r]; ring
          rw [h0, zero_div]
        have hΓ_cd := contDiffOn_christoffel_r1 Metric.isOpen_ball hg_cd hg_det
        have hinv_cd := contDiffOn_inv_r1 hg_cd hg_det
        have ht_lt : |t| < 1 / 2 := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          exact ht.trans_le hε₁_le_half
        have hy1_lt : |y 1| < 1 / 2 := by
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact ((norm_le_pi_norm y 1).trans_lt hy).trans_le hε₁_le_half
        obtain ⟨hGC_scal, hGC_mom⟩ := boostedQ_constraints (a := a) ht_lt hy1_lt
        refine Fin.lastCases ?_ (fun j => ?_) c
        · -- c = 4: ricci g (snoc5 y 0) 4 4 = 0 via Hamiltonian constraint
          change ricci g (snoc5 y 0) 4 4 = 0
          -- Compute ∂_4 (g⁻¹ k r) at snoc5 y 0
          have hd4_inv : ∀ k r : Fin 4,
              partialAt (fun z => (g z)⁻¹ k.castSucc r.castSucc) (snoc5 y 0) 4 =
                -2 * boostedQ a t y (![1, 0, 2, 3] k) (![1, 0, 2, 3] r) := by
            intro k r
            have hdiff_inv : ∀ p q, DifferentiableAt ℝ (fun z => (g z)⁻¹ p q) (snoc5 y 0) := fun p q =>
              ((hinv_cd p q).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
            have hdiff_g : ∀ p q, DifferentiableAt ℝ (fun z => g z p q) (snoc5 y 0) := fun p q =>
              ((hg_cd p q).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
            let σ : Fin 4 → Fin 4 := ![1, 0, 2, 3]
            have hzero : partialAt (fun z => ∑ m : Fin 5, (g z)⁻¹ k.castSucc m * g z m (σ r).castSucc) (snoc5 y 0) 4 = 0 := by
              have hc : (fun z => ∑ m : Fin 5, (g z)⁻¹ k.castSucc m * g z m (σ r).castSucc) =ᶠ[𝓝 (snoc5 y 0)]
                  fun _ => if k.castSucc = (σ r).castSucc then (1 : ℝ) else 0 := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
                have h := congrFun (congrFun (Matrix.nonsing_inv_mul (g z) (hg_det z hz)) k.castSucc) (σ r).castSucc
                simpa [Matrix.mul_apply, Matrix.one_apply] using h
              unfold partialAt; rw [hc.fderiv_eq]; simp
            rw [partialAt_sum_aux _ _ (fun m _ => (hdiff_inv k.castSucc m).fun_mul (hdiff_g m _)),
                Fin.sum_univ_castSucc] at hzero
            have hlast : partialAt (fun z => (g z)⁻¹ k.castSucc 4 * g z 4 (σ r).castSucc) (snoc5 y 0) 4 = 0 := by
              rw [partialAt_mul_aux (hdiff_inv k.castSucc 4) (hdiff_g 4 _), (hg4_d0 _ hx _ 4).2]
              have h0 : g (snoc5 y 0) 4 (σ r).castSucc = 0 := by
                rw [← (hg_sym _ hx).apply 4 _]; exact (hg_gn _ hx).2 _
              rw [h0]; ring
            change (∑ m : Fin 4, partialAt (fun z => (g z)⁻¹ k.castSucc m.castSucc *
                g z m.castSucc (σ r).castSucc) (snoc5 y 0) 4) +
              partialAt (fun z => (g z)⁻¹ k.castSucc 4 * g z 4 (σ r).castSucc) (snoc5 y 0) 4 = 0 at hzero
            rw [hlast, add_zero] at hzero
            have hsum_exp : ∑ m : Fin 4, partialAt (fun z => (g z)⁻¹ k.castSucc m.castSucc *
                  g z m.castSucc (σ r).castSucc) (snoc5 y 0) 4 =
                partialAt (fun z => (g z)⁻¹ k.castSucc r.castSucc) (snoc5 y 0) 4 +
                2 * boostedQ a t y (σ k) (σ r) := by
              trans ∑ m : Fin 4, (partialAt (fun z => (g z)⁻¹ k.castSucc m.castSucc) (snoc5 y 0) 4 *
                    flat5 m.castSucc (σ r).castSucc +
                  flat5 k.castSucc m.castSucc * (2 * boostedQ a t y m (σ r)))
              · apply Finset.sum_congr rfl; intro m _
                rw [partialAt_mul_aux (hdiff_inv _ _) (hdiff_g _ _), hginvx, hgx, hgx_d4]
              · rw [Finset.sum_add_distrib]
                have hfl_r : ∀ m : Fin 4, flat5 m.castSucc (σ r).castSucc = if m = r then 1 else 0 := by
                  intro m; fin_cases m <;> fin_cases r <;> rfl
                simp_rw [hfl_r, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
                  hflat4_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
                simp [σ]
            linarith
          -- Compute ricci g (snoc5 y 0) 4 4 in terms of ∑ k r, flat5 k r * ∂_4^2 g_{kr}
          have hric44 : ricci g (snoc5 y 0) 4 4 =
              -(∑ k : Fin 4, ∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) 4) / 2 +
              ∑ k : Fin 4, ∑ l : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) l * boostedQ a t y (![1, 0, 2, 3] l) k := by
            unfold ricci
            rw [Fin.sum_univ_castSucc]
            have hlast : partialAt (fun z => christoffel g z 4 4 4) (snoc5 y 0) 4 -
                partialAt (fun z => christoffel g z 4 4 4) (snoc5 y 0) 4 +
                ∑ l : Fin 5, (christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l 4 4 -
                  christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l 4 4) = 0 := by
              simp only [sub_self, Finset.sum_const_zero, add_zero]
            change (∑ k : Fin 4, _) +
              (partialAt (fun z => christoffel g z 4 4 4) (snoc5 y 0) 4 -
                partialAt (fun z => christoffel g z 4 4 4) (snoc5 y 0) 4 +
                ∑ l : Fin 5, (christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l 4 4 -
                  christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l 4 4)) = _
            rw [hlast, add_zero]
            have hterm : ∀ k : Fin 4,
                partialAt (fun z => christoffel g z k.castSucc 4 4) (snoc5 y 0) k.castSucc -
                partialAt (fun z => christoffel g z k.castSucc k.castSucc 4) (snoc5 y 0) 4 +
                ∑ l : Fin 5, (christoffel g (snoc5 y 0) k.castSucc k.castSucc l * christoffel g (snoc5 y 0) l 4 4 -
                  christoffel g (snoc5 y 0) k.castSucc 4 l * christoffel g (snoc5 y 0) l k.castSucc 4) =
                -(∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                  partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) 4) / 2 +
                ∑ l : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) l * boostedQ a t y (![1, 0, 2, 3] l) k := by
              intro k
              have hp1 : partialAt (fun z => christoffel g z k.castSucc 4 4) (snoc5 y 0) k.castSucc = 0 := by
                have hc : (fun z => christoffel g z k.castSucc 4 4) =ᶠ[𝓝 (snoc5 y 0)] fun _ => (0 : ℝ) := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz; exact hΓ_44_all z hz k.castSucc
                unfold partialAt; rw [hc.fderiv_eq]; simp
              have hquad : ∑ l : Fin 5, (christoffel g (snoc5 y 0) k.castSucc k.castSucc l * christoffel g (snoc5 y 0) l 4 4 -
                    christoffel g (snoc5 y 0) k.castSucc 4 l * christoffel g (snoc5 y 0) l k.castSucc 4) =
                  -∑ l : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) l * boostedQ a t y (![1, 0, 2, 3] l) k := by
                rw [Fin.sum_univ_castSucc, ← Finset.sum_neg_distrib]
                have h4 : christoffel g (snoc5 y 0) k.castSucc k.castSucc 4 * christoffel g (snoc5 y 0) 4 4 4 -
                    christoffel g (snoc5 y 0) k.castSucc 4 4 * christoffel g (snoc5 y 0) 4 k.castSucc 4 = 0 := by
                  rw [hΓ_44_all _ hx, (hΓ_4a_all _ hx _).2]; ring
                change (∑ l : Fin 4, _) +
                  (christoffel g (snoc5 y 0) k.castSucc k.castSucc 4 * christoffel g (snoc5 y 0) 4 4 4 -
                    christoffel g (snoc5 y 0) k.castSucc 4 4 * christoffel g (snoc5 y 0) 4 k.castSucc 4) = _
                rw [h4, add_zero]
                apply Finset.sum_congr rfl; intro l _
                rw [hΓ_44_all _ hx, (hΓ_k4j_init y hy k l).1, (hΓ_k4j_init y hy l k).2]; ring
              have hp2 : partialAt (fun z => christoffel g z k.castSucc k.castSucc 4) (snoc5 y 0) 4 =
                  (∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                    partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) 4) / 2 -
                  2 * ∑ l : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) l * boostedQ a t y (![1, 0, 2, 3] l) k := by
                have hc : (fun z => christoffel g z k.castSucc k.castSucc 4) =ᶠ[𝓝 (snoc5 y 0)]
                    fun z => (∑ r : Fin 4, (g z)⁻¹ k.castSucc r.castSucc *
                      partialAt (fun u => g u k.castSucc r.castSucc) z 4) / 2 := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz; exact (hΓ_k4j_all z hz k k).2
                have hdiff_inv : ∀ r : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ k.castSucc r.castSucc) (snoc5 y 0) :=
                  fun r => ((hinv_cd k.castSucc r.castSucc).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
                have hdiff_d4 : ∀ r : Fin 4, DifferentiableAt ℝ (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) :=
                  fun r => ((contDiffOn_partialAt_aux Metric.isOpen_ball (hg_cd k.castSucc r.castSucc)).contDiffAt
                    (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
                have hpeq : partialAt (fun z => christoffel g z k.castSucc k.castSucc 4) (snoc5 y 0) 4 =
                    partialAt (fun z => (∑ r : Fin 4, (g z)⁻¹ k.castSucc r.castSucc *
                      partialAt (fun u => g u k.castSucc r.castSucc) z 4) * (2⁻¹ : ℝ)) (snoc5 y 0) 4 := by
                  have hc' : (fun z => christoffel g z k.castSucc k.castSucc 4) =ᶠ[𝓝 (snoc5 y 0)]
                      fun z => (∑ r : Fin 4, (g z)⁻¹ k.castSucc r.castSucc *
                        partialAt (fun u => g u k.castSucc r.castSucc) z 4) * (2⁻¹ : ℝ) :=
                    hc.mono fun z hz => by dsimp only at hz ⊢; rw [hz, div_eq_mul_inv]
                  change fderiv ℝ _ (snoc5 y 0) (Pi.single 4 1) = fderiv ℝ _ (snoc5 y 0) (Pi.single 4 1)
                  rw [hc'.fderiv_eq]
                rw [hpeq, partialAt_mul_aux (DifferentiableAt.fun_sum fun r _ => (hdiff_inv r).fun_mul (hdiff_d4 r))
                    (differentiableAt_const _)]
                have hz0 : partialAt (fun _ : Point 5 => (2⁻¹ : ℝ)) (snoc5 y 0) 4 = 0 := by simp [partialAt]
                rw [hz0, mul_zero, add_zero,
                    partialAt_sum_aux _ _ (fun r _ => (hdiff_inv r).fun_mul (hdiff_d4 r))]
                have hsum2 : ∑ r : Fin 4, partialAt (fun z => (g z)⁻¹ k.castSucc r.castSucc *
                      partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) 4 =
                    (∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                      partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) 4) -
                    4 * ∑ l : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) l * boostedQ a t y (![1, 0, 2, 3] l) k := by
                  have hterm_r : ∀ r : Fin 4,
                      partialAt (fun z => (g z)⁻¹ k.castSucc r.castSucc *
                        partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) 4 =
                      flat5 k.castSucc r.castSucc *
                        partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) 4 -
                      4 * (boostedQ a t y (![1, 0, 2, 3] k) (![1, 0, 2, 3] r) * boostedQ a t y k r) := by
                    intro r
                    rw [partialAt_mul_aux (hdiff_inv r) (hdiff_d4 r), hd4_inv k r, hgx_d4 k r, hginvx]; ring
                  simp_rw [hterm_r, Finset.sum_sub_distrib, ← Finset.mul_sum]
                  congr 2
                  -- Reindex r via involution ![1, 0, 2, 3]
                  have hbij : ∑ r : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) (![1, 0, 2, 3] r) * boostedQ a t y k r =
                      ∑ l : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) l * boostedQ a t y (![1, 0, 2, 3] l) k := by
                    have hqsym : ∀ i l : Fin 4, boostedQ a t y i l = boostedQ a t y l i := by
                      intro i l; fin_cases i <;> fin_cases l <;> rfl
                    have hσ2 : (![1, 0, 2, 3] : Fin 4 → Fin 4) 2 = 2 := rfl
                    have hσ3 : (![1, 0, 2, 3] : Fin 4 → Fin 4) 3 = 3 := rfl
                    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
                      hσ2, hσ3, hqsym k 0, hqsym k 1, hqsym k 2, hqsym k 3]; ring
                  rw [hbij]
                rw [hsum2]; ring
              rw [hp1, hp2, hquad]; ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_div]
          -- Now compute 0 = ∑ i j : Fin 4, flat5 i j * ricci g (snoc5 y 0) i j
          have htang_sum : ∑ i : Fin 4, ∑ j : Fin 4, flat5 i.castSucc j.castSucc * ricci g (snoc5 y 0) i.castSucc j.castSucc = 0 := by
            simp [hg_ric_tang _ hx]
          have hric_ij : ∀ i j : Fin 4, ricci g (snoc5 y 0) i.castSucc j.castSucc =
              -partialAt (fun z => partialAt (fun u => g u i.castSucc j.castSucc) z 4) (snoc5 y 0) 4 / 2 -
              (∑ k : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) k) * boostedQ a t y i j +
              2 * ∑ l : Fin 4, boostedQ a t y i l * boostedQ a t y (![1, 0, 2, 3] l) j := by
            intro i j
            unfold ricci
            rw [Fin.sum_univ_castSucc]
            have hp_tang : ∀ k : Fin 4,
                partialAt (fun z => christoffel g z k.castSucc i.castSucc j.castSucc) (snoc5 y 0) k.castSucc = 0 ∧
                partialAt (fun z => christoffel g z k.castSucc k.castSucc j.castSucc) (snoc5 y 0) i.castSucc = 0 := by
              intro k; constructor
              · rw [partialAt_castSucc_eq_snoc ((hΓ_cd k.castSucc i.castSucc j.castSucc).contDiffAt
                    (Metric.isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp)) k]
                have hc : (fun z => christoffel g (snoc5 z 0) k.castSucc i.castSucc j.castSucc) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz; exact hΓ_tang0 z hz k i j
                unfold partialAt; rw [hc.fderiv_eq]; simp
              · rw [partialAt_castSucc_eq_snoc ((hΓ_cd k.castSucc k.castSucc j.castSucc).contDiffAt
                    (Metric.isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp)) i]
                have hc : (fun z => christoffel g (snoc5 z 0) k.castSucc k.castSucc j.castSucc) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz; exact hΓ_tang0 z hz k k j
                unfold partialAt; rw [hc.fderiv_eq]; simp
            have hp4_1 : partialAt (fun z => christoffel g z 4 i.castSucc j.castSucc) (snoc5 y 0) 4 =
                -partialAt (fun z => partialAt (fun u => g u i.castSucc j.castSucc) z 4) (snoc5 y 0) 4 / 2 := by
              have hc : (fun z => christoffel g z 4 i.castSucc j.castSucc) =ᶠ[𝓝 (snoc5 y 0)]
                  fun z => (-1 / 2 : ℝ) * partialAt (fun u => g u i.castSucc j.castSucc) z 4 := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz; rw [hΓ_4ij_all z hz i j]; ring
              have hd := ((contDiffOn_partialAt_aux (i := 4) Metric.isOpen_ball (hg_cd i.castSucc j.castSucc)).contDiffAt
                (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
              have hcm := (hd.hasFDerivAt.const_mul (-1 / 2 : ℝ)).fderiv
              change fderiv ℝ (fun z => christoffel g z 4 i.castSucc j.castSucc) (snoc5 y 0) (Pi.single 4 1) =
                -fderiv ℝ (fun z => partialAt (fun u => g u i.castSucc j.castSucc) z 4) (snoc5 y 0) (Pi.single 4 1) / 2
              rw [hc.fderiv_eq, hcm]; simp [smul_eq_mul]; ring
            have hp4_2 : partialAt (fun z => christoffel g z 4 4 j.castSucc) (snoc5 y 0) i.castSucc = 0 := by
              have hc : (fun z => christoffel g z 4 4 j.castSucc) =ᶠ[𝓝 (snoc5 y 0)] fun _ => (0 : ℝ) := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz; exact (hΓ_4a_all z hz j.castSucc).1
              unfold partialAt; rw [hc.fderiv_eq]; simp
            have hq_k : ∀ k : Fin 4,
                ∑ l : Fin 5, (christoffel g (snoc5 y 0) k.castSucc k.castSucc l * christoffel g (snoc5 y 0) l i.castSucc j.castSucc -
                  christoffel g (snoc5 y 0) k.castSucc i.castSucc l * christoffel g (snoc5 y 0) l k.castSucc j.castSucc) =
                -(boostedQ a t y (![1, 0, 2, 3] k) k * boostedQ a t y i j) +
                boostedQ a t y (![1, 0, 2, 3] k) i * boostedQ a t y k j := by
              intro k; rw [Fin.sum_univ_castSucc]
              have h0 : ∑ l : Fin 4, (christoffel g (snoc5 y 0) k.castSucc k.castSucc l.castSucc *
                    christoffel g (snoc5 y 0) l.castSucc i.castSucc j.castSucc -
                  christoffel g (snoc5 y 0) k.castSucc i.castSucc l.castSucc *
                    christoffel g (snoc5 y 0) l.castSucc k.castSucc j.castSucc) = 0 := by
                apply Finset.sum_eq_zero; intro l _
                rw [hΓ_tang0 y hy k k l, hΓ_tang0 y hy k i l]; ring
              change _ + (christoffel g (snoc5 y 0) k.castSucc k.castSucc 4 * christoffel g (snoc5 y 0) 4 i.castSucc j.castSucc -
                christoffel g (snoc5 y 0) k.castSucc i.castSucc 4 * christoffel g (snoc5 y 0) 4 k.castSucc j.castSucc) = _
              rw [h0, zero_add, (hΓ_k4j_init y hy k k).2, (hΓ_k4j_init y hy k i).2,
                  hΓ_4ij_all _ hx i j, hΓ_4ij_all _ hx k j, hgx_d4 i j, hgx_d4 k j]; ring
            have hq_4 : ∑ l : Fin 5, (christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l i.castSucc j.castSucc -
                  christoffel g (snoc5 y 0) 4 i.castSucc l * christoffel g (snoc5 y 0) l 4 j.castSucc) =
                ∑ l : Fin 4, boostedQ a t y i l * boostedQ a t y (![1, 0, 2, 3] l) j := by
              rw [Fin.sum_univ_castSucc]
              have h4 : christoffel g (snoc5 y 0) 4 4 4 * christoffel g (snoc5 y 0) 4 i.castSucc j.castSucc -
                  christoffel g (snoc5 y 0) 4 i.castSucc 4 * christoffel g (snoc5 y 0) 4 4 j.castSucc = 0 := by
                rw [(hΓ_4a_all _ hx _).1, (hΓ_4a_all _ hx _).2]; ring
              change (∑ l : Fin 4, _) +
                (christoffel g (snoc5 y 0) 4 4 4 * christoffel g (snoc5 y 0) 4 i.castSucc j.castSucc -
                  christoffel g (snoc5 y 0) 4 i.castSucc 4 * christoffel g (snoc5 y 0) 4 4 j.castSucc) = _
              rw [h4, add_zero]
              apply Finset.sum_congr rfl; intro l _
              rw [(hΓ_4a_all _ hx l.castSucc).1, hΓ_4ij_all _ hx i l, hgx_d4 i l, (hΓ_k4j_init y hy l j).1]; ring
            have hsum_sym : ∑ k : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) i * boostedQ a t y k j =
                ∑ l : Fin 4, boostedQ a t y i l * boostedQ a t y (![1, 0, 2, 3] l) j := by
              have hqsym : ∀ u v : Fin 4, boostedQ a t y u v = boostedQ a t y v u := by
                intro u v; fin_cases u <;> fin_cases v <;> rfl
              have hσ2 : (![1, 0, 2, 3] : Fin 4 → Fin 4) 2 = 2 := rfl
              have hσ3 : (![1, 0, 2, 3] : Fin 4 → Fin 4) 3 = 3 := rfl
              simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
                hσ2, hσ3, hqsym 0 i, hqsym 1 i, hqsym 2 i, hqsym 3 i]; ring
            change (∑ k : Fin 4, _) +
              (partialAt (fun z => christoffel g z 4 i.castSucc j.castSucc) (snoc5 y 0) 4 -
               partialAt (fun z => christoffel g z 4 4 j.castSucc) (snoc5 y 0) i.castSucc +
               ∑ l : Fin 5, (christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l i.castSucc j.castSucc -
                 christoffel g (snoc5 y 0) 4 i.castSucc l * christoffel g (snoc5 y 0) l 4 j.castSucc)) = _
            have hstep : ∑ k : Fin 4,
                (partialAt (fun z => christoffel g z k.castSucc i.castSucc j.castSucc) (snoc5 y 0) k.castSucc -
                 partialAt (fun z => christoffel g z k.castSucc k.castSucc j.castSucc) (snoc5 y 0) i.castSucc +
                 ∑ l : Fin 5, (christoffel g (snoc5 y 0) k.castSucc k.castSucc l * christoffel g (snoc5 y 0) l i.castSucc j.castSucc -
                   christoffel g (snoc5 y 0) k.castSucc i.castSucc l * christoffel g (snoc5 y 0) l k.castSucc j.castSucc)) =
                -(∑ k : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) k) * boostedQ a t y i j +
                ∑ l : Fin 4, boostedQ a t y i l * boostedQ a t y (![1, 0, 2, 3] l) j := by
              have : ∀ k : Fin 4,
                  partialAt (fun z => christoffel g z k.castSucc i.castSucc j.castSucc) (snoc5 y 0) k.castSucc -
                  partialAt (fun z => christoffel g z k.castSucc k.castSucc j.castSucc) (snoc5 y 0) i.castSucc +
                  ∑ l : Fin 5, (christoffel g (snoc5 y 0) k.castSucc k.castSucc l * christoffel g (snoc5 y 0) l i.castSucc j.castSucc -
                    christoffel g (snoc5 y 0) k.castSucc i.castSucc l * christoffel g (snoc5 y 0) l k.castSucc j.castSucc) =
                  -(boostedQ a t y (![1, 0, 2, 3] k) k * boostedQ a t y i j) +
                  boostedQ a t y (![1, 0, 2, 3] k) i * boostedQ a t y k j := by
                intro k; rw [(hp_tang k).1, (hp_tang k).2, hq_k k]; ring
              simp_rw [this, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_sym]
              ring
            rw [hstep, hp4_1, hp4_2, hq_4]; ring
          simp_rw [hric_ij, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at htang_sum
          have h1 : ∑ i : Fin 4, ∑ j : Fin 4, flat5 i.castSucc j.castSucc *
              (-partialAt (fun z => partialAt (fun u => g u i.castSucc j.castSucc) z 4) (snoc5 y 0) 4 / 2) =
              -(∑ i : Fin 4, ∑ j : Fin 4, flat5 i.castSucc j.castSucc *
                partialAt (fun z => partialAt (fun u => g u i.castSucc j.castSucc) z 4) (snoc5 y 0) 4) / 2 := by
            rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_div, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
          have h2 : ∑ i : Fin 4, ∑ j : Fin 4, flat5 i.castSucc j.castSucc *
              ((∑ k : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) k) * boostedQ a t y i j) =
              (∑ k : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) k) ^ 2 := by
            have hqsym : ∀ u v : Fin 4, boostedQ a t y u v = boostedQ a t y v u := by
              intro u v; fin_cases u <;> fin_cases v <;> rfl
            trans (∑ k : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) k) *
                ∑ i : Fin 4, ∑ j : Fin 4, flat5 i.castSucc j.castSucc * boostedQ a t y i j
            · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            · have : ∑ i : Fin 4, ∑ j : Fin 4, flat5 i.castSucc j.castSucc * boostedQ a t y i j =
                  ∑ i : Fin 4, boostedQ a t y (![1, 0, 2, 3] i) i := by
                apply Finset.sum_congr rfl; intro i _
                simp_rw [hflat4_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
                simp [hqsym]
              rw [this, sq]
          have h3' : ∑ i : Fin 4, ∑ j : Fin 4, flat5 i.castSucc j.castSucc *
              (2 * ∑ l : Fin 4, boostedQ a t y i l * boostedQ a t y (![1, 0, 2, 3] l) j) =
              2 * ∑ k : Fin 4, ∑ l : Fin 4, boostedQ a t y (![1, 0, 2, 3] k) l * boostedQ a t y (![1, 0, 2, 3] l) k := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            simp_rw [hflat4_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            have hqsym : ∀ u v : Fin 4, boostedQ a t y u v = boostedQ a t y v u := by
              intro u v; fin_cases u <;> fin_cases v <;> rfl
            trans 2 * ∑ l : Fin 4, boostedQ a t y (![1, 0, 2, 3] i) l * boostedQ a t y (![1, 0, 2, 3] l) i
            · congr 1
              simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              fin_cases i <;> simp [hqsym] <;> ring
            · rfl
          rw [h1, h2, h3'] at htang_sum
          linarith
        · -- c = j.castSucc: ricci g (snoc5 y 0) 4 j.castSucc = 0 via momentum constraint
          change ricci g (snoc5 y 0) 4 j.castSucc = 0
          unfold ricci
          rw [Fin.sum_univ_castSucc]
          have h4 : partialAt (fun z => christoffel g z 4 4 j.castSucc) (snoc5 y 0) 4 -
              partialAt (fun z => christoffel g z 4 4 j.castSucc) (snoc5 y 0) 4 +
              ∑ l : Fin 5, (christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l 4 j.castSucc -
                christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l 4 j.castSucc) = 0 := by
            simp only [sub_self, Finset.sum_const_zero, add_zero]
          change (∑ k : Fin 4, _) +
            (partialAt (fun z => christoffel g z 4 4 j.castSucc) (snoc5 y 0) 4 -
              partialAt (fun z => christoffel g z 4 4 j.castSucc) (snoc5 y 0) 4 +
              ∑ l : Fin 5, (christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l 4 j.castSucc -
                christoffel g (snoc5 y 0) 4 4 l * christoffel g (snoc5 y 0) l 4 j.castSucc)) = _
          rw [h4, add_zero]
          have hq_zero : ∀ k : Fin 4,
              ∑ l : Fin 5, (christoffel g (snoc5 y 0) k.castSucc k.castSucc l * christoffel g (snoc5 y 0) l 4 j.castSucc -
                christoffel g (snoc5 y 0) k.castSucc 4 l * christoffel g (snoc5 y 0) l k.castSucc j.castSucc) = 0 := by
            intro k; rw [Fin.sum_univ_castSucc]
            have h0 : ∑ l : Fin 4, (christoffel g (snoc5 y 0) k.castSucc k.castSucc l.castSucc *
                  christoffel g (snoc5 y 0) l.castSucc 4 j.castSucc -
                christoffel g (snoc5 y 0) k.castSucc 4 l.castSucc *
                  christoffel g (snoc5 y 0) l.castSucc k.castSucc j.castSucc) = 0 := by
              apply Finset.sum_eq_zero; intro l _
              rw [hΓ_tang0 y hy k k l, hΓ_tang0 y hy l k j]; ring
            change _ + (christoffel g (snoc5 y 0) k.castSucc k.castSucc 4 * christoffel g (snoc5 y 0) 4 4 j.castSucc -
              christoffel g (snoc5 y 0) k.castSucc 4 4 * christoffel g (snoc5 y 0) 4 k.castSucc j.castSucc) = 0
            rw [h0, zero_add, (hΓ_4a_all _ hx _).1, hΓ_44_all _ hx]; ring
          have hp_first : ∀ k : Fin 4,
              partialAt (fun z => christoffel g z k.castSucc 4 j.castSucc) (snoc5 y 0) k.castSucc =
                partialAt (fun z => boostedQ a t z (![1, 0, 2, 3] k) j) y k := by
            intro k
            rw [partialAt_castSucc_eq_snoc ((hΓ_cd k.castSucc 4 j.castSucc).contDiffAt
              (Metric.isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp)) k]
            have hc : (fun z => christoffel g (snoc5 z 0) k.castSucc 4 j.castSucc) =ᶠ[𝓝 y]
                fun z => boostedQ a t z (![1, 0, 2, 3] k) j := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz; exact (hΓ_k4j_init z hz k j).1
            unfold partialAt; rw [hc.fderiv_eq]
          have hp_second : ∑ k : Fin 4, partialAt (fun z => christoffel g z k.castSucc k.castSucc j.castSucc) (snoc5 y 0) 4 =
              partialAt (fun z => ∑ k : Fin 4, boostedQ a t z (![1, 0, 2, 3] k) k) y j := by
            have hterm : ∀ k : Fin 4,
                partialAt (fun z => christoffel g z k.castSucc k.castSucc j.castSucc) (snoc5 y 0) 4 =
                (∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                  (partialAt (fun z => partialAt (fun u => g u j.castSucc r.castSucc) z 4) (snoc5 y 0) k.castSucc +
                   partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) j.castSucc -
                   partialAt (fun z => partialAt (fun u => g u k.castSucc j.castSucc) z 4) (snoc5 y 0) r.castSucc)) / 2 := by
              intro k
              have hc : (fun z => christoffel g z k.castSucc k.castSucc j.castSucc) =ᶠ[𝓝 (snoc5 y 0)]
                  fun z => (∑ r : Fin 4, (g z)⁻¹ k.castSucc r.castSucc *
                    (partialAt (fun u => g u j.castSucc r.castSucc) z k.castSucc +
                     partialAt (fun u => g u k.castSucc r.castSucc) z j.castSucc -
                     partialAt (fun u => g u k.castSucc j.castSucc) z r.castSucc)) * (2⁻¹ : ℝ) := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
                have hinv := gn_inv_last (hg_sym z hz) (hg_det z hz) (hg_gn z hz).1 (hg_gn z hz).2
                unfold christoffel; rw [Fin.sum_univ_castSucc]
                change ((∑ r : Fin 4, _) + (g z)⁻¹ k.castSucc 4 * _) / 2 = _
                rw [hinv.2.2 k, zero_mul, add_zero, div_eq_mul_inv]
              have hpeq : partialAt (fun z => christoffel g z k.castSucc k.castSucc j.castSucc) (snoc5 y 0) 4 =
                  partialAt (fun z => (∑ r : Fin 4, (g z)⁻¹ k.castSucc r.castSucc *
                    (partialAt (fun u => g u j.castSucc r.castSucc) z k.castSucc +
                     partialAt (fun u => g u k.castSucc r.castSucc) z j.castSucc -
                     partialAt (fun u => g u k.castSucc j.castSucc) z r.castSucc)) * (2⁻¹ : ℝ)) (snoc5 y 0) 4 := by
                change fderiv ℝ _ (snoc5 y 0) (Pi.single 4 1) = fderiv ℝ _ (snoc5 y 0) (Pi.single 4 1)
                rw [hc.fderiv_eq]
              have hdiff_inv : ∀ r : Fin 4, DifferentiableAt ℝ (fun z => (g z)⁻¹ k.castSucc r.castSucc) (snoc5 y 0) :=
                fun r => ((hinv_cd k.castSucc r.castSucc).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
              have hdiff_p : ∀ a' b' c', DifferentiableAt ℝ (fun z => partialAt (fun u => g u a' b') z c') (snoc5 y 0) :=
                fun a' b' c' => ((contDiffOn_partialAt_aux Metric.isOpen_ball (hg_cd a' b')).contDiffAt
                  (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
              rw [hpeq, partialAt_mul_aux (DifferentiableAt.fun_sum fun r _ => (hdiff_inv r).fun_mul
                  (((hdiff_p _ _ _).fun_add (hdiff_p _ _ _)).fun_sub (hdiff_p _ _ _))) (differentiableAt_const _)]
              have hz0 : partialAt (fun _ : Point 5 => (2⁻¹ : ℝ)) (snoc5 y 0) 4 = 0 := by simp [partialAt]
              rw [hz0, mul_zero, add_zero, partialAt_sum_aux _ _ (fun r _ => (hdiff_inv r).fun_mul
                  (((hdiff_p _ _ _).fun_add (hdiff_p _ _ _)).fun_sub (hdiff_p _ _ _))), ← div_eq_mul_inv]
              congr 1
              apply Finset.sum_congr rfl; intro r _
              rw [partialAt_mul_aux (hdiff_inv r) (((hdiff_p _ _ _).fun_add (hdiff_p _ _ _)).fun_sub (hdiff_p _ _ _)),
                  htang_g0 _ _ k, htang_g0 _ _ j, htang_g0 _ _ r, hginvx,
                  partialAt_sub_aux ((hdiff_p _ _ _).fun_add (hdiff_p _ _ _)) (hdiff_p _ _ _),
                  partialAt_add_aux (hdiff_p _ _ _) (hdiff_p _ _ _),
                  partialAt_comm_aux ((hg_cd j.castSucc r.castSucc).contDiffAt (Metric.isOpen_ball.mem_nhds hx)),
                  partialAt_comm_aux ((hg_cd k.castSucc r.castSucc).contDiffAt (Metric.isOpen_ball.mem_nhds hx)),
                  partialAt_comm_aux ((hg_cd k.castSucc j.castSucc).contDiffAt (Metric.isOpen_ball.mem_nhds hx))]
              ring
            simp_rw [hterm, ← Finset.sum_div]
            have hcancel : ∑ k : Fin 4, ∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                (partialAt (fun z => partialAt (fun u => g u j.castSucc r.castSucc) z 4) (snoc5 y 0) k.castSucc -
                 partialAt (fun z => partialAt (fun u => g u k.castSucc j.castSucc) z 4) (snoc5 y 0) r.castSucc) = 0 := by
              have hswap : ∑ k : Fin 4, ∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                  partialAt (fun z => partialAt (fun u => g u k.castSucc j.castSucc) z 4) (snoc5 y 0) r.castSucc =
                  ∑ k : Fin 4, ∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                  partialAt (fun z => partialAt (fun u => g u j.castSucc r.castSucc) z 4) (snoc5 y 0) k.castSucc := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro r _
                have hfsym : flat5 r.castSucc k.castSucc = flat5 k.castSucc r.castSucc := by
                  fin_cases k <;> fin_cases r <;> rfl
                have hgsym_p : partialAt (fun z => partialAt (fun u => g u r.castSucc j.castSucc) z 4) (snoc5 y 0) k.castSucc =
                    partialAt (fun z => partialAt (fun u => g u j.castSucc r.castSucc) z 4) (snoc5 y 0) k.castSucc := by
                  have hc : (fun z => partialAt (fun u => g u r.castSucc j.castSucc) z 4) =ᶠ[𝓝 (snoc5 y 0)]
                      fun z => partialAt (fun u => g u j.castSucc r.castSucc) z 4 := by
                    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
                    have hc' : (fun u => g u r.castSucc j.castSucc) =ᶠ[𝓝 z] fun u => g u j.castSucc r.castSucc := by
                      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
                      exact (hg_sym u hu).apply j.castSucc r.castSucc
                    change fderiv ℝ _ z (Pi.single 4 1) = fderiv ℝ _ z (Pi.single 4 1)
                    rw [hc'.fderiv_eq]
                  change fderiv ℝ _ (snoc5 y 0) (Pi.single k.castSucc 1) = fderiv ℝ _ (snoc5 y 0) (Pi.single k.castSucc 1)
                  rw [hc.fderiv_eq]
                rw [hfsym, hgsym_p]
              simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
            have hmid : (∑ k : Fin 4, ∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) j.castSucc) / 2 =
                partialAt (fun z => ∑ k : Fin 4, boostedQ a t z (![1, 0, 2, 3] k) k) y j := by
              have hterm_j : ∀ k r : Fin 4,
                  partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) j.castSucc =
                  partialAt (fun z => 2 * boostedQ a t z k r) y j := by
                intro k r
                rw [partialAt_castSucc_eq_snoc ((contDiffOn_partialAt_aux Metric.isOpen_ball
                  (hg_cd k.castSucc r.castSucc)).contDiffAt (Metric.isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp)) j]
                have hc : (fun z => partialAt (fun u => g u k.castSucc r.castSucc) (snoc5 z 0) 4) =ᶠ[𝓝 y]
                    fun z => 2 * boostedQ a t z k r := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
                  have h := (hg_init _ (snoc5_mem_ball hz (by simpa using hε₁_pos)) (snoc5_last z 0)).2 k r
                  have hz_eq : (fun m : Fin 4 => snoc5 z 0 m.castSucc) = z := by ext m; exact snoc5_castSucc z 0 m
                  rwa [hz_eq] at h
                change fderiv ℝ _ y (Pi.single j 1) = fderiv ℝ _ y (Pi.single j 1)
                rw [hc.fderiv_eq]
              simp_rw [hterm_j, hflat4_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
              simp only [Finset.mem_univ, ↓reduceIte]
              have hqsym : ∀ z (u v : Fin 4), boostedQ a t z u v = boostedQ a t z v u := by
                intro z u v; fin_cases u <;> fin_cases v <;> rfl
              let σ : Fin 4 → Fin 4 := ![1, 0, 2, 3]
              have hdiff_q : ∀ k : Fin 4, DifferentiableAt ℝ (fun z => boostedQ a t z (σ k) k) y := by
                intro k
                have hc : (fun z => 2 * boostedQ a t z k (σ k)) =ᶠ[𝓝 y]
                    fun z => partialAt (fun u => g u k.castSucc (σ k).castSucc) (snoc5 z 0) 4 := by
                  filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
                  have h := (hg_init _ (snoc5_mem_ball hz (by simpa using hε₁_pos)) (snoc5_last z 0)).2 k (σ k)
                  have hz_eq : (fun m : Fin 4 => snoc5 z 0 m.castSucc) = z := by ext m; exact snoc5_castSucc z 0 m
                  rw [hz_eq] at h; exact h.symm
                have hd1 : DifferentiableAt ℝ (fun z => partialAt (fun u => g u k.castSucc (σ k).castSucc) z 4) (snoc5 y 0) :=
                  ((contDiffOn_partialAt_aux (i := 4) Metric.isOpen_ball (hg_cd k.castSucc (σ k).castSucc)).contDiffAt
                    (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
                have hd : DifferentiableAt ℝ (fun z => partialAt (fun u => g u k.castSucc (σ k).castSucc) (snoc5 z 0) 4) y :=
                  DifferentiableAt.comp (f := fun z : Point 4 => snoc5 z 0)
                    (g := fun z : Point 5 => partialAt (fun u => g u k.castSucc (σ k).castSucc) z 4)
                    y hd1 (hasFDerivAt_snoc_left 0 y).differentiableAt
                have hd2 : DifferentiableAt ℝ (fun z => 2 * boostedQ a t z k (σ k)) y :=
                  hd.congr_of_eventuallyEq hc
                have heq : (fun z => boostedQ a t z (σ k) k) =
                    fun z => (2⁻¹ : ℝ) * (2 * boostedQ a t z k (σ k)) := by
                  ext z; rw [hqsym z]; ring
                rw [heq]; exact hd2.const_mul (2⁻¹ : ℝ)
              rw [partialAt_sum_aux _ _ (fun k _ => hdiff_q k), Finset.sum_div]
              apply Finset.sum_congr rfl; intro k _
              have heq : (fun z => 2 * boostedQ a t z k (![1, 0, 2, 3] k)) =
                  fun z => (2 : ℝ) * boostedQ a t z (![1, 0, 2, 3] k) k := by ext z; rw [hqsym z]
              rw [heq]
              unfold partialAt
              have hcm := ((hdiff_q k).hasFDerivAt.const_mul (2 : ℝ)).fderiv
              change fderiv ℝ (fun z => (2 : ℝ) * boostedQ a t z (![1, 0, 2, 3] k) k) y (Pi.single j 1) / 2 = _
              rw [hcm]; simp [smul_eq_mul]
            have hsplit : ∑ k : Fin 4, ∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                (partialAt (fun z => partialAt (fun u => g u j.castSucc r.castSucc) z 4) (snoc5 y 0) k.castSucc +
                 partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) j.castSucc -
                 partialAt (fun z => partialAt (fun u => g u k.castSucc j.castSucc) z 4) (snoc5 y 0) r.castSucc) =
                (∑ k : Fin 4, ∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                  (partialAt (fun z => partialAt (fun u => g u j.castSucc r.castSucc) z 4) (snoc5 y 0) k.castSucc -
                   partialAt (fun z => partialAt (fun u => g u k.castSucc j.castSucc) z 4) (snoc5 y 0) r.castSucc)) +
                (∑ k : Fin 4, ∑ r : Fin 4, flat5 k.castSucc r.castSucc *
                  partialAt (fun z => partialAt (fun u => g u k.castSucc r.castSucc) z 4) (snoc5 y 0) j.castSucc) := by
              simp_rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro k _
              apply Finset.sum_congr rfl; intro r _; ring
            rw [hsplit, hcancel, zero_add, hmid]
          simp_rw [hq_zero, add_zero, Finset.sum_sub_distrib, hp_first, hp_second]
          have hm := hGC_mom j
          dsimp only at hm
          linarith
      -- Step 2: Propagate ZeroToOrder ε₁ N (ricci g · 4 c) by induction on N using hbianchi!
      have hric_cd := contDiffOn_ricci_r1 Metric.isOpen_ball hg_cd hg_det
      have hinv_cd := contDiffOn_inv_r1 hg_cd hg_det
      have hΓ_cd := contDiffOn_christoffel_r1 Metric.isOpen_ball hg_cd hg_det
      have hsc_eq : ∀ x ∈ Metric.ball (0 : Point 5) ε₁, scalarCurv g x = ricci g x 4 4 := by
        intro x hx
        have hinv := gn_inv_last (hg_sym x hx) (hg_det x hx) (hg_gn x hx).1 (hg_gn x hx).2
        unfold scalarCurv
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ a : Fin 4, ∑ b : Fin 5, (g x)⁻¹ a.castSucc b * ricci g x a.castSucc b = 0 := by
          apply Finset.sum_eq_zero; intro a _
          rw [Fin.sum_univ_castSucc]
          have h0 : ∑ b : Fin 4, (g x)⁻¹ a.castSucc b.castSucc * ricci g x a.castSucc b.castSucc = 0 := by
            apply Finset.sum_eq_zero; intro b _; rw [hg_ric_tang x hx a b, mul_zero]
          change _ + (g x)⁻¹ a.castSucc 4 * _ = 0
          rw [h0, zero_add, hinv.2.2 a, zero_mul]
        change _ + ∑ b : Fin 5, (g x)⁻¹ 4 b * ricci g x 4 b = _
        rw [h1, zero_add, Fin.sum_univ_castSucc]
        have h2 : ∑ b : Fin 4, (g x)⁻¹ 4 b.castSucc * ricci g x 4 b.castSucc = 0 := by
          apply Finset.sum_eq_zero; intro b _; rw [hinv.2.1 b, zero_mul]
        change _ + (g x)⁻¹ 4 4 * ricci g x 4 4 = _
        rw [h2, zero_add, hinv.1, one_mul]
      have hein_eq : ∀ x ∈ Metric.ball (0 : Point 5) ε₁,
          (∀ i j : Fin 4, einstein g x i.castSucc j.castSucc = -ricci g x 4 4 * g x i.castSucc j.castSucc / 2) ∧
          (∀ j : Fin 4, einstein g x 4 j.castSucc = ricci g x 4 j.castSucc ∧
            einstein g x j.castSucc 4 = ricci g x 4 j.castSucc) ∧
          einstein g x 4 4 = ricci g x 4 4 / 2 := by
        intro x hx
        refine ⟨fun i j => ?_, fun j => ⟨?_, ?_⟩, ?_⟩
        · unfold einstein; rw [hg_ric_tang x hx i j, hsc_eq x hx]; ring
        · unfold einstein; rw [hsc_eq x hx, ← (hg_sym x hx).apply 4 j.castSucc, (hg_gn x hx).2 j]; ring
        · unfold einstein; rw [hric_symm x hx j.castSucc 4, hsc_eq x hx, (hg_gn x hx).2 j]; ring
        · unfold einstein; rw [hsc_eq x hx, (hg_gn x hx).1]; ring
      have hein_cd : ∀ a b : Fin 5, ContDiffOn ℝ ∞ (fun x => einstein g x a b) (Metric.ball 0 ε₁) := by
        intro a b; unfold einstein scalarCurv
        exact (hric_cd a b).sub
          (((ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => (hinv_cd p q).mul (hric_cd p q)).mul
            (hg_cd a b)).div_const 2)
      have hall_zero : ∀ N : ℕ, ∀ c : Fin 5, ZeroToOrder ε₁ N (fun x => ricci g x 4 c) := by
        intro N
        induction N with
        | zero =>
          intro c k hk y hy
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
          subst hk0; simpa [iteratedDeriv_zero] using hinit_ric4 y hy c
        | succ N ih =>
          -- First: all einstein g · a b are ZeroToOrder ε₁ N
          have hein_zero : ∀ a b : Fin 5, ZeroToOrder ε₁ N (fun x => einstein g x a b) := by
            have hcongr_z : ∀ (a b : Fin 5) (f : Point 5 → ℝ),
                (∀ x ∈ Metric.ball (0 : Point 5) ε₁, einstein g x a b = f x) →
                ZeroToOrder ε₁ N f → ZeroToOrder ε₁ N (fun x => einstein g x a b) := by
              intro a b f hf hzf k hk y hy
              have hev : (fun w => einstein g (snoc5 y w) a b) =ᶠ[𝓝 (0 : ℝ)] fun w => f (snoc5 y w) := by
                filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁_pos)] with w hw
                exact hf _ (snoc5_mem_ball hy (by simpa [Metric.mem_ball] using hw))
              rw [hev.iteratedDeriv_eq k, hzf k hk y hy]
            intro a b
            refine Fin.lastCases ?_ (fun i => ?_) a
            · refine Fin.lastCases ?_ (fun j => ?_) b
              · refine hcongr_z 4 4 (fun x => (1 / 2 : ℝ) * ricci g x 4 4)
                  (fun x hx => by rw [(hein_eq x hx).2.2]; ring)
                  (zeroToOrder_mul_right hε₁_pos contDiffOn_const (hric_cd 4 4) (ih 4))
              · refine hcongr_z 4 j.castSucc (fun x => ricci g x 4 j.castSucc)
                  (fun x hx => ((hein_eq x hx).2.1 j).1)
                  (ih j.castSucc)
            · refine Fin.lastCases ?_ (fun j => ?_) b
              · refine hcongr_z i.castSucc 4 (fun x => ricci g x 4 i.castSucc)
                  (fun x hx => ((hein_eq x hx).2.1 i).2)
                  (ih i.castSucc)
              · refine hcongr_z i.castSucc j.castSucc (fun x => (-g x i.castSucc j.castSucc / 2) * ricci g x 4 4)
                  (fun x hx => by rw [(hein_eq x hx).1 i j]; ring)
                  (zeroToOrder_mul_right hε₁_pos ((hg_cd i.castSucc j.castSucc).neg.div_const 2) (hric_cd 4 4) (ih 4))
          -- From hbianchi, partialAt (einstein g · 4 c) x 4 is a smooth linear combination of tangential ∂ Ein and Ein!
          have hd4_ein_zero : ∀ c : Fin 5, ZeroToOrder ε₁ N (fun x => partialAt (fun y => einstein g y 4 c) x 4) := by
            intro c
            let rhs : Point 5 → ℝ := fun x =>
              -(∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p.castSucc q.castSucc *
                partialAt (fun z => einstein g z q.castSucc c) x p.castSucc) +
              ∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ p q *
                ((∑ d : Fin 5, christoffel g x d p q * einstein g x d c) +
                 (∑ d : Fin 5, christoffel g x d p c * einstein g x q d))
            have heq_rhs : ∀ x ∈ Metric.ball (0 : Point 5) ε₁,
                partialAt (fun z => einstein g z 4 c) x 4 = rhs x := by
              intro x hx
              have hb := hbianchi x hx c
              have hinv := gn_inv_last (hg_sym x hx) (hg_det x hx) (hg_gn x hx).1 (hg_gn x hx).2
              have hsplit : ∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ p q * partialAt (fun z => einstein g z q c) x p =
                  (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ p.castSucc q.castSucc *
                    partialAt (fun z => einstein g z q.castSucc c) x p.castSucc) +
                  partialAt (fun z => einstein g z 4 c) x 4 := by
                rw [Fin.sum_univ_castSucc]
                have h1 : ∀ p : Fin 4, ∑ q : Fin 5, (g x)⁻¹ p.castSucc q * partialAt (fun z => einstein g z q c) x p.castSucc =
                    ∑ q : Fin 4, (g x)⁻¹ p.castSucc q.castSucc * partialAt (fun z => einstein g z q.castSucc c) x p.castSucc := by
                  intro p; rw [Fin.sum_univ_castSucc]
                  change _ + (g x)⁻¹ p.castSucc 4 * _ = _
                  rw [hinv.2.2 p, zero_mul, add_zero]
                have h2 : ∑ q : Fin 5, (g x)⁻¹ 4 q * partialAt (fun z => einstein g z q c) x 4 =
                    partialAt (fun z => einstein g z 4 c) x 4 := by
                  rw [Fin.sum_univ_castSucc]
                  have h0 : ∑ q : Fin 4, (g x)⁻¹ 4 q.castSucc * partialAt (fun z => einstein g z q.castSucc c) x 4 = 0 := by
                    apply Finset.sum_eq_zero; intro q _; rw [hinv.2.1 q, zero_mul]
                  change _ + (g x)⁻¹ 4 4 * partialAt (fun z => einstein g z 4 c) x 4 = _
                  rw [h0, zero_add, hinv.1, one_mul]
                change (∑ p : Fin 4, ∑ q : Fin 5, (g x)⁻¹ p.castSucc q * partialAt (fun z => einstein g z q c) x p.castSucc) +
                  (∑ q : Fin 5, (g x)⁻¹ 4 q * partialAt (fun z => einstein g z q c) x 4) = _
                rw [Finset.sum_congr rfl (fun p _ => h1 p), h2]
              have hrearr : (∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ p q *
                    (partialAt (fun z => einstein g z q c) x p -
                      ∑ d : Fin 5, christoffel g x d p q * einstein g x d c -
                      ∑ d : Fin 5, christoffel g x d p c * einstein g x q d)) =
                  (∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ p q * partialAt (fun z => einstein g z q c) x p) -
                  (∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ p q *
                    ((∑ d : Fin 5, christoffel g x d p q * einstein g x d c) +
                     (∑ d : Fin 5, christoffel g x d p c * einstein g x q d))) := by
                simp_rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro p _
                apply Finset.sum_congr rfl; intro q _; ring
              rw [hrearr, hsplit] at hb
              simp only [rhs]; linarith
            have hrhs_zero : ZeroToOrder ε₁ N rhs := by
              refine zeroToOrder_add hε₁_pos
                (ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
                  (hinv_cd p.castSucc q.castSucc).mul (contDiffOn_partialAt_aux Metric.isOpen_ball (hein_cd q.castSucc c))).neg
                (ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => (hinv_cd p q).mul
                  ((ContDiffOn.sum fun d _ => (hΓ_cd d p q).mul (hein_cd d c)).add
                   (ContDiffOn.sum fun d _ => (hΓ_cd d p c).mul (hein_cd q d)))) ?_ ?_
              · refine zeroToOrder_neg hε₁_pos
                  (ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
                    (hinv_cd p.castSucc q.castSucc).mul (contDiffOn_partialAt_aux Metric.isOpen_ball (hein_cd q.castSucc c))) ?_
                apply zeroToOrder_sum hε₁_pos; intro p _
                · exact ContDiffOn.sum fun q _ => (hinv_cd p.castSucc q.castSucc).mul
                    (contDiffOn_partialAt_aux Metric.isOpen_ball (hein_cd q.castSucc c))
                · intro p _; apply zeroToOrder_sum hε₁_pos
                  · intro q _; exact (hinv_cd p.castSucc q.castSucc).mul
                      (contDiffOn_partialAt_aux Metric.isOpen_ball (hein_cd q.castSucc c))
                  · intro q _
                    exact zeroToOrder_mul_right hε₁_pos (hinv_cd p.castSucc q.castSucc)
                      (contDiffOn_partialAt_aux Metric.isOpen_ball (hein_cd q.castSucc c))
                      (zeroToOrder_tang hε₁_pos (hein_cd q.castSucc c) (hein_zero q.castSucc c) p)
              · apply zeroToOrder_sum hε₁_pos
                · intro p _; exact ContDiffOn.sum fun q _ => (hinv_cd p q).mul
                    ((ContDiffOn.sum fun d _ => (hΓ_cd d p q).mul (hein_cd d c)).add
                     (ContDiffOn.sum fun d _ => (hΓ_cd d p c).mul (hein_cd q d)))
                · intro p _; apply zeroToOrder_sum hε₁_pos
                  · intro q _; exact (hinv_cd p q).mul
                      ((ContDiffOn.sum fun d _ => (hΓ_cd d p q).mul (hein_cd d c)).add
                       (ContDiffOn.sum fun d _ => (hΓ_cd d p c).mul (hein_cd q d)))
                  · intro q _
                    refine zeroToOrder_mul_right hε₁_pos (hinv_cd p q)
                      ((ContDiffOn.sum fun d _ => (hΓ_cd d p q).mul (hein_cd d c)).add
                       (ContDiffOn.sum fun d _ => (hΓ_cd d p c).mul (hein_cd q d))) ?_
                    refine zeroToOrder_add hε₁_pos
                      (ContDiffOn.sum fun d _ => (hΓ_cd d p q).mul (hein_cd d c))
                      (ContDiffOn.sum fun d _ => (hΓ_cd d p c).mul (hein_cd q d))
                      (zeroToOrder_sum hε₁_pos _ _ (fun d _ => (hΓ_cd d p q).mul (hein_cd d c))
                        (fun d _ => zeroToOrder_mul_right hε₁_pos (hΓ_cd d p q) (hein_cd d c) (hein_zero d c)))
                      (zeroToOrder_sum hε₁_pos _ _ (fun d _ => (hΓ_cd d p c).mul (hein_cd q d))
                        (fun d _ => zeroToOrder_mul_right hε₁_pos (hΓ_cd d p c) (hein_cd q d) (hein_zero q d)))
            intro k hk y hy
            have hev : (fun w => partialAt (fun z => einstein g z 4 c) (snoc5 y w) 4) =ᶠ[𝓝 (0 : ℝ)]
                fun w => rhs (snoc5 y w) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁_pos)] with w hw
              exact heq_rhs _ (snoc5_mem_ball hy (by simpa [Metric.mem_ball] using hw))
            rw [hev.iteratedDeriv_eq k, hrhs_zero k hk y hy]
          -- Deduce ZeroToOrder ε₁ (N + 1) (ricci g · 4 c)
          intro c k hk y hy
          by_cases hkle : k ≤ N
          · exact ih c k hkle y hy
          · have hkeq : k = N + 1 := by omega
            subst hkeq
            refine Fin.lastCases ?_ (fun j => ?_) c
            · have h1 := hd4_ein_zero 4 N le_rfl y hy
              rw [iteratedDeriv_partialAt_four_r1 hε₁_pos (hein_cd 4 4) hy N] at h1
              change iteratedDeriv (N + 1) (fun w => ricci g (snoc5 y w) 4 4) 0 = 0
              have hev : (fun w => einstein g (snoc5 y w) 4 4) =ᶠ[𝓝 (0 : ℝ)]
                  fun w => (1 / 2 : ℝ) * ricci g (snoc5 y w) 4 4 := by
                filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁_pos)] with w hw
                rw [(hein_eq _ (snoc5_mem_ball hy (by simpa [Metric.mem_ball] using hw))).2.2]; ring
              rw [hev.iteratedDeriv_eq (N + 1), iteratedDeriv_const_mul_field] at h1
              linarith
            · have h1 := hd4_ein_zero j.castSucc N le_rfl y hy
              rw [iteratedDeriv_partialAt_four_r1 hε₁_pos (hein_cd 4 j.castSucc) hy N] at h1
              change iteratedDeriv (N + 1) (fun w => ricci g (snoc5 y w) 4 j.castSucc) 0 = 0
              have hev : (fun w => einstein g (snoc5 y w) 4 j.castSucc) =ᶠ[𝓝 (0 : ℝ)]
                  fun w => ricci g (snoc5 y w) 4 j.castSucc := by
                filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁_pos)] with w hw
                exact ((hein_eq _ (snoc5_mem_ball hy (by simpa [Metric.mem_ball] using hw))).2.1 j).1
              rw [hev.iteratedDeriv_eq (N + 1)] at h1
              exact h1
      -- Step 3: 1D real analyticity in w on ball 0 ε₁ gives ricci g x 4 c = 0!
      intro x hx c
      let y : Point 4 := fun i => x i.castSucc
      have hy : y ∈ Metric.ball (0 : Point 4) ε₁ := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε₁_pos] at hx ⊢
        intro i; exact hx i.castSucc
      have hw : x 4 ∈ Metric.ball (0 : ℝ) ε₁ := by
        rw [Metric.mem_ball, dist_zero_right] at hx ⊢
        exact (norm_le_pi_norm x 4).trans_lt hx
      have hsnoc_eq : snoc5 y (x 4) = x := by
        ext k; refine Fin.lastCases ?_ (fun j => ?_) k
        · exact snoc5_last' y (x 4)
        · exact snoc5_castSucc y (x 4) j
      rw [← hsnoc_eq]
      let f : ℝ → ℝ := fun w => ricci g (snoc5 y w) 4 c
      have hsnoc_an : AnalyticOnNhd ℝ (fun w : ℝ => snoc5 y w) (Metric.ball 0 ε₁) := by
        intro w _
        let L : ℝ →L[ℝ] Point 5 := ContinuousLinearMap.pi fun k =>
          Fin.lastCases (ContinuousLinearMap.id ℝ ℝ) (fun _ => 0) k
        have heq : (fun t : ℝ => snoc5 y t) = fun t => L t + snoc5 y 0 := by
          ext t k; refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [L, Pi.add_apply, ContinuousLinearMap.pi_apply, Fin.lastCases_last,
              ContinuousLinearMap.id_apply, snoc5_last', add_zero]
          · simp only [L, Pi.add_apply, ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc,
              ContinuousLinearMap.zero_apply, snoc5_castSucc, zero_add]
        rw [heq]; exact (L.analyticAt w).add analyticAt_const
      have hf_an : AnalyticOnNhd ℝ f (Metric.ball 0 ε₁) := fun w hw' =>
        (analyticOnNhd_ricci_r1 Metric.isOpen_ball hg_an hg_det 4 c _
          (snoc5_mem_ball hy (by simpa [Metric.mem_ball] using hw'))).comp (hsnoc_an w hw')
      have hord : analyticOrderAt f 0 = ⊤ := by
        by_contra hne
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
        have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 :=
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf_an 0 (Metric.mem_ball_self hε₁_pos))).mpr
            (fun k _ => hall_zero k c k le_rfl y hy)
        rw [← hn] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
      exact hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℝ) ε₁).isPreconnected (Metric.mem_ball_self hε₁_pos)
        (analyticOrderAt_eq_top.mp hord) hw
    refine ⟨hg_sym, hg_gn, fun x hx i j => hGp.2.2.1 x (Metric.ball_subset_ball hε₁_le_ε hx) i j, ?_, hg_init⟩
    intro x hx i j
    change ricci g x i j = 0
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · exact hric_norm x hx j
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [hric_symm x hx i'.castSucc (Fin.last 4)]
        exact hric_norm x hx i'.castSucc
      · exact hg_ric_tang x hx i' j'

end OMA.R_mo_483282_R2_H2_R1_H2_R1
