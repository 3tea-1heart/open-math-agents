import OMAReductions.R_arxiv_2102_02606_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2102_02606_R1_H3

open Filter MeasureTheory NormedSpace
open scoped Topology BigOperators ENNReal Matrix
open OMA.S_arxiv_2102_02606

section CTMC

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def IsGen (Q : Matrix ι ι ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ (∀ i, ∑ j, Q i j = 0)

lemma isGen_zero : IsGen (0 : Matrix ι ι ℝ) := by
  refine ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩

lemma isGen_add {Q₁ Q₂ : Matrix ι ι ℝ} (h₁ : IsGen Q₁) (h₂ : IsGen Q₂) :
    IsGen (Q₁ + Q₂) := by
  refine ⟨fun i j hij => add_nonneg (h₁.1 i j hij) (h₂.1 i j hij), fun i => ?_⟩
  simp [Finset.sum_add_distrib, h₁.2 i, h₂.2 i]

lemma isGen_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℝ)
    (hf : ∀ a ∈ s, IsGen (f a)) : IsGen (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGen_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isGen_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

def stepGen (rate : ι → ℝ) (next : ι → ι) : Matrix ι ι ℝ :=
  fun s s' => (if s' = next s then rate s else 0) - (if s' = s then rate s else 0)

lemma isGen_stepGen (rate : ι → ℝ) (next : ι → ι) (hr : ∀ s, 0 ≤ rate s) :
    IsGen (stepGen rate next) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [stepGen, hij.symm]
    split_ifs
    · exact hr i
    · exact le_rfl
  · simp [stepGen, Finset.sum_sub_distrib]

lemma stepGen_mulVec (rate : ι → ℝ) (next : ι → ι) (F : ι → ℝ) (s : ι) :
    (stepGen rate next *ᵥ F) s = rate s * (F (next s) - F s) := by
  simp only [Matrix.mulVec, dotProduct, stepGen, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

def projLeft (ι κ : Type*) [DecidableEq ι] : Matrix (ι × κ) ι ℝ :=
  fun p i => if p.1 = i then 1 else 0

def projRight (ι κ : Type*) [DecidableEq κ] : Matrix (ι × κ) κ ℝ :=
  fun p j => if p.2 = j then 1 else 0

lemma mat_mul_add (A : Matrix ι κ ℝ) (B C : Matrix κ κ ℝ) :
    A * (B + C) = A * B + A * C := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma mat_mul_zero (A : Matrix ι κ ℝ) :
    A * (0 : Matrix κ κ ℝ) = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

lemma mat_mul_sum {α : Type*} (s : Finset α) (A : Matrix ι κ ℝ) (f : α → Matrix κ κ ℝ) :
    A * (∑ a ∈ s, f a) = ∑ a ∈ s, A * f a := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma mat_sum_mul {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    (∑ a ∈ s, f a) * B = ∑ a ∈ s, f a * B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma stepGen_mul_projLeft (r : ι → ℝ) (nextX : ι → ι) (nextY : ι × κ → κ) :
    stepGen (fun p : ι × κ => r p.1) (fun p => (nextX p.1, nextY p)) * projLeft ι κ =
      projLeft ι κ * stepGen r nextX := by
  ext ⟨x, y⟩ x'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [stepGen, projLeft, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_ite_eq' Finset.univ (nextX x, nextY (x, y)),
      Finset.sum_ite_eq' Finset.univ (x, y),
      Finset.sum_ite_eq Finset.univ x]
  simp [eq_comm]

lemma mul_projLeft_apply (A : Matrix (ι × κ) (ι × κ) ℝ) (p : ι × κ) (x' : ι) :
    (A * projLeft ι κ) p x' = ∑ y' : κ, A p (x', y') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp [projLeft]

lemma projLeft_mul_apply (B : Matrix ι ι ℝ) (p : ι × κ) (x' : ι) :
    (projLeft ι κ * B) p x' = B p.1 x' := by
  rw [Matrix.mul_apply]
  simp [projLeft]

lemma sum_stepGen_projLeft (r : ι → ℝ) (nextX : ι → ι) (nextY : ι × κ → κ) (p : ι × κ) (x' : ι) :
    ∑ y' : κ, stepGen (fun q : ι × κ => r q.1) (fun q => (nextX q.1, nextY q)) p (x', y') =
      stepGen r nextX p.1 x' := by
  rw [← mul_projLeft_apply, stepGen_mul_projLeft, projLeft_mul_apply]

lemma stepGen_mul_projLeft_idle (r : ι × κ → ℝ) (nextY : ι × κ → κ) :
    stepGen r (fun p => (p.1, nextY p)) * projLeft ι κ = 0 := by
  ext ⟨x, y⟩ x'
  rw [Matrix.mul_apply]
  simp only [stepGen, projLeft, Matrix.zero_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (x, nextY (x, y)), Finset.sum_ite_eq' Finset.univ (x, y)]
  simp

lemma sum_stepGen_projLeft_idle (r : ι × κ → ℝ) (nextY : ι × κ → κ) (p : ι × κ) (x' : ι) :
    ∑ y' : κ, stepGen r (fun q => (q.1, nextY q)) p (x', y') = 0 := by
  rw [← mul_projLeft_apply, stepGen_mul_projLeft_idle]; rfl

lemma stepGen_mul_projRight (r : κ → ℝ) (nextX : ι × κ → ι) (nextY : κ → κ) :
    stepGen (fun p : ι × κ => r p.2) (fun p => (nextX p, nextY p.2)) * projRight ι κ =
      projRight ι κ * stepGen r nextY := by
  ext ⟨x, y⟩ y'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [stepGen, projRight, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_ite_eq' Finset.univ (nextX (x, y), nextY y),
      Finset.sum_ite_eq' Finset.univ (x, y),
      Finset.sum_ite_eq Finset.univ y]
  simp [eq_comm]

lemma stepGen_mul_projRight_idle (r : ι × κ → ℝ) (nextX : ι × κ → ι) :
    stepGen r (fun p => (nextX p, p.2)) * projRight ι κ = 0 := by
  ext ⟨x, y⟩ y'
  rw [Matrix.mul_apply]
  simp only [stepGen, projRight, Matrix.zero_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (nextX (x, y), y), Finset.sum_ite_eq' Finset.univ (x, y)]
  simp

section MatrixExpOps
open scoped Matrix.Norms.Operator

lemma hasDerivAt_exp_entry (Q : Matrix ι ι ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Q) i j) ((NormedSpace.exp (t • Q) * Q) i j) t := by
  have h := hasDerivAt_exp_smul_const Q t
  let eval : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact eval.hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_exp_entry' (Q : Matrix ι ι ℝ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Q) i j) ((Q * NormedSpace.exp (t • Q)) i j) t := by
  have h := hasDerivAt_exp_smul_const' Q t
  let eval : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact eval.hasFDerivAt.comp_hasDerivAt t h

lemma exp_entry_hasSum (A : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * (A ^ n) i j) (NormedSpace.exp A i j) := by
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' A
  let eval : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have h2 := h1.map eval eval.continuous
  refine h2.congr_fun fun n => ?_
  rfl

end MatrixExpOps

lemma exp_intertwine (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ κ ℝ)
    (h : A * B = B * C) (t : ℝ) :
    NormedSpace.exp (t • A) * B = B * NormedSpace.exp (t • C) := by
  ext i k
  let f : ℝ → ℝ := fun s =>
    ∑ j₁ : ι, ∑ j₂ : κ,
      NormedSpace.exp (s • A) i j₁ * B j₁ j₂ * NormedSpace.exp ((t - s) • C) j₂ k
  have hf : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have hsum : HasDerivAt f
        (∑ j₁ : ι, ∑ j₂ : κ,
          (((NormedSpace.exp (s • A) * A) i j₁ * B j₁ j₂) * NormedSpace.exp ((t - s) • C) j₂ k +
            (NormedSpace.exp (s • A) i j₁ * B j₁ j₂) *
              (-(C * NormedSpace.exp ((t - s) • C)) j₂ k))) s := by
      refine HasDerivAt.fun_sum fun j₁ _ => HasDerivAt.fun_sum fun j₂ _ => ?_
      have h1 : HasDerivAt (fun u => NormedSpace.exp (u • A) i j₁ * B j₁ j₂)
          ((NormedSpace.exp (s • A) * A) i j₁ * B j₁ j₂) s :=
        (hasDerivAt_exp_entry A i j₁ s).mul_const (B j₁ j₂)
      have h2 : HasDerivAt (fun u => NormedSpace.exp ((t - u) • C) j₂ k)
          (-(C * NormedSpace.exp ((t - s) • C)) j₂ k) s := by
        have hsub : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
          simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s)
        have hcomp := (hasDerivAt_exp_entry' C j₂ k (t - s)).comp s hsub
        simpa [Function.comp_def, mul_neg, mul_one] using hcomp
      exact h1.mul h2
    convert hsum using 1
    have h1 :
        ∑ j₁ : ι, ∑ j₂ : κ,
          ((NormedSpace.exp (s • A) * A) i j₁ * B j₁ j₂) * NormedSpace.exp ((t - s) • C) j₂ k =
        (NormedSpace.exp (s • A) * (A * B) * NormedSpace.exp ((t - s) • C)) i k := by
      have hleft :
          (NormedSpace.exp (s • A) * (A * B) * NormedSpace.exp ((t - s) • C)) i k =
          ∑ j₂ : κ, ((NormedSpace.exp (s • A) * A) * B) i j₂ * NormedSpace.exp ((t - s) • C) j₂ k := by
        rw [Matrix.mul_apply]; simp only [Matrix.mul_assoc]
      rw [hleft, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
    have h2 :
        ∑ j₁ : ι, ∑ j₂ : κ,
          (NormedSpace.exp (s • A) i j₁ * B j₁ j₂) * (C * NormedSpace.exp ((t - s) • C)) j₂ k =
        (NormedSpace.exp (s • A) * (B * C) * NormedSpace.exp ((t - s) • C)) i k := by
      have hright :
          (NormedSpace.exp (s • A) * (B * C) * NormedSpace.exp ((t - s) • C)) i k =
          ∑ j₁ : ι, NormedSpace.exp (s • A) i j₁ * (B * (C * NormedSpace.exp ((t - s) • C))) j₁ k := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
      rw [hright]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    have hsplit :
        ∑ j₁ : ι, ∑ j₂ : κ,
          (((NormedSpace.exp (s • A) * A) i j₁ * B j₁ j₂) * NormedSpace.exp ((t - s) • C) j₂ k +
            (NormedSpace.exp (s • A) i j₁ * B j₁ j₂) *
              (-(C * NormedSpace.exp ((t - s) • C)) j₂ k)) =
        (∑ j₁ : ι, ∑ j₂ : κ,
          ((NormedSpace.exp (s • A) * A) i j₁ * B j₁ j₂) * NormedSpace.exp ((t - s) • C) j₂ k) -
        (∑ j₁ : ι, ∑ j₂ : κ,
          (NormedSpace.exp (s • A) i j₁ * B j₁ j₂) * (C * NormedSpace.exp ((t - s) • C)) j₂ k) := by
      simp only [mul_neg, ← sub_eq_add_neg, Finset.sum_sub_distrib]
    rw [hsplit, h1, h2, h, sub_self]
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  have hft : f t = (NormedSpace.exp (t • A) * B) i k := by
    simp only [f, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply]
  have hf0 : f 0 = (B * NormedSpace.exp (t • C)) i k := by
    simp only [f, sub_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_comm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    simp [Finset.sum_ite_eq]
  rw [← hft, ← hf0, hconst]

lemma exp_row_sum {Q : Matrix ι ι ℝ} (hQ : IsGen Q) (t : ℝ) (i : ι) :
    ∑ j, NormedSpace.exp (t • Q) i j = 1 := by
  let f : ℝ → ℝ := fun s => ∑ j, NormedSpace.exp (s • Q) i j
  have hf : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have h1 : HasDerivAt f (∑ j, (NormedSpace.exp (s • Q) * Q) i j) s :=
      HasDerivAt.fun_sum fun j _ => hasDerivAt_exp_entry Q i j s
    convert h1 using 1
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact (Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, hQ.2 k, mul_zero]).symm
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  simpa [f, Matrix.one_apply] using hconst

lemma exp_stationary {Q : Matrix ι ι ℝ} (π : ι → ℝ)
    (hπ : ∀ j, ∑ i, π i * Q i j = 0) (t : ℝ) (j : ι) :
    ∑ i, π i * NormedSpace.exp (t • Q) i j = π j := by
  let f : ℝ → ℝ := fun s => ∑ i, π i * NormedSpace.exp (s • Q) i j
  have hf : ∀ s : ℝ, HasDerivAt f 0 s := by
    intro s
    have h1 : HasDerivAt f (∑ i, π i * (Q * NormedSpace.exp (s • Q)) i j) s :=
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_exp_entry' Q i j s).const_mul (π i)
    convert h1 using 1
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    have : ∑ i, π i * (Q i k * NormedSpace.exp (s • Q) k j) =
        (∑ i, π i * Q i k) * NormedSpace.exp (s • Q) k j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hπ k, zero_mul]
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  simpa [f, Matrix.one_apply] using hconst

lemma exp_reversible {Q : Matrix ι ι ℝ} (π : ι → ℝ)
    (hrev : ∀ i j, π i * Q i j = π j * Q j i) (t : ℝ) (i j : ι) :
    π i * NormedSpace.exp (t • Q) i j = π j * NormedSpace.exp (t • Q) j i := by
  have hint : Qᵀ * Matrix.diagonal π = Matrix.diagonal π * Q := by
    ext u v
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    linarith [hrev u v]
  have heq := exp_intertwine Qᵀ (Matrix.diagonal π) Q hint t
  have hT : NormedSpace.exp (t • Qᵀ) = (NormedSpace.exp (t • Q))ᵀ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  rw [hT] at heq
  have hij := congr_fun (congr_fun heq j) i
  simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, mul_comm] using hij

lemma mat_pow_nonneg (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : ι) :
    0 ≤ (A ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

lemma exp_nonneg_of_nonneg (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (i j : ι) :
    0 ≤ NormedSpace.exp A i j := by
  rw [← (exp_entry_hasSum A i j).tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (by positivity) (mat_pow_nonneg A hA n i j)

lemma exp_smul_one_mul (c : ℝ) (A : Matrix ι ι ℝ) :
    NormedSpace.exp (c • (1 : Matrix ι ι ℝ) + A) = Real.exp c • NormedSpace.exp A := by
  have hcomm : Commute (c • (1 : Matrix ι ι ℝ)) A := by
    simp [Commute, SemiconjBy]
  rw [Matrix.exp_add_of_commute _ _ hcomm]
  have h1 : NormedSpace.exp (c • (1 : Matrix ι ι ℝ)) = Real.exp c • (1 : Matrix ι ι ℝ) := by
    have hd : c • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι => c) := by
      ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [hd, Matrix.exp_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h, Real.exp_eq_exp_ℝ]
  rw [h1, smul_mul_assoc, one_mul]

lemma exp_nonneg_of_isGen {Q : Matrix ι ι ℝ} (hQ : IsGen Q) (t : ℝ) (ht : 0 ≤ t) (i j : ι) :
    0 ≤ NormedSpace.exp (t • Q) i j := by
  let M : ℝ := ∑ u : ι, |Q u u|
  let A : Matrix ι ι ℝ := Q + M • (1 : Matrix ι ι ℝ)
  have hA : ∀ u v, 0 ≤ A u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      have hle : |Q u u| ≤ M :=
        Finset.single_le_sum (fun x _ => abs_nonneg (Q x x)) (Finset.mem_univ u)
      simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [neg_abs_le (Q u u)]
    · simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul,
        mul_zero, add_zero]
      exact hQ.1 u v huv
  have hsplit : t • Q = (-(t * M)) • (1 : Matrix ι ι ℝ) + t • A := by
    ext u v
    simp only [A, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [hsplit, exp_smul_one_mul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  exact exp_nonneg_of_nonneg (t • A) (fun u v => mul_nonneg ht (hA u v)) i j

lemma exp_pos_of_pow_pos {Q : Matrix ι ι ℝ} (M : ℝ)
    (hA : ∀ u v, 0 ≤ (Q + M • (1 : Matrix ι ι ℝ)) u v)
    (d : ℕ) (hd : ∀ u v, 0 < ((Q + M • (1 : Matrix ι ι ℝ)) ^ d) u v) (i j : ι) :
    0 < NormedSpace.exp ((1 : ℝ) • Q) i j := by
  let A : Matrix ι ι ℝ := Q + M • (1 : Matrix ι ι ℝ)
  have hsplit : (1 : ℝ) • Q = (-M) • (1 : Matrix ι ι ℝ) + A := by
    ext u v; simp [A]
  rw [hsplit, exp_smul_one_mul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  refine mul_pos (Real.exp_pos _) ?_
  have hsum := exp_entry_hasSum A i j
  have hle : (d.factorial : ℝ)⁻¹ * (A ^ d) i j ≤ NormedSpace.exp A i j := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum d (fun n _ => mul_nonneg (by positivity) (mat_pow_nonneg A hA n i j))
  exact lt_of_lt_of_le (mul_pos (by positivity) (hd i j)) hle

lemma tv_step_contraction (P : Matrix ι ι ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hP : ∀ i j, δ ≤ P i j) (hPsum : ∀ i, ∑ j, P i j = 1)
    (p q : ι → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hne : Nonempty ι) :
    (∑ k, |(∑ i, p i * P i k) - (∑ i, q i * P i k)|) / 2 ≤
      (1 - δ) * ((∑ i, |p i - q i|) / 2) := by
  let u : ι → ℝ := fun i => max (p i - q i) 0
  let v : ι → ℝ := fun i => max (q i - p i) 0
  have hu : ∀ i, 0 ≤ u i := fun i => le_max_right _ _
  have hv : ∀ i, 0 ≤ v i := fun i => le_max_right _ _
  have huv_sub : ∀ i, u i - v i = p i - q i := by
    intro i; simp only [u, v]
    rcases le_total (p i) (q i) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have huv_add : ∀ i, u i + v i = |p i - q i| := by
    intro i; simp only [u, v]
    rcases le_total (p i) (q i) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum_eq : ∑ i, u i = ∑ i, v i := by
    have h0 : ∑ i, (u i - v i) = 0 := by
      simp_rw [huv_sub, Finset.sum_sub_distrib, hp, hq, sub_self]
    rw [Finset.sum_sub_distrib] at h0
    linarith
  set d : ℝ := (∑ i, |p i - q i|) / 2 with hd_def
  have hsu : ∑ i, u i = d := by
    have : ∑ i, u i + ∑ i, v i = ∑ i, |p i - q i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => huv_add i
    linarith [hd_def]
  have hsv : ∑ i, v i = d := by linarith
  have hd_nonneg : 0 ≤ d := div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (by norm_num)
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hdpos
  · have hpq : ∀ i, p i = q i := by
      have hsum0 : ∑ i, |p i - q i| = 0 := by linarith [hd_def]
      intro i
      have hi : |p i - q i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      linarith [abs_eq_zero.mp hi]
    simp [hpq, ← hd0]
  · have hpair : ∀ i j : ι, ∑ k, |P i k - P j k| ≤ 2 * (1 - δ) := by
      intro i j
      calc ∑ k, |P i k - P j k|
          = ∑ k, |(P i k - δ) - (P j k - δ)| := by
            refine Finset.sum_congr rfl fun k _ => by ring_nf
        _ ≤ ∑ k, ((P i k - δ) + (P j k - δ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 : 0 ≤ P i k - δ := sub_nonneg.mpr (hP i k)
            have h2 : 0 ≤ P j k - δ := sub_nonneg.mpr (hP j k)
            calc |(P i k - δ) - (P j k - δ)| ≤ |P i k - δ| + |P j k - δ| := abs_sub _ _
              _ = (P i k - δ) + (P j k - δ) := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
        _ = 2 * (1 - (Fintype.card ι : ℝ) * δ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hPsum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ 2 * (1 - δ) := by
            have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
              exact_mod_cast Fintype.card_pos_iff.mpr hne
            nlinarith
    have hrew : ∀ k, (∑ i, p i * P i k) - (∑ i, q i * P i k) =
        d⁻¹ * ∑ i, ∑ j, u i * v j * (P i k - P j k) := by
      intro k
      have h1 : (∑ i, p i * P i k) - (∑ i, q i * P i k) = ∑ i, (u i - v i) * P i k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [← sub_mul, huv_sub]
      have h2 : ∑ i, ∑ j, u i * v j * (P i k - P j k) = d * ∑ i, (u i - v i) * P i k := by
        have ha : ∑ i, ∑ j, u i * v j * (P i k - P j k) =
            (∑ i, u i * P i k) * (∑ j, v j) - (∑ i, u i) * (∑ j, v j * P j k) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        rw [ha, hsu, hsv, mul_comm _ d, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2, inv_mul_cancel_left₀ hdpos.ne']
    have htot : ∑ k, |(∑ i, p i * P i k) - (∑ i, q i * P i k)| ≤ 2 * (1 - δ) * d := by
      calc ∑ k, |(∑ i, p i * P i k) - (∑ i, q i * P i k)|
          = ∑ k, |d⁻¹ * ∑ i, ∑ j, u i * v j * (P i k - P j k)| := by simp_rw [hrew]
        _ = d⁻¹ * ∑ k, |∑ i, ∑ j, u i * v j * (P i k - P j k)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_pos (inv_pos.mpr hdpos)]
        _ ≤ d⁻¹ * ∑ k, ∑ i, ∑ j, u i * v j * |P i k - P j k| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.mpr hdpos.le)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hu i) (hv j))]
        _ = d⁻¹ * ∑ i, ∑ j, u i * v j * (∑ k, |P i k - P j k|) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
        _ ≤ d⁻¹ * ∑ i, ∑ j, u i * v j * (2 * (1 - δ)) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hpair i j) (mul_nonneg (hu i) (hv j)))
              (inv_nonneg.mpr hdpos.le)
        _ = 2 * (1 - δ) * d := by
            have : ∑ i, ∑ j, u i * v j * (2 * (1 - δ)) = (∑ i, u i) * (∑ j, v j) * (2 * (1 - δ)) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [this, hsu, hsv]
            field_simp [hdpos.ne']
    linarith

lemma mixingSet_nonempty_of_pos {Q : Matrix ι ι ℝ} (hQ : IsGen Q) (π : ι → ℝ)
    (hπstat : ∀ j, ∑ i, π i * Q i j = 0) (hπnonneg : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hne : Nonempty ι)
    (hpos : ∀ i j, 0 < NormedSpace.exp ((1 : ℝ) • Q) i j) :
    {t : ℝ | 0 ≤ t ∧ ∀ i, (∑ j, |NormedSpace.exp (t • Q) i j - π j|) / 2 ≤ (1 / 4 : ℝ)}.Nonempty := by
  let P1 := NormedSpace.exp ((1 : ℝ) • Q)
  have huniv : (Finset.univ : Finset (ι × ι)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (by obtain ⟨x⟩ := hne; exact ⟨(x, x)⟩)
  let δ : ℝ := (Finset.univ : Finset (ι × ι)).inf' huniv (fun p => P1 p.1 p.2)
  have hδpos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hpos p.1 p.2
  have hPδ : ∀ i j, δ ≤ P1 i j := fun i j => Finset.inf'_le _ (Finset.mem_univ (i, j))
  have hP1sum : ∀ i, ∑ j, P1 i j = 1 := fun i => exp_row_sum hQ 1 i
  have hδle1 : δ ≤ 1 := by
    obtain ⟨i0⟩ := hne
    have : δ ≤ ∑ j, P1 i0 j := by
      calc δ = P1 i0 i0 - (P1 i0 i0 - δ) := by ring
        _ ≤ P1 i0 i0 := by linarith [hPδ i0 i0]
        _ ≤ ∑ j, P1 i0 j := Finset.single_le_sum (fun j _ => (hpos i0 j).le) (Finset.mem_univ i0)
    linarith [hP1sum i0]
  have hind : ∀ n : ℕ, ∀ i : ι,
      (∑ j, |NormedSpace.exp ((n : ℝ) • Q) i j - π j|) / 2 ≤ (1 - δ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro i
      simp only [Nat.cast_zero, zero_smul, NormedSpace.exp_zero, pow_zero]
      have : ∑ j, |(1 : Matrix ι ι ℝ) i j - π j| ≤ 2 := by
        calc ∑ j, |(1 : Matrix ι ι ℝ) i j - π j|
            ≤ ∑ j, (|(1 : Matrix ι ι ℝ) i j| + |π j|) :=
              Finset.sum_le_sum fun j _ => abs_sub _ _
          _ = (∑ j, |(1 : Matrix ι ι ℝ) i j|) + ∑ j, |π j| := Finset.sum_add_distrib
          _ = 1 + 1 := by
              congr 1
              · simp [Matrix.one_apply, apply_ite abs]
              · simp [abs_of_nonneg (hπnonneg _), hπsum]
          _ = 2 := by norm_num
      linarith
    | succ n ih =>
      intro i
      have hmul : NormedSpace.exp (((n + 1 : ℕ) : ℝ) • Q) =
          NormedSpace.exp ((n : ℝ) • Q) * P1 := by
        have hcomm : Commute ((n : ℝ) • Q) ((1 : ℝ) • Q) := by
          simp [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul]
        rw [Nat.cast_add, Nat.cast_one, add_smul, Matrix.exp_add_of_commute _ _ hcomm]
      have hπ1 : ∀ k, π k = ∑ u, π u * P1 u k := fun k => (exp_stationary π hπstat 1 k).symm
      have hstep : (∑ k, |NormedSpace.exp (((n + 1 : ℕ) : ℝ) • Q) i k - π k|) / 2 ≤
          (1 - δ) * ((∑ u, |NormedSpace.exp ((n : ℝ) • Q) i u - π u|) / 2) := by
        have heq : ∀ k, NormedSpace.exp (((n + 1 : ℕ) : ℝ) • Q) i k - π k =
            (∑ u, NormedSpace.exp ((n : ℝ) • Q) i u * P1 u k) - (∑ u, π u * P1 u k) := by
          intro k
          rw [hmul, Matrix.mul_apply, ← hπ1 k]
        simp_rw [heq]
        exact tv_step_contraction P1 δ hδpos hPδ hP1sum
          (fun u => NormedSpace.exp ((n : ℝ) • Q) i u) π (exp_row_sum hQ n i) hπsum hne
      calc (∑ k, |NormedSpace.exp (((n + 1 : ℕ) : ℝ) • Q) i k - π k|) / 2
          ≤ (1 - δ) * ((∑ u, |NormedSpace.exp ((n : ℝ) • Q) i u - π u|) / 2) := hstep
        _ ≤ (1 - δ) * (1 - δ) ^ n :=
            mul_le_mul_of_nonneg_left (ih i) (sub_nonneg.mpr hδle1)
        _ = (1 - δ) ^ (n + 1) := by rw [pow_succ']
  have htend : Tendsto (fun n : ℕ => (1 - δ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδle1) (by linarith)
  have hev : ∀ᶠ n : ℕ in atTop, (1 - δ) ^ n < (1 / 4 : ℝ) :=
    htend.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(n : ℝ), Nat.cast_nonneg n, fun i => (hind n i).trans hn.le⟩

lemma tv_expectation_bound {p π : ι → ℝ} (hp : ∑ i, p i = 1) (hπ : ∑ i, π i = 1)
    (f : ι → ℝ) (a b : ℝ) (hf : ∀ i, a ≤ f i ∧ f i ≤ b) :
    |(∑ i, p i * f i) - (∑ i, π i * f i)| ≤ (b - a) * ((∑ i, |p i - π i|) / 2) := by
  let m : ℝ := (a + b) / 2
  have hrew : (∑ i, p i * f i) - (∑ i, π i * f i) = ∑ i, (p i - π i) * (f i - m) := by
    have h0 : ∑ i, (p i - π i) * m = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp, hπ, sub_self, zero_mul]
    rw [← Finset.sum_sub_distrib]
    calc ∑ i, (p i * f i - π i * f i)
        = ∑ i, (p i - π i) * f i - ∑ i, (p i - π i) * m := by
          rw [h0, sub_zero]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (p i - π i) * (f i - m) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew]
  calc |∑ i, (p i - π i) * (f i - m)|
      ≤ ∑ i, |(p i - π i) * (f i - m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |p i - π i| * ((b - a) / 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        dsimp only [m]
        constructor <;> linarith [(hf i).1, (hf i).2]
    _ = (b - a) * ((∑ i, |p i - π i|) / 2) := by
        rw [← Finset.sum_mul]; ring

lemma tv_subset_bound {p π : ι → ℝ} (hp : ∑ i, p i = 1) (hπ : ∑ i, π i = 1) (A : Finset ι) :
    |(∑ i ∈ A, p i) - (∑ i ∈ A, π i)| ≤ (∑ i, |p i - π i|) / 2 := by
  have h := tv_expectation_bound hp hπ (fun i => if i ∈ A then (1 : ℝ) else 0) 0 1 (fun i => by
    split_ifs <;> norm_num)
  simpa [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter] using h

lemma bottleneck_lower_bound {Q : Matrix ι ι ℝ} (hQ : IsGen Q) (π : ι → ℝ)
    (hπnonneg : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hrev : ∀ i j, π i * Q i j = π j * Q j i)
    (A : Finset ι)
    (t : ℝ) (ht : 0 ≤ t)
    (hmix : ∀ i, (∑ j, |NormedSpace.exp (t • Q) i j - π j|) / 2 ≤ (1 / 4 : ℝ)) :
    (1 - ∑ i ∈ A, π i - 1 / 4) * (∑ i ∈ A, π i) ≤
      t * (∑ i ∈ A, ∑ j ∈ Aᶜ, π i * Q i j) := by
  let πA : ℝ := ∑ i ∈ A, π i
  let φ : ℝ → ℝ := fun s => ∑ i ∈ A, ∑ j ∈ A, π i * NormedSpace.exp (s • Q) i j
  let φ' : ℝ → ℝ := fun s => ∑ i ∈ A, ∑ j ∈ A, π i * (Q * NormedSpace.exp (s • Q)) i j
  let φ'' : ℝ → ℝ := fun s => ∑ i ∈ A, ∑ j ∈ A, π i * (Q * (Q * NormedSpace.exp (s • Q))) i j
  have hφ' : ∀ s, HasDerivAt φ (φ' s) s := fun s =>
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_exp_entry' Q i j s).const_mul (π i)
  have hφ'' : ∀ s, HasDerivAt φ' (φ'' s) s := by
    intro s
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hmul : HasDerivAt (fun u => (Q * NormedSpace.exp (u • Q)) i j)
        ((Q * (Q * NormedSpace.exp (s • Q))) i j) s := by
      have h1 : ∀ u : ℝ, (Q * NormedSpace.exp (u • Q)) i j =
          ∑ k, Q i k * NormedSpace.exp (u • Q) k j := fun u => by rw [Matrix.mul_apply]
      simp_rw [h1]
      have h2 := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
        (hasDerivAt_exp_entry' Q k j s).const_mul (Q i k)
      simpa [Matrix.mul_apply] using h2
    exact hmul.const_mul (π i)
  have hφ''_nonneg : ∀ s : ℝ, 0 ≤ φ'' s := by
    intro s
    have hhalf : NormedSpace.exp (s • Q) =
        NormedSpace.exp ((s / 2) • Q) * NormedSpace.exp ((s / 2) • Q) := by
      have hcomm : Commute ((s / 2) • Q) ((s / 2) • Q) := Commute.refl _
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_halves]
    let P2 := NormedSpace.exp ((s / 2) • Q)
    have hP2Q : Q * P2 = P2 * Q := (exp_intertwine Q Q Q rfl (s / 2)).symm
    let v : ι → ℝ := fun u => ∑ i ∈ A, (P2 * Q) u i
    have hrew : φ'' s = ∑ u : ι, π u * (v u) ^ 2 := by
      have h1 : φ'' s = ∑ i ∈ A, ∑ j ∈ A, π i * ((Q * P2) * (P2 * Q)) i j := by
        have hmat : Q * (Q * NormedSpace.exp (s • Q)) = (Q * P2) * (P2 * Q) := by
          rw [hhalf]
          calc Q * (Q * (P2 * P2)) = (Q * (Q * P2)) * P2 := by simp [Matrix.mul_assoc]
            _ = (Q * (P2 * Q)) * P2 := by rw [hP2Q]
            _ = (Q * P2) * (Q * P2) := by simp [Matrix.mul_assoc]
            _ = (Q * P2) * (P2 * Q) := by rw [hP2Q]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hmat]
      rw [h1]
      have hrev2 : ∀ i u, π i * (Q * P2) i u = π u * (P2 * Q) u i := by
        intro i u
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        calc π i * (Q i k * P2 k u) = (π i * Q i k) * P2 k u := by ring
          _ = (π k * Q k i) * P2 k u := by rw [hrev i k]
          _ = (π k * P2 k u) * Q k i := by ring
          _ = (π u * P2 u k) * Q k i := by rw [exp_reversible π hrev (s / 2) k u]
          _ = π u * (P2 u k * Q k i) := by ring
      calc ∑ i ∈ A, ∑ j ∈ A, π i * ((Q * P2) * (P2 * Q)) i j
          = ∑ i ∈ A, ∑ j ∈ A, ∑ u : ι, (π i * (Q * P2) i u) * (P2 * Q) u j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ i ∈ A, ∑ j ∈ A, ∑ u : ι, π u * ((P2 * Q) u i * (P2 * Q) u j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun u _ => by rw [hrev2 i u]; ring
        _ = ∑ u : ι, π u * (v u) ^ 2 := by
            simp_rw [v, sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (hπnonneg u) (sq_nonneg _)
  have hmono : Monotone φ' :=
    monotone_of_deriv_nonneg (fun s => (hφ'' s).differentiableAt) (fun s => by
      rw [(hφ'' s).deriv]; exact hφ''_nonneg s)
  have hdiff : t * φ' 0 ≤ φ t - φ 0 := by
    let g : ℝ → ℝ := fun s => φ s - s * φ' 0
    have hgderiv : ∀ s : ℝ, HasDerivAt g (φ' s - φ' 0) s := fun s => by
      simpa [id] using (hφ' s).fun_sub ((hasDerivAt_id s).mul_const (φ' 0))
    have hmg : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hgderiv s).continuousAt.continuousWithinAt)
        (fun s _ => (hgderiv s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hgderiv s).deriv]
          exact sub_nonneg.mpr (hmono (Set.mem_Ici.mp (interior_subset hs))))
    have h0t := hmg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [g, zero_mul, sub_zero] at h0t
    linarith
  have hφ0 : φ 0 = πA := by
    simp [φ, πA, Matrix.one_apply]
  have hφ'0 : φ' 0 = -(∑ i ∈ A, ∑ j ∈ Aᶜ, π i * Q i j) := by
    simp only [φ', zero_smul, NormedSpace.exp_zero, mul_one]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htot : ∑ j ∈ A, π i * Q i j + ∑ j ∈ Aᶜ, π i * Q i j = 0 := by
      rw [Finset.sum_add_sum_compl, ← Finset.mul_sum, hQ.2 i, mul_zero]
    linarith
  have hupper : φ t ≤ (πA + 1 / 4) * πA := by
    have h1 : ∀ i ∈ A, ∑ j ∈ A, NormedSpace.exp (t • Q) i j ≤ πA + 1 / 4 := by
      intro i _
      have hb := tv_subset_bound (exp_row_sum hQ t i) hπsum A
      have hm := hmix i
      linarith [(abs_le.mp (hb.trans hm)).2]
    calc φ t = ∑ i ∈ A, π i * ∑ j ∈ A, NormedSpace.exp (t • Q) i j := by
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ A, π i * (πA + 1 / 4) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h1 i hi) (hπnonneg i)
      _ = (πA + 1 / 4) * πA := by rw [← Finset.sum_mul]; ring
  nlinarith

end CTMC

section Exclusion

noncomputable def siteWeight {N : ℕ} (ω : Fin N → ℝ) (x : Fin N) : ℝ :=
  ∏ i ∈ Finset.range x.val, siteRate ω i / (1 - siteRate ω (i + 1))

lemma equilibriumWeight_eq_prod_siteWeight {N k : ℕ} (ω : Fin N → ℝ) (η : Configuration N k) :
    equilibriumWeight ω η = ∏ x ∈ η.val, siteWeight ω x := rfl

lemma siteRate_of_lt {N : ℕ} (ω : Fin N → ℝ) {i : ℕ} (h : i < N) :
    siteRate ω i = ω ⟨i, h⟩ := dif_pos h

lemma siteWeight_pos {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1) (x : Fin N) :
    0 < siteWeight ω x := by
  refine Finset.prod_pos fun i hi => ?_
  have hiN : i < N := lt_trans (Finset.mem_range.mp hi) x.isLt
  have hi1N : i + 1 < N := lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) x.isLt
  rw [siteRate_of_lt ω hiN, siteRate_of_lt ω hi1N]
  exact div_pos (hω _).1 (sub_pos.mpr (hω _).2)

lemma siteWeight_step {N : ℕ} {ω : Fin N → ℝ} (x : Fin N) (hx : x.val + 1 < N) :
    siteWeight ω ⟨x.val + 1, hx⟩ = siteWeight ω x * (ω x / (1 - ω ⟨x.val + 1, hx⟩)) := by
  simp only [siteWeight, Finset.prod_range_succ, siteRate_of_lt ω x.isLt, siteRate_of_lt ω hx]

lemma siteWeight_step_mul {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (x : Fin N) (hx : x.val + 1 < N) :
    siteWeight ω x * ω x = siteWeight ω ⟨x.val + 1, hx⟩ * (1 - ω ⟨x.val + 1, hx⟩) := by
  rw [siteWeight_step x hx]
  have h1 : 1 - ω ⟨x.val + 1, hx⟩ ≠ 0 := (sub_pos.mpr (hω _).2).ne'
  field_simp [h1]

lemma siteWeight_ratio {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (x y : Fin N) (hxy : x.val ≤ y.val) :
    siteWeight ω x / siteWeight ω y =
      ((1 - ω y) / (1 - ω x)) *
        ∏ i ∈ Finset.Ico x.val y.val, if h : i < N then rateRatio (ω ⟨i, h⟩) else 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hxy
  induction d generalizing y with
  | zero =>
    have hxy' : x = y := Fin.ext (by omega)
    subst hxy'
    have h1 : 1 - ω x ≠ 0 := (sub_pos.mpr (hω x).2).ne'
    have h2 : siteWeight ω x ≠ 0 := (siteWeight_pos hω x).ne'
    simp [div_self h1, div_self h2]
  | succ d ih =>
    have hy' : x.val + d < N := by have := y.isLt; omega
    let y0 : Fin N := ⟨x.val + d, hy'⟩
    have hy_eq : y = ⟨y0.val + 1, by have := y.isLt; simp [y0]; omega⟩ := Fin.ext (by simp [y0]; omega)
    have hih := ih y0 (by simp [y0]) (by simp [y0])
    have hstep := siteWeight_step (ω := ω) y0 (by have := y.isLt; simp [y0]; omega : y0.val + 1 < N)
    rw [← hy_eq] at hstep
    have hIco : Finset.Ico x.val y.val = insert y0.val (Finset.Ico x.val y0.val) := by
      ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; simp only [y0]; omega
    rw [hIco, Finset.prod_insert (by simp [Finset.mem_Ico]), dif_pos y0.isLt]
    rw [hstep, ← div_div, hih]
    have hw0 : ω y0 ≠ 0 := (hω y0).1.ne'
    have h1x : 1 - ω x ≠ 0 := (sub_pos.mpr (hω x).2).ne'
    have h1y0 : 1 - ω y0 ≠ 0 := (sub_pos.mpr (hω y0).2).ne'
    have h1y : 1 - ω y ≠ 0 := (sub_pos.mpr (hω y).2).ne'
    simp only [rateRatio, Fin.eta]
    field_simp [hw0, h1x, h1y0, h1y]

lemma equilibriumWeight_pos {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (η : Configuration N k) : 0 < equilibriumWeight ω η :=
  Finset.prod_pos fun x _ => siteWeight_pos hω x

def leftConfig {N k : ℕ} (hk : k ≤ N) : Configuration N k :=
  ⟨Finset.univ.filter (fun x : Fin N => x.val < k), by
    have hcard : (Finset.univ.filter (fun x : Fin N => x.val < k)).card = k := by
      let f : Fin k ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
        fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
      have heq : Finset.univ.filter (fun x : Fin N => x.val < k) = Finset.univ.map f := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact hcard⟩

def rightConfig {N k : ℕ} (hk : k ≤ N) : Configuration N k :=
  ⟨Finset.univ.filter (fun x : Fin N => N - k ≤ x.val), by
    let f : Fin k ↪ Fin N := ⟨fun i => ⟨N - k + i.val, by omega⟩,
      fun i j h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩
    have heq : Finset.univ.filter (fun x : Fin N => N - k ≤ x.val) = Finset.univ.map f := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx; exact ⟨⟨x.val - (N - k), by omega⟩, Fin.ext (by change N - k + (x.val - (N - k)) = x.val; omega)⟩
      · rintro ⟨i, rfl⟩; change N - k ≤ N - k + i.val; omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

lemma nonempty_config {N k : ℕ} (hk : k ≤ N) : Nonempty (Configuration N k) :=
  ⟨leftConfig hk⟩

lemma equilibrium_pos {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (η : Configuration N k) : 0 < equilibrium ω η := by
  unfold equilibrium
  refine div_pos (equilibriumWeight_pos hω η) ?_
  exact Finset.sum_pos (fun ξ _ => equilibriumWeight_pos hω ξ) ⟨η, Finset.mem_univ η⟩

lemma equilibrium_sum_one {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (hk : k ≤ N) : ∑ η : Configuration N k, equilibrium ω η = 1 := by
  unfold equilibrium
  rw [← Finset.sum_div]
  have hpos : 0 < ∑ ξ : Configuration N k, equilibriumWeight ω ξ :=
    Finset.sum_pos (fun ξ _ => equilibriumWeight_pos hω ξ) ⟨leftConfig hk, Finset.mem_univ _⟩
  exact div_self hpos.ne'

def moveConfig {N k : ℕ} (η : Configuration N k) (x y : Fin N) : Configuration N k :=
  if h : x ∈ η.val ∧ y ∉ η.val then
    ⟨insert y (η.val.erase x), by
      have hy : y ∉ η.val.erase x := fun hm => h.2 (Finset.mem_of_mem_erase hm)
      rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem h.1, η.2]
      have hpos : 1 ≤ η.val.card := Finset.one_le_card.mpr ⟨x, h.1⟩
      omega⟩
  else η

lemma moveConfig_val {N k : ℕ} (η : Configuration N k) {x y : Fin N}
    (hx : x ∈ η.val) (hy : y ∉ η.val) :
    (moveConfig η x y).val = insert y (η.val.erase x) := by
  simp [moveConfig, hx, hy]

lemma moveConfig_eq_self {N k : ℕ} (η : Configuration N k) {x y : Fin N}
    (h : ¬ (x ∈ η.val ∧ y ∉ η.val)) :
    moveConfig η x y = η := dif_neg h

lemma moveConfig_ne_self {N k : ℕ} (η : Configuration N k) {x y : Fin N}
    (hx : x ∈ η.val) (hy : y ∉ η.val) :
    moveConfig η x y ≠ η := by
  intro heq
  have h1 : y ∈ (moveConfig η x y).val := by rw [moveConfig_val η hx hy]; exact Finset.mem_insert_self y _
  rw [heq] at h1
  exact hy h1

lemma moveConfig_inv {N k : ℕ} (η : Configuration N k) {x y : Fin N}
    (hx : x ∈ η.val) (hy : y ∉ η.val) :
    moveConfig (moveConfig η x y) y x = η := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hy' : y ∈ (moveConfig η x y).val := by
    rw [moveConfig_val η hx hy]; exact Finset.mem_insert_self y _
  have hx' : x ∉ (moveConfig η x y).val := by
    rw [moveConfig_val η hx hy, Finset.mem_insert]
    rintro (rfl | hm)
    · exact hxy rfl
    · exact (Finset.mem_erase.mp hm).1 rfl
  apply Subtype.ext
  rw [moveConfig_val _ hy' hx', moveConfig_val η hx hy]
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases hzx : z = x
  · subst hzx; simp [hx]
  · by_cases hzy : z = y
    · subst hzy; simp [hy, hxy.symm]
    · simp [hzx, hzy]

lemma equilibriumWeight_moveConfig {N k : ℕ} (ω : Fin N → ℝ) (η : Configuration N k)
    {x y : Fin N} (hx : x ∈ η.val) (hy : y ∉ η.val) :
    equilibriumWeight ω (moveConfig η x y) * siteWeight ω x =
      equilibriumWeight ω η * siteWeight ω y := by
  have hy' : y ∉ η.val.erase x := fun h => hy (Finset.mem_of_mem_erase h)
  simp only [equilibriumWeight_eq_prod_siteWeight, moveConfig_val η hx hy,
    Finset.prod_insert hy']
  rw [mul_assoc, Finset.prod_erase_mul _ _ hx, mul_comm]

lemma jumpRate_self {N k : ℕ} (ω : Fin N → ℝ) (η : Configuration N k) :
    jumpRate ω η η = 0 := by
  unfold jumpRate
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases h : y ∉ η.val ∧ η.val = insert y (η.val.erase x)
  · exfalso
    have hy : y ∈ η.val := by rw [h.2]; exact Finset.mem_insert_self y _
    exact h.1 hy
  · simp [h]

lemma insert_erase_eq_unique {N : ℕ} {s : Finset (Fin N)} {x₁ x₂ y₁ y₂ : Fin N}
    (hx₁ : x₁ ∈ s) (hy₁ : y₁ ∉ s) (hx₂ : x₂ ∈ s) (hy₂ : y₂ ∉ s)
    (heq : insert y₁ (s.erase x₁) = insert y₂ (s.erase x₂)) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hy : y₁ = y₂ := by
    have h1 : y₁ ∈ insert y₂ (s.erase x₂) := heq ▸ Finset.mem_insert_self y₁ _
    rcases Finset.mem_insert.mp h1 with rfl | h2
    · rfl
    · exact absurd (Finset.mem_of_mem_erase h2) hy₁
  subst hy
  have hx : x₁ = x₂ := by
    by_contra hne
    have h1 : x₂ ∈ insert y₁ (s.erase x₁) :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂⟩)
    rw [heq] at h1
    rcases Finset.mem_insert.mp h1 with rfl | h2
    · exact hy₁ hx₂
    · exact (Finset.mem_erase.mp h2).1 rfl
  exact ⟨hx, rfl⟩

noncomputable def bondRightGen {N k : ℕ} (ω : Fin N → ℝ) (i : Fin N) (h : i.val + 1 < N) :
    Matrix (Configuration N k) (Configuration N k) ℝ :=
  stepGen (fun η : Configuration N k => if i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val then ω i else 0)
    (fun η => moveConfig η i ⟨i.val + 1, h⟩)

noncomputable def bondLeftGen {N k : ℕ} (ω : Fin N → ℝ) (i : Fin N) (h : i.val + 1 < N) :
    Matrix (Configuration N k) (Configuration N k) ℝ :=
  stepGen
    (fun η : Configuration N k =>
      if ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val then 1 - ω ⟨i.val + 1, h⟩ else 0)
    (fun η => moveConfig η ⟨i.val + 1, h⟩ i)

lemma generator_eq_sum_bonds {N k : ℕ} (ω : Fin N → ℝ) :
    (generator ω : Matrix (Configuration N k) (Configuration N k) ℝ) =
      ∑ i : Fin N, if h : i.val + 1 < N then
        bondRightGen ω i h + bondLeftGen ω i h
      else (0 : Matrix (Configuration N k) (Configuration N k) ℝ) := by
  let Q2 : Matrix (Configuration N k) (Configuration N k) ℝ :=
    ∑ i : Fin N, if h : i.val + 1 < N then bondRightGen ω i h + bondLeftGen ω i h
      else (0 : Matrix (Configuration N k) (Configuration N k) ℝ)
  have hoff : ∀ η ξ : Configuration N k, η ≠ ξ → generator ω η ξ = Q2 η ξ := by
    intro η ξ hne
    have hQ1 : generator ω η ξ = jumpRate ω η ξ := if_neg hne
    rw [hQ1]
    simp only [Q2, Matrix.sum_apply]
    have hbond : ∀ i : Fin N,
        (if h : i.val + 1 < N then bondRightGen ω i h + bondLeftGen ω i h
          else (0 : Matrix (Configuration N k) (Configuration N k) ℝ)) η ξ =
        (if h : i.val + 1 < N then
          (if i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val ∧ ξ.val = insert ⟨i.val + 1, h⟩ (η.val.erase i)
            then ω i else 0) +
          (if ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val ∧ ξ.val = insert i (η.val.erase ⟨i.val + 1, h⟩)
            then 1 - ω ⟨i.val + 1, h⟩ else 0)
        else 0) := by
      intro i
      by_cases h : i.val + 1 < N
      · rw [dif_pos h, dif_pos h]
        simp only [Matrix.add_apply, bondRightGen, bondLeftGen, stepGen, hne.symm, ↓reduceIte, sub_zero]
        congr 1
        · by_cases hc : i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val
          · have h1 : (ξ = moveConfig η i ⟨i.val + 1, h⟩) ↔
                ξ.val = insert ⟨i.val + 1, h⟩ (η.val.erase i) := by
              rw [Subtype.ext_iff, moveConfig_val η hc.1 hc.2]
            simp [hc, h1]
          · rw [moveConfig_eq_self η hc, if_neg hne.symm]
            exact (if_neg fun h' => hc ⟨h'.1, h'.2.1⟩).symm
        · by_cases hc : ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val
          · have h1 : (ξ = moveConfig η ⟨i.val + 1, h⟩ i) ↔
                ξ.val = insert i (η.val.erase ⟨i.val + 1, h⟩) := by
              rw [Subtype.ext_iff, moveConfig_val η hc.1 hc.2]
            simp [hc, h1]
          · rw [moveConfig_eq_self η hc, if_neg hne.symm]
            exact (if_neg fun h' => hc ⟨h'.1, h'.2.1⟩).symm
      · rw [dif_neg h, dif_neg h]; rfl
    simp_rw [hbond]
    -- Split jumpRate into right jumps (x+1=y) and left jumps (y+1=x)
    have hsplit : jumpRate ω η ξ =
        (∑ x : Fin N, if h : x.val + 1 < N then
          if x ∈ η.val ∧ ⟨x.val + 1, h⟩ ∉ η.val ∧ ξ.val = insert ⟨x.val + 1, h⟩ (η.val.erase x)
            then ω x else 0 else 0) +
        (∑ y : Fin N, if h : y.val + 1 < N then
          if ⟨y.val + 1, h⟩ ∈ η.val ∧ y ∉ η.val ∧ ξ.val = insert y (η.val.erase ⟨y.val + 1, h⟩)
            then 1 - ω ⟨y.val + 1, h⟩ else 0 else 0) := by
      unfold jumpRate
      have hterm : ∀ x ∈ η.val, ∀ y : Fin N,
          (if y ∉ η.val ∧ ξ.val = insert y (η.val.erase x) then
            if x.val + 1 = y.val then ω x else if y.val + 1 = x.val then 1 - ω x else 0
          else 0) =
          (if y ∉ η.val ∧ ξ.val = insert y (η.val.erase x) ∧ x.val + 1 = y.val then ω x else 0) +
          (if y ∉ η.val ∧ ξ.val = insert y (η.val.erase x) ∧ y.val + 1 = x.val then 1 - ω x else 0) := by
        intro x _ y
        by_cases h1 : y ∉ η.val ∧ ξ.val = insert y (η.val.erase x)
        · by_cases h2 : x.val + 1 = y.val
          · have h3 : ¬ (y.val + 1 = x.val) := by omega
            simp [h1, h2, h3]
          · by_cases h3 : y.val + 1 = x.val <;> simp [h1, h2, h3]
        · rw [if_neg h1, if_neg (fun h' => h1 ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h1 ⟨h'.1, h'.2.1⟩), add_zero]
      calc ∑ x ∈ η.val, ∑ y : Fin N,
            (if y ∉ η.val ∧ ξ.val = insert y (η.val.erase x) then
              if x.val + 1 = y.val then ω x else if y.val + 1 = x.val then 1 - ω x else 0
            else 0)
          = (∑ x ∈ η.val, ∑ y : Fin N,
              if y ∉ η.val ∧ ξ.val = insert y (η.val.erase x) ∧ x.val + 1 = y.val then ω x else 0) +
            (∑ x ∈ η.val, ∑ y : Fin N,
              if y ∉ η.val ∧ ξ.val = insert y (η.val.erase x) ∧ y.val + 1 = x.val then 1 - ω x else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => hterm x hx y
        _ = _ := by
            congr 1
            · rw [← Finset.sum_subset (Finset.subset_univ η.val) (fun x _ hx => by
                by_cases h : x.val + 1 < N
                · rw [dif_pos h]; exact if_neg fun h' => hx h'.1
                · rw [dif_neg h])]
              refine Finset.sum_congr rfl fun x hx => ?_
              by_cases h : x.val + 1 < N
              · rw [dif_pos h]
                have huniq : ∀ y : Fin N, (x.val + 1 = y.val) ↔ y = ⟨x.val + 1, h⟩ := by
                  intro y; exact ⟨fun hy => Fin.ext hy.symm, fun hy => by rw [hy]⟩
                simp only [huniq, hx, true_and]
                rw [Finset.sum_eq_single ⟨x.val + 1, h⟩]
                · simp
                · intro y _ hy; simp [hy]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · rw [dif_neg h]
                refine Finset.sum_eq_zero fun y _ => ?_
                have : ¬ (x.val + 1 = y.val) := by omega
                simp [this]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases h : y.val + 1 < N
              · rw [dif_pos h]
                have huniq : ∀ x : Fin N, (y.val + 1 = x.val) ↔ x = ⟨y.val + 1, h⟩ := by
                  intro x; exact ⟨fun hx => Fin.ext hx.symm, fun hx => by rw [hx]⟩
                simp only [huniq]
                by_cases hmem : ⟨y.val + 1, h⟩ ∈ η.val
                · rw [Finset.sum_eq_single ⟨y.val + 1, h⟩]
                  · simp [hmem]
                  · intro x _ hx; simp [hx]
                  · intro hnot; exact absurd hmem hnot
                · simp only [hmem, false_and, ↓reduceIte]
                  refine Finset.sum_eq_zero fun x hx => ?_
                  have hne' : x ≠ ⟨y.val + 1, h⟩ := fun heq => hmem (heq ▸ hx)
                  simp [hne']
              · rw [dif_neg h]
                refine Finset.sum_eq_zero fun x _ => ?_
                have : ¬ (y.val + 1 = x.val) := by omega
                simp [this]
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hrow1 : ∀ η : Configuration N k, ∑ ξ : Configuration N k, generator ω η ξ = 0 := by
    intro η
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ η)]
    have hdiag : generator ω η η = -(∑ ζ, jumpRate ω η ζ) := if_pos rfl
    have hrest : ∑ ξ ∈ Finset.univ.erase η, generator ω η ξ = ∑ ζ, jumpRate ω η ζ := by
      have h1 : ∑ ξ ∈ Finset.univ.erase η, generator ω η ξ =
          ∑ ξ ∈ Finset.univ.erase η, jumpRate ω η ξ :=
        Finset.sum_congr rfl fun ξ hξ => if_neg (Finset.mem_erase.mp hξ).1.symm
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ η), jumpRate_self, zero_add]
    linarith
  have hrow2 : ∀ η, ∑ ξ, Q2 η ξ = 0 := by
    intro η
    simp only [Q2, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · simp only [Matrix.add_apply, Finset.sum_add_distrib, bondRightGen, bondLeftGen, stepGen,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self, add_zero]
    · simp
  ext η ξ
  by_cases hne : η = ξ
  · subst hne
    have h1 := hrow1 η
    have h2 := hrow2 η
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ η)] at h1 h2
    have heq : ∑ ζ ∈ Finset.univ.erase η, generator ω η ζ = ∑ ζ ∈ Finset.univ.erase η, Q2 η ζ :=
      Finset.sum_congr rfl fun ζ hζ => hoff η ζ (Finset.mem_erase.mp hζ).1.symm
    linarith
  · exact hoff η ξ hne

lemma isGen_generator {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1) :
    IsGen (generator ω : Matrix (Configuration N k) (Configuration N k) ℝ) := by
  rw [generator_eq_sum_bonds]
  refine isGen_sum Finset.univ _ fun i _ => ?_
  split_ifs with h
  · refine isGen_add (isGen_stepGen _ _ fun η => ?_) (isGen_stepGen _ _ fun η => ?_)
    · split_ifs
      · exact (hω i).1.le
      · exact le_rfl
    · split_ifs
      · exact sub_nonneg.mpr (hω _).2.le
      · exact le_rfl
  · exact isGen_zero

lemma reversible_generator {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (η ξ : Configuration N k) :
    equilibrium ω η * generator ω η ξ = equilibrium ω ξ * generator ω ξ η := by
  unfold equilibrium
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  rw [generator_eq_sum_bonds, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · by_cases heq : η = ξ
    · subst heq; rfl
    · simp only [Matrix.add_apply, bondRightGen, bondLeftGen, stepGen, heq, Ne.symm heq, ↓reduceIte,
        sub_zero, mul_add]
      rw [add_comm (equilibriumWeight ω ξ * _)]
      congr 1
      · by_cases h1 : i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val ∧ ξ = moveConfig η i ⟨i.val + 1, h⟩
        · obtain ⟨hi, hi1, rfl⟩ := h1
          have hi' : ⟨i.val + 1, h⟩ ∈ (moveConfig η i ⟨i.val + 1, h⟩).val := by
            rw [moveConfig_val η hi hi1]; exact Finset.mem_insert_self _ _
          have hi0' : i ∉ (moveConfig η i ⟨i.val + 1, h⟩).val := by
            rw [moveConfig_val η hi hi1, Finset.mem_insert]
            rintro (habs | hm)
            · have := congr_arg Fin.val habs; simp at this
            · exact (Finset.mem_erase.mp hm).1 rfl
          have hinv := moveConfig_inv η hi hi1
          simp only [hi, hi1, hi', hi0', hinv, and_self, ↓reduceIte]
          have hw := equilibriumWeight_moveConfig ω η hi hi1
          have hs := siteWeight_step_mul hω i h
          have hswpos : siteWeight ω i ≠ 0 := (siteWeight_pos hω i).ne'
          have hsw1pos : siteWeight ω ⟨i.val + 1, h⟩ ≠ 0 := (siteWeight_pos hω _).ne'
          -- W(η') * sw(i) = W(η) * sw(i+1) and sw(i) * ω(i) = sw(i+1) * (1 - ω(i+1))
          have hmul : equilibriumWeight ω η * ω i * siteWeight ω ⟨i.val + 1, h⟩ =
              equilibriumWeight ω (moveConfig η i ⟨i.val + 1, h⟩) * (1 - ω ⟨i.val + 1, h⟩) *
                siteWeight ω ⟨i.val + 1, h⟩ := by
            calc equilibriumWeight ω η * ω i * siteWeight ω ⟨i.val + 1, h⟩
                = (equilibriumWeight ω η * siteWeight ω ⟨i.val + 1, h⟩) * ω i := by ring
              _ = (equilibriumWeight ω (moveConfig η i ⟨i.val + 1, h⟩) * siteWeight ω i) * ω i := by rw [hw]
              _ = equilibriumWeight ω (moveConfig η i ⟨i.val + 1, h⟩) * (siteWeight ω i * ω i) := by ring
              _ = equilibriumWeight ω (moveConfig η i ⟨i.val + 1, h⟩) *
                    (siteWeight ω ⟨i.val + 1, h⟩ * (1 - ω ⟨i.val + 1, h⟩)) := by rw [hs]
              _ = _ := by ring
          exact mul_right_cancel₀ hsw1pos hmul
        · have h2 : ¬ (⟨i.val + 1, h⟩ ∈ ξ.val ∧ i ∉ ξ.val ∧ η = moveConfig ξ ⟨i.val + 1, h⟩ i) := by
            rintro ⟨hxi1, hxi, rfl⟩
            apply h1
            have hinv := moveConfig_inv ξ hxi1 hxi
            have hi : i ∈ (moveConfig ξ ⟨i.val + 1, h⟩ i).val := by
              rw [moveConfig_val ξ hxi1 hxi]; exact Finset.mem_insert_self _ _
            have hi1 : ⟨i.val + 1, h⟩ ∉ (moveConfig ξ ⟨i.val + 1, h⟩ i).val := by
              rw [moveConfig_val ξ hxi1 hxi, Finset.mem_insert]
              rintro (habs | hm)
              · have := congr_arg Fin.val habs; simp at this
              · exact (Finset.mem_erase.mp hm).1 rfl
            exact ⟨hi, hi1, hinv.symm⟩
          have hl : (if ξ = moveConfig η i ⟨i.val + 1, h⟩ then
              if i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val then ω i else 0 else 0) = 0 := by
            split_ifs with ha hb
            · exact absurd ⟨hb.1, hb.2, ha⟩ h1
            · rfl
            · rfl
          have hr : (if η = moveConfig ξ ⟨i.val + 1, h⟩ i then
              if ⟨i.val + 1, h⟩ ∈ ξ.val ∧ i ∉ ξ.val then 1 - ω ⟨i.val + 1, h⟩ else 0 else 0) = 0 := by
            split_ifs with ha hb
            · exact absurd ⟨hb.1, hb.2, ha⟩ h2
            · rfl
            · rfl
          rw [hl, hr, mul_zero, mul_zero]
      · by_cases h1 : ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val ∧ ξ = moveConfig η ⟨i.val + 1, h⟩ i
        · obtain ⟨hi1, hi, rfl⟩ := h1
          have hi' : i ∈ (moveConfig η ⟨i.val + 1, h⟩ i).val := by
            rw [moveConfig_val η hi1 hi]; exact Finset.mem_insert_self _ _
          have hi1' : ⟨i.val + 1, h⟩ ∉ (moveConfig η ⟨i.val + 1, h⟩ i).val := by
            rw [moveConfig_val η hi1 hi, Finset.mem_insert]
            rintro (habs | hm)
            · have := congr_arg Fin.val habs; simp at this
            · exact (Finset.mem_erase.mp hm).1 rfl
          have hinv := moveConfig_inv η hi1 hi
          simp only [hi1, hi, hi', hi1', hinv, and_self, ↓reduceIte]
          have hw := equilibriumWeight_moveConfig ω η hi1 hi
          have hs := siteWeight_step_mul hω i h
          have hswpos : siteWeight ω i ≠ 0 := (siteWeight_pos hω i).ne'
          have hmul : equilibriumWeight ω η * (1 - ω ⟨i.val + 1, h⟩) * siteWeight ω i =
              equilibriumWeight ω (moveConfig η ⟨i.val + 1, h⟩ i) * ω i * siteWeight ω i := by
            calc equilibriumWeight ω η * (1 - ω ⟨i.val + 1, h⟩) * siteWeight ω i
                = (equilibriumWeight ω η * siteWeight ω i) * (1 - ω ⟨i.val + 1, h⟩) := by ring
              _ = (equilibriumWeight ω (moveConfig η ⟨i.val + 1, h⟩ i) * siteWeight ω ⟨i.val + 1, h⟩) *
                    (1 - ω ⟨i.val + 1, h⟩) := by rw [hw]
              _ = equilibriumWeight ω (moveConfig η ⟨i.val + 1, h⟩ i) *
                    (siteWeight ω ⟨i.val + 1, h⟩ * (1 - ω ⟨i.val + 1, h⟩)) := by ring
              _ = equilibriumWeight ω (moveConfig η ⟨i.val + 1, h⟩ i) *
                    (siteWeight ω i * ω i) := by rw [← hs]
              _ = _ := by ring
          exact mul_right_cancel₀ hswpos hmul
        · have h2 : ¬ (i ∈ ξ.val ∧ ⟨i.val + 1, h⟩ ∉ ξ.val ∧ η = moveConfig ξ i ⟨i.val + 1, h⟩) := by
            rintro ⟨hxi, hxi1, rfl⟩
            apply h1
            have hinv := moveConfig_inv ξ hxi hxi1
            have hi1 : ⟨i.val + 1, h⟩ ∈ (moveConfig ξ i ⟨i.val + 1, h⟩).val := by
              rw [moveConfig_val ξ hxi hxi1]; exact Finset.mem_insert_self _ _
            have hi : i ∉ (moveConfig ξ i ⟨i.val + 1, h⟩).val := by
              rw [moveConfig_val ξ hxi hxi1, Finset.mem_insert]
              rintro (habs | hm)
              · have := congr_arg Fin.val habs; simp at this
              · exact (Finset.mem_erase.mp hm).1 rfl
            exact ⟨hi1, hi, hinv.symm⟩
          have hl : (if ξ = moveConfig η ⟨i.val + 1, h⟩ i then
              if ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val then 1 - ω ⟨i.val + 1, h⟩ else 0 else 0) = 0 := by
            split_ifs with ha hb
            · exact absurd ⟨hb.1, hb.2, ha⟩ h1
            · rfl
            · rfl
          have hr : (if η = moveConfig ξ i ⟨i.val + 1, h⟩ then
              if i ∈ ξ.val ∧ ⟨i.val + 1, h⟩ ∉ ξ.val then ω i else 0 else 0) = 0 := by
            split_ifs with ha hb
            · exact absurd ⟨hb.1, hb.2, ha⟩ h2
            · rfl
            · rfl
          rw [hl, hr, mul_zero, mul_zero]
  · simp

lemma stationary_generator {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (ξ : Configuration N k) :
    ∑ η : Configuration N k, equilibrium ω η * generator ω η ξ = 0 := by
  simp_rw [reversible_generator hω]
  rw [← Finset.mul_sum, (isGen_generator hω).2 ξ, mul_zero]

lemma mixingSet_nonempty_exclusion {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (hk : k ≤ N) :
    {t : ℝ | 0 ≤ t ∧ ∀ η : Configuration N k,
      (∑ ξ, |NormedSpace.exp (t • generator ω) η ξ - equilibrium ω ξ|) / 2 ≤ (1 / 4 : ℝ)}.Nonempty := by
  let Q : Matrix (Configuration N k) (Configuration N k) ℝ := generator ω
  have hQ : IsGen Q := isGen_generator hω
  let M : ℝ := (∑ η : Configuration N k, |Q η η|) + 1
  let A : Matrix (Configuration N k) (Configuration N k) ℝ := Q + M • (1 : Matrix _ _ ℝ)
  have hA_diag : ∀ η, 1 ≤ A η η := by
    intro η
    have hle : |Q η η| ≤ ∑ ζ : Configuration N k, |Q ζ ζ| :=
      Finset.single_le_sum (f := fun ζ : Configuration N k => |Q ζ ζ|)
        (fun ζ _ => abs_nonneg _) (Finset.mem_univ η)
    simp only [A, M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith [neg_abs_le (Q η η)]
  have hA_nonneg : ∀ η ξ, 0 ≤ A η ξ := by
    intro η ξ
    by_cases h : η = ξ
    · subst h; linarith [hA_diag η]
    · simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul,
        mul_zero, add_zero]
      exact hQ.1 η ξ h
  have hA_step_left : ∀ η (x : Fin N) (hx0 : 0 < x.val),
      x ∈ η.val → ⟨x.val - 1, by omega⟩ ∉ η.val →
      0 < A η (moveConfig η x ⟨x.val - 1, by omega⟩) := by
    intro η x hx0 hx hy
    have hne : η ≠ moveConfig η x ⟨x.val - 1, by omega⟩ := (moveConfig_ne_self η hx hy).symm
    have hAeq : A η (moveConfig η x ⟨x.val - 1, by omega⟩) =
        jumpRate ω η (moveConfig η x ⟨x.val - 1, by omega⟩) := by
      simp [A, Q, generator, hne]
    rw [hAeq]
    unfold jumpRate
    have hterm_nonneg : ∀ u ∈ η.val, ∀ v : Fin N,
        0 ≤ (if v ∉ η.val ∧ (moveConfig η x ⟨x.val - 1, by omega⟩).val = insert v (η.val.erase u) then
          if u.val + 1 = v.val then ω u else if v.val + 1 = u.val then 1 - ω u else 0 else 0) := by
      intro u _ v
      split_ifs
      · exact (hω u).1.le
      · exact sub_nonneg.mpr (hω u).2.le
      · exact le_rfl
      · exact le_rfl
    have hle : (1 - ω x) ≤ jumpRate ω η (moveConfig η x ⟨x.val - 1, by omega⟩) := by
      unfold jumpRate
      calc 1 - ω x
          = (if ⟨x.val - 1, by omega⟩ ∉ η.val ∧
              (moveConfig η x ⟨x.val - 1, by omega⟩).val = insert ⟨x.val - 1, by omega⟩ (η.val.erase x) then
              if x.val + 1 = x.val - 1 then ω x else if (x.val - 1) + 1 = x.val then 1 - ω x else 0
            else 0) := by
              rw [moveConfig_val η hx hy]
              have h1 : ¬ (x.val + 1 = x.val - 1) := by omega
              have h2 : x.val - 1 + 1 = x.val := by omega
              simp [hy, h1, h2]
        _ ≤ ∑ y : Fin N, _ :=
            Finset.single_le_sum (fun v _ => hterm_nonneg x hx v) (Finset.mem_univ _)
        _ ≤ _ :=
            Finset.single_le_sum (fun u hu => Finset.sum_nonneg fun v _ => hterm_nonneg u hu v) hx
    exact lt_of_lt_of_le (sub_pos.mpr (hω x).2) hle
  have hA_rev : ∀ η ξ, equilibrium ω η * A η ξ = equilibrium ω ξ * A ξ η := by
    intro η ξ
    by_cases h : η = ξ
    · subst h; rfl
    · simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne h,
        Matrix.one_apply_ne (Ne.symm h), smul_eq_mul, mul_zero, add_zero]
      exact reversible_generator hω η ξ
  have hpow_rev : ∀ n η ξ, equilibrium ω η * (A ^ n) η ξ = equilibrium ω ξ * (A ^ n) ξ η := by
    intro n
    induction n with
    | zero =>
      intro η ξ
      by_cases h : η = ξ
      · subst h; simp
      · simp [Matrix.one_apply, h, Ne.symm h]
    | succ n ih =>
      intro η ξ
      nth_rw 1 [pow_succ]
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ _ => ?_
      calc equilibrium ω η * ((A ^ n) η ζ * A ζ ξ)
          = (equilibrium ω η * (A ^ n) η ζ) * A ζ ξ := by ring
        _ = (equilibrium ω ζ * (A ^ n) ζ η) * A ζ ξ := by rw [ih η ζ]
        _ = (equilibrium ω ζ * A ζ ξ) * (A ^ n) ζ η := by ring
        _ = (equilibrium ω ξ * A ξ ζ) * (A ^ n) ζ η := by rw [hA_rev ζ ξ]
        _ = equilibrium ω ξ * (A ξ ζ * (A ^ n) ζ η) := by ring
  have hpow_mono : ∀ n m η ξ, n ≤ m → 0 < (A ^ n) η ξ → 0 < (A ^ m) η ξ := by
    intro n m η ξ hnm hpos
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
    clear hnm
    induction r with
    | zero => simpa using hpos
    | succ r ih =>
      rw [← Nat.add_assoc, pow_succ, Matrix.mul_apply]
      have hterm : (A ^ (n + r)) η ξ * A ξ ξ ≤ ∑ ζ, (A ^ (n + r)) η ζ * A ζ ξ :=
        Finset.single_le_sum (fun ζ _ => mul_nonneg (mat_pow_nonneg A hA_nonneg _ η ζ) (hA_nonneg ζ ξ))
          (Finset.mem_univ ξ)
      exact lt_of_lt_of_le (mul_pos ih (by linarith [hA_diag ξ])) hterm
  have hreach_left : ∀ m : ℕ, ∀ η : Configuration N k,
      (∑ x ∈ η.val, x.val) ≤ m → 0 < (A ^ m) η (leftConfig hk) := by
    intro m
    induction m with
    | zero =>
      intro η hm
      have hzero : ∀ x ∈ η.val, x.val = 0 := fun x hx => by
        have := Finset.single_le_sum (f := fun z : Fin N => z.val) (fun _ _ => Nat.zero_le _) hx
        omega
      have heq : η = leftConfig hk := by
        apply Subtype.ext
        have hsub : η.val ⊆ (leftConfig hk).val := by
          intro x hx
          simp only [leftConfig, Finset.mem_filter, Finset.mem_univ, true_and]
          have hx0 := hzero x hx
          have hkpos : 0 < k := by rw [← η.2]; exact Finset.card_pos.mpr ⟨x, hx⟩
          omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [η.2, (leftConfig hk).2])
      subst heq
      simp [Matrix.one_apply]
    | succ m ih =>
      intro η hm
      by_cases heq : η = leftConfig hk
      · subst heq
        exact hpow_mono 0 (m + 1) _ _ (Nat.zero_le _) (by simp [Matrix.one_apply])
      · -- There exists x ∈ η.val with x.val > 0 and x - 1 ∉ η.val
        have hex : ∃ x ∈ η.val, ∃ hx0 : 0 < x.val, ⟨x.val - 1, by omega⟩ ∉ η.val := by
          by_contra hall
          push_neg at hall
          have hdown : ∀ n : ℕ, ∀ x ∈ η.val, ∀ (hnx : n ≤ x.val), ⟨n, by have := x.isLt; omega⟩ ∈ η.val := by
            intro n x hx hnx
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnx
            induction d generalizing x with
            | zero =>
              have : (⟨n, by have := x.isLt; omega⟩ : Fin N) = x := Fin.ext (by dsimp; omega)
              rwa [this]
            | succ d ihd =>
              have hx0 : 0 < x.val := by omega
              let xPrev : Fin N := ⟨x.val - 1, by have := x.isLt; omega⟩
              have hprev : xPrev ∈ η.val := hall x hx hx0
              have hxPrev : xPrev.val = x.val - 1 := rfl
              exact ihd xPrev hprev (by omega) (by omega)
          have hsub : η.val ⊆ (leftConfig hk).val := by
            intro x hx
            simp only [leftConfig, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            push_neg at hge
            have hle : k + 1 ≤ η.val.card := by
              let f : Fin (k + 1) ↪ Fin N := ⟨fun i => ⟨i.val, by have := x.isLt; have := i.isLt; omega⟩,
                fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
              have hmap : Finset.univ.map f ⊆ η.val := by
                intro z hz
                rw [Finset.mem_map] at hz
                obtain ⟨i, _, rfl⟩ := hz
                exact hdown i.val x hx (by have := i.isLt; omega)
              calc k + 1 = (Finset.univ.map f).card := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
                _ ≤ η.val.card := Finset.card_le_card hmap
            omega
          exact heq (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [η.2, (leftConfig hk).2])))
        obtain ⟨x, hx, hx0, hy⟩ := hex
        let η' := moveConfig η x ⟨x.val - 1, by omega⟩
        have hsum' : ∑ z ∈ η'.val, z.val ≤ m := by
          have hy' : ⟨x.val - 1, by omega⟩ ∉ η.val.erase x :=
            fun hm' => hy (Finset.mem_of_mem_erase hm')
          have heqsum : (∑ z ∈ η'.val, z.val) + 1 = ∑ z ∈ η.val, z.val := by
            simp only [η', moveConfig_val η hx hy, Finset.sum_insert hy']
            have h1 := Finset.add_sum_erase η.val (fun z : Fin N => z.val) hx
            omega
          omega
        have hstep := hA_step_left η x hx0 hx hy
        have hrest := ih η' hsum'
        rw [pow_succ', Matrix.mul_apply]
        have hle : A η η' * (A ^ m) η' (leftConfig hk) ≤ ∑ ζ, A η ζ * (A ^ m) ζ (leftConfig hk) :=
          Finset.single_le_sum (fun ζ _ => mul_nonneg (hA_nonneg η ζ) (mat_pow_nonneg A hA_nonneg m ζ _))
            (Finset.mem_univ η')
        exact lt_of_lt_of_le (mul_pos hstep hrest) hle
  have hd_pos : ∀ η ξ : Configuration N k, 0 < (A ^ (k * N + k * N)) η ξ := by
    intro η ξ
    have hη : ∑ x ∈ η.val, x.val ≤ k * N := by
      calc ∑ x ∈ η.val, x.val ≤ ∑ _x ∈ η.val, N := Finset.sum_le_sum fun x _ => x.isLt.le
        _ = k * N := by rw [Finset.sum_const, η.2, smul_eq_mul]
    have hξ : ∑ x ∈ ξ.val, x.val ≤ k * N := by
      calc ∑ x ∈ ξ.val, x.val ≤ ∑ _x ∈ ξ.val, N := Finset.sum_le_sum fun x _ => x.isLt.le
        _ = k * N := by rw [Finset.sum_const, ξ.2, smul_eq_mul]
    have h1 := hreach_left (k * N) η hη
    have h2' := hreach_left (k * N) ξ hξ
    have h2 : 0 < (A ^ (k * N)) (leftConfig hk) ξ := by
      have hr := hpow_rev (k * N) ξ (leftConfig hk)
      have hpos1 : 0 < equilibrium ω ξ * (A ^ (k * N)) ξ (leftConfig hk) :=
        mul_pos (equilibrium_pos hω ξ) h2'
      rw [hr] at hpos1
      exact pos_of_mul_pos_right hpos1 (equilibrium_pos hω _).le
    rw [pow_add, Matrix.mul_apply]
    have hle : (A ^ (k * N)) η (leftConfig hk) * (A ^ (k * N)) (leftConfig hk) ξ ≤
        ∑ ζ, (A ^ (k * N)) η ζ * (A ^ (k * N)) ζ ξ :=
      Finset.single_le_sum
        (fun ζ _ => mul_nonneg (mat_pow_nonneg A hA_nonneg _ η ζ) (mat_pow_nonneg A hA_nonneg _ ζ ξ))
        (Finset.mem_univ (leftConfig hk))
    exact lt_of_lt_of_le (mul_pos h1 h2) hle
  exact mixingSet_nonempty_of_pos hQ (equilibrium ω) (stationary_generator hω)
    (fun η => (equilibrium_pos hω η).le) (equilibrium_sum_one hω hk) (nonempty_config hk)
    (fun η ξ => exp_pos_of_pow_pos M hA_nonneg (k * N + k * N) hd_pos η ξ)

-- Deterministic Lower Bound 1: Ballistic Transport

lemma sum_val_bounds {N k : ℕ} (hk : k ≤ N) (η : Configuration N k) :
    (∑ x ∈ (leftConfig hk).val, (x.val : ℝ)) ≤ (∑ x ∈ η.val, (x.val : ℝ)) ∧
    (∑ x ∈ η.val, (x.val : ℝ)) ≤ (∑ x ∈ (rightConfig hk).val, (x.val : ℝ)) := by
  let e : Fin k ↪o Fin N := η.val.orderEmbOfFin η.2
  have hsum_η : ∑ x ∈ η.val, (x.val : ℝ) = ∑ i : Fin k, ((e i).val : ℝ) := by
    have hrange : η.val = Finset.univ.map e.toEmbedding := by
      ext x; simp [e, Finset.mem_map]
    rw [hrange, Finset.sum_map]
    rfl
  have hsum_l : ∑ x ∈ (leftConfig hk).val, (x.val : ℝ) = ∑ i : Fin k, (i.val : ℝ) := by
    let f : Fin k ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
      fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
    have heq : (leftConfig hk).val = Finset.univ.map f := by
      ext x
      simp only [leftConfig, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [heq, Finset.sum_map]; rfl
  have hsum_r : ∑ x ∈ (rightConfig hk).val, (x.val : ℝ) = ∑ i : Fin k, ((N - k + i.val : ℕ) : ℝ) := by
    let f : Fin k ↪ Fin N := ⟨fun i => ⟨N - k + i.val, by omega⟩,
      fun i j h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩
    have heq : (rightConfig hk).val = Finset.univ.map f := by
      ext x
      simp only [rightConfig, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hx => ⟨⟨x.val - (N - k), by omega⟩, Fin.ext (by change N - k + (x.val - (N - k)) = x.val; omega)⟩,
        fun ⟨i, hi⟩ => by rw [← hi]; change N - k ≤ N - k + i.val; omega⟩
    rw [heq, Finset.sum_map]; rfl
  have hlo : ∀ i : Fin k, i.val ≤ (e i).val := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 : (e ⟨i, by omega⟩).val < (e ⟨i + 1, hi⟩).val :=
        e.strictMono (show (⟨i, by omega⟩ : Fin k) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      have h2 := ih (by omega)
      dsimp at h2 ⊢
      omega
  have hhi : ∀ i : Fin k, (e i).val ≤ N - k + i.val := by
    intro i
    have haux : ∀ d : ℕ, ∀ j : Fin k, k - 1 - j.val = d → (e j).val ≤ N - 1 - d := by
      intro d
      induction d with
      | zero =>
        intro j _
        have := (e j).isLt; omega
      | succ d ihd =>
        intro j hj
        have hj1 : j.val + 1 < k := by omega
        have hlt : (e j).val < (e ⟨j.val + 1, hj1⟩).val :=
          e.strictMono (show j < ⟨j.val + 1, hj1⟩ from Nat.lt_succ_self j.val)
        have hnext := ihd ⟨j.val + 1, hj1⟩ (by simp; omega)
        omega
    have h1 := haux (k - 1 - i.val) i rfl
    omega
  rw [hsum_η, hsum_l, hsum_r]
  exact ⟨Finset.sum_le_sum fun i _ => by exact_mod_cast hlo i,
    Finset.sum_le_sum fun i _ => by exact_mod_cast hhi i⟩

lemma sum_val_right_sub_left {N k : ℕ} (hk : k ≤ N) :
    (∑ x ∈ (rightConfig hk).val, (x.val : ℝ)) - (∑ x ∈ (leftConfig hk).val, (x.val : ℝ)) =
      (k : ℝ) * ((N : ℝ) - (k : ℝ)) := by
  have hsum_l : ∑ x ∈ (leftConfig hk).val, (x.val : ℝ) = ∑ i : Fin k, (i.val : ℝ) := by
    let f : Fin k ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
      fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
    have heq : (leftConfig hk).val = Finset.univ.map f := by
      ext x
      simp only [leftConfig, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [heq, Finset.sum_map]; rfl
  have hsum_r : ∑ x ∈ (rightConfig hk).val, (x.val : ℝ) = ∑ i : Fin k, ((N - k + i.val : ℕ) : ℝ) := by
    let f : Fin k ↪ Fin N := ⟨fun i => ⟨N - k + i.val, by omega⟩,
      fun i j h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩
    have heq : (rightConfig hk).val = Finset.univ.map f := by
      ext x
      simp only [rightConfig, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hx => ⟨⟨x.val - (N - k), by omega⟩, Fin.ext (by change N - k + (x.val - (N - k)) = x.val; omega)⟩,
        fun ⟨i, hi⟩ => by rw [← hi]; change N - k ≤ N - k + i.val; omega⟩
    rw [heq, Finset.sum_map]; rfl
  rw [hsum_r, hsum_l, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin k, ((N - k + i.val : ℕ) : ℝ) - (i.val : ℝ) = (N : ℝ) - (k : ℝ) := by
    intro i; rw [Nat.cast_add, Nat.cast_sub hk]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma mixingTime_ge_ballistic {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) :
    ((N : ℝ) - (k : ℝ)) / 4 ≤ mixingTime k ω := by
  have hkN : k ≤ N := by omega
  unfold mixingTime
  refine le_csInf (mixingSet_nonempty_exclusion hω hkN) ?_
  rintro t ⟨ht, hmix⟩
  let Q := (generator ω : Matrix (Configuration N k) (Configuration N k) ℝ)
  let F : Configuration N k → ℝ := fun η => ∑ x ∈ η.val, (x.val : ℝ)
  have hQ : IsGen Q := isGen_generator hω
  have hQF_bound : ∀ η : Configuration N k, |(Q *ᵥ F) η| ≤ (k : ℝ) := by
    intro η
    have hmul : (Q *ᵥ F) η =
        (∑ i : Fin N, if h : i.val + 1 < N then
          if i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val then ω i else 0 else 0) -
        (∑ i : Fin N, if h : i.val + 1 < N then
          if ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val then 1 - ω ⟨i.val + 1, h⟩ else 0 else 0) := by
      simp only [Q, generator_eq_sum_bonds, Matrix.sum_mulVec, Finset.sum_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i.val + 1 < N
      · rw [dif_pos h, dif_pos h, dif_pos h]
        simp only [Matrix.add_mulVec, Pi.add_apply, bondRightGen, bondLeftGen, stepGen_mulVec]
        have hR : (if i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val then ω i else 0) *
            (F (moveConfig η i ⟨i.val + 1, h⟩) - F η) =
            (if i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val then ω i else 0) := by
          by_cases hc : i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val
          · rw [if_pos hc]
            have hdiff : F (moveConfig η i ⟨i.val + 1, h⟩) - F η = 1 := by
              have hnot : ⟨i.val + 1, h⟩ ∉ η.val.erase i :=
                fun hm => hc.2 (Finset.mem_of_mem_erase hm)
              simp only [F, moveConfig_val η hc.1 hc.2, Finset.sum_insert hnot]
              have h1 := Finset.add_sum_erase η.val (fun z : Fin N => (z.val : ℝ)) hc.1
              have hval : ((⟨i.val + 1, h⟩ : Fin N).val : ℝ) = (i.val : ℝ) + 1 := by simp
              rw [hval]
              linarith
            rw [hdiff, mul_one]
          · simp [hc]
        have hL : (if ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val then 1 - ω ⟨i.val + 1, h⟩ else 0) *
            (F (moveConfig η ⟨i.val + 1, h⟩ i) - F η) =
            -(if ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val then 1 - ω ⟨i.val + 1, h⟩ else 0) := by
          by_cases hc : ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val
          · rw [if_pos hc]
            have hdiff : F (moveConfig η ⟨i.val + 1, h⟩ i) - F η = -1 := by
              have hnot : i ∉ η.val.erase ⟨i.val + 1, h⟩ :=
                fun hm => hc.2 (Finset.mem_of_mem_erase hm)
              simp only [F, moveConfig_val η hc.1 hc.2, Finset.sum_insert hnot]
              have h1 := Finset.add_sum_erase η.val (fun z : Fin N => (z.val : ℝ)) hc.1
              have hval : ((⟨i.val + 1, h⟩ : Fin N).val : ℝ) = (i.val : ℝ) + 1 := by simp
              rw [hval] at h1
              linarith
            rw [hdiff]; ring
          · simp [hc]
        rw [hR, hL]; ring
      · rw [dif_neg h, dif_neg h, dif_neg h]; simp
    rw [hmul]
    have hR0 : 0 ≤ ∑ i : Fin N, if h : i.val + 1 < N then
        if i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val then ω i else 0 else 0 :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> linarith [(hω i).1]
    have hRk : (∑ i : Fin N, if h : i.val + 1 < N then
        if i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val then ω i else 0 else 0) ≤ (k : ℝ) := by
      calc _ ≤ ∑ i : Fin N, if i ∈ η.val then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with h1 h2 h3
            · exact (hω i).2.le
            · exfalso; exact h3 h2.1
            · norm_num
            · exact le_rfl
            · norm_num
            · exact le_rfl
        _ = (k : ℝ) := by simp [Finset.sum_ite_mem, η.2]
    have hL0 : 0 ≤ ∑ i : Fin N, if h : i.val + 1 < N then
        if ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val then 1 - ω ⟨i.val + 1, h⟩ else 0 else 0 :=
      Finset.sum_nonneg fun i _ => by
        split_ifs with h
        · exact sub_nonneg.mpr (hω _).2.le
        · exact le_rfl
        · exact le_rfl
    have hLk : (∑ i : Fin N, if h : i.val + 1 < N then
        if ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val then 1 - ω ⟨i.val + 1, h⟩ else 0 else 0) ≤ (k : ℝ) := by
      let f : Fin N → ℝ := fun x => if x ∈ η.val then 1 else 0
      calc _ ≤ ∑ i : Fin N, if h : i.val + 1 < N then f ⟨i.val + 1, h⟩ else 0 := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with h1 h2
            · simp only [f, h2.1, ↓reduceIte]; linarith [(hω ⟨i.val + 1, h1⟩).1]
            · simp only [f]; split_ifs <;> norm_num
            · exact le_rfl
        _ ≤ ∑ x : Fin N, f x := by
            have h1 : (∑ i : Fin N, if h : i.val + 1 < N then f ⟨i.val + 1, h⟩ else 0) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val + 1 < N),
                  if h : i.val + 1 < N then f ⟨i.val + 1, h⟩ else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
            rw [h1]
            have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val + 1 < N),
                  if h : i.val + 1 < N then f ⟨i.val + 1, h⟩ else 0) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin N => 0 < x.val), f x := by
              refine Finset.sum_bij' (fun i hi => ⟨i.val + 1, (Finset.mem_filter.mp hi).2⟩)
                (fun x hx => ⟨x.val - 1, by have := (Finset.mem_filter.mp hx).2; omega⟩)
                (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
                (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  dsimp; have := (Finset.mem_filter.mp hx).2; have := x.isLt; omega⟩)
                (fun i _ => Fin.ext (by simp))
                (fun x hx => Fin.ext (by have := (Finset.mem_filter.mp hx).2; simp; omega))
                (fun i hi => by rw [dif_pos (Finset.mem_filter.mp hi).2])
            rw [h2]
            exact Finset.sum_le_univ_sum_of_nonneg fun x => by simp only [f]; split_ifs <;> norm_num
        _ = (k : ℝ) := by simp [f, Finset.sum_ite_mem, η.2]
    rw [abs_le]
    constructor <;> linarith
  have hdrift : ∀ η₀ : Configuration N k,
      |(∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - F η₀| ≤ (k : ℝ) * t := by
    intro η₀
    let g : ℝ → ℝ := fun s => ∑ ξ, NormedSpace.exp (s • Q) η₀ ξ * F ξ
    have hg : ∀ s : ℝ, HasDerivAt g (∑ ζ, NormedSpace.exp (s • Q) η₀ ζ * (Q *ᵥ F) ζ) s := by
      intro s
      have h1 : HasDerivAt g (∑ ξ, (NormedSpace.exp (s • Q) * Q) η₀ ξ * F ξ) s :=
        HasDerivAt.fun_sum fun ξ _ => (hasDerivAt_exp_entry Q η₀ ξ s).mul_const (F ξ)
      convert h1 using 1
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun ξ _ => by ring
    have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, |deriv g s| ≤ (k : ℝ) := by
      intro s hs
      rw [(hg s).deriv]
      calc |∑ ζ, NormedSpace.exp (s • Q) η₀ ζ * (Q *ᵥ F) ζ|
          ≤ ∑ ζ, |NormedSpace.exp (s • Q) η₀ ζ * (Q *ᵥ F) ζ| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ζ, NormedSpace.exp (s • Q) η₀ ζ * |(Q *ᵥ F) ζ| := by
            refine Finset.sum_congr rfl fun ζ _ => by
              rw [abs_mul, abs_of_nonneg (exp_nonneg_of_isGen hQ s hs.1 η₀ ζ)]
        _ ≤ ∑ ζ, NormedSpace.exp (s • Q) η₀ ζ * (k : ℝ) :=
            Finset.sum_le_sum fun ζ _ =>
              mul_le_mul_of_nonneg_left (hQF_bound ζ) (exp_nonneg_of_isGen hQ s hs.1 η₀ ζ)
        _ = (k : ℝ) := by rw [← Finset.sum_mul, exp_row_sum hQ s η₀, one_mul]
    have hmvt : ‖g t - g 0‖ ≤ (k : ℝ) * ‖t - 0‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hg s).differentiableAt)
        (fun s hs => by simpa [Real.norm_eq_abs] using hg_bound s hs) (convex_Icc 0 t)
        (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
    have hg0 : g 0 = F η₀ := by simp [g, Matrix.one_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht, hg0] at hmvt
    exact hmvt
  let μF : ℝ := ∑ ξ, equilibrium ω ξ * F ξ
  have hdiff_lr : F (rightConfig hkN) - F (leftConfig hkN) = (k : ℝ) * ((N : ℝ) - (k : ℝ)) :=
    sum_val_right_sub_left hkN
  have hfar : ∃ η₀ : Configuration N k, ((k : ℝ) * ((N : ℝ) - (k : ℝ))) / 2 ≤ |F η₀ - μF| := by
    by_cases h : ((k : ℝ) * ((N : ℝ) - (k : ℝ))) / 2 ≤ |F (rightConfig hkN) - μF|
    · exact ⟨rightConfig hkN, h⟩
    · refine ⟨leftConfig hkN, ?_⟩
      have htri : F (rightConfig hkN) - F (leftConfig hkN) ≤
          |F (rightConfig hkN) - μF| + |F (leftConfig hkN) - μF| := by
        calc F (rightConfig hkN) - F (leftConfig hkN)
            = (F (rightConfig hkN) - μF) + (μF - F (leftConfig hkN)) := by ring
          _ ≤ |F (rightConfig hkN) - μF| + |μF - F (leftConfig hkN)| := add_le_add (le_abs_self _) (le_abs_self _)
          _ = |F (rightConfig hkN) - μF| + |F (leftConfig hkN) - μF| := by rw [abs_sub_comm μF]
      linarith
  obtain ⟨η₀, hη₀⟩ := hfar
  have htv := tv_expectation_bound (exp_row_sum hQ t η₀) (equilibrium_sum_one hω hkN)
    F (F (leftConfig hkN)) (F (rightConfig hkN)) (fun ξ => sum_val_bounds hkN ξ)
  have htv' : |(∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - μF| ≤
      ((k : ℝ) * ((N : ℝ) - (k : ℝ))) / 4 := by
    calc |(∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - μF|
        ≤ (F (rightConfig hkN) - F (leftConfig hkN)) *
            ((∑ ξ, |NormedSpace.exp (t • Q) η₀ ξ - equilibrium ω ξ|) / 2) := htv
      _ ≤ (F (rightConfig hkN) - F (leftConfig hkN)) * (1 / 4) := by
            refine mul_le_mul_of_nonneg_left (hmix η₀) ?_
            rw [hdiff_lr]
            exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (by exact_mod_cast hkN))
      _ = ((k : ℝ) * ((N : ℝ) - (k : ℝ))) / 4 := by rw [hdiff_lr]; ring
  have hcomb : ((k : ℝ) * ((N : ℝ) - (k : ℝ))) / 4 ≤ (k : ℝ) * t := by
    have htri : |F η₀ - μF| ≤ |(∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - F η₀| +
        |(∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - μF| := by
      have : F η₀ - μF = ((∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - μF) -
          ((∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - F η₀) := by ring
      rw [this]
      linarith [abs_sub ((∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - μF)
        ((∑ ξ, NormedSpace.exp (t • Q) η₀ ξ * F ξ) - F η₀)]
    linarith [hdrift η₀]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  nlinarith

-- Deterministic Lower Bound 2: Single-Trap Bottleneck

lemma bondRightGen_eq_const {N k : ℕ} (ω : Fin N → ℝ) (i : Fin N) (h : i.val + 1 < N) :
    bondRightGen ω i h = stepGen (fun _ : Configuration N k => ω i)
      (fun η => moveConfig η i ⟨i.val + 1, h⟩) := by
  ext η ξ
  simp only [bondRightGen, stepGen]
  by_cases hc : i ∈ η.val ∧ ⟨i.val + 1, h⟩ ∉ η.val
  · simp [hc]
  · simp [hc, moveConfig_eq_self η hc]

lemma bondLeftGen_eq_const {N k : ℕ} (ω : Fin N → ℝ) (i : Fin N) (h : i.val + 1 < N) :
    bondLeftGen ω i h = stepGen (fun _ : Configuration N k => 1 - ω ⟨i.val + 1, h⟩)
      (fun η => moveConfig η ⟨i.val + 1, h⟩ i) := by
  ext η ξ
  simp only [bondLeftGen, stepGen]
  by_cases hc : ⟨i.val + 1, h⟩ ∈ η.val ∧ i ∉ η.val
  · simp [hc]
  · simp [hc, moveConfig_eq_self η hc]

lemma mixingTime_ge_bottleneck {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (a b : Fin N) (hab : a.val < b.val)
    (hpiA : ∑ η ∈ Finset.univ.filter (fun η : Configuration N k => ∃ x ∈ η.val, x.val < b.val),
      equilibrium ω η ≤ 1 / 2) :
    (1 / 4 : ℝ) * (siteWeight ω a / siteWeight ω ⟨b.val - 1, by omega⟩) ≤ mixingTime k ω := by
  let A : Finset (Configuration N k) :=
    Finset.univ.filter (fun η : Configuration N k => ∃ x ∈ η.val, x.val < b.val)
  let bPrev : Fin N := ⟨b.val - 1, by omega⟩
  have hbPrev_lt : bPrev.val < b.val := by simp [bPrev]; omega
  have hbPrev_succ : bPrev.val + 1 = b.val := by simp [bPrev]; omega
  have hApos : 0 < ∑ η ∈ A, equilibrium ω η := by
    refine Finset.sum_pos (fun η _ => equilibrium_pos hω η) ?_
    refine ⟨leftConfig hkN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨⟨0, by omega⟩, ?_, by dsimp; omega⟩
    simp [leftConfig, show (0 : ℕ) < k by omega]
  unfold mixingTime
  refine le_csInf (mixingSet_nonempty_exclusion hω hkN) ?_
  rintro t ⟨ht, hmix⟩
  have hbot := bottleneck_lower_bound (isGen_generator hω) (equilibrium ω)
    (fun η => (equilibrium_pos hω η).le) (equilibrium_sum_one hω hkN)
    (reversible_generator hω) A t ht hmix
  have hflux : ∑ η ∈ A, ∑ ξ ∈ Aᶜ, equilibrium ω η * generator ω η ξ ≤
      (siteWeight ω bPrev / siteWeight ω a) * ∑ η ∈ A, equilibrium ω η := by
    let Bdy : Finset (Configuration N k) :=
      A.filter (fun η => bPrev ∈ η.val ∧ b ∉ η.val ∧ ∀ x ∈ η.val.erase bPrev, b.val ≤ x.val)
    have hinner : ∀ η ∈ A, ∑ ξ ∈ Aᶜ, equilibrium ω η * generator ω η ξ ≤
        if η ∈ Bdy then equilibrium ω η else 0 := by
      intro η hη
      have hterm : ∀ ξ ∈ Aᶜ, generator ω η ξ =
          if η ∈ Bdy ∧ ξ = moveConfig η bPrev b then ω bPrev else 0 := by
        intro ξ hξ
        have hne : η ≠ ξ := fun heq => (Finset.mem_compl.mp hξ) (heq ▸ hη)
        have hξA : ∀ z ∈ ξ.val, b.val ≤ z.val := by
          intro z hz
          by_contra hlt
          push_neg at hlt
          exact (Finset.mem_compl.mp hξ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, hlt⟩⟩)
        rw [generator, if_neg hne]
        unfold jumpRate
        by_cases hcond : η ∈ Bdy ∧ ξ = moveConfig η bPrev b
        · obtain ⟨hBdy, rfl⟩ := hcond
          have hbdy' := (Finset.mem_filter.mp hBdy).2
          rw [if_pos ⟨hBdy, rfl⟩]
          rw [Finset.sum_eq_single bPrev]
          · rw [Finset.sum_eq_single b]
            · rw [moveConfig_val η hbdy'.1 hbdy'.2.1]
              simp [hbdy'.2.1, hbPrev_succ]
            · intro y _ hyb
              by_cases h1 : y ∉ η.val ∧ (moveConfig η bPrev b).val = insert y (η.val.erase bPrev)
              · exfalso
                have hu := insert_erase_eq_unique hbdy'.1 hbdy'.2.1 hbdy'.1 h1.1
                  ((moveConfig_val η hbdy'.1 hbdy'.2.1).symm.trans h1.2)
                exact hyb hu.2.symm
              · simp [h1]
            · intro hnot; exact absurd (Finset.mem_univ b) hnot
          · intro x hx hxb
            refine Finset.sum_eq_zero fun y _ => ?_
            by_cases h1 : y ∉ η.val ∧ (moveConfig η bPrev b).val = insert y (η.val.erase x)
            · exfalso
              have hu := insert_erase_eq_unique hbdy'.1 hbdy'.2.1 hx h1.1
                ((moveConfig_val η hbdy'.1 hbdy'.2.1).symm.trans h1.2)
              exact hxb hu.1.symm
            · simp [h1]
          · intro hnot; exact absurd hbdy'.1 hnot
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
          split_ifs with h1 h2 h3
          · exfalso
            have hall : ∀ z ∈ η.val.erase x, b.val ≤ z.val := fun z hz =>
              hξA z (by rw [h1.2]; exact Finset.mem_insert_of_mem hz)
            have hx_lt : x.val < b.val := by
              obtain ⟨w, hw, hwb⟩ := (Finset.mem_filter.mp hη).2
              by_cases hwx : w = x
              · exact hwx ▸ hwb
              · linarith [hall w (Finset.mem_erase.mpr ⟨hwx, hw⟩)]
            have hy_ge : b.val ≤ y.val := hξA y (by rw [h1.2]; exact Finset.mem_insert_self y _)
            have hxb : x = bPrev := Fin.ext (by simp [bPrev]; omega)
            have hyb : y = b := Fin.ext (by omega)
            rw [hxb] at hx h1 hall
            rw [hyb] at h1
            have hBdy : η ∈ Bdy := Finset.mem_filter.mpr ⟨hη, hx, h1.1, hall⟩
            have hξeq : ξ = moveConfig η bPrev b :=
              Subtype.ext (by rw [h1.2, moveConfig_val η hx h1.1])
            exact hcond ⟨hBdy, hξeq⟩
          · exfalso
            have hall : ∀ z ∈ η.val.erase x, b.val ≤ z.val := fun z hz =>
              hξA z (by rw [h1.2]; exact Finset.mem_insert_of_mem hz)
            have hx_lt : x.val < b.val := by
              obtain ⟨w, hw, hwb⟩ := (Finset.mem_filter.mp hη).2
              by_cases hwx : w = x
              · exact hwx ▸ hwb
              · linarith [hall w (Finset.mem_erase.mpr ⟨hwx, hw⟩)]
            have hy_ge : b.val ≤ y.val := hξA y (by rw [h1.2]; exact Finset.mem_insert_self y _)
            omega
          · rfl
          · rfl
      calc ∑ ξ ∈ Aᶜ, equilibrium ω η * generator ω η ξ
          = ∑ ξ ∈ Aᶜ, equilibrium ω η * (if η ∈ Bdy ∧ ξ = moveConfig η bPrev b then ω bPrev else 0) :=
            Finset.sum_congr rfl fun ξ hξ => by rw [hterm ξ hξ]
        _ ≤ if η ∈ Bdy then equilibrium ω η else 0 := by
            by_cases hB : η ∈ Bdy
            · simp only [hB, true_and, ↓reduceIte, mul_ite, mul_zero]
              by_cases hm : moveConfig η bPrev b ∈ Aᶜ
              · rw [Finset.sum_ite_eq' Aᶜ (moveConfig η bPrev b), if_pos hm]
                exact mul_le_of_le_one_right (equilibrium_pos hω η).le (hω bPrev).2.le
              · rw [Finset.sum_ite_eq' Aᶜ (moveConfig η bPrev b), if_neg hm]
                exact (equilibrium_pos hω η).le
            · simp [hB]
    let φ : Configuration N k → Configuration N k := fun η => moveConfig η bPrev a
    -- Handle a = bPrev and a < bPrev uniformly!
    have hφ_mem' : ∀ η ∈ Bdy, φ η ∈ A := by
      intro η hη
      have hB := (Finset.mem_filter.mp hη).2
      by_cases habp : a = bPrev
      · have : φ η = η := by
          simp only [φ, habp]
          exact moveConfig_eq_self η (fun h => h.2 hB.1)
        rw [this]
        exact (Finset.mem_filter.mp hη).1
      · have ha_not : a ∉ η.val := fun ha_in =>
          by linarith [hB.2.2 a (Finset.mem_erase.mpr ⟨habp, ha_in⟩)]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, ?_, hab⟩⟩
        rw [moveConfig_val η hB.1 ha_not]
        exact Finset.mem_insert_self a _
    have hφ_inj : Set.InjOn φ (Bdy : Set (Configuration N k)) := by
      intro η₁ hη₁ η₂ hη₂ heq
      have hB₁ := (Finset.mem_filter.mp hη₁).2
      have hB₂ := (Finset.mem_filter.mp hη₂).2
      by_cases habp : a = bPrev
      · have h1 : φ η₁ = η₁ := by simp only [φ, habp]; exact moveConfig_eq_self η₁ (fun h => h.2 hB₁.1)
        have h2 : φ η₂ = η₂ := by simp only [φ, habp]; exact moveConfig_eq_self η₂ (fun h => h.2 hB₂.1)
        rwa [h1, h2] at heq
      · have ha₁ : a ∉ η₁.val := fun ha_in =>
          by linarith [hB₁.2.2 a (Finset.mem_erase.mpr ⟨habp, ha_in⟩)]
        have ha₂ : a ∉ η₂.val := fun ha_in =>
          by linarith [hB₂.2.2 a (Finset.mem_erase.mpr ⟨habp, ha_in⟩)]
        have hinv₁ := moveConfig_inv η₁ hB₁.1 ha₁
        have hinv₂ := moveConfig_inv η₂ hB₂.1 ha₂
        change moveConfig (φ η₁) a bPrev = η₁ at hinv₁
        change moveConfig (φ η₂) a bPrev = η₂ at hinv₂
        rw [← hinv₁, ← hinv₂, heq]
    have hφ_wt : ∀ η ∈ Bdy, equilibrium ω η =
        (siteWeight ω bPrev / siteWeight ω a) * equilibrium ω (φ η) := by
      intro η hη
      have hB := (Finset.mem_filter.mp hη).2
      by_cases habp : a = bPrev
      · have : φ η = η := by simp only [φ, habp]; exact moveConfig_eq_self η (fun h => h.2 hB.1)
        rw [this, habp, div_self (siteWeight_pos hω bPrev).ne', one_mul]
      · have ha_not : a ∉ η.val := fun ha_in =>
          by linarith [hB.2.2 a (Finset.mem_erase.mpr ⟨habp, ha_in⟩)]
        have hw := equilibriumWeight_moveConfig ω η hB.1 ha_not
        unfold equilibrium
        have hswa : siteWeight ω a ≠ 0 := (siteWeight_pos hω a).ne'
        have hZ : ∑ ξ : Configuration N k, equilibriumWeight ω ξ ≠ 0 :=
          (Finset.sum_pos (fun ξ _ => equilibriumWeight_pos hω ξ) ⟨leftConfig hkN, Finset.mem_univ _⟩).ne'
        change equilibriumWeight ω η / _ = (siteWeight ω bPrev / siteWeight ω a) *
          (equilibriumWeight ω (moveConfig η bPrev a) / _)
        field_simp [hswa, hZ]
        linarith
    calc ∑ η ∈ A, ∑ ξ ∈ Aᶜ, equilibrium ω η * generator ω η ξ
        ≤ ∑ η ∈ A, if η ∈ Bdy then equilibrium ω η else 0 := Finset.sum_le_sum hinner
      _ = ∑ η ∈ Bdy, equilibrium ω η := by
          rw [← Finset.sum_filter]
          congr 1; ext η; simp only [Finset.mem_filter, Bdy]; tauto
      _ = ∑ η ∈ Bdy, (siteWeight ω bPrev / siteWeight ω a) * equilibrium ω (φ η) :=
          Finset.sum_congr rfl hφ_wt
      _ = (siteWeight ω bPrev / siteWeight ω a) * ∑ η ∈ Bdy, equilibrium ω (φ η) := by
          rw [← Finset.mul_sum]
      _ = (siteWeight ω bPrev / siteWeight ω a) * ∑ ζ ∈ Bdy.image φ, equilibrium ω ζ := by
          rw [Finset.sum_image hφ_inj]
      _ ≤ (siteWeight ω bPrev / siteWeight ω a) * ∑ ζ ∈ A, equilibrium ω ζ := by
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (siteWeight_pos hω bPrev).le (siteWeight_pos hω a).le)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ζ _ _ => (equilibrium_pos hω ζ).le)
          intro ζ hζ
          obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hζ
          exact hφ_mem' η hη
  have h1 : (1 / 4 : ℝ) * ∑ η ∈ A, equilibrium ω η ≤
      t * ((siteWeight ω bPrev / siteWeight ω a) * ∑ η ∈ A, equilibrium ω η) := by
    have hleft : (1 / 4 : ℝ) * ∑ η ∈ A, equilibrium ω η ≤
        (1 - ∑ η ∈ A, equilibrium ω η - 1 / 4) * ∑ η ∈ A, equilibrium ω η := by nlinarith
    have hright : t * (∑ η ∈ A, ∑ ξ ∈ Aᶜ, equilibrium ω η * generator ω η ξ) ≤
        t * ((siteWeight ω bPrev / siteWeight ω a) * ∑ η ∈ A, equilibrium ω η) :=
      mul_le_mul_of_nonneg_left hflux ht
    linarith
  have h2 : (1 / 4 : ℝ) ≤ t * (siteWeight ω bPrev / siteWeight ω a) := by
    nlinarith [hApos]
  have hswp : 0 < siteWeight ω bPrev := siteWeight_pos hω bPrev
  have hswa : 0 < siteWeight ω a := siteWeight_pos hω a
  have h3 : (1 / 4 : ℝ) * siteWeight ω a ≤ t * siteWeight ω bPrev := by
    have hmul := mul_le_mul_of_nonneg_right h2 hswa.le
    rw [mul_assoc, div_mul_cancel₀ _ hswa.ne'] at hmul
    exact hmul
  rw [mul_div_assoc', div_le_iff₀ hswp]
  linarith

-- Deterministic Lower Bound 3: Coupled Multi-Particle Flux

abbrev OpenConfig {N : ℕ} (a b : Fin N) :=
  {S : Finset (Fin N) // S ⊆ Finset.Icc a b}

def moveOpen {N : ℕ} {a b : Fin N} (ξ : OpenConfig a b) (x y : Fin N)
    (hy : y ∈ Finset.Icc a b) : OpenConfig a b :=
  if h : x ∈ ξ.val ∧ y ∉ ξ.val then
    ⟨insert y (ξ.val.erase x), Finset.insert_subset hy ((Finset.erase_subset x ξ.val).trans ξ.2)⟩
  else ξ

def createOpen {N : ℕ} {a b : Fin N} (ξ : OpenConfig a b) (x : Fin N)
    (hx : x ∈ Finset.Icc a b) : OpenConfig a b :=
  ⟨insert x ξ.val, Finset.insert_subset hx ξ.2⟩

def eraseOpen {N : ℕ} {a b : Fin N} (ξ : OpenConfig a b) (x : Fin N) : OpenConfig a b :=
  ⟨ξ.val.erase x, (Finset.erase_subset x ξ.val).trans ξ.2⟩

lemma moveOpen_val {N : ℕ} {a b : Fin N} (ξ : OpenConfig a b) {x y : Fin N}
    (hyI : y ∈ Finset.Icc a b) (hx : x ∈ ξ.val) (hy : y ∉ ξ.val) :
    (moveOpen ξ x y hyI).val = insert y (ξ.val.erase x) := by
  simp [moveOpen, hx, hy]

lemma moveOpen_inv {N : ℕ} {a b : Fin N} (ξ : OpenConfig a b) {x y : Fin N}
    (hxI : x ∈ Finset.Icc a b) (hyI : y ∈ Finset.Icc a b)
    (hx : x ∈ ξ.val) (hy : y ∉ ξ.val) :
    moveOpen (moveOpen ξ x y hyI) y x hxI = ξ := by
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  have hy' : y ∈ (moveOpen ξ x y hyI).val := by
    rw [moveOpen_val ξ hyI hx hy]; exact Finset.mem_insert_self y _
  have hx' : x ∉ (moveOpen ξ x y hyI).val := by
    rw [moveOpen_val ξ hyI hx hy, Finset.mem_insert]
    rintro (rfl | hm)
    · exact hxy rfl
    · exact (Finset.mem_erase.mp hm).1 rfl
  apply Subtype.ext
  rw [moveOpen_val _ hxI hy' hx', moveOpen_val ξ hyI hx hy]
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases hzx : z = x
  · subst hzx; simp [hx, hxy]
  · by_cases hzy : z = y
    · subst hzy; simp [hy, hxy.symm]
    · simp [hzx, hzy]

lemma bool_coupled_jump_le (p1 p2 q1 q2 : Bool) :
    let p1' := if p1 && !p2 then false else p1
    let p2' := if p1 && !p2 then true else p2
    let q1' := if q1 && !q2 then false else q1
    let q2' := if q1 && !q2 then true else q2
    ((if p1' && !q1' then (1 : ℝ) else 0) - (if p1 && !q1 then 1 else 0)) +
    ((if p2' && !q2' then (1 : ℝ) else 0) - (if p2 && !q2 then 1 else 0)) ≤ 0 := by
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> norm_num

lemma prod_add_powerset {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ) :
    ∑ t ∈ s.powerset, ∏ x ∈ s, (if x ∈ t then f x else g x) = ∏ x ∈ s, (f x + g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha]
    · have h1 : ∑ t ∈ s.powerset, ∏ x ∈ insert a s, (if x ∈ t then f x else g x) =
          g a * ∑ t ∈ s.powerset, ∏ x ∈ s, (if x ∈ t then f x else g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun hm => ha (Finset.mem_powerset.mp ht hm)
        rw [Finset.prod_insert ha, if_neg hat]
      have h2 : ∑ t ∈ s.powerset.image (insert a), ∏ x ∈ insert a s, (if x ∈ t then f x else g x) =
          f a * ∑ t ∈ s.powerset, ∏ x ∈ s, (if x ∈ t then f x else g x) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a t)]
          congr 1
          refine Finset.prod_congr rfl fun x hx => ?_
          have hxa : x ≠ a := fun h => ha (h ▸ hx)
          simp [hxa]
        · intro t₁ ht₁ t₂ ht₂ heq
          have ha₁ : a ∉ t₁ := fun hm => ha (Finset.mem_powerset.mp ht₁ hm)
          have ha₂ : a ∉ t₂ := fun hm => ha (Finset.mem_powerset.mp ht₂ hm)
          have := congr_arg (fun u => u.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))

noncomputable def openPlam {N : ℕ} (ω : Fin N → ℝ) (lam : ℝ) (x : Fin N) : ℝ :=
  (lam * siteWeight ω x) / (1 + lam * siteWeight ω x)

noncomputable def openMu {N : ℕ} (ω : Fin N → ℝ) (a b : Fin N) (lam : ℝ) (ξ : OpenConfig a b) : ℝ :=
  ∏ x ∈ Finset.Icc a b, if x ∈ ξ.val then openPlam ω lam x else 1 - openPlam ω lam x

noncomputable def openGenInt {N : ℕ} (ω : Fin N → ℝ) (a b : Fin N) (i : Fin N) :
    Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
  if h : a.val ≤ i.val ∧ i.val < b.val then
    stepGen (fun _ => ω i) (fun ξ => moveOpen ξ i ⟨i.val + 1, by omega⟩
      (Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp; omega), Fin.le_def.mpr (by dsimp; omega)⟩)) +
    stepGen (fun _ => 1 - ω ⟨i.val + 1, by omega⟩) (fun ξ => moveOpen ξ ⟨i.val + 1, by omega⟩ i
      (Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩))
  else 0

noncomputable def openGen {N : ℕ} (ω : Fin N → ℝ) (a b : Fin N) (hab : a.val < b.val) (da cb : ℝ) :
    Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
  (∑ i : Fin N, openGenInt ω a b i) +
  stepGen (fun _ => (1 : ℝ)) (fun ξ => createOpen ξ a (Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩)) +
  stepGen (fun _ => da) (fun ξ => eraseOpen ξ a) +
  stepGen (fun _ => cb) (fun ξ => createOpen ξ b (Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩)) +
  stepGen (fun _ => (1 : ℝ)) (fun ξ => eraseOpen ξ b)

lemma open_boundary_props {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (a b : Fin N) (hab : a.val < b.val) :
    let Wa := siteWeight ω a
    let Wb := siteWeight ω b
    let lam := (Real.sqrt (Wa * Wb))⁻¹
    let da := (lam * Wa)⁻¹
    let cb := lam * Wb
    let μ := openMu ω a b lam
    let QY := openGen ω a b hab da cb
    (∀ ξ, 0 ≤ μ ξ) ∧
    (∑ ξ : OpenConfig a b, μ ξ = 1) ∧
    (∑ ξ : OpenConfig a b, (if b ∈ ξ.val then μ ξ else 0) = openPlam ω lam b) ∧
    (openPlam ω lam b ≤ cb) ∧
    (IsGen QY) ∧
    (∀ ξ', ∑ ξ : OpenConfig a b, μ ξ * QY ξ ξ' = 0) := by
  intro Wa Wb lam da cb μ QY
  let I : Finset (Fin N) := Finset.Icc a b
  have haI : a ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩
  have hbI : b ∈ I := Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩
  have hWa : 0 < Wa := siteWeight_pos hω a
  have hWb : 0 < Wb := siteWeight_pos hω b
  have hlam : 0 < lam := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hWa hWb))
  have hda : 0 < da := inv_pos.mpr (mul_pos hlam hWa)
  have hcb : 0 < cb := mul_pos hlam hWb
  let plam : Fin N → ℝ := openPlam ω lam
  have hplam_pos : ∀ x, 0 < plam x := fun x =>
    div_pos (mul_pos hlam (siteWeight_pos hω x)) (by linarith [mul_pos hlam (siteWeight_pos hω x)])
  have h1plam_pos : ∀ x, 0 < 1 - plam x := by
    intro x
    have hpos : 0 < 1 + lam * siteWeight ω x := by linarith [mul_pos hlam (siteWeight_pos hω x)]
    have : 1 - plam x = 1 / (1 + lam * siteWeight ω x) := by
      simp only [plam, openPlam]; field_simp [hpos.ne']; ring
    rw [this]; exact div_pos one_pos hpos
  have hplam_ratio : ∀ x, plam x / (1 - plam x) = lam * siteWeight ω x := by
    intro x
    have hpos : 0 < 1 + lam * siteWeight ω x := by linarith [mul_pos hlam (siteWeight_pos hω x)]
    have h1 : 1 - plam x = 1 / (1 + lam * siteWeight ω x) := by
      simp only [plam, openPlam]; field_simp [hpos.ne']; ring
    rw [h1]; simp only [plam, openPlam]; field_simp [hpos.ne']
  have hplam_b_le : plam b ≤ cb := by
    simp only [plam, openPlam, cb]
    exact div_le_self (mul_pos hlam hWb).le (by linarith [mul_pos hlam hWb])
  have hμ_nonneg : ∀ ξ, 0 ≤ μ ξ := fun ξ =>
    Finset.prod_nonneg fun x _ => by split_ifs; exact (hplam_pos x).le; exact (h1plam_pos x).le
  have hμ_sum : ∑ ξ : OpenConfig a b, μ ξ = 1 := by
    have hbij : ∑ ξ : OpenConfig a b, μ ξ =
        ∑ S ∈ I.powerset, ∏ x ∈ I, (if x ∈ S then plam x else 1 - plam x) := by
      refine Finset.sum_bij (fun ξ _ => ξ.val) (fun ξ _ => Finset.mem_powerset.mpr ξ.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun S hS => ⟨⟨S, Finset.mem_powerset.mp hS⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, prod_add_powerset]
    refine Finset.prod_eq_one fun x _ => by ring
  have hμ_b : ∑ ξ : OpenConfig a b, (if b ∈ ξ.val then μ ξ else 0) = plam b := by
    let f : Fin N → ℝ := fun x => plam x
    let g : Fin N → ℝ := fun x => if x = b then 0 else 1 - plam x
    have hterm : ∀ ξ : OpenConfig a b, (if b ∈ ξ.val then μ ξ else 0) =
        ∏ x ∈ I, (if x ∈ ξ.val then f x else g x) := by
      intro ξ
      by_cases hb : b ∈ ξ.val
      · rw [if_pos hb]
        simp only [μ, openMu]
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hxb : x = b
        · subst hxb; simp [hb, f, plam]
        · simp [f, g, plam, hxb]
      · rw [if_neg hb]
        symm
        exact Finset.prod_eq_zero hbI (by simp [hb, g])
    simp_rw [hterm]
    have hbij : ∑ ξ : OpenConfig a b, ∏ x ∈ I, (if x ∈ ξ.val then f x else g x) =
        ∑ S ∈ I.powerset, ∏ x ∈ I, (if x ∈ S then f x else g x) := by
      refine Finset.sum_bij (fun ξ _ => ξ.val) (fun ξ _ => Finset.mem_powerset.mpr ξ.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun S hS => ⟨⟨S, Finset.mem_powerset.mp hS⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, prod_add_powerset]
    rw [← Finset.mul_prod_erase I _ hbI]
    have hrest : ∏ x ∈ I.erase b, (f x + g x) = 1 :=
      Finset.prod_eq_one fun x hx => by
        have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
        simp [f, g, hxb]
    rw [hrest, mul_one]
    simp [f, g]
  let QY_int := openGenInt ω a b
  let QY_ca : Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
    stepGen (fun _ => (1 : ℝ)) (fun ξ => createOpen ξ a haI)
  let QY_da : Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
    stepGen (fun _ => da) (fun ξ => eraseOpen ξ a)
  let QY_cb : Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
    stepGen (fun _ => cb) (fun ξ => createOpen ξ b hbI)
  let QY_db : Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
    stepGen (fun _ => (1 : ℝ)) (fun ξ => eraseOpen ξ b)
  -- Detailed balance for μ and QY
  have hμ_flip : ∀ (ξ : OpenConfig a b) (x : Fin N) (hxI : x ∈ I) (hx : x ∉ ξ.val),
      μ (createOpen ξ x hxI) * (1 - plam x) = μ ξ * plam x := by
    intro ξ x hxI hx
    simp only [μ, openMu, createOpen]
    rw [← Finset.mul_prod_erase I _ hxI, ← Finset.mul_prod_erase I _ hxI]
    simp only [Finset.mem_insert_self, ↓reduceIte, hx]
    have hprod : ∏ y ∈ I.erase x, (if y ∈ insert x ξ.val then plam y else 1 - plam y) =
        ∏ y ∈ I.erase x, (if y ∈ ξ.val then plam y else 1 - plam y) := by
      refine Finset.prod_congr rfl fun y hy => ?_
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      simp [hyx]
    rw [hprod]; ring
  have hrev_create_erase : ∀ (x : Fin N) (hxI : x ∈ I) (c d : ℝ),
      c * (1 - plam x) = d * plam x →
      ∀ ξ ξ' : OpenConfig a b,
        μ ξ * ((stepGen (fun _ => c) (fun ζ => createOpen ζ x hxI) +
                stepGen (fun _ => d) (fun ζ => eraseOpen ζ x)) : Matrix (OpenConfig a b) (OpenConfig a b) ℝ) ξ ξ' =
        μ ξ' * ((stepGen (fun _ => c) (fun ζ => createOpen ζ x hxI) +
                 stepGen (fun _ => d) (fun ζ => eraseOpen ζ x)) : Matrix (OpenConfig a b) (OpenConfig a b) ℝ) ξ' ξ := by
    intro x hxI c d hcd ξ ξ'
    by_cases heq : ξ = ξ'
    · subst heq; rfl
    · simp only [Matrix.add_apply, stepGen, heq, Ne.symm heq, ↓reduceIte, sub_zero, mul_add]
      rw [add_comm (μ ξ' * _)]
      congr 1
      · by_cases h1 : x ∉ ξ.val ∧ ξ' = createOpen ξ x hxI
        · obtain ⟨hx, rfl⟩ := h1
          have hinv : eraseOpen (createOpen ξ x hxI) x = ξ :=
            Subtype.ext (Finset.erase_insert hx)
          simp only [hinv, ↓reduceIte]
          have hf := hμ_flip ξ x hxI hx
          have h1p : 1 - plam x ≠ 0 := (h1plam_pos x).ne'
          have hm : μ ξ * c * (1 - plam x) = μ (createOpen ξ x hxI) * d * (1 - plam x) := by
            calc μ ξ * c * (1 - plam x) = μ ξ * (c * (1 - plam x)) := by ring
              _ = μ ξ * (d * plam x) := by rw [hcd]
              _ = (μ ξ * plam x) * d := by ring
              _ = (μ (createOpen ξ x hxI) * (1 - plam x)) * d := by rw [← hf]
              _ = _ := by ring
          exact mul_right_cancel₀ h1p hm
        · have hnotL : ξ' ≠ createOpen ξ x hxI := by
            intro hc
            by_cases hx : x ∈ ξ.val
            · exact heq (hc.trans (Subtype.ext (Finset.insert_eq_of_mem hx))).symm
            · exact h1 ⟨hx, hc⟩
          have hnotR : ξ ≠ eraseOpen ξ' x := by
            intro he
            by_cases hx' : x ∈ ξ'.val
            · have hx : x ∉ ξ.val := by rw [he]; exact Finset.notMem_erase x ξ'.val
              have hc : ξ' = createOpen ξ x hxI := Subtype.ext (by
                rw [he]; exact (Finset.insert_erase hx').symm)
              exact h1 ⟨hx, hc⟩
            · exact heq (he.trans (Subtype.ext (Finset.erase_eq_of_notMem hx')))
          simp [hnotL, hnotR]
      · by_cases h1 : x ∈ ξ.val ∧ ξ' = eraseOpen ξ x
        · obtain ⟨hx, rfl⟩ := h1
          have hx' : x ∉ (eraseOpen ξ x).val := Finset.notMem_erase x ξ.val
          have hinv : createOpen (eraseOpen ξ x) x hxI = ξ :=
            Subtype.ext (Finset.insert_erase hx)
          simp only [hinv, ↓reduceIte]
          have hf := hμ_flip (eraseOpen ξ x) x hxI hx'
          rw [hinv] at hf
          have h1p : 1 - plam x ≠ 0 := (h1plam_pos x).ne'
          have hm : μ ξ * d * (1 - plam x) = μ (eraseOpen ξ x) * c * (1 - plam x) := by
            calc μ ξ * d * (1 - plam x) = (μ ξ * (1 - plam x)) * d := by ring
              _ = (μ (eraseOpen ξ x) * plam x) * d := by rw [hf]
              _ = μ (eraseOpen ξ x) * (d * plam x) := by ring
              _ = μ (eraseOpen ξ x) * (c * (1 - plam x)) := by rw [← hcd]
              _ = _ := by ring
          exact mul_right_cancel₀ h1p hm
        · have hnotL : ξ' ≠ eraseOpen ξ x := by
            intro he
            by_cases hx : x ∈ ξ.val
            · exact h1 ⟨hx, he⟩
            · exact heq (he.trans (Subtype.ext (Finset.erase_eq_of_notMem hx))).symm
          have hnotR : ξ ≠ createOpen ξ' x hxI := by
            intro hc
            by_cases hx' : x ∈ ξ'.val
            · exact heq (hc.trans (Subtype.ext (Finset.insert_eq_of_mem hx')))
            · have hx : x ∈ ξ.val := by rw [hc]; exact Finset.mem_insert_self x _
              have he : ξ' = eraseOpen ξ x := Subtype.ext (by
                rw [hc]; exact (Finset.erase_insert hx').symm)
              exact h1 ⟨hx, he⟩
          simp [hnotL, hnotR]
  have hrev_QY : ∀ ξ ξ' : OpenConfig a b, μ ξ * QY ξ ξ' = μ ξ' * QY ξ' ξ := by
    intro ξ ξ'
    have hca : (1 : ℝ) * (1 - plam a) = da * plam a := by
      have hr := hplam_ratio a
      have h1p : 1 - plam a ≠ 0 := (h1plam_pos a).ne'
      have hlWa : lam * Wa ≠ 0 := (mul_pos hlam hWa).ne'
      have hpa : plam a = lam * Wa * (1 - plam a) := by
        dsimp only [Wa]; rw [← hr]; exact (div_mul_cancel₀ _ h1p).symm
      calc (1 : ℝ) * (1 - plam a) = da * (lam * Wa * (1 - plam a)) := by
            simp only [da]; field_simp [hlWa]
        _ = da * plam a := by rw [← hpa]
    have hcb_bal : cb * (1 - plam b) = (1 : ℝ) * plam b := by
      have hr := hplam_ratio b
      have h1p : 1 - plam b ≠ 0 := (h1plam_pos b).ne'
      have hpb : plam b = lam * Wb * (1 - plam b) := by
        dsimp only [Wb]; rw [← hr]; exact (div_mul_cancel₀ _ h1p).symm
      calc cb * (1 - plam b) = lam * Wb * (1 - plam b) := rfl
        _ = (1 : ℝ) * plam b := by rw [← hpb, one_mul]
    have ha_rev := hrev_create_erase a haI 1 da hca ξ ξ'
    have hb_rev := hrev_create_erase b hbI cb 1 hcb_bal ξ ξ'
    have hint_rev : ∀ i : Fin N, μ ξ * QY_int i ξ ξ' = μ ξ' * QY_int i ξ' ξ := by
      intro i
      simp only [QY_int, openGenInt]
      split_ifs with h
      · by_cases heq : ξ = ξ'
        · subst heq; rfl
        · let i1 : Fin N := ⟨i.val + 1, by omega⟩
          have hiI : i ∈ I := Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
          have hi1I : i1 ∈ I := Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp [i1]; omega), Fin.le_def.mpr (by dsimp [i1]; omega)⟩
          have hii1 : i ≠ i1 := fun he => by have := congr_arg Fin.val he; simp [i1] at this
          have hmove_wt : ∀ ζ : OpenConfig a b, i ∈ ζ.val → i1 ∉ ζ.val →
              μ ζ * ω i = μ (moveOpen ζ i i1 hi1I) * (1 - ω i1) := by
            intro ζ hi hi1
            let ζ0 : OpenConfig a b := eraseOpen ζ i
            have hi0 : i ∉ ζ0.val := Finset.notMem_erase i ζ.val
            have hi10 : i1 ∉ ζ0.val := fun hm => hi1 (Finset.mem_of_mem_erase hm)
            have h1 : createOpen ζ0 i hiI = ζ := Subtype.ext (Finset.insert_erase hi)
            have h2 : createOpen ζ0 i1 hi1I = moveOpen ζ i i1 hi1I :=
              Subtype.ext (by simp [moveOpen, hi, hi1, ζ0, createOpen, eraseOpen])
            have hf1 := hμ_flip ζ0 i hiI hi0
            have hf2 := hμ_flip ζ0 i1 hi1I hi10
            rw [h1] at hf1; rw [h2] at hf2
            have hpi := hplam_ratio i
            have hpi1 := hplam_ratio i1
            have h1pi : 1 - plam i ≠ 0 := (h1plam_pos i).ne'
            have h1pi1 : 1 - plam i1 ≠ 0 := (h1plam_pos i1).ne'
            have hstep := siteWeight_step_mul hω i (by omega : i.val + 1 < N)
            have hpl1 : plam i = lam * siteWeight ω i * (1 - plam i) := by
              rw [← hpi]; exact (div_mul_cancel₀ _ h1pi).symm
            have hpl2 : plam i1 = lam * siteWeight ω i1 * (1 - plam i1) := by
              rw [← hpi1]; exact (div_mul_cancel₀ _ h1pi1).symm
            have hcalc : μ ζ * ω i * ((1 - plam i) * (1 - plam i1)) =
                μ (moveOpen ζ i i1 hi1I) * (1 - ω i1) * ((1 - plam i) * (1 - plam i1)) := by
              calc μ ζ * ω i * ((1 - plam i) * (1 - plam i1))
                  = (μ ζ * (1 - plam i)) * ω i * (1 - plam i1) := by ring
                _ = (μ ζ0 * plam i) * ω i * (1 - plam i1) := by rw [hf1]
                _ = μ ζ0 * (lam * (siteWeight ω i * ω i)) * (1 - plam i) * (1 - plam i1) := by
                    nth_rw 1 [hpl1]; ring
                _ = μ ζ0 * (lam * (siteWeight ω i1 * (1 - ω i1))) * (1 - plam i) * (1 - plam i1) := by
                    rw [hstep]
                _ = (μ ζ0 * plam i1) * (1 - ω i1) * (1 - plam i) := by
                    nth_rw 2 [hpl2]; ring
                _ = (μ (moveOpen ζ i i1 hi1I) * (1 - plam i1)) * (1 - ω i1) * (1 - plam i) := by
                    rw [← hf2]
                _ = _ := by ring
            exact mul_right_cancel₀ (mul_ne_zero h1pi h1pi1) hcalc
          simp only [Matrix.add_apply, stepGen, heq, Ne.symm heq, ↓reduceIte, sub_zero, mul_add]
          rw [add_comm (μ ξ' * _)]
          congr 1
          · by_cases hc : i ∈ ξ.val ∧ i1 ∉ ξ.val ∧ ξ' = moveOpen ξ i i1 hi1I
            · obtain ⟨hi, hi1, rfl⟩ := hc
              have hinv : moveOpen (moveOpen ξ i i1 hi1I) i1 i hiI = ξ :=
                moveOpen_inv ξ hiI hi1I hi hi1
              change μ ξ * (if moveOpen ξ i i1 hi1I = moveOpen ξ i i1 hi1I then ω i else 0) =
                μ (moveOpen ξ i i1 hi1I) *
                  (if ξ = moveOpen (moveOpen ξ i i1 hi1I) i1 i hiI then 1 - ω i1 else 0)
              simp only [hinv, ↓reduceIte]
              exact hmove_wt ξ hi hi1
            · have hnotL : ξ' ≠ moveOpen ξ i i1 hi1I := by
                intro hm
                by_cases hcond : i ∈ ξ.val ∧ i1 ∉ ξ.val
                · exact hc ⟨hcond.1, hcond.2, hm⟩
                · exact heq (hm.trans (dif_neg hcond)).symm
              have hnotR : ξ ≠ moveOpen ξ' i1 i hiI := by
                intro hm
                by_cases hcond : i1 ∈ ξ'.val ∧ i ∉ ξ'.val
                · have hi : i ∈ ξ.val := by rw [hm, moveOpen_val ξ' hiI hcond.1 hcond.2]; exact Finset.mem_insert_self _ _
                  have hi1 : i1 ∉ ξ.val := by
                    rw [hm, moveOpen_val ξ' hiI hcond.1 hcond.2, Finset.mem_insert]
                    rintro (habs | hmem)
                    · exact hii1 habs.symm
                    · exact (Finset.mem_erase.mp hmem).1 rfl
                  have hm' : ξ' = moveOpen ξ i i1 hi1I := by
                    rw [hm, moveOpen_inv ξ' hi1I hiI hcond.1 hcond.2]
                  exact hc ⟨hi, hi1, hm'⟩
                · exact heq (hm.trans (dif_neg hcond))
              change μ ξ * (if ξ' = moveOpen ξ i i1 hi1I then ω i else 0) =
                μ ξ' * (if ξ = moveOpen ξ' i1 i hiI then 1 - ω i1 else 0)
              simp [hnotL, hnotR]
          · by_cases hc : i1 ∈ ξ.val ∧ i ∉ ξ.val ∧ ξ' = moveOpen ξ i1 i hiI
            · obtain ⟨hi1, hi, rfl⟩ := hc
              have hi' : i ∈ (moveOpen ξ i1 i hiI).val := by
                rw [moveOpen_val ξ hiI hi1 hi]; exact Finset.mem_insert_self _ _
              have hi1' : i1 ∉ (moveOpen ξ i1 i hiI).val := by
                rw [moveOpen_val ξ hiI hi1 hi, Finset.mem_insert]
                rintro (habs | hmem)
                · exact hii1 habs.symm
                · exact (Finset.mem_erase.mp hmem).1 rfl
              have hinv : moveOpen (moveOpen ξ i1 i hiI) i i1 hi1I = ξ :=
                moveOpen_inv ξ hi1I hiI hi1 hi
              change μ ξ * (if moveOpen ξ i1 i hiI = moveOpen ξ i1 i hiI then 1 - ω i1 else 0) =
                μ (moveOpen ξ i1 i hiI) *
                  (if ξ = moveOpen (moveOpen ξ i1 i hiI) i i1 hi1I then ω i else 0)
              simp only [hinv, ↓reduceIte]
              have hw := hmove_wt (moveOpen ξ i1 i hiI) hi' hi1'
              rw [hinv] at hw
              exact hw.symm
            · have hnotL : ξ' ≠ moveOpen ξ i1 i hiI := by
                intro hm
                by_cases hcond : i1 ∈ ξ.val ∧ i ∉ ξ.val
                · exact hc ⟨hcond.1, hcond.2, hm⟩
                · exact heq (hm.trans (dif_neg hcond)).symm
              have hnotR : ξ ≠ moveOpen ξ' i i1 hi1I := by
                intro hm
                by_cases hcond : i ∈ ξ'.val ∧ i1 ∉ ξ'.val
                · have hi1 : i1 ∈ ξ.val := by rw [hm, moveOpen_val ξ' hi1I hcond.1 hcond.2]; exact Finset.mem_insert_self _ _
                  have hi : i ∉ ξ.val := by
                    rw [hm, moveOpen_val ξ' hi1I hcond.1 hcond.2, Finset.mem_insert]
                    rintro (habs | hmem)
                    · exact hii1 habs
                    · exact (Finset.mem_erase.mp hmem).1 rfl
                  have hm' : ξ' = moveOpen ξ i1 i hiI := by
                    rw [hm, moveOpen_inv ξ' hiI hi1I hcond.1 hcond.2]
                  exact hc ⟨hi1, hi, hm'⟩
                · exact heq (hm.trans (dif_neg hcond))
              change μ ξ * (if ξ' = moveOpen ξ i1 i hiI then 1 - ω i1 else 0) =
                μ ξ' * (if ξ = moveOpen ξ' i i1 hi1I then ω i else 0)
              simp [hnotL, hnotR]
      · simp
    simp only [QY, openGen, Matrix.add_apply, Matrix.sum_apply, mul_add]
    have hsum : μ ξ * ∑ i : Fin N, QY_int i ξ ξ' = μ ξ' * ∑ i : Fin N, QY_int i ξ' ξ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hint_rev i
    simp only [QY_int, QY_ca, QY_da, QY_cb, QY_db, Matrix.add_apply, mul_add] at ha_rev hb_rev hsum ⊢
    linarith
  have hQY_gen : IsGen QY := by
    refine isGen_add (isGen_add (isGen_add (isGen_add ?_ ?_) ?_) ?_) ?_
    · refine isGen_sum Finset.univ _ fun i _ => ?_
      simp only [openGenInt]
      split_ifs with h
      · exact isGen_add (isGen_stepGen _ _ fun _ => (hω i).1.le)
          (isGen_stepGen _ _ fun _ => sub_nonneg.mpr (hω _).2.le)
      · exact isGen_zero
    · exact isGen_stepGen _ _ fun _ => by norm_num
    · exact isGen_stepGen _ _ fun _ => hda.le
    · exact isGen_stepGen _ _ fun _ => hcb.le
    · exact isGen_stepGen _ _ fun _ => by norm_num
  have hμ_stat : ∀ ξ', ∑ ξ : OpenConfig a b, μ ξ * QY ξ ξ' = 0 := by
    intro ξ'
    have hsw : ∑ ξ : OpenConfig a b, μ ξ * QY ξ ξ' = ∑ ξ : OpenConfig a b, μ ξ' * QY ξ' ξ :=
      Finset.sum_congr rfl fun ξ _ => hrev_QY ξ ξ'
    rw [hsw, ← Finset.mul_sum, hQY_gen.2 ξ', mul_zero]
  exact ⟨hμ_nonneg, hμ_sum, hμ_b, hplam_b_le, hQY_gen, hμ_stat⟩

noncomputable def coupledPhiSite {N k : ℕ} (a b : Fin N)
    (p : Configuration N k × OpenConfig a b) (x : Fin N) : ℝ :=
  if b.val < x.val then (if x ∈ p.1.val then 1 else 0)
  else if a.val ≤ x.val then (if x ∈ p.1.val ∧ x ∉ p.2.val then 1 else 0)
  else 0

noncomputable def coupledPhi {N k : ℕ} (a b : Fin N)
    (p : Configuration N k × OpenConfig a b) : ℝ :=
  ∑ x : Fin N, coupledPhiSite a b p x

noncomputable def coupledBondGen {N k : ℕ} (ω : Fin N → ℝ) (a b : Fin N)
    (ha0 : 0 < a.val) (hab : a.val < b.val) (i : Fin N) :
    Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
  if h : i.val + 1 < N then
    if hi : a.val ≤ i.val ∧ i.val < b.val then
      stepGen (fun _ : Configuration N k × OpenConfig a b => ω i)
        (fun p => (moveConfig p.1 i ⟨i.val + 1, h⟩,
          moveOpen p.2 i ⟨i.val + 1, h⟩
            (Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp; omega), Fin.le_def.mpr (by dsimp; omega)⟩))) +
      stepGen (fun _ : Configuration N k × OpenConfig a b => 1 - ω ⟨i.val + 1, h⟩)
        (fun p => (moveConfig p.1 ⟨i.val + 1, h⟩ i,
          moveOpen p.2 ⟨i.val + 1, h⟩ i
            (Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩)))
    else if ha' : i = ⟨a.val - 1, by omega⟩ then
      stepGen (fun _ : Configuration N k × OpenConfig a b => ω i)
        (fun p => (moveConfig p.1 i ⟨i.val + 1, h⟩,
          createOpen p.2 a (Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩))) +
      stepGen (fun _ : Configuration N k × OpenConfig a b => 1 - ω ⟨i.val + 1, h⟩)
        (fun p => (moveConfig p.1 ⟨i.val + 1, h⟩ i, p.2))
    else
      stepGen (fun _ : Configuration N k × OpenConfig a b => ω i)
        (fun p => (moveConfig p.1 i ⟨i.val + 1, h⟩, p.2)) +
      stepGen (fun _ : Configuration N k × OpenConfig a b => 1 - ω ⟨i.val + 1, h⟩)
        (fun p => (moveConfig p.1 ⟨i.val + 1, h⟩ i, p.2))
  else 0

noncomputable def coupledGen {N k : ℕ} (ω : Fin N → ℝ) (a b : Fin N)
    (ha0 : 0 < a.val) (hab : a.val < b.val) (da cb : ℝ) :
    Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
  (∑ i : Fin N, coupledBondGen ω a b ha0 hab i) +
  stepGen (fun _ => 1 - ω ⟨a.val - 1, by omega⟩)
    (fun p => (p.1, createOpen p.2 a (Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩))) +
  stepGen (fun _ => da) (fun p => (p.1, eraseOpen p.2 a)) +
  stepGen (fun _ => cb)
    (fun p => (p.1, createOpen p.2 b (Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩))) +
  stepGen (fun _ => (1 : ℝ)) (fun p => (p.1, eraseOpen p.2 b))

lemma coupled_gen_props {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (a b : Fin N) (ha0 : 0 < a.val) (hab : a.val < b.val)
    (da cb : ℝ) (hda : 0 < da) (hcb : 0 < cb) :
    let QZ : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
      coupledGen ω a b ha0 hab da cb
    IsGen QZ ∧
    QZ * projLeft (Configuration N k) (OpenConfig a b) =
      projLeft (Configuration N k) (OpenConfig a b) * generator ω ∧
    QZ * projRight (Configuration N k) (OpenConfig a b) =
      projRight (Configuration N k) (OpenConfig a b) * openGen ω a b hab da cb := by
  intro QZ
  let I : Finset (Fin N) := Finset.Icc a b
  have haI : a ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩
  have hbI : b ∈ I := Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩
  let QY_int := openGenInt ω a b
  let QY_ca : Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
    stepGen (fun _ => (1 : ℝ)) (fun ξ => createOpen ξ a haI)
  let QY_da : Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
    stepGen (fun _ => da) (fun ξ => eraseOpen ξ a)
  let QY_cb : Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
    stepGen (fun _ => cb) (fun ξ => createOpen ξ b hbI)
  let QY_db : Matrix (OpenConfig a b) (OpenConfig a b) ℝ :=
    stepGen (fun _ => (1 : ℝ)) (fun ξ => eraseOpen ξ b)
  let QY := openGen ω a b hab da cb
  let aPrev : Fin N := ⟨a.val - 1, by omega⟩
  have haPrev_lt : aPrev.val + 1 < N := by simp [aPrev]; omega
  have haPrev_eq : (⟨aPrev.val + 1, haPrev_lt⟩ : Fin N) = a := Fin.ext (by simp [aPrev]; omega)
  let QZ_bond := coupledBondGen (k := k) ω a b ha0 hab
  let QZ_ca_extra : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    stepGen (fun _ => 1 - ω aPrev) (fun p => (p.1, createOpen p.2 a haI))
  let QZ_da : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    stepGen (fun _ => da) (fun p => (p.1, eraseOpen p.2 a))
  let QZ_cb : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    stepGen (fun _ => cb) (fun p => (p.1, createOpen p.2 b hbI))
  let QZ_db : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    stepGen (fun _ => (1 : ℝ)) (fun p => (p.1, eraseOpen p.2 b))
  have hQZ_gen : IsGen QZ := by
    refine isGen_add (isGen_add (isGen_add (isGen_add ?_ ?_) ?_) ?_) ?_
    · refine isGen_sum Finset.univ _ fun i _ => ?_
      simp only [coupledBondGen]
      split_ifs with h hi ha'
      · exact isGen_add (isGen_stepGen _ _ fun _ => (hω i).1.le)
          (isGen_stepGen _ _ fun _ => sub_nonneg.mpr (hω _).2.le)
      · exact isGen_add (isGen_stepGen _ _ fun _ => (hω i).1.le)
          (isGen_stepGen _ _ fun _ => sub_nonneg.mpr (hω _).2.le)
      · exact isGen_add (isGen_stepGen _ _ fun _ => (hω i).1.le)
          (isGen_stepGen _ _ fun _ => sub_nonneg.mpr (hω _).2.le)
      · exact isGen_zero
    · exact isGen_stepGen _ _ fun _ => sub_nonneg.mpr (hω aPrev).2.le
    · exact isGen_stepGen _ _ fun _ => hda.le
    · exact isGen_stepGen _ _ fun _ => hcb.le
    · exact isGen_stepGen _ _ fun _ => by norm_num
  have hQZ_left : QZ * projLeft (Configuration N k) (OpenConfig a b) =
      projLeft (Configuration N k) (OpenConfig a b) * generator ω := by
    ext p x'
    have hmid : ∑ y' : OpenConfig a b, QZ p (x', y') = generator ω p.1 x' := by
      rw [generator_eq_sum_bonds]
      simp only [QZ, coupledGen, Matrix.add_apply, Matrix.sum_apply, Finset.sum_add_distrib]
      rw [sum_stepGen_projLeft_idle, sum_stepGen_projLeft_idle, sum_stepGen_projLeft_idle,
        sum_stepGen_projLeft_idle, add_zero, add_zero, add_zero, add_zero, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [coupledBondGen]
      by_cases h : i.val + 1 < N
      · rw [dif_pos h, dif_pos h, bondRightGen_eq_const, bondLeftGen_eq_const]
        split_ifs with hi ha' <;>
        · simp only [Matrix.add_apply, Finset.sum_add_distrib]
          exact congr_arg₂ (· + ·)
            (sum_stepGen_projLeft (fun _ => ω i) (fun η => moveConfig η i ⟨i.val + 1, h⟩) _ p x')
            (sum_stepGen_projLeft (fun _ => 1 - ω ⟨i.val + 1, h⟩) (fun η => moveConfig η ⟨i.val + 1, h⟩ i) _ p x')
      · rw [dif_neg h, dif_neg h]
        simp
    exact (mul_projLeft_apply QZ p x').trans (hmid.trans (projLeft_mul_apply (generator ω) p x').symm)
  have hQZ_right : QZ * projRight (Configuration N k) (OpenConfig a b) =
      projRight (Configuration N k) (OpenConfig a b) * QY := by
    simp only [QZ, coupledGen, QY, openGen, Matrix.add_mul, Matrix.mul_add]
    rw [mat_sum_mul Finset.univ QZ_bond (projRight (Configuration N k) (OpenConfig a b))]
    rw [mat_mul_sum Finset.univ (projRight (Configuration N k) (OpenConfig a b))]
    have hda_eq' : QZ_da * projRight (Configuration N k) (OpenConfig a b) =
        projRight (Configuration N k) (OpenConfig a b) * QY_da :=
      stepGen_mul_projRight (fun _ => da) (fun p => p.1) (fun ξ => eraseOpen ξ a)
    have hcb_eq' : QZ_cb * projRight (Configuration N k) (OpenConfig a b) =
        projRight (Configuration N k) (OpenConfig a b) * QY_cb :=
      stepGen_mul_projRight (fun _ => cb) (fun p => p.1) (fun ξ => createOpen ξ b hbI)
    have hdb_eq' : QZ_db * projRight (Configuration N k) (OpenConfig a b) =
        projRight (Configuration N k) (OpenConfig a b) * QY_db :=
      stepGen_mul_projRight (fun _ => (1 : ℝ)) (fun p => p.1) (fun ξ => eraseOpen ξ b)
    change (∑ i, QZ_bond i * projRight _ _) + QZ_ca_extra * projRight _ _ + QZ_da * projRight _ _ +
      QZ_cb * projRight _ _ + QZ_db * projRight _ _ =
      (∑ i, projRight _ _ * QY_int i) + projRight _ _ * QY_ca + projRight _ _ * QY_da +
      projRight _ _ * QY_cb + projRight _ _ * QY_db
    rw [hda_eq', hcb_eq', hdb_eq']
    congr 3
    have hca_split : projRight (Configuration N k) (OpenConfig a b) * QY_ca =
        projRight (Configuration N k) (OpenConfig a b) * stepGen (fun _ => ω aPrev) (fun ξ => createOpen ξ a haI) +
        projRight (Configuration N k) (OpenConfig a b) * stepGen (fun _ => 1 - ω aPrev) (fun ξ => createOpen ξ a haI) := by
      rw [← Matrix.mul_add]
      congr 1
      ext ξ ξ'
      simp only [QY_ca, Matrix.add_apply, stepGen]
      split_ifs <;> ring
    have hca_ex : QZ_ca_extra * projRight (Configuration N k) (OpenConfig a b) =
        projRight (Configuration N k) (OpenConfig a b) * stepGen (fun _ => 1 - ω aPrev) (fun ξ => createOpen ξ a haI) :=
      stepGen_mul_projRight (fun _ => 1 - ω aPrev) (fun p => p.1) (fun ξ => createOpen ξ a haI)
    rw [hca_split, hca_ex, ← add_assoc]
    congr 1
    have hsum_eq : ∑ i : Fin N, QZ_bond i * projRight (Configuration N k) (OpenConfig a b) =
        (∑ i : Fin N, projRight (Configuration N k) (OpenConfig a b) * QY_int i) +
        projRight (Configuration N k) (OpenConfig a b) * stepGen (fun _ => ω aPrev) (fun ξ => createOpen ξ a haI) := by
      have haPrev_not : ¬ (a.val ≤ aPrev.val ∧ aPrev.val < b.val) := by simp [aPrev]; omega
      have hterm : ∀ i : Fin N, QZ_bond i * projRight (Configuration N k) (OpenConfig a b) =
          projRight (Configuration N k) (OpenConfig a b) * QY_int i +
          if i = aPrev then projRight (Configuration N k) (OpenConfig a b) * stepGen (fun _ => ω aPrev) (fun ξ => createOpen ξ a haI)
          else 0 := by
        intro i
        simp only [QZ_bond, coupledBondGen, QY_int, openGenInt]
        by_cases h : i.val + 1 < N
        · rw [dif_pos h]
          by_cases hi : a.val ≤ i.val ∧ i.val < b.val
          · have hne : i ≠ aPrev := fun heq => haPrev_not (heq ▸ hi)
            rw [dif_pos hi, dif_pos hi, if_neg hne, add_zero, Matrix.add_mul, mat_mul_add]
            exact congr_arg₂ (· + ·)
              (stepGen_mul_projRight (fun _ => ω i) (fun p => moveConfig p.1 i ⟨i.val + 1, h⟩)
                (fun ξ => moveOpen ξ i ⟨i.val + 1, h⟩ _))
              (stepGen_mul_projRight (fun _ => 1 - ω ⟨i.val + 1, h⟩) (fun p => moveConfig p.1 ⟨i.val + 1, h⟩ i)
                (fun ξ => moveOpen ξ ⟨i.val + 1, h⟩ i _))
          · rw [dif_neg hi, dif_neg hi, Matrix.mul_zero, zero_add]
            by_cases ha' : i = aPrev
            · subst ha'
              rw [dif_pos rfl, if_pos rfl, Matrix.add_mul,
                  stepGen_mul_projRight (fun _ => ω aPrev)
                    (fun p => moveConfig p.1 aPrev ⟨aPrev.val + 1, h⟩) (fun ξ => createOpen ξ a haI),
                  stepGen_mul_projRight_idle, add_zero]
            · rw [dif_neg ha', if_neg ha', Matrix.add_mul, stepGen_mul_projRight_idle,
                stepGen_mul_projRight_idle, add_zero]
        · have hi : ¬ (a.val ≤ i.val ∧ i.val < b.val) := by omega
          have hne : i ≠ aPrev := fun heq => h (heq ▸ haPrev_lt)
          rw [dif_neg h, dif_neg hi, if_neg hne, Matrix.zero_mul, Matrix.mul_zero, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    exact hsum_eq
  exact ⟨hQZ_gen, hQZ_left, hQZ_right⟩

lemma coupled_gen_drift {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (a b : Fin N) (ha0 : 0 < a.val) (hab : a.val < b.val)
    (da cb : ℝ) (hda : 0 < da) (hcb : 0 < cb) :
    ∀ p : Configuration N k × OpenConfig a b,
      (coupledGen ω a b ha0 hab da cb *ᵥ coupledPhi a b) p ≤
        da + 2 * (if b ∈ p.2.val then 1 else 0) := by
  let I : Finset (Fin N) := Finset.Icc a b
  have haI : a ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hab.le⟩
  have hbI : b ∈ I := Finset.mem_Icc.mpr ⟨hab.le, le_rfl⟩
  let aPrev : Fin N := ⟨a.val - 1, by omega⟩
  have haPrev_lt : aPrev.val + 1 < N := by simp [aPrev]; omega
  have haPrev_eq : (⟨aPrev.val + 1, haPrev_lt⟩ : Fin N) = a := Fin.ext (by simp [aPrev]; omega)
  let QZ_bond := coupledBondGen (k := k) ω a b ha0 hab
  let QZ_ca_extra : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    stepGen (fun _ => 1 - ω aPrev) (fun p => (p.1, createOpen p.2 a haI))
  let QZ_da : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    stepGen (fun _ => da) (fun p => (p.1, eraseOpen p.2 a))
  let QZ_cb : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    stepGen (fun _ => cb) (fun p => (p.1, createOpen p.2 b hbI))
  let QZ_db : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    stepGen (fun _ => (1 : ℝ)) (fun p => (p.1, eraseOpen p.2 b))
  let QZ := coupledGen (k := k) ω a b ha0 hab da cb
  let φSite := coupledPhiSite (k := k) a b
  let Φ := coupledPhi (k := k) a b
  refine fun p => ?_
  rcases p with ⟨η, ξ⟩
  show (QZ *ᵥ Φ) (η, ξ) ≤ da + 2 * (if b ∈ ξ.val then 1 else 0)
  ·
    -- Helper: difference of Φ when only sites in {u, v} change
    have hdiff2 : ∀ (p' : Configuration N k × OpenConfig a b) (u v : Fin N),
        (∀ x : Fin N, x ≠ u → x ≠ v → (x ∈ p'.1.val ↔ x ∈ η.val) ∧ (x ∈ p'.2.val ↔ x ∈ ξ.val)) →
        u ≠ v →
        Φ p' - Φ (η, ξ) = (φSite p' u - φSite (η, ξ) u) + (φSite p' v - φSite (η, ξ) v) := by
      intro p' u v hsame huv
      simp only [Φ, coupledPhi, ← Finset.sum_sub_distrib]
      have hsub : ({u, v} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair huv]
      · intro x _ hx
        have hxu : x ≠ u := fun h => hx (by simp [h])
        have hxv : x ≠ v := fun h => hx (by simp [h])
        have hs := hsame x hxu hxv
        simp [φSite, coupledPhiSite, coupledPhiSite, hs.1, hs.2]
    have hdiff1 : ∀ (p' : Configuration N k × OpenConfig a b) (u : Fin N),
        (∀ x : Fin N, x ≠ u → (x ∈ p'.1.val ↔ x ∈ η.val) ∧ (x ∈ p'.2.val ↔ x ∈ ξ.val)) →
        Φ p' - Φ (η, ξ) = φSite p' u - φSite (η, ξ) u := by
      intro p' u hsame
      simp only [Φ, coupledPhi, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single u]
      · intro x _ hxu
        have hs := hsame x hxu
        simp [φSite, coupledPhiSite, coupledPhiSite, hs.1, hs.2]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    have hmem_moveC : ∀ (u v x : Fin N), x ≠ u → x ≠ v →
        (x ∈ (moveConfig η u v).val ↔ x ∈ η.val) := by
      intro u v x hxu hxv
      unfold moveConfig
      split_ifs with hc
      · simp [Finset.mem_insert, Finset.mem_erase, hxu, hxv]
      · rfl
    have hmem_moveO : ∀ (u v x : Fin N) (hv : v ∈ I), x ≠ u → x ≠ v →
        (x ∈ (moveOpen ξ u v hv).val ↔ x ∈ ξ.val) := by
      intro u v x hv hxu hxv
      unfold moveOpen
      split_ifs with hc
      · simp [Finset.mem_insert, Finset.mem_erase, hxu, hxv]
      · rfl
    -- Bound each bond term
    have hbond_le : ∀ i : Fin N, (QZ_bond i *ᵥ Φ) (η, ξ) ≤
        if i = b then (if b ∈ ξ.val then 1 else 0) else 0 := by
      intro i
      simp only [QZ_bond, coupledBondGen]
      by_cases h : i.val + 1 < N
      · rw [dif_pos h]
        let i1 : Fin N := ⟨i.val + 1, h⟩
        have hii1 : i ≠ i1 := fun he => by have := congr_arg Fin.val he; simp [i1] at this
        by_cases hi : a.val ≤ i.val ∧ i.val < b.val
        · have hne_b : i ≠ b := fun he => by omega
          rw [dif_pos hi, if_neg hne_b, Matrix.add_mulVec, Pi.add_apply, stepGen_mulVec, stepGen_mulVec]
          have hi1_le : i1.val ≤ b.val := by simp [i1]; omega
          have hi1_ge : a.val ≤ i1.val := by simp [i1]; omega
          have hi1I : i1 ∈ I := Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp [i1]; omega), Fin.le_def.mpr (by dsimp [i1]; omega)⟩
          have hiI : i ∈ I := Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
          -- Right interior coupled jump: ΔΦ <= 0
          have hR : Φ (moveConfig η i i1, moveOpen ξ i i1 hi1I) - Φ (η, ξ) ≤ 0 := by
            rw [hdiff2 _ i i1 (fun x hxi hxi1 => ⟨hmem_moveC i i1 x hxi hxi1, hmem_moveO i i1 x hi1I hxi hxi1⟩) hii1]
            have hnb1 : ¬ (b.val < i.val) := by omega
            have hnb2 : ¬ (b.val < i1.val) := by omega
            simp only [φSite, coupledPhiSite, hnb1, hnb2, hi.1, hi1_ge, ↓reduceIte]
            have hmC1 : (i ∈ (moveConfig η i i1).val) ↔ (if decide (i ∈ η.val) && !decide (i1 ∈ η.val) then false else decide (i ∈ η.val)) = true := by
              by_cases h1 : i ∈ η.val <;> by_cases h2 : i1 ∈ η.val <;> simp [moveConfig, h1, h2, hii1]
            have hmC2 : (i1 ∈ (moveConfig η i i1).val) ↔ (if decide (i ∈ η.val) && !decide (i1 ∈ η.val) then true else decide (i1 ∈ η.val)) = true := by
              by_cases h1 : i ∈ η.val <;> by_cases h2 : i1 ∈ η.val <;> simp [moveConfig, h1, h2, hii1.symm]
            have hmO1 : (i ∈ (moveOpen ξ i i1 hi1I).val) ↔ (if decide (i ∈ ξ.val) && !decide (i1 ∈ ξ.val) then false else decide (i ∈ ξ.val)) = true := by
              by_cases h1 : i ∈ ξ.val <;> by_cases h2 : i1 ∈ ξ.val <;> simp [moveOpen, h1, h2, hii1]
            have hmO2 : (i1 ∈ (moveOpen ξ i i1 hi1I).val) ↔ (if decide (i ∈ ξ.val) && !decide (i1 ∈ ξ.val) then true else decide (i1 ∈ ξ.val)) = true := by
              by_cases h1 : i ∈ ξ.val <;> by_cases h2 : i1 ∈ ξ.val <;> simp [moveOpen, h1, h2, hii1.symm]
            have hb := bool_coupled_jump_le (decide (i ∈ η.val)) (decide (i1 ∈ η.val)) (decide (i ∈ ξ.val)) (decide (i1 ∈ ξ.val))
            simpa only [hmC1, hmC2, hmO1, hmO2, Bool.and_eq_true, Bool.not_eq_true',
              Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] using hb
          -- Left interior coupled jump: ΔΦ <= 0
          have hL : Φ (moveConfig η i1 i, moveOpen ξ i1 i hiI) - Φ (η, ξ) ≤ 0 := by
            rw [hdiff2 _ i1 i (fun x hxi1 hxi => ⟨hmem_moveC i1 i x hxi1 hxi, hmem_moveO i1 i x hiI hxi1 hxi⟩) hii1.symm]
            have hnb1 : ¬ (b.val < i.val) := by omega
            have hnb2 : ¬ (b.val < i1.val) := by omega
            simp only [φSite, coupledPhiSite, hnb1, hnb2, hi.1, hi1_ge, ↓reduceIte]
            have hmC1 : (i1 ∈ (moveConfig η i1 i).val) ↔ (if decide (i1 ∈ η.val) && !decide (i ∈ η.val) then false else decide (i1 ∈ η.val)) = true := by
              by_cases h1 : i1 ∈ η.val <;> by_cases h2 : i ∈ η.val <;> simp [moveConfig, h1, h2, hii1.symm]
            have hmC2 : (i ∈ (moveConfig η i1 i).val) ↔ (if decide (i1 ∈ η.val) && !decide (i ∈ η.val) then true else decide (i ∈ η.val)) = true := by
              by_cases h1 : i1 ∈ η.val <;> by_cases h2 : i ∈ η.val <;> simp [moveConfig, h1, h2, hii1]
            have hmO1 : (i1 ∈ (moveOpen ξ i1 i hiI).val) ↔ (if decide (i1 ∈ ξ.val) && !decide (i ∈ ξ.val) then false else decide (i1 ∈ ξ.val)) = true := by
              by_cases h1 : i1 ∈ ξ.val <;> by_cases h2 : i ∈ ξ.val <;> simp [moveOpen, h1, h2, hii1.symm]
            have hmO2 : (i ∈ (moveOpen ξ i1 i hiI).val) ↔ (if decide (i1 ∈ ξ.val) && !decide (i ∈ ξ.val) then true else decide (i ∈ ξ.val)) = true := by
              by_cases h1 : i1 ∈ ξ.val <;> by_cases h2 : i ∈ ξ.val <;> simp [moveOpen, h1, h2, hii1]
            have hb := bool_coupled_jump_le (decide (i1 ∈ η.val)) (decide (i ∈ η.val)) (decide (i1 ∈ ξ.val)) (decide (i ∈ ξ.val))
            simpa only [hmC1, hmC2, hmO1, hmO2, Bool.and_eq_true, Bool.not_eq_true',
              Bool.not_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] using hb
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hω i).1.le hR)
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hω i1).2.le) hL)
        · rw [dif_neg hi]
          by_cases ha' : i = aPrev
          · have hne_b : i ≠ b := fun he => by
              have h1 : i.val = b.val := congr_arg Fin.val he
              have h2 : i.val = a.val - 1 := by rw [ha']
              omega
            rw [dif_pos ha', if_neg hne_b, Matrix.add_mulVec, Pi.add_apply, stepGen_mulVec, stepGen_mulVec]
            have hi1a : i1 = a := by subst ha'; exact haPrev_eq
            have hi_lt_a : i.val < a.val := by subst ha'; simp [aPrev]; omega
            have hnb_i : ¬ (b.val < i.val) := by omega
            have hna_i : ¬ (a.val ≤ i.val) := by omega
            have hnb_a : ¬ (b.val < a.val) := by omega
            have hR : Φ (moveConfig η i i1, createOpen ξ a haI) - Φ (η, ξ) ≤ 0 := by
              rw [hdiff2 _ i a (fun x hxi hxa => ⟨hmem_moveC i i1 x hxi (hi1a ▸ hxa),
                by simp [createOpen, hxa]⟩) (hi1a ▸ hii1)]
              simp only [φSite, coupledPhiSite, hnb_i, hna_i, hnb_a, le_rfl, ↓reduceIte, sub_self, zero_add,
                createOpen, Finset.mem_insert_self, not_true_eq_false, and_false]
              split_ifs <;> norm_num
            have hL : Φ (moveConfig η i1 i, ξ) - Φ (η, ξ) ≤ 0 := by
              rw [hdiff2 _ i a (fun x hxi hxa => ⟨hmem_moveC i1 i x (hi1a ▸ hxa) hxi, Iff.rfl⟩)
                (hi1a ▸ hii1)]
              simp only [φSite, coupledPhiSite, hnb_i, hna_i, hnb_a, le_rfl, ↓reduceIte, sub_self, zero_add]
              rw [hi1a]
              by_cases h1 : a ∈ η.val <;> by_cases h2 : i ∈ η.val <;> by_cases h3 : a ∈ ξ.val <;>
                simp [moveConfig, h1, h2, h3, hi1a ▸ hii1, (hi1a ▸ hii1).symm]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hω i).1.le hR)
              (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hω i1).2.le) hL)
          · rw [dif_neg ha', Matrix.add_mulVec, Pi.add_apply, stepGen_mulVec, stepGen_mulVec]
            by_cases hib : i = b
            · rw [if_pos hib]
              have hnb_b : ¬ (b.val < i.val) := by rw [hib]; exact lt_irrefl _
              have hba : a.val ≤ i.val := by rw [hib]; exact hab.le
              have hbi1 : b.val < i1.val := by simp [i1, hib]
              have hR : Φ (moveConfig η i i1, ξ) - Φ (η, ξ) ≤ if b ∈ ξ.val then 1 else 0 := by
                rw [hdiff2 _ i i1 (fun x hxb hxi1 => ⟨hmem_moveC i i1 x hxb hxi1, Iff.rfl⟩) hii1]
                simp only [φSite, coupledPhiSite, hnb_b, hba, hbi1, ↓reduceIte]
                rw [hib]
                by_cases h1 : b ∈ η.val <;> by_cases h2 : i1 ∈ η.val <;> by_cases h3 : b ∈ ξ.val <;>
                  simp [moveConfig, h1, h2, h3, hib ▸ hii1, (hib ▸ hii1).symm]
              have hL : Φ (moveConfig η i1 i, ξ) - Φ (η, ξ) ≤ 0 := by
                rw [hdiff2 _ i i1 (fun x hxb hxi1 => ⟨hmem_moveC i1 i x hxi1 hxb, Iff.rfl⟩) hii1]
                simp only [φSite, coupledPhiSite, hnb_b, hba, hbi1, ↓reduceIte]
                rw [hib]
                by_cases h1 : b ∈ η.val <;> by_cases h2 : i1 ∈ η.val <;> by_cases h3 : b ∈ ξ.val <;>
                  simp [moveConfig, h1, h2, h3, hib ▸ hii1, (hib ▸ hii1).symm]
              have hR' : ω i * (Φ (moveConfig η i i1, ξ) - Φ (η, ξ)) ≤ if b ∈ ξ.val then 1 else 0 := by
                calc ω i * (Φ (moveConfig η i i1, ξ) - Φ (η, ξ))
                    ≤ ω i * (if b ∈ ξ.val then 1 else 0) :=
                      mul_le_mul_of_nonneg_left hR (hω i).1.le
                  _ ≤ 1 * (if b ∈ ξ.val then 1 else 0) :=
                      mul_le_mul_of_nonneg_right (hω i).2.le (by split_ifs <;> norm_num)
                  _ = if b ∈ ξ.val then 1 else 0 := one_mul _
              linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hω i1).2.le) hL]
            · rw [if_neg hib]
              -- Either both i, i1 < a or both i, i1 > b
              have hcase : (i.val < a.val ∧ i1.val < a.val) ∨ (b.val < i.val ∧ b.val < i1.val) := by
                have hne_ap : i.val ≠ a.val - 1 := fun he => ha' (Fin.ext (by simp [aPrev]; omega))
                have hne_b : i.val ≠ b.val := fun he => hib (Fin.ext he)
                simp only [i1]
                omega
              rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hR : Φ (moveConfig η i i1, ξ) - Φ (η, ξ) = 0 := by
                  rw [hdiff2 _ i i1 (fun x hxi hxi1 => ⟨hmem_moveC i i1 x hxi hxi1, Iff.rfl⟩) hii1]
                  have hnb1 : ¬ (b.val < i.val) := by omega
                  have hnb2 : ¬ (b.val < i1.val) := by omega
                  have hna1 : ¬ (a.val ≤ i.val) := by omega
                  have hna2 : ¬ (a.val ≤ i1.val) := by omega
                  simp [φSite, coupledPhiSite, hnb1, hnb2, hna1, hna2]
                have hL : Φ (moveConfig η i1 i, ξ) - Φ (η, ξ) = 0 := by
                  rw [hdiff2 _ i i1 (fun x hxi hxi1 => ⟨hmem_moveC i1 i x hxi1 hxi, Iff.rfl⟩) hii1]
                  have hnb1 : ¬ (b.val < i.val) := by omega
                  have hnb2 : ¬ (b.val < i1.val) := by omega
                  have hna1 : ¬ (a.val ≤ i.val) := by omega
                  have hna2 : ¬ (a.val ≤ i1.val) := by omega
                  simp [φSite, coupledPhiSite, hnb1, hnb2, hna1, hna2]
                rw [hR, hL]; ring_nf; exact le_rfl
              · have hR : Φ (moveConfig η i i1, ξ) - Φ (η, ξ) = 0 := by
                  rw [hdiff2 _ i i1 (fun x hxi hxi1 => ⟨hmem_moveC i i1 x hxi hxi1, Iff.rfl⟩) hii1]
                  simp only [φSite, coupledPhiSite, h1, h2, ↓reduceIte]
                  by_cases hm1 : i ∈ η.val <;> by_cases hm2 : i1 ∈ η.val <;>
                    simp [moveConfig, hm1, hm2, hii1, hii1.symm] <;> ring
                have hL : Φ (moveConfig η i1 i, ξ) - Φ (η, ξ) = 0 := by
                  rw [hdiff2 _ i i1 (fun x hxi hxi1 => ⟨hmem_moveC i1 i x hxi1 hxi, Iff.rfl⟩) hii1]
                  simp only [φSite, coupledPhiSite, h1, h2, ↓reduceIte]
                  by_cases hm1 : i ∈ η.val <;> by_cases hm2 : i1 ∈ η.val <;>
                    simp [moveConfig, hm1, hm2, hii1, hii1.symm] <;> ring
                rw [hR, hL]; ring_nf; exact le_rfl
      · rw [dif_neg h]
        simp only [Matrix.zero_mulVec, Pi.zero_apply]
        split_ifs <;> norm_num
    -- Bound the 4 uncoupled ξ boundary clocks
    have hca_le : (QZ_ca_extra *ᵥ Φ) (η, ξ) ≤ 0 := by
      simp only [QZ_ca_extra, stepGen_mulVec]
      refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hω aPrev).2.le) ?_
      rw [hdiff1 _ a (fun x hxa => ⟨Iff.rfl, by simp [createOpen, hxa]⟩)]
      have hnb : ¬ (b.val < a.val) := by omega
      simp only [φSite, coupledPhiSite, hnb, le_rfl, ↓reduceIte, createOpen, Finset.mem_insert_self,
        not_true_eq_false, and_false]
      split_ifs <;> norm_num
    have hda_le : (QZ_da *ᵥ Φ) (η, ξ) ≤ da := by
      simp only [QZ_da, stepGen_mulVec]
      have h1 : Φ (η, eraseOpen ξ a) - Φ (η, ξ) ≤ 1 := by
        rw [hdiff1 _ a (fun x hxa => ⟨Iff.rfl, by simp [eraseOpen, hxa]⟩)]
        have hnb : ¬ (b.val < a.val) := by omega
        simp only [φSite, coupledPhiSite, hnb, le_rfl, ↓reduceIte]
        split_ifs <;> norm_num
      calc da * (Φ (η, eraseOpen ξ a) - Φ (η, ξ)) ≤ da * 1 := mul_le_mul_of_nonneg_left h1 hda.le
        _ = da := mul_one da
    have hcb_le : (QZ_cb *ᵥ Φ) (η, ξ) ≤ 0 := by
      simp only [QZ_cb, stepGen_mulVec]
      refine mul_nonpos_of_nonneg_of_nonpos hcb.le ?_
      rw [hdiff1 _ b (fun x hxb => ⟨Iff.rfl, by simp [createOpen, hxb]⟩)]
      have hnb : ¬ (b.val < b.val) := lt_irrefl _
      simp only [φSite, coupledPhiSite, hnb, hab.le, ↓reduceIte, createOpen, Finset.mem_insert_self,
        not_true_eq_false, and_false]
      split_ifs <;> norm_num
    have hdb_le : (QZ_db *ᵥ Φ) (η, ξ) ≤ if b ∈ ξ.val then 1 else 0 := by
      simp only [QZ_db, stepGen_mulVec, one_mul]
      rw [hdiff1 _ b (fun x hxb => ⟨Iff.rfl, by simp [eraseOpen, hxb]⟩)]
      have hnb : ¬ (b.val < b.val) := lt_irrefl _
      simp only [φSite, coupledPhiSite, hnb, hab.le, ↓reduceIte, eraseOpen, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, not_false_eq_true, and_true]
      by_cases h1 : b ∈ η.val <;> by_cases h2 : b ∈ ξ.val <;> simp [h1, h2]
    have hsum_bonds : ((∑ i : Fin N, QZ_bond i) *ᵥ Φ) (η, ξ) ≤ if b ∈ ξ.val then 1 else 0 := by
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      calc ∑ i : Fin N, (QZ_bond i *ᵥ Φ) (η, ξ)
          ≤ ∑ i : Fin N, if i = b then (if b ∈ ξ.val then 1 else 0) else 0 :=
            Finset.sum_le_sum fun i _ => hbond_le i
        _ = if b ∈ ξ.val then 1 else 0 := by simp
    simp only [QZ, coupledGen, Matrix.add_mulVec, Pi.add_apply]
    change ((∑ i, QZ_bond i) *ᵥ Φ) (η, ξ) + (QZ_ca_extra *ᵥ Φ) (η, ξ) + (QZ_da *ᵥ Φ) (η, ξ) +
      (QZ_cb *ᵥ Φ) (η, ξ) + (QZ_db *ᵥ Φ) (η, ξ) ≤ _
    linarith

lemma mixingTime_ge_flux {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) (a b : Fin N) (ha0 : 0 < a.val) (hab : a.val < b.val)
    (hka : k ≤ 2 * a.val)
    (hpiB : ∑ η ∈ Finset.univ.filter (fun η : Configuration N k => ∃ x ∈ η.val, x.val ≤ b.val),
      equilibrium ω η ≤ 1 / 8) :
    ((k : ℝ) / 24) * Real.sqrt (siteWeight ω a / siteWeight ω b) ≤ mixingTime k ω := by
  have hkN : k ≤ N := by omega
  let Wa : ℝ := siteWeight ω a
  let Wb : ℝ := siteWeight ω b
  have hWa : 0 < Wa := siteWeight_pos hω a
  have hWb : 0 < Wb := siteWeight_pos hω b
  let lam : ℝ := (Real.sqrt (Wa * Wb))⁻¹
  have hlam : 0 < lam := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hWa hWb))
  let da : ℝ := (lam * Wa)⁻¹
  let cb : ℝ := lam * Wb
  have hda : 0 < da := inv_pos.mpr (mul_pos hlam hWa)
  have hcb : 0 < cb := mul_pos hlam hWb
  have hda_eq : da = Real.sqrt (Wb / Wa) := by
    simp only [da, lam]
    rw [Real.sqrt_mul hWa.le, Real.sqrt_div hWb.le]
    have hsqa : Real.sqrt Wa ≠ 0 := (Real.sqrt_pos.mpr hWa).ne'
    have hsqb : Real.sqrt Wb ≠ 0 := (Real.sqrt_pos.mpr hWb).ne'
    have hmul : Real.sqrt Wa * Real.sqrt Wa = Wa := Real.mul_self_sqrt hWa.le
    field_simp [hsqa, hsqb]
    linarith
  have hcb_eq : cb = Real.sqrt (Wb / Wa) := by
    simp only [cb, lam]
    rw [Real.sqrt_mul hWa.le, Real.sqrt_div hWb.le]
    have hsqa : Real.sqrt Wa ≠ 0 := (Real.sqrt_pos.mpr hWa).ne'
    have hsqb : Real.sqrt Wb ≠ 0 := (Real.sqrt_pos.mpr hWb).ne'
    have hmul : Real.sqrt Wb * Real.sqrt Wb = Wb := Real.mul_self_sqrt hWb.le
    field_simp [hsqa, hsqb]
    linarith
  let plam := openPlam ω lam
  let μ := openMu ω a b lam
  let QY := openGen ω a b hab da cb
  let QZ : Matrix (Configuration N k × OpenConfig a b) (Configuration N k × OpenConfig a b) ℝ :=
    coupledGen ω a b ha0 hab da cb
  let φSite := coupledPhiSite (k := k) a b
  let Φ := coupledPhi (k := k) a b
  obtain ⟨hμ_nonneg, hμ_sum, hμ_b, hplam_b_le, hQY_gen, hμ_stat⟩ :=
    open_boundary_props hω a b hab
  obtain ⟨hQZ_gen, hQZ_left, hQZ_right⟩ :=
    coupled_gen_props (k := k) hω a b ha0 hab da cb hda hcb
  have hQZ_Phi := coupled_gen_drift (k := k) hω a b ha0 hab da cb hda hcb
  -- Now lower bound mixingTime
  unfold mixingTime
  refine le_csInf (mixingSet_nonempty_exclusion hω hkN) ?_
  rintro t ⟨ht, hmix⟩
  let η0 : Configuration N k := leftConfig hkN
  let ψ : ℝ → ℝ := fun s =>
    ∑ ξ : OpenConfig a b, μ ξ *
      ∑ p' : Configuration N k × OpenConfig a b, NormedSpace.exp (s • QZ) (η0, ξ) p' * Φ p'
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ
      (∑ ξ : OpenConfig a b, μ ξ *
        ∑ p' : Configuration N k × OpenConfig a b,
          NormedSpace.exp (s • QZ) (η0, ξ) p' * (QZ *ᵥ Φ) p') s := by
    intro s
    have h1 : HasDerivAt ψ
        (∑ ξ : OpenConfig a b, μ ξ *
          ∑ p' : Configuration N k × OpenConfig a b,
            (NormedSpace.exp (s • QZ) * QZ) (η0, ξ) p' * Φ p') s :=
      HasDerivAt.fun_sum fun ξ _ =>
        (HasDerivAt.fun_sum fun p' _ =>
          (hasDerivAt_exp_entry QZ (η0, ξ) p' s).mul_const (Φ p')).const_mul (μ ξ)
    convert h1 using 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p' _ => by ring
  have hψ_deriv_le : ∀ s : ℝ, 0 ≤ s → deriv ψ s ≤ 3 * Real.sqrt (Wb / Wa) := by
    intro s hs
    rw [(hψ_deriv s).deriv]
    have hmargY : ∀ (ξ : OpenConfig a b) (ξ' : OpenConfig a b),
        ∑ η' : Configuration N k, NormedSpace.exp (s • QZ) (η0, ξ) (η', ξ') =
          NormedSpace.exp (s • QY) ξ ξ' := by
      intro ξ ξ'
      have hint := exp_intertwine QZ (projRight (Configuration N k) (OpenConfig a b)) QY hQZ_right s
      have he := congr_fun (congr_fun hint (η0, ξ)) ξ'
      simpa [Matrix.mul_apply, projRight, Fintype.sum_prod_type] using he
    calc ∑ ξ : OpenConfig a b, μ ξ *
            ∑ p' : Configuration N k × OpenConfig a b,
              NormedSpace.exp (s • QZ) (η0, ξ) p' * (QZ *ᵥ Φ) p'
        ≤ ∑ ξ : OpenConfig a b, μ ξ *
            ∑ p' : Configuration N k × OpenConfig a b,
              NormedSpace.exp (s • QZ) (η0, ξ) p' * (da + 2 * (if b ∈ p'.2.val then 1 else 0)) := by
          refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p' _ => mul_le_mul_of_nonneg_left (hQZ_Phi p')
              (exp_nonneg_of_isGen hQZ_gen s hs (η0, ξ) p')) (hμ_nonneg ξ)
      _ = ∑ ξ : OpenConfig a b, μ ξ *
            ∑ ξ' : OpenConfig a b, NormedSpace.exp (s • QY) ξ ξ' * (da + 2 * (if b ∈ ξ'.val then 1 else 0)) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          congr 1
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun ξ' _ => ?_
          dsimp only
          calc ∑ x : Configuration N k,
                NormedSpace.exp (s • QZ) (η0, ξ) (x, ξ') * (da + 2 * (if b ∈ ξ'.val then 1 else 0))
              = (∑ x : Configuration N k, NormedSpace.exp (s • QZ) (η0, ξ) (x, ξ')) *
                  (da + 2 * (if b ∈ ξ'.val then 1 else 0)) := (Finset.sum_mul _ _ _).symm
            _ = NormedSpace.exp (s • QY) ξ ξ' * (da + 2 * (if b ∈ ξ'.val then 1 else 0)) := by
                rw [hmargY ξ ξ']
      _ = ∑ ξ' : OpenConfig a b, μ ξ' * (da + 2 * (if b ∈ ξ'.val then 1 else 0)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ' _ => ?_
          have hst := exp_stationary μ hμ_stat s ξ'
          calc ∑ ξ : OpenConfig a b, μ ξ * (NormedSpace.exp (s • QY) ξ ξ' *
                (da + 2 * (if b ∈ ξ'.val then 1 else 0)))
              = (∑ ξ : OpenConfig a b, μ ξ * NormedSpace.exp (s • QY) ξ ξ') *
                  (da + 2 * (if b ∈ ξ'.val then 1 else 0)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun ξ _ => by ring
            _ = μ ξ' * (da + 2 * (if b ∈ ξ'.val then 1 else 0)) := by rw [hst]
      _ = da + 2 * plam b := by
          have hsplit : ∑ ξ' : OpenConfig a b, μ ξ' * (da + 2 * (if b ∈ ξ'.val then 1 else 0)) =
              (∑ ξ', μ ξ') * da + 2 * ∑ ξ', (if b ∈ ξ'.val then μ ξ' else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun ξ' _ => by split_ifs <;> ring
          rw [hsplit, hμ_sum, one_mul, hμ_b]
      _ ≤ 3 * Real.sqrt (Wb / Wa) := by
          linarith [hda_eq, hcb_eq, hplam_b_le]
  -- Integrate ψ' from 0 to t: ψ(t) <= ψ(0) + 3 * t * sqrt(Wb / Wa)
  have hψ_le : ψ t ≤ ψ 0 + t * (3 * Real.sqrt (Wb / Wa)) := by
    let g : ℝ → ℝ := fun s => s * (3 * Real.sqrt (Wb / Wa)) - ψ s
    have hgderiv : ∀ s : ℝ, HasDerivAt g (3 * Real.sqrt (Wb / Wa) - deriv ψ s) s := fun s => by
      have h1 := ((hasDerivAt_id s).mul_const (3 * Real.sqrt (Wb / Wa))).fun_sub (hψ_deriv s)
      simpa [id, (hψ_deriv s).deriv] using h1
    have hmg : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hgderiv s).continuousAt.continuousWithinAt)
        (fun s _ => (hgderiv s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hgderiv s).deriv]
          exact sub_nonneg.mpr (hψ_deriv_le s (Set.mem_Ici.mp (interior_subset hs))))
    have h0t := hmg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [g, zero_mul, zero_sub] at h0t
    linarith
  -- Upper bound ψ(0) <= k / 2
  have hψ0_le : ψ 0 ≤ (k : ℝ) / 2 := by
    have hPhi0 : ∀ ξ : OpenConfig a b, Φ (η0, ξ) ≤ (k : ℝ) / 2 := by
      intro ξ
      have hle1 : Φ (η0, ξ) ≤ ∑ x : Fin N, if a.val ≤ x.val ∧ x.val < k then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [φSite, coupledPhiSite, η0, leftConfig, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : b.val < x.val
        · have h2 : a.val ≤ x.val := by omega
          by_cases h3 : x.val < k <;> simp [h1, h2, h3]
        · by_cases h2 : a.val ≤ x.val
          · by_cases h3 : x.val < k <;> by_cases h4 : x ∈ ξ.val <;> simp [h1, h2, h3, h4]
          · simp [h1, h2]
      have hcard : (∑ x : Fin N, if a.val ≤ x.val ∧ x.val < k then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun x : Fin N => a.val ≤ x.val ∧ x.val < k)).card : ℝ) := by
        simp [Finset.sum_boole]
      have hcard_le : (Finset.univ.filter (fun x : Fin N => a.val ≤ x.val ∧ x.val < k)).card ≤ k - a.val := by
        have hsub : Finset.univ.filter (fun x : Fin N => a.val ≤ x.val ∧ x.val < k) ⊆
            (Finset.Ico a.val k).attach.image (fun m => ⟨m.1, by have := (Finset.mem_Ico.mp m.2).2; omega⟩) := by
          intro x hx
          have hxp := (Finset.mem_filter.mp hx).2
          refine Finset.mem_image.mpr ⟨⟨x.val, Finset.mem_Ico.mpr hxp⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
        calc (Finset.univ.filter (fun x : Fin N => a.val ≤ x.val ∧ x.val < k)).card
            ≤ ((Finset.Ico a.val k).attach.image _).card := Finset.card_le_card hsub
          _ ≤ (Finset.Ico a.val k).attach.card := Finset.card_image_le
          _ = (Finset.Ico a.val k).card := Finset.card_attach
          _ = k - a.val := Nat.card_Ico a.val k
      have hle2 : ((k - a.val : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
        have : 2 * (k - a.val) ≤ k := by omega
        have : (2 : ℝ) * ((k - a.val : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      calc Φ (η0, ξ) ≤ ((Finset.univ.filter (fun x : Fin N => a.val ≤ x.val ∧ x.val < k)).card : ℝ) :=
            hle1.trans_eq hcard
        _ ≤ ((k - a.val : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ ≤ (k : ℝ) / 2 := hle2
    have hψ0_eq : ψ 0 = ∑ ξ : OpenConfig a b, μ ξ * Φ (η0, ξ) := by
      simp [ψ, Matrix.one_apply]
    rw [hψ0_eq]
    calc ∑ ξ : OpenConfig a b, μ ξ * Φ (η0, ξ)
        ≤ ∑ ξ : OpenConfig a b, μ ξ * ((k : ℝ) / 2) :=
          Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hPhi0 ξ) (hμ_nonneg ξ)
      _ = (k : ℝ) / 2 := by rw [← Finset.sum_mul, hμ_sum, one_mul]
  -- Lower bound ψ(t) >= E_{η0}[R(η_t)] >= (5/8) * k
  let R : Configuration N k → ℝ := fun η => ∑ x : Fin N, if b.val < x.val ∧ x ∈ η.val then 1 else 0
  have hR_le_Phi : ∀ p : Configuration N k × OpenConfig a b, R p.1 ≤ Φ p := by
    intro ⟨η, ξ⟩
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [φSite, coupledPhiSite]
    by_cases h1 : b.val < x.val <;> by_cases h2 : x ∈ η.val <;> simp [h1, h2]
    split_ifs <;> norm_num
  have hmargX : ∀ (ξ : OpenConfig a b) (η' : Configuration N k),
      ∑ ξ' : OpenConfig a b, NormedSpace.exp (t • QZ) (η0, ξ) (η', ξ') =
        NormedSpace.exp (t • generator ω) η0 η' := by
    intro ξ η'
    have hint := exp_intertwine QZ (projLeft (Configuration N k) (OpenConfig a b)) (generator ω) hQZ_left t
    have he := congr_fun (congr_fun hint (η0, ξ)) η'
    simpa [Matrix.mul_apply, projLeft, Fintype.sum_prod_type_right, Finset.sum_ite_eq'] using he
  have hψt_ge : ∑ η' : Configuration N k, NormedSpace.exp (t • generator ω) η0 η' * R η' ≤ ψ t := by
    calc ∑ η' : Configuration N k, NormedSpace.exp (t • generator ω) η0 η' * R η'
        = ∑ ξ : OpenConfig a b, μ ξ *
            ∑ η' : Configuration N k, NormedSpace.exp (t • generator ω) η0 η' * R η' := by
          rw [← Finset.sum_mul, hμ_sum, one_mul]
      _ = ∑ ξ : OpenConfig a b, μ ξ *
            ∑ p' : Configuration N k × OpenConfig a b, NormedSpace.exp (t • QZ) (η0, ξ) p' * R p'.1 := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          congr 1
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun η' _ => ?_
          dsimp only
          rw [← Finset.sum_mul, hmargX ξ η']
      _ ≤ ψ t := by
          refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p' _ => mul_le_mul_of_nonneg_left (hR_le_Phi p')
              (exp_nonneg_of_isGen hQZ_gen t ht (η0, ξ) p')) (hμ_nonneg ξ)
  have hR_bounds : ∀ η : Configuration N k, 0 ≤ R η ∧ R η ≤ (k : ℝ) := by
    intro η
    refine ⟨Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num, ?_⟩
    calc R η ≤ ∑ x : Fin N, if x ∈ η.val then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun x _ => by by_cases h1 : x ∈ η.val <;> by_cases h2 : b.val < x.val <;> simp [h1, h2]
      _ = (k : ℝ) := by simp [Finset.sum_ite_mem, η.2]
  have hR_eq_k : ∀ η : Configuration N k, (∀ x ∈ η.val, b.val < x.val) → R η = (k : ℝ) := by
    intro η hall
    have : ∀ x : Fin N, (if b.val < x.val ∧ x ∈ η.val then (1 : ℝ) else 0) =
        if x ∈ η.val then 1 else 0 := by
      intro x
      by_cases hx : x ∈ η.val
      · simp [hx, hall x hx]
      · simp [hx]
    simp only [R, this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, η.2, nsmul_eq_mul,
      mul_one]
  let B : Finset (Configuration N k) :=
    Finset.univ.filter (fun η : Configuration N k => ∃ x ∈ η.val, x.val ≤ b.val)
  have hER_pi : (7 / 8 : ℝ) * (k : ℝ) ≤ ∑ η : Configuration N k, equilibrium ω η * R η := by
    have hBc : (7 / 8 : ℝ) ≤ ∑ η ∈ Bᶜ, equilibrium ω η := by
      have htot : ∑ η ∈ B, equilibrium ω η + ∑ η ∈ Bᶜ, equilibrium ω η = 1 := by
        rw [Finset.sum_add_sum_compl, equilibrium_sum_one hω hkN]
      linarith
    calc (7 / 8 : ℝ) * (k : ℝ)
        ≤ (∑ η ∈ Bᶜ, equilibrium ω η) * (k : ℝ) := mul_le_mul_of_nonneg_right hBc (Nat.cast_nonneg k)
      _ = ∑ η ∈ Bᶜ, equilibrium ω η * R η := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun η hη => ?_
          have hall : ∀ x ∈ η.val, b.val < x.val := by
            intro x hx
            by_contra hle
            push_neg at hle
            exact (Finset.mem_compl.mp hη) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, hle⟩⟩)
          rw [hR_eq_k η hall]
      _ ≤ ∑ η : Configuration N k, equilibrium ω η * R η :=
          Finset.sum_le_univ_sum_of_nonneg fun η => mul_nonneg (equilibrium_pos hω η).le (hR_bounds η).1
  have htv := tv_expectation_bound (exp_row_sum (isGen_generator hω) t η0) (equilibrium_sum_one hω hkN)
    R 0 (k : ℝ) hR_bounds
  have hER_t : (5 / 8 : ℝ) * (k : ℝ) ≤
      ∑ η' : Configuration N k, NormedSpace.exp (t • generator ω) η0 η' * R η' := by
    have hm := hmix η0
    have hdiff : |(∑ η', NormedSpace.exp (t • generator ω) η0 η' * R η') -
        (∑ η', equilibrium ω η' * R η')| ≤ (k : ℝ) * (1 / 4 : ℝ) := by
      calc _ ≤ ((k : ℝ) - 0) * ((∑ η', |NormedSpace.exp (t • generator ω) η0 η' - equilibrium ω η'|) / 2) := htv
        _ ≤ (k : ℝ) * (1 / 4 : ℝ) := by
            rw [sub_zero]; exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg k)
    linarith [(abs_le.mp hdiff).1]
  have hmain : (k : ℝ) / 8 ≤ t * (3 * Real.sqrt (Wb / Wa)) := by linarith
  have hsq_pos : 0 < Real.sqrt (Wb / Wa) := Real.sqrt_pos.mpr (div_pos hWb hWa)
  have hinv_sq : (Real.sqrt (Wb / Wa))⁻¹ = Real.sqrt (Wa / Wb) := by
    rw [Real.sqrt_div hWb.le, Real.sqrt_div hWa.le, inv_div]
  calc ((k : ℝ) / 24) * Real.sqrt (Wa / Wb)
      = ((k : ℝ) / 8) * (3 * Real.sqrt (Wb / Wa))⁻¹ := by
        rw [mul_inv, hinv_sq]; ring
    _ ≤ (t * (3 * Real.sqrt (Wb / Wa))) * (3 * Real.sqrt (Wb / Wa))⁻¹ :=
        mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr (by positivity))
    _ = t := mul_inv_cancel_right₀ (by positivity) t

-- Module 3: Equilibrium Localization from Downhill Drift

lemma equilibrium_left_le {N k : ℕ} {ω : Fin N → ℝ} (hω : ∀ i, 0 < ω i ∧ ω i < 1)
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ N) (b : Fin N) (hb : b.val < N / 2)
    (hdrift : ∀ x y : Fin N, x.val ≤ b.val → N / 2 ≤ y.val →
      siteWeight ω x / siteWeight ω y ≤ (16 * (N : ℝ) ^ 2)⁻¹) :
    ∑ η ∈ Finset.univ.filter (fun η : Configuration N k => ∃ x ∈ η.val, x.val ≤ b.val),
      equilibrium ω η ≤ 1 / 8 := by
  have hkN : k ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let cnt : Configuration N k → ℕ := fun η => (η.val.filter (fun x : Fin N => x.val ≤ b.val)).card
  let E : ℕ → Finset (Configuration N k) := fun r => Finset.univ.filter (fun η => cnt η = r)
  let Z : ℝ := ∑ η : Configuration N k, equilibriumWeight ω η
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun η _ => equilibriumWeight_pos hω η) ⟨leftConfig hkN, Finset.mem_univ _⟩
  have hstep : ∀ r : ℕ, 1 ≤ r →
      ∑ η ∈ E r, equilibriumWeight ω η ≤ (1 / 16 : ℝ) * ∑ ξ ∈ E (r - 1), equilibriumWeight ω ξ := by
    intro r hr
    -- For each η ∈ E r, pick smallest x ∈ η with x ≤ b and smallest y ∉ η with y ≥ N/2
    have hx_ex : ∀ η ∈ E r, (η.val.filter (fun x : Fin N => x.val ≤ b.val)).Nonempty := by
      intro η hη
      have hc : (η.val.filter (fun x : Fin N => x.val ≤ b.val)).card = r := (Finset.mem_filter.mp hη).2
      exact Finset.card_pos.mp (by omega)
    have hy_ex : ∀ η ∈ E r, (Finset.univ.filter (fun y : Fin N => N / 2 ≤ y.val ∧ y ∉ η.val)).Nonempty := by
      intro η hη
      have hc : (η.val.filter (fun x : Fin N => x.val ≤ b.val)).card = r := (Finset.mem_filter.mp hη).2
      -- Cardinality of {y : Fin N | N/2 ≤ y} is N - N/2 >= k
      let Rset : Finset (Fin N) := Finset.univ.filter (fun y : Fin N => N / 2 ≤ y.val)
      have hRcard : N - N / 2 ≤ Rset.card := by
        let f : Fin (N - N / 2) ↪ Fin N := ⟨fun i => ⟨N / 2 + i.val, by omega⟩,
          fun i j h => Fin.ext (by have := congr_arg Fin.val h; simp at this; omega)⟩
        have hsub : Finset.univ.map f ⊆ Rset := by
          intro y hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change N / 2 ≤ N / 2 + i.val; omega⟩
        calc N - N / 2 = (Finset.univ.map f).card := by
              rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
          _ ≤ Rset.card := Finset.card_le_card hsub
      have hdisj : Disjoint (η.val.filter (fun x : Fin N => x.val ≤ b.val)) (η.val ∩ Rset) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
        omega
      have hcap : (η.val ∩ Rset).card ≤ k - r := by
        have hsub : (η.val.filter (fun x : Fin N => x.val ≤ b.val)) ∪ (η.val ∩ Rset) ⊆ η.val :=
          Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hc, η.2] at hle
        omega
      have hdiff : 1 ≤ (Rset \ η.val).card := by
        have hs := Finset.card_sdiff_add_card_inter Rset η.val
        rw [Finset.inter_comm] at hs
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hdiff
      rw [Finset.mem_sdiff] at hy
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy.1).2, hy.2⟩⟩
    classical
    let pickX : Configuration N k → Fin N := fun η =>
      if h : (η.val.filter (fun x : Fin N => x.val ≤ b.val)).Nonempty then
        (η.val.filter (fun x : Fin N => x.val ≤ b.val)).min' h
      else ⟨0, by omega⟩
    let pickY : Configuration N k → Fin N := fun η =>
      if h : (Finset.univ.filter (fun y : Fin N => N / 2 ≤ y.val ∧ y ∉ η.val)).Nonempty then
        (Finset.univ.filter (fun y : Fin N => N / 2 ≤ y.val ∧ y ∉ η.val)).min' h
      else ⟨0, by omega⟩
    let ψ : Configuration N k → Configuration N k := fun η => moveConfig η (pickX η) (pickY η)
    have hψ_mem : ∀ η ∈ E r, ψ η ∈ E (r - 1) := by
      intro η hη
      have hxne := hx_ex η hη
      have hyne := hy_ex η hη
      have hxmem : pickX η ∈ η.val.filter (fun x : Fin N => x.val ≤ b.val) := by
        simp only [pickX, dif_pos hxne]; exact Finset.min'_mem _ hxne
      have hymem : pickY η ∈ Finset.univ.filter (fun y : Fin N => N / 2 ≤ y.val ∧ y ∉ η.val) := by
        simp only [pickY, dif_pos hyne]; exact Finset.min'_mem _ hyne
      have hx1 : pickX η ∈ η.val := (Finset.mem_filter.mp hxmem).1
      have hx2 : (pickX η).val ≤ b.val := (Finset.mem_filter.mp hxmem).2
      have hy1 : N / 2 ≤ (pickY η).val := (Finset.mem_filter.mp hymem).2.1
      have hy2 : pickY η ∉ η.val := (Finset.mem_filter.mp hymem).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hfilt : (ψ η).val.filter (fun z : Fin N => z.val ≤ b.val) =
          (η.val.filter (fun z : Fin N => z.val ≤ b.val)).erase (pickX η) := by
        ext z
        simp only [ψ, moveConfig_val η hx1 hy2, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨(rfl | ⟨hne, hz⟩), hzb⟩
          · omega
          · exact ⟨hne, hz, hzb⟩
        · rintro ⟨hne, hz, hzb⟩
          exact ⟨Or.inr ⟨hne, hz⟩, hzb⟩
      simp only [cnt, hfilt, Finset.card_erase_of_mem hxmem]
      have hc : cnt η = r := (Finset.mem_filter.mp hη).2
      exact congr_arg (· - 1) hc
    have hψ_wt : ∀ η ∈ E r, equilibriumWeight ω η ≤
        (16 * (N : ℝ) ^ 2)⁻¹ * equilibriumWeight ω (ψ η) := by
      intro η hη
      have hxne := hx_ex η hη
      have hyne := hy_ex η hη
      have hxmem : pickX η ∈ η.val.filter (fun x : Fin N => x.val ≤ b.val) := by
        simp only [pickX, dif_pos hxne]; exact Finset.min'_mem _ hxne
      have hymem : pickY η ∈ Finset.univ.filter (fun y : Fin N => N / 2 ≤ y.val ∧ y ∉ η.val) := by
        simp only [pickY, dif_pos hyne]; exact Finset.min'_mem _ hyne
      have hx1 : pickX η ∈ η.val := (Finset.mem_filter.mp hxmem).1
      have hx2 : (pickX η).val ≤ b.val := (Finset.mem_filter.mp hxmem).2
      have hy1 : N / 2 ≤ (pickY η).val := (Finset.mem_filter.mp hymem).2.1
      have hy2 : pickY η ∉ η.val := (Finset.mem_filter.mp hymem).2.2
      have hw := equilibriumWeight_moveConfig ω η hx1 hy2
      have hd := hdrift (pickX η) (pickY η) hx2 hy1
      have hswy : 0 < siteWeight ω (pickY η) := siteWeight_pos hω (pickY η)
      have heq : equilibriumWeight ω η =
          (siteWeight ω (pickX η) / siteWeight ω (pickY η)) * equilibriumWeight ω (ψ η) := by
        change equilibriumWeight ω η = _ * equilibriumWeight ω (moveConfig η (pickX η) (pickY η))
        field_simp [hswy.ne']
        linarith
      rw [heq]
      exact mul_le_mul_of_nonneg_right hd (equilibriumWeight_pos hω (ψ η)).le
    have hfiber : ∀ ξ ∈ E (r - 1), (E r |>.filter (fun η => ψ η = ξ)).card ≤ N ^ 2 := by
      intro ξ _
      let g : Configuration N k → Fin N × Fin N := fun η => (pickX η, pickY η)
      have hginj : Set.InjOn g ((E r |>.filter (fun η => ψ η = ξ)) : Set (Configuration N k)) := by
        intro η₁ hη₁ η₂ hη₂ heq
        have h1 := Finset.mem_filter.mp hη₁
        have h2 := Finset.mem_filter.mp hη₂
        have hx1 : pickX η₁ ∈ η₁.val := by
          have := hx_ex η₁ h1.1; simp only [pickX, dif_pos this]; exact (Finset.mem_filter.mp (Finset.min'_mem _ this)).1
        have hy1 : pickY η₁ ∉ η₁.val := by
          have := hy_ex η₁ h1.1; simp only [pickY, dif_pos this]; exact (Finset.mem_filter.mp (Finset.min'_mem _ this)).2.2
        have hx2 : pickX η₂ ∈ η₂.val := by
          have := hx_ex η₂ h2.1; simp only [pickX, dif_pos this]; exact (Finset.mem_filter.mp (Finset.min'_mem _ this)).1
        have hy2 : pickY η₂ ∉ η₂.val := by
          have := hy_ex η₂ h2.1; simp only [pickY, dif_pos this]; exact (Finset.mem_filter.mp (Finset.min'_mem _ this)).2.2
        have hpx : pickX η₁ = pickX η₂ := congr_arg Prod.fst heq
        have hpy : pickY η₁ = pickY η₂ := congr_arg Prod.snd heq
        have hinv1 := moveConfig_inv η₁ hx1 hy1
        have hinv2 := moveConfig_inv η₂ hx2 hy2
        change moveConfig (ψ η₁) (pickY η₁) (pickX η₁) = η₁ at hinv1
        change moveConfig (ψ η₂) (pickY η₂) (pickX η₂) = η₂ at hinv2
        rw [← hinv1, ← hinv2, h1.2, h2.2, hpx, hpy]
      calc ((E r).filter (fun η => ψ η = ξ)).card
          = (((E r).filter (fun η => ψ η = ξ)).image g).card := (Finset.card_image_of_injOn hginj).symm
        _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = N ^ 2 := by simp [sq]
    calc ∑ η ∈ E r, equilibriumWeight ω η
        ≤ ∑ η ∈ E r, (16 * (N : ℝ) ^ 2)⁻¹ * equilibriumWeight ω (ψ η) := Finset.sum_le_sum hψ_wt
      _ = ∑ ξ ∈ E (r - 1), ∑ η ∈ (E r).filter (fun η => ψ η = ξ),
            (16 * (N : ℝ) ^ 2)⁻¹ * equilibriumWeight ω (ψ η) := by
          rw [Finset.sum_fiberwise_of_maps_to hψ_mem]
      _ = ∑ ξ ∈ E (r - 1), (((E r).filter (fun η => ψ η = ξ)).card : ℝ) *
            ((16 * (N : ℝ) ^ 2)⁻¹ * equilibriumWeight ω ξ) := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          calc ∑ η ∈ (E r).filter (fun η => ψ η = ξ), (16 * (N : ℝ) ^ 2)⁻¹ * equilibriumWeight ω (ψ η)
              = ∑ _η ∈ (E r).filter (fun η => ψ η = ξ), (16 * (N : ℝ) ^ 2)⁻¹ * equilibriumWeight ω ξ :=
                Finset.sum_congr rfl fun η hη => by rw [(Finset.mem_filter.mp hη).2]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ E (r - 1), ((N : ℝ) ^ 2) * ((16 * (N : ℝ) ^ 2)⁻¹ * equilibriumWeight ω ξ) := by
          refine Finset.sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (by positivity) (equilibriumWeight_pos hω ξ).le)
          exact_mod_cast hfiber ξ hξ
      _ = (1 / 16 : ℝ) * ∑ ξ ∈ E (r - 1), equilibriumWeight ω ξ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          field_simp [hNpos.ne']
  have hpow : ∀ r : ℕ, ∑ η ∈ E r, equilibriumWeight ω η ≤ (1 / 16 : ℝ) ^ r * ∑ ξ ∈ E 0, equilibriumWeight ω ξ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc ∑ η ∈ E (r + 1), equilibriumWeight ω η
          ≤ (1 / 16 : ℝ) * ∑ ξ ∈ E r, equilibriumWeight ω ξ := hstep (r + 1) (Nat.succ_pos r)
        _ ≤ (1 / 16 : ℝ) * ((1 / 16 : ℝ) ^ r * ∑ ξ ∈ E 0, equilibriumWeight ω ξ) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 16 : ℝ) ^ (r + 1) * ∑ ξ ∈ E 0, equilibriumWeight ω ξ := by rw [pow_succ', mul_assoc]
  let B : Finset (Configuration N k) :=
    Finset.univ.filter (fun η : Configuration N k => ∃ x ∈ η.val, x.val ≤ b.val)
  have hB_part : ∑ η ∈ B, equilibriumWeight ω η =
      ∑ r ∈ Finset.Icc 1 k, ∑ η ∈ E r, equilibriumWeight ω η := by
    have hmap : ∀ η ∈ B, cnt η ∈ Finset.Icc 1 k := by
      intro η hη
      obtain ⟨x, hx, hxb⟩ := (Finset.mem_filter.mp hη).2
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxb⟩⟩
      · calc cnt η ≤ η.val.card := Finset.card_filter_le _ _
          _ = k := η.2
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun r hr => ?_
    congr 1; ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, E]
    constructor
    · exact fun h => h.2
    · intro hc
      refine ⟨?_, hc⟩
      have hpos : 0 < (η.val.filter (fun x : Fin N => x.val ≤ b.val)).card := by
        have := (Finset.mem_Icc.mp hr).1
        have hcr : (η.val.filter (fun x : Fin N => x.val ≤ b.val)).card = r := hc
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hgeo : ∑ r ∈ Finset.Icc 1 k, (1 / 16 : ℝ) ^ r ≤ 1 / 15 := by
    have hshift : ∑ r ∈ Finset.Icc 1 k, (1 / 16 : ℝ) ^ r =
        (1 / 16 : ℝ) * ∑ j ∈ Finset.range k, (1 / 16 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r - 1)
        (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
        (fun r₁ hr₁ r₂ hr₂ h => by have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
        (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun r hr => by have := (Finset.mem_Icc.mp hr).1; rw [← pow_succ', Nat.sub_add_cancel this])
    rw [hshift, geom_sum_eq (by norm_num : (1 / 16 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ k := by positivity
    have hrew : (1 / 16 : ℝ) * (((1 / 16 : ℝ) ^ k - 1) / ((1 / 16 : ℝ) - 1)) =
        (1 / 15 : ℝ) * (1 - (1 / 16 : ℝ) ^ k) := by ring
    rw [hrew]
    linarith
  have hE0_le : ∑ ξ ∈ E 0, equilibriumWeight ω ξ ≤ Z :=
    Finset.sum_le_univ_sum_of_nonneg fun ξ => (equilibriumWeight_pos hω ξ).le
  have hB_wt : ∑ η ∈ B, equilibriumWeight ω η ≤ (1 / 8 : ℝ) * Z := by
    calc ∑ η ∈ B, equilibriumWeight ω η
        = ∑ r ∈ Finset.Icc 1 k, ∑ η ∈ E r, equilibriumWeight ω η := hB_part
      _ ≤ ∑ r ∈ Finset.Icc 1 k, (1 / 16 : ℝ) ^ r * ∑ ξ ∈ E 0, equilibriumWeight ω ξ :=
          Finset.sum_le_sum fun r _ => hpow r
      _ = (∑ r ∈ Finset.Icc 1 k, (1 / 16 : ℝ) ^ r) * ∑ ξ ∈ E 0, equilibriumWeight ω ξ := by
          rw [← Finset.sum_mul]
      _ ≤ (1 / 15 : ℝ) * Z :=
          mul_le_mul hgeo hE0_le (Finset.sum_nonneg fun ξ _ => (equilibriumWeight_pos hω ξ).le) (by norm_num)
      _ ≤ (1 / 8 : ℝ) * Z := by linarith
  have heq : ∑ η ∈ B, equilibrium ω η = (∑ η ∈ B, equilibriumWeight ω η) / Z := by
    unfold equilibrium; rw [← Finset.sum_div]
  rw [heq, div_le_iff₀ hZpos]
  exact hB_wt

end Exclusion

section Probability

lemma measurable_rateRatio : Measurable rateRatio :=
  (measurable_const.sub measurable_id).div measurable_id

lemma alpha_lt_half {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α))
    (hd : (∫ p, Real.log (rateRatio p) ∂μ) < 0) : α < 1 / 2 := by
  by_contra hge
  push_neg at hge
  rcases lt_or_eq_of_le hge with hgt | heq
  · have hempty : Set.Icc α (1 - α) = ∅ := Set.Icc_eq_empty (by linarith)
    have h0 : ∀ᵐ p ∂μ, False := by
      filter_upwards [hs] with p hp
      rw [hempty] at hp
      exact hp
    have : (1 : ℝ≥0∞) = 0 := by
      calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
        _ = 0 := by simpa using ae_iff.mp h0
    exact one_ne_zero this
  · have hhalf : ∀ᵐ p ∂μ, Real.log (rateRatio p) = 0 := by
      filter_upwards [hs] with p hp
      have hp1 : p = 1 / 2 := by linarith [hp.1, hp.2]
      rw [hp1]; norm_num [rateRatio]
    have hint0 : ∫ p, Real.log (rateRatio p) ∂μ = 0 := by
      rw [integral_congr_ae hhalf, integral_zero]
    linarith

lemma rateRatio_mem_bounds {α p : ℝ} (hα : 0 < α) (hp : p ∈ Set.Icc α (1 - α)) :
    0 < p ∧ p < 1 ∧ 0 < 1 - p ∧ 0 < rateRatio p ∧
    α / (1 - α) ≤ rateRatio p ∧ rateRatio p ≤ (1 - α) / α := by
  have hp1 : α ≤ p := hp.1
  have hp2 : p ≤ 1 - α := hp.2
  have h1a : 0 < 1 - α := by linarith
  have hppos : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hrr : 0 < rateRatio p := div_pos h1p hppos
  have hlo : α / (1 - α) ≤ rateRatio p := by
    unfold rateRatio
    rw [div_le_div_iff₀ h1a hppos]
    nlinarith
  have hhi : rateRatio p ≤ (1 - α) / α := by
    unfold rateRatio
    rw [div_le_div_iff₀ hppos hα]
    nlinarith
  exact ⟨hppos, by linarith, h1p, hrr, hlo, hhi⟩

lemma integrable_rpow_rateRatio {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) (r : ℝ) :
    Integrable (fun p => Real.rpow (rateRatio p) r) μ := by
  have hmeas : AEStronglyMeasurable (fun p => Real.rpow (rateRatio p) r) μ :=
    (measurable_rateRatio.pow_const r).aestronglyMeasurable
  let C : ℝ := max (Real.rpow ((1 - α) / α) r) (Real.rpow (α / (1 - α)) r)
  refine Integrable.of_bound hmeas C ?_
  filter_upwards [hs] with p hp
  obtain ⟨_, _, _, hrr, hlo, hhi⟩ := rateRatio_mem_bounds hα hp
  rw [Real.norm_eq_abs, show |Real.rpow (rateRatio p) r| = (rateRatio p) ^ r from
    abs_of_nonneg (Real.rpow_nonneg hrr.le r)]
  rcases le_or_gt 0 r with hr | hr
  · exact (Real.rpow_le_rpow hrr.le hhi hr).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (div_pos hα (by linarith [hp.1, hp.2])) hlo hr.le).trans
      (le_max_right _ _)

lemma integrable_log_rateRatio {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α)
    (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) :
    Integrable (fun p => Real.log (rateRatio p)) μ := by
  have hmeas : AEStronglyMeasurable (fun p => Real.log (rateRatio p)) μ :=
    (Real.measurable_log.comp measurable_rateRatio).aestronglyMeasurable
  let C : ℝ := max |Real.log ((1 - α) / α)| |Real.log (α / (1 - α))|
  refine Integrable.of_bound hmeas C ?_
  filter_upwards [hs] with p hp
  obtain ⟨_, _, _, hrr, hlo, hhi⟩ := rateRatio_mem_bounds hα hp
  have h1a : 0 < 1 - α := by linarith [hp.1, hp.2]
  rw [Real.norm_eq_abs, abs_le]
  have hlog_lo : Real.log (α / (1 - α)) ≤ Real.log (rateRatio p) :=
    Real.log_le_log (div_pos hα h1a) hlo
  have hlog_hi : Real.log (rateRatio p) ≤ Real.log ((1 - α) / α) :=
    Real.log_le_log hrr hhi
  constructor
  · linarith [neg_abs_le (Real.log (α / (1 - α))), le_max_right |Real.log ((1 - α) / α)| |Real.log (α / (1 - α))|]
  · linarith [le_abs_self (Real.log ((1 - α) / α)), le_max_left |Real.log ((1 - α) / α)| |Real.log (α / (1 - α))|]

lemma integral_rpow_half_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ] {α q : ℝ}
    (hα : 0 < α) (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α))
    (hd : (∫ p, Real.log (rateRatio p) ∂μ) < 0)
    (hq : 0 < q) (hm : (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1) :
    0 < (∫ p, Real.rpow (rateRatio p) (q / 2) ∂μ) ∧
    (∫ p, Real.rpow (rateRatio p) (q / 2) ∂μ) < 1 := by
  have hαhalf : α < 1 / 2 := alpha_lt_half hα hs hd
  have h1a : 0 < 1 - α := by linarith
  have hi_q := integrable_rpow_rateRatio hα hs q
  have hi_h := integrable_rpow_rateRatio hα hs (q / 2)
  have hpos : 0 < ∫ p, Real.rpow (rateRatio p) (q / 2) ∂μ := by
    have hlb : 0 < Real.rpow (α / (1 - α)) (q / 2) := Real.rpow_pos_of_pos (div_pos hα h1a) _
    have hle : ∫ _p, Real.rpow (α / (1 - α)) (q / 2) ∂μ ≤ ∫ p, Real.rpow (rateRatio p) (q / 2) ∂μ := by
      refine integral_mono_ae (integrable_const _) hi_h ?_
      filter_upwards [hs] with p hp
      obtain ⟨_, _, _, hrr, hlo, _⟩ := rateRatio_mem_bounds hα hp
      exact Real.rpow_le_rpow (div_pos hα h1a).le hlo (by linarith)
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
    exact lt_of_lt_of_le hlb hle
  have hsq_eq : (fun p => (Real.rpow (rateRatio p) (q / 2) - 1) ^ 2) =ᵐ[μ]
      (fun p => Real.rpow (rateRatio p) q - 2 * Real.rpow (rateRatio p) (q / 2) + 1) := by
    filter_upwards [hs] with p hp
    obtain ⟨_, _, _, hrr, _, _⟩ := rateRatio_mem_bounds hα hp
    have hsq : Real.rpow (rateRatio p) (q / 2) ^ 2 = Real.rpow (rateRatio p) q := by
      change ((rateRatio p) ^ (q / 2)) ^ (2 : ℕ) = (rateRatio p) ^ q
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrr.le]
      congr 1; push_cast; ring
    linarith [show (Real.rpow (rateRatio p) (q / 2) - 1) ^ 2 =
      Real.rpow (rateRatio p) (q / 2) ^ 2 - 2 * Real.rpow (rateRatio p) (q / 2) + 1 by ring]
  have hi_sq : Integrable (fun p => (Real.rpow (rateRatio p) (q / 2) - 1) ^ 2) μ := by
    refine Integrable.congr ?_ hsq_eq.symm
    exact (hi_q.sub (hi_h.const_mul 2)).add (integrable_const 1)
  have hint_sq : ∫ p, (Real.rpow (rateRatio p) (q / 2) - 1) ^ 2 ∂μ =
      2 - 2 * ∫ p, Real.rpow (rateRatio p) (q / 2) ∂μ := by
    have hsub_int : Integrable (fun p => Real.rpow (rateRatio p) q - 2 * Real.rpow (rateRatio p) (q / 2)) μ :=
      hi_q.sub (hi_h.const_mul 2)
    rw [integral_congr_ae hsq_eq,
      integral_add hsub_int (integrable_const 1),
      integral_sub hi_q (hi_h.const_mul 2), integral_const_mul, hm]
    simp [integral_const, measureReal_def]
    ring
  have hnn : 0 ≤ ∫ p, (Real.rpow (rateRatio p) (q / 2) - 1) ^ 2 ∂μ :=
    integral_nonneg fun p => sq_nonneg _
  have hle1 : ∫ p, Real.rpow (rateRatio p) (q / 2) ∂μ ≤ 1 := by linarith
  refine ⟨hpos, lt_of_le_of_ne hle1 ?_⟩
  intro heq1
  have hzero : ∫ p, (Real.rpow (rateRatio p) (q / 2) - 1) ^ 2 ∂μ = 0 := by linarith
  have hae0 : (fun p => (Real.rpow (rateRatio p) (q / 2) - 1) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) hi_sq).mp hzero
  have hlog0 : (fun p => Real.log (rateRatio p)) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hs, hae0] with p hp h0
    obtain ⟨_, _, _, hrr, _, _⟩ := rateRatio_mem_bounds hα hp
    have h1 : (rateRatio p) ^ (q / 2) = 1 := by
      have : ((rateRatio p) ^ (q / 2) - 1) ^ 2 = 0 := h0
      linarith [sq_eq_zero_iff.mp this]
    have h2 : Real.log ((rateRatio p) ^ (q / 2)) = 0 := by rw [h1, Real.log_one]
    rw [Real.log_rpow hrr] at h2
    have hq2 : q / 2 ≠ 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hq2
  have hint0 : ∫ p, Real.log (rateRatio p) ∂μ = 0 := by
    rw [integral_congr_ae hlog0, integral_zero]
  linarith

lemma pi_ae_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}
    (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) (N : ℕ) :
    (Measure.pi (fun _ : Fin N => μ)) {ω : Fin N → ℝ | ¬ ∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)} = 0 := by
  have hsub : {ω : Fin N → ℝ | ¬ ∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)} ⊆
      ⋃ i : Fin N, {ω : Fin N → ℝ | ω i ∉ Set.Icc α (1 - α)} := by
    intro ω hω
    push_neg at hω
    exact Set.mem_iUnion.mpr hω
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  have h1 : {ω : Fin N → ℝ | ω i ∉ Set.Icc α (1 - α)} =
      Set.univ.pi (Function.update (fun _ : Fin N => (Set.univ : Set ℝ)) i (Set.Icc α (1 - α))ᶜ) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simpa using h
      · simp [hj]
    · intro h
      simpa using h i
  rw [h1, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self]
  exact ae_iff.mp hs

noncomputable def safeRatio (α p : ℝ) : ℝ :=
  if p ∈ Set.Icc α (1 - α) then rateRatio p else 1

lemma measurable_safeRatio (α : ℝ) : Measurable (safeRatio α) :=
  measurable_rateRatio.ite measurableSet_Icc measurable_const

lemma safeRatio_pos {α : ℝ} (hα : 0 < α) (p : ℝ) : 0 < safeRatio α p := by
  unfold safeRatio
  split_ifs with hp
  · exact (rateRatio_mem_bounds hα hp).2.2.2.1
  · exact one_pos

lemma safeRatio_ae_eq {μ : Measure ℝ} {α : ℝ} (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) :
    safeRatio α =ᵐ[μ] rateRatio := by
  filter_upwards [hs] with p hp
  simp [safeRatio, hp]

lemma tendsto_rpow_mul_pow_div_eight {r c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ r * c ^ (N / 8)) atTop (𝓝 0) := by
  let a : ℝ := -(Real.log c) / 8
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hc0 hc1)) (by norm_num)
  have h1 : Tendsto (fun x : ℝ => x ^ r * Real.exp (-a * x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r a ha
  have h2 : Tendsto (fun N : ℕ => c⁻¹ * ((N : ℝ) ^ r * Real.exp (-a * (N : ℝ)))) atTop (𝓝 0) := by
    simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul c⁻¹
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h2
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hexp : c ^ (N / 8) ≤ c⁻¹ * Real.exp (-a * (N : ℝ)) := by
    have hdiv : (N : ℝ) / 8 - 1 ≤ ((N / 8 : ℕ) : ℝ) := by
      have h1' : N < 8 * (N / 8 + 1) := by omega
      have h2' : (N : ℝ) < 8 * (((N / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast h1'
      linarith
    have hpow : c ^ (N / 8) = Real.exp (((N / 8 : ℕ) : ℝ) * Real.log c) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hc0, mul_comm]
    have hinv : c⁻¹ * Real.exp (-a * (N : ℝ)) = Real.exp (((N : ℝ) / 8 - 1) * Real.log c) := by
      rw [show c⁻¹ = Real.exp (-Real.log c) by rw [Real.exp_neg, Real.exp_log hc0], ← Real.exp_add]
      congr 1; simp only [a]; ring
    rw [hpow, hinv]
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonpos_right hdiv (Real.log_neg hc0 hc1).le
  calc (N : ℝ) ^ r * c ^ (N / 8)
      ≤ (N : ℝ) ^ r * (c⁻¹ * Real.exp (-a * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hNpos.le r)
    _ = c⁻¹ * ((N : ℝ) ^ r * Real.exp (-a * (N : ℝ))) := by ring

lemma prob_downhill_drift {μ : Measure ℝ} [IsProbabilityMeasure μ] {α q : ℝ}
    (hα : 0 < α) (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α))
    (hd : (∫ p, Real.log (rateRatio p) ∂μ) < 0)
    (hq : 0 < q) (hm : (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1) :
    Tendsto (fun N : ℕ => (Measure.pi (fun _ : Fin N => μ))
      {ω : Fin N → ℝ | ¬ ((∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)) ∧
        ∀ x y : Fin N, x.val ≤ 3 * N / 8 → N / 2 ≤ y.val →
          siteWeight ω x / siteWeight ω y ≤ (16 * (N : ℝ) ^ 2)⁻¹)}) atTop (𝓝 0) := by
  have hαhalf : α < 1 / 2 := alpha_lt_half hα hs hd
  have h1a : 0 < 1 - α := by linarith
  obtain ⟨hc_pos, hc_lt1⟩ := integral_rpow_half_bounds hα hs hd hq hm
  set c : ℝ := ∫ p, Real.rpow (rateRatio p) (q / 2) ∂μ
  have hsafe_int : ∫ p, Real.rpow (safeRatio α p) (q / 2) ∂μ = c := by
    refine integral_congr_ae ?_
    filter_upwards [safeRatio_ae_eq hs] with p hp
    rw [hp]
  have hsafe_integrable : Integrable (fun p => Real.rpow (safeRatio α p) (q / 2)) μ :=
    (integrable_rpow_rateRatio hα hs (q / 2)).congr (by
      filter_upwards [safeRatio_ae_eq hs] with p hp; rw [hp])
  let C0 : ℝ := ((1 - α) / α * 16) ^ (q / 2)
  have hC0 : 0 < C0 := Real.rpow_pos_of_pos (by positivity) _
  have hbound : ∀ N : ℕ, 16 ≤ N →
      (Measure.pi (fun _ : Fin N => μ))
        {ω : Fin N → ℝ | ¬ ((∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)) ∧
          ∀ x y : Fin N, x.val ≤ 3 * N / 8 → N / 2 ≤ y.val →
            siteWeight ω x / siteWeight ω y ≤ (16 * (N : ℝ) ^ 2)⁻¹)} ≤
      ENNReal.ofReal (C0 * ((N : ℝ) ^ (2 + q) * c ^ (N / 8))) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let νN := Measure.pi (fun _ : Fin N => μ)
    let S0 : Set (Fin N → ℝ) := {ω | ¬ ∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)}
    let Spair : Fin N → Fin N → Set (Fin N → ℝ) := fun x y =>
      {ω | (∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)) ∧
        x.val ≤ 3 * N / 8 ∧ N / 2 ≤ y.val ∧
        (16 * (N : ℝ) ^ 2)⁻¹ < siteWeight ω x / siteWeight ω y}
    have hsub : {ω : Fin N → ℝ | ¬ ((∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)) ∧
          ∀ x y : Fin N, x.val ≤ 3 * N / 8 → N / 2 ≤ y.val →
            siteWeight ω x / siteWeight ω y ≤ (16 * (N : ℝ) ^ 2)⁻¹)} ⊆
        S0 ∪ ⋃ x : Fin N, ⋃ y : Fin N, Spair x y := by
      intro ω hω
      by_cases hI : ∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)
      · right
        simp only [Set.mem_setOf_eq, not_and, not_forall, not_le] at hω
        obtain ⟨x, y, hx, hy, hgt⟩ := hω hI
        exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨y, hI, hx, hy, hgt⟩⟩
      · exact Or.inl hI
    have hpair_le : ∀ x y : Fin N, νN (Spair x y) ≤ ENNReal.ofReal (C0 * (N : ℝ) ^ q * c ^ (N / 8)) := by
      intro x y
      by_cases hxy : x.val ≤ 3 * N / 8 ∧ N / 2 ≤ y.val
      · have hle_xy : x.val ≤ y.val := by omega
        have hgap : N / 8 ≤ y.val - x.val := by omega
        let g : Fin N → ℝ → ℝ := fun i p =>
          if x.val ≤ i.val ∧ i.val < y.val then Real.rpow (safeRatio α p) (q / 2) else 1
        have hg_int : ∀ i : Fin N, Integrable (g i) μ := by
          intro i
          by_cases hi : x.val ≤ i.val ∧ i.val < y.val
          · simp only [g, if_pos hi]; exact hsafe_integrable
          · simp only [g, if_neg hi]; exact integrable_const 1
        have hF_int : Integrable (fun ω : Fin N → ℝ => ∏ i : Fin N, g i (ω i)) νN :=
          Integrable.fintype_prod hg_int
        have hF_nn : 0 ≤ᵐ[νN] (fun ω : Fin N → ℝ => ∏ i : Fin N, g i (ω i)) :=
          Eventually.of_forall fun ω => Finset.prod_nonneg fun i _ => by
            simp only [g]; split_ifs
            · exact Real.rpow_nonneg (safeRatio_pos hα _).le _
            · norm_num
        have hF_eval : ∫ ω : Fin N → ℝ, (∏ i : Fin N, g i (ω i)) ∂νN = c ^ (y.val - x.val) := by
          rw [integral_fintype_prod_eq_prod]
          have hcard : (Finset.univ.filter (fun i : Fin N => x.val ≤ i.val ∧ i.val < y.val)).card =
              y.val - x.val := by
            let f : Fin (y.val - x.val) ↪ Fin N :=
              ⟨fun j => ⟨x.val + j.val, by have := j.isLt; have := y.isLt; omega⟩,
               fun j₁ j₂ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩
            have heq : Finset.univ.filter (fun i : Fin N => x.val ≤ i.val ∧ i.val < y.val) =
                Finset.univ.map f := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              constructor
              · intro hi
                refine ⟨⟨i.val - x.val, by omega⟩, Fin.ext ?_⟩
                change x.val + (i.val - x.val) = i.val
                omega
              · rintro ⟨j, rfl⟩
                have hj := j.isLt
                change x.val ≤ x.val + j.val ∧ x.val + j.val < y.val
                omega
            rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          have hprod : ∏ i : Fin N, (∫ p, g i p ∂μ) =
              ∏ i : Fin N, (if x.val ≤ i.val ∧ i.val < y.val then c else 1) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hi : x.val ≤ i.val ∧ i.val < y.val
            · simp only [g, if_pos hi]; exact hsafe_int
            · simp only [g, if_neg hi, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
        let B : ℝ := (α / (1 - α)) * (16 * (N : ℝ) ^ 2)⁻¹
        have hBpos : 0 < B := by positivity
        have hSpair_sub : Spair x y ⊆ {ω : Fin N → ℝ | Real.rpow B (q / 2) ≤ ∏ i : Fin N, g i (ω i)} := by
          intro ω hω
          obtain ⟨hI, _, _, hgt⟩ := hω
          have hω01 : ∀ i : Fin N, 0 < ω i ∧ ω i < 1 := fun i =>
            ⟨(rateRatio_mem_bounds hα (hI i)).1, (rateRatio_mem_bounds hα (hI i)).2.1⟩
          have hrat := siteWeight_ratio hω01 x y hle_xy
          have hcoef : (1 - ω y) / (1 - ω x) ≤ (1 - α) / α := by
            have h1x : α ≤ 1 - ω x := by linarith [(hI x).2]
            have h1y : 1 - ω y ≤ 1 - α := by linarith [(hI y).1]
            rw [div_le_div_iff₀ (by linarith) hα]
            nlinarith
          have hprod_eq : ∏ i ∈ Finset.Ico x.val y.val, (if h : i < N then rateRatio (ω ⟨i, h⟩) else 1) =
              ∏ i ∈ Finset.univ.filter (fun i : Fin N => x.val ≤ i.val ∧ i.val < y.val),
                safeRatio α (ω i) := by
            refine Finset.prod_bij (fun i hi => ⟨i, lt_trans (Finset.mem_Ico.mp hi).2 y.isLt⟩)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hi⟩)
              (fun i₁ _ i₂ _ h => congr_arg Fin.val h)
              (fun i hi => ⟨i.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
              (fun i hi => by
                have hiN : i < N := lt_trans (Finset.mem_Ico.mp hi).2 y.isLt
                rw [dif_pos hiN]
                simp [safeRatio, hI ⟨i, hiN⟩])
          have hprod_pos : 0 < ∏ i ∈ Finset.univ.filter (fun i : Fin N => x.val ≤ i.val ∧ i.val < y.val),
              safeRatio α (ω i) :=
            Finset.prod_pos fun i _ => safeRatio_pos hα _
          have hprod_ge : B ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin N => x.val ≤ i.val ∧ i.val < y.val),
              safeRatio α (ω i) := by
            have h1 : (16 * (N : ℝ) ^ 2)⁻¹ ≤ ((1 - α) / α) *
                ∏ i ∈ Finset.univ.filter (fun i : Fin N => x.val ≤ i.val ∧ i.val < y.val),
                  safeRatio α (ω i) := by
              calc (16 * (N : ℝ) ^ 2)⁻¹ ≤ siteWeight ω x / siteWeight ω y := hgt.le
                _ = ((1 - ω y) / (1 - ω x)) *
                      ∏ i ∈ Finset.univ.filter (fun i : Fin N => x.val ≤ i.val ∧ i.val < y.val),
                        safeRatio α (ω i) := by rw [hrat, hprod_eq]
                _ ≤ ((1 - α) / α) * _ := mul_le_mul_of_nonneg_right hcoef hprod_pos.le
            have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hα h1a).le
            have hcancel : α / (1 - α) * ((1 - α) / α) = 1 := by field_simp [hα.ne', h1a.ne']
            simpa [B, ← mul_assoc, hcancel] using h2
          have hFg : ∏ i : Fin N, g i (ω i) =
              (∏ i ∈ Finset.univ.filter (fun i : Fin N => x.val ≤ i.val ∧ i.val < y.val),
                safeRatio α (ω i)) ^ (q / 2) := by
            rw [← Real.finset_prod_rpow _ _ (fun i _ => (safeRatio_pos hα _).le)]
            simp only [g, Finset.prod_ite, Finset.prod_const_one, mul_one]
            rfl
          rw [Set.mem_setOf_eq, hFg]
          exact Real.rpow_le_rpow hBpos.le hprod_ge (by linarith)
        have hmarkov := mul_meas_ge_le_integral_of_nonneg hF_nn hF_int (Real.rpow B (q / 2))
        have hBpow_pos : 0 < Real.rpow B (q / 2) := Real.rpow_pos_of_pos hBpos _
        have htoReal : (νN (Spair x y)).toReal ≤ (Real.rpow B (q / 2))⁻¹ * c ^ (y.val - x.val) := by
          have hm1 : (νN (Spair x y)).toReal ≤ (νN {ω : Fin N → ℝ | Real.rpow B (q / 2) ≤ ∏ i, g i (ω i)}).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hSpair_sub)
          have hm2 : Real.rpow B (q / 2) * (νN (Spair x y)).toReal ≤ c ^ (y.val - x.val) := by
            calc Real.rpow B (q / 2) * (νN (Spair x y)).toReal
                ≤ Real.rpow B (q / 2) * (νN {ω | Real.rpow B (q / 2) ≤ ∏ i, g i (ω i)}).toReal :=
                  mul_le_mul_of_nonneg_left hm1 hBpow_pos.le
              _ ≤ ∫ ω, (∏ i, g i (ω i)) ∂νN := hmarkov
              _ = c ^ (y.val - x.val) := hF_eval
          calc (νN (Spair x y)).toReal
              = (Real.rpow B (q / 2))⁻¹ * (Real.rpow B (q / 2) * (νN (Spair x y)).toReal) := by
                rw [inv_mul_cancel_left₀ hBpow_pos.ne']
            _ ≤ (Real.rpow B (q / 2))⁻¹ * c ^ (y.val - x.val) :=
                mul_le_mul_of_nonneg_left hm2 (inv_nonneg.mpr hBpow_pos.le)
        have hBinv : (Real.rpow B (q / 2))⁻¹ = C0 * (N : ℝ) ^ q := by
          have h1 : B⁻¹ = ((1 - α) / α * 16) * (N : ℝ) ^ 2 := by
            simp only [B, mul_inv, inv_inv, inv_div]; ring
          change (B ^ (q / 2))⁻¹ = C0 * (N : ℝ) ^ q
          rw [← Real.inv_rpow hBpos.le, h1, Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          congr 1; norm_num; ring
        have hc_mono : c ^ (y.val - x.val) ≤ c ^ (N / 8) :=
          pow_le_pow_of_le_one hc_pos.le hc_lt1.le hgap
        calc νN (Spair x y) = ENNReal.ofReal (νN (Spair x y)).toReal :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal ((Real.rpow B (q / 2))⁻¹ * c ^ (y.val - x.val)) :=
              ENNReal.ofReal_le_ofReal htoReal
          _ ≤ ENNReal.ofReal (C0 * (N : ℝ) ^ q * c ^ (N / 8)) := by
              rw [hBinv]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc_mono (by positivity))
      · have hempty : Spair x y = ∅ := by
          ext ω; simp only [Spair, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hx, hy, _⟩; exact hxy ⟨hx, hy⟩
        rw [hempty, measure_empty]; exact zero_le
    calc νN {ω | ¬ ((∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)) ∧
            ∀ x y : Fin N, x.val ≤ 3 * N / 8 → N / 2 ≤ y.val →
              siteWeight ω x / siteWeight ω y ≤ (16 * (N : ℝ) ^ 2)⁻¹)}
        ≤ νN (S0 ∪ ⋃ x : Fin N, ⋃ y : Fin N, Spair x y) := measure_mono hsub
      _ ≤ νN S0 + νN (⋃ x : Fin N, ⋃ y : Fin N, Spair x y) := measure_union_le _ _
      _ = 0 + νN (⋃ x : Fin N, ⋃ y : Fin N, Spair x y) := by rw [pi_ae_Icc hs N]
      _ ≤ ∑ x : Fin N, ∑ y : Fin N, νN (Spair x y) := by
          rw [zero_add]
          exact (measure_iUnion_fintype_le _ _).trans
            (Finset.sum_le_sum fun x _ => measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _x : Fin N, ∑ _y : Fin N, ENNReal.ofReal (C0 * (N : ℝ) ^ q * c ^ (N / 8)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair_le x y
      _ = ENNReal.ofReal (C0 * ((N : ℝ) ^ (2 + q) * c ^ (N / 8))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.rpow_add hNpos, show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) * (N : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
          ring
  have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (C0 * ((N : ℝ) ^ (2 + q) * c ^ (N / 8)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => C0 * ((N : ℝ) ^ (2 + q) * c ^ (N / 8))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_pow_div_eight (r := 2 + q) hc_pos hc_lt1).const_mul C0
    simpa using ENNReal.tendsto_ofReal h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  exact hbound N hN

-- Module 5: Existence of a Deep Trap via Exponential Tilting

lemma lintegral_fin_prod_eq_prod {L : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : Fin L → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ ω : Fin L → ℝ, (∏ i : Fin L, g i (ω i)) ∂(Measure.pi (fun _ : Fin L => μ)) =
      ∏ i : Fin L, ∫⁻ x, g i x ∂μ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) => μ) 0).symm
    let h : (Fin L → ℝ) → ℝ≥0∞ := fun u => ∏ j : Fin L, g j.succ (u j)
    have hh : Measurable h :=
      Finset.measurable_prod Finset.univ fun (j : Fin L) _ => (hg j.succ).comp (measurable_pi_apply j)
    have h1 : ∫⁻ ω : Fin (L + 1) → ℝ, (∏ i : Fin (L + 1), g i (ω i)) ∂(Measure.pi (fun _ => μ)) =
        ∫⁻ p : ℝ × (Fin L → ℝ), g 0 p.1 * h p.2
          ∂(μ.prod (Measure.pi (fun _ : Fin L => μ))) := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      refine lintegral_congr fun p => ?_
      simp [h, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ, Fin.insertNthEquiv]
    rw [h1, lintegral_prod_mul (hg 0).aemeasurable hh.aemeasurable]
    rw [ih (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

lemma pi_withDensity_eq (L : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hf1 : ∫⁻ p, f p ∂μ = 1) :
    Measure.pi (fun _ : Fin L => μ.withDensity f) =
      (Measure.pi (fun _ : Fin L => μ)).withDensity (fun ω => ∏ i : Fin L, f (ω i)) := by
  have hprob : IsProbabilityMeasure (μ.withDensity f) := ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hf1]⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hrew : ∫⁻ ω in Set.univ.pi s, (∏ i : Fin L, f (ω i)) ∂(Measure.pi (fun _ : Fin L => μ)) =
      ∫⁻ ω : Fin L → ℝ, (∏ i : Fin L, (s i).indicator f (ω i)) ∂(Measure.pi (fun _ : Fin L => μ)) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hω]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hω i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hω]
      simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, not_forall] at hω
      obtain ⟨i, hi⟩ := hω
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [hrew, lintegral_fin_prod_eq_prod μ (fun i => (s i).indicator f) (fun i => hf.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

lemma pi_disjoint_blocks {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (N L M base : ℕ) (hfit : base + M * L ≤ N)
    (E : Set (Fin L → ℝ)) (hE : MeasurableSet E) :
    (Measure.pi (fun _ : Fin N => μ))
      {ω : Fin N → ℝ | ∀ j : Fin M,
        (fun r : Fin L => ω ⟨base + j.val * L + r.val, by
          have := j.isLt; have := r.isLt
          have hmul : j.val * L + L ≤ M * L := by
            have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
            linarith
          omega⟩) ∈ E} =
    ((Measure.pi (fun _ : Fin L => μ)) E) ^ M := by
  induction M with
  | zero =>
    simp [measure_univ]
  | succ M ih =>
    have hfitM : base + M * L ≤ N := by
      have : M * L ≤ (M + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ M)
      omega
    let p : Fin N → Prop := fun i => base + M * L ≤ i.val ∧ i.val < base + (M + 1) * L
    letI : DecidablePred p := fun i => inferInstanceAs (Decidable (base + M * L ≤ i.val ∧ i.val < base + (M + 1) * L))
    let eLast : Fin L ≃ {i : Fin N // p i} :=
      { toFun := fun r => ⟨⟨base + M * L + r.val, by
            have := r.isLt
            have hML : (M + 1) * L = M * L + L := by ring
            omega⟩,
          by
            dsimp [p]
            have := r.isLt
            have hML : (M + 1) * L = M * L + L := by ring
            omega⟩
        invFun := fun i => ⟨i.1.val - (base + M * L), by
          have := i.2.1; have := i.2.2
          have hML : (M + 1) * L = M * L + L := by ring
          omega⟩
        left_inv := fun r => Fin.ext (by dsimp; omega)
        right_inv := fun i => Subtype.ext (Fin.ext (by have := i.2.1; dsimp; omega)) }
    let SLast : Set ({i : Fin N // p i} → ℝ) :=
      {u | (fun r : Fin L => u (eLast r)) ∈ E}
    let SPrev : Set ({i : Fin N // ¬ p i} → ℝ) :=
      {v | ∀ j : Fin M,
        (fun r : Fin L => v ⟨⟨base + j.val * L + r.val, by
          have := j.isLt; have := r.isLt
          have hmul : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
          have : (j.val + 1) * L = j.val * L + L := by ring
          omega⟩, by
          dsimp [p]
          have := j.isLt; have := r.isLt
          have hmul : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
          have : (j.val + 1) * L = j.val * L + L := by ring
          omega⟩) ∈ E}
    let equivSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => ℝ) p
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) p
    have hpre : {ω : Fin N → ℝ | ∀ j : Fin (M + 1),
        (fun r : Fin L => ω ⟨base + j.val * L + r.val, by
          have := j.isLt; have := r.isLt
          have hmul : j.val * L + L ≤ (M + 1) * L := by
            have : (j.val + 1) * L ≤ (M + 1) * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
            linarith
          omega⟩) ∈ E} = equivSplit ⁻¹' (SLast ×ˢ SPrev) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, SLast, SPrev, equivSplit,
        MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.coe_mk, Equiv.piEquivPiSubtypeProd_apply]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa [eLast] using h ⟨M, Nat.lt_succ_self M⟩
        · intro j
          simpa using h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      · rintro ⟨hL, hP⟩ j
        by_cases hj : j.val = M
        · have : j = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hj
          subst this; simpa [eLast] using hL
        · have hjlt : j.val < M := by have := j.isLt; omega
          simpa using hP ⟨j.val, hjlt⟩
    have hSLast_meas : MeasurableSet SLast :=
      hE.preimage (measurable_pi_iff.mpr fun r => measurable_pi_apply (eLast r))
    have hSPrev_meas : MeasurableSet SPrev := by
      let idx : Fin M → Fin L → {i : Fin N // ¬ p i} := fun j r =>
        ⟨⟨base + j.val * L + r.val, by
          have := j.isLt; have := r.isLt
          have hmul : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
          have hML : (j.val + 1) * L = j.val * L + L := by ring
          omega⟩, by
          dsimp [p]
          have := j.isLt; have := r.isLt
          have hmul : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
          have hML : (j.val + 1) * L = j.val * L + L := by ring
          omega⟩
      have hSPrev_eq : SPrev = ⋂ j : Fin M, (fun (v : {i : Fin N // ¬ p i} → ℝ) (r : Fin L) => v (idx j r)) ⁻¹' E := by
        ext v; simp [SPrev, idx]
      rw [hSPrev_eq]
      exact MeasurableSet.iInter fun j =>
        hE.preimage (measurable_pi_iff.mpr fun r => measurable_pi_apply (idx j r))
    have hmeas_split : (Measure.pi (fun _ : Fin N => μ)) (equivSplit ⁻¹' (SLast ×ˢ SPrev)) =
        (Measure.pi (fun _ : {i : Fin N // p i} => μ)) SLast *
        (Measure.pi (fun _ : {i : Fin N // ¬ p i} => μ)) SPrev := by
      rw [hmp.measure_preimage (hSLast_meas.prod hSPrev_meas).nullMeasurableSet, Measure.prod_prod]
    have hLast_eq : (Measure.pi (fun _ : {i : Fin N // p i} => μ)) SLast =
        (Measure.pi (fun _ : Fin L => μ)) E := by
      have hmpE := measurePreserving_piCongrLeft (fun _ : {i : Fin N // p i} => μ) eLast
      have hpreE : (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin N // p i} => ℝ) eLast) ⁻¹' SLast = E := by
        ext u
        simp only [Set.mem_preimage, SLast, Set.mem_setOf_eq, MeasurableEquiv.coe_piCongrLeft]
        have heq : (fun r : Fin L => Equiv.piCongrLeft (fun _ : {i : Fin N // p i} => ℝ) eLast u (eLast r)) = u := by
          ext r; exact Equiv.piCongrLeft_apply_apply _ _ _ _
        rw [heq]
      rw [← hpreE, hmpE.measure_preimage hSLast_meas.nullMeasurableSet]
    have hPrev_eq : (Measure.pi (fun _ : {i : Fin N // ¬ p i} => μ)) SPrev =
        ((Measure.pi (fun _ : Fin L => μ)) E) ^ M := by
      have hpreP : {ω : Fin N → ℝ | ∀ j : Fin M,
          (fun r : Fin L => ω ⟨base + j.val * L + r.val, by
            have := j.isLt; have := r.isLt
            have hmul : j.val * L + L ≤ M * L := by
              have : (j.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
              linarith
            omega⟩) ∈ E} = equivSplit ⁻¹' (Set.univ ×ˢ SPrev) := by
        ext ω
        simp [SPrev, equivSplit, MeasurableEquiv.piEquivPiSubtypeProd]
      rw [← ih hfitM, hpreP, hmp.measure_preimage (MeasurableSet.univ.prod hSPrev_meas).nullMeasurableSet,
        Measure.prod_prod, measure_univ, one_mul]
    rw [hpre, hmeas_split, hLast_eq, hPrev_eq, pow_succ']

noncomputable def tiltedMeasure (μ : Measure ℝ) (α q : ℝ) : Measure ℝ :=
  μ.withDensity (fun p => ENNReal.ofReal ((safeRatio α p) ^ q))

lemma tiltedMeasure_props {μ : Measure ℝ} [IsProbabilityMeasure μ] {α q : ℝ}
    (hα : 0 < α) (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α))
    (hd : (∫ p, Real.log (rateRatio p) ∂μ) < 0)
    (hq : 0 < q) (hm : (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1) :
    (∫⁻ p, ENNReal.ofReal ((safeRatio α p) ^ q) ∂μ = 1) ∧
    IsProbabilityMeasure (tiltedMeasure μ α q) ∧
    (∀ᵐ p ∂(tiltedMeasure μ α q), p ∈ Set.Icc α (1 - α)) ∧
    0 < ∫ p, Real.log (safeRatio α p) ∂(tiltedMeasure μ α q) := by
  have hαhalf : α < 1 / 2 := alpha_lt_half hα hs hd
  have h1a : 0 < 1 - α := by linarith
  let w : ℝ → ℝ := fun p => (safeRatio α p) ^ q
  have hw_pos : ∀ p, 0 < w p := fun p => Real.rpow_pos_of_pos (safeRatio_pos hα p) q
  have hw_meas : Measurable w := (measurable_safeRatio α).pow_const q
  have hw_int_eq : ∫ p, w p ∂μ = 1 := by
    rw [integral_congr_ae (by filter_upwards [safeRatio_ae_eq hs] with p hp; change (safeRatio α p) ^ q = (rateRatio p) ^ q; rw [hp])]
    exact hm
  have hw_integrable : Integrable w μ :=
    (integrable_rpow_rateRatio hα hs q).congr (by filter_upwards [safeRatio_ae_eq hs] with p hp; change (rateRatio p) ^ q = (safeRatio α p) ^ q; rw [hp])
  have hw_lint : ∫⁻ p, ENNReal.ofReal (w p) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hw_integrable (Eventually.of_forall fun p => (hw_pos p).le),
      hw_int_eq, ENNReal.ofReal_one]
  let ν : Measure ℝ := tiltedMeasure μ α q
  haveI hν_prob : IsProbabilityMeasure ν :=
    ⟨by simp only [ν, tiltedMeasure]; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hw_lint]⟩
  have hν_ae : ∀ᵐ p ∂ν, p ∈ Set.Icc α (1 - α) :=
    withDensity_absolutelyContinuous μ _ hs
  let logS : ℝ → ℝ := fun p => Real.log (safeRatio α p)
  have hlogS_meas : Measurable logS := Real.measurable_log.comp (measurable_safeRatio α)
  have hlogS_bound : ∀ p, |logS p| ≤ Real.log ((1 - α) / α) := by
    intro p
    have hge1 : 1 ≤ (1 - α) / α := by rw [one_le_div hα]; linarith
    have hlog_nonneg : 0 ≤ Real.log ((1 - α) / α) := Real.log_nonneg hge1
    unfold logS safeRatio
    split_ifs with hp
    · obtain ⟨_, _, _, hrr, hlo, hhi⟩ := rateRatio_mem_bounds hα hp
      rw [abs_le]
      have h1 : Real.log (α / (1 - α)) = -Real.log ((1 - α) / α) := by
        rw [← Real.log_inv, inv_div]
      constructor
      · rw [← h1]; exact Real.log_le_log (div_pos hα h1a) hlo
      · exact Real.log_le_log hrr hhi
    · simp [hlog_nonneg]
  let B0 : ℝ := Real.log ((1 - α) / α)
  set m : ℝ := ∫ p, logS p ∂ν
  have hm_eq : m = ∫ p, w p * logS p ∂μ := by
    simp only [m, ν, tiltedMeasure]
    have hwm : Measurable (fun p => ENNReal.ofReal (w p)) := ENNReal.measurable_ofReal.comp hw_meas
    rw [integral_withDensity_eq_integral_toReal_smul hwm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [ENNReal.toReal_ofReal (hw_pos p).le]
  have hm_pos : 0 < m := by
    let g : ℝ → ℝ := fun p => 1 - w p + q * (w p * logS p)
    have hg_nn : ∀ p, 0 ≤ g p := by
      intro p
      have hsp : 0 < safeRatio α p := safeRatio_pos hα p
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hsp (-q))
      rw [Real.log_rpow hsp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (hw_pos p).le
      have hmul : w p * (safeRatio α p) ^ (-q) = 1 := by
        simp only [w, ← Real.rpow_add hsp, add_neg_cancel, Real.rpow_zero]
      have h3 : w p * ((safeRatio α p) ^ (-q) - 1) = 1 - w p := by
        rw [mul_sub, hmul, mul_one]
      have h4 : w p * (-q * logS p) = -(q * (w p * logS p)) := by ring
      dsimp only [g, logS] at h2 h3 h4 ⊢
      linarith
    have hwlog_int : Integrable (fun p => w p * logS p) μ := by
      have hC : Integrable (fun p => w p * B0) μ := hw_integrable.mul_const B0
      refine Integrable.mono' hC (hw_meas.mul hlogS_meas).aestronglyMeasurable ?_
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos p)]
      exact mul_le_mul_of_nonneg_left (hlogS_bound p) (hw_pos p).le
    have h1_int : Integrable (fun p => 1 - w p) μ := (integrable_const 1).sub hw_integrable
    have hg_int : Integrable g μ := h1_int.add (hwlog_int.const_mul q)
    have hg_val : ∫ p, g p ∂μ = q * m := by
      dsimp only [g]
      rw [integral_add h1_int (hwlog_int.const_mul q),
        integral_sub (integrable_const 1) hw_integrable, integral_const_mul, hw_int_eq, ← hm_eq]
      simp [integral_const, measureReal_def]
    have hm_nn : 0 ≤ m := by
      have : 0 ≤ q * m := by rw [← hg_val]; exact integral_nonneg hg_nn
      nlinarith
    refine lt_of_le_of_ne hm_nn ?_
    intro hm0
    have hzero : ∫ p, g p ∂μ = 0 := by rw [hg_val, ← hm0, mul_zero]
    have hae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hzero
    have hlog0 : (fun p => Real.log (rateRatio p)) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [hs, hae0] with p hp hgp
      have hgp' : 1 - w p + q * (w p * logS p) = 0 := hgp
      have hsp : 0 < safeRatio α p := safeRatio_pos hα p
      have hmul : w p * (safeRatio α p) ^ (-q) = 1 := by
        simp only [w, ← Real.rpow_add hsp, add_neg_cancel, Real.rpow_zero]
      have hlog_eq : Real.log ((safeRatio α p) ^ (-q)) = (safeRatio α p) ^ (-q) - 1 := by
        rw [Real.log_rpow hsp]
        have hwp : w p ≠ 0 := (hw_pos p).ne'
        apply mul_left_cancel₀ hwp
        have : w p * ((safeRatio α p) ^ (-q) - 1) = 1 - w p := by rw [mul_sub, hmul, mul_one]
        rw [this]; dsimp only [logS] at hgp'; linarith
      have hu1 : (safeRatio α p) ^ (-q) = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (Real.rpow_pos_of_pos hsp (-q)) hne
        linarith
      have hlog_s : Real.log (safeRatio α p) = 0 := by
        have h2 : Real.log ((safeRatio α p) ^ (-q)) = 0 := by rw [hu1, Real.log_one]
        rw [Real.log_rpow hsp] at h2
        exact (mul_eq_zero.mp h2).resolve_left (by linarith)
      simpa [safeRatio, hp] using hlog_s
    have : ∫ p, Real.log (rateRatio p) ∂μ = 0 := by rw [integral_congr_ae hlog0, integral_zero]
    linarith
  exact ⟨hw_lint, hν_prob, hν_ae, hm_pos⟩

lemma single_block_prob_ge {μ : Measure ℝ} [IsProbabilityMeasure μ] {α q : ℝ}
    (hα : 0 < α) (hαhalf : α < 1 / 2) (hq : 0 < q)
    (hw_lint : ∫⁻ p, ENNReal.ofReal ((safeRatio α p) ^ q) ∂μ = 1)
    [IsProbabilityMeasure (tiltedMeasure μ α q)]
    (hν_ae : ∀ᵐ p ∂(tiltedMeasure μ α q), p ∈ Set.Icc α (1 - α))
    {η : ℝ} (hη : 0 < η)
    (hm_pos : 0 < ∫ p, Real.log (safeRatio α p) ∂(tiltedMeasure μ α q))
    (L : ℕ) (hL1 : 1 ≤ L)
    (hLlarge : (2 * (Real.log ((1 - α) / α) + ∫ p, Real.log (safeRatio α p) ∂(tiltedMeasure μ α q)) ^ 2) / η ^ 2 ≤ (L : ℝ)) :
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-q * ((∫ p, Real.log (safeRatio α p) ∂(tiltedMeasure μ α q)) + η) * (L : ℝ))) ≤
      (Measure.pi (fun _ : Fin L => μ))
        {u : Fin L → ℝ | (∀ r : Fin L, u r ∈ Set.Icc α (1 - α)) ∧
          ((∫ p, Real.log (safeRatio α p) ∂(tiltedMeasure μ α q)) - η) * (L : ℝ) ≤ (∑ r : Fin L, Real.log (safeRatio α (u r))) ∧
          (∑ r : Fin L, Real.log (safeRatio α (u r))) ≤ ((∫ p, Real.log (safeRatio α p) ∂(tiltedMeasure μ α q)) + η) * (L : ℝ)} := by
  have h1a : 0 < 1 - α := by linarith
  let ν : Measure ℝ := tiltedMeasure μ α q
  let w : ℝ → ℝ := fun p => (safeRatio α p) ^ q
  have hw_pos : ∀ p, 0 < w p := fun p => Real.rpow_pos_of_pos (safeRatio_pos hα p) q
  have hw_meas : Measurable w := (measurable_safeRatio α).pow_const q
  let logS : ℝ → ℝ := fun p => Real.log (safeRatio α p)
  have hlogS_meas : Measurable logS := Real.measurable_log.comp (measurable_safeRatio α)
  let B0 : ℝ := Real.log ((1 - α) / α)
  have hB0_nonneg : 0 ≤ B0 := Real.log_nonneg (by rw [one_le_div hα]; linarith)
  have hlogS_bound : ∀ p, |logS p| ≤ B0 := by
    intro p
    unfold logS safeRatio
    split_ifs with hp
    · obtain ⟨_, _, _, hrr, hlo, hhi⟩ := rateRatio_mem_bounds hα hp
      rw [abs_le]
      have h1 : Real.log (α / (1 - α)) = -B0 := by
        simp only [B0]; rw [← Real.log_inv, inv_div]
      constructor
      · rw [← h1]; exact Real.log_le_log (div_pos hα h1a) hlo
      · exact Real.log_le_log hrr hhi
    · simp [hB0_nonneg]
  have hlogS_int_ν : Integrable logS ν :=
    Integrable.of_bound hlogS_meas.aestronglyMeasurable B0
      (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hlogS_bound p)
  set m : ℝ := ∫ p, logS p ∂ν
  let X : ℝ → ℝ := fun p => logS p - m
  have hX_meas : Measurable X := hlogS_meas.sub measurable_const
  have hX_bound : ∀ p, |X p| ≤ B0 + m := fun p => by
    calc |logS p - m| ≤ |logS p| + |m| := abs_sub _ _
      _ ≤ B0 + m := by rw [abs_of_pos hm_pos]; linarith [hlogS_bound p]
  have hX_mean : ∫ p, X p ∂ν = 0 := by
    simp only [X]
    rw [integral_sub hlogS_int_ν (integrable_const m)]
    simp [m, integral_const, measureReal_def]
  have hX2_int : Integrable (fun p => (X p) ^ 2) ν :=
    Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable ((B0 + m) ^ 2)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (X p), hX_bound p]) (hX_bound p))
  let G : Set (Fin L → ℝ) :=
    {u | (∀ r : Fin L, u r ∈ Set.Icc α (1 - α)) ∧
      (m - η) * (L : ℝ) ≤ (∑ r : Fin L, logS (u r)) ∧
      (∑ r : Fin L, logS (u r)) ≤ (m + η) * (L : ℝ)}
  have hG_meas : MeasurableSet G := by
    have hm1 : Measurable (fun u : Fin L → ℝ => ∑ r : Fin L, logS (u r)) :=
      Finset.measurable_sum Finset.univ fun r _ => hlogS_meas.comp (measurable_pi_apply r)
    have hG_eq : G = (⋂ r : Fin L, (fun u : Fin L → ℝ => u r) ⁻¹' Set.Icc α (1 - α)) ∩
        (((fun u : Fin L → ℝ => ∑ r : Fin L, logS (u r)) ⁻¹' Set.Ici ((m - η) * (L : ℝ))) ∩
         ((fun u : Fin L → ℝ => ∑ r : Fin L, logS (u r)) ⁻¹' Set.Iic ((m + η) * (L : ℝ)))) := by
      ext u; simp [G]
    rw [hG_eq]
    exact (MeasurableSet.iInter fun r => measurableSet_Icc.preimage (measurable_pi_apply r)).inter
      ((measurableSet_Ici.preimage hm1).inter (measurableSet_Iic.preimage hm1))
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  let νL := Measure.pi (fun _ : Fin L => ν)
  let μL := Measure.pi (fun _ : Fin L => μ)
  have hvar : ∫ u : Fin L → ℝ, (∑ r : Fin L, X (u r)) ^ 2 ∂νL ≤ (L : ℝ) * (B0 + m) ^ 2 := by
    have hexp : ∀ u : Fin L → ℝ, (∑ r : Fin L, X (u r)) ^ 2 =
        ∑ r₁ : Fin L, ∑ r₂ : Fin L, X (u r₁) * X (u r₂) := fun u => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    have hint_pair : ∀ r₁ r₂ : Fin L, Integrable (fun u : Fin L → ℝ => X (u r₁) * X (u r₂)) νL := by
      intro r₁ r₂
      refine Integrable.of_bound
        ((hX_meas.comp (measurable_pi_apply r₁)).mul (hX_meas.comp (measurable_pi_apply r₂))).aestronglyMeasurable
        ((B0 + m) ^ 2) (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hX_bound (u r₁)) (hX_bound (u r₂)) (abs_nonneg _) (by linarith)
    rw [integral_finset_sum _ fun r₁ _ => integrable_finset_sum _ fun r₂ _ => hint_pair r₁ r₂]
    have hterm : ∀ r₁ : Fin L, ∫ u : Fin L → ℝ, (∑ r₂ : Fin L, X (u r₁) * X (u r₂)) ∂νL ≤ (B0 + m) ^ 2 := by
      intro r₁
      rw [integral_finset_sum _ fun r₂ _ => hint_pair r₁ r₂]
      have hdiag : ∀ r₂ : Fin L, ∫ u : Fin L → ℝ, X (u r₁) * X (u r₂) ∂νL =
          if r₁ = r₂ then ∫ p, (X p) ^ 2 ∂ν else 0 := by
        intro r₂
        by_cases heq : r₁ = r₂
        · subst heq
          rw [if_pos rfl]
          let f : Fin L → ℝ → ℝ := fun i p => if i = r₁ then (X p) ^ 2 else 1
          have hrew : (fun u : Fin L → ℝ => X (u r₁) * X (u r₁)) =
              (fun u : Fin L → ℝ => ∏ i : Fin L, f i (u i)) := by
            ext u; simp [f, sq]
          dsimp only [νL]
          rw [hrew, integral_fintype_prod_eq_prod]
          have hprod : ∏ i : Fin L, (∫ p, f i p ∂ν) =
              ∏ i : Fin L, (if i = r₁ then ∫ p, (X p) ^ 2 ∂ν else 1) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            by_cases hi : i = r₁
            · simp [f, hi]
            · simp only [f, if_neg hi, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          rw [hprod]; simp
        · rw [if_neg heq]
          let f : Fin L → ℝ → ℝ := fun i p => if i = r₁ then X p else if i = r₂ then X p else 1
          have hrew : (fun u : Fin L → ℝ => X (u r₁) * X (u r₂)) =
              (fun u : Fin L → ℝ => ∏ i : Fin L, f i (u i)) := by
            ext u
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁)]
            have hr2mem : r₂ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ r₂⟩
            rw [← Finset.mul_prod_erase _ _ hr2mem]
            have hrest : ∏ i ∈ (Finset.univ.erase r₁).erase r₂, f i (u i) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have h2 := Finset.mem_erase.mp hi
                have h1 := Finset.mem_erase.mp h2.2
                simp [f, h1.1, h2.1]
            simp only [f, if_pos rfl, if_neg (Ne.symm heq), if_true, hrest, mul_one]
          dsimp only [νL]
          rw [hrew, integral_fintype_prod_eq_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ r₁) ?_
          simp [f, hX_mean]
      simp only [hdiag, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have hle : ∫ p, (X p) ^ 2 ∂ν ≤ ∫ _p, (B0 + m) ^ 2 ∂ν := by
        refine integral_mono hX2_int (integrable_const _) fun p => ?_
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (X p), hX_bound p]) (hX_bound p)
      simpa [integral_const, measureReal_def] using hle
    calc ∑ r₁ : Fin L, ∫ u : Fin L → ℝ, (∑ r₂ : Fin L, X (u r₁) * X (u r₂)) ∂νL
        ≤ ∑ _r₁ : Fin L, (B0 + m) ^ 2 := Finset.sum_le_sum fun r₁ _ => hterm r₁
      _ = (L : ℝ) * (B0 + m) ^ 2 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2_int : Integrable (fun u : Fin L → ℝ => (∑ r : Fin L, X (u r)) ^ 2) νL := by
    refine Integrable.of_bound
      ((Finset.measurable_sum Finset.univ fun r _ => hX_meas.comp (measurable_pi_apply r)).pow_const 2).aestronglyMeasurable
      (((L : ℝ) * (B0 + m)) ^ 2) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 : |∑ r : Fin L, X (u r)| ≤ (L : ℝ) * (B0 + m) := by
      calc |∑ r : Fin L, X (u r)| ≤ ∑ r : Fin L, |X (u r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin L, (B0 + m) := Finset.sum_le_sum fun r _ => hX_bound (u r)
        _ = (L : ℝ) * (B0 + m) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact sq_le_sq' (by linarith [abs_nonneg (∑ r : Fin L, X (u r))]) h1
  have hcheb := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
    hsum2_int ((η * (L : ℝ)) ^ 2)
  have hbad_le : νL {u : Fin L → ℝ | (η * (L : ℝ)) ^ 2 ≤ (∑ r : Fin L, X (u r)) ^ 2} ≤
      ENNReal.ofReal (1 / 2) := by
    have hpos2 : 0 < (η * (L : ℝ)) ^ 2 := by positivity
    have htr : (νL {u | (η * (L : ℝ)) ^ 2 ≤ (∑ r : Fin L, X (u r)) ^ 2}).toReal ≤ 1 / 2 := by
      have h1 : (η * (L : ℝ)) ^ 2 * (νL {u | (η * (L : ℝ)) ^ 2 ≤ (∑ r : Fin L, X (u r)) ^ 2}).toReal ≤
          (L : ℝ) * (B0 + m) ^ 2 := hcheb.trans hvar
      have h2 : (L : ℝ) * (B0 + m) ^ 2 ≤ (1 / 2 : ℝ) * (η * (L : ℝ)) ^ 2 := by
        have hL' : 2 * (B0 + m) ^ 2 ≤ (L : ℝ) * η ^ 2 := by
          have := (div_le_iff₀ (sq_pos_of_pos hη)).mp hLlarge
          linarith
        nlinarith
      nlinarith
    calc νL _ = ENNReal.ofReal (νL _).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal htr
  have hGc_sub : Gᶜ ⊆ {u : Fin L → ℝ | ¬ ∀ r : Fin L, u r ∈ Set.Icc α (1 - α)} ∪
      {u : Fin L → ℝ | (η * (L : ℝ)) ^ 2 ≤ (∑ r : Fin L, X (u r)) ^ 2} := by
    intro u hu
    by_cases hI : ∀ r : Fin L, u r ∈ Set.Icc α (1 - α)
    · right
      simp only [Set.mem_compl_iff, G, Set.mem_setOf_eq] at hu
      have hnot : (∑ r : Fin L, logS (u r)) < (m - η) * (L : ℝ) ∨
          (m + η) * (L : ℝ) < (∑ r : Fin L, logS (u r)) := by
        by_contra hboth
        push Not at hboth
        exact hu ⟨hI, hboth.1, hboth.2⟩
      have hsumX : ∑ r : Fin L, X (u r) = (∑ r : Fin L, logS (u r)) - m * (L : ℝ) := by
        simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
      rw [Set.mem_setOf_eq, hsumX]
      rcases hnot with hlt | hgt
      · have h1 : (∑ r : Fin L, logS (u r)) - m * (L : ℝ) < -(η * (L : ℝ)) := by linarith
        nlinarith [mul_pos hη hLpos]
      · have h1 : η * (L : ℝ) < (∑ r : Fin L, logS (u r)) - m * (L : ℝ) := by linarith
        nlinarith [mul_pos hη hLpos]
    · exact Or.inl hI
  have hνG_ge : ENNReal.ofReal (1 / 2) ≤ νL G := by
    have hGc_le : νL Gᶜ ≤ ENNReal.ofReal (1 / 2) := by
      calc νL Gᶜ ≤ νL _ := measure_mono hGc_sub
        _ ≤ νL {u | ¬ ∀ r : Fin L, u r ∈ Set.Icc α (1 - α)} +
            νL {u | (η * (L : ℝ)) ^ 2 ≤ (∑ r : Fin L, X (u r)) ^ 2} := measure_union_le _ _
        _ = 0 + νL {u | (η * (L : ℝ)) ^ 2 ≤ (∑ r : Fin L, X (u r)) ^ 2} := by
            congr 1; exact pi_ae_Icc hν_ae L
        _ ≤ ENNReal.ofReal (1 / 2) := by rw [zero_add]; exact hbad_le
    have htot : νL G + νL Gᶜ = 1 := by
      rw [measure_add_measure_compl hG_meas, measure_univ]
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h2 : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤ νL G + ENNReal.ofReal (1 / 2) := by
      calc ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := h1.symm
        _ = νL G + νL Gᶜ := htot.symm
        _ ≤ νL G + ENNReal.ofReal (1 / 2) := add_le_add le_rfl hGc_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2
  have hνL_eq : νL = μL.withDensity (fun u : Fin L → ℝ => ∏ r : Fin L, ENNReal.ofReal (w (u r))) :=
    pi_withDensity_eq L μ (fun p => ENNReal.ofReal (w p)) (ENNReal.measurable_ofReal.comp hw_meas) hw_lint
  have hνG_le : νL G ≤ ENNReal.ofReal (Real.exp (q * (m + η) * (L : ℝ))) * μL G := by
    rw [hνL_eq, withDensity_apply _ hG_meas]
    calc ∫⁻ u in G, (∏ r : Fin L, ENNReal.ofReal (w (u r))) ∂μL
        ≤ ∫⁻ _u in G, ENNReal.ofReal (Real.exp (q * (m + η) * (L : ℝ))) ∂μL := by
          refine setLIntegral_mono' hG_meas fun u hu => ?_
          have hprod : ∏ r : Fin L, ENNReal.ofReal (w (u r)) =
              ENNReal.ofReal (∏ r : Fin L, w (u r)) :=
            (ENNReal.ofReal_prod_of_nonneg fun r _ => (hw_pos (u r)).le).symm
          rw [hprod]
          refine ENNReal.ofReal_le_ofReal ?_
          have hrew : ∏ r : Fin L, w (u r) = Real.exp (q * ∑ r : Fin L, logS (u r)) := by
            have hwexp : ∀ r : Fin L, w (u r) = Real.exp (q * logS (u r)) := fun r => by
              simp only [w, logS, Real.rpow_def_of_pos (safeRatio_pos hα _), mul_comm]
            simp_rw [hwexp, ← Real.exp_sum, ← Finset.mul_sum]
          rw [hrew]
          refine Real.exp_le_exp.mpr ?_
          nlinarith [hu.2.2]
      _ = ENNReal.ofReal (Real.exp (q * (m + η) * (L : ℝ))) * μL G := by
          rw [setLIntegral_const]
  have hprod_ge : ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal (Real.exp (q * (m + η) * (L : ℝ))) * μL G :=
    hνG_ge.trans hνG_le
  have hmul_inv : ENNReal.ofReal (Real.exp (-q * (m + η) * (L : ℝ))) * ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal (Real.exp (-q * (m + η) * (L : ℝ))) *
        (ENNReal.ofReal (Real.exp (q * (m + η) * (L : ℝ))) * μL G) := by
    gcongr
  have hcancel : ENNReal.ofReal (Real.exp (-q * (m + η) * (L : ℝ))) *
      ENNReal.ofReal (Real.exp (q * (m + η) * (L : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have : -q * (m + η) * (L : ℝ) + q * (m + η) * (L : ℝ) = 0 := by ring
    rw [this, Real.exp_zero, ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm] at hmul_inv
  exact hmul_inv

lemma tendsto_blocks_mul_prob_atTop {cL cExp q δ₁ : ℝ}
    (hcL_pos : 0 < cL) (hcExp_pos : 0 < cExp) (hq : 0 < q) (hδ₁ : 0 < δ₁)
    (hqδ₁ : q * δ₁ ≤ 1 / 4) :
    Tendsto (fun N : ℕ =>
      (((3 * N / 8 - (N / 4 + 1) - 1) / max 1 (Nat.ceil (cL * Real.log (N : ℝ))) : ℕ) : ℝ) *
        (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2)))) atTop atTop := by
  let LN : ℕ → ℕ := fun N => max 1 (Nat.ceil (cL * Real.log (N : ℝ)))
  let MN : ℕ → ℕ := fun N => (3 * N / 8 - (N / 4 + 1) - 1) / (LN N)
  have hlog_rpow : Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ) ^ (q * δ₁ / 4)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < q * δ₁ / 4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ) ^ (q * δ₁ / 4) := by
    filter_upwards [hlog_rpow.eventually (Iio_mem_nhds one_pos), eventually_ge_atTop 2] with N hlt hN
    have hpos : 0 < (N : ℝ) ^ (q * δ₁ / 4) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
    exact ((div_lt_one hpos).mp hlt).le
  have h1_sub_pos : 0 < 1 - q * δ₁ / 4 := by linarith
  have hev_big : ∀ᶠ N : ℕ in atTop, 32 * (cL + 1) ≤ (N : ℝ) ^ (1 - q * δ₁ / 4) :=
    ((tendsto_rpow_atTop h1_sub_pos).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (32 * (cL + 1)))
  have hpow_inf : Tendsto (fun N : ℕ => (cExp / (32 * (cL + 1))) * (N : ℝ) ^ (q * δ₁ / 4)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < q * δ₁ / 4)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hpow_inf
  filter_upwards [eventually_ge_atTop 96, hev_log, hev_big] with N hN hlogN hbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hLN_le : (LN N : ℝ) ≤ (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (q * δ₁ / 4) := Real.one_le_rpow hN1 (by positivity)
    have h2 : (LN N : ℝ) ≤ cL * Real.log (N : ℝ) + 1 := by
      have hceil : (Nat.ceil (cL * Real.log (N : ℝ)) : ℝ) ≤ cL * Real.log (N : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hcL_pos.le (Real.log_nonneg hN1))).le
      have hmax : (LN N : ℝ) = max (1 : ℝ) (Nat.ceil (cL * Real.log (N : ℝ)) : ℝ) := by
        simp only [LN, Nat.cast_max, Nat.cast_one]
      rw [hmax]; exact max_le (by linarith [mul_nonneg hcL_pos.le (Real.log_nonneg hN1)]) hceil
    nlinarith
  have hM_ge : (N : ℝ) / (32 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)) ≤ (MN N : ℝ) := by
    have hLN_nat_pos : 0 < LN N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    have hLNpos : 0 < (LN N : ℝ) := by exact_mod_cast hLN_nat_pos
    have hnum : (N : ℝ) / 16 ≤ ((3 * N / 8 - (N / 4 + 1) - 1 : ℕ) : ℝ) := by
      have h1 : N ≤ 16 * (3 * N / 8 - (N / 4 + 1) - 1) := by omega
      have h2 : (N : ℝ) ≤ 16 * ((3 * N / 8 - (N / 4 + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hdiv : ((3 * N / 8 - (N / 4 + 1) - 1 : ℕ) : ℝ) / (LN N : ℝ) - 1 ≤ (MN N : ℝ) := by
      have hnat : 3 * N / 8 - (N / 4 + 1) - 1 < (MN N + 1) * LN N := by
        have hlt := Nat.lt_div_mul_add (a := 3 * N / 8 - (N / 4 + 1) - 1) (b := LN N) hLN_nat_pos
        have hmul : (MN N + 1) * LN N = MN N * LN N + LN N := by ring
        dsimp [MN] at hmul ⊢
        omega
      have hqR : ((3 * N / 8 - (N / 4 + 1) - 1 : ℕ) : ℝ) < ((MN N : ℝ) + 1) * (LN N : ℝ) := by
        exact_mod_cast hnat
      have hlt' : ((3 * N / 8 - (N / 4 + 1) - 1 : ℕ) : ℝ) / (LN N : ℝ) < (MN N : ℝ) + 1 :=
        (div_lt_iff₀ hLNpos).mpr hqR
      linarith
    have h1 : (N : ℝ) / (16 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)) ≤
        ((3 * N / 8 - (N / 4 + 1) - 1 : ℕ) : ℝ) / (LN N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hLNpos]
      calc (N : ℝ) * (LN N : ℝ)
          ≤ (N : ℝ) * ((cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)) :=
            mul_le_mul_of_nonneg_left hLN_le hNpos.le
        _ = ((N : ℝ) / 16) * (16 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)) := by ring
        _ ≤ ((3 * N / 8 - (N / 4 + 1) - 1 : ℕ) : ℝ) * (16 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
    have hge1 : 1 ≤ (N : ℝ) / (32 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)) := by
      rw [one_le_div (by positivity)]
      calc 32 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)
          ≤ (N : ℝ) ^ (1 - q * δ₁ / 4) * (N : ℝ) ^ (q * δ₁ / 4) :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) := by
            rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    have htwice : (N : ℝ) / (16 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)) =
        2 * ((N : ℝ) / (32 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4))) := by
      have hd1 : (N : ℝ) ^ (q * δ₁ / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      have hd2 : (cL + 1) ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    linarith
  calc (cExp / (32 * (cL + 1))) * (N : ℝ) ^ (q * δ₁ / 4)
      = (N : ℝ) / (32 * (cL + 1) * (N : ℝ) ^ (q * δ₁ / 4)) * (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2))) := by
        have hd1 : (N : ℝ) ^ (q * δ₁ / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hd2 : (32 : ℝ) * (cL + 1) ≠ 0 := by positivity
        field_simp [hd1, hd2]
        calc ((N : ℝ) ^ (q * δ₁ / 4)) ^ (2 : ℕ)
            = (N : ℝ) ^ (q * δ₁ / 4 * ((2 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
          _ = (N : ℝ) ^ ((1 : ℝ) + -((2 - q * δ₁) / 2)) := by congr 1; push_cast; ring
          _ = (N : ℝ) * (N : ℝ) ^ (-((2 - q * δ₁) / 2)) := by rw [Real.rpow_add hNpos, Real.rpow_one]
    _ ≤ (MN N : ℝ) * (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2))) :=
        mul_le_mul_of_nonneg_right hM_ge (by positivity)

lemma prob_deep_trap {μ : Measure ℝ} [IsProbabilityMeasure μ] {α q : ℝ}
    (hα : 0 < α) (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α))
    (hd : (∫ p, Real.log (rateRatio p) ∂μ) < 0)
    (hq : 0 < q) (hm : (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1)
    (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    Tendsto (fun N : ℕ => (Measure.pi (fun _ : Fin N => μ))
      {ω : Fin N → ℝ | ¬ (∃ a b : Fin N, N / 4 + 1 ≤ a.val ∧ a.val < b.val ∧ b.val < 3 * N / 8 ∧
        (N : ℝ) ^ (1 / q - δ₀) ≤ siteWeight ω a / siteWeight ω b)}) atTop (𝓝 0) := by
  have hαhalf : α < 1 / 2 := alpha_lt_half hα hs hd
  have h1a : 0 < 1 - α := by linarith
  let δ₁ : ℝ := min (δ₀ / 2) (1 / (4 * q))
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by positivity)
  have hδ₁_le : 2 * δ₁ ≤ δ₀ := by linarith [min_le_left (δ₀ / 2) (1 / (4 * q))]
  have hqδ₁ : q * δ₁ ≤ 1 / 4 := by
    have h1 : δ₁ ≤ 1 / (4 * q) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hq.le
    have h3 : q * (1 / (4 * q)) = 1 / 4 := by field_simp [hq.ne']
    linarith
  have hexp_pos : 0 < 1 / q - δ₁ := by
    have h1 : q * (1 / q - δ₁) = 1 - q * δ₁ := by field_simp [hq.ne']
    nlinarith
  obtain ⟨hw_lint, hν_prob, hν_ae, hm_pos⟩ := tiltedMeasure_props hα hs hd hq hm
  haveI := hν_prob
  let logS : ℝ → ℝ := fun p => Real.log (safeRatio α p)
  have hlogS_meas : Measurable logS := Real.measurable_log.comp (measurable_safeRatio α)
  let B0 : ℝ := Real.log ((1 - α) / α)
  set m : ℝ := ∫ p, logS p ∂(tiltedMeasure μ α q)
  let η : ℝ := min (m / 2) (m * (q * δ₁) / 8)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hη_le1 : η ≤ m / 2 := min_le_left _ _
  have hη_le2 : η ≤ m * (q * δ₁) / 8 := min_le_right _ _
  have hratio_le : (1 - q * δ₁) * ((m + η) / (m - η)) ≤ 1 - q * δ₁ / 2 := by
    have hmη : 0 < m - η := by linarith
    rw [mul_div_assoc', div_le_iff₀ hmη]
    nlinarith [mul_pos hq hδ₁]
  let G : ∀ L : ℕ, Set (Fin L → ℝ) := fun L =>
    {u | (∀ r : Fin L, u r ∈ Set.Icc α (1 - α)) ∧
      (m - η) * (L : ℝ) ≤ (∑ r : Fin L, logS (u r)) ∧
      (∑ r : Fin L, logS (u r)) ≤ (m + η) * (L : ℝ)}
  have hG_meas : ∀ L : ℕ, MeasurableSet (G L) := by
    intro L
    have hm1 : Measurable (fun u : Fin L → ℝ => ∑ r : Fin L, logS (u r)) :=
      Finset.measurable_sum Finset.univ fun r _ => hlogS_meas.comp (measurable_pi_apply r)
    have hG_eq : G L = (⋂ r : Fin L, (fun u : Fin L → ℝ => u r) ⁻¹' Set.Icc α (1 - α)) ∩
        (((fun u : Fin L → ℝ => ∑ r : Fin L, logS (u r)) ⁻¹' Set.Ici ((m - η) * (L : ℝ))) ∩
         ((fun u : Fin L → ℝ => ∑ r : Fin L, logS (u r)) ⁻¹' Set.Iic ((m + η) * (L : ℝ)))) := by
      ext u; simp [G]
    rw [hG_eq]
    exact (MeasurableSet.iInter fun r => measurableSet_Icc.preimage (measurable_pi_apply r)).inter
      ((measurableSet_Ici.preimage hm1).inter (measurableSet_Iic.preimage hm1))
  have hblock_prob : ∀ L : ℕ, 1 ≤ L → (2 * (B0 + m) ^ 2) / η ^ 2 ≤ (L : ℝ) →
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-q * (m + η) * (L : ℝ))) ≤
        (Measure.pi (fun _ : Fin L => μ)) (G L) :=
    fun L hL1 hLlarge => single_block_prob_ge hα hαhalf hq hw_lint hν_ae hη hm_pos L hL1 hLlarge
  -- Now choose L(N) and M(N) disjoint blocks inside [N/4 + 1, 3*N/8)
  let cL : ℝ := (1 / q - δ₁) / (m - η)
  have hcL_pos : 0 < cL := div_pos hexp_pos (by linarith)
  let LN : ℕ → ℕ := fun N => max 1 (Nat.ceil (cL * Real.log (N : ℝ)))
  let MN : ℕ → ℕ := fun N => (3 * N / 8 - (N / 4 + 1) - 1) / (LN N)
  let cExp : ℝ := (1 / 2 : ℝ) * Real.exp (-q * (m + η))
  have hcExp_pos : 0 < cExp := by positivity
  -- Prove eventually (Measure.pi μ) (no trap) ≤ ENNReal.ofReal (exp (- (MN N) * cExp * N^(-(1 - q*δ1/2))))
  have hev_bound : ∀ᶠ N : ℕ in atTop,
      (Measure.pi (fun _ : Fin N => μ))
        {ω : Fin N → ℝ | ¬ (∃ a b : Fin N, N / 4 + 1 ≤ a.val ∧ a.val < b.val ∧ b.val < 3 * N / 8 ∧
          (N : ℝ) ^ (1 / q - δ₀) ≤ siteWeight ω a / siteWeight ω b)} ≤
      ENNReal.ofReal (Real.exp (-(MN N : ℝ) * (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2))))) := by
    have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hev_L1 : ∀ᶠ N : ℕ in atTop, (2 * (B0 + m) ^ 2) / η ^ 2 ≤ cL * Real.log (N : ℝ) :=
      (hlog_inf.const_mul_atTop hcL_pos).eventually_ge_atTop _
    have hev_L2 : ∀ᶠ N : ℕ in atTop, 1 ≤ cL * Real.log (N : ℝ) :=
      (hlog_inf.const_mul_atTop hcL_pos).eventually_ge_atTop 1
    have hev_α : ∀ᶠ N : ℕ in atTop, (1 - α) / α ≤ (N : ℝ) ^ δ₁ := by
      have h := (tendsto_rpow_atTop hδ₁).comp tendsto_natCast_atTop_atTop
      exact h.eventually_ge_atTop ((1 - α) / α)
    filter_upwards [eventually_ge_atTop 96, hev_L1, hev_L2, hev_α] with N hN hL1 hL2 hNα
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hLN_ge1 : 1 ≤ LN N := le_max_left _ _
    have hLN_ge : cL * Real.log (N : ℝ) ≤ (LN N : ℝ) := by
      have : (Nat.ceil (cL * Real.log (N : ℝ)) : ℝ) ≤ (LN N : ℝ) := by exact_mod_cast le_max_right 1 _
      exact (Nat.le_ceil _).trans this
    have hLN_le : (LN N : ℝ) ≤ cL * Real.log (N : ℝ) + 1 := by
      have hceil_pos : 1 ≤ Nat.ceil (cL * Real.log (N : ℝ)) := by
        exact_mod_cast (hL2.trans (Nat.le_ceil _))
      have hmax : LN N = Nat.ceil (cL * Real.log (N : ℝ)) := max_eq_right hceil_pos
      rw [hmax]
      exact (Nat.ceil_lt_add_one (by linarith)).le
    have hfit : (N / 4 + 1) + MN N * LN N ≤ N := by
      have h1 : MN N * LN N ≤ 3 * N / 8 - (N / 4 + 1) - 1 := Nat.div_mul_le_self _ _
      omega
    have hfit_lt : ∀ j : Fin (MN N), (N / 4 + 1) + j.val * LN N + LN N < 3 * N / 8 := by
      intro j
      have h1 : MN N * LN N ≤ 3 * N / 8 - (N / 4 + 1) - 1 := Nat.div_mul_le_self _ _
      have h2 : (j.val + 1) * LN N ≤ MN N * LN N := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)
      have h3 : (j.val + 1) * LN N = j.val * LN N + LN N := by ring
      omega
    -- On (all coordinates in [α, 1-α]), if any block j falls in G (LN N), we get a deep trap!
    have hsub : {ω : Fin N → ℝ | ¬ (∃ a b : Fin N, N / 4 + 1 ≤ a.val ∧ a.val < b.val ∧ b.val < 3 * N / 8 ∧
          (N : ℝ) ^ (1 / q - δ₀) ≤ siteWeight ω a / siteWeight ω b)} ⊆
        {ω : Fin N → ℝ | ¬ ∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)} ∪
        {ω : Fin N → ℝ | ∀ j : Fin (MN N),
          (fun r : Fin (LN N) => ω ⟨(N / 4 + 1) + j.val * LN N + r.val, by
            have := hfit_lt j; have := r.isLt; omega⟩) ∈ (G (LN N))ᶜ} := by
      intro ω hω
      by_cases hI : ∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)
      · right
        intro j hGj
        apply hω
        let a : Fin N := ⟨(N / 4 + 1) + j.val * LN N, by have := hfit_lt j; omega⟩
        let b : Fin N := ⟨(N / 4 + 1) + j.val * LN N + LN N, by have := hfit_lt j; omega⟩
        refine ⟨a, b, by dsimp [a]; omega, by dsimp [a, b]; omega, by dsimp [b]; exact hfit_lt j, ?_⟩
        have hω01 : ∀ i : Fin N, 0 < ω i ∧ ω i < 1 := fun i =>
          ⟨(rateRatio_mem_bounds hα (hI i)).1, (rateRatio_mem_bounds hα (hI i)).2.1⟩
        have hrat := siteWeight_ratio hω01 a b (by dsimp [a, b]; omega)
        have hcoef : α / (1 - α) ≤ (1 - ω b) / (1 - ω a) := by
          have h1b : α ≤ 1 - ω b := by linarith [(hI b).2]
          have h1a' : 1 - ω a ≤ 1 - α := by linarith [(hI a).1]
          rw [div_le_div_iff₀ h1a (by linarith [(hI a).2])]
          nlinarith
        have hprod_eq : ∏ i ∈ Finset.Ico a.val b.val, (if h : i < N then rateRatio (ω ⟨i, h⟩) else 1) =
            Real.exp (∑ r : Fin (LN N), logS (ω ⟨(N / 4 + 1) + j.val * LN N + r.val, by
              have := hfit_lt j; have := r.isLt; omega⟩)) := by
          have ha_val : a.val = (N / 4 + 1) + j.val * LN N := rfl
          have hb_val : b.val = (N / 4 + 1) + j.val * LN N + LN N := rfl
          rw [Real.exp_sum]
          refine Finset.prod_bij (fun i hi => ⟨i - a.val, by have := Finset.mem_Ico.mp hi; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ hi₁ i₂ hi₂ h => by
              have h1 := Finset.mem_Ico.mp hi₁; have h2 := Finset.mem_Ico.mp hi₂
              have hv := congr_arg Fin.val h; dsimp at hv; omega)
            (fun r _ => ⟨a.val + r.val, Finset.mem_Ico.mpr ⟨by omega, by have := r.isLt; omega⟩,
              Fin.ext (by dsimp; omega)⟩)
            (fun i hi => by
              have hi' := Finset.mem_Ico.mp hi
              have hiN : i < N := lt_trans hi'.2 b.isLt
              rw [dif_pos hiN]
              have hidx : (⟨(N / 4 + 1) + j.val * LN N + (i - a.val), by
                  have := hfit_lt j; omega⟩ : Fin N) = ⟨i, hiN⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx]
              simp only [logS, safeRatio, if_pos (hI ⟨i, hiN⟩)]
              rw [Real.exp_log (rateRatio_mem_bounds hα (hI ⟨i, hiN⟩)).2.2.2.1])
        have hsum_ge : (1 / q - δ₁) * Real.log (N : ℝ) ≤
            ∑ r : Fin (LN N), logS (ω ⟨(N / 4 + 1) + j.val * LN N + r.val, by
              have := hfit_lt j; have := r.isLt; omega⟩) := by
          have hmη : 0 < m - η := by linarith
          calc (1 / q - δ₁) * Real.log (N : ℝ)
              = (m - η) * (cL * Real.log (N : ℝ)) := by simp only [cL]; field_simp [hmη.ne']
            _ ≤ (m - η) * (LN N : ℝ) := mul_le_mul_of_nonneg_left hLN_ge hmη.le
            _ ≤ _ := hGj.2.1
        have hexp_ge : (N : ℝ) ^ (1 / q - δ₁) ≤
            Real.exp (∑ r : Fin (LN N), logS (ω ⟨(N / 4 + 1) + j.val * LN N + r.val, by
              have := hfit_lt j; have := r.isLt; omega⟩)) := by
          rw [Real.rpow_def_of_pos hNpos, mul_comm]
          exact Real.exp_le_exp.mpr hsum_ge
        calc (N : ℝ) ^ (1 / q - δ₀)
            ≤ (N : ℝ) ^ (1 / q - 2 * δ₁) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = (N : ℝ) ^ (-δ₁) * (N : ℝ) ^ (1 / q - δ₁) := by
              rw [← Real.rpow_add hNpos]; congr 1; ring
          _ ≤ (α / (1 - α)) * (N : ℝ) ^ (1 / q - δ₁) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
              rw [Real.rpow_neg hNpos.le, show α / (1 - α) = ((1 - α) / α)⁻¹ by rw [inv_div]]
              exact inv_anti₀ (div_pos h1a hα) hNα
          _ ≤ ((1 - ω b) / (1 - ω a)) *
              Real.exp (∑ r : Fin (LN N), logS (ω ⟨(N / 4 + 1) + j.val * LN N + r.val, by
                have := hfit_lt j; have := r.isLt; omega⟩)) :=
              mul_le_mul hcoef hexp_ge (Real.rpow_nonneg hNpos.le _) (div_nonneg (by linarith [(hI b).2]) (by linarith [(hI a).2]))
          _ = siteWeight ω a / siteWeight ω b := by rw [hrat, hprod_eq]
      · exact Or.inl hI
    have hp_ge : ENNReal.ofReal (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2))) ≤
        (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N)) := by
      have hbp := hblock_prob (LN N) hLN_ge1 (hL1.trans hLN_ge)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hbp
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
      have hexp1 : -(1 - q * δ₁ / 2) * Real.log (N : ℝ) ≤ -q * (m + η) * (cL * Real.log (N : ℝ)) := by
        have h1 : q * (m + η) * cL = (1 - q * δ₁) * ((m + η) / (m - η)) := by
          simp only [cL]; field_simp [hq.ne']
        have h2 : q * (m + η) * cL ≤ 1 - q * δ₁ / 2 := h1.symm ▸ hratio_le
        nlinarith
      calc cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2))
          = (1 / 2 : ℝ) * Real.exp (-q * (m + η) + -(1 - q * δ₁ / 2) * Real.log (N : ℝ)) := by
            simp only [cExp, Real.rpow_def_of_pos hNpos, mul_comm (Real.log (N : ℝ)), Real.exp_add]
            ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (-q * (m + η) + -q * (m + η) * (cL * Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * Real.exp (-q * (m + η) * (LN N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have hqm : 0 < q * (m + η) := mul_pos hq (by linarith)
            nlinarith
    -- Complement bound (1 - p)^M ≤ exp(-M * p)
    let pN : ℝ := cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2))
    have hpN_nn : 0 ≤ pN := by positivity
    have hfail_le : (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ ≤
        ENNReal.ofReal (Real.exp (-pN)) := by
      have h1 : (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ ≤ ENNReal.ofReal (1 - pN) := by
        have htot : (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N)) +
            (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ = 1 := by
          rw [measure_add_measure_compl (hG_meas (LN N)), measure_univ]
        by_cases hp1 : pN ≤ 1
        · have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal pN + ENNReal.ofReal (1 - pN) := by
            rw [← ENNReal.ofReal_add hpN_nn (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
          have hle : ENNReal.ofReal pN + (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ ≤
              ENNReal.ofReal pN + ENNReal.ofReal (1 - pN) := by
            calc ENNReal.ofReal pN + (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ
                ≤ (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N)) +
                    (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ := add_le_add hp_ge le_rfl
              _ = 1 := htot
              _ = ENNReal.ofReal pN + ENNReal.ofReal (1 - pN) := h1eq
          exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
        · have hge1 : (1 : ℝ≥0∞) ≤ (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N)) := by
            calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
              _ ≤ ENNReal.ofReal pN := ENNReal.ofReal_le_ofReal (le_of_not_ge hp1)
              _ ≤ _ := hp_ge
          have h0 : (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ = 0 := by
            have hle1 : (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N)) ≤ 1 :=
              (measure_mono (Set.subset_univ _)).trans_eq measure_univ
            have hEq1 : (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N)) = 1 := le_antisymm hle1 hge1
            rw [hEq1] at htot
            have htot' : (1 : ℝ≥0∞) + (Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ = 1 + 0 := by
              simpa using htot
            exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp htot'
          rw [h0]; exact zero_le
      exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-pN)]))
    calc (Measure.pi (fun _ : Fin N => μ))
          {ω : Fin N → ℝ | ¬ (∃ a b : Fin N, N / 4 + 1 ≤ a.val ∧ a.val < b.val ∧ b.val < 3 * N / 8 ∧
            (N : ℝ) ^ (1 / q - δ₀) ≤ siteWeight ω a / siteWeight ω b)}
        ≤ (Measure.pi (fun _ : Fin N => μ)) _ := measure_mono hsub
      _ ≤ (Measure.pi (fun _ : Fin N => μ)) {ω | ¬ ∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)} +
          (Measure.pi (fun _ : Fin N => μ)) _ := measure_union_le _ _
      _ = ((Measure.pi (fun _ : Fin (LN N) => μ)) (G (LN N))ᶜ) ^ (MN N) := by
          rw [pi_ae_Icc hs N, zero_add]
          exact pi_disjoint_blocks N (LN N) (MN N) (N / 4 + 1) hfit (G (LN N))ᶜ (hG_meas (LN N)).compl
      _ ≤ (ENNReal.ofReal (Real.exp (-pN))) ^ (MN N) := pow_le_pow_left' hfail_le (MN N)
      _ = ENNReal.ofReal (Real.exp (-(MN N : ℝ) * pN)) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 2; ring
  -- Show (MN N) * (cExp * N^(-(1 - q*δ1/2))) → +∞, so exp(-...) → 0!
  have hM_inf : Tendsto (fun N : ℕ => (MN N : ℝ) * (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2)))) atTop atTop :=
    tendsto_blocks_mul_prob_atTop hcL_pos hcExp_pos hq hδ₁ hqδ₁
  have hexp_zero : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-(MN N : ℝ) * (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2)))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.exp (-((MN N : ℝ) * (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2)))))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hM_inf)
    have h2 : (fun N : ℕ => ENNReal.ofReal (Real.exp (-(MN N : ℝ) * (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2)))))) =
        (fun N : ℕ => ENNReal.ofReal (Real.exp (-((MN N : ℝ) * (cExp * (N : ℝ) ^ (-(1 - q * δ₁ / 2))))))) := by
      ext N; congr 2; ring
    rw [h2]
    simpa using ENNReal.tendsto_ofReal h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ => zero_le) hev_bound

-- Final Assembly: Proof of H3

theorem H3_proof : ∀ (μ : Measure ℝ) (α q : ℝ),
    IsProbabilityMeasure μ → 0 < α →
    (∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) →
    (∫ p, Real.log (rateRatio p) ∂μ) < 0 →
    0 < q → (∫ p, Real.rpow (rateRatio p) q ∂μ) = 1 →
    ∀ (k : ℕ → ℕ) (β : ℝ), (∀ᶠ N in atTop, 1 ≤ k N ∧ 2 * k N ≤ N) →
    Tendsto (fun N : ℕ => Real.log (k N) / Real.log N) atTop (𝓝 β) →
    ∀ ε : ℝ, 0 < ε →
    Tendsto (fun N : ℕ => (Measure.pi (fun _ : Fin N => μ))
      {ω | Real.log (mixingTime (k N) ω) / Real.log N ≤
        max 1 (max (1 / q) (β + 1 / (2 * q))) - ε}) atTop (𝓝 0) := by
  intro μ α q hμ hα hs hd hq hm k β hk hβ ε hε
  haveI := hμ
  have hαhalf : α < 1 / 2 := alpha_lt_half hα hs hd
  have h1a : 0 < 1 - α := by linarith
  have hdrift := prob_downhill_drift hα hs hd hq hm
  have htrap := prob_deep_trap hα hs hd hq hm (ε / 2) (by linarith)
  have hsum : Tendsto (fun N : ℕ =>
      (Measure.pi (fun _ : Fin N => μ))
        {ω : Fin N → ℝ | ¬ ((∀ i : Fin N, ω i ∈ Set.Icc α (1 - α)) ∧
          ∀ x y : Fin N, x.val ≤ 3 * N / 8 → N / 2 ≤ y.val →
            siteWeight ω x / siteWeight ω y ≤ (16 * (N : ℝ) ^ 2)⁻¹)} +
      (Measure.pi (fun _ : Fin N => μ))
        {ω : Fin N → ℝ | ¬ (∃ a b : Fin N, N / 4 + 1 ≤ a.val ∧ a.val < b.val ∧ b.val < 3 * N / 8 ∧
          (N : ℝ) ^ (1 / q - ε / 2) ≤ siteWeight ω a / siteWeight ω b)}) atTop (𝓝 0) := by
    simpa using hdrift.add htrap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log1 : ∀ᶠ N : ℕ in atTop, Real.log 8 / ε < Real.log (N : ℝ) :=
    hlog_inf.eventually_gt_atTop _
  have hev_log2 : ∀ᶠ N : ℕ in atTop, Real.log (4 * ((1 - α) / α)) / (ε / 2) < Real.log (N : ℝ) :=
    hlog_inf.eventually_gt_atTop _
  have hev_log3 : ∀ᶠ N : ℕ in atTop, Real.log 24 / (ε / 4) < Real.log (N : ℝ) :=
    hlog_inf.eventually_gt_atTop _
  have hev_β : ∀ᶠ N : ℕ in atTop, β - ε / 2 < Real.log (k N) / Real.log (N : ℝ) :=
    hβ.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hk, eventually_ge_atTop 32, hev_log1, hev_log2, hev_log3, hev_β] with
    N hkN hN hlog1 hlog2 hlog3 hβN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  by_contra hgood
  rw [Set.mem_union, not_or] at hgood
  simp only [Set.mem_setOf_eq, not_not] at hgood
  obtain ⟨⟨hI, hD⟩, ⟨a, b, ha4, hab, hb8, hWab⟩⟩ := hgood
  have hω01 : ∀ i : Fin N, 0 < ω i ∧ ω i < 1 := fun i =>
    ⟨(rateRatio_mem_bounds hα (hI i)).1, (rateRatio_mem_bounds hα (hI i)).2.1⟩
  have hpiB : ∑ η ∈ Finset.univ.filter (fun η : Configuration N (k N) => ∃ x ∈ η.val, x.val ≤ b.val),
      equilibrium ω η ≤ 1 / 8 :=
    equilibrium_left_le hω01 hkN.1 hkN.2 b (by omega)
      (fun x y hx hy => hD x y (by omega) hy)
  -- Bound 1: ballistic
  have htm1 : (N : ℝ) / 8 ≤ mixingTime (k N) ω := by
    have hb1 := mixingTime_ge_ballistic hω01 hkN.1 hkN.2
    have hk2R : (2 : ℝ) * (k N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN.2
    linarith
  have hlog_tm1 : 1 - ε < Real.log (mixingTime (k N) ω) / Real.log (N : ℝ) := by
    have htm_pos : 0 < mixingTime (k N) ω := lt_of_lt_of_le (by positivity) htm1
    have hle : Real.log ((N : ℝ) / 8) ≤ Real.log (mixingTime (k N) ω) :=
      Real.log_le_log (by positivity) htm1
    rw [Real.log_div hNpos.ne' (by norm_num)] at hle
    rw [lt_div_iff₀ hlogN]
    have h1 : Real.log 8 < Real.log (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlog1
    linarith
  -- Bound 2: single-trap bottleneck
  have hpiA : ∑ η ∈ Finset.univ.filter (fun η : Configuration N (k N) => ∃ x ∈ η.val, x.val < b.val),
      equilibrium ω η ≤ 1 / 2 := by
    have hsubA : Finset.univ.filter (fun η : Configuration N (k N) => ∃ x ∈ η.val, x.val < b.val) ⊆
        Finset.univ.filter (fun η : Configuration N (k N) => ∃ x ∈ η.val, x.val ≤ b.val) := by
      intro η hη
      obtain ⟨x, hx, hlt⟩ := (Finset.mem_filter.mp hη).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx, hlt.le⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubA fun η _ _ => (equilibrium_pos hω01 η).le).trans
      (by linarith)
  have htm2 : (1 / (4 * ((1 - α) / α))) * (N : ℝ) ^ (1 / q - ε / 2) ≤ mixingTime (k N) ω := by
    have hb2 := mixingTime_ge_bottleneck hω01 hkN.1 (by omega) a b hab hpiA
    let bPrev : Fin N := ⟨b.val - 1, by omega⟩
    have hbPrev_step := siteWeight_step (ω := ω) bPrev (by simp [bPrev]; omega)
    have hbeq : (⟨bPrev.val + 1, by simp [bPrev]; omega⟩ : Fin N) = b := Fin.ext (by simp [bPrev]; omega)
    rw [hbeq] at hbPrev_step
    have hratio_bp : (α / (1 - α)) * (siteWeight ω a / siteWeight ω b) ≤
        siteWeight ω a / siteWeight ω bPrev := by
      have hswp : 0 < siteWeight ω bPrev := siteWeight_pos hω01 bPrev
      have hswb : 0 < siteWeight ω b := siteWeight_pos hω01 b
      have hswa : 0 < siteWeight ω a := siteWeight_pos hω01 a
      have hstep_le : ω bPrev / (1 - ω b) ≥ α / (1 - α) := by
        rw [ge_iff_le, div_le_div_iff₀ h1a (by linarith [(hI b).2])]
        nlinarith [(hI bPrev).1, (hI b).1]
      have heq : siteWeight ω a / siteWeight ω bPrev =
          (ω bPrev / (1 - ω b)) * (siteWeight ω a / siteWeight ω b) := by
        rw [hbPrev_step]
        have h1 : ω bPrev ≠ 0 := (hω01 bPrev).1.ne'
        have h2 : 1 - ω b ≠ 0 := (sub_pos.mpr (hω01 b).2).ne'
        field_simp [hswp.ne', h1, h2]
      rw [heq]
      exact mul_le_mul_of_nonneg_right hstep_le (div_pos hswa hswb).le
    calc (1 / (4 * ((1 - α) / α))) * (N : ℝ) ^ (1 / q - ε / 2)
        = (1 / 4 : ℝ) * ((α / (1 - α)) * (N : ℝ) ^ (1 / q - ε / 2)) := by
          field_simp [hα.ne', h1a.ne']
      _ ≤ (1 / 4 : ℝ) * ((α / (1 - α)) * (siteWeight ω a / siteWeight ω b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWab (div_pos hα h1a).le) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * (siteWeight ω a / siteWeight ω bPrev) :=
          mul_le_mul_of_nonneg_left hratio_bp (by norm_num)
      _ ≤ mixingTime (k N) ω := hb2
  have hlog_tm2 : 1 / q - ε < Real.log (mixingTime (k N) ω) / Real.log (N : ℝ) := by
    have hcpos : 0 < 4 * ((1 - α) / α) := by positivity
    have hpowpos : 0 < (N : ℝ) ^ (1 / q - ε / 2) := Real.rpow_pos_of_pos hNpos _
    have hle : Real.log ((1 / (4 * ((1 - α) / α))) * (N : ℝ) ^ (1 / q - ε / 2)) ≤
        Real.log (mixingTime (k N) ω) :=
      Real.log_le_log (mul_pos (div_pos one_pos hcpos) hpowpos) htm2
    rw [Real.log_mul (div_pos one_pos hcpos).ne' hpowpos.ne', one_div, Real.log_inv,
      Real.log_rpow hNpos] at hle
    rw [lt_div_iff₀ hlogN]
    have h1 : Real.log (4 * ((1 - α) / α)) < Real.log (N : ℝ) * (ε / 2) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hlog2
    linarith
  -- Bound 3: multi-particle flux
  have htm3 : ((k N : ℝ) / 24) * (N : ℝ) ^ ((1 / q - ε / 2) / 2) ≤ mixingTime (k N) ω := by
    have hb3 := mixingTime_ge_flux hω01 hkN.1 hkN.2 a b (by omega) hab (by omega) hpiB
    have hsq : (N : ℝ) ^ ((1 / q - ε / 2) / 2) ≤ Real.sqrt (siteWeight ω a / siteWeight ω b) := by
      rw [Real.sqrt_eq_rpow]
      calc (N : ℝ) ^ ((1 / q - ε / 2) / 2)
          = ((N : ℝ) ^ (1 / q - ε / 2)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
        _ ≤ (siteWeight ω a / siteWeight ω b) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hWab (by norm_num)
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hb3
  have hlog_tm3 : β + 1 / (2 * q) - ε < Real.log (mixingTime (k N) ω) / Real.log (N : ℝ) := by
    have hkpos : (0 : ℝ) < (k N : ℝ) := by exact_mod_cast hkN.1
    have hpowpos : 0 < (N : ℝ) ^ ((1 / q - ε / 2) / 2) := Real.rpow_pos_of_pos hNpos _
    have hle : Real.log (((k N : ℝ) / 24) * (N : ℝ) ^ ((1 / q - ε / 2) / 2)) ≤
        Real.log (mixingTime (k N) ω) :=
      Real.log_le_log (mul_pos (div_pos hkpos (by norm_num)) hpowpos) htm3
    rw [Real.log_mul (div_pos hkpos (by norm_num)).ne' hpowpos.ne',
      Real.log_div hkpos.ne' (by norm_num), Real.log_rpow hNpos] at hle
    have h1 : Real.log 24 < Real.log (N : ℝ) * (ε / 4) :=
      (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 4)).mp hlog3
    have h2 : (β - ε / 2) * Real.log (N : ℝ) < Real.log (k N) := (lt_div_iff₀ hlogN).mp hβN
    have h3 : (1 / q - ε / 2) / 2 = 1 / (2 * q) - ε / 4 := by ring
    rw [h3] at hle
    rw [lt_div_iff₀ hlogN]
    linarith
  -- Combine all three bounds against hω
  change Real.log (mixingTime (k N) ω) / Real.log (N : ℝ) ≤
    max 1 (max (1 / q) (β + 1 / (2 * q))) - ε at hω
  have hmax : max 1 (max (1 / q) (β + 1 / (2 * q))) - ε <
      Real.log (mixingTime (k N) ω) / Real.log (N : ℝ) := by
    rw [sub_lt_iff_lt_add, max_lt_iff, max_lt_iff]
    exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩
  linarith

end Probability

end OMA.P_arxiv_2102_02606_R1_H3

theorem OMA.solution : OMA.R_arxiv_2102_02606_R1.H3 :=
  OMA.P_arxiv_2102_02606_R1_H3.H3_proof
