import OMAStatements.S_arxiv_2506_17118
import Mathlib
open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal NNReal Classical

/-!
Outline. Write e(n,k) for the mean of the largest k by k block sum.
Parts C, D, E, F: for a finite Gaussian family with a transitive symmetry the expected maximum is a
concave function of the covariance. This is the case without external field of the proposition on
concavity in the covariance in Boursier, Chen, Ho, Issa, Mourrat, arXiv 2610.18744; the proof here
replaces the Gaussian variables by sums of signs, so that the weighted Poincare inequality is a finite
statement, and passes to the limit.
Part B: a Km by Km matrix is the average over cyclic shifts of block-decoupled ones, so concavity gives
K^(3/2) e(m,j) at most e(Km,Kj).
Part A: this inequality forces e(n,k_n) / n^(3/2) to converge; concentration and positivity finish.
-/

namespace L2S

abbrev Sl (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

/-- largest k by k block sum -/
noncomputable def msum (n k : ℕ) (A : GaussianMatrix n) : ℝ :=
  ⨆ p : Sl n k × Sl n k, ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, A (i, j)

noncomputable def em (n k : ℕ) : ℝ := ∫ A, msum n k A ∂standardLaw n

def BlockIneq : Prop := ∀ K m j : ℕ, 0 < K → j ≤ m →
  (K : ℝ) * Real.sqrt K * em m j ≤ em (K * m) (K * j)

noncomputable def gmax {I J : Type} [Fintype J] (v : I → J → ℝ) (a : J → ℝ) : ℝ :=
  ∫ z, (⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j)
    ∂(Measure.pi fun _ : J => gaussianReal 0 1)

def ConcIneq : Prop := ∀ (I J : Type) [Fintype I] [Nonempty I] [Fintype J]
  (v : I → J → ℝ) (G : Set (Equiv.Perm I × Equiv.Perm J)),
  (∀ g ∈ G, ∀ i j, v (g.1 i) (g.2 j) = v i j) → (∀ i i', ∃ g ∈ G, g.1 i = i') →
  ConcaveOn ℝ {a : J → ℝ | (∀ j, 0 ≤ a j) ∧ ∀ g ∈ G, ∀ j, a (g.2 j) = a j} (gmax v)

noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

noncomputable def qw {κ I : Type} (w : I → ℝ) (a : κ → I → ℝ) (s : Finset κ)
    (e : κ → Bool) (i : I) : ℝ := w i * ∏ k ∈ s, (1 + sg (e k) * a k i)

noncomputable def pr {κ I : Type} [Fintype I] (w : I → ℝ) (a : κ → I → ℝ) (s : Finset κ)
    (e : κ → Bool) (i : I) : ℝ := qw w a s e i / ∑ i', qw w a s e i'

noncomputable def vr {I : Type} [Fintype I] (p u : I → ℝ) : ℝ :=
  ∑ i, p i * u i ^ 2 - (∑ i, p i * u i) ^ 2

noncomputable def dk {κ I : Type} (k : κ) (F : (κ → Bool) → I → ℝ)
    (e : κ → Bool) (i : I) : ℝ :=
  (F (Function.update e k true) i - F (Function.update e k false) i) / 2

def CubePoincare : Prop := ∀ A η : ℝ, 0 < A → 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ (κ I : Type) [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ) (δ : ℝ),
    0 < δ → δ ≤ δ₀ → (Fintype.card κ : ℝ) * δ ^ 2 ≤ A → (∀ i, 0 < w i) →
    (∀ k i, |a k i| ≤ δ) → ∀ F : (κ → Bool) → I → ℝ, ∃ c : I → ℝ,
      ∑ e : κ → Bool, vr (pr w a Finset.univ e) (fun i => F e i + c i) ≤
        (1 + η) * ∑ k, ∑ e : κ → Bool, vr (pr w a (Finset.univ.erase k) e) (dk k F e)

noncomputable def lse {I J : Type} [Fintype I] [Fintype J] (v : I → J → ℝ) (a z : J → ℝ) : ℝ :=
  Real.log (∑ i, Real.exp (∑ j, Real.sqrt (a j) * v i j * z j))

noncomputable def cubeF {I J : Type} [Fintype I] [Fintype J] (n : ℕ) (v : I → J → ℝ)
    (a : J → ℝ) : ℝ :=
  (∑ e : J × Fin n → Bool, lse v a (fun j => (Real.sqrt n)⁻¹ * ∑ k, sg (e (j, k)))) /
    2 ^ (Fintype.card J * n)

def CubeConc : Prop := ∀ (I J : Type) [Fintype I] [Nonempty I] [Fintype J]
  (v : I → J → ℝ) (G : Set (Equiv.Perm I × Equiv.Perm J)),
  (∀ g ∈ G, ∀ i j, v (g.1 i) (g.2 j) = v i j) → (∀ i i', ∃ g ∈ G, g.1 i = i') →
  ∀ a₀ a₁ : J → ℝ, (∀ j, 0 < a₀ j) → (∀ j, 0 < a₁ j) →
  (∀ g ∈ G, ∀ j, a₀ (g.2 j) = a₀ j) → (∀ g ∈ G, ∀ j, a₁ (g.2 j) = a₁ j) →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    (1 - s) * cubeF n v a₀ + s * cubeF n v a₁ - η ≤
      cubeF n v (fun j => (1 - s) * a₀ j + s * a₁ j)

def CubeLimit : Prop := ∀ (I J : Type) [Fintype I] [Nonempty I] [Fintype J]
  (v : I → J → ℝ) (a : J → ℝ), Tendsto (fun n => cubeF n v a) atTop
    (𝓝 (∫ z, lse v a z ∂(Measure.pi fun _ : J => gaussianReal 0 1)))


noncomputable def c_cv {I : Type} [Fintype I] (p f g : I → ℝ) : ℝ :=
  ∑ i, p i * f i * g i - (∑ i, p i * f i) * ∑ i, p i * g i

lemma c_vr_eq {I : Type} [Fintype I] (p f : I → ℝ) : vr p f = c_cv p f f := by
  unfold vr c_cv
  rw [sq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma c_cv_comm {I : Type} [Fintype I] (p f g : I → ℝ) : c_cv p f g = c_cv p g f := by
  unfold c_cv
  rw [mul_comm (∑ i, p i * f i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma c_cv_double {I : Type} [Fintype I] (p f g : I → ℝ) (hp : ∑ i, p i = 1) :
    c_cv p f g = (1 / 2) * ∑ i, ∑ j, p i * p j * ((f i - f j) * (g i - g j)) := by
  have h : ∀ i j, p i * p j * ((f i - f j) * (g i - g j)) =
      (p i * f i * g i) * p j - (p i * f i) * (p j * g j) - (p i * g i) * (p j * f j)
        + p i * (p j * f j * g j) := fun i j => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hp]
  unfold c_cv
  ring

lemma c_cv_self_nonneg {I : Type} [Fintype I] (p f : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) : 0 ≤ c_cv p f f := by
  rw [c_cv_double p f f hp]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (mul_nonneg (h0 i) (h0 j)) (mul_self_nonneg _)

lemma c_key {I : Type} [Fintype I] (p f g : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (t : I → I → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (ht : ∀ i j, |t i j| ≤ ε) :
    |(1 / 2) * ∑ i, ∑ j, p i * p j * t i j * ((f i - f j) * (g i - g j))| ≤
      ε * (√(c_cv p f f) * √(c_cv p g g)) := by
  have e1 : ∀ u : I → ℝ, c_cv p u u =
      ∑ x : I × I, (√(p x.1 * p x.2 / 2) * |u x.1 - u x.2|) ^ 2 := by
    intro u
    rw [c_cv_double p u u hp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (h0 i) (h0 j)) (by norm_num)), sq_abs]
    ring
  have e2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I × I))
    (fun x => √(p x.1 * p x.2 / 2) * |f x.1 - f x.2|)
    (fun x => √(p x.1 * p x.2 / 2) * |g x.1 - g x.2|)
  rw [← e1 f, ← e1 g] at e2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e2 hε)
  rw [Finset.mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hpp : 0 ≤ p i * p j / 2 := div_nonneg (mul_nonneg (h0 i) (h0 j)) (by norm_num)
  have e3 : √(p i * p j / 2) * |f i - f j| * (√(p i * p j / 2) * |g i - g j|) =
      (p i * p j / 2) * (|f i - f j| * |g i - g j|) := by
    nth_rewrite 3 [← Real.mul_self_sqrt hpp]
    ring
  simp only [e3]
  have e4 : 1 / 2 * (p i * p j * t i j * ((f i - f j) * (g i - g j))) =
      t i j * ((p i * p j / 2) * ((f i - f j) * (g i - g j))) := by ring
  rw [e4, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpp]
  exact mul_le_mul_of_nonneg_right (ht i j) (mul_nonneg hpp (by positivity))

lemma c_cs {I : Type} [Fintype I] (p f g : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) : |c_cv p f g| ≤ √(c_cv p f f) * √(c_cv p g g) := by
  have h := c_key p f g h0 hp (fun _ _ => 1) 1 zero_le_one (fun _ _ => by simp)
  simp only [mul_one, one_mul] at h
  rwa [← c_cv_double p f g hp] at h

lemma c_cmp {I : Type} [Fintype I] (p q r f g : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (hr : ∀ i, q i = p i * r i) (ε : ℝ) (hε : 0 ≤ ε)
    (ht : ∀ i j, |r i * r j - 1| ≤ ε) :
    |c_cv q f g - c_cv p f g| ≤ ε * (√(c_cv p f f) * √(c_cv p g g)) := by
  have h := c_key p f g h0 hp (fun i j => r i * r j - 1) ε hε ht
  convert h using 2
  rw [c_cv_double q f g hq, c_cv_double p f g hp, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr i, hr j]
  ring

lemma c_var_le {I : Type} [Fintype I] (p f : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (δ : ℝ) (hf : ∀ i, |f i| ≤ δ) : c_cv p f f ≤ δ ^ 2 := by
  have h1 : ∑ i, p i * f i * f i ≤ ∑ i, p i * δ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (h0 i)
    rw [← sq]
    exact sq_le_sq' (abs_le.1 (hf i)).1 (abs_le.1 (hf i)).2
  rw [← Finset.sum_mul, hp, one_mul] at h1
  unfold c_cv
  nlinarith [mul_self_nonneg (∑ i, p i * f i)]

lemma c_cv_shift {I : Type} [Fintype I] (p f g : I → ℝ) (hp : ∑ i, p i = 1) (b : ℝ) :
    c_cv p (fun i => f i + b) (fun i => g i + b) = c_cv p f g := by
  rw [c_cv_double _ _ _ hp, c_cv_double _ _ _ hp]
  simp only [add_sub_add_right_eq_sub]

lemma c_cv_zero {I : Type} [Fintype I] (p f : I → ℝ) (h0 : ∀ i, 0 < p i)
    (hp : ∑ i, p i = 1) (h : c_cv p f f = 0) (i j : I) : f i = f j := by
  rw [c_cv_double p f f hp] at h
  have h1 : ∑ i, ∑ j, p i * p j * ((f i - f j) * (f i - f j)) = 0 := by linarith
  have h2 : ∀ i j, 0 ≤ p i * p j * ((f i - f j) * (f i - f j)) := fun i j =>
    mul_nonneg (mul_nonneg (h0 i).le (h0 j).le) (mul_self_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => h2 i j] at h1
  have h3 := h1 i (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => h2 i j] at h3
  have h4 := h3 j (Finset.mem_univ _)
  have h5 := (mul_eq_zero.1 h4).resolve_left (mul_pos (h0 i) (h0 j)).ne'
  have h6 := mul_self_eq_zero.1 h5
  linarith

lemma c_swap4 {κ I : Type} [Fintype κ] [Fintype I] (g : κ → κ → I → I → ℝ) :
    ∑ k, ∑ l, ∑ i, ∑ j, g k l i j = ∑ i, ∑ j, ∑ k, ∑ l, g k l i j := by
  calc ∑ k, ∑ l, ∑ i, ∑ j, g k l i j = ∑ k, ∑ i, ∑ l, ∑ j, g k l i j :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, g k l i j := Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, g k l i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, g k l i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- the sum of the `T` integrands over all pairs is nonnegative -/
lemma c_psd {κ I : Type} [Fintype κ] [Fintype I] (p : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (α X : κ → I → ℝ) :
    0 ≤ ∑ k, ∑ l, (c_cv p (α k) (α l) * c_cv p (X k) (X l) +
      c_cv p (X k) (α l) * c_cv p (X l) (α k)) := by
  have hc : ∀ f g : I → ℝ, c_cv p f g =
      ∑ i, p i * ((f i - ∑ j, p j * f j) * (g i - ∑ j, p j * g j)) := by
    intro f g
    have h : ∀ i, p i * ((f i - ∑ j, p j * f j) * (g i - ∑ j, p j * g j)) =
        p i * f i * g i - (∑ j, p j * f j) * (p i * g i) - (∑ j, p j * g j) * (p i * f i)
          + p i * ((∑ j, p j * f j) * ∑ j, p j * g j) := fun i => by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp]
    unfold c_cv
    ring
  set A : κ → I → ℝ := fun k i => α k i - ∑ j, p j * α k j with hA
  set B : κ → I → ℝ := fun k i => X k i - ∑ j, p j * X k j with hB
  have h1 : ∀ k l, c_cv p (α k) (α l) * c_cv p (X k) (X l) +
      c_cv p (X k) (α l) * c_cv p (X l) (α k) =
      ∑ i, ∑ j, p i * p j * ((A k i * A l i) * (B k j * B l j) +
        (B k i * A l i) * (B l j * A k j)) := by
    intro k l
    rw [hc, hc, hc, hc, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hA, hB]
    ring
  have h2 : ∑ k, ∑ l, (c_cv p (α k) (α l) * c_cv p (X k) (X l) +
      c_cv p (X k) (α l) * c_cv p (X l) (α k)) =
      ∑ i, ∑ j, p i * p j * ((∑ k, A k i * B k j) * (∑ l, A l i * B l j) +
        (∑ k, B k i * A k j) * (∑ l, A l i * B l j)) := by
    simp_rw [h1]
    rw [c_swap4]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h2]
  set S : I → I → ℝ := fun i j => ∑ k, A k i * B k j with hS
  have h3 : ∀ i j, p i * p j * ((∑ k, A k i * B k j) * (∑ l, A l i * B l j) +
        (∑ k, B k i * A k j) * (∑ l, A l i * B l j)) =
        p i * p j * (S i j * S i j + S j i * S i j) := by
    intro i j
    have : ∑ k, B k i * A k j = S j i := Finset.sum_congr rfl fun k _ => by ring
    rw [this]
  simp_rw [h3]
  have h4 : ∑ i, ∑ j, p i * p j * (S i j * S i j + S j i * S i j) =
      ∑ i, ∑ j, p i * p j * (S j i * S j i + S j i * S i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h5 : 0 ≤ ∑ i, ∑ j, p i * p j * (S i j * S i j + S j i * S i j) +
      ∑ i, ∑ j, p i * p j * (S j i * S j i + S j i * S i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun j _ => ?_
    have : p i * p j * (S i j * S i j + S j i * S i j) +
      p i * p j * (S j i * S j i + S j i * S i j) = p i * p j * (S i j + S j i) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg (h0 i) (h0 j)) (sq_nonneg _)
  linarith

lemma c_pair_id {I : Type} [Fintype I] (p0 α β X Y : I → ℝ) (hp : ∑ i, p0 i = 1)
    (h0 : ∀ i, p0 i ≠ 0) (hα : ∀ i, 1 + α i ≠ 0) (hβ : ∀ i, 1 + β i ≠ 0) (ma mb Z : ℝ)
    (hma : ma = ∑ i, p0 i * α i) (hmb : mb = ∑ i, p0 i * β i)
    (hZ : Z = ∑ i, p0 i * ((1 + α i) * (1 + β i)))
    (h1 : 1 + ma ≠ 0) (h2 : 1 + mb ≠ 0) (h3 : Z ≠ 0) (p1 p2 p : I → ℝ)
    (e1 : ∀ i, p1 i = p0 i * (1 + β i) / (1 + mb))
    (e2 : ∀ i, p2 i = p0 i * (1 + α i) / (1 + ma))
    (e3 : ∀ i, p i = p0 i * ((1 + α i) * (1 + β i)) / Z) :
    ∑ i, (p1 i * (X i - ∑ j, p1 j * X j)) * (p2 i * (Y i - ∑ j, p2 j * Y j)) / p i =
      (1 + c_cv p0 α β * ((1 + ma) * (1 + mb))⁻¹) *
        (c_cv p0 X Y + c_cv p0 X β * c_cv p0 Y α * ((1 + ma) * (1 + mb))⁻¹) := by
  have hZ' : Z = (1 + ma) * (1 + mb) + c_cv p0 α β := by
    have h : ∀ i, p0 i * ((1 + α i) * (1 + β i)) =
      p0 i + p0 i * α i + p0 i * β i + p0 i * α i * β i := fun i => by ring
    rw [hZ]
    simp_rw [h, Finset.sum_add_distrib, hp]
    unfold c_cv
    rw [← hma, ← hmb]
    ring
  have hx : ∑ j, p1 j * X j = ∑ j, p0 j * X j + c_cv p0 X β / (1 + mb) := by
    have h : ∀ j, p1 j * X j = (p0 j * X j + p0 j * X j * β j) / (1 + mb) := fun j => by
      rw [e1 j]; ring
    simp_rw [h, ← Finset.sum_div, Finset.sum_add_distrib]
    unfold c_cv
    rw [← hmb]
    field_simp
    ring
  have hy : ∑ j, p2 j * Y j = ∑ j, p0 j * Y j + c_cv p0 Y α / (1 + ma) := by
    have h : ∀ j, p2 j * Y j = (p0 j * Y j + p0 j * Y j * α j) / (1 + ma) := fun j => by
      rw [e2 j]; ring
    simp_rw [h, ← Finset.sum_div, Finset.sum_add_distrib]
    unfold c_cv
    rw [← hma]
    field_simp
    ring
  rw [hx, hy]
  set x := ∑ j, p0 j * X j with hxd
  set y := ∑ j, p0 j * Y j with hyd
  set k1 := c_cv p0 X β / (1 + mb) with hk1
  set k2 := c_cv p0 Y α / (1 + ma) with hk2
  have h4 : ∀ i, (p1 i * (X i - (x + k1))) * (p2 i * (Y i - (y + k2))) / p i =
      Z / ((1 + ma) * (1 + mb)) * (p0 i * X i * Y i - (x + k1) * (p0 i * Y i)
        - (y + k2) * (p0 i * X i) + p0 i * ((x + k1) * (y + k2))) := by
    intro i
    rw [e1, e2, e3]
    have := h0 i
    have := hα i
    have := hβ i
    field_simp
    ring
  simp_rw [h4, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hp]
  rw [← hxd, ← hyd]
  have h5 : ∑ i, p0 i * X i * Y i = c_cv p0 X Y + x * y := by
    unfold c_cv
    rw [← hxd, ← hyd]
    ring
  rw [h5, hZ', hk1, hk2]
  field_simp
  ring

lemma c_abs2 {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- the scalar inequality of the pair lemma -/
lemma c_real (δ S T u A B C D A' B' C' D' : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hu : |u - 1| ≤ 3 * δ)
    (hA : |A| ≤ δ * S) (hB : |B| ≤ δ * T) (hC : |C| ≤ δ * δ) (hD : |D| ≤ S * T)
    (hA' : |A' - A| ≤ 11 * δ * (δ * S)) (hB' : |B' - B| ≤ 11 * δ * (δ * T))
    (hC' : |C' - C| ≤ 11 * δ * (δ * δ)) (hD' : |D' - D| ≤ 11 * δ * (S * T)) :
    D + C' * D' + A' * B' - 60 * δ ^ 3 * (S * T) ≤ (1 + C * u) * (D + A * B * u) := by
  have hu2 : |u| ≤ 2 := by
    rw [abs_le] at hu ⊢
    constructor <;> linarith [hu.1, hu.2]
  have hST : 0 ≤ S * T := mul_nonneg hS hT
  have t1 := abs_le.1 (c_abs2 (c_abs2 hC hD) hu)
  have t2 := abs_le.1 (c_abs2 (c_abs2 hA hB) hu)
  have t3 := abs_le.1 (c_abs2 (c_abs2 hC (c_abs2 hA hB)) (c_abs2 hu2 hu2))
  have t4 := abs_le.1 (c_abs2 hC' hD)
  have t5 := abs_le.1 (c_abs2 hC hD')
  have t6 := abs_le.1 (c_abs2 hC' hD')
  have t7 := abs_le.1 (c_abs2 hA' hB)
  have t8 := abs_le.1 (c_abs2 hA hB')
  have t9 := abs_le.1 (c_abs2 hA' hB')
  have hd4 : δ ^ 4 * (S * T) ≤ 1 / 100 * (δ ^ 3 * (S * T)) := by
    have : 0 ≤ δ ^ 3 * (S * T) := by positivity
    nlinarith
  have hd3 : 0 ≤ δ ^ 3 * (S * T) := by positivity
  nlinarith [t1.1, t2.1, t3.1, t4.2, t5.2, t6.2, t7.2, t8.2, t9.2]

lemma c_rr {x y c : ℝ} (hx : |x - 1| ≤ c) (hy : |y - 1| ≤ c) : |x * y - 1| ≤ 2 * c + c ^ 2 := by
  have h : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by ring
  have h1 := abs_le.1 (c_abs2 hx hy)
  have h2 := abs_le.1 hx
  have h3 := abs_le.1 hy
  rw [h, abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma c_avg {I : Type} [Fintype I] (p r : I → ℝ) (h0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (lo hi : ℝ) (h1 : ∀ i, lo ≤ r i) (h2 : ∀ i, r i ≤ hi) :
    lo ≤ ∑ i, p i * r i ∧ ∑ i, p i * r i ≤ hi := by
  constructor
  · calc lo = ∑ i, p i * lo := by rw [← Finset.sum_mul, hp, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (h0 i)
  · calc ∑ i, p i * r i ≤ ∑ i, p i * hi :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (h0 i)
      _ = hi := by rw [← Finset.sum_mul, hp, one_mul]

lemma c_tcmp {I : Type} [Fintype I] (p q r f g : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (lo hi c : ℝ) (hlo : 0 < lo) (h1 : ∀ i, lo ≤ r i) (h2 : ∀ i, r i ≤ hi)
    (hc : 0 ≤ c) (hh : hi ≤ (1 + c) * lo) (hq : ∀ i, q i = p i * r i / ∑ j, p j * r j) :
    |c_cv q f g - c_cv p f g| ≤ (2 * c + c ^ 2) * (√(c_cv p f f) * √(c_cv p g g)) := by
  obtain ⟨hM1, hM2⟩ := c_avg p r h0 hp lo hi h1 h2
  set M := ∑ j, p j * r j with hM
  have hMp : 0 < M := hlo.trans_le hM1
  refine c_cmp p q (fun i => r i / M) f g h0 hp ?_ (fun i => by rw [hq i]; ring) _
    (by positivity) (fun i j => ?_)
  · simp_rw [hq, ← Finset.sum_div, ← hM]
    exact div_self hMp.ne'
  · have h : ∀ i, |r i / M - 1| ≤ c := by
      intro i
      rw [div_sub_one hMp.ne', abs_div, abs_of_pos hMp, div_le_iff₀ hMp, abs_le]
      constructor <;> nlinarith [h1 i, h2 i, mul_le_mul_of_nonneg_left hM1 hc]
    exact c_rr (h i) (h j)

lemma c_half {I : Type} [Fintype I] (p q α f : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hα : ∀ i, |α i| ≤ δ)
    (hq : ∀ i, q i = p i * (1 + α i) / ∑ j, p j * (1 + α j)) :
    c_cv p f f ≤ 2 * c_cv q f f ∧ c_cv q f f ≤ 2 * c_cv p f f := by
  have h := c_tcmp p q (fun i => 1 + α i) f f h0 hp (1 - δ) (1 + δ) (3 * δ) (by linarith)
    (fun i => by linarith [(abs_le.1 (hα i)).1]) (fun i => by linarith [(abs_le.1 (hα i)).2])
    (by positivity) (by nlinarith) hq
  have hn := c_cv_self_nonneg p f h0 hp
  rw [Real.mul_self_sqrt hn] at h
  have h2 : (2 * (3 * δ) + (3 * δ) ^ 2) * c_cv p f f ≤ 1 / 2 * c_cv p f f :=
    mul_le_mul_of_nonneg_right (by nlinarith) hn
  have h3 := abs_le.1 (h.trans h2)
  constructor <;> linarith [h3.1, h3.2]

lemma c_sd {I : Type} [Fintype I] (p f : I → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (δ : ℝ) (hδ : 0 < δ) (hf : ∀ i, |f i| ≤ δ) : √(c_cv p f f) ≤ δ := by
  rw [Real.sqrt_le_left hδ.le]
  exact c_var_le p f h0 hp δ hf

lemma c_pair {I : Type} [Fintype I] (p0 α β X Y p1 p2 p : I → ℝ) (h0 : ∀ i, 0 < p0 i)
    (hp : ∑ i, p0 i = 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hα : ∀ i, |α i| ≤ δ)
    (hβ : ∀ i, |β i| ≤ δ)
    (e1 : ∀ i, p1 i = p0 i * (1 + β i) / ∑ j, p0 j * (1 + β j))
    (e2 : ∀ i, p2 i = p0 i * (1 + α i) / ∑ j, p0 j * (1 + α j))
    (e3 : ∀ i, p i = p0 i * ((1 + α i) * (1 + β i)) / ∑ j, p0 j * ((1 + α j) * (1 + β j))) :
    c_cv p0 X Y + (c_cv p α β * c_cv p X Y + c_cv p X β * c_cv p Y α)
      - 60 * δ ^ 3 * (c_cv p1 X X + c_cv p2 Y Y) ≤
    ∑ i, (p1 i * (X i - ∑ j, p1 j * X j)) * (p2 i * (Y i - ∑ j, p2 j * Y j)) / p i := by
  have h0' : ∀ i, 0 ≤ p0 i := fun i => (h0 i).le
  have a1 : ∀ i, 1 - δ ≤ 1 + α i := fun i => by linarith [(abs_le.1 (hα i)).1]
  have a2 : ∀ i, 1 + α i ≤ 1 + δ := fun i => by linarith [(abs_le.1 (hα i)).2]
  have b1 : ∀ i, 1 - δ ≤ 1 + β i := fun i => by linarith [(abs_le.1 (hβ i)).1]
  have b2 : ∀ i, 1 + β i ≤ 1 + δ := fun i => by linarith [(abs_le.1 (hβ i)).2]
  have c1 : ∀ i, (1 - δ) ^ 2 ≤ (1 + α i) * (1 + β i) := fun i => by
    rw [sq]; exact mul_le_mul (a1 i) (b1 i) (by linarith) (by linarith [a1 i])
  have c2 : ∀ i, (1 + α i) * (1 + β i) ≤ (1 + δ) ^ 2 := fun i => by
    rw [sq]; exact mul_le_mul (a2 i) (b2 i) (by linarith [b1 i]) (by linarith)
  have hlo : 0 < (1 - δ) ^ 2 := by have : 0 < 1 - δ := by linarith
                                   positivity
  have sα : ∑ j, p0 j * (1 + α j) = 1 + ∑ j, p0 j * α j := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hp]
  have sβ : ∑ j, p0 j * (1 + β j) = 1 + ∑ j, p0 j * β j := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_one, hp]
  have mα := c_avg p0 (fun i => 1 + α i) h0' hp _ _ a1 a2
  have mβ := c_avg p0 (fun i => 1 + β i) h0' hp _ _ b1 b2
  have mZ := c_avg p0 (fun i => (1 + α i) * (1 + β i)) h0' hp _ _ c1 c2
  have hX1 := (c_half p0 p1 β X h0' hp δ hδ hδ1 hβ e1).1
  have hY1 := (c_half p0 p2 α Y h0' hp δ hδ hδ1 hα e2).1
  rw [sα] at mα e2
  rw [sβ] at mβ e1
  rw [c_pair_id p0 α β X Y hp (fun i => (h0 i).ne') (fun i => by linarith [a1 i])
    (fun i => by linarith [b1 i]) _ _ _ rfl rfl rfl (by linarith [mα.1]) (by linarith [mβ.1])
    (by linarith [mZ.1]) p1 p2 p e1 e2 e3]
  set ma := ∑ j, p0 j * α j with hma
  set mb := ∑ j, p0 j * β j with hmb
  have hρ : 0 < (1 + ma) * (1 + mb) :=
    mul_pos (by linarith [mα.1]) (by linarith [mβ.1])
  have hd2 : δ ^ 2 ≤ δ / 100 := by nlinarith
  have hd3 : 0 < δ ^ 3 := by positivity
  have hu : |((1 + ma) * (1 + mb))⁻¹ - 1| ≤ 3 * δ := by
    have r1 : (1 - δ) ^ 2 ≤ (1 + ma) * (1 + mb) := by
      rw [sq]; exact mul_le_mul mα.1 mβ.1 (by linarith) (by linarith [mα.1])
    have r2 : (1 + ma) * (1 + mb) ≤ (1 + δ) ^ 2 := by
      rw [sq]; exact mul_le_mul mα.2 mβ.2 (by linarith [mβ.1]) (by linarith)
    have r3 : ((1 + ma) * (1 + mb))⁻¹ - 1 =
        (1 - (1 + ma) * (1 + mb)) / ((1 + ma) * (1 + mb)) := by
      rw [sub_div, one_div, div_self hρ.ne']
    rw [r3, abs_div, abs_of_pos hρ, div_le_iff₀ hρ, abs_le]
    have r4 := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ 3 * δ)
    constructor <;> nlinarith
  have hT := fun f g => c_tcmp p0 p (fun i => (1 + α i) * (1 + β i)) f g h0' hp _ _ (5 * δ)
    hlo c1 c2 (by positivity) (by nlinarith) e3
  have hε : 2 * (5 * δ) + (5 * δ) ^ 2 ≤ 11 * δ := by nlinarith
  have hsα := c_sd p0 α h0' hp δ hδ hα
  have hsβ := c_sd p0 β h0' hp δ hδ hβ
  set S := √(c_cv p0 X X) with hS
  set T := √(c_cv p0 Y Y) with hTd
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have k1 : S * √(c_cv p0 β β) ≤ δ * S := by nlinarith
  have k2 : T * √(c_cv p0 α α) ≤ δ * T := by nlinarith
  have k3 : √(c_cv p0 α α) * √(c_cv p0 β β) ≤ δ * δ :=
    mul_le_mul hsα hsβ (Real.sqrt_nonneg _) hδ.le
  have hε0 : 0 ≤ 11 * δ := by positivity
  have hm := c_real δ S T ((1 + ma) * (1 + mb))⁻¹ (c_cv p0 X β) (c_cv p0 Y α) (c_cv p0 α β)
    (c_cv p0 X Y) (c_cv p X β) (c_cv p Y α) (c_cv p α β) (c_cv p X Y) hδ hδ1 hS0 hT0 hu
    ((c_cs p0 X β h0' hp).trans k1) ((c_cs p0 Y α h0' hp).trans k2)
    ((c_cs p0 α β h0' hp).trans k3) (c_cs p0 X Y h0' hp)
    ((hT X β).trans (mul_le_mul hε k1 (by positivity) hε0))
    ((hT Y α).trans (mul_le_mul hε k2 (by positivity) hε0))
    ((hT α β).trans (mul_le_mul hε k3 (by positivity) hε0))
    ((hT X Y).trans (mul_le_mul_of_nonneg_right hε (by positivity)))
  have hS2 : S * S = c_cv p0 X X := Real.mul_self_sqrt (c_cv_self_nonneg p0 X h0' hp)
  have hT2 : T * T = c_cv p0 Y Y := Real.mul_self_sqrt (c_cv_self_nonneg p0 Y h0' hp)
  have hST : S * T ≤ c_cv p1 X X + c_cv p2 Y Y := by nlinarith [mul_self_nonneg (S - T)]
  have := mul_le_mul_of_nonneg_left hST (by positivity : 0 ≤ 60 * δ ^ 3)
  linarith

lemma c_diag {I : Type} [Fintype I] (p1 α X p : I → ℝ) (h0 : ∀ i, 0 < p1 i)
    (hp : ∑ i, p1 i = 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hα : ∀ i, |α i| ≤ δ)
    (e : ∀ i, p i = p1 i * (1 + α i) / ∑ j, p1 j * (1 + α j)) (hpp : ∑ i, p i = 1) :
    (c_cv p α α * c_cv p X X + c_cv p X α * c_cv p X α) + (1 - 3 * δ) * c_cv p1 X X ≤
    ∑ i, (p1 i * (X i - ∑ j, p1 j * X j)) * (p1 i * (X i - ∑ j, p1 j * X j)) / p i := by
  have h0' : ∀ i, 0 ≤ p1 i := fun i => (h0 i).le
  have a1 : ∀ i, 1 - δ ≤ 1 + α i := fun i => by linarith [(abs_le.1 (hα i)).1]
  have a2 : ∀ i, 1 + α i ≤ 1 + δ := fun i => by linarith [(abs_le.1 (hα i)).2]
  have mα := c_avg p1 (fun i => 1 + α i) h0' hp _ _ a1 a2
  have hhalf := (c_half p1 p α X h0' hp δ hδ hδ1 hα e).2
  set M := ∑ j, p1 j * (1 + α j) with hM
  have hMp : 0 < M := by linarith [mα.1]
  have hpn : ∀ i, 0 ≤ p i := fun i => by
    rw [e i]
    exact div_nonneg (mul_nonneg (h0' i) (by linarith [a1 i])) hMp.le
  have hXn := c_cv_self_nonneg p X hpn hpp
  have hX1 := c_cv_self_nonneg p1 X h0' hp
  have hα2 := c_var_le p α hpn hpp δ hα
  have hαn := c_cv_self_nonneg p α hpn hpp
  have hcs : c_cv p X α * c_cv p X α ≤ c_cv p α α * c_cv p X X := by
    have h := c_cs p X α hpn hpp
    have h2 := mul_self_le_mul_self (abs_nonneg _) h
    rw [abs_mul_abs_self] at h2
    calc _ ≤ _ := h2
      _ = (√(c_cv p α α) * √(c_cv p α α)) * (√(c_cv p X X) * √(c_cv p X X)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hαn, Real.mul_self_sqrt hXn]
  have hT : c_cv p α α * c_cv p X X ≤ δ ^ 2 * (2 * c_cv p1 X X) :=
    mul_le_mul hα2 hhalf hXn (by positivity)
  have hv : c_cv p1 X X = ∑ i, p1 i * (X i - ∑ j, p1 j * X j) ^ 2 := by
    have h : ∀ i, p1 i * (X i - ∑ j, p1 j * X j) ^ 2 = p1 i * X i * X i -
      2 * (∑ j, p1 j * X j) * (p1 i * X i) + p1 i * (∑ j, p1 j * X j) ^ 2 := fun i => by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp]
    unfold c_cv
    ring
  have hd : (1 - 2 * δ) * c_cv p1 X X ≤
      ∑ i, (p1 i * (X i - ∑ j, p1 j * X j)) * (p1 i * (X i - ∑ j, p1 j * X j)) / p i := by
    rw [hv, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : 0 < 1 + α i := by linarith [a1 i]
    have h : (p1 i * (X i - ∑ j, p1 j * X j)) * (p1 i * (X i - ∑ j, p1 j * X j)) / p i =
        (M / (1 + α i)) * (p1 i * (X i - ∑ j, p1 j * X j) ^ 2) := by
      rw [e i]
      have := (h0 i).ne'
      field_simp
    rw [h]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (h0' i) (sq_nonneg _))
    rw [le_div_iff₀ hi]
    nlinarith [a2 i, mα.1]
  nlinarith

lemma c_sg_sq (b : Bool) : sg b * sg b = 1 := by
  cases b <;> simp [sg]

lemma c_sg_abs (b : Bool) : |sg b| = 1 := by
  cases b <;> simp [sg]

lemma c_sg_mul_le {b : Bool} {x δ : ℝ} (h : |x| ≤ δ) : |sg b * x| ≤ δ := by
  rw [abs_mul, c_sg_abs, one_mul]
  exact h

lemma c_qw_pos {κ I : Type} (w : I → ℝ) (a : κ → I → ℝ) (hw : ∀ i, 0 < w i) (δ : ℝ)
    (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ) (s : Finset κ) (e : κ → Bool) (i : I) :
    0 < qw w a s e i := by
  refine mul_pos (hw i) (Finset.prod_pos fun k _ => ?_)
  have := (abs_le.1 (c_sg_mul_le (b := e k) (ha k i))).1
  linarith

lemma c_pr_pos {κ I : Type} [Fintype I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ) (s : Finset κ)
    (e : κ → Bool) (i : I) : 0 < pr w a s e i := by
  have : Nonempty I := ⟨i⟩
  exact div_pos (c_qw_pos w a hw δ hδ1 ha s e i)
    (Finset.sum_pos (fun j _ => c_qw_pos w a hw δ hδ1 ha s e j) Finset.univ_nonempty)

lemma c_pr_sum {κ I : Type} [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ) (s : Finset κ)
    (e : κ → Bool) : ∑ i, pr w a s e i = 1 := by
  unfold pr
  rw [← Finset.sum_div]
  exact div_self
    (Finset.sum_pos (fun j _ => c_qw_pos w a hw δ hδ1 ha s e j) Finset.univ_nonempty).ne'

lemma c_pr_tilt {κ I : Type} [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ)
    (s s' : Finset κ) (e : κ → Bool) (r : I → ℝ)
    (h : ∀ i, qw w a s' e i = qw w a s e i * r i) (i : I) :
    pr w a s' e i = pr w a s e i * r i / ∑ j, pr w a s e j * r j := by
  have hS : ∑ j, qw w a s e j ≠ 0 :=
    (Finset.sum_pos (fun j _ => c_qw_pos w a hw δ hδ1 ha s e j) Finset.univ_nonempty).ne'
  unfold pr
  simp_rw [h, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hS]

lemma c_qw_erase {κ I : Type} (w : I → ℝ) (a : κ → I → ℝ) (s : Finset κ) (k : κ)
    (hk : k ∈ s) (e : κ → Bool) (i : I) :
    qw w a s e i = qw w a (s.erase k) e i * (1 + sg (e k) * a k i) := by
  unfold qw
  rw [← Finset.mul_prod_erase s _ hk]
  ring

lemma c_pr_update {κ I : Type} [Fintype I] (w : I → ℝ) (a : κ → I → ℝ) (s : Finset κ) (k : κ)
    (hk : k ∉ s) (e : κ → Bool) (b : Bool) :
    pr w a s (Function.update e k b) = pr w a s e := by
  have h : ∀ i, qw w a s (Function.update e k b) i = qw w a s e i := by
    intro i
    unfold qw
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    have hlk : l ≠ k := fun h => hk (h ▸ hl)
    rw [Function.update_of_ne hlk]
  funext i
  unfold pr
  simp_rw [h]

lemma c_dk_update {κ I : Type} (k : κ) (F : (κ → Bool) → I → ℝ) (e : κ → Bool) (b : Bool) :
    dk k F (Function.update e k b) = dk k F e := by
  funext i
  unfold dk
  simp only [Function.update_idem]

lemma c_dk_comm {κ I : Type} (k l : κ) (hkl : k ≠ l) (F : (κ → Bool) → I → ℝ) (e : κ → Bool)
    (i : I) : dk k (dk l F) e i = dk l (dk k F) e i := by
  unfold dk
  simp only [Function.update_comm hkl]
  ring

/-- summation by parts on the cube -/
lemma c_sbp {κ : Type} [Fintype κ] (k : κ) (G : (κ → Bool) → ℝ) :
    ∑ e : κ → Bool, sg (e k) * G e =
      ∑ e : κ → Bool, (G (Function.update e k true) - G (Function.update e k false)) / 2 := by
  have hinv : Function.Involutive (fun e : κ → Bool => Function.update e k (!e k)) := by
    intro e
    simp
  have h1 : ∑ e : κ → Bool, sg (e k) * G e =
      ∑ e : κ → Bool, sg (!e k) * G (Function.update e k (!e k)) := by
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [Function.Involutive.coe_toPerm]
  have h2 : ∑ e : κ → Bool, sg (e k) * G e + ∑ e : κ → Bool, sg (!e k) *
      G (Function.update e k (!e k)) =
      2 * ∑ e : κ → Bool, (G (Function.update e k true) - G (Function.update e k false)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h3 : G e = G (Function.update e k (e k)) := by rw [Function.update_eq_self]
    rw [h3]
    cases e k <;> simp [sg] <;> ring
  linarith

lemma c_cv_sub_left {I : Type} [Fintype I] (p f f' g : I → ℝ) :
    (c_cv p f g - c_cv p f' g) / 2 = c_cv p (fun i => (f i - f' i) / 2) g := by
  unfold c_cv
  have h1 : ∑ i, p i * ((f i - f' i) / 2) * g i =
      (∑ i, p i * f i * g i - ∑ i, p i * f' i * g i) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, p i * ((f i - f' i) / 2) = (∑ i, p i * f i - ∑ i, p i * f' i) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]
  ring

/-- the off-diagonal leading term is a sum of variances of second differences -/
lemma c_off {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ)
    (P : (κ → Bool) → I → ℝ) (k l : κ) (hkl : k ≠ l) :
    0 ≤ ∑ e : κ → Bool, sg (e k) * (sg (e l) *
      c_cv (pr w a ((Finset.univ.erase k).erase l) e) (dk k P e) (dk l P e)) := by
  set s := (Finset.univ.erase k).erase l with hs
  have hks : k ∉ s := by simp [hs]
  have hls : l ∉ s := by simp [hs]
  have h1 : ∑ e : κ → Bool, sg (e k) * (sg (e l) *
      c_cv (pr w a s e) (dk k P e) (dk l P e)) =
      ∑ e : κ → Bool, sg (e l) * c_cv (pr w a s e) (dk k P e) (dk k (dk l P) e) := by
    rw [c_sbp k (fun e => sg (e l) * c_cv (pr w a s e) (dk k P e) (dk l P e))]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Function.update_of_ne hkl.symm, c_pr_update w a s k hks, c_dk_update]
    rw [← mul_sub, mul_div_assoc, c_cv_comm _ _ (dk l P _), c_cv_comm _ _ (dk l P _),
      c_cv_sub_left, c_cv_comm]
    rfl
  have h2 : ∑ e : κ → Bool, sg (e l) * c_cv (pr w a s e) (dk k P e) (dk k (dk l P) e) =
      ∑ e : κ → Bool, c_cv (pr w a s e) (dk l (dk k P) e) (dk l (dk k P) e) := by
    rw [c_sbp l (fun e => c_cv (pr w a s e) (dk k P e) (dk k (dk l P) e))]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h3 : ∀ e, dk k (dk l P) e = dk l (dk k P) e := fun e => by
      funext i
      exact c_dk_comm k l hkl P e i
    simp only [h3, c_pr_update w a s l hls, c_dk_update]
    rw [c_cv_sub_left]
    rfl
  rw [h1, h2]
  exact Finset.sum_nonneg fun e _ => c_cv_self_nonneg _ _
    (fun i => (c_pr_pos w a hw δ hδ1 ha s e i).le) (c_pr_sum w a hw δ hδ1 ha s e)

lemma c_const {κ : Type} [Fintype κ] (G : (κ → Bool) → ℝ)
    (h : ∀ k e, G (Function.update e k true) = G (Function.update e k false))
    (e e' : κ → Bool) : G e = G e' := by
  have h1 : ∀ k e b, G (Function.update e k b) = G e := by
    intro k e b
    have h3 : G e = G (Function.update e k (e k)) := by rw [Function.update_eq_self]
    rw [h3]
    have h4 := h k e
    cases b <;> cases e k <;> simp [h4]
  have h2 : ∀ s : Finset κ, G (s.piecewise e' e) = G e := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => rw [Finset.piecewise_insert, h1, ih]
  have h5 := h2 Finset.univ
  rw [Finset.piecewise_univ] at h5
  exact h5.symm

/-- abstract linear algebra: a coercivity bound on the range of `T` gives the inequality -/
lemma c_abs {E ι : Type} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (L : E →ₗ[ℝ] EuclideanSpace ℝ ι) (T : E →ₗ[ℝ] E) (D : E → E → ℝ) (r : ℝ) (hr : 0 < r)
    (h0 : ∀ P, 0 ≤ D P P) (h1 : ∀ P Q, D P Q = inner ℝ (L P) (L (T Q)))
    (hCS : ∀ P Q, D P Q ^ 2 ≤ D P P * D Q Q)
    (h2 : ∀ P, r * D P P ≤ inner ℝ (L (T P)) (L (T P))) (F : E) :
    ∃ H, D H H = 0 ∧ r * inner ℝ (L (F - H)) (L (F - H)) ≤ D F F := by
  obtain ⟨y, hy, z, hz, hyz⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range (L ∘ₗ T)) (L F)
  obtain ⟨P, rfl⟩ := hy
  have hz' : ∀ Q, inner ℝ z (L (T Q)) = 0 := fun Q => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hz _ ⟨Q, rfl⟩
  have hH : L (F - T P) = z := by
    rw [map_sub, hyz]
    simp
  refine ⟨F - T P, ?_, ?_⟩
  · rw [h1, hH]
    exact hz' _
  · rw [sub_sub_cancel]
    set V : ℝ := inner ℝ (L (T P)) (L (T P)) with hV
    have hV0 : 0 ≤ V := real_inner_self_nonneg
    have hFP : D F P = V := by
      rw [h1, hyz, inner_add_left, hz' P, add_zero]
      rfl
    have h3 := hCS F P
    rw [hFP] at h3
    have h4 := h2 P
    rw [← hV] at h4
    rcases hV0.eq_or_lt with h5 | h5
    · rw [← h5, mul_zero]
      exact h0 F
    · have h6 : D F F * (r * D P P) ≤ D F F * V := mul_le_mul_of_nonneg_left h4 (h0 F)
      have h7 : r * V * V ≤ D F F * V := by nlinarith
      exact le_of_mul_le_mul_right h7 h5

noncomputable def c_U {κ I : Type} [Fintype κ] [Fintype I] (w : I → ℝ) (a : κ → I → ℝ)
    (P : (κ → Bool) → I → ℝ) (k : κ) (e : κ → Bool) (i : I) : ℝ :=
  pr w a (Finset.univ.erase k) e i *
    (dk k P e i - ∑ j, pr w a (Finset.univ.erase k) e j * dk k P e j)

noncomputable def c_J {κ I : Type} [Fintype κ] [Fintype I] (w : I → ℝ) (a : κ → I → ℝ)
    (P : (κ → Bool) → I → ℝ) (e : κ → Bool) (i : I) : ℝ :=
  ∑ k, sg (e k) * c_U w a P k e i

noncomputable def c_T {κ I : Type} [Fintype κ] [Fintype I] (w : I → ℝ) (a : κ → I → ℝ) :
    ((κ → Bool) → I → ℝ) →ₗ[ℝ] ((κ → Bool) → I → ℝ) where
  toFun P := fun e i => c_J w a P e i / pr w a Finset.univ e i
  map_add' P Q := by
    have h : ∀ k e i, c_U w a (P + Q) k e i = c_U w a P k e i + c_U w a Q k e i := by
      intro k e i
      have h1 : ∀ j, dk k (P + Q) e j = dk k P e j + dk k Q e j := fun j => by
        simp only [dk, Pi.add_apply]
        ring
      unfold c_U
      simp_rw [h1, mul_add, Finset.sum_add_distrib]
      ring
    funext e i
    simp only [c_J, h, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c P := by
    have h : ∀ k e i, c_U w a (c • P) k e i = c * c_U w a P k e i := by
      intro k e i
      have h1 : ∀ j, dk k (c • P) e j = c * dk k P e j := fun j => by
        simp only [dk, Pi.smul_apply, smul_eq_mul]
        ring
      unfold c_U
      simp_rw [h1, mul_left_comm _ c, ← Finset.mul_sum]
      ring
    funext e i
    simp only [c_J, h, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
      mul_div_assoc, RingHom.id_apply]

noncomputable def c_L {κ I : Type} [Fintype κ] [Fintype I] (w : I → ℝ) (a : κ → I → ℝ) :
    ((κ → Bool) → I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ((κ → Bool) × I) where
  toFun P := WithLp.toLp 2 (fun x => √(pr w a Finset.univ x.1 x.2) *
    (P x.1 x.2 - ∑ j, pr w a Finset.univ x.1 j * P x.1 j))
  map_add' P Q := by
    ext x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, PiLp.add_apply]
    ring
  map_smul' c P := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
      PiLp.smul_apply, RingHom.id_apply]
    ring

lemma c_cv_centred {I : Type} [Fintype I] (p f g : I → ℝ) (hp : ∑ i, p i = 1) :
    c_cv p f g = ∑ i, p i * ((f i - ∑ j, p j * f j) * (g i - ∑ j, p j * g j)) := by
  have h : ∀ i, p i * ((f i - ∑ j, p j * f j) * (g i - ∑ j, p j * g j)) =
      p i * f i * g i - (∑ j, p j * f j) * (p i * g i) - (∑ j, p j * g j) * (p i * f i)
        + p i * ((∑ j, p j * f j) * ∑ j, p j * g j) := fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hp]
  unfold c_cv
  ring

lemma c_L_inner {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ)
    (P Q : (κ → Bool) → I → ℝ) :
    inner ℝ (c_L w a P) (c_L w a Q) =
      ∑ e : κ → Bool, c_cv (pr w a Finset.univ e) (P e) (Q e) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [c_cv_centred _ _ _ (c_pr_sum w a hw δ hδ1 ha Finset.univ e)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Real.mul_self_sqrt (c_pr_pos w a hw δ hδ1 ha Finset.univ e i).le
  simp only [c_L, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
  nth_rewrite 3 [← h]
  ring

lemma c_U_sum {κ I : Type} [Fintype κ] [Fintype I] (w : I → ℝ) (a : κ → I → ℝ)
    (P : (κ → Bool) → I → ℝ) (k : κ) (e : κ → Bool) (g : I → ℝ) :
    ∑ i, g i * c_U w a P k e i = c_cv (pr w a (Finset.univ.erase k) e) g (dk k P e) := by
  unfold c_U c_cv
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- `cv` against `T P` is integration against `J` -/
lemma c_T_cv {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ)
    (Q : (κ → Bool) → I → ℝ) (e : κ → Bool) (g : I → ℝ) :
    c_cv (pr w a Finset.univ e) g (c_T w a Q e) = ∑ i, g i * c_J w a Q e i := by
  have hp := fun i => (c_pr_pos w a hw δ hδ1 ha Finset.univ e i).ne'
  have hJ : ∑ i, c_J w a Q e i = 0 := by
    unfold c_J
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    have h := c_U_sum w a Q k e (fun _ => 1)
    simp only [one_mul] at h
    rw [h]
    unfold c_cv
    simp only [mul_one]
    rw [c_pr_sum w a hw δ hδ1 ha _ e]
    ring
  have h1 : ∀ i, pr w a Finset.univ e i * c_T w a Q e i = c_J w a Q e i := fun i =>
    mul_div_cancel₀ _ (hp i)
  unfold c_cv
  simp_rw [h1, hJ, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h1 i]
  ring

noncomputable def c_D {κ I : Type} [Fintype κ] [Fintype I] (w : I → ℝ) (a : κ → I → ℝ)
    (P Q : (κ → Bool) → I → ℝ) : ℝ :=
  ∑ k, ∑ e : κ → Bool, c_cv (pr w a (Finset.univ.erase k) e) (dk k P e) (dk k Q e)

lemma c_ident {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ)
    (P Q : (κ → Bool) → I → ℝ) :
    ∑ e : κ → Bool, c_cv (pr w a Finset.univ e) (P e) (c_T w a Q e) = c_D w a P Q := by
  simp_rw [c_T_cv w a hw δ hδ1 ha]
  unfold c_J c_D
  simp_rw [Finset.mul_sum]
  have h1 : ∀ e : κ → Bool, ∑ i, ∑ k, P e i * (sg (e k) * c_U w a Q k e i) =
      ∑ k, sg (e k) * c_cv (pr w a (Finset.univ.erase k) e) (P e) (dk k Q e) := by
    intro e
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← c_U_sum w a Q k e (P e), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [c_sbp k (fun e => c_cv (pr w a (Finset.univ.erase k) e) (P e) (dk k Q e))]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hk : k ∉ Finset.univ.erase k := by simp
  simp only [c_pr_update w a _ k hk, c_dk_update]
  rw [c_cv_sub_left]
  rfl

/-- pointwise lower bound of one entry of the matrix `∑ i, U_k U_l / p` -/
lemma c_entry {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ)
    (P : (κ → Bool) → I → ℝ) (e : κ → Bool) (k l : κ) (α X : κ → I → ℝ)
    (hα : α = fun k i => sg (e k) * a k i) (hX : X = fun k i => sg (e k) * dk k P e i)
    (V : κ → ℝ)
    (hV : V = fun k => c_cv (pr w a (Finset.univ.erase k) e) (dk k P e) (dk k P e)) :
    (c_cv (pr w a Finset.univ e) (α k) (α l) * c_cv (pr w a Finset.univ e) (X k) (X l) +
      c_cv (pr w a Finset.univ e) (X k) (α l) * c_cv (pr w a Finset.univ e) (X l) (α k)) +
      (if k = l then (1 - 3 * δ) * V k else 0) +
      (if k = l then 0 else sg (e k) * (sg (e l) *
        c_cv (pr w a ((Finset.univ.erase k).erase l) e) (dk k P e) (dk l P e))) -
      60 * δ ^ 3 * (V k + V l) ≤
    ∑ i, (sg (e k) * c_U w a P k e i) * (sg (e l) * c_U w a P l e i) /
      pr w a Finset.univ e i := by
  have hαb : ∀ k i, |α k i| ≤ δ := fun k i => by
    rw [hα]
    exact c_sg_mul_le (ha k i)
  have hsc : ∀ (p : I → ℝ) (c d : ℝ) (f g : I → ℝ),
      c_cv p (fun i => c * f i) (fun i => d * g i) = c * (d * c_cv p f g) := by
    intro p c d f g
    unfold c_cv
    have h1 : ∑ i, p i * (c * f i) * (d * g i) = c * (d * ∑ i, p i * f i * g i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∀ (c : ℝ) (f : I → ℝ), ∑ i, p i * (c * f i) = c * ∑ i, p i * f i := by
      intro c f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, h2]
    ring
  have hVX : ∀ k, V k = c_cv (pr w a (Finset.univ.erase k) e) (X k) (X k) := by
    intro k
    rw [hV, hX]
    simp only []
    rw [hsc, ← mul_assoc, c_sg_sq, one_mul]
  have hU : ∀ k i, sg (e k) * c_U w a P k e i = pr w a (Finset.univ.erase k) e i *
      (X k i - ∑ j, pr w a (Finset.univ.erase k) e j * X k j) := by
    intro k i
    have h : ∑ j, pr w a (Finset.univ.erase k) e j * X k j =
        sg (e k) * ∑ j, pr w a (Finset.univ.erase k) e j * dk k P e j := by
      rw [Finset.mul_sum, hX]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h, hX]
    unfold c_U
    ring
  have hpos := c_pr_pos w a hw δ hδ1 ha
  have hsum := c_pr_sum w a hw δ hδ1 ha
  have hVn : ∀ k, 0 ≤ V k := fun k => by
    rw [hVX]
    exact c_cv_self_nonneg _ _ (fun i => (hpos _ e i).le) (hsum _ e)
  have hd3 : 0 ≤ 60 * δ ^ 3 := by positivity
  simp_rw [hU]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl, if_pos rfl, hVX k]
    have h := c_diag (pr w a (Finset.univ.erase k) e) (α k) (X k) (pr w a Finset.univ e)
      (hpos _ e) (hsum _ e) δ hδ hδ1 (hαb k)
      (c_pr_tilt w a hw δ hδ1 ha _ _ e _ fun i => by
        rw [hα]; exact c_qw_erase w a _ k (Finset.mem_univ k) e i) (hsum _ e)
    have h2 := mul_nonneg hd3 (add_nonneg (hVn k) (hVn k))
    rw [hVX k] at h2
    linarith
  · rw [if_neg hkl, if_neg hkl]
    have hlk : l ∈ Finset.univ.erase k := by simp [Ne.symm hkl]
    have hkl' : k ∈ Finset.univ.erase l := by simp [hkl]
    have hcross : sg (e k) * (sg (e l) *
        c_cv (pr w a ((Finset.univ.erase k).erase l) e) (dk k P e) (dk l P e)) =
        c_cv (pr w a ((Finset.univ.erase k).erase l) e) (X k) (X l) := by
      rw [hX]
      exact (hsc _ _ _ _ _).symm
    have h := c_pair (pr w a ((Finset.univ.erase k).erase l) e) (α k) (α l) (X k) (X l)
      (pr w a (Finset.univ.erase k) e) (pr w a (Finset.univ.erase l) e) (pr w a Finset.univ e)
      (hpos _ e) (hsum _ e) δ hδ hδ1 (hαb k) (hαb l)
      (c_pr_tilt w a hw δ hδ1 ha _ _ e _ fun i => by
        rw [hα]; exact c_qw_erase w a _ l hlk e i)
      (c_pr_tilt w a hw δ hδ1 ha _ _ e _ fun i => by
        rw [hα, Finset.erase_right_comm]; exact c_qw_erase w a _ k hkl' e i)
      (c_pr_tilt w a hw δ hδ1 ha _ _ e _ fun i => by
        rw [hα, c_qw_erase w a _ k (Finset.mem_univ k) e i, c_qw_erase w a _ l hlk e i]
        ring)
    rw [hcross, hVX k, hVX l]
    linarith

lemma c_coercive {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ)
    (a : κ → I → ℝ) (hw : ∀ i, 0 < w i) (δ A : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (ha : ∀ k i, |a k i| ≤ δ) (hA : (Fintype.card κ : ℝ) * δ ^ 2 ≤ A)
    (P : (κ → Bool) → I → ℝ) :
    (1 - (3 + 120 * A) * δ) * c_D w a P P ≤
      ∑ e : κ → Bool, c_cv (pr w a Finset.univ e) (c_T w a P e) (c_T w a P e) := by
  set V : (κ → Bool) → κ → ℝ := fun e k =>
    c_cv (pr w a (Finset.univ.erase k) e) (dk k P e) (dk k P e) with hV
  have hpos := c_pr_pos w a hw δ hδ1 ha
  have hsum := c_pr_sum w a hw δ hδ1 ha
  set O : (κ → Bool) → κ → κ → ℝ := fun e k l => if k = l then 0 else sg (e k) * (sg (e l) *
        c_cv (pr w a ((Finset.univ.erase k).erase l) e) (dk k P e) (dk l P e)) with hO
  have hD : c_D w a P P = ∑ e : κ → Bool, ∑ k, V e k := by
    unfold c_D
    rw [Finset.sum_comm]
  have hDn : 0 ≤ c_D w a P P := by
    rw [hD]
    exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun k _ =>
      c_cv_self_nonneg _ _ (fun i => (hpos _ e i).le) (hsum _ e)
  have hOn : 0 ≤ ∑ e : κ → Bool, ∑ k, ∑ l, O e k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun l _ => ?_
    by_cases hkl : k = l
    · simp [hO, hkl]
    · simp only [hO, if_neg hkl]
      exact c_off w a hw δ hδ1 ha P k l hkl
  have hpt : ∀ e : κ → Bool, (1 - 3 * δ) * ∑ k, V e k + ∑ k, ∑ l, O e k l -
      120 * δ ^ 3 * (Fintype.card κ : ℝ) * ∑ k, V e k ≤
      c_cv (pr w a Finset.univ e) (c_T w a P e) (c_T w a P e) := by
    intro e
    rw [c_T_cv w a hw δ hδ1 ha]
    have h1 : ∑ i, c_T w a P e i * c_J w a P e i =
        ∑ k, ∑ l, ∑ i, (sg (e k) * c_U w a P k e i) * (sg (e l) * c_U w a P l e i) /
          pr w a Finset.univ e i := by
      have h2 : ∀ i, c_T w a P e i * c_J w a P e i =
          ∑ k, ∑ l, (sg (e k) * c_U w a P k e i) * (sg (e l) * c_U w a P l e i) /
          pr w a Finset.univ e i := by
        intro i
        change c_J w a P e i / pr w a Finset.univ e i * c_J w a P e i = _
        rw [div_mul_eq_mul_div]
        unfold c_J
        rw [Finset.sum_mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_div _ _ _
      simp_rw [h2]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [h1]
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
      Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
        c_entry w a hw δ hδ hδ1 ha P e k l _ _ rfl rfl (V e) rfl
    refine le_trans ?_ h3
    have h4 := c_psd (pr w a Finset.univ e) (fun i => (hpos _ e i).le) (hsum _ e)
      (fun k i => sg (e k) * a k i) (fun k i => sg (e k) * dk k P e i)
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h5 : ∑ k, ∑ l, (if k = l then (1 - 3 * δ) * V e k else 0) =
        (1 - 3 * δ) * ∑ k, V e k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp
    have h6 : ∑ k, ∑ l, 60 * δ ^ 3 * (V e k + V e l) =
        120 * δ ^ 3 * (Fintype.card κ : ℝ) * ∑ k, V e k := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [Finset.sum_add_distrib] at h4
    rw [h5, h6]
    simp only [hO]
    linarith
  have h7 := Finset.sum_le_sum fun e (_ : e ∈ (Finset.univ : Finset (κ → Bool))) => hpt e
  refine le_trans ?_ h7
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hD]
  have h8 : 120 * δ ^ 3 * (Fintype.card κ : ℝ) * c_D w a P P ≤ 120 * A * δ * c_D w a P P := by
    refine mul_le_mul_of_nonneg_right ?_ hDn
    have := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 120 * δ)
    nlinarith
  nlinarith

lemma c_D_cs {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ)
    (P Q : (κ → Bool) → I → ℝ) : c_D w a P Q ^ 2 ≤ c_D w a P P * c_D w a Q Q := by
  have hpos := c_pr_pos w a hw δ hδ1 ha
  have hsum := c_pr_sum w a hw δ hδ1 ha
  have hn : ∀ (R : (κ → Bool) → I → ℝ) (k : κ) (e : κ → Bool),
      0 ≤ c_cv (pr w a (Finset.univ.erase k) e) (dk k R e) (dk k R e) := fun R k e =>
    c_cv_self_nonneg _ _ (fun i => (hpos _ e i).le) (hsum _ e)
  have h1 : |c_D w a P Q| ≤ √(c_D w a P P) * √(c_D w a Q Q) := by
    unfold c_D
    simp_rw [← Fintype.sum_prod_type']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => c_cs _ _ _ (fun i => (hpos _ x.2 i).le)
      (hsum _ x.2)).trans ?_
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
    congr 2 <;> exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hn _ _ _)
  have hPn : ∀ R, 0 ≤ c_D w a R R := fun R =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun e _ => hn R k e
  calc c_D w a P Q ^ 2 = |c_D w a P Q| ^ 2 := (sq_abs _).symm
    _ ≤ (√(c_D w a P P) * √(c_D w a Q Q)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (hPn P), Real.sq_sqrt (hPn Q)]

/-- a null vector of the energy is a constant in `i` plus a constant in `e` -/
lemma c_null {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) (hδ1 : δ ≤ 1 / 100) (ha : ∀ k i, |a k i| ≤ δ)
    (H : (κ → Bool) → I → ℝ) (h : c_D w a H H = 0) :
    ∃ (b : (κ → Bool) → ℝ) (c : I → ℝ), ∀ e i, H e i = b e + c i := by
  have hpos := c_pr_pos w a hw δ hδ1 ha
  have hsum := c_pr_sum w a hw δ hδ1 ha
  have hn : ∀ (k : κ) (e : κ → Bool),
      0 ≤ c_cv (pr w a (Finset.univ.erase k) e) (dk k H e) (dk k H e) := fun k e =>
    c_cv_self_nonneg _ _ (fun i => (hpos _ e i).le) (hsum _ e)
  have h1 : ∀ k e i j, dk k H e i = dk k H e j := by
    intro k e
    unfold c_D at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => Finset.sum_nonneg fun e _ => hn k e] at h
    have h2 := h k (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ => hn k e] at h2
    exact c_cv_zero _ _ (hpos _ e) (hsum _ e) (h2 e (Finset.mem_univ _))
  obtain ⟨i0⟩ := ‹Nonempty I›
  refine ⟨fun e => H e i0, fun i => H (fun _ => true) i - H (fun _ => true) i0, fun e i => ?_⟩
  have h3 := c_const (fun e => H e i - H e i0) (fun k e => by
    have := h1 k e i i0
    unfold dk at this
    linarith) e (fun _ => true)
  beta_reduce at h3
  linarith

theorem partC : CubePoincare := by
  intro A η hA hη
  have hK : 0 < (3 + 120 * A) * (1 + η) := by positivity
  refine ⟨min (1 / 100) (η / ((3 + 120 * A) * (1 + η))), lt_min (by norm_num) (by positivity), ?_⟩
  intro κ I _ _ _ w a δ hδ hδ0 hcard hw ha F
  have hδ1 : δ ≤ 1 / 100 := hδ0.trans (min_le_left _ _)
  have hδ2 : δ * ((3 + 120 * A) * (1 + η)) ≤ η :=
    (le_div_iff₀ hK).1 (hδ0.trans (min_le_right _ _))
  have hpos := c_pr_pos w a hw δ hδ1 ha
  have hsum := c_pr_sum w a hw δ hδ1 ha
  set r := 1 - (3 + 120 * A) * δ with hr
  have hr1 : 1 ≤ (1 + η) * r := by
    rw [hr]
    nlinarith
  have hr0 : 0 < r := by
    by_contra hneg
    have := mul_nonneg_of_nonpos_of_nonpos (by linarith : -(1 + η) ≤ 0) (not_lt.1 hneg)
    linarith
  obtain ⟨H, hH, hF⟩ := c_abs (c_L w a) (c_T w a) (c_D w a) r hr0
    (fun P => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun e _ =>
      c_cv_self_nonneg _ _ (fun i => (hpos _ e i).le) (hsum _ e))
    (fun P Q => by rw [c_L_inner w a hw δ hδ1 ha, c_ident w a hw δ hδ1 ha])
    (c_D_cs w a hw δ hδ1 ha)
    (fun P => by
      rw [c_L_inner w a hw δ hδ1 ha]
      exact c_coercive w a hw δ A hδ hδ1 ha hcard P) F
  obtain ⟨b, c, hbc⟩ := c_null w a hw δ hδ1 ha H hH
  refine ⟨fun i => -c i, ?_⟩
  rw [c_L_inner w a hw δ hδ1 ha] at hF
  have h1 : ∑ e : κ → Bool, vr (pr w a Finset.univ e) (fun i => F e i + -c i) =
      ∑ e : κ → Bool, c_cv (pr w a Finset.univ e) ((F - H) e) ((F - H) e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [c_vr_eq, ← c_cv_shift _ ((F - H) e) _ (hsum _ e) (b e)]
    have h2 : (fun i => (F - H) e i + b e) = fun i => F e i + -c i := by
      funext i
      simp only [Pi.sub_apply, hbc]
      ring
    rw [h2]
  have h3 : ∑ k, ∑ e : κ → Bool, vr (pr w a (Finset.univ.erase k) e) (dk k F e) =
      c_D w a F F := by
    unfold c_D
    simp_rw [c_vr_eq]
  rw [h1, h3]
  set V := ∑ e : κ → Bool, c_cv (pr w a Finset.univ e) ((F - H) e) ((F - H) e) with hV
  have hVn : 0 ≤ V := Finset.sum_nonneg fun e _ =>
    c_cv_self_nonneg _ _ (fun i => (hpos _ e i).le) (hsum _ e)
  calc V = 1 * V := (one_mul V).symm
    _ ≤ (1 + η) * r * V := mul_le_mul_of_nonneg_right hr1 hVn
    _ = (1 + η) * (r * V) := by ring
    _ ≤ (1 + η) * c_D w a F F := mul_le_mul_of_nonneg_left hF (by linarith)


lemma d_tanh_le {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hm : MonotoneOn (fun y : ℝ => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro y hy
      simp only [interior_Ici, Set.mem_Ioi] at hy
      have h : HasDerivAt (fun y : ℝ => y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y := by
        have := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        have h2 : 1 * Real.cosh y + y * Real.sinh y - Real.cosh y = y * Real.sinh y := by ring
        rw [h2] at this
        exact this
      rw [h.deriv]
      exact mul_nonneg hy.le (Real.sinh_nonneg_iff.2 hy.le)
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [Real.cosh_zero, Real.sinh_zero, zero_mul, sub_zero] at h
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  linarith

lemma d_tanh_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos x)]
  have h1 : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx
  have h2 : (1 - x) * Real.cosh x ≤ 1 := by
    rcases le_or_gt x 1 with h | h
    · have h3 : Real.cosh x ≤ Real.exp x := by
        rw [← Real.cosh_add_sinh]; linarith
      have h4 : 1 - x ≤ Real.exp (-x) := by
        have := Real.add_one_le_exp (-x); linarith
      calc (1 - x) * Real.cosh x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul h4 h3 (Real.cosh_pos x).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    · nlinarith [Real.cosh_pos x]
  nlinarith

lemma d_abs_tanh (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have key : ∀ y : ℝ, 0 ≤ y → |Real.tanh y| ≤ |y| := by
    intro y hy
    have h0 : 0 ≤ Real.tanh y := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 hy) (Real.cosh_pos y).le
    rw [abs_of_nonneg h0, abs_of_nonneg hy]
    exact d_tanh_le hy
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by linarith)
    rwa [Real.tanh_neg, abs_neg, abs_neg] at this

lemma d_abs_tanh_sub (x : ℝ) : |Real.tanh x - x| ≤ x ^ 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → |Real.tanh y - y| ≤ y ^ 2 := by
    intro y hy
    rw [abs_le]
    constructor
    · linarith [d_tanh_ge hy]
    · nlinarith [d_tanh_le hy, sq_nonneg y]
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by linarith)
    rw [Real.tanh_neg] at this
    rw [← abs_neg]
    calc |-(Real.tanh x - x)| = |-Real.tanh x - -x| := by congr 1; ring
      _ ≤ (-x) ^ 2 := this
      _ = x ^ 2 := by ring

lemma d_avg {I : Type} [Fintype I] (p f : I → ℝ) (B : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hf : ∀ i, |f i| ≤ B) : |∑ i, p i * f i| ≤ B := by
  calc |∑ i, p i * f i| ≤ ∑ i, |p i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p i * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (hf i) (hp i)
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

lemma d_vr_eq {I : Type} [Fintype I] (p u : I → ℝ) (hs : ∑ i, p i = 1) :
    vr p u = ∑ i, p i * (u i - ∑ i', p i' * u i') ^ 2 := by
  unfold vr
  set m := ∑ i', p i' * u i' with hm
  have : ∀ i, p i * (u i - m) ^ 2 = p i * u i ^ 2 - 2 * m * (p i * u i) + m ^ 2 * p i := by
    intro i; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs,
    ← hm]
  ring

lemma d_vr_nonneg {I : Type} [Fintype I] (p u : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) : 0 ≤ vr p u := by
  rw [d_vr_eq p u hs]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

lemma d_vr_le {I : Type} [Fintype I] (p u : I → ℝ) (M : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hu : ∀ i, |u i| ≤ M) : vr p u ≤ M ^ 2 := by
  unfold vr
  have h : |∑ i, p i * u i ^ 2| ≤ M ^ 2 := by
    apply d_avg p (fun i => u i ^ 2) (M ^ 2) hp hs
    intro i
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
  have := (abs_le.1 h).2
  nlinarith [sq_nonneg (∑ i, p i * u i)]

lemma d_real (U V A Q y δ M : ℝ) (hδ : δ ≤ 1 / 2) (hδ0 : 0 ≤ δ) (hM : 0 ≤ M)
    (bA : |A| ≤ δ) (bU : |U| ≤ M) (b1 : |V - y * Q| ≤ δ ^ 2 * M) (b2 : |A - y * U| ≤ δ ^ 2)
    (b3 : |V| ≤ δ * M) :
    |((U + V) / (1 + A) - (U - V) / (1 - A)) / 2 - y * (Q - U ^ 2)| ≤ 6 * M * δ ^ 2 := by
  have hA1 := abs_le.1 bA
  have p1 : 0 < 1 + A := by linarith [hA1.1]
  have p2 : 0 < 1 - A := by linarith [hA1.2]
  have hA2 : A ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs A]; exact pow_le_pow_left₀ (abs_nonneg _) bA 2
  have hA3 : 3 / 4 ≤ 1 - A ^ 2 := by nlinarith
  have e6 : ((U + V) / (1 + A) - (U - V) / (1 - A)) / 2 - y * (Q - U ^ 2) =
      (V - y * Q) - (A - y * U) * U + (V - A * U) * (A ^ 2 / (1 - A ^ 2)) := by
    have h3 : 1 - A ^ 2 ≠ 0 := by linarith
    have h4 : 1 - A ^ 2 = (1 + A) * (1 - A) := by ring
    rw [h4] at h3 ⊢
    field_simp
    ring
  rw [e6]
  have c1 : |(A - y * U) * U| ≤ δ ^ 2 * M := by
    rw [abs_mul]; exact mul_le_mul b2 bU (abs_nonneg _) (sq_nonneg _)
  have c2 : |V - A * U| ≤ M := by
    have h5 : |A * U| ≤ δ * M := by
      rw [abs_mul]; exact mul_le_mul bA bU (abs_nonneg _) hδ0
    calc |V - A * U| ≤ |V| + |A * U| := abs_sub _ _
      _ ≤ M := by nlinarith
  have c3 : |A ^ 2 / (1 - A ^ 2)| ≤ 4 * δ ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith)), div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg δ]
  have c4 : |(V - A * U) * (A ^ 2 / (1 - A ^ 2))| ≤ M * (4 * δ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul c2 c3 (abs_nonneg _) hM
  have := abs_add_le (V - y * Q - (A - y * U) * U) ((V - A * U) * (A ^ 2 / (1 - A ^ 2)))
  have := abs_sub (V - y * Q) ((A - y * U) * U)
  nlinarith

lemma d_coin_alg {I : Type} [Fintype I] (p a u : I → ℝ) (y δ M : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hδ : δ ≤ 1 / 2) (hδ0 : 0 ≤ δ) (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ δ)
    (hu : ∀ i, |u i| ≤ M) (hau : ∀ i, |a i - y * u i| ≤ δ ^ 2) :
    |((∑ i, p i * (1 + a i) * u i) / (∑ i, p i * (1 + a i)) -
      (∑ i, p i * (1 - a i) * u i) / (∑ i, p i * (1 - a i))) / 2 - y * vr p u| ≤
      6 * M * δ ^ 2 := by
  set U := ∑ i, p i * u i with hU
  set V := ∑ i, p i * (a i * u i) with hV
  set A := ∑ i, p i * a i with hA
  set Q := ∑ i, p i * u i ^ 2 with hQ
  have e1 : ∑ i, p i * (1 + a i) * u i = U + V := by
    rw [hU, hV, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, p i * (1 - a i) * u i = U - V := by
    rw [hU, hV, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, p i * (1 + a i) = 1 + A := by
    simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib, hs]
  have e4 : ∑ i, p i * (1 - a i) = 1 - A := by
    simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hs]
  have e5 : vr p u = Q - U ^ 2 := rfl
  have bA : |A| ≤ δ := d_avg p a δ hp hs ha
  have bU : |U| ≤ M := d_avg p u M hp hs hu
  have b1 : |V - y * Q| ≤ δ ^ 2 * M := by
    have : V - y * Q = ∑ i, p i * ((a i - y * u i) * u i) := by
      rw [hV, hQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    apply d_avg _ _ _ hp hs
    intro i
    rw [abs_mul]
    exact mul_le_mul (hau i) (hu i) (abs_nonneg _) (sq_nonneg _)
  have b2 : |A - y * U| ≤ δ ^ 2 := by
    have : A - y * U = ∑ i, p i * (a i - y * u i) := by
      rw [hA, hU, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact d_avg _ _ _ hp hs hau
  have b3 : |V| ≤ δ * M := by
    apply d_avg _ _ _ hp hs
    intro i
    rw [abs_mul]
    exact mul_le_mul (ha i) (hu i) (abs_nonneg _) hδ0
  rw [e1, e2, e3, e4, e5]
  exact d_real U V A Q y δ M hδ hδ0 hM bA bU b1 b2 b3


lemma d_sum_flip {κ : Type} [Fintype κ] (k : κ) (G : (κ → Bool) → ℝ) :
    ∑ e : κ → Bool, sg (e k) * G e =
      ∑ e : κ → Bool, (G (Function.update e k true) - G (Function.update e k false)) / 2 := by
  have hinv : Function.Involutive (fun e : κ → Bool => Function.update e k (!(e k))) := by
    intro e
    simp
  have h1 : ∑ e : κ → Bool, sg (e k) * G e =
      ∑ e : κ → Bool, sg (!(e k)) * G (Function.update e k (!(e k))) := by
    rw [← Equiv.sum_comp (hinv.toPerm _)]
    apply Finset.sum_congr rfl
    intro e _
    simp [Function.Involutive.toPerm]
  have h2 : ∑ e : κ → Bool, sg (e k) * G e = (∑ e : κ → Bool, (sg (e k) * G e +
      sg (!(e k)) * G (Function.update e k (!(e k))))) / 2 := by
    rw [Finset.sum_add_distrib, ← h1]; ring
  rw [h2, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  cases h : e k
  · have : Function.update e k false = e := by
      rw [Function.update_eq_self_iff]; exact h.symm
    rw [this]
    simp [sg]; ring
  · have : Function.update e k true = e := by
      rw [Function.update_eq_self_iff]; exact h.symm
    rw [this]
    simp [sg]; ring

lemma d_gibbs {κ I : Type} [Fintype κ] (x : κ → I → ℝ) (e : κ → Bool) (i : I) :
    Real.exp (∑ k, x k i * sg (e k)) =
      qw (fun i => ∏ k, Real.cosh (x k i)) (fun k i => Real.tanh (x k i)) Finset.univ e i := by
  unfold qw
  rw [← Finset.prod_mul_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k _
  have hc := (Real.cosh_pos (x k i)).ne'
  simp only [Real.tanh_eq_sinh_div_cosh]
  cases e k
  · simp only [sg, Bool.false_eq_true, if_false]
    rw [mul_neg_one, ← Real.cosh_sub_sinh]
    field_simp
    ring
  · simp only [sg, if_true]
    rw [mul_one, ← Real.cosh_add_sinh]
    field_simp

lemma d_qw_pos {κ I : Type} [Fintype κ] (w : I → ℝ) (a : κ → I → ℝ) (s : Finset κ)
    (hw : ∀ i, 0 < w i) (ha : ∀ k i, |a k i| ≤ 1 / 2) (e : κ → Bool) (i : I) :
    0 < qw w a s e i := by
  unfold qw
  apply mul_pos (hw i)
  apply Finset.prod_pos
  intro k _
  have := abs_le.1 (ha k i)
  cases e k <;> simp only [sg, Bool.false_eq_true, if_false, if_true] <;> linarith [this.1, this.2]

lemma d_pr_nonneg {κ I : Type} [Fintype κ] [Fintype I] (w : I → ℝ) (a : κ → I → ℝ)
    (s : Finset κ) (hw : ∀ i, 0 < w i) (ha : ∀ k i, |a k i| ≤ 1 / 2) (e : κ → Bool) (i : I) :
    0 ≤ pr w a s e i :=
  div_nonneg (d_qw_pos w a s hw ha e i).le
    (Finset.sum_nonneg fun i _ => (d_qw_pos w a s hw ha e i).le)

lemma d_pr_sum {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ) (a : κ → I → ℝ)
    (s : Finset κ) (hw : ∀ i, 0 < w i) (ha : ∀ k i, |a k i| ≤ 1 / 2) (e : κ → Bool) :
    ∑ i, pr w a s e i = 1 := by
  unfold pr
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun i _ => d_qw_pos w a s hw ha e i)
    Finset.univ_nonempty).ne'

lemma d_qw_update {κ I : Type} [Fintype κ] (w : I → ℝ) (a : κ → I → ℝ) (k : κ)
    (e : κ → Bool) (b : Bool) (i : I) : qw w a Finset.univ (Function.update e k b) i =
      qw w a (Finset.univ.erase k) e i * (1 + sg b * a k i) := by
  unfold qw
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  have : ∏ x ∈ Finset.univ.erase k, (1 + sg (Function.update e k b x) * a x i) =
      ∏ x ∈ Finset.univ.erase k, (1 + sg (e x) * a x i) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]
  ring

lemma d_pr_update {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ)
    (a : κ → I → ℝ) (k : κ) (hw : ∀ i, 0 < w i) (ha : ∀ k i, |a k i| ≤ 1 / 2)
    (e : κ → Bool) (b : Bool) (u : I → ℝ) :
    ∑ i, pr w a Finset.univ (Function.update e k b) i * u i =
      (∑ i, pr w a (Finset.univ.erase k) e i * (1 + sg b * a k i) * u i) /
        (∑ i, pr w a (Finset.univ.erase k) e i * (1 + sg b * a k i)) := by
  have hZ : 0 < ∑ i, qw w a (Finset.univ.erase k) e i :=
    Finset.sum_pos (fun i _ => d_qw_pos w a _ hw ha e i) Finset.univ_nonempty
  have h1 : ∀ i, pr w a (Finset.univ.erase k) e i * (1 + sg b * a k i) =
      qw w a Finset.univ (Function.update e k b) i / ∑ i, qw w a (Finset.univ.erase k) e i := by
    intro i
    rw [d_qw_update]; unfold pr; ring
  simp_rw [h1]
  rw [← Finset.sum_div]
  have h2 : ∑ i, qw w a Finset.univ (Function.update e k b) i /
      (∑ i, qw w a (Finset.univ.erase k) e i) * u i =
      (∑ i, qw w a Finset.univ (Function.update e k b) i * u i) /
        ∑ i, qw w a (Finset.univ.erase k) e i := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, div_div_div_cancel_right₀ hZ.ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by unfold pr; ring

lemma d_coin {κ I : Type} [Fintype κ] [Fintype I] [Nonempty I] (w : I → ℝ)
    (a : κ → I → ℝ) (k : κ) (hw : ∀ i, 0 < w i) (u : I → ℝ) (y δ M : ℝ)
    (hδ : δ ≤ 1 / 2) (hδ0 : 0 ≤ δ) (hM : 0 ≤ M) (ha : ∀ k i, |a k i| ≤ δ)
    (hu : ∀ i, |u i| ≤ M) (hau : ∀ i, |a k i - y * u i| ≤ δ ^ 2) :
    |∑ e : κ → Bool, sg (e k) * ∑ i, pr w a Finset.univ e i * u i -
      ∑ e : κ → Bool, y * vr (pr w a (Finset.univ.erase k) e) u| ≤
      2 ^ Fintype.card κ * (6 * M * δ ^ 2) := by
  have ha' : ∀ k i, |a k i| ≤ 1 / 2 := fun k i => (ha k i).trans hδ
  rw [d_sum_flip, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc : (2 : ℝ) ^ Fintype.card κ * (6 * M * δ ^ 2) =
      ∑ _e : κ → Bool, 6 * M * δ ^ 2 := by
    simp
  rw [hc]
  apply Finset.sum_le_sum
  intro e _
  rw [d_pr_update w a k hw ha', d_pr_update w a k hw ha']
  have h := d_coin_alg (pr w a (Finset.univ.erase k) e) (a k) u y δ M
    (d_pr_nonneg w a _ hw ha' e) (d_pr_sum w a _ hw ha' e) hδ hδ0 hM (ha k) hu hau
  simpa [sg, sub_eq_add_neg] using h

lemma d_sym {E I : Type} [Fintype E] [Fintype I] [Nonempty I] (P F : E → I → ℝ)
    (hp : ∀ e i, 0 ≤ P e i) (hs : ∀ e, ∑ i, P e i = 1)
    (h : ∀ i i', ∃ (σ : Equiv.Perm I) (T : Equiv.Perm E), σ i = i' ∧
      (∀ e i, P e (σ i) = P (T e) i) ∧ ∀ e i, F e (σ i) = F (T e) i) (c : I → ℝ) :
    ∑ e, vr (P e) (F e) ≤ ∑ e, vr (P e) (fun i => F e i + c i) := by
  set r : I → ℝ := fun i => ∑ e, P e i * (F e i - ∑ i', P e i' * F e i') with hr
  have r1 : ∀ i i', r i' = r i := by
    intro i i'
    obtain ⟨σ, T, h1, h2, h3⟩ := h i i'
    rw [← h1]
    simp only [hr]
    rw [← Equiv.sum_comp T (fun e => P e i * (F e i - ∑ i', P e i' * F e i'))]
    apply Finset.sum_congr rfl
    intro e _
    rw [h2, h3, ← Equiv.sum_comp σ (fun i' => P e i' * F e i')]
    simp only [h2, h3]
  have r2 : ∑ i, r i = 0 := by
    simp only [hr]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, sub_self]
  have r3 : ∀ i, r i = 0 := by
    intro i
    have h5 : ∑ i', r i' = Fintype.card I * r i := by
      rw [Finset.sum_congr rfl (fun i' _ => r1 i i')]; simp
    rw [r2] at h5
    have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.1 h5.symm).resolve_left hc
  have r4 : ∀ e, vr (P e) (fun i => F e i + c i) = vr (P e) (F e) +
      2 * ∑ i, c i * (P e i * (F e i - ∑ i', P e i' * F e i')) + vr (P e) c := by
    intro e
    unfold vr
    set m := ∑ i', P e i' * F e i' with hm
    set n := ∑ i, P e i * c i with hn
    have a1 : ∑ i, P e i * (F e i + c i) = m + n := by
      rw [hm, hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have a2 : ∑ i, P e i * (F e i + c i) ^ 2 = ∑ i, P e i * F e i ^ 2 +
        2 * ∑ i, c i * (P e i * (F e i - m)) + 2 * m * n + ∑ i, P e i * c i ^ 2 := by
      rw [hn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [a1, a2]; ring
  have r5 : ∑ e, ∑ i, c i * (P e i * (F e i - ∑ i', P e i' * F e i')) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum]
    have := r3 i
    simp only [hr] at this
    rw [this, mul_zero]
  simp_rw [r4]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, r5]
  have := Finset.sum_nonneg (fun e (_ : e ∈ Finset.univ) => d_vr_nonneg (P e) c (hp e) (hs e))
  linarith

noncomputable def d_gb {κ I : Type} [Fintype κ] [Fintype I] (x : κ → I → ℝ)
    (e : κ → Bool) (i : I) : ℝ :=
  Real.exp (∑ k, x k i * sg (e k)) / ∑ i', Real.exp (∑ k, x k i' * sg (e k))

lemma d_key_gen (hP : CubePoincare) (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (κ I : Type) [Fintype κ] [Fintype I] [Nonempty I]
      (y t1 t2 : κ → ℝ) (u : κ → I → ℝ) (D M : ℝ), 0 < D → 0 < M → D * M ≤ δ₀ →
      (Fintype.card κ : ℝ) * (D * M) ^ 2 ≤ A → (∀ k, |y k| ≤ D) → (∀ k, |t1 k| ≤ D) →
      (∀ k, |t2 k| ≤ D) → (∀ k i, |u k i| ≤ M) → (∀ k, t2 k * y k = - t1 k ^ 2) →
      (∀ i i', ∃ (σ : Equiv.Perm I) (τ : Equiv.Perm κ), σ i = i' ∧ (∀ k, y (τ k) = y k) ∧
        (∀ k, t1 (τ k) = t1 k) ∧ ∀ k i, u (τ k) (σ i) = u k i) →
      ∑ e : κ → Bool, (vr (d_gb (fun k i => y k * u k i) e)
          (fun i => ∑ k, t1 k * u k i * sg (e k)) +
        ∑ i, d_gb (fun k i => y k * u k i) e i * ∑ k, t2 k * u k i * sg (e k)) ≤
        2 ^ Fintype.card κ * (η * A + 6 * A * (D * M)) := by
  obtain ⟨δ₀, h0, H⟩ := hP A η hA hη
  refine ⟨min δ₀ (1 / 2), lt_min h0 (by norm_num), ?_⟩
  intro κ I _ _ _ y t1 t2 u D M hD hM hδ hcard hy h1 h2 hu h12 hsym
  have hδ0 : 0 < D * M := mul_pos hD hM
  have hδ1 : D * M ≤ δ₀ := hδ.trans (min_le_left _ _)
  have hδ2 : D * M ≤ 1 / 2 := hδ.trans (min_le_right _ _)
  set δ := D * M with hδd
  set w : I → ℝ := fun i => ∏ k, Real.cosh (y k * u k i) with hwd
  set a : κ → I → ℝ := fun k i => Real.tanh (y k * u k i) with had
  have hw : ∀ i, 0 < w i := fun i => Finset.prod_pos fun k _ => Real.cosh_pos _
  have hx : ∀ k i, |y k * u k i| ≤ δ := by
    intro k i
    rw [abs_mul]
    exact mul_le_mul (hy k) (hu k i) (abs_nonneg _) hD.le
  have ha : ∀ k i, |a k i| ≤ δ := fun k i => (d_abs_tanh _).trans (hx k i)
  have ha' : ∀ k i, |a k i| ≤ 1 / 2 := fun k i => (ha k i).trans hδ2
  have hau : ∀ k i, |a k i - y k * u k i| ≤ δ ^ 2 := by
    intro k i
    refine (d_abs_tanh_sub _).trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx k i) 2
  have hg : ∀ e, d_gb (fun k i => y k * u k i) e = pr w a Finset.univ e := by
    intro e; funext i; unfold d_gb pr
    simp only [d_gibbs (fun k i => y k * u k i)]
    rfl
  set F : (κ → Bool) → I → ℝ := fun e i => ∑ k, t1 k * u k i * sg (e k) with hF
  obtain ⟨c, hc⟩ := H κ I w a δ hδ0 hδ1 hcard hw ha F
  have hdk : ∀ k e, dk k F e = fun i => t1 k * u k i := by
    intro k e
    funext i
    unfold dk
    simp only [hF]
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_eq_single k]
    · simp only [Function.update_self, sg, if_true, Bool.false_eq_true, if_false]; ring
    · intro b _ hb
      rw [Function.update_of_ne hb, Function.update_of_ne hb]; ring
    · simp
  have hvr : ∀ k e, vr (pr w a (Finset.univ.erase k) e) (dk k F e) =
      t1 k ^ 2 * vr (pr w a (Finset.univ.erase k) e) (u k) := by
    intro k e
    rw [hdk]
    unfold vr
    have b1 : ∑ i, pr w a (Finset.univ.erase k) e i * (t1 k * u k i) ^ 2 =
        t1 k ^ 2 * ∑ i, pr w a (Finset.univ.erase k) e i * u k i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have b2 : ∑ i, pr w a (Finset.univ.erase k) e i * (t1 k * u k i) =
        t1 k * ∑ i, pr w a (Finset.univ.erase k) e i * u k i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [b1, b2]; ring
  have S0 : ∑ e, vr (pr w a Finset.univ e) (F e) ≤
      ∑ e, vr (pr w a Finset.univ e) (fun i => F e i + c i) := by
    apply d_sym _ _ (fun e i => d_pr_nonneg w a _ hw ha' e i) (fun e => d_pr_sum w a _ hw ha' e)
    intro i i'
    obtain ⟨σ, τ, g1, g2, g3, g4⟩ := hsym i i'
    refine ⟨σ, τ.symm.arrowCongr (Equiv.refl Bool), g1, ?_, ?_⟩
    · intro e i
      rw [← hg, ← hg]
      have q : ∀ i, ∑ k, y k * u k (σ i) * sg (e k) =
          ∑ k, y k * u k i * sg ((τ.symm.arrowCongr (Equiv.refl Bool)) e k) := by
        intro i
        rw [← Equiv.sum_comp τ]
        apply Finset.sum_congr rfl
        intro k _
        rw [g2, g4]
        simp [Equiv.arrowCongr]
      unfold d_gb
      rw [← Equiv.sum_comp σ]
      simp only [q]
    · intro e i
      simp only [hF]
      rw [← Equiv.sum_comp τ]
      apply Finset.sum_congr rfl
      intro k _
      rw [g3, g4]
      simp [Equiv.arrowCongr]
  have S1 : ∑ e, vr (pr w a Finset.univ e) (F e) ≤ (1 + η) *
      ∑ k, ∑ e : κ → Bool, t1 k ^ 2 * vr (pr w a (Finset.univ.erase k) e) (u k) := by
    refine (S0.trans hc).trans (le_of_eq ?_)
    simp only [hvr]
  have S2 : ∑ e, ∑ i, pr w a Finset.univ e i * ∑ k, t2 k * u k i * sg (e k) =
      ∑ k, t2 k * ∑ e : κ → Bool, sg (e k) * ∑ i, pr w a Finset.univ e i * u k i := by
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have S3 : ∀ k, t2 k * ∑ e : κ → Bool, sg (e k) * ∑ i, pr w a Finset.univ e i * u k i ≤
      -∑ e : κ → Bool, t1 k ^ 2 * vr (pr w a (Finset.univ.erase k) e) (u k) +
        D * (2 ^ Fintype.card κ * (6 * M * δ ^ 2)) := by
    intro k
    have h3 := d_coin w a k hw (u k) (y k) δ M hδ2 hδ0.le hM.le ha (hu k) (hau k)
    set X := ∑ e : κ → Bool, sg (e k) * ∑ i, pr w a Finset.univ e i * u k i
    set Y := ∑ e : κ → Bool, y k * vr (pr w a (Finset.univ.erase k) e) (u k) with hY
    have h4 : t2 k * Y =
        -∑ e : κ → Bool, t1 k ^ 2 * vr (pr w a (Finset.univ.erase k) e) (u k) := by
      rw [hY, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, h12]; ring
    have h5 : |t2 k * (X - Y)| ≤ D * (2 ^ Fintype.card κ * (6 * M * δ ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul (h2 k) h3 (abs_nonneg _) hD.le
    have h6 := (abs_le.1 h5).2
    calc t2 k * X = t2 k * Y + t2 k * (X - Y) := by ring
      _ ≤ _ := by rw [h4]; linarith
  have S4 : ∑ k, ∑ e : κ → Bool, t1 k ^ 2 * vr (pr w a (Finset.univ.erase k) e) (u k) ≤
      2 ^ Fintype.card κ * (Fintype.card κ * δ ^ 2) := by
    calc ∑ k, ∑ e : κ → Bool, t1 k ^ 2 * vr (pr w a (Finset.univ.erase k) e) (u k) ≤
        ∑ _k : κ, ∑ _e : κ → Bool, δ ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          apply Finset.sum_le_sum; intro e _
          have b1 : t1 k ^ 2 ≤ D ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 k) 2
          have b2 := d_vr_le (pr w a (Finset.univ.erase k) e) (u k) M
            (d_pr_nonneg w a _ hw ha' e) (d_pr_sum w a _ hw ha' e) (hu k)
          have b3 := d_vr_nonneg (pr w a (Finset.univ.erase k) e) (u k)
            (d_pr_nonneg w a _ hw ha' e) (d_pr_sum w a _ hw ha' e)
          calc _ ≤ D ^ 2 * M ^ 2 := mul_le_mul b1 b2 b3 (sq_nonneg _)
            _ = δ ^ 2 := by rw [hδd]; ring
      _ = _ := by simp; ring
  simp only [hg]
  rw [Finset.sum_add_distrib, S2]
  have S5 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => S3 k)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at S5
  have S6 : ∑ _k : κ, D * ((2 : ℝ) ^ Fintype.card κ * (6 * M * δ ^ 2)) =
      2 ^ Fintype.card κ * (6 * (Fintype.card κ * δ ^ 2) * δ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hδd]; ring
  rw [S6] at S5
  have hp2 : (0 : ℝ) < 2 ^ Fintype.card κ := by positivity
  have S7 : (2 : ℝ) ^ Fintype.card κ * (Fintype.card κ * δ ^ 2) ≤ 2 ^ Fintype.card κ * A :=
    mul_le_mul_of_nonneg_left hcard hp2.le
  have S8 := mul_le_mul_of_nonneg_left (S4.trans S7) hη.le
  have S9 := mul_le_mul_of_nonneg_left S7 (by positivity : 0 ≤ 6 * δ)
  calc _ ≤ _ := add_le_add S1 S5
    _ ≤ _ := by nlinarith

lemma d_calc1 {I : Type} [Fintype I] [Nonempty I] (f f1 : I → ℝ → ℝ) (s : ℝ)
    (h : ∀ i, HasDerivAt (f i) (f1 i s) s) :
    HasDerivAt (fun t => Real.log (∑ i, Real.exp (f i t)))
      ((∑ i, Real.exp (f i s) * f1 i s) / ∑ i, Real.exp (f i s)) s := by
  have hZ : 0 < ∑ i, Real.exp (f i s) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  exact (HasDerivAt.fun_sum (fun i _ => (h i).exp)).log hZ.ne'

lemma d_calc2 {I : Type} [Fintype I] [Nonempty I] (f f1 f2 : I → ℝ → ℝ) (s : ℝ)
    (h : ∀ i, HasDerivAt (f i) (f1 i s) s) (h2 : ∀ i, HasDerivAt (f1 i) (f2 i s) s) :
    HasDerivAt (fun t => (∑ i, Real.exp (f i t) * f1 i t) / ∑ i, Real.exp (f i t))
      (vr (fun i => Real.exp (f i s) / ∑ i', Real.exp (f i' s)) (fun i => f1 i s) +
        ∑ i, Real.exp (f i s) / (∑ i', Real.exp (f i' s)) * f2 i s) s := by
  have hZ : 0 < ∑ i, Real.exp (f i s) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have h3 := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (h i).exp.fun_mul (h2 i))).fun_div
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).exp)) hZ.ne'
  refine h3.congr_deriv ?_
  unfold vr
  set Z := ∑ i', Real.exp (f i' s) with hZd
  have b1 : ∑ i, Real.exp (f i s) / Z * f1 i s ^ 2 =
      (∑ i, Real.exp (f i s) * f1 i s ^ 2) / Z := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have b2 : ∑ i, Real.exp (f i s) / Z * f1 i s = (∑ i, Real.exp (f i s) * f1 i s) / Z := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have b3 : ∑ i, Real.exp (f i s) / Z * f2 i s = (∑ i, Real.exp (f i s) * f2 i s) / Z := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have b4 : ∑ i, (Real.exp (f i s) * f1 i s * f1 i s + Real.exp (f i s) * f2 i s) =
      ∑ i, Real.exp (f i s) * f1 i s ^ 2 + ∑ i, Real.exp (f i s) * f2 i s := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [b1, b2, b3, b4]
  have hZ' : Z ≠ 0 := hZ.ne'
  field_simp
  ring

lemma d_bound {J : Type} [Fintype J] (f : J → ℝ → ℝ)
    (hf : ∀ j, ContinuousOn (f j) (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, |f j t| ≤ C := by
  choose C hC using fun j => isCompact_Icc.exists_bound_of_continuousOn (hf j)
  refine ⟨∑ j, |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j t ht => ?_⟩
  exact ((hC j t ht).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

noncomputable def d_a (a₀ a₁ : ℝ) (t : ℝ) : ℝ := (1 - t) * a₀ + t * a₁
noncomputable def d_t0 (a₀ a₁ : ℝ) (t : ℝ) : ℝ := Real.sqrt ((1 - t) * a₀ + t * a₁)
noncomputable def d_t1 (a₀ a₁ : ℝ) (t : ℝ) : ℝ := (a₁ - a₀) / (2 * d_t0 a₀ a₁ t)
noncomputable def d_t2 (a₀ a₁ : ℝ) (t : ℝ) : ℝ := -(a₁ - a₀) ^ 2 / (4 * d_t0 a₀ a₁ t ^ 3)

lemma d_t0_pos {a₀ a₁ t : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < d_t0 a₀ a₁ t := by
  apply Real.sqrt_pos.2
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; linarith
  · have := mul_pos h h1
    have := mul_nonneg (sub_nonneg.2 ht.2) h0.le
    linarith

lemma d_t0_deriv {a₀ a₁ t : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (d_t0 a₀ a₁) (d_t1 a₀ a₁ t) t := by
  have hp := d_t0_pos h0 h1 ht
  have hp' : (1 - t) * a₀ + t * a₁ ≠ 0 := (Real.sqrt_pos.1 hp).ne'
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * a₀ + t * a₁) (a₁ - a₀) t := by
    have h3 := (((hasDerivAt_id' t).const_sub 1).mul_const a₀).add
      ((hasDerivAt_id' t).mul_const a₁)
    refine h3.congr_deriv ?_
    ring
  exact h2.sqrt hp'

lemma d_t1_deriv {a₀ a₁ t : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (d_t1 a₀ a₁) (d_t2 a₀ a₁ t) t := by
  have hp := d_t0_pos h0 h1 ht
  have h3 := (hasDerivAt_const t (a₁ - a₀)).fun_div ((d_t0_deriv h0 h1 ht).const_mul 2)
    (by positivity)
  refine h3.congr_deriv ?_
  unfold d_t2 d_t1
  field_simp
  ring

lemma d_t2_cont {a₀ a₁ : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) :
    ContinuousOn (d_t2 a₀ a₁) (Set.Icc 0 1) := by
  have hc : ContinuousOn (d_t0 a₀ a₁) (Set.Icc 0 1) :=
    fun t ht => (d_t0_deriv h0 h1 ht).continuousAt.continuousWithinAt
  apply ContinuousOn.div continuousOn_const (continuousOn_const.mul (hc.pow 3))
  intro t ht
  have := d_t0_pos h0 h1 ht
  exact (by positivity : (4 : ℝ) * d_t0 a₀ a₁ t ^ 3 ≠ 0)

lemma d_t2_mul {a₀ a₁ t : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    d_t2 a₀ a₁ t * d_t0 a₀ a₁ t = -d_t1 a₀ a₁ t ^ 2 := by
  have hp := d_t0_pos h0 h1 ht
  unfold d_t2 d_t1
  field_simp
  ring

noncomputable def d_z {J : Type} (n : ℕ) (e : J × Fin n → Bool) (j : J) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k, sg (e (j, k))

lemma d_bridge {J : Type} [Fintype J] (n : ℕ) (e : J × Fin n → Bool) (c v : J → ℝ) :
    ∑ p : J × Fin n, ((Real.sqrt n)⁻¹ * c p.1) * v p.1 * sg (e p) =
      ∑ j, c j * v j * d_z n e j := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  unfold d_z
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma d_main (hP : CubePoincare) (I J : Type) [Fintype I] [Nonempty I] [Fintype J]
    (v : I → J → ℝ) (G : Set (Equiv.Perm I × Equiv.Perm J))
    (hG : ∀ g ∈ G, ∀ i j, v (g.1 i) (g.2 j) = v i j) (htr : ∀ i i', ∃ g ∈ G, g.1 i = i')
    (a₀ a₁ : J → ℝ) (h0 : ∀ j, 0 < a₀ j) (h1 : ∀ j, 0 < a₁ j)
    (hg0 : ∀ g ∈ G, ∀ j, a₀ (g.2 j) = a₀ j) (hg1 : ∀ g ∈ G, ∀ j, a₁ (g.2 j) = a₁ j)
    (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ e : J × Fin n → Bool, (vr (fun i => Real.exp (∑ j, d_t0 (a₀ j) (a₁ j) t * v i j *
          d_z n e j) / ∑ i', Real.exp (∑ j, d_t0 (a₀ j) (a₁ j) t * v i' j * d_z n e j))
          (fun i => ∑ j, d_t1 (a₀ j) (a₁ j) t * v i j * d_z n e j) +
        ∑ i, Real.exp (∑ j, d_t0 (a₀ j) (a₁ j) t * v i j * d_z n e j) /
          (∑ i', Real.exp (∑ j, d_t0 (a₀ j) (a₁ j) t * v i' j * d_z n e j)) *
          ∑ j, d_t2 (a₀ j) (a₁ j) t * v i j * d_z n e j) ≤
        2 ^ (Fintype.card J * n) * η := by
  obtain ⟨C0, hC0, hb0⟩ := d_bound (fun j => d_t0 (a₀ j) (a₁ j)) (fun j t ht =>
    (d_t0_deriv (h0 j) (h1 j) ht).continuousAt.continuousWithinAt)
  obtain ⟨C1, hC1, hb1⟩ := d_bound (fun j => d_t1 (a₀ j) (a₁ j)) (fun j t ht =>
    (d_t1_deriv (h0 j) (h1 j) ht).continuousAt.continuousWithinAt)
  obtain ⟨C2, hC2, hb2⟩ := d_bound (fun j => d_t2 (a₀ j) (a₁ j)) (fun j => d_t2_cont (h0 j) (h1 j))
  have hC3 : 0 ≤ ∑ i, ∑ j, |v i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb3 : ∀ i j, |v i j| ≤ ∑ i, ∑ j, |v i j| := by
    intro i j
    refine le_trans (Finset.single_le_sum (f := fun j => |v i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)) ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, |v i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  set C3 := ∑ i, ∑ j, |v i j|
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + C0 + C1 + C2 + C3 := ⟨_, rfl⟩
  have hM0 : 0 < M := by linarith
  set A : ℝ := Fintype.card J * M ^ 4 + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨δ₀, hδ₀, H⟩ := d_key_gen hP A (η / (2 * A)) hA0 (by positivity)
  have hlim : Tendsto (fun n : ℕ => M * (Real.sqrt n)⁻¹ * M) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (h2.const_mul M).mul_const M
  have hm : 0 < min δ₀ (η / (12 * A)) := lt_min hδ₀ (by positivity)
  filter_upwards [hlim.eventually (gt_mem_nhds hm), eventually_gt_atTop 0] with n hn hn0 t ht
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
  have hd : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hn1)
  have hd2 : n * (Real.sqrt n)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hn1.le]; exact mul_inv_cancel₀ hn1.ne'
  have hsc : ∀ x : ℝ, |x| ≤ M → |(Real.sqrt n)⁻¹ * x| ≤ M * (Real.sqrt n)⁻¹ := by
    intro x hx
    rw [abs_mul, abs_of_pos hd, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hd.le
  have h := H (J × Fin n) I (fun p => (Real.sqrt n)⁻¹ * d_t0 (a₀ p.1) (a₁ p.1) t)
    (fun p => (Real.sqrt n)⁻¹ * d_t1 (a₀ p.1) (a₁ p.1) t)
    (fun p => (Real.sqrt n)⁻¹ * d_t2 (a₀ p.1) (a₁ p.1) t) (fun p i => v i p.1)
    (M * (Real.sqrt n)⁻¹) M (by positivity) hM0 (hn.le.trans (min_le_left _ _))
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      calc (Fintype.card J : ℝ) * n * (M * (Real.sqrt n)⁻¹ * M) ^ 2 =
          Fintype.card J * M ^ 4 * (n * (Real.sqrt n)⁻¹ ^ 2) := by ring
        _ ≤ A := by rw [hd2, hA]; linarith)
    (fun p => hsc _ ((hb0 p.1 t ht).trans (by linarith)))
    (fun p => hsc _ ((hb1 p.1 t ht).trans (by linarith)))
    (fun p => hsc _ ((hb2 p.1 t ht).trans (by linarith)))
    (fun p i => (hb3 i p.1).trans (by linarith))
    (fun p => by
      have := d_t2_mul (h0 p.1) (h1 p.1) ht
      calc _ = (Real.sqrt n)⁻¹ ^ 2 * (d_t2 (a₀ p.1) (a₁ p.1) t * d_t0 (a₀ p.1) (a₁ p.1) t) := by
            ring
        _ = _ := by rw [this]; ring)
    (fun i i' => by
      obtain ⟨g, hg, hgi⟩ := htr i i'
      refine ⟨g.1, g.2.prodCongr (Equiv.refl (Fin n)), hgi, ?_, ?_, ?_⟩
      · intro p; simp [hg0 g hg, hg1 g hg]
      · intro p; simp [hg0 g hg, hg1 g hg]
      · intro p i; simp [hG g hg])
  have hle : 2 ^ Fintype.card (J × Fin n) *
      (η / (2 * A) * A + 6 * A * (M * (Real.sqrt n)⁻¹ * M)) ≤
      2 ^ (Fintype.card J * n) * η := by
    rw [Fintype.card_prod, Fintype.card_fin]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h5 : M * (Real.sqrt n)⁻¹ * M ≤ η / (12 * A) := hn.le.trans (min_le_right _ _)
    have h6 : 6 * A * (M * (Real.sqrt n)⁻¹ * M) ≤ 6 * A * (η / (12 * A)) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : 6 * A * (η / (12 * A)) = η / 2 := by field_simp; ring
    have h8 : η / (2 * A) * A = η / 2 := by field_simp
    linarith
  refine le_trans (le_of_eq ?_) (h.trans hle)
  unfold d_gb
  simp only [d_bridge n _ (fun j => d_t0 (a₀ j) (a₁ j) t), d_bridge n _ (fun j => d_t1 (a₀ j) (a₁ j) t),
    d_bridge n _ (fun j => d_t2 (a₀ j) (a₁ j) t)]
  congr!

theorem partD : CubePoincare → CubeConc := by
  intro hP I J _ _ _ v G hG htr a₀ a₁ h0 h1 hg0 hg1 s hs0 hs1 η hη
  filter_upwards [d_main hP I J v G hG htr a₀ a₁ h0 h1 hg0 hg1 η hη] with n hn
  have hN : (0 : ℝ) < 2 ^ (Fintype.card J * n) := by positivity
  set N : ℝ := 2 ^ (Fintype.card J * n) with hNd
  set f : (J × Fin n → Bool) → I → ℝ → ℝ :=
    fun e i t => ∑ j, d_t0 (a₀ j) (a₁ j) t * v i j * d_z n e j with hf
  set f1 : (J × Fin n → Bool) → I → ℝ → ℝ :=
    fun e i t => ∑ j, d_t1 (a₀ j) (a₁ j) t * v i j * d_z n e j with hf1
  set f2 : (J × Fin n → Bool) → I → ℝ → ℝ :=
    fun e i t => ∑ j, d_t2 (a₀ j) (a₁ j) t * v i j * d_z n e j with hf2
  have k1 : ∀ e i, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f e i) (f1 e i t) t := by
    intro e i t ht
    exact HasDerivAt.fun_sum fun j _ =>
      ((d_t0_deriv (h0 j) (h1 j) ht).mul_const _).mul_const _
  have k2 : ∀ e i, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f1 e i) (f2 e i t) t := by
    intro e i t ht
    exact HasDerivAt.fun_sum fun j _ =>
      ((d_t1_deriv (h0 j) (h1 j) ht).mul_const _).mul_const _
  set ph : ℝ → ℝ := fun t => (∑ e, Real.log (∑ i, Real.exp (f e i t))) / N with hph
  set ph1 : ℝ → ℝ := fun t =>
    (∑ e, (∑ i, Real.exp (f e i t) * f1 e i t) / ∑ i, Real.exp (f e i t)) / N with hph1
  set ph2 : ℝ → ℝ := fun t =>
    (∑ e, (vr (fun i => Real.exp (f e i t) / ∑ i', Real.exp (f e i' t)) (fun i => f1 e i t) +
        ∑ i, Real.exp (f e i t) / (∑ i', Real.exp (f e i' t)) * f2 e i t)) / N with hph2
  have m1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ph (ph1 t) t := fun t ht =>
    (HasDerivAt.fun_sum fun e _ => d_calc1 (f e) (f1 e) t (fun i => k1 e i t ht)).div_const N
  have m2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ph1 (ph2 t) t := fun t ht =>
    (HasDerivAt.fun_sum fun e _ => d_calc2 (f e) (f1 e) (f2 e) t (fun i => k1 e i t ht)
      (fun i => k2 e i t ht)).div_const N
  have m3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ph2 t ≤ η := by
    intro t ht
    have := hn t ht
    simp only [hph2]
    rw [div_le_iff₀ hN, mul_comm η]
    exact this
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => ph t - η * t ^ 2 / 2) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (f' := fun t => ph1 t - η * t) (f'' := fun t => ph2 t - η)
    · intro t ht
      exact ((m1 t ht).continuousAt.sub (by fun_prop)).continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have h5 : HasDerivAt (fun t : ℝ => η * t ^ 2 / 2) (η * t) t := by
        refine (((hasDerivAt_pow 2 t).const_mul η).div_const 2).congr_deriv ?_
        simp; ring
      exact ((m1 t ht').sub h5).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have h5 : HasDerivAt (fun t : ℝ => η * t) η t := by
        refine ((hasDerivAt_id' t).const_mul η).congr_deriv ?_
        ring
      exact ((m2 t ht').sub h5).hasDerivWithinAt
    · intro t ht
      have := m3 t (interior_subset ht)
      linarith
  have hfin := hconc.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hs1) hs0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hfin
  have q : ∀ t, cubeF n v (fun j => (1 - t) * a₀ j + t * a₁ j) = ph t := fun t => rfl
  have q0 : cubeF n v a₀ = ph 0 := by rw [← q]; simp
  have q1 : cubeF n v a₁ = ph 1 := by rw [← q]; simp
  rw [q, q0, q1]
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs1), mul_nonneg hη.le hs0, sq_nonneg s,
    mul_nonneg hη.le (sq_nonneg s)]



lemma e_f_abs_sup {I : Type} [Fintype I] [Nonempty I] (f g : I → ℝ) (B : ℝ)
    (h : ∀ i, |f i - g i| ≤ B) : |(⨆ i, f i) - ⨆ i, g i| ≤ B := by
  have key : ∀ f g : I → ℝ, (∀ i, |f i - g i| ≤ B) → (⨆ i, f i) ≤ (⨆ i, g i) + B := by
    intro f g h
    apply ciSup_le
    intro i
    have h1 := (abs_le.1 (h i)).2
    have h2 := le_ciSup (Set.finite_range g).bddAbove i
    linarith
  have h1 := key f g h
  have h2 := key g f (fun i => by rw [abs_sub_comm]; exact h i)
  rw [abs_le]
  constructor <;> linarith

lemma e_f_diff {I J : Type} [Fintype I] [Fintype J] (v : I → J → ℝ) (c d : J → ℝ) (r : ℝ)
    (h : ∀ j, |c j - d j| ≤ r) (z : J → ℝ) (i : I) :
    |∑ j, c j * v i j * z j - ∑ j, d j * v i j * z j| ≤
      ∑ j, (r * ∑ i, |v i j|) * |z j| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : c j * v i j * z j - d j * v i j * z j = (c j - d j) * v i j * z j := by ring
  rw [h1, abs_mul, abs_mul]
  have h2 : |v i j| ≤ ∑ i, |v i j| :=
    Finset.single_le_sum (f := fun i => |v i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h j) h2 (abs_nonneg _)
    ((abs_nonneg _).trans (h j))) (abs_nonneg _)

lemma e_f_bound {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) : ∃ c : J → ℝ, ∀ z : J → ℝ,
      |⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j| ≤ ∑ j, c j * |z j| := by
  refine ⟨fun j => (∑ j, |Real.sqrt (a j)|) * ∑ i, |v i j|, fun z => ?_⟩
  have h := e_f_abs_sup (fun i : I => ∑ j, Real.sqrt (a j) * v i j * z j)
    (fun i : I => ∑ j, (0 : ℝ) * v i j * z j) _
    (fun i => e_f_diff v (fun j => Real.sqrt (a j)) (fun _ => 0) (∑ j, |Real.sqrt (a j)|)
      (fun j => by
        rw [sub_zero]
        exact Finset.single_le_sum (f := fun j => |Real.sqrt (a j)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) z i)
  simpa using h

lemma e_f_lse_bd {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) (β : ℝ) (hβ : 0 < β) (z : J → ℝ) :
    β * (⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j) ≤ lse (fun i j => β * v i j) a z ∧
    lse (fun i j => β * v i j) a z ≤
      β * (⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j) + Real.log (Fintype.card I) := by
  set X : I → ℝ := fun i => ∑ j, Real.sqrt (a j) * v i j * z j with hX
  have h1 : lse (fun i j => β * v i j) a z = Real.log (∑ i, Real.exp (β * X i)) := by
    unfold lse
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hpos : 0 < ∑ i, Real.exp (β * X i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := X)
    rw [← hi, Real.le_log_iff_exp_le hpos]
    exact Finset.single_le_sum (f := fun i => Real.exp (β * X i))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  · have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_log hc]
    calc ∑ i, Real.exp (β * X i) ≤ ∑ _i : I, Real.exp (β * ⨆ i, X i) := by
          apply Finset.sum_le_sum
          intro i _
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (le_ciSup (Set.finite_range X).bddAbove i) hβ.le)
      _ = _ := by simp; ring

lemma e_f_lse_cont {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) : Continuous (lse v a) := by
  unfold lse
  apply Continuous.log
  · fun_prop
  · intro z
    exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'


lemma e_cos (t : ℝ) : Tendsto (fun n : ℕ => Real.cos ((Real.sqrt n)⁻¹ * t) ^ n) atTop
    (𝓝 (Real.exp (-t ^ 2 / 2))) := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos ((Real.sqrt n)⁻¹ * t) - 1)) atTop
      (𝓝 (-t ^ 2 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun n : ℕ => t ^ 4 * (5 / 96) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (t ^ 4 * (5 / 96))
      rw [mul_zero] at h
      exact h
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hz
    filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (t ^ 2)] with n hn0 hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
    have hd2 : (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn1.le]
    set d := (Real.sqrt n)⁻¹
    have hx2 : (d * t) ^ 2 = (n : ℝ)⁻¹ * t ^ 2 := by rw [mul_pow, hd2]
    have hx : |d * t| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, hx2, inv_mul_le_iff₀ hn1]
      linarith
    have hb := Real.cos_bound hx
    have hx4 : |d * t| ^ 4 = (n : ℝ)⁻¹ ^ 2 * t ^ 4 := by
      have : |d * t| ^ 4 = ((d * t) ^ 2) ^ 2 := by rw [← sq_abs (d * t)]; ring
      rw [this, hx2]; ring
    rw [hx4, hx2] at hb
    have e1 : (n : ℝ) * (Real.cos (d * t) - 1) - -t ^ 2 / 2 =
        n * (Real.cos (d * t) - (1 - (n : ℝ)⁻¹ * t ^ 2 / 2)) := by
      field_simp
      ring
    rw [e1, Real.norm_eq_abs, abs_mul, abs_of_pos hn1]
    calc (n : ℝ) * |Real.cos (d * t) - (1 - (n : ℝ)⁻¹ * t ^ 2 / 2)| ≤
        n * ((n : ℝ)⁻¹ ^ 2 * t ^ 4 * (5 / 96)) := mul_le_mul_of_nonneg_left hb hn1.le
      _ = _ := by field_simp
  have h := Real.tendsto_one_add_pow_exp_of_tendsto hg
  simpa using h

noncomputable def e_z {J : Type} (n : ℕ) (e : J × Fin n → Bool) (j : J) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k, sg (e (j, k))

noncomputable def e_mu {E Ω : Type} [Fintype E] [MeasurableSpace Ω] (T : E → Ω) : Measure Ω :=
  (Fintype.card E : ℝ≥0∞)⁻¹ • ∑ e, Measure.dirac (T e)

lemma e_mu_prob {E Ω : Type} [Fintype E] [Nonempty E] [MeasurableSpace Ω] (T : E → Ω) :
    IsProbabilityMeasure (e_mu T) := by
  constructor
  unfold e_mu
  simp only [Measure.smul_apply, Measure.finsetSum_apply, measure_univ, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

lemma e_mu_int {E Ω F : Type} [Fintype E] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E → Ω) (f : Ω → F) :
    ∫ x, f x ∂(e_mu T) = (Fintype.card E : ℝ)⁻¹ • ∑ e, f (T e) := by
  unfold e_mu
  rw [integral_smul_measure, integral_finsetSum_measure (fun e _ => integrable_dirac (by simp))]
  simp [integral_dirac]

lemma e_char {J : Type} [Fintype J] (n : ℕ) (t : EuclideanSpace ℝ J) :
    charFun (e_mu (fun e : J × Fin n → Bool =>
      (WithLp.toLp 2 (e_z n e) : EuclideanSpace ℝ J))) t =
      ∏ j, ((Real.cos ((Real.sqrt n)⁻¹ * t j) ^ n : ℝ) : ℂ) := by
  rw [charFun_apply, e_mu_int]
  have h : ∀ e : J × Fin n → Bool,
      Complex.exp ((inner ℝ (WithLp.toLp 2 (e_z n e) : EuclideanSpace ℝ J) t : ℝ) * Complex.I) =
      ∏ p : J × Fin n, Complex.exp ((((Real.sqrt n)⁻¹ * t p.1 * sg (e p) : ℝ) : ℂ) *
        Complex.I) := by
    intro e
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 3
    rw [Fintype.sum_prod_type, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [e_z, RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h]
  have h2 := Finset.prod_univ_sum (fun _ : J × Fin n => (Finset.univ : Finset Bool))
    (fun p b => Complex.exp ((((Real.sqrt n)⁻¹ * t p.1 * sg b : ℝ) : ℂ) * Complex.I))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ p : J × Fin n, ∑ b, Complex.exp ((((Real.sqrt n)⁻¹ * t p.1 * sg b : ℝ) : ℂ) *
      Complex.I) = 2 * ((Real.cos ((Real.sqrt n)⁻¹ * t p.1) : ℝ) : ℂ) := by
    intro p
    rw [Fintype.sum_bool]
    simp only [sg, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg]
    rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_neg]
    ring
  simp_rw [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Fintype.prod_prod_type]
  simp

lemma e_weak {J : Type} [Fintype J] (g : (J → ℝ) → ℝ) (hg : Continuous g) (R : ℝ)
    (hR : ∀ z, |g z| ≤ R) :
    Tendsto (fun n : ℕ => (∑ e : J × Fin n → Bool, g (e_z n e)) / 2 ^ (Fintype.card J * n)) atTop
      (𝓝 (∫ z, g z ∂(Measure.pi fun _ : J => gaussianReal 0 1))) := by
  let ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ J) := fun n =>
    ⟨e_mu (fun e : J × Fin n → Bool => (WithLp.toLp 2 (e_z n e) : EuclideanSpace ℝ J)),
      e_mu_prob _⟩
  let ν0 : ProbabilityMeasure (EuclideanSpace ℝ J) :=
    ⟨(Measure.pi fun _ : J => gaussianReal 0 1).map (WithLp.toLp 2),
      Measure.isProbabilityMeasure_map (by fun_prop)⟩
  have h : Tendsto ν atTop (𝓝 ν0) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    simp only [ν, ν0, ProbabilityMeasure.coe_mk, e_char]
    rw [charFun_pi]
    apply tendsto_finsetProd
    intro j _
    rw [charFun_gaussianReal]
    have h5 := (Complex.continuous_ofReal.tendsto _).comp (e_cos (t j))
    have h6 : Complex.exp ((t j : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
        (((1 : ℝ≥0) : ℝ) : ℂ) * (t j : ℂ) ^ 2 / 2) =
        ((Real.exp (-(t j) ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      congr 1
      ring
    rw [h6]
    exact h5
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h
  have h2 := h (BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : EuclideanSpace ℝ J => g (WithLp.ofLp x)) (by fun_prop) R (fun x => hR _))
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, ν, ν0,
    ProbabilityMeasure.coe_mk] at h2
  have h3 : ∫ x, g (WithLp.ofLp x) ∂((Measure.pi fun _ : J => gaussianReal 0 1).map
      (WithLp.toLp 2 : (J → ℝ) → EuclideanSpace ℝ J)) =
      ∫ z, g z ∂(Measure.pi fun _ : J => gaussianReal 0 1) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  rw [h3] at h2
  refine h2.congr ?_
  intro n
  rw [e_mu_int]
  simp [div_eq_inv_mul]

lemma e_orth {κ : Type} [Fintype κ] [DecidableEq κ] (p q : κ) (h : q ≠ p) :
    ∑ e : κ → Bool, sg (e p) * sg (e q) = 0 := by
  have hinv : Function.Involutive (fun e : κ → Bool => Function.update e p (!(e p))) := by
    intro e
    simp
  have h1 : ∑ e : κ → Bool, sg (e p) * sg (e q) = ∑ e : κ → Bool, -(sg (e p) * sg (e q)) := by
    rw [← Equiv.sum_comp (hinv.toPerm _)]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Function.Involutive.coe_toPerm, Function.update_self, Function.update_of_ne h]
    cases e p <;> cases e q <;> simp [sg]
  rw [Finset.sum_neg_distrib] at h1
  linarith

lemma e_sq (n : ℕ) (hn : 0 < n) {J : Type} [Fintype J] (j : J) :
    ∑ e : J × Fin n → Bool, e_z n e j ^ 2 = 2 ^ (Fintype.card J * n) := by
  have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ e : J × Fin n → Bool, e_z n e j ^ 2 =
      (n : ℝ)⁻¹ * ∑ k, ∑ l, sg (e (j, k)) * sg (e (j, l)) := by
    intro e
    unfold e_z
    rw [mul_pow, inv_pow, Real.sq_sqrt hn1.le, sq, Finset.sum_mul_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ k : Fin n, ∑ e : J × Fin n → Bool, ∑ l, sg (e (j, k)) * sg (e (j, l)) =
      2 ^ (Fintype.card J * n) := by
    intro k
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · have : ∀ e : J × Fin n → Bool, sg (e (j, k)) * sg (e (j, k)) = 1 := by
        intro e
        cases e (j, k) <;> simp [sg]
      simp [this]
    · intro l _ hl
      exact e_orth (j, k) (j, l) (by simpa using hl)
    · simp
  simp_rw [h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn1.ne', one_mul]

lemma e_dom {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ) (a : J → ℝ) :
    ∃ (K : ℝ) (c : J → ℝ), 0 ≤ K ∧ (∀ j, 0 ≤ c j) ∧
      ∀ z, lse v a z ^ 2 ≤ K + ∑ j, c j * z j ^ 2 := by
  obtain ⟨c, hc⟩ := e_f_bound v a
  refine ⟨2 * Real.log (Fintype.card I) ^ 2, fun j => 2 * (Fintype.card J * c j ^ 2),
    by positivity, fun j => by positivity, fun z => ?_⟩
  have h1 := e_f_lse_bd v a 1 one_pos z
  simp only [one_mul] at h1
  have h2 := hc z
  have h3 := abs_le.1 h2
  have hL : 0 ≤ Real.log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  set L := Real.log (Fintype.card I)
  set S := ∑ j, c j * |z j| with hS
  have h4 : |lse v a z| ≤ L + S := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  have h5 : S ^ 2 ≤ Fintype.card J * ∑ j, (c j * |z j|) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J)) (f := fun j => c j * |z j|)
    simpa using this
  have h6 : ∑ j, 2 * (Fintype.card J * c j ^ 2) * z j ^ 2 =
      2 * (Fintype.card J * ∑ j, (c j * |z j|) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, sq_abs]; ring
  rw [h6, ← sq_abs]
  have h7 : |lse v a z| ^ 2 ≤ (L + S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  nlinarith [sq_nonneg (L - S)]

lemma e_trunc (x R q : ℝ) (hR : 0 < R) (h : x ^ 2 ≤ q) :
    |x - max (-R) (min x R)| ≤ q / R := by
  rw [le_div_iff₀ hR]
  rcases le_total x R with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-R) x with h2 | h2
    · rw [max_eq_right h2]
      simp only [sub_self, abs_zero, zero_mul]
      nlinarith [sq_nonneg x]
    · rw [max_eq_left h2, abs_of_nonpos (by linarith)]
      nlinarith
  · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

theorem partE : CubeLimit := by
  intro I J _ _ _ v a
  obtain ⟨K, c, hK, hc, hq⟩ := e_dom v a
  have hcont := e_f_lse_cont v a
  set γ := Measure.pi fun _ : J => gaussianReal 0 1 with hγ
  have hqi : Integrable (fun z : J → ℝ => K + ∑ j, c j * z j ^ 2) γ := by
    apply (integrable_const K).add
    apply integrable_finsetSum
    intro j _
    apply Integrable.const_mul
    have h : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    exact integrable_comp_eval (μ := fun _ : J => gaussianReal 0 1) (i := j) h
  have hfi : Integrable (lse v a) γ := by
    refine (hqi.add (integrable_const (1 : ℝ))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have h1 := hq z
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [← sq_abs] at h1
    nlinarith [sq_nonneg (|lse v a z| - 1), abs_nonneg (lse v a z)]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (K + ∑ j, c j) (∫ z, (K + ∑ j, c j * z j ^ 2) ∂γ) + 1 :=
    ⟨_, rfl⟩
  have hQ1 : K + ∑ j, c j ≤ Q := by
    have := le_max_left (K + ∑ j, c j) (∫ z, (K + ∑ j, c j * z j ^ 2) ∂γ)
    linarith
  have hQ2 : ∫ z, (K + ∑ j, c j * z j ^ 2) ∂γ ≤ Q := by
    have := le_max_right (K + ∑ j, c j) (∫ z, (K + ∑ j, c j * z j ^ 2) ∂γ)
    linarith
  have hQ0 : 0 < Q := by
    have : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => hc j
    have := le_max_left (K + ∑ j, c j) (∫ z, (K + ∑ j, c j * z j ^ 2) ∂γ)
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * Q / ε := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hQR : Q / R = ε / 4 := by rw [hR]; field_simp
  set g : (J → ℝ) → ℝ := fun z => max (-R) (min (lse v a z) R) with hg
  have hgc : Continuous g := by fun_prop
  have hgR : ∀ z, |g z| ≤ R := by
    intro z
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hgi : Integrable g γ :=
    (integrable_const R).mono' hgc.aestronglyMeasurable (Eventually.of_forall hgR)
  have hw := e_weak g hgc R hgR
  rw [Metric.tendsto_nhds] at hw
  have hlim : |∫ z, lse v a z ∂γ - ∫ z, g z ∂γ| ≤ ε / 4 := by
    rw [← integral_sub hfi hgi]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ z, |lse v a z - g z| ∂γ ≤ ∫ z, (K + ∑ j, c j * z j ^ 2) / R ∂γ :=
          integral_mono (hfi.sub hgi).abs (hqi.div_const R)
            (fun z => e_trunc _ R _ hR0 (hq z))
      _ = (∫ z, (K + ∑ j, c j * z j ^ 2) ∂γ) / R := integral_div _ _
      _ ≤ Q / R := div_le_div_of_nonneg_right hQ2 hR0.le
      _ = ε / 4 := hQR
  filter_upwards [hw (ε / 4) (by positivity), eventually_gt_atTop 0] with n hn hn0
  have hN : (0 : ℝ) < 2 ^ (Fintype.card J * n) := by positivity
  have hcube : |cubeF n v a - (∑ e : J × Fin n → Bool, g (e_z n e)) /
      2 ^ (Fintype.card J * n)| ≤ ε / 4 := by
    have e1 : cubeF n v a = (∑ e : J × Fin n → Bool, lse v a (e_z n e)) /
      2 ^ (Fintype.card J * n) := rfl
    rw [e1, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e : J × Fin n → Bool, |lse v a (e_z n e) - g (e_z n e)| ≤
        ∑ e : J × Fin n → Bool, (K + ∑ j, c j * e_z n e j ^ 2) / R :=
          Finset.sum_le_sum fun e _ => e_trunc _ R _ hR0 (hq _)
      _ = (K + ∑ j, c j) * 2 ^ (Fintype.card J * n) / R := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, e_sq n hn0]
          rw [← Finset.sum_mul]
          simp
          ring
      _ ≤ Q * 2 ^ (Fintype.card J * n) / R := by gcongr
      _ = Q / R * 2 ^ (Fintype.card J * n) := by ring
      _ = _ := by rw [hQR]
  rw [Real.dist_eq] at hn ⊢
  rw [abs_le] at hcube hlim
  rw [abs_lt] at hn ⊢
  constructor <;> linarith [hcube.1, hcube.2, hlim.1, hlim.2, hn.1, hn.2]



lemma f_abs_sup {I : Type} [Fintype I] [Nonempty I] (f g : I → ℝ) (B : ℝ)
    (h : ∀ i, |f i - g i| ≤ B) : |(⨆ i, f i) - ⨆ i, g i| ≤ B := by
  have key : ∀ f g : I → ℝ, (∀ i, |f i - g i| ≤ B) → (⨆ i, f i) ≤ (⨆ i, g i) + B := by
    intro f g h
    apply ciSup_le
    intro i
    have h1 := (abs_le.1 (h i)).2
    have h2 := le_ciSup (Set.finite_range g).bddAbove i
    linarith
  have h1 := key f g h
  have h2 := key g f (fun i => by rw [abs_sub_comm]; exact h i)
  rw [abs_le]
  constructor <;> linarith

lemma f_cont_sup {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) : Continuous (fun z : J → ℝ => ⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j) := by
  have h : (fun z : J → ℝ => ⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j) =
      fun z => Finset.univ.sup' Finset.univ_nonempty
        (fun i : I => ∑ j, Real.sqrt (a j) * v i j * z j) := by
    funext z
    rw [Finset.sup'_univ_eq_ciSup]
  rw [h]
  apply Continuous.finset_sup'_apply
  intro i _
  fun_prop

lemma f_int_abs {J : Type} [Fintype J] (c : J → ℝ) :
    Integrable (fun z : J → ℝ => ∑ j, c j * |z j|)
      (Measure.pi fun _ : J => gaussianReal 0 1) := by
  apply integrable_finsetSum
  intro j _
  apply Integrable.const_mul
  have h : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  exact (integrable_comp_eval (μ := fun _ : J => gaussianReal 0 1) (i := j) h.abs)

lemma f_diff {I J : Type} [Fintype I] [Fintype J] (v : I → J → ℝ) (c d : J → ℝ) (r : ℝ)
    (h : ∀ j, |c j - d j| ≤ r) (z : J → ℝ) (i : I) :
    |∑ j, c j * v i j * z j - ∑ j, d j * v i j * z j| ≤
      ∑ j, (r * ∑ i, |v i j|) * |z j| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : c j * v i j * z j - d j * v i j * z j = (c j - d j) * v i j * z j := by ring
  rw [h1, abs_mul, abs_mul]
  have h2 : |v i j| ≤ ∑ i, |v i j| :=
    Finset.single_le_sum (f := fun i => |v i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h j) h2 (abs_nonneg _)
    ((abs_nonneg _).trans (h j))) (abs_nonneg _)

lemma f_bound {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) : ∃ c : J → ℝ, ∀ z : J → ℝ,
      |⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j| ≤ ∑ j, c j * |z j| := by
  refine ⟨fun j => (∑ j, |Real.sqrt (a j)|) * ∑ i, |v i j|, fun z => ?_⟩
  have h := f_abs_sup (fun i : I => ∑ j, Real.sqrt (a j) * v i j * z j)
    (fun i : I => ∑ j, (0 : ℝ) * v i j * z j) _
    (fun i => f_diff v (fun j => Real.sqrt (a j)) (fun _ => 0) (∑ j, |Real.sqrt (a j)|)
      (fun j => by
        rw [sub_zero]
        exact Finset.single_le_sum (f := fun j => |Real.sqrt (a j)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) z i)
  simpa using h

lemma f_int_sup {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) : Integrable (fun z : J → ℝ => ⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j)
      (Measure.pi fun _ : J => gaussianReal 0 1) := by
  obtain ⟨c, hc⟩ := f_bound v a
  refine (f_int_abs c).mono' (f_cont_sup v a).aestronglyMeasurable (Eventually.of_forall ?_)
  intro z
  exact hc z

lemma f_lse_bd {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) (β : ℝ) (hβ : 0 < β) (z : J → ℝ) :
    β * (⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j) ≤ lse (fun i j => β * v i j) a z ∧
    lse (fun i j => β * v i j) a z ≤
      β * (⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j) + Real.log (Fintype.card I) := by
  set X : I → ℝ := fun i => ∑ j, Real.sqrt (a j) * v i j * z j with hX
  have h1 : lse (fun i j => β * v i j) a z = Real.log (∑ i, Real.exp (β * X i)) := by
    unfold lse
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hpos : 0 < ∑ i, Real.exp (β * X i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := X)
    rw [← hi, Real.le_log_iff_exp_le hpos]
    exact Finset.single_le_sum (f := fun i => Real.exp (β * X i))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  · have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_log hc]
    calc ∑ i, Real.exp (β * X i) ≤ ∑ _i : I, Real.exp (β * ⨆ i, X i) := by
          apply Finset.sum_le_sum
          intro i _
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
            (le_ciSup (Set.finite_range X).bddAbove i) hβ.le)
      _ = _ := by simp; ring

lemma f_lse_cont {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) : Continuous (lse v a) := by
  unfold lse
  apply Continuous.log
  · fun_prop
  · intro z
    exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'

lemma f_lse_int {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) (β : ℝ) (hβ : 0 < β) : Integrable (lse (fun i j => β * v i j) a)
      (Measure.pi fun _ : J => gaussianReal 0 1) := by
  have h := ((f_int_sup v a).const_mul β).abs.add
    (integrable_const (Real.log (Fintype.card I)))
  refine h.mono' (f_lse_cont _ a).aestronglyMeasurable (Eventually.of_forall ?_)
  intro z
  have h1 := f_lse_bd v a β hβ z
  have h2 : 0 ≤ Real.log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have h3 := abs_le.1 (le_refl |β * ⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j|)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

lemma f_int_bd {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) (β : ℝ) (hβ : 0 < β) :
    β * gmax v a ≤ ∫ z, lse (fun i j => β * v i j) a z
      ∂(Measure.pi fun _ : J => gaussianReal 0 1) ∧
    ∫ z, lse (fun i j => β * v i j) a z ∂(Measure.pi fun _ : J => gaussianReal 0 1) ≤
      β * gmax v a + Real.log (Fintype.card I) := by
  unfold gmax
  rw [← integral_const_mul]
  constructor
  · exact integral_mono ((f_int_sup v a).const_mul β) (f_lse_int v a β hβ)
      (fun z => (f_lse_bd v a β hβ z).1)
  · have h := integral_mono (f_lse_int v a β hβ)
      (((f_int_sup v a).const_mul β).add (integrable_const (Real.log (Fintype.card I))))
      (fun z => (f_lse_bd v a β hβ z).2)
    simp only [Pi.add_apply] at h
    rw [integral_add ((f_int_sup v a).const_mul β) (integrable_const _)] at h
    simpa using h

lemma f_pos (hE : CubeLimit) (hC : CubeConc) (I J : Type) [Fintype I] [Nonempty I] [Fintype J]
    (v : I → J → ℝ) (G : Set (Equiv.Perm I × Equiv.Perm J))
    (hG : ∀ g ∈ G, ∀ i j, v (g.1 i) (g.2 j) = v i j) (htr : ∀ i i', ∃ g ∈ G, g.1 i = i')
    (a₀ a₁ : J → ℝ) (h0 : ∀ j, 0 < a₀ j) (h1 : ∀ j, 0 < a₁ j)
    (hg0 : ∀ g ∈ G, ∀ j, a₀ (g.2 j) = a₀ j) (hg1 : ∀ g ∈ G, ∀ j, a₁ (g.2 j) = a₁ j)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * gmax v a₀ + s * gmax v a₁ ≤ gmax v (fun j => (1 - s) * a₀ j + s * a₁ j) := by
  have hL : 0 ≤ Real.log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  set L := Real.log (Fintype.card I) with hLd
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨β, hβd⟩ : ∃ β, β = (L + 1) / ε := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβd]; positivity
  have hβε : β * ε = L + 1 := by rw [hβd]; field_simp
  have b0 := (f_int_bd v a₀ β hβ).1
  have b1 := (f_int_bd v a₁ β hβ).1
  have b2 := (f_int_bd v (fun j => (1 - s) * a₀ j + s * a₁ j) β hβ).2
  have key : (1 - s) * (∫ z, lse (fun i j => β * v i j) a₀ z
        ∂(Measure.pi fun _ : J => gaussianReal 0 1)) +
      s * (∫ z, lse (fun i j => β * v i j) a₁ z ∂(Measure.pi fun _ : J => gaussianReal 0 1)) -
      1 ≤ ∫ z, lse (fun i j => β * v i j) (fun j => (1 - s) * a₀ j + s * a₁ j) z
        ∂(Measure.pi fun _ : J => gaussianReal 0 1) := by
    have t0 := hE I J (fun i j => β * v i j) a₀
    have t1 := hE I J (fun i j => β * v i j) a₁
    have t2 := hE I J (fun i j => β * v i j) (fun j => (1 - s) * a₀ j + s * a₁ j)
    exact le_of_tendsto_of_tendsto (((t0.const_mul (1 - s)).add (t1.const_mul s)).sub_const 1) t2
      (hC I J (fun i j => β * v i j) G (fun g hg i j => by rw [hG g hg]) htr a₀ a₁ h0 h1 hg0 hg1
        s hs0 hs1 1 one_pos)
  have c0 := mul_le_mul_of_nonneg_left b0 (sub_nonneg.2 hs1)
  have c1 := mul_le_mul_of_nonneg_left b1 hs0
  refine le_of_mul_le_mul_left ?_ hβ
  calc β * ((1 - s) * gmax v a₀ + s * gmax v a₁) =
      (1 - s) * (β * gmax v a₀) + s * (β * gmax v a₁) := by ring
    _ ≤ β * gmax v (fun j => (1 - s) * a₀ j + s * a₁ j) + β * ε := by rw [hβε]; linarith
    _ = _ := by ring

lemma f_sqrt {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) :
    |Real.sqrt (x + ρ) - Real.sqrt x| ≤ Real.sqrt ρ := by
  have h1 : Real.sqrt x ≤ Real.sqrt (x + ρ) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (x + ρ) ≤ Real.sqrt x + Real.sqrt ρ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hρ, mul_nonneg (Real.sqrt_nonneg x)
      (Real.sqrt_nonneg ρ)]
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma f_close {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : J → ℝ) (ρ : ℝ), (∀ j, 0 ≤ a j) → 0 ≤ ρ →
      |gmax v (fun j => a j + ρ) - gmax v a| ≤ Real.sqrt ρ * C := by
  refine ⟨∫ z, ∑ j, (∑ i, |v i j|) * |z j| ∂(Measure.pi fun _ : J => gaussianReal 0 1),
    integral_nonneg fun z => Finset.sum_nonneg fun j _ => mul_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _), ?_⟩
  intro a ρ ha hρ
  unfold gmax
  rw [← integral_sub (f_int_sup v _) (f_int_sup v a), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono ((f_int_sup v _).sub (f_int_sup v a)).abs ((f_int_abs _).const_mul _)
  intro z
  refine (f_abs_sup _ _ _ (fun i => f_diff v (fun j => Real.sqrt (a j + ρ))
    (fun j => Real.sqrt (a j)) (Real.sqrt ρ) (fun j => f_sqrt (ha j) hρ) z i)).trans
    (le_of_eq ?_)
  beta_reduce
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem partF : CubeLimit → CubeConc → ConcIneq := by
  intro hE hC I J _ _ _ v G hG htr
  constructor
  · intro a ha b hb p q hp hq _
    refine ⟨fun j => ?_, fun g hg j => ?_⟩
    · exact add_nonneg (mul_nonneg hp (ha.1 j)) (mul_nonneg hq (hb.1 j))
    · simp only [Pi.add_apply, Pi.smul_apply, ha.2 g hg, hb.2 g hg]
  · intro a ha b hb p q hp hq hpq
    obtain ⟨C, hC0, hCl⟩ := f_close v
    have hp1 : p = 1 - q := by linarith
    subst hp1
    simp only [smul_eq_mul]
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, hr⟩ : ∃ r, r = ε / (2 * C + 1) := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; positivity
    have hrC : r * (2 * C + 1) = ε := by rw [hr]; field_simp
    have hρ : 0 < r ^ 2 := by positivity
    have h1 := f_pos hE hC I J v G hG htr (fun j => a j + r ^ 2) (fun j => b j + r ^ 2)
      (fun j => add_pos_of_nonneg_of_pos (ha.1 j) hρ)
      (fun j => add_pos_of_nonneg_of_pos (hb.1 j) hρ)
      (fun g hg j => by rw [ha.2 g hg]) (fun g hg j => by rw [hb.2 g hg]) q hq (by linarith)
    have ea := hCl a (r ^ 2) ha.1 hρ.le
    have eb := hCl b (r ^ 2) hb.1 hρ.le
    have ec := hCl ((1 - q) • a + q • b) (r ^ 2)
      (fun j => add_nonneg (mul_nonneg hp (ha.1 j)) (mul_nonneg hq (hb.1 j))) hρ.le
    have e1 : (fun j => (1 - q) * (a j + r ^ 2) + q * (b j + r ^ 2)) =
        fun j => ((1 - q) • a + q • b) j + r ^ 2 := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1] at h1
    rw [Real.sqrt_sq hr0.le] at ea eb ec
    have ea' := mul_le_mul_of_nonneg_left (abs_le.1 ea).1 hp
    have eb' := mul_le_mul_of_nonneg_left (abs_le.1 eb).1 hq
    have ec' := (abs_le.1 ec).2
    nlinarith




section PartB
open Finset

theorem b_mp {J J' : Type} [Fintype J] [Fintype J'] (f : J → J') (hf : Function.Injective f) :
    MeasurePreserving (fun (A : J' → ℝ) z => A (f z))
      (Measure.pi fun _ : J' => gaussianReal 0 1) (Measure.pi fun _ : J => gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  have indep : iIndepFun (fun (z : J') (A : J' → ℝ) => A z)
      (Measure.pi fun _ : J' => gaussianReal 0 1) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : J' => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := (indep.precomp hf).map_fun_eq_pi_map
    (fun z => (measurable_pi_apply (f z)).aemeasurable)
  refine h.trans ?_
  congr 1
  funext z
  exact (measurePreserving_eval (α := fun _ => ℝ)
    (fun _ : J' => gaussianReal 0 1) (f z)).map_eq

theorem b_tr {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {T : Ω → Ω'} (hT : MeasurePreserving T μ ν) {g : Ω' → ℝ}
    (hg : Integrable g ν) :
    Integrable (fun x => g (T x)) μ ∧ ∫ x, g (T x) ∂μ = ∫ y, g y ∂ν := by
  refine ⟨(hT.integrable_comp hg.aestronglyMeasurable).mpr hg, ?_⟩
  have := integral_map hT.measurable.aemeasurable
    (f := g) (by rw [hT.map_eq]; exact hg.aestronglyMeasurable)
  rw [hT.map_eq] at this
  exact this.symm

theorem b_sup_int {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] [Nonempty ι]
    (f : ι → Ω → ℝ) (hm : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => ⨆ i, f i x) μ := by
  have hs : Integrable (fun x => ∑ i, |f i x|) μ :=
    integrable_finsetSum _ fun i _ => (hi i).abs
  refine hs.mono' (Measurable.iSup hm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have b (i) : |f i x| ≤ ∑ i, |f i x| :=
    single_le_sum (f := fun i => |f i x|) (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    exact (abs_le.mp (b i)).1.trans
      (le_ciSup (f := fun i => f i x) (Set.finite_range _).bddAbove i)
  · exact ciSup_le fun i => (abs_le.mp (b i)).2

theorem b_cell {J : Type} [Fintype J] (z : J) :
    Integrable (fun A : J → ℝ => A z) (Measure.pi fun _ : J => gaussianReal 0 1) := by
  have h : MeasurePreserving (fun A : J → ℝ => A z) (Measure.pi fun _ : J => gaussianReal 0 1)
      (gaussianReal 0 1) := measurePreserving_eval (α := fun _ => ℝ)
        (fun _ : J => gaussianReal 0 1) z
  have l : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (IsGaussian.memLp_id (gaussianReal 0 1) 1 (by simp)).integrable le_rfl
  exact (b_tr h l).1

theorem b_msum_int {n k : ℕ} [Nonempty (Sl n k)] :
    Integrable (msum n k) (Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1) := by
  unfold msum
  exact b_sup_int (fun (p : Sl n k × Sl n k) (A : GaussianMatrix n) =>
    ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, A (i, j)) (fun p => by fun_prop)
    (fun p => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => b_cell (i,j))

theorem b_gmax_int {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (v : I → J → ℝ)
    (a : J → ℝ) : Integrable (fun z : J → ℝ => ⨆ i : I, ∑ j, Real.sqrt (a j) * v i j * z j)
      (Measure.pi fun _ : J => gaussianReal 0 1) :=
  b_sup_int (fun (i : I) (z : J → ℝ) => ∑ j, Real.sqrt (a j) * v i j * z j)
    (fun i => by fun_prop)
    (fun i => integrable_finsetSum _ fun j _ => (b_cell j).const_mul _)

theorem b_ite {α β : Type} [Fintype α] [Fintype β] (S : Finset α) (T : Finset β)
    (f : α → β → ℝ) : ∑ i, ∑ j, (if i ∈ S ∧ j ∈ T then (1:ℝ) else 0) * f i j =
      ∑ i ∈ S, ∑ j ∈ T, f i j := by
  rw [← univ_inter S, ← sum_ite_mem]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · simp [h, sum_ite_mem]
  · simp [h]

theorem b_perm {m : ℕ} (S T : Finset (Fin m)) (h : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin m), ∀ x, σ x ∈ T ↔ x ∈ S := by
  let e : {x // x ∈ S} ≃ {x // x ∈ T} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, fun x => ⟨fun hx => ?_, fun hx => e.extendSubtype_mem x hx⟩⟩
  by_contra hn
  exact e.extendSubtype_not_mem x hn hx

noncomputable def b_img {m j : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Sl m j) where
  toFun R := ⟨R.1.map σ.toEmbedding, by rw [card_map, R.2]⟩
  invFun R := ⟨R.1.map σ.symm.toEmbedding, by rw [card_map, R.2]⟩
  left_inv R := by ext x; simp [mem_map_equiv]
  right_inv R := by ext x; simp [mem_map_equiv]

theorem b_img_mem {m j : ℕ} (σ : Equiv.Perm (Fin m)) (R : Sl m j) (x : Fin m) :
    σ x ∈ (b_img σ R).1 ↔ x ∈ R.1 := by
  simp [b_img, mem_map_equiv]

abbrev BI (K m j : ℕ) := (Fin K → Sl m j) × (Fin K → Sl m j)
abbrev BJ (K m : ℕ) := (Fin K × Fin m) × (Fin K × Fin m)

noncomputable def bv (K m j : ℕ) (p : BI K m j) (c : BJ K m) : ℝ :=
  if c.1.2 ∈ (p.1 c.1.1).1 ∧ c.2.2 ∈ (p.2 c.2.1).1 then 1 else 0

def bG (K m j : ℕ) : Set (Equiv.Perm (BI K m j) × Equiv.Perm (BJ K m)) :=
  {g | (∀ p c, bv K m j (g.1 p) (g.2 c) = bv K m j p c) ∧
    ∀ c, (g.2 c).1.1 = c.1.1 ∧ (g.2 c).2.1 = c.2.1}

theorem b_trans (K m j : ℕ) (p q : BI K m j) : ∃ g ∈ bG K m j, g.1 p = q := by
  choose s hs using fun l => b_perm (p.1 l).1 (q.1 l).1 ((p.1 l).2.trans (q.1 l).2.symm)
  choose t ht using fun l => b_perm (p.2 l).1 (q.2 l).1 ((p.2 l).2.trans (q.2 l).2.symm)
  refine ⟨((Equiv.piCongrRight fun l => b_img (s l)).prodCongr
      (Equiv.piCongrRight fun l => b_img (t l)),
    (Equiv.prodShear (Equiv.refl (Fin K)) s).prodCongr
      (Equiv.prodShear (Equiv.refl (Fin K)) t)), ⟨?_, ?_⟩, ?_⟩
  · intro r c
    unfold bv
    have e1 := b_img_mem (s c.1.1) (r.1 c.1.1) c.1.2
    have e2 := b_img_mem (t c.2.1) (r.2 c.2.1) c.2.2
    exact if_congr (and_congr e1 e2) rfl rfl
  · intro c
    exact ⟨rfl, rfl⟩
  · apply Prod.ext
    · funext l
      apply Subtype.ext
      ext x
      obtain ⟨y,rfl⟩ := (s l).surjective x
      exact (b_img_mem (s l) (p.1 l) y).trans (hs l y).symm
    · funext l
      apply Subtype.ext
      ext x
      obtain ⟨y,rfl⟩ := (t l).surjective x
      exact (b_img_mem (t l) (p.2 l) y).trans (ht l y).symm

noncomputable def bbig {K m j : ℕ} (P : Fin K → Sl m j) : Finset (Fin K × Fin m) :=
  univ.filter fun c => c.2 ∈ (P c.1).1

theorem bbig_card {K m j : ℕ} (P : Fin K → Sl m j) : (bbig P).card = K * j := by
  unfold bbig
  rw [card_filter, Fintype.sum_prod_type]
  have (l : Fin K) : ∑ i : Fin m, (if i ∈ (P l).1 then 1 else 0) = j := by
    rw [sum_ite_mem, univ_inter, ← card_eq_sum_ones, (P l).2]
  simp only [this]
  simp

theorem b_upper {K m j : ℕ} [Nonempty (Sl m j)]
    [Nonempty (Sl (K*m) (K*j))] :
    gmax (bv K m j) (fun _ => (K:ℝ)⁻¹) ≤ (Real.sqrt K)⁻¹ * em (K*m) (K*j) := by
  let e : Fin K × Fin m ≃ Fin (K*m) := finProdFinEquiv
  let f (c : BJ K m) : Fin (K*m) × Fin (K*m) := (e c.1, e c.2)
  have hf : Function.Injective f := fun a b h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  obtain ⟨i1,e1⟩ := b_tr (b_mp f hf) (b_gmax_int (bv K m j) (fun _ => (K:ℝ)⁻¹))
  unfold gmax em
  rw [← e1, ← integral_const_mul]
  refine integral_mono i1 (b_msum_int.const_mul _) fun A => ?_
  refine ciSup_le fun p => ?_
  have hc (P : Fin K → Sl m j) : ((bbig P).map e.toEmbedding).card = K * j := by
    rw [card_map, bbig_card]
  have le : ∑ i ∈ (bbig p.1).map e.toEmbedding, ∑ i' ∈ (bbig p.2).map e.toEmbedding, A (i, i') ≤
      msum (K*m) (K*j) A :=
    le_ciSup (f := fun p : Sl (K*m) (K*j) × Sl (K*m) (K*j) =>
      ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, A (i, j)) (Set.finite_range _).bddAbove
      (⟨_, hc p.1⟩, ⟨_, hc p.2⟩)
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left le (show 0 ≤ (Real.sqrt K)⁻¹ by positivity))
  simp only [sum_map]
  rw [Real.sqrt_inv, ← b_ite, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c' _ => ?_
  rw [mul_assoc]
  congr 2
  simp [bv, bbig]

theorem b_lower {K m j : ℕ} [NeZero K] [Nonempty (Sl m j)] (τ : Fin K) :
    (K:ℝ) * em m j ≤ gmax (bv K m j) (fun c => if c.2.1 = c.1.1 + τ then 1 else 0) := by
  let f (l : Fin K) (c : Fin m × Fin m) : BJ K m := ((l, c.1), (l + τ, c.2))
  have hf (l) : Function.Injective (f l) := fun a b h =>
    Prod.ext (congrArg (fun c => c.1.2) h) (congrArg (fun c => c.2.2) h)
  have tr (l) := b_tr (b_mp (f l) (hf l)) (b_msum_int (n := m) (k := j))
  have s : ∑ l : Fin K, ∫ z : BJ K m → ℝ, msum m j (fun c => z (f l c))
      ∂(Measure.pi fun _ : BJ K m => gaussianReal 0 1) = (K:ℝ) * em m j := by
    rw [sum_congr rfl fun l _ => (tr l).2]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  rw [← s, ← integral_finsetSum _ fun l _ => (tr l).1]
  unfold gmax
  refine integral_mono (integrable_finsetSum _ fun l _ => (tr l).1) (b_gmax_int _ _) fun z => ?_
  choose p hp using fun l : Fin K => exists_eq_ciSup_of_finite
    (f := fun p : Sl m j × Sl m j => ∑ i ∈ p.1.1, ∑ i' ∈ p.2.1, z (f l (i, i')))
  let q : BI K m j := (fun l => (p l).1, fun l => (p (l - τ)).2)
  refine le_trans (le_of_eq ?_) (le_ciSup (f := fun q : BI K m j =>
    ∑ c, Real.sqrt (if c.2.1 = c.1.1 + τ then 1 else 0) * bv K m j q c * z c)
    (Set.finite_range _).bddAbove q)
  change _ = ∑ c, Real.sqrt (if c.2.1 = c.1.1 + τ then 1 else 0) * bv K m j q c * z c
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  have e : msum m j (fun c => z (f l c)) =
      ∑ i ∈ (p l).1.1, ∑ i' ∈ (p l).2.1, z (f l (i, i')) := (hp l).symm
  rw [e, ← b_ite]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single (l + τ)]
  · refine sum_congr rfl fun i' _ => ?_
    simp [bv, q, f]
  · intro l' _ h
    refine sum_eq_zero fun i' _ => ?_
    simp [h]
  · intro h
    exact absurd (mem_univ _) h

theorem partB : ConcIneq → BlockIneq := by
  intro hC K m j hK hj
  have : NeZero K := ⟨hK.ne'⟩
  have ne {n k : ℕ} (h : k ≤ n) : Nonempty (Sl n k) := by
    obtain ⟨J,hJ⟩ : ((univ : Finset (Fin n)).powersetCard k).Nonempty :=
      powersetCard_nonempty.mpr (by simpa using h)
    exact ⟨⟨J,(mem_powersetCard.mp hJ).2⟩⟩
  have n1 := ne hj
  have n2 := ne (Nat.mul_le_mul_left K hj)
  have Kp : 0 < (K:ℝ) := by exact_mod_cast hK
  have conc := hC (BI K m j) (BJ K m) (bv K m j) (bG K m j) (fun g hg => hg.1)
    (b_trans K m j)
  let a (τ : Fin K) (c : BJ K m) : ℝ := if c.2.1 = c.1.1 + τ then 1 else 0
  have J := conc.le_map_sum (t := univ) (w := fun _ : Fin K => (K:ℝ)⁻¹) (p := a)
    (fun _ _ => by positivity)
    (by simp [Kp.ne'])
    (fun τ _ => ⟨fun c => by unfold a; split <;> norm_num, fun g hg c => by
      unfold a; rw [(hg.2 c).1, (hg.2 c).2]⟩)
  have av : ∑ τ : Fin K, (K:ℝ)⁻¹ • a τ = fun _ => (K:ℝ)⁻¹ := by
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_sum, sum_eq_single (c.2.1 - c.1.1)]
    · simp [a]
    · intro τ _ h
      refine if_neg fun h' => h ?_
      rw [h', add_sub_cancel_left]
    · intro h
      exact absurd (mem_univ _) h
  rw [av] at J
  have L : (K:ℝ) * em m j ≤ ∑ τ : Fin K, (K:ℝ)⁻¹ • gmax (bv K m j) (a τ) := by
    calc
      _ = ∑ _τ : Fin K, (K:ℝ)⁻¹ • ((K:ℝ) * em m j) := by
        simp [Kp.ne']
      _ ≤ _ := sum_le_sum fun τ _ =>
        smul_le_smul_of_nonneg_left (b_lower τ) (by positivity)
  have F := (L.trans J).trans b_upper
  have sp : 0 < Real.sqrt K := Real.sqrt_pos.mpr Kp
  rw [inv_mul_eq_div, le_div_iff₀ sp] at F
  linarith

end PartB


section PartA
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H1.lean (via LTS Wiki)
private theorem a_entropy : ∀ n k : ℕ, 0 < n → k ≤ n → ∀ T : ℝ, 0 < T → ∀ A : GaussianMatrix n,
    |Real.sqrt (n : ℝ) * largestAverage k A -
      (T / (n : ℝ)) * Real.log (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
            ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))))| ≤ 2 * T := by
  intro n k hn hk T hT A
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hs : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  let D := S ×ˢ S
  let val (x : Finset (Fin n) × Finset (Fin n)) :=
    (∑ i ∈ x.1, ∑ j ∈ x.2, A (i,j)) / (k : ℝ)^2
  obtain ⟨x,hx,maximal⟩ := D.exists_max_image val (hs.product hs)
  have sup : largestAverage k A = val x := by
    apply IsGreatest.csSup_eq
    constructor
    · obtain ⟨hi,hj⟩ := mem_product.mp hx
      exact ⟨x.1,x.2,(mem_powersetCard.mp hi).2,(mem_powersetCard.mp hj).2,rfl⟩
    · rintro b ⟨I,J,hi,hj,rfl⟩
      exact maximal (I,J) (mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hi⟩,
        mem_powersetCard.mpr ⟨subset_univ _,hj⟩⟩)
  let w (y : Finset (Fin n) × Finset (Fin n)) :=
    Real.exp ((n : ℝ) / T * (Real.sqrt n * val y))
  have wp (y) : 0 < w y := Real.exp_pos _
  have small : w x ≤ ∑ y ∈ D, w y := single_le_sum (fun y _ => (wp y).le) hx
  have hc : S.card ≤ 2 ^ n := by
    have hsub : S ⊆ (Finset.univ : Finset (Fin n)).powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    simpa using card_le_card hsub
  have large : (∑ y ∈ D, w y) ≤ ((2 : ℝ)^n)^2 * w x := by
    calc
      _ ≤ D.card • w x := by
        apply sum_le_card_nsmul
        intro y hy
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (maximal y hy) (Real.sqrt_nonneg _)) (by positivity))
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (wp x).le
        change ((S ×ˢ S).card : ℝ) ≤ _
        rw [card_product,pow_two]
        exact_mod_cast Nat.mul_le_mul hc hc
  have eq : T / (n : ℝ) * Real.log (w x) = Real.sqrt n * val x := by
    unfold w
    rw [Real.log_exp]
    field_simp
  have lo := mul_le_mul_of_nonneg_left (Real.log_le_log (wp x) small)
    (show 0 ≤ T / (n : ℝ) by positivity)
  have hi := mul_le_mul_of_nonneg_left (Real.log_le_log ((wp x).trans_le small) large)
    (show 0 ≤ T / (n : ℝ) by positivity)
  rw [Real.log_mul (by positivity) (wp x).ne',Real.log_pow,Real.log_pow,mul_add,eq] at hi
  rw [eq] at lo
  have bound : T / (n : ℝ) * ((↑(2 : ℕ) : ℝ) * (n * Real.log 2)) ≤ 2 * T := by
    have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    push_cast
    calc
      _ = 2*T * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  rw [sup,← Finset.sum_product']
  change |Real.sqrt n * val x - T / (n : ℝ) * Real.log (∑ y ∈ D, w y)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr lo)]
  linarith only [hi,bound]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H4.lean (via LTS Wiki)
private theorem a_step1 : ∀ n k : ℕ, 0 < k → k ≤ n → ∀ g : ℝ, 0 < g →
    2*g ≤ (k:ℝ) / n → (k:ℝ) / n ≤ 1 - 2*g → ∀ x : Fin n → ℝ,
    ∃ I : Finset (Fin n), I.card = k ∧
      g * (∑ i, |x i|) - |∑ i, x i| ≤ ∑ i ∈ I, x i := by
  intro n k hk hn g hg hlo hhi x
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hn
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hs : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hn)
  obtain ⟨I,hi,hmax⟩ := S.exists_max_image (fun I => ∑ i ∈ I, x i) hs
  have hic := (mem_powersetCard.mp hi).2
  obtain ⟨a,ha,hmin⟩ := I.exists_min_image x (card_pos.mp (hic.symm ▸ hk))
  have outside (j : Fin n) (hj : j ∉ I) : x j ≤ x a := by
    have mem : insert j (I.erase a) ∈ S := by
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _,?_⟩
      rw [card_insert_of_notMem (fun h => hj (mem_erase.mp h).2),card_erase_of_mem ha,hic]
      omega
    have h := hmax _ mem
    rw [sum_insert (fun h => hj (mem_erase.mp h).2)] at h
    linarith only [h,sum_erase_add I x ha]
  let s (i : Fin n) := if 0 ≤ x i then g else -g
  have hsg (i) : -g ≤ s i ∧ s i ≤ g := by unfold s; split <;> constructor <;> linarith
  let b := ((k:ℝ) - ∑ i, s i) / n
  have hb : g ≤ b ∧ b ≤ 1 - g := by
    have hu : ∑ i, s i ≤ (n:ℝ)*g := by
      simpa using sum_le_sum (s := univ) (fun i _ => (hsg i).2)
    have hl : (n:ℝ)*(-g) ≤ ∑ i, s i := by
      simpa using sum_le_sum (s := univ) (fun i _ => (hsg i).1)
    exact ⟨(le_div_iff₀ hn').mpr (by linarith only [(le_div_iff₀ hn').mp hlo,hu]),
      (div_le_iff₀ hn').mpr (by linarith only [(div_le_iff₀ hn').mp hhi,hl])⟩
  let w (i) := b + s i
  have mass : (∑ i, w i) = (k:ℝ) := by
    simp only [w,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,b]
    field_simp
    ring
  have best : ∑ i, w i * (x i - x a) ≤ ∑ i ∈ I, (x i - x a) := by
    rw [← univ_inter I,← sum_ite_mem]
    apply sum_le_sum
    intro i _
    by_cases h : i ∈ I
    · rw [if_pos h]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (hmin _ h)) (by unfold w; linarith [(hsg i).2])
    · rw [if_neg h]
      exact mul_nonpos_of_nonneg_of_nonpos (by unfold w; linarith [(hsg i).1])
        (sub_nonpos.mpr (outside _ h))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,sum_const,hic,nsmul_eq_mul] at best
  have eq (i) : w i * x i = b * x i + g * |x i| := by
    unfold w s
    split
    · rename_i h
      rw [abs_of_nonneg h]; ring
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]; ring
  simp only [eq,sum_add_distrib,← mul_sum] at best
  have hh : |b * ∑ i, x i| ≤ |∑ i, x i| := by
    rw [abs_mul,abs_of_nonneg (hg.le.trans hb.1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  exact ⟨I,hic,by linarith only [best,hh,neg_le_abs (b * ∑ i, x i)]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H4.lean (via LTS Wiki)
private theorem a_step2 : ∀ n k : ℕ, 0 < k → k ≤ n → ∀ A : GaussianMatrix n,
    ∀ I J : Finset (Fin n), I.card = k → J.card = k → ∀ b : ℝ, 0 ≤ b →
    (n:ℝ) * b ≤ (∑ i ∈ I, (∑ j ∈ J, A (i,j)) / Real.sqrt k) →
    b ≤ Real.sqrt n * largestAverage k A := by
  intro n k hk hn A I J hi hj b hb h
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  let f (z : Finset (Fin n) × Finset (Fin n)) :=
    (∑ i ∈ z.1, ∑ j ∈ z.2, A (i,j)) / (k:ℝ)^2
  have le : f (I,J) ≤ largestAverage k A := by
    unfold largestAverage
    refine le_csSup ?_ ⟨I,J,hi,hj,rfl⟩
    refine (Set.finite_range f).bddAbove.mono ?_
    rintro _ ⟨s,t,_,_,rfl⟩
    exact ⟨(s,t),rfl⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left le (Real.sqrt_nonneg _))
  change b ≤ Real.sqrt n * ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k:ℝ)^2)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [← sum_div] at h
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast hn
  have h' := (le_div_iff₀ (Real.sqrt_pos.mpr hkp)).mp
    ((mul_le_mul_of_nonneg_right hkn hb).trans h)
  calc
    _ = Real.sqrt k * ((k:ℝ) * b * Real.sqrt k) := by
      rw [← mul_assoc, mul_right_comm, Real.mul_self_sqrt hkp.le]
      ring
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hkn) h' (by positivity) (Real.sqrt_nonneg _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H4.lean (via LTS Wiki)
private theorem a_step3 : ∀ n : ℕ, ∀ J : Finset (Fin n), 0 < J.card →
    let X (i : Fin n) (A : GaussianMatrix n) := (∑ j ∈ J, A (i,j)) / Real.sqrt J.card
    (∀ i, HasLaw (X i) (gaussianReal 0 1) (standardLaw n)) ∧
      Pairwise (fun i j => IndepFun (X i) (X j) (standardLaw n)) := by
  intro n J hj X
  have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
  let f (z : Fin n × Fin n) (A : GaussianMatrix n) := A z
  have mf (z) : Measurable (f z) := measurable_pi_apply _
  have indep : iIndepFun f (standardLaw n) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : Fin n × Fin n => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  constructor
  · intro i
    have r : iIndepFun (fun j => f (i,j)) (standardLaw n) :=
      indep.precomp (g := fun j => (i,j)) (fun _ _ h => congrArg Prod.snd h)
    have add (s : Finset (Fin n)) :
        (standardLaw n).map (∑ j ∈ s, f (i,j)) = gaussianReal 0 (s.card : ℝ≥0) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [sum_empty,card_empty,Nat.cast_zero,gaussianReal_zero_var]
        change (standardLaw n).map (fun _ => (0:ℝ)) = _
        simpa only [this.measure_univ,one_smul] using Measure.map_const (standardLaw n) (0:ℝ)
      | @insert j s hj ih =>
        rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
        have e : (standardLaw n).map (f (i,j)) = gaussianReal 0 1 :=
          (measurePreserving_eval (α := fun _ => ℝ)
            (fun _ : Fin n × Fin n => gaussianReal 0 1) (i,j)).map_eq
        rw [add_comm]
        simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
          (r.indepFun_finsetSum_of_notMem (fun _ => mf _) hj) ih e
    have law : HasLaw (fun A : GaussianMatrix n => ∑ j ∈ J, A (i,j))
        (gaussianReal 0 J.card) (standardLaw n) := by
      have he : (fun A : GaussianMatrix n => ∑ j ∈ J, A (i,j)) = ∑ j ∈ J, f (i,j) := by
        funext A
        simp [f]
      exact ⟨(Finset.measurable_sum J fun j _ => mf (i,j)).aemeasurable,by rw [he]; exact add J⟩
    have v : NNReal.mk ((Real.sqrt (J.card:ℝ))^2) (sq_nonneg _) = J.card := by
      ext
      simp [Real.sq_sqrt]
    have h := gaussianReal_div_const law (Real.sqrt J.card)
    rw [zero_div,v,div_self (by positivity)] at h
    exact h
  · let row (i : Fin n) := Finset.univ.filter (fun z : Fin n × Fin n => z.1 = i)
    let sumRow (i : Fin n) (y : row i → ℝ) :=
      (∑ j ∈ J, y ⟨(i,j),by simp [row]⟩) / Real.sqrt J.card
    have ms (i) : Measurable (sumRow i) := by unfold sumRow; fun_prop
    intro i j h
    have dis : Disjoint (row i) (row j) := by
      apply disjoint_left.mpr
      intro z hi hj
      exact h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    exact (indep.indepFun_finset _ _ dis mf).comp (ms i) (ms j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H4.lean (via LTS Wiki)
private theorem a_step4 : ∃ d : ℝ, 0 < d ∧ ∀ X : (n : ℕ) → Fin n → GaussianMatrix n → ℝ,
    (∀ᶠ n in atTop, (∀ i, HasLaw (X n i) (gaussianReal 0 1) (standardLaw n)) ∧
      Pairwise (fun i j => IndepFun (X n i) (X n j) (standardLaw n))) →
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ => standardLaw n {A |
      (∑ i, |X n i A|) < (n:ℝ) * d ∨ (n:ℝ) * δ < |∑ i, X n i A|}) atTop (𝓝 0) := by
  let μ := gaussianReal 0 1
  have lp : MemLp (id : ℝ → ℝ) 2 μ := IsGaussian.memLp_id _ _ (by norm_num)
  let m := ∫ x : ℝ, |x| ∂μ
  have pos : 0 < m := by
    refine lt_of_le_of_ne (integral_nonneg (fun _ => abs_nonneg _)) ?_
    intro h
    have hz : (fun x : ℝ => |x|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
        (lp.abs.integrable (by norm_num))).mp h.symm
    have eq : (id : ℝ → ℝ) =ᵐ[μ] 0 := hz.mono fun _ hx => abs_eq_zero.mp hx
    have he := variance_congr eq
    rw [variance_zero] at he
    unfold μ at he
    rw [variance_id_gaussianReal] at he
    norm_num at he
  refine ⟨m/2,half_pos pos,?_⟩
  intro X hx δ hδ
  have weak (u : ℝ → ℝ) (hu : Measurable u) (hp : MemLp u 2 μ) (b : ℝ) (hb : 0 < b) :
      Tendsto (fun n => standardLaw n {A |
        (n:ℝ)*b ≤ |(∑ i, u (X n i A)) - (n:ℝ)*(∫ x, u x ∂μ)|}) atTop (𝓝 0) := by
    have hv := ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := (variance u μ / b^2))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [ENNReal.ofReal_zero] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hx,eventually_gt_atTop 0] with n hn hn'
    have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
    let Y (i : Fin n) := u ∘ X n i
    have hy (i) : MemLp (Y i) 2 (standardLaw n) := by
      apply (memLp_map_measure_iff hu.aestronglyMeasurable (hn.1 i).aemeasurable).mp
      rw [(hn.1 i).map_eq]
      exact hp
    have hyi (i) : (∫ x, Y i x ∂standardLaw n) = ∫ x, u x ∂μ :=
      (hn.1 i).integral_comp hu.aestronglyMeasurable
    have hyv (i) : variance (Y i) (standardLaw n) = variance u μ := by
      unfold Y
      rw [← variance_map hu.aemeasurable (hn.1 i).aemeasurable,(hn.1 i).map_eq]
    have av : (∫ A, ∑ i, Y i A ∂standardLaw n) = (n:ℝ)*(∫ x, u x ∂μ) := by
      rw [integral_finsetSum _ (fun i _ => (hy i).integrable (by norm_num))]
      simp [hyi]
    have v : variance (fun A => ∑ i, Y i A) (standardLaw n) = (n:ℝ)*variance u μ := by
      have eq : (fun A => ∑ i, Y i A) = ∑ i, Y i := by ext; simp
      rw [eq,IndepFun.variance_sum (fun i _ => hy i) (fun i _ j _ h =>
        (hn.2 h).comp hu hu)]
      simp [hyv]
    have bound := meas_ge_le_variance_div_sq
      (memLp_finsetSum univ (fun i _ => hy i)) (show 0 < (n:ℝ)*b by positivity)
    rw [av,v,show (n:ℝ)*variance u μ / ((n:ℝ)*b)^2 = variance u μ / b^2 / n by
      have hnp : 0 < (n:ℝ) := by exact_mod_cast hn'
      field_simp] at bound
    exact bound
  have p := weak (fun x => |x|) measurable_id.abs lp.abs (m/2) (half_pos pos)
  have q := weak id measurable_id lp δ hδ
  have both := p.add q
  rw [zero_add] at both
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds both
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (measure_union_le _ _)
  apply measure_mono
  intro A h
  rcases h with h|h
  · apply Or.inl
    change (n:ℝ)*(m/2) ≤ |(∑ i, |X n i A|) - (n:ℝ)*m|
    apply le_trans _ (neg_le_abs _)
    linarith only [h]
  · apply Or.inr
    have z : (∫ x, id x ∂μ) = 0 := integral_id_gaussianReal
    change (n:ℝ)*δ ≤ |(∑ i, X n i A) - (n:ℝ)*(∫ x, id x ∂μ)|
    rw [z,mul_zero,sub_zero]
    exact h.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H4.lean (via LTS Wiki)
private theorem a_positive : ∀ α : ℝ, 0 < α → α < 1 → ∃ b : ℝ, 0 < b ∧
    Tendsto (fun n : ℕ => standardLaw n {A |
      Real.sqrt (n : ℝ) * largestAverage ⌊α * (n : ℝ)⌋₊ A < b}) atTop (𝓝 0) := by
  have select := a_step1
  have scale := a_step2
  have law := a_step3
  have weak := a_step4
  intro α ha hb
  let k (n : ℕ) := ⌊α * (n:ℝ)⌋₊
  have hk (n) : k n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  have ex (n) : ∃ J : Finset (Fin n), J.card = k n := by
    have h : ((univ : Finset (Fin n)).powersetCard (k n)).Nonempty :=
      powersetCard_nonempty.mpr (by simpa using hk n)
    obtain ⟨J,hJ⟩ := h
    exact ⟨J,(mem_powersetCard.mp hJ).2⟩
  choose J hj using ex
  let g := min α (1-α) / 4
  have hg : 0 < g := div_pos (lt_min ha (by linarith)) (by norm_num)
  have good : ∀ᶠ n : ℕ in atTop, 0 < k n ∧ 2*g ≤ (k n:ℝ) / n ∧ (k n:ℝ) / n ≤ 1 - 2*g := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/α)),
      eventually_gt_atTop 0] with n hl hn
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    have h1 : α/2 ≤ (k n:ℝ) / n := by
      apply (le_div_iff₀ hnr).mpr
      have h := Nat.lt_floor_add_one (α * (n:ℝ))
      unfold k
      linarith [(div_le_iff₀ ha).mp hl]
    have h2 : (k n:ℝ) / n ≤ α :=
      (div_le_iff₀ hnr).mpr (Nat.floor_le (by positivity))
    have h3 := min_le_left α (1-α)
    have h4 := min_le_right α (1-α)
    refine ⟨?_,by unfold g; linarith,by unfold g; linarith⟩
    have hpos := (lt_div_iff₀ hnr).mp ((half_pos ha).trans_le h1)
    rw [zero_mul] at hpos
    exact_mod_cast hpos
  let X (n : ℕ) (i : Fin n) (A : GaussianMatrix n) :=
    (∑ j ∈ J n, A (i,j)) / Real.sqrt (k n)
  obtain ⟨d,hd,h⟩ := weak
  let b := g*d/2
  have hp : 0 < b := by unfold b; positivity
  refine ⟨b,hp,?_⟩
  have w := h X (by
    filter_upwards [good] with n hn
    have hl := law n (J n) (by rw [hj]; exact hn.1)
    rw [hj] at hl
    exact hl) b hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [good] with n hn
  apply measure_mono
  intro A hA
  by_contra bad
  change ¬ ((∑ i, |X n i A|) < (n:ℝ)*d ∨ (n:ℝ)*b < |∑ i, X n i A|) at bad
  push Not at bad
  obtain ⟨h1,h2⟩ := bad
  obtain ⟨I,hi,hs⟩ := select n _ hn.1 (hk n) g hg hn.2.1 hn.2.2 (fun i => X n i A)
  apply (not_lt_of_ge (scale n _ hn.1 (hk n) A I (J n) hi (hj n) b hp.le ?_)) hA
  apply le_trans _ hs
  calc
    _ = g * ((n:ℝ) * d) - (n:ℝ) * b := by unfold b; ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left h1 hg.le) h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H1.lean (via LTS Wiki)
private theorem a_rotationLaw (n : ℕ) (t : ℝ) :
    ((standardLaw n).prod (standardLaw n)).map (ContinuousLinearMap.rotation t) =
      (standardLaw n).prod (standardLaw n) := by
  let f (z : Fin n × Fin n) (A : GaussianMatrix n) := A z
  have law (z) : HasLaw (f z) (gaussianReal 0 1) (standardLaw n) :=
    ⟨(measurable_pi_apply z).aemeasurable,(measurePreserving_eval (α := fun _ => ℝ)
      (fun _ : Fin n × Fin n => gaussianReal 0 1) z).map_eq⟩
  have indep : iIndepFun f (standardLaw n) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : Fin n × Fin n => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hg (z) : HasGaussianLaw (f z) (standardLaw n) := by
    constructor
    rw [(law z).map_eq]
    infer_instance
  have : IsGaussian (standardLaw n) := by
    have h := (indep.hasGaussianLaw hg).isGaussian_map
    change IsGaussian ((standardLaw n).map id) at h
    rwa [Measure.map_id] at h
  apply IsGaussian.map_rotation_eq_self
  have h := (IsGaussian.memLp_id (standardLaw n) 1 (by simp)).integrable le_rfl
  ext z
  rw [eval_integral (fun i => h.eval i) z]
  exact (law z).integral_eq.trans integral_id_gaussianReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H1.lean (via LTS Wiki)
private theorem a_averageSix {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Integrable f μ) :
    ENNReal.ofReal ((∫ x, f x ∂μ)^6) ≤ ∫⁻ x, ENNReal.ofReal ((f x)^6) ∂μ := by
  let g (x : ℝ) := x^6
  have hp : 0 ≤ᵐ[μ] g ∘ f := Eventually.of_forall fun x => by
    change 0 ≤ f x ^ 6
    positivity
  by_cases ht : (∫⁻ x, ENNReal.ofReal ((f x)^6) ∂μ) = ∞
  · rw [ht]; exact le_top
  have hi : Integrable (g ∘ f) μ :=
    ⟨hf.aestronglyMeasurable.pow _,(hasFiniteIntegral_iff_ofReal hp).mpr (lt_top_iff_ne_top.mpr ht)⟩
  have hcv : ConvexOn ℝ Set.univ g := (show Even 6 from by decide).convexOn_pow
  have h := hcv.map_integral_le (by unfold g; fun_prop) isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) hf hi
  exact (ENNReal.ofReal_le_ofReal h).trans (ofReal_integral_eq_lintegral_ofReal hi hp).le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H1.lean (via LTS Wiki)
private theorem a_pathSix (n : ℕ) (F : GaussianMatrix n → ℝ)
    (G : GaussianMatrix n × GaussianMatrix n → ℝ) (hg : Continuous G)
    (hd : ∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => F ((ContinuousLinearMap.rotation s) z).1)
        (G ((ContinuousLinearMap.rotation t) z)) t)
    (z : GaussianMatrix n × GaussianMatrix n) :
    ENNReal.ofReal ((F z.1 - F z.2)^6) ≤ ENNReal.ofReal ((Real.pi/2)^5) *
      ∫⁻ t in Set.Ioc (0:ℝ) (Real.pi/2),
        ENNReal.ofReal ((G (ContinuousLinearMap.rotation t z))^6) := by
  let L := Real.pi/2
  have hl : 0 < L := by unfold L; positivity
  let f (t : ℝ) := G (ContinuousLinearMap.rotation t z)
  have hc : Continuous f := by
    unfold f
    simp only [ContinuousLinearMap.rotation_apply]
    fun_prop
  have e : (∫ t in Set.Ioc (0:ℝ) L, f t) = F z.2 - F z.1 := by
    rw [← intervalIntegral.integral_of_le hl.le]
    have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd z t) (hc.intervalIntegrable 0 L)
    simpa [f,L,ContinuousLinearMap.rotation_apply] using a
  have hcv : ConvexOn ℝ Set.univ (fun x : ℝ => x^6) := (show Even 6 from by decide).convexOn_pow
  have hi : IntegrableOn (fun t => (f t)^6) (Set.Ioc 0 L) volume := (hc.pow 6).integrableOn_Ioc
  have h := hcv.map_set_average_le (by fun_prop) isClosed_univ
    (μ := volume) (t := Set.Ioc 0 L) (f := f)
    (by rw [Real.volume_Ioc,sub_zero]; exact (ENNReal.ofReal_pos.mpr hl).ne')
    (by rw [Real.volume_Ioc]; finiteness)
    (Eventually.of_forall fun _ => Set.mem_univ _) hc.integrableOn_Ioc hi
  simp only [setAverage_eq,Real.volume_real_Ioc,sub_zero,max_eq_left hl.le,smul_eq_mul,e] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ L^6 by positivity)
  have he : (F z.1-F z.2)^6 ≤ L^5 * (∫ t in Set.Ioc 0 L, (f t)^6) := by
    calc
      _ = L^6 * (L⁻¹ * (F z.2 - F z.1))^6 := by field_simp; ring
      _ ≤ _ := h'.trans_eq (by field_simp)
  have v := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => by dsimp; positivity)] at v
  exact v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H1.lean (via LTS Wiki)
private theorem a_rotate : ∀ n : ℕ, ∀ F : GaussianMatrix n → ℝ,
    ∀ G : GaussianMatrix n × GaussianMatrix n → ℝ, Continuous F → Continuous G →
    Integrable F (standardLaw n) →
    (∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => F ((ContinuousLinearMap.rotation s) z).1)
        (G ((ContinuousLinearMap.rotation t) z)) t) →
    ∀ V : ℝ, 0 ≤ V → (∀ A, ∫⁻ B, ENNReal.ofReal ((G (A,B))^6) ∂standardLaw n ≤
      ENNReal.ofReal V) → ∀ ε : ℝ, 0 < ε →
    standardLaw n {A | ε ≤ |F A - ∫ B, F B ∂standardLaw n|} ≤
      ENNReal.ofReal ((Real.pi / 2)^6 * V / ε^6) := by
  intro n F G hf hg hfi hd V hv hb ε he
  let L := Real.pi/2
  have hl : 0 < L := by unfold L; positivity
  let μ := standardLaw n
  have : IsProbabilityMeasure μ := by unfold μ standardLaw; infer_instance
  let E := μ.prod μ
  let m := ∫ B, F B ∂μ
  let P (z : GaussianMatrix n × GaussianMatrix n) := ENNReal.ofReal ((F z.1 - F z.2)^6)
  let D (z : GaussianMatrix n × GaussianMatrix n) := ENNReal.ofReal ((G z)^6)
  have mp : Measurable P := by unfold P; fun_prop
  have md : Measurable D := by unfold D; fun_prop
  have bd : (∫⁻ z, D z ∂E) ≤ ENNReal.ofReal V := by
    unfold E
    rw [lintegral_prod _ md.aemeasurable]
    apply le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal V) hb)
    simp
  have rot (t : ℝ) : (∫⁻ z, D (ContinuousLinearMap.rotation t z) ∂E) ≤ ENNReal.ofReal V := by
    rw [← lintegral_map md (ContinuousLinearMap.rotation t).continuous.measurable,
      show E.map (ContinuousLinearMap.rotation t) = E from a_rotationLaw n t]
    exact bd
  have pair : (∫⁻ z, P z ∂E) ≤ ENNReal.ofReal (L^6 * V) := by
    let B (z : GaussianMatrix n × GaussianMatrix n) (t : ℝ) :=
      D (ContinuousLinearMap.rotation t z)
    have hB : Measurable (Function.uncurry B) := by
      apply md.comp
      simp only [ContinuousLinearMap.rotation_apply]
      fun_prop
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (L^5) * (∫⁻ t in Set.Ioc (0:ℝ) L, B z t) ∂E :=
        lintegral_mono (a_pathSix n F G hg hd)
      _ = ENNReal.ofReal (L^5) * ∫⁻ t in Set.Ioc (0:ℝ) L, ∫⁻ z, B z t ∂E := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hB.aemeasurable]
      _ ≤ ENNReal.ofReal (L^5) * ∫⁻ _t in Set.Ioc (0:ℝ) L, ENNReal.ofReal V :=
        mul_le_mul_of_nonneg_left (lintegral_mono rot) bot_le
      _ = _ := by
        rw [setLIntegral_const,Real.volume_Ioc,sub_zero,
          ← ENNReal.ofReal_mul hv,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  let Z (A : GaussianMatrix n) := ENNReal.ofReal ((F A - m)^6)
  have est : (∫⁻ A, Z A ∂μ) ≤ ENNReal.ofReal (L^6 * V) := by
    unfold E at pair
    rw [lintegral_prod _ mp.aemeasurable] at pair
    apply le_trans _ pair
    apply lintegral_mono
    intro A
    have hc : Integrable (fun _ : GaussianMatrix n => F A) μ := integrable_const _
    have h := a_averageSix μ (fun B => F A - F B) (hc.sub hfi)
    rw [integral_sub hc hfi,integral_const,probReal_univ,one_smul] at h
    exact h
  have mz : Measurable Z := by unfold Z; fun_prop
  have pos : 0 < ENNReal.ofReal (ε^6) := ENNReal.ofReal_pos.mpr (by positivity)
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  refine le_trans ?_ ((meas_ge_le_lintegral_div mz.aemeasurable pos.ne'
    ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right est _))
  apply measure_mono
  intro A h
  apply ENNReal.ofReal_le_ofReal
  exact (pow_le_pow_left₀ he.le h 6).trans_eq ((show Even 6 from by decide).pow_abs _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H2.lean (via LTS Wiki)
private theorem a_score_moment {n k : ℕ} (hk : 0 < k) (I J : Finset (Fin n))
    (hi : I.card = k) (hj : J.card = k) :
    let L (A : GaussianMatrix n) := Real.sqrt n * ((∑ i ∈ I, ∑ j ∈ J, A (i,j))/(k:ℝ)^2)
    Integrable L (standardLaw n) ∧ Integrable (fun A => L A ^6) (standardLaw n) ∧
    (∫ A, L A ^6 ∂standardLaw n) =
      (∫ x : ℝ, x^6 ∂gaussianReal 0 1) * ((n:ℝ)/(k:ℝ)^2)^3 := by
  intro L
  have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
  let f (z : Fin n × Fin n) (A : GaussianMatrix n) := A z
  have mf (z) : Measurable (f z) := measurable_pi_apply _
  have indep : iIndepFun f (standardLaw n) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : Fin n × Fin n => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have add (s : Finset (Fin n × Fin n)) :
      (standardLaw n).map (∑ j ∈ s, f j) = gaussianReal 0 (s.card : ℝ≥0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty,card_empty,Nat.cast_zero,gaussianReal_zero_var]
      change (standardLaw n).map (fun _ => (0:ℝ)) = _
      simpa only [this.measure_univ,one_smul] using Measure.map_const (standardLaw n) (0:ℝ)
    | @insert j s hj ih =>
      rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
      have e : (standardLaw n).map (f j) = gaussianReal 0 1 :=
        (measurePreserving_eval (α := fun _ => ℝ)
          (fun _ : Fin n × Fin n => gaussianReal 0 1) j).map_eq
      rw [add_comm]
      simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
        (indep.indepFun_finsetSum_of_notMem (fun _ => mf _) hj) ih e
  let P := I ×ˢ J
  have law : HasLaw (fun A : GaussianMatrix n => ∑ j ∈ P, A j)
      (gaussianReal 0 P.card) (standardLaw n) := by
    have he : (fun A : GaussianMatrix n => ∑ j ∈ P, A j) = ∑ j ∈ P, f j := by
      funext A
      simp [f]
    exact ⟨(Finset.measurable_sum P fun j _ => mf j).aemeasurable,by rw [he]; exact add P⟩
  have v : NNReal.mk ((k:ℝ)^2) (sq_nonneg _) = P.card := by
    ext
    simp [P,hi,hj,pow_two]
  let Y (A : GaussianMatrix n) := (∑ j ∈ P, A j)/(k:ℝ)
  have hc : 0 < P.card := by simp [P,hi,hj,hk]
  have h : HasLaw Y (gaussianReal 0 1) (standardLaw n) := by
    have r := gaussianReal_div_const law (k:ℝ)
    rw [zero_div,v,div_self (by positivity)] at r
    exact r
  have lp : MemLp Y (↑(6:ℕ)) (standardLaw n) := by
    apply (memLp_map_measure_iff (show Measurable (id : ℝ → ℝ) from measurable_id).aestronglyMeasurable
      h.aemeasurable).mp
    rw [h.map_eq]
    exact IsGaussian.memLp_id _ _ (by norm_num)
  have ip : Integrable (fun A => Y A ^ 6) (standardLaw n) := by
    simpa only [Real.norm_eq_abs,(show Even 6 from by decide).pow_abs] using
      lp.integrable_norm_pow (by decide)
  have e : L = fun A => (Real.sqrt n / k) * Y A := by
    funext A
    unfold L Y P
    rw [sum_product]
    field_simp
  rw [e]
  refine ⟨(lp.integrable (by norm_num)).const_mul _,?_,?_⟩
  · simp only [mul_pow]
    exact ip.const_mul _
  · have t : (∫ A, (Y A)^6 ∂standardLaw n) = ∫ x : ℝ, x^6 ∂gaussianReal 0 1 :=
      h.integral_comp (f := fun x : ℝ => x^6) (by fun_prop)
    simp only [mul_pow]
    rw [integral_const_mul,t,mul_comm]
    congr 1
    rw [show 6 = 2 * 3 from rfl, pow_mul,div_pow,Real.sq_sqrt (by positivity)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H2.lean (via LTS Wiki)
private theorem a_log_integrable {n : ℕ} {ι : Type} (S : Finset ι) (hs : S.Nonempty)
    {q : ℝ} (hq : 0 < q) (L : ι → GaussianMatrix n → ℝ) (hl : ∀ i, Continuous (L i))
    (hi : ∀ i ∈ S, Integrable (L i) (standardLaw n)) :
    Integrable (fun A => Real.log (∑ i ∈ S, Real.exp (q * L i A))) (standardLaw n) := by
  have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
  let Z (A : GaussianMatrix n) := ∑ i ∈ S, Real.exp (q * L i A)
  have hz (A) : 0 < Z A := sum_pos (fun _ _ => Real.exp_pos _) hs
  have cz : Continuous Z := by unfold Z; fun_prop
  have ht := integrable_finsetSum S (f := fun i A => |L i A|) (fun i h => (hi i h).abs)
  apply ((integrable_const (Real.log S.card)).add (ht.const_mul q)).mono'
    (cz.log (fun A => (hz A).ne')).aestronglyMeasurable
  filter_upwards with A
  let u := q * (∑ i ∈ S, |L i A|)
  have b (i) (h : i ∈ S) : |q * L i A| ≤ u := by
    rw [abs_mul,abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |L j A|)
      (fun _ _ => abs_nonneg _) h) hq.le
  have hc : (1:ℝ) ≤ S.card := by exact_mod_cast hs.card_pos
  rw [Real.norm_eq_abs]
  change |Real.log (Z A)| ≤ Real.log S.card + u
  apply abs_le.mpr
  constructor
  · obtain ⟨i,hi⟩ := hs
    have low : Real.exp (q * L i A) ≤ Z A :=
      single_le_sum (f := fun j => Real.exp (q * L j A)) (fun _ _ => (Real.exp_pos _).le) hi
    have m := Real.log_le_log (Real.exp_pos _) low
    rw [Real.log_exp] at m
    linarith [(abs_le.mp (b i hi)).1,Real.log_nonneg hc]
  · rw [Real.log_le_iff_le_exp (hz A),Real.exp_add,Real.exp_log (by linarith : 0 < (S.card:ℝ))]
    calc
      Z A ≤ ∑ _i ∈ S, Real.exp u := sum_le_sum fun i h => Real.exp_le_exp.mpr (abs_le.mp (b i h)).2
      _ = _ := by simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H2.lean (via LTS Wiki)
private theorem a_weighted_six {n : ℕ} {ι : Type} (S : Finset ι) (V : ℝ)
    (L : ι → GaussianMatrix n → ℝ)
    (hi : ∀ i ∈ S, Integrable (fun B => L i B ^6) (standardLaw n))
    (hv : ∀ i ∈ S, (∫ B, L i B ^6 ∂standardLaw n) ≤ V)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1) :
    (∫⁻ B, ENNReal.ofReal ((∑ i ∈ S, w i * L i B)^6) ∂standardLaw n) ≤ ENNReal.ofReal V := by
  have hcv : ConvexOn ℝ Set.univ (fun x : ℝ => x^6) := (show Even 6 from by decide).convexOn_pow
  have ht (i) (h : i ∈ S) : Integrable (fun B => w i * L i B ^ 6) (standardLaw n) :=
    (hi i h).const_mul _
  calc
    _ ≤ ∫⁻ B, ENNReal.ofReal (∑ i ∈ S, w i * L i B ^ 6) ∂standardLaw n := by
      apply lintegral_mono
      intro B
      apply ENNReal.ofReal_le_ofReal
      simpa only [smul_eq_mul] using hcv.map_sum_le (p := fun i => L i B) hw hs
        (fun _ _ => Set.mem_univ _)
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum S ht)
        (Eventually.of_forall fun B => sum_nonneg fun i h => mul_nonneg (hw i h) (by positivity)),
        integral_finsetSum S ht]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∑ i ∈ S, w i * V := by
          apply sum_le_sum
          intro i h
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hv i h) (hw i h)
        _ = V := by rw [← sum_mul,hs,one_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H2.lean (via LTS Wiki)
private theorem a_log_partition {n : ℕ} {ι : Type} (S : Finset ι)
    (q V : ℝ) (hq : 0 < q) (L : ι → GaussianMatrix n → ℝ)
    (hl : ∀ i, Continuous (L i))
    (hd : ∀ i, ∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => L i ((ContinuousLinearMap.rotation s) z).1)
        (L i ((ContinuousLinearMap.rotation t) z).2) t)
    (hm : ∀ i ∈ S, Integrable (L i) (standardLaw n) ∧
      Integrable (fun B => L i B ^6) (standardLaw n) ∧
      (∫ B, L i B ^6 ∂standardLaw n) ≤ V) :
    let F (A : GaussianMatrix n) := q⁻¹ * Real.log (∑ i ∈ S, Real.exp (q * L i A))
    ∃ G : GaussianMatrix n × GaussianMatrix n → ℝ, Continuous F ∧ Continuous G ∧
    Integrable F (standardLaw n) ∧
    (∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => F ((ContinuousLinearMap.rotation s) z).1)
        (G ((ContinuousLinearMap.rotation t) z)) t) ∧
    ∀ A, ∫⁻ B, ENNReal.ofReal ((G (A,B))^6) ∂standardLaw n ≤ ENNReal.ofReal V := by
  intro F
  by_cases hs : S.Nonempty
  · let Z (A : GaussianMatrix n) := ∑ i ∈ S, Real.exp (q * L i A)
    have hz (A) : 0 < Z A := sum_pos (fun _ _ => Real.exp_pos _) hs
    have cz : Continuous Z := by unfold Z; fun_prop
    let w (A) (i) := Real.exp (q * L i A) / Z A
    have cw (i) : Continuous (fun A => w A i) :=
      Continuous.div (by fun_prop) cz fun A => (hz A).ne'
    let G (z : GaussianMatrix n × GaussianMatrix n) := ∑ i ∈ S, w z.1 i * L i z.2
    refine ⟨G, continuous_const.mul (cz.log fun A => (hz A).ne'), ?_,
      (a_log_integrable S hs hq L hl (fun i h => (hm i h).1)).const_mul _, ?_, ?_⟩
    · exact continuous_finsetSum S fun i _ =>
        ((cw i).comp continuous_fst).mul ((hl i).comp continuous_snd)
    · intro z t
      have d := HasDerivAt.fun_sum (u := S)
        (fun i _ => ((hd i z t).const_mul q).exp)
      have j := (d.log (hz ((ContinuousLinearMap.rotation t) z).1).ne').const_mul q⁻¹
      convert j using 1 <;> try rfl
      unfold G w Z
      rw [sum_div,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [div_mul_eq_mul_div,← mul_div_assoc]
      congr 1
      field_simp
    · intro A
      exact a_weighted_six S V L (fun i h => (hm i h).2.1) (fun i h => (hm i h).2.2)
        (w A) (fun i _ => div_nonneg (Real.exp_pos _).le (hz A).le)
        (by unfold w; rw [← sum_div]; exact div_self (hz A).ne')
  · refine ⟨fun _ => 0, ?_⟩
    simp [F,not_nonempty_iff_eq_empty.mp hs]
    exact ⟨continuous_const,continuous_const,fun t => hasDerivAt_const t _⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2506.17118.R1.H3.R1.H4.R1.H2.lean (via LTS Wiki)
private theorem a_deriv : ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < k → k ≤ n → ∀ T : ℝ, 0 < T →
    let S := (Finset.univ : Finset (Fin n)).powersetCard k
    let F (A : GaussianMatrix n) := (T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))))
    ∃ G : GaussianMatrix n × GaussianMatrix n → ℝ, Continuous F ∧ Continuous G ∧
    Integrable F (standardLaw n) ∧
    (∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => F ((ContinuousLinearMap.rotation s) z).1)
        (G ((ContinuousLinearMap.rotation t) z)) t) ∧
    ∀ A, ∫⁻ B, ENNReal.ofReal ((G (A,B))^6) ∂standardLaw n ≤
      ENNReal.ofReal (C * ((n:ℝ) / (k:ℝ)^2)^3) := by
  let m := ∫ x : ℝ, x^6 ∂gaussianReal 0 1
  have hn : 0 ≤ m := integral_nonneg fun _ => by positivity
  refine ⟨m + 1, by positivity, ?_⟩
  intro n k hk hkn T ht S F
  have hn' := hk.trans_le hkn
  let U := S ×ˢ S
  let L (z : Finset (Fin n) × Finset (Fin n)) (A : GaussianMatrix n) :=
    Real.sqrt n * ((∑ i ∈ z.1, ∑ j ∈ z.2, A (i,j))/(k:ℝ)^2)
  have he : F = fun A => ((n:ℝ)/T)⁻¹ * Real.log (∑ z ∈ U, Real.exp (((n:ℝ)/T) * L z A)) := by
    funext A
    unfold F U
    rw [sum_product,inv_div]
  rw [he]
  refine a_log_partition U _ _ (by positivity) L (by intro i; unfold L; fun_prop) ?_ ?_
  · intro p z t
    unfold L
    simp only [ContinuousLinearMap.rotation_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((Real.hasDerivAt_cos t).mul_const (z.1 (i,j))).add
        ((Real.hasDerivAt_sin t).mul_const (z.2 (i,j)))).div_const _).const_mul _
  · intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    obtain ⟨a,b,c⟩ := a_score_moment hk z.1 z.2 (mem_powersetCard.mp hi).2
      (mem_powersetCard.mp hj).2
    exact ⟨a,b,c.trans_le (mul_le_mul_of_nonneg_right (show m ≤ m + 1 by linarith)
      (by positivity))⟩

instance a_prob (n : ℕ) : IsProbabilityMeasure (standardLaw n) := by
  unfold standardLaw; infer_instance

/-- pull back along an injection of cells and flip signs: still standard -/
theorem a_mp {n m : ℕ} (f : Fin m × Fin m → Fin n × Fin n) (hf : Function.Injective f) :
    MeasurePreserving (fun (A : GaussianMatrix n) z => A (f z)) (standardLaw n)
      (standardLaw m) := by
  refine ⟨by fun_prop, ?_⟩
  have indep : iIndepFun (fun (z : Fin n × Fin n) (A : GaussianMatrix n) => A z)
      (standardLaw n) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : Fin n × Fin n => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h := (indep.precomp hf).map_fun_eq_pi_map
    (fun z => (measurable_pi_apply (f z)).aemeasurable)
  refine h.trans ?_
  change _ = Measure.pi _
  congr 1
  funext z
  exact (measurePreserving_eval (α := fun _ => ℝ)
    (fun _ : Fin n × Fin n => gaussianReal 0 1) (f z)).map_eq

theorem a_flip {n : ℕ} (S : Set (Fin n × Fin n)) [DecidablePred (· ∈ S)] :
    MeasurePreserving (fun (A : GaussianMatrix n) z => if z ∈ S then A z else - A z)
      (standardLaw n) (standardLaw n) := by
  refine measurePreserving_pi (fun _ : Fin n × Fin n => gaussianReal 0 1)
    (fun _ : Fin n × Fin n => gaussianReal 0 1)
    (f := fun z (x : ℝ) => if z ∈ S then x else - x) ?_
  intro z
  by_cases h : z ∈ S
  · simp only [h, if_true]
    exact MeasurePreserving.id _
  · simp only [h, if_false]
    exact ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩

theorem a_sumLaw {n : ℕ} (P : Finset (Fin n × Fin n)) :
    (standardLaw n).map (fun A => ∑ z ∈ P, A z) = gaussianReal 0 (P.card : ℝ≥0) := by
  let f (z : Fin n × Fin n) (A : GaussianMatrix n) := A z
  have mf (z) : Measurable (f z) := measurable_pi_apply _
  have indep : iIndepFun f (standardLaw n) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : Fin n × Fin n => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have add (s : Finset (Fin n × Fin n)) :
      (standardLaw n).map (∑ j ∈ s, f j) = gaussianReal 0 (s.card : ℝ≥0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty,card_empty,Nat.cast_zero,gaussianReal_zero_var]
      change (standardLaw n).map (fun _ => (0:ℝ)) = _
      simpa only [(a_prob n).measure_univ,one_smul] using
        Measure.map_const (standardLaw n) (0:ℝ)
    | @insert j s hj ih =>
      rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
      have e : (standardLaw n).map (f j) = gaussianReal 0 1 :=
        (measurePreserving_eval (α := fun _ => ℝ)
          (fun _ : Fin n × Fin n => gaussianReal 0 1) j).map_eq
      rw [add_comm]
      simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
        (indep.indepFun_finsetSum_of_notMem (fun _ => mf _) hj) ih e
  have he : (fun A : GaussianMatrix n => ∑ j ∈ P, A j) = ∑ j ∈ P, f j := by
    funext A
    simp [f]
  rw [he]; exact add P

theorem a_ne {n k : ℕ} (h : k ≤ n) : Nonempty (Sl n k) := by
  obtain ⟨J,hJ⟩ : ((univ : Finset (Fin n)).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using h)
  exact ⟨⟨J,(mem_powersetCard.mp hJ).2⟩⟩

theorem a_int_cell {n : ℕ} (z : Fin n × Fin n) :
    Integrable (fun A : GaussianMatrix n => A z) (standardLaw n) := by
  have h : MeasurePreserving (fun A : GaussianMatrix n => A z) (standardLaw n)
      (gaussianReal 0 1) := measurePreserving_eval (α := fun _ => ℝ)
        (fun _ : Fin n × Fin n => gaussianReal 0 1) z
  have l : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (IsGaussian.memLp_id (gaussianReal 0 1) 1 (by simp)).integrable le_rfl
  exact (h.integrable_comp l.aestronglyMeasurable).mpr l

theorem a_score_le {n k : ℕ} (A : GaussianMatrix n) (p : Sl n k × Sl n k) :
    ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, A (i, j) ≤ msum n k A :=
  le_ciSup (f := fun p : Sl n k × Sl n k => ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, A (i, j))
    (Set.finite_range _).bddAbove p

theorem a_msum_int {n k : ℕ} (h : k ≤ n) : Integrable (msum n k) (standardLaw n) := by
  have := a_ne h
  have hm : Measurable (msum n k) := by
    unfold msum
    exact Measurable.iSup (fun p => by fun_prop)
  have hi : Integrable (fun A : GaussianMatrix n => ∑ z, |A z|) (standardLaw n) :=
    integrable_finsetSum _ fun z _ => (a_int_cell z).abs
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun A => ?_)
  have b (p : Sl n k × Sl n k) :
      |∑ i ∈ p.1.1, ∑ j ∈ p.2.1, A (i, j)| ≤ ∑ z, |A z| := by
    rw [← sum_product']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · obtain ⟨p⟩ : Nonempty (Sl n k × Sl n k) := inferInstance
    exact (abs_le.mp (b p)).1.trans (a_score_le A p)
  · exact ciSup_le fun p => (abs_le.mp (b p)).2

theorem a_la {n k : ℕ} (h : k ≤ n) (A : GaussianMatrix n) :
    largestAverage k A = msum n k A / (k:ℝ)^2 := by
  unfold largestAverage msum
  rw [div_eq_mul_inv, Real.iSup_mul_of_nonneg (by positivity), iSup]
  congr 1
  ext r
  constructor
  · rintro ⟨I,J,hi,hj,rfl⟩
    exact ⟨(⟨I,hi⟩,⟨J,hj⟩), by simp [div_eq_mul_inv]⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.1.1,p.2.1,p.1.2,p.2.2, by simp [div_eq_mul_inv]⟩

theorem a_em_le {n k : ℕ} (hk : 0 < k) (h : k ≤ n) :
    em n k ≤ 2 * ((n:ℝ) * Real.sqrt n) := by
  have := a_ne h
  have hn : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le h
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast h
  let t := Real.sqrt n / k
  have ht : 0 < t := by unfold t; positivity
  let s := 2 * (n:ℝ) * Real.log 2 + n / 2
  let Y (p : Sl n k × Sl n k) (A : GaussianMatrix n) := ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, A (i, j)
  have law (p) : (standardLaw n).map (Y p) = gaussianReal 0 ((k * k : ℕ) : ℝ≥0) := by
    have := a_sumLaw (p.1.1 ×ˢ p.2.1)
    rw [card_product, p.1.2, p.2.2] at this
    rw [← this]
    congr 1
    funext A
    rw [sum_product]
  have tk : t^2 * (k:ℝ)^2 = n := by
    unfold t
    rw [div_pow, Real.sq_sqrt hn.le]
    field_simp
  have mg (p) : (∫ A, Real.exp (t * Y p A) ∂standardLaw n) = Real.exp (n / 2) := by
    have := mgf_gaussianReal (law p) t
    unfold mgf at this
    rw [this]
    congr 1
    push_cast
    linear_combination tk / 2
  have ig (p) : Integrable (fun A => Real.exp (t * Y p A)) (standardLaw n) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [mg p]
    exact (Real.exp_pos _).ne'
  have card : (Fintype.card (Sl n k × Sl n k) : ℝ) ≤ Real.exp (2 * n * Real.log 2) := by
    have c1 : Fintype.card (Sl n k) ≤ 2 ^ n := by
      have := Fintype.card_subtype_le (fun S : Finset (Fin n) => S.card = k)
      simpa using this
    rw [Fintype.card_prod, mul_assoc, two_mul, Real.exp_add, mul_comm (n:ℝ), Real.exp_mul,
      Real.exp_log two_pos, Real.rpow_natCast]
    push_cast
    exact mul_le_mul (by exact_mod_cast c1) (by exact_mod_cast c1) (by positivity) (by positivity)
  have pt (A : GaussianMatrix n) : t * msum n k A ≤
      (∑ p, Real.exp (t * Y p A)) * Real.exp (-s) + (s - 1) := by
    obtain ⟨p,hp⟩ := exists_eq_ciSup_of_finite (f := fun p => Y p A)
    have e : msum n k A = Y p A := hp.symm
    rw [e]
    have a1 := Real.add_one_le_exp (t * Y p A - s)
    have a2 : Real.exp (t * Y p A) ≤ ∑ p, Real.exp (t * Y p A) :=
      single_le_sum (f := fun p => Real.exp (t * Y p A)) (fun _ _ => (Real.exp_pos _).le)
        (mem_univ p)
    have a3 := mul_le_mul_of_nonneg_right a2 (Real.exp_pos (-s)).le
    rw [← Real.exp_add, ← sub_eq_add_neg] at a3
    linarith
  have I1 := integral_mono ((a_msum_int h).const_mul t)
    (((integrable_finsetSum univ fun p _ => ig p).mul_const (Real.exp (-s))).add
      (integrable_const (s - 1))) pt
  simp only [Pi.add_apply] at I1
  rw [integral_const_mul, integral_add ((integrable_finsetSum univ fun p _ => ig p).mul_const _)
    (integrable_const _), integral_mul_const, integral_finsetSum _ (fun p _ => ig p),
    integral_const, probReal_univ, one_smul] at I1
  simp only [mg, sum_const, nsmul_eq_mul, card_univ] at I1
  have I2 : (Fintype.card (Sl n k × Sl n k) : ℝ) * Real.exp (n / 2) * Real.exp (-s) ≤ 1 := by
    calc
      _ ≤ Real.exp (2 * n * Real.log 2) * Real.exp (n / 2) * Real.exp (-s) := by gcongr
      _ = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        unfold s
        simp
  have l2 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have I3 : t * em n k ≤ 2 * n := by
    have : s ≤ 2 * n := by unfold s; nlinarith
    unfold em
    linarith
  have I4 : em n k = (t * em n k) * (k / Real.sqrt n) := by
    unfold t
    field_simp
  rw [I4]
  calc
    _ ≤ 2 * (n:ℝ) * (n / Real.sqrt n) := by gcongr
    _ = _ := by rw [Real.div_sqrt]; ring

theorem a_em_mono {N k N' k' : ℕ} (h1 : k' ≤ k) (h2 : k' ≤ N') (h3 : k + N' ≤ N + k') :
    em N' k' ≤ em N k := by
  have hN : N' ≤ N := by omega
  have hk : k ≤ N := by omega
  have := a_ne h2
  let ι : Fin N' → Fin N := Fin.castLE hN
  have hι : Function.Injective ι := Fin.castLE_injective hN
  let f (z : Fin N' × Fin N') : Fin N × Fin N := (ι z.1, ι z.2)
  have hf : Function.Injective f := fun a b h =>
    Prod.ext (hι (congrArg Prod.fst h)) (hι (congrArg Prod.snd h))
  let B (A : GaussianMatrix N) : GaussianMatrix N' := fun z => A (f z)
  have mB : MeasurePreserving B (standardLaw N) (standardLaw N') := a_mp f hf
  let S : Set (Fin N × Fin N) := {z | z.1.1 < N' ∧ z.2.1 < N'}
  let φ (A : GaussianMatrix N) : GaussianMatrix N := fun z => if z ∈ S then A z else - A z
  have mφ : MeasurePreserving φ (standardLaw N) (standardLaw N) := a_flip S
  obtain ⟨R,hR,hRc⟩ : ∃ R : Finset (Fin N), (∀ i ∈ R, N' ≤ i.1) ∧ R.card = k - k' := by
    have : k - k' ≤ (univ.filter fun i : Fin N => N' ≤ i.1).card := by
      have e : (univ.filter fun i : Fin N => N' ≤ i.1).card = N - N' := by
        rcases Nat.eq_or_lt_of_le hN with h | h
        · subst h
          simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        · have : (univ.filter fun i : Fin N => N' ≤ i.1) = Finset.Ici ⟨N',h⟩ := by
            ext i; simp [Fin.le_def]
          rw [this, Fin.card_Ici]
      omega
    obtain ⟨R,hs,hc⟩ := exists_subset_card_eq this
    exact ⟨R,fun i hi => (mem_filter.mp (hs hi)).2,hc⟩
  have dis (P : Finset (Fin N')) : Disjoint (P.image ι) R := by
    refine disjoint_left.mpr fun i hi hr => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (not_lt_of_ge (hR _ hr)) j.2
  let ext (P : Sl N' k') : Sl N k := ⟨P.1.image ι ∪ R, by
    rw [card_union_of_disjoint (dis _), card_image_of_injective _ hι, P.2, hRc]; omega⟩
  have key (A : GaussianMatrix N) : 2 * msum N' k' (B A) ≤ msum N k A + msum N k (φ A) := by
    obtain ⟨p,hp⟩ := exists_eq_ciSup_of_finite (f := fun p : Sl N' k' × Sl N' k' =>
      ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, B A (i, j))
    have e : msum N' k' (B A) = ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, B A (i, j) := hp.symm
    rw [e]
    refine le_trans (le_of_eq ?_) (add_le_add (a_score_le A (ext p.1, ext p.2))
      (a_score_le (φ A) (ext p.1, ext p.2)))
    rw [← sum_add_distrib]
    simp only [← sum_add_distrib]
    have c (i j) : A (i,j) + φ A (i,j) = if i.1 < N' then (if j.1 < N' then 2 * A (i,j) else 0)
        else 0 := by
      unfold φ
      by_cases hi : i.1 < N' <;> by_cases hj : j.1 < N' <;> simp [S,hi,hj] <;> ring
    simp only [c]
    change _ = ∑ i ∈ p.1.1.image ι ∪ R, ∑ j ∈ p.2.1.image ι ∪ R, _
    rw [sum_union (dis _), sum_image hι.injOn]
    have z1 : ∑ i ∈ R, ∑ j ∈ p.2.1.image ι ∪ R,
        (if i.1 < N' then (if j.1 < N' then 2 * A (i,j) else 0) else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j _ => if_neg (not_lt_of_ge (hR i hi))
    rw [z1, add_zero, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_union (dis _), sum_image hι.injOn]
    have z2 : ∑ j ∈ R,
        (if (ι i).1 < N' then (if j.1 < N' then 2 * A (ι i,j) else 0) else 0) = 0 :=
      sum_eq_zero fun j hj => by rw [if_neg (not_lt_of_ge (hR j hj)), ite_self]
    rw [z2, add_zero, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [if_pos (show (ι i).1 < N' from i.2), if_pos (show (ι j).1 < N' from j.2)]
  have i0 := a_msum_int hk
  have i1 : Integrable (fun A => msum N k (φ A)) (standardLaw N) :=
    (mφ.integrable_comp i0.aestronglyMeasurable).mpr i0
  have j0 := a_msum_int h2
  have j1 : Integrable (fun A => msum N' k' (B A)) (standardLaw N) :=
    (mB.integrable_comp j0.aestronglyMeasurable).mpr j0
  have I := integral_mono (j1.const_mul 2) (i0.add i1) key
  simp only [Pi.add_apply] at I
  rw [integral_const_mul, integral_add i0 i1] at I
  have e1 : (∫ A, msum N k (φ A) ∂standardLaw N) = em N k := by
    have := integral_map mφ.measurable.aemeasurable
      (f := msum N k) (by rw [mφ.map_eq]; exact i0.aestronglyMeasurable)
    rw [mφ.map_eq] at this
    exact this.symm
  have e2 : (∫ A, msum N' k' (B A) ∂standardLaw N) = em N' k' := by
    have := integral_map mB.measurable.aemeasurable
      (f := msum N' k') (by rw [mB.map_eq]; exact j0.aestronglyMeasurable)
    rw [mB.map_eq] at this
    exact this.symm
  rw [e1,e2] at I
  change 2 * em N' k' ≤ em N k + em N k at I
  linarith

theorem a_em_nonneg {N k : ℕ} (h : k ≤ N) : 0 ≤ em N k := by
  have h0 : em 0 0 = 0 := by
    have : msum 0 0 = fun _ => 0 := by
      funext A
      unfold msum
      have : (fun p : Sl 0 0 × Sl 0 0 => ∑ i ∈ p.1.1, ∑ j ∈ p.2.1, A (i, j)) = fun _ => 0 := by
        funext p
        exact sum_eq_zero fun i _ => i.elim0
      rw [this, Real.iSup_const_zero]
    unfold em
    rw [this, integral_zero]
  have := a_em_mono (N := N) (k := k) (N' := 0) (k' := 0) (by omega) (by omega) (by omega)
  rwa [h0] at this

theorem a_key (hB : BlockIneq) {α : ℝ} (ha : 0 < α) (hb : α < 1) (h : ℝ) (h0 : 0 < h)
    (h1 : h < 1/4) : ∀ᶠ m : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (1 - 2*h)^2 * (em m ⌊α * (m:ℝ)⌋₊ / ((m:ℝ) * Real.sqrt m)) ≤
        em N ⌊α * (N:ℝ)⌋₊ / ((N:ℝ) * Real.sqrt N) := by
  have hb' : 0 < 1 - α := by linarith
  have hk (n : ℕ) : ⌊α * (n:ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1 / (h * (1-α)))), eventually_gt_atTop 0] with m hm hm0
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((m:ℝ) / h)), eventually_gt_atTop 0] with N hN hN0
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm0
  have Np : 0 < (N:ℝ) := by exact_mod_cast hN0
  have hm' : 1 ≤ m * (h * (1-α)) := (div_le_iff₀ (by positivity)).mp hm
  have hN' : (m:ℝ) ≤ N * h := (div_le_iff₀ h0).mp hN
  let K := ⌊(1-h) * (N:ℝ) / m⌋₊
  have K1 : (K:ℝ) * m ≤ (1-h) * N := by
    have : (K:ℝ) ≤ (1-h) * (N:ℝ) / m := Nat.floor_le (by
      have : 0 < 1 - h := by linarith
      positivity)
    exact (le_div_iff₀ mp).mp this
  have K2 : (1 - 2*h) * N ≤ (K:ℝ) * m := by
    have := (div_lt_iff₀ mp).mp (Nat.lt_floor_add_one ((1-h) * (N:ℝ) / m))
    change (1-h) * (N:ℝ) < ((K:ℝ) + 1) * m at this
    linarith
  have K0 : 0 < K := by
    have : 0 < (K:ℝ) * m := lt_of_lt_of_le (mul_pos (by linarith) Np) K2
    exact_mod_cast pos_of_mul_pos_left this mp.le
  have Kp : 0 < (K:ℝ) := by exact_mod_cast K0
  have f1 : (⌊α * (m:ℝ)⌋₊ : ℝ) ≤ α * m := Nat.floor_le (by positivity)
  have f2 : α * (m:ℝ) < (⌊α * (m:ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have f3 : (⌊α * (N:ℝ)⌋₊ : ℝ) ≤ α * N := Nat.floor_le (by positivity)
  have hKN : (K:ℝ) * m ≤ N := K1.trans (by nlinarith)
  have c1 : K * ⌊α * (m:ℝ)⌋₊ ≤ ⌊α * (N:ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (K:ℝ) * (α * m) := mul_le_mul_of_nonneg_left f1 Kp.le
      _ = α * ((K:ℝ) * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKN ha.le
  have c3 : ⌊α * (N:ℝ)⌋₊ + K * m ≤ N + K * ⌊α * (m:ℝ)⌋₊ := by
    have e1 : (K:ℝ) ≤ ((K:ℝ) * m) * (h * (1-α)) := by
      calc
        (K:ℝ) = K * 1 := (mul_one _).symm
        _ ≤ (K:ℝ) * (m * (h * (1-α))) := mul_le_mul_of_nonneg_left hm' Kp.le
        _ = _ := by ring
    have e2 : ((K:ℝ) * m) * (h * (1-α)) ≤ N * (h * (1-α)) :=
      mul_le_mul_of_nonneg_right hKN (by positivity)
    have e3 : (K:ℝ) * (α * m) ≤ K * (⌊α * (m:ℝ)⌋₊ : ℝ) + K := by
      have := mul_le_mul_of_nonneg_left f2.le Kp.le
      linarith
    have e4 := mul_le_mul_of_nonneg_right K1 hb'.le
    have : (⌊α * (N:ℝ)⌋₊ : ℝ) + K * m ≤ N + K * (⌊α * (m:ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast this
  have M := (hB K m _ K0 (hk m)).trans
    (a_em_mono c1 (Nat.mul_le_mul_left K (hk m)) c3)
  have E := a_em_nonneg (hk m)
  have s1 : (1 - 2*h) * Real.sqrt N ≤ Real.sqrt K * Real.sqrt m := by
    rw [← Real.sqrt_mul Kp.le]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt Np.le]
    refine le_trans ?_ K2
    apply mul_le_mul_of_nonneg_right _ Np.le
    nlinarith
  have s2 : (1 - 2*h)^2 * ((N:ℝ) * Real.sqrt N) ≤
      ((K:ℝ) * Real.sqrt K) * ((m:ℝ) * Real.sqrt m) := by
    calc
      _ = ((1 - 2*h) * N) * ((1 - 2*h) * Real.sqrt N) := by ring
      _ ≤ ((K:ℝ) * m) * (Real.sqrt K * Real.sqrt m) :=
        mul_le_mul K2 s1 (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ M
  have q : 0 ≤ em m ⌊α * (m:ℝ)⌋₊ / ((m:ℝ) * Real.sqrt m) := by positivity
  calc
    _ = (em m ⌊α * (m:ℝ)⌋₊ / ((m:ℝ) * Real.sqrt m)) *
        ((1 - 2*h)^2 * ((N:ℝ) * Real.sqrt N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s2 q
    _ = _ := by field_simp

theorem a_ratio {α : ℝ} (ha : 0 < α) :
    Tendsto (fun n : ℕ => (⌊α * (n:ℝ)⌋₊ : ℝ) / n) atTop (𝓝 α) :=
  (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop

theorem a_pos {α : ℝ} (ha : 0 < α) : ∀ᶠ n : ℕ in atTop, 0 < ⌊α * (n:ℝ)⌋₊ := by
  filter_upwards [(a_ratio ha).eventually (lt_mem_nhds ha),eventually_gt_atTop 0] with n h hn
  have := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp h
  rw [zero_mul] at this
  exact_mod_cast this

theorem a_lim (hB : BlockIneq) {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => em n ⌊α * (n:ℝ)⌋₊ / ((n:ℝ) * Real.sqrt n))
      atTop (𝓝 c) := by
  have hk (n : ℕ) : ⌊α * (n:ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  let g (n : ℕ) := em n ⌊α * (n:ℝ)⌋₊ / ((n:ℝ) * Real.sqrt n)
  have up : ∀ᶠ n in atTop, g n ≤ 2 := by
    filter_upwards [a_pos ha, eventually_gt_atTop 0] with n h hn
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ (by positivity)).mpr (a_em_le h (hk n))
  have lo : ∀ᶠ n in atTop, 0 ≤ g n := Eventually.of_forall fun n =>
    div_nonneg (a_em_nonneg (hk n)) (by positivity)
  have bu : IsBoundedUnder (· ≤ ·) atTop g := ⟨2, by simpa using up⟩
  have bl : IsBoundedUnder (· ≥ ·) atTop g := ⟨0, by simpa using lo⟩
  refine ⟨limsup g atTop, tendsto_of_le_liminf_of_limsup_le ?_ le_rfl bu bl⟩
  have step : ∀ h : ℝ, 0 < h → h < 1/4 → (1 - 2*h)^2 * limsup g atTop ≤ liminf g atTop := by
    intro h h0 h1
    have p : 0 < (1 - 2*h)^2 := by
      have : 0 < 1 - 2*h := by linarith
      positivity
    rw [mul_comm, ← le_div_iff₀ p]
    refine limsup_le_of_le bl.isCoboundedUnder_le ?_
    filter_upwards [a_key hB ha hb h h0 h1] with m hm
    rw [le_div_iff₀ p, mul_comm]
    exact le_liminf_of_le bu.isCoboundedUnder_ge hm
  have t : Tendsto (fun h : ℝ => (1 - 2*h)^2 * limsup g atTop) (𝓝[>] 0)
      (𝓝 (limsup g atTop)) := by
    have : Continuous (fun h : ℝ => (1 - 2*h)^2 * limsup g atTop) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num)] with h hh
  exact step h hh.1 hh.2

theorem a_conc {α : ℝ} (ha : 0 < α) (hb : α < 1) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n : ℕ => standardLaw n {A |
      ε ≤ |Real.sqrt (n : ℝ) * largestAverage ⌊α * (n : ℝ)⌋₊ A -
        ∫ B, Real.sqrt (n : ℝ) * largestAverage ⌊α * (n : ℝ)⌋₊ B ∂standardLaw n|})
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hg⟩ := a_deriv
  let k (n : ℕ) := ⌊α * (n:ℝ)⌋₊
  let V (n : ℕ) := C * ((n:ℝ) / (k n : ℝ)^2)^3
  have tr : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 α) := a_ratio ha
  have tn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tail : Tendsto (fun n : ℕ => ENNReal.ofReal ((Real.pi / 2)^6 * V n / (ε/2)^6))
      atTop (𝓝 0) := by
    have a : Tendsto (fun n : ℕ => (n:ℝ) / (k n : ℝ)^2) atTop (𝓝 0) := by
      have := ((tr.pow 2).inv₀ (by positivity)).div_atTop tn
      refine this.congr' ?_
      filter_upwards [a_pos ha,eventually_gt_atTop 0] with n h1 h2
      have : 0 < (k n : ℝ) := by exact_mod_cast h1
      have : 0 < (n : ℝ) := by exact_mod_cast h2
      field_simp
    have b := (((a.pow 3).const_mul C).const_mul ((Real.pi / 2)^6)).div_const ((ε/2)^6)
    have c := ENNReal.tendsto_ofReal b
    simpa using c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [a_pos ha, eventually_gt_atTop 0] with n h1 hn
  have kn : k n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  obtain ⟨G,hf,hgc,hi,hder,hv⟩ := hg n _ h1 kn (ε/8) (by positivity)
  have b := a_rotate n _ G hf hgc hi hder (V n) (by unfold V; positivity) hv
    (ε/2) (half_pos he)
  refine le_trans (measure_mono ?_) b
  have ent := a_entropy n (k n) hn kn (ε/8) (by positivity)
  set F := fun A : GaussianMatrix n => ((ε/8) / (n : ℝ)) * Real.log
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k n),
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (k n),
          Real.exp (((n : ℝ) / (ε/8)) * (Real.sqrt (n : ℝ) *
            ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k n : ℝ)^2)))) with hF
  let X (A : GaussianMatrix n) := Real.sqrt (n : ℝ) * largestAverage (k n) A
  have iX : Integrable X (standardLaw n) := by
    unfold X
    simp only [a_la kn]
    exact ((a_msum_int kn).div_const _).const_mul _
  have ent' (A) : |X A - F A| ≤ ε/4 := (ent A).trans_eq (by ring)
  have m : |(∫ B, X B ∂standardLaw n) - ∫ B, F B ∂standardLaw n| ≤ ε/4 := by
    rw [← integral_sub iX hi]
    have := norm_integral_le_of_norm_le_const (μ := standardLaw n)
      (f := fun B => X B - F B) (C := ε/4) (Eventually.of_forall ent')
    simpa using this
  intro A hA
  change ε ≤ |X A - ∫ B, X B ∂standardLaw n| at hA
  change ε/2 ≤ |F A - ∫ B, F B ∂standardLaw n|
  have e := ent' A
  by_contra! hc
  have : |X A - ∫ B, X B ∂standardLaw n| < ε := by
    rw [abs_lt] at hc ⊢
    rw [abs_le] at e m
    constructor <;> linarith [hc.1,hc.2,e.1,e.2,m.1,m.2]
  linarith

theorem partA : BlockIneq → type_of% @OMA.S_arxiv_2506_17118.main := by
  intro hB α ha hb
  have hk (n : ℕ) : ⌊α * (n:ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  let X (n : ℕ) (A : GaussianMatrix n) := Real.sqrt (n : ℝ) * largestAverage ⌊α * (n : ℝ)⌋₊ A
  obtain ⟨L,hL⟩ := a_lim hB ha hb
  let c := L * (α⁻¹)^2
  have mean : Tendsto (fun n => ∫ A, X n A ∂standardLaw n) atTop (𝓝 c) := by
    have := hL.mul (((a_ratio ha).inv₀ ha.ne').pow 2)
    refine this.congr' ?_
    filter_upwards [a_pos ha,eventually_gt_atTop 0] with n h1 h2
    have p1 : 0 < (⌊α * (n:ℝ)⌋₊ : ℝ) := by exact_mod_cast h1
    have p2 : 0 < (n : ℝ) := by exact_mod_cast h2
    unfold X
    simp only [a_la (hk n)]
    rw [integral_const_mul, integral_div]
    change _ = Real.sqrt n * (em n ⌊α * (n:ℝ)⌋₊ / _)
    have s : Real.sqrt n ^ 2 = n := Real.sq_sqrt p2.le
    have s0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr p2
    field_simp
    linear_combination (- em n ⌊α * (n:ℝ)⌋₊) * s
  have hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      standardLaw n {A | ε ≤ |X n A - c|}) atTop (𝓝 0) := by
    intro ε he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (a_conc ha hb (ε/2) (half_pos he)) (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [Metric.tendsto_nhds.mp mean (ε/2) (half_pos he)] with n hn
    apply measure_mono
    intro A h
    rw [Real.dist_eq] at hn
    exact le_of_not_gt fun h' => (not_lt_of_ge h) ((abs_sub_le _ _ _).trans_lt
      ((add_lt_add h' hn).trans_le (add_halves ε).le))
  refine ⟨c,?_,hc⟩
  obtain ⟨b,hb',hp⟩ := a_positive α ha hb
  by_contra! h
  have hh := (hc b hb').add hp
  rw [zero_add] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  apply hn.not_ge
  refine le_trans ?_ (measure_union_le _ _)
  rw [← (a_prob n).measure_univ]
  apply measure_mono
  intro A _
  by_cases he : X n A < b
  · exact Or.inr he
  · exact Or.inl (le_trans ((le_of_not_gt he).trans (by linarith only [h]))
      (le_abs_self (X n A - c)))

end PartA


end L2S

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_17118.main :=
  L2S.partA (L2S.partB (L2S.partF L2S.partE (L2S.partD L2S.partC)))
