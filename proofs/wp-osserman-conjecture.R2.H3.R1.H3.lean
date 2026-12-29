import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1
import Mathlib

/-
Dimension 16, Cayley case: a metric whose curvature has this structure at each point and a constant
Jacobi spectrum has parallel curvature.

Proved here: the second Bianchi identity for the chart formulas, and the passage from the chart
formulas to an orthonormal frame at one point. The covariant derivative of the curvature becomes a
family D of algebraic tensors with a cyclic identity.

Remaining hypotheses: H1 is differential (the derivative of the curvature is an infinitesimal
rotation). The other hypotheses are linear algebra in dimension 16.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H3_R1

open Manifold
open scoped Manifold ContDiff BigOperators
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H3_R1

/-- With a Cayley structure at each point of an open set in dimension 16 and constant Jacobi
characteristic polynomial, in an orthonormal frame E at x the covariant derivative of the curvature in
each frame direction is the action of a skew symmetric matrix on the curvature. -/
def H1 : Prop :=
  ∀ (U : Set (Model 16)) (G : Model 16 → Matrix (Fin 16) (Fin 16) ℝ) (P : Polynomial ℝ),
    IsOpen U → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : Fin 16 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    (∀ x ∈ U, ∀ u : Model 16, (∑ i, ∑ j, u i * u j * G x i j) = 1 →
      (jacobi G x u).charpoly = P) →
    (∀ x ∈ U, ∃ E : Matrix (Fin 16) (Fin 16) ℝ, E.transpose * G x * E = 1 ∧
      ∃ (a b : ℝ) (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ),
      P.IsRoot (a + b) ∧ P.IsRoot (a - 2 * b) ∧
      (∀ s, (S s).transpose = S s) ∧
      (∀ s, S s * S s = 1) ∧
      (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
      ∀ i j k l, (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
          ∑ d, G x d b * curvature G x d p q r) =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        b * ∑ s, (S s i l * S s j k - S s j l * S s i k)) →
    ∀ x ∈ U, ∀ E : Matrix (Fin 16) (Fin 16) ℝ, E.transpose * G x * E = 1 → ∀ v : Fin 16,
      ∃ A : Matrix (Fin 16) (Fin 16) ℝ, A.transpose = -A ∧ ∀ i j k l,
        (∑ u, E u v * ∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
          ∑ d, G x d b * covariantCurvature G x d u p q r) =
        ∑ w, (A w i * (∑ p, ∑ q, ∑ r, ∑ b, E p w * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w j * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q w * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w k * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r w * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w l * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b w *
              ∑ d, G x d b * curvature G x d p q r))

/-- A family D of infinitesimal rotations of a Cayley curvature tensor R in dimension 16, one for each
direction, with the second Bianchi identity is zero. -/
def H2 : Prop :=
  ∀ (a b : ℝ) (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ)
      (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ)
      (D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ),
      (∀ s, (S s).transpose = S s) →
      (∀ s, S s * S s = 1) →
      (∀ s t, s ≠ t → S s * S t = -(S t * S s)) →
      (∀ i j k l, R i j k l =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          b * ∑ s, (S s i l * S s j k - S s j l * S s i k)) →
      (∀ q, (A q).transpose = -A q) →
      (∀ q i j k l, D q i j k l =
        ∑ p, (A q p i * R p j k l + A q p j * R i p k l + A q p k * R i j p l + A q p l * R i j k p)) →
      (∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) →
      ∀ q i j k l, D q i j k l = 0

variable {n : ℕ}

lemma cd_curv {f g : Model n → ℝ} {p q r s : Fin n → Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hp : ∀ b, DifferentiableAt ℝ (p b) x) (hq : ∀ b, DifferentiableAt ℝ (q b) x)
    (hr : ∀ b, DifferentiableAt ℝ (r b) x) (hs : ∀ b, DifferentiableAt ℝ (s b) x) (l : Fin n) :
    coordinateDerivative l (fun y => f y - g y + ∑ b, (p b y * q b y - r b y * s b y)) x =
      coordinateDerivative l f x - coordinateDerivative l g x +
        ∑ b, ((p b x * coordinateDerivative l (q b) x + coordinateDerivative l (p b) x * q b x) -
          (r b x * coordinateDerivative l (s b) x + coordinateDerivative l (r b) x * s b x)) := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => f y - g y + ∑ b, (p b y * q b y - r b y * s b y)) x = _ :=
    ((hf.hasFDerivAt.sub hg.hasFDerivAt).add (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun b _ => ((hp b).hasFDerivAt.mul (hq b).hasFDerivAt).sub
        ((hr b).hasFDerivAt.mul (hs b).hasFDerivAt)))).fderiv
  rw [h', add_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- The second Bianchi identity for the chart formulas. -/
lemma bianchi2 {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}
    (h : IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)
    {x : Model n} (hx : x ∈ U) (a l i j k : Fin n) :
    covariantCurvature G x a l i j k + covariantCurvature G x a i j l k +
      covariantCurvature G x a j l i k = 0 := by
  have hU := h.1
  have sm := fun a i j => loc_chr_smooth h a i j
  have dC : ∀ a b c, DifferentiableAt ℝ (fun y => christoffel G y a b c) x :=
    fun a b c => cd_diff hU (sm a b c) hx
  have dD : ∀ l a b c, DifferentiableAt ℝ
      (fun y => coordinateDerivative l (fun z => christoffel G z a b c) y) x :=
    fun l a b c => cd_diff hU (cd_smooth hU (sm a b c) l) hx
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ i a b, g i a b =
    christoffel G x a i b := ⟨fun i a b => christoffel G x a i b, fun _ _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ l i a b, d l i a b =
    coordinateDerivative l (fun y => christoffel G y a i b) x :=
      ⟨fun l i a b => coordinateDerivative l (fun y => christoffel G y a i b) x, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ l i j a b, e l i j a b =
    coordinateDerivative l (fun y => coordinateDerivative i (fun z => christoffel G z a j b) y) x :=
      ⟨fun l i j a b => coordinateDerivative l
        (fun y => coordinateDerivative i (fun z => christoffel G z a j b) y) x,
        fun _ _ _ _ _ => rfl⟩
  have es : ∀ l i j, e l i j = e i l j := by
    intro l i j
    ext a b
    rw [he, he]
    exact cd_comm hU (sm a j b) hx i l
  have hO : ∀ i j a b, curvature G x a i j b = (d i j - d j i + (g i * g j - g j * g i)) a b := by
    intro i j a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, hg, hd, curvature,
      Finset.sum_sub_distrib]
  have hdO : ∀ l i j a b, coordinateDerivative l (fun y => curvature G y a i j b) x =
      (e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) a b := by
    intro l i j a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, hg, hd, he,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact cd_curv (dD i a j b) (dD j a i b) (fun c => dC a i c) (fun c => dC c j b)
      (fun c => dC a j c) (fun c => dC c i b) l
  have hc : ∀ l i j, covariantCurvature G x a l i j k =
      ((e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) +
        (g l * (d i j - d j i + (g i * g j - g j * g i)) -
          (d i j - d j i + (g i * g j - g j * g i)) * g l)) a k -
        ∑ b, (christoffel G x b l i * curvature G x a b j k +
          christoffel G x b l j * curvature G x a i b k) := by
    intro l i j
    unfold covariantCurvature
    have key : ∀ X Y Z : Matrix (Fin n) (Fin n) ℝ, (X + (Y * Z - Z * Y)) a k =
        X a k + ∑ b, (Y a b * Z b k - Z a b * Y b k) := by
      intro X Y Z
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
    rw [hdO, key]
    refine Eq.trans (congrArg _ ?_) (add_sub_assoc _ _ _).symm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hO, ← hO, hg, hg]
    ring
  have hz : (∑ b, (christoffel G x b l i * curvature G x a b j k +
          christoffel G x b l j * curvature G x a i b k)) +
      (∑ b, (christoffel G x b i j * curvature G x a b l k +
          christoffel G x b i l * curvature G x a j b k)) +
      (∑ b, (christoffel G x b j l * curvature G x a b i k +
          christoffel G x b j i * curvature G x a l b k)) = 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [loc_chr_symm h hx b i l, loc_chr_symm h hx b j l, loc_chr_symm h hx b j i,
      curv_anti x a j b k, curv_anti x a i b k, curv_anti x a l b k]
    ring
  have hm : ((e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) +
        (g l * (d i j - d j i + (g i * g j - g j * g i)) -
          (d i j - d j i + (g i * g j - g j * g i)) * g l)) +
      ((e i j l - e i l j + (g j * d i l + d i j * g l - (g l * d i j + d i l * g j))) +
        (g i * (d j l - d l j + (g j * g l - g l * g j)) -
          (d j l - d l j + (g j * g l - g l * g j)) * g i)) +
      ((e j l i - e j i l + (g l * d j i + d j l * g i - (g i * d j l + d j i * g l))) +
        (g j * (d l i - d i l + (g l * g i - g i * g l)) -
          (d l i - d i l + (g l * g i - g i * g l)) * g j)) = 0 := by
    rw [es l i j, es l j i, es i j l]
    noncomm_ring
  have hm' := congrFun (congrFun hm a) k
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.zero_apply] at hm'
  rw [hc, hc, hc]
  linarith


/-- A cyclic identity in the first three indices is preserved by a change of frame. -/
lemma cyc_frame {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → Fin n → Fin n → ℝ)
    (hY : ∀ u p q, Y u p q + Y p q u + Y q u p = 0) (v i j : Fin n) :
    (∑ u, ∑ p, ∑ q, E u v * E p i * E q j * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u i * E p j * E q v * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u j * E p v * E q i * Y u p q) = 0 := by
  have r1 : ∀ f : Fin n → Fin n → Fin n → ℝ, ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ p, ∑ q, f p q u := by
    intro f
    calc ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ q, ∑ p, f u p q :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ u, ∑ p, f u p q := Finset.sum_comm
  rw [r1 fun u p q => E u i * E p j * E q v * Y u p q,
    r1 fun u p q => E u j * E p v * E q i * Y u p q,
    r1 fun u p q => E p j * E q v * E u i * Y p q u]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
    linear_combination E u v * E p i * E q j * hY u p q

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1.H3 := by
  intro h1 h2 U G P hU hG hs hp hP hC x hx a l i j k
  obtain ⟨E, hE, b, c, J, -, -, hJ1, hJ2, hJ3, hR⟩ := hC x hx
  have hEF : E * (E.transpose * G x) = 1 := mul_eq_one_comm.1 hE
  choose A hA hD using fun v => h1 U G P hU hG hs hp hP hC x hx E hE v
  have hB : ∀ d u p q r, covariantCurvature G x d u p q r + covariantCurvature G x d p q u r +
      covariantCurvature G x d q u p r = 0 := fun d u p q r => bianchi2 (n := 16) ⟨hU, hG, hs, hp⟩ hx d u p q r
  obtain ⟨X, hX⟩ : ∃ X : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u p q r b,
      X u p q r b = ∑ d, G x d b * covariantCurvature G x d u p q r := ⟨_, fun _ _ _ _ _ => rfl⟩
  have hXB : ∀ u p q r b, X u p q r b + X p q u r b + X q u p r b = 0 := by
    intro u p q r b
    simp only [hX, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun d _ => by linear_combination G x d b * hB d u p q r
  obtain ⟨T4, hT⟩ : ∃ T4 : Matrix (Fin 16) (Fin 16) ℝ → (Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) →
      Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b :=
    ⟨fun E X p q r s => ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b,
      fun _ _ _ _ _ _ => rfl⟩
  have hcyc : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) + (∑ u, E u i * T4 E (X u) j v k l) +
      (∑ u, E u j * T4 E (X u) v i k l) = 0 := by
    intro v i j k l
    have key : ∀ v i j, (∑ u, E u v * T4 E (X u) i j k l) =
        ∑ u, ∑ p, ∑ q, E u v * E p i * E q j * ∑ r, ∑ b, E r k * E b l * X u p q r b := by
      intro v i j
      simp only [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [key, key, key]
    refine cyc_frame E (fun u p q => ∑ r, ∑ b, E r k * E b l * X u p q r b) (fun u p q => ?_) v i j
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ => by
      linear_combination E r k * E b l * hXB u p q r b
  have hD0 : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) = 0 := by
    have hDf : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) = ∑ w,
        (A v w i * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) w j k l +
          A v w j * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i w k l +
          A v w k * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j w l +
          A v w l * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j k w) := by
      intro v i j k l
      simp only [hT, hX]
      exact hD v i j k l
    have hR' : ∀ i j k l, T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j k l =
        _ := fun i j k l => (hT _ _ _ _ _ _).trans (hR i j k l)
    exact h2 b c J _ A (fun v i j k l => ∑ u, E u v * T4 E (X u) i j k l) hJ1 hJ2 hJ3 hR' hA
      hDf hcyc
  have hX0 : ∀ u p q r b, X u p q r b = 0 := by
    intro u
    exact T4_inj hT hEF (fun i j k l => contract_inj hEF (f := fun u => T4 E (X u) i j k l)
      (fun v => hD0 v i j k l) u)
  have hdet := loc_isUnit ⟨hU, hG, hs, hp⟩ hx
  exact contract_inj (Matrix.mul_nonsing_inv _ hdet)
    (f := fun d => covariantCurvature G x d l i j k) (fun b => by rw [← hX]; exact hX0 l i j k b) a


end OMA.R_wp_osserman_conjecture_R2_H3_R1_H3_R1

section

-- Credit: @bigdegenenergy
-- The covariant derivative of a curvature tensor with Cayley structure and fixed Jacobi spectrum
-- is an infinitesimal rotation: parallel frame along a line, compactness of Clifford systems, and
-- a nearest point argument in the set of systems that represent the same tensor.


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1

open Manifold
open scoped Manifold ContDiff BigOperators Topology
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H3_R1

variable {n : ℕ}

abbrev Ten (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

def T4 (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) : Ten n := fun p q r s =>
  ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b

lemma hT : ∀ (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b := fun _ _ _ _ _ _ => rfl

lemma nest (E : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) (p q r s : Fin n) : T4 E X p q r s =
      ∑ i, E i p * ∑ j, E j q * ∑ k, E k r * ∑ b, E b s * X i j k b := T4_nest hT E X p q r s

/-- Clifford form. -/
def Phi {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ) : Ten n :=
  fun i j k l => a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k)

def Cliff {m : ℕ} (J : Fin m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ s, (J s).transpose = J s) ∧ (∀ s, J s * J s = 1) ∧
    (∀ s t, s ≠ t → J s * J t = -(J t * J s))

/-- Action of a matrix on a tensor. -/
def Act (A : Matrix (Fin n) (Fin n) ℝ) (R : Ten n) : Ten n := fun i j k l =>
  ∑ w, (A w i * R w j k l + A w j * R i w k l + A w k * R i j w l + A w l * R i j k w)

lemma swap (e f : Fin n → ℝ) (g : Fin n → Fin n → ℝ) :
    ∑ p, e p * ∑ q, f q * g p q = ∑ q, f q * ∑ p, e p * g p q := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma con (E O : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (i : Fin n) :
    ∑ p, (E * O) p i * f p = ∑ a, O a i * ∑ p, E p a * f p := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma T4_comp (E O : Matrix (Fin n) (Fin n) ℝ) (X : Ten n) : T4 (E * O) X = T4 O (T4 E X) := by
  funext i j k l
  have h2 : ∀ p q, ∑ r, (E * O) r k * ∑ b, (E * O) b l * X p q r b =
      ∑ r', O r' k * ∑ b', O b' l * ∑ r, E r r' * ∑ b, E b b' * X p q r b := by
    intro p q
    rw [con]
    refine Finset.sum_congr rfl fun r' _ => ?_
    congr 1
    simp only [con]
    exact swap _ _ _
  have h3 : ∀ p, ∑ q, (E * O) q j * ∑ r, (E * O) r k * ∑ b, (E * O) b l * X p q r b =
      ∑ q', O q' j * ∑ r', O r' k * ∑ b', O b' l *
        ∑ q, E q q' * ∑ r, E r r' * ∑ b, E b b' * X p q r b := by
    intro p
    rw [con]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [h2]
    rw [swap]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [swap]
  rw [nest, nest, con]
  refine Finset.sum_congr rfl fun p' _ => ?_
  simp only [h3]
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [nest]

lemma sand (O M : Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    ∑ p, ∑ b, O p i * O b l * M p b = (O.transpose * M * O) i l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma T4_pq (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M p q * N r b) i j k l =
      (O.transpose * M * O) i j * (O.transpose * N * O) k l := by
  rw [← sand, ← sand, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma T4_pb (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M p b * N q r) i j k l =
      (O.transpose * M * O) i l * (O.transpose * N * O) j k := by
  rw [← sand, ← sand, ← sum_prod1]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_qb (O M N : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    T4 O (fun p q r b => M q b * N p r) i j k l =
      (O.transpose * M * O) j l * (O.transpose * N * O) i k := by
  rw [← sand, ← sand, ← sum_prod1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_add (O : Matrix (Fin n) (Fin n) ℝ) (X Y : Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => X p q r b + Y p q r b) i j k l = T4 O X i j k l + T4 O Y i j k l := by
  simp only [T4, mul_add, Finset.sum_add_distrib]

lemma T4_smul (O : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (X : Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => K * X p q r b) i j k l = K * T4 O X i j k l := by
  simp only [T4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring

lemma T4_sum {m : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (X : Fin m → Ten n) (i j k l : Fin n) :
    T4 O (fun p q r b => ∑ s, X s p q r b) i j k l = ∑ s, T4 O (X s) i j k l := by
  simp only [T4, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]

lemma Phi_frame {m : ℕ} (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (O : Matrix (Fin n) (Fin n) ℝ) (hO : O.transpose * O = 1) :
    T4 O (Phi a c J) = Phi a c (fun s => O.transpose * J s * O) := by
  funext i j k l
  have h1 : ∀ s, T4 O (fun p q r b => c s * (J s p b * J s q r - J s q b * J s p r)) i j k l = c s * ((O.transpose * J s * O) i l *
        (O.transpose * J s * O) j k - (O.transpose * J s * O) j l * (O.transpose * J s * O) i k) := by
    intro s
    have e : (fun p q r b => c s * (J s p b * J s q r - J s q b * J s p r)) = fun p q r b => c s * (J s p b * J s q r +
        (-1) * (J s q b * J s p r)) := by
      funext p q r b; ring
    rw [e, T4_smul, T4_add, T4_smul, T4_pb, T4_qb]
    ring
  have h2 := T4_form (hT (n := n)) (A := 1) (E := O) (by rw [Matrix.mul_one, hO]) a i j k l
  unfold Phi
  rw [T4_add, T4_sum]
  simp only [h1]
  congr 1

lemma cliff_frame {m : ℕ} {J : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J)
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O.transpose * O = 1) :
    Cliff (fun s => O.transpose * J s * O) := by
  have hO' : O * O.transpose = 1 := mul_eq_one_comm.1 hO
  have key : ∀ A B : Matrix (Fin n) (Fin n) ℝ, (O.transpose * A * O) * (O.transpose * B * O) =
      O.transpose * (A * B) * O := by
    intro A B
    calc _ = O.transpose * A * (O * O.transpose) * B * O := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hO']; simp only [Matrix.mul_assoc, Matrix.one_mul]
  refine ⟨fun s => ?_, fun s => ?_, fun s t hst => ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJ.1 s]
    simp [Matrix.mul_assoc]
  · rw [key, hJ.2.1 s]
    simp [hO]
  · rw [key, key, hJ.2.2 s t hst]
    simp

/-- One contraction with a frame that moves by -N. -/
lemma step {E : ℝ → Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hE : ∀ a i, HasDerivAt (fun t => E t a i) (-∑ c, N a c * E t c i) t)
    {X : Fin n → ℝ → ℝ} {Y : Fin n → ℝ}
    (hX : ∀ b, HasDerivAt (X b) (Y b + ∑ c, N c b * X c t) t) (l : Fin n) :
    HasDerivAt (fun t => ∑ b, E t b l * X b t) (∑ b, E t b l * Y b) t := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hE b l).mul (hX b)).congr_deriv ?_
  have e : ∑ b, (∑ c, N b c * E t c l) * X b t = ∑ b, E t b l * ∑ c, N c b * X c t := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [neg_mul, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [e]
  ring

/-- A tensor that moves by N in each index plus Y, seen in a frame that moves by -N. -/
lemma frame_deriv {E : ℝ → Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hE : ∀ a i, HasDerivAt (fun t => E t a i) (-∑ c, N a c * E t c i) t)
    {X : ℝ → Ten n} {Y : Ten n}
    (hX : ∀ p q r b, HasDerivAt (fun t => X t p q r b) (Y p q r b + Act N (X t) p q r b) t)
    (i j k l : Fin n) :
    HasDerivAt (fun t => T4 (E t) (X t) i j k l) (T4 (E t) Y i j k l) t := by
  have h1 : ∀ p q r, HasDerivAt (fun t => ∑ b, E t b l * X t p q r b)
      (∑ b, E t b l * (Y p q r b + ∑ c, (N c p * X t c q r b + N c q * X t p c r b +
        N c r * X t p q c b))) t := fun p q r => step hE (fun b => (hX p q r b).congr_deriv (by
          simp only [Act, Finset.sum_add_distrib]; ring)) l
  have h2 : ∀ p q, HasDerivAt (fun t => ∑ r, E t r k * ∑ b, E t b l * X t p q r b)
      (∑ r, E t r k * ((∑ b, E t b l * Y p q r b) +
        ∑ c, (N c p * (∑ b, E t b l * X t c q r b) + N c q * (∑ b, E t b l * X t p c r b)))) t :=
    fun p q => step hE (fun r => (h1 p q r).congr_deriv (by
      have s1 := swap (fun b => E t b l) (fun c => N c p) (fun b c => X t c q r b)
      have s2 := swap (fun b => E t b l) (fun c => N c q) (fun b c => X t p c r b)
      have s3 := swap (fun b => E t b l) (fun c => N c r) (fun b c => X t p q c b)
      simp only [mul_add, Finset.sum_add_distrib]
      linarith)) k
  have h3 : ∀ p, HasDerivAt (fun t => ∑ q, E t q j * ∑ r, E t r k * ∑ b, E t b l * X t p q r b)
      (∑ q, E t q j * ((∑ r, E t r k * ∑ b, E t b l * Y p q r b) +
        ∑ c, N c p * (∑ r, E t r k * ∑ b, E t b l * X t c q r b))) t :=
    fun p => step hE (fun q => (h2 p q).congr_deriv (by
      have s1 := swap (fun r => E t r k) (fun c => N c p) (fun r c => ∑ b, E t b l * X t c q r b)
      have s2 := swap (fun r => E t r k) (fun c => N c q) (fun r c => ∑ b, E t b l * X t p c r b)
      simp only [mul_add, Finset.sum_add_distrib]
      linarith)) j
  have h4 := step hE (fun p => (h3 p).congr_deriv (show _ =
      (∑ q, E t q j * ∑ r, E t r k * ∑ b, E t b l * Y p q r b) +
        ∑ c, N c p * (∑ q, E t q j * ∑ r, E t r k * ∑ b, E t b l * X t c q r b) by
      have s1 := swap (fun q => E t q j) (fun c => N c p)
        (fun q c => ∑ r, E t r k * ∑ b, E t b l * X t c q r b)
      simp only [mul_add, Finset.sum_add_distrib]
      linarith)) i
  simp only [nest]
  exact h4

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1

open Manifold
open scoped Manifold ContDiff BigOperators Topology
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H3_R1

variable {n : ℕ}

noncomputable def low (G : Model n → Matrix (Fin n) (Fin n) ℝ) (z : Model n) : Ten n := fun p q r b =>
  ∑ d, G z d b * curvature G z d p q r

def Good (G : Model n → Matrix (Fin n) (Fin n) ℝ) (U : Set (Model n)) : Prop :=
  IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) ∧ (∀ x i j, G x i j = G x j i) ∧
    ∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j

lemma curv_diff {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)} (h : Good G U)
    {x : Model n} (hx : x ∈ U) (a i j k : Fin n) :
    DifferentiableAt ℝ (fun y => curvature G y a i j k) x := by
  have sm := fun a i j => loc_chr_smooth h a i j
  refine cd_diff h.1 ?_ hx
  unfold curvature
  exact ((cd_smooth h.1 (sm a j k) i).sub (cd_smooth h.1 (sm a i k) j)).add
    (ContDiffOn.sum fun b _ => ((sm a i b).mul (sm b j k)).sub ((sm a j b).mul (sm b i k)))

lemma cd_low {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)} (h : Good G U)
    {x : Model n} (hx : x ∈ U) (u p q r b : Fin n) :
    coordinateDerivative u (fun y => low G y p q r b) x =
      (∑ d, G x d b * covariantCurvature G x d u p q r) +
        ∑ c, (christoffel G x c u p * low G x c q r b + christoffel G x c u q * low G x p c r b +
          christoffel G x c u r * low G x p q c b + christoffel G x c u b * low G x p q r c) := by
  have e1 := cd_sum_mul (a := fun d y => G y d b) (b := fun d y => curvature G y d p q r)
    (fun d => cd_diff h.1 (h.2.1 d b) hx) (fun d => curv_diff h hx d p q r) u
  unfold low
  refine e1.trans ?_
  have s1 := swap (fun d => G x d b) (fun c => christoffel G x c u p)
    (fun d c => curvature G x d c q r)
  have s2 := swap (fun d => G x d b) (fun c => christoffel G x c u q)
    (fun d c => curvature G x d p c r)
  have s3 := swap (fun d => G x d b) (fun c => christoffel G x c u r)
    (fun d c => curvature G x d p q c)
  have s4 : ∑ d, coordinateDerivative u (fun y => G y d b) x * curvature G x d p q r =
      (∑ d, G x d b * ∑ c, christoffel G x d u c * curvature G x c p q r) +
        ∑ c, christoffel G x c u b * ∑ d, G x d c * curvature G x d p q r := by
    simp only [loc_compat h hx, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [h.2.2.1 x]; ring
  simp only [covariantCurvature, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

lemma chain {f : Model n → ℝ} {y : ℝ → Model n} {w : Model n} {t : ℝ}
    (hf : DifferentiableAt ℝ f (y t)) (hy : HasDerivAt y w t) :
    HasDerivAt (fun t => f (y t)) (∑ u, w u * coordinateDerivative u f (y t)) t := by
  refine (hf.hasFDerivAt.comp_hasDerivAt t hy).congr_deriv ?_
  have hw : w = ∑ u, w u • (EuclideanSpace.single u (1 : ℝ) : Model n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [map_smul]; rfl

theorem curve {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)} (h : Good G U)
    {x : Model n} (hx : x ∈ U) (E0 : Matrix (Fin n) (Fin n) ℝ)
    (hE0 : E0.transpose * G x * E0 = 1) (w : Model n) :
    ∃ (y : ℝ → Model n) (E : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε : ℝ), 0 < ε ∧ y 0 = x ∧ E 0 = E0 ∧
      (∀ t ∈ Set.Ioo (-ε) ε, y t ∈ U ∧ (E t).transpose * G (y t) * E t = 1) ∧
      ∀ i j k l, HasDerivAt (fun t => T4 (E t) (low G (y t)) i j k l)
        (T4 E0 (fun p q r b => ∑ u, w u * ∑ d, G x d b * covariantCurvature G x d u p q r)
          i j k l) 0 := by
  let f : Model n × (Fin n → Fin n → ℝ) → Model n × (Fin n → Fin n → ℝ) := fun z =>
    (w, fun a i => -∑ c, (∑ u, w u * christoffel G z.1 a u c) * z.2 c i)
  have hf : ContDiffAt ℝ 1 f ((x, E0) : Model n × (Fin n → Fin n → ℝ)) := by
    refine contDiffAt_const.prodMk (contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun i =>
      (ContDiffAt.sum fun c _ => (ContDiffAt.sum fun u _ => contDiffAt_const.mul ?_).mul ?_).neg)
    · have h1 : ContDiffAt ℝ 1 (fun y => christoffel G y a u c) x :=
        ((loc_chr_smooth h a u c).contDiffAt (h.1.mem_nhds hx)).of_le (by simp)
      exact ContDiffAt.comp ((x, E0) : Model n × (Fin n → Fin n → ℝ)) (g := fun y => christoffel G y a u c) h1 contDiffAt_fst
    · exact contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_snd c) i
  obtain ⟨α, h0, ε, hε, hα⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hy : ∀ t ∈ Set.Ioo (0 - ε) (0 + ε), HasDerivAt (fun t => (α t).1) w t := fun t ht =>
    (hα t ht).fst
  have hE : ∀ t ∈ Set.Ioo (0 - ε) (0 + ε), ∀ a i, HasDerivAt (fun t => (α t).2 a i)
      (-∑ c, (∑ u, w u * christoffel G (α t).1 a u c) * (α t).2 c i) t := fun t ht a i =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hα t ht).snd a) i
  have h00 : (0 : ℝ) ∈ Set.Ioo (0 - ε) (0 + ε) := by constructor <;> linarith
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), (α t).1 ∈ U := by
    refine (hy 0 h00).continuousAt.eventually_mem ?_
    rw [h0]
    exact h.1.mem_nhds hx
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.1 hc
  have hsub : ∀ t ∈ Set.Ioo (-min ε δ) (min ε δ), t ∈ Set.Ioo (0 - ε) (0 + ε) ∧ (α t).1 ∈ U := by
    intro t ht
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hδU ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmin : 0 < min ε δ := lt_min hε hδ
  refine ⟨fun t => (α t).1, fun t => (α t).2, min ε δ, hmin, by simp [h0], by simp [h0], ?_, ?_⟩
  · intro t ht
    refine ⟨(hsub t ht).2, ?_⟩
    ext i l
    have hd : ∀ t ∈ Set.Ioo (-min ε δ) (min ε δ), HasDerivAt
        (fun t => ∑ a, (α t).2 a i * ∑ b, (α t).2 b l * G (α t).1 a b) 0 t := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := hsub t ht
      have g1 : ∀ a b, HasDerivAt (fun t => G (α t).1 a b)
          ((∑ c, (∑ u, w u * christoffel G (α t).1 c u a) * G (α t).1 c b) +
            ∑ c, (∑ u, w u * christoffel G (α t).1 c u b) * G (α t).1 a c) t := by
        intro a b
        refine (chain (cd_diff h.1 (h.2.1 a b) ht2) (hy t ht1)).congr_deriv ?_
        simp only [loc_compat h ht2, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
          Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [h.2.2.1 _ a]; ring
      have g2 := fun a => step (E := fun t => (α t).2)
        (N := fun a c => ∑ u, w u * christoffel G (α t).1 a u c) (hE t ht1) (g1 a) l
      have g3 := step (E := fun t => (α t).2)
        (N := fun a c => ∑ u, w u * christoffel G (α t).1 a u c) (Y := fun _ => 0) (hE t ht1)
        (fun a => (g2 a).congr_deriv (by rw [zero_add]; exact swap _ _ _)) i
      exact g3.congr_deriv (by simp)
    have e := (isOpen_Ioo (a := -min ε δ) (b := min ε δ)).is_const_of_deriv_eq_zero
      isPreconnected_Ioo (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) ht (y := 0) ⟨by linarith, hmin⟩
    have m : ∀ (E g : Matrix (Fin n) (Fin n) ℝ), (E.transpose * g * E) i l =
        ∑ a, E a i * ∑ b, E b l * g a b := by
      intro E g
      rw [← sand]
      simp only [Finset.mul_sum, mul_assoc]
    refine (m _ _).trans (e.trans ?_)
    rw [h0, ← hE0]
    exact (m _ _).symm
  · intro i j k l
    have hx' : (α 0).1 = x := by rw [h0]
    have hE' : (α 0).2 = E0 := by rw [h0]
    have g := frame_deriv (E := fun t => (α t).2)
      (N := fun a c => ∑ u, w u * christoffel G (α 0).1 a u c) (t := 0) (hE 0 h00)
      (X := fun t => low G (α t).1)
      (Y := fun p q r b => ∑ u, w u * ∑ d, G x d b * covariantCurvature G x d u p q r)
      (fun p q r b => by
        have hz : (α 0).1 ∈ U := by rw [hx']; exact hx
        have hl : DifferentiableAt ℝ (fun y => low G y p q r b) (α 0).1 := by
          unfold low
          exact DifferentiableAt.fun_sum fun d _ =>
            (cd_diff h.1 (h.2.1 d b) hz).fun_mul (curv_diff h hz d p q r)
        refine (chain hl (hy 0 h00)).congr_deriv ?_
        rw [hx']
        simp only [cd_low h hx, Act, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
          Finset.mul_sum]
        have sc : ∀ f : Fin n → Fin n → Fin n → ℝ, (∑ u, ∑ c, w u * (f c u p * 1)) = ∑ c, ∑ u,
          w u * (f c u p * 1) := fun f => Finset.sum_comm
        congr 1
        rw [Finset.sum_comm (f := fun u c => w u * (christoffel G x c u p * low G x c q r b)),
          Finset.sum_comm (f := fun u c => w u * (christoffel G x c u q * low G x p c r b)),
          Finset.sum_comm (f := fun u c => w u * (christoffel G x c u r * low G x p q c b)),
          Finset.sum_comm (f := fun u c => w u * (christoffel G x c u b * low G x p q r c))]
        simp only [mul_assoc]) i j k l
    rw [hE'] at g
    exact g

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1

open scoped BigOperators
open Matrix

variable {n : ℕ}

def jac (R : Ten n) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

lemma skew_dot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u w : Fin n → ℝ) :
    A *ᵥ u ⬝ᵥ w = -(u ⬝ᵥ A *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
    neg_dotProduct, neg_neg]

lemma skew_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (u : Fin n → ℝ) :
    u ⬝ᵥ A *ᵥ u = 0 := by
  have h := skew_dot hA u u
  rw [dotProduct_comm] at h
  linarith

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1

open scoped BigOperators Topology
open Matrix Filter

variable {n m : ℕ}

abbrev Sys (n m : ℕ) := Fin m → Fin n → Fin n → ℝ

/-- Derivative of the Clifford form. -/
def dPhi (c : Fin m → ℝ) (J K : Fin m → Matrix (Fin n) (Fin n) ℝ) : Ten n := fun i j k l =>
  ∑ s, c s * (K s i l * J s j k + J s i l * K s j k - (K s j l * J s i k + J s j l * K s i k))

lemma Phi_expand (a : ℝ) (c : Fin m → ℝ) (J K J' : Fin m → Matrix (Fin n) (Fin n) ℝ) (e : ℝ)
    (h : ∀ s i j, J' s i j = J s i j + e * K s i j) (i j k l : Fin n) :
    Phi a c J' i j k l = Phi a c J i j k l + e * (dPhi c J K i j k l + e * Phi 0 c K i j k l) := by
  simp only [Phi, dPhi, h, zero_mul, zero_add, Finset.mul_sum, mul_add e]
  rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

lemma act_phi {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (a : ℝ) (c : Fin m → ℝ)
    (J : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Act A (Phi a c J) = dPhi c J (fun s => J s * A - A * J s) := by
  funext i j k l
  have sk : ∀ i j, A i j = -A j i := fun i j => by
    have := congrFun (congrFun hA j) i
    simpa using this
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℝ) i l, ∑ w, A w i * M w l + ∑ w, A w l * M i w =
      (M * A - A * M) i l := by
    intro M i l
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun w _ => by rw [sk w i]; ring
  have e2 : ∀ i l, ∑ w, A w i * (if w = l then (1 : ℝ) else 0) +
      ∑ w, A w l * (if i = w then 1 else 0) = 0 := by
    intro i l
    simp [sk l i]
  -- split the action into the six pairs
  have h0 : Act A (Phi a c J) i j k l =
      a * ((∑ w, A w i * (if w = l then (1 : ℝ) else 0) + ∑ w, A w l * (if i = w then 1 else 0)) *
          (if j = k then 1 else 0) +
        (if i = l then 1 else 0) * (∑ w, A w j * (if w = k then (1 : ℝ) else 0) +
          ∑ w, A w k * (if j = w then 1 else 0)) -
        ((∑ w, A w j * (if w = l then (1 : ℝ) else 0) + ∑ w, A w l * (if j = w then 1 else 0)) *
          (if i = k then 1 else 0) +
        (if j = l then 1 else 0) * (∑ w, A w i * (if w = k then (1 : ℝ) else 0) +
          ∑ w, A w k * (if i = w then 1 else 0)))) +
      ∑ s, c s * ((∑ w, A w i * J s w l + ∑ w, A w l * J s i w) * J s j k +
        J s i l * (∑ w, A w j * J s w k + ∑ w, A w k * J s j w) -
        ((∑ w, A w j * J s w l + ∑ w, A w l * J s j w) * J s i k +
        J s j l * (∑ w, A w i * J s w k + ∑ w, A w k * J s i w))) := by
    simp only [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e3 : ∀ i j k l, Phi a c J i j k l = a * ((if i = l then 1 else 0) *
        (if j = k then 1 else 0) - (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k) :=
      fun _ _ _ _ => rfl
    simp only [e3, mul_add, Finset.mul_sum]
    have e4 : ∀ p q r t x y z v : ℝ, p + x + (q + y) + (r + z) + (t + v) =
      (p + q + r + t) + (x + y + z + v) := by intros; ring
    rw [e4]
    congr 1
    · ring
    · simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
  rw [h0]
  simp only [e2, e1]
  simp [dPhi]

/-- An infinitesimal deformation of a Clifford system is an infinitesimal rotation. -/
lemma lin {J K : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J)
    (hK : ∀ s, (K s).transpose = K s)
    (hr : ∀ s t, J s * K t + K s * J t + (K t * J s + J t * K s) = 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ ∀ s, K s = J s * A - A * J s := by
  suffices h : ∀ r : ℕ, ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧
      ∀ s : Fin m, s.val < r → K s = J s * A - A * J s by
    obtain ⟨A, hA, h⟩ := h m
    exact ⟨A, hA, fun s => h s s.2⟩
  intro r
  induction r with
  | zero => exact ⟨0, by simp, fun s hs => absurd hs (by omega)⟩
  | succ r ih =>
    obtain ⟨A, hA, h⟩ := ih
    by_cases hrm : r < m
    · let t : Fin m := ⟨r, hrm⟩
      obtain ⟨L, hL⟩ : ∃ L, L = K t - (J t * A - A * J t) := ⟨_, rfl⟩
      have hLt : L.transpose = L := by
        rw [hL]
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, hK, hA, hJ.1]
        noncomm_ring
      have h1 : J t * L + L * J t = 0 := by
        have h2 := hr t t
        have h3 := hJ.2.1 t
        have h4 : J t * K t + K t * J t = 0 := by
          have : (2 : ℝ) • (J t * K t + K t * J t) = 0 := by
            rw [← h2, two_smul]
            abel
          exact (smul_eq_zero.1 this).resolve_left (by norm_num)
        calc J t * L + L * J t = (J t * K t + K t * J t) - (J t * J t) * A + A * (J t * J t) := by
              rw [hL]; noncomm_ring
          _ = 0 := by rw [h4, h3]; noncomm_ring
      have h2 : ∀ s : Fin m, s.val < r → J s * L + L * J s = 0 := by
        intro s hs
        have hst : s ≠ t := fun h => by rw [h] at hs; exact lt_irrefl _ hs
        have h3 := hr s t
        have h4 := hJ.2.2 s t hst
        rw [h s hs] at h3
        have h5 : J s * J t + J t * J s = 0 := by rw [h4]; abel
        calc J s * L + L * J s = (J s * K t + (J s * A - A * J s) * J t +
              (K t * J s + J t * (J s * A - A * J s))) - (J s * J t + J t * J s) * A +
              A * (J s * J t + J t * J s) := by rw [hL]; noncomm_ring
          _ = 0 := by rw [h3, h5]; simp
      refine ⟨A + (1 / 2 : ℝ) • (J t * L), ?_, fun s hs => ?_⟩
      · have : L * J t = -(J t * L) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hA, hLt, hJ.1,
          this, smul_neg]
        abel
      · have e : J s * (A + (1 / 2 : ℝ) • (J t * L)) - (A + (1 / 2 : ℝ) • (J t * L)) * J s =
            (J s * A - A * J s) + (1 / 2 : ℝ) • (J s * (J t * L) - J t * L * J s) := by
          rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          abel
        rw [e]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | hs
        · have hst : s ≠ t := fun h => by rw [h] at hs; exact lt_irrefl _ hs
          have h3 : J s * (J t * L) - J t * L * J s = 0 := by
            calc J s * (J t * L) - J t * L * J s = (J s * J t) * L - J t * (L * J s) := by
                  noncomm_ring
              _ = 0 := by
                  rw [hJ.2.2 s t hst, show L * J s = -(J s * L) by
                    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2 s hs]
                  noncomm_ring
          rw [h3, smul_zero, add_zero]
          exact h s hs
        · have hst : s = t := Fin.ext hs
          rw [hst]
          have h3 : J t * (J t * L) - J t * L * J t = (2 : ℝ) • L := by
            calc J t * (J t * L) - J t * L * J t = (J t * J t) * L - J t * (L * J t) := by
                  noncomm_ring
              _ = (J t * J t) * L + (J t * J t) * L := by
                  rw [show L * J t = -(J t * L) by
                    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1]
                  noncomm_ring
              _ = _ := by rw [hJ.2.1 t, two_smul]; noncomm_ring
          rw [h3, hL, smul_smul]
          norm_num
    · exact ⟨A, hA, fun s hs => h s (by have := s.2; omega)⟩

lemma exp_curve {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) :
    ∃ g : ℝ → Matrix (Fin n) (Fin n) ℝ, g 0 = 1 ∧ (∀ t, (g t).transpose * g t = 1) ∧
      ∀ t a b, HasDerivAt (fun t => g t a b) (-∑ c, A a c * g t c b) t := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨fun t => NormedSpace.exp (t • (-A)), by simp, fun t => ?_, fun t a b => ?_⟩
  · beta_reduce
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_neg, hA, neg_neg,
      smul_neg, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))
  · have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t
    have h2 := ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t h)
    refine h2.congr_deriv ?_
    change (-A * NormedSpace.exp (t • -A)) a b = _
    rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply]

lemma rot_fix {A : Matrix (Fin n) (Fin n) ℝ} {g : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : g 0 = 1)
    (hg : ∀ t a b, HasDerivAt (fun t => g t a b) (-∑ c, A a c * g t c b) t) {R : Ten n}
    (hR : ∀ i j k l, Act A R i j k l = 0) (t : ℝ) : T4 (g t) R = R := by
  funext i j k l
  have h : ∀ t, HasDerivAt (fun t => T4 (g t) R i j k l) 0 t := fun t =>
    (frame_deriv (N := A) (X := fun _ => R) (Y := fun _ _ _ _ => 0) (hg t) (fun p q r b =>
      (hasDerivAt_const t (R p q r b)).congr_deriv (by rw [hR, add_zero])) i j k l).congr_deriv
        (by simp [T4])
  have h1 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  refine h1.trans ?_
  rw [h0, nest]
  simp [Matrix.one_apply]

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1

open scoped BigOperators Topology
open Matrix Filter

variable {n m : ℕ}

lemma cliff_bound {J : Fin m → Matrix (Fin n) (Fin n) ℝ} (hJ : Cliff J) (s : Fin m)
    (i j : Fin n) : |J s i j| ≤ 1 := by
  have h1 : (J s).transpose * J s = 1 := by rw [hJ.1, hJ.2.1]
  have h2 := congrFun (congrFun h1 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 : J s i j * J s i j ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => (J s).transpose j x * J s x j)
      (fun x _ => mul_self_nonneg (J s x j)) (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 h3

lemma cliff_closed : IsClosed {J : Fin m → Matrix (Fin n) (Fin n) ℝ | Cliff J} := by
  have e : ∀ s, Continuous fun J : Fin m → Matrix (Fin n) (Fin n) ℝ => J s := continuous_apply
  have h1 : IsClosed {J : Fin m → Matrix (Fin n) (Fin n) ℝ | ∀ s, (J s).transpose = J s} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (e s).matrix_transpose (e s)
  have h2 : IsClosed {J : Fin m → Matrix (Fin n) (Fin n) ℝ | ∀ s, J s * J s = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq ((e s).matrix_mul (e s)) continuous_const
  have h3 : IsClosed {J : Fin m → Matrix (Fin n) (Fin n) ℝ |
      ∀ s t, s ≠ t → J s * J t = -(J t * J s)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq ((e s).matrix_mul (e t)) ((e t).matrix_mul (e s)).neg
  exact h1.inter (h2.inter h3)

lemma cliff_compact : IsCompact {J : Sys n m | Cliff (n := n) J} := by
  refine Metric.isCompact_of_isClosed_isBounded cliff_closed ?_
  refine (Metric.isBounded_closedBall (x := (0 : Sys n m)) (r := 1)).subset fun J hJ => ?_
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  exact cliff_bound hJ s i j

lemma phi_cont (a : ℝ) (c : Fin m → ℝ) (i j k l : Fin n) :
    Continuous fun J : Sys n m => Phi a c J i j k l := by
  have e : ∀ s i j, Continuous fun J : Sys n m => J s i j := fun s i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply s))
  unfold Phi
  refine continuous_const.add (continuous_finsetSum _ fun s _ => continuous_const.mul ?_)
  exact ((e _ _ _).mul (e _ _ _)).sub ((e _ _ _).mul (e _ _ _))

lemma dphi_lim (c : Fin m → ℝ) {J K : ℕ → Sys n m} {J' K' : Sys n m}
    (hJ : Tendsto J atTop (𝓝 J')) (hK : Tendsto K atTop (𝓝 K')) (i j k l : Fin n) :
    Tendsto (fun r => dPhi c (J r) (K r) i j k l) atTop (𝓝 (dPhi c J' K' i j k l)) := by
  have e : ∀ {F : ℕ → Sys n m} {F' : Sys n m}, Tendsto F atTop (𝓝 F') → ∀ s i j,
      Tendsto (fun r => F r s i j) atTop (𝓝 (F' s i j)) := fun h s i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h s) i) j
  have a := e hJ
  have b := e hK
  unfold dPhi
  refine tendsto_finsetSum _ fun s _ => tendsto_const_nhds.mul ?_
  exact (((b _ _ _).mul (a _ _ _)).add ((a _ _ _).mul (b _ _ _))).sub
    (((b _ _ _).mul (a _ _ _)).add ((a _ _ _).mul (b _ _ _)))

lemma act_smul (x : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (R : Ten n) (i j k l : Fin n) :
    Act (x • A) R i j k l = x * Act A R i j k l := by
  simp only [Act, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Rotated systems leave the minimizer in the direction of the rotation. -/
lemma rot_lim {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A)
    {g : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : g 0 = 1)
    (hg : ∀ t a b, HasDerivAt (fun t => g t a b) (-∑ c, A a c * g t c b) t)
    {J0 : ℕ → Matrix (Fin n) (Fin n) ℝ} {J' : Matrix (Fin n) (Fin n) ℝ}
    (hJ : Tendsto J0 atTop (𝓝 J')) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hne : ∀ᶠ r in atTop, ε r ≠ 0) :
    Tendsto (fun r => (ε r)⁻¹ • ((g (-ε r)).transpose * J0 r * g (-ε r) - J0 r)) atTop
      (𝓝 (J' * A - A * J')) := by
  obtain ⟨H, hHd⟩ : ∃ H : ℕ → Matrix (Fin n) (Fin n) ℝ, ∀ r, H r = (ε r)⁻¹ • (g (-ε r) - 1) :=
    ⟨_, fun _ => rfl⟩
  have hH : Tendsto H atTop (𝓝 A) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hg 0 a b))
    have h2 : Tendsto (fun r => -ε r) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hε.neg, ?_⟩
      filter_upwards [hne] with r hr
      simpa using hr
    have h3 := (h1.comp h2).neg
    have h4 : -(-∑ c, A a c * g 0 c b) = A a b := by
      rw [h0, neg_neg, ← Matrix.mul_apply, Matrix.mul_one]
    rw [h4] at h3
    refine h3.congr fun r => ?_
    simp only [hHd, Function.comp, h0, zero_add, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      inv_neg]
    ring
  have hHt : Tendsto (fun r => (H r).transpose) atTop (𝓝 A.transpose) :=
    ((continuous_id.matrix_transpose).tendsto A).comp hH
  have h5 : Tendsto (fun r => ((H r).transpose * J0 r + J0 r * H r) +
      ε r • ((H r).transpose * J0 r * H r)) atTop
      (𝓝 ((A.transpose * J' + J' * A) + (0 : ℝ) • (A.transpose * J' * A))) :=
    ((hHt.mul hJ).add (hJ.mul hH)).add (hε.smul ((hHt.mul hJ).mul hH))
  have e : (A.transpose * J' + J' * A) + (0 : ℝ) • (A.transpose * J' * A) = J' * A - A * J' := by
    rw [zero_smul, add_zero, hA, Matrix.neg_mul]
    abel
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [hne] with r hr
  have h6 : g (-ε r) = 1 + ε r • H r := by
    simp only [hHd, smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel
  rw [h6, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
  have h7 : (1 + ε r • (H r).transpose) * J0 r * (1 + ε r • H r) - J0 r =
      ε r • (((H r).transpose * J0 r + J0 r * H r) + ε r • ((H r).transpose * J0 r * H r)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  rw [h7, smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem core (a : ℝ) (c : Fin m → ℝ) {S : ℝ → Ten n} {S' : Ten n}
    (hS : ∀ i j k l, HasDerivAt (fun t => S t i j k l) (S' i j k l) 0)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) (hτ0 : ∀ r, τ r ≠ 0)
    {J1 J0 K : ℕ → Sys n m} {J' K' : Sys n m}
    (h1 : ∀ r, Cliff (n := n) (J1 r)) (h1S : ∀ r, S (τ r) = Phi a c (J1 r))
    (h0 : ∀ r, Cliff (n := n) (J0 r)) (h0S : ∀ r, Phi a c (J0 r) = S 0)
    (hmin : ∀ r (J : Sys n m), Cliff (n := n) J → Phi a c J = S 0 →
      ‖J1 r - J0 r‖ ≤ ‖J1 r - J‖)
    (hK : ∀ r, J1 r = J0 r + ‖J1 r - J0 r‖ • K r)
    (hε : Tendsto (fun r => ‖J1 r - J0 r‖) atTop (𝓝 0))
    (hJ' : Tendsto J0 atTop (𝓝 J')) (hK' : Tendsto K atTop (𝓝 K')) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ S' = Act A (S 0) := by
  obtain ⟨ε, hεd⟩ : ∃ ε : ℕ → ℝ, ∀ r, ε r = ‖J1 r - J0 r‖ := ⟨_, fun _ => rfl⟩
  simp only [← hεd] at hK hε hmin
  have slope : ∀ i j k l, Tendsto (fun r => (τ r)⁻¹ * (S (τ r) i j k l - S 0 i j k l)) atTop
      (𝓝 (S' i j k l)) := by
    intro i j k l
    have h2 := hasDerivAt_iff_tendsto_slope_zero.1 (hS i j k l)
    have h3 := h2.comp (tendsto_nhdsWithin_iff.2 ⟨hτ, Eventually.of_forall hτ0⟩)
    simpa [Function.comp_def] using h3
  by_cases hf : ∃ᶠ r in atTop, ε r = 0
  · refine ⟨0, by simp, ?_⟩
    funext i j k l
    have h2 : Act (0 : Matrix (Fin n) (Fin n) ℝ) (S 0) i j k l = 0 := by simp [Act]
    rw [h2]
    by_contra hne
    refine hf ?_
    filter_upwards [(slope i j k l).eventually_ne hne] with r hr h3
    apply hr
    have h4 : J1 r = J0 r := by rw [hK r, h3, zero_smul, add_zero]
    rw [h1S, h4, h0S, sub_self, mul_zero]
  have hne : ∀ᶠ r in atTop, ε r ≠ 0 := not_frequently.1 hf
  have hKe : ∀ r s i j, J1 r s i j = J0 r s i j + ε r * K r s i j := fun r s i j => by
    conv_lhs => rw [hK r]
    rfl
  -- linearized relations
  have hCl : Cliff (n := n) J' :=
    cliff_closed.mem_of_tendsto hJ' (Eventually.of_forall fun r => h0 r)
  have mJ : ∀ s, Tendsto (fun r => (Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ)) atTop
      (𝓝 (Matrix.of (J' s))) := fun s => tendsto_pi_nhds.1 hJ' s
  have mK : ∀ s, Tendsto (fun r => (Matrix.of (K r s) : Matrix (Fin n) (Fin n) ℝ)) atTop
      (𝓝 (Matrix.of (K' s))) := fun s => tendsto_pi_nhds.1 hK' s
  have hKm : ∀ r s, (Matrix.of (J1 r s) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.of (J0 r s) + ε r • Matrix.of (K r s) := fun r s => by
    ext i j
    exact hKe r s i j
  have anti : ∀ {J : Sys n m}, Cliff (n := n) J → ∀ s t,
      (Matrix.of (J s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (J t) +
        Matrix.of (J t) * Matrix.of (J s) = if s = t then (2 : ℝ) • 1 else 0 := by
    intro J hJ s t
    split_ifs with h
    · subst h
      have : (Matrix.of (J s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (J s) = 1 := hJ.2.1 s
      rw [this, two_smul]
    · have : (Matrix.of (J s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (J t) =
        -(Matrix.of (J t) * Matrix.of (J s)) := hJ.2.2 s t h
      rw [this]
      abel
  have hKs : ∀ s, (Matrix.of (K' s) : Matrix (Fin n) (Fin n) ℝ).transpose = Matrix.of (K' s) := by
    intro s
    have h2 : Tendsto (fun r => (Matrix.of (K r s) : Matrix (Fin n) (Fin n) ℝ).transpose -
        Matrix.of (K r s)) atTop (𝓝 ((Matrix.of (K' s)).transpose - Matrix.of (K' s))) :=
      (((continuous_id.matrix_transpose).tendsto _).comp (mK s)).sub (mK s)
    have h3 : (Matrix.of (K' s) : Matrix (Fin n) (Fin n) ℝ).transpose - Matrix.of (K' s) = 0 := by
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [hne] with r hr
      have h4 : (Matrix.of (J1 r s) : Matrix (Fin n) (Fin n) ℝ).transpose = Matrix.of (J1 r s) :=
        (h1 r).1 s
      have h5 : (Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ).transpose = Matrix.of (J0 r s) :=
        (h0 r).1 s
      rw [hKm, Matrix.transpose_add, h5, Matrix.transpose_smul] at h4
      have h6 : ε r • ((Matrix.of (K r s) : Matrix (Fin n) (Fin n) ℝ).transpose -
          Matrix.of (K r s)) = 0 := by
        rw [smul_sub, sub_eq_zero]
        exact add_left_cancel h4
      exact ((smul_eq_zero.1 h6).resolve_left hr).symm
    exact sub_eq_zero.1 h3
  have hKr : ∀ s t, (Matrix.of (J' s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (K' t) +
      Matrix.of (K' s) * Matrix.of (J' t) + (Matrix.of (K' t) * Matrix.of (J' s) +
        Matrix.of (J' t) * Matrix.of (K' s)) = 0 := by
    intro s t
    have h2 : Tendsto (fun r => ((Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.of (K r t) + Matrix.of (K r s) * Matrix.of (J0 r t) + (Matrix.of (K r t) *
        Matrix.of (J0 r s) + Matrix.of (J0 r t) * Matrix.of (K r s))) + ε r •
        (Matrix.of (K r s) * Matrix.of (K r t) + Matrix.of (K r t) * Matrix.of (K r s))) atTop
        (𝓝 (((Matrix.of (J' s) : Matrix (Fin n) (Fin n) ℝ) * Matrix.of (K' t) +
      Matrix.of (K' s) * Matrix.of (J' t) + (Matrix.of (K' t) * Matrix.of (J' s) +
        Matrix.of (J' t) * Matrix.of (K' s))) + (0 : ℝ) •
        (Matrix.of (K' s) * Matrix.of (K' t) + Matrix.of (K' t) * Matrix.of (K' s)))) :=
      ((((mJ s).mul (mK t)).add ((mK s).mul (mJ t))).add (((mK t).mul (mJ s)).add
        ((mJ t).mul (mK s)))).add (hε.smul (((mK s).mul (mK t)).add ((mK t).mul (mK s))))
    rw [zero_smul, add_zero] at h2
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hne] with r hr
    have h4 := anti (h1 r) s t
    rw [← anti (h0 r) s t, hKm, hKm] at h4
    have h6 : ε r • (((Matrix.of (J0 r s) : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.of (K r t) + Matrix.of (K r s) * Matrix.of (J0 r t) + (Matrix.of (K r t) *
        Matrix.of (J0 r s) + Matrix.of (J0 r t) * Matrix.of (K r s))) + ε r •
        (Matrix.of (K r s) * Matrix.of (K r t) + Matrix.of (K r t) * Matrix.of (K r s))) = 0 := by
      rw [← sub_eq_zero] at h4
      rw [← h4]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      abel
    exact ((smul_eq_zero.1 h6).resolve_left hr).symm
  obtain ⟨A, hA, hAK⟩ := lin (J := J') (K := K') hCl hKs hKr
  have hR : Phi a c J' = S 0 := by
    funext i j k l
    refine tendsto_nhds_unique (((phi_cont a c i j k l).tendsto J').comp hJ') ?_
    refine tendsto_const_nhds.congr fun r => ?_
    simp only [Function.comp, h0S]
  have hL : Act A (S 0) = dPhi c J' K' := by
    rw [← hR]
    refine (act_phi hA a c J').trans ?_
    congr 1
    funext s
    exact (hAK s).symm
  -- the difference quotient in terms of K
  have quot : ∀ i j k l, Tendsto (fun r => dPhi c (J0 r) (K r) i j k l +
      ε r * Phi 0 c (K r) i j k l) atTop (𝓝 (dPhi c J' K' i j k l)) := by
    intro i j k l
    have h2 := (dphi_lim c hJ' hK' i j k l).add
      (hε.mul (((phi_cont 0 c i j k l).tendsto K').comp hK'))
    simpa [Function.comp_def] using h2
  have diff : ∀ r i j k l, S (τ r) i j k l - S 0 i j k l = ε r * (dPhi c (J0 r) (K r) i j k l +
      ε r * Phi 0 c (K r) i j k l) := by
    intro r i j k l
    rw [h1S, ← h0S r, Phi_expand a c (J0 r) (K r) (J1 r) (ε r) (hKe r)]
    ring
  by_cases hL0 : ∀ i j k l, Act A (S 0) i j k l = 0
  · exfalso
    obtain ⟨g, g0, gO, gd⟩ := exp_curve hA
    let JJ : ℕ → Sys n m := fun r s =>
      ((g (-ε r)).transpose * Matrix.of (J0 r s) * g (-ε r) : Matrix (Fin n) (Fin n) ℝ)
    have hJJ : Tendsto (fun r => (ε r)⁻¹ • (JJ r - J0 r)) atTop (𝓝 K') := by
      refine tendsto_pi_nhds.2 fun s => ?_
      have h2 := rot_lim hA g0 gd (mJ s) hε hne
      have h3 : (Matrix.of (J' s) * A - A * Matrix.of (J' s) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.of (K' s) := (hAK s).symm
      rw [h3] at h2
      exact h2
    have h2 := hK'.sub hJJ
    rw [sub_self] at h2
    have h3 : ∀ᶠ r in atTop, ‖K r - (ε r)⁻¹ • (JJ r - J0 r)‖ < 1 := by
      have := h2.norm
      rw [norm_zero] at this
      exact this.eventually_lt_const one_pos
    obtain ⟨r, hr, hr0⟩ := (h3.and hne).exists
    have hp : 0 < ε r := lt_of_le_of_ne (by rw [hεd]; exact norm_nonneg _) (Ne.symm hr0)
    have h4 := hmin r (JJ r) (cliff_frame (h0 r) (gO _)) (by
      have h5 := Phi_frame a c (J0 r) (g (-ε r)) (gO _)
      rw [h0S, rot_fix g0 gd hL0] at h5
      exact h5.symm)
    have h6 : J1 r - JJ r = ε r • (K r - (ε r)⁻¹ • (JJ r - J0 r)) := by
      conv_lhs => rw [hK r]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr0, one_smul]
      abel
    rw [h6, norm_smul, Real.norm_of_nonneg hp.le] at h4
    nlinarith
  · push Not at hL0
    obtain ⟨i, j, k, l, hI⟩ := hL0
    rw [hL] at hI
    have ratio : Tendsto (fun r => (τ r)⁻¹ * ε r) atTop
        (𝓝 (S' i j k l / dPhi c J' K' i j k l)) := by
      refine ((slope i j k l).div (quot i j k l) hI).congr' ?_
      filter_upwards [(quot i j k l).eventually_ne hI] with r hr
      simp only [Pi.div_apply]
      rw [diff, ← mul_assoc]
      exact mul_div_cancel_right₀ _ hr
    refine ⟨(S' i j k l / dPhi c J' K' i j k l) • A, by rw [Matrix.transpose_smul, hA, smul_neg],
      ?_⟩
    funext i' j' k' l'
    rw [act_smul, hL]
    refine tendsto_nhds_unique (slope i' j' k' l') ((ratio.mul (quot i' j' k' l')).congr fun r => ?_)
    rw [diff]
    ring

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1


namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1

open Manifold
open scoped Manifold ContDiff BigOperators Topology
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H3_R1
open Matrix Filter

variable {n m : ℕ}

theorem tangent_seq (a : ℝ) (c : Fin m → ℝ) {S : ℝ → Ten n} {S' : Ten n}
    (hS : ∀ i j k l, HasDerivAt (fun t => S t i j k l) (S' i j k l) 0)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) (hτ0 : ∀ r, τ r ≠ 0)
    {J1 : ℕ → Sys n m} (h1 : ∀ r, Cliff (n := n) (J1 r)) (h1S : ∀ r, S (τ r) = Phi a c (J1 r)) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ S' = Act A (S 0) := by
  obtain ⟨J', hJ'C, φ, hφ, hlim⟩ := cliff_compact.tendsto_subseq h1
  have hR : Phi a c J' = S 0 := by
    funext i j k l
    refine tendsto_nhds_unique (((phi_cont a c i j k l).tendsto J').comp hlim) ?_
    have h2 := (hS i j k l).continuousAt.tendsto.comp (hτ.comp hφ.tendsto_atTop)
    refine h2.congr fun r => ?_
    simp only [Function.comp, h1S]
  have hcl : IsClosed {J : Sys n m | Phi a c J = S 0} :=
    isClosed_eq (continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
      continuous_pi fun l => phi_cont a c i j k l) continuous_const
  have hC0 := (cliff_compact (n := n) (m := m)).inter_right hcl
  have hex : ∀ r, ∃ J0 : Sys n m, (Cliff (n := n) J0 ∧ Phi a c J0 = S 0) ∧
      ∀ J : Sys n m, Cliff (n := n) J → Phi a c J = S 0 → ‖J1 (φ r) - J0‖ ≤ ‖J1 (φ r) - J‖ := by
    intro r
    obtain ⟨J0, hJ0, hm⟩ := hC0.exists_isMinOn ⟨J', hJ'C, hR⟩
      (f := fun J => ‖J1 (φ r) - J‖) (continuous_const.sub continuous_id).norm.continuousOn
    exact ⟨J0, hJ0, fun J hJ hJS => hm ⟨hJ, hJS⟩⟩
  choose J0 hJ0 hmin using hex
  have hball : ∀ r, ‖J1 (φ r) - J0 r‖⁻¹ • (J1 (φ r) - J0 r) ∈
      Metric.closedBall (0 : Sys n m) 1 := by
    intro r
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  obtain ⟨K', -, ψ, hψ, hK'⟩ := (isCompact_closedBall (0 : Sys n m) 1).tendsto_subseq hball
  have hd : Tendsto (fun r => ‖J1 (φ r) - J'‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hlim
  have hd1 : Tendsto (fun r => ‖J1 (φ r) - J0 r‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun r => hmin r J' hJ'C hR) hd
  have hJ0' : Tendsto J0 atTop (𝓝 J') := by
    have h2 : Tendsto (fun r => J1 (φ r) - J0 r) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hd1
    have h3 := hlim.sub h2
    rw [sub_zero] at h3
    refine h3.congr fun r => ?_
    simp [Function.comp]
  refine core a c hS ((hτ.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) (fun r => hτ0 _)
    (J1 := fun r => J1 (φ (ψ r))) (J0 := fun r => J0 (ψ r))
    (K := fun r => ‖J1 (φ (ψ r)) - J0 (ψ r)‖⁻¹ • (J1 (φ (ψ r)) - J0 (ψ r))) (J' := J') (K' := K')
    (fun r => h1 _) (fun r => h1S _) (fun r => (hJ0 _).1) (fun r => (hJ0 _).2)
    (fun r => hmin _) (fun r => ?_) (hd1.comp hψ.tendsto_atTop) (hJ0'.comp hψ.tendsto_atTop) hK'
  by_cases h : ‖J1 (φ (ψ r)) - J0 (ψ r)‖ = 0
  · have := norm_eq_zero.1 h
    rw [h, zero_smul, add_zero]
    exact sub_eq_zero.1 this
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]
    abel

theorem tangent {P : Polynomial ℝ} (hP0 : P ≠ 0) {m : ℕ} {S : ℝ → Ten n} {S' : Ten n} {ε : ℝ}
    (hε : 0 < ε) (hS : ∀ i j k l, HasDerivAt (fun t => S t i j k l) (S' i j k l) 0)
    (hC : ∀ t ∈ Set.Ioo (-ε) ε, ∃ (a b : ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
      P.IsRoot (a + b) ∧ P.IsRoot (a - 2 * b) ∧ Cliff J ∧ S t = Phi a (fun _ => b) J) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ S' = Act A (S 0) := by
  let I := (P.roots.toFinset) × (P.roots.toFinset)
  let τ : ℕ → ℝ := fun r => ε / (r + 2)
  have hτm : ∀ r, τ r ∈ Set.Ioo (-ε) ε := by
    intro r
    have h2 : (0 : ℝ) < r + 2 := by positivity
    have h3 : 0 < τ r := div_pos hε h2
    refine ⟨by linarith, ?_⟩
    rw [div_lt_iff₀ h2]
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have hτ0 : ∀ r, τ r ≠ 0 := fun r => (div_pos hε (by positivity)).ne'
  have hτ : Tendsto τ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hex : ∀ r, ∃ i : I, ∃ J : Fin m → Matrix (Fin n) (Fin n) ℝ, Cliff J ∧
      S (τ r) = Phi ((2 * (i.1 : ℝ) + i.2) / 3) (fun _ => ((i.1 : ℝ) - i.2) / 3) J := by
    intro r
    obtain ⟨a, b, J, r1, r2, hJ, h⟩ := hC _ (hτm r)
    refine ⟨⟨⟨a + b, by rw [Multiset.mem_toFinset]; exact (Polynomial.mem_roots hP0).2 r1⟩,
      ⟨a - 2 * b, by rw [Multiset.mem_toFinset]; exact (Polynomial.mem_roots hP0).2 r2⟩⟩, J, hJ, ?_⟩
    rw [h]
    have e1 : (2 * (a + b) + (a - 2 * b)) / 3 = a := by ring
    have e2 : ((a + b) - (a - 2 * b)) / 3 = b := by ring
    simp only [e1, e2]
  choose i hi using hex
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber i
  have hfr : ∃ᶠ r in atTop, i r = y :=
    Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hy)
  obtain ⟨φ, hφ, hφy⟩ := extraction_of_frequently_atTop hfr
  have h3 : ∀ r, ∃ J : Fin m → Matrix (Fin n) (Fin n) ℝ, Cliff J ∧
      S (τ (φ r)) = Phi ((2 * (y.1 : ℝ) + y.2) / 3) (fun _ => ((y.1 : ℝ) - y.2) / 3) J := by
    intro r
    have := hi (φ r)
    rw [hφy r] at this
    exact this
  choose J hJ hJS using h3
  exact tangent_seq _ _ hS (hτ.comp hφ.tendsto_atTop) (fun r => hτ0 _) (J1 := J) hJ hJS

theorem main : OMA.R_wp_osserman_conjecture_R2_H3_R1_H3_R1.H1 := by
  intro U G P hU hG hs hp hP hC x hx E hE v
  have hg : Good G U := ⟨hU, hG, hs, hp⟩
  obtain ⟨y, Et, ε, hε, hy0, hE0, hyU, hder⟩ := curve hg hx E hE (WithLp.toLp 2 fun u => E u v)
  have hP0 : P ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_unit (by norm_num) (hp x hx)
    rw [← hP x hx u hu]
    exact (Matrix.charpoly_monic _).ne_zero
  obtain ⟨A, hA, h⟩ := tangent hP0 (S := fun t => T4 (Et t) (low G (y t))) hε hder
    (fun t ht => by
      obtain ⟨hyt, hEt⟩ := hyU t ht
      obtain ⟨E', hE', a, b, J, r1, r2, hJ1, hJ2, hJ3, hJ⟩ := hC (y t) hyt
      have hEF : E' * (E'.transpose * G (y t)) = 1 := mul_eq_one_comm.1 hE'
      have hGs : (G (y t)).transpose = G (y t) := by
        ext i j
        exact hs _ _ _
      obtain ⟨O, hO⟩ : ∃ O, O = E'.transpose * G (y t) * Et t := ⟨_, rfl⟩
      have h1 : E' * O = Et t := by
        rw [hO, ← Matrix.mul_assoc, hEF, Matrix.one_mul]
      have h2 : O.transpose * O = 1 := by
        have : O.transpose = (Et t).transpose * G (y t) * E' := by
          rw [hO, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGs,
            Matrix.mul_assoc]
        rw [this, Matrix.mul_assoc, h1, hEt]
      refine ⟨a, b, fun s => O.transpose * J s * O, r1, r2, cliff_frame ⟨hJ1, hJ2, hJ3⟩ h2, ?_⟩
      have h3 : T4 E' (low G (y t)) = Phi a (fun _ => b) J := by
        funext i j k l
        refine (hJ i j k l).trans ?_
        rw [Finset.mul_sum]
        rfl
      beta_reduce
      rw [← h1, T4_comp, h3, Phi_frame a _ J O h2])
  refine ⟨A, hA, fun i j k l => ?_⟩
  have h1 := congrFun (congrFun (congrFun (congrFun h i) j) k) l
  beta_reduce at h1
  rw [hE0, hy0, T4_sum] at h1
  simp only [T4_smul] at h1
  exact h1

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1

theorem omaChildProof0 : OMA.R_wp_osserman_conjecture_R2_H3_R1_H3_R1.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H1.main

end

section

-- Credit: @bigdegenenergy
-- The Cayley algebra leaf: nine anticommuting symmetric involutions on sixteen dimensions have a common
-- eigenvector that gives a basis with signed permutation matrices. In that basis the cyclic identity is an
-- explicit integer linear system, and a kernel-checked certificate list solves it.

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H2
def sgT : ℕ := 7870935050116447604572409696953724131388074
def avT : ℕ := 68108636944
def siT : ℕ := 9906064687579605264

/-- Signs of the nine involutions in the standard basis; index nine means no generator. -/
def sg (s j : ℕ) : ℤ := bif Nat.ble 9 s then 0 else bif Nat.testBit sgT (16 * s + j) then -1 else 1
def av (s : ℕ) : ℕ := (avT >>> (4 * s)) % 16
def si (a : ℕ) : ℕ := (siT >>> (4 * a)) % 16

/-- Evaluate a number before use (the kernel is lazy). -/
def fN {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | Nat.succ k => f (Nat.succ k)
def fI {α : Type} (c : ℤ) (f : ℤ → α) : α :=
  match c with
  | Int.ofNat n => fN n fun n => f (Int.ofNat n)
  | Int.negSucc n => fN n fun n => f (Int.negSucc n)
lemma fN_eq {α : Type} (n : ℕ) (f : ℕ → α) : fN n f = f n := by cases n <;> rfl
lemma fI_eq {α : Type} (c : ℤ) (f : ℤ → α) : fI c f = f c := by cases c <;> simp [fI, fN_eq]

def isz : ℤ → Bool
  | Int.ofNat n => Nat.beq n 0
  | Int.negSucc _ => false
lemma isz_eq {c : ℤ} (h : isz c = true) : c = 0 := by
  cases c with
  | ofNat n => simp only [isz, Nat.beq_eq] at h; simp [h]
  | negSucc n => simp [isz] at h

/-- A pairing function made from operations that the kernel does fast. -/
def pr (a b : ℕ) : ℕ := bif Nat.blt a b then b * b + a else a * a + a + b
lemma pr_eq (a b : ℕ) : pr a b = Nat.pair a b := by
  unfold pr Nat.pair
  by_cases h : a < b
  · have h' : Nat.blt a b = true := by simpa using h
    rw [h', if_pos h]; rfl
  · have h' : Nat.blt a b = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h (by simpa using h')
    rw [h', if_neg h]; rfl

abbrev Frm := List (ℕ × ℤ)

def ins (k : ℕ) (c : ℤ) : Frm → Frm
  | [] => [(k, c)]
  | (k', d) :: L =>
    bif Nat.beq k k' then fI (d + c) fun e => bif isz e then L else (k', e) :: L
    else (k', d) :: ins k c L

def addA (c : ℤ) (q i j : ℕ) (L : Frm) : Frm :=
  bif Nat.beq i j then L else
  bif Nat.blt i j then fN (pr (pr q i) j) fun k => ins k c L
  else fN (pr (pr q j) i) fun k => fI (-c) fun c' => ins k c' L

def addT (c : ℤ) (q s i l : ℕ) (L : Frm) : Frm :=
  fN (av s) fun a => fN (i ^^^ a) fun i' => fN (l ^^^ a) fun l' => fI (c * sg s i) fun c1 =>
    fI (-(c * sg s l)) fun c2 => addA c1 q i' l (addA c2 q i l' L)

def addP (c : ℤ) (q x y z w : ℕ) (L : Frm) : Frm :=
  fN (si (z ^^^ w)) fun s => bif Nat.beq s 9 then L else fI (c * sg s w) fun c1 => addT c1 q s x y L

def addD (c : ℤ) (q i j k l : ℕ) (L : Frm) : Frm :=
  addP c q i l j k (addP c q j k i l (addP (-c) q j l i k (addP (-c) q i k j l L)))

def addC (c : ℤ) (q i j k l : ℕ) (L : Frm) : Frm :=
  addD c q i j k l (addD c i j q k l (addD c j q i k l L))

def addG (c : ℤ) (q n : ℕ) (L : Frm) : Frm :=
  bif Nat.blt n 2304 then
    fN (n / 256) fun s => fN (n / 16 % 16) fun i => fN (n % 16) fun l => fN (i ^^^ q) fun i' =>
    fN (l ^^^ q) fun l' => fN (i ^^^ l) fun m => fN (si m) fun t => fN (m ^^^ q) fun m' =>
    addT c q s i' l' (fI (-(c * (sg t l' * sg t q))) fun c2 => bif isz c2 then L else addT c2 q s m' q L)
  else
    fN ((n - 2304) / 9) fun s => fN ((n - 2304) % 9) fun t => fN (av t ^^^ q) fun a => fN (av s ^^^ q) fun b =>
    fI (c * sg t q) fun c1 => fI (c * sg s q) fun c2 =>
    addT c1 q s a q (addT c2 q t b q L)

def stp (L : Frm) (p : ℕ) : Frm :=
  fN (p / 65536 % 16) fun q => fN (p / 4096 % 16) fun i => fN (p / 256 % 16) fun j =>
    fN (p / 16 % 16) fun k => fN (p % 16) fun l => fI (((p / 1048576 : ℕ) : ℤ) - 1048576) fun c =>
      addC c q i j k l L

def stg (L : Frm) (p : ℕ) : Frm :=
  fN (p % 1048576) fun m => fI (((p / 1048576 : ℕ) : ℤ) - 1048576) fun c => addG c 0 m L

def zer : Frm → Bool
  | [] => true
  | (_, c) :: L => isz c && zer L

def allR (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: L => Nat.blt (p % 1048576) n && allR n L

def chk (n : ℕ) (e : ℕ × List ℕ × List ℕ) : Bool :=
  allR n e.2.1 && zer (e.2.2.foldl stp (e.2.1.foldl stg (addG (-((e.1 + 1 : ℕ) : ℤ)) 0 n [])))

def run : ℕ → List (ℕ × List ℕ × List ℕ) → Bool
  | _, [] => true
  | n, e :: L => fN n fun n => chk n e && run (n + 1) L

section real
variable (x : ℕ → ℕ → ℕ → ℝ)

def dk (k : ℕ) : ℝ := x (Nat.unpair (Nat.unpair k).1).1 (Nat.unpair (Nat.unpair k).1).2 (Nat.unpair k).2
lemma dk_eq (q i j : ℕ) : dk x (pr (pr q i) j) = x q i j := by
  simp only [dk, pr_eq, Nat.unpair_pair]

def ev : Frm → ℝ
  | [] => 0
  | (k, c) :: L => (c : ℝ) * dk x k + ev L

lemma ev_ins (k : ℕ) (c : ℤ) : ∀ L, ev x (ins k c L) = c * dk x k + ev x L
  | [] => by simp [ins, ev]
  | (k', d) :: L => by
    by_cases h : Nat.beq k k' = true
    · have h' := Nat.eq_of_beq_eq_true h
      subst h'
      simp only [ins, h, cond_true, fI_eq]
      by_cases h2 : isz (d + c) = true
      · have h3 := isz_eq h2
        have h4 : (d : ℝ) + c = 0 := by exact_mod_cast h3
        simp only [h2, cond_true, ev]
        linear_combination (-dk x k) * h4
      · simp only [h2, cond_false, ev]; push_cast; ring
    · simp only [ins, h, cond_false, ev, ev_ins k c L]; ring

variable (hx : ∀ q i j, x q i j = -x q j i)
include hx

lemma ev_addA (c : ℤ) (q i j : ℕ) (L) : ev x (addA c q i j L) = c * x q i j + ev x L := by
  unfold addA
  simp only [fN_eq, fI_eq]
  by_cases h : Nat.beq i j = true
  · have h' := Nat.eq_of_beq_eq_true h
    have h2 := hx q i j
    subst h'
    have : x q i i = 0 := by linarith
    simp [h, this]
  · by_cases h2 : Nat.blt i j = true
    · simp only [h, h2, cond_true, cond_false, ev_ins, dk_eq]
    · simp only [h, h2, cond_false, ev_ins, dk_eq]
      rw [hx q i j]; push_cast; ring

omit hx in
def T' (q s i l : ℕ) : ℝ := sg s i * x q (i ^^^ av s) l - sg s l * x q i (l ^^^ av s)

lemma ev_addT (c : ℤ) (q s i l : ℕ) (L) : ev x (addT c q s i l L) = c * T' x q s i l + ev x L := by
  unfold addT T'
  simp only [fN_eq, fI_eq]
  rw [ev_addA x hx, ev_addA x hx]; push_cast; ring

omit hx in
def P' (q i j k l : ℕ) : ℝ := sg (si (k ^^^ l)) l * T' x q (si (k ^^^ l)) i j

lemma ev_addP (c : ℤ) (q i j k l : ℕ) (L) : ev x (addP c q i j k l L) = c * P' x q i j k l + ev x L := by
  unfold addP P'
  simp only [fN_eq, fI_eq]
  by_cases h : Nat.beq (si (k ^^^ l)) 9 = true
  · have h' := Nat.eq_of_beq_eq_true h
    have h2 : sg 9 l = 0 := rfl
    rw [h, h', h2]; simp
  · simp only [h, cond_false, ev_addT x hx]; push_cast; ring

omit hx in
def D' (q i j k l : ℕ) : ℝ := P' x q i l j k + P' x q j k i l - P' x q j l i k - P' x q i k j l

lemma ev_addD (c : ℤ) (q i j k l : ℕ) (L) : ev x (addD c q i j k l L) = c * D' x q i j k l + ev x L := by
  unfold addD D'
  simp only [ev_addP x hx]; push_cast; ring

omit hx in
def w' (q s t : ℕ) : ℝ := T' x q s (av t ^^^ q) q * sg t q

omit hx in
def G' (q n : ℕ) : ℝ := if n < 2304 then
    T' x q (n / 256) (n / 16 % 16 ^^^ q) (n % 16 ^^^ q) -
      sg (si (n / 16 % 16 ^^^ n % 16)) (n % 16 ^^^ q) *
      (sg (si (n / 16 % 16 ^^^ n % 16)) q * T' x q (n / 256) (n / 16 % 16 ^^^ n % 16 ^^^ q) q)
  else w' x q ((n - 2304) / 9) ((n - 2304) % 9) + w' x q ((n - 2304) % 9) ((n - 2304) / 9)

lemma ev_addG (c : ℤ) (q n : ℕ) (L) : ev x (addG c q n L) = c * G' x q n + ev x L := by
  unfold addG G' w'
  simp only [fN_eq, fI_eq]
  by_cases h : n < 2304
  · have h' : Nat.blt n 2304 = true := by simpa using h
    simp only [h, h', cond_true, if_true]
    rw [ev_addT x hx]
    generalize n / 16 % 16 ^^^ n % 16 = m
    generalize hz : -(c * (sg (si m) (n % 16 ^^^ q) * sg (si m) q)) = z
    have hz' : -((c : ℝ) * (sg (si m) (n % 16 ^^^ q) * sg (si m) q)) = z := by exact_mod_cast hz
    by_cases h4 : isz z = true
    · have h5 : (z : ℝ) = 0 := by exact_mod_cast isz_eq h4
      rw [h4, cond_true]
      linear_combination (-T' x q (n / 256) (m ^^^ q) q) * (hz'.trans h5)
    · simp only [h4, cond_false]
      rw [ev_addT x hx]
      linear_combination (-T' x q (n / 256) (m ^^^ q) q) * hz'
  · have h' : Nat.blt n 2304 = false := by
      rw [Bool.eq_false_iff]; intro h'; exact h (by simpa using h')
    simp only [h, h', cond_false, if_false, ev_addT x hx]; push_cast; ring

omit hx in
lemma ev_zer : ∀ L, zer L = true → ev x L = 0
  | [], _ => rfl
  | (k, c) :: L, h => by
    simp only [zer, Bool.and_eq_true] at h
    simp [ev, isz_eq h.1, ev_zer L h.2]

variable (hc : ∀ q < 16, ∀ i < 16, ∀ j < 16, ∀ k < 16, ∀ l < 16,
  D' x q i j k l + D' x i j q k l + D' x j q i k l = 0)
include hc

lemma ev_stp (L) (p : ℕ) : ev x (stp L p) = ev x L := by
  unfold stp addC
  simp only [fN_eq, fI_eq, ev_addD x hx]
  have h := hc (p / 65536 % 16) (Nat.mod_lt _ (by norm_num)) (p / 4096 % 16)
    (Nat.mod_lt _ (by norm_num)) (p / 256 % 16) (Nat.mod_lt _ (by norm_num))
    (p / 16 % 16) (Nat.mod_lt _ (by norm_num)) (p % 16) (Nat.mod_lt _ (by norm_num))
  rw [← add_assoc, ← add_assoc, ← mul_add, ← mul_add, h, mul_zero, zero_add]

lemma ev_fold : ∀ (C : List ℕ) (L), ev x (C.foldl stp L) = ev x L
  | [], _ => rfl
  | p :: C, L => by rw [List.foldl_cons, ev_fold C, ev_stp x hx hc]

omit hc in
lemma ev_foldg {n : ℕ} (hG : ∀ m < n, G' x 0 m = 0) : ∀ (C : List ℕ) (L), allR n C = true →
    ev x (C.foldl stg L) = ev x L
  | [], _, _ => rfl
  | p :: C, L, h => by
    simp only [allR, Bool.and_eq_true] at h
    have h1 : p % 1048576 < n := by simpa using h.1
    rw [List.foldl_cons, ev_foldg hG C _ h.2]
    unfold stg
    simp only [fN_eq, fI_eq]
    rw [ev_addG x hx, hG _ h1, mul_zero, zero_add]

lemma of_run : ∀ (E : List (ℕ × List ℕ × List ℕ)) (n : ℕ), run n E = true → (∀ m < n, G' x 0 m = 0) →
    ∀ m < n + E.length, G' x 0 m = 0
  | [], _, _, hG => hG
  | e :: E, n, h, hG => by
    simp only [run, fN_eq, Bool.and_eq_true] at h
    have h0 : G' x 0 n = 0 := by
      have h1 := h.1
      simp only [chk, Bool.and_eq_true] at h1
      have h2 := ev_zer x _ h1.2
      rw [ev_fold x hx hc, ev_foldg x hx hG _ _ h1.1, ev_addG x hx] at h2
      simp only [ev, add_zero] at h2
      have h3 : ((-((e.1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := by
        have : (-((e.1 + 1 : ℕ) : ℤ) : ℤ) ≠ 0 := by omega
        exact_mod_cast this
      exact (mul_eq_zero.1 h2).resolve_left h3
    have h4 := of_run E (n + 1) h.2 (fun m hm => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h5 | h5
      · exact hG m h5
      · rw [h5]; exact h0)
    intro m hm
    refine h4 m ?_
    rw [List.length_cons] at hm; omega

end real
def cc0 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099509535489]),
  (0, [], []),
  (2, [], [1099509536001]),
  (0, [], []),
  (2, [], [1099509536513]),
  (0, [], []),
  (2, [], [1099509537025]),
  (0, [], []),
  (2, [], [1099509537537]),
  (0, [], []),
  (2, [], [1099509538049]),
  (0, [], []),
  (2, [], [1099509538561]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676370], []),
  (0, [], []),
  (2, [], [1099509535491]),
  (0, [], []),
  (2, [], [1099513747205]),
  (0, [], []),
  (2, [], [1099513747207]),
  (0, [], []),
  (2, [], [1099513764617]),
  (0, [], []),
  (2, [], [1099513764619]),
  (0, [], []),
  (2, [], [1099513782029]),
  (0, [], []),
  (2, [], [1099513782031]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676387], []),
  (0, [], []),
  (2, [], [1099509544707]),
  (0, [], []),
  (2, [], [1099513738499]),
  (0, [], []),
  (2, [], [1099509545731]),
  (0, [], []),
  (2, [], [1099513739523]),
  (0, [], []),
  (2, [], [1099509546755]),
  (0, [], []),
  (2, [], [1099513740547]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676372], []),
  (0, [], []),
  (0, [1099512676404], []),
  (0, [], []),
  (2, [], [1099509536005]),
  (0, [], []),
  (2, [], [1099509544711]),
  (0, [], []),
  (2, [], [1099513765129]),
  (0, [], []),
  (2, [], [1099509579531]),
  (0, [], []),
  (2, [], [1099513765133]),
  (0, [], []),
  (2, [], [1099509579535]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676389], []),
  (0, [], []),
  (0, [1099512676421], []),
  (0, [], []),
  (2, [], [1099513738501]),
  (0, [], []),
  (2, [], [1099509554437]),
  (0, [], []),
  (2, [], [1099513749253]),
  (0, [], []),
  (2, [], [1099513747717]),
  (0, [], []),
  (2, [], [1099509553925])]
def cc1 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [], []),
  (0, [1099512676374], []),
  (0, [], []),
  (0, [1099512676406], []),
  (0, [], []),
  (0, [1099512676438], []),
  (0, [], []),
  (2, [], [1099509536519]),
  (0, [], []),
  (2, [], [1099509571337]),
  (0, [], []),
  (2, [], [1099509579019]),
  (0, [], []),
  (2, [], [1099509579021]),
  (0, [], []),
  (2, [], [1099509571343]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676391], []),
  (0, [], []),
  (0, [1099512676423], []),
  (0, [], []),
  (0, [1099512676455], []),
  (0, [], []),
  (2, [], [1099513757447]),
  (0, [], []),
  (2, [], [1099513756935]),
  (0, [], []),
  (2, [], [1099509562119]),
  (0, [], []),
  (2, [], [1099509561607]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676376], []),
  (0, [], []),
  (0, [1099512676408], []),
  (0, [], []),
  (0, [1099512676440], []),
  (0, [], []),
  (0, [1099512676472], []),
  (0, [], []),
  (2, [], [1099509537033]),
  (0, [], []),
  (2, [], [1099509545739]),
  (0, [], []),
  (2, [], [1099509554445]),
  (0, [], []),
  (2, [], [1099513757455]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676393], []),
  (0, [], []),
  (0, [1099512676425], []),
  (0, [], []),
  (0, [1099512676457], []),
  (0, [], []),
  (0, [1099512676489], []),
  (0, [], []),
  (2, [], [1099513739529]),
  (0, [], []),
  (2, [], [1099513747721]),
  (0, [], []),
  (2, [], [1099509561609]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676378], []),
  (0, [], []),
  (0, [1099512676410], []),
  (0, [], []),
  (0, [1099512676442], []),
  (0, [], []),
  (0, [1099512676474], []),
  (0, [], []),
  (0, [1099512676506], []),
  (0, [], []),
  (2, [], [1099509537547]),
  (0, [], []),
  (2, [], [1099513756941]),
  (0, [], []),
  (2, [], [1099513749263]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676395], []),
  (0, [], []),
  (0, [1099512676427], []),
  (0, [], []),
  (0, [1099512676459], []),
  (0, [], []),
  (0, [1099512676491], []),
  (0, [], []),
  (0, [1099512676523], []),
  (0, [], []),
  (2, [], [1099509562123]),
  (0, [], []),
  (2, [], [1099509553931]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676380], []),
  (0, [], [])]
def cc2 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676412], []),
  (0, [], []),
  (0, [1099512676444], []),
  (0, [], []),
  (0, [1099512676476], []),
  (0, [], []),
  (0, [1099512676508], []),
  (0, [], []),
  (0, [1099512676540], []),
  (0, [], []),
  (2, [], [1099509538061]),
  (0, [], []),
  (2, [], [1099509546767]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676397], []),
  (0, [], []),
  (0, [1099512676429], []),
  (0, [], []),
  (0, [1099512676461], []),
  (0, [], []),
  (0, [1099512676493], []),
  (0, [], []),
  (0, [1099512676525], []),
  (0, [], []),
  (0, [1099512676557], []),
  (0, [], []),
  (2, [], [1099513740557]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676382], []),
  (0, [], []),
  (0, [1099512676414], []),
  (0, [], []),
  (0, [1099512676446], []),
  (0, [], []),
  (0, [1099512676478], []),
  (0, [], []),
  (0, [1099512676510], []),
  (0, [], []),
  (0, [1099512676542], []),
  (0, [], []),
  (0, [1099512676574], []),
  (0, [], []),
  (2, [], [1099509538575]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676399], []),
  (0, [], []),
  (0, [1099512676431], []),
  (0, [], []),
  (0, [1099512676463], []),
  (0, [], []),
  (0, [1099512676495], []),
  (0, [], []),
  (0, [1099512676527], []),
  (0, [], []),
  (0, [1099512676559], []),
  (0, [], []),
  (0, [1099512676591], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099512681217]),
  (0, [], []),
  (2, [], [1099512681729]),
  (0, [], []),
  (2, [], [1099512682241]),
  (0, [], []),
  (2, [], [1099512682753]),
  (0, [], []),
  (2, [], [1099512683265]),
  (0, [], []),
  (2, [], [1099512683777]),
  (0, [], []),
  (2, [], [1099512684289]),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [1099510579458], []),
  (0, [], []),
  (0, [1099510579460], []),
  (0, [], []),
  (0, [1099510579462], []),
  (0, [], []),
  (0, [1099510579464], []),
  (0, [], []),
  (0, [1099510579466], []),
  (0, [], []),
  (0, [1099510579468], []),
  (0, [], []),
  (0, [1099510579470], []),
  (0, [1099512676610], []),
  (0, [], []),
  (0, [1099510579235], []),
  (0, [], []),
  (11, [], [1099514782500, 1099510592837, 1099512751429, 1099510732551]),
  (9, [], [1099510583813, 1099512681475, 1099512685319, 1099510592513, 1099514791175, 1099508500229, 1099510658579, 1099508565781, 1099514987831]),
  (11, [], [1099514782502, 1099510593383, 1099512751975, 1099512829701])]
def cc3 : List (ℕ × List ℕ × List ℕ) := [
  (9, [], [1099508486663, 1099510589185, 1099508495873, 1099509552647, 1099510605573, 1099508557143, 1099514996503, 1099512960838]),
  (11, [], [1099514782504, 1099510593929, 1099512752521, 1099510749963]),
  (9, [], [1099514779651, 1099512685323, 1099508492545, 1099509541635, 1099510593537, 1099508583227, 1099508627731, 1099512916778]),
  (11, [], [1099514782506, 1099510594475, 1099512753067, 1099512847113]),
  (9, [], [1099510583819, 1099512683011, 1099508491017, 1099514784003, 1099510590209, 1099510622985, 1099514849555, 1099510680347, 1099514919835]),
  (11, [], [1099514782508, 1099510595021, 1099512753613, 1099510767375]),
  (9, [], [1099513732099, 1099508493569, 1099508494083, 1099509545985, 1099508559635, 1099510660627, 1099508628755])]
def cc4 : List (ℕ × List ℕ × List ℕ) := [
  (11, [], [1099512692515, 1099508543278, 1099510660643, 1099510832653]),
  (9, [], [1099514781187, 1099509539597, 1099513736451, 1099508543245, 1099514895933, 1099510828332, 1099508739901]),
  (0, [], []),
  (0, [1099510579458], []),
  (0, [], []),
  (0, [1099512676387], []),
  (0, [1099510579493], []),
  (0, [1099510579492], []),
  (0, [1099510579495], []),
  (0, [1099510579494], []),
  (0, [1099510579497], []),
  (0, [1099510579496], []),
  (0, [1099510579499], []),
  (0, [1099510579498], []),
  (0, [1099510579501], []),
  (0, [1099510579500], []),
  (0, [1099510579503], []),
  (0, [1099510579502], []),
  (0, [1099512676612], []),
  (0, [], []),
  (0, [1099512676644], []),
  (0, [1099510579493], []),
  (0, [1099510579269], []),
  (0, [], []),
  (11, [], [1099512698693, 1099508508486, 1099510666821, 1099512894979]),
  (9, [], [1099513730565, 1099514786821, 1099512694019, 1099510601217, 1099514799875, 1099512751381, 1099514852373, 1099508836149]),
  (11, [], [1099512699205, 1099508517192, 1099510667333, 1099513040141]),
  (9, [], [1099513731077, 1099512694029, 1099508501765, 1099510601729, 1099514808589, 1099508567317, 1099510668309, 1099515136349]),
  (11, [], [1099514791242, 1099510602667, 1099512761259, 1099510890255])]
def cc5 : List (ℕ × List ℕ × List ℕ) := [
  (9, [], [1099510584331, 1099512683013, 1099508501249, 1099509553665, 1099514818315, 1099512765973, 1099514883867, 1099508767509]),
  (11, [], [1099512700229, 1099508534604, 1099510668357, 1099510946825]),
  (9, [], [1099509535757, 1099508499721, 1099510598913, 1099508521997, 1099510631689, 1099510680861, 1099508587549, 1099515059613]),
  (11, [], [1099512700741, 1099508543310, 1099510668869, 1099510955531]),
  (9, [], [1099508487183, 1099510599425, 1099508506113, 1099513773583, 1099512737547, 1099508566975, 1099515162399, 1099511283630]),
  (0, [], []),
  (0, [1099510579460], []),
  (0, [1099512676645], []),
  (0, [1099510579492], []),
  (0, [], []),
  (0, [1099512676421], []),
  (0, [1099510579527], []),
  (0, [1099510579526], []),
  (0, [1099510579529], []),
  (0, [1099510579528], []),
  (0, [1099510579531], []),
  (0, [1099510579530], []),
  (0, [1099510579533], []),
  (0, [1099510579532], []),
  (0, [1099510579535], []),
  (0, [1099510579534], []),
  (0, [1099512676614], []),
  (0, [], []),
  (0, [1099512676646], []),
  (0, [1099510579495], []),
  (0, [1099512676678], []),
  (0, [1099510579527], []),
  (0, [1099510579303], []),
  (0, [], []),
  (11, [], [1099512707431, 1099508517224, 1099510675559, 1099513171727]),
  (9, [], [1099508487689, 1099509557007, 1099512704775, 1099508517135, 1099512712969, 1099514867615, 1099508975999, 1099511099246])]
def cc6 : List (ℕ × List ℕ × List ℕ) := [
  (11, [], [1099514799978, 1099510610859, 1099512769451, 1099511020813]),
  (9, [], [1099508487691, 1099510605581, 1099508509441, 1099512704263, 1099510610433, 1099512720651, 1099514867133, 1099508906775, 1099511090540]),
  (11, [], [1099512708455, 1099508534636, 1099510676583, 1099511086091]),
  (9, [], [1099509536269, 1099514799883, 1099510607105, 1099514821645, 1099512728843, 1099512786205, 1099514887197, 1099508907453]),
  (11, [], [1099512708967, 1099508543342, 1099510677095, 1099511078409]),
  (9, [], [1099508487695, 1099512702729, 1099510606087, 1099508510465, 1099510611457, 1099512716815, 1099508574623, 1099508907799, 1099513170280]),
  (0, [], []),
  (0, [1099510579462], []),
  (0, [1099512676647], []),
  (0, [1099510579494], []),
  (0, [1099512676679], []),
  (0, [1099510579526], []),
  (0, [], []),
  (0, [1099512676455], []),
  (0, [1099510579561], []),
  (0, [1099510579560], []),
  (0, [1099510579563], []),
  (0, [1099510579562], []),
  (0, [1099510579565], []),
  (0, [1099510579564], []),
  (0, [1099510579567], []),
  (0, [1099510579566], []),
  (0, [1099512676616], []),
  (0, [], []),
  (0, [1099512676648], []),
  (0, [1099510579497], []),
  (0, [1099512676680], []),
  (0, [1099510579529], [])]
def cc7 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676712], []),
  (0, [1099510579561], []),
  (0, [1099510579337], []),
  (0, [], []),
  (11, [], [1099512716169, 1099508525962, 1099510684297, 1099512912387]),
  (9, [], [1099513731593, 1099514787849, 1099512711427, 1099510618625, 1099514817283, 1099512752409, 1099514853401, 1099509115705]),
  (11, [], [1099512716681, 1099508534668, 1099510684809, 1099513043973]),
  (9, [], [1099509536781, 1099514797069, 1099514808581, 1099510615297, 1099512728837, 1099512761629, 1099514862621, 1099509046621]),
  (11, [], [1099514808718, 1099510620143, 1099512778735, 1099511074567]),
  (9, [], [1099510585359, 1099512684041, 1099508512777, 1099508517127, 1099510615809, 1099510640391, 1099510673183, 1099508578329, 1099515338623]),
  (0, [], []),
  (0, [1099510579464], []),
  (0, [1099512676649], []),
  (0, [1099510579496], []),
  (0, [1099512676681], []),
  (0, [1099510579528], []),
  (0, [1099512676713], []),
  (0, [1099510579560], []),
  (0, [], []),
  (0, [1099512676489], []),
  (0, [1099510579595], []),
  (0, [1099510579594], []),
  (0, [1099510579597], []),
  (0, [1099510579596], []),
  (0, [1099510579599], []),
  (0, [1099510579598], []),
  (0, [1099512676618], []),
  (0, [], []),
  (0, [1099512676650], []),
  (0, [1099510579499], []),
  (0, [1099512676682], []),
  (0, [1099510579531], [])]
def cc8 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676714], []),
  (0, [1099510579563], []),
  (0, [1099512676746], []),
  (0, [1099510579595], []),
  (0, [1099510579371], []),
  (0, [], []),
  (11, [], [1099512724907, 1099508534700, 1099510693035, 1099513183239]),
  (9, [], [1099508488717, 1099509562381, 1099510623489, 1099508530177, 1099510631687, 1099514870397, 1099513101676, 1099515546909]),
  (11, [], [1099512725419, 1099508543406, 1099510693547, 1099513052677]),
  (9, [], [1099508488719, 1099509554703, 1099508525829, 1099509591813, 1099514862175, 1099512962894, 1099515477855]),
  (0, [], []),
  (0, [1099510579466], []),
  (0, [1099512676651], []),
  (0, [1099510579498], []),
  (0, [1099512676683], []),
  (0, [1099510579530], []),
  (0, [1099512676715], []),
  (0, [1099510579562], []),
  (0, [1099512676747], []),
  (0, [1099510579594], []),
  (0, [], []),
  (0, [1099512676523], []),
  (0, [1099510579629], []),
  (0, [1099510579628], []),
  (0, [1099510579631], []),
  (0, [1099510579630], []),
  (0, [1099512676620], []),
  (0, [], []),
  (0, [1099512676652], []),
  (0, [1099510579501], []),
  (0, [1099512676684], []),
  (0, [1099510579533], []),
  (0, [1099512676716], []),
  (0, [1099510579565], []),
  (0, [1099512676748], []),
  (0, [1099510579597], []),
  (0, [1099512676780], []),
  (0, [1099510579629], []),
  (0, [1099510579405], []),
  (0, [], []),
  (11, [], [1099512733645, 1099508543438, 1099510701773, 1099512929795]),
  (9, [], [1099514781197, 1099512691725, 1099512692239, 1099510632193, 1099508538881, 1099512737539, 1099508563517, 1099510726446, 1099515686687])]
def cc9 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [1099510579468], []),
  (0, [1099512676653], []),
  (0, [1099510579500], []),
  (0, [1099512676685], []),
  (0, [1099510579532], []),
  (0, [1099512676717], []),
  (0, [1099510579564], []),
  (0, [1099512676749], []),
  (0, [1099510579596], []),
  (0, [1099512676781], []),
  (0, [1099510579628], []),
  (0, [], []),
  (0, [1099512676557], []),
  (0, [1099510579663], []),
  (0, [1099510579662], []),
  (0, [1099512676622], []),
  (0, [], []),
  (0, [1099512676654], []),
  (0, [1099510579503], []),
  (0, [1099512676686], []),
  (0, [1099510579535], []),
  (0, [1099512676718], []),
  (0, [1099510579567], []),
  (0, [1099512676750], []),
  (0, [1099510579599], []),
  (0, [1099512676782], []),
  (0, [1099510579631], []),
  (0, [1099512676814], []),
  (0, [1099510579663], []),
  (0, [1099510579439], []),
  (0, [], []),
  (0, [], []),
  (0, [1099510579470], []),
  (0, [1099512676655], []),
  (0, [1099510579502], []),
  (0, [1099512676687], []),
  (0, [1099510579534], []),
  (0, [1099512676719], []),
  (0, [1099510579566], []),
  (0, [1099512676751], []),
  (0, [1099510579598], []),
  (0, [1099512676783], []),
  (0, [1099510579630], []),
  (0, [1099512676815], []),
  (0, [1099510579662], []),
  (0, [], []),
  (0, [1099512676591], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099512681219]),
  (0, [], []),
  (2, [], [1099512690435]),
  (0, [], []),
  (2, [], [1099510592771]),
  (0, [], []),
  (2, [], [1099512691459]),
  (0, [], []),
  (2, [], [1099510593795]),
  (0, [], []),
  (2, [], [1099512692483]),
  (0, [], []),
  (2, [], [1099510594819]),
  (0, [], []),
  (0, [], []),
  (0, [1099510579218], []),
  (0, [], []),
  (0, [1099512676866], []),
  (0, [1099512676645], []),
  (11, [], [1099508486694, 1099512681814, 1099510723926, 1099510732551]),
  (0, [1099512676647], []),
  (11, [], [1099510585106, 1099508500260, 1099510658066, 1099510662405]),
  (0, [1099512676649], []),
  (11, [], [1099508486698, 1099512682906, 1099510725018, 1099510749963]),
  (0, [1099512676651], []),
  (11, [], [1099510586130, 1099508517672, 1099510659090, 1099510679817]),
  (0, [1099512676653], []),
  (11, [], [1099508486702, 1099512683998, 1099510726110, 1099510767375])]
def cc10 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676655], []),
  (11, [], [1099510587154, 1099508535084, 1099510660114, 1099510697229]),
  (0, [1099512676866], []),
  (0, [], []),
  (0, [1099512676370], []),
  (0, [], []),
  (0, [1099512676887], []),
  (0, [1099510579495], []),
  (0, [1099510579733], []),
  (0, [1099512676645], []),
  (0, [1099512676891], []),
  (0, [1099510579499], []),
  (0, [1099510579737], []),
  (0, [1099512676649], []),
  (0, [1099512676895], []),
  (0, [1099510579503], []),
  (0, [1099510579741], []),
  (0, [1099512676653], []),
  (0, [], []),
  (0, [1099512676866], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512676870], []),
  (0, [], []),
  (0, [1099510579716], []),
  (0, [], []),
  (0, [1099512676874], []),
  (0, [], []),
  (0, [1099510579720], []),
  (0, [], []),
  (0, [1099512676878], []),
  (0, [], []),
  (0, [1099510579724], []),
  (0, [1099512676868], []),
  (0, [1099512676645], []),
  (0, [1099512676887], []),
  (0, [], []),
  (0, [1099510579271], []),
  (0, [1099510579527], []),
  (11, [], [1099508504134, 1099512698695, 1099510671105, 1099512899399]),
  (0, [], []),
  (11, [], [1099514791752, 1099510610827, 1099512892299, 1099510890255]),
  (9, [], [1099508495369, 1099514791693, 1099513764365, 1099513769225, 1099514989981, 1099515066781, 1099513323165]),
  (11, [], [1099514791754, 1099512707482, 1099510794650, 1099512978701]),
  (9, [], [1099514787847, 1099510597391, 1099508501251, 1099513745159, 1099510609923, 1099508715391, 1099508775735, 1099511091020]),
  (11, [], [1099514791756, 1099510611919, 1099512893391, 1099512987403])]
def cc11 : List (ℕ × List ℕ × List ℕ) := [
  (9, [], [1099508495373, 1099509548809, 1099512695047, 1099512716813, 1099508538889, 1099508697501, 1099513174602, 1099508997753]),
  (11, [], [1099514791758, 1099512708574, 1099510795742, 1099510881545]),
  (9, [], [1099510592527, 1099512691719, 1099514791691, 1099508501255, 1099510599427, 1099512729355, 1099508697911, 1099512909631, 1099508776895]),
  (0, [], []),
  (0, [1099512676885], []),
  (0, [1099510579495], []),
  (0, [1099512676870], []),
  (0, [1099510579527], []),
  (0, [1099510579286], []),
  (0, [], []),
  (0, [1099512676934], []),
  (9, [], [1099509544965, 1099513747459, 1099508509443, 1099508509957, 1099510799925, 1099508706613, 1099515128629]),
  (11, [], [1099510602070, 1099514813034, 1099510798934, 1099513048847]),
  (9, [], [1099512690185, 1099510594053, 1099512698383, 1099512699395, 1099514812943, 1099514818313, 1099510799413, 1099515014969, 1099515140703]),
  (11, [], [1099510602582, 1099508517736, 1099512895574, 1099510942989])]
def cc12 : List (ℕ × List ℕ × List ℕ) := [
  (9, [], [1099508495887, 1099514795529, 1099513764879, 1099513777929, 1099508705695, 1099508838303, 1099511213983]),
  (11, [], [1099508504174, 1099512700382, 1099512901086, 1099513117963]),
  (9, [], [1099509546501, 1099513748995, 1099508509445, 1099514801411, 1099512895541, 1099508706101, 1099508837685]),
  (11, [], [1099514795628, 1099512700879, 1099512901583, 1099513110281]),
  (0, [1099512676870], []),
  (0, [1099512676647], []),
  (0, [1099510579733], []),
  (0, [], []),
  (0, [1099512676934], []),
  (0, [], []),
  (0, [1099512676438], []),
  (0, [1099510579527], []),
  (0, [1099512676955], []),
  (0, [1099510579802], []),
  (0, [1099510579801], []),
  (0, [1099512676952], []),
  (0, [1099512676959], []),
  (0, [1099510579806], []),
  (0, [1099510579805], []),
  (0, [1099512676956], []),
  (0, [], []),
  (0, [1099512676887], []),
  (0, [1099512676645], []),
  (0, [1099510579716], []),
  (0, [], []),
  (0, [1099512676934], []),
  (0, [1099510579527], []),
  (0, [1099512676423], []),
  (0, [1099510579787], []),
  (0, [1099512676938], []),
  (0, [1099512676937], []),
  (0, [1099510579784], []),
  (0, [1099510579791], []),
  (0, [1099512676942], []),
  (0, [1099512676941], []),
  (0, [1099510579788], []),
  (0, [1099512676872], []),
  (0, [1099512676649], []),
  (0, [1099512676891], []),
  (0, [], []),
  (0, [1099512676936], []),
  (0, [1099512676952], []),
  (0, [1099512676955], []),
  (0, [1099510579787], []),
  (0, [1099510579339], []),
  (0, [1099510579595], []),
  (11, [], [1099508521610, 1099512716171, 1099510688513, 1099512916875]),
  (0, [], []),
  (11, [], [1099514809228, 1099510628303, 1099512909775, 1099511074567]),
  (9, [], [1099508496397, 1099509554701, 1099514809093, 1099513781765, 1099514992733, 1099510934877, 1099509054813])]
def cc13 : List (ℕ × List ℕ × List ℕ) := [
  (11, [], [1099514809230, 1099512724958, 1099510812126, 1099513040133]),
  (9, [], [1099510593551, 1099512691723, 1099508512779, 1099509567235, 1099508530179, 1099510796095, 1099508709435, 1099515547455]),
  (0, [], []),
  (0, [1099512676889], []),
  (0, [1099510579499], []),
  (0, [1099512676874], []),
  (0, [1099512676937], []),
  (0, [1099512676953], []),
  (0, [1099510579802], []),
  (0, [1099512676938], []),
  (0, [1099510579595], []),
  (0, [1099510579354], []),
  (0, [], []),
  (0, [1099512677002], []),
  (9, [], [1099508496911, 1099512699401, 1099510602767, 1099509570053, 1099508535045, 1099514993247, 1099513031001, 1099515416409]),
  (11, [], [1099510619546, 1099514830510, 1099510816410, 1099513175559]),
  (9, [], [1099513739789, 1099508514317, 1099514812935, 1099512720643, 1099512733191, 1099512892733, 1099508710973, 1099509116285]),
  (11, [], [1099510620058, 1099508535212, 1099512913050, 1099510946821]),
  (0, [1099512676874], []),
  (0, [1099512676651], []),
  (0, [1099510579737], []),
  (0, [], []),
  (0, [1099512676938], []),
  (0, [1099512676954], []),
  (0, [1099510579801], []),
  (0, [1099512676937], []),
  (0, [1099512677002], []),
  (0, [], []),
  (0, [1099512676506], []),
  (0, [1099510579595], []),
  (0, [1099512677023], []),
  (0, [1099510579870], []),
  (0, [1099510579869], []),
  (0, [1099512677020], []),
  (0, [], []),
  (0, [1099512676891], [])]
def cc14 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676649], []),
  (0, [1099510579720], []),
  (0, [1099512676939], []),
  (0, [1099512676955], []),
  (0, [1099512676952], []),
  (0, [1099510579784], []),
  (0, [], []),
  (0, [1099512677002], []),
  (0, [1099510579595], []),
  (0, [1099512676491], []),
  (0, [1099510579855], []),
  (0, [1099512677006], []),
  (0, [1099512677005], []),
  (0, [1099510579852], []),
  (0, [1099512676876], []),
  (0, [1099512676653], []),
  (0, [1099512676895], []),
  (0, [], []),
  (0, [1099512676940], []),
  (0, [1099512676956], []),
  (0, [1099512676959], []),
  (0, [1099510579791], []),
  (0, [1099512677004], []),
  (0, [1099512677020], []),
  (0, [1099512677023], []),
  (0, [1099510579855], []),
  (0, [1099510579407], []),
  (0, [1099510579663], []),
  (11, [], [1099508539086, 1099512733647, 1099510705921, 1099512934351]),
  (0, [], []),
  (0, [], []),
  (0, [1099512676893], []),
  (0, [1099510579503], []),
  (0, [1099512676878], []),
  (0, [1099512676941], []),
  (0, [1099512676957], []),
  (0, [1099510579806], []),
  (0, [1099512676942], []),
  (0, [1099512677005], []),
  (0, [1099512677021], []),
  (0, [1099510579870], []),
  (0, [1099512677006], []),
  (0, [1099510579663], []),
  (0, [1099510579422], []),
  (0, [], []),
  (0, [1099512677070], []),
  (0, [1099512676878], []),
  (0, [1099512676655], []),
  (0, [1099510579741], []),
  (0, [], []),
  (0, [1099512676942], []),
  (0, [1099512676958], []),
  (0, [1099510579805], []),
  (0, [1099512676941], []),
  (0, [1099512677006], []),
  (0, [1099512677022], []),
  (0, [1099510579869], []),
  (0, [1099512677005], []),
  (0, [1099512677070], []),
  (0, [], []),
  (0, [1099512676574], []),
  (0, [1099510579663], []),
  (0, [], []),
  (0, [1099512676895], []),
  (0, [1099512676653], []),
  (0, [1099510579724], []),
  (0, [1099512676943], []),
  (0, [1099512676959], []),
  (0, [1099512676956], []),
  (0, [1099510579788], []),
  (0, [1099512677007], []),
  (0, [1099512677023], []),
  (0, [1099512677020], []),
  (0, [1099510579852], []),
  (0, [], []),
  (0, [1099512677070], []),
  (0, [1099510579663], []),
  (0, [1099512676559], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099510601477]),
  (0, [], []),
  (2, [], [1099512681733]),
  (0, [], []),
  (2, [], [1099510592773]),
  (0, [], []),
  (2, [], [1099512700165]),
  (0, [], []),
  (2, [], [1099510603525]),
  (0, [], []),
  (2, [], [1099510601989]),
  (0, [], []),
  (2, [], [1099512699653]),
  (0, [], []),
  (0, [], []),
  (0, [1099510579220], []),
  (0, [1099510579493], []),
  (11, [], [1099510584084, 1099514787398, 1099510666772, 1099510671111]),
  (0, [], []),
  (0, [1099512677124], [])]
def cc15 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676679], []),
  (11, [], [1099514778660, 1099510585127, 1099510793987, 1099512960807]),
  (0, [1099512676681], []),
  (11, [], [1099510585620, 1099514813516, 1099512765460, 1099512794381]),
  (0, [1099512676683], []),
  (11, [], [1099510586132, 1099514822222, 1099510668820, 1099510705935]),
  (0, [1099512676685], []),
  (11, [], [1099510586644, 1099508518216, 1099510667284, 1099510679817]),
  (0, [1099512676687], []),
  (11, [], [1099510587156, 1099508526922, 1099512764948, 1099512785675]),
  (0, [1099512677122], []),
  (0, [1099510579493], []),
  (0, [1099512676391], []),
  (0, [1099512676647], []),
  (0, [1099510579991], []),
  (0, [], []),
  (11, [], [1099508492070, 1099512690486, 1099510653697, 1099510723894]),
  (0, [], []),
  (11, [], [1099512708391, 1099508518184, 1099510937639, 1099511074575]),
  (9, [], [1099510589701, 1099512687367, 1099514797063, 1099508513797, 1099512716299, 1099510627337, 1099515149435, 1099508980825, 1099511217819]),
  (11, [], [1099510611751, 1099514818346, 1099510938151, 1099511082253])]
def cc16 : List (ℕ × List ℕ × List ℕ) := [
  (9, [], [1099510589703, 1099510590213, 1099508506119, 1099514805765, 1099510619659, 1099512725001, 1099508850297, 1099515280987, 1099511217307]),
  (11, [], [1099508492076, 1099510610332, 1099512830364, 1099512847115]),
  (9, [], [1099508493573, 1099514785543, 1099509553159, 1099513755653, 1099508637527, 1099508645207, 1099513035351]),
  (11, [], [1099508492078, 1099510610878, 1099512830910, 1099512847113]),
  (9, [], [1099512685839, 1099508494085, 1099512699399, 1099509561861, 1099508526351, 1099508645719, 1099513034839, 1099508854111]),
  (0, [], []),
  (0, [1099512677139], []),
  (0, [1099512676647], []),
  (0, [1099512676406], []),
  (0, [1099512676679], []),
  (0, [1099510579974], []),
  (0, [], []),
  (0, [1099512677158], []),
  (0, [1099510579800], []),
  (11, [], [1099512690998, 1099508522092, 1099510799414, 1099512925967]),
  (0, [1099510579802], []),
  (11, [], [1099512691510, 1099508530798, 1099512897078, 1099512929805]),
  (0, [1099510579804], []),
  (11, [], [1099512692022, 1099514809704, 1099512895542, 1099510811403])]
def cc17 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510579806], []),
  (11, [], [1099512692534, 1099514818410, 1099510798902, 1099510815241]),
  (0, [1099512677124], []),
  (0, [], []),
  (0, [1099510579991], []),
  (0, [1099512676679], []),
  (0, [1099512676372], []),
  (0, [], []),
  (0, [1099512677139], []),
  (0, [1099512676645], []),
  (0, [1099512677149], []),
  (0, [1099510579533], []),
  (0, [1099510579999], []),
  (0, [1099512676687], []),
  (0, [1099510579993], []),
  (0, [1099512676681], []),
  (0, [1099512677147], []),
  (0, [1099510579531], []),
  (0, [], []),
  (0, [1099512677124], []),
  (0, [], []),
  (0, [1099510579974], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512677122], []),
  (0, [], []),
  (0, [1099512677132], []),
  (0, [], []),
  (0, [1099510579982], []),
  (0, [], []),
  (0, [1099510579976], []),
  (0, [], []),
  (0, [1099512677130], []),
  (0, [1099512677126], []),
  (0, [1099512676679], []),
  (0, [1099512677158], []),
  (0, [], []),
  (0, [1099512677139], []),
  (0, [], []),
  (0, [1099510579254], []),
  (0, [1099512676647], []),
  (0, [1099510580029], []),
  (0, [1099510579804], []),
  (0, [1099512677183], []),
  (0, [1099512676958], []),
  (0, [1099512677177], []),
  (0, [1099512676952], []),
  (0, [1099510580027], []),
  (0, [1099510579802], []),
  (0, [], []),
  (0, [1099512677143], []),
  (0, [], []),
  (0, [1099512677158], []),
  (0, [1099512676645], []),
  (0, [1099512677122], []),
  (0, [1099512676647], []),
  (0, [1099510579239], []),
  (0, [1099512677165], []),
  (0, [1099510580012], []),
  (0, [1099510580015], []),
  (0, [1099512677166], []),
  (0, [1099510580009], []),
  (0, [1099512677160], []),
  (0, [1099512677163], []),
  (0, [1099510580010], []),
  (0, [1099512677128], []),
  (0, [1099512676681], []),
  (0, [1099512677160], []),
  (0, [1099510579800], []),
  (0, [1099512677149], []),
  (0, [], []),
  (0, [1099510580029], []),
  (0, [1099512677165], []),
  (0, [1099510579341], []),
  (0, [1099510579597], []),
  (11, [], [1099514818442, 1099510636429, 1099513048461, 1099511082247]),
  (0, [1099510579853], []),
  (11, [], [1099514809740, 1099510619548, 1099512776961, 1099510942108]),
  (0, [], []),
  (11, [], [1099510627725, 1099514822286, 1099512929795, 1099510963853]),
  (9, [], [1099510601743, 1099510602253, 1099508512781, 1099509567237, 1099508526341, 1099512831784, 1099508840541, 1099515486047])]
def cc18 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [1099512677145], []),
  (0, [1099512677161], []),
  (0, [1099512677177], []),
  (0, [1099510579533], []),
  (0, [1099512677132], []),
  (0, [1099510579804], []),
  (0, [1099510580012], []),
  (0, [1099510579597], []),
  (0, [1099510579356], []),
  (0, [1099510579868], []),
  (11, [], [1099510619036, 1099514822350, 1099513044636, 1099511078407]),
  (0, [], []),
  (0, [1099512677260], []),
  (9, [], [1099509554187, 1099514805771, 1099514813957, 1099513773061, 1099512830764, 1099515133531, 1099515412059]),
  (11, [], [1099510620060, 1099514818476, 1099512912387, 1099510946460]),
  (0, [1099512677130], []),
  (0, [1099512676683], []),
  (0, [1099512677162], []),
  (0, [1099510579802], []),
  (0, [1099510579999], []),
  (0, [], []),
  (0, [1099512677183], []),
  (0, [1099510580015], []),
  (0, [1099512677258], []),
  (0, [1099510579868], []),
  (0, [1099512676527], []),
  (0, [1099512676783], []),
  (0, [1099510580127], []),
  (0, [1099512677263], []),
  (11, [], [1099508527022, 1099512725438, 1099510688513, 1099510950846]),
  (0, [], []),
  (0, [], []),
  (0, [1099512677147], []),
  (0, [1099512677163], []),
  (0, [1099512677179], []),
  (0, [1099512676687], []),
  (0, [1099510579982], []),
  (0, [1099512676958], []),
  (0, [1099512677166], []),
  (0, [1099510579853], []),
  (0, [1099512677275], []),
  (0, [1099512676783], []),
  (0, [1099512676542], []),
  (0, [1099512677278], []),
  (0, [1099510580110], []),
  (0, [], []),
  (0, [1099512677294], []),
  (0, [1099512677132], []),
  (0, [1099512676685], []),
  (0, [1099512677164], []),
  (0, [1099510579804], []),
  (0, [1099510579993], []),
  (0, [], []),
  (0, [1099512677177], []),
  (0, [1099510580009], []),
  (0, [1099512677260], []),
  (0, [], []),
  (0, [1099510580127], []),
  (0, [1099512677278], []),
  (0, [1099512676508], []),
  (0, [1099510579597], []),
  (0, [1099512677275], []),
  (0, [1099512677020], []),
  (0, [], []),
  (0, [1099512677149], []),
  (0, [1099512677165], []),
  (0, [1099512677181], []),
  (0, [1099512676681], []),
  (0, [1099510579976], []),
  (0, [1099512676952], []),
  (0, [1099512677160], []),
  (0, [], []),
  (0, [1099512677260], []),
  (0, [1099512677263], []),
  (0, [1099510580110], []),
  (0, [1099510579597], []),
  (0, [1099512676493], []),
  (0, [1099512677005], []),
  (0, [1099512677258], []),
  (0, [1099512677134], []),
  (0, [1099512676687], []),
  (0, [1099512677166], []),
  (0, [1099510579806], []),
  (0, [1099512677147], []),
  (0, [], []),
  (0, [1099510580027], []),
  (0, [1099512677163], []),
  (0, [1099512677262], []),
  (0, [1099512677278], []),
  (0, [1099512677294], []),
  (0, [], []),
  (0, [1099512677275], []),
  (0, [1099512677005], []),
  (0, [1099510579390], [])]
def cc19 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676783], []),
  (0, [], []),
  (0, [1099512677151], []),
  (0, [1099512677167], []),
  (0, [1099512677183], []),
  (0, [1099510579531], []),
  (0, [1099512677130], []),
  (0, [1099510579802], []),
  (0, [1099510580010], []),
  (0, [1099512677263], []),
  (0, [1099512677279], []),
  (0, [], []),
  (0, [1099512677294], []),
  (0, [1099512677020], []),
  (0, [1099512677258], []),
  (0, [1099512676783], []),
  (0, [1099510579375], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099510601479]),
  (0, [], []),
  (2, [], [1099512690439]),
  (0, [], []),
  (2, [], [1099512682247]),
  (0, [], []),
  (2, [], [1099510611719]),
  (0, [], []),
  (2, [], [1099510611207]),
  (0, [], []),
  (2, [], [1099512707847]),
  (0, [], []),
  (2, [], [1099512707335]),
  (0, [], []),
  (0, [], []),
  (0, [1099510579222], []),
  (0, [1099510579495], []),
  (11, [], [1099512681268, 1099514779206, 1099510797829, 1099510802228]),
  (0, [1099510579527], []),
  (11, [], [1099510584598, 1099514783014, 1099510653699, 1099512751894]),
  (0, [], []),
  (0, [1099512677382], []),
  (0, [1099512676713], []),
  (11, [], [1099514779246, 1099510585758, 1099513100702, 1099511013135]),
  (0, [1099512676715], []),
  (11, [], [1099514779244, 1099510586300, 1099513101244, 1099511020813]),
  (0, [1099512676717], []),
  (11, [], [1099508487786, 1099510586797, 1099513101741, 1099513117963]),
  (0, [1099512676719], []),
  (11, [], [1099508487784, 1099510587279, 1099513102223, 1099513110281]),
  (0, [1099512677378], []),
  (0, [1099510579495], []),
  (0, [1099510579237], []),
  (0, [1099510579493], []),
  (11, [], [1099508495396, 1099512689957, 1099510662401, 1099512960805])]
def cc20 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [1099512677397], []),
  (0, [], []),
  (11, [], [1099514783016, 1099510603663, 1099510742927, 1099510767373]),
  (0, [1099512677163], []),
  (11, [], [1099510603045, 1099514817834, 1099513035301, 1099513048847]),
  (0, [1099510580009], []),
  (11, [], [1099512699685, 1099514821676, 1099513035813, 1099510946825]),
  (0, [1099512677167], []),
  (11, [], [1099514783022, 1099512699294, 1099512838558, 1099510749963]),
  (0, [1099510580013], []),
  (0, [], []),
  (0, [1099512677395], []),
  (0, [1099510579493], []),
  (0, [1099510579252], []),
  (0, [], []),
  (0, [1099512677412], []),
  (0, [1099512676679], []),
  (0, [1099512677380], []),
  (0, [1099512676939], []),
  (11, [], [1099514786894, 1099510593950, 1099512969630, 1099510881549]),
  (0, [1099510579785], []),
  (11, [], [1099514786892, 1099510594492, 1099512970172, 1099510890255]),
  (0, [1099512676943], []),
  (11, [], [1099510594868, 1099508526410, 1099512904244, 1099510815241]),
  (0, [1099510579789], []),
  (11, [], [1099508495432, 1099510595471, 1099512971151, 1099512987403]),
  (0, [1099512677380], []),
  (0, [1099510579527], []),
  (0, [1099512677412], []),
  (0, [], []),
  (0, [1099512676404], []),
  (0, [1099510579493], []),
  (0, [1099510580243], []),
  (0, [], []),
  (0, [1099510580287], []),
  (0, [1099510579789], []),
  (0, [1099510580285], []),
  (0, [1099512676943], []),
  (0, [1099512677435], []),
  (0, [1099512676937], []),
  (0, [1099512677433], []),
  (0, [1099510579787], []),
  (0, [], []),
  (0, [1099512677397], []),
  (0, [], []),
  (0, [1099512677412], []),
  (0, [1099510579493], []),
  (0, [1099512676389], []),
  (0, [1099510579495], []),
  (0, [1099510580226], []),
  (0, [1099510580013], [])]
def cc21 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510580270], []),
  (0, [1099512677167], []),
  (0, [1099510580268], []),
  (0, [1099512677161], []),
  (0, [1099512677418], []),
  (0, [1099510580011], []),
  (0, [1099512677416], []),
  (0, [1099512677382], []),
  (0, [], []),
  (0, [1099512677397], []),
  (0, [1099512676679], []),
  (0, [1099510580243], []),
  (0, [1099510579495], []),
  (0, [1099512676374], []),
  (0, [], []),
  (0, [1099510580255], []),
  (0, [1099512676719], []),
  (0, [1099510580253], []),
  (0, [1099512676717], []),
  (0, [1099512677403], []),
  (0, [1099510579563], []),
  (0, [1099512677401], []),
  (0, [1099510579561], []),
  (0, [], []),
  (0, [1099512677382], []),
  (0, [], []),
  (0, [1099512677380], []),
  (0, [], []),
  (0, [1099510580226], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [1099510580238], []),
  (0, [], []),
  (0, [1099510580236], []),
  (0, [], []),
  (0, [1099512677386], []),
  (0, [], []),
  (0, [1099512677384], []),
  (0, [1099512677384], []),
  (0, [1099512676713], []),
  (0, [1099512677416], []),
  (0, [1099512676939], []),
  (0, [1099510580287], []),
  (0, [1099510580013], []),
  (0, [1099510580255], []),
  (0, [], []),
  (0, [1099512676495], []),
  (0, [1099512676751], []),
  (11, [], [1099514817930, 1099512733583, 1099513048837, 1099513180047]),
  (0, [1099512677007], []),
  (11, [], [1099508518796, 1099512725436, 1099510811395, 1099511073724]),
  (0, [1099512677263], []),
  (11, [], [1099514814094, 1099510620047, 1099512803073, 1099513196431]),
  (0, [], []),
  (0, [], []),
  (0, [1099512677401], []),
  (0, [1099512677163], []),
  (0, [1099512677433], []),
  (0, [1099510579789], []),
  (0, [1099510580270], []),
  (0, [1099512676719], []),
  (0, [1099510580238], []),
  (0, [1099512676751], []),
  (0, [1099512676510], []),
  (0, [1099512677022], []),
  (11, [], [1099512716190, 1099514821838, 1099510946821, 1099511078046]),
  (0, [1099512677278], []),
  (11, [], [1099510619565, 1099514814126, 1099510832643, 1099511094957]),
  (0, [], []),
  (0, [1099512677518], []),
  (0, [1099512677386], []),
  (0, [1099512676715], []),
  (0, [1099512677418], []),
  (0, [1099510579785], []),
  (0, [1099510580285], []),
  (0, [1099512677167], []),
  (0, [1099510580253], []),
  (0, [], []),
  (0, [1099512677514], []),
  (0, [1099512677022], []),
  (0, [1099512676525], []),
  (0, [1099512676781], []),
  (11, [], [1099514821804, 1099510627757, 1099512794369, 1099513187757])]
def cc22 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [1099512677533], []),
  (0, [1099510580111], []),
  (0, [], []),
  (0, [1099512677403], []),
  (0, [1099510580009], []),
  (0, [1099512677435], []),
  (0, [1099512676943], []),
  (0, [1099510580268], []),
  (0, [1099512676717], []),
  (0, [1099510580236], []),
  (0, [1099512677007], []),
  (0, [1099512677531], []),
  (0, [1099512676781], []),
  (0, [1099512676540], []),
  (0, [], []),
  (0, [1099512677548], []),
  (0, [1099510580126], []),
  (0, [1099512677516], []),
  (0, [1099512677388], []),
  (0, [1099512676717], []),
  (0, [1099512677420], []),
  (0, [1099512676943], []),
  (0, [1099512677435], []),
  (0, [1099512677161], []),
  (0, [1099512677403], []),
  (0, [], []),
  (0, [1099512677516], []),
  (0, [1099512677278], []),
  (0, [1099512677548], []),
  (0, [], []),
  (0, [1099510579388], []),
  (0, [1099512676781], []),
  (0, [1099510580379], []),
  (0, [1099512677007], []),
  (0, [], []),
  (0, [1099512677405], []),
  (0, [1099512677167], []),
  (0, [1099512677437], []),
  (0, [1099512676937], []),
  (0, [1099512677418], []),
  (0, [1099510579563], []),
  (0, [1099512677386], []),
  (0, [1099512677263], []),
  (0, [1099512677533], []),
  (0, [], []),
  (0, [1099512677548], []),
  (0, [1099512676781], []),
  (0, [1099510579373], []),
  (0, [1099512677022], []),
  (0, [1099510580362], []),
  (0, [1099512677390], []),
  (0, [1099512676719], []),
  (0, [1099512677422], []),
  (0, [1099510579789], []),
  (0, [1099512677433], []),
  (0, [1099510580011], []),
  (0, [1099512677401], []),
  (0, [], []),
  (0, [1099512677518], []),
  (0, [], []),
  (0, [1099512677533], []),
  (0, [1099510580126], []),
  (0, [1099510580379], []),
  (0, [1099512677022], []),
  (0, [1099510579358], []),
  (0, [1099512676751], []),
  (0, [], []),
  (0, [1099512677407], []),
  (0, [1099510580013], []),
  (0, [1099512677439], []),
  (0, [1099510579787], []),
  (0, [1099512677416], []),
  (0, [1099510579561], []),
  (0, [1099512677384], []),
  (0, [], []),
  (0, [1099512677518], []),
  (0, [1099510580111], []),
  (0, [1099512677516], []),
  (0, [1099512677007], []),
  (0, [1099510580362], []),
  (0, [1099512676751], []),
  (0, [1099510579343], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099510618889]),
  (0, [], []),
  (2, [], [1099510619401]),
  (0, [], []),
  (2, [], [1099512717065]),
  (0, [], []),
  (2, [], [1099512682761]),
  (0, [], []),
  (2, [], [1099510593801]),
  (0, [], []),
  (2, [], [1099510601993]),
  (0, [], []),
  (2, [], [1099512707337]),
  (0, [], []),
  (0, [], [])]
def cc23 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510579224], []),
  (0, [1099510579497], []),
  (11, [], [1099510584122, 1099514779786, 1099512908090, 1099512908555]),
  (0, [1099510579529], []),
  (11, [], [1099510584668, 1099514779788, 1099513039196, 1099513040141]),
  (0, [1099510579561], []),
  (11, [], [1099512682366, 1099508488334, 1099511073150, 1099513171727]),
  (0, [], []),
  (0, [1099512677640], []),
  (0, [1099512676747], []),
  (11, [], [1099514779688, 1099510586155, 1099510811395, 1099513240363]),
  (0, [1099512676749], []),
  (11, [], [1099514779720, 1099510586701, 1099510942981, 1099513240909]),
  (0, [1099512676751], []),
  (11, [], [1099510587160, 1099514802024, 1099510671111, 1099512768792]),
  (0, [1099512677634], []),
  (0, [1099510579497], []),
  (0, [1099512676395], []),
  (0, [1099512676651], []),
  (11, [], [1099508493092, 1099512724813, 1099510750541, 1099512864527]),
  (0, [1099510580009], []),
  (11, [], [1099508493094, 1099512725359, 1099510751087, 1099512864525]),
  (0, [1099510580011], []),
  (0, [1099510580507], []),
  (0, [], []),
  (11, [], [1099514788394, 1099510594347, 1099512785665, 1099513309995]),
  (0, [], []),
  (11, [], [1099510602539, 1099514797100, 1099511086087, 1099511217195])]
def cc24 : List (ℕ × List ℕ × List ℕ) := [
  (9, [], [1099512686861, 1099509542153, 1099514785547, 1099510597899, 1099514792713, 1099508653979, 1099508792733, 1099511012646]),
  (11, [], [1099512707883, 1099508514350, 1099510955525, 1099511217707]),
  (9, [], [1099512687373, 1099508493579, 1099513751819, 1099510606601, 1099508510477, 1099514944923, 1099512978246, 1099515215805]),
  (0, [], []),
  (0, [1099512677651], []),
  (0, [1099512676651], []),
  (0, [1099512676410], []),
  (0, [1099510579785], []),
  (11, [], [1099512689978, 1099508505772, 1099512912954, 1099510828815]),
  (0, [1099512676954], []),
  (11, [], [1099512690558, 1099508497070, 1099511077502, 1099511082253]),
  (0, [1099512676747], []),
  (0, [1099510580490], []),
  (0, [], []),
  (0, [1099512677674], []),
  (0, [1099510579868], []),
  (11, [], [1099514788426, 1099510594893, 1099513179399, 1099513310541]),
  (0, [1099510579870], []),
  (11, [], [1099512692538, 1099508510570, 1099512894981, 1099510802746]),
  (0, [1099512677636], []),
  (0, [1099510579529], []),
  (0, [1099512677668], []),
  (0, [1099510579785], []),
  (0, [1099512676429], []),
  (0, [1099512676685], []),
  (11, [], [1099508510534, 1099512733517, 1099511012685, 1099511020811])]
def cc25 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676941], []),
  (0, [1099510580509], []),
  (0, [], []),
  (0, [1099512677693], []),
  (0, [1099510580525], []),
  (11, [], [1099514797132, 1099510603085, 1099512794369, 1099513318733]),
  (0, [], []),
  (11, [], [1099512708429, 1099508514382, 1099510832643, 1099511225933]),
  (9, [], [1099514792717, 1099508502281, 1099513751821, 1099509558537, 1099512847654, 1099508784029, 1099508801437]),
  (0, [], []),
  (0, [1099512677653], []),
  (0, [1099510580009], []),
  (0, [1099512677685], []),
  (0, [1099512676685], []),
  (0, [1099512676444], []),
  (0, [1099512676956], []),
  (11, [], [1099512698750, 1099508505806, 1099511078014, 1099513183243]),
  (0, [1099512676749], []),
  (0, [1099510580492], []),
  (0, [1099512677020], []),
  (0, [1099512677676], []),
  (0, [], []),
  (0, [1099512677708], []),
  (0, [1099510580126], []),
  (11, [], [1099512700764, 1099508510572, 1099510797827, 1099510933852]),
  (0, [1099512677638], []),
  (0, [1099510579561], []),
  (0, [1099512677670], []),
  (0, [1099512676954], []),
  (0, [1099512677702], []),
  (0, [1099512676956], []),
  (0, [1099510579311], []),
  (0, [1099510579567], []),
  (0, [1099512677663], []),
  (0, [], []),
  (0, [1099510580543], []),
  (0, [1099512677679], []),
  (0, [1099510580575], []),
  (0, [1099512677711], []),
  (11, [], [1099514802030, 1099510611838, 1099512768257, 1099511003518]),
  (0, [], []),
  (0, [], []),
  (0, [1099512677655], []),
  (0, [1099510580011], []),
  (0, [1099512677687], []),
  (0, [1099512676941], []),
  (0, [1099512677719], []),
  (0, [1099510579567], []),
  (0, [1099510579326], []),
  (0, [1099510579599], []),
  (0, [1099512677646], []),
  (0, [1099510579870], []),
  (0, [1099510580526], []),
  (0, [1099510580126], []),
  (0, [1099510580558], []),
  (0, [], []),
  (0, [1099512677742], []),
  (0, [1099512677640], []),
  (0, [], []),
  (0, [1099510580507], []),
  (0, [1099512676747], []),
  (0, [1099510580509], []),
  (0, [1099512676749], []),
  (0, [1099512677663], []),
  (0, [1099510579599], []),
  (0, [1099512676376], []),
  (0, [], []),
  (0, [1099512677651], []),
  (0, [1099512676649], [])]
def cc26 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512677653], []),
  (0, [1099512676681], []),
  (0, [1099510580503], []),
  (0, [1099510579561], []),
  (0, [], []),
  (0, [1099512677640], []),
  (0, [], []),
  (0, [1099510580490], []),
  (0, [], []),
  (0, [1099510580492], []),
  (0, [], []),
  (0, [1099512677646], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512677634], []),
  (0, [], []),
  (0, [1099512677636], []),
  (0, [], []),
  (0, [1099510580486], []),
  (0, [1099512677642], []),
  (0, [1099512676747], []),
  (0, [1099512677674], []),
  (0, [], []),
  (0, [1099512677693], []),
  (0, [1099512677020], []),
  (0, [1099510580543], []),
  (0, [1099510579870], []),
  (0, [1099512677651], []),
  (0, [], []),
  (0, [1099510579258], []),
  (0, [1099512676651], []),
  (0, [1099510580533], []),
  (0, [1099510579785], []),
  (0, [1099512677687], []),
  (0, [1099510579802], []),
  (0, [], []),
  (0, [1099512677659], []),
  (0, [], []),
  (0, [1099512677674], []),
  (0, [1099510580525], []),
  (0, [1099512677676], []),
  (0, [1099512677679], []),
  (0, [1099510580526], []),
  (0, [1099512676649], []),
  (0, [1099512677634], []),
  (0, [1099512676651], []),
  (0, [1099510579243], []),
  (0, [1099510580009], []),
  (0, [1099510580516], []),
  (0, [1099512677163], []),
  (0, [1099512677670], []),
  (0, [1099512677644], []),
  (0, [1099512676749], []),
  (0, [1099512677676], []),
  (0, [1099510579868], []),
  (0, [1099512677708], []),
  (0, [], []),
  (0, [1099510580575], []),
  (0, [1099510580126], []),
  (0, [1099512677653], []),
  (0, [], []),
  (0, [1099510580533], []),
  (0, [1099510580009], []),
  (0, [1099510579292], []),
  (0, [1099512676685], []),
  (0, [1099512677719], []),
  (0, [1099510579804], []),
  (0, [], []),
  (0, [1099512677661], []),
  (0, [1099512677677], []),
  (0, [1099512677693], []),
  (0, [], []),
  (0, [1099512677708], []),
  (0, [1099512677711], []),
  (0, [1099510580558], []),
  (0, [1099512676681], []),
  (0, [1099512677636], []),
  (0, [1099510579785], []),
  (0, [1099510580516], []),
  (0, [1099512676685], []),
  (0, [1099510579277], []),
  (0, [1099510579789], []),
  (0, [1099512677702], []),
  (0, [1099512677646], []),
  (0, [1099512676751], []),
  (0, [1099512677678], []),
  (0, [1099510579870], []),
  (0, [1099512677710], []),
  (0, [1099510580126], []),
  (0, [1099512677742], []),
  (0, [], []),
  (0, [1099510580503], []),
  (0, [], []),
  (0, [1099512677687], []),
  (0, [1099512677163], []),
  (0, [1099512677719], []),
  (0, [1099510579789], []),
  (0, [1099512676478], []),
  (0, [1099510579567], [])]
def cc27 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [1099512677663], []),
  (0, [1099512677679], []),
  (0, [1099512677695], []),
  (0, [1099512677711], []),
  (0, [1099512677727], []),
  (0, [], []),
  (0, [1099512677742], []),
  (0, [1099510579561], []),
  (0, [1099510580486], []),
  (0, [1099510579802], []),
  (0, [1099512677670], []),
  (0, [1099510579804], []),
  (0, [1099512677702], []),
  (0, [1099510579567], []),
  (0, [1099512676463], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099510618891]),
  (0, [], []),
  (2, [], [1099512725259]),
  (0, [], []),
  (2, [], [1099512724747]),
  (0, [], []),
  (2, [], [1099512691467]),
  (0, [], []),
  (2, [], [1099512683275]),
  (0, [], []),
  (2, [], [1099512707851]),
  (0, [], []),
  (2, [], [1099512699659]),
  (0, [], []),
  (0, [], []),
  (0, [1099510579226], []),
  (0, [1099510579499], []),
  (11, [], [1099510584090, 1099508496522, 1099512776969, 1099510680346]),
  (0, [1099510579531], []),
  (11, [], [1099510584602, 1099514797742, 1099512790554, 1099512803087]),
  (0, [1099510579563], []),
  (11, [], [1099512682364, 1099508488876, 1099511081852, 1099513179405]),
  (0, [1099510579595], []),
  (11, [], [1099512682793, 1099508488746, 1099512912387, 1099511212841]),
  (0, [], []),
  (0, [1099512677898], []),
  (0, [1099512676781], []),
  (11, [], [1099508488810, 1099512683885, 1099511082247, 1099511283053]),
  (0, [1099512676783], []),
  (11, [], [1099510587162, 1099514793802, 1099510662405, 1099512761114]),
  (0, [1099512677890], []),
  (0, [1099510579499], []),
  (0, [1099510579241], []),
  (0, [1099510579497], []),
  (11, [], [1099514784036, 1099510619983, 1099510759247, 1099512864525])]
def cc28 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510580011], []),
  (11, [], [1099508509990, 1099512716585, 1099513109289, 1099511013135]),
  (0, [1099512677161], []),
  (11, [], [1099508496424, 1099512690985, 1099510679809, 1099513240361]),
  (0, [], []),
  (0, [1099512677913], []),
  (0, [], []),
  (11, [], [1099512707369, 1099508513836, 1099513043973, 1099513314345]),
  (0, [1099512677679], []),
  (11, [], [1099512699177, 1099508506158, 1099513175559, 1099513314857]),
  (0, [1099510580525], []),
  (0, [], []),
  (0, [1099512677907], []),
  (0, [1099510579497], []),
  (0, [1099510579256], []),
  (0, [1099510579787], []),
  (11, [], [1099510592824, 1099514797710, 1099512921656, 1099510832653]),
  (0, [1099510579800], []),
  (11, [], [1099510593336, 1099514805388, 1099512921144, 1099512925967]),
  (0, [], []),
  (0, [1099512677928], []),
  (0, [1099512676747], []),
  (0, [1099512677896], []),
  (0, [1099512677007], []),
  (11, [], [1099508496488, 1099512692077, 1099510942981, 1099511151981]),
  (0, [1099510579853], []),
  (11, [], [1099508496456, 1099512692559, 1099511074567, 1099511152463]),
  (0, [1099512677892], []),
  (0, [1099510579531], []),
  (0, [1099512677924], []),
  (0, [1099510579787], []),
  (0, [1099510579279], []),
  (0, [1099510579535], []),
  (11, [], [1099514793798, 1099512733549, 1099512978697, 1099510889837]),
  (0, [1099510579791], []),
  (0, [1099512677951], []),
  (0, [1099512677677], [])]
def cc29 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512677919], []),
  (0, [], []),
  (11, [], [1099508513868, 1099512708943, 1099510828803, 1099513450319]),
  (0, [1099512677711], []),
  (11, [], [1099508506190, 1099512700751, 1099510705921, 1099513458511]),
  (0, [], []),
  (0, [], []),
  (0, [1099512677909], []),
  (0, [1099510580011], []),
  (0, [1099512677941], []),
  (0, [1099510579535], []),
  (0, [1099510579294], []),
  (0, [1099510579806], []),
  (11, [], [1099510601566, 1099508513998, 1099510946825, 1099513052254]),
  (0, [1099512677005], []),
  (0, [1099512677934], []),
  (0, [1099510579631], []),
  (0, [1099512677902], []),
  (0, [1099510580126], []),
  (11, [], [1099512700269, 1099508506222, 1099512929795, 1099511357037]),
  (0, [], []),
  (0, [1099512677966], []),
  (0, [1099512677894], []),
  (0, [1099510579563], []),
  (0, [1099512677926], []),
  (0, [1099510579800], []),
  (0, [1099512677958], []),
  (0, [1099510579806], []),
  (0, [1099510579309], []),
  (0, [1099510579565], []),
  (0, [1099512677949], []),
  (0, [1099510580527], []),
  (0, [1099512677917], []),
  (0, [], []),
  (11, [], [1099508513900, 1099512708461, 1099510697217, 1099513449837]),
  (0, [], []),
  (0, [1099512677981], []),
  (0, [1099510580559], []),
  (0, [], []),
  (0, [1099512677911], []),
  (0, [1099512677161], []),
  (0, [1099512677943], []),
  (0, [1099510579791], []),
  (0, [1099512677975], []),
  (0, [1099510579565], []),
  (0, [1099510579324], []),
  (0, [1099510579855], []),
  (0, [1099512677932], []),
  (0, [1099510579629], []),
  (0, [1099512677900], []),
  (0, [], []),
  (0, [1099512677996], []),
  (0, [1099512677278], []),
  (0, [1099512677964], []),
  (0, [1099512677896], []),
  (0, [1099510579595], []),
  (0, [1099512677928], []),
  (0, [], []),
  (0, [1099512677951], []),
  (0, [1099512677005], []),
  (0, [1099512677949], []),
  (0, [1099510579855], []),
  (0, [1099512676408], []),
  (0, [1099510579497], []),
  (0, [1099510580755], []),
  (0, [], []),
  (0, [1099510580791], []),
  (0, [1099510579800], []),
  (0, [1099510580789], []),
  (0, [1099510579787], []),
  (0, [], []),
  (0, [1099512677913], []),
  (0, [], []),
  (0, [1099512677928], []),
  (0, [1099512677677], []),
  (0, [1099512677934], []),
  (0, [1099510580527], []),
  (0, [1099512677932], []),
  (0, [1099510579497], []),
  (0, [1099512676393], []),
  (0, [1099510579499], []),
  (0, [1099510580738], []),
  (0, [1099512677161], []),
  (0, [1099510580774], []),
  (0, [1099510580011], []),
  (0, [1099510580772], []),
  (0, [1099512677898], []),
  (0, [], []),
  (0, [1099512677913], []),
  (0, [1099512676747], []),
  (0, [1099512677919], []),
  (0, [1099510579631], []),
  (0, [1099512677917], [])]
def cc30 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510579629], []),
  (0, [1099510580755], []),
  (0, [1099510579499], []),
  (0, [1099512676378], []),
  (0, [], []),
  (0, [1099510580759], []),
  (0, [1099510579563], []),
  (0, [1099510580757], []),
  (0, [1099510579531], []),
  (0, [], []),
  (0, [1099512677898], []),
  (0, [], []),
  (0, [1099512677896], []),
  (0, [], []),
  (0, [1099512677902], []),
  (0, [], []),
  (0, [1099512677900], []),
  (0, [], []),
  (0, [1099510580738], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [1099510580742], []),
  (0, [], []),
  (0, [1099510580740], []),
  (0, [1099512677900], []),
  (0, [1099512676781], []),
  (0, [1099512677932], []),
  (0, [1099512677007], []),
  (0, [1099512677964], []),
  (0, [1099510580126], []),
  (0, [1099512677996], []),
  (0, [], []),
  (0, [1099510580791], []),
  (0, [1099512677161], []),
  (0, [1099510580759], []),
  (0, [], []),
  (0, [1099512676476], []),
  (0, [1099510579565], []),
  (0, [1099510580823], []),
  (0, [1099510579791], []),
  (0, [], []),
  (0, [1099512677917], []),
  (0, [1099512677679], []),
  (0, [1099512677949], []),
  (0, [1099512677711], []),
  (0, [1099512677981], []),
  (0, [], []),
  (0, [1099512677996], []),
  (0, [1099510579800], []),
  (0, [1099510580774], []),
  (0, [1099510579563], []),
  (0, [1099510580742], []),
  (0, [1099510579565], []),
  (0, [1099512676461], []),
  (0, [1099510579806], []),
  (0, [1099510580806], []),
  (0, [1099512677902], []),
  (0, [1099512676783], []),
  (0, [1099512677934], []),
  (0, [1099510579853], []),
  (0, [1099512677966], []),
  (0, [], []),
  (0, [1099512677981], []),
  (0, [1099512677278], []),
  (0, [1099510580789], []),
  (0, [1099510580011], []),
  (0, [1099510580757], []),
  (0, [], []),
  (0, [1099510580823], []),
  (0, [1099510579806], []),
  (0, [1099512676446], []),
  (0, [1099510579535], []),
  (0, [], []),
  (0, [1099512677919], []),
  (0, [1099510580525], []),
  (0, [1099512677951], []),
  (0, [], []),
  (0, [1099512677966], []),
  (0, [1099510580559], []),
  (0, [1099512677964], []),
  (0, [1099510579787], []),
  (0, [1099510580772], []),
  (0, [1099510579531], []),
  (0, [1099510580740], []),
  (0, [1099510579791], []),
  (0, [1099510580806], []),
  (0, [1099510579535], []),
  (0, [1099512676431], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099510636301]),
  (0, [], []),
  (2, [], [1099510619405]),
  (0, [], []),
  (2, [], [1099512724749]),
  (0, [], []),
  (2, [], [1099512700173]),
  (0, [], []),
  (2, [], [1099510611213])]
def cc31 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (2, [], [1099512683789]),
  (0, [], []),
  (2, [], [1099510594829]),
  (0, [], []),
  (0, [], []),
  (0, [1099510579228], []),
  (0, [1099510579501], []),
  (11, [], [1099510584092, 1099514789582, 1099510701596, 1099510705935]),
  (0, [1099510579533], []),
  (11, [], [1099512681816, 1099514780812, 1099510946825, 1099510959448]),
  (0, [1099510579565], []),
  (11, [], [1099510585210, 1099508489388, 1099511086091, 1099513187706]),
  (0, [1099510579597], []),
  (11, [], [1099512682825, 1099508489292, 1099513043973, 1099511221577]),
  (0, [1099510579629], []),
  (11, [], [1099510586219, 1099514780780, 1099513183239, 1099513449835]),
  (0, [], []),
  (0, [1099512678156], []),
  (0, [1099512676815], []),
  (11, [], [1099510587164, 1099514785580, 1099512750851, 1099510656284]),
  (0, [1099512678146], []),
  (0, [1099510579501], []),
  (0, [1099512676399], []),
  (0, [1099512676655], []),
  (11, [], [1099508494116, 1099510619977, 1099510749963, 1099512847689]),
  (0, [1099510580013], []),
  (11, [], [1099508494118, 1099510628203, 1099510749961, 1099512855915]),
  (0, [1099510580015], []),
  (11, [], [1099508504616, 1099512700719, 1099513171719, 1099511160623]),
  (0, [1099510580525], []),
  (11, [], [1099514804778, 1099510611759, 1099513048837, 1099511291695])]
def cc32 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510580527], []),
  (0, [1099510581023], []),
  (0, [], []),
  (11, [], [1099508494126, 1099512692542, 1099510653697, 1099510725950]),
  (0, [], []),
  (0, [], []),
  (0, [1099512678163], []),
  (0, [1099512676655], []),
  (0, [1099512676414], []),
  (0, [1099510579789], []),
  (11, [], [1099512690008, 1099514789518, 1099513052683, 1099510963800]),
  (0, [1099512676958], []),
  (11, [], [1099510593402, 1099508498094, 1099513175561, 1099513192058]),
  (0, [1099510579853], []),
  (11, [], [1099512691017, 1099508497998, 1099511078407, 1099511225929]),
  (0, [1099512677022], []),
  (11, [], [1099512691518, 1099508509550, 1099510797829, 1099512900926]),
  (0, [1099512676815], []),
  (0, [1099510581006], []),
  (0, [], []),
  (0, [1099512678190], []),
  (0, [1099512678148], []),
  (0, [1099510579533], []),
  (0, [1099512678180], []),
  (0, [1099510579789], []),
  (0, [1099510579273], []),
  (0, [1099510579529], []),
  (11, [], [1099514800966, 1099510618953, 1099513109833, 1099511013135]),
  (0, [1099510579785], []),
  (11, [], [1099514792264, 1099510602072, 1099512759553, 1099510865240]),
  (0, [], []),
  (11, [], [1099514792266, 1099510610298, 1099510793987, 1099510873466]),
  (0, [1099510580559], []),
  (0, [1099512678169], []),
  (0, [], []),
  (0, [1099510581049], []),
  (0, [1099510580525], []),
  (0, [], []),
  (0, [1099512678165], []),
  (0, [1099510580013], []),
  (0, [1099512678197], []),
  (0, [1099510579529], []),
  (0, [1099510579288], []),
  (0, [1099510579800], []),
  (11, [], [1099510601560, 1099514804874, 1099513048408, 1099510951695])]
def cc33 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [1099512678216], []),
  (0, [1099510580111], []),
  (11, [], [1099510602584, 1099514801000, 1099512894979, 1099510934872]),
  (0, [1099512676749], []),
  (0, [1099512678152], []),
  (0, [1099510579853], []),
  (0, [1099510581032], []),
  (0, [1099512678150], []),
  (0, [1099510579565], []),
  (0, [1099512678182], []),
  (0, [1099512676958], []),
  (0, [1099512678214], []),
  (0, [1099510579800], []),
  (0, [1099512676459], []),
  (0, [1099512676715], []),
  (0, [1099510581083], []),
  (0, [1099510580559], []),
  (11, [], [1099508509546, 1099512707962, 1099510671105, 1099511004538]),
  (0, [], []),
  (0, [1099510581019], []),
  (0, [], []),
  (0, [1099512678203], []),
  (0, [1099512677679], []),
  (0, [], []),
  (0, [1099512678167], []),
  (0, [1099510580015], []),
  (0, [1099512678199], []),
  (0, [1099510579785], []),
  (0, [1099512678231], []),
  (0, [1099512676715], []),
  (0, [1099512676474], []),
  (0, [1099510580111], []),
  (0, [1099510581066], []),
  (0, [], []),
  (0, [1099512678250], []),
  (0, [1099510579629], []),
  (0, [1099510581002], []),
  (0, [1099510579870], []),
  (0, [1099512678186], []),
  (0, [1099512678152], []),
  (0, [1099510579597], []),
  (0, [1099512678184], []),
  (0, [1099510579853], []),
  (0, [1099512678216], []),
  (0, [], []),
  (0, [1099510581083], []),
  (0, [1099510580111], []),
  (0, [1099512676440], []),
  (0, [1099510579529], []),
  (0, [1099512678231], []),
  (0, [1099512676952], []),
  (0, [1099510581013], []),
  (0, [], []),
  (0, [1099512678197], []),
  (0, [1099512677165], []),
  (0, [], []),
  (0, [1099512678169], []),
  (0, [1099510580525], []),
  (0, [1099512678201], []),
  (0, [], []),
  (0, [1099512678216], []),
  (0, [1099510580559], []),
  (0, [1099510581066], []),
  (0, [1099510579529], []),
  (0, [1099512676425], []),
  (0, [1099512676937], []),
  (0, [1099512678214], []),
  (0, [1099510579533], []),
  (0, [1099510580996], []),
  (0, [1099512676941], []),
  (0, [1099512678180], []),
  (0, [1099512678154], []),
  (0, [1099510579629], []),
  (0, [1099512678186], []),
  (0, [1099512677022], []),
  (0, [1099512678218], []),
  (0, [1099510580111], []),
  (0, [1099512678250], []),
  (0, [], []),
  (0, [1099512678231], []),
  (0, [1099512676937], []),
  (0, [1099510579322], []),
  (0, [1099512676715], []),
  (0, [1099512678167], []),
  (0, [], []),
  (0, [1099510581047], []),
  (0, [1099510580015], []),
  (0, [], []),
  (0, [1099512678171], []),
  (0, [1099510580527], []),
  (0, [1099512678203], []),
  (0, [1099510580559], []),
  (0, [1099512678235], []),
  (0, [], []),
  (0, [1099512678250], []),
  (0, [1099512676952], []),
  (0, [1099512678214], []),
  (0, [1099512676715], []),
  (0, [1099510579307], [])]
def cc34 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512676717], []),
  (0, [1099512678150], []),
  (0, [1099512676958], []),
  (0, [1099510581030], []),
  (0, [1099512678156], []),
  (0, [], []),
  (0, [1099510581023], []),
  (0, [1099512676815], []),
  (0, [1099512678169], []),
  (0, [1099512676749], []),
  (0, [1099510581019], []),
  (0, [1099510579629], []),
  (0, [1099510581013], []),
  (0, [1099510579533], []),
  (0, [1099512678167], []),
  (0, [1099512676717], []),
  (0, [1099512676380], []),
  (0, [], []),
  (0, [1099512678163], []),
  (0, [1099512676653], []),
  (0, [], []),
  (0, [1099512678156], []),
  (0, [], []),
  (0, [1099510581006], []),
  (0, [], []),
  (0, [1099512678152], []),
  (0, [], []),
  (0, [1099510581002], []),
  (0, [], []),
  (0, [1099510580996], []),
  (0, [], []),
  (0, [1099512678150], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512678146], []),
  (0, [1099512678158], []),
  (0, [1099512676815], []),
  (0, [1099512678190], []),
  (0, [], []),
  (0, [1099510581049], []),
  (0, [1099510579853], []),
  (0, [1099512678203], []),
  (0, [1099510579870], []),
  (0, [1099512678197], []),
  (0, [1099512676941], []),
  (0, [1099510581047], []),
  (0, [1099512676958], []),
  (0, [1099512678163], []),
  (0, [], []),
  (0, [1099510579262], []),
  (0, [1099512676655], []),
  (0, [], []),
  (0, [1099512678175], []),
  (0, [], []),
  (0, [1099512678190], []),
  (0, [1099510580525], []),
  (0, [1099510581032], []),
  (0, [1099512677679], []),
  (0, [1099512678186], []),
  (0, [1099512677165], []),
  (0, [1099512678180], []),
  (0, [1099510580015], []),
  (0, [1099510581030], []),
  (0, [1099512676653], []),
  (0, [1099512678146], []),
  (0, [1099512676655], []),
  (0, [1099510579247], []),
  (0, [], []),
  (0, [], []),
  (2, [], [1099510636303]),
  (0, [], []),
  (2, [], [1099512725263]),
  (0, [], []),
  (2, [], [1099512717071]),
  (0, [], []),
  (2, [], [1099510611727]),
  (0, [], []),
  (2, [], [1099510603535]),
  (0, [], []),
  (2, [], [1099512692495]),
  (0, [], []),
  (2, [], [1099512684303]),
  (0, [], []),
  (0, [], []),
  (0, [1099510579230], []),
  (0, [1099510579503], []),
  (11, [], [1099510584094, 1099508497614, 1099512794381, 1099510697758]),
  (0, [1099510579535], []),
  (11, [], [1099510584606, 1099508505262, 1099510688523, 1099512786718]),
  (0, [1099510579567], []),
  (11, [], [1099510585118, 1099508512910, 1099510679817, 1099512778526]),
  (0, [1099510579599], []),
  (11, [], [1099510585705, 1099514781294, 1099513175559, 1099513327465])]
def cc35 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510579631], []),
  (11, [], [1099510586142, 1099514792782, 1099512759557, 1099510664990]),
  (0, [1099510579663], []),
  (11, [], [1099512683821, 1099508489774, 1099512929795, 1099511492397]),
  (0, [], []),
  (0, [1099512678414], []),
  (0, [1099512678402], []),
  (0, [1099510579503], []),
  (0, [1099510579245], []),
  (0, [1099510579501], []),
  (11, [], [1099514785060, 1099512724811, 1099510749961, 1099512856395]),
  (0, [1099510580015], []),
  (11, [], [1099514800422, 1099512716589, 1099513117963, 1099513126701]),
  (0, [1099512677165], []),
  (11, [], [1099514804264, 1099510611245, 1099510942981, 1099513257773]),
  (0, [1099510580527], []),
  (11, [], [1099514796586, 1099510603053, 1099511082247, 1099513388845]),
  (0, [1099512677677], []),
  (11, [], [1099514785068, 1099510594876, 1099512750849, 1099510726460]),
  (0, [], []),
  (0, [1099512678429], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512678419], []),
  (0, [1099510579501], []),
  (0, [1099510579260], []),
  (0, [1099510579791], []),
  (11, [], [1099510592828, 1099508505260, 1099512912393, 1099512917820]),
  (0, [1099510579804], []),
  (11, [], [1099510593340, 1099508512908, 1099510811403, 1099512909628]),
  (0, [1099510579855], []),
  (11, [], [1099510593897, 1099514788972, 1099513043973, 1099513319273])]
def cc36 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510579868], []),
  (11, [], [1099510594379, 1099514788940, 1099513183239, 1099513450315]),
  (0, [], []),
  (0, [1099512678444], []),
  (0, [1099512676815], []),
  (0, [1099512678412], []),
  (0, [1099512678404], []),
  (0, [1099510579535], []),
  (0, [1099512678436], []),
  (0, [1099510579791], []),
  (0, [1099512676427], []),
  (0, [1099512676683], []),
  (11, [], [1099514800454, 1099512716107, 1099513117965, 1099513118539]),
  (0, [1099512676939], []),
  (11, [], [1099508501320, 1099512707960, 1099510793987, 1099510873976]),
  (0, [1099510580559], []),
  (11, [], [1099514796618, 1099510602571, 1099512785665, 1099513380683]),
  (0, [], []),
  (0, [1099510581307], []),
  (0, [1099512677677], []),
  (0, [1099510581275], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512678421], []),
  (0, [1099510580015], []),
  (0, [1099512678453], []),
  (0, [1099512676683], []),
  (0, [1099512676442], []),
  (0, [1099512676954], []),
  (11, [], [1099510601592, 1099508505226, 1099511082253, 1099511082872]),
  (0, [1099510580111], []),
  (11, [], [1099512699226, 1099508509034, 1099512894979, 1099513032538]),
  (0, [], []),
  (0, [1099512678474], []),
  (0, [1099510579868], []),
  (0, [1099510581290], []),
  (0, [1099510579631], []),
  (0, [1099510581258], []),
  (0, [1099512678406], []),
  (0, [1099510579567], []),
  (0, [1099512678438], []),
  (0, [1099510579804], []),
  (0, [1099512678470], []),
  (0, [1099512676954], []),
  (0, [1099512676457], []),
  (0, [1099512676713], []),
  (11, [], [1099514804328, 1099510610281, 1099512776961, 1099513241449]),
  (0, [], []),
  (0, [1099512678489], []),
  (0, [1099512677711], []),
  (0, [1099510581305], []),
  (0, [1099510580527], []),
  (0, [1099510581273], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512678423], []),
  (0, [1099512677165], []),
  (0, [1099512678455], []),
  (0, [1099512676939], []),
  (0, [1099512678487], []),
  (0, [1099512676713], []),
  (0, [1099512676472], []),
  (0, [], []),
  (0, [1099512678504], []),
  (0, [1099512677263], [])]
def cc37 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099512678472], []),
  (0, [1099510579855], []),
  (0, [1099510581288], []),
  (0, [1099510579599], []),
  (0, [1099510581256], []),
  (0, [1099512678408], []),
  (0, [1099510579599], []),
  (0, [1099512678440], []),
  (0, [1099510579855], []),
  (0, [1099512678472], []),
  (0, [1099510580111], []),
  (0, [1099512678504], []),
  (0, [], []),
  (0, [1099510579320], []),
  (0, [1099512676713], []),
  (0, [1099510581335], []),
  (0, [1099512676939], []),
  (0, [1099512678455], []),
  (0, [1099510580013], []),
  (0, [1099512678423], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512678425], []),
  (0, [1099510580527], []),
  (0, [1099512678457], []),
  (0, [1099510580559], []),
  (0, [1099512678489], []),
  (0, [], []),
  (0, [1099512678504], []),
  (0, [1099512676713], []),
  (0, [1099510579305], []),
  (0, [1099512676954], []),
  (0, [1099510581318], []),
  (0, [1099512676956], []),
  (0, [1099512678438], []),
  (0, [1099512676719], []),
  (0, [1099512678406], []),
  (0, [1099512678410], []),
  (0, [1099510579631], []),
  (0, [1099512678442], []),
  (0, [1099510579868], []),
  (0, [1099512678474], []),
  (0, [], []),
  (0, [1099512678489], []),
  (0, [1099512677263], []),
  (0, [1099510581335], []),
  (0, [1099512676954], []),
  (0, [1099510579290], []),
  (0, [1099512676683], []),
  (0, [1099512678453], []),
  (0, [1099512677167], []),
  (0, [1099512678421], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512678427], []),
  (0, [1099512677677], []),
  (0, [1099512678459], []),
  (0, [], []),
  (0, [1099512678474], []),
  (0, [1099512677711], []),
  (0, [1099512678472], []),
  (0, [1099512676939], []),
  (0, [1099510581318], []),
  (0, [1099512676683], []),
  (0, [1099510579275], []),
  (0, [1099512676943], []),
  (0, [1099512678436], []),
  (0, [1099512676687], []),
  (0, [1099512678404], []),
  (0, [1099512678412], []),
  (0, [1099510579663], []),
  (0, [1099512678444], []),
  (0, [], []),
  (0, [1099510581307], []),
  (0, [1099510579868], []),
  (0, [1099510581305], []),
  (0, [1099510579855], []),
  (0, [1099512678455], []),
  (0, [1099512676956], []),
  (0, [1099512678453], []),
  (0, [1099512676943], []),
  (0, [1099512676412], []),
  (0, [1099510579501], []),
  (0, [1099510581267], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512678429], []),
  (0, [], []),
  (0, [1099512678444], []),
  (0, [1099512677677], []),
  (0, [1099510581290], []),
  (0, [1099510580527], []),
  (0, [1099510581288], []),
  (0, [1099510580013], []),
  (0, [1099512678438], []),
  (0, [1099512677167], []),
  (0, [1099512678436], []),
  (0, [1099510579501], []),
  (0, [1099512676397], []),
  (0, [1099510579503], [])]
def cc38 : List (ℕ × List ℕ × List ℕ) := [
  (0, [1099510581250], []),
  (0, [1099512678414], []),
  (0, [], []),
  (0, [1099512678429], []),
  (0, [1099512676815], []),
  (0, [1099510581275], []),
  (0, [1099510579631], []),
  (0, [1099510581273], []),
  (0, [1099510579599], []),
  (0, [1099512678423], []),
  (0, [1099512676719], []),
  (0, [1099512678421], []),
  (0, [1099512676687], []),
  (0, [1099510581267], []),
  (0, [1099510579503], []),
  (0, [1099512676382], []),
  (0, [], []),
  (0, [], []),
  (0, [1099512678414], []),
  (0, [], []),
  (0, [1099512678412], []),
  (0, [], []),
  (0, [1099510581258], []),
  (0, [], []),
  (0, [1099510581256], []),
  (0, [], []),
  (0, [1099512678406], []),
  (0, [], []),
  (0, [1099512678404], []),
  (0, [], []),
  (0, [1099510581250], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])]
def cc39 : List (ℕ × List ℕ × List ℕ) := [
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], []),
  (0, [], [])]
set_option maxRecDepth 100000 in
lemma k0 : run 0 cc0 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k1 : run 95 cc1 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k2 : run 195 cc2 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k3 : run 295 cc3 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k4 : run 302 cc4 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k5 : run 331 cc5 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k6 : run 362 cc6 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k7 : run 390 cc7 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k8 : run 422 cc8 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k9 : run 464 cc9 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k10 : run 542 cc10 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k11 : run 589 cc11 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k12 : run 604 cc12 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k13 : run 654 cc13 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k14 : run 690 cc14 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k15 : run 790 cc15 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k16 : run 811 cc16 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k17 : run 830 cc17 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k18 : run 912 cc18 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k19 : run 1007 cc19 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k20 : run 1061 cc20 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k21 : run 1113 cc21 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k22 : run 1197 cc22 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k23 : run 1297 cc23 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k24 : run 1325 cc24 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k25 : run 1351 cc25 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k26 : run 1420 cc26 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k27 : run 1520 cc27 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k28 : run 1573 cc28 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k29 : run 1610 cc29 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k30 : run 1703 cc30 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k31 : run 1803 cc31 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k32 : run 1835 cc32 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k33 : run 1880 cc33 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k34 : run 1980 cc34 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k35 : run 2074 cc35 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k36 : run 2106 cc36 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k37 : run 2171 cc37 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k38 : run 2271 cc38 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma k39 : run 2371 cc39 = true := by decide +kernel
lemma G_zero (x : ℕ → ℕ → ℕ → ℝ) (hx : ∀ q i j, x q i j = -x q j i)
    (hc : ∀ q < 16, ∀ i < 16, ∀ j < 16, ∀ k < 16, ∀ l < 16,
      D' x q i j k l + D' x i j q k l + D' x j q i k l = 0) : ∀ m < 2385, G' x 0 m = 0 := by
  have h0 : ∀ m < 0, G' x 0 m = 0 := fun m hm => absurd hm (Nat.not_lt_zero m)
  have h1 : ∀ m < 95, G' x 0 m = 0 := of_run x hx hc cc0 0 k0 h0
  have h2 : ∀ m < 195, G' x 0 m = 0 := of_run x hx hc cc1 95 k1 h1
  have h3 : ∀ m < 295, G' x 0 m = 0 := of_run x hx hc cc2 195 k2 h2
  have h4 : ∀ m < 302, G' x 0 m = 0 := of_run x hx hc cc3 295 k3 h3
  have h5 : ∀ m < 331, G' x 0 m = 0 := of_run x hx hc cc4 302 k4 h4
  have h6 : ∀ m < 362, G' x 0 m = 0 := of_run x hx hc cc5 331 k5 h5
  have h7 : ∀ m < 390, G' x 0 m = 0 := of_run x hx hc cc6 362 k6 h6
  have h8 : ∀ m < 422, G' x 0 m = 0 := of_run x hx hc cc7 390 k7 h7
  have h9 : ∀ m < 464, G' x 0 m = 0 := of_run x hx hc cc8 422 k8 h8
  have h10 : ∀ m < 542, G' x 0 m = 0 := of_run x hx hc cc9 464 k9 h9
  have h11 : ∀ m < 589, G' x 0 m = 0 := of_run x hx hc cc10 542 k10 h10
  have h12 : ∀ m < 604, G' x 0 m = 0 := of_run x hx hc cc11 589 k11 h11
  have h13 : ∀ m < 654, G' x 0 m = 0 := of_run x hx hc cc12 604 k12 h12
  have h14 : ∀ m < 690, G' x 0 m = 0 := of_run x hx hc cc13 654 k13 h13
  have h15 : ∀ m < 790, G' x 0 m = 0 := of_run x hx hc cc14 690 k14 h14
  have h16 : ∀ m < 811, G' x 0 m = 0 := of_run x hx hc cc15 790 k15 h15
  have h17 : ∀ m < 830, G' x 0 m = 0 := of_run x hx hc cc16 811 k16 h16
  have h18 : ∀ m < 912, G' x 0 m = 0 := of_run x hx hc cc17 830 k17 h17
  have h19 : ∀ m < 1007, G' x 0 m = 0 := of_run x hx hc cc18 912 k18 h18
  have h20 : ∀ m < 1061, G' x 0 m = 0 := of_run x hx hc cc19 1007 k19 h19
  have h21 : ∀ m < 1113, G' x 0 m = 0 := of_run x hx hc cc20 1061 k20 h20
  have h22 : ∀ m < 1197, G' x 0 m = 0 := of_run x hx hc cc21 1113 k21 h21
  have h23 : ∀ m < 1297, G' x 0 m = 0 := of_run x hx hc cc22 1197 k22 h22
  have h24 : ∀ m < 1325, G' x 0 m = 0 := of_run x hx hc cc23 1297 k23 h23
  have h25 : ∀ m < 1351, G' x 0 m = 0 := of_run x hx hc cc24 1325 k24 h24
  have h26 : ∀ m < 1420, G' x 0 m = 0 := of_run x hx hc cc25 1351 k25 h25
  have h27 : ∀ m < 1520, G' x 0 m = 0 := of_run x hx hc cc26 1420 k26 h26
  have h28 : ∀ m < 1573, G' x 0 m = 0 := of_run x hx hc cc27 1520 k27 h27
  have h29 : ∀ m < 1610, G' x 0 m = 0 := of_run x hx hc cc28 1573 k28 h28
  have h30 : ∀ m < 1703, G' x 0 m = 0 := of_run x hx hc cc29 1610 k29 h29
  have h31 : ∀ m < 1803, G' x 0 m = 0 := of_run x hx hc cc30 1703 k30 h30
  have h32 : ∀ m < 1835, G' x 0 m = 0 := of_run x hx hc cc31 1803 k31 h31
  have h33 : ∀ m < 1880, G' x 0 m = 0 := of_run x hx hc cc32 1835 k32 h32
  have h34 : ∀ m < 1980, G' x 0 m = 0 := of_run x hx hc cc33 1880 k33 h33
  have h35 : ∀ m < 2074, G' x 0 m = 0 := of_run x hx hc cc34 1980 k34 h34
  have h36 : ∀ m < 2106, G' x 0 m = 0 := of_run x hx hc cc35 2074 k35 h35
  have h37 : ∀ m < 2171, G' x 0 m = 0 := of_run x hx hc cc36 2106 k36 h36
  have h38 : ∀ m < 2271, G' x 0 m = 0 := of_run x hx hc cc37 2171 k37 h37
  have h39 : ∀ m < 2371, G' x 0 m = 0 := of_run x hx hc cc38 2271 k38 h38
  have h40 : ∀ m < 2385, G' x 0 m = 0 := of_run x hx hc cc39 2371 k39 h39
  exact h40

/-- The solution of the explicit linear system. -/
lemma expl (x : ℕ → ℕ → ℕ → ℝ) (hx : ∀ q i j, x q i j = -x q j i)
    (hc : ∀ q < 16, ∀ i < 16, ∀ j < 16, ∀ k < 16, ∀ l < 16,
      D' x q i j k l + D' x i j q k l + D' x j q i k l = 0) (q : ℕ) (hq0 : q = 0) (i j k l : ℕ)
    (hi : i < 16) (hj : j < 16) (hk : k < 16) (hl : l < 16) : D' x q i j k l = 0 := by
  have hq : q < 16 := by omega
  have hG : ∀ n < 2385, G' x q n = 0 := by rw [hq0]; exact G_zero x hx hc
  have h9 : ∀ a < 16, si a < 10 := by decide
  have hT : ∀ s < 9, ∀ i < 16, ∀ l < 16, T' x q s i l = sg (si (i ^^^ l)) l *
      (sg (si (i ^^^ l)) q * T' x q s (i ^^^ l ^^^ q) q) := by
    intro s hs i hi l hl
    have hi' : i ^^^ q < 16 := Nat.xor_lt_two_pow (n := 4) hi hq
    have hl' : l ^^^ q < 16 := Nat.xor_lt_two_pow (n := 4) hl hq
    have e4 : i ^^^ q ^^^ (l ^^^ q) = i ^^^ l := by
      rw [Nat.xor_comm l q, ← Nat.xor_assoc, Nat.xor_xor_cancel_right]
    have e5 : i ^^^ q ^^^ q = i := Nat.xor_xor_cancel_right _ _
    have e6 : l ^^^ q ^^^ q = l := Nat.xor_xor_cancel_right _ _
    generalize i ^^^ q = i' at *
    generalize l ^^^ q = l' at *
    have h := hG (s * 256 + i' * 16 + l') (by omega)
    have e1 : (s * 256 + i' * 16 + l') / 256 = s := by omega
    have e2 : (s * 256 + i' * 16 + l') / 16 % 16 = i' := by omega
    have e3 : (s * 256 + i' * 16 + l') % 16 = l' := by omega
    rw [G', if_pos (by omega), e1, e2, e3, e4, e5, e6] at h
    linarith
  have hw : ∀ s < 9, ∀ t < 9, w' x q s t + w' x q t s = 0 := by
    intro s hs t ht
    have h := hG (2304 + s * 9 + t) (by omega)
    have e1 : (2304 + s * 9 + t - 2304) / 9 = s := by omega
    have e2 : (2304 + s * 9 + t - 2304) % 9 = t := by omega
    rw [G', if_neg (by omega), e1, e2] at h
    exact h
  have hav : ∀ a < 16, si a < 9 → av (si a) = a := by decide
  have key : ∀ i < 16, ∀ j < 16, ∀ k < 16, ∀ l < 16, P' x q i l j k + P' x q j k i l = 0 := by
    intro i hi j hj k hk l hl
    have a1 : j ^^^ k < 16 := Nat.xor_lt_two_pow (n := 4) hj hk
    have a2 : i ^^^ l < 16 := Nat.xor_lt_two_pow (n := 4) hi hl
    unfold P'
    have h0 : ∀ m, sg 9 m = 0 := fun _ => rfl
    rcases Nat.lt_succ_iff_lt_or_eq.mp (h9 _ a1) with b1 | b1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (h9 _ a2) with b2 | b2
      · rw [hT _ b1 i hi l hl, hT _ b2 j hj k hk]
        have h := hw _ b1 _ b2
        unfold w' at h
        rw [hav _ a1 b1, hav _ a2 b2] at h
        linear_combination (sg (si (j ^^^ k)) k : ℝ) * (sg (si (i ^^^ l)) l : ℝ) * h
      · rw [hT _ b1 i hi l hl, b2, h0, h0]; push_cast; ring
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (h9 _ a2) with b2 | b2
      · rw [hT _ b2 j hj k hk, b1, h0, h0]; push_cast; ring
      · rw [b1, b2, h0, h0]; push_cast; ring
  unfold D'
  linarith [key i hi j hj k hk l hl, key j hj i hi k hk l hl]


open Matrix
open scoped BigOperators

section words
variable {s0 s1 s2 s3 s4 s5 s6 s7 s8 : Matrix (Fin 16) (Fin 16) ℝ}
  (q0 : s0 * s0 = 1)
    (q1 : s1 * s1 = 1)
    (q2 : s2 * s2 = 1)
    (q3 : s3 * s3 = 1)
    (q4 : s4 * s4 = 1)
    (q5 : s5 * s5 = 1)
    (q6 : s6 * s6 = 1)
    (q7 : s7 * s7 = 1)
    (q8 : s8 * s8 = 1)
    (a10 : s1 * s0 = -(s0 * s1))
    (a20 : s2 * s0 = -(s0 * s2))
    (a21 : s2 * s1 = -(s1 * s2))
    (a30 : s3 * s0 = -(s0 * s3))
    (a31 : s3 * s1 = -(s1 * s3))
    (a32 : s3 * s2 = -(s2 * s3))
    (a40 : s4 * s0 = -(s0 * s4))
    (a41 : s4 * s1 = -(s1 * s4))
    (a42 : s4 * s2 = -(s2 * s4))
    (a43 : s4 * s3 = -(s3 * s4))
    (a50 : s5 * s0 = -(s0 * s5))
    (a51 : s5 * s1 = -(s1 * s5))
    (a52 : s5 * s2 = -(s2 * s5))
    (a53 : s5 * s3 = -(s3 * s5))
    (a54 : s5 * s4 = -(s4 * s5))
    (a60 : s6 * s0 = -(s0 * s6))
    (a61 : s6 * s1 = -(s1 * s6))
    (a62 : s6 * s2 = -(s2 * s6))
    (a63 : s6 * s3 = -(s3 * s6))
    (a64 : s6 * s4 = -(s4 * s6))
    (a65 : s6 * s5 = -(s5 * s6))
    (a70 : s7 * s0 = -(s0 * s7))
    (a71 : s7 * s1 = -(s1 * s7))
    (a72 : s7 * s2 = -(s2 * s7))
    (a73 : s7 * s3 = -(s3 * s7))
    (a74 : s7 * s4 = -(s4 * s7))
    (a75 : s7 * s5 = -(s5 * s7))
    (a76 : s7 * s6 = -(s6 * s7))
    (a80 : s8 * s0 = -(s0 * s8))
    (a81 : s8 * s1 = -(s1 * s8))
    (a82 : s8 * s2 = -(s2 * s8))
    (a83 : s8 * s3 = -(s3 * s8))
    (a84 : s8 * s4 = -(s4 * s8))
    (a85 : s8 * s5 = -(s5 * s8))
    (a86 : s8 * s6 = -(s6 * s8))
    (a87 : s8 * s7 = -(s7 * s8))

/-- One projection step. -/
lemma step (P F : Matrix (Fin 16) (Fin 16) ℝ) (hP : P * P = 1) (hF : F * F = 1) (hPF : P * F = -(F * P))
    (v : Fin 16 → ℝ) (hv : v ≠ 0) : ∃ u, u ≠ 0 ∧ P *ᵥ u = u ∧ ∀ C : Matrix (Fin 16) (Fin 16) ℝ,
      C * P = P * C → C * F = F * C → C *ᵥ v = v → C *ᵥ u = u := by
  by_cases h : v + P *ᵥ v = 0
  · refine ⟨F *ᵥ v, fun h0 => hv ?_, ?_, fun C _ h2 h3 => ?_⟩
    · have := congrArg (fun w => F *ᵥ w) h0
      simpa [Matrix.mulVec_mulVec, hF] using this
    · have h1 : P *ᵥ v = -v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
      rw [Matrix.mulVec_mulVec, hPF, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_neg, neg_neg]
    · rw [Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec, h3]
  · refine ⟨v + P *ᵥ v, h, ?_, fun C h1 _ h3 => ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec, add_comm]
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, h3]

lemma swp {a b : Matrix (Fin 16) (Fin 16) ℝ} (h : a * b = -(b * a)) (X : Matrix (Fin 16) (Fin 16) ℝ) :
    a * (b * X) = -(b * (a * X)) := by rw [← mul_assoc, h, neg_mul, mul_assoc]
lemma sqq {a : Matrix (Fin 16) (Fin 16) ℝ} (h : a * a = 1) (X : Matrix (Fin 16) (Fin 16) ℝ) :
    a * (a * X) = X := by rw [← mul_assoc, h, one_mul]
lemma swv {a b : Matrix (Fin 16) (Fin 16) ℝ} (h : a * b = -(b * a)) (X : Fin 16 → ℝ) :
    a *ᵥ (b *ᵥ X) = -(b *ᵥ (a *ᵥ X)) := by
  rw [Matrix.mulVec_mulVec, h, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
lemma sqv {a : Matrix (Fin 16) (Fin 16) ℝ} (h : a * a = 1) (X : Fin 16 → ℝ) :
    a *ᵥ (a *ᵥ X) = X := by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

include q0 q1 q2 q3 q4 q5 q6 q7 q8 a10 a20 a21 a30 a31 a32 a40 a41 a42 a43 a50 a51 a52 a53 a54 a60 a61 a62 a63 a64 a65 a70 a71 a72 a73 a74 a75 a76 a80 a81 a82 a83 a84 a85 a86 a87

lemma exv : ∃ v : Fin 16 → ℝ, v ≠ 0 ∧ (s0 *ᵥ v = v ∨ s0 *ᵥ v = -v) ∧ (s1 * s2 * s3 * s4) *ᵥ v = v ∧ (s1 * s2 * s5 * s6) *ᵥ v = v ∧ (s1 * s3 * s5 * s7) *ᵥ v = v ∧ (s1 * s2 * s7 * s8) *ᵥ v = v := by
  have P0 : (s1 * s2 * s3 * s4) * (s1 * s2 * s3 * s4) = 1 := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have PF0 : (s1 * s2 * s3 * s4) * s1 = -(s1 * (s1 * s2 * s3 * s4)) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have Z0 : (s1 * s2 * s3 * s4) * s0 = s0 * (s1 * s2 * s3 * s4) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have P1 : (s1 * s2 * s5 * s6) * (s1 * s2 * s5 * s6) = 1 := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have PF1 : (s1 * s2 * s5 * s6) * s5 = -(s5 * (s1 * s2 * s5 * s6)) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have Z1 : (s1 * s2 * s5 * s6) * s0 = s0 * (s1 * s2 * s5 * s6) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have C01 : (s1 * s2 * s3 * s4) * (s1 * s2 * s5 * s6) = (s1 * s2 * s5 * s6) * (s1 * s2 * s3 * s4) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have D01 : (s1 * s2 * s3 * s4) * s5 = s5 * (s1 * s2 * s3 * s4) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have P2 : (s1 * s3 * s5 * s7) * (s1 * s3 * s5 * s7) = 1 := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have PF2 : (s1 * s3 * s5 * s7) * s7 = -(s7 * (s1 * s3 * s5 * s7)) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have Z2 : (s1 * s3 * s5 * s7) * s0 = s0 * (s1 * s3 * s5 * s7) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have C02 : (s1 * s2 * s3 * s4) * (s1 * s3 * s5 * s7) = (s1 * s3 * s5 * s7) * (s1 * s2 * s3 * s4) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have D02 : (s1 * s2 * s3 * s4) * s7 = s7 * (s1 * s2 * s3 * s4) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have C12 : (s1 * s2 * s5 * s6) * (s1 * s3 * s5 * s7) = (s1 * s3 * s5 * s7) * (s1 * s2 * s5 * s6) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have D12 : (s1 * s2 * s5 * s6) * s7 = s7 * (s1 * s2 * s5 * s6) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have P3 : (s1 * s2 * s7 * s8) * (s1 * s2 * s7 * s8) = 1 := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have PF3 : (s1 * s2 * s7 * s8) * s8 = -(s8 * (s1 * s2 * s7 * s8)) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have Z3 : (s1 * s2 * s7 * s8) * s0 = s0 * (s1 * s2 * s7 * s8) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have C03 : (s1 * s2 * s3 * s4) * (s1 * s2 * s7 * s8) = (s1 * s2 * s7 * s8) * (s1 * s2 * s3 * s4) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have D03 : (s1 * s2 * s3 * s4) * s8 = s8 * (s1 * s2 * s3 * s4) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have C13 : (s1 * s2 * s5 * s6) * (s1 * s2 * s7 * s8) = (s1 * s2 * s7 * s8) * (s1 * s2 * s5 * s6) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have D13 : (s1 * s2 * s5 * s6) * s8 = s8 * (s1 * s2 * s5 * s6) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have C23 : (s1 * s3 * s5 * s7) * (s1 * s2 * s7 * s8) = (s1 * s2 * s7 * s8) * (s1 * s3 * s5 * s7) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have D23 : (s1 * s3 * s5 * s7) * s8 = s8 * (s1 * s3 * s5 * s7) := by simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, q0, sqq q0, q1, sqq q1, q2, sqq q2, q3, sqq q3, q4, sqq q4, q5, sqq q5, q6, sqq q6, q7, sqq q7, q8, sqq q8, a10, swp a10, a20, swp a20, a21, swp a21, a30, swp a30, a31, swp a31, a32, swp a32, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65, a70, swp a70, a71, swp a71, a72, swp a72, a73, swp a73, a74, swp a74, a75, swp a75, a76, swp a76, a80, swp a80, a81, swp a81, a82, swp a82, a83, swp a83, a84, swp a84, a85, swp a85, a86, swp a86, a87, swp a87]
  have hv : (Pi.single 0 1 : Fin 16 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  obtain ⟨v0, n0, e00, k0⟩ := step (s1 * s2 * s3 * s4) s1 P0 q1 PF0 _ hv
  obtain ⟨v1, n1, e11, k1⟩ := step (s1 * s2 * s5 * s6) s5 P1 q5 PF1 _ n0
  have e01 := k1 _ C01 D01 e00
  obtain ⟨v2, n2, e22, k2⟩ := step (s1 * s3 * s5 * s7) s7 P2 q7 PF2 _ n1
  have e02 := k2 _ C02 D02 e01
  have e12 := k2 _ C12 D12 e11
  obtain ⟨v3, n3, e33, k3⟩ := step (s1 * s2 * s7 * s8) s8 P3 q8 PF3 _ n2
  have e03 := k3 _ C03 D03 e02
  have e13 := k3 _ C13 D13 e12
  have e23 := k3 _ C23 D23 e22
  by_cases h : v3 + s0 *ᵥ v3 = 0
  · refine ⟨v3, n3, Or.inr ?_, e03, e13, e23, e33⟩
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
  · refine ⟨v3 + s0 *ᵥ v3, h, Or.inl ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_add, sqv q0, add_comm]
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Z0, ← Matrix.mulVec_mulVec v3 s0, e03]
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Z1, ← Matrix.mulVec_mulVec v3 s0, e13]
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Z2, ← Matrix.mulVec_mulVec v3 s0, e23]
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Z3, ← Matrix.mulVec_mulVec v3 s0, e33]

variable {v : Fin 16 → ℝ} (h0 : s0 *ᵥ v = v) (h1234 : s1 *ᵥ (s2 *ᵥ (s3 *ᵥ (s4 *ᵥ v))) = v) (h1256 : s1 *ᵥ (s2 *ᵥ (s5 *ᵥ (s6 *ᵥ v))) = v) (h1357 : s1 *ᵥ (s3 *ᵥ (s5 *ᵥ (s7 *ᵥ v))) = v) (h1278 : s1 *ᵥ (s2 *ᵥ (s7 *ᵥ (s8 *ᵥ v))) = v)
include h0 h1234 h1256 h1357 h1278

lemma rels : s0 *ᵥ (v) = v ∧
    s0 *ᵥ (s1 *ᵥ v) = -(s1 *ᵥ v) ∧
    s0 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = s1 *ᵥ (s2 *ᵥ v) ∧
    s0 *ᵥ (s2 *ᵥ v) = -(s2 *ᵥ v) ∧
    s0 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = s1 *ᵥ (s3 *ᵥ v) ∧
    s0 *ᵥ (s3 *ᵥ v) = -(s3 *ᵥ v) ∧
    s0 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = s1 *ᵥ (s4 *ᵥ v) ∧
    s0 *ᵥ (s4 *ᵥ v) = -(s4 *ᵥ v) ∧
    s0 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = s1 *ᵥ (s5 *ᵥ v) ∧
    s0 *ᵥ (s5 *ᵥ v) = -(s5 *ᵥ v) ∧
    s0 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = s1 *ᵥ (s6 *ᵥ v) ∧
    s0 *ᵥ (s6 *ᵥ v) = -(s6 *ᵥ v) ∧
    s0 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = s1 *ᵥ (s7 *ᵥ v) ∧
    s0 *ᵥ (s7 *ᵥ v) = -(s7 *ᵥ v) ∧
    s0 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = s1 *ᵥ (s8 *ᵥ v) ∧
    s0 *ᵥ (s8 *ᵥ v) = -(s8 *ᵥ v) ∧
    s1 *ᵥ (v) = s1 *ᵥ v ∧
    s1 *ᵥ (s1 *ᵥ v) = v ∧
    s1 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = s2 *ᵥ v ∧
    s1 *ᵥ (s2 *ᵥ v) = s1 *ᵥ (s2 *ᵥ v) ∧
    s1 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = s3 *ᵥ v ∧
    s1 *ᵥ (s3 *ᵥ v) = s1 *ᵥ (s3 *ᵥ v) ∧
    s1 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = s4 *ᵥ v ∧
    s1 *ᵥ (s4 *ᵥ v) = s1 *ᵥ (s4 *ᵥ v) ∧
    s1 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = s5 *ᵥ v ∧
    s1 *ᵥ (s5 *ᵥ v) = s1 *ᵥ (s5 *ᵥ v) ∧
    s1 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = s6 *ᵥ v ∧
    s1 *ᵥ (s6 *ᵥ v) = s1 *ᵥ (s6 *ᵥ v) ∧
    s1 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = s7 *ᵥ v ∧
    s1 *ᵥ (s7 *ᵥ v) = s1 *ᵥ (s7 *ᵥ v) ∧
    s1 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = s8 *ᵥ v ∧
    s1 *ᵥ (s8 *ᵥ v) = s1 *ᵥ (s8 *ᵥ v) ∧
    s2 *ᵥ (v) = s2 *ᵥ v ∧
    s2 *ᵥ (s1 *ᵥ v) = -(s1 *ᵥ (s2 *ᵥ v)) ∧
    s2 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = -(s1 *ᵥ v) ∧
    s2 *ᵥ (s2 *ᵥ v) = v ∧
    s2 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = s4 *ᵥ v ∧
    s2 *ᵥ (s3 *ᵥ v) = -(s1 *ᵥ (s4 *ᵥ v)) ∧
    s2 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = -(s3 *ᵥ v) ∧
    s2 *ᵥ (s4 *ᵥ v) = s1 *ᵥ (s3 *ᵥ v) ∧
    s2 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = s6 *ᵥ v ∧
    s2 *ᵥ (s5 *ᵥ v) = -(s1 *ᵥ (s6 *ᵥ v)) ∧
    s2 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = -(s5 *ᵥ v) ∧
    s2 *ᵥ (s6 *ᵥ v) = s1 *ᵥ (s5 *ᵥ v) ∧
    s2 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = s8 *ᵥ v ∧
    s2 *ᵥ (s7 *ᵥ v) = -(s1 *ᵥ (s8 *ᵥ v)) ∧
    s2 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = -(s7 *ᵥ v) ∧
    s2 *ᵥ (s8 *ᵥ v) = s1 *ᵥ (s7 *ᵥ v) ∧
    s3 *ᵥ (v) = s3 *ᵥ v ∧
    s3 *ᵥ (s1 *ᵥ v) = -(s1 *ᵥ (s3 *ᵥ v)) ∧
    s3 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = -(s4 *ᵥ v) ∧
    s3 *ᵥ (s2 *ᵥ v) = s1 *ᵥ (s4 *ᵥ v) ∧
    s3 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = -(s1 *ᵥ v) ∧
    s3 *ᵥ (s3 *ᵥ v) = v ∧
    s3 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = s2 *ᵥ v ∧
    s3 *ᵥ (s4 *ᵥ v) = -(s1 *ᵥ (s2 *ᵥ v)) ∧
    s3 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = s7 *ᵥ v ∧
    s3 *ᵥ (s5 *ᵥ v) = -(s1 *ᵥ (s7 *ᵥ v)) ∧
    s3 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = -(s8 *ᵥ v) ∧
    s3 *ᵥ (s6 *ᵥ v) = s1 *ᵥ (s8 *ᵥ v) ∧
    s3 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = -(s5 *ᵥ v) ∧
    s3 *ᵥ (s7 *ᵥ v) = s1 *ᵥ (s5 *ᵥ v) ∧
    s3 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = s6 *ᵥ v ∧
    s3 *ᵥ (s8 *ᵥ v) = -(s1 *ᵥ (s6 *ᵥ v)) ∧
    s4 *ᵥ (v) = s4 *ᵥ v ∧
    s4 *ᵥ (s1 *ᵥ v) = -(s1 *ᵥ (s4 *ᵥ v)) ∧
    s4 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = s3 *ᵥ v ∧
    s4 *ᵥ (s2 *ᵥ v) = -(s1 *ᵥ (s3 *ᵥ v)) ∧
    s4 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = -(s2 *ᵥ v) ∧
    s4 *ᵥ (s3 *ᵥ v) = s1 *ᵥ (s2 *ᵥ v) ∧
    s4 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = -(s1 *ᵥ v) ∧
    s4 *ᵥ (s4 *ᵥ v) = v ∧
    s4 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = -(s8 *ᵥ v) ∧
    s4 *ᵥ (s5 *ᵥ v) = s1 *ᵥ (s8 *ᵥ v) ∧
    s4 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = -(s7 *ᵥ v) ∧
    s4 *ᵥ (s6 *ᵥ v) = s1 *ᵥ (s7 *ᵥ v) ∧
    s4 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = s6 *ᵥ v ∧
    s4 *ᵥ (s7 *ᵥ v) = -(s1 *ᵥ (s6 *ᵥ v)) ∧
    s4 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = s5 *ᵥ v ∧
    s4 *ᵥ (s8 *ᵥ v) = -(s1 *ᵥ (s5 *ᵥ v)) ∧
    s5 *ᵥ (v) = s5 *ᵥ v ∧
    s5 *ᵥ (s1 *ᵥ v) = -(s1 *ᵥ (s5 *ᵥ v)) ∧
    s5 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = -(s6 *ᵥ v) ∧
    s5 *ᵥ (s2 *ᵥ v) = s1 *ᵥ (s6 *ᵥ v) ∧
    s5 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = -(s7 *ᵥ v) ∧
    s5 *ᵥ (s3 *ᵥ v) = s1 *ᵥ (s7 *ᵥ v) ∧
    s5 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = s8 *ᵥ v ∧
    s5 *ᵥ (s4 *ᵥ v) = -(s1 *ᵥ (s8 *ᵥ v)) ∧
    s5 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = -(s1 *ᵥ v) ∧
    s5 *ᵥ (s5 *ᵥ v) = v ∧
    s5 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = s2 *ᵥ v ∧
    s5 *ᵥ (s6 *ᵥ v) = -(s1 *ᵥ (s2 *ᵥ v)) ∧
    s5 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = s3 *ᵥ v ∧
    s5 *ᵥ (s7 *ᵥ v) = -(s1 *ᵥ (s3 *ᵥ v)) ∧
    s5 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = -(s4 *ᵥ v) ∧
    s5 *ᵥ (s8 *ᵥ v) = s1 *ᵥ (s4 *ᵥ v) ∧
    s6 *ᵥ (v) = s6 *ᵥ v ∧
    s6 *ᵥ (s1 *ᵥ v) = -(s1 *ᵥ (s6 *ᵥ v)) ∧
    s6 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = s5 *ᵥ v ∧
    s6 *ᵥ (s2 *ᵥ v) = -(s1 *ᵥ (s5 *ᵥ v)) ∧
    s6 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = s8 *ᵥ v ∧
    s6 *ᵥ (s3 *ᵥ v) = -(s1 *ᵥ (s8 *ᵥ v)) ∧
    s6 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = s7 *ᵥ v ∧
    s6 *ᵥ (s4 *ᵥ v) = -(s1 *ᵥ (s7 *ᵥ v)) ∧
    s6 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = -(s2 *ᵥ v) ∧
    s6 *ᵥ (s5 *ᵥ v) = s1 *ᵥ (s2 *ᵥ v) ∧
    s6 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = -(s1 *ᵥ v) ∧
    s6 *ᵥ (s6 *ᵥ v) = v ∧
    s6 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = -(s4 *ᵥ v) ∧
    s6 *ᵥ (s7 *ᵥ v) = s1 *ᵥ (s4 *ᵥ v) ∧
    s6 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = -(s3 *ᵥ v) ∧
    s6 *ᵥ (s8 *ᵥ v) = s1 *ᵥ (s3 *ᵥ v) ∧
    s7 *ᵥ (v) = s7 *ᵥ v ∧
    s7 *ᵥ (s1 *ᵥ v) = -(s1 *ᵥ (s7 *ᵥ v)) ∧
    s7 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = -(s8 *ᵥ v) ∧
    s7 *ᵥ (s2 *ᵥ v) = s1 *ᵥ (s8 *ᵥ v) ∧
    s7 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = s5 *ᵥ v ∧
    s7 *ᵥ (s3 *ᵥ v) = -(s1 *ᵥ (s5 *ᵥ v)) ∧
    s7 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = -(s6 *ᵥ v) ∧
    s7 *ᵥ (s4 *ᵥ v) = s1 *ᵥ (s6 *ᵥ v) ∧
    s7 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = -(s3 *ᵥ v) ∧
    s7 *ᵥ (s5 *ᵥ v) = s1 *ᵥ (s3 *ᵥ v) ∧
    s7 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = s4 *ᵥ v ∧
    s7 *ᵥ (s6 *ᵥ v) = -(s1 *ᵥ (s4 *ᵥ v)) ∧
    s7 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = -(s1 *ᵥ v) ∧
    s7 *ᵥ (s7 *ᵥ v) = v ∧
    s7 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = s2 *ᵥ v ∧
    s7 *ᵥ (s8 *ᵥ v) = -(s1 *ᵥ (s2 *ᵥ v)) ∧
    s8 *ᵥ (v) = s8 *ᵥ v ∧
    s8 *ᵥ (s1 *ᵥ v) = -(s1 *ᵥ (s8 *ᵥ v)) ∧
    s8 *ᵥ (s1 *ᵥ (s2 *ᵥ v)) = s7 *ᵥ v ∧
    s8 *ᵥ (s2 *ᵥ v) = -(s1 *ᵥ (s7 *ᵥ v)) ∧
    s8 *ᵥ (s1 *ᵥ (s3 *ᵥ v)) = -(s6 *ᵥ v) ∧
    s8 *ᵥ (s3 *ᵥ v) = s1 *ᵥ (s6 *ᵥ v) ∧
    s8 *ᵥ (s1 *ᵥ (s4 *ᵥ v)) = -(s5 *ᵥ v) ∧
    s8 *ᵥ (s4 *ᵥ v) = s1 *ᵥ (s5 *ᵥ v) ∧
    s8 *ᵥ (s1 *ᵥ (s5 *ᵥ v)) = s4 *ᵥ v ∧
    s8 *ᵥ (s5 *ᵥ v) = -(s1 *ᵥ (s4 *ᵥ v)) ∧
    s8 *ᵥ (s1 *ᵥ (s6 *ᵥ v)) = s3 *ᵥ v ∧
    s8 *ᵥ (s6 *ᵥ v) = -(s1 *ᵥ (s3 *ᵥ v)) ∧
    s8 *ᵥ (s1 *ᵥ (s7 *ᵥ v)) = -(s2 *ᵥ v) ∧
    s8 *ᵥ (s7 *ᵥ v) = s1 *ᵥ (s2 *ᵥ v) ∧
    s8 *ᵥ (s1 *ᵥ (s8 *ᵥ v)) = -(s1 *ᵥ v) ∧
    s8 *ᵥ (s8 *ᵥ v) = v := by
  have h3456 : s3 *ᵥ (s4 *ᵥ (s5 *ᵥ (s6 *ᵥ v))) = -(v) := by
    have t : s1 *ᵥ (s2 *ᵥ (s3 *ᵥ (s4 *ᵥ (s1 *ᵥ (s2 *ᵥ (s5 *ᵥ (s6 *ᵥ v))))))) = v := by simp only [h1256, h1234, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h2457 : s2 *ᵥ (s4 *ᵥ (s5 *ᵥ (s7 *ᵥ v))) = v := by
    have t : s1 *ᵥ (s2 *ᵥ (s3 *ᵥ (s4 *ᵥ (s1 *ᵥ (s3 *ᵥ (s5 *ᵥ (s7 *ᵥ v))))))) = v := by simp only [h1357, h1234, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h3478 : s3 *ᵥ (s4 *ᵥ (s7 *ᵥ (s8 *ᵥ v))) = -(v) := by
    have t : s1 *ᵥ (s2 *ᵥ (s3 *ᵥ (s4 *ᵥ (s1 *ᵥ (s2 *ᵥ (s7 *ᵥ (s8 *ᵥ v))))))) = v := by simp only [h1278, h1234, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h2367 : s2 *ᵥ (s3 *ᵥ (s6 *ᵥ (s7 *ᵥ v))) = v := by
    have t : s1 *ᵥ (s2 *ᵥ (s5 *ᵥ (s6 *ᵥ (s1 *ᵥ (s3 *ᵥ (s5 *ᵥ (s7 *ᵥ v))))))) = v := by simp only [h1357, h1256, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h5678 : s5 *ᵥ (s6 *ᵥ (s7 *ᵥ (s8 *ᵥ v))) = -(v) := by
    have t : s1 *ᵥ (s2 *ᵥ (s5 *ᵥ (s6 *ᵥ (s1 *ᵥ (s2 *ᵥ (s7 *ᵥ (s8 *ᵥ v))))))) = v := by simp only [h1278, h1256, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h2358 : s2 *ᵥ (s3 *ᵥ (s5 *ᵥ (s8 *ᵥ v))) = v := by
    have t : s1 *ᵥ (s3 *ᵥ (s5 *ᵥ (s7 *ᵥ (s1 *ᵥ (s2 *ᵥ (s7 *ᵥ (s8 *ᵥ v))))))) = v := by simp only [h1278, h1357, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h1467 : s1 *ᵥ (s4 *ᵥ (s6 *ᵥ (s7 *ᵥ v))) = -(v) := by
    have t : s1 *ᵥ (s2 *ᵥ (s3 *ᵥ (s4 *ᵥ (s2 *ᵥ (s3 *ᵥ (s6 *ᵥ (s7 *ᵥ v))))))) = v := by simp only [h2367, h1234, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h1458 : s1 *ᵥ (s4 *ᵥ (s5 *ᵥ (s8 *ᵥ v))) = -(v) := by
    have t : s1 *ᵥ (s2 *ᵥ (s3 *ᵥ (s4 *ᵥ (s2 *ᵥ (s3 *ᵥ (s5 *ᵥ (s8 *ᵥ v))))))) = v := by simp only [h2358, h1234, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h1368 : s1 *ᵥ (s3 *ᵥ (s6 *ᵥ (s8 *ᵥ v))) = -(v) := by
    have t : s1 *ᵥ (s2 *ᵥ (s5 *ᵥ (s6 *ᵥ (s2 *ᵥ (s3 *ᵥ (s5 *ᵥ (s8 *ᵥ v))))))) = v := by simp only [h2358, h1256, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have h2468 : s2 *ᵥ (s4 *ᵥ (s6 *ᵥ (s8 *ᵥ v))) = -(v) := by
    have t : s3 *ᵥ (s4 *ᵥ (s5 *ᵥ (s6 *ᵥ (s2 *ᵥ (s3 *ᵥ (s5 *ᵥ (s8 *ᵥ v))))))) = -(v) := by simp only [h2358, h3456, Matrix.mulVec_neg, neg_neg]
    have t2 := t
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r34 : s3 *ᵥ (s4 *ᵥ v) = -(s1 *ᵥ (s2 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s2 *ᵥ w)) h1234
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r24 : s2 *ᵥ (s4 *ᵥ v) = s1 *ᵥ (s3 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s3 *ᵥ w)) h1234
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r23 : s2 *ᵥ (s3 *ᵥ v) = -(s1 *ᵥ (s4 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s4 *ᵥ w)) h1234
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r56 : s5 *ᵥ (s6 *ᵥ v) = -(s1 *ᵥ (s2 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s2 *ᵥ w)) h1256
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r26 : s2 *ᵥ (s6 *ᵥ v) = s1 *ᵥ (s5 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s5 *ᵥ w)) h1256
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r25 : s2 *ᵥ (s5 *ᵥ v) = -(s1 *ᵥ (s6 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s6 *ᵥ w)) h1256
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r57 : s5 *ᵥ (s7 *ᵥ v) = -(s1 *ᵥ (s3 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s3 *ᵥ w)) h1357
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r37 : s3 *ᵥ (s7 *ᵥ v) = s1 *ᵥ (s5 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s5 *ᵥ w)) h1357
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r35 : s3 *ᵥ (s5 *ᵥ v) = -(s1 *ᵥ (s7 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s7 *ᵥ w)) h1357
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r78 : s7 *ᵥ (s8 *ᵥ v) = -(s1 *ᵥ (s2 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s2 *ᵥ w)) h1278
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r28 : s2 *ᵥ (s8 *ᵥ v) = s1 *ᵥ (s7 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s7 *ᵥ w)) h1278
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r27 : s2 *ᵥ (s7 *ᵥ v) = -(s1 *ᵥ (s8 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s8 *ᵥ w)) h1278
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r67 : s6 *ᵥ (s7 *ᵥ v) = s1 *ᵥ (s4 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s4 *ᵥ w)) h1467
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r47 : s4 *ᵥ (s7 *ᵥ v) = -(s1 *ᵥ (s6 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s6 *ᵥ w)) h1467
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r46 : s4 *ᵥ (s6 *ᵥ v) = s1 *ᵥ (s7 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s7 *ᵥ w)) h1467
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r58 : s5 *ᵥ (s8 *ᵥ v) = s1 *ᵥ (s4 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s4 *ᵥ w)) h1458
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r48 : s4 *ᵥ (s8 *ᵥ v) = -(s1 *ᵥ (s5 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s5 *ᵥ w)) h1458
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r45 : s4 *ᵥ (s5 *ᵥ v) = s1 *ᵥ (s8 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s8 *ᵥ w)) h1458
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r68 : s6 *ᵥ (s8 *ᵥ v) = s1 *ᵥ (s3 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s3 *ᵥ w)) h1368
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r38 : s3 *ᵥ (s8 *ᵥ v) = -(s1 *ᵥ (s6 *ᵥ v)) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s6 *ᵥ w)) h1368
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have r36 : s3 *ᵥ (s6 *ᵥ v) = s1 *ᵥ (s8 *ᵥ v) := by
    have t2 := congrArg (fun w => s1 *ᵥ (s8 *ᵥ w)) h1368
    try simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a10, swv a20, swv a21, swv a30, swv a31, swv a32, swv a40, swv a41, swv a42, swv a43, swv a50, swv a51, swv a52, swv a53, swv a54, swv a60, swv a61, swv a62, swv a63, swv a64, swv a65, swv a70, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a80, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87] at t2
    have t3 := congrArg (fun w => -w) t2
    try simp only [neg_neg] at t3
    first | exact t2 | exact t3
  have b1 : s0 * s1 = -(s1 * s0) := by rw [a10, neg_neg]
  have b2 : s0 * s2 = -(s2 * s0) := by rw [a20, neg_neg]
  have b3 : s0 * s3 = -(s3 * s0) := by rw [a30, neg_neg]
  have b4 : s0 * s4 = -(s4 * s0) := by rw [a40, neg_neg]
  have b5 : s0 * s5 = -(s5 * s0) := by rw [a50, neg_neg]
  have b6 : s0 * s6 = -(s6 * s0) := by rw [a60, neg_neg]
  have b7 : s0 * s7 = -(s7 * s0) := by rw [a70, neg_neg]
  have b8 : s0 * s8 = -(s8 * s0) := by rw [a80, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | rfl | simp only [Matrix.mulVec_neg, neg_neg, sqv q0, sqv q1, sqv q2, sqv q3, sqv q4, sqv q5, sqv q6, sqv q7, sqv q8, swv a21, swv a31, swv a32, swv a41, swv a42, swv a43, swv a51, swv a52, swv a53, swv a54, swv a61, swv a62, swv a63, swv a64, swv a65, swv a71, swv a72, swv a73, swv a74, swv a75, swv a76, swv a81, swv a82, swv a83, swv a84, swv a85, swv a86, swv a87, swv b1, swv b2, swv b3, swv b4, swv b5, swv b6, swv b7, swv b8, h0, r34, r24, r23, r56, r26, r25, r57, r37, r35, r78, r28, r27, r67, r47, r46, r58, r48, r45, r68, r38, r36]
end words
section fin
open Matrix

/-- Action of a skew matrix on one bivector square. -/
lemma act_phi (X A : Matrix (Fin 16) (Fin 16) ℝ) (hA : Aᵀ = -A) (i j k l : Fin 16) :
    ∑ p, (A p i * (X p l * X j k - X j l * X p k) + A p j * (X i l * X p k - X p l * X i k) +
      A p k * (X i l * X j p - X j l * X i p) + A p l * (X i p * X j k - X j p * X i k)) =
    (X * A - A * X) i l * X j k + X i l * (X * A - A * X) j k -
      (X * A - A * X) j l * X i k - X j l * (X * A - A * X) i k := by
  have hs : ∀ i p, A i p = -A p i := fun i p => by
    have := congrFun (congrFun hA p) i
    simpa [Matrix.transpose_apply] using this
  have h1 : ∀ i l, (X * A - A * X) i l = ∑ p, (X i p * A p l + A p i * X p l) := by
    intro i l
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hs i p]; ring
  simp only [h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

def bil (X : Matrix (Fin 16) (Fin 16) ℝ) (x w : Fin 16 → ℝ) : ℝ := x ⬝ᵥ (X *ᵥ w)

lemma bil_eq (X : Matrix (Fin 16) (Fin 16) ℝ) (x w : Fin 16 → ℝ) :
    bil X x w = ∑ i, x i * ∑ l, X i l * w l := rfl

def N4 (F : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (x y z w : Fin 16 → ℝ) : ℝ :=
  ∑ i, x i * ∑ j, y j * ∑ k, z k * ∑ l, w l * F i j k l

lemma N4_a (X Y : Matrix (Fin 16) (Fin 16) ℝ) (x y z w : Fin 16 → ℝ) :
    N4 (fun i j k l => X i l * Y j k) x y z w = bil X x w * bil Y y z := by
  rw [N4, bil_eq, bil_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Finset.mul_sum (s := Finset.univ) (a := ∑ l, X i l * w l)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, Finset.mul_sum (s := Finset.univ) (a := ∑ l, X i l * w l)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma N4_b (X Y : Matrix (Fin 16) (Fin 16) ℝ) (x y z w : Fin 16 → ℝ) :
    N4 (fun i j k l => X j l * Y i k) x y z w = bil X y w * bil Y x z := by
  rw [mul_comm, N4, bil_eq, bil_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, Finset.mul_sum (s := Finset.univ) (a := ∑ l, Y i l * z l)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma N4_add (F G : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (x y z w : Fin 16 → ℝ) :
    N4 (fun i j k l => F i j k l + G i j k l) x y z w = N4 F x y z w + N4 G x y z w := by
  simp only [N4, mul_add, Finset.sum_add_distrib]

lemma N4_smul (c : ℝ) (F : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (x y z w : Fin 16 → ℝ) :
    N4 (fun i j k l => c * F i j k l) x y z w = c * N4 F x y z w := by
  simp only [N4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma N4_sum {ι : Type} (t : Finset ι) (F : ι → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)
    (x y z w : Fin 16 → ℝ) :
    N4 (fun i j k l => ∑ s ∈ t, F s i j k l) x y z w = ∑ s ∈ t, N4 (F s) x y z w := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [N4]
  | insert a t ha ih => simp only [Finset.sum_insert ha, N4_add, ih]

lemma cyc3 (G : Fin 16 → Fin 16 → Fin 16 → ℝ) (h : ∀ p i j, G p i j + G i j p + G j p i = 0)
    (a x y : Fin 16 → ℝ) :
    (∑ p, a p * ∑ i, x i * ∑ j, y j * G p i j) + (∑ p, x p * ∑ i, y i * ∑ j, a j * G p i j) +
      (∑ p, y p * ∑ i, a i * ∑ j, x j * G p i j) = 0 := by
  have h2 : (∑ p, x p * ∑ i, y i * ∑ j, a j * G p i j) =
      ∑ p, ∑ i, ∑ j, a p * (x i * (y j * G i j p)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : (∑ p, y p * ∑ i, a i * ∑ j, x j * G p i j) =
      ∑ p, ∑ i, ∑ j, a p * (x i * (y j * G j p i)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, h3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  linear_combination a p * x i * y j * h p i j

/-- An orthogonal system of sixteen vectors separates vectors. -/
lemma sep (e : ℕ → Fin 16 → ℝ) (N : ℝ) (hN : N ≠ 0)
    (he : ∀ i < 16, ∀ j < 16, e i ⬝ᵥ e j = if i = j then N else 0) (f : Fin 16 → ℝ)
    (hf : ∀ q < 16, ∑ p, e q p * f p = 0) : f = 0 := by
  let Q : Matrix (Fin 16) (Fin 16) ℝ := fun q p => e q p
  have h1 : Q * (N⁻¹ • Qᵀ) = 1 := by
    ext i j
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]
    have h := he i i.2 j j.2
    rw [dotProduct] at h
    change N⁻¹ * (∑ p, e i p * e j p) = _
    rw [h, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [hN]
    · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp [hij, this]
  have h2 : (N⁻¹ • Qᵀ) * Q = 1 := mul_eq_one_comm.mp h1
  have h3 : Q *ᵥ f = 0 := by
    ext q
    exact hf q q.2
  calc f = ((N⁻¹ • Qᵀ) * Q) *ᵥ f := by rw [h2, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]

lemma sg_sq : ∀ s < 9, ∀ j < 16, sg s j * sg s j = 1 := by decide
lemma sg_sym : ∀ s < 9, ∀ j < 16, sg s (j ^^^ av s) = sg s j := by decide
lemma xor_lt : ∀ s < 9, ∀ j < 16, j ^^^ av s < 16 := by decide
lemma pick_iff : ∀ s < 9, ∀ j < 16, ∀ k < 16, (j = k ^^^ av s ↔ s = si (j ^^^ k)) := by decide
lemma si_le : ∀ a < 16, si a < 10 := by decide

/-- Orthogonality from the signed permutation action. -/
lemma gram (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (hS : ∀ s, (S s)ᵀ = S s) (hq : ∀ s, S s * S s = 1)
    (e : ℕ → Fin 16 → ℝ) (hr : ∀ (s : Fin 9), ∀ j < 16, S s *ᵥ e j = (sg s j : ℝ) • e (j ^^^ av s)) :
    ∀ i < 16, ∀ j < 16, e i ⬝ᵥ e j = if i = j then e 0 ⬝ᵥ e 0 else 0 := by
  have h1 : ∀ s < 9, ∀ i < 16, ∀ j < 16, e i ⬝ᵥ e j =
      ((sg s i * sg s j : ℤ) : ℝ) * (e (i ^^^ av s) ⬝ᵥ e (j ^^^ av s)) := by
    intro s hs i hi j hj
    have h : (S ⟨s, hs⟩ *ᵥ e i) ⬝ᵥ (S ⟨s, hs⟩ *ᵥ e j) = e i ⬝ᵥ e j := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hS, hq, Matrix.vecMul_one]
    rw [← h, hr _ i hi, hr _ j hj, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have d : ∀ i < 16, ∀ j < 16, i ≠ j → (sg 0 i * sg 0 j = -1 ∧ i ^^^ av 0 = i ∧ j ^^^ av 0 = j) ∨
      ∃ u < 9, i ^^^ av 1 ^^^ av u = j ∧ j ^^^ av 1 ^^^ av u = i ∧
        sg 1 i * sg 1 j * (sg u (i ^^^ av 1) * sg u (j ^^^ av 1)) = -1 := by decide
  have d0 : ∀ i < 16, i = 0 ∨ (∃ u < 9, i ^^^ av u = 0) ∨ ∃ u < 9, i ^^^ av 1 ^^^ av u = 0 := by decide
  have sq : ∀ s < 9, ∀ i < 16, e i ⬝ᵥ e i = e (i ^^^ av s) ⬝ᵥ e (i ^^^ av s) := by
    intro s hs i hi
    rw [h1 s hs i hi i hi, sg_sq s hs i hi]; simp
  intro i hi j hj
  split_ifs with hij
  · subst hij
    rcases d0 i hi with rfl | ⟨u, hu, h⟩ | ⟨u, hu, h⟩
    · rfl
    · rw [sq u hu i hi, h]
    · rw [sq 1 (by norm_num) i hi, sq u hu _ (xor_lt 1 (by norm_num) i hi), h]
  · rcases d i hi j hj hij with ⟨a, b, c⟩ | ⟨u, hu, a, b, c⟩
    · have := h1 0 (by norm_num) i hi j hj
      rw [a, b, c] at this
      push_cast at this; linarith
    · have h2 := h1 1 (by norm_num) i hi j hj
      rw [h1 u hu _ (xor_lt 1 (by norm_num) i hi) _ (xor_lt 1 (by norm_num) j hj), a, b, ← mul_assoc,
        ← Int.cast_mul, c, dotProduct_comm (e j)] at h2
      push_cast at h2; linarith

/-- The algebraic statement from a standard basis. -/
lemma core0 (b : ℝ) (hb : b ≠ 0) (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (hS : ∀ s, (S s)ᵀ = S s)
    (hq : ∀ s, S s * S s = 1) (A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ) (hA : ∀ q, (A q)ᵀ = -A q)
    (D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)
    (hD : ∀ q i j k l, D q i j k l = b * ∑ s, ((S s * A q - A q * S s) i l * S s j k +
      S s i l * (S s * A q - A q * S s) j k - (S s * A q - A q * S s) j l * S s i k -
      S s j l * (S s * A q - A q * S s) i k))
    (hc : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0)
    (e : ℕ → Fin 16 → ℝ) (he0 : e 0 ≠ 0)
    (hr : ∀ (s : Fin 9), ∀ j < 16, S s *ᵥ e j = (sg s j : ℝ) • e (j ^^^ av s)) :
    ∀ i j k l, ∑ p, e 0 p * D p i j k l = 0 := by
  have hg := gram S hS hq e hr
  set N := e 0 ⬝ᵥ e 0 with hNd
  have hN : N ≠ 0 := fun h => he0 (dotProduct_self_eq_zero.mp h)
  let x : ℕ → ℕ → ℕ → ℝ := fun q i j => ∑ p, e q p * bil (A p) (e i) (e j)
  have hsk : ∀ p u v, bil (A p) u v = -bil (A p) v u := by
    intro p u v
    unfold bil
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec, neg_dotProduct,
      dotProduct_comm]
  have hx : ∀ q i j, x q i j = -x q j i := by
    intro q i j
    change (∑ p, _) = -∑ p, _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsk p (e i) (e j)]; ring
  have hSb : ∀ (s : Fin 9), ∀ i < 16, ∀ l < 16, bil (S s) (e i) (e l) =
      if (s : ℕ) = si (i ^^^ l) then sg s l * N else 0 := by
    intro s i hi l hl
    unfold bil
    rw [hr s l hl, dotProduct_smul, hg i hi _ (xor_lt s s.2 l hl), smul_eq_mul]
    simp only [pick_iff s s.2 i hi l hl]
    split_ifs <;> simp
  have hTb : ∀ (s : Fin 9) q, ∀ i < 16, ∀ l < 16,
      ∑ p, e q p * bil (S s * A p - A p * S s) (e i) (e l) = T' x q s i l := by
    intro s q i hi l hl
    have h1 : ∀ p, bil (S s * A p - A p * S s) (e i) (e l) =
        sg s i * bil (A p) (e (i ^^^ av s)) (e l) - sg s l * bil (A p) (e i) (e (l ^^^ av s)) := by
      intro p
      unfold bil
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hr s l hl,
        Matrix.mulVec_smul, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, hr s i hi,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
    simp only [h1]
    unfold T'
    change _ = _ * (∑ p, _) - _ * (∑ p, _)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hP : ∀ q, ∀ i < 16, ∀ j < 16, ∀ k < 16, ∀ l < 16,
      ∑ s : Fin 9, T' x q s i j * bil (S s) (e k) (e l) = N * P' x q i j k l := by
    intro q i hi j hj k hk l hl
    have hkl : k ^^^ l < 16 := Nat.xor_lt_two_pow (n := 4) hk hl
    unfold P'
    rcases Nat.lt_succ_iff_lt_or_eq.mp (si_le _ hkl) with h | h
    · rw [Finset.sum_eq_single (⟨si (k ^^^ l), h⟩ : Fin 9)]
      · rw [hSb _ k hk l hl, if_pos rfl]; ring
      · intro s _ hs
        rw [hSb _ k hk l hl, if_neg (fun h' => hs (Fin.ext h')), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [h, Finset.sum_eq_zero]
      · have : sg 9 l = 0 := rfl
        rw [this]; simp
      · intro s _
        rw [hSb _ k hk l hl, if_neg (by have := s.2; omega), mul_zero]
  have hH : ∀ q < 16, ∀ i < 16, ∀ j < 16, ∀ k < 16, ∀ l < 16,
      ∑ p, e q p * N4 (D p) (e i) (e j) (e k) (e l) = b * N * D' x q i j k l := by
    intro q _ i hi j hj k hk l hl
    have h1 : ∀ p, N4 (D p) (e i) (e j) (e k) (e l) = b * ∑ s : Fin 9,
        (bil (S s * A p - A p * S s) (e i) (e l) * bil (S s) (e j) (e k) +
          bil (S s * A p - A p * S s) (e j) (e k) * bil (S s) (e i) (e l) -
          bil (S s * A p - A p * S s) (e j) (e l) * bil (S s) (e i) (e k) -
          bil (S s * A p - A p * S s) (e i) (e k) * bil (S s) (e j) (e l)) := by
      intro p
      have h2 : D p = fun i j k l => b * ∑ s : Fin 9, ((((S s * A p - A p * S s) i l * S s j k +
          S s i l * (S s * A p - A p * S s) j k) + (-1) * ((S s * A p - A p * S s) j l * S s i k)) +
          (-1) * (S s j l * (S s * A p - A p * S s) i k)) := by
        funext i j k l
        rw [hD]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      rw [h2, N4_smul, N4_sum]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [N4_add, N4_add, N4_add, N4_smul, N4_smul, N4_a, N4_a, N4_b, N4_b]
      ring
    simp only [h1]
    have h3 : ∑ p, e q p * (b * ∑ s : Fin 9,
        (bil (S s * A p - A p * S s) (e i) (e l) * bil (S s) (e j) (e k) +
          bil (S s * A p - A p * S s) (e j) (e k) * bil (S s) (e i) (e l) -
          bil (S s * A p - A p * S s) (e j) (e l) * bil (S s) (e i) (e k) -
          bil (S s * A p - A p * S s) (e i) (e k) * bil (S s) (e j) (e l))) =
        b * ∑ s : Fin 9, (T' x q s i l * bil (S s) (e j) (e k) + T' x q s j k * bil (S s) (e i) (e l) -
          T' x q s j l * bil (S s) (e i) (e k) - T' x q s i k * bil (S s) (e j) (e l)) := by
      simp only [← hTb _ q i hi l hl, ← hTb _ q j hj k hk, ← hTb _ q j hj l hl, ← hTb _ q i hi k hk,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [h3, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hP q i hi l hl j hj k hk,
      hP q j hj k hk i hi l hl, hP q j hj l hl i hi k hk, hP q i hi k hk j hj l hl]
    unfold D'
    ring
  have hcx : ∀ q < 16, ∀ i < 16, ∀ j < 16, ∀ k < 16, ∀ l < 16,
      D' x q i j k l + D' x i j q k l + D' x j q i k l = 0 := by
    intro q hq' i hi j hj k hk l hl
    have h := cyc3 (fun p i j => ∑ k', e k k' * ∑ l', e l l' * D p i j k' l') (by
      intro p i j
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun l' _ => ?_
      linear_combination e k k' * e l l' * hc p i j k' l') (e q) (e i) (e j)
    have h1 := hH q hq' i hi j hj k hk l hl
    have h2 := hH i hi j hj q hq' k hk l hl
    have h3 := hH j hj q hq' i hi k hk l hl
    unfold N4 at h1 h2 h3
    beta_reduce at h
    rw [h1, h2, h3, ← mul_add, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hb hN)
  have hz : ∀ i < 16, ∀ j < 16, ∀ k < 16, ∀ l < 16,
      N4 (fun i j k l => ∑ p, e 0 p * D p i j k l) (e i) (e j) (e k) (e l) = 0 := by
    intro i hi j hj k hk l hl
    rw [N4_sum Finset.univ (fun p i j k l => e 0 p * D p i j k l)]
    simp only [N4_smul]
    rw [hH 0 (by norm_num) i hi j hj k hk l hl, expl x hx hcx 0 rfl i j k l hi hj hk hl, mul_zero]
  intro i j k l
  have s2 := fun j hj k hk l hl => sep e N hN hg _ (fun i hi => hz i hi j hj k hk l hl)
  have s3 := fun i k hk l hl => sep e N hN hg _ (fun j hj => congrFun (s2 j hj k hk l hl) i)
  have s4 := fun i j l hl => sep e N hN hg _ (fun k hk => congrFun (s3 i k hk l hl) j)
  have s5 := fun i j k => sep e N hN hg _ (fun l hl => congrFun (s4 i j l hl) k)
  exact congrFun (s5 i j k) l

/-- The standard data: a Clifford system, the formula for the derivative, a standard basis. -/
def Good (b : ℝ) (A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ) (D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)
    (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (e : ℕ → Fin 16 → ℝ) : Prop :=
  (∀ s, (S s)ᵀ = S s) ∧ (∀ s, S s * S s = 1) ∧ (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
  (∀ q i j k l, D q i j k l = b * ∑ s, ((S s * A q - A q * S s) i l * S s j k +
      S s i l * (S s * A q - A q * S s) j k - (S s * A q - A q * S s) j l * S s i k -
      S s j l * (S s * A q - A q * S s) i k)) ∧ e 0 ≠ 0 ∧
  (∀ (s : Fin 9), ∀ j < 16, S s *ᵥ e j = (sg s j : ℝ) • e (j ^^^ av s))

lemma Good.step {b : ℝ} {A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ}
    {D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    {S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} {e : ℕ → Fin 16 → ℝ} (h : Good b A D S e) (t : Fin 9) :
    Good b A D (fun s => if s = t then S s else -S s) (fun j => S t *ᵥ e j) := by
  obtain ⟨hS, hq, ha, hD, he, hr⟩ := h
  have hS' : ∀ s, (if s = t then S s else -S s) = -S s ∨ (if s = t then S s else -S s) = S s := by
    intro s; split_ifs <;> simp
  refine ⟨fun s => ?_, fun s => ?_, fun s u hsu => ?_, fun q i j k l => ?_, fun h0 => he ?_, fun s j hj => ?_⟩
  · beta_reduce
    rcases hS' s with h | h <;> rw [h]
    · rw [Matrix.transpose_neg, hS]
    · exact hS s
  · beta_reduce
    rcases hS' s with h | h <;> rw [h]
    · rw [neg_mul_neg, hq]
    · exact hq s
  · beta_reduce
    rcases hS' s with h | h <;> rcases hS' u with h' | h' <;> rw [h, h'] <;>
      simp only [neg_mul, mul_neg, neg_neg, ha s u hsu]
  · rw [hD]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    beta_reduce
    rcases hS' s with h | h <;> rw [h]
    simp only [neg_mul, mul_neg, Matrix.sub_apply, Matrix.neg_apply]
    ring
  · have := congrArg (fun w => S t *ᵥ w) h0
    simpa [Matrix.mulVec_mulVec, hq] using this
  · beta_reduce
    rw [← Matrix.mulVec_smul, ← hr s j hj]
    split_ifs with h
    · rw [h]
    · rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec, ha s t h, Matrix.neg_mulVec, neg_neg, Matrix.mulVec_mulVec]

lemma Good.zero {b : ℝ} (hb : b ≠ 0) {A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ} (hA : ∀ q, (A q)ᵀ = -A q)
    {D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (hc : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0)
    {S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ} {e : ℕ → Fin 16 → ℝ} (h : Good b A D S e) :
    ∀ i j k l, ∑ p, e 0 p * D p i j k l = 0 :=
  core0 b hb S h.1 h.2.1 A hA D h.2.2.2.1 hc e h.2.2.2.2.1 h.2.2.2.2.2

lemma core (b : ℝ) (hb : b ≠ 0) (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (hS : ∀ s, (S s)ᵀ = S s)
    (hq : ∀ s, S s * S s = 1) (ha : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ) (hA : ∀ q, (A q)ᵀ = -A q)
    (D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)
    (hD : ∀ q i j k l, D q i j k l = b * ∑ s, ((S s * A q - A q * S s) i l * S s j k +
      S s i l * (S s * A q - A q * S s) j k - (S s * A q - A q * S s) j l * S s i k -
      S s j l * (S s * A q - A q * S s) i k))
    (hc : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0)
    (e : ℕ → Fin 16 → ℝ) (he0 : e 0 ≠ 0)
    (hr : ∀ (s : Fin 9), ∀ j < 16, S s *ᵥ e j = (sg s j : ℝ) • e (j ^^^ av s)) :
    ∀ q i j k l, D q i j k l = 0 := by
  have G : Good b A D S e := ⟨hS, hq, ha, hD, he0, hr⟩
  have hg := gram S hS hq e hr
  have hN : e 0 ⬝ᵥ e 0 ≠ 0 := fun h => he0 (dotProduct_self_eq_zero.mp h)
  have hcs : ∀ (c : ℝ) (u : Fin 16 → ℝ) (f : Fin 16 → ℝ), c ≠ 0 → ∑ p, (c • u) p * f p = 0 →
      ∑ p, u p * f p = 0 := by
    intro c u f hc0 h
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hc0
  have hs0 : ∀ s < 9, ∀ j < 16, (sg s j : ℝ) ≠ 0 := by
    intro s hs j hj h
    have h1 := sg_sq s hs j hj
    have h2 : sg s j = 0 := by exact_mod_cast h
    rw [h2] at h1; exact absurd h1 (by decide)
  have d : ∀ q < 16, q = 0 ∨ (∃ t < 9, 0 ^^^ av t = q) ∨ ∃ t < 9, ∃ u < 9, 0 ^^^ av t ^^^ av u = q := by decide
  have hz : ∀ q < 16, ∀ i j k l, ∑ p, e q p * D p i j k l = 0 := by
    intro q hq' i j k l
    rcases d q hq' with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, u, hu, rfl⟩
    · exact G.zero hb hA hc i j k l
    · have h := (G.step ⟨t, ht⟩).zero hb hA hc i j k l
      beta_reduce at h
      rw [hr _ 0 (by norm_num)] at h
      exact hcs _ _ _ (hs0 t ht 0 (by norm_num)) h
    · have h := ((G.step ⟨t, ht⟩).step ⟨u, hu⟩).zero hb hA hc i j k l
      beta_reduce at h
      rw [hr _ 0 (by norm_num), Matrix.mulVec_smul] at h
      have h1 := hcs _ _ _ (hs0 t ht 0 (by norm_num)) h
      split_ifs at h1
      · rw [hr _ _ (xor_lt t ht 0 (by norm_num))] at h1
        exact hcs _ _ _ (hs0 u hu _ (xor_lt t ht 0 (by norm_num))) h1
      · rw [Matrix.neg_mulVec, hr _ _ (xor_lt t ht 0 (by norm_num)), ← neg_smul] at h1
        exact hcs _ _ _ (neg_ne_zero.mpr (hs0 u hu _ (xor_lt t ht 0 (by norm_num)))) h1
  intro q i j k l
  exact congrFun (sep e _ hN hg _ (fun q hq' => hz q hq' i j k l)) q

end fin

section last
open Matrix

def bas (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (v : Fin 16 → ℝ) (j : ℕ) : Fin 16 → ℝ :=
  bif Nat.beq j 0 then v else bif Nat.beq (j % 2) 1 then S ⟨si j % 9, Nat.mod_lt _ (by norm_num)⟩ *ᵥ v
  else S 1 *ᵥ (S ⟨si (j ^^^ 1) % 9, Nat.mod_lt _ (by norm_num)⟩ *ᵥ v)

lemma pos {u w : Fin 16 → ℝ} {c : ℤ} (hc : c = 1) (h : u = w) : u = (c : ℝ) • w := by simp [hc, h]
lemma neg {u w : Fin 16 → ℝ} {c : ℤ} (hc : c = -1) (h : u = -w) : u = (c : ℝ) • w := by simp [hc, h]

lemma bas_rel (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (hq : ∀ s, S s * S s = 1)
    (ha : ∀ s t, s ≠ t → S s * S t = -(S t * S s)) (v : Fin 16 → ℝ) (h0 : S 0 *ᵥ v = v)
    (h1 : S 1 *ᵥ (S 2 *ᵥ (S 3 *ᵥ (S 4 *ᵥ v))) = v) (h2 : S 1 *ᵥ (S 2 *ᵥ (S 5 *ᵥ (S 6 *ᵥ v))) = v) (h3 : S 1 *ᵥ (S 3 *ᵥ (S 5 *ᵥ (S 7 *ᵥ v))) = v) (h4 : S 1 *ᵥ (S 2 *ᵥ (S 7 *ᵥ (S 8 *ᵥ v))) = v) :
    ∀ (s : Fin 9), ∀ j < 16, S s *ᵥ bas S v j = (sg s j : ℝ) • bas S v (j ^^^ av s) := by
  obtain ⟨t0_0, t0_1, t0_2, t0_3, t0_4, t0_5, t0_6, t0_7, t0_8, t0_9, t0_10, t0_11, t0_12, t0_13, t0_14, t0_15, t1_0, t1_1, t1_2, t1_3, t1_4, t1_5, t1_6, t1_7, t1_8, t1_9, t1_10, t1_11, t1_12, t1_13, t1_14, t1_15, t2_0, t2_1, t2_2, t2_3, t2_4, t2_5, t2_6, t2_7, t2_8, t2_9, t2_10, t2_11, t2_12, t2_13, t2_14, t2_15, t3_0, t3_1, t3_2, t3_3, t3_4, t3_5, t3_6, t3_7, t3_8, t3_9, t3_10, t3_11, t3_12, t3_13, t3_14, t3_15, t4_0, t4_1, t4_2, t4_3, t4_4, t4_5, t4_6, t4_7, t4_8, t4_9, t4_10, t4_11, t4_12, t4_13, t4_14, t4_15, t5_0, t5_1, t5_2, t5_3, t5_4, t5_5, t5_6, t5_7, t5_8, t5_9, t5_10, t5_11, t5_12, t5_13, t5_14, t5_15, t6_0, t6_1, t6_2, t6_3, t6_4, t6_5, t6_6, t6_7, t6_8, t6_9, t6_10, t6_11, t6_12, t6_13, t6_14, t6_15, t7_0, t7_1, t7_2, t7_3, t7_4, t7_5, t7_6, t7_7, t7_8, t7_9, t7_10, t7_11, t7_12, t7_13, t7_14, t7_15, t8_0, t8_1, t8_2, t8_3, t8_4, t8_5, t8_6, t8_7, t8_8, t8_9, t8_10, t8_11, t8_12, t8_13, t8_14, t8_15⟩ := rels (hq 0) (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (ha 1 0 (by decide)) (ha 2 0 (by decide)) (ha 2 1 (by decide)) (ha 3 0 (by decide)) (ha 3 1 (by decide)) (ha 3 2 (by decide)) (ha 4 0 (by decide)) (ha 4 1 (by decide)) (ha 4 2 (by decide)) (ha 4 3 (by decide)) (ha 5 0 (by decide)) (ha 5 1 (by decide)) (ha 5 2 (by decide)) (ha 5 3 (by decide)) (ha 5 4 (by decide)) (ha 6 0 (by decide)) (ha 6 1 (by decide)) (ha 6 2 (by decide)) (ha 6 3 (by decide)) (ha 6 4 (by decide)) (ha 6 5 (by decide)) (ha 7 0 (by decide)) (ha 7 1 (by decide)) (ha 7 2 (by decide)) (ha 7 3 (by decide)) (ha 7 4 (by decide)) (ha 7 5 (by decide)) (ha 7 6 (by decide)) (ha 8 0 (by decide)) (ha 8 1 (by decide)) (ha 8 2 (by decide)) (ha 8 3 (by decide)) (ha 8 4 (by decide)) (ha 8 5 (by decide)) (ha 8 6 (by decide)) (ha 8 7 (by decide)) h0 h1 h2 h3 h4
  have key : ∀ (s : Fin 9) (j : Fin 16), S s *ᵥ bas S v j = (sg s j : ℝ) • bas S v (j ^^^ av s) := by
    intro s j
    fin_cases s <;> fin_cases j
    · exact pos rfl t0_0
    · exact neg rfl t0_1
    · exact pos rfl t0_2
    · exact neg rfl t0_3
    · exact pos rfl t0_4
    · exact neg rfl t0_5
    · exact pos rfl t0_6
    · exact neg rfl t0_7
    · exact pos rfl t0_8
    · exact neg rfl t0_9
    · exact pos rfl t0_10
    · exact neg rfl t0_11
    · exact pos rfl t0_12
    · exact neg rfl t0_13
    · exact pos rfl t0_14
    · exact neg rfl t0_15
    · exact pos rfl t1_0
    · exact pos rfl t1_1
    · exact pos rfl t1_2
    · exact pos rfl t1_3
    · exact pos rfl t1_4
    · exact pos rfl t1_5
    · exact pos rfl t1_6
    · exact pos rfl t1_7
    · exact pos rfl t1_8
    · exact pos rfl t1_9
    · exact pos rfl t1_10
    · exact pos rfl t1_11
    · exact pos rfl t1_12
    · exact pos rfl t1_13
    · exact pos rfl t1_14
    · exact pos rfl t1_15
    · exact pos rfl t2_0
    · exact neg rfl t2_1
    · exact neg rfl t2_2
    · exact pos rfl t2_3
    · exact pos rfl t2_4
    · exact neg rfl t2_5
    · exact neg rfl t2_6
    · exact pos rfl t2_7
    · exact pos rfl t2_8
    · exact neg rfl t2_9
    · exact neg rfl t2_10
    · exact pos rfl t2_11
    · exact pos rfl t2_12
    · exact neg rfl t2_13
    · exact neg rfl t2_14
    · exact pos rfl t2_15
    · exact pos rfl t3_0
    · exact neg rfl t3_1
    · exact neg rfl t3_2
    · exact pos rfl t3_3
    · exact neg rfl t3_4
    · exact pos rfl t3_5
    · exact pos rfl t3_6
    · exact neg rfl t3_7
    · exact pos rfl t3_8
    · exact neg rfl t3_9
    · exact neg rfl t3_10
    · exact pos rfl t3_11
    · exact neg rfl t3_12
    · exact pos rfl t3_13
    · exact pos rfl t3_14
    · exact neg rfl t3_15
    · exact pos rfl t4_0
    · exact neg rfl t4_1
    · exact pos rfl t4_2
    · exact neg rfl t4_3
    · exact neg rfl t4_4
    · exact pos rfl t4_5
    · exact neg rfl t4_6
    · exact pos rfl t4_7
    · exact neg rfl t4_8
    · exact pos rfl t4_9
    · exact neg rfl t4_10
    · exact pos rfl t4_11
    · exact pos rfl t4_12
    · exact neg rfl t4_13
    · exact pos rfl t4_14
    · exact neg rfl t4_15
    · exact pos rfl t5_0
    · exact neg rfl t5_1
    · exact neg rfl t5_2
    · exact pos rfl t5_3
    · exact neg rfl t5_4
    · exact pos rfl t5_5
    · exact pos rfl t5_6
    · exact neg rfl t5_7
    · exact neg rfl t5_8
    · exact pos rfl t5_9
    · exact pos rfl t5_10
    · exact neg rfl t5_11
    · exact pos rfl t5_12
    · exact neg rfl t5_13
    · exact neg rfl t5_14
    · exact pos rfl t5_15
    · exact pos rfl t6_0
    · exact neg rfl t6_1
    · exact pos rfl t6_2
    · exact neg rfl t6_3
    · exact pos rfl t6_4
    · exact neg rfl t6_5
    · exact pos rfl t6_6
    · exact neg rfl t6_7
    · exact neg rfl t6_8
    · exact pos rfl t6_9
    · exact neg rfl t6_10
    · exact pos rfl t6_11
    · exact neg rfl t6_12
    · exact pos rfl t6_13
    · exact neg rfl t6_14
    · exact pos rfl t6_15
    · exact pos rfl t7_0
    · exact neg rfl t7_1
    · exact neg rfl t7_2
    · exact pos rfl t7_3
    · exact pos rfl t7_4
    · exact neg rfl t7_5
    · exact neg rfl t7_6
    · exact pos rfl t7_7
    · exact neg rfl t7_8
    · exact pos rfl t7_9
    · exact pos rfl t7_10
    · exact neg rfl t7_11
    · exact neg rfl t7_12
    · exact pos rfl t7_13
    · exact pos rfl t7_14
    · exact neg rfl t7_15
    · exact pos rfl t8_0
    · exact neg rfl t8_1
    · exact pos rfl t8_2
    · exact neg rfl t8_3
    · exact neg rfl t8_4
    · exact pos rfl t8_5
    · exact neg rfl t8_6
    · exact pos rfl t8_7
    · exact pos rfl t8_8
    · exact neg rfl t8_9
    · exact pos rfl t8_10
    · exact neg rfl t8_11
    · exact neg rfl t8_12
    · exact pos rfl t8_13
    · exact neg rfl t8_14
    · exact pos rfl t8_15
  intro s j hj
  exact key s ⟨j, hj⟩

lemma fin1 (b : ℝ) (hb : b ≠ 0) (S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ) (hS : ∀ s, (S s)ᵀ = S s)
    (hq : ∀ s, S s * S s = 1) (ha : ∀ s t, s ≠ t → S s * S t = -(S t * S s))
    (A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ) (hA : ∀ q, (A q)ᵀ = -A q)
    (D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)
    (hD : ∀ q i j k l, D q i j k l = b * ∑ s, ((S s * A q - A q * S s) i l * S s j k +
      S s i l * (S s * A q - A q * S s) j k - (S s * A q - A q * S s) j l * S s i k -
      S s j l * (S s * A q - A q * S s) i k))
    (hc : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) : ∀ q i j k l, D q i j k l = 0 := by
  obtain ⟨v, hv, h0, h1, h2, h3, h4⟩ := exv (hq 0) (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (ha 1 0 (by decide)) (ha 2 0 (by decide)) (ha 2 1 (by decide)) (ha 3 0 (by decide)) (ha 3 1 (by decide)) (ha 3 2 (by decide)) (ha 4 0 (by decide)) (ha 4 1 (by decide)) (ha 4 2 (by decide)) (ha 4 3 (by decide)) (ha 5 0 (by decide)) (ha 5 1 (by decide)) (ha 5 2 (by decide)) (ha 5 3 (by decide)) (ha 5 4 (by decide)) (ha 6 0 (by decide)) (ha 6 1 (by decide)) (ha 6 2 (by decide)) (ha 6 3 (by decide)) (ha 6 4 (by decide)) (ha 6 5 (by decide)) (ha 7 0 (by decide)) (ha 7 1 (by decide)) (ha 7 2 (by decide)) (ha 7 3 (by decide)) (ha 7 4 (by decide)) (ha 7 5 (by decide)) (ha 7 6 (by decide)) (ha 8 0 (by decide)) (ha 8 1 (by decide)) (ha 8 2 (by decide)) (ha 8 3 (by decide)) (ha 8 4 (by decide)) (ha 8 5 (by decide)) (ha 8 6 (by decide)) (ha 8 7 (by decide))
  simp only [← Matrix.mulVec_mulVec] at h1 h2 h3 h4
  rcases h0 with h0 | h0
  · exact core b hb S hS hq ha A hA D hD hc (bas S v) hv (bas_rel S hq ha v h0 h1 h2 h3 h4)
  · let S' : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ := fun s => if s = 0 then -S 0 else S s
    have hS' : ∀ s, S' s = -S s ∨ S' s = S s := by
      intro s
      by_cases h : s = 0
      · subst h; exact Or.inl (if_pos rfl)
      · exact Or.inr (if_neg h)
    have hq' : ∀ s, S' s * S' s = 1 := by
      intro s; rcases hS' s with h | h <;> rw [h]
      · rw [neg_mul_neg, hq]
      · exact hq s
    have ha' : ∀ s t, s ≠ t → S' s * S' t = -(S' t * S' s) := by
      intro s t hst
      rcases hS' s with h | h <;> rcases hS' t with h' | h' <;> rw [h, h'] <;>
        simp only [neg_mul, mul_neg, neg_neg, ha s t hst]
    refine core b hb S' ?_ hq' ha' A hA D ?_ hc (bas S' v) hv
      (bas_rel S' hq' ha' v ?_ h1 h2 h3 h4)
    · intro s; rcases hS' s with h | h <;> rw [h]
      · rw [Matrix.transpose_neg, hS]
      · exact hS s
    · intro q i j k l
      rw [hD]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases hS' s with h | h <;> rw [h]
      simp only [neg_mul, mul_neg, Matrix.sub_apply, Matrix.neg_apply]
      ring
    · change (-S 0) *ᵥ v = v
      rw [Matrix.neg_mulVec, h0, neg_neg]

theorem main : OMA.R_wp_osserman_conjecture_R2_H3_R1_H3_R1.H2 := by
  intro a b S R A D hS hq ha hR hA hDd hc
  have hD : ∀ q i j k l, D q i j k l = b * ∑ s, ((S s * A q - A q * S s) i l * S s j k +
      S s i l * (S s * A q - A q * S s) j k - (S s * A q - A q * S s) j l * S s i k -
      S s j l * (S s * A q - A q * S s) i k) := by
    intro q i j k l
    have hR' : ∀ i j k l, R i j k l = a * ((1 : Matrix (Fin 16) (Fin 16) ℝ) i l *
        (1 : Matrix (Fin 16) (Fin 16) ℝ) j k - (1 : Matrix (Fin 16) (Fin 16) ℝ) j l *
        (1 : Matrix (Fin 16) (Fin 16) ℝ) i k) + b * ∑ s, (S s i l * S s j k - S s j l * S s i k) := by
      intro i j k l
      rw [hR]; simp only [Matrix.one_apply]
    have h1 := act_phi 1 (A q) (hA q) i j k l
    simp only [one_mul, mul_one, sub_self, Matrix.zero_apply, zero_mul, mul_zero, add_zero] at h1
    have h2 : ∀ s, _ := fun s => act_phi (S s) (A q) (hA q) i j k l
    simp only [← h2]
    rw [hDd, Finset.sum_comm, Finset.mul_sum, ← zero_add (∑ p, b * _), ← mul_zero a, ← h1, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hR']
    have h3 : ∑ s, (A q p i * (S s p l * S s j k - S s j l * S s p k) +
        A q p j * (S s i l * S s p k - S s p l * S s i k) +
        A q p k * (S s i l * S s j p - S s j l * S s i p) +
        A q p l * (S s i p * S s j k - S s j p * S s i k)) =
        A q p i * ∑ s, (S s p l * S s j k - S s j l * S s p k) +
        A q p j * ∑ s, (S s i l * S s p k - S s p l * S s i k) +
        A q p k * ∑ s, (S s i l * S s j p - S s j l * S s i p) +
        A q p l * ∑ s, (S s i p * S s j k - S s j p * S s i k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [h3]
    ring
  by_cases hb : b = 0
  · intro q i j k l
    rw [hD, hb, zero_mul]
  · exact fin1 b hb S hS hq ha A hA D hD hc

end last

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H2

theorem omaChildProof1 : OMA.R_wp_osserman_conjecture_R2_H3_R1_H3_R1.H2 :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H3_R1_H2.main

end

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1.H3 :=
  OMA.R_wp_osserman_conjecture_R2_H3_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1
