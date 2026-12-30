import OMAReductions.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R2
import Mathlib

/-!
Rank-drop lemma for four-party quantum states via dimension counting on the real space
of Hermitian operators. Hermitian perturbations supported on the range of the state have
dimension r^2, while real linear combinations of triple tensor products of traceless
Hermitian operators on blocks A, B, CD have dimension (d0^2 - 1)(d1^2 - 1)((d2 d3)^2 - 1)
and vanish under every partial trace omitting at least one block. When their sum exceeds
the ambient Hermitian dimension D^2, a nonzero intersection element produces a boundary
state rho + t0 Delta with strictly smaller rank, unit trace, and identical marginals.
-/

namespace OMA.P_qzy_r2_h1

open OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy
open Finset BigOperators Matrix
open scoped ComplexOrder Matrix

noncomputable section

/-- Real submodule of Hermitian matrices on a finite type. -/
def Herm (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (Matrix α α ℂ) where
  carrier := {M | M.IsHermitian}
  add_mem' ha hb := ha.add hb
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' c A ha := by
    change Matrix.IsHermitian (c • A)
    rw [Matrix.IsHermitian]
    ext i j
    have h := congrFun (congrFun ha.eq i) j
    rw [Matrix.conjTranspose_apply] at h ⊢
    simp [Matrix.smul_apply, Complex.real_smul, h]

/-- Real dimension of Hermitian matrices on α equals |α|^2. -/
lemma finrank_herm (α : Type) [Fintype α] [DecidableEq α] :
    Module.finrank ℝ (Herm α) = (Fintype.card α) ^ 2 := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let toFun : Herm α →ₗ[ℝ] (α × α → ℝ) :=
    { toFun := fun M p => if e p.1 ≤ e p.2 then (M.1 p.1 p.2).re else (M.1 p.1 p.2).im
      map_add' := fun M N => by
        funext p; by_cases h : e p.1 ≤ e p.2 <;> simp [h]
      map_smul' := fun c M => by
        funext p
        by_cases h : e p.1 ≤ e p.2 <;> simp [h, Complex.real_smul] }
  let invMat : (α × α → ℝ) → Matrix α α ℂ := fun f i j =>
    if e i < e j then ⟨f (i, j), -f (j, i)⟩
    else if e i = e j then ⟨f (i, j), 0⟩
    else ⟨f (j, i), f (i, j)⟩
  have hinv_herm : ∀ f : α × α → ℝ, (invMat f).IsHermitian := by
    intro f
    ext i j
    change star (invMat f j i) = invMat f i j
    dsimp [invMat]
    by_cases h1 : e i < e j
    · have h2 : ¬ e j < e i := not_lt.mpr h1.le
      have h3 : ¬ e j = e i := ne_of_gt h1
      simp only [h1, h2, h3, if_true, if_false, Complex.star_def]
      apply Complex.ext <;> simp
    · by_cases h2 : e i = e j
      · have hij : i = j := e.injective h2
        subst hij
        simp only [h1, if_true, if_false, Complex.star_def]
        apply Complex.ext <;> simp
      · have h3 : e j < e i := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
        have h4 : ¬ e j = e i := ne_of_lt h3
        simp only [h1, h2, h3, h4, if_true, if_false, Complex.star_def]
        apply Complex.ext <;> simp
  let invFun : (α × α → ℝ) → Herm α := fun f => ⟨invMat f, hinv_herm f⟩
  have hleft : ∀ M : Herm α, invFun (toFun M) = M := by
    intro M
    apply Subtype.ext
    ext i j
    have hMji : M.1 j i = star (M.1 i j) := by
      have := congrFun (congrFun M.2.eq j) i
      simp only [Matrix.conjTranspose_apply] at this
      exact this.symm
    change invMat (toFun M) i j = M.1 i j
    dsimp [invMat, toFun]
    by_cases h1 : e i < e j
    · have h1le : e i ≤ e j := h1.le
      have h2le : ¬ e j ≤ e i := not_le.mpr h1
      simp only [h1, h1le, h2le, if_true, if_false]
      apply Complex.ext
      · rfl
      · change -(M.1 j i).im = (M.1 i j).im
        rw [hMji]; simp
    · by_cases h2 : e i = e j
      · have hij : i = j := e.injective h2
        subst hij
        have hMii_im : (M.1 i i).im = 0 := by
          have := congrArg Complex.im hMji
          simp at this; linarith
        simp [h1, h2, hMii_im]
        apply Complex.ext <;> simp [hMii_im]
      · have h3 : e j < e i := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
        have h3le : e j ≤ e i := h3.le
        have h1nle : ¬ e i ≤ e j := not_le.mpr h3
        simp only [h1, h2, h3le, h1nle, if_true, if_false]
        rw [hMji]; apply Complex.ext <;> simp
  have hright : ∀ f : α × α → ℝ, toFun (invFun f) = f := by
    intro f; funext ⟨i, j⟩
    dsimp [toFun, invFun, invMat]
    by_cases h1 : e i < e j
    · simp [h1, h1.le]
    · by_cases h2 : e i = e j
      · simp [h1, h2]
      · have hle : ¬ e i ≤ e j := by omega
        simp [h1, h2, hle]
  let equiv : Herm α ≃ₗ[ℝ] (α × α → ℝ) :=
    LinearEquiv.ofLinear toFun
      { toFun := invFun
        map_add' := fun f g => by
          have h := hleft (invFun f + invFun g)
          rw [map_add, hright, hright] at h
          exact h
        map_smul' := fun c f => by
          have h := hleft (c • invFun f)
          rw [map_smul, hright] at h
          exact h }
      (LinearMap.ext hright)
      (LinearMap.ext hleft)
  rw [equiv.finrank_eq, Module.finrank_pi, Fintype.card_prod, sq]

/-- Real linear map taking the real part of the trace of a Hermitian matrix. -/
def traceReLin (α : Type) [Fintype α] [DecidableEq α] : Herm α →ₗ[ℝ] ℝ where
  toFun M := M.1.trace.re
  map_add' M N := by simp [Matrix.trace_add]
  map_smul' c M := by simp [Matrix.trace_smul, Complex.real_smul]

/-- Real submodule of traceless Hermitian matrices on α. -/
def Herm0 (α : Type) [Fintype α] [DecidableEq α] : Submodule ℝ (Herm α) :=
  LinearMap.ker (traceReLin α)

/-- Real dimension of traceless Hermitian matrices on nonempty α equals |α|^2 - 1. -/
lemma finrank_herm0 (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    Module.finrank ℝ (Herm0 α) = (Fintype.card α) ^ 2 - 1 := by
  have hsurj : Function.Surjective (traceReLin α) := by
    intro r
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
    let M : Matrix α α ℂ := Matrix.diagonal (fun _ => ((r / (Fintype.card α : ℝ) : ℝ) : ℂ))
    have hM : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      congr 1; funext _; simp
    refine ⟨⟨M, hM⟩, ?_⟩
    change (M.trace).re = r
    simp [M, Matrix.trace_diagonal]
    field_simp [hcard_pos.ne']
  have hrange : Module.finrank ℝ (LinearMap.range (traceReLin α)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker (traceReLin α)
  rw [hrange, finrank_herm α] at hrn
  change Module.finrank ℝ (LinearMap.ker (traceReLin α)) = _
  omega

/-- Any ℝ-linearly independent family of Hermitian matrices is also ℂ-linearly independent. -/
lemma complex_linearIndependent_of_herm {α ι : Type} [Fintype α] [DecidableEq α]
    [Fintype ι] {E : ι → Matrix α α ℂ} (hH : ∀ i, (E i).IsHermitian)
    (hLI : ∀ c : ι → ℝ, (∑ i, (c i : ℂ) • E i) = 0 → ∀ i, c i = 0) :
    ∀ z : ι → ℂ, (∑ i, z i • E i) = 0 → ∀ i, z i = 0 := by
  intro z hz i
  have hconj : (∑ j, star (z j) • E j) = 0 := by
    have := congrArg Matrix.conjTranspose hz
    rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_sum] at this
    simpa [Matrix.conjTranspose_smul, (hH _).eq] using this
  have hre : (∑ j, ((z j).re : ℂ) • E j) = 0 := by
    have hsum : (∑ j, (z j + star (z j)) • E j) = 0 := by
      simp_rw [add_smul, Finset.sum_add_distrib, hz, hconj, add_zero]
    have h2 : (∑ j, (2 : ℂ) • (((z j).re : ℂ) • E j)) = 0 := by
      convert hsum using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; congr 1
      apply Complex.ext <;> simp <;> ring
    rw [← Finset.smul_sum] at h2
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have him : (∑ j, ((z j).im : ℂ) • E j) = 0 := by
    have hsub : (∑ j, (z j - star (z j)) • E j) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hz, hconj, sub_zero]
    have h2 : (∑ j, (2 * Complex.I) • (((z j).im : ℂ) • E j)) = 0 := by
      convert hsub using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; congr 1
      apply Complex.ext <;> simp <;> ring
    rw [← Finset.smul_sum] at h2
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  exact Complex.ext (hLI (fun j => (z j).re) hre i) (hLI (fun j => (z j).im) him i)

/-- Triple tensor product of matrices on A, B, and CD. -/
def kron3 {d : Fin 4 → ℕ}
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ)
    (B : Matrix (Fin (d 1)) (Fin (d 1)) ℂ)
    (C : Matrix (Fin (d 2) × Fin (d 3)) (Fin (d 2) × Fin (d 3)) ℂ) :
    Matrix (Idx d) (Idx d) ℂ :=
  fun i j => A (i 0) (j 0) * B (i 1) (j 1) * C (i 2, i 3) (j 2, j 3)

lemma kron3_isHermitian {d : Fin 4 → ℕ}
    {A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ}
    {B : Matrix (Fin (d 1)) (Fin (d 1)) ℂ}
    {C : Matrix (Fin (d 2) × Fin (d 3)) (Fin (d 2) × Fin (d 3)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (kron3 A B C).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kron3, star_mul']
  have a := congrFun (congrFun hA.eq (i 0)) (j 0)
  have b := congrFun (congrFun hB.eq (i 1)) (j 1)
  have c := congrFun (congrFun hC.eq (i 2, i 3)) (j 2, j 3)
  simp only [Matrix.conjTranspose_apply] at a b c
  rw [show star (A (j 0) (i 0)) = A (i 0) (j 0) from a]
  rw [show star (B (j 1) (i 1)) = B (i 1) (j 1) from b]
  rw [show star (C (j 2, j 3) (i 2, i 3)) = C (i 2, i 3) (j 2, j 3) from c]

/-- Equivalence between Idx d and the three-block index type Fin (d 0) × Fin (d 1) × (Fin (d 2) × Fin (d 3)). -/
def blockEquiv (d : Fin 4 → ℕ) :
    Idx d ≃ Fin (d 0) × Fin (d 1) × (Fin (d 2) × Fin (d 3)) where
  toFun i := (i 0, i 1, (i 2, i 3))
  invFun t k :=
    match k with
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2.1
    | 3 => t.2.2.2
  left_inv i := by funext k; fin_cases k <;> rfl
  right_inv t := by rcases t with ⟨a, b, c, e⟩; rfl

lemma kron3_trace {d : Fin 4 → ℕ}
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ)
    (B : Matrix (Fin (d 1)) (Fin (d 1)) ℂ)
    (C : Matrix (Fin (d 2) × Fin (d 3)) (Fin (d 2) × Fin (d 3)) ℂ) :
    (kron3 A B C).trace = A.trace * B.trace * C.trace := by
  simp only [Matrix.trace, Matrix.diag, kron3]
  rw [← Equiv.sum_comp (blockEquiv d).symm]
  rw [Fintype.sum_prod_type]
  have hrew : (∑ a : Fin (d 0), ∑ bc : Fin (d 1) × (Fin (d 2) × Fin (d 3)),
      A a a * B bc.1 bc.1 * C bc.2 bc.2) =
      ∑ a : Fin (d 0), ∑ b : Fin (d 1), ∑ p : Fin (d 2) × Fin (d 3),
        A a a * B b b * C p p :=
    Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  calc _ = ∑ a : Fin (d 0), ∑ b : Fin (d 1), ∑ p : Fin (d 2) × Fin (d 3),
        A a a * B b b * C p p := hrew
    _ = ((∑ a, A a a) * (∑ b, B b b)) * (∑ p, C p p) := by
        simp_rw [← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        congr 1
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]

lemma marginal_add {d : Fin 4 → ℕ} (X : Finset (Fin 4)) (M N : Matrix (Idx d) (Idx d) ℂ) :
    marginal X (M + N) = marginal X M + marginal X N := by
  classical
  ext x y
  simp only [marginal, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma marginal_smul {d : Fin 4 → ℕ} (X : Finset (Fin 4)) (c : ℂ) (M : Matrix (Idx d) (Idx d) ℂ) :
    marginal X (c • M) = c • marginal X M := by
  classical
  ext x y
  simp only [marginal, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma marginal_sum {d : Fin 4 → ℕ} {ι : Type} (X : Finset (Fin 4)) (s : Finset ι)
    (f : ι → Matrix (Idx d) (Idx d) ℂ) :
    marginal X (∑ a ∈ s, f a) = ∑ a ∈ s, marginal X (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x y; simp [marginal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, marginal_add, ih, Finset.sum_insert ha]

lemma marginal_kron3_eq_zero {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    (hX : 0 ∉ X ∨ 1 ∉ X ∨ (2 ∉ X ∧ 3 ∉ X))
    (A : Matrix (Fin (d 0)) (Fin (d 0)) ℂ)
    (B : Matrix (Fin (d 1)) (Fin (d 1)) ℂ)
    (C : Matrix (Fin (d 2) × Fin (d 3)) (Fin (d 2) × Fin (d 3)) ℂ)
    (hA : A.trace = 0) (hB : B.trace = 0) (hC : C.trace = 0) :
    marginal X (kron3 A B C) = 0 := by
  classical
  ext x y
  simp only [marginal, Matrix.zero_apply]
  rw [← Equiv.sum_comp (blockEquiv d).symm]
  simp_rw [← Equiv.sum_comp (blockEquiv d).symm]
  simp only [Fintype.sum_prod_type]
  let P0 (a0 b0 : Fin (d 0)) : Prop :=
    (∀ h : (0 : Fin 4) ∈ X, a0 = x ⟨0, h⟩ ∧ b0 = y ⟨0, h⟩) ∧ ((0 : Fin 4) ∉ X → a0 = b0)
  let P1 (a1 b1 : Fin (d 1)) : Prop :=
    (∀ h : (1 : Fin 4) ∈ X, a1 = x ⟨1, h⟩ ∧ b1 = y ⟨1, h⟩) ∧ ((1 : Fin 4) ∉ X → a1 = b1)
  let P23 (ap bp : Fin (d 2) × Fin (d 3)) : Prop :=
    (∀ h : (2 : Fin 4) ∈ X, ap.1 = x ⟨2, h⟩ ∧ bp.1 = y ⟨2, h⟩) ∧ ((2 : Fin 4) ∉ X → ap.1 = bp.1) ∧
    (∀ h : (3 : Fin 4) ∈ X, ap.2 = x ⟨3, h⟩ ∧ bp.2 = y ⟨3, h⟩) ∧ ((3 : Fin 4) ∉ X → ap.2 = bp.2)
  have hcond : ∀ (a0 b0 : Fin (d 0)) (a1 b1 : Fin (d 1))
      (ap bp : Fin (d 2) × Fin (d 3)),
      ((∀ k : X, (blockEquiv d).symm (a0, a1, ap) k = x k) ∧
       (∀ k : X, (blockEquiv d).symm (b0, b1, bp) k = y k) ∧
       (∀ k : Fin 4, k ∉ X → (blockEquiv d).symm (a0, a1, ap) k = (blockEquiv d).symm (b0, b1, bp) k)) ↔
      (P0 a0 b0 ∧ P1 a1 b1 ∧ P23 ap bp) := by
    intro a0 b0 a1 b1 ap bp
    constructor
    · rintro ⟨hx, hy, he⟩
      refine ⟨⟨fun h => ⟨hx ⟨0, h⟩, hy ⟨0, h⟩⟩, fun h => he 0 h⟩,
              ⟨fun h => ⟨hx ⟨1, h⟩, hy ⟨1, h⟩⟩, fun h => he 1 h⟩,
              ⟨fun h => ⟨hx ⟨2, h⟩, hy ⟨2, h⟩⟩, fun h => he 2 h,
               fun h => ⟨hx ⟨3, h⟩, hy ⟨3, h⟩⟩, fun h => he 3 h⟩⟩
    · rintro ⟨⟨h0x, h0e⟩, ⟨h1x, h1e⟩, ⟨h2x, h2e, h3x, h3e⟩⟩
      refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_, fun k hk => ?_⟩
      · fin_cases k
        · exact (h0x hk).1
        · exact (h1x hk).1
        · exact (h2x hk).1
        · exact (h3x hk).1
      · fin_cases k
        · exact (h0x hk).2
        · exact (h1x hk).2
        · exact (h2x hk).2
        · exact (h3x hk).2
      · fin_cases k
        · exact h0e hk
        · exact h1e hk
        · exact h2e hk
        · exact h3e hk
  have hfact :
      (∑ a0 : Fin (d 0), ∑ a1 : Fin (d 1), ∑ ap : Fin (d 2) × Fin (d 3),
        ∑ b0 : Fin (d 0), ∑ b1 : Fin (d 1), ∑ bp : Fin (d 2) × Fin (d 3),
          if P0 a0 b0 ∧ P1 a1 b1 ∧ P23 ap bp then A a0 b0 * B a1 b1 * C ap bp else 0) =
      (∑ a0, ∑ b0, if P0 a0 b0 then A a0 b0 else 0) *
      (∑ a1, ∑ b1, if P1 a1 b1 then B a1 b1 else 0) *
      (∑ ap, ∑ bp, if P23 ap bp then C ap bp else 0) := by
    have hterm : ∀ a0 b0 a1 b1 ap bp,
        (if P0 a0 b0 ∧ P1 a1 b1 ∧ P23 ap bp then A a0 b0 * B a1 b1 * C ap bp else 0) =
        (if P0 a0 b0 then A a0 b0 else 0) *
        (if P1 a1 b1 then B a1 b1 else 0) *
        (if P23 ap bp then C ap bp else 0) := by
      intro a0 b0 a1 b1 ap bp
      by_cases p0 : P0 a0 b0 <;> by_cases p1 : P1 a1 b1 <;> by_cases p23 : P23 ap bp <;>
        simp [p0, p1, p23]
    simp_rw [hterm]
    calc (∑ a0, ∑ a1, ∑ ap, ∑ b0, ∑ b1, ∑ bp,
            (if P0 a0 b0 then A a0 b0 else 0) * (if P1 a1 b1 then B a1 b1 else 0) *
              (if P23 ap bp then C ap bp else 0))
        = ∑ a0, ∑ a1, ∑ ap, ∑ b0,
            (if P0 a0 b0 then A a0 b0 else 0) *
              ((∑ b1, if P1 a1 b1 then B a1 b1 else 0) *
               (∑ bp, if P23 ap bp then C ap bp else 0)) := by
            refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
              Finset.sum_congr rfl fun ap _ => Finset.sum_congr rfl fun b0 _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ a0, ∑ a1, ∑ ap,
            (∑ b0, if P0 a0 b0 then A a0 b0 else 0) *
              ((∑ b1, if P1 a1 b1 then B a1 b1 else 0) *
               (∑ bp, if P23 ap bp then C ap bp else 0)) := by
            refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
              Finset.sum_congr rfl fun ap _ => ?_
            rw [← Finset.sum_mul]
      _ = ∑ a0, ∑ a1,
            (∑ b0, if P0 a0 b0 then A a0 b0 else 0) *
              ((∑ b1, if P1 a1 b1 then B a1 b1 else 0) *
               (∑ ap, ∑ bp, if P23 ap bp then C ap bp else 0)) := by
            refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
            simp_rw [← Finset.mul_sum]
      _ = ∑ a0,
            (∑ b0, if P0 a0 b0 then A a0 b0 else 0) *
              ((∑ a1, ∑ b1, if P1 a1 b1 then B a1 b1 else 0) *
               (∑ ap, ∑ bp, if P23 ap bp then C ap bp else 0)) := by
            refine Finset.sum_congr rfl fun a0 _ => ?_
            rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ a0, ∑ b0, if P0 a0 b0 then A a0 b0 else 0) *
            (∑ a1, ∑ b1, if P1 a1 b1 then B a1 b1 else 0) *
            (∑ ap, ∑ bp, if P23 ap bp then C ap bp else 0) := by
            rw [← Finset.sum_mul, mul_assoc]
  have heq :
      (∑ a0 : Fin (d 0), ∑ a1 : Fin (d 1), ∑ ap : Fin (d 2) × Fin (d 3),
        ∑ b0 : Fin (d 0), ∑ b1 : Fin (d 1), ∑ bp : Fin (d 2) × Fin (d 3),
          if (∀ k : X, (blockEquiv d).symm (a0, a1, ap) k = x k) ∧
             (∀ k : X, (blockEquiv d).symm (b0, b1, bp) k = y k) ∧
             (∀ k, k ∉ X → (blockEquiv d).symm (a0, a1, ap) k = (blockEquiv d).symm (b0, b1, bp) k)
          then kron3 A B C ((blockEquiv d).symm (a0, a1, ap)) ((blockEquiv d).symm (b0, b1, bp))
          else 0) =
      (∑ a0, ∑ b0, if P0 a0 b0 then A a0 b0 else 0) *
      (∑ a1, ∑ b1, if P1 a1 b1 then B a1 b1 else 0) *
      (∑ ap, ∑ bp, if P23 ap bp then C ap bp else 0) := by
    rw [← hfact]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
      Finset.sum_congr rfl fun ap _ => Finset.sum_congr rfl fun b0 _ =>
      Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun bp _ => ?_
    simp only [hcond]; rfl
  have hwrap :
      (∑ x_1, ∑ x_2, ∑ x_3, ∑ y_1, ∑ x_4, ∑ x_5, ∑ x_6, ∑ y_2,
        if (∀ k : X, (blockEquiv d).symm (x_1, x_2, x_3, y_1) k = x k) ∧
           (∀ k : X, (blockEquiv d).symm (x_4, x_5, x_6, y_2) k = y k) ∧
           (∀ k, k ∉ X → (blockEquiv d).symm (x_1, x_2, x_3, y_1) k =
             (blockEquiv d).symm (x_4, x_5, x_6, y_2) k)
        then kron3 A B C ((blockEquiv d).symm (x_1, x_2, x_3, y_1))
               ((blockEquiv d).symm (x_4, x_5, x_6, y_2))
        else 0) =
      (∑ a0 : Fin (d 0), ∑ a1 : Fin (d 1), ∑ ap : Fin (d 2) × Fin (d 3),
        ∑ b0 : Fin (d 0), ∑ b1 : Fin (d 1), ∑ bp : Fin (d 2) × Fin (d 3),
          if (∀ k : X, (blockEquiv d).symm (a0, a1, ap) k = x k) ∧
             (∀ k : X, (blockEquiv d).symm (b0, b1, bp) k = y k) ∧
             (∀ k, k ∉ X → (blockEquiv d).symm (a0, a1, ap) k = (blockEquiv d).symm (b0, b1, bp) k)
          then kron3 A B C ((blockEquiv d).symm (a0, a1, ap)) ((blockEquiv d).symm (b0, b1, bp))
          else 0) := by
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ =>
      Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hwrap, heq]
  rcases hX with h0 | h1 | ⟨h2, h3⟩
  · have hz : (∑ a0, ∑ b0, if P0 a0 b0 then A a0 b0 else 0) = 0 := by
      have : ∀ a0 b0, P0 a0 b0 ↔ a0 = b0 := fun a0 b0 => by
        simp [P0, h0]
      simp_rw [this]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact hA
    rw [hz, zero_mul, zero_mul]
  · have hz : (∑ a1, ∑ b1, if P1 a1 b1 then B a1 b1 else 0) = 0 := by
      have : ∀ a1 b1, P1 a1 b1 ↔ a1 = b1 := fun a1 b1 => by
        simp [P1, h1]
      simp_rw [this]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact hB
    rw [hz, mul_zero, zero_mul]
  · have hz : (∑ ap, ∑ bp, if P23 ap bp then C ap bp else 0) = 0 := by
      have : ∀ ap bp, P23 ap bp ↔ ap = bp := fun ap bp => by
        simp [P23, h2, h3, Prod.ext_iff]
      simp_rw [this]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact hC
    rw [hz, mul_zero]

private lemma exists_herm0_frame (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) (hn : Module.finrank ℝ (Herm0 α) = n) :
    ∃ E : Fin n → Matrix α α ℂ,
      (∀ a, (E a).IsHermitian) ∧
      (∀ a, (E a).trace = 0) ∧
      (∀ z : Fin n → ℂ, (∑ a, z a • E a) = 0 → ∀ a, z a = 0) := by
  have : Module.Free ℝ (Herm0 α) := Module.Free.of_basis (Module.Basis.ofVectorSpace ℝ (Herm0 α))
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin n) ℝ (Herm0 α)) :=
    ⟨Module.finBasisOfFinrankEq ℝ (Herm0 α) hn⟩
  have hli : ∀ r : Fin n → ℝ, (∑ x, r x • b x) = 0 → ∀ a, r a = 0 := by
    intro r hr a
    have h := congrArg (fun v => (b.repr v) a) hr
    simp only [map_sum, map_smul, map_zero, Module.Basis.repr_self,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finsupp.coe_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Finsupp.single_apply] at h
    simpa using h
  refine ⟨fun a => (b a).1.1, fun a => (b a).1.2, ?_, ?_⟩
  · intro a
    have hre : (b a).1.1.trace.re = 0 := show traceReLin α (b a).1 = 0 from (b a).2
    have him : (b a).1.1.trace.im = 0 := by
      have hh : (b a).1.1.IsHermitian := (b a).1.2
      simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrArg Complex.im (congrFun (congrFun hh.eq i) i)
      simp at this; linarith
    exact Complex.ext hre him
  · exact complex_linearIndependent_of_herm (fun a => (b a).1.2) fun r hr a => by
      have hs : ∑ x, r x • b x = 0 := by
        apply Subtype.ext; apply Subtype.ext
        have h1 : (((∑ x, r x • b x : Herm0 α) : Herm α) : Matrix α α ℂ) =
            ∑ x, r x • (b x).1.1 := by
          rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
          rfl
        rw [h1]
        have h2 : (∑ x, r x • (b x).1.1) = ∑ x, (r x : ℂ) • (b x).1.1 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          ext i j; simp [Complex.real_smul]
        exact h2.trans hr
      exact hli r hs a

/-- Subspace of traceless-on-blocks Hermitian perturbations with dimension (d0^2-1)(d1^2-1)((d2 d3)^2-1). -/
lemma exists_perturbation_subspace (d : Fin 4 → ℕ) [Nonempty (Idx d)] :
    ∃ W : Submodule ℝ (Herm (Idx d)),
      Module.finrank ℝ W = (d 0 ^ 2 - 1) * (d 1 ^ 2 - 1) * ((d 2 * d 3) ^ 2 - 1) ∧
      ∀ Δ ∈ W, Δ.1.trace = 0 ∧
        ∀ X : Finset (Fin 4), (0 ∉ X ∨ 1 ∉ X ∨ (2 ∉ X ∧ 3 ∉ X)) →
          marginal X Δ.1 = 0 := by
  have : Nonempty (Fin (d 0)) := ⟨(Classical.arbitrary (Idx d)) 0⟩
  have : Nonempty (Fin (d 1)) := ⟨(Classical.arbitrary (Idx d)) 1⟩
  have : Nonempty (Fin (d 2) × Fin (d 3)) :=
    ⟨((Classical.arbitrary (Idx d)) 2, (Classical.arbitrary (Idx d)) 3)⟩
  let n0 := d 0 ^ 2 - 1
  let n1 := d 1 ^ 2 - 1
  let n23 := (d 2 * d 3) ^ 2 - 1
  have h0 : Module.finrank ℝ (Herm0 (Fin (d 0))) = n0 := by
    simpa [n0] using finrank_herm0 (Fin (d 0))
  have h1 : Module.finrank ℝ (Herm0 (Fin (d 1))) = n1 := by
    simpa [n1] using finrank_herm0 (Fin (d 1))
  have h23 : Module.finrank ℝ (Herm0 (Fin (d 2) × Fin (d 3))) = n23 := by
    simpa [n23, Fintype.card_prod] using finrank_herm0 (Fin (d 2) × Fin (d 3))
  obtain ⟨E0, hE0_herm, hE0_tr, hLI0⟩ := exists_herm0_frame (Fin (d 0)) n0 h0
  obtain ⟨E1, hE1_herm, hE1_tr, hLI1⟩ := exists_herm0_frame (Fin (d 1)) n1 h1
  obtain ⟨E23, hE23_herm, hE23_tr, hLI23⟩ := exists_herm0_frame (Fin (d 2) × Fin (d 3)) n23 h23
  let K (t : Fin n0 × Fin n1 × Fin n23) : Herm (Idx d) :=
    ⟨kron3 (E0 t.1) (E1 t.2.1) (E23 t.2.2),
      kron3_isHermitian (hE0_herm t.1) (hE1_herm t.2.1) (hE23_herm t.2.2)⟩
  let φ : (Fin n0 × Fin n1 × Fin n23 → ℝ) →ₗ[ℝ] Herm (Idx d) :=
    { toFun := fun f => ∑ t, f t • K t
      map_add' := fun f g => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hM : ∀ i j : Idx d, ∑ t : Fin n0 × Fin n1 × Fin n23,
        (f t : ℂ) * E0 t.1 (i 0) (j 0) * E1 t.2.1 (i 1) (j 1) * E23 t.2.2 (i 2, i 3) (j 2, j 3) = 0 := by
      intro i j
      have := congrFun (congrFun (congrArg Subtype.val hf) i) j
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Submodule.coe_zero, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
        Complex.real_smul, K, kron3] at this
      convert this using 1
      refine Finset.sum_congr rfl fun t _ => by ring
    have hstep1 : ∀ (a : Fin n0) (i1 j1 : Fin (d 1)) (i23 j23 : Fin (d 2) × Fin (d 3)),
        ∑ b : Fin n1, ∑ c : Fin n23, (f (a, b, c) : ℂ) * E1 b i1 j1 * E23 c i23 j23 = 0 := by
      intro a i1 j1 i23 j23
      apply hLI0 (fun a' => ∑ b : Fin n1, ∑ c : Fin n23,
        (f (a', b, c) : ℂ) * E1 b i1 j1 * E23 c i23 j23)
      ext i0 j0
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      have h := hM ((blockEquiv d).symm (i0, i1, i23)) ((blockEquiv d).symm (j0, j1, j23))
      have hb0 : ∀ (p0 : Fin (d 0)) (p1 : Fin (d 1)) (p23 : Fin (d 2) × Fin (d 3)),
          (blockEquiv d).symm (p0, p1, p23) 0 = p0 ∧
          (blockEquiv d).symm (p0, p1, p23) 1 = p1 ∧
          (blockEquiv d).symm (p0, p1, p23) 2 = p23.1 ∧
          (blockEquiv d).symm (p0, p1, p23) 3 = p23.2 := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
      simp only [(hb0 i0 i1 i23).1, (hb0 i0 i1 i23).2.1, (hb0 i0 i1 i23).2.2.1,
        (hb0 i0 i1 i23).2.2.2, (hb0 j0 j1 j23).1, (hb0 j0 j1 j23).2.1,
        (hb0 j0 j1 j23).2.2.1, (hb0 j0 j1 j23).2.2.2] at h
      rw [Fintype.sum_prod_type] at h
      simp_rw [Fintype.sum_prod_type] at h
      convert h using 1
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hstep2 : ∀ (a : Fin n0) (b : Fin n1) (i23 j23 : Fin (d 2) × Fin (d 3)),
        ∑ c : Fin n23, (f (a, b, c) : ℂ) * E23 c i23 j23 = 0 := by
      intro a b i23 j23
      apply hLI1 (fun b' => ∑ c : Fin n23, (f (a, b', c) : ℂ) * E23 c i23 j23)
      ext i1 j1
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      have h := hstep1 a i1 j1 i23 j23
      convert h using 1
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    funext ⟨a, b, c⟩
    have hc : (f (a, b, c) : ℂ) = 0 := by
      apply hLI23 (fun c' => (f (a, b, c') : ℂ))
      ext i23 j23
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      exact hstep2 a b i23 j23
    exact Complex.ofReal_eq_zero.mp hc
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    ring
  · rintro _ ⟨f, rfl⟩
    have hφ_val : (φ f).1 = ∑ t, (f t : ℂ) • (K t).1 := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      refine Finset.sum_congr rfl fun t _ => ?_
      ext i j; simp [Complex.real_smul]
    refine ⟨?_, ?_⟩
    · rw [hφ_val]
      simp only [Matrix.trace_sum, Matrix.trace_smul, K, kron3_trace, hE0_tr, zero_mul, smul_zero,
        Finset.sum_const_zero]
    · intro X hX
      rw [hφ_val, marginal_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [marginal_smul, marginal_kron3_eq_zero X hX _ _ _ (hE0_tr _) (hE1_tr _) (hE23_tr _),
        smul_zero]

/-- Subspace of Hermitian matrices supported on the diagonal indices S. -/
def suppHerm {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) : Submodule ℝ (Herm α) where
  carrier := {M | ∀ i j : α, (i ∉ S ∨ j ∉ S) → M.1 i j = 0}
  add_mem' ha hb i j hij := by simp [ha i j hij, hb i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ ha i j hij := by simp [ha i j hij]

lemma finrank_suppHerm {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    Module.finrank ℝ (suppHerm S) = S.card ^ 2 := by
  let toFun : suppHerm S →ₗ[ℝ] Herm S :=
    { toFun := fun M => ⟨fun i j => M.1.1 i.1 j.1, by
        ext i j
        change star (M.1.1 j.1 i.1) = M.1.1 i.1 j.1
        have h := congrFun (congrFun M.1.2.eq i.1) j.1
        rw [Matrix.conjTranspose_apply] at h
        exact h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invMat : Herm S → Matrix α α ℂ := fun N i j =>
    if hi : i ∈ S then if hj : j ∈ S then N.1 ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hinv_herm : ∀ N : Herm S, (invMat N).IsHermitian := by
    intro N
    rw [Matrix.IsHermitian]
    ext i j
    rw [Matrix.conjTranspose_apply]
    change star (invMat N j i) = invMat N i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [invMat, hi, hj]
    have h := congrFun (congrFun N.2.eq ⟨i, hi⟩) ⟨j, hj⟩
    rw [Matrix.conjTranspose_apply] at h
    exact h
  have hinv_supp : ∀ N : Herm S, ∀ i j : α, (i ∉ S ∨ j ∉ S) → invMat N i j = 0 := by
    intro N i j hij
    rcases hij with hi | hj
    · simp [invMat, hi]
    · simp [invMat, hj]
  let invFun : Herm S →ₗ[ℝ] suppHerm S :=
    { toFun := fun N => ⟨⟨invMat N, hinv_herm N⟩, hinv_supp N⟩
      map_add' := fun N₁ N₂ => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        change invMat (N₁ + N₂) i j = invMat N₁ i j + invMat N₂ i j
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [invMat, hi, hj]
      map_smul' := fun c N => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        change invMat (c • N) i j = c • invMat N i j
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [invMat, hi, hj, Complex.real_smul] }
  let eqv : suppHerm S ≃ₗ[ℝ] Herm S :=
    LinearEquiv.ofLinear toFun invFun
      (LinearMap.ext fun N => by
        apply Subtype.ext; ext i j
        change invMat N i.1 j.1 = N.1 i j
        simp [invMat, i.2, j.2])
      (LinearMap.ext fun M => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        change invMat (toFun M) i j = M.1.1 i j
        by_cases hi : i ∈ S
        · by_cases hj : j ∈ S
          · change (if hi' : i ∈ S then if hj' : j ∈ S then M.1.1 i j else 0 else 0) = M.1.1 i j
            simp [hi, hj]
          · simp [invMat, hi, hj, M.2 i j (Or.inr hj)]
        · simp [invMat, hi, M.2 i j (Or.inl hi)])
  rw [eqv.finrank_eq, finrank_herm S, Fintype.card_coe]

end

end OMA.P_qzy_r2_h1

open OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy
open OMA.P_qzy_r2_h1
open Finset BigOperators Matrix
open scoped ComplexOrder Matrix

theorem OMA.solution : OMA.R_quantum_zhang_yeung_inequality_von_neumann_entropy_R2.H1 := by
  intro d ρ hpsd htr hdim
  classical
  have hpos_rhs : 0 < (d 0 ^ 2 - 1) * (d 1 ^ 2 - 1) * ((d 2 * d 3) ^ 2 - 1) := by
    have hr_le : ρ.rank ≤ Fintype.card (Idx d) := Matrix.rank_le_card_height ρ
    have hcard : Fintype.card (Idx d) = d 0 * d 1 * d 2 * d 3 := by
      rw [Fintype.card_pi, Fin.prod_univ_four]
      simp only [Fintype.card_fin]
    have hr_sq : ρ.rank ^ 2 ≤ (d 0 * d 1 * d 2 * d 3) ^ 2 := by
      rw [← hcard]; exact Nat.pow_le_pow_left hr_le 2
    omega
  have hd0 : 2 ≤ d 0 := by
    by_contra h; have : d 0 ^ 2 - 1 = 0 := by interval_cases d 0 <;> decide
    simp [this] at hpos_rhs
  have hd1 : 2 ≤ d 1 := by
    by_contra h; have : d 1 ^ 2 - 1 = 0 := by interval_cases d 1 <;> decide
    simp [this] at hpos_rhs
  have hd23 : 2 ≤ d 2 * d 3 := by
    by_contra h
    have : (d 2 * d 3) ^ 2 - 1 = 0 := by
      have : d 2 * d 3 ≤ 1 := by omega
      interval_cases (d 2 * d 3) <;> decide
    simp [this] at hpos_rhs
  have hd2 : 1 ≤ d 2 := by nlinarith
  have hd3 : 1 ≤ d 3 := by nlinarith
  have : Nonempty (Idx d) := ⟨fun k => ⟨0, by fin_cases k <;> dsimp <;> omega⟩⟩
  let hH : ρ.IsHermitian := hpsd.isHermitian
  let u : Matrix.unitaryGroup (Idx d) ℂ := hH.eigenvectorUnitary
  let lam : Idx d → ℝ := hH.eigenvalues
  have hdiag : (u : Matrix (Idx d) (Idx d) ℂ)ᴴ * ρ * (u : Matrix (Idx d) (Idx d) ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    have hs := hH.spectral_theorem
    have hu1 : (u : Matrix (Idx d) (Idx d) ℂ)ᴴ * (u : Matrix (Idx d) (Idx d) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp u.2
    have hu2 : (u : Matrix (Idx d) (Idx d) ℂ) * (u : Matrix (Idx d) (Idx d) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.2
    rw [hs]
    calc (u : Matrix (Idx d) (Idx d) ℂ)ᴴ *
          ((u : Matrix (Idx d) (Idx d) ℂ) * Matrix.diagonal (RCLike.ofReal ∘ lam) *
            (star (u : Matrix (Idx d) (Idx d) ℂ))) * (u : Matrix (Idx d) (Idx d) ℂ)
        = ((u : Matrix (Idx d) (Idx d) ℂ)ᴴ * (u : Matrix (Idx d) (Idx d) ℂ)) *
          Matrix.diagonal (RCLike.ofReal ∘ lam) *
          ((u : Matrix (Idx d) (Idx d) ℂ)ᴴ * (u : Matrix (Idx d) (Idx d) ℂ)) := by
            simp only [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ lam) := by rw [hu1, Matrix.one_mul, Matrix.mul_one]
  have hρ_eq : ρ = (u : Matrix (Idx d) (Idx d) ℂ) * Matrix.diagonal (RCLike.ofReal ∘ lam) *
      (u : Matrix (Idx d) (Idx d) ℂ)ᴴ := by
    have hu2 : (u : Matrix (Idx d) (Idx d) ℂ) * (u : Matrix (Idx d) (Idx d) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.2
    calc ρ = 1 * ρ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((u : Matrix (Idx d) (Idx d) ℂ) * (u : Matrix (Idx d) (Idx d) ℂ)ᴴ) * ρ *
          ((u : Matrix (Idx d) (Idx d) ℂ) * (u : Matrix (Idx d) (Idx d) ℂ)ᴴ) := by rw [hu2]
      _ = (u : Matrix (Idx d) (Idx d) ℂ) *
          ((u : Matrix (Idx d) (Idx d) ℂ)ᴴ * ρ * (u : Matrix (Idx d) (Idx d) ℂ)) *
          (u : Matrix (Idx d) (Idx d) ℂ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hdiag]
  have hlam_nn : ∀ i, 0 ≤ lam i := hpsd.eigenvalues_nonneg
  let S : Finset (Idx d) := univ.filter fun i => lam i ≠ 0
  have hrank_ρ : ρ.rank = S.card := by
    have hu1 : (u : Matrix (Idx d) (Idx d) ℂ)ᴴ * (u : Matrix (Idx d) (Idx d) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp u.2
    have hu2 : (u : Matrix (Idx d) (Idx d) ℂ) * (u : Matrix (Idx d) (Idx d) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.2
    have hu_det : IsUnit (u : Matrix (Idx d) (Idx d) ℂ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨u.1, u.1ᴴ, hu2, hu1⟩, rfl⟩
    have huh_det : IsUnit (u : Matrix (Idx d) (Idx d) ℂ)ᴴ.det := by
      rw [Matrix.det_conjTranspose]; exact hu_det.star
    have hr1 : ρ.rank = (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ lam)).rank := by
      rw [hρ_eq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ huh_det,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu_det]
    rw [hr1, Matrix.rank_diagonal, Fintype.card_subtype]
    congr 1; ext i; simp [S]
  have hS_ne : S.Nonempty := by
    have hpos : 0 < ρ.rank := by
      by_contra h
      have hz : ρ = 0 := by
        have hrg : LinearMap.range ρ.mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h)
        ext i j
        have hcol : ρ.mulVecLin (Pi.single j 1) = 0 := by
          have hm : ρ.mulVecLin (Pi.single j 1) ∈ LinearMap.range ρ.mulVecLin := ⟨_, rfl⟩
          rwa [hrg, Submodule.mem_bot] at hm
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using congrFun hcol i
      rw [hz, Matrix.trace_zero] at htr
      exact zero_ne_one htr
    exact Finset.card_pos.mp (hrank_ρ ▸ hpos)
  -- Conjugation linear equiv on Herm (Idx d): M ↦ u * M * uᴴ
  have hconj_herm : ∀ M : Matrix (Idx d) (Idx d) ℂ, M.IsHermitian →
      ((u : Matrix (Idx d) (Idx d) ℂ) * M * (u : Matrix (Idx d) (Idx d) ℂ)ᴴ).IsHermitian := by
    intro M hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  have hconj_inv_herm : ∀ M : Matrix (Idx d) (Idx d) ℂ, M.IsHermitian →
      ((u : Matrix (Idx d) (Idx d) ℂ)ᴴ * M * (u : Matrix (Idx d) (Idx d) ℂ)).IsHermitian := by
    intro M hM
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hM.eq, Matrix.mul_assoc]
  let uM : Matrix (Idx d) (Idx d) ℂ := u
  have hu1 : uMᴴ * uM = 1 := by
    simpa [uM, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp u.2
  have hu2 : uM * uMᴴ = 1 := by
    simpa [uM, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.2
  let conjU : Herm (Idx d) ≃ₗ[ℝ] Herm (Idx d) :=
    LinearEquiv.ofLinear
      { toFun := fun M => ⟨uM * M.1 * uMᴴ, hconj_herm M.1 M.2⟩
        map_add' := fun M N => Subtype.ext (by
          change uM * (M.1 + N.1) * uMᴴ = uM * M.1 * uMᴴ + uM * N.1 * uMᴴ
          rw [Matrix.mul_add, Matrix.add_mul])
        map_smul' := fun c M => Subtype.ext (by
          change uM * (c • M.1) * uMᴴ = c • (uM * M.1 * uMᴴ)
          rw [Matrix.mul_smul, Matrix.smul_mul]) }
      { toFun := fun M => ⟨uMᴴ * M.1 * uM, hconj_inv_herm M.1 M.2⟩
        map_add' := fun M N => Subtype.ext (by
          change uMᴴ * (M.1 + N.1) * uM = uMᴴ * M.1 * uM + uMᴴ * N.1 * uM
          rw [Matrix.mul_add, Matrix.add_mul])
        map_smul' := fun c M => Subtype.ext (by
          change uMᴴ * (c • M.1) * uM = c • (uMᴴ * M.1 * uM)
          rw [Matrix.mul_smul, Matrix.smul_mul]) }
      (LinearMap.ext fun M => Subtype.ext (by
        change uM * (uMᴴ * M.1 * uM) * uMᴴ = M.1
        calc uM * (uMᴴ * M.1 * uM) * uMᴴ
            = (uM * uMᴴ) * M.1 * (uM * uMᴴ) := by simp only [Matrix.mul_assoc]
          _ = M.1 := by rw [hu2, Matrix.one_mul, Matrix.mul_one]))
      (LinearMap.ext fun M => Subtype.ext (by
        change uMᴴ * (uM * M.1 * uMᴴ) * uM = M.1
        calc uMᴴ * (uM * M.1 * uMᴴ) * uM
            = (uMᴴ * uM) * M.1 * (uMᴴ * uM) := by simp only [Matrix.mul_assoc]
          _ = M.1 := by rw [hu1, Matrix.one_mul, Matrix.mul_one]))
  let U : Submodule ℝ (Herm (Idx d)) := (suppHerm S).map conjU.toLinearMap
  have hfin_U : Module.finrank ℝ U = ρ.rank ^ 2 := by
    rw [LinearEquiv.finrank_map_eq conjU (suppHerm S), finrank_suppHerm, hrank_ρ]
  obtain ⟨W, hfin_W, hW_prop⟩ := exists_perturbation_subspace d
  have hfin_amb : Module.finrank ℝ (Herm (Idx d)) = (d 0 * d 1 * d 2 * d 3) ^ 2 := by
    rw [finrank_herm, Fintype.card_pi, Fin.prod_univ_four]
    simp only [Fintype.card_fin]
  have hinf_pos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (Herm (Idx d))) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hle : Module.finrank ℝ (U ⊔ W : Submodule ℝ (Herm (Idx d))) ≤
        Module.finrank ℝ (Herm (Idx d)) := Submodule.finrank_le _
    rw [hfin_U, hfin_W] at hgrass
    rw [hfin_amb] at hle
    omega
  have hinf_ne : ∃ Δ : Herm (Idx d), Δ ∈ U ∧ Δ ∈ W ∧ Δ ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : (U ⊓ W : Submodule ℝ (Herm (Idx d))) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact h x hx.1 hx.2
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨Δ, hΔU, hΔW, hΔne⟩ := hinf_ne
  obtain ⟨M, hMsupp, hΔ_eq⟩ := hΔU
  have hΔ_val : Δ.1 = (u : Matrix _ _ ℂ) * M.1 * (u : Matrix _ _ ℂ)ᴴ :=
    (congrArg Subtype.val hΔ_eq).symm
  have hM_ne : M.1 ≠ 0 := fun hz => hΔne (Subtype.ext (by rw [hΔ_val, hz, Matrix.mul_zero, Matrix.zero_mul]; rfl))
  -- Build N : Matrix S S ℂ with N i j = M i j / (sqrt(lam i) * sqrt(lam j))
  let N : Matrix S S ℂ := fun i j =>
    M.1 i.1 j.1 / ((Real.sqrt (lam i.1) * Real.sqrt (lam j.1) : ℝ) : ℂ)
  have hlam_pos : ∀ i : S, 0 < lam i.1 := fun i =>
    lt_of_le_of_ne (hlam_nn i.1) (Ne.symm (Finset.mem_filter.mp i.2).2)
  have hsqrt_pos : ∀ i : S, 0 < Real.sqrt (lam i.1) := fun i => Real.sqrt_pos.mpr (hlam_pos i)
  have hN_herm : N.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    rw [Matrix.conjTranspose_apply]
    change star (M.1 j.1 i.1 / ((Real.sqrt (lam j.1) * Real.sqrt (lam i.1) : ℝ) : ℂ)) =
      M.1 i.1 j.1 / ((Real.sqrt (lam i.1) * Real.sqrt (lam j.1) : ℝ) : ℂ)
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal]
    have hM := congrFun (congrFun M.2.eq i.1) j.1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hM
    rw [hM, mul_comm (Real.sqrt (lam j.1))]
  have hN_ne : N ≠ 0 := by
    intro hz
    apply hM_ne
    ext i j
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have h := congrFun (congrFun hz ⟨i, hi⟩) ⟨j, hj⟩
        simp only [N, Matrix.zero_apply, div_eq_zero_iff] at h
        refine h.resolve_right ?_
        exact_mod_cast (mul_pos (hsqrt_pos ⟨i, hi⟩) (hsqrt_pos ⟨j, hj⟩)).ne'
      · exact hMsupp i j (Or.inr hj)
    · exact hMsupp i j (Or.inl hi)
  -- Ensure N0 has a negative eigenvalue by possibly negating Δ
  have hex_neg_or_pos : ∃ k : S, hN_herm.eigenvalues k ≠ 0 := by
    by_contra h
    push Not at h
    apply hN_ne
    rw [hN_herm.spectral_theorem, Unitary.conjStarAlgAut_apply]
    have hd : Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hN_herm.eigenvalues) = (0 : Matrix S S ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, h]
    rw [hd, Matrix.mul_zero, Matrix.zero_mul]
  let sgn : ℝ := if ∃ k : S, hN_herm.eigenvalues k < 0 then 1 else -1
  let Δ0 : Herm (Idx d) := sgn • Δ
  let M0 : Herm (Idx d) := sgn • M
  let N0 : Matrix S S ℂ := (sgn : ℂ) • N
  have hN0_herm : N0.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hN_herm.eq, Complex.star_def,
      Complex.conj_ofReal]
  have hΔ0_W : Δ0 ∈ W := W.smul_mem sgn hΔW
  have hM0_supp : ∀ i j : Idx d, (i ∉ S ∨ j ∉ S) → M0.1 i j = 0 := fun i j hij => by
    change sgn • M.1 i j = 0; simp [hMsupp i j hij]
  have hΔ0_val : Δ0.1 = (u : Matrix _ _ ℂ) * M0.1 * (u : Matrix _ _ ℂ)ᴴ := by
    change (sgn : ℂ) • Δ.1 = (u : Matrix _ _ ℂ) * ((sgn : ℂ) • M.1) * (u : Matrix _ _ ℂ)ᴴ
    rw [hΔ_val, Matrix.mul_smul, Matrix.smul_mul]
  have hN0_not_psd : ¬ N0.PosSemidef := by
    intro hpsd0
    have hquad_pos : ∀ (k : S) (c : ℝ),
        star (hN_herm.eigenvectorBasis k) ⬝ᵥ (N *ᵥ hN_herm.eigenvectorBasis k) =
          (hN_herm.eigenvalues k : ℂ) := by
      intro k _
      have hv := hN_herm.mulVec_eigenvectorBasis k
      have hn : star (hN_herm.eigenvectorBasis k).ofLp ⬝ᵥ (hN_herm.eigenvectorBasis k).ofLp = 1 := by
        have h1 := hN_herm.eigenvectorBasis.orthonormal.1 k
        have hi : @inner ℂ _ _ (hN_herm.eigenvectorBasis k) (hN_herm.eigenvectorBasis k) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, h1]; simp
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
        rw [dotProduct_comm]
        exact hi
      rw [hv, dotProduct_smul, hn, Complex.real_smul, mul_one]
    by_cases hneg : ∃ k : S, hN_herm.eigenvalues k < 0
    · obtain ⟨k, hk⟩ := hneg
      have hs : sgn = 1 := if_pos ⟨k, hk⟩
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd0).2 (hN_herm.eigenvectorBasis k).ofLp
      have hev : star (hN_herm.eigenvectorBasis k).ofLp ⬝ᵥ (N0 *ᵥ (hN_herm.eigenvectorBasis k).ofLp) =
          (hN_herm.eigenvalues k : ℂ) := by
        rw [show N0 = N by simp [N0, hs]]
        exact hquad_pos k 0
      rw [hev] at hq
      have hge : 0 ≤ hN_herm.eigenvalues k := by exact_mod_cast hq
      linarith
    · obtain ⟨k, hk⟩ := hex_neg_or_pos
      have hpos : 0 < hN_herm.eigenvalues k :=
        lt_of_le_of_ne (le_of_not_gt fun h => hneg ⟨k, h⟩) hk.symm
      have hs : sgn = -1 := if_neg hneg
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd0).2 (hN_herm.eigenvectorBasis k).ofLp
      have hev : star (hN_herm.eigenvectorBasis k).ofLp ⬝ᵥ (N0 *ᵥ (hN_herm.eigenvectorBasis k).ofLp) =
          (-(hN_herm.eigenvalues k) : ℂ) := by
        rw [show N0 = -N by simp [N0, hs], Matrix.neg_mulVec, dotProduct_neg, hquad_pos k 0]
      rw [hev] at hq
      have hge : 0 ≤ -hN_herm.eigenvalues k := by exact_mod_cast hq
      linarith
  have hN0_has_neg : ∃ k : S, hN0_herm.eigenvalues k < 0 := by
    by_contra hall
    push Not at hall
    apply hN0_not_psd
    let vU : Matrix.unitaryGroup S ℂ := hN0_herm.eigenvectorUnitary
    have hD : (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hN0_herm.eigenvalues)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k
      change (0 : ℂ) ≤ ((hN0_herm.eigenvalues k : ℝ) : ℂ)
      exact_mod_cast hall k
    have hmul : N0 = ((vU : Matrix S S ℂ)ᴴ)ᴴ *
        Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ hN0_herm.eigenvalues) *
        (vU : Matrix S S ℂ)ᴴ := by
      have h := hN0_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
      rw [Matrix.conjTranspose_conjTranspose]
      exact h
    rw [hmul]
    exact hD.conjTranspose_mul_mul_same (vU : Matrix S S ℂ)ᴴ
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨k0, _, hk0_min⟩ := Finset.exists_min_image univ (fun k : S => hN0_herm.eigenvalues k) univ_nonempty
  have hμ_neg : hN0_herm.eigenvalues k0 < 0 := by
    obtain ⟨k, hk⟩ := hN0_has_neg
    exact lt_of_le_of_lt (hk0_min k (mem_univ k)) hk
  let t0 : ℝ := -1 / hN0_herm.eigenvalues k0
  have ht0_pos : 0 < t0 := div_pos_of_neg_of_neg (by norm_num) hμ_neg
  let B : Matrix S S ℂ := (1 : Matrix S S ℂ) + (t0 : ℂ) • N0
  have hB_psd : B.PosSemidef := by
    let vU : Matrix.unitaryGroup S ℂ := hN0_herm.eigenvectorUnitary
    have hvu2 : (vU : Matrix S S ℂ) * (vU : Matrix S S ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp vU.2
    have hB_eq : B = (vU : Matrix S S ℂ) *
        Matrix.diagonal (fun k : S => ((1 + t0 * hN0_herm.eigenvalues k : ℝ) : ℂ)) *
        (vU : Matrix S S ℂ)ᴴ := by
      have hN0s : N0 = (vU : Matrix S S ℂ) *
          Matrix.diagonal (RCLike.ofReal ∘ hN0_herm.eigenvalues) * (vU : Matrix S S ℂ)ᴴ := by
        have h := hN0_herm.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h
        rw [Matrix.star_eq_conjTranspose] at h
        exact h
      calc B = (1 : Matrix S S ℂ) + (t0 : ℂ) • N0 := rfl
        _ = (vU : Matrix S S ℂ) * (1 : Matrix S S ℂ) * (vU : Matrix S S ℂ)ᴴ +
            (t0 : ℂ) • ((vU : Matrix S S ℂ) *
              Matrix.diagonal (RCLike.ofReal ∘ hN0_herm.eigenvalues) * (vU : Matrix S S ℂ)ᴴ) := by
              rw [Matrix.mul_one, hvu2, ← hN0s]
        _ = (vU : Matrix S S ℂ) * (1 + (t0 : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hN0_herm.eigenvalues)) *
              (vU : Matrix S S ℂ)ᴴ := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = (vU : Matrix S S ℂ) *
              Matrix.diagonal (fun k : S => ((1 + t0 * hN0_herm.eigenvalues k : ℝ) : ℂ)) *
              (vU : Matrix S S ℂ)ᴴ := by
                congr 2; ext i j
                by_cases hij : i = j <;>
                  simp [hij, Function.comp_apply, Complex.ofReal_add, Complex.ofReal_one,
                    Complex.ofReal_mul]
    have hD_psd : (Matrix.diagonal (fun k : S => ((1 + t0 * hN0_herm.eigenvalues k : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k
      have hnn : 0 ≤ 1 + t0 * hN0_herm.eigenvalues k := by
        have hle := hk0_min k (mem_univ k)
        have hmul : t0 * hN0_herm.eigenvalues k0 = -1 := by
          dsimp [t0]; field_simp [hμ_neg.ne]
        nlinarith
      exact_mod_cast hnn
    have hB_mul : B = ((vU : Matrix S S ℂ)ᴴ)ᴴ *
        Matrix.diagonal (fun k : S => ((1 + t0 * hN0_herm.eigenvalues k : ℝ) : ℂ)) *
        (vU : Matrix S S ℂ)ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]; exact hB_eq
    rw [hB_mul]
    exact hD_psd.conjTranspose_mul_mul_same (vU : Matrix S S ℂ)ᴴ
  let P : Matrix (Idx d) (Idx d) ℂ :=
    Matrix.diagonal (RCLike.ofReal ∘ lam) + (t0 : ℂ) • M0.1
  let σ : Matrix (Idx d) (Idx d) ℂ := ρ + (t0 : ℂ) • Δ0.1
  have hσ_eq : σ = (u : Matrix _ _ ℂ) * P * (u : Matrix _ _ ℂ)ᴴ := by
    simp only [σ, P, hρ_eq, hΔ0_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hP_entry : ∀ i j : Idx d,
      P i j = if hi : i ∈ S then if hj : j ∈ S then
        ((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) * B ⟨i, hi⟩ ⟨j, hj⟩
        else 0 else 0 := by
    intro i j
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · rw [dif_pos hi, dif_pos hj]
        have hs1 : ((Real.sqrt (lam i) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hsqrt_pos ⟨i, hi⟩).ne'
        have hs2 : ((Real.sqrt (lam j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hsqrt_pos ⟨j, hj⟩).ne'
        have hM0_ij : M0.1 i j = (sgn : ℂ) * M.1 i j := by
          change (sgn • M.1) i j = _
          simp [Matrix.smul_apply, Complex.real_smul]
        have hB_ij : B ⟨i, hi⟩ ⟨j, hj⟩ = (if i = j then (1 : ℂ) else 0) +
            (t0 : ℂ) * ((sgn : ℂ) * (M.1 i j / ((Real.sqrt (lam i) : ℝ) * (Real.sqrt (lam j) : ℝ) : ℂ))) := by
          have h1 : (1 : Matrix S S ℂ) ⟨i, hi⟩ ⟨j, hj⟩ = if i = j then (1 : ℂ) else 0 := by
            by_cases hij : i = j
            · subst hij; simp
            · have hne : (⟨i, hi⟩ : S) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
              simp [hij, hne]
          have h2 : N0 ⟨i, hi⟩ ⟨j, hj⟩ =
              (sgn : ℂ) * (M.1 i j / ((Real.sqrt (lam i) : ℝ) * (Real.sqrt (lam j) : ℝ) : ℂ)) := by
            change ((sgn : ℂ) • N) ⟨i, hi⟩ ⟨j, hj⟩ = _
            rw [Matrix.smul_apply, smul_eq_mul]
            exact congrArg ((sgn : ℂ) * ·) (by
              change M.1 i j / ((Real.sqrt (lam i) * Real.sqrt (lam j) : ℝ) : ℂ) = _
              rw [Complex.ofReal_mul])
          change (1 : Matrix S S ℂ) ⟨i, hi⟩ ⟨j, hj⟩ + (t0 : ℂ) * N0 ⟨i, hi⟩ ⟨j, hj⟩ = _
          rw [h1, h2]
        have hP_ij : P i j = (if i = j then (lam i : ℂ) else 0) + (t0 : ℂ) * ((sgn : ℂ) * M.1 i j) := by
          change Matrix.diagonal (RCLike.ofReal ∘ lam) i j + (t0 : ℂ) * M0.1 i j = _
          rw [hM0_ij, Matrix.diagonal_apply]
          by_cases hij : i = j <;> simp [hij]
        rw [hP_ij, hB_ij, Complex.ofReal_mul]
        by_cases hij : i = j
        · subst hij
          simp only [if_true]
          have hsq : ((Real.sqrt (lam i) : ℝ) : ℂ) ^ 2 = (lam i : ℂ) := by
            rw [sq]; exact_mod_cast Real.mul_self_sqrt (hlam_nn i)
          field_simp [hs1]
          rw [hsq]
        · simp only [hij, if_false, zero_add]
          field_simp [hs1, hs2]
      · rw [dif_pos hi, dif_neg hj]
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        change Matrix.diagonal (RCLike.ofReal ∘ lam) i j + (t0 : ℂ) * M0.1 i j = 0
        rw [Matrix.diagonal_apply_ne _ hne, hM0_supp i j (Or.inr hj), mul_zero, add_zero]
    · have hli : lam i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨mem_univ i, hne⟩)
      rw [dif_neg hi]
      change Matrix.diagonal (RCLike.ofReal ∘ lam) i j + (t0 : ℂ) * M0.1 i j = 0
      rw [hM0_supp i j (Or.inl hi), mul_zero, add_zero, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [hli]
      · simp [hij]
  have hP_psd : P.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, M0.2.eq,
        Matrix.diagonal_conjTranspose, Complex.star_def, Complex.conj_ofReal]
      congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
    · intro x
      let y : S → ℂ := fun i => ((Real.sqrt (lam i.1) : ℝ) : ℂ) * x i.1
      have hquad : star x ⬝ᵥ (P *ᵥ x) = star y ⬝ᵥ (B *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [← Finset.sum_coe_sort S]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hP_entry i.1 j.1]
            simp only [i.2, j.2, dite_true, y, star_mul', Complex.star_def, Complex.conj_ofReal]
            rw [Complex.ofReal_mul]; ring
          · intro j _ hj; rw [hP_entry i.1 j]; simp [i.2, hj]
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hP_entry i j]; simp [hi]
      rw [hquad]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB_psd).2 y
  have hσ_psd : σ.PosSemidef := by
    have hmul : σ = (uMᴴ)ᴴ * P * uMᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]; exact hσ_eq
    rw [hmul]
    exact hP_psd.conjTranspose_mul_mul_same uMᴴ
  have hσ_tr : σ.trace = 1 := by
    simp only [σ, Matrix.trace_add, Matrix.trace_smul, htr, (hW_prop Δ0 hΔ0_W).1, smul_zero, add_zero]
  have hσ_marg : ∀ X : Finset (Fin 4), (0 ∉ X ∨ 1 ∉ X ∨ (2 ∉ X ∧ 3 ∉ X)) →
      marginal X σ = marginal X ρ := by
    intro X hX
    simp only [σ, marginal_add, marginal_smul, (hW_prop Δ0 hΔ0_W).2 X hX, smul_zero, add_zero]
  -- Rank strictly drops: ker(diag lam) ⊊ ker(P)
  have hP_rank_lt : P.rank < (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ lam)).rank := by
    have hker_sub : LinearMap.ker (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ lam)).mulVecLin ≤
        LinearMap.ker P.mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      have hxS : ∀ i ∈ S, x i = 0 := by
        intro i hi
        have h := congrFun hx i
        simp only [Matrix.mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          Pi.zero_apply, mul_eq_zero] at h
        exact h.resolve_left (by exact_mod_cast (Finset.mem_filter.mp hi).2)
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hP_entry i j]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, hxS]
    let v : S → ℂ := hN0_herm.eigenvectorBasis k0
    have hv_ker : B *ᵥ v = 0 := by
      have hNv : N0 *ᵥ v = ((hN0_herm.eigenvalues k0 : ℝ) : ℂ) • v :=
        hN0_herm.mulVec_eigenvectorBasis k0
      ext i
      simp only [B, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hNv, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hmul : t0 * hN0_herm.eigenvalues k0 = -1 := by dsimp [t0]; field_simp [hμ_neg.ne]
      have hmulC : (t0 : ℂ) * (hN0_herm.eigenvalues k0 : ℂ) = -1 := by exact_mod_cast hmul
      linear_combination (v i) * hmulC
    have hv_ne : v ≠ 0 := by
      intro hz
      have h1 : ‖hN0_herm.eigenvectorBasis k0‖ = 1 := hN0_herm.eigenvectorBasis.orthonormal.1 k0
      have hz' : hN0_herm.eigenvectorBasis k0 = 0 := by
        ext i; exact congrFun hz i
      rw [hz', norm_zero] at h1
      exact zero_ne_one h1
    let w : Idx d → ℂ := fun i =>
      if hi : i ∈ S then v ⟨i, hi⟩ / ((Real.sqrt (lam i) : ℝ) : ℂ) else 0
    have hw_in_P : w ∈ LinearMap.ker P.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hi : i ∈ S
      · rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [← Finset.sum_coe_sort S]
          have hsum : (∑ j : S, P i j.1 * w j.1) =
              ((Real.sqrt (lam i) : ℝ) : ℂ) * (B *ᵥ v) ⟨i, hi⟩ := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hP_entry i j.1]
            simp only [hi, j.2, dite_true, w]
            have hsj : ((Real.sqrt (lam j.1) : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (hsqrt_pos j).ne'
            rw [Complex.ofReal_mul]; field_simp [hsj]
          rw [hsum, hv_ker, Pi.zero_apply, mul_zero]
        · intro j _ hj; rw [hP_entry i j]; simp [hi, hj]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [hP_entry i j]; simp [hi]
    have hw_not_D : w ∉ LinearMap.ker (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ lam)).mulVecLin := by
      intro hwD
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hwD
      apply hv_ne; funext i
      have h := congrFun hwD i.1
      simp only [Matrix.mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Pi.zero_apply, w, i.2, dite_true, mul_eq_zero, div_eq_zero_iff] at h
      rcases h with hl | hv0 | hs0
      · exact absurd (by exact_mod_cast hl) (hlam_pos i).ne'
      · exact hv0
      · exact absurd (by exact_mod_cast hs0) (hsqrt_pos i).ne'
    have hker_ltC : Module.finrank ℂ (LinearMap.ker (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ lam)).mulVecLin) <
        Module.finrank ℂ (LinearMap.ker P.mulVecLin) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hker_sub fun heq => hw_not_D (heq ▸ hw_in_P))
    have h1 := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ lam)).mulVecLin
    change Module.finrank ℂ (LinearMap.range P.mulVecLin) <
      Module.finrank ℂ (LinearMap.range (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ lam)).mulVecLin)
    omega
  have hσ_rank_lt : σ.rank < ρ.rank := by
    have hu1 : (u : Matrix (Idx d) (Idx d) ℂ)ᴴ * (u : Matrix (Idx d) (Idx d) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp u.2
    have hu2 : (u : Matrix (Idx d) (Idx d) ℂ) * (u : Matrix (Idx d) (Idx d) ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp u.2
    have hu_det : IsUnit (u : Matrix (Idx d) (Idx d) ℂ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨u.1, u.1ᴴ, hu2, hu1⟩, rfl⟩
    have huh_det : IsUnit (u : Matrix (Idx d) (Idx d) ℂ)ᴴ.det := by
      rw [Matrix.det_conjTranspose]; exact hu_det.star
    have hrσ : σ.rank = P.rank := by
      rw [hσ_eq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ huh_det,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu_det]
    have hrρ : ρ.rank = (Matrix.diagonal ((RCLike.ofReal (K := ℂ)) ∘ lam)).rank := by
      rw [hρ_eq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ huh_det,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu_det]
    rw [hrσ, hrρ]; exact hP_rank_lt
  exact ⟨σ, hσ_psd, hσ_tr, hσ_rank_lt, hσ_marg⟩
