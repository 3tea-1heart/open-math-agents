import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Leaf A of the Erdős #128 R2 tree (7-cell `Fin 4 × Bool` matrix LP, `37 n ≤ 125 d`).

Proof outline.
* `leaf` normalises the natural-number data by `n` and reduces it to `core`, a statement over ℚ
  with masses `x, d, f₁, f₂, f₃` and ten aggregated edge densities.
* `core` sorts `f₁ ≥ f₂ ≥ f₃` (`core_sorted`). The parameter box is split by the signs of five
  hyperplanes and by bisection into 104 polytopes (`TOP`, a tree of `Tr.sp` nodes).
* Every polytope carries a certificate, checked by the kernel (`decide +kernel`, one `okN` per
  polytope): either a Farkas certificate that it is empty, or affine multipliers for the
  fractional test vectors (`patX`, `patF1`–`patF3`) and the edge constraints, together with
  Handelman certificates (products of the region forms) that every edge coefficient is
  non-negative and that the total is positive on the polytope.
* `okTree_sound` / `okLeaf_sound` prove once that a passing certificate gives `False`.
  Integers are pairs of naturals (`Z`), so the kernel only does `Nat` arithmetic.
-/

open scoped BigOperators
open Finset

namespace Erdos128LeafA

/-- The quadratic form of a symmetric cell matrix with the leaf's zero pattern. -/
lemma quad_expand (B : Fin 4 × Bool → Fin 4 × Bool → ℚ) (W : Fin 4 × Bool → ℚ)
    (hs : ∀ i j, B i j = B j i)
    (hz : ∀ i j : Fin 4 × Bool, i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true) → B i j = 0)
    (h0 : ∀ j, B (0, true) j = 0) :
    ∑ i, ∑ j, B i j * W i * W j =
      2 * (W (0, false) * (W (1, false) * B (0, false) (1, false) + W (2, false) * B (0, false) (2, false)
            + W (3, false) * B (0, false) (3, false) + W (1, true) * B (0, false) (1, true)
            + W (2, true) * B (0, false) (2, true) + W (3, true) * B (0, false) (3, true))
        + W (1, false) * W (2, false) * B (1, false) (2, false)
        + W (1, false) * W (3, false) * B (1, false) (3, false)
        + W (2, false) * W (3, false) * B (2, false) (3, false)
        + W (1, false) * (W (2, true) * B (1, false) (2, true) + W (3, true) * B (1, false) (3, true))
        + W (2, false) * (W (1, true) * B (2, false) (1, true) + W (3, true) * B (2, false) (3, true))
        + W (3, false) * (W (1, true) * B (3, false) (1, true) + W (2, true) * B (3, false) (2, true))) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool]
  have q1 : B (0, false) (0, false) = 0 := hz _ _ (Or.inl rfl)
  have q2 : B (0, false) (0, true) = 0 := by rw [hs]; exact h0 _
  have q9 : B (0, true) (0, false) = 0 := h0 _
  have q10 : B (0, true) (0, true) = 0 := h0 _
  have q11 : B (0, true) (1, false) = 0 := h0 _
  have q12 : B (0, true) (1, true) = 0 := h0 _
  have q13 : B (0, true) (2, false) = 0 := h0 _
  have q14 : B (0, true) (2, true) = 0 := h0 _
  have q15 : B (0, true) (3, false) = 0 := h0 _
  have q16 : B (0, true) (3, true) = 0 := h0 _
  have q17 : B (1, false) (0, false) = B (0, false) (1, false) := hs _ _
  have q18 : B (1, false) (0, true) = 0 := by rw [hs]; exact h0 _
  have q19 : B (1, false) (1, false) = 0 := hz _ _ (Or.inl rfl)
  have q20 : B (1, false) (1, true) = 0 := hz _ _ (Or.inl rfl)
  have q25 : B (1, true) (0, false) = B (0, false) (1, true) := hs _ _
  have q26 : B (1, true) (0, true) = 0 := by rw [hs]; exact h0 _
  have q27 : B (1, true) (1, false) = 0 := hz _ _ (Or.inl rfl)
  have q28 : B (1, true) (1, true) = 0 := hz _ _ (Or.inl rfl)
  have q29 : B (1, true) (2, false) = B (2, false) (1, true) := hs _ _
  have q30 : B (1, true) (2, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have q31 : B (1, true) (3, false) = B (3, false) (1, true) := hs _ _
  have q32 : B (1, true) (3, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have q33 : B (2, false) (0, false) = B (0, false) (2, false) := hs _ _
  have q34 : B (2, false) (0, true) = 0 := by rw [hs]; exact h0 _
  have q35 : B (2, false) (1, false) = B (1, false) (2, false) := hs _ _
  have q37 : B (2, false) (2, false) = 0 := hz _ _ (Or.inl rfl)
  have q38 : B (2, false) (2, true) = 0 := hz _ _ (Or.inl rfl)
  have q41 : B (2, true) (0, false) = B (0, false) (2, true) := hs _ _
  have q42 : B (2, true) (0, true) = 0 := by rw [hs]; exact h0 _
  have q43 : B (2, true) (1, false) = B (1, false) (2, true) := hs _ _
  have q44 : B (2, true) (1, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have q45 : B (2, true) (2, false) = 0 := hz _ _ (Or.inl rfl)
  have q46 : B (2, true) (2, true) = 0 := hz _ _ (Or.inl rfl)
  have q47 : B (2, true) (3, false) = B (3, false) (2, true) := hs _ _
  have q48 : B (2, true) (3, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have q49 : B (3, false) (0, false) = B (0, false) (3, false) := hs _ _
  have q50 : B (3, false) (0, true) = 0 := by rw [hs]; exact h0 _
  have q51 : B (3, false) (1, false) = B (1, false) (3, false) := hs _ _
  have q53 : B (3, false) (2, false) = B (2, false) (3, false) := hs _ _
  have q55 : B (3, false) (3, false) = 0 := hz _ _ (Or.inl rfl)
  have q56 : B (3, false) (3, true) = 0 := hz _ _ (Or.inl rfl)
  have q57 : B (3, true) (0, false) = B (0, false) (3, true) := hs _ _
  have q58 : B (3, true) (0, true) = 0 := by rw [hs]; exact h0 _
  have q59 : B (3, true) (1, false) = B (1, false) (3, true) := hs _ _
  have q60 : B (3, true) (1, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have q61 : B (3, true) (2, false) = B (2, false) (3, true) := hs _ _
  have q62 : B (3, true) (2, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have q63 : B (3, true) (3, false) = 0 := hz _ _ (Or.inl rfl)
  have q64 : B (3, true) (3, true) = 0 := hz _ _ (Or.inl rfl)
  simp only [q1, q2, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q37, q38, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q53, q55, q56, q57, q58, q59, q60, q61, q62, q63, q64]
  ring

lemma row_expand1
    (B : Fin 4 × Bool → Fin 4 × Bool → ℚ) (hs : ∀ i j, B i j = B j i)
    (hz : ∀ i j : Fin 4 × Bool, i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true) → B i j = 0)
    (h0 : ∀ j, B (0, true) j = 0) :
    ∑ j, B (1, false) j = B (0, false) (1, false) + B (1, false) (2, false) + B (1, false) (2, true) + B (1, false) (3, false) + B (1, false) (3, true) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool]
  have r1 : B (1, false) (0, false) = B (0, false) (1, false) := hs _ _
  have r2 : B (1, false) (0, true) = 0 := by rw [hs]; exact h0 _
  have r3 : B (1, false) (1, false) = 0 := hz _ _ (Or.inl rfl)
  have r4 : B (1, false) (1, true) = 0 := hz _ _ (Or.inl rfl)
  simp only [r1, r2, r3, r4]
  ring

lemma row_expand2
    (B : Fin 4 × Bool → Fin 4 × Bool → ℚ) (hs : ∀ i j, B i j = B j i)
    (hz : ∀ i j : Fin 4 × Bool, i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true) → B i j = 0)
    (h0 : ∀ j, B (0, true) j = 0) :
    ∑ j, B (2, false) j = B (0, false) (2, false) + B (1, false) (2, false) + B (2, false) (1, true) + B (2, false) (3, false) + B (2, false) (3, true) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool]
  have r1 : B (2, false) (0, false) = B (0, false) (2, false) := hs _ _
  have r2 : B (2, false) (0, true) = 0 := by rw [hs]; exact h0 _
  have r3 : B (2, false) (1, false) = B (1, false) (2, false) := hs _ _
  have r5 : B (2, false) (2, false) = 0 := hz _ _ (Or.inl rfl)
  have r6 : B (2, false) (2, true) = 0 := hz _ _ (Or.inl rfl)
  simp only [r1, r2, r3, r5, r6]
  ring

lemma row_expand3
    (B : Fin 4 × Bool → Fin 4 × Bool → ℚ) (hs : ∀ i j, B i j = B j i)
    (hz : ∀ i j : Fin 4 × Bool, i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true) → B i j = 0)
    (h0 : ∀ j, B (0, true) j = 0) :
    ∑ j, B (3, false) j = B (0, false) (3, false) + B (1, false) (3, false) + B (3, false) (1, true) + B (2, false) (3, false) + B (3, false) (2, true) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool]
  have r1 : B (3, false) (0, false) = B (0, false) (3, false) := hs _ _
  have r2 : B (3, false) (0, true) = 0 := by rw [hs]; exact h0 _
  have r3 : B (3, false) (1, false) = B (1, false) (3, false) := hs _ _
  have r5 : B (3, false) (2, false) = B (2, false) (3, false) := hs _ _
  have r7 : B (3, false) (3, false) = 0 := hz _ _ (Or.inl rfl)
  have r8 : B (3, false) (3, true) = 0 := hz _ _ (Or.inl rfl)
  simp only [r1, r2, r3, r5, r7, r8]
  ring

lemma trow_expand
    (B : Fin 4 × Bool → Fin 4 × Bool → ℚ) (hs : ∀ i j, B i j = B j i)
    (hz : ∀ i j : Fin 4 × Bool, i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true) → B i j = 0)
    (h0 : ∀ j, B (0, true) j = 0) :
    ∑ j : Fin 4, ∑ i, B (j, true) i = B (0, false) (1, true) + B (2, false) (1, true) + B (3, false) (1, true) + B (0, false) (2, true) + B (1, false) (2, true) + B (3, false) (2, true) + B (0, false) (3, true) + B (1, false) (3, true) + B (2, false) (3, true) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool]
  have t1 : B (0, true) (0, false) = 0 := h0 _
  have t2 : B (0, true) (0, true) = 0 := h0 _
  have t3 : B (0, true) (1, false) = 0 := h0 _
  have t4 : B (0, true) (1, true) = 0 := h0 _
  have t5 : B (0, true) (2, false) = 0 := h0 _
  have t6 : B (0, true) (2, true) = 0 := h0 _
  have t7 : B (0, true) (3, false) = 0 := h0 _
  have t8 : B (0, true) (3, true) = 0 := h0 _
  have t9 : B (1, true) (0, false) = B (0, false) (1, true) := hs _ _
  have t10 : B (1, true) (0, true) = 0 := by rw [hs]; exact h0 _
  have t11 : B (1, true) (1, false) = 0 := hz _ _ (Or.inl rfl)
  have t12 : B (1, true) (1, true) = 0 := hz _ _ (Or.inl rfl)
  have t13 : B (1, true) (2, false) = B (2, false) (1, true) := hs _ _
  have t14 : B (1, true) (2, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have t15 : B (1, true) (3, false) = B (3, false) (1, true) := hs _ _
  have t16 : B (1, true) (3, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have t17 : B (2, true) (0, false) = B (0, false) (2, true) := hs _ _
  have t18 : B (2, true) (0, true) = 0 := by rw [hs]; exact h0 _
  have t19 : B (2, true) (1, false) = B (1, false) (2, true) := hs _ _
  have t20 : B (2, true) (1, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have t21 : B (2, true) (2, false) = 0 := hz _ _ (Or.inl rfl)
  have t22 : B (2, true) (2, true) = 0 := hz _ _ (Or.inl rfl)
  have t23 : B (2, true) (3, false) = B (3, false) (2, true) := hs _ _
  have t24 : B (2, true) (3, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have t25 : B (3, true) (0, false) = B (0, false) (3, true) := hs _ _
  have t26 : B (3, true) (0, true) = 0 := by rw [hs]; exact h0 _
  have t27 : B (3, true) (1, false) = B (1, false) (3, true) := hs _ _
  have t28 : B (3, true) (1, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have t29 : B (3, true) (2, false) = B (2, false) (3, true) := hs _ _
  have t30 : B (3, true) (2, true) = 0 := hz _ _ (Or.inr ⟨rfl, rfl⟩)
  have t31 : B (3, true) (3, false) = 0 := hz _ _ (Or.inl rfl)
  have t32 : B (3, true) (3, true) = 0 := hz _ _ (Or.inl rfl)
  simp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32]
  ring

/-- Normalised core: masses x (colour 0), d (all T cells), f1 f2 f3 (other F cells);
edge masses p (X–F), M (X–T), a (F–F), P (F–T). -/

def HT (x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ) : Prop :=
  ∀ ξ w1 w2 w3 : ℚ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ w1 → w1 ≤ 1 → 0 ≤ w2 → w2 ≤ 1 →
      0 ≤ w3 → w3 ≤ 1 → x * ξ + f1 * w1 + f2 * w2 + f3 * w3 + d = 1/2 →
      1/50 < ξ * (M + w1 * p1 + w2 * p2 + w3 * p3) + w1 * P1 + w2 * P2 + w3 * P3
        + w1 * w2 * a12 + w1 * w3 * a13 + w2 * w3 * a23

theorem patX {x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ}
    (htest : HT x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3)
    (a1 a2 a3 : ℚ) (g1 : 0 ≤ a1) (g1' : a1 ≤ 1) (g2 : 0 ≤ a2) (g2' : a2 ≤ 1)
    (g3 : 0 ≤ a3) (g3' : a3 ≤ 1) (hx : 0 < x)
    (h1 : 0 ≤ 1/2 - d - (f1 * a1 + f2 * a2 + f3 * a3))
    (h2 : 1/2 - d - (f1 * a1 + f2 * a2 + f3 * a3) ≤ x) :
    x * (1/50) ≤ (1/2 - d - (f1 * a1 + f2 * a2 + f3 * a3)) * (M + a1 * p1 + a2 * p2 + a3 * p3)
      + x * (a1 * P1 + a2 * P2 + a3 * P3 + a1 * a2 * a12 + a1 * a3 * a13 + a2 * a3 * a23) := by
  set r := 1/2 - d - (f1 * a1 + f2 * a2 + f3 * a3) with hr
  have hθ0 : 0 ≤ r / x := div_nonneg h1 hx.le
  have hθ1 : r / x ≤ 1 := (div_le_one hx).mpr h2
  have hxθ : x * (r / x) = r := by field_simp
  have h := htest (r / x) a1 a2 a3 hθ0 hθ1 g1 g1' g2 g2' g3 g3' (by linarith)
  have h2' := mul_lt_mul_of_pos_left h hx
  have e : x * ((r / x) * (M + a1 * p1 + a2 * p2 + a3 * p3) + a1 * P1 + a2 * P2 + a3 * P3
        + a1 * a2 * a12 + a1 * a3 * a13 + a2 * a3 * a23)
      = r * (M + a1 * p1 + a2 * p2 + a3 * p3)
        + x * (a1 * P1 + a2 * P2 + a3 * P3 + a1 * a2 * a12 + a1 * a3 * a13 + a2 * a3 * a23) := by
    linear_combination (M + a1 * p1 + a2 * p2 + a3 * p3) * hxθ
  rw [e] at h2'
  exact h2'.le

theorem patF1 {x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ}
    (htest : HT x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3)
    (a2 a3 : ℚ) (g2 : 0 ≤ a2) (g2' : a2 ≤ 1) (g3 : 0 ≤ a3) (g3' : a3 ≤ 1) (hf : 0 ≤ f1)
    (h1 : 0 ≤ 1/2 - d - (f2 * a2 + f3 * a3))
    (h2 : 1/2 - d - (f2 * a2 + f3 * a3) ≤ f1) :
    f1 * (1/50) ≤ (1/2 - d - (f2 * a2 + f3 * a3)) * (P1 + a2 * a12 + a3 * a13)
      + f1 * (a2 * P2 + a3 * P3 + a2 * a3 * a23) := by
  set r := 1/2 - d - (f2 * a2 + f3 * a3) with hr
  rcases hf.eq_or_lt with h0 | hpos
  · have hr0 : r = 0 := by linarith
    rw [hr0, ← h0]; simp
  have hθ0 : 0 ≤ r / f1 := div_nonneg h1 hpos.le
  have hθ1 : r / f1 ≤ 1 := (div_le_one hpos).mpr h2
  have hxθ : f1 * (r / f1) = r := by field_simp
  have h := htest 0 (r / f1) a2 a3 le_rfl zero_le_one hθ0 hθ1 g2 g2' g3 g3' (by linarith)
  have h2' := mul_lt_mul_of_pos_left h hpos
  have e : f1 * (0 * (M + (r / f1) * p1 + a2 * p2 + a3 * p3) + (r / f1) * P1 + a2 * P2 + a3 * P3
        + (r / f1) * a2 * a12 + (r / f1) * a3 * a13 + a2 * a3 * a23)
      = r * (P1 + a2 * a12 + a3 * a13) + f1 * (a2 * P2 + a3 * P3 + a2 * a3 * a23) := by
    linear_combination (P1 + a2 * a12 + a3 * a13) * hxθ
  rw [e] at h2'
  exact h2'.le

theorem patF2 {x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ}
    (htest : HT x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3)
    (a1 a3 : ℚ) (g1 : 0 ≤ a1) (g1' : a1 ≤ 1) (g3 : 0 ≤ a3) (g3' : a3 ≤ 1) (hf : 0 ≤ f2)
    (h1 : 0 ≤ 1/2 - d - (f1 * a1 + f3 * a3))
    (h2 : 1/2 - d - (f1 * a1 + f3 * a3) ≤ f2) :
    f2 * (1/50) ≤ (1/2 - d - (f1 * a1 + f3 * a3)) * (P2 + a1 * a12 + a3 * a23)
      + f2 * (a1 * P1 + a3 * P3 + a1 * a3 * a13) := by
  set r := 1/2 - d - (f1 * a1 + f3 * a3) with hr
  rcases hf.eq_or_lt with h0 | hpos
  · have hr0 : r = 0 := by linarith
    rw [hr0, ← h0]; simp
  have hθ0 : 0 ≤ r / f2 := div_nonneg h1 hpos.le
  have hθ1 : r / f2 ≤ 1 := (div_le_one hpos).mpr h2
  have hxθ : f2 * (r / f2) = r := by field_simp
  have h := htest 0 a1 (r / f2) a3 le_rfl zero_le_one g1 g1' hθ0 hθ1 g3 g3' (by linarith)
  have h2' := mul_lt_mul_of_pos_left h hpos
  have e : f2 * (0 * (M + a1 * p1 + (r / f2) * p2 + a3 * p3) + a1 * P1 + (r / f2) * P2 + a3 * P3
        + a1 * (r / f2) * a12 + a1 * a3 * a13 + (r / f2) * a3 * a23)
      = r * (P2 + a1 * a12 + a3 * a23) + f2 * (a1 * P1 + a3 * P3 + a1 * a3 * a13) := by
    linear_combination (P2 + a1 * a12 + a3 * a23) * hxθ
  rw [e] at h2'
  exact h2'.le

theorem patF3 {x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ}
    (htest : HT x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3)
    (a1 a2 : ℚ) (g1 : 0 ≤ a1) (g1' : a1 ≤ 1) (g2 : 0 ≤ a2) (g2' : a2 ≤ 1) (hf : 0 ≤ f3)
    (h1 : 0 ≤ 1/2 - d - (f1 * a1 + f2 * a2))
    (h2 : 1/2 - d - (f1 * a1 + f2 * a2) ≤ f3) :
    f3 * (1/50) ≤ (1/2 - d - (f1 * a1 + f2 * a2)) * (P3 + a1 * a13 + a2 * a23)
      + f3 * (a1 * P1 + a2 * P2 + a1 * a2 * a12) := by
  set r := 1/2 - d - (f1 * a1 + f2 * a2) with hr
  rcases hf.eq_or_lt with h0 | hpos
  · have hr0 : r = 0 := by linarith
    rw [hr0, ← h0]; simp
  have hθ0 : 0 ≤ r / f3 := div_nonneg h1 hpos.le
  have hθ1 : r / f3 ≤ 1 := (div_le_one hpos).mpr h2
  have hxθ : f3 * (r / f3) = r := by field_simp
  have h := htest 0 a1 a2 (r / f3) le_rfl zero_le_one g1 g1' g2 g2' hθ0 hθ1 (by linarith)
  have h2' := mul_lt_mul_of_pos_left h hpos
  have e : f3 * (0 * (M + a1 * p1 + a2 * p2 + (r / f3) * p3) + a1 * P1 + a2 * P2 + (r / f3) * P3
        + a1 * a2 * a12 + a1 * (r / f3) * a13 + a2 * (r / f3) * a23)
      = r * (P3 + a1 * a13 + a2 * a23) + f3 * (a1 * P1 + a2 * P2 + a1 * a2 * a12) := by
    linear_combination (P3 + a1 * a13 + a2 * a23) * hxθ
  rw [e] at h2'
  exact h2'.le


/-! ## Reflective region checker

Signed integers are pairs of naturals (`p - n`), so the kernel only does `Nat` arithmetic.
`Aff` is an affine form and `Qd` a quadratic form in `X D F G` (that is `x d f1 f2`). -/

structure Z where
  p : Nat
  n : Nat

namespace Z
def val (a : Z) : ℚ := (a.p : ℚ) - (a.n : ℚ)
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sm (k : Nat) (a : Z) : Z := ⟨k * a.p, k * a.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def ng (a : Z) : Nat := a.n - a.p
def dec (k : Nat) : Z := cond (Nat.beq (k % 2) 0) ⟨k / 2, 0⟩ ⟨0, k / 2⟩
theorem val_add (a b : Z) : (add a b).val = a.val + b.val := by
  simp only [add, val]; push_cast; ring
theorem val_mul (a b : Z) : (mul a b).val = a.val * b.val := by
  simp only [mul, val]; push_cast; ring
theorem val_sm (k : Nat) (a : Z) : (sm k a).val = (k : ℚ) * a.val := by
  simp only [sm, val]; push_cast; ring
theorem val_neg (a : Z) : (neg a).val = - a.val := by
  simp only [neg, val]; ring
theorem ng_le (a : Z) (m : ℚ) (h0 : 0 ≤ m) (h1 : m ≤ 1) : -((ng a : Nat) : ℚ) ≤ a.val * m := by
  simp only [ng, val]
  rcases le_total a.n a.p with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a.n : ℚ) ≤ a.p := by exact_mod_cast h
    push_cast; nlinarith
  · rw [Nat.cast_sub h]
    have : (a.p : ℚ) ≤ a.n := by exact_mod_cast h
    nlinarith
end Z

def z0 : Z := ⟨0, 0⟩
def zN (k : Nat) : Z := ⟨k, 0⟩
def zM (k : Nat) : Z := ⟨0, k⟩

structure Aff where
  c : Z
  x : Z
  d : Z
  f : Z
  g : Z

namespace Aff
def ev (a : Aff) (X D F G : ℚ) : ℚ := a.c.val + a.x.val * X + a.d.val * D + a.f.val * F + a.g.val * G
def zero : Aff := ⟨z0, z0, z0, z0, z0⟩
def neg (a : Aff) : Aff := ⟨a.c.neg, a.x.neg, a.d.neg, a.f.neg, a.g.neg⟩
def add (a b : Aff) : Aff := ⟨a.c.add b.c, a.x.add b.x, a.d.add b.d, a.f.add b.f, a.g.add b.g⟩
def sm (k : Nat) (a : Aff) : Aff := ⟨a.c.sm k, a.x.sm k, a.d.sm k, a.f.sm k, a.g.sm k⟩
theorem ev_zero (X D F G : ℚ) : zero.ev X D F G = 0 := by simp [ev, zero, z0, Z.val]
theorem ev_neg (a : Aff) (X D F G : ℚ) : a.neg.ev X D F G = - a.ev X D F G := by
  simp only [ev, neg, Z.val_neg]; ring
theorem ev_add (a b : Aff) (X D F G : ℚ) : (a.add b).ev X D F G = a.ev X D F G + b.ev X D F G := by
  simp only [ev, add, Z.val_add]; ring
theorem ev_sm (k : Nat) (a : Aff) (X D F G : ℚ) : (a.sm k).ev X D F G = (k : ℚ) * a.ev X D F G := by
  simp only [ev, sm, Z.val_sm]; ring
end Aff

structure Qd where
  c : Z
  x : Z
  d : Z
  f : Z
  g : Z
  xx : Z
  xd : Z
  xf : Z
  xg : Z
  dd : Z
  df : Z
  dg : Z
  ff : Z
  fg : Z
  gg : Z

namespace Qd
def ev (q : Qd) (X D F G : ℚ) : ℚ :=
  q.c.val + q.x.val * X + q.d.val * D + q.f.val * F + q.g.val * G
  + q.xx.val * (X * X) + q.xd.val * (X * D) + q.xf.val * (X * F) + q.xg.val * (X * G)
  + q.dd.val * (D * D) + q.df.val * (D * F) + q.dg.val * (D * G)
  + q.ff.val * (F * F) + q.fg.val * (F * G) + q.gg.val * (G * G)
def zero : Qd := ⟨z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0⟩
def add (a b : Qd) : Qd :=
  ⟨a.c.add b.c, a.x.add b.x, a.d.add b.d, a.f.add b.f, a.g.add b.g, a.xx.add b.xx, a.xd.add b.xd,
   a.xf.add b.xf, a.xg.add b.xg, a.dd.add b.dd, a.df.add b.df, a.dg.add b.dg, a.ff.add b.ff,
   a.fg.add b.fg, a.gg.add b.gg⟩
def neg (a : Qd) : Qd :=
  ⟨a.c.neg, a.x.neg, a.d.neg, a.f.neg, a.g.neg, a.xx.neg, a.xd.neg, a.xf.neg, a.xg.neg, a.dd.neg,
   a.df.neg, a.dg.neg, a.ff.neg, a.fg.neg, a.gg.neg⟩
def sm (k : Nat) (a : Qd) : Qd :=
  ⟨a.c.sm k, a.x.sm k, a.d.sm k, a.f.sm k, a.g.sm k, a.xx.sm k, a.xd.sm k, a.xf.sm k, a.xg.sm k,
   a.dd.sm k, a.df.sm k, a.dg.sm k, a.ff.sm k, a.fg.sm k, a.gg.sm k⟩
def ofA (a : Aff) : Qd := ⟨a.c, a.x, a.d, a.f, a.g, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0⟩
theorem ev_zero (X D F G : ℚ) : zero.ev X D F G = 0 := by simp [ev, zero, z0, Z.val]
theorem ev_add (a b : Qd) (X D F G : ℚ) : (a.add b).ev X D F G = a.ev X D F G + b.ev X D F G := by
  simp only [ev, add, Z.val_add]; ring
theorem ev_neg (a : Qd) (X D F G : ℚ) : a.neg.ev X D F G = - a.ev X D F G := by
  simp only [ev, neg, Z.val_neg]; ring
theorem ev_sm (k : Nat) (a : Qd) (X D F G : ℚ) : (a.sm k).ev X D F G = (k : ℚ) * a.ev X D F G := by
  simp only [ev, sm, Z.val_sm]; ring
theorem ev_ofA (a : Aff) (X D F G : ℚ) : (ofA a).ev X D F G = a.ev X D F G := by
  simp [ev, ofA, Aff.ev, z0, Z.val]
end Qd

def mulA (a b : Aff) : Qd :=
  ⟨a.c.mul b.c, (a.c.mul b.x).add (a.x.mul b.c), (a.c.mul b.d).add (a.d.mul b.c),
   (a.c.mul b.f).add (a.f.mul b.c), (a.c.mul b.g).add (a.g.mul b.c),
   a.x.mul b.x, (a.x.mul b.d).add (a.d.mul b.x), (a.x.mul b.f).add (a.f.mul b.x),
   (a.x.mul b.g).add (a.g.mul b.x), a.d.mul b.d, (a.d.mul b.f).add (a.f.mul b.d),
   (a.d.mul b.g).add (a.g.mul b.d), a.f.mul b.f, (a.f.mul b.g).add (a.g.mul b.f), a.g.mul b.g⟩

theorem ev_mulA (a b : Aff) (X D F G : ℚ) : (mulA a b).ev X D F G = a.ev X D F G * b.ev X D F G := by
  simp only [mulA, Qd.ev, Aff.ev, Z.val_add, Z.val_mul]; ring

def qsum : List Qd → Qd
  | [] => Qd.zero
  | q :: t => q.add (qsum t)

theorem ev_qsum (l : List Qd) (X D F G : ℚ) :
    (qsum l).ev X D F G = (l.map (fun q => q.ev X D F G)).sum := by
  induction l with
  | nil => simp [qsum, Qd.ev_zero]
  | cons q t ih => simp [qsum, Qd.ev_add, ih]

/-! ### Handelman certificates with a residual check -/

structure Cert where
  s : Nat
  l : List (Nat × Nat × Nat)

def resid (Fs : List Aff) : Qd → List (Nat × Nat × Nat) → Qd
  | R, [] => R
  | R, (i, j, n) :: t =>
      resid Fs (R.add ((mulA (Fs.getD i Aff.zero) (Fs.getD j Aff.zero)).sm n).neg) t

def ngsum (R : Qd) : Nat :=
  R.x.ng + R.d.ng + R.f.ng + R.g.ng + R.xx.ng + R.xd.ng + R.xf.ng + R.xg.ng + R.dd.ng + R.df.ng
  + R.dg.ng + R.ff.ng + R.fg.ng + R.gg.ng

def resOK (R : Qd) (strict : Bool) : Bool :=
  cond strict (Nat.blt (ngsum R + R.c.n) R.c.p) (Nat.ble (ngsum R + R.c.n) R.c.p)

def chk (Fs : List Aff) (P : Qd) (C : Cert) (strict : Bool) : Bool :=
  resOK (resid Fs (P.sm (10 ^ C.s)) C.l) strict

section sound
variable {X D F G : ℚ}

def UBox (X D F G : ℚ) : Prop := 0 ≤ X ∧ X ≤ 1 ∧ 0 ≤ D ∧ D ≤ 1 ∧ 0 ≤ F ∧ F ≤ 1 ∧ 0 ≤ G ∧ G ≤ 1

theorem resOK_le (R : Qd) (hb : UBox X D F G) :
    (R.c.p : ℚ) - R.c.n - (ngsum R : ℚ) ≤ R.ev X D F G := by
  obtain ⟨x0, x1, d0, d1, f0, f1, g0, g1⟩ := hb
  have m1 : ∀ a b : ℚ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ a * b ∧ a * b ≤ 1 := by
    intro a b ha hb' hc hd; exact ⟨mul_nonneg ha hc, by nlinarith⟩
  obtain ⟨xx0, xx1⟩ := m1 X X x0 x1 x0 x1
  obtain ⟨xd0, xd1⟩ := m1 X D x0 x1 d0 d1
  obtain ⟨xf0, xf1⟩ := m1 X F x0 x1 f0 f1
  obtain ⟨xg0, xg1⟩ := m1 X G x0 x1 g0 g1
  obtain ⟨dd0, dd1⟩ := m1 D D d0 d1 d0 d1
  obtain ⟨df0, df1⟩ := m1 D F d0 d1 f0 f1
  obtain ⟨dg0, dg1⟩ := m1 D G d0 d1 g0 g1
  obtain ⟨ff0, ff1⟩ := m1 F F f0 f1 f0 f1
  obtain ⟨fg0, fg1⟩ := m1 F G f0 f1 g0 g1
  obtain ⟨gg0, gg1⟩ := m1 G G g0 g1 g0 g1
  have := Z.ng_le R.x X x0 x1
  have := Z.ng_le R.d D d0 d1
  have := Z.ng_le R.f F f0 f1
  have := Z.ng_le R.g G g0 g1
  have := Z.ng_le R.xx _ xx0 xx1
  have := Z.ng_le R.xd _ xd0 xd1
  have := Z.ng_le R.xf _ xf0 xf1
  have := Z.ng_le R.xg _ xg0 xg1
  have := Z.ng_le R.dd _ dd0 dd1
  have := Z.ng_le R.df _ df0 df1
  have := Z.ng_le R.dg _ dg0 dg1
  have := Z.ng_le R.ff _ ff0 ff1
  have := Z.ng_le R.fg _ fg0 fg1
  have := Z.ng_le R.gg _ gg0 gg1
  simp only [Qd.ev, Z.val, ngsum]; push_cast
  simp only [Z.val] at *
  linarith

theorem resOK_sound (R : Qd) (hb : UBox X D F G) (st : Bool) (h : resOK R st = true) :
    0 ≤ R.ev X D F G ∧ (st = true → 0 < R.ev X D F G) := by
  have hl := resOK_le R hb
  cases st with
  | false =>
    simp only [resOK, cond, Nat.ble_eq] at h
    have : ((ngsum R + R.c.n : Nat) : ℚ) ≤ R.c.p := by exact_mod_cast h
    push_cast at this
    exact ⟨by linarith, by simp⟩
  | true =>
    simp only [resOK, cond, Nat.blt_eq] at h
    have : ((ngsum R + R.c.n : Nat) : ℚ) < R.c.p := by exact_mod_cast h
    push_cast at this
    exact ⟨by linarith, fun _ => by linarith⟩

def Pos (Fs : List Aff) (X D F G : ℚ) : Prop := ∀ f ∈ Fs, 0 ≤ f.ev X D F G

theorem getD_nonneg (Fs : List Aff) (hF : Pos Fs X D F G) (i : Nat) :
    0 ≤ (Fs.getD i Aff.zero).ev X D F G := by
  rw [List.getD_eq_getElem?_getD]
  cases h : Fs[i]? with
  | none => simp [Aff.ev_zero]
  | some a => simpa using hF a (List.mem_of_getElem? h)

theorem resid_le (Fs : List Aff) (hF : Pos Fs X D F G) :
    ∀ (l : List (Nat × Nat × Nat)) (R : Qd), (resid Fs R l).ev X D F G ≤ R.ev X D F G := by
  intro l
  induction l with
  | nil => intro R; simp [resid]
  | cons t l ih =>
    intro R
    obtain ⟨i, j, n⟩ := t
    simp only [resid]
    refine le_trans (ih _) ?_
    rw [Qd.ev_add, Qd.ev_neg, Qd.ev_sm, ev_mulA]
    have := mul_nonneg (getD_nonneg Fs hF i) (getD_nonneg Fs hF j)
    have hn : (0 : ℚ) ≤ n := by positivity
    nlinarith [mul_nonneg hn this]

theorem chk_sound (Fs : List Aff) (hF : Pos Fs X D F G) (hb : UBox X D F G) (P : Qd) (C : Cert)
    (st : Bool) (h : chk Fs P C st = true) :
    0 ≤ P.ev X D F G ∧ (st = true → 0 < P.ev X D F G) := by
  have h1 := resOK_sound _ hb st h
  have h2 := resid_le Fs hF C.l (P.sm (10 ^ C.s))
  rw [Qd.ev_sm] at h2
  have hp : (0 : ℚ) < ((10 ^ C.s : Nat) : ℚ) := by positivity
  constructor
  · by_contra hc
    push_neg at hc
    have : ((10 ^ C.s : Nat) : ℚ) * P.ev X D F G < 0 := mul_neg_of_pos_of_neg hp hc
    linarith [h1.1]
  · intro hs
    by_contra hc
    push_neg at hc
    have : ((10 ^ C.s : Nat) : ℚ) * P.ev X D F G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hc
    linarith [h1.2 hs]

end sound

/-! ### Coefficient tables (all values times 1000)
Edges: 0 p1, 1 p2, 2 p3, 3 M, 4 a12, 5 a13, 6 a23, 7 P1, 8 P2, 9 P3.
Mass `j`: 0 = x, 1 = f1, 2 = f2, 3 = f3 = 1 - x - d - f1 - f2. -/

def mass (k j : Nat) : Aff :=
  match j with
  | 0 => ⟨z0, zN k, z0, z0, z0⟩
  | 1 => ⟨z0, z0, z0, zN k, z0⟩
  | 2 => ⟨z0, z0, z0, z0, zN k⟩
  | _ => ⟨zN k, zM k, zM k, zM k, zM k⟩

/-- `1000 * (1/2 - d - (a1 f1 + a2 f2 + a3 f3))` -/
def lS (a1 a2 a3 : Nat) : Aff :=
  ⟨⟨500, 1000 * a3⟩, zN (1000 * a3), ⟨1000 * a3, 1000⟩, ⟨1000 * a3, 1000 * a1⟩, ⟨1000 * a3, 1000 * a2⟩⟩

def rowX (a1 a2 a3 : Nat) : Nat → Aff
  | 0 => (lS a1 a2 a3).sm a1
  | 1 => (lS a1 a2 a3).sm a2
  | 2 => (lS a1 a2 a3).sm a3
  | 3 => lS a1 a2 a3
  | 4 => (mass 1000 0).sm (a1 * a2)
  | 5 => (mass 1000 0).sm (a1 * a3)
  | 6 => (mass 1000 0).sm (a2 * a3)
  | 7 => (mass 1000 0).sm a1
  | 8 => (mass 1000 0).sm a2
  | 9 => (mass 1000 0).sm a3
  | _ => Aff.zero

def rowF1 (a2 a3 : Nat) : Nat → Aff
  | 4 => (lS 0 a2 a3).sm a2
  | 5 => (lS 0 a2 a3).sm a3
  | 6 => (mass 1000 1).sm (a2 * a3)
  | 7 => lS 0 a2 a3
  | 8 => (mass 1000 1).sm a2
  | 9 => (mass 1000 1).sm a3
  | _ => Aff.zero

def rowF2 (a1 a3 : Nat) : Nat → Aff
  | 4 => (lS a1 0 a3).sm a1
  | 5 => (mass 1000 2).sm (a1 * a3)
  | 6 => (lS a1 0 a3).sm a3
  | 7 => (mass 1000 2).sm a1
  | 8 => lS a1 0 a3
  | 9 => (mass 1000 2).sm a3
  | _ => Aff.zero

def rowF3 (a1 a2 : Nat) : Nat → Aff
  | 4 => (mass 1000 3).sm (a1 * a2)
  | 5 => (lS a1 a2 0).sm a1
  | 6 => (lS a1 a2 0).sm a2
  | 7 => (mass 1000 3).sm a1
  | 8 => (mass 1000 3).sm a2
  | 9 => lS a1 a2 0
  | _ => Aff.zero

/-- pattern `p` : (fractional cell `j`, full bits `a1 a2 a3`) -/
def patD : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 0, 0) | 1 => (0, 1, 0, 0) | 2 => (0, 0, 1, 0) | 3 => (0, 0, 0, 1)
  | 4 => (0, 1, 1, 0) | 5 => (0, 1, 0, 1) | 6 => (0, 0, 1, 1) | 7 => (0, 1, 1, 1)
  | 8 => (1, 0, 0, 0) | 9 => (1, 0, 1, 0) | 10 => (1, 0, 0, 1) | 11 => (1, 0, 1, 1)
  | 12 => (2, 0, 0, 0) | 13 => (2, 1, 0, 0) | 14 => (2, 0, 0, 1) | 15 => (2, 1, 0, 1)
  | 16 => (3, 0, 0, 0) | 17 => (3, 1, 0, 0) | 18 => (3, 0, 1, 0) | _ => (3, 1, 1, 0)

def Ctab (p e : Nat) : Aff :=
  match patD p with
  | (0, a1, a2, a3) => rowX a1 a2 a3 e
  | (1, _, a2, a3) => rowF1 a2 a3 e
  | (2, a1, _, a3) => rowF2 a1 a3 e
  | (_, a1, a2, _) => rowF3 a1 a2 e

def Mtab (p : Nat) : Aff := mass 20 (patD p).1
def V1tab (p : Nat) : Aff := match patD p with | (_, a1, a2, a3) => lS a1 a2 a3
def V2tab (p : Nat) : Aff := (mass 1000 (patD p).1).add (V1tab p).neg

/-- constraints `0 E, 1 B, 2 ma, 3 mb, 4 R1, 5 R2, 6 R3` (T is separate) -/
def Atab (c e : Nat) : Aff :=
  match c, e with
  | 0, _ => ⟨zN 1000, z0, z0, z0, z0⟩
  | 1, 0 => ⟨zM 1000, zN 2000, z0, z0, z0⟩
  | 1, 1 => ⟨zM 1000, zN 2000, z0, z0, z0⟩
  | 1, 2 => ⟨zM 1000, zN 2000, z0, z0, z0⟩
  | 1, 3 => ⟨zM 1000, zN 2000, z0, z0, z0⟩
  | 2, 3 => ⟨zM 1000, zN 2000, z0, z0, z0⟩
  | 3, 3 => ⟨zM 1000, z0, zN 2000, z0, z0⟩
  | 4, 0 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 4, 4 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 4, 5 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 4, 7 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 5, 1 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 5, 4 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 5, 6 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 5, 8 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 6, 2 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 6, 5 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 6, 6 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 6, 9 => ⟨zN 1000, z0, z0, z0, z0⟩
  | _, _ => Aff.zero

def Ktab : Nat → Aff
  | 0 => ⟨zN 125, z0, z0, z0, z0⟩
  | 1 => ⟨zM 40, zN 40, z0, z0, z0⟩
  | 2 => ⟨z0, z0, zM 40, z0, z0⟩
  | 3 => ⟨z0, zM 40, z0, z0, z0⟩
  | 4 => ⟨z0, z0, z0, zN 312, z0⟩
  | 5 => ⟨z0, z0, z0, z0, zN 312⟩
  | _ => ⟨zN 312, zM 312, zM 312, zM 312, zM 312⟩

def AT : Nat → Aff
  | 3 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 7 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 8 => ⟨zN 1000, z0, z0, z0, z0⟩
  | 9 => ⟨zN 1000, z0, z0, z0, z0⟩
  | _ => Aff.zero

def KT : Qd := ⟨z0, z0, zN 500, z0, z0, z0, z0, z0, z0, zM 1000, z0, z0, z0, z0, z0⟩

/-! ### The hypotheses of a region (after `f3 = 1 - x - d - f1 - f2`) -/

def Ev (p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ) : Nat → ℚ
  | 0 => p1 | 1 => p2 | 2 => p3 | 3 => M | 4 => a12 | 5 => a13 | 6 => a23
  | 7 => P1 | 8 => P2 | 9 => P3 | _ => 0

structure Hyp (X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ) : Prop where
  ub : UBox X D F G
  hx : 1/4 ≤ X
  hf3 : 0 ≤ 1 - X - D - F - G
  hp1 : 0 ≤ p1
  hp2 : 0 ≤ p2
  hp3 : 0 ≤ p3
  hM : 0 ≤ M
  ha12 : 0 ≤ a12
  ha13 : 0 ≤ a13
  ha23 : 0 ≤ a23
  hP1 : 0 ≤ P1
  hP2 : 0 ≤ P2
  hP3 : 0 ≤ P3
  hE : p1 + p2 + p3 + M + a12 + a13 + a23 + P1 + P2 + P3 ≤ 1/8
  hB : (1 - X) / 25 ≤ (1 - 2 * X) * (p1 + p2 + p3 + M)
  hma : D / 25 ≤ (1 - 2 * X) * M
  hmb : X / 25 ≤ (1 - 2 * D) * M
  hT : M + P1 + P2 + P3 ≤ D * (1 - 2 * D) / 2
  hR1 : p1 + P1 + a12 + a13 ≤ 312/1000 * F
  hR2 : p2 + P2 + a12 + a23 ≤ 312/1000 * G
  hR3 : p3 + P3 + a13 + a23 ≤ 312/1000 * (1 - X - D - F - G)
  htest : HT X D F G (1 - X - D - F - G) p1 p2 p3 M a12 a13 a23 P1 P2 P3

section rows
variable {X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ}

theorem ev_lS (a1 a2 a3 : Nat) :
    (lS a1 a2 a3).ev X D F G
      = 1000 * (1/2 - D - (F * a1 + G * a2 + (1 - X - D - F - G) * a3)) := by
  simp only [lS, Aff.ev, Z.val, zN]; push_cast; ring

theorem ev_mass0 (k : Nat) : (mass k 0).ev X D F G = k * X := by
  simp [mass, Aff.ev, Z.val, zN, z0]
theorem ev_mass1 (k : Nat) : (mass k 1).ev X D F G = k * F := by
  simp [mass, Aff.ev, Z.val, zN, z0]
theorem ev_mass2 (k : Nat) : (mass k 2).ev X D F G = k * G := by
  simp [mass, Aff.ev, Z.val, zN, z0]
theorem ev_mass3 (k : Nat) : (mass k 3).ev X D F G = k * (1 - X - D - F - G) := by
  simp [mass, Aff.ev, Z.val, zN, zM, z0]; ring

theorem bit01 {a : Nat} (h : a ≤ 1) : (0 : ℚ) ≤ a ∧ (a : ℚ) ≤ 1 :=
  ⟨by positivity, by exact_mod_cast h⟩

theorem famX (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) (a1 a2 a3 : Nat)
    (b1 : a1 ≤ 1) (b2 : a2 ≤ 1) (b3 : a3 ≤ 1)
    (h1 : 0 ≤ (lS a1 a2 a3).ev X D F G) (h2 : 0 ≤ ((mass 1000 0).add (lS a1 a2 a3).neg).ev X D F G) :
    (mass 20 0).ev X D F G ≤ ∑ e ∈ Finset.range 10,
      (rowX a1 a2 a3 e).ev X D F G * Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 e := by
  rw [Aff.ev_add, Aff.ev_neg, ev_mass0, ev_lS] at h2
  rw [ev_lS] at h1
  obtain ⟨c1, c1'⟩ := bit01 b1
  obtain ⟨c2, c2'⟩ := bit01 b2
  obtain ⟨c3, c3'⟩ := bit01 b3
  have hx : 0 < X := by linarith [h.hx]
  have key := patX h.htest (a1 : ℚ) a2 a3 c1 c1' c2 c2' c3 c3' hx (by linarith) (by push_cast at h2; linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rowX, Ev, Aff.ev_sm, ev_lS, ev_mass0]
  push_cast
  linear_combination 1000 * key

theorem famF1 (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) (a2 a3 : Nat)
    (b2 : a2 ≤ 1) (b3 : a3 ≤ 1)
    (h1 : 0 ≤ (lS 0 a2 a3).ev X D F G) (h2 : 0 ≤ ((mass 1000 1).add (lS 0 a2 a3).neg).ev X D F G) :
    (mass 20 1).ev X D F G ≤ ∑ e ∈ Finset.range 10,
      (rowF1 a2 a3 e).ev X D F G * Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 e := by
  rw [Aff.ev_add, Aff.ev_neg, ev_mass1, ev_lS] at h2
  rw [ev_lS] at h1
  obtain ⟨c2, c2'⟩ := bit01 b2
  obtain ⟨c3, c3'⟩ := bit01 b3
  have key := patF1 h.htest (a2 : ℚ) a3 c2 c2' c3 c3' h.ub.2.2.2.2.1 (by push_cast at h1; linarith)
    (by push_cast at h2; linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rowF1, Ev, Aff.ev_sm, ev_lS, ev_mass1,
    Aff.ev_zero]
  push_cast
  linear_combination 1000 * key

theorem famF2 (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) (a1 a3 : Nat)
    (b1 : a1 ≤ 1) (b3 : a3 ≤ 1)
    (h1 : 0 ≤ (lS a1 0 a3).ev X D F G) (h2 : 0 ≤ ((mass 1000 2).add (lS a1 0 a3).neg).ev X D F G) :
    (mass 20 2).ev X D F G ≤ ∑ e ∈ Finset.range 10,
      (rowF2 a1 a3 e).ev X D F G * Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 e := by
  rw [Aff.ev_add, Aff.ev_neg, ev_mass2, ev_lS] at h2
  rw [ev_lS] at h1
  obtain ⟨c1, c1'⟩ := bit01 b1
  obtain ⟨c3, c3'⟩ := bit01 b3
  have key := patF2 h.htest (a1 : ℚ) a3 c1 c1' c3 c3' h.ub.2.2.2.2.2.2.1 (by push_cast at h1; linarith)
    (by push_cast at h2; linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rowF2, Ev, Aff.ev_sm, ev_lS, ev_mass2,
    Aff.ev_zero]
  push_cast
  linear_combination 1000 * key

theorem famF3 (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) (a1 a2 : Nat)
    (b1 : a1 ≤ 1) (b2 : a2 ≤ 1)
    (h1 : 0 ≤ (lS a1 a2 0).ev X D F G) (h2 : 0 ≤ ((mass 1000 3).add (lS a1 a2 0).neg).ev X D F G) :
    (mass 20 3).ev X D F G ≤ ∑ e ∈ Finset.range 10,
      (rowF3 a1 a2 e).ev X D F G * Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 e := by
  rw [Aff.ev_add, Aff.ev_neg, ev_mass3, ev_lS] at h2
  rw [ev_lS] at h1
  obtain ⟨c1, c1'⟩ := bit01 b1
  obtain ⟨c2, c2'⟩ := bit01 b2
  have key := patF3 h.htest (a1 : ℚ) a2 c1 c1' c2 c2' h.hf3 (by push_cast at h1; linarith)
    (by push_cast at h2; linarith)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rowF3, Ev, Aff.ev_sm, ev_lS, ev_mass3,
    Aff.ev_zero]
  push_cast
  linear_combination 1000 * key

theorem pat_sound (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) (p : Nat) (hp : p < 20)
    (h1 : 0 ≤ (V1tab p).ev X D F G) (h2 : 0 ≤ (V2tab p).ev X D F G) :
    (Mtab p).ev X D F G ≤ ∑ e ∈ Finset.range 10,
      (Ctab p e).ev X D F G * Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 e := by
  interval_cases p
  · exact famX h 0 0 0 (by norm_num) (by norm_num) (by norm_num) h1 h2
  · exact famX h 1 0 0 (by norm_num) (by norm_num) (by norm_num) h1 h2
  · exact famX h 0 1 0 (by norm_num) (by norm_num) (by norm_num) h1 h2
  · exact famX h 0 0 1 (by norm_num) (by norm_num) (by norm_num) h1 h2
  · exact famX h 1 1 0 (by norm_num) (by norm_num) (by norm_num) h1 h2
  · exact famX h 1 0 1 (by norm_num) (by norm_num) (by norm_num) h1 h2
  · exact famX h 0 1 1 (by norm_num) (by norm_num) (by norm_num) h1 h2
  · exact famX h 1 1 1 (by norm_num) (by norm_num) (by norm_num) h1 h2
  · exact famF1 h 0 0 (by norm_num) (by norm_num) h1 h2
  · exact famF1 h 1 0 (by norm_num) (by norm_num) h1 h2
  · exact famF1 h 0 1 (by norm_num) (by norm_num) h1 h2
  · exact famF1 h 1 1 (by norm_num) (by norm_num) h1 h2
  · exact famF2 h 0 0 (by norm_num) (by norm_num) h1 h2
  · exact famF2 h 1 0 (by norm_num) (by norm_num) h1 h2
  · exact famF2 h 0 1 (by norm_num) (by norm_num) h1 h2
  · exact famF2 h 1 1 (by norm_num) (by norm_num) h1 h2
  · exact famF3 h 0 0 (by norm_num) (by norm_num) h1 h2
  · exact famF3 h 1 0 (by norm_num) (by norm_num) h1 h2
  · exact famF3 h 0 1 (by norm_num) (by norm_num) h1 h2
  · exact famF3 h 1 1 (by norm_num) (by norm_num) h1 h2

theorem cons_row (c : Nat) (X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ) :
    ∑ e ∈ Finset.range 10, (Atab c e).ev X D F G * Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 e
      = (Atab c 0).ev X D F G * p1 + (Atab c 1).ev X D F G * p2 + (Atab c 2).ev X D F G * p3
        + (Atab c 3).ev X D F G * M + (Atab c 4).ev X D F G * a12 + (Atab c 5).ev X D F G * a13
        + (Atab c 6).ev X D F G * a23 + (Atab c 7).ev X D F G * P1 + (Atab c 8).ev X D F G * P2
        + (Atab c 9).ev X D F G * P3 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ev]; ring

theorem cons_sound (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) (c : Nat) (hc : c < 7) :
    ∑ e ∈ Finset.range 10, (Atab c e).ev X D F G * Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 e
      ≤ (Ktab c).ev X D F G := by
  rw [cons_row]
  have := h.hE; have := h.hB; have := h.hma; have := h.hmb
  have := h.hR1; have := h.hR2; have := h.hR3
  interval_cases c
  · simp only [Atab, Ktab, Aff.ev, Z.val, zN, z0]; push_cast; linarith
  · simp only [Atab, Ktab, Aff.ev, Aff.zero, Z.val, zN, zM, z0]; push_cast; linarith
  · simp only [Atab, Ktab, Aff.ev, Aff.zero, Z.val, zN, zM, z0]; push_cast; linarith
  · simp only [Atab, Ktab, Aff.ev, Aff.zero, Z.val, zN, zM, z0]; push_cast; linarith
  · simp only [Atab, Ktab, Aff.ev, Aff.zero, Z.val, zN, zM, z0]; push_cast; linarith
  · simp only [Atab, Ktab, Aff.ev, Aff.zero, Z.val, zN, zM, z0]; push_cast; linarith
  · simp only [Atab, Ktab, Aff.ev, Aff.zero, Z.val, zN, zM, z0]; push_cast; linarith

theorem consT_sound (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) :
    ∑ e ∈ Finset.range 10, (AT e).ev X D F G * Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 e
      ≤ KT.ev X D F G := by
  have := h.hT
  simp [Finset.sum_range_succ, AT, KT, Ev, Aff.ev, Qd.ev, Aff.zero, Z.val, zN, zM, z0]
  linarith

end rows

/-! ### Leaf data and the leaf check -/

structure PE where
  p : Nat
  k : Aff
  kc : Cert
  v1 : Cert
  v2 : Cert

structure CE where
  c : Nat
  m : Aff
  mc : Cert

structure LD where
  ks : List PE
  ms : List CE
  muT : Nat
  gc : List Cert
  vc : Cert

def cert0 : Cert := ⟨0, []⟩

def okPE (Fs : List Aff) (en : PE) : Bool :=
  Nat.blt en.p 20 && chk Fs (Qd.ofA en.k) en.kc false
    && chk Fs (Qd.ofA (V1tab en.p)) en.v1 false && chk Fs (Qd.ofA (V2tab en.p)) en.v2 false

def okCE (Fs : List Aff) (en : CE) : Bool :=
  Nat.blt en.c 7 && chk Fs (Qd.ofA en.m) en.mc false

def Gq (L : LD) (e : Nat) : Qd :=
  (qsum (L.ms.map fun en => mulA en.m (Atab en.c e))).add
    (((Qd.ofA (AT e)).sm L.muT).add (qsum (L.ks.map fun en => mulA en.k (Ctab en.p e))).neg)

def Vq (L : LD) : Qd :=
  (qsum (L.ks.map fun en => mulA en.k (Mtab en.p))).add
    ((qsum (L.ms.map fun en => mulA en.m (Ktab en.c))).add (KT.sm L.muT)).neg

def okLeaf (Fs : List Aff) (L : LD) : Bool :=
  L.ks.all (okPE Fs) && L.ms.all (okCE Fs)
    && (List.range 10).all (fun e => chk Fs (Gq L e) (L.gc.getD e cert0) false)
    && chk Fs (Vq L) L.vc true

section leaf
variable {X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ}

theorem lsum_le {α : Type} (l : List α) (f g : α → ℚ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem lsum_swap {α : Type} (l : List α) (w : α → ℚ) (a : α → Nat → ℚ) (E : Nat → ℚ) :
    ∑ e ∈ Finset.range 10, (l.map fun x => w x * a x e).sum * E e
      = (l.map fun x => w x * ∑ e ∈ Finset.range 10, a x e * E e).sum := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

theorem okLeaf_sound (Fs : List Aff) (L : LD) (hok : okLeaf Fs L = true)
    (hF : Pos Fs X D F G) (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) : False := by
  have hb := h.ub
  simp only [okLeaf, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨hks, hms⟩, hg⟩, hv⟩ := hok
  set E := Ev p1 p2 p3 M a12 a13 a23 P1 P2 P3 with hE
  have hE0 : ∀ e ∈ Finset.range 10, 0 ≤ E e := by
    intro e he
    simp only [Finset.mem_range] at he
    interval_cases e <;> simp [hE, Ev, h.hp1, h.hp2, h.hp3, h.hM, h.ha12, h.ha13, h.ha23, h.hP1,
      h.hP2, h.hP3]
  -- pattern rows
  have pk : ∀ en ∈ L.ks, en.k.ev X D F G * (Mtab en.p).ev X D F G
      ≤ en.k.ev X D F G * ∑ e ∈ Finset.range 10, (Ctab en.p e).ev X D F G * E e := by
    intro en hen
    have := hks en hen
    simp only [okPE, Bool.and_eq_true, Nat.blt_eq] at this
    obtain ⟨⟨⟨hp, c1⟩, c2⟩, c3⟩ := this
    have k0 := (chk_sound Fs hF hb _ _ _ c1).1
    have v1 := (chk_sound Fs hF hb _ _ _ c2).1
    have v2 := (chk_sound Fs hF hb _ _ _ c3).1
    rw [Qd.ev_ofA] at k0 v1 v2
    exact mul_le_mul_of_nonneg_left (pat_sound h en.p hp v1 v2) k0
  have mk : ∀ en ∈ L.ms, en.m.ev X D F G * ∑ e ∈ Finset.range 10, (Atab en.c e).ev X D F G * E e
      ≤ en.m.ev X D F G * (Ktab en.c).ev X D F G := by
    intro en hen
    have := hms en hen
    simp only [okCE, Bool.and_eq_true, Nat.blt_eq] at this
    obtain ⟨hc, c1⟩ := this
    have m0 := (chk_sound Fs hF hb _ _ _ c1).1
    rw [Qd.ev_ofA] at m0
    exact mul_le_mul_of_nonneg_left (cons_sound h en.c hc) m0
  have tk : (L.muT : ℚ) * ∑ e ∈ Finset.range 10, (AT e).ev X D F G * E e
      ≤ (L.muT : ℚ) * KT.ev X D F G :=
    mul_le_mul_of_nonneg_left (consT_sound h) (by positivity)
  -- the G rows are non-negative
  have gk : ∀ e ∈ Finset.range 10, 0 ≤ (Gq L e).ev X D F G * E e := by
    intro e he
    have := hg e (by simpa using he)
    exact mul_nonneg (chk_sound Fs hF hb _ _ _ this).1 (hE0 e he)
  have vk := (chk_sound Fs hF hb _ _ _ hv).2 rfl
  have gsum : 0 ≤ ∑ e ∈ Finset.range 10, (Gq L e).ev X D F G * E e := Finset.sum_nonneg gk
  have gexp : ∀ e, (Gq L e).ev X D F G
      = (L.ms.map fun en => en.m.ev X D F G * (Atab en.c e).ev X D F G).sum
        + (L.muT : ℚ) * (AT e).ev X D F G
        - (L.ks.map fun en => en.k.ev X D F G * (Ctab en.p e).ev X D F G).sum := by
    intro e
    simp only [Gq, Qd.ev_add, Qd.ev_neg, Qd.ev_sm, Qd.ev_ofA, ev_qsum, List.map_map]
    simp only [Function.comp_def, ev_mulA]
    ring
  have vexp : (Vq L).ev X D F G
      = (L.ks.map fun en => en.k.ev X D F G * (Mtab en.p).ev X D F G).sum
        - (L.ms.map fun en => en.m.ev X D F G * (Ktab en.c).ev X D F G).sum
        - (L.muT : ℚ) * KT.ev X D F G := by
    simp only [Vq, Qd.ev_add, Qd.ev_neg, Qd.ev_sm, ev_qsum, List.map_map]
    simp only [Function.comp_def, ev_mulA]
    ring
  simp only [gexp, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at gsum
  rw [lsum_swap L.ms (fun en => en.m.ev X D F G) (fun en e => (Atab en.c e).ev X D F G) E,
    lsum_swap L.ks (fun en => en.k.ev X D F G) (fun en e => (Ctab en.p e).ev X D F G) E] at gsum
  have s1 := lsum_le L.ms _ _ mk
  have s2 := lsum_le L.ks _ _ pk
  have s3 : ∑ e ∈ Finset.range 10, (L.muT : ℚ) * (AT e).ev X D F G * E e
      = (L.muT : ℚ) * ∑ e ∈ Finset.range 10, (AT e).ev X D F G * E e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [s3] at gsum
  rw [vexp] at vk
  linarith

end leaf

/-! ### Decoding and the region tree -/

def dec : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, N =>
    cond (Nat.beq N 0) [] ((N / 100) % 10 ^ (N % 100) :: dec fuel ((N / 100) / 10 ^ (N % 100)))

def rdZ : List Nat → Z × List Nat
  | [] => (z0, [])
  | k :: t => (Z.dec k, t)

def rdAff (l : List Nat) : Aff × List Nat :=
  let r1 := rdZ l
  let r2 := rdZ r1.2
  let r3 := rdZ r2.2
  let r4 := rdZ r3.2
  let r5 := rdZ r4.2
  (⟨r1.1, r2.1, r3.1, r4.1, r5.1⟩, r5.2)

def rdTr : Nat → List Nat → List (Nat × Nat × Nat) × List Nat
  | 0, l => ([], l)
  | k + 1, a :: b :: t =>
    let r := rdTr k t
    ((a / 100, a % 100, b) :: r.1, r.2)
  | _ + 1, _ => ([], [])

def rdCert : List Nat → Cert × List Nat
  | s :: k :: t =>
    let r := rdTr k t
    (⟨s, r.1⟩, r.2)
  | _ => (cert0, [])

def rdPE : List Nat → PE × List Nat
  | p :: t =>
    let a := rdAff t
    let c1 := rdCert a.2
    let c2 := rdCert c1.2
    let c3 := rdCert c2.2
    (⟨p, a.1, c1.1, c2.1, c3.1⟩, c3.2)
  | [] => (⟨20, Aff.zero, cert0, cert0, cert0⟩, [])

def rdCE : List Nat → CE × List Nat
  | c :: t =>
    let a := rdAff t
    let c1 := rdCert a.2
    (⟨c, a.1, c1.1⟩, c1.2)
  | [] => (⟨7, Aff.zero, cert0⟩, [])

def rdMany {α : Type} (rd : List Nat → α × List Nat) : Nat → List Nat → List α × List Nat
  | 0, l => ([], l)
  | k + 1, l =>
    let a := rd l
    let r := rdMany rd k a.2
    (a.1 :: r.1, r.2)

def parseLD : List Nat → LD
  | nk :: t =>
    let ks := rdMany rdPE nk t
    match ks.2 with
    | nm :: t2 =>
      let ms := rdMany rdCE nm t2
      match ms.2 with
      | mt :: t3 =>
        let gs := rdMany rdCert 10 t3
        ⟨ks.1, ms.1, mt, gs.1, (rdCert gs.2).1⟩
      | [] => ⟨[], [], 0, [], cert0⟩
    | [] => ⟨[], [], 0, [], cert0⟩
  | [] => ⟨[], [], 0, [], cert0⟩

def mone : Qd := ⟨zM 1, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0, z0⟩

def okNode (Fs : List Aff) : List Nat → Bool
  | 0 :: t => chk Fs mone (rdCert t).1 false
  | _ :: t => okLeaf Fs (parseLD t)
  | [] => false

inductive Tr where
  | lf (n : Nat) : Tr
  | sp (g : Aff) (l r : Tr) : Tr

def okTree : List Aff → Tr → Bool
  | Fs, .lf n => okNode Fs (dec 100000 n)
  | Fs, .sp g l r => okTree (Fs ++ [g]) l && okTree (Fs ++ [g.neg]) r

theorem sp_ok (g : Aff) (l r : Tr) (Fs : List Aff) (hl : okTree (Fs ++ [g]) l = true)
    (hr : okTree (Fs ++ [g.neg]) r = true) : okTree Fs (.sp g l r) = true := by
  simp [okTree, hl, hr]

section tree
variable {X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ}

theorem okNode_sound (Fs : List Aff) (l : List Nat) (hok : okNode Fs l = true)
    (hF : Pos Fs X D F G) (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) : False := by
  match l, hok with
  | 0 :: t, hok =>
    have := (chk_sound Fs hF h.ub _ _ _ hok).1
    simp [mone, Qd.ev, Z.val, zM, z0] at this
    linarith
  | (k + 1) :: t, hok => exact okLeaf_sound Fs _ hok hF h
  | [], hok => simp [okNode] at hok

theorem okTree_sound (h : Hyp X D F G p1 p2 p3 M a12 a13 a23 P1 P2 P3) :
    ∀ (t : Tr) (Fs : List Aff), okTree Fs t = true → Pos Fs X D F G → False := by
  intro t
  induction t with
  | lf n => intro Fs hok hF; exact okNode_sound Fs _ hok hF h
  | sp g l r ihl ihr =>
    intro Fs hok hF
    simp only [okTree, Bool.and_eq_true] at hok
    rcases le_total 0 (g.ev X D F G) with hg | hg
    · refine ihl _ hok.1 ?_
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact hF f hf
      · rw [List.mem_singleton.1 hf]; exact hg
    · refine ihr _ hok.2 ?_
      intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · exact hF f hf
      · rw [List.mem_singleton.1 hf, Aff.ev_neg]; linarith

end tree


/-! ### Region data (generated by gen_refl.py) -/

def BASE : List Aff := [⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨39, 0⟩, ⟨0, 125⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 37⟩, ⟨0, 0⟩, ⟨125, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 125⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 500⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1000⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩, ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩]

def h0 : Aff := ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

def h1 : Aff := ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩

def h2 : Aff := ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩

def h3 : Aff := ⟨⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩

def h4 : Aff := ⟨⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩

def g0 : Aff := ⟨⟨281, 0⟩, ⟨0, 1000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g1 : Aff := ⟨⟨38, 0⟩, ⟨0, 0⟩, ⟨0, 125⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g2 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1000⟩, ⟨0, 0⟩⟩

def g3 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩⟩

def g4 : Aff := ⟨⟨531, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g5 : Aff := ⟨⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g6 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩⟩

def g7 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩⟩

def g8 : Aff := ⟨⟨1031, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g9 : Aff := ⟨⟨149, 0⟩, ⟨0, 0⟩, ⟨0, 500⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g10 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩⟩

def g11 : Aff := ⟨⟨149, 0⟩, ⟨0, 0⟩, ⟨0, 500⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g12 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩⟩

def g13 : Aff := ⟨⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g14 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩⟩

def g15 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩⟩

def g16 : Aff := ⟨⟨1093, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g17 : Aff := ⟨⟨149, 0⟩, ⟨0, 0⟩, ⟨0, 500⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g18 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩⟩

def g19 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩⟩

def g20 : Aff := ⟨⟨149, 0⟩, ⟨0, 0⟩, ⟨0, 500⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g21 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩⟩

def g22 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩⟩

def g23 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩⟩

def g24 : Aff := ⟨⟨38, 0⟩, ⟨0, 0⟩, ⟨0, 125⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g25 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1000⟩, ⟨0, 0⟩⟩

def g26 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩⟩

def g27 : Aff := ⟨⟨593, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g28 : Aff := ⟨⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g29 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩⟩

def g30 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩⟩

def g31 : Aff := ⟨⟨231, 0⟩, ⟨0, 800⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g32 : Aff := ⟨⟨149, 0⟩, ⟨0, 0⟩, ⟨0, 500⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g33 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩⟩

def g34 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩⟩

def g35 : Aff := ⟨⟨2279, 0⟩, ⟨0, 8000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g36 : Aff := ⟨⟨297, 0⟩, ⟨0, 0⟩, ⟨0, 1000⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g37 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩, ⟨0, 0⟩⟩

def g38 : Aff := ⟨⟨297, 0⟩, ⟨0, 0⟩, ⟨0, 1000⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g39 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩, ⟨0, 0⟩⟩

def g40 : Aff := ⟨⟨2043, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16000⟩⟩

def g41 : Aff := ⟨⟨4589, 0⟩, ⟨0, 16000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g42 : Aff := ⟨⟨593, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g43 : Aff := ⟨⟨2497, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16000⟩, ⟨0, 0⟩⟩

def g44 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩⟩

def g45 : Aff := ⟨⟨149, 0⟩, ⟨0, 0⟩, ⟨0, 500⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g46 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩⟩

def g47 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩⟩

def g48 : Aff := ⟨⟨2341, 0⟩, ⟨0, 8000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g49 : Aff := ⟨⟨297, 0⟩, ⟨0, 0⟩, ⟨0, 1000⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g50 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩, ⟨0, 0⟩⟩

def g51 : Aff := ⟨⟨2043, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16000⟩⟩

def g52 : Aff := ⟨⟨4651, 0⟩, ⟨0, 16000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g53 : Aff := ⟨⟨593, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g54 : Aff := ⟨⟨2497, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16000⟩, ⟨0, 0⟩⟩

def g55 : Aff := ⟨⟨593, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g56 : Aff := ⟨⟨2497, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16000⟩, ⟨0, 0⟩⟩

def g57 : Aff := ⟨⟨297, 0⟩, ⟨0, 0⟩, ⟨0, 1000⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g58 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩, ⟨0, 0⟩⟩

def g59 : Aff := ⟨⟨2043, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16000⟩⟩

def g60 : Aff := ⟨⟨4713, 0⟩, ⟨0, 16000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g61 : Aff := ⟨⟨593, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g62 : Aff := ⟨⟨2497, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16000⟩, ⟨0, 0⟩⟩

def g63 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩⟩

def g64 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩⟩

def g65 : Aff := ⟨⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g66 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2000⟩, ⟨0, 0⟩⟩

def g67 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩⟩

def g68 : Aff := ⟨⟨1217, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g69 : Aff := ⟨⟨149, 0⟩, ⟨0, 0⟩, ⟨0, 500⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def g70 : Aff := ⟨⟨681, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4000⟩, ⟨0, 0⟩⟩

def g71 : Aff := ⟨⟨227, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1600⟩⟩

def F0 : List Aff := BASE ++ [h0]

def F1 : List Aff := BASE ++ [Aff.neg h0]

def F2 : List Aff := F0 ++ [h1]

def F3 : List Aff := F0 ++ [Aff.neg h1]

def F4 : List Aff := F2 ++ [h2]

def F5 : List Aff := F2 ++ [Aff.neg h2]

def F6 : List Aff := F4 ++ [h3]

def F7 : List Aff := F4 ++ [Aff.neg h3]

def F8 : List Aff := F6 ++ [h4]

def F9 : List Aff := F6 ++ [Aff.neg h4]

def F10 : List Aff := F7 ++ [h4]

def F11 : List Aff := F7 ++ [Aff.neg h4]

def F12 : List Aff := F5 ++ [h3]

def F13 : List Aff := F5 ++ [Aff.neg h3]

def F14 : List Aff := F12 ++ [h4]

def F15 : List Aff := F12 ++ [Aff.neg h4]

def F16 : List Aff := F13 ++ [h4]

def F17 : List Aff := F13 ++ [Aff.neg h4]

def F18 : List Aff := F3 ++ [h2]

def F19 : List Aff := F3 ++ [Aff.neg h2]

def F20 : List Aff := F18 ++ [h3]

def F21 : List Aff := F18 ++ [Aff.neg h3]

def F22 : List Aff := F20 ++ [h4]

def F23 : List Aff := F20 ++ [Aff.neg h4]

def F24 : List Aff := F21 ++ [h4]

def F25 : List Aff := F21 ++ [Aff.neg h4]

def F26 : List Aff := F19 ++ [h3]

def F27 : List Aff := F19 ++ [Aff.neg h3]

def F28 : List Aff := F26 ++ [h4]

def F29 : List Aff := F26 ++ [Aff.neg h4]

def F30 : List Aff := F27 ++ [h4]

def F31 : List Aff := F27 ++ [Aff.neg h4]

def F32 : List Aff := F1 ++ [h1]

def F33 : List Aff := F1 ++ [Aff.neg h1]

def F34 : List Aff := F32 ++ [h2]

def F35 : List Aff := F32 ++ [Aff.neg h2]

def F36 : List Aff := F34 ++ [h3]

def F37 : List Aff := F34 ++ [Aff.neg h3]

def F38 : List Aff := F36 ++ [h4]

def F39 : List Aff := F36 ++ [Aff.neg h4]

def F40 : List Aff := F37 ++ [h4]

def F41 : List Aff := F37 ++ [Aff.neg h4]

def F42 : List Aff := F35 ++ [h3]

def F43 : List Aff := F35 ++ [Aff.neg h3]

def F44 : List Aff := F42 ++ [h4]

def F45 : List Aff := F42 ++ [Aff.neg h4]

def F46 : List Aff := F43 ++ [h4]

def F47 : List Aff := F43 ++ [Aff.neg h4]

def F48 : List Aff := F33 ++ [h2]

def F49 : List Aff := F33 ++ [Aff.neg h2]

def F50 : List Aff := F48 ++ [h3]

def F51 : List Aff := F48 ++ [Aff.neg h3]

def F52 : List Aff := F50 ++ [h4]

def F53 : List Aff := F50 ++ [Aff.neg h4]

def F54 : List Aff := F52 ++ [g0]

def F55 : List Aff := F52 ++ [Aff.neg g0]

def F56 : List Aff := F54 ++ [g1]

def F57 : List Aff := F54 ++ [Aff.neg g1]

def F58 : List Aff := F56 ++ [g2]

def F59 : List Aff := F56 ++ [Aff.neg g2]

def F60 : List Aff := F58 ++ [g3]

def F61 : List Aff := F58 ++ [Aff.neg g3]

def F62 : List Aff := F61 ++ [g4]

def F63 : List Aff := F61 ++ [Aff.neg g4]

def F64 : List Aff := F62 ++ [g5]

def F65 : List Aff := F62 ++ [Aff.neg g5]

def F66 : List Aff := F64 ++ [g6]

def F67 : List Aff := F64 ++ [Aff.neg g6]

def F68 : List Aff := F67 ++ [g7]

def F69 : List Aff := F67 ++ [Aff.neg g7]

def F70 : List Aff := F68 ++ [g8]

def F71 : List Aff := F68 ++ [Aff.neg g8]

def F72 : List Aff := F70 ++ [g9]

def F73 : List Aff := F70 ++ [Aff.neg g9]

def F74 : List Aff := F72 ++ [g10]

def F75 : List Aff := F72 ++ [Aff.neg g10]

def F76 : List Aff := F71 ++ [g11]

def F77 : List Aff := F71 ++ [Aff.neg g11]

def F78 : List Aff := F76 ++ [g12]

def F79 : List Aff := F76 ++ [Aff.neg g12]

def F80 : List Aff := F63 ++ [g13]

def F81 : List Aff := F63 ++ [Aff.neg g13]

def F82 : List Aff := F80 ++ [g14]

def F83 : List Aff := F80 ++ [Aff.neg g14]

def F84 : List Aff := F83 ++ [g15]

def F85 : List Aff := F83 ++ [Aff.neg g15]

def F86 : List Aff := F84 ++ [g16]

def F87 : List Aff := F84 ++ [Aff.neg g16]

def F88 : List Aff := F86 ++ [g17]

def F89 : List Aff := F86 ++ [Aff.neg g17]

def F90 : List Aff := F88 ++ [g18]

def F91 : List Aff := F88 ++ [Aff.neg g18]

def F92 : List Aff := F91 ++ [g19]

def F93 : List Aff := F91 ++ [Aff.neg g19]

def F94 : List Aff := F87 ++ [g20]

def F95 : List Aff := F87 ++ [Aff.neg g20]

def F96 : List Aff := F94 ++ [g21]

def F97 : List Aff := F94 ++ [Aff.neg g21]

def F98 : List Aff := F96 ++ [g22]

def F99 : List Aff := F96 ++ [Aff.neg g22]

def F100 : List Aff := F97 ++ [g23]

def F101 : List Aff := F97 ++ [Aff.neg g23]

def F102 : List Aff := F55 ++ [g24]

def F103 : List Aff := F55 ++ [Aff.neg g24]

def F104 : List Aff := F102 ++ [g25]

def F105 : List Aff := F102 ++ [Aff.neg g25]

def F106 : List Aff := F104 ++ [g26]

def F107 : List Aff := F104 ++ [Aff.neg g26]

def F108 : List Aff := F107 ++ [g27]

def F109 : List Aff := F107 ++ [Aff.neg g27]

def F110 : List Aff := F108 ++ [g28]

def F111 : List Aff := F108 ++ [Aff.neg g28]

def F112 : List Aff := F110 ++ [g29]

def F113 : List Aff := F110 ++ [Aff.neg g29]

def F114 : List Aff := F113 ++ [g30]

def F115 : List Aff := F113 ++ [Aff.neg g30]

def F116 : List Aff := F114 ++ [g31]

def F117 : List Aff := F114 ++ [Aff.neg g31]

def F118 : List Aff := F116 ++ [g32]

def F119 : List Aff := F116 ++ [Aff.neg g32]

def F120 : List Aff := F118 ++ [g33]

def F121 : List Aff := F118 ++ [Aff.neg g33]

def F122 : List Aff := F120 ++ [g34]

def F123 : List Aff := F120 ++ [Aff.neg g34]

def F124 : List Aff := F122 ++ [g35]

def F125 : List Aff := F122 ++ [Aff.neg g35]

def F126 : List Aff := F124 ++ [g36]

def F127 : List Aff := F124 ++ [Aff.neg g36]

def F128 : List Aff := F126 ++ [g37]

def F129 : List Aff := F126 ++ [Aff.neg g37]

def F130 : List Aff := F125 ++ [g38]

def F131 : List Aff := F125 ++ [Aff.neg g38]

def F132 : List Aff := F130 ++ [g39]

def F133 : List Aff := F130 ++ [Aff.neg g39]

def F134 : List Aff := F133 ++ [g40]

def F135 : List Aff := F133 ++ [Aff.neg g40]

def F136 : List Aff := F135 ++ [g41]

def F137 : List Aff := F135 ++ [Aff.neg g41]

def F138 : List Aff := F137 ++ [g42]

def F139 : List Aff := F137 ++ [Aff.neg g42]

def F140 : List Aff := F138 ++ [g43]

def F141 : List Aff := F138 ++ [Aff.neg g43]

def F142 : List Aff := F121 ++ [g44]

def F143 : List Aff := F121 ++ [Aff.neg g44]

def F144 : List Aff := F117 ++ [g45]

def F145 : List Aff := F117 ++ [Aff.neg g45]

def F146 : List Aff := F144 ++ [g46]

def F147 : List Aff := F144 ++ [Aff.neg g46]

def F148 : List Aff := F146 ++ [g47]

def F149 : List Aff := F146 ++ [Aff.neg g47]

def F150 : List Aff := F148 ++ [g48]

def F151 : List Aff := F148 ++ [Aff.neg g48]

def F152 : List Aff := F150 ++ [g49]

def F153 : List Aff := F150 ++ [Aff.neg g49]

def F154 : List Aff := F152 ++ [g50]

def F155 : List Aff := F152 ++ [Aff.neg g50]

def F156 : List Aff := F155 ++ [g51]

def F157 : List Aff := F155 ++ [Aff.neg g51]

def F158 : List Aff := F157 ++ [g52]

def F159 : List Aff := F157 ++ [Aff.neg g52]

def F160 : List Aff := F158 ++ [g53]

def F161 : List Aff := F158 ++ [Aff.neg g53]

def F162 : List Aff := F160 ++ [g54]

def F163 : List Aff := F160 ++ [Aff.neg g54]

def F164 : List Aff := F159 ++ [g55]

def F165 : List Aff := F159 ++ [Aff.neg g55]

def F166 : List Aff := F164 ++ [g56]

def F167 : List Aff := F164 ++ [Aff.neg g56]

def F168 : List Aff := F151 ++ [g57]

def F169 : List Aff := F151 ++ [Aff.neg g57]

def F170 : List Aff := F168 ++ [g58]

def F171 : List Aff := F168 ++ [Aff.neg g58]

def F172 : List Aff := F171 ++ [g59]

def F173 : List Aff := F171 ++ [Aff.neg g59]

def F174 : List Aff := F173 ++ [g60]

def F175 : List Aff := F173 ++ [Aff.neg g60]

def F176 : List Aff := F174 ++ [g61]

def F177 : List Aff := F174 ++ [Aff.neg g61]

def F178 : List Aff := F176 ++ [g62]

def F179 : List Aff := F176 ++ [Aff.neg g62]

def F180 : List Aff := F147 ++ [g63]

def F181 : List Aff := F147 ++ [Aff.neg g63]

def F182 : List Aff := F145 ++ [g64]

def F183 : List Aff := F145 ++ [Aff.neg g64]

def F184 : List Aff := F109 ++ [g65]

def F185 : List Aff := F109 ++ [Aff.neg g65]

def F186 : List Aff := F184 ++ [g66]

def F187 : List Aff := F184 ++ [Aff.neg g66]

def F188 : List Aff := F187 ++ [g67]

def F189 : List Aff := F187 ++ [Aff.neg g67]

def F190 : List Aff := F188 ++ [g68]

def F191 : List Aff := F188 ++ [Aff.neg g68]

def F192 : List Aff := F190 ++ [g69]

def F193 : List Aff := F190 ++ [Aff.neg g69]

def F194 : List Aff := F192 ++ [g70]

def F195 : List Aff := F192 ++ [Aff.neg g70]

def F196 : List Aff := F194 ++ [g71]

def F197 : List Aff := F194 ++ [Aff.neg g71]

def F198 : List Aff := F51 ++ [h4]

def F199 : List Aff := F51 ++ [Aff.neg h4]

def F200 : List Aff := F49 ++ [h3]

def F201 : List Aff := F49 ++ [Aff.neg h3]

def F202 : List Aff := F200 ++ [h4]

def F203 : List Aff := F200 ++ [Aff.neg h4]

def F204 : List Aff := F201 ++ [h4]

def F205 : List Aff := F201 ++ [Aff.neg h4]

def t0 : Tr := (.lf 4494041417041090259197823131114045818088575011111304210039000390181403751201077310314033671727280930303290904424381111103101106039938168243101030372726106101010103110200100100111120643909564141400041221444456157014130004465447085961141303872207365456123110359569257909304034503655129103000311636177148111040358337721177601310003801001118689006930013900034654470860011311039308941720011307037350016592103040336964593366512300031163617714811104035701726803031210003701001001001001001001001817869497210303031010010010010010010010015318196391105111684330930003101001001001127792108340120011175687394911301001001001001001001390077280800120150003140004101001800240003101101581808857410170004109025920682121100041675509900940003145452214410100034010012180518413651224132419566312259939588751122296880185131228021601467412120250003130004101001800240003101101290904428810170004290904428710140004101184149110400034654470908200034010011163617715011116361771511124132419566312232723542991112938923071412801201101)

def t1 : Tr := (.lf 2450980393901217000424509803910912140004592031014047400391403320000001093030360130003111031170322203109032415686260910303901001001001196078431456123000310100119607843145612300031010010010010010010010013865098040930303186222431529123000320100100100100100100100150000000101024156863083000389380392209001201001001001603921568610001227221960981130100100100100100100176760978080012015000314000410100180024000310110100100100100100100149019607864111202500031300041010018002400031011010010010010010010014901960786411801201101)

def t2 : Tr := (.lf 2450980394201216000424509803922012130004200039000332652888209303031002300035010010010011960784314561230003101001196078431456123000310100100100100100100100197520416000419504059000318587705384412300031020137784811103034010010010010010010010015000000010100010010010010010012450980394211301204027557093000310110100100151006889241000115098039031020100100100100100100176760978080013015000314000410100180024000310110100100100100100100149019607864111202500031300041010018002400031011010010010010010010014901960786411801201101)

def t3 : Tr := (.lf 960217000423127199649612160004217445953083121300041664041215041664047170355304169632117130311060834309616038848670630803320000000093030370110303100200100100119607843145612300031010011960784314561230003101001001001001001001001564102564192121300048848667708306031759919559141230003301001001001001001001001500000001010138260432410160004276520864810110004221216690830003301001001553041729710001001256380090701130100100100100100100176760978080012015000314000410100180024000310110100100100100100100149019607864111202500031300041010018002400031011010010010010010010014901960786411801201101)

def t4 : Tr := (.lf 53203150004532031400045320313000490140003401201001)

def t5 : Tr := (.lf 53203170004532031500045320314000490120003401201001)

def t6 : Tr := (.lf 53203150004532031400045320313000490140003401201001)

def t7 : Tr := (.lf 53203170004532031500045320314000490120003401201001)

def t8 : Tr := (.lf 1231253597671213130412703101504112900510130478666338965912101004226890591303928651770910313037128532647103120370997768083030320023000312312536498712113036011041100311946051090330781342702111010313020012779689622771217170419351015404771317000413596503000111015045034885240058131000046798251505411717035761839801201231403384539372057123050347352021061030403414858046599123000334021170367982515141011003300207391656121030312020011359653862011141404101069071782121313045762927521771231403232120894810306034761075793103040321959297532912300031010690874211211303199381740571110303252672676701110103901001199716434215121313041701016239741210130425625996166113170378303312032120334878141231003201306036154278540103030319971641806012113038505081184511110034992910047611101031002001991854043120121313041414905101504135964629711110100439565578793012314033608388411611230903135952209177123050378766976401030403991854027247121130312419776258512103032479635028431210103100200174269917158111400043108887321214131114041139068991572131111041792014500831241403204072550292123130366032219811030403102036275146121030370100151713553121512131304103427102041513101704183921090788713101404101810033402610032482250441811317035580331103132386692093040351713552281012113031292838786011210103100200119971643204112131304170101627590121013044885358408501231303251904310035077043090337163327021030403199716416611121130385050812570111100324426792169412103034992910029511101031002001830969471310140004155444366374413121404155444361349513111404113906896726113111104155444372010814033108887327106140381629019513812310034081450985141230903660322196110304033439405117031020362741791210303101810510103120200151713552956312131304103427102770913101704183921090850013101404320704100004595356080690123140349645009330113110313238669209304032013000351713552170912113031292838784641210103100200100100140517487361019892649791013000418447582821010000411865488209400039946324900910003401001737903312610116465764801118017143901111164657648011475172198096013083860543101400042316767070911000417872200730003301001127987955891146335341509123519905111146335341509650757428810501798192907510170004130249859510100004885293608093000330100152099943801029322719109112239283991341229322719109113890236597111301001001001001001001135447807001401500031700041010015000314000410100119905062431017000474112296461011000416847608421040003301001148224592931122784484263114360126698771222784484263111579381317681218025000317000410100125003130004500031000048014000312503100034010011742301587101400043981012485101100045919002630940003301001149312313171179620249711016290629714512796202497110673136245221114025000316000410100125003130004500031000048014000312503100034010013108887389101400041139068855101100044172576480940003301001147136872691122781377111011902809930112227813771110514842950441110022500313000450003100004401200033010015000314000410100122933111609170004735684363410110004294273750830003301001147136872691115631011731117356843635101563101173111242927232901190150003130004101001800240003101101159638581491117000426049971891010000499901825509300033010011041998875811586454382171125496455811212586454382171120708628875118011000041100048013000325003100033010012500313000450003100004801400031250310003401001310888738910140004113906885510110004123354784310400033010011471368726911227813771110323100647943122278137711101118897694421230125003170004500031000044013000325003100034010015000314000410100122933111509170004735684363410110004121092979610400033010011471368726911156310117311131744613618712156310117311111607915388412201701101)

def t9 : Tr := (.lf 8900862794111171704208704170004568839982799121010041099091529103150311158968101031003133925220830603200044639093030341314566871011703310210303901001192657673677513121704879355781359613111104188209073300013100004900945629810810039225354782985137070377530395461060703343106373161131403168476290898123050313817503083040311553259810712300035000311203136997031887121100342119072729111030313020011929270748726131717042162839935711140004763304999521112140491097396287111112044875167923831211110499246609185612101704121879198096121014045780086811011300033782990108811211031908262472211117037700505604311103031960310103120200117852437722501317170482629133672612101704137031015042740391003151613713921131203151613713941131103325190349766123070330322743083060316031956824612300036302113032620311003140210403120200119274400503041312170436945156735221311170416197266004781311130433028120325247201485001371703101613033081313766611317031295781293511310031036625010930303125998375666313110032718275647911103031102001384440863769121700047433130387061212170410280183852882141111041781406989059137170314866260781061703905179376761131003731045559461130503138207526710304034856661327911300033138678171711114034011080318778327494111030312020012510942924171211120410628484342417141011045488392438917137100310442257032412307034841234060930303501001137209810400013171704646629740830603138236186013123000322770051150318203103035010015488392416000131111049263022781001211000451946099054571371703177751793400013714032510940460961403200024893811131703577812982261131003156773040748123050381350751509304031520311003396954487261110303110200125109454756612111204645507097185713101104548839269785713710037016120338276369411113170350899423279113140325246119045113050335125714609304032602212036311529770101030310020011428814991211300031010013899324370102369269536101700041650874186101000049908420074000312805808081000340100166034967421012778826516118246433860912881272978115803479039106011012561288101700041995535958101400041090007008400033010017982143833104050245154101070716124111405024515410322936439010501142881500830003101001001001357203747810001105732307510401125547134091200041273606538011110004152289138741170003200561803093000340100149856969881025472130761112491941418211257232250291118121039416113011616574340930003101101001001404143585410001119626499510201001001001001001001547260500160180022000310110150003170004101001391948109710170004278952212510100004167958040840003200875407200034010011115808850211212569686381113800932321020754780100117017191493101102500031600041010012500317000450003100004401400033010011942204208211110004914185827510700031901424800940003627735670810003401001205603676151138844084165118637970415911383418956291159857014126111002250031300045000310000440120003301001500031400041010012056692202111110004102867382141170003502189066000313801412309300034010012056036761511416360325811166303131851041133844043113718977074411901500031300041010018002400031011012510942690912000423819548085111100043297865870211700032150688830930003401001183182212341147639096171116630313184104814128470911456764638701180120026000310110150003170004101001310198821010170004374459238410140004251094268099000310953228109400034010011548055807311129101413781142361439705111240795284211138352470261160110000411000480130003250031000330100125003170004500031000044014000330100111943463105111100041001010655711700037938888508400036277356708100034010013866713097102388692621111437341474871123384737673113634984485211301100004700038013000325003100033010015000314000410100121617098690111100041968374214211700032641852408400036277356708100034010013866713097104323419738111498388283651142732008843114907582087611201701101)

def t10 : Tr := (.lf 2450980394201216000424509803922012130004200039000332652888209303031002300035010010010011960784314561230003101001196078431456123000310100100100100100100100197520416000419504059000318587705384412300031020137784811103034010010010010010010010015000000010100010010010010010012450980394211301204027557093000310110100100151006889241000115098039031020100100100100100100176760978080013015000316000410000412000420100180024000310110100100100100100100149019607864111202500031300041010018002400031011010010010010010010014901960786411801201101)

def t11 : Tr := (.lf 281031700042312719965341216000421744595292912130004908031215041817049120355304171143117130311060834209616038848670630803320000001093030340110303100200100100119607843145612300031010011960784314561230003101001001001001001001001564102564192121300048848667708306031759919559141230003301001001001001001001001500000001010138260432410160004276520864810110004221216690830003301001001553041729710001001256380090701130100100100100100100176760978080012015000316000410000412000420100180024000310110100100100100100100149019607864111202500031300041010018002400031011010010010010010010014901960786411801201101)

def t12 : Tr := (.lf 1064041500045320313000410640410000490120003401201001)

def t13 : Tr := (.lf 1064041500045320313000410640410000490120003401201001)

def t14 : Tr := (.lf 53203160004532031500045320313000490120003401201001)

def t15 : Tr := (.lf 53203160004532031500045320313000490120003401201001)

def t16 : Tr := (.lf 81685614962512140004619714130500121214041471999999951290003198918918910315033930117944611312037808057608303031528180876103000316647339710111160311948671782821311203470210203100200100100197166641780001310103408130505950013100032010015635359116000131010310100100100100100100100110000051400041632522025800014900032209944752921230003816261010491013113037602106033010310403601001857879361675013130004171575872271181490003824032090385787935781471311403257350511203257350511003206031030370100149160414000434734511165612214035250041000330100126919246202501314000434315174467000149160353838492405001390003686303489340001470903269192460538213113033902106031580310403701001563535912610001001001001001001276243094121130127925285695111400041243243243211900032010018683627791411248648648641111170114278012001558505713711120117157587234111400041010016863034893411001686303489341100134315174447111010010010010010010014133404008001401500031400042500310003201001500031300041000049000320100112437330151020003101001001001001310933253697121228161863721220150003140004100004900032500310003301001500031300041010017213259670920003101001001001001180331491713129016574587611101201101)

def t17 : Tr := (.lf 24509803942012170004245098039320121400041000313000432652888209303031002300035010010010011960784314561230003101001196078431456123000310100100100100100100100197520417000497520413000418587705384412300031020137784811103034010010010010010010010015000000010100010010010010010012450980394211301204027557093000310110100100151006889241000115098039031020100100100100100100176760978080013015000314000410100180024000310110100100100100100100149019607864111202500031700041000041200042010018002400031011010010010010010010014901960786411801201101)

def t18 : Tr := (.lf 245098039420121600042450980392201214000449019607864012900033265288820930303100230003501001001001196078431456123000310100119607843145612300031010010010010010010010019752041600041858770538441230003102013778481110303301001001001001001001001500000001010001001001001001001245098039421130120402755709300031011010010015100688924100011509803903102010010010010010010017676097808001301500031400041010018002400031011010010010010010010014901960786411120250003140004100004900032010018002400031011010010010010010010014901960786411801201101)

def t19 : Tr := (.lf 24509803932012170004100031600042450980392201214000432652888209303031002300035010010010011960784314561230003101001196078431456123000310100100100100100100100197520416000418587705384412300031020137784811103033010010010010010010010015000000010100010010010010010012450980394211301204027557093000310110100100151006889241000115098039031020100100100100100100176760978080013015000314000410100180024000310110100100100100100100149019607864111202500031700041000041200042010018002400031011010010010010010010014901960786411801201101)

def t20 : Tr := (.lf 532031500041064041400041064049000390140003401201001)

def t21 : Tr := (.lf 53203170004532031500045320314000490120003401201001)

def t22 : Tr := (.lf 532031500041064041400041064049000390140003401201001)

def t23 : Tr := (.lf 53203170004532031500045320314000490120003401201001)

def t24 : Tr := (.lf 256240107212104442227007182104277161607181904119174707181804205497449110131804584678163231113130430112210429849859711010210470179614032412101004208959662093210314891059942212313032497959381221231003272260654810303031302001351795470818210448631640081818043804524071978914131304540176585121110210419121275005912101804867600595664631410100417148713291032103448971610911131903113515685032313309032812474303791230003241459806507121030311020013274240008212104128504792091821041260399820918180417603172104156293025201121321041039242670091213180413997147615688615101304665439061010042109000604103210322067365836113190329454818101031803761685992187123130372031019016113000313020019811153008182104319156720331113210416276894085412102104150368924568121018042389410223330001510100436108138411032103494131067721131903530855643705123130330932433878011331003171304103031002001559631880821210486240778081821041008319866101819041202132004120213180423220786671111021041170205101304430031000041140663770103210326632675005113190318576629346212313031102001270755750818210438000139626111321046205458290711131804310272914535171413130443470232889111021042625976002811101804114831856518934151010042142318017103210327345740936113190360147570078612313032709640855428133100311020015175381208182104383602565091819048164957271711132104320767702831113180427778651357111021048394802305450014101304250031000041823668789103210322067365884113190347635417495212313031002001101202104167849794010132104197710513190478513701651013180449775367372111021041415518001291210180498243506101704531323637525651410130434881798909321032073535031511319033404892347103180310796189466901331003738604309031302001101212104139322885091818041678499156101321046479041319047851369690101318044977536832011102104141551800961121018049178305101704531323646432171410130438676001809321035328769214103190347853820601031803151621397311313310032469043090314020012602192104616210207182104123620146091818043602132104131130513190416000051313042622605101904700280108881110180432000051013044381832627103180310020012602192104616210207182104123620146091818043602132104131130513190416000051313042622605101904700280108881110180432000051013044381832627103180310020014000674184109675210621000446907750718000411133172007111000045319864330930003401001406626057121122266344014111552629522441212884794332115843730682311601592268135093000310100100100114806703372012001438278419611150159226813509300031010010010011480670337201200143827841961114018390923108210004962911321091900044314030255311130004589934188151110000440100199663249297115457437258511295302202899121179868376301295579155898113016966144302101800041012010010010011393228860391239149730996112015872902208210004219091632310190004309050364271113000426796067378111000044010011277318186331270028010953116177570917771253592134756112038005370001210117942535531021000415518894844812190004964601789550121300043955901392001210000440120155946536561113067226879911418644639919127911802784101374697449781200170110118000450003130004801300033010015012100048002190004201101605551800821000433290843701019000486240777952111300041260399825161210000440100126193920854012928831467791192515423920112252079965032122304756104701218025012100041002180004100000510000430110150003130004101001651782180821000414775510011019000410374250609180004839480230541113000440100126071287365112335792092219127051798425811220748501238512404989517044121302501210004100218000420110150121000480021900041000005100004301101142723247092100043418217617101900048857209808180004119470511166121300044010015708929890371247788204466712133243644891713177144196863126414538368301210025012100041002180004100000510000430110150121000480021900042011011211626350921000427584207301019000417655012081800046560533209111100004401001222229210859121312106641821255839451820912959006398001117173861370012901501210004500004130004800230003301101501210004800219000410000051000043011016713994730921000466609615425111900045044367866101800041062647294700014100004401201398202938972122125294589401246005420378111116421016241213050865018712301501101)

def t25 : Tr := (.lf 31903240004212770523000410603220004212766061000044255320690003501401001)

def t26 : Tr := (.lf 245320528280459996176081026041912041010046504785571241291003120236753636713909031028655073280310431832083250315136820622113120315136819899113100331683917501030003191297470812603218180511203120200111815940726280432997206262604116677973131110260439223392232056141010042396770370877814909031442456080932703402541107324034334059634231231003573568439131130003903494487110103031002001236817062828041007972108262804285951007262604106816990825280410274723082526043871814072525042843817700911260429728062685045141010043572049000351124100909327031183738660932403255620504291123100341339970419113000354113302683111030314020013949443072828048530519072628043007364072626048664508072528043222414072526046202474073250323102784709324034617515597711300038010014179080626260448336052426043512365844101028048783850865101026041676643938211102104284488788002601410100435998538561092803183155002510926034837479308327031272890220932403471666663275123100331729231363113000373262001911010303130200131784830728280452900540726280421115710726260416365630725280413406110725260473029210312335360432821149100324670721083280349341442083210320263462081030003100200142929206262604317891924210102804648204102704171716795410102604721962022010102504740977840110928037395089647109260393418059120315907163209327032123550808326031331848260932503727034840832403357709954004123110313020012988530625260444030860521010280450041097041010250412509404211092803137039260318757567009328032726852608325032184043120321920431103918242257461130003135515069091260313698506110031202001357320062626041971339268101026046561050280910250415552179501092603108265727898941491003606939146378713909039483094073280339072037660113130378144076716113100317973137771030003840474681910103037065905101031202001473724062828044336490625260419033070721280418948958181010280424000354121010250424680410000426069491361092603648123640832803192002830832503232161422991130003180212603738590511003155320817911110303130200135550806262604381892002210102804142203229210102604754550510120460590974461092803284406462210926039612705913034847278008328039318354073210317563627095113130369156473061113110318111064929113000373849051010313020013434764219108477307072700047342090626000488074046211010000474340678321090003401001203614828201132482944906119137502670101174113388411135368505671160142291815309260004638076353200013900037333733104103000330130112761527065111276152706411183343327610338334522910329361004095015092679908280004784657078092600043342392400001210000430130113369569601026106408409668478480095608778143101018846734104013118988072800043762711072600041777559072500045214186308300034010011422047442311249519043331113035465830113010168753911223981687501130112233323509300031010010010013058330872211001905265936310201225092244092800041012010011800737952111001001306575638410101336138907280004789933107270004220402062500044884441260910003401001176321745110268911106931178993311971039075530101066146718321000170125022800042502260004201201200032700042502250004201201408925290827000451115660726000410483005178612100004287988309351190003401001361722545274122672577654421216876757429212168767574292121675502182671218021702260004666670510000433333059000326703300034012012502280004200032700042012011058869808280004109311449092700041229117708260004206069210825000440100116485536594112847095811431110931144902512983294149291111345687164012130225022600042502250004201201130227000466670410000433330490003833031000340110118881614082800042467072108270004115301230826000412335360605111000044010014934144242011126382191883120016757026341311472111101421110021702260004666670510000433333059000326703300034012012000327000425022500042012013258866458102600045775696175900014900032013011155139235191211551392351812001260709316631167197826561090125022800042502250004201201130227000466670410000433330490003833031000340110168280650728000433002646082700042062014072600041041629717011100004401001416651886801133791928345111217005185711433648111410173840234541130110128000450000410000440023000312500410003401101200032700042502250004201201999644107280004480007107250004194151029810100033010013840056658911799715303631100115532082382112813976241011201333031000046670390003501300031670310003401001250228000420003270004201201987801807280004260709320827000435831720726000415787430725000440100112629940403117902414012511260709316631128665376605114397744759011101701101)

def t27 : Tr := (.lf 1281350628280428385052525041942005908132604696129676581113130443602023809712101004115404909032276128073280323326230732603511756932110312033248808431103100316489578109303037011280312020012012627044840140626260483877406252604268267028810132604106690323340013131304370977441710102804121826004093280329627556616312300032784721693961210303901001201262704962096062626048387740625260462151047681013260417264070309325036397489160931403585153645201131303466443797473123000320112803162463230850121030310020011440453072626047535561020101326045334516039361213130423883388071010280474195488335001310100480857438083280380314389083260327019457083250369462553130113120314588941693112311031002001820720526280437995706262604236639156710132804410363803210102604617299440832803109187210832503123034608201131203218374415351131003221404132911130003144233423857113113031002001812438062626041478514908252704255693313092500041178341072125044013215054101326047634626340913250447766776425131313130489306943409102504244308028451131303103992079759123110310020011753690628280429888620726280421612799511111027043138860139101025044874765093565131013047559962554142131011048722262308328032269741008325031560608063521231603724760107661131203283002836091260330220019811581311003120200129352506262604360692062526043658721277101328041697237126101326041264033190932803126403319093250314742857730912103037010012935250626260448401406252604323312688810132604161751506510132504453019644083713131304129516622010102804670374820832803128194628010327034960068539281231003684151509201130003394150511003981519247211110303120200125980041251013260449493628349281313130424664555109102604190210210498987255889961310130437508051011043157062208327036899259782311231403150486954613123130315785312210113110333923474080113000328021280312882785009126031302001160090707262804758974320110132804203668128010102804349355640832603651738090832103263649604801130003190489240091260375294051130380100134933763041022525090728000448456806270004321902088310100004796249372091000340100112876083530112445811729011595347341410128080367441110512281043116013624751250925000447013238700001390003108414419250121000330130112302448739119402647740100018673153540927686230209501377608907260004298423062500042710955391101300048995735300930003401001238738487310108438215651121404956101412302087089431140918995939113013809784808260004101201001001001304782784910785577648091014066120626000441288517071013000427495200509100004273588610830003401001109980802010159655028191191257875831027029892671065224736341000150125022600045000005130004800033000330120120003270004250225000420120110513968082800043771425708270004231247412281110000415771889309100034010019249896491011130361229976128535225584104751123360211335013737011118022502260004500000513000480003300033012011202280004100032700045000005100004125000510003401201319737607260004209680434710130004231247412281110000425268770209300034010019249896491011378622650661110103419049412206704771901148751334129111402120228000412022600045000005100004400033000340120150003130004101001910561707270004151508090826000421620072082500047251791256101300044010011729605773491229007165025113811278230311121206474993128488876266011130225022600042502250004201201120228000410003270004500000510000412500051000340120153211630726000413696177010111300048285643561101000043010013314257424211382134209191138213420919112599801935711337019627361110021202280004120226000450000051000044000330003401201200032700042502250004201201276482807260004212122707250004317458999421190003301001804616124391163491799884110012211862512911136201712021190125022500045000005130004800033000330120112022800041000327000450000051000041250005100034012012272807670927000419360570726000411650725138111300043010010014660290055311273883668003121548845900511107845209536123012500313000450003100004801300031250310003401001200032700042502250004201201348909317092700044932910626000419797451215111300043010010017918980486311428099122031123946328963101550918673401220125022800048000330003250000510003301201500031300041010016403627072600043035897328311130004814672607810100004420569764093000340100132586904312111051424409791200134935565691113892355668611101801101)

def t28 : Tr := (.lf 1345674408272704106077807262704151260525260420002248800512131304867412181091027042646865849851210100463639374409927039423951708926032342049100351531529789012909032020522408126031382305110031202001340364925561127000457880426260458115210082127041012126041579479436101427049422621726101327043707376473101326042925400407101026041100210116156514101004343039044071112703120508061090311020011381908562861227000413982250726260463251706252704815930062526043357650031411142704364614924310132604373231751578013131304186472302504311410100416624611129392149100326687057680581390903110213134366121270311020013519129492102700046833261072627041983411072626048317806688411172704240445867591116270471656936163111427047854255614101326042616732265659131313046802102404535172056818121010041002001142814207262604417866807252604275052507252504630150086510232704245581354091326043145000550913250469712967081324041262852711628131323041250090018611102704250018003711192703103033880519531491303745383815410127032515350610103130200145512306262604315895863092327043295204908212704624637540910102604130210240415794794268201310100461060802691092603110922069120394226216830511391003135092013310127031002001884528207262704758311062626046575392072127046575391830101727042892286838101427041225961846111132704269381055310132604303324447310102604180427123001111410140447087525727221310130415735041490741310000494175051454441390903120200146600406262604936581190825270421640731465112327041797041427042028430812101326048190181780910260430913051023046200392703807173366050013913033202791752000139100351746195541012703276850510903120200126124906262604596010062526042596992808242704530276406910232704569739150821270443720143251013260430335921951013250466284551259001313130411225415218041391003319290590903259611299911112703429670511003120200110229741082627044474460626260411730453082527043828807134102327042240072232471214270420459482289111327042573996839101326042248537057079131313045930647160910260453960943809102504218890061023044575261681699131013041563751350811290903499500510903140200165831120726270429918006262604861660607252704562932062526041199041727041199041427042249129433511132704215415188910102504813500510230427188245141092603430830375210925032028851874656214913031018750691103627250511003140200134160631181010523648809230004568892076210100004421049049210900037291742908100034010011433470206611197988225081192731117601011961180956111084382526311601167420570826000420504689100111000046071771202001290003301201113233548411112553636186114100937820992927078309648725470850124081009409270004299080846001113000420120100111963233851012117775521000111945236909401187274973092700043185589072600041619090625000423050542681013000440100112952721811092202170731017805475544812254847159191132153151665113012489226072600043389132187011100004114546415501190003301101112656004381190691926841067782643741047868835861062649859571010114801206260004175902785092300043148055715101300046676777170910000440100126707108681011256867425111477492312911151260784096543428406100016012502260004250225000420120150003130004101001435241807260004458589841010230004458589841001110000414296610075119000340100115484271625012120311188350120015689862219211436638491491117022000327000425022600045000005130004301201670223000466703100004333039000383021000340100157125700726000457806940725000423122776541023000420885627971119000340100188016809023114177125594211462455530811145700556223114923180450811140225022600042502250004201201670223000466703100004333039000383021000340100154027481082700041109053072600042056027289711100004285932201511190003401001250546512861198306986096119514802722411322481203961147627921059111002670227000417022600046666705100004333330590003401201250225000410000052300042012012620122008270004150878450826000415688336082500043687772259111130004401001125506688111121475108903651212130967008912120702760041121256839946541290120003270004250225000450000051300043012016702230004667031000043330390003830210003401001128911062600045248374817102300041437945179711130004112254156810100004401001449016627410552727240531116024022039112121379695010688808935281130120127000425003130004500031000041250310003401001250225000410000052300042012014542139072600041040125072500042429948837811230004103861173741113000440100183210007351041544469497115275342370631236337112231111897823695001220113022700043333041000046667049000316670410003401101500031300041010013617148208270004682702507260004239703225311113000473636074661010000440100129454429864118115407519111449825926971139888981179114933527682411101701101)

def t29 : Tr := (.lf 9118900622280464944052222042502172204300210260418669582264412101004610292603110604910039549940028361290903760122107325031217327408324031159647611411310032019668130930303100802148310300031302001192585307282804192902907222204615010111410102204697504101204136101743602681410100444029220323811740624073149100330830317060731390903959523830832803103978265093210395441192706113130329017947857912310031319143729681230003130200117665260728280413386230722260415021024041845846346011922039900247867573139090330722152809328035150124808321034736863130311300038010012759077072828041083652908222804168177510822220412021026046902102404260223109792931410100411510628077531391003493340590903240507693093280312007244609321034212236142103130384244725531031003103953360767123000313020013960807072828041053906808222804430381062225045234909072222048858695689101028042475061998992131010049175265208328033605711073250315439550745612311035310366362111300031002001539130062226049603980192101022049572705101204235210042477781410100421565219251092603377793422099240347042008495556149100315739218905712900031725217508326033022347375103140310784295381512313033763360671991231003107304014939123000313020011074005282804191180110822280482497710722220418736638685111028041813245317101025041649954218711102204536150510120441420051011044678005909033284544700932803949275807326034902313035176153932011300031302001693438407262804100828740971192803181288412431192203119062069120310494063150500149100328010303083250310434504083240370901004565113000380100155031040726280474617095681010280437308547661092803451304271110922035969367808322037560331603119387353341123090370100117640052628045921223072222042035120517511102204162375061012047991431584556131010048617089476109280346326777533119220326476926319611149100350948436083260340598162975113140312786290405412310032757468632331230903156389807321130003130200193330106282804511230907262804167800062528043294000622260431954416231010220414922206101004639088309710922032984440691003665318690832403175397980832103136011474311131203136011486251131103574695578910300031302001341550866210806487207270004156282062600047099886482101000046421221669109000340100115557102590112704221630211613490124410154500290541111746209013116019011090908220004139373877467121000048552656599331290003301201115303581011119892790748112787477550108169588130918304996771050199772160728000413824754082700046371540625000497542330722000440100150972293971079817726091111382475401111390169329211140674479272113011879759515103000310110100100146993987878110011391022039311201113973019571128000422565214781022000420130100191178415657110019026085911101791955109411101629294007280004306174907270004148727007220004453061040810000440100118122441609502529096011129711364051058584665551011203857306110016012502280004500222000420120120003270004250225000420120124997501082800043623425408270004933944707220004129275061510100004401001517100245810197394504719123364875286711347722876671161961327554111802250225000450022200042012012502280004200032700042012015543265108270004323478307260004705630127431110000475558684409900034010012807408772861214263719917412856933748921116700428842212996309079871117022502280004500222000420120113303270004801260004666670510000433333059000340120176032970728000460736590727000418286870725000411707348082200044010011462949334111608263767391160736587511046829392535114127415970411140230122000466670410000433330490003270230003401101250228000420003270004201201217033490551128000482399415101026000412038678860000141000043828558058411300034013014815471544011149549434723123364875286611899968898021114341288645111302301220004666704100004333304900032702300034011012000327000425022500042012014530586208280004336487530827000436264910725000436625575082200044010012901192514511362446897377123364875286711146502301167121264494034221290125022800042502250004201201133032700048012600046666705100004333330590003401201119747520822000414923419064111000042984683812711900033010010018954051438211298468381281118052171819113547758017103011302280004120226000450000051000044000330003401201200032700042502250004201201202990810827000436183800722000423974294754111000046893671580811900034010014197625260311185822021124122764950802011334750681221130836060271112012012600043333041000046667049000353023000340110125022800042000327000420120111745087082700047831857072200045872543374101000049060280579109000340100153696123361029865647906110011958233991111643065398410101801101)

def t30 : Tr := (.lf 1469650628280412594306222204536464348091322045824266853611131304663614638448121010041730310000426756270732803129280407325032944552917411312033218819808303031002001205723607222204101212204706048069091322046590022208102204277579740093260339121552920113140326847142500113130324770139694912310034035315473301230003901001107834062626045016205222504601102604160292203900304910039403316408328033080473870932603148165980832503424535988737123000390100177864906222604846140413910132204851322910832803101094637093270374136704083220397564206681031403268849221552123110370100110405870722220410405877581013220491157755681010220430110200484602938130921310130413797997083280333298769083210311405551707113120323972315859312310039010015672410626260412530478082527047298760625260451577359109250004259423407212504698293175091325048614167073280319075105083220380100165716806282804240132507222804367110062226043795550464811102704219053136810102604339361117210102504152987598249713101304582524907772913101104300292803846372820832803377780900832503608505347831131403110070291045123110313020015157780622250420242850722220435489981151013280483112800081025041380620002830139130367003910032609261520932803311371728093260320103310039010016812850622250420242860722220413711879701013250459509240409132204384220513170428254887020781313130483112800081025041673277710932703192926850832103615599650645123140315975310441113130312563981689921331003120200136537206222804454808062222041021548948101326041026032975117131313045063041027049096168730910220420520659387501310130429603327031383197308322036358148784381231403328329911161131303107924063110312020015012627041446510625260424248870722280441021728045306897445101328042013280374440288083220349880431703801001350343364210199879207280004710721062600043395355534101000045139202073000340100113581422138112278104803011807551152010124764759641110785557885116017963591708260004138025860825000454794752430001390003977330584093000340130111069371175111095895048611244332646096370873360921773258309501156250710830003101101001001390626774090011156255070940175863306250004759013607220004642163963010130004771394242093000340100160690625611025686558523111671620019181230360545231112349101864911301121282741093000310100100100130320685234110018974922811102012893019360925000442546823465001313000431560596641030003301301231441548710170187293871116229714471110018669845534101012057905270004140167062500043273600622000451228850981013000440100111213343051020491540393112051211917111130943905310107911193021100170150122000450000413000480023000330110120003270004250225000420120137790206280004792339207270004198084807220004184321965161110000440100173728786066113988761080811289410015201128941001520111477843145111180225022500045002220004201201500031300041010011327537308220004873744529610130004886532741810100004688765050830003401001354613096721117219126347110013537083566311155928769401117025012200045000041300048002300033011011202280004100032700041202260004500000510000440120121814980722000475580444409130004184321965171110000430100173728786066113384117525811338411752581128138402684112618354775711140213022800042502220004500000510000440003300034012015000313000410100128941002082700041004822808250004125793610822000416296915601090003401001836452106171132593831201028941001521115031744430311458442938901113022502250004500222000420120112022800041000327000412022600045000005100004401201861416707270004972639507220004949324973910130004103769363051110000440100141507745222111721912634711258332935191118151709317112233432867011100213022800042502220004500000510000440003300034012012000327000425022500042012018472734508270004853662007250004676297107220004465290933510900034010017759877506711930581867010847273453671127051882407115095392210411901250225000450000051300048000330003301201120228000410003270004120226000450000051000044012013287157970927000442147970722000458172030811013000433245120009100004401001132980480010226039099251135131970656912161942842291112610520211612301101260004250004130004500004100004800230003401101200032700042502250004201201317907476092700046620260622000441041318781013000430100100116416527511113343240038371226481040131011411719299812201250228000425022600048000330003301201500031300041010011190184072200042122758994211130004339641439093000330100100184910359771110014760735381102822972032411101901101)

def t31 : Tr := (.lf 141662360827270463991637209270004172742062627046809505222604715390521270491721636081527048011326042034433026101213130450110260421178212661212101004117759500099220361680491003486909292505129090313020014512417227611270004342159080826270439326551082427045328300622220468856754082127042012122044775165830101322045239045838101022041154797800026414101004420292603494703920099250311020018499401496611270004626952480826270430105430725270417545820722250464513620722220425539935158111427045563453030101322041308134831555131313042030739583208714101004197072442676801491003635563284901413909031102001103401250824270421699780722270454637060722220458121149082127047606654669611162704408257968641113270413367017315111322042627103123461131313048102102404103956550497613101004100200111467503082627041857594072525044391839308242704850466948092327046869654072225045155854072222042297910080913260425574267351013240417998493860712101304461230479463413101004611601904894613913031102001201270004233109560826270439326550082427041939148072222047346751808212704114761256891115270414872366659111022047185243055611101004130485263021192203133503069120311476125588611149100311020016184896072227042200758072222042381135072127041994640324311172704514776002091627047173663562101327044460763425101322044401515500101022049040022268101020041682606666105614101404160316728611713100004904002226822213909031202001537801007262704321720770825270428752570722220410756020263111627044812224375101322041088305102304283249290810220427292807640119270312029260366784828709171391303107627075050013910031102001457322568510270004216571610826270421234015082427045056302415102327042460944072225042861095072222044651552708212704316018903110132504918147283310132204632037802526013131304219040590903110200159075570609270004143349830822270422007570722220465421395431016270413839599961412142704155121544291113270437308927211013220443273614896612131304817767404091025042799272830910220415503102004306027108702913101304438959773283913909031302001167335879310270004393260707252704203898207222504442032223042060793072222048214208098101627041140310260420099277391010250440198554781092503410709952110922031121640691703187811034113361491303120200134018514781072944435082300045704705220004549849592110100004406969273210900034010011385459822011191363773061195381031461010768805798111039272770911601382701762092700043063982660922000415140436200012100004619345609200013900034013011178129473711126897209081168551048609922784343099145887108501269111762092700042474259270011130004201201001989703709091701413910100013071011770940116687552509270004156963062500045878368072200042144443461101300044010011255703299108577773845101582977516221223513470533112698616261711301412158699410100004101001164863479761182431739881082431739881082431739881082431739691010137767052700042266060622000434023916661013000412516587971010000440100150066351861011106249071111106848214511159689409010467611142010001601250225000450022200042012015000313000410100137550121121023000410372398082200044909809914011100004131088501971190003401001170174696168121244138986741223095956038115670660784611524021793151117022002270004501220004500004130004301101101260004667032300046667041000043333049000340110174903290725000429961317521023000412617861082200041820941012011900034010019634145528511364188202401159922635045115047144353311567423842441114022502250004500222000420120110126000466703230004666704100004333304900034011011310885020102300041262491072200042444127092411100004262177003941190003401001453296829101110131794263612226648414561143832576222113304366524911100270127000430122000466670410000433330490003401101250225000410000052300042012015797285108270004145660610825000425629093082200043490611119711130004401001116528488753121396244447911281651593769111025163720231210597642202212901200032700042502250004500000513000430120110126000466703230004666704100004333304900034011014651552729102300041600603072200041264075602811130004301001001505630241131114359407870312640241039510658337425101130120022700041012600042500041300045000041000044011012502250004100000523000420120153813506250004134006401881123000410438561082200041214567487011130004401001430508300310485826994811131659550324312417542446331112909698230212201130227000420126000433330410000466670490003401101500031300041010017512441408270004115894550822000422141872068111300046721537089101000044010012688614835411751244140951100132914745597113291343109811101701101)

def t32 : Tr := (.lf 30110250440029240311199586809922036971891869411909032170541073250359803310031428663411103090328750016509303035011250380500942081220310880051130311020019316502270925000432681214082425041820015072225042197815072222042450593328102200043701194595811132204374919452051192003542861444045113913031494096078250340444405509324032754163377301232303754006060551123090370076565314312300034935702362041210303140200113898935082525047890495215679131313049458397963511925031499765747782851590903179777727093240320468476836113230320665742083220318254776950801331103847835385810300031202124031392852550101220311569051110342798013036811310903130200114089983082525047890495182019131314043202925032417458714806514913033303341650932503790127210832403133216497441132303236480793260123000332653040967111250324070327802634141090343854526933112103039039405331034131010312020015253028975102500043063005108242504645804062225041494096204101125046928284447591290003111994063093240317776666165412323034457128177211316031688524052992133090383258414859113000332703058362381310003110200120838734082225041607697507711142504135292942371113250410925605466119200318711784310119149170327279739917000149140316735571563759149000351550825009325039764967607711323032905077871511300036903747723101220339068366423712113032673164026901210303130200111975420725250452700499139111422044826741558377814131404677720978585551491403448781189531132303295495809093080317552348241030003701001170864940510925033417298720335139090386400795789312310034322902973571230903144740991810303031500330003267257890052913114033052140156084131090310728895336712103039010014271624240914250485432467260012131304814513348093250362261640732403273383895210323031581792943789133090330521401110001310903534515727910108033343042070881210303924741086750121010370002420967312100031102001487039407222504150114907222204155852612093220338687051010340100148703940722250415011490722220415585261209322033868705101034010013655221310104470771072500041938602434102300048761239196109000331762882891010003401001182436856761117522478392113877204867911254103063101172317244209601672181607220004110373884961114000411019493685111300048753772140930003401001441495539851144077974743111306167747101226887263329113402493787103013698964350922000410120100100100114795857389113928300156102019740788231101400047505744350910003201001389631529251100138963152925116004595484101798042761011101456842968010140004101001182737187231100118273718723110019182765104100015015012200045000041300048002300033011015000314000410100158271909082500042222083270711230004557141007220004239064022259129000340100111952769637114781280445181244441665413512222856408871112734648633612180250122000450000414000480023000330110150003130004101001704053830825000412206209510112300041368303479681290003499651164771110003401001289582366394122736606959361224412419019312399720931814125396751697911170250122000450000414000480023000330110150125000410000059000325000410003301101648089607110250004185179522054001490003554621861651130003138074951542513100034012011481126415701237035904410812138655465412121104599612341215692681253712100250125000410000059000380023000330110150003140004101001530575837271125000457525466618000149000310957761091521330003527004991385001410003401301309409736576121150509332361227394402728812421603993108122587528593711290150003140004500031300041602300033010015012500041000005900032500041000330110185432506250004202697957931123000443956310722000417086492701013000440100168345970801068345970811041223051293712175825238091114501820753212301501101)

def t33 : Tr := (.lf 398950295061123230419714835082223047071405222204817701359710102304319593910271192303826752307922038925797144461290903274604523037159041010390100145053166038351323000419064620722220468612579909220004557505437110212304460995407212204171849750820220459764485635111923041747888214311102104769866826009913101504797246084151110000414078017068801149090340918472256201312303120200123492235981181323000415259103584111923049536939740221217230432358474903444141010042989801565611922034428198711751139130373228409650581391003289464202098230325000055100318454051331391312303133301732347121010311020013665131945926132300041052348583981219230444228153058351317230419101832171014220411634281389111322047368838342240131314045983287086326131313045542205337082131010046314866655108230317098726564411312303658670934945113110031102001190646207222204262488197210212304727242614410192304522761067410132204332114886323313131304279647119441110210414749280875111020047323427176831210150476258472141871310120431326804540691310000484497903543212523034941821701361212303120200134950661245412230004190646207222204531548261210212304481164284811119230462236651726671310140487799553409921037879287068810139100345377978785212523032159606652019014509031756119971817131230318070952110691311403186450901895713113031202001737032300048936779396101422044183041000043010011772828624471223230417124960722220433492234411014220417945801441013220440021122043302102304340292103111637638234561491303176017935669111491003130746488932713123031939660166021211003110200119064620722220420994403309212304444171011381119230431785366061013210425567827081013200419001452517901313160422467344414351313000455521376422101310230451135654150001391003392659954149013523038560358142531212303129767979930613109031202001496604192304320161290852213142304730004101904249764572835013923036218170103109220362441141509661391303124882283019331491003438038230322838051230318021210336021200311020016500323000439984410095001313230437500410000474764324550001391303750004900031250311503192575006700013109034006041000380100137007433901058091856081900041288851230913000449050352301010000468943051909100034010011962014091811929452996810522843406510153255146121153292076791060145485995111090003101001909719902310909719902210001001200250110394847451013000410100100141579389791041579389791000120789695101040111387864579112300049753986072200046558227958101400049948752005101300044010012623291183511397950080191116172937172612390159435011113846030031113011912778079101400042594397608900032010017703000269105188795208765111231710001382555617810101962875033091400041234815010101300042010013851500135104939260043108790760179100014396263412100016011000042300045012200045000041300043011015000314000410100176258470722000414032258409190004132845954231113000457394109317111000044010012295764372661261649836940112656919084611842848298761140568285923111802100004230004501220004500004140004301101500031300041010017481236072200049557571700919000446876780261111000042917551334211900034010011291560943621215210458720612145185731893126382861588011145142508321117021000042300045012200045000041400043011015011900046670310000433303900038302100034010011864395108220004209379058091900042966205530311100004169148847111190003401001848184517921193153880028116979346110101525169437911157892752891110023330323000430122000466670410000433330490003401101500031400041010018936779377101000310100100100100171494235016116033020221109012000323000450003140004500031300043010015011900046670310000433303900038302100034010016369706072200047582989750919000476703481231013000451135654151010000440100120454261660112045426166111210029005335121525169437911849076965101130110003230004250031300045000310000412503100034010015000314000410100151225812209190004249764563711190003191277807910100033010014995291274311499529127421112806453058312153022246341139559007056112016702230004333031000046670390003167031000340100150003130004101001520127642091900041121464868311130004747643245510100004436699650810003401001299057298201129905729821111599376403811215302224634115327887897411101701101)

def t34 : Tr := (.lf 380224000425480423000425021800042547805100004509550590003501301001)

def t35 : Tr := (.lf 877060528280419021022046959086487751210100440761996109926039127336275411910035643308924561290903528326107325033526541073240312288709688113100319710384309303036674524622103000311020014601055072628047930320626260426167047721010260497700410120422546609082221310100445093218164441391003464903350832503820158850832403277212290761131503185961339215123100311948016213113000311020011368178072628047471040626260412021025042254660831594139100345093217552751390903574644520832503234097120832203550230003801001517712107262804205518907262604150210240451021021044509321773084131010042254660922611139090318721329083250350475603501031703670649627781131603204819260239123120331235589820113000311020011289985072626042801648072526044952630431101028041319095408101022046341707915109280311817695331092603578273840832503789871060832403829278231710316031783431174311300031002001638838062626045592205242604458081058810102604882715872710926031083700691203676398272500013909032642648270932403312835785410315035264112595611310031604345954103030323064338085113000311020011325844072628047758470626260416752143701010280419792077791111027042578610337101026047093184006101025042099103520191131011048799960998556139090347326149083280384854021818113170377413889037113120322567962241030003120200131703890726280498647306262604311278288710102604500117975310928037084827769180139100320322281209328036413484073210356575168825113000380100116745200728280428644130726280473669706262604369946272010102604638894855831110100420503922031342810609833414910034617786008328034013260314302442083210325556536109313031102001113199507262804348335062626041768331032101028043695605740101026047702102104350000510120417858915209411310100420003922035287432419768139090314006163083280317440686083220328293296236113130313854834644113000313020016245740626280413835106262604401260004185169836210102804240919457510102604901102104185740510120418574051011041144935408711928036851963320992203897061840832803123935318093210337772972411031703510906774010300031402001339541870010211588207270004111204062200046339584164101000044454283780109000340100116449769098112158773588811105632866821113123985672111196360994511601613041171010900031010011226082342111122608234201100100120025014496979508280004101201001359758361710001001612488630094011768436072800044543572072600044251490072500042114973008300034010013401191785711141474860271152874325041036348572521112758147498811301313962307501110000415829425521030003201101125584923001162792461501045852809958116279246150101799302101911201215045440828000450731375561027000492789628409260004258049366810250004401301206439493411117203635509507313755710742317027110708409785210101176070007280004102500630827000466254706260004911483062500044010017291863615101408559986911102500626291153003725111085604508601000170125022800042502260004201201200032700042502250004201201343258707280004327540207260004111633720825000430100189306978315112746069498911001262032134971130592348564111802250226000425022500042012012502280004200032700042012014073926108270004320338907260004527997659921110000439927848446119000340100113134336707612185455228876126486027117811799724227841166810905039111702250228000425022600042012011330327000417022200046666705100004333330590003401201276824470827000458631420726000417462138809100004450027319321190003401001893069783151190354706640112733320423311465558893011134174350998111402250226000425022500042012011330327000417022200046666705100004333330590003401201457451307260004263998829961110000459563748717119000320263544009300034010011352796545111171927263426121034586260021216203664216115575501209111100217022600046666705100004333330590003267033000340120120003270004250225000420120116417921082800044636813072700041382473208260004130359300825000440100110428743617912131343367077124636812573101105978577371283703941826119012502280004250225000420120113303270004170222000466667051000043333305900034012011339616108280004740678507270004444417007260004133003271731110000440100153201308692118056863714111191938690261189527067211016000124918113011202280004250222000450000051000044000330003401201200032700042502250004201201594836207280004230058640827000419982080726000462154994051010000440100124861997620113515589371711105748650071135546616231018026726198112013012200043333041000046667049000353023000340110125022800042000327000420120117174031082800043098382908270004524997007260004154919147071110000440100161967658826111064084196271200111015930185112342617742211101801101)

def t36 : Tr := (.lf 948205062929049626005282904112830528280411879052628041991710622260413152990409102604308140510100436122800732803949749545093150334177516571031203264640183093030335024683331030003120200116376090726260422718106212604781112332710102604869301631110102104285239848812691410100436029280372884979083220324464770472012314035588395399271231003191559399901123090310155829835012300031102001356549807282804689049062626043873489878101326041994394040311102804364674660871110220412203102104372170010703771410100467710151083280314886800909321031507075394211230003100200140870620726290433604690726260474437886941013260471309962970641313130487717345441010290421324358083210319114722309320031112939112231231703114095940753123130325941808842113000310020012814800626280461420306222604247479062128044652125149101328049406735608101322048075845071101026043721700119225014101004212702823093290367746541083280331903026308112314036380605261601231003505227421161130003120200111939660728280452403706212604238793266610132604605183275110102904235513157810102804137265887810102604555009300832103209129062511131703335383980021131203335383960021131103255386979341130003110200129439140728290456372930726290427199017931010290421759216083290312690732709322031855431610932003455609831291130003701001182556407262904249925865091328041094491930101326042459197699111102904813692950091022041611721156125131013042246439160932903431341910093200366039408478113000390100110473106282804328899107262904285239707262604688029902010132604456069768818413131304533928365910102904284390690410102804201326031526450880932103729711631091131303342033110311020011384820072626041455334524101326045986513467101321041925269333211102904255680510130423460025009329031689122008326038512971445103140316024717820112313031175085471011231103100200182063906282904954869062629042975966072628041384820072626044564619861101328044230310220457164161083260358303317032100834744511316031852396535811300031002001345839509610229402507280004543827062200044387411915101000041140177808300034010011754964766011271270276101111625268220111095013237611129128635811160153425876231029000414459557161028000417158801409260004151833140641130003401301170962803951111567645728113795828516101372704109102923307290950161662620730003101001001001154156551010001456303371094018247239072200046035385150913000484951553609100004217481146093000340100133980621421071512299109536551635381134687986902111337207663311301550137123092600045441246516103000320120100100113603116290114401096983311799947510410201107338707280004477538507220004152779152210100004894735600830003401001611116608810116426767161125423973050112215712278011160623332851110110265780722000439144529961013000460422449609100004409231420830003401001241689798410144493629931142185775351053147629521027462896001000170125022600045000005130004800033000330120160129000420022700042011011910345908280004744340020827000449136220722000474434002384111000044010012977360095381230169567448212744340023841116852249088412139137273691121802630229000425022600042012011302280004100032700042502220004500000510000440120141922990721000417007309138111300045490633249101000042281918800930003401001387317296041157047970055110011098126649811183268023021110021202280004120226000450000051000044000330003401201601290004200227000420110154398040729000415863416082200041159644774811130004185543164093000340100117407371479114638579099311001634536634981164237269761090160129000450000413000480023000330110113022800041000327000425022200045000005100004401201587030807260004854285407210004156470547001113000413405529083000340100134171415416116258821880311592368366071146962466023115084916212211301201220004250004130004500004100004800230003401101601290004200227000420110138505387082900044256486072700049228869072600042737518152011130004401001123217237327121095007260811211375721170112738309508411199950269762112013012800045012200048002300033011015000313000410100132825540729000414814535082600041825847931611130004292135669093000340100110504172927117303391726511001118516278271126603819388811101601101)

def t37 : Tr := (.lf 353030062929041002310628280423945306222804101222704111298062226043942598073290317101930732803836909807326035255043100353398396409303031002001704792850829290424634017082229044648473072228046866525072222047802102904142482521910322032746321960921231403472507859640123130394501571928712310037450745511821230003100200128191714082829041991910626260420030736082526041127668608252504108998910822280423673696082222043802132804331984119093220314696617609320033035431193561231303754052417368123100363076235317113000312020014648473072228049296945072222041011328041019220384401272083220315827763109320032802879223541231403678273630621131303284310733491130003901001286134555910290004351458230822290473632283082029044966526696611130004391345728111112290456383428023111029045602592080932203110392674272123130380100122629475609280004943759062626046170705252804174570207252604801943062525041075287072228044392472710932903390961900832803216440502093220319643981524512314036440058592211310031102001179096307252804505383062525048098244072228041011522044002142804459269308310132804439700607325032591437940932203146966176093200331103300031002001506538107252904273166907222504130222000418010941851119290312442327261032903605704934093280327023270316058252721032203134980531003901001956811707252904345420007252804800453907222504874232407222204186523251510132904933076131110132204306212092093280325451966381032703370878190093220312725983188771331003129896081946123000311020011407085208282904233339007262804372390507222904110222270418757990722220468637242471013220484021029041680392903180106910093280356143355083260310750430903727033000312020014049321072628041002222704378330807222504187579907222204195419067093260363203300036010013608542697108201025072900041873819072800043257500072200041644794008300034010012624327935611149905502221141119849961013030000114119953888185106011345448866102800041344204106102200045988613109611300033013010011076359092411149715327741153768164241076916197971050164203678109300031011010010011605091952811001475107216110401791678607250004219643307220004248454556961113000439752729109300034010016333428703911993818227831100187857314761038503700298113014665379924102800044371161783102600045440653518241230003301301001373230393881113601633795612349692942651137059723815112013292040408270004378330807250004187579907220004161972848091113000440100130266461161116478913923911977095436251175031944141045374524324111013098032291811270004125470613092600041774371286102500047345468661000131300044013011419497028511293818746451160362197563111003764901102661404602211001701250226000450000051300048000330003301201200032700042502250004201201112766856092900047003240108220004137990842251113000430100136085393935012551963369031155196336903112801296038281260321447697111802250226000425022500042012015000313000410100192294250729000471463700728000482119761082700041104381608220004401001295341594001157170963682118211976114311441752629841136213350620111702620229000425022800048000330003301201500031300041010012230268908290004323929740822000418370772331111300046616838840930003401001713686062361173483089327119193788156611129571896990124697960774311130225022600042502250004201201620229000425022800045002220004301201393859807280004801451340827000437750370726000412831088752119000340100125662177505115717096368211801451343651130200297103114058142401211100262022900042502280004800033000330120120003270004250225000420120150538340729000432169856557111300041469661790930003301001161722693341112867942623112919378815671100163517431260119012502250004500000513000480003300033012016202290004250228000450022200043012013827246808290004624361671092700046866525072600043010011224718967861200162436167134312549321996991119487822145412301601290004501220004800230003301101200032700042502250004201201225133638381128000421091479054112200042013010011801069107081200184365916216115306235228511201701101)

def t38 : Tr := (.lf 15859136082727041882300626270414812706252704100213220412938418418812131304809196691207121010049042924408926031729049100374569015445412909039010017003971364811270004172907062626049433467508242704141032326048420722608222704409556328031114270421750232611013260430110220441443426505712101004120292203106662558911513910034755141180001290903120200160665409952112700041060094072626041205785508252704197599907252604521176010822270442049865082027048621848789411112704611471446924121010044600282430992603185477433710813910031263662886519139090311020014636420854111270004428635250824270445407899082227046944805212604233883363241113270424077638921013260448914348872512131304190276559221110270487398706609102604381420591003100200110097866308112700047226160626260468401296082427041107693608222704126137771310142704138461721410132204252275538010102704177319593710102604601102504212488862382491410130485501620567511391303110200114090369821027000493797206262604650412080824270425055070722270428607456112111327045721491214111102704363889250110102604195657399689113101004787992311510926031396370691203222039090311020013082571603102700041475790370926000474681050725270433030606252604527900062226043590897408202704476088870091426042774901676411112704105579903510112604478985173910102504422319614110102004440515646370121000044223196243019139090313020014653303508272704750227000419880906262604634813020822270498671806212604231670067910132604322031000044402923031690392203562097718658313913031672804567850014910031102001826675346092700041988090626260468630861082427041144728108222704225475607212604799020326411113270446575456511013260449926080409132504619758604526813131304110223376965121027047902922031039812886900314910031202001939451346410270004316495807252704855218062227048456905212604891898671501114270411611356831013260412659833536111127041582479207101025042902102404901001137484386910270004193425062626046037155072127041724180621260444801328471111327041207431063911112704773698564091026048011025041710310200416324465842031310130416259638711092203306370591403132187441914851491303130200135147665711015822906260004381301471092300045824199974101000042286990377109000340100118722819140111622238070211402237052010103825653721185097618991060188197110727000450868704071090003201001101737408151110173740814118819710998100012628273859105011024435208260004201258720821000413580509170012130004301201805034880095432203669105432203669108195481670928486719321040116945398709270004376797907260004262918907250004204939192010130004401001210335098991181975676811016125641957412301438293031122911294703113011692185906102700041012010010011692185906011001504271398110201191471745092500044644541445000139000320130110820856849119289082890100010012607845360910153054052600047203370625000476037222082300041590772859101300044010015762698339106363091439107883835871104244320650948227375261000170120003270004250226000450000051300043012012502250004100000523000420120110078220726000463447356141023000420949583640111000046326229661109000340100171145875238115455162660211849955450011133836593910111457296560411180225022600042502250004201201500031300041010019116605072600041620849860102300041816507255211100004100608232531190003401001525386437001156451791610113913147910103660269096111685725493210170220003270004250226000450000051300043012016670323000420122000466670410000433330490003401101559706600827000490481880726000431723678070111000042787441852011900034010017114587523811119196193180121194180166301289381446511057536507295111402250226000425022500042012016670323000420122000466670410000433330490003401101213905707260004449195614010230004614767534410100004201216465061190003401001156525916371152538643700117754377210911481710535110307384913121110026702270004170226000466667051000043333305900034012012502250004100000523000420120144355366082700041460650072600048523904072500041802609581211130004401001681912353391172104383247112774901676511116852025631147892435590119012000327000425022500045000005130004301201667032300042012200046667041000043333049000340110179523506260004686308614110230004103981290821000417594236514111300044010014159251564211703769460551120763866886712636187654510836104037341130120022700042012200042500041300045000041000044011012502250004100000523000420120131649580725000489189867151023000419071930722000431649583841013000440100125319667073111265983353711191039567837127628772858107049841382211201130227000430122000433330410000466670490003401101500031300041010013099211072600042440099524102300049953851072100041485119086111130004401001398154032261159404763445111082067539191224793685491115787843238611101801101)

def t39 : Tr := (.lf 17021340729290464106052828046053940618280464214051826041385952285101029041667173488158131010043916391063921291003470717907329038942050431103120388232036931030903857667670830303646502464093000312020011156082108262904728188007182604688685686410101804194793972093280377198850308113170347909005743113100346863751309303037353535487711300038010012155017308182904120500080818260420480410000411829352509328031975841590932103130989628093120328384507473212310031038673388411300038010011430648408182804101182704572259370818180410110290420110260410110240440192603938097460832803210860150832603227732509971131303301310031217563035321230003120200199121220728290468508840728280445659820718290427601324081828047911510618180474553059090353326559083280332542125083260339026570559113130376454227800113000310020016372068071829043149530618260428903122904139615270551110290421120977868119290322988985909329031744633412321231203806279630830303663023217041130003901001208175560829290430118290441231520718260455173480351010280416492608946826141010041148186824311928031417180987111926031395292320932803228348490093210317560417553512313033512083470561231003979036943091130003120200114796466082829041012129045011829043820101214811102904160281984531110280426422115999111018045422004071511918036013290360132603529753780832403151050658368123000311020017631919072829046075262608181804954282108910102904160281985461110280438697846858111018044194430948411918031521923500932403927686300831803392350531103431848116391130903100200171645480728290450193290718290458069155081818042865819204111102904180210260444627780587119180335999424083290330922577881312312038010016766791308181804959875794410101804566031000043502902257011918031602284590931803639597050210300036010013318762974101619665072900041992670072700044433816597101000041727461611109000340100190974152561012322556416116874963350108867633194107509702131106014449184280929000453553769081800041745306729103000330120114237389691110014363266822101071075391101029374888105014562667072800044495221008270004332484107260004314949413810100004401001125979765521130202344159113865322170911328977138801120825783140113012423844656101800041012010010010014847689312511136220069881120165679420728000437543069082700046269175072600043957876649101000044010011583150659611446277805151129627315313115806915601211333258830410101287675807280004148448710827000410408840726000417335499721010000440100169341998901019546967865111137777148111117941679941148197222761000160125022800041000318000420120160129000420022700042011014033219208290004276770180828000419513285082700045801708808180004401001129063014825122214161452851219513285453111160341756931299503892090111802601290004100218000420110125022800042000327000420120164046640082900046831641508270004314953062600045722593731011100004401001239545028401111445187462012461354591541111697149846812311646704351117022502280004100031800042012016012900042002270004100000510000430110140332192082900042740353608280004148576300092700047911510618000440100112906301482512219228286417121485763002771215823010731012700434324212140270118000466670410000433330490003270230003401101250228000420003270004201201279207280828000429850007082700041856102072600046017865421111100004401001240714616844121030085123271290507301542111352061255601272913114289111302601290004100218000420110160129000420022700041000005100004301101214432750818000422703086432111000043452285087811900034607246440930003401001217666439721111445187462012160587333774122519623846105431653911711100270118000466670410000433330490003270230003401101601290004200227000420110128057469082800041767854640927000450348493081800045963168949411100004401001238526757974121051963711971257522084653111856639207011293353769821190162022900042502280004201201601290004200227000410000051000043011018370816072900043069554108270004360143758281110000428098418355119000340100161074054972111282255883661241333210222117202875165611586134556511130113022800041302260004500000510000440003300034012016012900042002270004201101573163836161129000490259063971018000430922577366412300033013011834124275731200177306443416111805181279511821149032610201801101)

def t40 : Tr := (.lf 217358707292904540064062629043286060618260423303102904230210280410192503193158508834713909031736357108329031275642073280326034258262113120314838877701031003310230003120200121729820729290444789114081818048148129850910290426021026044733105101004890216704231192903120292803134080991710926031404275340932603803786936221131403160757386866123100377528399677712309031796323261861230003130200111233100718180410021026041110310100483915273717119290374234188991092803332852819861192603120260591303175153709093280348711129083260356406703025113130327398431069812310031442349032761230003120200117332906262604394747318710102904101102804273777947910102604219850510100410444755757012929034019280369331492209926031502691380932603275453564093250347678407209324038802314038856860651711300031302001276239007282904444025807282804209788180825290486052773081829041362938008182604413165006410926034720164908325038776078584311309031013030310353305229212300031002001356567407182604842429540091028046680537564101018041091370181811925033944236951511918033369718160789139090357050776083260310752792409325032150558480932403857232220231130003100200116941227082629042286704071828043296111458101029044253003191611929032463673809211928031236419733511926038453705900035949035608328032053961570932603161170915901123100398266986851113000311020013422675072829049814960626290480982006252904280031025042090284448109280359319008083280317543718109326036066228708325031025625967651230003901001342267607282904981496062629041012627048098200625290497173343081818042760310260420902844491092803185904918036886145208318039010012989555072626044359541608182904455135707181804201929033642797561511918032504049110368861441083180370100129895550726260443595416081829044551357071818042019290336427975615119180325040491103688614410831803701001343976825410459180207290004326080607270004163040320310100004442013557410900034010011237510680211121010775541100132608064061037118790971060137074380728000412040784082600043791393072500043010013033114412111296595038091100196326270830113354130601103014858667227101800041012010010010019717334453311273057098341120145534970728000486076800727000465480290726000441655860725000440100133324689657113642797562311860768018510523842311161125654500061010119944320728000437701640727000418430420726000418245270725000440100114596214071111595545332311377016392110147443398581134345055481000150125022800041000318000420120120003270004250225000420120158453892082700046603471072600042922694616411100004373839833971190003401001421398178621113322185912212001111281663068121795132378111180225022500041000318000420120125022800042000327000420120114850533082700046810586072600047425266603101000045579173592411900034010018188240543711126434005054120016933521795411779314698210170225022800041000318000420120113303270004801260004666670510000433333059000340120197083966799112900041776103040611280004136293803921126000444512665227212300034013013106686937561214208824324912111281663068121090350431401282618795301111402125032900041000000690003800033000330120125022800042000327000420120164416875082900042463673808280004146509010826000416117090509300034010012061340006041219709390474112402927261621111720720724612275257010571113022502250004100031800042012011330327000480126000466667051000043333305900034012013886435072600045397492435101000045781951009211900035940213308300034010019404905044511126434005054122564551807611418864626301112905324309111002125032900041000000690003800033000330120120003270004250225000420120175341830727000415118436082600043767091469101000046503468296511900034010011150010000551213760354886812001128481673576122370309790111901250228000425022500042012011330327000480126000466667051000043333305900034012018464991072900044478911308180004836113779410900033010011036569691211167222755881100189578226835113187219130011301701101)

def t41 : Tr := (.lf 492601062929049370205282804274287061826043502122804892572598290121010043397755780103150347532696721031203522404899210309031793263460930303648399594310300031002001240022260818210410993313081818041912542341611131804146537275910102804640810660832803450557834671131503238484100657123090334961411970113000380100173268606282804145077062628043637570071826042930745529101028042741978408328031934672708711316031997906748451231203109679136272123110326388616191030003901001104569950818290452964927081818042802132104237492437921113180414653727775081313130436634318971010290486489672409102604484788080832103950560370831803218590855081131703468919288801131103283849355871130003120200148336670726290436635320718260453377094251013280471694756571013260426129551449111018046216059963444131013042053723090932903886577850832803189568525318123100393239044561030003100200160129000434154806282804951849062629045758605182604281557462210131804991799628951113130436634318971010290426619722083210338701677083180331737588131031103100200115602484081829041902182704154031026044992793208326033154751936511300035010012011827041230311380913280469282572481013180415001391384111029045541586320910260446091080809320037056038134811300037010011688348072828044100026072129044782070618290427696151081818042855835497511131804429454891944121313043902824048101028046702102604266092000832803274851010832703129406142093210311131314809318031202001144076407282904167028400818180459458801021013210486960093341013180410901365301111029043214705101304554786220832903490756790832003107500304856123170369748241195113130315110431103110200118074410718290492184310718280416702842081818048802172804536722669610132804119455563275013101304301321033473177100931803560104312035597043110333543349673113000311020013465452838102263881072800041561074072700045134760626000440234017281010000440100116093606912112615785267611648572962210121546118441111378377061116014648928072900041458553072800041876705180004324576307300034010011487657074911116684209041181144077009375340890823443215085018550070628000464709406260004186472827091000047781290508300034010017458913100972130023041019826171818115549699848103264771968103011273975832101800041772393193711300032012010010014430982984211254795166411159559654371020119932580728000419071110726000472297618909100004376203160830003401001289190475610173920191941110851031438111670284038011110198846211110139241406260004316664062100042917105226101300042208354008300034010011266654282101166842090511614753592910313930815610350816468210001601101180004500031300048013000330100160129000420022700042011011360616408280004257823190827000418255793081800042415510182411100004401001966204072941115715951892612225278847021111798617562113266870623311180210118000450003130004801300033010011302280004100032700041202260004500000510000440120177446730728000441571440726000424155101824111000044317249430930003401001966204072941111026759065012156241439490128156735549011975850472151114026012900041002180004201101130228000410003270004120226000450000051000044012015758605260004586149107210004293074551710130004437181700830003401001234459641381111722982071117934394670946068418209144095390241110021302280004500218000450000051000044000330003401201601290004200227000420110162409940726000410100100100100149927952808114198382550990160129000450000413000480023000330110113022800041000327000412022600045000005100004401201656004207210004109933110818000422171338215111300049592913508300034010012624016693211886853528591164703069047112198662157511511007628641130125022600045002210004800033000330120160129000420022700042011012180273108290004203340890818000425223298323111300042640762890930003401001697687379291110089319329512348741211051140668178477115989216395411201250228000425022600048000330003301201500031300041010012986389072900045665485608180004226634627681113000434350251409300034010019556445063109065385107311477822253110113309712791126918202238411101701101)

def t42 : Tr := (.lf 317827062929041046580628280410169206262804101262704686804252804323642061826042324950632503360707750831803896004312037957998653103090363383035909303031102001731821600829290410212782082629042911226072628041500965072626042720310290411225609351032903111862262410326036778162922011314039363178992791230003901001292728640828290420127280427507538082629045132775072628045633970072626041170914608252504343528160818250411483147001032903403554961093260319710199109320031059256210931003136995656110303031202001101272904291122607262804291122607262604584095680832603270494910832503919033140315345687320012313035985043110380100141413784311029000450687520726290476731927082029044011226045854572838511102904401102604468365827093290325222636209326032327833390932003206033130341203310031102001224151941092800048330600626280425954706252804554842062525045524891071825041322209408181804315311798093270332950934083260310534534857212314032307226556103130323739779105612310031102001493341107292904201272804472984607262804156994007252804384780525250447955274101013280417084721109329031513550710932603368346560093200319548053130339095053100311020014833492072529048925810625260499617510718290434703122904186356445541192903167266879910329037677765170932803190232703949742009093260395490431003100200125139600726260494924030725290437969610725280441368610725260411416884081828046459342910932903258373717093280310826149744961331403216522994899213310034670496549111300031002001141513140828290410181000726290410129950726260417420743081828043202122804820210290416403929031811368210932803745737540093180310510430903500230003110200110129950726260418408640725260417420744081828047502142604103349485710318033302300036010013620462171108249418072900041956575072800041320166072600047465720908300034010012639813868211156526014661118664302194111056132876611137468293911160114066406261028000434971577109260004121966333024123000330130100111253125006113049158325611279772616810117058318331150112419645231030003101101001001310491130661100191905374491040120772060726000481633550725000426630188047111300044260830090930003401001653068385771110652075218912001166176457521137628852588113015708442115102800042011167753211180004606519804864123000330130100145667536920111516299512161240223355065114135460092911201595038840827000420259900726000436817280725000417420743544111300044010012945382786511696829741771112918685769712162079178061153208428364111015711181404811270004288813476092600041669663867102500047630285672500131300044013011335731093711305211426911187632956739112310507806103392262788011001701101180004500031300048013000330100120003270004250225000420120111709145709290004315282950826000414548958622111300042327833380930003401001374692661666125819583448911001252226362046127039284906911180225022500041000318000420120150003130004101001126377810829000483126660728000433890815082700048339382072600044010014044089858611665013264421133890814613116671505870411141036945321117026302290004250228000480003300033012015000313000410100126464432082900041891938508260004191821096391113000447826425009300034010018468618116211767284385571142837623944111513550807501240678194695111302250225000410003180004201201620229000425022800042502260004301201609329907280004255853230827000413222094081800048877467951109000340100117754935903116650132644211255853226571126444187559112053817137011100263022900042502280004800033000330120120003270004250225000420120182782330729000433731068261111300043683465960930003301001264903466741113492427304512428376239451100149683783354119012502250004500000513000480003300033012016202290004250228000425022600043012013796961208290004799681203092700042401543708180004301001121502757706120017996812026411248030874515112451690687061230162022900042502260004800033000330120120003270004250225000420120122642102629112800048992416297102600042013010011811368210301200171939330380115049596578711201701101)

def t43 : Tr := (.lf 12789989082727041587030301102700044294305182604841247166091527048011326043953358690011131304720210270478092441220112101004104626446010927033185660708918032145049100376126396388512909031202001110405603351127000429519960725270416018504082427041159676108181804109380450591115270411807985229111027042256028917101018048441750429101210100411103912031688350085821139100322403900031102001509222207252704292538907182504132052910818180414284736517111727042420859663611122704140695840311113101004148359161841191803393948360939813910032251133606351139090390100187836404991027000449833990725270439061781082027043034591071826046331312824161213130412169801951111227043037101877411112704531726847210101804335800591003901001396389417510270004548544407252704129941320824270466427400718210424547717057111527043032046815101326046064093629101324046420763938411130004459963727821110270414940410250417935444541010180417017321115651141013041202001459951195510270004126128400824270495126840721270410287724081818041902536848611122704190253685661111270420088842797111018044174951539724131010043399912561109210327751692059119180388764059170382121311809812913031202001112844107262704269366607252704481004490820270421219580718260446021127042121957577101026042513263808101025044665722978101020045371517388489131014041751138350991210000438221073291091803466572310090413909031202001246886185851127000439038140721270477757815082027043724453071821041370647801811131804288420592303655430081010921038970464791000139100380100127223320721250422597143081827041047612708182104206994430818180422539384989111727042863672187111132704809712627091325042322192044911131804715918069141613131304190181066238129100329099059090311020019362494950927000417096090726270422226270725270488905090720270410514536081818043811105948101318049602102604111131367110102504111039090390100159419013309270004144467720818180439322363911010180434620410000432596166609926039928219535000139130370580490003701001347684606710972121150823000418224310718000455040956301010000419786926181090003401001180589972821114965576496119063948958107363329952108818052569106012149103708270004515476780401190003201101103095356091110309535608112149103678100016404328770950119482941009270004147515902092100045863268960918000411764665665001313000440130159006361009470586626710451103685710117265379310255741748410401118942690827000427900120725000485033006180004297356729910130004401001223200995151111894269199110011700659777101780561777611301220352677110270004103497215410180004201201001001220352677061120699443083117499662510920163183647461027000413143170481026000419326350409250004381110570400013900034013019168319445107622211408106318364746101051453638611449274484910101532287062600045782500625000495966880723000418133201711013000440100146259971511072532806851074452144371042582958121033838164501000170120127000410118000450003130004301001250225000410000052300042012016242305260004736790340092300042087916461711100004555044546510900034010017241576754011528592201641127022522434114225771707811209860693511118022502250004100031800042012015000313000410100196061820309230004358611980818000413781133531111000045357909390990003401001540529522441128633848940118349903000104416012898911115755201921117022012700041011800045000313000430100110126000466703230004666704100004333304900034011015343120008270004297060890818000431499633506111000042679138324311900034010017241576754011116582033498121164304667021235870889081059908650991111402250225000410003180004201201101260004667032300046667041000043333049000340110116112208082700041249507072600046281395160910000411156259828119000340100119799961593112356879868811173684875001111252336232113611676648101002701270004701180004666704100004333304900034011012502250004100000523000420120157431894082700044190326000492316140725000419729491022111300044010017385291383711789179640891121486069601113355868074406595131211901200032700042502250004500000513000430120110126000466703230004666704100004333304900034011014507876808270004110795110821000410184907081800041441345193011130004401001443180436681157653807723111257503947711203698133911126723124300113012000327000425022600045002210004301201250225000410000052300042012018890509072700041180766072600042222627072500042222627342101300044010011778101873911889050937110001944612952010114438035641120113022700042012600043333041000046667049000340110150003130004101001397128780827000499282200721000410250601081800049928219535101300044010013971287814011397128781411100120501202275112107872303011101801101)

def t44 : Tr := (.lf 89623051822042202132204400200592303560210796099180334366895784119090332609306325031112745408322036013200341303252011031303645588837093030310020013571109608242504650587907181804898952743461114180410047005480012131804506648972601112250422404242685119250351696403849512923031500186345411292003449533936680129130356407860782503925375610391132303185420579110322034854966606611310031274336014189133000314020012883783608181804802326304621192503416711390811192203399304910032087504071840071590903231098144093250310132403115351346093220318218334957451330903901001328907030825250477829588082225043772942608222204390210250430110220439094074521092503102039200328930491703754588511532141491303165740938093250337957569131113230340712388109322032313308217771231303130200160937078481025000429006595082425046451419259102200041441891808202204720945915110152204200720289536213130004280450290882503479490594093240389744091813612309036453971535911300031002001550464210818250433835896871018230446669561081822044859393814101425041195451728411132504232052763340001492303629462908941192003439857057600001491703519688888727513900035016684308325038768259682711323031102001925070907252504887741608891114180417107900835891141414045825589038000131314041212019090932503699283066441132303601001128087107182504421117539091425042459008625511925032826414316811922035002240732429114909032109316991103250316358155811032203214304310034468348254227133090318530442069113030310020017967772072224043614300072222046164299748101522044211175500914250424590086256119250350022407324956149090349321741088220319611262241032403695796786851132303475197724093220381335179573212313032322500378315133100312020017196321071825047951322071818041011225041147895817103180313023160350100171963210718250479513220718180410112250411478958171031803130231603501001370531972610452139607250004972451407220004381737497210900038095794108300034010012853641777011763474994410202394851601138898054854112054689603711601140190632510300031011010010013504765812611001103741067871150114019063251030003101101001001350476581261100110374106787114011240764108180004211275325321114000446781556031013000415710436411030003401001845101301291118712622413112895381575921224815281747114836475099711301154181433510250004722860098810180004201301123345146781100100114457201977111962522652102015735084615102300041987831072200047196321208101400043010012878528483311001143486977125127951322964104687985796811101426434996810230004315198868910140004201001126079547571100197894954107110013189007720411001701101180004500031300048013000330100150003140004101001299681620825000414418918082200042320527633401290003301001224360229535124641055266801200157675673206118189945616101802101180004500031400048013000330100150003130004101001105254310092500041096032430411230004122128412092200048797141152011900034010016660916571661217594282304012219206486083124885136468461212852488082912170210118000450003140004801300033010015012500045012200041000005900033011016944106596911250004466695605051122000423888911393400015900031683367454552133000340130177750299886114777782278681242084186363812186678242018122687109967251210025012500041000005900038002300033011015000314000410100159936324082500048877416108220004233023561521190003345886090830003401001432885881986124660471230411864715236610355096643556121675683098371290150003140004500031300041602300033010015012500045012200041000005900033011011292671908250004527233747131123000465058790718000425011203593111300044010011034137539041210004481437112115451230863913130117580251136285620344412301501101)

def t45 : Tr := (.lf 34519875176112323043011922041575292390918230493640051822044203633399311172304420363025961114230421231949299111323048136573106151210100466029190311628007551091803641819719188129090311020011639998185102323042643528184113132300044585122947102223046040972071821041961257768511131804164003914712121016041061519504189131015041387933664096131012041651171440706139230310919036951844149100318248011545778149090372576938253241352303120200123741443132112323043724519025903132300042975661489102223041503701308182204159959061091022041300828211007131010042206997672417139230385454547409921031747110942348139100390100131512294898971323000425128973841022230424506204903111923045956177908181804158168598110141804108962835083313132304258265143731113180429502418769761313130484103111804158948371819721491003359428282618213909031263688884108230312020015703318710922230484097879609192304216391907182204251592167910142204852343622510132204598498463114413102304121843286311110180427561825162667141013045783207380928139230314882953501032149130344507033620012523031102001375212490010202304687122398821119230458647560718180436970417230412092262607111418044238494992987131414045298917551441213230417894527295111318041954209142254614131304136578929376313101004241220337389731491303249100262810823031202001620963607182104601172304183303873445121623048823858970913180423448081218341311230443765975101010200485881372143301310140435252624873112100004130591316810922034376597509889139090322756137109823031031828868911810031202001253029163329122323043999042300043420954747102223041602220004280210230423067049831092203367124083931191303143669349689521491003801001400674545810222304480574624310212304353976041031119230461728740718180498909578701013180472934370669071313130415073256881371310230418581364362119220310996960821012913031436693490719314910032454669379240135230311020017917500473111192304624329307181804123012148781121623044423041423044089213667101418041403062760111131804878031118048227584760910220496508512941082303901001227235424481123000448038470722220446765835441020230460136215792111923041420221738233131723041132657805811101804112704061017044862291234796131013041573299948109180323261806917039651325312882139130311020013553038407109346820622000451011172081900044840309561101000049337933270990003401001174936515921111548205776113072173983101341934697411623326805910601667060110823000437417926711090003201001748358534310748358534210133412021610001400236045095011777777660918000432668407075012130004201201001130673628311113067362831113555555317107532792480104011101790269811230004133945350818000427978823551014000480505766441090003401001272926827111116101153288112091665245441226789070919114127944980311301308643677091800041012010010010016172873535101734577484102011253293010922000414378194393312100004134155669556713900033012012107985615511297067727901128756388781078888109321042066360391010110707485309230004726399062200049134962100914000427894960791090003401001923297699710557899215810151248778510290559766810640069628090017011000323000410118000450003130004301001500031400041010011878400140919000465467720718000427154974265111000041578156871011900034010017705675963811858730859501173499449821041216405260111862212138311180210003230004101180004500031300043010012012200045302190004666704100004333304900034011011967781485001223000424627147831018000441139312295001310000443750244771001390003401201770567596381116977911413212121634254290123302432892811802448564011114021000323000410118000450003140004301001201220004530219000466670410000433330490003401101719834690819000472305450718000411208568574111400041564504375311130004401001448342742951162580175013111254103166371214461090915117756756673811100233303230004701180004666704100004333304900034011015000314000410100154989126231023000442525661081800042530626436311140004225004765781113000440100110122505745112900019063151181248711295118505132264711961991443821190120003230004500031400045000313000430100120122000453021900046667041000043333049000340110112650998082100045503495910919000422518340668111300041715937398101000044010015746773979211866414878771122422888571912343187479610855839242601130110000423000420122000425000413000450000410000440110150003140004101001162746590822000479175004809190004201001001001197937512005126509863702611486741439981120166703230004301220004333304100004666704900034011015000313000410100144576883309190004523312340818000473257150081400041451361689311130004401001293028599095805446757311169789704419121046624687931210899620252812101701101)

def t46 : Tr := (.lf 870220000443478051300046960330003301301001)

def t47 : Tr := (.lf 22395152909191904143839170818190426700417190472510919309131904335332819171113130420978141091010190416270410100418930491003109407577987129090322703113037120310403110200159821082706012190004261075360818180410174216779111518046462956134921213190437277778692111019041056081639101018041886105101504208818577769631410100446592457209918032449541971509014910031051524854711419037738189360821211903120200117803245391019190426020069081818042002885781051213190431626889993611313140440008870225321313130482932840142912111904190210180411017270409603141010043227109430311918034766244966267139100310161903648395985291111903107220510103130200112480741445012190004373734780721114190496562670524111319041013492619666914131404627723435236813131304163699116436813111904202683400519841410100460029180359545059100339954889209619036277234359101180382440411203161541352512581411003130200125029179791401313000446381517858001310000416132426396119180380990464422501391303172682958855001471003161980928845001451003973514395510419036375394340941803433807992607124130334071538511612410034545771110911803235496866359121130345457711057312110031302001144790307181804470553417321110180422659806101604169492442107781410140444980961001091803683894707176713900031010666045733314709034537727752100014509031153187482011419031288524410941803980953054476124090314218082270912119031202001155243235310191904304447885361114180444190677264612141404223642073412121019047913440861713131010042958803560711919031582688190411918032745846708058139140339567205211321391303201418037397007931101190319783602151011803120200169420477909191904358031519041214581794511131804132827471369113101904512908271177013101304824574268448129190325645413798891391303119490470918121190366021180366337051100313267406109031102001237013289061113180417638891373471313000415194395563801310190438468120223761310130475971977902812919033846812012500135130312155516435114190330774495183114130337985777611011903283800511003567610510903392106305415513101031202001278005786091819043357952908181804677857695010131804167758319451110180430954121571991310903501001278005786091819043357952908181804677857695010131804167758319451110180430954121571991310903501001378629074410567685088010100004397689495099000318811008609400031324495457101000340100121912024528111214908075011356738197611121949665414111777412036106013459714708190004301130004347529071510100004476182551110100034011011390116286106950581420915599868221045045185521019103615451050134597147081900043011300043475290715101000044761825511101000340110113901162861069505814209155998682210450451855210191036154510401994272419091900041397450543911140004651173983010130004424379261310100034010015589802175911260469593211116662312355012339503409021134140527987113013136850449101800046418890702001213000420120100125675562809112567556280911627370089811130466880948112019192585714101400044581484830109000347962340740003210046205810100034010014593331251911916296966010379694013191116803696462111456516252211101201178468091800044547646150001214000420429923920012900033012012227656938511408598478410181905846011140235693671010225915312110017018011900041011800045000313000430100150003140004101001334663887701110000432396185769119000395772350409400038927375990910003401001690731835421113172514907812172498098561127407467833211435958108301118028011900041011800045000314000430100150003130004101001922568576941110000464449801700119000324507271211040003328163132110100034010012401278273761231341331878812428168064965122107667659581244612206124111702801190004101180004500031400043010016670310000433303900035014000383021000340100128850059309190004174702340818000463077673058111000044825170881511900034010011558072746001222265876374612198280494286129121487878211136898700845121002270219000470118000466670410000433330490003401101500031400041010013005084030919000424329531615111000049745979458109000321010172657111000340100177826167546116815102214611123786164070122167404444841296698048985119011602190004500031400045000313000430100166703100004333039000350140003830210003401001510623950818000451290826831010000410258165367119000321970940101040003401001001307744961001153901533725512918666250371120339762897212301501101)

def t48 : Tr := (.lf 23478830721210438335267238111317041138612983101221041841902001101218043031824829251212130432583133671010210494789648838612101004688033340831803275322505951131303618034015771131003242215733710303031102001350912879260221413130428139410598111221042400390982350614121204392316918891110210413292251480482615101204639920917659131410100422500138871032103354652779561131903264789260690123170332645031517012313034369022780511300034787042120312020012476040008212104502699807182104138396167414121321044087035268691214121304418031020041090955949371210180413810364149064115101304148461487210321031774612086811319032057368771041231003137966232181130903133957024041120303120200174815199211017210452955825569111321042085810613170416260324555726141313046504129822311121804704718246631110210437486606101204139315944412771151010042230151050932103265493065301131903112829646910318038077462220841230903120200124760400082121045915451463984131317045454779735811122104242004121904118309029279671410130426220410000476052294083210314537617074113190387276475709318037340331403946472225401131303110200174811891082021044951761082101721044885295872101521043038014552440814131704107025194467113131304316204121904428100777910121804174632089991110210478555653593685141010045060716880932103151547824151131903342480600831803123165451400613310031423043090314020012267660794011172104502085195241113210495350412190428384093832500141213042357345224011102104801758134690001410130496050410000411303803721032103178564937561131903348476209093180314070431403197553115788123130312020012158641879101321041000041112043528920501611102104396064885440001410130479472360309321033769388901311319033815023602771231303261033000380100183826050718210421586417781013210413085876886509915121204352892050161110210439606488544000141017043416032315917914101204406773398093210310561221851113190320105556919712317031670305212031438421018511203031102001101210004101181804222167177410131804126415426210245151212044890310190464003442870207141012045120275430932103249454320321131903256013771236123170315948280518361331203100200110121000410118180422216717741013180412641542621024515121204489031019046400344287020714101204512027543093210324945432032113190325601377123612317031594828051836133120310020013626002521101145847072100043271772087101200049202786210101000043865386040930003401001322277582421118405572420111215837676321211862028246114646595180511601390361369093000310100100100197590342242110012888674128511501390361369093000310100100100197590342242110012888674128511401809335370821000424628544561019000426607574171017000436960491618111300044010013237341481291215848499614312763555580421121064302967111312117103944123012095651307511170004654293851790121200046087795213301210000411790522804113000340110124351180853212113373299036125473777447241217485471323112048144703811220132001721082100041808737436101900043120599208180004171116966041113000440100112800688588312684467864191152063114531912624119839401117144262608212101130567020821000410916041771019000439421370718000470148972911013000440100152226809441112805958916511300960633461127884274438101013889544641200170150003170004101001501210004800219000420110118172021381019000459574796081800044842220545911130004495207994281110000440100119808319771212946472229831154894775752512218191189874121326551151841218025012100048002190004100000512000410000051000044011015000313000410100172420847082100042226175607101900045179171963711170004283840938321113000440100128968338613512320703253877126700802770411220716687854712391055400654121302501210004800219000410000051200043011015012100048002190004100000510000430110111241429709210004248854497310190004371373229071117000465041298828111300044010014496571897831240871448694112882301438543121485492916311246905361990012100250121000480021900041000005120004100000510000440110150121000480021900042011011156789490921000424318418731019000424972517689111200046853204497011100004401001188587617919121370640899401242095134303512871190545621112524885010612901501210004500004130004800230003301101501210004800219000410000051000043011018634567055102100041454631578881219000434286464471000141200047921297708800014100004401301282313640132121584259541761219063309364612898530252341114345066071512301501101)

def t49 : Tr := (.lf 47603240004317460523000415903220004317460061000046349210690003501401001)

def t50 : Tr := (.lf 389453063031041673530618300439379992291010320414035967171010300443269114391010290440110110437975049241093203184085471410930037996067408332032540281073290323023180321837758409303031019997169103000313020012626689060932320474554337083132043264532108303204108926220830310428844606303004124104051092929048393890621300423075668991010300440886272151093203351042687093310386353812109324031147355161297133140326457530126601331003130200147413752961032000480130000446172763082432041420215808243004629391107183004301153004980210320416709692611212932033341938502111930031985664814891292903301331038330330903120200162492648509323204761794810830320412869929083031045760559073030045681909408293004983219410829290417965727201013300430723822770852141010046029031435231293203147626088410324031252607262909133140322594239436521331003139226997701123000313020014135066352103200042911280621300460027833081832046293911071830041573477857811143204314695559251110320419856648089012932033400164099111930031985664816291292903156089023710300031002001347830973093232043769990618300411344577590612121804997903520801110180416671418581034141010041716068436141293203232923541322129180333342837162068149100321414643576887149000313559361691033103178553727610324031424616760932103122256482062713310038205240889711300031402001110136821651115180454808387621012180478417106041010240454808387621010180419844523334951141000049802138254109320353989530371093003151407186990181490003125467370093240334553299409318031717237690411300031102001244982300830320428238330730300470630206293004188827990817300429021018043019240370398838083240315460420237312312033316494892751231003663298978568123090324355969493113000311020013013232042452183308303204282855407303004706301062930043193041018044710392403392604317035052043160315608897121030003901001301323204245218330830320428285540730300470630106293004319304101804466039240310133003301329038010013013232042452183308303204282855407303004706301062930043193041018044660392403101330033013290380100133512750331018100954171032000456156552083000041560890000930003301201001579230533431139022250009898504832310106619429941160118100954171032000456156552083000042012010015792305334311001898504832310107774488541150118100954171032000456156552083000042012010015792305334311001898504832310107774488541140115745060730000423661377999111000044732275599811900035383582208300034010010011419682679941260781711456112213066089211280097878751130153820022083100043669369908180004538200215661110000410311971099412900034010019040664274103138794651201200118102744015812898090278351110132809907083100043050688071800043280990650211100004636749401031190003401001388974580410192969693210120017172118941411451007315391100160112023000046302290004201201601320004100231000420110134683001909310004525695490818000434683001903312100004319060576797129000340100174919892253812133178119166013001798799135452124709089038151217026202320004120230000420120167023100043302180004666670510000433333059000340120116783763083100043356752708180004167837634231110000435127389587412900034010016354127380591273611531859412001100702580536124520118730101402801300004666670510000433333059000326703300034012011002310004601290004201101156834210831000460497245081800041568342120711100004313668424141190003401001001941005272421100115236133230612951180332510901301101)

def t51 : Tr := (.lf 4726540632320439091406292904298920528300466540052828041024498677424131010045202929036987483073290373103312035264037400930903182949935093030316285597421030003110200118015730718300419109708081829044011432041404571673101030046059317108329031735319408328034761235610011317031352685020321230003801001364032207293004110276307183004519031032041039049320331369330733203584443207321031186785884021231203286666155918123100310425827428012300039010012013031045119805303004163088407283004601102804545216080831803201310032639065155161230903128579505880123000380100114226206303004195852407283004472746807282904334800007282804340210300411491706101004284148720832803364190780832103101318037218375644711300031002001274808807303204226922430829320422674306183004201182104110071037210930036637268828109290373898032083290379130857854113160317907632397612309037597063399211300031002001124440530300429151030728320419613930718320410118180424021432042431637612101030041865666000400014101004161057720832803547778670831803256091464288123100313364549432612300031102001263706407303204393083063030048780225072832044011818046011432041253333131101030043113899937611102904180785668110102804457245810832903129751447093280386600404531113000311020011535786073032045672560630300467695606283204201181804264671767310103004104364558541110290452577115691010280450003101204535361760833203254988690832103201313033402300031202001637184063030048940640629300414615350728290430118180420702543516111029041356266174109300320192803928004910031656203530932903418039307328038672018538811317038675208829103000312020016371840630300430963270728320430118180442603103204456125310810928035787799208328033649002634711317037298005518211310039953126020103000390100133617386021021771360732000429127950731000424128960718000424441829471010000440100197767317881011855200116119372250850997141576341053557498471060120293980730000437432666509290004201201119784532811100100132470368709179194304210501303171606092800041184521036101800042013010012425372845100012369042072102527810770940145612530731000413906960730000420018006290004113428807280004401001640576479099074300021109122506279102225113713511257464774861130113351200421030003101101001001333780010441100198798882911020154250650731000413562660728000420389888081800043010010011085012938711108501293871140779775808111221428689101016873150631000410296860728000423096980718000430788458709100004401001123153834810762172082910758861593095235166006102165235972100017011202300004250228000420120110023100046012900042011013594599073000041228251308290004107410570828000430100139304040665118592845272511001575135802951151269665198111802120230000462022900042012011000331000425022800042012013631749908320004132646280829000415940740081800043010014244680813711116215995690120013188147948211894171738810170212023000042502280004201201301320004501310004501180004500004100004401101287567900831000411380960730000412282513082900041339200008280004401001393040406651110713600061112575135802951118209539629116599160373411140231023200046013000045000005100004400033000340120110003310004250228000420120113766240730000480028580728000432011433037111000041492532800930003401001128045732146120011013361860801241996889158114719309067111130212023000046202290004201201301320004501310004501180004500004100004401101363174990832000466372690729000418139500718000428578765909300034010012123926024911116215995690127144691469611362789918410205537865271110023102320004601300004500000510000440003300034012011002310004601290004201101373133200831000419911006300004667738707280004373133200081110000440100114925328003212212075478861100171440881860111559158877711901620229000425022800042012013013200045013100045011800045000041000044011015415646073200046374717073100048950824071800041669832936611100004401001667933174641150726727062112064722400211512983068181133143683823113011012800045011800045000041000044002300034011011002310004601290004201101135374007300004414050870829000459425610728000430100113249627854112475404854791100121659833923113326720215011201601320004100218000480023000330110110003310004250228000420120111796002047112800041727623109101800049122506278000131000043013013649002511211761230038211118245012556112170025877411314978193510101901101)

def t52 : Tr := (.lf 38200406310004374583062930043090861072929045085042831042625042830044959310628290428741606183004182265980091731041607810836101231042624526306101031041128305101004230292803788460591003130200162859824051031000416444890729300427639504082831044518167072730043314880108183104331488003681111310454948942744111029046430310140480100164657291711031000414731057082831047553105283004573013507282904536725107273004654674207272904622985062130048056483071830048749089408182904907036732701110310430212239609103004549489427361110290430192803139550591003140200115004920099113100043791590630300413968980082931041532521608283104758319062830042865068072829047381296009101631048240595360811113104303327568210103004664092135731110290410020018962995810930000416835087082931049434459110929000420248259082831042221810610102800043367017071830046734035071828041120317310433985428421017280416792846878111229043219965005101030045494894274511102904116444409971110280413020011213556405611310004586864107292904277227520818310413358270718300427130243801014310427722751570111131042694879725101030044708963144109300373597273881092903180292803100200114215708935113100041822799108183104113924907183004414465200321110310468643495409102904212724079791110240491139953481010180476574351716211310000457888486761092803179764615286129270386593184371092103838566077081191803120200115855666054113100041513962073030043116072072930043011818042802101804301930036010011123913241103100041513962073030043116072072930043011818042802101804301930036010011513962073030043116072072930043011818042802101804301930035010011513962073030043116072072930043011818042802101804301930035010013218700215101123913240931000410120100100122478264821000166760444509601001001001001001001158556660541130124928580728000419942863082700043847535908180004997143147910100004401001398857259161100100196893581712112555481138711101107255207280004858041707270004884748807180004429020839410100004401001171608335761100100126275393434116603881241100014011202300004250228000420120160129000420022700042011011771623227103000048133516740211290004289960165441128000430130126027253568912231968132353120012834597164111844937992241118021202300004620229000420120125022800042000327000420120111955535809270004561677707180004266288787491110000432601863975119000340100141311787044111184614854481266297600741116449131223411123348220981117021202300004250228000420120113022700043011800046667041000043333049000340110186518806280004225268800827000429845684081800042285017447011100004401001914006978781138778842508112317346888011105391717404122229270505511140233023100048013000046666705100004333330590003401201250228000420003270004201201252088240828000459042087082700041529070208180004120224716872121000044010014808988674901238778842508111814073465401227103083802812195061213385121302120230000462022900042012011302270004301180004666704100004333304900034011014299420808310004214351700818000410810485736111000044842025698811900034010015359857103511118461485448121076093877841264491312234114122052417911100233023100048013000046666705100004333330590003401201601290004200227000420110183408640730000412197018082900042899601708280004985143060827000440100139030457453112319681323531298514306477111334538258791214802952075612901601101)

def t53 : Tr := (.lf 117245062630044802153204125263655510123204138202080910103204600210300433987042021010290462956827381093203311201042110926035985043170311008194380113120355796205961031003854041720830303128122279610300031302001263486426093232049173640073032041443142208263004197676062426042752494330914320462027179009111026046986800610120460790302837000141010047587095083011932031150408227911926038968423270932403692143850832103347893647587123100334206545830113000314020011470098210932320417943604609263204697171360826260441728576082132045127582170917320413176158827111030046079030283700014101004415249911957121000048758894208330034028980050932403221809174383213309032148916392641230003120200118544905809323204169531753092632043236540408260004953050940821260445095933471017320413004473528111632041827367034161212320495305119443111226043443469305811102604124741743773500151010041415995334711316034989670146171231403148037509701913309031302001474924207303204949848507263004291467807213204202141690821260442422935998111432043799393942411103204576031026046079030307893314101004457512290833003319065140832403692143830832103347893651241123100314084279937212300031302001549573630826320446541726509260004990982844061110310446607651401010300439555564066111024041361519637588951510100493300515681093103143404795081193003925346304451192403213589678702290159100323094810701116149000310451547741033203273360420577123170314821471741312313031402001145288876093232041344437990926320471858150726000459993460721320453534306141012320411323142772012103204516732699091031045238284168995131000041718798957921231403270028030493613309039828151987611300031102001479634207303204259031230041011857310431210320418030484958111029041079044502191210260491720410170441577623048119320345973731709329031656005316038013090371808516327113000311020014157762608320004479634207303204592031390826260446176333922111226041011857310491210320418030484958111029041079044512491210260441577623037119320390132603340231603532193574947123090311020014000106549103200046532563008262604514982543092600043912862808212604348645702801112260420193003301300037010016532563108262604391286270821260434864569975111226043050310260431029300330130003601001333612060510221751063000046230253060101000047274158906109000354743000730003401001103726944281127008823932111382908105811160085294761113830499569116015484239026103200045149825670926000420130100117549564883110018239721090927277664841050114841324809320004101201001474922392510001001673796164094012078881208320004230881707300004794477207290004301001254232706571166524196877110013694106677011182689192921130146769423351026000410120100100100174831077363112160747360811201139458280831000443562540730000419564314082900043010016260580406711001278916562251169700059628114144783610101015892112073100047016170630000467817900729000423746119621090003401001264509522191147492239241011784224755111122587257011633932305210001701601320004120226000420110110023100046012900042011015944573908310004588697407300004163722748193121000048428428503911900034010014863224226961249601406646412208554018968124216370824501227151205311712180280126000466670410000433330490003270230003401101601320004100231000420110143486707083100041192307740929000464591606260004190769238731129000340100176307695492712381538477462128697341329511103346539910126930595244121302601290004120226000420110167023100044013000046666705100004333330590003401201383701270093200041421516590931000473392811082900042167976060926000440100123485699526312122784406296713284303318181123468761697631243356186677612100263023200046202290004201201670231000440130000466667051000043333305900034012011772553508260004953729728101110000413304839375412900033010011153951037321245684273312812190745945620121623850890581218193057594712301401101)

def t54 : Tr := (.lf 652720533330446273052828049418120626330414511052630049776650626280460864043509103304201103004602379451720121010043059305073300385125720732803290893722561131003324465751093030315908366109300031302001373910533330411493267082828041451637072626049416000138101033041920310320424954176275912102604118346404186982151010045913417073300311943073522771331403594374036419123100377627421376712309033187047076321230003120200170955306333304142875870828330423901277082633041010586670926280419420414309262604943818645581110280424693706101004513089748093310313379887109321033644206965811314033275478284131231303466762462375123110312020019607700072833041216833408282804202599600826330472787025082628045972676208262604266114549810103304301103004107545320681736151010041263630567103310392738725083300317587499249112314031615380556573133100316943037364391330903130200110219380733330412834057082633042499080119101033042011028043346780808330032637935919671231403523232502852123130372658275499812310035824135573103000390100139269406333304220676207282804119026807263304601263104551690607263004251730205891110330410731478498112102604266930474643072151010049375040708333031213080021103310311777457601212314033434073334461231303120200170043500728330498005480726330425014950082628043981512025101033043918752988111102804521160510140451920230083320311945172609326031205716800211316035029015558751230903100200197119053033041296420628330420128310468237706262804113147956092626046275870571101033042717776217411102804177596813287121026042749797130933203294759720832103286704300031102001131238063033041296420628330420128310416402030909262604627587057110103304271777621741110280417486730320912102604508449782093320344772257209326033735713860932103217804300031102001254491062633041640203150926260474419856671111026041181091346103260386276057951113000350100125449106263304164020315092626047441985667311102604118109134610326034010013365901158109495105330004270461907260004952557900010100004301001350638868621119051158000111905115800011147237676061117398134153116011239278588103000310110100100130981964694110019170661531105013765180080930003101101001001941295020610001278623324110401268824507330004583675207280004201001860238548711146694014705110010013491085175011301217136948810260004170354591571130003201201001001425886478921134741911809112574512723102013619196073300048882250908310004283982007300004744198607280004401001115814281391125953588536311177645017183124543711356411712448379381110115291100733000442233985083100042653810630000431442390728000440100148931533889112515391156711844679699671142460931881037206842390110017012502280004125032600042012016013300041000331000420120119675652309310004418347607300004327020310828000490822844094111000044010013632913763741279970562695112118673586611224858130443412107626719710180260133000412503260004100000061000043012011000331000425022800042012016857382073300041075453210931000439187530082800049587785008260004401001219436230599123135002390511221509064243912153404560381122282691775541213026013300041250326000420120160133000410003310004100000061000043012012266968108330004448009121093100047555966808280004182213061092600044010017254297930071260447734529112896018242603122915408973131258016468025612100260133000412503260004100000061000043012016013300041000331000420120130562031083300047324673508310004148811552092600041807920566891210000440100125481677003712361584113378122150906424381212348562949612107588090291129016013300042502280004201201601330004100033100041000000610000430120110371399441033000410168996608012310004354413627601126000410871104869400015100004401301401655716560122174220973881214042165228111607159169721213640659411112301501101)

def t55 : Tr := (.lf 4795370632320426551053032045570540629290410749052834045882405282804964161090870121010042026499308930031252097073280335545828209317036394564850931003189827934093030327083142091030003120200121545306303404390053107293004310804101004960998350832803297304185841131703290231603113383024505123000370100121338206303404142866307293404108344687010103004108050510100437600410000433883726851212315031178754529571231003186073678627123090379226326109303032609097669511300031002001723567063434049408590072834042538505103104329755285010329035802756086231231603251836385028013314033047836538821231103639294229977123000380110112254706343404840233000410510430000422146110729340413305120728340410128320433612980728280440803280004295046061010041432493190932903158205569093280310128809460012314032662271674511311032062611531811300031402001324984607323404127367063034041623020308293204636835107292904113245061010041182099508334032950331603114599451339123150334600863519812309036146623474111300031002001676033200046550331000410130340420130330412386706303004175004300004601293204136200529000430793777082832041149544474411103404131752209110103304175999805426963151010047380891386311930034013330382685808083300380132803219631894205613310032730330303121221252394813300031902101232317307323404258504063030048886988072832042078771640910340432448666478111029048345640360910280497016747083280397374270192113000380100116734560734340412067896082933045622497072830041851388723811103404663851455210102904798899390381110280490981905809332033187043140363730431003507897285064123090310021016374410630300479148052934042766312072933046261320628300480110320425171461209329035450331603163797376307123120380100115936006343404117033400042466430632340437023100041013032041013030044160329000444154690728320499683306282904900228000418094790089340331898680733303501332034013290338960639083280335114735348113170388466103911030003170200133858115361012685570732000428932280731000417656506300004286617338810100004401001114646935501197917281221054108677088557382344105157516447106013357030810929000410120110742498597110010010011524092008105011573120308330004458327152092800042013015033985020936666172131000100155996390409401641011063400041023733608310004169938062900042022094072800044010015438007330916176748799112047467203311205123463451129943540866113011265568063103000310110100100131639201576110019365203647102019047043300041110567208310004254976407300004250452807280004401001289516634092003622510911222113443411140796226870113768798330101011584043300043278446073100044297760630000410775730728000440100150676278088620585853106556891451106876411418103785604076100017016013400042502280004201201100231000460129000420110130175420734000428649863083100044600169008290004318458660828000440100114720540723512254766929339125729972589711965613593451111207282434812180260134000462022900042012011000331000425022800042012015406384908320004245113607300004286498629471110000430100111459945179012230304043948125729972589611965179066741153322466519111702601340004250228000420120131023200045002310004601300004500000510000440120119607510734000444952841083100044600169008290004134451900828000440100114720540723512107561522105128990568133911627440316991111144537642612140230134000431023200045000005100004400033000340120110003310004250228000420120192636685301033000494817975731030000452700926409280004112378180130413300034013012964373929561242160741131028094545032612151708761170121635114496111213026013400046202290004201201310232000450023100046013000045000005100004401201719700140832000420378720730000410189361082900045752075400930003401001326059554451123030404394812143801884922123260595544411727655347011110023013400043102320004500000510000440003300034012011002310004601290004201101145778507340004466350007330004954187570831000418927685082800044010011492319857221215142148134712190837514835124664912694711109168121056129016202290004250228000420120131023200045002310004601300004500000510000440120196543170732000490981910731000413836150730000416509069116111000044010016603627646611639119512301114821756624115515597265011346432920311130160133000413023000048000330003301201100231000460129000420110121708403909300004442609965981129000416379737625612300033013011416351891131200140949344064113473344618106984017584102016202320004120230000480003300033012011000331000425022800042012013987334480933000416790825631030000470647505831028000430130112759470350115651800466511001268653210061133970712209101901101)

def t56 : Tr := (.lf 50070106292904590482062636042302263504142092907262604674890674489121010041887440633403523272807332031912879588103100314392906309032245087230930303100200120971106363604256847760832320411188052934048884961072929043692487072634042838016440993403285527124931193203793556063360311623217083340323674171852312300031002001820680536360458821560729290498164052634047391259408262904476614231091036044804488288109290359707806909031571159208336031486483476321231703175033560801123100330389014691030303108543781659123000312020014378740636360417122565082636041673018520926260433142263159111032043546805101404488242707336034604181808334039532915814311314034730109225811313031240456701751230003100200144653106363604888496207292904107168960826360435725392082626041919680688101036043843998575101034044572388608336031871445660932903664309311883123110390100117973020732340440791151083232041460048808263504421088557091326043774281316311103204373031015041933901930993203745039100329562510109332036643093107621231003364877999000123090314811690119512300031202001177074270826360430126330493677635082626043008027006101036048861660459411102604109395973440001410100422503932034901410708336032886677708334031821189627081231003136150724385123000311020019307510634360440051700732360421496150726340416035247082632042396558278911102904235071297010102604588404101204573838407336033358405334031580038680111313033160077356311310039255253274011300031202001697608063436041776872073236043398210626340440117340435652778871010360472228324751010290431307410949111026042500310120416556142409332034950251990411309034102300031102001780236000483763220735350436023500046979805343404570234000444565970729360497603290004701263404436113630826320415703103404167427504331110290468824025892119260319203335032761940073340340291820309332035802329035373480958411310031702001433132063436041013435046979805343404681914807262904700210290473015408083260316766266496113000370100134091725011014100380735000428154006340004488181207320004282007535610100004401001112803014241121261948524110011464944101211846904746910601493540535000484534052900044488360626000456383764621090003401001115472631171111276752924111974165050971813725109366261342095012542502073600041013731208350004270785640826000416357946809100004401001654317872098103291354311402220910211142998543969115137670909811301202555383110300031011010010015063884577811001149890983311120136014380736000429164590735000442199806340004218212729010100004401001872850915810110881762909127301581723101786819863611176381853581110115350350736000418431206350004206035507260004921948780091000044010013687795120104727721166111110664818810145267077110887833525010001601601360004125032600042012015002350004620229000420120115609315083600044151933208350004512353970829000482603010082600044010011639532696411249949809547512166077327693121321648155651218930629881212180260129000412022600042011016013600045002350004201201292746207340004655559260832000460233788908111000041824390000930003401001240935155634123302465421041216607732769212214146373088121440668742251217026013600041250326000420120125023500043013400043102320004500000510000440120152248210736000422273860083500046545133508290004105460282092600044010012094442722251216719425990912890954416971116873645099112162959563772121402301320004601260004500004100004400230003401101601360004500235000420120174563636251036000429624728741034000482112983597000141000045623016848241230003401301328451934388127437766879311304801388400122590250991621219578878794712130230132000460126000450000410000440023000340110150023500046202290004201201149127270836000470287711083500041498842620926000421879194688111000044010018751677875211433448882597122373924530351219605642956312213299376768129016013600046302290004201201250235000430134000431023200045000005100004401201223170607340004568598930832000411556531960111000044950252008300034010014622612783811205064720464123548869389411945276690741168519974043113013013600043013400045000005100004400033000340120150023500046202290004201201122139507340004210773070832000453576801006119000332177672809300034010011071536020131217460098337612804441820421139084632142114356904866311201701101)

def t57 : Tr := (.lf 171400536360415894053436041286043333041100333000420129330410128360417719906282804206004280004212372062634042669610626280485300426000420712125081034041705496073360310418220892113120313811154921031003125827399093030315002136509300031702001181257507333304251888510828360436878120726340428529155082633044908295912711103304125004102804480845740093340324656262131032803139004817231413313032780096344627133100325035468985261330003110210110135360411015630733360479479445082929042397073072836042404904072636042637779060926290420963803109262604965780510100413373102083330360607852083280333917029120612313036783405816391231003172142539752123000313020012690336000410803340004491920533360495110906333404379033300044012936042012934042518885072836042518885072834049084960072829042302123404230210340469178536083340327798909109329032363914868961230903967792552093030394762129179113000317020015240951073334047947945073333042281211072833047011234047011034041234041028041621732570933403291994972093280340693475890201331303813869517804013310036653705087651230003110210170503360004113483063436045102343504101104340004840233000458033093309292904251888510828360410128340415005880709282904233635284092635041301683405102629042820430800926260421736312411032803328769973679123000314021015120878073336043944359073334043916738708293304910060528360477149640728340436200410290456403102804401336031823903300933403120974068952013310039802104080706133090396300149706512300031202101719945062833045827171072633041210240140926260428797787218111029043013918833811102604312008607333031161958716281230003701001750235000428003340004291358607293404453904290004719945062833047280328000420126340412102408609262604287977872181110290430139186899111026043857578073360328350457083350323352001083330356700914432113100329767980009300031502001302984062834045626065072633049072565708262604116031026043182650640932603501001302984062834045626065072633049072565708262604116031026043182650640932603501001340135456210171276207350004737310534000431014506330004301976534310100004401001220037084161160395306861081151779309839890757010560143764310601170747060829000418503460728000496238960726000430100154639059063111480277128911001153982330071129593733118113013324247480930003101101001001831061870210001245994311710201795662707350004181451307340004225042600829000424238690728000440100172013631215111939095255311318265065051158064426056111137793538811101336167507350004377454063400049508050072900041033477072800044010013042575918911826781739510134466989991112078535492118416112576100015012502280004125032600042012015002350004620229000420120183855210734000412716711083300043649937072800043010014069347589021229199498231110012683366822161284475322543111802601290004120226000420110150023500042502280004201201346451480829000441028450082800042256344608260004301001110864472465123282275965511200136101514293119332796761611170230136000462022600045000005100004400033000340120150023500042502280004201201446001907290004145609062800046171971008260004301001142720604691111648753951000198751536421115965326474011130260129000412022600042011013013600042502350004301340004500000510000440120127716118083500049285294908290004726288062800042256344608260004401001297129437469125810306503101108644724651236101514293111116771969221210023013600046202260004500000510000440003300034012015002350004620229000420120186394060736000463109750734000462667820082900041209740690930003401001200537025471122764609958101230243517238112019511855241267130098619119016202290004250228000420120130136000425023500043013400045000005100004401201740138607350004295025063400045759557073300043010011843058381941200129605542579119440793934101283936913511301601101)

def t58 : Tr := (.lf 16459806353504679078700835000416248106323204276106307292904668700528280415552406263404137601807262904931257371091235043892586550910350498053738081034041228310309979131010048058150008935031202001102981503481135000453758406343504128463707323404608997220829350414666710729340493340410729330458366630728350435308610726340480100111063028691035000433745830734350425690160733350491853800729340493340410729330446084620729000414431406082835042973200626330431888236082628049010011661881660411350004803634063435043358530634340420503340004246033200041557809908293504627504062934049334041072933042177042900049012634042686820408262804665994528099350324968059100313020011115319213103500045922950634350452267021082935049334041072933048860861072835047811600628330457868530728280412441740726330440367692082628045716713408262604144462192091726042210310320412020017848869854103500041729605073435048723414073135046170737072929045849804208262904187910107262804206000980826260487234140801010350431259150911119350328685215088119290310020016034110306103500041862655073435046894405343404742763507333504416730007323404713314307323304153996870828350469631810728320473616435491010290422062059215111026041002001426516651310350004817416307293504137520807283504268110607283204443373490826320472890297082626041173336587411102904898311647210102804574267809261110260495029330310020011822260634340453622130732350488674706283404268110607283204117333658051110290489831164901010280457426780060111026047010018256760631340420610869082632049353221008262604174465308171110260440100154494608083500042338310634340482567590726350420610869082632049011135041744652993311102604184290510100470100133257137131023257906340004184952907320004255257063100042661507344101000044010011064602937811112415085881148125003341012765552194118078462657106011449749208260004101201001001001231959875096697843408501672925860835000468359080734000420130100100126917034209218749060091425489530940181741630729000435200930728000414102198082600043010012615732034311281607416251100122563516501113023688864411301564087913093500041012010010012256351650011001669008262310201143448107340004135840190831000487232650729000450423920728000440100127914447673114033913671911271680382011145903388816111168353393411101154285063400045764844073100043685579072900042130411072800044010011179385414311170432852651111529688047114937109200109126415642100017012502280004125032600042012011002310004601290004201101139391256430122900043166460888611280004460226314441126000430130144605202057712253316871085120017363621031111127673283468121802601290004120226000420110110003310004250228000420120145496370734000432712803083200042762464550211900033010015524929100511159930259964120011455883782281218435373535111702250228000412503260004201201301340004310232000450023100045000005100004401201995339063300045577154508310004231474120828000446022631082600044010013185085416211185179299437121115430891271273636210311111112503405941214022502350004310232000462022600045000005100004401201100033100042502280004201201556457707340004155914350833000411141089082800043010014989259276741289128710179110011780664614441299573538955111302601290004120226000420110130134000431023200045002310004500000510000440120111419812083200041648007808260004616934313261190003301001123386862653121599302599641200126368124785111363166189611100225023500043102320004620226000450000051000044012011002310004601290004201101147232870829000419658285082800045884738708260004301001471145187131115726628182712001941558189571195564565842119016202290004250228000420120130134000431023200045002310004500000510000440120116513520734000421448850083200041877338616011100004301001750935446381110618309096812375467723201190390029778116141962807911301701101)

def t59 : Tr := (.lf 328714327093100041012220626300419047006262804392170524310421157312251012310436157451509103104853874061030044002102404178371850756913101004839934250099310311203929031002924033276876556191290903130200110147152650113100044298769408293104283779950828310454503920726300411748843383111631043963642625211102904135310591003158039000380100155508861381031000410887397083031047465790072930042241242508283104253694307282904502247307263004540449062628043727276608213104396364262721110290420193003100200125973305237113100042355562072931041625160208283104126847207282904985807907262804492903940826260498853774491017310425269763781012310472385076009103004447103131681110290410020011556899617103100043158720630310439704514082931045688460628300449751110728290427093130728280415534044741028000458190369082629041711945408262604470216260418127135129111228042526976378101131043963642626111102904130200125269760731310410000364876113100041798425908293104531375497310290004327631407262604363255059310162904175406170031112290446238158681093103162300923221192903901001127726745531131000458826880730310429629245082831043281840072630046431244208213104870210310423095998411010300413003102404252697629104413101004676507008210930037279001136109280360800492703119748435295881491003130200121023100041953163073031041018561160929310419683593082831049773266559101029047525878465101028041808286022109280332297066611119260337719059170390100119051550730310413761625709262604723314507243104977326648310102904752587849610102804828069941971110260414903929031808286011109280332297068638119260390100135312106851031000414387257809262604442089155391110260410192903182505796471192603501001353121068510310004143872578092626044420891553911102604101929031825057964711926035010013271132913101491940630000488272040727000433398182081010000415855338951090003401001101882050441198507042061021475677231090667415521045860720731060124004053000045092805808290004116500830828000430100116296978510112932006602451100138406733809509789757361130155046504061026000433122797459001310000420120113249118983612662455949181166245594918112182881157911408141100231120135444580730000417541813082900046245950072800043536713208270004401001561338011471149967596147113536713243111567113202221116186923844111015716030630000474114160729000426389140728000478801920727000440100123716530985112111130937311788019208310914564360210902019608610001501250228000412503260004201201601290004200227000420110110627861509290004295339490828000450539530727000453875350082600044010013400915681991223627159425512505395275710862005604691111954003959412180260129000412022600042011012502280004200032700042012013941942073000042354620072700043704286240101000043363237178511900034010015244759860911746733160501150539527561070479637070111044189327211170225022800041250326000420120140130000413303270004666670510000433333059000340120127005763082900041083725108280004862005600827000413695563082600044010018641844012911866980095991186200560469112191290144911846417274461114023013100048012600046667041000043333049000340110125022800042000327000420120124157860730000421228512082800041355457780927000470299865274111000044010012811994610981229228368927115053952756101792523115141278010703781111302601290004120226000420110140130000413303270004666670510000433333059000340120135239819083100041597820629000426210490726000437336658025119000340100175184619229117467331605011704796370701141936789811054406271831010023013100048012600046667041000043333049000340110160129000420022700042011018651114072900042235024408280004237923770826000430100127683563791111788019535831200138067803149117767205109611901630229000425022800042012014013000041330327000466667051000043333305900034012011501517073000041446628808270004228703701781110000414466287847119000340100162548905016117467331605011312744525081169765017286114589867533511301701101)

def t60 : Tr := (.lf 243486607292904232496307182904301182704161743407182604701102904101925032102695625192139090315330825083290390247450732403152770801241131703189286688093030325503897809300031202001598343360826260419924690718290478796400718180492213484435119290349192712921091803189143171093250352869020609324031285752369103180317372938011912300039010015650399071818041110312290455021018049221348444011929039831412715109280313970492703141891175501129180337851774009329031905884740932803418095852093180378136495388113000311020012513854108182904144604330818180411679201622212929031019280314460433094119180329840491003246152770093250357217875309324037990422370931803332692079781130003100200136262590728280410313091509262904215435430825290467572947081826041928129231411929032514895848411918032118716549757114909038888680708325034946636908324037702300031002001581100907292904660881307282904291435100826290435106244081826046950723908711926037877726971109250388479744083250317695948809324032606112660931803126858655428123090310020011267750108292904747286530818290448800410290459646000452119290326915207540119280310274059270352261981539119180328583878209329034942667708328039565268210931803382674753621130003110200141350070728290411533940725290432340910718290422903151804238529044810928031368112370932903115379498093240381033895709318031345106636901230003901001413500707282904115339407252904323409007182904101926174091818041102180004238529045010928032923243040932903233859443093240310130003901001548826580826290420021827045575255808181804714031229044579056544611926031142933079120358464849609326034572043170380100154882658082629042002182704557525580818180471403122904457905654461192603114293307912035846484960932603457204317038010013457081219107742131072900043201774072700042448116071800046042477206109000340100112689866260111208495441211320177379910489623295010323884146110601783100070830003101101001001195775017410001579494033095017831000708300031011010010011957750174100015794940330940137024980728000438878270725000450646185081800043010013110261338111296199863071100110129236944212547565803310301637038584410260004101201001001001101926173503122943118261811201457905707280004584648610827000442021690725000427876279081800044010013361735000911366324534171158464860861115575255849411163876024781110119346510728000426659154082700041775416072500047428029071800044010011420333037911154772115691126659153887111485605718211100228502041100170125022800041250326000420120120003270004250225000420120154587940082900045970875708180004720753494811190003301001305307075181114415069896212001119417514392121947981724311180212503260004250225000420120125022800042000327000420120112461275082900044254542808180004700662216731190003301001100256364289121401324433461200185090856072114647441778101702250228000412503260004201201125032900041000318000410000006900033012011017543305391229000419801829036112800045405835766111180004477670057568123000340130132561385772612158414632291121194175143921210811671532212849547561651114021250329000410000006900038000330003301201250228000420003270004201201750918450829000426915208082800045226198108180004301001240293904724122153216603171200110452396298812143978400471113021250326000425022500042012011250329000410003180004100000069000330120114799456082900042808499508180004700662216731190003797521580830003401001927741832471114013244334612199380395281156169990324111801068371311100212503290004100000069000380003300033012012000327000425022500042012011248019008290004673038710818000482947486327119000330100112595836615912165894972654120011346077421701228294107977119012502280004250225000420120112503290004100031800041000000690003301201105768020829000411692972209270004577170190826000495411615921090003401001147634417241119082323184111169297217211292347230019116663461748211301701101)

def t61 : Tr := (.lf 29188106292904136841062828042660005182804110970518260431502628809132604701102804844844146185121010041402928034509422073180350810945921031503125126858841130903212453228093030367632262821030003130200179267880726260479124940718280420110280417918334909318031531092102381231503343308547111131403125626702561130003701001211149560826290430132502082626041302105071828042140180524111132604226720220093260350160818946113160323183931009113150318554705414113090351393750009303039010013584158208262604148604172604265080864661113260417903102104179031018046179668370932603495228426051131703204341815211131603204341829471131503138471662093030310020017910825072628042736643072626043383261525101328049241688532261131013043666623108328031751450708326031395773690111316031255705127741231503733604054510312039010013012800047739336072628041192970908262604488051607212904313350521280449891490718290432400889509326038800331603634733307281131503901001548137207212604289256224710132104723140561110102904700790510130422400426083200381361777627113170334384669083113140386817387471030003801001320440607212904731500521280439983790721260435173300718280413453703321013280452415762971010290410132103384651710093200375808779183113000390100112637240728280418636810721260435601806182604158079539481113260443207050621010290433266136391010280413055465083280310698926109321031495619843103000390100134101020728290466974460718260443021618044202151804412527713910102904471904102704822305540832903148635430093200318023180312070431403393826789511131303110200175761630726280411549906212804200218270459837570718260417603172804553612494210132804713689762091026044540762508326036067361008321035537043170356977637321113160311020013513258143102107274072800042564951071800044216088651101000041209304408300034010011686435460411252903690741111455438336111356207977811130786131871160145491080729000416022670728000451608306180004110886490830003401001145571453131112818133964112772162256101032165992101022360073105011905669072900041964609308260004149112860410130004632407470830003401001609814224510596451441910984567240010314337481551119745992514113011424067730101000041445176922103000320110156962709209284813546093641423660211284813546091097912275111201356844870829000433487232609260004218341593810300033012011141903579100015458539846105357957211109338994008101131276062900042535734072600044087488116101300042036406008300034010014200847190916349952465111125893742111405717482710790112139010001601125032600045000005130004800033000330120160129000420022700042011013873960072800045161677071800046913128098101000045530502508300034010012765251239411448179397521127652512394112414961106011134538038551118026012900041202260004201101500031300041010018776850628000470214840727000436112685082600041937907452011100004401001775162980821145779632718113173666536411190221466411113768856415111702125032600045000005130004800033000330120112022800041000327000450021800045000005100004401201965908507280004108307230826000469131280991010000423842355609300034010012765251239411910989356601173432145110113502901333103201474258911140260129000412022600042011011202280004100032700045002180004500000510000440120137702480728000419304798082600047808825543101000041206479270930003401001312353021741145779632718114577963271811152700263251196797758231010021202280004630226000450000051000044000330003401201601290004200227000420110114462811082900042542555608260004115702489771113000411635464409300034010014628099590911462809959091117192334823114068088909511432673143701190160129000450000413000480023000330110112022800041000327000450021800045000005100004401201634143007260004691312807210004167630186041113000410953480609300034010012765251239411670520744171139668372943111014628732911368370387381130150121000410021800048002300033011016012900042002270004201101825055407290004682317507260004142125492961113000414863541009300034010012640177369311568501971871119691344799111091707969311347484737661120130128000410021800048002300033011015000313000410100131018344082600044619970621000422144500470111300043543120080930003401001184798649810885780018791100149629349839114555108560211101801101)

def t62 : Tr := (.lf 93316206292904226199061828041597930618260459606527909132904785235020813260441968808612111313042520564108320039104741308103150380646219591031003715125550830303466732914310300031102001762038807182904106800210818180431053149117111326049221768392101325041040840840932803122351395093180354849290600113150322297724809312309037906733895011300039010014610884072828042012800042844502408182904124948350818280462915350718260471537982083250349120406083200310528588587212300038010012881802608292904496850380818180431053149030111326045394423708329031580779330932603248446957321130003601001841775430826290434926452081826042002172904522517556110132904711441950810131804342808070005513131304441452072093290377197258083260314143956981113000390100133764310725290415332900725280420191870718290414679276081828042483985708181804584695107325032710179640931803165390130141130003801001241339541610280004236385090827280467086780725280483911740720280425978140718280414322710718250428645423941015180412669043518061390003187253041093250383130061083180354849290600113140321463766571113000312020018180164072829042229880408182904106800210818180437247681821013180420824635559119290312629152083280355268469083250380131203775308887191130003901001643676062529048957943071829041068002108181804128735295410132904130191048801113180489144357083260316478138202113170370100170129000494675170728290418198497081829041011820041835911524011131804182499297591192903136952414093280318488766409318031705262994641230903504582412093030375023000311020014857635071829041011820041835911523711131804141246380831803401001367056343110448707407290004163494007280004518473407180004100218220830003401001143586371361113079523294112505455408101036946795211670132515310601782478307270004253345062500041326082071800045578327641109000340100113183411379111115665528211782478343710265216325610223842549810501479346060830003101101001001119836514410001354716063094011802526908260004274864062500041983947218211130004285895154093000340100121989155171079357888731117884100181102884043036511375608119561130123235844821028000415647079115212300032013010011858867585811391176977881100114743560591112012428817600929000491795577975012130004706232176093000330120177722163321036718231191113495265075111001167338206121110110638221109290004425040910827000440206463155012130004301201340423075410160825852631116507626175110017684979604100017011250326000450000051300048000330003301201200032700042502250004201201775371280829000423406630082800044425331008180004109698581093000340100124811881024412187253041230122742464530011885066209821162404451025111802125032600042502250004201201500031300041010012988885072500042484518208180004451603171110130004722565070830003401001239110773591118064126843110014969036341811792705387410170212503260004500000513000480003300033012016202290004250228000410003180004301201775371282010290004279411601910180004685616132500121300046393135837211300034012012481188102441227424645301111324037506301255882320376118450167075511140262022900042502280004800033000330120150003130004101001268347110825000416120342081800041678234803911130004158818987093000340100121467768653112671293921551127424645301113224068471011755357038601113021250326000425022500042012016202290004250228000410003180004301201135057230829000431049821082600044516031711101300043010014321831479811180641268431118064126843114967971344911295696417281110022502250004500000513000480003300033012016202290004250228000410003180004301201257470607290004133500260826000432956234083000330100182390585621000182390585621021360042099111547401737611301601290004100218000480023000330110120003270004250225000420120115148027082800042134537808180004291998876141190003630728010830003401001583997752291117958398844212157682003621142690756646112773977686311201701101)

def t63 : Tr := (.lf 13217799082727041710669334102700041123903072626045508690618270412817657409132604562362289091313048217566690910270478452219636612101004106837791510927037597475302801290903100200114432983484112700042277399072626048059026072427048948858072127041484753072126046600289318101627041999068430911132604132005783871110270422021021042702101804101710704571191803726804909031202001110332170826270417621340082127042723586508182604132451498181117270421020765313111627042827703262611122704803257300110101804124404100004788646308110926033019240328490491603110200113031376082627041185463808212704118142859621117270441234198910111627042195078881811132604472619817081111270419021021042602101804620004909039010013815816666102700044812641108212704180907390821260415020710082027045398223071826048381818183101324041533641383311132104189229255421113180472737352418312130004901001314636807262704171596960826260430964530724270414309266082127041740571862911162704660028918610152704134731418561192603101845823099210314373059170314373059150310020011476973246102700048878537072626043909151072127041491073888711172704390915106110162704597797075110102604151773235810102504484555639091020047596439679227131013048998843745471210110424016263921092103153202849711191803120200124591033850112700046388340072127046172763708202704201181804591946438310132604104255923881192103703490335900013910037010011284029208262604254216790821270414686431082027041638244736011132704524943155091318044095611845283131313047802112704102722321351110260418044051010048191223590823139100310020012996341808270004455912807262604382608707252704101182104453085880710162704546922074810102604152287914110102504538904101604527988878099270328415346901119260331777555071092103110200114090827711027000484093306242704250661907212704516171307181804166568503110162704141031318041681867879101227048536851156101026044601440610120421023360011112101004389518051510926034204672000992103438324069170388745001772311391303140200133560568871028453419109230004252612061800045626788933101000042541836124109000340100117423483486111633725011411556289404810117588027041192124426011060149959754281090003101001999195085710999195085610001001200250114821442082600042564953808210004201201102598150610001001237143069094797382108401237845980827000423092140082600042346168072500046208941442101300044010011876934508911248357657691110511680011036947423605112981923587211301205118520827000410100100100120511851972110016112531869102016095270627000491095906260004121273507250004677691353210130004401001970188308110271076541311126498127353111457535111101555716641011101215665184210270004143624796410260004618711536092500045176705144500131300044013014949692285102070682057911185501687371122979967431011216959730110017012000327000412503260004500000513000430120125022500041000005230004201201496257317092300041142790508210004319177707180004496257317010100004401001655619115281199251463401000116308699872113183925116101802125032600042502250004201201500031300041010011555355508260004124428438510230004190431330411110000493178748461090003401001575367824701156722015774111320057837211132005783721120296211611017022000327000412503260004500000513000430120166703230004301180004666704100004333304900034011014779491408270004222302070826000422102742832111000041142452989911900034010016556191152811670545454621192000399950118637154616104371239210111140270127000480126000466670410000433330490003401101500031300041010016143167108270004867411907260004490991007210004828865968610130004401001196396383361133154638745112827703262611138785907551133782423281013021250326000425022500042012016670323000430118000466670410000433330490003401101314859770827000425629715082600049521566520101000041883944136711900034010014073833480956722015774115052910993611219644103771167982868751010027012700048012600046667041000043333049000340110125022500041000005230004201201298214780827000442069524082600044686220072500042257100946611130004401001374897607871190284037867116046256009311673112385611172715786370119012000327000425022500045000005130004301201667032300043011800046667041000043333049000340110114686431082700041821919072600048191224072100041228683549511130004401001327648946541149147341981113446091132111291507022310278354525621130120022700045012100041002180004301101250225000410000052300042012014568637072500041759189208180004263994439099000330100137077088333115279888780900135183783872113819370360102011302270004701180004333304100004666704900034011015000313000410100137179871082700049715435072100041758249408180004876938381510130004401001388617400641135077535263112102336000103516498874811198002377710101901101)

def t64 : Tr := (.lf 114639207323204206623063032042148042930046002105263004333031026044055037552209131010042061733079240322232742734141391003288422932883313909031702509108332035505178073300347260640083290365066397941031203130200121359140082632042302112604197364676954121029049491587777711931035951042781109300310868176671092403204552487675364159100368442260119859149090310106637081033203727560840020123170321710376099113000311020015855855308263204127095530826300413755428909262904604499965201121032044892331119911103004303821775452121029042528873532311293203161902470481190003928938707326032981019680932403844095518186123140312952198144412310031940661142041230003130200110748765009323204316228770830320420250690730300454558552409293204656350820829300430991255209292904355311724093310311391526781032403503081361093210383188062237612314032568522210738133100311020012521219072630041712425158421210320434337702784111030043164665140381210290480926331335119310330409210995119260340463165979362149090332271597509326031250566888431230003901001107487650093232043162287708303204202506907303004215929152092932043181364808293004108441503092929042392886308331032991108008326031196443108324035602392235011314031359767094371231003110200119836055313111226041933417339211103204349871380247201410120450855982275262141010041709646981691293203203993219911193003428568586561192903443285068463413911031586884550932603974562308827123140316580675854113130328632119279512310031250566882911230003130200189819053032041796370629300481021026046402931035152657073320316986358181032603438424907321037010011448464073030044012626041437098089101026042640310000410192603268925207330036010011448464073030044012626041437098089101026042640310000410192603268925207330036010011448464073030044012626041437098089101026042640310000410192603268925207330036010013350428767102146834320990003101001429366865094293668640900100120026012146834320990003101001429366865094293668640900100120025012146834320990003101001429366865094293668640900100120024014932980632000427401206310004593488800826000427401157009100004401001109604627810103053151310001955062313281111532824259113015865712257103000043035875117441230003201301001001758968779361193851396113114997788938102011344626073100045793857408260004574839236091000043010012299356942101149678472101539573681109385139611211195886103991110120126606320004665025063100041403098408260004350211294091000044010011400845174105637229008629628177092314999746211351254393310001701630232000412023000042012011002310004601290004201101183984086093200042273627608300004228050173092900043010017297605520931258874907569112001363780420011123349061609881218026302320004120230000420120170131000440126000466670410000433330490003401101438436520832000424313488609310004160466107300004303674702699121000044010011214698810798134670497187361212107963391812581674837028124353717544191214028013000046666705100004333330590003267033000340120160132000410023100042011011612844140932000419483363209310004164796600830000414958633209290004401001478676263807125161101258131238966726373312263674552587123768347057041213021202300004620229000420120170131000440126000466670410000433330490003401101171980239093200041998819608310004162005560830000417350640409290004401001555220492173125503367661391239976392081112592088912611228748202643612100280130000466667051000043333305900032670330003401201100231000460129000420110121874984609310004170575980826000428743100100212100004298434248370129000340100155285550727012117173049874413137362310190126021541593241245233554703312901501101)

def t65 : Tr := (.lf 671490533330470268053033043859305283004378470528280461893052630046268601000910330420110260467492540104612101004160904100004432945407328032464904808321032043580053111312033410036344311310031302001167990533330497860430300411330078082828049323296238101033042530310320424852948607111030041202175897595721510100412327278083330349529318083280373785226083260348087035903812314031824247641731230003120200172978706333304247968807303304204022907303004142330810828330410204803082830049152399009611102804468031026041349000610100443895103809332031124197420932103235040733160123140347008146524012310031059105052421230003130200120833090730330463415006303004965184707283304738271307283004122288250828280426110233831010330410583764557839015101004218142852093320389535030909326033276659355051231403102101106791123100313175105716701330903120200172978706333304102011407303304528916062830041057832072828044231327236101028042495800610100433850617083280313057464901032603747301893093210399803313031093450508851230003110200132177306333304242305607282804605764007263004239920443961110330496922233851010300426272994699701315101004194942569093330317076016309330032641761908328039403565613871231303221126493148123110311020019922640630330469398680728330424077500728300423234052630043928461190101033043725279002411102804185869416091026047074041000043004535188611316031292271755401231503120741912094813309032801283950930303364772242651130003130200110233706283304149716307263304101262804701152804261004122604614138148810103304298204103104800380563810103004262029185931110280476264351083330319616925409328032703269703511231403226804300031302001171036607303004102337062833043012831041497163072633046141381488101033041718546119911103004262029186081110280411613564109332033436856073300367382296083210367202407209316031102001874004303304171036607303004743800200010103004284031014046013030350100187400430330417103660730300474380020001010300428403101404601303035010013361198112107440305330004121528107310004255952063000049515234404101000044010013568004563411190304688081116599907684111493523492411168050996931160173996260733000433790873083100041516397108280004301001236788017783121213117686771267581745571110018563147510011301684146590310300004367266218330001410000414419442368113000330130114690648733412734532436661177058104258113601021078711424885390231120136840400733000429752008083100047438002072800043122464908260004401001117889281477125950401567911595040156791149959438774113519290013611101152795607330004123396450831000430849110728000431210760726000440100148894579493112467929050311246792905031149937208901019200072740110015011202300004250228000420120160133000410003310004201201934127370831000431815839082800044645239008260004934127371751110000440100137365094870012677012337871100126114929812212708744619211118026013300041202300004100000061000043012011000331000425022800042012016247522073300048976808073000043725279008280004301001199920710433122980223194471200114362893052512156636580254121302601330004120230000420120160133000410003310004100000061000043012012284676508330004249521138093100041830290808300004753747100828000440100173109647385512602997681437124990422751611229284653319112463407515354121002601330004120230000410000006100004301201601330004100033100042012013076119508330004146550384093100041484779508300004183234183632121000044010012514215161611236646836726412733676001021112890364564612685535160511190160133000425022800042012016013300041000331000410000006100004301201818696328093300042322713865811310004335399990610300004104811674431000151000044013013930484152161220962334886212163169071546121559593503641217677780772112301501101)

def t66 : Tr := (.lf 29639053436041539043434044814440629290450110340467407591165312101004187039290392992890732603383397028410310031961886185103090325282603009303031285102777103000311020012032340636360426428670083232049980765072929043665409072634041170906072629042991596099911932035865912913109260323489730732603107770398613123100353885199277113090343108159409303032463556861471230003120200180772053636042620336000420135000442023400044802323204374113607293404998076507292904575032900042101990626340490126260469733683909103604440293403529148107336032504004309401231003321236625210303032450643257281230003160200143933006363604852522063436043013236043096043200043230329000480126360420126320416527675809262604782032600043442655906611103204891247061012041115117192103260320275215642212314035702303031033742152921230003150200144329706363604534041063436049074505343404460233000420132360426650432000499807660729290470126340477022632047380326000420561706741010360475937416332111026044512667008336039446584408329036605134320811314035413964401321231103289708490251130003170200113635380734350441367438083232043409352808263204406142207153204156297550813340438523285292111032047432561330933203493150037928123100327360374991030303157025133572123000310020016507130634360431847106343504127033400044681470633340445403323604149904320004357804292904212204290004201263504801263304430226320429231613271010360466205538109103404105928860935551410100477839280792903308959960833603565123620832603212181926341131303424796125351131003148130570922123000320020013948609073236047095310632340418801096082636048110792208103404238793178021110290410030958083360315518201009329037010011756182073236041404335508263604393584062634045502172604350788374310103604151466557010103404697992826810102904941236380833203104534110348123090343023000310020012211893073234044384855072936042756985808262604168993914501110290423000410260434681037461093403330835272093320318834818209326037663043100315236960896812309035115404880930303110200137561806293404875891507263604275698590826260442021032041543041026043802934031013340353303312036261285257103000390100134144294071050283406350004490129207320004572173907260004282326297910100004401001112930519141121330659298113635191266101480130874411960738631510601415332063500042628205340004221906062900045511094638109000340100111732289995111102218927611166132670910841011369099030014680950125493370736000421327760735000422735500734000426914098009100004401001107656392210810405114391179928210871072215332329115026795095211301174842447210260004305269733821130003201201001001763174334541127974791550113066768134311201365381307360004120197707350004802300207260004240395409910100004401001961581639610112114110195120011764471076611156472383701110115431540736000411184706350004118031063400041006355285101000044010014025421138104736821155711156532132410176427812910881519086610001601630236000462023400042013015002350004620229000420120115733643083600044209369508350004423976807340004498780170829000440100115960965415712503476569265121683747818611213567256086712190845365298121802601340004620229000420120160136000450023500042012016619196208320004551667120826000461643754739111000043420046870930003401001246575018956123351017874041220878868131812211554249342121572782773391217026302360004620234000420130125023500043102320004630226000450000051000044012015036577073600043045582908350004524878507340004658472410829000440100121071117168712161170475083121218233165191216796112055112171986293660121402301340004310232000450000051000044000330003401201601360004500235000420120174393537141036000459455692892112600048284033374200014100004662722669936123000340130133136133496812723786513751133136133496812260809776112122050385427071213023013400043102320004500000510000440003300034012015002350004620229000420120114878707083600048813947808350004749102007340004211965790031110000440100184786316012114337254797111231016475596512197319492187122359304929381290160136000462022900042012012502350004310232000463022600045000005100004401201561978180832000444686680082600041116788523011100004104534110093000340100144671540918112021687886961248469298046119383445842211715862232711130130136000462022600045000005100004400033000340120150023500046202290004201201194595060832000423543526082600045407804650811900036394256908300034010011081560930171217042651264812159856421701137669642002112335436157311201701101)

def t67 : Tr := (.lf 168149063636048965043333041908605072828043876206072636042289132072634042012633042569422411101026041568646408336033906937772711312032562768823911310032261284475103030317623834272113000312021015501705343604238083030834350480000506333404283994307333304253897720828360422006706283404396560907263404423478079961110330492903102804234531292910328031598563932010133130331971278640211331003254042521917113300031302101120610063436045295860634340418003340004912985063336041342928308293404813341930829290418090429000426717130728360466012290728290410520428000416303262604846432107333035164610808328033598318463641231303719663692728123100321192871641912300031602001386033600042978580633360420703330004201293604253897707283604182974040826330440126290450779544082628042800326000425613268109329031481101185103260333385851536512309031280185768641230003130200181334206333304216115062833041059172808263304130031028042766277808328033146635340932603416431068078123130383286213615612310039536790103111300039010013340336000456023300046310242072934045551512808292904253897707283604129778820828290411488806263604101263504101263404130226290410126280430349170082626044073042600042068685140932803411073958093260366845601884113000316020015226390633360436312050729330418737006283604835958807263304142550490826280433003102904660210280414422544083360361386566109326038346385517021230903131136557743123000311020017702350004100033400042617043335044717251073334042602333304101293604859500529000429503283604689820807283304118204282804643410528000495022629047586206408262804893880033092626043832934008103404275932600103121029043013330347139119009329032917817470932803613269407326032176603765911303032102101301350004223231063434041110334000447220606333404260032900046898260628330484022800041203825908263504110226340480126330450126290476053730726280427593046911111029042207443808333034013290357023260316020011294430633340412731904409262604120382553110103404301001201360004318298063434041294430633340414900429000480126340430126330480126260449640426000412038255311010340436203300031002001340303065310119353007350004311201063300047324010626000429761038111010000440100121862848712115952207622101178087146107124048750105784250423106011973445072600041011010010010013157512080991173143085019867225073400041013010010010013157512090991784950084015780220634000416745442082900041823636072800041360377350930003401001535854135111114589087347113400943384211184966947991120237313904113011510316138103000310110100100137757903452110011117633940311201481530207350004223936810829000424076510728000438889359082600044010017165977864511192612086551119261208655116222297411211636182391210101201580607350004937455507290004100790307280004828262507260004401001299985748371180632234751080632234751013252200166116382991538100017016013400042502280004201201500235000462022900042012011301347108330004345784707280004169467650092600043010014164310680781227662779389110012711482407721286842886313111802601340004630229000420120150023500042502280004201201121396607340004378317780829000440991275082800043010011210616892911232793020351912001388469032291195607225802111702301360004301340004500000510000440003300034012015002350004250228000420120128510100734000471068560729000429979160728000430100122741937671112398332867511001912323175911162399925236111302601340004630229000420120130136000425023500046302260004500000510000440120130265422083500041213966073400048882420408290004367640062800044010012842374529331229411213651012106168929112388469032291111312675280012100230136000430134000450000051000044000330003401201500235000462022900042012019072911073600045809928208290004133753406092600043010011859177013131229033314311812001214005449754126600657725511901620229000425022800042012013013600042502350004630226000450000051000044012015518609073300046344974072600042010011765955002301200100110151957840112070629526711301601101)

def t68 : Tr := (.lf 79108624083500043459405343504198682063232043114505293404285373007292904603880528280417620906263404230702300815350493197162909123504679588538091035042479031744101026041191500259449131010041202001485739694610350004720907010829350495629120729330490324920728350427184000726340449349660726320425626838082629047010015380043702103500045474200633350417730433340431991070731340495629120729330454961506290004114152360828350414651610728340419090365809262904643935547810103504100200111302764531113500044592604908293504956291207293304186220107283504890713062834043417693072635042872241408262904890712880826260464393554781011350420070491003100200129412573371035000430169706333404490413200829350495629120729330477020010728350415267520728340497540806283304544176307282804166311460826260490100164269609281035000474168053434044679520631340432590448082935043044404072934045316428072929044136600628340428337306111119290380100182796735451035000453884740733350462023300047317514073233044320332000430729400731340414655053100041300329350471852750728350466538430728320450050339082632042700326310410126280428022600049311003784101029044402102804160200152800184651035000421073880732340411454212082935042835749072835042678726072832045171718408262604246650226110103404102507347651110290483862554611010280490100140636760729350412813420729330413973840728320411733739082628049668782308262604297903878510103404104364024451110280471854615581093503801001245612063434045702340004107844207323404527033200043060331000444703290004803031107263104101262804191032626048666055990910340420110320411020012166176460935000420075806343504107844207323404982449960826260440112350486660553209103404601001333366899610258338063500041860273073200043617937072600042718006827101000044010011087202730811113888857881164693638081011224712228118142018307106017613987073400041013010010010012436475750970825324085012228411408350004148264580826000420120100100189136454609237223324093327878030940180249900729000436070410728000420100125679968461112885632485711001001236595643321130120501470451035000464314478709340004201301001001820058818010205806332011135510584381020110144969083100048666055072900045184226072800043063194108260004401001277313767011141473810853112028993733111490111048981187850213061010142593840731000436278270729000421702470728000437606680726000440100111609047571111736197406911851876898110601706846810790031681610001701601340004250228000420120110023100046012900042011016652460634000410473509309290004180649830828000430100133515229731112144519866665120012128785655511899681298241118026013400046202290004201201100033100042502280004201201270166320829000447523269082600043053141167811900033010011475160468911261062823356110017603722987611215737269941117026013400042502280004201201301320004501310004601260004500004100004401101665246063400044827151073300041064392808310004217670530828000440100115446881661012174136422893122128785655511212878565551142839116858111402250235000430134000431023200045000005100004401201100033100042502280004201201643935507350004125129420833000410646149082800048008053708260004401001400414133472128516919025311257574219141112812885988012729375506731113026013400046202290004201201301320004501310004601260004500004100004401101152657060835000411866880734000417761459082900043053141167811900034010011178994906631261062823356116106282335611379740181711118126946938111002250235000430134000431023200045000005100004401201100231000460129000420110193110006340004128787110831000418622008082900046944079072800044010015959042422111555526340271125757421915112979521211111648646502241190163022900042502280004201201301320004501310004601260004500004100004401101548675507350004214298070832000422992928082600041640117635911100004401001656047054381110137773450412547493733241169591037130115797185037311301701101)

def t69 : Tr := (.lf 113890536360420538053234041077889073232041078405303604558204303404118168607292904797705320810340439183264599912101004601932035634006073320316429419267113120333115169381113100340781620730303294038302210300031402001915835063236043556360630340414653366036111032042590634569101030041550310000432436397083360351322849809329033013170395812158424113110397392408788113000310020012045180634340482655730732360440903530729300459430410100429306732081093603432441130833603727151850832903172915529571131403295054675477123000390100111928915082936043610813072930043314304964101034044781041010042075440508334038960772008332031288669698788133090320340954031030003801001172299063636042017540633360488895806303604108872107303004124590910829300464208836083360328569107083340316330013009329035136706896801231403614620872101130003100200130942006303004596214207293604139849340829300462189157082929041490310320470193603681220311093320310583607768912310036605545154103030344211436470113000310020016658043434045592687073236042246075073233049930312320445614975376111032042130623340910300419827483447111029041218837071012041817543708334031200088763911310037162861753511309033938252460930303144289112167123000313020016650805323604303787205110103604293145845501110290461646154083360318237050609335033939806608330031102053950103290370100148274053436042650810634340466508053236043037872058101036041086055091611103004293145845501110290430448130733403851308807329033802300039010013844043436041013435043028600634340437886850021010300414703100004187931407330033311734472103000370100138440434360410134350430286006343404378868500210103004147031000041879314073300398477936809300037010013332748679109263426408340004160418494093200044290577895000131000043013011716231158011909449497210858115579010115454522261195156696871060123269551083000310110100100158173877609001172194659095013852884073600041139815408350004284298007300004683462980829000440100121870815328712123292292559124559261678711454876756051190095103790113013861938571103200044241290538103000044344220311150014100004301301173768812446129924260965011868844062221119023757614116878000401711201977921063600048047207073500041475711073400041894342508290004401001606189600411131293475003113218882892711472227595121116196801318111014057120636000432760310735000413924506340004785678607290004401001251417136771112982781739111310412209111445583260810110743004401100160163023600041250330000420130150023500046202290004201201126798440836000464208836083500042165202073000046694990808290004401001214239705269124057549979251225683534484112346432264931118592075759412180212023000046202290004201201601360004500235000420120162488906340004186257120832000423227739582111000047457073040930003401001929109583301110605775886012232882305234126645193938411831322089151117026302360004125033000042013012502350004301340004310232000450000051000044012012756784073600043722991308350004870976607300004669499080829000440100121423970526912882170999251114891965308512139356261397121597959293681214023102320004601300004500000510000440003300034012016013600045002350004201201883091907360004108480534000471105886643111000044239111810930003401001284423546574121403776344571224818956851012142558918248121199116774471213021202300004620229000420120125023500043013400043102320004500000510000440120133143050083200042475364073000049950265108290004159971682093000340100131840848230312106057758860123999292044011396058194771144776859944111002310232000460130000450000051000044000330003401201500235000462022900042012015822057608350004184573030832000443916220730000439654967082900044010011268958940591259063369058112328823052351270265944849111331424598081290160136000462022900042012012502350004301340004310232000450000051000044012011208948865103400042128271903103200044690333527950014100004136209401881130003401301187613341118121006171406501297211905606111324930342521210702649790512301701101)

def t70 : Tr := (.lf 16997053436041237705333304314033034046177042833041309605283004301055407336032807458180931203573859884910310032247271290930303572132783093000310020014208650636360416104206343604366524063030042977061072936041018374072930044702936032779829708334031175088542001231303235017708400123100324117507621312300031002001123159063636044790336000414403330004252308063034044712043000042977061072936043528530072930041012836042192068072834041055448073330330132903228669568093280310251364574412317032050272914961231003198028586653123000315020014208650636360495203360004301350004735274063436043144090634340420800434000410128360410128340450110340425003101004575004100004901934035323700308334035214005808328031025136457491231303835428125591130003160200147204006303304386659307283304627873223510102804197541009093290329084353909328031416043140316647638858412313034664814279601231103801001115058063636048603043436045030541073000044892900270101036042224553708336036439092709281231003352360791761130903124419949610303031391662329991230003901001557335107303504577687063033042104180629330416903590728330450974230728300430906806282804196031233041012085108333032577326190932803498596978031130003100200119541053434043096490633360412550780729330426073080729300461346706283604610489207282904690210340424390410733403250824761093280311311916641212300031002001299033600044802350004104364063434043691043400042666905333304164033300043012933042916958072930046729910629290437353106283604237121507283404383898466010102804767796907336033190242808330031671687227611300031502001820236000412733053434041818043400045822400633360416449206333404118210407303604201293604158906407293304129260529000434603102904770210280469970945083360324390440733403133452309093290372891888616113090331219732109303031136805300031702001208180533340450931053030042364208072834044011033043190242808330032540331203601001354384838710439088063600044438080635000492378053400043195087894101000044010011278035157611204410015321146149428281093462790061079036626691060172923706360004317924063500044204605340004256922007290004401001822150438110233355950761112716962211013454855021023650636711050112195210735000411188110733000434308218082800043010013580194852011274465741397124878083139100015335725859411301522230387210360004135716059210300004127325079961129000430130140744025589111671137239001200121714569469111394540099711201797560707350004101862063400041665470633000418913664082800044010015329510602101513093145451231902428013113259585592103510009670411101330788307350004697210533000410687006300004791773307280004401001223106637610633418618011113231532019111709917497101555141159011001601120230000425022800042012015002350004630229000420120149964638083500042803220634000440566390733000451917662082800044010011298124443981241534129446712199858551991128970296888101338394664901218021202300004620229000420120150023500042502280004201201184093507360004137641063400047828640391811100004173142977093000340100131314561567012215482742476121998585519901216097731773212126628791495121702120230000425022800042012013013600042502350004301340004500000510000440120115696830736000440566390733000450236261609300033010011298124443981250229858948111255906538781200154004592279111402620236000462023300048000043000330130150023500042502280004201201988577790641134000488309947886113300044945091126000014100004964900770448013300034014013023721977381298901822521025111537486412326235075258122093337900391213026202360004620233000480000430003301301500235000463022900042012016277884408350004924299107300004336669307290004648422720828000440100110773417931115187381758931225111537486512147887858143122228228418061290162022900042502280004201201301360004250235000430134000450000051000044012012453870073600042932188073000045343774072900043010011710007631311785238308761100146915012167111699069050811301601340004601330004800033000330120150023500046302290004201201931583607360004229878207340004254250200829000439024665083000340100181360063317112981067516221297561662761073561022300115723870626311201701101)

def t71 : Tr := (.lf 1251953310935000426546106323204103858063035041483205303404296924607292904493560528280430747613109173504587185796091235041181839825101035046662079508103404112032898449913101004110200160991809191035000487493981083435046952437073234041887265073034041065165308293404981190180829330411132007082835046241788978561216350480110124240230735350475921063921035000416654906343504981190207293404981190207293304738039007283504203585307283004551373374810103504201103204901001438517629591135000462979594083435042544817073434049811901808293304203585330828300431474446080912163504290210320415597704950312935038011013515840008343504133009307303404114097640830330430181325082935049811901908293304324135020828350411256431082833042058882108283004518183900828280428126720312412163504200104103204110210115631984141035000448072490734350459598306303004721287707293004140510507292904276769507283004424439260817300425852151035111635043119110469111929039010017906605185511350004269663140833350478467091083233041628675073034048903756072835045987252308283204103617803410121035041302939669011103404103003221364121029041122498217011102804100210122962200734350414808170730320413554876082935041065165072933045397809072835042953100628340415688150728320418369758396111635042902103004932716237210102804100200140135000424696230734340435081223083235041065165408293304591472907283404156881510828320447979869640111030049327162381511102804652066472121193503901101240885607343404791955107303504229448960830320420503113504103031033041583910563411103004616039350370110124088560734340479195510730350422944896083032042050311350410303103304158391056341110300461603935037011013341854716101496650634000419539400732000454847906310004260314379610100004401001104125751861111458896010114109328840109995566892106998156881106011440750634000432441659082900048431224072800043010011038133081671267449791527110014610384766103818782955211301230519238310310004395139619510300004191919477020001410000430130176767790808113838389540411337735106381124838443719111851417412311201153110707340004126712830831000479195520729000452550940728000440100125342566579114204075190511253425665791148995435300119952590360101011872930634000452554150731000432846340729000421795500728000440100110510829489111743640185311105108294891159933704141083210276321000150112023000042502280004201201100231000460129000420110110640750734000465712318082900042226401072800043010012102794171111217811211213110013405039244611480443997821118021202300004620229000420120110003310004250228000420120116453320734000479691659082900046024513072800043010012550133086471248196100369110015265062568811507268887141117021202300004250228000420120130134000431023200045002310004500000510000440120185125980735000410640750734000491278110733000420727356082800044010012920899565461216581884655312340503924461134050392446111873573923311140225023500043102320004601300004500000510000440120110003310004250228000420120110361780083500041022315073400049013740073300041070210208280004401001288439679528128561681554911414471213641132714082488112655486979911130212023000046202290004201201301340004310232000450023100045000005100004401201240980500831000448527490730000433439273082900046024513072800044010011070056733071248196100369114819610036911776439849951182819465670111002250235000431023200046013000045000005100004401201100231000460129000420110115758470734000411035120729000431195409896119000330100165922058789116239081979211001504271071461110153243714119016302290004250228000420120130134000431023200045002310004500000510000440120165768006340004210718440832000459278706310004136341163241110000440100154536465296119469813291411260826576521148313983164114025748889311301701101)

def t72 : Tr := (.lf 532474063131043214277120931000422195206293004692115062831045296605282804923940526300418879749501012310431671738531010310454651433809102604180210240474019616578612101004180293003584651543760129090313020011649415909511310004170830063030046441695808293104545999042010103004477553165310102804179635236301381410100450066416131092903362754486531213909038010018592940970103100041149487073030041850009208293104737814107293004287251907282904121338117092631042012626041454771375101431042510311310420873066156917141010043102930035202928031642550691003130200114033082226113100047338284808293104859215062830041555590628280420127300412481293082631041101613072630042608780436101030045011024041511197697011931037880390903110200117344456083131041268823094011310004166763007283104415413592092800041125322608263104411672507263004115690550826280413342420724280493021226043821752227611103104254978208810102804684246347710102604208730661752751410100413020018174767350103100041884290630300441276885082931041085256308293004533104290829290452953706283004762005800826310460960463520111131041513786164511102604248894187885013101004971349213210931031185049260312020011543470160111310004385993330829310430192584082631044299495072630041929966664811102904343959575951110260411503102404148576511691193103834842552510930037424840691203721201353177813910031194810895400014909031202001360231000411175853009293104133706630828310417211621082631044202260004343581121391110290477476758971092803324504900038010013262227073031046972000630300496883949082629048160476072131042433969477611173104282194478810103004445144153981110290415556808991010280420312606518119290390100135621934651031000438992910730310475132606303004108252062830047276853908262904140703983310103004601001208764104210310004313798507303104329668907282904654442990826290482456800082626041653487391311173104713810534810123104409465788921110310426363069511010300451466243630241310100415603930031005196329411928031029324872604714910031302001344171320910737290530000431605406280004252843207270004572334824010100004401001228933929621189182644181089182644181010267035994119564948619106011355665180930000412042543111028000420443089425001310000430130181772357701055454166031040886178861019195535981018137010571040184709663082900043380483072800045323130908270004695465107260004401001271070921235122704386658711532313086051111127441854116600962337611301717197108610300004889954163610280004463531634090001410000430130118541265363612215099937281192706326818112204521056111470059824651120136142614082900049740310628000442450649082700042301782608260004401001115656363719127792250281104245064947111368285210561124094298400111011521573108290004403979062800041048202008270004327279207260004401001486903407591132318358051010482019939115236466958101091752505611001601120230000425022800042012016012900042002270004201101275729540831000456972644082600044886209081711100004142319171791190003401001166984528912121261880159921215287008959412188880412530121024745633211218021202300004620229000420120125022800042000327000420120159113710730000411946271809290004130441770828000411694304309270004401001382280696475121043534188411211694304328312945819391831114444931475412170233023100048013000046666705100004333330590003401201250228000420003270004201201400732807300004561153830829000411694304309270004191601227161190003401001217889470303123832024543211116943043283126411725021311980274119081113021202300004620229000420120113022700044012600046667041000043333049000340110133323360730000491519040082900041366641308280004128758287092700044010012928609289431210933130260912128758286863125331738171311138527321480121002330231000480130000466667051000043333305900034012016012900042002270004201101584715220831000417836170729000410466182109260004613810645981190003401001128469702769121227621291961211694304328212167458913854126431836623911901630229000425022800042012011302270004401260004666704100004333304900034011015023709073000041218756408280004141733062700045497297942311100004401001219891917692121244544700411109804225928122956662099011664222542531130170131000480126000433330410000466670490003401101250228000420003270004201201713810534810310004485061408810300004177152958351128000446093203255500141000044013011843728130221249535960171111064626172061214576581098114958763297911101701101)

def t73 : Tr := (.lf 332729445091232041053186480912300432296199509122904307604120004450210300423965390651010290473590371015412910034619465495862139090350314020732403318171107321032831551248611312033663492129211310034402300031302001991910530832320433194851082932041654255072230041195816819921471510120464275819234882141010041122846500311930031910615000103320311151507611033103973498536093290366902900083220367450597258113140311020014789407208101222047100227071212047252102839311103204130624625061110300448081906101004375917088892129320320252059310316068954784612929038109119925111922031121859415103320332709165109321032266339572811231703290204327760123130385716743469113000314020019220016908323204409803936092932046179635908292904103461053092232042990015365251212290447521471356111222048217247956016914101004930293003768601772093310353187528409322039124386391221231003561659888923123090312020012637209073032043450125818101230041110702405611103204355866061012042760100690276014101004614360525910932031040393103916870317911192903183724757310922034971935340933203312755020833003697201027093210320630431303826439787041130003140200199429473083232041826691770929320458370383082929045274272908223204124570420234121232042041522470181212290456774980442111222046366546161349214101004509323639093310334305090109322032828043090311020017973405223004253826950810123004269773699710103004286206538211110290453668051014041557358598061293203270804922031392723801967851591203142733439185001491003340064066093320331893440732903917416404321131603859033120318476363545912300031402001501300004510340621191110320459125961212111029043236759768896139090339962564809332031665482500933103921688589093290332545816392712314038010011710160632320418626860730320463340310729300461616348709122404311419076881112220451186076354111032045906515551811102904101109728788038151012043042181415858139090328452457083290312670793386113160331365074184212314031815763466201231103218664839093000314020013741452073032048598371072930044294792067849714121204419704101204948637850833103240232203124359790093210312435979030712314031702313039010013741452073032048598371072930044294792067849614121204419704101204240232403171791683093210317179165888712314034768805311031173287491991230003901001335011844810545241063200043811340631000454531006220004749907955410100004401001299963182141113253386704111423589121411128169172241113866893377116011258190622103000310110100100131454765558110019310610587104014978966008320004510915330831000411189096109290004167116970822000440100135805107374712159326912543121021830656091266846786937111366392890441230147410083821032000422344127466112200046698230177500131200047079944181550014100004401301283197767262121264276568081215499534398612388259134141111294633063312201149658060832000442947924083100042684245073000043439348508290004401001110059151887124789057937511858958473191142947923660114232462831211101620706807320004146972550831000419480606300004142646980829000440100145647033245111986261779711293945092431131169033201020013074098110016016202320004500222000420120110023100046012900042011011190997320932000410095063209310004723655907220004128551639239121000044010015142065569541212401586363912552020134861122815704409012877487207991118021702220004333330512000466667051000043333305900034012016013200041002310004201101146815020093200041001520810931000412683209409290004517085730822000440100140586270039712469808063543122003041622051220683429143112288331563128121302620229000450022200042012016702310004401300004666670510000433333059000340120119887807109320004252556267092900045261683408220004719817484591112000440100180818005461312636409826023121439634969181235443083097112307074334426121002170222000433333051200046666705100004333330590003401201100231000460129000420110127772132911030000410015208110200015100004320436942483000159000330130124026556055912841178047170122003041622041224473957486612213307074815129016202320004630229000420120167023100044013000046666705100004333330590003401201910338648093200049073044839103100045604660520922000492983158121001310000440120137193263248412156835479502124505419462101635476741461212129236503512301501101)

def t74 : Tr := (.lf 5585005333304523320528280438832457809123304131975598091230041749915470912280443984707309103304260210300459394970732803890722407321031978043021011312036039603139511310038502303031202001107601307333304740139707282804169931366081112330433377870558111222042646372478911103304449804102204334216091483450151012041907506640496171510100426620315209333034102966541103310388626532709328031197800142103220325397053130313020017485270633330413536624082833042006964072233045192062037411122804216661045810122204164666519981110300481714451808111028046794710610100474305618309332031272078297103310343992188083220355261154209321031295475473401231103130200110266192082833041434553808282804101222804181587208071112330433190531183111231047397742962011122804331905571481112220479644396192000141010041964541233103320370012390309331032639126930932103405340934144123140317763300211701331003130200155952806333304157352207282804548017639610123304151198797610123004327011063410122804556190512130493180625681010280412095903811979141010041738420300932103399114904190123130379822980825512310032818534477611300031202001731965063333041019049072828046120522156101233042038098317101230046602122804310347461271110330465268963919111022042928682232262091510100413912148809333032342945853103310357398164009328036910307030932203120200163205380728330425208401909123304686395718710123004456212518610122804402335277510103304686395718710103004302784957341110280444594748433111014044445630890933203234195401093310312001205109322036370040208321036263289813021231103130200150130310434806052833046032043538101033042468507026811102804390292803201942349093330369133688309322031077341584991231703691337027902123130391795681091031103100200119360406303304348060528330428203122804452125676651112220422030640610710141212046032043538101033042468507030811102804667094431171110220419222317081012041205644908333036700333103875408340832203875411691861131303116227041310311031402001370550530330429409951081228042799091683911122204565915809411511412120456826820907259141012041176200633303400233003113418362093280345367360739412314031073707374611300031002001388930530330456227868644111222043738729508121204283545908081110220418023300314899806314037505005313031542130631003356276672601130003901001337217010710278800533000416959581921012000493417275861010000413549216083000340100136474747710111868345517211254626754961115291538788111957215649711601992604280004922870629210300032012010017940710623071765730110016829107447105012576651308120004279575560810000439946110083000330100111183022409559151120810093975640114382086073011927233104011189918708330004869908490831000422360585082800041424023108220004401001380773991221121788846794931217398169802912569609231711116053089203212301154883251710280004311686296491122000485958178500111200047290478223250014100004401301291619128930121334189043281214598148082212209631295141110673405979512201369989707330004845824780831000434841620730000470886480728000440100111839670908912567091811031116916495591512557465937121165563737014111011510559073300043501859408310004390420063000042892069072800044010014833787301311231365518211170037188187116246715108103193960087611001701250228000450022200042012016013300041000331000420120183715521083100045031877073000043049307708280004958114243781110000440100138324569751212523217705531124191807370112721328751581284924924563111802601330004500222000410000006100004301201100033100042502280004201201510995707330004187299134093100043027849608280004239769180822000440100116351861541712242227965877123745982670731295907670587112398184331841213026013300045002220004201201601330004100033100041000000610000430120122858997083300042987456350931000477293253082800047301275408220004401001731487889709126183460200531259749126974912292051017701124948907369841210026013300045002220004100000061000043012016013300041000331000420120130505722083300049993854208310004650945560822000417958293834012100004401001257851335589123591658766801215928879238412987876508121183087998233119016013300042502280004201201601330004100033100041000000610000430120127844807709330004101220004220305580030001412000498740281230000141000044013013860507864601219748056246012241541678466121534194464521219634282359912301501101)

def t75 : Tr := (.lf 5102360004660235000410145053436041302330004144170532360410132320450130320479140430300480503300004806685062929044980580135841210100429584751083320373730706330033562547764103100335468560121030903233953469093030316020013300490636360415003360004250235000429568139083232042700880630340483703300004253032900047874688008103404157009633910932031146849073330362212160083320340283890083300324622371682112300031302001296005063636041560336000417303330004360232320415703300004248385207293404981310062932041101692990910300416920051010042245824408336032610798808333032013290332205067611030303143388938350123000314020014706810073636045186708073436046059279208303204140381500830300426378002927812103204167257830041110300453757657109335038560621840933003147524015566013313031652953779832133000310021013790078073636044657076073436048669980634340416546580733360456246779715111030045859503760933603242124303610329035649601480480133110379403300039011018352043436041329859073435044446375808323204407927707303204921670062936045155571072900043054494720111103204618889749093320348535431126012310036368466940930303149223374389123000311020011700336000459106006343604248033400042924140633340419500906333304301303204101293304307404290004177295312310103604520210330453527458083360350121347083330348086191083300313707843295412300031402001408143507323604401300004212091282531110290413720871309336034082938073330352065453241113000360100119330690732360414992210730360446701053035044599043034043437386579101036049572664570910340434447680371010290424743279009332034402300039010011230336000424130435000429403340004201323404965915707323304952334207303604143221307303304401303204311348507303004101293204149032900043552872043211933034960043350314650304083340325273815161033203221404330032482061108800133090316525000227113030318021015750905360004366190534340457509053300049486240630360479964053033046594902020912340429682308089340323154919601030003801001342469841910783011063500045507575073200045475810630000424870532951010000440100199482131801022598344996111842063964101373540694811876354594110601389066907320004859390530000430187860729000464629910730003401001966011588510124501392881116157478541013750253281012155921551050110952474083600046455047073500041121890073400043365210633000440100110768663344113504791720251225820188833113590048397311820131575161130181942107604113200049940575730930000416913901051029000417736780872812300034013015412448337102622147443321244341952182111590492116011542132211251120138093370736000426379610735000433469806330004124539407300004401001107103227161112189877690912105518432331119926304588111948149886611101157992207360004939154063500043165505340004138816063300044010014442106346105055751772311375661559910101295133910106116733121100160163023600046202340004201301500235000462022900042012011380479508360004353100090835000436680760734000450932181082900044010011629829784711244175344443912141240037013121173784464891216977626596212180260134000462022900042012016013600045002350004201201637686540832000453194380730000460669288908111000047960583708300034010012426771556301232539827130812141240037012122064495839441213325595696512170263023600046202340004201301250235000431023200046013000045000005100004401201606412407360004165333140835000441995360734000450932181082900044010011629829784711219405198067712661332570231113438516310712143480007014121402301340004310232000450000051000044000330003401201601360004500235000420120117729530791036000410703803427113300041536801956211300004967523493360123000340130134252170966812567344985351124188087334012245888313000121784314192071213023013400043102320004500000510000440003300034012015002350004620229000420120114249710083600046047021808350004467862307340004312014207330004401001998445540381145599070673512241880873341121497159313791220336861726612901601360004620229000420120125023500043102320004601300004500000510000440120161858196083200043789950073000045511628859101000043010012204651543611208969483352121102325771811716624514941151826860051113016013300041202300004800033000330120150023500046202290004201201509833710832000495275006300004355287200829000420656151109300034010011136919053851216314678837812516403776641115244007760112577873871111201701101)

def t76 : Tr := (.lf 23225053636041000333330417703330004338970530360462440430340414020430000440129330498438052828043210042800041683912073360372683053340376807906333037944105312032088804280930303117540530003150200111334706343604170987063400049548040633360462975380733330410087010730340425751778082836042476650628280417700412330419025946207111033046232225770933303828822781093300321955498831032803304934947019713300031302101234033600047013500044372510634340441694806333604326033300042609659073033041013030044013000043012936042012930048675781308292904303045407283604224418062830042660092208282904102030313093330386151268083300330132903594274870832803277542107811123000319020016802350004329759063336042266905303404133672307303304290704300004201293004104790529000425689860728360452286500728300429840428000480803123004118099205093300392330227083290351145985878412309031580558983171230003150200186757806333304874503063033041480420628330490112300443021033049011030041110500000933303111936322093300318949331083280315561662095212300031002001466735063030046298601072934045131762508292904256898607283604105095050828290468303103004342412210833003200605655093280389450002858113000390100110072306343604348033400045710780633360449603330004655141063033041012936043218692072933044012930043162360628360450760428000445103123604130212300413021030044402933032177916108336035807293208330038035032277841230903163013217133123000318020013949060633340431833910729330412733560728330428689801083300358220904109329037354553808328034402618491103030370100164842906333404659349063030043183391072933041273356072833048786010628300418593510733603185935507333034013120340130003901001860235000454803340004218986063334043013035048610890630300412133870729300422055052900044751210628300411520428000418593290733403701330031468886518103000312020018602350004548033400042189860633340430130350486108906303004121338707293004220550529000447512106283004115204280004185932907334037013300314688865181030003120200134119139901015186706360004237416063500046987160633000442235006300004401001223588992141148597283721094966260909675759813010493855355110601179311307300004375501480829000450614330728000427516365609300034010011201604741811240491467223116879091392611286898009441186369731341030187860083309360004131869717510340004202818483810330004301301649019148181128115226654110014219830960711244856215092019296750635000434443550730000422372391082900041900482072800044010017159164981111152038562491137186984171055109680014113189459434101012901750635000464541806300004921106307290004788225062800044010012947540311911630579937910116069874310103266830201148491374821000150160134000425022800042012015002350004620229000420120113881250083300041399204008300004236866707280004301001444200001630121894933343511001223872644056127798887961111180260134000463022900042012015002350004250228000420120120482960734000441883730082900044182919908280004301001134027937195123346335920631200165545484613111056002657161217026202360004630233000480000430003301301500235000425022800042012011611566073400041127461008290004505976907280004301001360787511191140478153675110015157010782111561206231441113026013400046302290004201201620236000462023300041250330000430130133506984083500041866941073400048210820108290004725420062800044010012627462419051258033578691013402793719512597421267451112097388304612100262023600046302330004800004300033013015002350004620229000420120110264707083600041048224808300004514990800829000430100116479705582912328470619564120011677159713401261789447201119016202290004250228000420120162023600046202330004125033000043013011859349073500045093426073300041613921073000043010011629896218561200174373968311025822740814112130691901911301601101)

def t77 : Tr := (.lf 41035852209350004147744063333044016001073232047546705303404354364063033044013000042606269908292904517512062835041195300628280447949205309173504864759624310123504960658034910103504648998511287013101004130210123923957901035000415014661083035041513560630300411917588082933041166251072930044638745653311163504177725305961193503701001692511668310350004228152407333504518491807303504116625063034041013032043260330000411917588082933042500142608293004197404290004152576907283504149338907283404679032800041791041010041302001260676207353504126904350004329684063334041402330004186904320004991848907303504407903063030041303043000049094881072935041191758808293304201293004407903062834042530521843811163504238756051721193503533404910031502001300002525710350004974992063334043379069073035044818460630340432901406303204119175880829330443411052834041607820072833044554835072828041829203991101635041052845523101228043155174509811935031202001709740534340420023300042060331000417590430000449565952082935041448220072934043806788008293204291838107283504648693062834049860328000411815696113119290311020013444569973103500044050334000436892550733350489637960732330422550431000433156680730350423599706303404937940530330446896806303204301293004156304290004947987707283204430032800045213523347101035043775950688101030049341157775101029041602001802024688710350004110230000465155530728350420395140728320450319976041016350436888124441012350445903122804326322268810102804801001397434293861135000428478926083435044079031608323504113370420830300420395142082832041163159508283004103141421810103404326322273281110280480110127423779131035000426965370734350472503340004501330004460600063234041953043100041013032041058026073030045381330628300412703280004405853095091034041102001301494748910350004269653707343504725033400045013300044606000632340419530431000410130320410580260730300453813306283004127032800044058530950910340411020013382525242105626540635000421855220732000415589306300004170899787810100004401001683599151410104116660341156686115481059122810981054353708371060127256958083500041012010010011090278304100013232674990940118444060735000439766850730000462899970729000481471650728000440100120127990417116517731779111737762488810636269522721167123063841030122674084381034000411631594344113200048251296540001210000430130133005186161038871361208111650259308107090681070311144415888141120146391413083100043826252073000044058531072900044438156072800044010011298729932311355052509851192782826885116122002999411231286278541110113576316083100048059720630000416675490729000418318690728000440100153361566111014654948441112715263234311128955557241198732971321000160160134000425022800042012011002310004601290004201101584353607300004720512307290004588921081041190003301001140840610815121177842162081200193496575456111059331126011180260134000462022900042012011000331000425022800042012019920580630000494171613082900043852646072800043010013013491626571230821164107110011587292971611654128314801117026013400042502280004201201310232000450023100046013000045000005100004401201146668710833000477095370730000418219340082800043010014693398744781214575471943312001123352588590127113962784511140225023500043013400043102320004500000510000440120110003310004250228000420120189643170733000445263000730000415167803082800043010012868581426241212134242112712001724207958381118780203715111302601340004620229000420120131023200045002310004601300004500000510000440120139682320735000411355820734000411815696082900043852646072800044010013781022701711308211641071115872929716113633863400711387662443101110022502350004301340004310232000450000051000044012011002310004601290004201101521352307350004257540960832000471843680730000429891703514119000340100159783407029111421965145141220854093388111149498881601232624074755119016202290004250228000420120131023200045002310004601300004500000510000440120160542406340004163161140832000420100100152211563724110011937356141511365369749210301701101)

def t78 : Tr := (.lf 6658305333304421719063234046327789073232044155933072929041983190628280420122340476253835081234044250591332370131010044041696061103150318810796974012310031413043759891230903204144744010303031049495525011300031302101131528062934041830131180912340435886320809934033470005910038700714073290386070395944113110310941309992612300037010011418307072234042231567532101034044508623073220321412782177412317034367029068411312032186364409801231003105243554452123000370100126533053434041441782072934046602123304973789147010122804374219457766513121204135160905099340391215940733403137213122093320358003976283113140317206171026312309031408830622541230003110200114023434041486043200042290331340430129340413771052900041012834043072509808282904423357700828280484317010722340433223052200044050447504111123304101890404133121228043520333203705451780832203229960582277213309031323366325367133000316021013897805343404129033400041802320004101604310004360142400829320411803290004101223404342230230112913121204837539629810102904301334033013330329419578509329038405526073280311344881435312311031275515431691230003150200129526006323404734057207283204293622863910103304141031028048620410610100427727259609934031087498208334033719404708328032623067247701231003129056862586123000310020017009990634340431452768082933045526926408283204113031534041702102804266039340345834304191032903254364654210328031455205316034524403619141230003100210116002206343404680234000410132340455930052934041215042900048490930628340419135140728320464022800043012234043061622535101028041120215650932903121161632579123170380530341473113160335003300031402001171459907343404120234000480790053334046013133043145276808293304611987907283404575604103104357275942210329036998450786811316034451727658941231203460500530903111975286310303031202101171460063434042060334000452023300049567570632330423803320004233033100041699898072832041012234041012232041216691105511123204935250324091229041413791908121204229031034044619000610100459070480733403129946900833303117033310330132903606928140832803101303032002001340569666810941940534000422670820732000426134789571010000429572717083000340100110453915828111248161980211126201370881182411674041089080648631060140493476609320004299418909410290004201301958140510310129579125210001001117552148610501297721807340004179586591093300042013015746770920100010019527097608761854049094011959710634000436571360731000413121206290004922076007280004401001419878701097376608024911731427284710627106629610260767290361130114518205251032000411724973711001312000421499472900111000043012018599789160946888246246112387993687811230199579651170212546211020113716790734000446763053300043943048073100044895903072800044010011496408770103916722383111788609505110438937402101193595825209101250443063400041046492073100046540570629000421735780728000440100120929832951017388624343112092983295108014161302103564765390100017012502280004500222000420120110023100046012900042011016404430634000425280060733000476250650731000476250651881010000440100111139646859212152501303761100135744302122111294247988101802620229000450022200042012011000331000425022800042012011052135073400041889674508320004107587990831000430350643082900044010019712205715111604695839641121517598987113366831559811314285656061117022502280004500222000420120130134000431023200045002310004500000510000440120116863170734000434811400733000416934308082800041570891760930003401001111396468592121354744635071239272294030115396215397411102476944311114023013200045000041200045000041000043011011000331000425022800042012017496880634000411623140733000411744915082800042623067320930003401001371940459281193959319905116557668291611239900137701164238676909130262022900045002220004201201301340004310232000450023100045000005100004401201105213490832000411710230722000424459222987111200041340063418311100004401001536025367321160469583964117571971434011268012683671114324860809111002301320004500004120004500004100004301101100231000460129000420110188504106340004232462807330004283826370831000428382636989111000044010011879186398101256765273978110018508659671211356780456211190162022900042502280004201201301340004310232000450023100045000005100004401201183013063400041530811308320004340295188093000330100100148985961314118507379692611585641978210275006898551130160134000460133000480003300033012011002310004601290004201101357388880834000450324428134112900045851418276811300033013011610381700291200114628545692111143644408101818036611211201601340004620232000480003300033012011000331000425022800042012011231260508103400041530811291103300042719837095102800043013014898596131411217586967611100139400336266111415633834511101901101)

def t79 : Tr := (.lf 512655397093100046676870628310460783052828046169505223004355838062229045977679390917310417340307351012310430246096961010310413363109109103004220210240470583574788112101004520292203568170076401129090313020017899819481103100048213500208293104371298707222204615528388010102804232368305241110220419931395412993141010046194071038109310346897401086491390903801001138224461471131000442821080730310413485189082931043297473072829041442891908222904171946380822220458621751309143104211038296384121410100440405019774119310346029280321854919422119220313662206910031202001375987612410310004109843188092931041536558072230041453221401101230042546133720910220420751045974119310313860491503701001100425673211131000410938350728300433046542209280004558268507243104139567107242804297967009710123004211038294661110310434169139109103004248461493610102804211038296514291410100410020013287318665103100041453170630310484108300082931045510660308292904520660207283104789026062829045055905508222904256738607222804517901807222204222762645131111310455169332081122042019280361480059100313020011345048204411310004256967107303104345897470829310415071620722300430143220381010300417294873732111029041200310240452995798694119310344370442463119220359210720791203900080015355113910031141834962966714909031202001167036041093100041450335073031044013000041060868410929310410731070082831043222003792911102904768069450110928033115049000380100110968159082930041034939508283104352650062731044538323008223104378300522280496945240722220481027740721310417632516209103104402438320151110290416526700821010280466443121941010220415296895089300314039097940119290332135843713681390903140200136789629111031000476422430729300463083106222804233066552821112220447167607741010220450100137928672091031000476422440729300425861370728290455741806223104116533270822220438192081082131041170317310441257341401111231047038702147101022044643886532603131010041031433540911928035760392203928777305971813910031302001344443125710328529062800047237677072700042192210622000456040037741010000440100122416015096118579773066103970330064101033112301411799778165110601588197006093100041210356427102800045442934720922000418870030945001310000440130175480123781059088452251049504002001015968323001018293576811040110394600730000480978440082900041708487072800044590122808270004401001259131007695121366789414511459012279351116631353932115797991467811301992197409510280004288636342641122000444982533111500141000043013011799301324461210589273464118996506622211254894708331142219067249112012323737073000043646492308290004548360062800045604682608270004401001116687753577124386877077105604682649511371797890161127625382262111012991680630000415078133082900042231820628000415453133082700044010014825002625511178545897110154531325631147866938301012233585372110016012502280004500222000420120160129000420022700042011015028893073000041488716008270004496512391591110000414887159959119000340100116883063671612129076798236128441531835811179764761854128008416409911180262022900045002220004201201250228000420003270004201201115317171092900041212108408280004445525290827000424330659082200044010013690149477431296968675839114455252913511973226355911112080408920412170233023100043302220004666670510000433333059000340120125022800042000327000420120153088916082900044455252908270004278127570822000420419150024119000340100121072283229512408383000481144552529135111112510283051288848230158111302620229000450022200042012014013000041330327000466667051000043333305900034012018817056508290004121210840828000455315858082700041041320508220004401001282145808687129696867583911553158578191141652818021111097645532301210023302310004330222000466667051000043333305900034012016012900042002270004201101216339740831000412456894083000046422909780910000463211428574119000340100112385369323912127707439104124455252913411200594890648125403316359711901630229000425022800042012014013000041330327000466667051000043333305900034012011203874108280004744025507270004199308710822000451552060685111000044010012062082427421267941919161095663866708112338063637011576529543431130170131000410130000433330410000466670490003401101250228000420003270004201201306526061110310004175404123421128000416975474784112200044283596732300014100004401301171343869292125465136408911918024558681117770035510114346974472711101701101)

def t80 : Tr := (.lf 26501720729290432592860726290430122260418438371321012260447021029042390465704704139090319793025083290340596580732803173996500832203247245577910317033820549430930303110200173176949082626046573714072229041015291896791292903106782153938581491203187760396110326037543551108325036720136410932403389851193298123000380100113347052529041334652808152904601152604728720288210122904101502496548129290312779605041119280337303927031884839734561292603338258644093290383292234083280387965967309326032613461337681231003882971956451130003130200197468110726290463780806262604113031026041334782021861292903201928035102460470992603801604910031417056919103260327912364609325037967664710932403161076592481130003110200123328080728280417620289082529042972110625260443095610722290475110058850111229046746699005111122604636523413381192903443977921421192603521668921547491490903224373595093250331381654509324033346359676103000312020011451090008292904111144160828290440436642570111229044577711589811122604343452629410925037896291551785514912032126457410932603425292060832503850582950832403639780569001130003100200117265782082929041175625510926290432021226041199041029043202102604722281701951192903300250633121192803833258024891192603144057069130342272247083280311781180151032603261346124942123100371023030328571973303113000314020015082890072829045464750626290416183860725290421750412260421750410260427716031811092803241773807912035145978980932703193337601410326031339270760932403257298948955123100313898200693113000312020015082890072829045464790626290417336257809262604130226000416183860725290427716030121092803483784572093290338702765709324038241988764911300039010011067694508262804100185629092626041118002608222904358031326049878823710912290415806117937931391203191580857093240318912435109322031979033039811231703901001106769450826280410018562909262604111800260822290435803132604987882371091229041580611793793139120338070520809324033870276551731231703433033000390100134774905611081019820729000410940580726000463470059521090003700197207300034010011323232925411126940119041117504930961017504930961039420825531060134042383609300031011010010018510595912100012519136371104013889097072800047159245208260004405402207250004301001324321795451131112774277110011145479234721297090392651030155476025026111200041010010010011109520500521211095205005312200220144683540728000496756914082700044007425208260004447201107250004401001357760846031135746835317119675691436711641188026901125439046144111011885015072800043056411508270004116857180826000418201080725000440100114560866433111508011905111305641151971118697148350111003753136411001601250228000450022200042012012000327000425022500042012015402714608290004674669900826000478454136182119000330100115978593478111569082723641200110794718408212152289884951118022502250004500222000420120125022800042000327000420120114366153082900044628736208260004793711121121190003301001112770535485121587422242241200174059779308117779901898101702250228000450022200042012011250329000412503260004100000069000330120110652250006612290004223729564391128000467466990051112600043013013408720002101217898365151112001107947184082124905899774511140212503290004100000069000380003300033012012502280004200032700042012018543825008290004300250630828000483325803082600042613461340930003401001273402398402122402005070731265336533442111333212840341243277008067111302250225000450022200042012011250329000412503260004100000069000330120117803189082900044171275408270004457771160826000479371112112119000340100110177201834312158742224224124171275435511732433854361168791825291010021250329000410000006900038000330003301201200032700042502250004201201172496640829000410477428109260004989641285661190003301001142729331519121979282571321200116763885035812403738242691190125022800042502250004201201125032900041250326000410000006900033012011340255108290004193513829092700042341662408220004110864120461190003401001207153387661122172824092111935138287311293666494725118872178271611301701101)

def t81 : Tr := (.lf 3699060629290415171406282804489873062628043549705212104556713712152121212041921985708326033240510940103150376691598121030903158207282093030355240517451030003100200153724720726280420369508082626041916594108212104352764510091026041736019527911102104846540510130417175646509326032799460130932103673033140326036098440512310038151336888611300031102001188235907262604434004907212804179031728042257180470913280443946059472111229043821847071212042863493857101026043652613630490014101004336988580093210336343317248113170315013836922113160385879783595113140332876796556113000313020011500281908262804101102604182031000049368337284011316032043086520811315035343241214411309037923975800930303103235579093000380100113123569082126041995490208212104263031226042630310260416571234569111021048133605101304209977100093260331927842809321037234510008711314032651397552991231003128390440910300031102001501280004108404270004186671062628046800326000491622306222904180032100041012026044202200004689236049510122904174889292135781412120422057744761010290498023290320023280315023260347788460732003291404313031602001872627062828041012626042012228045160892072126041673147214101228048726272254101029043370600610170441287069083290349588848033113160326980431403157228482163123090312741800911113000312020011237827208212904151703207212804101212604170217280438168622401013280435021029041011026045301964508329032113701710932003529033170310821230178512300031102001735601062828043012228041463708072129041911799725101228047586304302101222044428594042101029042081217158070131012049098043270347076279083220342282155083210321775170731703832259404410313031202001648597007212904136894907212804501212704525438717910122904870418795610122804284131972091226041202102904617404100832903253355620832003827928663921131703129804300031102001101262904410695607262604103380307212804328206080410172804200600321110132804546350510170428557572505031310120420749435083210310502594722112317032102761338011311032085030673611300031102001358698591610125408607280004567041507270004143888407260004409454884410100004401001163781953781118221783706112518683094101049131190611803930973710601431829307290004112156607280004453011607270004970239062600044010011381853757511897252624010453011566510155238237210165271427610501152613443093000310110100100138153360681000111293394571040118020210729000445931071531017000437763363771013000459512160083000340100157664665931033477774121112273055790918372428615112450909612211301896984290829000450299156082800046545695722001212000449600874121030003401201287034973510402393246810254916099741113091391445113948308301102011784848670929000456826394501017000486473613845012130004101300034012015711515759103481675111711345894455371122730557909182186968761110155376406290004561080441091700044737800318101300046500348073000340100117720449751021195523041111732611431511224432176710103843449381100170150003170004101001601290004200227000420110136172550082700042624713808260004399098040821000433142469087111000044010012922090910001266284938174113011238845611108280359262126016578223511180262022900045002220004201201500031300041010011972400628000414659460722000413170728617111200044318199868101000044010011727279947211102143211481134977856970112356884307311968934235610170212022800045000005120004500000510000430120150003130004101001164663440829000434905090728000433463010722000430100152692299603112792407121411001133852047011121387827886111302620229000450022200042012011302280004100032700046302260004500000510000440120139448006280004676986062200041966419627211120004352923916210100004401001141169566481110214321148114638687086811349778569711157055198861010021202280004500000512000450000051000043012016012900042002270004201101174525450829000430960290728000428523050722000430100155848142429112476822839011001114092182951116261669954119016012900045000041300048002300033011011302280004100032700046302260004500000510000440120145981530722000494276830721000420611959811017000438236113571013000440100137710732096112353922935111152944454271126637394047112484584247811301130226000450121000480023000330110160129000420022700042011011297194108290004273789707280004176481680826000430100141510210829112190317850011001282370690321133056826461020125022800041250326000480003300033012015000313000410100171306340726000441352110721000421152256300111300043402545450930003401001165408431281184609025203114546111560911409013898111600595643411101801101)

def t82 : Tr := (.lf 20893106292904104393062828044012226042365807977101226045357705325031232259073200311834343391031703579153682611131203268009855093030390100143715280728290427525270082629045209064408262604966884966091529046228012400912280428400252183111029045731875730932903184924972093280356900211841032603101862228835913300031002001367089210829290426638602082829041512137800926290454249942082628041555918750926260414888336209132804155031029043110310260461862383409329031104388210932803213454118410326034236639467611315031560330003130200112141138082829041556999706101726042013290311604712909328031694655730932703622744645093260313340431403701001744786826410290004152946062829047779593808262904971164450710260004293671371491115290416311587709328039957880040932603535830094001131503577910877441130003901001271229270825260459799052525049246998950925000427061910722280431343962082226041095482332011162804939995172610102504601149003262613900032143320530932703182968121093220310020011772939508292904132764590828290471054422082629043139986408262804476514916710132804761564513310122504562019061214045279987970932903110438819093280322189180591032603566604310032702303031202001360226000429540710725290411816280725280410112290410110260418005533831032903818384522093280358302580151032603172033000390100176273940726280415373849009262604295407107252904118162807252804915828320910122904339031026042035554628103290384352835709328032846612283103260335118244575412300031002001101647846092626043012229041817825193411122904223258798210122804581703900832503512690360093220335721407712113170333236053160380100110164784609262604301222904181782519341112290422325879821012280458170390083250351269036009322033572140771211317033323605316038010013516539706105992532072900041930197072800044857629072600049617278208300034010011917610182411154415793301124043195622117772206998101324804799911601102832228810300031011010010012570805720411001760958491310501102832228810300031011010010012570805720411001760958491310401564842080826000477066880725000431429794131013000450287671083000340100161653502163111257191765511001903747329961131465987571030145791414409290004610191534150121700043699248615600131200045360194704411300034012011465325259211244076613671120798983992212983926336791129540540323112011281725990927000440659138082600043635652072500042232587774101300044010012908521379911893035109710137102950201126505462121611311180520361110175620920082700041258693108260004148334607250004910895812091300044010011186676723111364358324910792645037051120139090162112150474645011001701500031700041010012000327000425022500042012015873427408290004237384230828000412447350009260004107166019093000340100118794967775612189907381606122679150470011199157600796127591185838311180225022500045002220004201201500031300041010013487584908290004266992290828000426791505082700045957392408260004401001111602717372122135938339741226791504701119531827919811214417575251117026202290004250228000480003300033012015000313000410100116841109082900041255994570926000419060596875111300042825363210930003401001538915489261176242387501115608307363102009591317141240179476197111302250225000450022200042012016302290004250228000412503260004301201464017720829000426699229082800046268792408260004747209317093000340100114848567032612213593833974121868023292741210030067825612134946233583121002620229000425022800048000330003301201200032700042502250004201201283670320829000414505891082800041517653020926000422433229083000340100190774501880111160471287301256083073621024282448372612855280192751190125022500045000005130004800033000330120163022900042502280004125032600043012011181628208290004843528357092700041666900608220004301001378121025141100184352835748312666760249271127807065500012301601101)

def t83 : Tr := (.lf 400270528280412309733082727043461460624270442293052228043375849072227049207300622260432769196909162704370210260431021024042715527381741210100422130764709927032315602490992603153802078051129090313020014042566480511270004219027916092627042460322230411431690722220426304309082127048819125541101026043480277420001291003701001107615810827280440437666966112700041792265510926270411023907082626042292385908212704840820050710102704838409086410102604167031015042702100004657276675910928031302926031002921033480277323281291003130200180932860727280443429735698112700041343323890926270463521310725270411022223044204100254101427049254160219101026043286383381109280365727667521092203183240591203134935612655001491003110200111503206282804213393501510280004164018670827280479768504341027000479531530726280415481610082527041705662708222604459077062225043824909229811142704157190464121110280487006932081025041102001115811224092727042170913103711270004194166250826280417839783082526044398352308242704296565690822260421523415082127047601326221101727041401096802101726049296286608667131010042237064717109280383456631061092103811146216686213900031302001760729407272804263382960931127000425349204009262704348392907222804195938750822260471203222304368645830821270439187749984111026045412498559101024044546726354184131000043697232376311926032122659622844414910031202001608621307272804266097564111127000424832800109262704602243807252704311177062228044270310260421021021049060392603801001140227000458139880724270431117706222804270023520822220458139880721270411703102604601001103892807262804201262604255488540822220429069939541010220427029220350100110389280726280420126260425548854082222042906993954101022042702922035010013321181685102659970626000425502107409230004241358202410100004121967372110900034010017214980652107266511490102732574310952527597421029530342191060122483020728000459880985082600042232358072500043010011785886300111179864145811100195809576148118310051589103013521624420927000427002351661022000420120100100135216244181010800940664712309753450141120111423200728000460238394082600041453497072500042906993940923000440100111627975765119138558125105813987883109638143088211169826961671110147136506280004158442150826000459157306250004118314653092300044010014732586137103770923995102366293069102535074334411278773359710001501250228000450022200042012012502250004100000523000420120114874427082800044522776508260004431200572310230004487096502610100004401001194838601041110925348401112764981844071182106354276113560017484011180225022500045002220004201201250228000410000052300042012011143436062102300049420730622000449683452823111000043850284637109000340100119103324202012107067474920127649818440611955986138241153175925403111702250228000450022200042012014012600046670323000466670410000433330490003401101344572500827000443325650726000423824552340111000043721111914511900034010012087597107211122071342970128210635427611545812080281144045796751111402701270004301220004666704100004333304900034011012502280004100000523000420120145551480728000488223625082600047818993200923000450272185653111000044010012010887426121264103186694118490638491411241702171072121219580911091213022502250004500222000420120140126000466703230004666704100004333304900034011015182152708270004368733530826000410897296499111000044228841321911900034010014098764044511106371419436127361611983211807919574741143816841877111002701270004301220004666704100004333304900034011012502250004100000523000420120114416945082800041486993108260004106132980825000442453192461023000440100184906384915111153355616811284906384915112379188947211774497555181190125022800042502250004201201401260004667032300046667041000043333049000340110158139878809230004581398807220004201001001001116279757651123255951529111757550707811301701101)

def t84 : Tr := (.lf 2132300628280440792506272804167852610827270490127000468169906262804123120507262704664840525270437021226043802102604750292603100200185515021082728041121651886041227000426752435082628043547549550926270413741683309212704193096590821220410655411011013280440307787182111027042179872832811102604444311548281110210422389822779046141013041102001844197229201127000433463368509262704648555207252504165789160822260412883981082128049816844308212704380393440821260422797664761014270490612377821013280443114700396111327049543041226046173988681511102604184889484288101410100413020018665490508272804446175075771127000439235321609262704864767390826260417662819009212704104986407212204666299670710132804510284856091322048010011352705880926270417772462409212704338176860821260444431155082121041208517322111132704302129330510132104174630670097113130004444960512260426323600712230490100179244732082728042822941937211270004130993410826280447241746509262704374702380826260412743906252804299761907222504181531592092127041254057874611142704666299670910132804100200145595322409232704174439780822270428271190721280413154019082127043463099072122041012022042110314270433869294051013280413372194738111322048978960670910250472423051013041102001490227000437762126082527048351370621280430355759082027047305044320910280446881531871092103601001216993580827280443028629311027000486953353082627042724840908262604568494100821270430576700721260495083206212504292201769110142704263045874501113260411711601581013210473050442281612131304110200113293041082728043876681208252704151527956491123270478060420722280443795036082227044528430622250431020540721280426193230721260448947402392111427041835210610230488482376909921031102001101272804385941507262604137104232604572730107222804399188090822270425340417270488499386791013260412350126451010220415021000049010013703833195104909970628000428741550726000438293353709230004382922994110100004401001153169197641111586435072112108490612257108370116291831575106015185910626000443299906250004454068291092300042462607417109000340100183892068851049252148341090813658171082974549209330486822010501334805142092700041012010010013348051418100019977193030940121279607709270004136192807220004428507062100042202117356811130004401001171402691010880846942731112471138247012544771312510778364259910301342042160210280004435974541410220004882299216400013900033013011764598432911450093571401100117438981659115120438600920158995888541027000461750632309250004156120846995001413000430130149400505811062448338799115654874994511001303071355521110125132507309250004473459378001123000487742132009220004640898809250013130004401301201060058710256359523711126582871127113509685281101448497826611001701200227000450122000450000413000430110125022500041000005230004201201676353710826000488862310082100046042586611101300043010013554492386281224170346443112417034644311108216594130123296571157711180225022500045002220004201201500031300041010015467234508270004392052070826000456940970721000419938375522111300044010012277638611011797535020911125081157493116272833040211303896901361117021202280004100032700042502220004500000510000440120150003130004101001245501800827000466860977082600042102512072100041354771769111130004401001841004903210541908707651129640690445111069775628941291271170121013022502250004500222000420120112022800046202260004500004230004500000510000440120133568060728000415760282011112300041199047408220004301001001268544452261131520564022512479618956491111616318248812100212022800041000327000425022200045000005100004401201250225000410000052300042012011909294072800042508115708270004872199007220004718316853810900034010011436633707711296406904441125081157492113488796161711972430388010901200032700042502250004500000513000430120112022800046202260004500004230004500000510000440120146320733731023000487194910722000438033290721000414610087821013000440100115213317040115844035129109848550259911348779633151151817621818113012002270004130226000450121000430110125022500041000005230004201201620410807280004159421400826000412471138247112300041769647429109000340100135392948591053172162188112494227649411225507423538116645597572411201701101)

def t85 : Tr := (.lf 3011822045084525408121804201924039722376770992203173104916031590554161016139120315490345932051390903111921410832203150761859571131203850033000310020012724848808252504168424916510122004129770411220079151213043873774333600014111204677870972391192503134821074435511492303256234232752129200349610711968119180381337494162868149100345446998441031803250746596938513310031048027145011303031084354972309133000313020013230465408252504167030307182504922104634891112180456618772146697141213041882416090791292503967392400841191803238244412430000159090347755404109325032309576810932203905900354347123120316344478192771330903110200122192323082525042483645430918250441142439909181804194866216588671412120425021025045170556541109250325601428248312918038744836929450014913031254510108325039447857808320031504023827103180337452276561812310033584612041103030313020013824225508242504288697000818220410975536220111225043447106434411121804278283597261192503461558831621191803138366346650969159090362251180782503500798830832503275768346062123090310020016135651875101625048364243273101425046854006708611121804519708902310925035360049230313488358949112920031562423464181291803200065745491761491303630696152093250389773593309318038880331003114501709881130303120200130122250434827561451017250479928515651016250418004004184111125043202324035402322031731227304151231703482160815304123160322638956523612313039010011250312250493599033161091803248134823510325034836954824103180318160431003492357814200813309033094263863911303037010019717901597102500042454810408181804290956489631118000475447419551015180424913743061051313000461123469321012250413321197421032403246864438301123230320830734761031803246864438300813310033531463921581230003110200119021822041793647648511122504141896012181112180423648259617998149120394592888440113170319239058528812316033190705300037010011902182204179364764851112250414189601218111218041182411091211922034654805917034654805916034654805915033741490808912032869834737281231603319070530003100200140425721991011047483082500043174114508180004160932540010900033935182308300034010018516121652011321865080010983795566410634822898521133647068757116011441536069109000310100128830721391028830721381000100120025011453360199109000310100129067203991029067203981000100120024011314735908180004409590814710140004654080387510130004210410230810300034010011638363258911261632155031148347872896812262947171081112733332239512301613702599092200041432395023001213000420120100157295800931057295800931024548103969111014330289211201847700194710140004236465501510130004709481968310110004301001480976471551123648259427115755626721511141896393691135872953310111011420714291101400043684128120913000455289553681011000430100116740767901111253156198511182144191491111057910739111464161936011001701500031200045000311000450003900033010015000313000410100117672830609250004499451066091800049977193606511900031431271374103000340100112142825722741319954387213012357817843606129989021313841252941407338312170250003170004101001501250004100218000410000059000330110192210463081800041076217781101400046918317326711130004848381912093000340100143048711251027673269307112689420862931118442092697812436244055481114025000312000450003110004500039000330100150125000410021800041000005900033011011028640478641225000468540044620111800042746686746540001590003254955205527213300034013012735750336021254933734930812637388013818121370800892401236728719033712100250125000410000059000380023000330110150003140004101001459024522381112000411791844757312110004180403816781190003123348832093000340100127191765850312199756131791121131947826191232764179962312240062421046129015000314000450003130004160230003301001501250004100218000410000059000330110164161048348112300041936887208220004201001001001128322096696113774754866731141261454164412301501101)

def t86 : Tr := (.lf 2129827042011232304157410782041123000483595051822043160277136111172304256716748261116230415021618046213247878101523047660120932511131304493264420740121010048240391003774773878810909031102001128046010095213230004537737707222204874196328092123044852410143101823046484519615101018048302101504937556207133713910031060539364250135230380100111591186687461323000450439265409212304375564097010202304414403465510182304359347707181804801142304830210150424703100004626291954099210364083768541091803874927011190413910039290390903120200121561095068141323000426951016051020230443365640718180460114230410841409281013220411523517984111018041110310100431314597609921039375562065889139100383605589088230310020011259975840386132300041593202294102100044535051798101823041539016408182204493110618510172104441508186010162104193684219127121523046931236150101321043046438262311131804885154576827313101304545398068210315074218546727145130312020011118217235639132300042012123041646417712101823042387368071822046914703530911215230424771551089111418042589205141404160210220414239049853119220380564613521092103177343110963129120383994171355651390003937556207739613509031302001974008422801122300042041129171102123042370721208212204202890907212104227375135310202304491692720810182304347533510818220424923582898512142304195031322046950670271011101804249235828984513101504120919672765913100004140596724381831491003261270590903140200112046023867291323000414766020611020230411507307861018230437021800042790350272108230350100113997020221022230417825721082222043312041623041656041423043247092724101322045010011051187708222204152583460818180450432832509131804699850668310102204101102104575031013041402923031019210380100110511877082222041525834608181804504328325091318046998506683101022041011021045750310130414029230310192103801001330865052910296803540819000428841880718000437256784211010000418706563001090003401001111614010861111192669442113126835608132197336161160821317011060142525881081800041011010010010018505176204102389954495105014252588108180004101101001001001850517620410238995449510401213347616610230004197506670818000469758756791014000436915051541013000440100127903502717111476602061511001395013346041175707267981030117825717111022000432470891870012130004201201001129883567491112988356749117130286844711276354788881120113997013371023000421654421081800046998506687101400043751417500101300044010012799402674911150056700011115005670001114330884169811338759016810101569678444092300044218320622000428483922221014000415346440121013000440100111393568887116138576047106138576047101687329193106997201548100017011000042300045012200045000041300043011015000314000410100151393470721000415842890209190004283995970818000459742055641010000440100144454210426111194841112811276588143091168747605086111178219298211180210000423000450122000450000414000430110150003130004101001989207307220004212716461091900044041896479811100004134721218191190003401001134731615556121077821732341227658814308114126963701211149493796331117021000042300045012200045000041300043011015302190004301180004666704100004333304900034011013804522202102300041170406071800042960991932511100004182416093051190003401001819564586881195703057260111353102826961261560650756117901505596111140233303230004301220004666704100004333304900034011015000313000410100111253624082100044171985508190004695067030818000419044389044111000044010011211920525201238088778088112765881430811177102185016127247459947111130210000423000450122000450000414000430110153021900043011800046667041000043333049000340110133504261221023000477173730722000420209482399111000042430604215211900034010013222584529211890310491021110742748724212954947365210410019180731110023330323000430122000466670410000433330490003401101500031400041010012778707194102300043510960008180004501713747810140004157911020671113000440100120068549913116316440827111276588143091170219199282112789334062811901200032300045000314000450003130004301001530219000430118000466670410000433330490003401101139970130822000410100100100100155988053497112776185896811301701101)

def t87 : Tr := (.lf 630224000442110423000442105051000048421105900033370320003501301001)

def t88 : Tr := (.lf 52181052828041589887072229042654250622240420892991381012290418817566421312120004419455790091022041061762587962131012041104394282255131010041756413675109220319272071959712912031939666624001291003780353447915129090313485187420113120313020011448905908222804119240411511122000411335591367111228046520820517101221043007713972738414120004162031000048260392703701001122319060822280466000638181022000435285233082122042084777714111122804136458556681112210423193597176750141215041264773834423014120004417039270322203909039010014979800072228041000948072226047921255629102200042001896008101522044946512147101224047125035049101222049733095066375131213041415259775070014120004324031000043710390003100200155224140728280434693132082227041256696740311122804156477517471112210416988140214971312130464243395499711312000441887043271010280415543886471010220417346565851119220390100110122240442470380722000415154006212204849406357091228046061627210912210416988140030001312150411146876143814141200042502370010101029045157049270390100115561170722280445066345461022000425237561481012280413959875932030141200043700708796101122047402536105101028048870310210497597923882691310120417161211214376141010044902929035846419695109280325450492703493904312031302001103447240822280460815761391022000413655188082122041670312150436756258654901312000425157395703111029043235717904101028048842395135109280383303912039010013077405072228041157715808212204298741688371112240415943627084111221046359041200044075512953101029048595477086101028043482635953109280380100110049548082829041810563072228041202649028102200045235545072122046341607847101322041965582400101229049649041200042108188274011102904401928033058609777622614912031677405910031102001880462907222804253664300822270452355500721220423803132204281031212041740310110433303927031658820691203801001337129685510104739120827000427888201451012000439882260661010000430573837901090003401001983813668410140912197121130801808981023988118421045918539031060129535731909290004167355237092200041884868277001290003301201132211707731137697365541000166942094661064391085709501502151760822000410120100100100120086070461059555196909401872716007280004184376007270004460940073091200044609400720910000440100118437602901068895400793110010011152017521211301196781190827000449195296441012000449195296441010000466048778991090003401001646836277810230488150861100100193765481321020110113516082800044630863008270004523554972710120004523554972710100004401001209421989101170437030253112536643138711001215321823341110141162010728000429572261082700047493193198101200042130868739101000044010018523474956102866787131311103241375751110724648919111194386796411001701250228000420003270004100000061200043012016012900042002270004201101188069770828000413255497209270004329943175651112000429885540308111000044010011195421612301290684731763116795256013106217554515102946135441011180260129000420022700041000005120004301101250228000420003270004201201114086640829000455644140728000437720052082700042225765412911120004401001365077242271144515308259116795256012104451530825911504155046481117022502280004200032700041000000612000430120113022700042012200046667041000043333049000340110125372338082800047560381808270004329943175651112000429885540308111000044010011195421612301214320762405112501558980961162175545151063057475481014027012700046667041200046667041000043333049000340110125022800042000327000420120114256578082800041480284008270004359945412121112000421191701169111000044010018476680467411716692239691199569644718112960568008711117863209091302601290004200227000410000051200043011011302270004201220004666704100004333304900034011016565362072800045373522008270004400379201610120004400379201610100004401001160151680621144515308259113772005224711001347027770621110027012700046667041200046667041000043333049000340110160129000420022700042011011097389808280004114372485092700043700710072200043432242424111100004401001137289696964121914633168111457276362791183447688524114973022857109016302290004250228000420120113022700042012200046667041000043333049000340110113253832109270004204513645351112000420451364535111000042786108762111900034010012608328289811966249043121150732862773110012509135338103011012800045012200045000041200045000041000044011016012900042002270004201101230474543810290004305860977930013900032012011349240496051261172195586110010011046354430811201801101)

def t89 : Tr := (.lf 63961406222904100416407222804240781207222204196189847110122804228830319110122504194601638510122204475315973841112000445766063614721310120480029270329505008308081390903660232203110200155083087082929042060509072828044221648072224042399270518011220004679895718091229041157547742131212240437885006371500141213044527842229487514120004348031029044958805103911102204543999439870001410120454399944544119220311563192987143149090313020011185274870929290412836666409222904184943100822280446877767451022000416395948036312122904308686249501112280493479427386112120004206887044310102204942840423931192903581459673471192803148600592703215033290312020012783209072828041897893408222404382217501910220004212416207861115220494021225049998188556811122404158743015488129290397946519592119220311228014700656015912031749105909031002001539502507292904172483820828290460593130722240466970723609220004407778602801115290414187496222111224042068870443000131213041059305120004258608805410102904800039000369056319083290311020012160927408282904137706307252904327596107222604106554966589121229043446465685511122704557546061012043386676469811926032226567064211924031199037873570139000312844605209322031487217820444133090311020011064450072528044029204072229044380456072228042502220004240007875081112290419590694248111222041959069483711102204117755807101204579550788581192903326198577291192803235504927031709605406281231203120200130468880725290436787134082224047508402072222042162541070922000410112290414117545214500141215042014205120004100004101204123101039061192903381064548910922031472310421135414909031102001304688807252904237578030822290445776180082224049037545410911122904163670650410122604723003438831112240412310103872119290314723104193191149090380100111291818209222704417691707222504292052277510220004599477037578813120004191146660381111220486170501871092203357039000370100111291818209222704417691707222504245627919710220004234205273978813120004191146660381111220486170501871092203357039000370100135772427191014242597082900044657344072200041413544061101200045766150279109000340100134044011306111153230055811282708812210158022868641110874646373116014723150864102900041201962588711220004148587372120001412000430130115114082764110012971747442411183610291241116399586775115014723150860929000411555382311022000411206019576001312000430120115114082764110012241203915211238094900821115848993891114011454569966511280004145456996651125000414117545215000141200043013011163655973231211636559732312282350904301128235090431113962248590811301377344010829000475084020722000432734130081012000444015353259119000340100132719377898118803070651811654682601610234867836661117801352545112012624404072800041893768460927000411109846082500041911466603811120004401001888787679511120995231703111511475137691238229332077117631365455411101106813241310280004110964275636122700046410967665102500041585965193000014120004401301512877413211185450593031079244971777113171930386111432538884661100170125022800042000327000410000006120004301201200032700042502250004201201110508219092900048275482072700042068870072200042423725155711900034010013051517967721248474503114118275481773108275481772101860041225101802200032700042502250004100000061200043012012502280004200032700042012018840497808290004344646560827000413103843082200041799984008601290003401001771008716431135999680172012344646557411152415372364112762056642101702130229000450122000410000051200041000005900034011012502280004200032700042012017118566308290004326198580828000441377410722000441377408861012000440100122779412295012260958861833128275481772108275481772101427115679811130220003270004250225000410000006120004301201125032900045002220004100000069000330120190175163271029000446272310251027000413103843091022000413546705957500149000340120117626403318112709341191501246272310247115241537236411426915335591110021302290004501220004100000512000410000059000340110120003270004250225000420120121008478082900043504364908220004172323278701112000412634169003012900034010011854562515991225268338006012344646557401110570993941412358021971891190125022800042502250004201201125032900045002220004100000069000330120115295716082900043680776072800043787536920927000444776158091111200044010014894629276811294462074591128920137550712895523161831112342925370812301601101)

def t90 : Tr := (.lf 157664062828041304765110922000431641906212104273806665091225045000635617311212150472036677294612120004595094928091022042802102104111704101704231823217256121012042318232730992203147085540832203215067363151131203130200142281070722280428793410761022000441768370721210412572865637111221044063935870912200412298715092501312120477790327911411312000416912429205111022046775589549101021043532041017043341846480775014101204775241307922031202001273810707252504109264714710220004112892700821220424414129082022042602122804360990689310122104820805233250121213045738376607034131200048208051320911220498021021041641610567621131012041102001880562091910220004284610280821220475646310721210413928272000111422048002122804896820512160411007201768298141200043698395893635131112046775589653101021049018205101304494390876141192203393930295267591491203120200116766006282804115418010821220410952426082121041783208508202204589375051091721045251517357101221043834673261311122004490404120004101102504901001532251807252804345625059410220004157616990820220476166272509152504127039985741112280486237431697501312150417400849977500141212045668017841153131200041576169919111112204361561057110102504140925922351071491203115785300832503434804309031302001507169062828042378010395102200043613270072122043832120072022044979012834101721042247526597101321047889473173661131213047337197576641212000472265394591011220414453078917322141112043314668850910250440573536393391310130412020017426509697102200048997685072128041229737508212204110188410820220435662988381017280427533642550111221042853039044011122004250031213045089481977920131200044013100310020016121140628280410665099021022000432508450721220419265330720220423283357641014220468253467409132504795126583091228041026885743101221042058657053613131200041083385636101028041002001205063479910220004420684807212204841369607202204567629390310142204201154059572113120004818132552091122044688041000047010013012728042045330622260419742525611022000472317640721280414463529082122048181290620220486003172804533221828810132804289270573291112210418503122004100200136997999181012893360728000470965906220004171739031091200042756014778101000044010011102405911411158267187961158555076181080071865881069313470851060134549880727000414156710725000417819699201090003301001148893072691135639398401034549876231000129828592461050146094560309250004330665680200013900032013011030087843311661331360410001001627807932093019041261072200049041261375101700042010010013616504550111001001183077898381120140906627609170004420684795910130004201001001184636569431116827391839111636265105109231828492101011999819072200049618250621000416648997509170004260317207910130004401001384729862410110786482171110412688319117333316094102731356368100016015000317000410100120003270004250225000420120173559052500041917336608220004245720011011117000430100158847020109982880044051100121594539625113383466578011180220003270004250225000410000006120004301201500031300041010012955331408280004514682650827000412867066321111200044751540263811100004401001190061610550123314573161861269296672634116929667263411745658497931117025000317000410100113022800041000327000425022200045000005100004401201162294150827000411025985082500041341281190101300043010018820788012311536512476110215945396251100134916269980111402200032700042502250004100000061200043012011302280004100032700042502220004500000510000440120137054891228112800044866264151711220004100711827811500151200041750909318250014100004401301700363727301133145731618612236441841988122824509681011143200841037121002120228000450000051200045000005100004301201200032700042502250004201201662934062500046629340622000440573537161017000419173366195111300044010015303469723109292287964511766934647831113577680003115708049677611901250225000450022200045000005170004301201130228000410003270004250222000450000051000044012012488524072200043306656802101700043757024439101300043010010012825472496711150280977591132725302091025470969302113011002220004501210004100000512000430110120003270004250225000420120115028098082700047514048879101200042010010010010011502809775911154978396481120130128000410022200041000005120004301101500031300041010012974257308220004289270570821000421328876591111700043010011157082293061285315506363110013365478367811502262256910101801101)

def t91 : Tr := (.lf 12787859082727041220462391102700041949212072227042550520622220443668052121049602122104276144530643121217044784160408121204375757830810270439203102204617339874768121010043565744848109270347518375709922038315558894121290903140200116776588523112700042938270622220435290165082127042239810621210462021717049932016242101527041184285935311122704230212210458151464816812121704930777373566513121304118428946461110270457104471509102204895923189750121010048102922031402001150746526971127000468252023082127041062789108212204216534170691117270434211992538111227048668961438101222043421199253811112704146031022041110310000472218049855201391203447961594855613909031102001817188407262704504234470821270442556350721210422398079751112171704419695474391116270455763983429111227041256060402911122204101122104376031220041090829458639114121304366687635941111270420503101004190039090313020016852586354102700046092281308212704111990407212104286475360820270415100524641017220413549962375111721042070889217101321043520313200412152321716571313000414090410270486069205321951310130411020012911659870102700041505590508212704179184729910172704352542368810122704186104727694441412120417918494131010270414903926034818803308109210380769402502131391203895923248620129100310020013402370479102700047286892072127042622674255101727042413428690711122704618031226041702192563911122104295510107121704241343042051111270436434462921010210426703102004419039707101704816211978308013101304611222248310922031423169251109210314020012751795069211270004150222000446692990721270435595226082027041011727043083049230319692940802119210370100143763550721270411774150721250410085944082027046280317270410227472681017220494193154891013270489876094681013220423548298620401313130459462906912039010014340326000410125270417003250004100224270411489706230004100222270410122240477015250721270415403065082027041283042000042116833420101722041925420387101322041820310260414983281094119210337668084259001149120315020015042971072127041008590408202704901202204234740517270421168331311017220422270413270470207127909132204222675407101204252148779358513917032188171914583139130310020013372731558103238232430923000441660206220004480952532610100004232883466910900034010011458043196411142767199901131425857981011285457580117547480427106016034914608270004520872527800129000320120110417450557111041745055611603491462090011798404370950159645120727000452100480721000491891730651017000414911280061013000440100120840193616114272120428511001367566922611126499570050113012563537686102700043762771055102500041022746533102200041261473220000139000340130132625114883112522946440102563537686104090986132103147982578102015042971072700041260743072100042116833602101700041134243947911130004401001504297113610538370923271140326786781118467334411102504195061011101189233507270004509340062100041183996273101700045544019068101300044010012037360338102691206136711202837414771147359850931012741172008110016015000317000410100125022500041000005230004201201700363269092300041066370008220004369833280821000451051038361013000440100114793331282612204204153431134427680721114265480136411896964114410180225022500041000005230004100000061200043012015000313000410100126586386651023000426586386650111200042126910932011100004101024853099000340100184874387574114274026834611425382186401110634554661111757382244101702500031700041010016670323000420122000466670410000433330490003401101203075400827000417529680082100041117363050311120004172138403601110000440100113897408092812344276807201177082482084111208041971411478769788491114023302230004667031200046670310000433303900034010015000313000410100158876566082700041285632308210004204990286010170004611222124710130004401001514252937061132648496429113442768072011819961143910120992086091302250225000410000052300041000000612000430120166703230004201220004666704100004333304900034011015317277330923000429245025315111200041063455466011100004983965632310900034010012285890599411409484219661169124605290113722094131111832826946310100233022300046670312000466703100004333039000340100125022500041000005230004201201242915968010230004586372307210004194907102101117000446232458871013000440100123454893334119645582438911670761771511177962840841117133089500811901200032700042502250004500000513000430120166703230004201220004666704100004333304900034011011333246072700044709660072100042188174140101700042521485567101300044010011883863882811188386388291187526965591087526965591018256980408113012002270004501220004501210004301101250225000410000052300042012011631255708220004299665621891190003201001599331243791159933124378110016525022976411143311994031120113022700043012200043333041000046667049000340110150003130004101001188386390827000418759239082200044709660072100044709659707101300044010011883863882811188386388291100175036956386111723296384711101901101)

def t92 : Tr := (.lf 11803260004470590523000447058806120004301301001)

def t93 : Tr := (.lf 1995624072222044656656660917220491467429609132504166604132204161964267787213121704300292403197536280832203337705355271131203801001171539490825250414873830082425041645406230922240425085621082222042122914760511152204189171887862231413170437870862917111225044542796330051212240493926430855154141200041003424859820001510120415272844168912925032913633130932503686877243093220313020013733572208252504175373804092224041081812206511220004112716870835121622044720426172611142204567515663548621413170433901026156912122404226336029070221412000410034248598150015101204363863837207129250323645523026119220352163322078155215909031202001358589857210250004711671007242504393300110822240427554725859112200044753847900111162204203031018561114220476438066362111322041891718878688014131704208608479821112240429009278653658141200044683769078250362477329895118120312020015206183256102223041018078002611172404292784360798513172304330718593631116250411271687083512162204414661862910142204373063715208121224041003424859820001510120417968926009119250314762997353712922038890872485932314917031102001143850407222504851113120092223042392024663911172504596251090531117220420353962798111625041466162318211142204589067906471113220458695225556111224049240697909922131200043826712079611112504378343775691192403733844522562881490003181182307093250313020010010013549476708252504118781014092225042312905120004709895341361192503118781013744129220321174838051032203601001153905978761125000417747384082425045104101366102200047098953402911152204354947670141112250414197906805712122404628365917114913120004354947670141110250457407674731210149000390100100100100100155152170311016082746082500041650398125102300041807689608220004668492827671190003401001503659883510133698565534123300796250511723075840381128125477113116011300548750922000470989534029111700047098953402911160004301001283958136115122839581361151200147696773963111315753755621230183286246926112500047327739725311220004146554794505000151200041187810139400001590003401301428727947524122375620278801229310958901012001200342861435122010010010010010010016761144070014015000317000410100150003140004101001282418952092500045017124308220004100342485982121200049671800560241290003401001324991506896121934360112048132006849719641200128583447701112180250003160004101001500031300041010011935494990925000424173260082200044770328890431290003301001594330216072129540657780861200196693040414111289287019711217025000317000410100150125000450122000410000059000330110117937172555212250004306681618395122200046215326746700014120004218540569823000159000340130199789266477212437081139646121243065349341211024199386461360802868959912140250003160004101001501250004501220004100000590003301101179316079868122500042990714370711222000435964243793100015120004401364133905000159000340130163180037113212802728267810127192848758621247700087242212598927225127121002101220004500031700045000316000430100150125000450122000410000059000330110114197906805712140004101001567916272229120015679162722291200128395813613412301501101)

def t94 : Tr := (.lf 3549752051411232304120214851810230004690696990822230425577621160111723049011322041070773284791213130484003101204100404101004536563314631190903855359190882303100200114533887272911323000427884174121022230410990272082222041930932940102123043765688227871215230466715103791010210448128949384131310150481507070104441310100417976695251091310000467015142981092203220253970561192103351158479310013523031202001119412619637213230004203039913110222304159684207222204202546358210212304388405198410202304110215220419420259925061314230477632964821010220420254650662111141010046941041000043160502635109220329092518071324149100311656088695204149090325361055090314020013172211770311232304213370703512013230004440835062222047588120508212304157805123910202304222176731911121723049895197439101022041777649703366714101004801100004881670294099220322706319201092103333039130312020019585808698631223000421084305041022230415692521291022000410542153082122043700996458102100048622413800101521041638561478649131300044685601801500135230361831814071052103901001124566058492313230004733843770821230473385172041111723049215933719411142304183427734510142204142829768163413141404294573803410132204357734790911613131304293535726397913121204419312045990413101204100893973451192103115220973789201490003346710539653713509031348790621203140200190044658915712230004147191133310222304632700630092123041165607975102023046326993651011215230411306131042111222049010041220041686550359533514121304113061310421110220434129777831010210493400691918012101304121704922031202001591210246691122300046075989850922230428614320722220418022200046075989851001217230434570937051082303601001174538370822220430824862836112172304117712715299513162304112407546898013152304771031321041124075468980314121304233039220351039358012112523033961697226611223032484042130310020011093986208222204180219230413027949120921317230413027949045651316230413027949034051314230489359723009132204109031122042605589809083914101204222860591203128710552303253032100311020011093986208222204180219230413027949120921317230413027949045651316230413027949034051314230489359723009132204109031122042605589809083914101204222860591203128710552303253032100311020013337134402102111062072200042677820308190004447215682510100004224233359410900034010011340396011411134289808381122497628241017388562234118527507671106013510544710922000410120100100100114042178832114163506005105013510544710922000410120100100100114042178832114163506005104012230042161102300044235288072200048377475072101400042772735734101300044010013350990028711110909429371100116941150692111370062551211301195898057092300045620377289101700041794405521511120004301001001224815091591139806071576115836961958911100653662561120113027949111023000444258880722000413027949110111400047407571820101300044010015211179644111296302872831155686185503111770355075811282872459241110114930777909230004748817949091600047431645604101100041493077786109000340100120844718577111187713563711118771356371117858563005111563471267011001701500031700041010015000314000410100175266930722000421692179509190004271152244051110000419740793610119000340100168979310402119371203603011001843372201621110590393215111802500031600041010015000313000410100132385398509190004126008213261112000453188800156111000041989400196611900034010011729671966901214616560424412506157466861181175957660114020757880911170230119000466703120004667031000043330390003401001500031300041010012723763308220004955259107210004133742843091900049340069060913000440100138210362334113736027625103717173837711108950533760121595939929311130250003160004101001201220004530219000466670410000433330490003401101217896154710230004219995566811112000423257303017111000043204900207211900034010012893120792611110612610178121340929503461225154926721054144968411111002301190004667031200046670310000433303900034010015000314000410100111656088711023000426025239082200046825956072100048007626625101300044010012730382215811320305065031187183290791010410095460212141599770910901200032300045000314000450003130004301001201220004530219000466670410000433330490003401101408406077091900045211179644011120004201001001001212207353210104223592881124403441594011301601101)

def t95 : Tr := (.lf 870220000443478051300046960330003301301001)

def t96 : Tr := (.lf 279254437091919041011819044761504613101719044104890840913190422526635199111313041302111804107031019041269041015044317347972211210120419103909031002001374773514516121900042063461311101819044648012816321214190416514206290612131904568096644493413121704131975705237021412130490350410150415934754432731141010042799187452011918038217577838643139130327365617147485149100320095057090388894226051041903130200164502263609191904745193024091819048381526071818041873852672511217190434323896725111318041609373537163131119041902101804173893100462851491203333039100390077834526671390903100200117587412690912190004135932791621117190424231936641017180499017495909131904730870192091318041007162576555131119049618967654011101804265691452879613101304336407852327591410100473087019225112913032798305710038605198008619031202001510876077091819041672217261101718041527041419041121184505311131804265855944344613130004189810881543213101704412847593756813101304529480618139313100004663510120764129190345038917260001371003112118450530001451303774592959910419034944488869301241003130200151087608409181904182452572310141804104504131904334443464810111804527991248845413101204844734283010918032212076086533314910034744455055667139090313838424096800149000377459296041041903719902193283124090311020013454166903101919041421018448611217190410926079076212131904133262071756813131304977373067610121804290791414246201412140428766051200044238021524951210190459356920911010180463536698176731310130438380385853081310100490442962602212912033538818179769139090317625035086190314020017600152120918190437021800041011518045976679357511210190452992952105312919031548045190335511531409419037010017217267008181804283204151904133960848201213131604839619529992121300042679216964023131113044481870467161210190416470575520500141012041071686785611610039965106002104190314024180331140956115212413036196564990921903128813297462122130313020011850319000427730425509181904177182247571121419048859112378511131904505531873442031412120422147780946333141012041594227643611918031830390003400488029094190390100118503190004277304255091819041771822475711214190488591123785111319045055318734420314121204221477809463331410120415942276436119180318303900034004880290941903901001353019926510460192207180004231837284091300045262083930101000041898264630940003401001210483357181195968187241037859797141111972801088411311407634610601193744988310190004200646154091800042012010010014843624708104012923082102600093279105011937449883101900042006461540918000420120100100148436247081040129230821026000932791040162577560709190004146837340818000418132246870111400043688774747101300044010017252898747911147550989911169159815182112936746819611568962099510301939043957310170004173054556721112000482352877611010000430100132941151042112109118277311510814868641155702094117112310303646102011420270342101800041505945958000131400041551376126501213000430120160237838321116205504507106644334282711284054068361125239752112111011066537808190004291842349091600045369998723101400048496065250911000440100124346577339111699213051102051286344711286658244710123808746841100170150003170004101001500031400041010011560744489311100004107370368831190003165360526410400036821340620003401001409557058041152688963552113821864262051231044356292111310140813381218025000316000410100150003130004101001385834980818000495024922925111000043488061070811900031686201286104000340100131033847028212259811067266122315004756651226721684281412323729843091117025000317000410100130118000466670410000433330490003530240003401101195640041091900048174990869101200041531564302111100004191612165911190003401001229401389001168953719224119589127806811142813043041145130519747111402500031600041010013011800046667041000043333049000353024000340110129229935407111200044751246146211100004555278562501190003772654330820003401001789941333501120608063542412153484793738121724869392411880604577471110023330312000466703100004333039000330120003401001500031400041010012805959160919000476840765081800041329282377511130004944548626110100004401001377819450421134280322579113586865639611172572501996123314172464311901160219000450003140004500031300043010013011800046667041000043333049000353024000340110112456382501040003218373498092000320100100100131140956256912545933745591112604998007412301601101)

def t97 : Tr := (.lf 5329992184911131604834070133461113000466519316737712121504223872633863121200044945892976221210170474061721947812717035186969930103100323887030083060313911954209303031000234534103000336010838491021703110200156857224104012171704476304130004139686451406513917031537268050543514713039392608380961203216292618385613517032459628880871230703935726537710300039097155843102170390100125789724793921312150458826025040141312000469843225900012111704425023256221421410130427803100004901078919721613912032624854378108170326248543781061703508047680441131603311311973461131403114786830093080314096492285113050389618135901030003130200144822772522111700045980475865410131300041348713275001212170412621066068431141117043463600249686314101004228638786777513914031795930020311817033964675624225137130317016979664012316033009580499911311039620687508308031287173373401230503124084367325123000313020012516446410611217000446167508344111417042127411708904131300049233501725211121604471154803981313713032617201812103130352344036241031003663933216661130703455936607306037386801360921703356200480621111303110200122897637876251317170410651511190611316000424304413044531313000410867574337512121504362320670068713120004174637227501110160460284369918121310140487318613751091403234815209500129090357831620541081703904333393096120394716179975113100398333513545113070386023000314020012166335428833131700041067966560300014141704123120647650013121604102954429617711412000489455738495001310140416785082515000141013042932043372000131011041424801861981210000463899166859000149120314615912939118170321133241327118120318896981192113110310349760741030003130200192421637923111300041848432678381212150418484324046612111304412031015048240391003184843294887127170336968659109613035914984139103110343337381083080333115750083060312708972127112300031478746143101030312020014916830716011170004924216310911114170411733260635481312000451358910562012101404184843268500129170336968653700012910033287457280981703147874609710313031117491788511310035259931750103070310020017927205892411170004349216129375121217043492161293131212150469843225875012101004536704100004349216129312129130334921612909817031013170320131503101310035587458064103050310349760731030003120200135081593615001317000410100137210448671012257943541013000438344590811010000428395990082000330100115337836324112765740744102765740744105699207240916678307151060164686002081200045644247873101100046468600208900031048650620003401001114178677511111159123743111115912374311114440841051111354387722115014885942120917000410100100119543768501000119543768501097718840709401205272539910140004681806469091300046984322590911000443752510083000340100196077661151041240903931013968645191013968645191013424833566113013594513330913000434921613009120004349216129091000041637630630003401001139686451810739373075090010019257389080920130195651491017000410100100112078260596110011207826059611603550969910001601250031700045000312000450003100004401200034010015000313000410100119734561882111400041028637882141211000466361579812119000343762725109300034010014173889835831273004416805111752590112451220572757642912220393710960121302800220003101101500031700041010012401941528101300044696304190912000448038830561010000430916978082000340100119215532226110019392608380993926083809105768649941111025000316000410100125003170004500031000044014000330100110679766162111300049393870360101200041196566196311100004973243980820003401001478626478521118787740721110011918751624911145161393761110022500317000450003120004500031000044012000340100150003140004101001543888979810170004124129584501112000441646382142119000314768854709300034010018329276428511105048323476126174805374411307035770910183148055651190150003140004500031300041602300033010012500317000450003100004401400033010017708357580913000480229844209100004118913215110700035914985073000364183880720003501001558745807010147874614910001001139297383901130125003170004500031300045000310000412023000340100150003140004101001698432259091700046984322590915000413968645171070003139686451810001401001558745807010558745807010279372903610279372903610862413873610201601101)

def t98 : Tr := (.lf 490196078640121600044901960784401212000449019607864012900033265288820930303100230003501001001001196078431456123000310100119607843145612300031010010010010010010010011858770538441230003102013778481110303201001001001001001001001500000001010001001001001001001245098039421130120402755709300031011010010015100688924100011509803903102010010010010010010017676097808001301500031600041000041200042010018002400031011010010010010010010014901960786411120250003160004100004120004100004900033010018002400031011010010010010010010014901960786411801201101)

def t99 : Tr := (.lf 23572902546212170004245098039319121600041582603691311121504477915073784121200043165207382511912031002716033179742680930303110230003633041480810303901001001001196078431456123000310100120257327309303031909128130021230003201001001001001001001001322851152964121700045064331808306031845823984851230003301001001001001001001001500000001010791301845091300041266083008300032010010013165207383100010012450980394211301001001001001001001645702326092010010010010010010017676097808001301500031600041000041200042010018002400031011010010010010010010014901960786411120250003170004100004120004201001800240003101101253216590830003936901385090012010010010016330414766100014714580509211801201101)

def t100 : Tr := (.lf 1596041500041064041200042128041000041064049000390120003501201001)

def t101 : Tr := (.lf 5320317000410640415000410640412000410640410000490120003501201001)

def t102 : Tr := (.lf 106404160004532031500041064041200041064049000390120003501201001)

def t103 : Tr := (.lf 53203170004532031600045320315000410640412000490120003501201001)

set_option maxHeartbeats 0 in
def ok0 : {_u : Unit // okTree F8 t0 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok1 : {_u : Unit // okTree F9 t1 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok2 : {_u : Unit // okTree F10 t2 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok3 : {_u : Unit // okTree F11 t3 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok4 : {_u : Unit // okTree F14 t4 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok5 : {_u : Unit // okTree F15 t5 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok6 : {_u : Unit // okTree F16 t6 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok7 : {_u : Unit // okTree F17 t7 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok8 : {_u : Unit // okTree F22 t8 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok9 : {_u : Unit // okTree F23 t9 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok10 : {_u : Unit // okTree F24 t10 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok11 : {_u : Unit // okTree F25 t11 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok12 : {_u : Unit // okTree F28 t12 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok13 : {_u : Unit // okTree F29 t13 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok14 : {_u : Unit // okTree F30 t14 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok15 : {_u : Unit // okTree F31 t15 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok16 : {_u : Unit // okTree F38 t16 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok17 : {_u : Unit // okTree F39 t17 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok18 : {_u : Unit // okTree F40 t18 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok19 : {_u : Unit // okTree F41 t19 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok20 : {_u : Unit // okTree F44 t20 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok21 : {_u : Unit // okTree F45 t21 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok22 : {_u : Unit // okTree F46 t22 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok23 : {_u : Unit // okTree F47 t23 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok24 : {_u : Unit // okTree F60 t24 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok25 : {_u : Unit // okTree F66 t25 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok26 : {_u : Unit // okTree F74 t26 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok27 : {_u : Unit // okTree F75 t27 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok28 : {_u : Unit // okTree F73 t28 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok29 : {_u : Unit // okTree F78 t29 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok30 : {_u : Unit // okTree F79 t30 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok31 : {_u : Unit // okTree F77 t31 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok32 : {_u : Unit // okTree F69 t32 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok33 : {_u : Unit // okTree F65 t33 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok34 : {_u : Unit // okTree F82 t34 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok35 : {_u : Unit // okTree F90 t35 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok36 : {_u : Unit // okTree F92 t36 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok37 : {_u : Unit // okTree F93 t37 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok38 : {_u : Unit // okTree F89 t38 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok39 : {_u : Unit // okTree F98 t39 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok40 : {_u : Unit // okTree F99 t40 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok41 : {_u : Unit // okTree F100 t41 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok42 : {_u : Unit // okTree F101 t42 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok43 : {_u : Unit // okTree F95 t43 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok44 : {_u : Unit // okTree F85 t44 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok45 : {_u : Unit // okTree F81 t45 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok46 : {_u : Unit // okTree F59 t46 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok47 : {_u : Unit // okTree F57 t47 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok48 : {_u : Unit // okTree F106 t48 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok49 : {_u : Unit // okTree F112 t49 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok50 : {_u : Unit // okTree F128 t50 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok51 : {_u : Unit // okTree F129 t51 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok52 : {_u : Unit // okTree F127 t52 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok53 : {_u : Unit // okTree F132 t53 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok54 : {_u : Unit // okTree F134 t54 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok55 : {_u : Unit // okTree F136 t55 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok56 : {_u : Unit // okTree F140 t56 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok57 : {_u : Unit // okTree F141 t57 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok58 : {_u : Unit // okTree F139 t58 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok59 : {_u : Unit // okTree F131 t59 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok60 : {_u : Unit // okTree F123 t60 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok61 : {_u : Unit // okTree F142 t61 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok62 : {_u : Unit // okTree F143 t62 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok63 : {_u : Unit // okTree F119 t63 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok64 : {_u : Unit // okTree F154 t64 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok65 : {_u : Unit // okTree F156 t65 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok66 : {_u : Unit // okTree F162 t66 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok67 : {_u : Unit // okTree F163 t67 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok68 : {_u : Unit // okTree F161 t68 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok69 : {_u : Unit // okTree F166 t69 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok70 : {_u : Unit // okTree F167 t70 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok71 : {_u : Unit // okTree F165 t71 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok72 : {_u : Unit // okTree F153 t72 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok73 : {_u : Unit // okTree F170 t73 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok74 : {_u : Unit // okTree F172 t74 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok75 : {_u : Unit // okTree F178 t75 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok76 : {_u : Unit // okTree F179 t76 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok77 : {_u : Unit // okTree F177 t77 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok78 : {_u : Unit // okTree F175 t78 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok79 : {_u : Unit // okTree F169 t79 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok80 : {_u : Unit // okTree F149 t80 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok81 : {_u : Unit // okTree F180 t81 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok82 : {_u : Unit // okTree F181 t82 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok83 : {_u : Unit // okTree F182 t83 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok84 : {_u : Unit // okTree F183 t84 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok85 : {_u : Unit // okTree F115 t85 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok86 : {_u : Unit // okTree F111 t86 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok87 : {_u : Unit // okTree F186 t87 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok88 : {_u : Unit // okTree F196 t88 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok89 : {_u : Unit // okTree F197 t89 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok90 : {_u : Unit // okTree F195 t90 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok91 : {_u : Unit // okTree F193 t91 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok92 : {_u : Unit // okTree F191 t92 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok93 : {_u : Unit // okTree F189 t93 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok94 : {_u : Unit // okTree F185 t94 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok95 : {_u : Unit // okTree F105 t95 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok96 : {_u : Unit // okTree F103 t96 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok97 : {_u : Unit // okTree F53 t97 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok98 : {_u : Unit // okTree F198 t98 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok99 : {_u : Unit // okTree F199 t99 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok100 : {_u : Unit // okTree F202 t100 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok101 : {_u : Unit // okTree F203 t101 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok102 : {_u : Unit // okTree F204 t102 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
def ok103 : {_u : Unit // okTree F205 t103 = true} := ⟨(), by decide +kernel⟩

def TOP : Tr := (.sp h0 (.sp h1 (.sp h2 (.sp h3 (.sp h4 t0 t1) (.sp h4 t2 t3)) (.sp h3 (.sp h4 t4 t5) (.sp h4 t6 t7))) (.sp h2 (.sp h3 (.sp h4 t8 t9) (.sp h4 t10 t11)) (.sp h3 (.sp h4 t12 t13) (.sp h4 t14 t15)))) (.sp h1 (.sp h2 (.sp h3 (.sp h4 t16 t17) (.sp h4 t18 t19)) (.sp h3 (.sp h4 t20 t21) (.sp h4 t22 t23))) (.sp h2 (.sp h3 (.sp h4 (.sp g0 (.sp g1 (.sp g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46) t47) (.sp g24 (.sp g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95) t96)) t97) (.sp h4 t98 t99)) (.sp h3 (.sp h4 t100 t101) (.sp h4 t102 t103)))))

theorem top_ok : okTree BASE TOP = true := (sp_ok h0 (.sp h1 (.sp h2 (.sp h3 (.sp h4 t0 t1) (.sp h4 t2 t3)) (.sp h3 (.sp h4 t4 t5) (.sp h4 t6 t7))) (.sp h2 (.sp h3 (.sp h4 t8 t9) (.sp h4 t10 t11)) (.sp h3 (.sp h4 t12 t13) (.sp h4 t14 t15)))) (.sp h1 (.sp h2 (.sp h3 (.sp h4 t16 t17) (.sp h4 t18 t19)) (.sp h3 (.sp h4 t20 t21) (.sp h4 t22 t23))) (.sp h2 (.sp h3 (.sp h4 (.sp g0 (.sp g1 (.sp g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46) t47) (.sp g24 (.sp g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95) t96)) t97) (.sp h4 t98 t99)) (.sp h3 (.sp h4 t100 t101) (.sp h4 t102 t103)))) BASE (sp_ok h1 (.sp h2 (.sp h3 (.sp h4 t0 t1) (.sp h4 t2 t3)) (.sp h3 (.sp h4 t4 t5) (.sp h4 t6 t7))) (.sp h2 (.sp h3 (.sp h4 t8 t9) (.sp h4 t10 t11)) (.sp h3 (.sp h4 t12 t13) (.sp h4 t14 t15))) F0 (sp_ok h2 (.sp h3 (.sp h4 t0 t1) (.sp h4 t2 t3)) (.sp h3 (.sp h4 t4 t5) (.sp h4 t6 t7)) F2 (sp_ok h3 (.sp h4 t0 t1) (.sp h4 t2 t3) F4 (sp_ok h4 t0 t1 F6 ok0.2 ok1.2) (sp_ok h4 t2 t3 F7 ok2.2 ok3.2)) (sp_ok h3 (.sp h4 t4 t5) (.sp h4 t6 t7) F5 (sp_ok h4 t4 t5 F12 ok4.2 ok5.2) (sp_ok h4 t6 t7 F13 ok6.2 ok7.2))) (sp_ok h2 (.sp h3 (.sp h4 t8 t9) (.sp h4 t10 t11)) (.sp h3 (.sp h4 t12 t13) (.sp h4 t14 t15)) F3 (sp_ok h3 (.sp h4 t8 t9) (.sp h4 t10 t11) F18 (sp_ok h4 t8 t9 F20 ok8.2 ok9.2) (sp_ok h4 t10 t11 F21 ok10.2 ok11.2)) (sp_ok h3 (.sp h4 t12 t13) (.sp h4 t14 t15) F19 (sp_ok h4 t12 t13 F26 ok12.2 ok13.2) (sp_ok h4 t14 t15 F27 ok14.2 ok15.2)))) (sp_ok h1 (.sp h2 (.sp h3 (.sp h4 t16 t17) (.sp h4 t18 t19)) (.sp h3 (.sp h4 t20 t21) (.sp h4 t22 t23))) (.sp h2 (.sp h3 (.sp h4 (.sp g0 (.sp g1 (.sp g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46) t47) (.sp g24 (.sp g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95) t96)) t97) (.sp h4 t98 t99)) (.sp h3 (.sp h4 t100 t101) (.sp h4 t102 t103))) F1 (sp_ok h2 (.sp h3 (.sp h4 t16 t17) (.sp h4 t18 t19)) (.sp h3 (.sp h4 t20 t21) (.sp h4 t22 t23)) F32 (sp_ok h3 (.sp h4 t16 t17) (.sp h4 t18 t19) F34 (sp_ok h4 t16 t17 F36 ok16.2 ok17.2) (sp_ok h4 t18 t19 F37 ok18.2 ok19.2)) (sp_ok h3 (.sp h4 t20 t21) (.sp h4 t22 t23) F35 (sp_ok h4 t20 t21 F42 ok20.2 ok21.2) (sp_ok h4 t22 t23 F43 ok22.2 ok23.2))) (sp_ok h2 (.sp h3 (.sp h4 (.sp g0 (.sp g1 (.sp g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46) t47) (.sp g24 (.sp g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95) t96)) t97) (.sp h4 t98 t99)) (.sp h3 (.sp h4 t100 t101) (.sp h4 t102 t103)) F33 (sp_ok h3 (.sp h4 (.sp g0 (.sp g1 (.sp g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46) t47) (.sp g24 (.sp g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95) t96)) t97) (.sp h4 t98 t99) F48 (sp_ok h4 (.sp g0 (.sp g1 (.sp g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46) t47) (.sp g24 (.sp g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95) t96)) t97 F50 (sp_ok g0 (.sp g1 (.sp g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46) t47) (.sp g24 (.sp g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95) t96) F52 (sp_ok g1 (.sp g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46) t47 F54 (sp_ok g2 (.sp g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45))) t46 F56 (sp_ok g3 t24 (.sp g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45)) F58 ok24.2 (sp_ok g4 (.sp g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33) (.sp g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45) F61 (sp_ok g5 (.sp g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32)) t33 F62 (sp_ok g6 t25 (.sp g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32) F64 ok25.2 (sp_ok g7 (.sp g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31)) t32 F67 (sp_ok g8 (.sp g9 (.sp g10 t26 t27) t28) (.sp g11 (.sp g12 t29 t30) t31) F68 (sp_ok g9 (.sp g10 t26 t27) t28 F70 (sp_ok g10 t26 t27 F72 ok26.2 ok27.2) ok28.2) (sp_ok g11 (.sp g12 t29 t30) t31 F71 (sp_ok g12 t29 t30 F76 ok29.2 ok30.2) ok31.2)) ok32.2)) ok33.2) (sp_ok g13 (.sp g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44)) t45 F63 (sp_ok g14 t34 (.sp g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44) F80 ok34.2 (sp_ok g15 (.sp g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43)) t44 F83 (sp_ok g16 (.sp g17 (.sp g18 t35 (.sp g19 t36 t37)) t38) (.sp g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43) F84 (sp_ok g17 (.sp g18 t35 (.sp g19 t36 t37)) t38 F86 (sp_ok g18 t35 (.sp g19 t36 t37) F88 ok35.2 (sp_ok g19 t36 t37 F91 ok36.2 ok37.2)) ok38.2) (sp_ok g20 (.sp g21 (.sp g22 t39 t40) (.sp g23 t41 t42)) t43 F87 (sp_ok g21 (.sp g22 t39 t40) (.sp g23 t41 t42) F94 (sp_ok g22 t39 t40 F96 ok39.2 ok40.2) (sp_ok g23 t41 t42 F97 ok41.2 ok42.2)) ok43.2)) ok44.2)) ok45.2))) ok46.2) ok47.2) (sp_ok g24 (.sp g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95) t96 F55 (sp_ok g25 (.sp g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94))) t95 F102 (sp_ok g26 t48 (.sp g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94)) F104 ok48.2 (sp_ok g27 (.sp g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86) (.sp g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94) F107 (sp_ok g28 (.sp g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85)) t86 F108 (sp_ok g29 t49 (.sp g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85) F110 ok49.2 (sp_ok g30 (.sp g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84))) t85 F113 (sp_ok g31 (.sp g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63) (.sp g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84)) F114 (sp_ok g32 (.sp g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62)) t63 F116 (sp_ok g33 (.sp g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60) (.sp g44 t61 t62) F118 (sp_ok g34 (.sp g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59)) t60 F120 (sp_ok g35 (.sp g36 (.sp g37 t50 t51) t52) (.sp g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59) F122 (sp_ok g36 (.sp g37 t50 t51) t52 F124 (sp_ok g37 t50 t51 F126 ok50.2 ok51.2) ok52.2) (sp_ok g38 (.sp g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)))) t59 F125 (sp_ok g39 t53 (.sp g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58))) F130 ok53.2 (sp_ok g40 t54 (.sp g41 t55 (.sp g42 (.sp g43 t56 t57) t58)) F133 ok54.2 (sp_ok g41 t55 (.sp g42 (.sp g43 t56 t57) t58) F135 ok55.2 (sp_ok g42 (.sp g43 t56 t57) t58 F137 (sp_ok g43 t56 t57 F138 ok56.2 ok57.2) ok58.2)))) ok59.2)) ok60.2) (sp_ok g44 t61 t62 F121 ok61.2 ok62.2)) ok63.2) (sp_ok g45 (.sp g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82)) (.sp g64 t83 t84) F117 (sp_ok g46 (.sp g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80) (.sp g63 t81 t82) F144 (sp_ok g47 (.sp g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79)) t80 F146 (sp_ok g48 (.sp g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72) (.sp g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79) F148 (sp_ok g49 (.sp g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)))) t72 F150 (sp_ok g50 t64 (.sp g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71))) F152 ok64.2 (sp_ok g51 t65 (.sp g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71)) F155 ok65.2 (sp_ok g52 (.sp g53 (.sp g54 t66 t67) t68) (.sp g55 (.sp g56 t69 t70) t71) F157 (sp_ok g53 (.sp g54 t66 t67) t68 F158 (sp_ok g54 t66 t67 F160 ok66.2 ok67.2) ok68.2) (sp_ok g55 (.sp g56 t69 t70) t71 F159 (sp_ok g56 t69 t70 F164 ok69.2 ok70.2) ok71.2)))) ok72.2) (sp_ok g57 (.sp g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78))) t79 F151 (sp_ok g58 t73 (.sp g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78)) F168 ok73.2 (sp_ok g59 t74 (.sp g60 (.sp g61 (.sp g62 t75 t76) t77) t78) F171 ok74.2 (sp_ok g60 (.sp g61 (.sp g62 t75 t76) t77) t78 F173 (sp_ok g61 (.sp g62 t75 t76) t77 F174 (sp_ok g62 t75 t76 F176 ok75.2 ok76.2) ok77.2) ok78.2))) ok79.2)) ok80.2) (sp_ok g63 t81 t82 F147 ok81.2 ok82.2)) (sp_ok g64 t83 t84 F145 ok83.2 ok84.2))) ok85.2)) ok86.2) (sp_ok g65 (.sp g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93)) t94 F109 (sp_ok g66 t87 (.sp g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93) F184 ok87.2 (sp_ok g67 (.sp g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92) t93 F187 (sp_ok g68 (.sp g69 (.sp g70 (.sp g71 t88 t89) t90) t91) t92 F188 (sp_ok g69 (.sp g70 (.sp g71 t88 t89) t90) t91 F190 (sp_ok g70 (.sp g71 t88 t89) t90 F192 (sp_ok g71 t88 t89 F194 ok88.2 ok89.2) ok90.2) ok91.2) ok92.2) ok93.2)) ok94.2))) ok95.2) ok96.2)) ok97.2) (sp_ok h4 t98 t99 F51 ok98.2 ok99.2)) (sp_ok h3 (.sp h4 t100 t101) (.sp h4 t102 t103) F49 (sp_ok h4 t100 t101 F200 ok100.2 ok101.2) (sp_ok h4 t102 t103 F201 ok102.2 ok103.2)))))


theorem core_sorted (x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ)
    (hx : 1/4 ≤ x) (hxd : x ≤ d) (hd0 : 37/125 ≤ d) (hd1 : d ≤ 312/1000)
    (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hf3 : 0 ≤ f3) (hsum : x + d + f1 + f2 + f3 = 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hM : 0 ≤ M)
    (ha12 : 0 ≤ a12) (ha13 : 0 ≤ a13) (ha23 : 0 ≤ a23)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hE : p1 + p2 + p3 + M + a12 + a13 + a23 + P1 + P2 + P3 ≤ 1/8)
    (hB : (1 - x) / 25 ≤ (1 - 2 * x) * (p1 + p2 + p3 + M))
    (hma : d / 25 ≤ (1 - 2 * x) * M) (hmb : x / 25 ≤ (1 - 2 * d) * M)
    (hT : M + P1 + P2 + P3 ≤ d * (1 - 2 * d) / 2)
    (hR1 : p1 + P1 + a12 + a13 ≤ 312/1000 * f1)
    (hR2 : p2 + P2 + a12 + a23 ≤ 312/1000 * f2)
    (hR3 : p3 + P3 + a13 + a23 ≤ 312/1000 * f3)
    (htest : ∀ ξ w1 w2 w3 : ℚ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ w1 → w1 ≤ 1 → 0 ≤ w2 → w2 ≤ 1 →
      0 ≤ w3 → w3 ≤ 1 → x * ξ + f1 * w1 + f2 * w2 + f3 * w3 + d = 1/2 →
      1/50 < ξ * (M + w1 * p1 + w2 * p2 + w3 * p3) + w1 * P1 + w2 * P2 + w3 * P3
        + w1 * w2 * a12 + w1 * w3 * a13 + w2 * w3 * a23)
    (hs12 : f2 ≤ f1) (hs23 : f3 ≤ f2) : False := by
  have hf3e : f3 = 1 - x - d - f1 - f2 := by linarith only [hsum]
  subst hf3e
  have bx0 : (1/4) ≤ x := by linarith only [hx, hxd, hd0, hd1, hf1, hf2, hf3, hs12, hs23]
  have bx1 : x ≤ (39/125) := by linarith only [hx, hxd, hd0, hd1, hf1, hf2, hf3, hs12, hs23]
  have bx2 : (37/125) ≤ d := by linarith only [hx, hxd, hd0, hd1, hf1, hf2, hf3, hs12, hs23]
  have bx3 : d ≤ (39/125) := by linarith only [hx, hxd, hd0, hd1, hf1, hf2, hf3, hs12, hs23]
  have bx4 : (0) ≤ f1 := by linarith only [hx, hxd, hd0, hd1, hf1, hf2, hf3, hs12, hs23]
  have bx5 : f1 ≤ (227/500) := by linarith only [hx, hxd, hd0, hd1, hf1, hf2, hf3, hs12, hs23]
  have bx6 : (0) ≤ f2 := by linarith only [hx, hxd, hd0, hd1, hf1, hf2, hf3, hs12, hs23]
  have bx7 : f2 ≤ (227/1000) := by linarith only [hx, hxd, hd0, hd1, hf1, hf2, hf3, hs12, hs23]
  have hyp : Hyp x d f1 f2 p1 p2 p3 M a12 a13 a23 P1 P2 P3 :=
    { ub := ⟨by linarith only [bx0], by linarith only [bx1], by linarith only [bx2],
        by linarith only [bx3], bx4, by linarith only [bx5], bx6, by linarith only [bx7]⟩
      hx := bx0, hf3 := hf3, hp1 := hp1, hp2 := hp2, hp3 := hp3, hM := hM, ha12 := ha12,
      ha13 := ha13, ha23 := ha23, hP1 := hP1, hP2 := hP2, hP3 := hP3, hE := hE, hB := hB,
      hma := hma, hmb := hmb, hT := hT, hR1 := hR1, hR2 := hR2, hR3 := hR3, htest := htest }
  have hF : Pos BASE x d f1 f2 := by
    intro f hf
    simp only [BASE, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Aff.ev, Z.val] <;> push_cast <;>
      linarith only [bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, hs12, hs23, hf3, hxd]
  exact okTree_sound hyp TOP BASE top_ok hF

theorem core (x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 : ℚ)
    (hx : 1/4 ≤ x) (hxd : x ≤ d) (hd0 : 37/125 ≤ d) (hd1 : d ≤ 312/1000)
    (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hf3 : 0 ≤ f3) (hsum : x + d + f1 + f2 + f3 = 1)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hM : 0 ≤ M)
    (ha12 : 0 ≤ a12) (ha13 : 0 ≤ a13) (ha23 : 0 ≤ a23)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hE : p1 + p2 + p3 + M + a12 + a13 + a23 + P1 + P2 + P3 ≤ 1/8)
    (hB : (1 - x) / 25 ≤ (1 - 2 * x) * (p1 + p2 + p3 + M))
    (hma : d / 25 ≤ (1 - 2 * x) * M) (hmb : x / 25 ≤ (1 - 2 * d) * M)
    (hT : M + P1 + P2 + P3 ≤ d * (1 - 2 * d) / 2)
    (hR1 : p1 + P1 + a12 + a13 ≤ 312/1000 * f1)
    (hR2 : p2 + P2 + a12 + a23 ≤ 312/1000 * f2)
    (hR3 : p3 + P3 + a13 + a23 ≤ 312/1000 * f3)
    (htest : ∀ ξ w1 w2 w3 : ℚ, 0 ≤ ξ → ξ ≤ 1 → 0 ≤ w1 → w1 ≤ 1 → 0 ≤ w2 → w2 ≤ 1 →
      0 ≤ w3 → w3 ≤ 1 → x * ξ + f1 * w1 + f2 * w2 + f3 * w3 + d = 1/2 →
      1/50 < ξ * (M + w1 * p1 + w2 * p2 + w3 * p3) + w1 * P1 + w2 * P2 + w3 * P3
        + w1 * w2 * a12 + w1 * w3 * a13 + w2 * w3 * a23) : False := by
  rcases le_total f2 f1 with o0 | o0
  · rcases le_total f3 f2 with o1 | o1
    · rcases le_total f3 f1 with o2 | o2
      · exact core_sorted x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 hx hxd hd0 hd1 hf1 hf2 hf3 (by linarith only [hsum]) hp1 hp2 hp3 hM ha12 ha13 ha23 hP1 hP2 hP3 (by linarith only [hE]) (by linarith only [hB]) hma hmb (by linarith only [hT]) (by linarith only [hR1]) (by linarith only [hR2]) (by linarith only [hR3])
          (fun ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' hs => by
            have := htest ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' (by linarith only [hs])
            linarith only [this])
          (by linarith only [o0, o1, o2]) (by linarith only [o0, o1, o2])
      · exact core_sorted x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 hx hxd hd0 hd1 hf1 hf2 hf3 (by linarith only [hsum]) hp1 hp2 hp3 hM ha12 ha13 ha23 hP1 hP2 hP3 (by linarith only [hE]) (by linarith only [hB]) hma hmb (by linarith only [hT]) (by linarith only [hR1]) (by linarith only [hR2]) (by linarith only [hR3])
          (fun ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' hs => by
            have := htest ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' (by linarith only [hs])
            linarith only [this])
          (by linarith only [o0, o1, o2]) (by linarith only [o0, o1, o2])
    · rcases le_total f3 f1 with o2 | o2
      · exact core_sorted x d f1 f3 f2 p1 p3 p2 M a13 a12 a23 P1 P3 P2 hx hxd hd0 hd1 hf1 hf3 hf2 (by linarith only [hsum]) hp1 hp3 hp2 hM ha13 ha12 ha23 hP1 hP3 hP2 (by linarith only [hE]) (by linarith only [hB]) hma hmb (by linarith only [hT]) (by linarith only [hR1]) (by linarith only [hR3]) (by linarith only [hR2])
          (fun ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' hs => by
            have := htest ξ w1 w3 w2 h0 h1 g1 g1' g3 g3' g2 g2' (by linarith only [hs])
            linarith only [this])
          (by linarith only [o0, o1, o2]) (by linarith only [o0, o1, o2])
      · exact core_sorted x d f3 f1 f2 p3 p1 p2 M a13 a23 a12 P3 P1 P2 hx hxd hd0 hd1 hf3 hf1 hf2 (by linarith only [hsum]) hp3 hp1 hp2 hM ha13 ha23 ha12 hP3 hP1 hP2 (by linarith only [hE]) (by linarith only [hB]) hma hmb (by linarith only [hT]) (by linarith only [hR3]) (by linarith only [hR1]) (by linarith only [hR2])
          (fun ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' hs => by
            have := htest ξ w2 w3 w1 h0 h1 g2 g2' g3 g3' g1 g1' (by linarith only [hs])
            linarith only [this])
          (by linarith only [o0, o1, o2]) (by linarith only [o0, o1, o2])
  · rcases le_total f3 f2 with o1 | o1
    · rcases le_total f3 f1 with o2 | o2
      · exact core_sorted x d f2 f1 f3 p2 p1 p3 M a12 a23 a13 P2 P1 P3 hx hxd hd0 hd1 hf2 hf1 hf3 (by linarith only [hsum]) hp2 hp1 hp3 hM ha12 ha23 ha13 hP2 hP1 hP3 (by linarith only [hE]) (by linarith only [hB]) hma hmb (by linarith only [hT]) (by linarith only [hR2]) (by linarith only [hR1]) (by linarith only [hR3])
          (fun ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' hs => by
            have := htest ξ w2 w1 w3 h0 h1 g2 g2' g1 g1' g3 g3' (by linarith only [hs])
            linarith only [this])
          (by linarith only [o0, o1, o2]) (by linarith only [o0, o1, o2])
      · exact core_sorted x d f2 f3 f1 p2 p3 p1 M a23 a12 a13 P2 P3 P1 hx hxd hd0 hd1 hf2 hf3 hf1 (by linarith only [hsum]) hp2 hp3 hp1 hM ha23 ha12 ha13 hP2 hP3 hP1 (by linarith only [hE]) (by linarith only [hB]) hma hmb (by linarith only [hT]) (by linarith only [hR2]) (by linarith only [hR3]) (by linarith only [hR1])
          (fun ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' hs => by
            have := htest ξ w3 w1 w2 h0 h1 g3 g3' g1 g1' g2 g2' (by linarith only [hs])
            linarith only [this])
          (by linarith only [o0, o1, o2]) (by linarith only [o0, o1, o2])
    · rcases le_total f3 f1 with o2 | o2
      · exact core_sorted x d f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3 hx hxd hd0 hd1 hf1 hf2 hf3 (by linarith only [hsum]) hp1 hp2 hp3 hM ha12 ha13 ha23 hP1 hP2 hP3 (by linarith only [hE]) (by linarith only [hB]) hma hmb (by linarith only [hT]) (by linarith only [hR1]) (by linarith only [hR2]) (by linarith only [hR3])
          (fun ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' hs => by
            have := htest ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' (by linarith only [hs])
            linarith only [this])
          (by linarith only [o0, o1, o2]) (by linarith only [o0, o1, o2])
      · exact core_sorted x d f3 f2 f1 p3 p2 p1 M a23 a13 a12 P3 P2 P1 hx hxd hd0 hd1 hf3 hf2 hf1 (by linarith only [hsum]) hp3 hp2 hp1 hM ha23 ha13 ha12 hP3 hP2 hP1 (by linarith only [hE]) (by linarith only [hB]) hma hmb (by linarith only [hT]) (by linarith only [hR3]) (by linarith only [hR2]) (by linarith only [hR1])
          (fun ξ w1 w2 w3 h0 h1 g1 g1' g2 g2' g3 g3' hs => by
            have := htest ξ w3 w2 w1 h0 h1 g3 g3' g2 g2' g1 g1' (by linarith only [hs])
            linarith only [this])
          (by linarith only [o0, o1, o2]) (by linarith only [o0, o1, o2])


set_option maxHeartbeats 1000000 in
theorem leaf : ∀ (n e d m : ℕ) (s : Fin 4 × Bool → ℕ) (b : (Fin 4 × Bool) → (Fin 4 × Bool) → ℕ),
  let a := fun j => s (j, false) + s (j, true)
  let row := fun i => ∑ j, b i j
  12 ≤ n → 29 * n ^ 2 < 250 * e → 8 * e ≤ n ^ 2 →
  s (0, true) = 0 → (∑ i, s i) = n → (∑ j, s (j, true)) = d →
  37 * n ≤ 125 * d → 1000 * d < 312 * n →
  a 3 ≤ a 2 → a 2 ≤ a 1 → a 1 ≤ a 0 → 2 * (a 1 + a 2) ≤ n → n ≤ 4 * a 0 → a 0 < d →
  29 * n < 200 * a 3 →
  (∀ j, j ≠ 0 → n ^ 2 * a j < 25 * (n - 2 * a 0) * (b (0, false) (j, false) + b (0, false) (j, true))) →
  n ^ 2 * d < 25 * (n - 2 * a 0) * m → n ^ 2 * a 0 < 25 * (n - 2 * d) * m →
  (∑ j, b (0, false) (j, true)) = m →
  (∀ i j, b i j = b j i ∧ b i j ≤ s i * s j) →
  (∀ i j, i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true) → b i j = 0) →
  (∑ i, row i) = 2 * e → (∀ i, 1000 * row i ≤ 312 * n * s i) →
  2 * (∑ j, row (j, true)) ≤ d * (n - 2 * d) →
  (∀ w : Fin 4 × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (s i : ℚ) * w i →
    (n : ℚ) ^ 2 < 25 * ∑ i, ∑ j, (b i j : ℚ) * w i * w j) →
  False := by
  intro n e d m s b a row hn12 _ he8 hs0 hsum hdsum hd0 hd1 _ _ _ _ hx4 hxd _ hbeta hma hmb hmdef
    hb hz hrow2e hrowcap hTrow htest
  -- rational matrix
  set B : Fin 4 × Bool → Fin 4 × Bool → ℚ := fun i j => (b i j : ℚ) with hBdef
  have hBs : ∀ i j, B i j = B j i := fun i j => by simp only [B, (hb i j).1]
  have hBz : ∀ i j : Fin 4 × Bool, i.1 = j.1 ∨ (i.2 = true ∧ j.2 = true) → B i j = 0 :=
    fun i j h => by simp only [B, hz i j h, Nat.cast_zero]
  have hB0 : ∀ j, B (0, true) j = 0 := fun j => by
    have h := (hb (0, true) j).2
    rw [hs0, zero_mul, Nat.le_zero] at h
    simp only [B, h, Nat.cast_zero]
  have hBnn : ∀ i j, 0 ≤ B i j := fun i j => Nat.cast_nonneg _
  -- masses
  have hn : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hmass : (s (0, false) : ℚ) + s (1, false) + s (2, false) + s (3, false) + d = (n : ℚ) := by
    have h1 : ((∑ i, s i : ℕ) : ℚ) = (n : ℚ) := by rw [hsum]
    have h2 : ((∑ j, s (j, true) : ℕ) : ℚ) = d := by rw [hdsum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, Nat.cast_add] at h1 h2
    rw [hs0, Nat.cast_zero] at h1 h2
    linarith
  have ha0 : a 0 = s (0, false) := by simp only [a, hs0, add_zero]
  have hx4q : (n : ℚ) ≤ 4 * (s (0, false) : ℚ) := by
    have : n ≤ 4 * s (0, false) := by rw [← ha0]; exact hx4
    have h' : ((n : ℕ) : ℚ) ≤ ((4 * s (0, false) : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at h'; exact h'
  have hxdq : (s (0, false) : ℚ) ≤ d := by
    have : s (0, false) ≤ d := by rw [← ha0]; exact hxd.le
    exact_mod_cast this
  have hd0q : 37 * (n : ℚ) ≤ 125 * (d : ℚ) := by
    have h' : ((37 * n : ℕ) : ℚ) ≤ ((125 * d : ℕ) : ℚ) := by exact_mod_cast hd0
    push_cast at h'; exact h'
  have hd1q : 1000 * (d : ℚ) ≤ 312 * (n : ℚ) := by
    have h' : ((1000 * d : ℕ) : ℚ) ≤ ((312 * n : ℕ) : ℚ) := by exact_mod_cast hd1.le
    push_cast at h'; exact h'
  -- subtraction casts
  have h2a : 2 * a 0 ≤ n := by
    have : 1000 * d < 312 * n := hd1
    omega
  have h2d : 2 * d ≤ n := by omega
  have hsubA : ((n - 2 * a 0 : ℕ) : ℚ) = (n : ℚ) - 2 * s (0, false) := by
    rw [Nat.cast_sub h2a, ha0]; push_cast; ring
  have hsubD : ((n - 2 * d : ℕ) : ℚ) = (n : ℚ) - 2 * d := by
    rw [Nat.cast_sub h2d]; push_cast; ring
  -- edge aggregates (unnormalised)
  have hm : (m : ℚ) = B (0, false) (1, true) + B (0, false) (2, true) + B (0, false) (3, true) := by
    have h : ((∑ j, b (0, false) (j, true) : ℕ) : ℚ) = m := by rw [hmdef]
    simp only [Fin.sum_univ_four, Nat.cast_add] at h
    have h00 : (b (0, false) (0, true) : ℚ) = 0 := hBz _ _ (Or.inl rfl)
    rw [h00, zero_add] at h
    rw [← h]
  -- total edges
  have hquad1 := quad_expand B (fun _ => (1 : ℚ)) hBs hBz hB0
  have htot : ∑ i, ∑ j, B i j * (fun _ => (1 : ℚ)) i * (fun _ => (1 : ℚ)) j = 2 * e := by
    simp only [mul_one, B]
    have : ((∑ i, row i : ℕ) : ℚ) = 2 * e := by rw [hrow2e]; push_cast; ring
    rw [← this]; simp only [row, Nat.cast_sum]
  have heq : (8 : ℚ) * e ≤ (n : ℚ) ^ 2 := by exact_mod_cast he8
  -- beta sum
  have hb1 := hbeta 1 (by decide)
  have hb2 := hbeta 2 (by decide)
  have hb3 := hbeta 3 (by decide)
  have hbq : ∀ j : Fin 4, j ≠ 0 → (n : ℚ) ^ 2 * ((s (j, false) : ℚ) + s (j, true)) <
      25 * ((n : ℚ) - 2 * s (0, false)) * (B (0, false) (j, false) + B (0, false) (j, true)) := by
    intro j hj
    have h := hbeta j hj
    have h' : ((n ^ 2 * a j : ℕ) : ℚ) < ((25 * (n - 2 * a 0) * (b (0, false) (j, false) + b (0, false) (j, true)) : ℕ) : ℚ) := by
      exact_mod_cast h
    simp only [a, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at h'
    rw [hsubA] at h'
    simpa [B] using h'
  have hTsum : (s (1, true) : ℚ) + s (2, true) + s (3, true) = d := by
    have h2 : ((∑ j, s (j, true) : ℕ) : ℚ) = d := by rw [hdsum]
    simp only [Fin.sum_univ_four, Nat.cast_add] at h2
    rw [hs0, Nat.cast_zero, zero_add] at h2
    exact h2
  have hBsum : (n : ℚ) ^ 2 * ((n : ℚ) - s (0, false)) < 25 * ((n : ℚ) - 2 * s (0, false)) *
      (B (0, false) (1, false) + B (0, false) (2, false) + B (0, false) (3, false) + (m : ℚ)) := by
    have e1 := hbq 1 (by decide)
    have e2 := hbq 2 (by decide)
    have e3 := hbq 3 (by decide)
    rw [hm]
    have hsj : (s (1, false) : ℚ) + s (1, true) + ((s (2, false) : ℚ) + s (2, true)) +
        ((s (3, false) : ℚ) + s (3, true)) = (n : ℚ) - s (0, false) := by linarith only [hTsum, hmass]
    have hsq : (n : ℚ) ^ 2 * ((n : ℚ) - s (0, false)) = (n : ℚ) ^ 2 * ((s (1, false) : ℚ) + s (1, true))
        + (n : ℚ) ^ 2 * ((s (2, false) : ℚ) + s (2, true)) + (n : ℚ) ^ 2 * ((s (3, false) : ℚ) + s (3, true)) := by
      rw [← hsj]; ring
    rw [hsq]
    linarith only [e1, e2, e3]
  have hmaq : (n : ℚ) ^ 2 * d < 25 * ((n : ℚ) - 2 * s (0, false)) * m := by
    have h' : ((n ^ 2 * d : ℕ) : ℚ) < ((25 * (n - 2 * a 0) * m : ℕ) : ℚ) := by exact_mod_cast hma
    push_cast at h'; rw [hsubA] at h'; linarith
  have hmbq : (n : ℚ) ^ 2 * s (0, false) < 25 * ((n : ℚ) - 2 * d) * m := by
    have h' : ((n ^ 2 * a 0 : ℕ) : ℚ) < ((25 * (n - 2 * d) * m : ℕ) : ℚ) := by exact_mod_cast hmb
    push_cast at h'; rw [hsubD, ha0] at h'
    exact h'
  have hr1 := row_expand1 B hBs hBz hB0
  have hr2 := row_expand2 B hBs hBz hB0
  have hr3 := row_expand3 B hBs hBz hB0
  have htr := trow_expand B hBs hBz hB0
  have hrc : ∀ k : Fin 4, 1000 * (∑ j, B (k, false) j) ≤ 312 * (n : ℚ) * s (k, false) := by
    intro k
    have h := hrowcap (k, false)
    have h' : ((1000 * row (k, false) : ℕ) : ℚ) ≤ ((312 * n * s (k, false) : ℕ) : ℚ) := by
      exact_mod_cast h
    simp only [row, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h'
    simpa [B] using h'
  have hTq : 2 * (∑ j : Fin 4, ∑ i, B (j, true) i) ≤ (d : ℚ) * ((n : ℚ) - 2 * d) := by
    have h' : ((2 * ∑ j, row (j, true) : ℕ) : ℚ) ≤ ((d * (n - 2 * d) : ℕ) : ℚ) := by
      exact_mod_cast hTrow
    simp only [row, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at h'
    rw [hsubD] at h'
    simpa [B] using h'
  have hr1' := hrc 1
  have hr2' := hrc 2
  have hr3' := hrc 3
  rw [hr1] at hr1'
  rw [hr2] at hr2'
  rw [hr3] at hr3'
  rw [htr] at hTq
  rw [hquad1] at htot
  have hn0 : (n : ℚ) ≠ 0 := ne_of_gt hn
  have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  have hn3 : (0 : ℚ) < (n : ℚ) ^ 3 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = (s (0, false) : ℚ) / n := ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ y : ℚ, y = (d : ℚ) / n := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ y : ℚ, y = (s (1, false) : ℚ) / n := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ y : ℚ, y = (s (2, false) : ℚ) / n := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ y : ℚ, y = (s (3, false) : ℚ) / n := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ y : ℚ, y = B (0, false) (1, false) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ y : ℚ, y = B (0, false) (2, false) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ y : ℚ, y = B (0, false) (3, false) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ y : ℚ, y = (m : ℚ) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨a12, ha12⟩ : ∃ y : ℚ, y = B (1, false) (2, false) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨a13, ha13⟩ : ∃ y : ℚ, y = B (1, false) (3, false) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨a23, ha23⟩ : ∃ y : ℚ, y = B (2, false) (3, false) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ y : ℚ, y = (B (1, false) (2, true) + B (1, false) (3, true)) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ y : ℚ, y = (B (2, false) (1, true) + B (2, false) (3, true)) / n ^ 2 := ⟨_, rfl⟩
  obtain ⟨P3, hP3⟩ : ∃ y : ℚ, y = (B (3, false) (1, true) + B (3, false) (2, true)) / n ^ 2 := ⟨_, rfl⟩
  have eX : (s (0, false) : ℚ) = x * n := by rw [hx]; field_simp
  have eD : (d : ℚ) = dd * n := by rw [hdd]; field_simp
  have eF1 : (s (1, false) : ℚ) = f1 * n := by rw [hf1]; field_simp
  have eF2 : (s (2, false) : ℚ) = f2 * n := by rw [hf2]; field_simp
  have eF3 : (s (3, false) : ℚ) = f3 * n := by rw [hf3]; field_simp
  have ep1 : B (0, false) (1, false) = p1 * n ^ 2 := by rw [hp1]; field_simp
  have ep2 : B (0, false) (2, false) = p2 * n ^ 2 := by rw [hp2]; field_simp
  have ep3 : B (0, false) (3, false) = p3 * n ^ 2 := by rw [hp3]; field_simp
  have eM : (m : ℚ) = M * n ^ 2 := by rw [hMd]; field_simp
  have eM3 : B (0, false) (3, true) = M * n ^ 2 - B (0, false) (1, true) - B (0, false) (2, true) := by
    rw [← eM, hm]; ring
  have e12 : B (1, false) (2, false) = a12 * n ^ 2 := by rw [ha12]; field_simp
  have e13 : B (1, false) (3, false) = a13 * n ^ 2 := by rw [ha13]; field_simp
  have e23 : B (2, false) (3, false) = a23 * n ^ 2 := by rw [ha23]; field_simp
  have eP1 : B (1, false) (3, true) = P1 * n ^ 2 - B (1, false) (2, true) := by
    rw [hP1]; field_simp; ring
  have eP2 : B (2, false) (3, true) = P2 * n ^ 2 - B (2, false) (1, true) := by
    rw [hP2]; field_simp; ring
  have eP3 : B (3, false) (2, true) = P3 * n ^ 2 - B (3, false) (1, true) := by
    rw [hP3]; field_simp; ring
  have nnB := fun i j => hBnn i j
  have cancel2 : ∀ u v : ℚ, (n : ℚ) ^ 2 * u ≤ (n : ℚ) ^ 2 * v → u ≤ v :=
    fun u v h => le_of_mul_le_mul_left h hn2
  have cancel1 : ∀ u v : ℚ, (n : ℚ) * u ≤ (n : ℚ) * v → u ≤ v :=
    fun u v h => le_of_mul_le_mul_left h hn
  have cancel3 : ∀ u v : ℚ, (n : ℚ) ^ 3 * u ≤ (n : ℚ) ^ 3 * v → u ≤ v :=
    fun u v h => le_of_mul_le_mul_left h hn3
  have hmassn := hmass
  rw [eX, eF1, eF2, eF3, eD] at hmassn
  simp only [eX] at hx4q hxdq hBsum hmaq hmbq
  simp only [eD] at hxdq hd0q hd1q hmaq hmbq hTq
  simp only [eF1] at hr1'
  simp only [eF2] at hr2'
  simp only [eF3] at hr3'
  simp only [eM] at hBsum hmaq hmbq
  simp only [ep1, ep2, ep3, e12, e13, e23, eP1, eP2, eP3, eM3] at hBsum hr1' hr2' hr3' htot hTq
  apply core x dd f1 f2 f3 p1 p2 p3 M a12 a13 a23 P1 P2 P3
  · exact cancel1 _ _ (by linarith only [hx4q])
  · exact cancel1 _ _ (by linarith only [hxdq])
  · exact cancel1 _ _ (by linarith only [hd0q])
  · exact cancel1 _ _ (by linarith only [hd1q])
  · rw [hf1]; positivity
  · rw [hf2]; positivity
  · rw [hf3]; positivity
  · have h : (x + dd + f1 + f2 + f3) * (n : ℚ) = 1 * (n : ℚ) := by linarith only [hmassn]
    exact mul_right_cancel₀ hn0 h
  · rw [hp1]; exact div_nonneg (nnB _ _) (by positivity)
  · rw [hp2]; exact div_nonneg (nnB _ _) (by positivity)
  · rw [hp3]; exact div_nonneg (nnB _ _) (by positivity)
  · rw [hMd]; positivity
  · rw [ha12]; exact div_nonneg (nnB _ _) (by positivity)
  · rw [ha13]; exact div_nonneg (nnB _ _) (by positivity)
  · rw [ha23]; exact div_nonneg (nnB _ _) (by positivity)
  · rw [hP1]; exact div_nonneg (add_nonneg (nnB _ _) (nnB _ _)) (by positivity)
  · rw [hP2]; exact div_nonneg (add_nonneg (nnB _ _) (nnB _ _)) (by positivity)
  · rw [hP3]; exact div_nonneg (add_nonneg (nnB _ _) (nnB _ _)) (by positivity)
  · exact cancel2 _ _ (by linarith only [htot, heq])
  · exact cancel3 _ _ (by linarith only [hBsum])
  · exact cancel3 _ _ (by linarith only [hmaq])
  · exact cancel3 _ _ (by linarith only [hmbq])
  · exact cancel2 _ _ (by linarith only [hTq])
  · exact cancel2 _ _ (by linarith only [hr1'])
  · exact cancel2 _ _ (by linarith only [hr2'])
  · exact cancel2 _ _ (by linarith only [hr3'])
  · intro ξ w1 w2 w3 hξ0 hξ1 hw10 hw11 hw20 hw21 hw30 hw31 hmass1
    let W : Fin 4 × Bool → ℚ := fun i =>
      if i.2 then 1 else if i.1 = 0 then ξ else if i.1 = 1 then w1 else if i.1 = 2 then w2 else w3
    have hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1 := by
      intro i
      rcases i with ⟨i, t⟩
      fin_cases i <;> cases t <;> simp [W] <;> constructor <;> linarith
    have hWs : ((n / 2 : ℕ) : ℚ) ≤ ∑ i, (s i : ℚ) * W i := by
      have hfl : ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) / 2 := Nat.cast_div_le
      have hsumW : ∑ i, (s i : ℚ) * W i = (n : ℚ) / 2 := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fintype.sum_bool, W]
        simp
        rw [hs0]
        have h2 : (s (1, true) : ℚ) + s (2, true) + s (3, true) = d := hTsum
        rw [eX, eF1, eF2, eF3] 
        rw [eD] at h2
        push_cast
        linear_combination (n : ℚ) * hmass1 + h2
      rw [hsumW]; exact hfl
    have h := htest W hW hWs
    have hq := quad_expand B W hBs hBz hB0
    have v0 : W (0, false) = ξ := by simp [W]
    have v1 : W (1, false) = w1 := by simp [W]
    have v2 : W (2, false) = w2 := by simp [W]
    have v3 : W (3, false) = w3 := by simp [W]
    have u1 : W (1, true) = 1 := by simp [W]
    have u2 : W (2, true) = 1 := by simp [W]
    have u3 : W (3, true) = 1 := by simp [W]
    rw [v0, v1, v2, v3, u1, u2, u3] at hq
    simp only [B] at hq
    rw [hq] at h
    have ep1' : (b (0, false) (1, false) : ℚ) = p1 * (n : ℚ) ^ 2 := ep1
    have ep2' : (b (0, false) (2, false) : ℚ) = p2 * (n : ℚ) ^ 2 := ep2
    have ep3' : (b (0, false) (3, false) : ℚ) = p3 * (n : ℚ) ^ 2 := ep3
    have e12' : (b (1, false) (2, false) : ℚ) = a12 * (n : ℚ) ^ 2 := e12
    have e13' : (b (1, false) (3, false) : ℚ) = a13 * (n : ℚ) ^ 2 := e13
    have e23' : (b (2, false) (3, false) : ℚ) = a23 * (n : ℚ) ^ 2 := e23
    have eP1' : (b (1, false) (3, true) : ℚ) = P1 * (n : ℚ) ^ 2 - (b (1, false) (2, true) : ℚ) := eP1
    have eP2' : (b (2, false) (3, true) : ℚ) = P2 * (n : ℚ) ^ 2 - (b (2, false) (1, true) : ℚ) := eP2
    have eP3' : (b (3, false) (2, true) : ℚ) = P3 * (n : ℚ) ^ 2 - (b (3, false) (1, true) : ℚ) := eP3
    have eM3' : (b (0, false) (3, true) : ℚ) = M * (n : ℚ) ^ 2 - (b (0, false) (1, true) : ℚ) - (b (0, false) (2, true) : ℚ) := eM3
    rw [ep1', ep2', ep3', e12', e13', e23', eP1', eP2', eP3', eM3'] at h
    have key : (n : ℚ) ^ 2 * (1 / 50) < (n : ℚ) ^ 2 * (ξ * (M + w1 * p1 + w2 * p2 + w3 * p3)
        + w1 * P1 + w2 * P2 + w3 * P3 + w1 * w2 * a12 + w1 * w3 * a13 + w2 * w3 * a23) := by
      linarith only [h]
    exact lt_of_mul_lt_mul_left key hn2.le


end Erdos128LeafA

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := Erdos128LeafA.leaf
