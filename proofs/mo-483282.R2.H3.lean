import OMAReductions.R_mo_483282_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_483282_R2_H3

open OMA.S_mo_483282 (Point Coefficients Atlas IndexOne
  VectorField pairing normSq FutureArc GloballyHyperbolic partialAt christoffel)
open Set Filter Metric
open scoped ContDiff Topology BigOperators Matrix

section Algebra

variable {d : ℕ}

def e0 (d : ℕ) : Point (d + 1) := Pi.single 0 1

def eta (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => if i = j then (if i = 0 then -1 else 1) else 0

def spatialNormSq {d : ℕ} (v : Point (d + 1)) : ℝ :=
  ∑ i : Fin d, (v i.succ) ^ 2

noncomputable def coneNorm {d : ℕ} (v : Point (d + 1)) : ℝ :=
  Real.sqrt (spatialNormSq v) + 2 * |v 0|

lemma spatialNormSq_nonneg (v : Point (d + 1)) : 0 ≤ spatialNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pairing_eta (v w : Point (d + 1)) :
    pairing (eta d) v w = -(v 0) * w 0 + ∑ i : Fin d, v i.succ * w i.succ := by
  unfold pairing eta
  have h1 : ∀ i : Fin (d + 1),
      (∑ j : Fin (d + 1), (if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0) * v i * w j) =
      (if i = 0 then (-1 : ℝ) else 1) * v i * w i := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [Matrix.of_apply, h1]
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

lemma pairing_symm_of_indexOne {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IndexOne d G) (v w : Point (d + 1)) :
    pairing G v w = pairing G w v := by
  obtain ⟨B, hB⟩ := hG
  change (∑ i, ∑ j, G i j * v i * w j) = ∑ i, ∑ j, G i j * w i * v j
  rw [hB v w, hB w v]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => by ring

lemma entry_symm_of_indexOne {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IndexOne d G) (i j : Fin (d + 1)) : G i j = G j i := by
  have h := pairing_symm_of_indexOne hG (Pi.single i 1) (Pi.single j 1)
  simpa [pairing, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using h

lemma pairing_single_single (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (i j : Fin (d + 1)) :
    pairing G (Pi.single i 1) (Pi.single j 1) = G i j := by
  simp [pairing, Pi.single_apply, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma pairing_add_left (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (u v w : Point (d + 1)) :
    pairing G (u + v) w = pairing G u w + pairing G v w := by
  simp only [pairing, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma pairing_add_right (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (u v w : Point (d + 1)) :
    pairing G u (v + w) = pairing G u v + pairing G u w := by
  simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma pairing_smul_left (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a : ℝ) (u w : Point (d + 1)) :
    pairing G (a • u) w = a * pairing G u w := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma pairing_smul_right (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (a : ℝ) (u w : Point (d + 1)) :
    pairing G u (a • w) = a * pairing G u w := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma pairing_zero_left (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (w : Point (d + 1)) :
    pairing G 0 w = 0 := by
  simp [pairing]

lemma pairing_zero_right (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (u : Point (d + 1)) :
    pairing G u 0 = 0 := by
  simp [pairing]

lemma pairing_neg_left (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (u w : Point (d + 1)) :
    pairing G (-u) w = -pairing G u w := by
  simpa using pairing_smul_left G (-1) u w

lemma pairing_neg_right (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (u w : Point (d + 1)) :
    pairing G u (-w) = -pairing G u w := by
  simpa using pairing_smul_right G (-1) u w

lemma det_ne_zero_of_indexOne {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IndexOne d G) : G.det ≠ 0 := by
  obtain ⟨B, hB⟩ := hG
  intro hdet
  obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpair : ∀ w, pairing G v w = 0 := by
    intro w
    have hsymm := entry_symm_of_indexOne ⟨B, hB⟩
    have hcalc : pairing G v w = ∑ j, w j * (G.mulVec v) j := by
      unfold pairing
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsymm i j]; ring
    rw [hcalc, hGv]
    simp
  have hBv0 : B v = 0 := by
    ext k
    by_cases hk : k = 0
    · subst hk
      have h0 := hpair (B.symm (Pi.single 0 1))
      have := hB v (B.symm (Pi.single 0 1))
      change pairing G v (B.symm (Pi.single 0 1)) = _ at this
      rw [h0] at this
      simp [LinearEquiv.apply_symm_apply, Fin.succ_ne_zero] at this
      exact this
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have hi := hpair (B.symm (Pi.single i.succ 1))
      have := hB v (B.symm (Pi.single i.succ 1))
      change pairing G v (B.symm (Pi.single i.succ 1)) = _ at this
      rw [hi] at this
      simp [LinearEquiv.apply_symm_apply, Pi.single_apply, Fin.succ_ne_zero,
        Finset.sum_ite_eq', Fin.succ_inj] at this
      exact this.symm
  exact hv0 (B.injective (by simp [hBv0]))

lemma lorentz_cauchy_schwarz_nonpos_aux {B : Point (d + 1) ≃ₗ[ℝ] Point (d + 1)}
    {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hB : ∀ v w, pairing G v w = -(B v 0) * B w 0 + ∑ i : Fin d, B v i.succ * B w i.succ)
    {v w : Point (d + 1)}
    (hv : pairing G v v ≤ 0) (hw : pairing G w w ≤ 0)
    (hv0 : 0 ≤ B v 0) (hw0 : 0 ≤ B w 0) :
    pairing G v w ≤ 0 := by
  rw [hB] at hv hw ⊢
  have hv' : ∑ i : Fin d, (B v i.succ) ^ 2 ≤ (B v 0) ^ 2 := by
    have : ∑ i : Fin d, B v i.succ * B v i.succ ≤ B v 0 * B v 0 := by linarith
    simpa [sq] using this
  have hw' : ∑ i : Fin d, (B w i.succ) ^ 2 ≤ (B w 0) ^ 2 := by
    have : ∑ i : Fin d, B w i.succ * B w i.succ ≤ B w 0 * B w 0 := by linarith
    simpa [sq] using this
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => B v i.succ)
    (fun i : Fin d => B w i.succ)
  have hsq : (∑ i : Fin d, B v i.succ * B w i.succ) ^ 2 ≤ (B v 0 * B w 0) ^ 2 := by
    calc (∑ i : Fin d, B v i.succ * B w i.succ) ^ 2
        ≤ (∑ i : Fin d, (B v i.succ) ^ 2) * (∑ i : Fin d, (B w i.succ) ^ 2) := hcs
      _ ≤ (B v 0) ^ 2 * (B w 0) ^ 2 :=
          mul_le_mul hv' hw' (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = (B v 0 * B w 0) ^ 2 := by ring
  have hle : ∑ i : Fin d, B v i.succ * B w i.succ ≤ B v 0 * B w 0 := by
    have h1 := sq_le_sq.mp hsq
    rw [abs_of_nonneg (mul_nonneg hv0 hw0)] at h1
    exact (le_abs_self _).trans h1
  linarith

lemma lorentz_cauchy_schwarz_neg_aux {B : Point (d + 1) ≃ₗ[ℝ] Point (d + 1)}
    {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hB : ∀ v w, pairing G v w = -(B v 0) * B w 0 + ∑ i : Fin d, B v i.succ * B w i.succ)
    {v w : Point (d + 1)}
    (hv : pairing G v v ≤ 0) (hvne : v ≠ 0) (hw : pairing G w w < 0)
    (hv0 : 0 ≤ B v 0) (hw0 : 0 < B w 0) :
    pairing G v w < 0 := by
  rw [hB] at hv hw ⊢
  have hv' : ∑ i : Fin d, (B v i.succ) ^ 2 ≤ (B v 0) ^ 2 := by
    have : ∑ i : Fin d, B v i.succ * B v i.succ ≤ B v 0 * B v 0 := by linarith
    simpa [sq] using this
  have hw' : ∑ i : Fin d, (B w i.succ) ^ 2 < (B w 0) ^ 2 := by
    have : ∑ i : Fin d, B w i.succ * B w i.succ < B w 0 * B w 0 := by linarith
    simpa [sq] using this
  have hv0pos : 0 < B v 0 := by
    rcases hv0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hsum0 : ∑ i : Fin d, (B v i.succ) ^ 2 = 0 := by
        apply le_antisymm
        · simpa [← heq] using hv'
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hBv0 : B v = 0 := by
        ext k
        by_cases hk : k = 0
        · subst hk; exact heq.symm
        · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk
          have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (B v j.succ))).mp
            hsum0 i (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp hi
      exact hvne (B.injective (by simp [hBv0]))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => B v i.succ)
    (fun i : Fin d => B w i.succ)
  have hsq : (∑ i : Fin d, B v i.succ * B w i.succ) ^ 2 < (B v 0 * B w 0) ^ 2 := by
    calc (∑ i : Fin d, B v i.succ * B w i.succ) ^ 2
        ≤ (∑ i : Fin d, (B v i.succ) ^ 2) * (∑ i : Fin d, (B w i.succ) ^ 2) := hcs
      _ ≤ (B v 0) ^ 2 * (∑ i : Fin d, (B w i.succ) ^ 2) :=
          mul_le_mul_of_nonneg_right hv' (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ < (B v 0) ^ 2 * (B w 0) ^ 2 := mul_lt_mul_of_pos_left hw' (sq_pos_of_pos hv0pos)
      _ = (B v 0 * B w 0) ^ 2 := by ring
  have hlt : ∑ i : Fin d, B v i.succ * B w i.succ < B v 0 * B w 0 := by
    have h1 := sq_lt_sq.mp hsq
    rw [abs_of_pos (mul_pos hv0pos hw0)] at h1
    exact lt_of_le_of_lt (le_abs_self _) h1
  linarith

lemma indexOne_oriented {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IndexOne d G) {t : Point (d + 1)} (ht : pairing G t t < 0) :
    ∃ B : Point (d + 1) ≃ₗ[ℝ] Point (d + 1),
      (∀ v w, pairing G v w = -(B v 0) * B w 0 + ∑ i : Fin d, B v i.succ * B w i.succ) ∧
      0 < B t 0 := by
  obtain ⟨B, hB⟩ := hG
  have hBt : B t 0 ≠ 0 := by
    intro h0
    have := hB t t
    change pairing G t t = _ at this
    rw [h0] at this
    have hnn : 0 ≤ ∑ i : Fin d, B t i.succ * B t i.succ :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith
  rcases lt_or_gt_of_ne hBt with hneg | hpos
  · refine ⟨B.trans (LinearEquiv.neg ℝ), ?_, ?_⟩
    · intro v w
      change (∑ i, ∑ j, G i j * v i * w j) = _
      rw [hB v w]
      simp [mul_neg, neg_mul]
    · simp; linarith
  · exact ⟨B, hB, hpos⟩

lemma pairing_neg_of_causal_timelike {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IndexOne d G) {t v w : Point (d + 1)}
    (ht : pairing G t t < 0)
    (hv : pairing G v v ≤ 0) (hvt : pairing G v t ≤ 0) (hvne : v ≠ 0)
    (hw : pairing G w w < 0) (hwt : pairing G w t < 0) :
    pairing G v w < 0 := by
  obtain ⟨B, hB, hBt⟩ := indexOne_oriented hG ht
  have hv0 : 0 ≤ B v 0 := by
    by_contra hneg
    push Not at hneg
    have h1 := lorentz_cauchy_schwarz_neg_aux hB (v := -v) (w := t)
      (by rw [pairing_neg_left, pairing_neg_right, neg_neg]; exact hv)
      (neg_ne_zero.mpr hvne) ht (by simp; linarith) hBt
    rw [pairing_neg_left] at h1
    linarith
  have hw0 : 0 < B w 0 := by
    have hwne : w ≠ 0 := by
      rintro rfl; rw [pairing_zero_left] at hw; exact lt_irrefl _ hw
    by_contra hle
    push Not at hle
    have h1 := lorentz_cauchy_schwarz_neg_aux hB (v := -w) (w := t)
      (by rw [pairing_neg_left, pairing_neg_right, neg_neg]; exact hw.le)
      (neg_ne_zero.mpr hwne) ht (by simp; linarith) hBt
    rw [pairing_neg_left] at h1
    linarith
  exact lorentz_cauchy_schwarz_neg_aux hB hv hvne hw hv0 hw0

lemma pairing_ne_zero_of_causal_ne_zero {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IndexOne d G) {t v : Point (d + 1)}
    (ht : pairing G t t < 0) (hv : pairing G v v ≤ 0) (hvne : v ≠ 0) :
    pairing G v t ≠ 0 := by
  obtain ⟨B, hB, hBt⟩ := indexOne_oriented hG ht
  rcases le_total 0 (B v 0) with hpos | hneg
  · exact (lorentz_cauchy_schwarz_neg_aux hB hv hvne ht hpos hBt).ne
  · have h1 := lorentz_cauchy_schwarz_neg_aux hB (v := -v) (w := t)
      (by rw [pairing_neg_left, pairing_neg_right, neg_neg]; exact hv)
      (neg_ne_zero.mpr hvne) ht (by simp; linarith) hBt
    rw [pairing_neg_left] at h1
    linarith

lemma pairing_lt_zero_of_le_zero_ne_zero {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hG : IndexOne d G) {t v : Point (d + 1)}
    (ht : pairing G t t < 0) (hv : pairing G v v ≤ 0) (hvt : pairing G v t ≤ 0) (hvne : v ≠ 0) :
    pairing G v t < 0 :=
  lt_of_le_of_ne hvt (pairing_ne_zero_of_causal_ne_zero hG ht hv hvne)

end Algebra

section Normalization

lemma H3_of_normalized
    (hnorm : ∀ (d : ℕ) (r : ℝ), 0 < r → ∀ (g : Coefficients (d + 1)),
      g 0 = eta d →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r)) →
      (∀ x ∈ Metric.ball 0 r, IndexOne d (g x)) →
      ∃ (D : TopologicalSpace.Opens (Point (d + 1))) (h : (0 : Point (d + 1)) ∈ D),
        IsPreconnected (D : Set (Point (d + 1))) ∧
        (D : Set (Point (d + 1))) ⊆ Metric.ball 0 r ∧
        GloballyHyperbolic (fun _ => D.openPartialHomeomorphSubtypeCoe ⟨⟨0, h⟩⟩) (fun _ => g)) :
    OMA.R_mo_483282_R2.H3 := by
  intro d r hr g hsmooth hind
  obtain ⟨B, hB⟩ := hind 0 (Metric.mem_ball_self hr)
  let Be : Point (d + 1) ≃L[ℝ] Point (d + 1) := B.toContinuousLinearEquiv
  let g' : Coefficients (d + 1) := fun y =>
    Matrix.of fun i j => pairing (g (Be.symm y)) (Be.symm (Pi.single i 1)) (Be.symm (Pi.single j 1))
  have hpair' : ∀ y u w, pairing (g' y) u w = pairing (g (Be.symm y)) (Be.symm u) (Be.symm w) := by
    intro y u w
    have hu : u = ∑ i : Fin (d + 1), u i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hw : w = ∑ j : Fin (d + 1), w j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hBu : Be.symm u = ∑ i : Fin (d + 1), u i • Be.symm (Pi.single i 1) := by
      conv_lhs => rw [hu]
      simp [map_sum, map_smul]
    have hBw : Be.symm w = ∑ j : Fin (d + 1), w j • Be.symm (Pi.single j 1) := by
      conv_lhs => rw [hw]
      simp [map_sum, map_smul]
    rw [hBu, hBw]
    simp only [pairing, g', Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i, ∑ j, (∑ a, ∑ b, g (Be.symm y) a b * Be.symm (Pi.single i 1) a *
            Be.symm (Pi.single j 1) b) * u i * w j
        = ∑ i, ∑ j, ∑ a, ∑ b, g (Be.symm y) a b * (u i * Be.symm (Pi.single i 1) a) *
            (w j * Be.symm (Pi.single j 1) b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a, ∑ b, ∑ i, ∑ j, g (Be.symm y) a b * (u i * Be.symm (Pi.single i 1) a) *
            (w j * Be.symm (Pi.single j 1) b) := by
          trans ∑ i, ∑ a, ∑ j, ∑ b, g (Be.symm y) a b * (u i * Be.symm (Pi.single i 1) a) *
              (w j * Be.symm (Pi.single j 1) b)
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          trans ∑ a, ∑ i, ∑ j, ∑ b, g (Be.symm y) a b * (u i * Be.symm (Pi.single i 1) a) *
              (w j * Be.symm (Pi.single j 1) b)
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun a _ => ?_
          trans ∑ i, ∑ b, ∑ j, g (Be.symm y) a b * (u i * Be.symm (Pi.single i 1) a) *
              (w j * Be.symm (Pi.single j 1) b)
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          exact Finset.sum_comm
      _ = ∑ a, ∑ b, g (Be.symm y) a b * (∑ i, u i * Be.symm (Pi.single i 1) a) *
            (∑ j, w j * Be.symm (Pi.single j 1) b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          conv_rhs => arg 1; rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [Finset.mul_sum]
  have hg'0 : g' 0 = eta d := by
    ext i j
    have h1 := hpair' 0 (Pi.single i 1) (Pi.single j 1)
    rw [pairing_single_single] at h1
    rw [h1, map_zero]
    have h2 := hB (Be.symm (Pi.single i 1)) (Be.symm (Pi.single j 1))
    change pairing (g 0) _ _ = _ at h2
    rw [h2]
    have hBi : B (Be.symm (Pi.single i 1)) = Pi.single i 1 := Be.apply_symm_apply _
    have hBj : B (Be.symm (Pi.single j 1)) = Pi.single j 1 := Be.apply_symm_apply _
    rw [hBi, hBj, ← pairing_eta, pairing_single_single]
  have hcont0 : ContinuousAt Be.symm 0 := Be.symm.continuous.continuousAt
  obtain ⟨r', hr', hr'sub⟩ := Metric.mem_nhds_iff.mp
    (hcont0.preimage_mem_nhds (by simpa [map_zero] using Metric.ball_mem_nhds (0 : Point (d + 1)) hr))
  have hsmooth' : ∀ i j, ContDiffOn ℝ ∞ (fun y => g' y i j) (Metric.ball 0 r') := by
    intro i j
    unfold g' pairing
    simp only [Matrix.of_apply]
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    refine ((ContDiffOn.mul ?_ contDiffOn_const).mul contDiffOn_const)
    exact (hsmooth a b).comp Be.symm.contDiff.contDiffOn (fun y hy => hr'sub hy)
  have hind' : ∀ y ∈ Metric.ball 0 r', IndexOne d (g' y) := by
    intro y hy
    obtain ⟨By, hBy⟩ := hind (Be.symm y) (hr'sub hy)
    refine ⟨Be.symm.toLinearEquiv.trans By, fun v w => ?_⟩
    change pairing (g' y) v w = _
    rw [hpair' y v w]
    exact hBy (Be.symm v) (Be.symm w)
  obtain ⟨D', hD'0, hD'conn, hD'sub, T', hT'vf, hT'neg, hJ'anti, hJ'comp⟩ :=
    hnorm d r' hr' g' hg'0 hsmooth' hind'
  let D : TopologicalSpace.Opens (Point (d + 1)) := ⟨Be ⁻¹' (D' : Set (Point (d + 1))),
    D'.isOpen.preimage Be.continuous⟩
  have hD0 : (0 : Point (d + 1)) ∈ D := by
    change Be 0 ∈ (D' : Set (Point (d + 1)))
    simpa [map_zero] using hD'0
  have hDconn : IsPreconnected (D : Set (Point (d + 1))) := by
    have heq : (D : Set (Point (d + 1))) = Be.symm '' (D' : Set (Point (d + 1))) := by
      ext x; simp [D, Be.symm_apply_eq]
    rw [heq]
    exact hD'conn.image _ Be.symm.continuous.continuousOn
  have hDsub : (D : Set (Point (d + 1))) ⊆ Metric.ball 0 r := by
    intro x hx
    have hBx : Be x ∈ Metric.ball 0 r' := hD'sub hx
    have := hr'sub hBx
    simpa using this
  let e := D.openPartialHomeomorphSubtypeCoe ⟨⟨0, hD0⟩⟩
  let e' := D'.openPartialHomeomorphSubtypeCoe ⟨⟨0, hD'0⟩⟩
  let A : Atlas (d + 1) D := fun _ => e
  let A' : Atlas (d + 1) D' := fun _ => e'
  let φ : D ≃ₜ D' :=
    { toFun := fun p => ⟨Be p.val, p.property⟩
      invFun := fun q => ⟨Be.symm q.val, by simp [D]⟩
      left_inv := fun p => Subtype.ext (Be.symm_apply_apply p.val)
      right_inv := fun q => Subtype.ext (Be.apply_symm_apply q.val)
      continuous_toFun := (Be.continuous.comp continuous_subtype_val).subtype_mk (fun p => p.property)
      continuous_invFun := (Be.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun q => by simp [D]) }
  let T : D → Point (d + 1) → Point (d + 1) := fun a x => Be.symm (T' (φ a) (Be x))
  have he_src : e.source = univ := D.openPartialHomeomorphSubtypeCoe_source _
  have he_tgt : e.target = (D : Set (Point (d + 1))) := D.openPartialHomeomorphSubtypeCoe_target _
  have he_coe (x : D) : e x = x.val := congrFun (D.openPartialHomeomorphSubtypeCoe_coe _) x
  have he'_src : e'.source = univ := D'.openPartialHomeomorphSubtypeCoe_source _
  have he'_tgt : e'.target = (D' : Set (Point (d + 1))) := D'.openPartialHomeomorphSubtypeCoe_target _
  have he'_coe (x : D') : e' x = x.val := congrFun (D'.openPartialHomeomorphSubtypeCoe_coe _) x
  have hT'_eq : ∀ a b : D', ∀ y ∈ (D' : Set (Point (d + 1))), T' a y = T' b y := by
    intro a b y hy
    have h2 := hT'vf.2 b a ⟨y, hy⟩ (by change _ ∈ e'.source; simp [he'_src])
      (by change _ ∈ e'.source; simp [he'_src])
    change T' a (e' ⟨y, hy⟩) = fderiv ℝ (fun u => e' (e'.symm u)) (e' ⟨y, hy⟩) (T' b (e' ⟨y, hy⟩)) at h2
    have hev : (fun u => e' (e'.symm u)) =ᶠ[𝓝 (e' ⟨y, hy⟩)] id := by
      filter_upwards [e'.open_target.mem_nhds (he'_tgt ▸ (he'_coe ⟨y, hy⟩ ▸ hy))] with u hu
      exact e'.right_inv hu
    rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, he'_coe] at h2
    exact h2
  have hstep : ∀ p q : D, FutureArc A (fun _ => g) T p q ↔
      FutureArc A' (fun _ => g') T' (φ p) (φ q) := by
    intro p q
    constructor
    · rintro ⟨a, c, hc0, hc1, hcc⟩
      change e.symm (c 0) = p at hc0
      change e.symm (c 1) = q at hc1
      refine ⟨φ a, fun t => Be (c t), ?_, ?_, ?_⟩
      · have h0D : c 0 ∈ (D : Set (Point (d + 1))) := by
          simpa [A, he_tgt] using (hcc 0 ⟨le_rfl, zero_le_one⟩).1
        have h0eq : c 0 = p.val := by
          have := congrArg (fun z => e z) hc0
          rw [e.right_inv (he_tgt ▸ h0D), he_coe] at this
          exact this
        apply e'.injOn (e'.map_target (he'_tgt ▸ (show Be (c 0) ∈ D' from h0eq ▸ p.property)))
          (by simp [he'_src])
        dsimp only
        rw [e'.right_inv (he'_tgt ▸ (show Be (c 0) ∈ D' from h0eq ▸ p.property)), he'_coe]
        simp [φ, h0eq]
      · have h1D : c 1 ∈ (D : Set (Point (d + 1))) := by
          simpa [A, he_tgt] using (hcc 1 ⟨zero_le_one, le_rfl⟩).1
        have h1eq : c 1 = q.val := by
          have := congrArg (fun z => e z) hc1
          rw [e.right_inv (he_tgt ▸ h1D), he_coe] at this
          exact this
        apply e'.injOn (e'.map_target (he'_tgt ▸ (show Be (c 1) ∈ D' from h1eq ▸ q.property)))
          (by simp [he'_src])
        dsimp only
        rw [e'.right_inv (he'_tgt ▸ (show Be (c 1) ∈ D' from h1eq ▸ q.property)), he'_coe]
        simp [φ, h1eq]
      · intro t ht
        obtain ⟨htD, htsm, htcaus, htfut⟩ := hcc t ht
        have hdiff : DifferentiableAt ℝ c t := htsm.differentiableAt (by simp)
        have hder : deriv (fun s => Be (c s)) t = Be (deriv c t) :=
          (Be.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
        refine ⟨by simpa [A', he'_tgt, A, he_tgt, D] using htD,
          Be.contDiff.contDiffAt.comp t htsm, ?_, ?_⟩
        · rw [hder, hpair']
          simpa using htcaus
        · rw [hder, hpair']
          simpa [T] using htfut
    · rintro ⟨a', c', hc0, hc1, hcc⟩
      change e'.symm (c' 0) = φ p at hc0
      change e'.symm (c' 1) = φ q at hc1
      refine ⟨φ.symm a', fun t => Be.symm (c' t), ?_, ?_, ?_⟩
      · have h0D' : c' 0 ∈ (D' : Set (Point (d + 1))) := by
          simpa [A', he'_tgt] using (hcc 0 ⟨le_rfl, zero_le_one⟩).1
        have h0eq : c' 0 = Be p.val := by
          have := congrArg (fun z => e' z) hc0
          rw [e'.right_inv (he'_tgt ▸ h0D'), he'_coe] at this
          exact this
        have h0D : Be.symm (c' 0) ∈ (D : Set (Point (d + 1))) := by
          simpa [D] using h0D'
        apply e.injOn (e.map_target (he_tgt ▸ h0D)) (by simp [he_src])
        dsimp only
        rw [e.right_inv (he_tgt ▸ h0D), he_coe, h0eq, Be.symm_apply_apply]
      · have h1D' : c' 1 ∈ (D' : Set (Point (d + 1))) := by
          simpa [A', he'_tgt] using (hcc 1 ⟨zero_le_one, le_rfl⟩).1
        have h1eq : c' 1 = Be q.val := by
          have := congrArg (fun z => e' z) hc1
          rw [e'.right_inv (he'_tgt ▸ h1D'), he'_coe] at this
          exact this
        have h1D : Be.symm (c' 1) ∈ (D : Set (Point (d + 1))) := by
          simpa [D] using h1D'
        apply e.injOn (e.map_target (he_tgt ▸ h1D)) (by simp [he_src])
        dsimp only
        rw [e.right_inv (he_tgt ▸ h1D), he_coe, h1eq, Be.symm_apply_apply]
      · intro t ht
        obtain ⟨htD', htsm, htcaus, htfut⟩ := hcc t ht
        have hdiff : DifferentiableAt ℝ c' t := htsm.differentiableAt (by simp)
        have hder : deriv (fun s => Be.symm (c' s)) t = Be.symm (deriv c' t) :=
          (Be.symm.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
        refine ⟨by
            have hmem : c' t ∈ (D' : Set (Point (d + 1))) := by simpa [A', he'_tgt] using htD'
            change Be.symm (c' t) ∈ e.target
            rw [he_tgt]
            simpa [D] using hmem,
          Be.symm.contDiff.contDiffAt.comp t htsm, ?_, ?_⟩
        · rw [hder, ← hpair']
          exact htcaus
        · rw [hder]
          simp only [T, φ.apply_symm_apply, Be.apply_symm_apply]
          rw [← hpair']
          exact htfut
  have hJ : ∀ p q : D, Relation.ReflTransGen (FutureArc A (fun _ => g) T) p q ↔
      Relation.ReflTransGen (FutureArc A' (fun _ => g') T') (φ p) (φ q) := by
    intro p q
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep' ih => exact ih.tail ((hstep _ _).mp hstep')
    · intro h
      have h' : ∀ x y : D', Relation.ReflTransGen (FutureArc A' (fun _ => g') T') x y →
          Relation.ReflTransGen (FutureArc A (fun _ => g) T) (φ.symm x) (φ.symm y) := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep' ih =>
          refine ih.tail ((hstep _ _).mpr ?_)
          simpa using hstep'
      simpa using h' (φ p) (φ q) h
  refine ⟨D, hD0, hDconn, hDsub, T, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, fun a b x _ _ => ?_⟩
    · have h1 : ContDiffOn ℝ ∞ (T' (φ a)) (D' : Set (Point (d + 1))) := by
        simpa [A', he'_tgt] using hT'vf.1 (φ a)
      rw [he_tgt]
      exact Be.symm.contDiff.contDiffOn.comp (h1.comp Be.contDiff.contDiffOn (fun x hx => hx))
        (mapsTo_univ _ _)
    · have hev : (fun u => e (e.symm u)) =ᶠ[𝓝 (e x)] id := by
        have hx : e x ∈ e.target := e.map_source (by simp [he_src])
        filter_upwards [e.open_target.mem_nhds hx] with u hu
        exact e.right_inv hu
      change T b (e x) = fderiv ℝ (fun u => e (e.symm u)) (e x) (T a (e x))
      rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
      simp only [T, he_coe]
      rw [hT'_eq (φ b) (φ a) (Be x.val) x.property]
  · intro p
    change pairing (g (e p)) (T p (e p)) (T p (e p)) < 0
    have h1 := hT'neg (φ p)
    change pairing (g' (e' (φ p))) (T' (φ p) (e' (φ p))) (T' (φ p) (e' (φ p))) < 0 at h1
    rw [he'_coe] at h1
    rw [he_coe]
    simpa [T, φ, hpair'] using h1
  · intro p q hpq hqp
    exact φ.injective (hJ'anti (φ p) (φ q) ((hJ p q).mp hpq) ((hJ q p).mp hqp))
  · intro p q
    have heq : {z : D | Relation.ReflTransGen (FutureArc A (fun _ => g) T) p z ∧
        Relation.ReflTransGen (FutureArc A (fun _ => g) T) z q} =
        φ.symm '' {z' : D' | Relation.ReflTransGen (FutureArc A' (fun _ => g') T') (φ p) z' ∧
        Relation.ReflTransGen (FutureArc A' (fun _ => g') T') z' (φ q)} := by
      ext z
      simp only [mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨φ z, ⟨(hJ p z).mp h1, (hJ z q).mp h2⟩, φ.symm_apply_apply z⟩
      · rintro ⟨z', ⟨h1, h2⟩, rfl⟩
        exact ⟨(hJ p (φ.symm z')).mpr (by simpa using h1),
          (hJ (φ.symm z') q).mpr (by simpa using h2)⟩
    rw [heq]
    exact (hJ'comp (φ p) (φ q)).image φ.symm.continuous

end Normalization

section C1Flow

lemma taylor_rem_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {s : Set E} {M₂ : NNReal}
    (hs : Convex ℝ s)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ F u)
    (hlip : LipschitzOnWith M₂ (fderiv ℝ F) s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ (M₂ : ℝ) * ‖y - x‖ ^ 2 := by
  let h : E → E := fun u => F u - fderiv ℝ F x u
  have hseg : segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have hderiv : ∀ u ∈ segment ℝ x y,
      HasFDerivWithinAt h (fderiv ℝ F u - fderiv ℝ F x) (segment ℝ x y) u := by
    intro u hu
    exact ((hdiff u (hseg hu)).hasFDerivAt.sub (fderiv ℝ F x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ u ∈ segment ℝ x y, ‖fderiv ℝ F u - fderiv ℝ F x‖ ≤ (M₂ : ℝ) * ‖y - x‖ := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image' ℝ x y ▸ hu)
    have hux : ‖x + t • (y - x) - x‖ ≤ ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc ‖fderiv ℝ F (x + t • (y - x)) - fderiv ℝ F x‖
        ≤ (M₂ : ℝ) * ‖x + t • (y - x) - x‖ := by
          simpa [dist_eq_norm] using hlip.dist_le_mul _ (hseg hu) x hx
      _ ≤ (M₂ : ℝ) * ‖y - x‖ := by gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hsub : h y - h x = F y - F x - fderiv ℝ F x (y - x) := by
    simp only [h, map_sub]
    abel
  rw [hsub] at hmvt
  calc ‖F y - F x - fderiv ℝ F x (y - x)‖
      ≤ (M₂ : ℝ) * ‖y - x‖ * ‖y - x‖ := hmvt
    _ = (M₂ : ℝ) * ‖y - x‖ ^ 2 := by ring

lemma exists_c1_local_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {R : ℝ} (hR : 0 < R)
    (hF : ContDiffOn ℝ ∞ F (Metric.ball (0 : E) R)) :
    ∃ (ε a r : ℝ) (_ : 0 < ε) (_ : 0 < a) (_ : 0 < r) (_ : r ≤ a) (_ : a < R)
      (Φ : E → ℝ → E) (L : E → ℝ → (E →L[ℝ] E)),
      (∃ K_F : NNReal, LipschitzOnWith K_F F (closedBall (0 : E) a)) ∧
      (∀ z ∈ closedBall (0 : E) r,
        Φ z 0 = z ∧
        (∀ t ∈ Icc (-ε) ε, Φ z t ∈ closedBall (0 : E) a) ∧
        (∀ t ∈ Icc (-ε) ε, HasDerivWithinAt (Φ z) (F (Φ z t)) (Icc (-ε) ε) t) ∧
        ContDiffOn ℝ ∞ (Φ z) (Icc (-ε) ε)) ∧
      (∃ C : NNReal, ∀ t ∈ Icc (-ε) ε, LipschitzOnWith C (fun z => Φ z t) (closedBall (0 : E) r)) ∧
      (∀ z ∈ closedBall (0 : E) r,
        L z 0 = ContinuousLinearMap.id ℝ E ∧
        (∀ t ∈ Icc 0 ε, HasDerivWithinAt (L z) ((fderiv ℝ F (Φ z t)).comp (L z t)) (Icc 0 ε) t)) ∧
      (∀ t ∈ Icc 0 ε, ContinuousOn (fun z => L z t) (closedBall (0 : E) r)) ∧
      (∀ z ∈ Metric.ball (0 : E) r, ∀ t ∈ Icc 0 ε,
        HasStrictFDerivAt (fun w => Φ w t) (L z t) z) := by
  have hF_df : ContDiffOn ℝ ∞ (fderiv ℝ F) (Metric.ball (0 : E) R) := by
    have h1 := hF.fderivWithin isOpen_ball.uniqueDiffOn (m := ∞) (by simp)
    exact h1.congr fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm
  have hF1 : ContDiffAt ℝ 1 F 0 :=
    (hF.contDiffAt (Metric.ball_mem_nhds 0 hR)).of_le (by simp)
  have hDF1 : ContDiffAt ℝ 1 (fderiv ℝ F) 0 :=
    (hF_df.contDiffAt (Metric.ball_mem_nhds 0 hR)).of_le (by simp)
  obtain ⟨K_F, s1, hs1, hlipF⟩ := hF1.exists_lipschitzOnWith
  obtain ⟨M₂, s2, hs2, hlipDF⟩ := hDF1.exists_lipschitzOnWith
  have hs_nhds : s1 ∩ s2 ∩ Metric.ball (0 : E) R ∈ 𝓝 (0 : E) :=
    Filter.inter_mem (Filter.inter_mem hs1 hs2) (Metric.ball_mem_nhds 0 hR)
  obtain ⟨a₀, ha₀, ha₀sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  let a : ℝ := min (a₀ / 2) (R / 2)
  have ha : 0 < a := lt_min (half_pos ha₀) (half_pos hR)
  have ha_lt_a0 : a < a₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha₀)
  have ha_lt_R : a < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
  have hcb_sub : closedBall (0 : E) a ⊆ s1 ∩ s2 ∩ Metric.ball (0 : E) R :=
    (closedBall_subset_ball ha_lt_a0).trans ha₀sub
  have hcb_ball : closedBall (0 : E) a ⊆ Metric.ball (0 : E) R :=
    hcb_sub.trans (fun _ hx => hx.2)
  have hlipF_cb : LipschitzOnWith K_F F (closedBall (0 : E) a) :=
    hlipF.mono (hcb_sub.trans (fun _ hx => hx.1.1))
  have hlipDF_cb : LipschitzOnWith M₂ (fderiv ℝ F) (closedBall (0 : E) a) :=
    hlipDF.mono (hcb_sub.trans (fun _ hx => hx.1.2))
  let L₀_r : ℝ := (K_F : ℝ) * a + ‖F 0‖ + 1
  have hL₀_pos : 0 < L₀_r := by positivity
  let L₀ : NNReal := ⟨L₀_r, hL₀_pos.le⟩
  have hF_bd : ∀ y ∈ closedBall (0 : E) a, ‖F y‖ ≤ (L₀ : ℝ) := by
    intro y hy
    have h0 : (0 : E) ∈ closedBall (0 : E) a := mem_closedBall_self ha.le
    calc ‖F y‖ ≤ ‖F y - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (K_F : ℝ) * ‖y - 0‖ + ‖F 0‖ := by
          gcongr
          simpa [dist_eq_norm] using hlipF_cb.dist_le_mul y hy 0 h0
      _ ≤ (K_F : ℝ) * a + ‖F 0‖ := by
          gcongr
          simpa [mem_closedBall_zero_iff] using hy
      _ ≤ L₀_r := le_add_of_nonneg_right zero_le_one
  let M₁_r : ℝ := (M₂ : ℝ) * a + ‖fderiv ℝ F 0‖ + 1
  have hM₁_pos : 0 < M₁_r := by positivity
  let M₁ : NNReal := ⟨M₁_r, hM₁_pos.le⟩
  have hDF_bd : ∀ y ∈ closedBall (0 : E) a, ‖fderiv ℝ F y‖ ≤ (M₁ : ℝ) := by
    intro y hy
    have h0 : (0 : E) ∈ closedBall (0 : E) a := mem_closedBall_self ha.le
    calc ‖fderiv ℝ F y‖ ≤ ‖fderiv ℝ F y - fderiv ℝ F 0‖ + ‖fderiv ℝ F 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (M₂ : ℝ) * ‖y - 0‖ + ‖fderiv ℝ F 0‖ := by
          gcongr
          simpa [dist_eq_norm] using hlipDF_cb.dist_le_mul y hy 0 h0
      _ ≤ (M₂ : ℝ) * a + ‖fderiv ℝ F 0‖ := by
          gcongr
          simpa [mem_closedBall_zero_iff] using hy
      _ ≤ M₁_r := le_add_of_nonneg_right zero_le_one
  let r : ℝ := a / 2
  have hr : 0 < r := half_pos ha
  have hr_le_a : r ≤ a := half_le_self ha.le
  let ε : ℝ := min (r / L₀_r) (1 / (2 * M₁_r))
  have hε : 0 < ε := lt_min (div_pos hr hL₀_pos) (div_pos one_pos (by positivity))
  have hε_L0 : L₀_r * ε ≤ a - r := by
    have h1 : ε ≤ r / L₀_r := min_le_left _ _
    have h2 : L₀_r * ε ≤ r := (le_div_iff₀' hL₀_pos).mp h1
    linarith [show a - r = r by simp [r]; ring]
  have hε_M1 : (2 * M₁_r) * ε ≤ 1 := by
    have h1 : ε ≤ 1 / (2 * M₁_r) := min_le_right _ _
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * M₁_r)).mp h1
  let a_nn : NNReal := ⟨a, ha.le⟩
  let r_nn : NNReal := ⟨r, hr.le⟩
  let t0_sym : Icc (-ε) ε := ⟨0, neg_nonpos.mpr hε.le, hε.le⟩
  have hpl_F : IsPicardLindelof (fun _ : ℝ => F) t0_sym (0 : E) a_nn r_nn L₀ K_F := by
    apply IsPicardLindelof.of_time_independent hF_bd hlipF_cb
    have hmax : max (ε - (0 : ℝ)) ((0 : ℝ) - -ε) = ε := by simp
    change L₀_r * max (ε - (0 : ℝ)) ((0 : ℝ) - -ε) ≤ a - r
    rw [hmax]
    exact hε_L0
  have hexF (z) (hz : z ∈ closedBall (0 : E) (r_nn : ℝ)) :=
    ODE.FunSpace.exists_isFixedPt_next hpl_F hz
  classical
  choose α hα using hexF
  let Φ : E → ℝ → E := fun z => if hz : z ∈ closedBall (0 : E) (r_nn : ℝ) then (α z hz).compProj else 0
  have hΦ_props : ∀ z ∈ closedBall (0 : E) r,
      Φ z 0 = z ∧
      (∀ t ∈ Icc (-ε) ε, Φ z t ∈ closedBall (0 : E) a) ∧
      (∀ t ∈ Icc (-ε) ε, HasDerivWithinAt (Φ z) (F (Φ z t)) (Icc (-ε) ε) t) ∧
      ContDiffOn ℝ ∞ (Φ z) (Icc (-ε) ε) := by
    intro z hz
    have hz' : z ∈ closedBall (0 : E) (r_nn : ℝ) := hz
    have hΦ0 : Φ z 0 = z := by
      simp only [Φ, dif_pos hz']
      change (α z hz').compProj t0_sym = z
      rw [ODE.FunSpace.compProj_val, ← hα z hz', ODE.FunSpace.next_apply₀]
    have hΦmem : ∀ t ∈ Icc (-ε) ε, Φ z t ∈ closedBall (0 : E) a := by
      intro t _
      simp only [Φ, dif_pos hz']
      exact (α z hz').compProj_mem_closedBall hpl_F.mul_max_le
    have hΦder : ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt (Φ z) (F (Φ z t)) (Icc (-ε) ε) t := by
      intro t ht
      simp only [Φ, dif_pos hz']
      rw [ODE.FunSpace.compProj_apply]
      apply (ODE.hasDerivWithinAt_picard_Icc t0_sym.2 hpl_F.continuousOn_uncurry
        (α z hz').continuous_compProj.continuousOn
        (fun _ _ => (α z hz').compProj_mem_closedBall hpl_F.mul_max_le) z ht).congr_of_mem _ ht
      intro t' ht'
      nth_rw 1 [← hα z hz']
      rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
    have hΦsm : ContDiffOn ℝ ∞ (Φ z) (Icc (-ε) ε) := by
      have hFun : ContDiffOn ℝ ∞ (Function.uncurry (fun _ : ℝ => F))
          (Icc (-ε) ε ×ˢ Metric.ball (0 : E) R) :=
        hF.comp contDiffOn_snd (fun _ hx => hx.2)
      exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hFun hΦder
        (fun t ht => hcb_ball (hΦmem t ht))
    exact ⟨hΦ0, hΦmem, hΦder, hΦsm⟩
  obtain ⟨C_Φ, hC_Φ_aux⟩ := ODE.FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hpl_F
  have hΦ_lip : ∀ t ∈ Icc (-ε) ε, LipschitzOnWith C_Φ (fun z => Φ z t) (closedBall (0 : E) r) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hx' : x ∈ closedBall (0 : E) (r_nn : ℝ) := hx
    have hy' : y ∈ closedBall (0 : E) (r_nn : ℝ) := hy
    simp only [Φ, dif_pos hx', dif_pos hy']
    rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.compProj_of_mem ht,
      ← ODE.FunSpace.toContinuousMap_apply_eq_apply,
      ← ODE.FunSpace.toContinuousMap_apply_eq_apply]
    haveI : Nonempty (Icc (-ε) ε) := ⟨t0_sym⟩
    exact ContinuousMap.dist_le_iff_of_nonempty.mp
      (hC_Φ_aux x y hx' hy' (α x hx') (α y hy') (hα x hx') (hα y hy')) ⟨t, ht⟩
  -- Build variational ODE flow L on Icc 0 ε
  let idE : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let t0_pos : Icc (0 : ℝ) ε := ⟨0, le_rfl, hε.le⟩
  let A_lin : E → ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) :=
    fun z t M => (fderiv ℝ F (Φ z t)).comp M
  have hpl_L : ∀ z ∈ closedBall (0 : E) r,
      IsPicardLindelof (A_lin z) t0_pos idE 1 0 (2 * M₁) M₁ := by
    intro z hz
    have hΦcont : ContinuousOn (Φ z) (Icc 0 ε) :=
      ((hΦ_props z hz).2.2.1 |> HasDerivWithinAt.continuousOn).mono
        (Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl)
    refine
      { lipschitzOnWith := fun t ht => ?_
        continuousOn := fun M _ => ?_
        norm_le := fun t ht M hM => ?_
        mul_max_le := ?_ }
    · refine LipschitzOnWith.of_dist_le_mul fun M1 _ M2 _ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : A_lin z t M1 - A_lin z t M2 = (fderiv ℝ F (Φ z t)).comp (M1 - M2) := by
        ext v; simp [A_lin, map_sub]
      rw [hsub]
      calc ‖(fderiv ℝ F (Φ z t)).comp (M1 - M2)‖
          ≤ ‖fderiv ℝ F (Φ z t)‖ * ‖M1 - M2‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M₁ : ℝ) * ‖M1 - M2‖ := by
            gcongr
            exact hDF_bd _ ((hΦ_props z hz).2.1 t (Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl ht))
    · have hDFcont : ContinuousOn (fun t => fderiv ℝ F (Φ z t)) (Icc 0 ε) :=
        hF_df.continuousOn.comp hΦcont
          (fun t ht => hcb_ball ((hΦ_props z hz).2.1 t
            (Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl ht)))
      exact (((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hDFcont).clm_apply
        continuousOn_const)
    · have hMnorm : ‖M‖ ≤ 2 := by
        have hM' : ‖M - idE‖ ≤ 1 := by
          rw [mem_closedBall, dist_eq_norm] at hM; exact hM
        calc ‖M‖ ≤ ‖M - idE‖ + ‖idE‖ := norm_le_norm_sub_add _ _
          _ ≤ 1 + 1 := add_le_add hM' ContinuousLinearMap.norm_id_le
          _ = 2 := by norm_num
      calc ‖A_lin z t M‖ ≤ ‖fderiv ℝ F (Φ z t)‖ * ‖M‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M₁ : ℝ) * 2 := mul_le_mul
            (hDF_bd _ ((hΦ_props z hz).2.1 t (Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl ht)))
            hMnorm (norm_nonneg _) (by positivity)
        _ = ((2 * M₁ : NNReal) : ℝ) := by push_cast; ring
    · have hmax : max (ε - (0 : ℝ)) ((0 : ℝ) - 0) = ε := by simp [hε.le]
      change ((2 * M₁ : NNReal) : ℝ) * max (ε - (0 : ℝ)) ((0 : ℝ) - 0) ≤ (1 : ℝ) - 0
      rw [hmax, sub_zero]
      push_cast
      exact hε_M1
  have hexL (z) (hz : z ∈ closedBall (0 : E) r) :=
    ODE.FunSpace.exists_isFixedPt_next (hpl_L z hz) (mem_closedBall_self le_rfl)
  choose β hβ using hexL
  let L : E → ℝ → (E →L[ℝ] E) := fun z => if hz : z ∈ closedBall (0 : E) r then (β z hz).compProj else 0
  have hL_props : ∀ z ∈ closedBall (0 : E) r,
      L z 0 = idE ∧
      (∀ t ∈ Icc 0 ε, ‖L z t‖ ≤ 2) ∧
      (∀ t ∈ Icc 0 ε, HasDerivWithinAt (L z) (A_lin z t (L z t)) (Icc 0 ε) t) := by
    intro z hz
    have hL0 : L z 0 = idE := by
      simp only [L, dif_pos hz]
      change (β z hz).compProj t0_pos = idE
      rw [ODE.FunSpace.compProj_val, ← hβ z hz, ODE.FunSpace.next_apply₀]
    have hLnorm : ∀ t ∈ Icc 0 ε, ‖L z t‖ ≤ 2 := by
      intro t _
      simp only [L, dif_pos hz]
      have hmem : (β z hz).compProj t ∈ closedBall idE (1 : ℝ) :=
        (β z hz).compProj_mem_closedBall (hpl_L z hz).mul_max_le
      have hmem' : ‖(β z hz).compProj t - idE‖ ≤ 1 := by
        rw [mem_closedBall, dist_eq_norm] at hmem; exact hmem
      calc ‖(β z hz).compProj t‖ ≤ ‖(β z hz).compProj t - idE‖ + ‖idE‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + 1 := add_le_add hmem' ContinuousLinearMap.norm_id_le
        _ = 2 := by norm_num
    have hLder : ∀ t ∈ Icc 0 ε, HasDerivWithinAt (L z) (A_lin z t (L z t)) (Icc 0 ε) t := by
      intro t ht
      simp only [L, dif_pos hz]
      rw [ODE.FunSpace.compProj_apply]
      apply (ODE.hasDerivWithinAt_picard_Icc t0_pos.2 (hpl_L z hz).continuousOn_uncurry
        (β z hz).continuous_compProj.continuousOn
        (fun _ _ => (β z hz).compProj_mem_closedBall (hpl_L z hz).mul_max_le) idE ht).congr_of_mem _ ht
      intro t' ht'
      nth_rw 1 [← hβ z hz]
      rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
    exact ⟨hL0, hLnorm, hLder⟩
  -- Gronwall bound 1: Taylor remainder of Φ
  let C_exp : ℝ := (Real.exp (M₁_r * ε) - 1) / M₁_r
  have hC_exp_nn : 0 ≤ C_exp :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hM₁_pos.le
  have hgron_le : ∀ {e t : ℝ}, 0 ≤ e → t ∈ Icc 0 ε → gronwallBound 0 M₁_r e t ≤ e * C_exp := by
    intro e t he ht
    rw [gronwallBound_of_K_ne_0 hM₁_pos.ne']
    simp only [zero_mul, zero_add]
    have h1 : Real.exp (M₁_r * t) - 1 ≤ Real.exp (M₁_r * ε) - 1 := by
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hM₁_pos.le)]
    calc e / M₁_r * (Real.exp (M₁_r * t) - 1)
        = e * ((Real.exp (M₁_r * t) - 1) / M₁_r) := by ring
      _ ≤ e * C_exp := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hM₁_pos.le) he
  have hRem : ∀ w ∈ closedBall (0 : E) r, ∀ z ∈ closedBall (0 : E) r, ∀ t ∈ Icc 0 ε,
      ‖Φ w t - Φ z t - L z t (w - z)‖ ≤ ((M₂ : ℝ) * (C_Φ : ℝ) ^ 2 * C_exp) * ‖w - z‖ ^ 2 := by
    intro w hw z hz t ht
    let Rfun : ℝ → E := fun s => Φ w s - Φ z s - L z s (w - z)
    let R' : ℝ → E := fun s => F (Φ w s) - F (Φ z s) - (A_lin z s (L z s)) (w - z)
    have hRder : ∀ s ∈ Icc 0 ε, HasDerivWithinAt Rfun (R' s) (Icc 0 ε) s := by
      intro s hs
      have hs' : s ∈ Icc (-ε) ε := Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl hs
      have hw' := ((hΦ_props w hw).2.2.1 s hs').mono (Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl)
      have hz' := ((hΦ_props z hz).2.2.1 s hs').mono (Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl)
      have hL' : HasDerivWithinAt (fun u => L z u (w - z)) ((A_lin z s (L z s)) (w - z)) (Icc 0 ε) s := by
        simpa using ((hL_props z hz).2.2 s hs).clm_apply (hasDerivWithinAt_const s (Icc 0 ε) (w - z))
      exact (hw'.sub hz').sub hL'
    have hRcont : ContinuousOn Rfun (Icc 0 ε) := HasDerivWithinAt.continuousOn hRder
    have hRright : ∀ s ∈ Ico 0 ε, HasDerivWithinAt Rfun (R' s) (Ici s) s := by
      intro s hs
      refine (hRder s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.mpr ⟨Iio ε, isOpen_Iio, hs.2, fun u ⟨hu1, hu2⟩ => ⟨hs.1.trans hu2, le_of_lt hu1⟩⟩
    have hR0 : ‖Rfun 0‖ ≤ 0 := by
      simp [Rfun, (hΦ_props w hw).1, (hΦ_props z hz).1, (hL_props z hz).1, idE]
    have hRbd : ∀ s ∈ Ico 0 ε, ‖R' s‖ ≤ M₁_r * ‖Rfun s‖ + (M₂ : ℝ) * (C_Φ : ℝ) ^ 2 * ‖w - z‖ ^ 2 := by
      intro s hs
      have hsIcc : s ∈ Icc (-ε) ε := Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl (Ico_subset_Icc_self hs)
      have hws : Φ w s ∈ closedBall (0 : E) a := (hΦ_props w hw).2.1 s hsIcc
      have hzs : Φ z s ∈ closedBall (0 : E) a := (hΦ_props z hz).2.1 s hsIcc
      have hsplit : R' s = fderiv ℝ F (Φ z s) (Rfun s) +
          (F (Φ w s) - F (Φ z s) - fderiv ℝ F (Φ z s) (Φ w s - Φ z s)) := by
        simp only [R', Rfun, A_lin, ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [hsplit]
      have htaylor := taylor_rem_bound (convex_closedBall (0 : E) a)
        (fun u hu => (hF.contDiffAt (isOpen_ball.mem_nhds (hcb_ball hu))).differentiableAt (by simp))
        hlipDF_cb hzs hws
      have hdist : ‖Φ w s - Φ z s‖ ≤ (C_Φ : ℝ) * ‖w - z‖ := by
        simpa [dist_eq_norm] using (hΦ_lip s hsIcc).dist_le_mul w hw z hz
      calc ‖fderiv ℝ F (Φ z s) (Rfun s) +
              (F (Φ w s) - F (Φ z s) - fderiv ℝ F (Φ z s) (Φ w s - Φ z s))‖
          ≤ ‖fderiv ℝ F (Φ z s) (Rfun s)‖ +
              ‖F (Φ w s) - F (Φ z s) - fderiv ℝ F (Φ z s) (Φ w s - Φ z s)‖ := norm_add_le _ _
        _ ≤ ‖fderiv ℝ F (Φ z s)‖ * ‖Rfun s‖ + (M₂ : ℝ) * ‖Φ w s - Φ z s‖ ^ 2 :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) htaylor
        _ ≤ M₁_r * ‖Rfun s‖ + (M₂ : ℝ) * ((C_Φ : ℝ) * ‖w - z‖) ^ 2 := by
            gcongr
            exact hDF_bd _ hzs
        _ = M₁_r * ‖Rfun s‖ + (M₂ : ℝ) * (C_Φ : ℝ) ^ 2 * ‖w - z‖ ^ 2 := by ring
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hRcont hRright hR0 hRbd t ht
    rw [sub_zero] at hgron
    exact hgron.trans (by
      have := hgron_le (e := (M₂ : ℝ) * (C_Φ : ℝ) ^ 2 * ‖w - z‖ ^ 2) (by positivity) ht
      linarith)
  -- Gronwall bound 2: Lipschitzness of z ↦ L z t
  have hLlip : ∀ w ∈ closedBall (0 : E) r, ∀ z ∈ closedBall (0 : E) r, ∀ t ∈ Icc 0 ε,
      ‖L w t - L z t‖ ≤ (2 * (M₂ : ℝ) * (C_Φ : ℝ) * C_exp) * ‖w - z‖ := by
    intro w hw z hz t ht
    let Dfun : ℝ → (E →L[ℝ] E) := fun s => L w s - L z s
    let D' : ℝ → (E →L[ℝ] E) := fun s => A_lin w s (L w s) - A_lin z s (L z s)
    have hDder : ∀ s ∈ Icc 0 ε, HasDerivWithinAt Dfun (D' s) (Icc 0 ε) s :=
      fun s hs => ((hL_props w hw).2.2 s hs).sub ((hL_props z hz).2.2 s hs)
    have hDcont : ContinuousOn Dfun (Icc 0 ε) := HasDerivWithinAt.continuousOn hDder
    have hDright : ∀ s ∈ Ico 0 ε, HasDerivWithinAt Dfun (D' s) (Ici s) s := by
      intro s hs
      refine (hDder s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.mpr ⟨Iio ε, isOpen_Iio, hs.2, fun u ⟨hu1, hu2⟩ => ⟨hs.1.trans hu2, le_of_lt hu1⟩⟩
    have hD0 : ‖Dfun 0‖ ≤ 0 := by simp [Dfun, (hL_props w hw).1, (hL_props z hz).1]
    have hDbd : ∀ s ∈ Ico 0 ε, ‖D' s‖ ≤ M₁_r * ‖Dfun s‖ + 2 * (M₂ : ℝ) * (C_Φ : ℝ) * ‖w - z‖ := by
      intro s hs
      have hsIcc : s ∈ Icc (-ε) ε := Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl (Ico_subset_Icc_self hs)
      have hws : Φ w s ∈ closedBall (0 : E) a := (hΦ_props w hw).2.1 s hsIcc
      have hzs : Φ z s ∈ closedBall (0 : E) a := (hΦ_props z hz).2.1 s hsIcc
      have hsplit : D' s = (fderiv ℝ F (Φ w s)).comp (Dfun s) +
          (fderiv ℝ F (Φ w s) - fderiv ℝ F (Φ z s)).comp (L z s) := by
        ext v; simp [D', Dfun, A_lin, map_sub]
      rw [hsplit]
      have hdist : ‖Φ w s - Φ z s‖ ≤ (C_Φ : ℝ) * ‖w - z‖ := by
        simpa [dist_eq_norm] using (hΦ_lip s hsIcc).dist_le_mul w hw z hz
      have hDFdiff : ‖fderiv ℝ F (Φ w s) - fderiv ℝ F (Φ z s)‖ ≤ (M₂ : ℝ) * ((C_Φ : ℝ) * ‖w - z‖) := by
        calc ‖fderiv ℝ F (Φ w s) - fderiv ℝ F (Φ z s)‖
            ≤ (M₂ : ℝ) * ‖Φ w s - Φ z s‖ := by
              simpa [dist_eq_norm] using hlipDF_cb.dist_le_mul _ hws _ hzs
          _ ≤ (M₂ : ℝ) * ((C_Φ : ℝ) * ‖w - z‖) := by gcongr
      calc ‖(fderiv ℝ F (Φ w s)).comp (Dfun s) +
              (fderiv ℝ F (Φ w s) - fderiv ℝ F (Φ z s)).comp (L z s)‖
          ≤ ‖(fderiv ℝ F (Φ w s)).comp (Dfun s)‖ +
              ‖(fderiv ℝ F (Φ w s) - fderiv ℝ F (Φ z s)).comp (L z s)‖ := norm_add_le _ _
        _ ≤ ‖fderiv ℝ F (Φ w s)‖ * ‖Dfun s‖ +
              ‖fderiv ℝ F (Φ w s) - fderiv ℝ F (Φ z s)‖ * ‖L z s‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ M₁_r * ‖Dfun s‖ + ((M₂ : ℝ) * ((C_Φ : ℝ) * ‖w - z‖)) * 2 := by
            gcongr
            · exact hDF_bd _ hws
            · exact (hL_props z hz).2.1 s (Ico_subset_Icc_self hs)
        _ = M₁_r * ‖Dfun s‖ + 2 * (M₂ : ℝ) * (C_Φ : ℝ) * ‖w - z‖ := by ring
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hDcont hDright hD0 hDbd t ht
    rw [sub_zero] at hgron
    exact hgron.trans (by
      have := hgron_le (e := 2 * (M₂ : ℝ) * (C_Φ : ℝ) * ‖w - z‖) (by positivity) ht
      linarith)
  -- Assemble HasStrictFDerivAt
  have hLcont : ∀ t ∈ Icc 0 ε, ContinuousOn (fun z => L z t) (closedBall (0 : E) r) := by
    intro t ht
    have hKnn : 0 ≤ 2 * (M₂ : ℝ) * (C_Φ : ℝ) * C_exp := by positivity
    let KL : NNReal := ⟨2 * (M₂ : ℝ) * (C_Φ : ℝ) * C_exp, hKnn⟩
    have hlip : LipschitzOnWith KL (fun z => L z t) (closedBall (0 : E) r) :=
      LipschitzOnWith.of_dist_le_mul fun w hw z hz => by
        rw [dist_eq_norm, dist_eq_norm]
        exact hLlip w hw z hz t ht
    exact hlip.continuousOn
  have hStrict : ∀ z ∈ Metric.ball (0 : E) r, ∀ t ∈ Icc 0 ε,
      HasStrictFDerivAt (fun w => Φ w t) (L z t) z := by
    intro z hz t ht
    rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let C_R : ℝ := (M₂ : ℝ) * (C_Φ : ℝ) ^ 2 * C_exp
    let C_L : ℝ := 2 * (M₂ : ℝ) * (C_Φ : ℝ) * C_exp
    have hCR_nn : 0 ≤ C_R := by positivity
    have hCL_nn : 0 ≤ C_L := by positivity
    obtain ⟨δ₀, hδ₀, hδ₀sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
    let δ : ℝ := min δ₀ (c / (2 * C_R + C_L + 1))
    have hδ : 0 < δ := lt_min hδ₀ (div_pos hc (by positivity))
    have hδsub : Metric.ball z δ ⊆ closedBall (0 : E) r :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans (hδ₀sub.trans ball_subset_closedBall)
    have hδc : (2 * C_R + C_L) * δ ≤ c := by
      have h1 : δ ≤ c / (2 * C_R + C_L + 1) := min_le_right _ _
      have h2 : (2 * C_R + C_L + 1) * δ ≤ c := (le_div_iff₀' (by positivity)).mp h1
      linarith [hδ]
    rw [nhds_prod_eq]
    refine Filter.eventually_of_mem
      (Filter.prod_mem_prod (Metric.ball_mem_nhds z hδ) (Metric.ball_mem_nhds z hδ)) ?_
    rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩
    have hp1cb : p1 ∈ closedBall (0 : E) r := hδsub hp1
    have hp2cb : p2 ∈ closedBall (0 : E) r := hδsub hp2
    have hp1' : ‖p1 - z‖ < δ := by rw [mem_ball, dist_eq_norm] at hp1; exact hp1
    have hp2' : ‖p2 - z‖ < δ := by rw [mem_ball, dist_eq_norm] at hp2; exact hp2
    have h12 : ‖p1 - p2‖ ≤ 2 * δ := by
      calc ‖p1 - p2‖ = ‖(p1 - z) - (p2 - z)‖ := by abel_nf
        _ ≤ ‖p1 - z‖ + ‖p2 - z‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add hp1'.le hp2'.le
        _ = 2 * δ := by ring
    have h2z : ‖p2 - z‖ ≤ δ := hp2'.le
    have hsplit : Φ p1 t - Φ p2 t - L z t (p1 - p2) =
        (Φ p1 t - Φ p2 t - L p2 t (p1 - p2)) + (L p2 t - L z t) (p1 - p2) := by
      simp only [ContinuousLinearMap.sub_apply]; abel
    rw [hsplit]
    calc ‖(Φ p1 t - Φ p2 t - L p2 t (p1 - p2)) + (L p2 t - L z t) (p1 - p2)‖
        ≤ ‖Φ p1 t - Φ p2 t - L p2 t (p1 - p2)‖ + ‖(L p2 t - L z t) (p1 - p2)‖ := norm_add_le _ _
      _ ≤ C_R * ‖p1 - p2‖ ^ 2 + ‖L p2 t - L z t‖ * ‖p1 - p2‖ :=
          add_le_add (hRem p1 hp1cb p2 hp2cb t ht) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ C_R * (2 * δ * ‖p1 - p2‖) + (C_L * ‖p2 - z‖) * ‖p1 - p2‖ := by
          gcongr
          · rw [sq]; exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
          · exact hLlip p2 hp2cb z (ball_subset_closedBall hz) t ht
      _ ≤ C_R * (2 * δ * ‖p1 - p2‖) + (C_L * δ) * ‖p1 - p2‖ := by gcongr
      _ = ((2 * C_R + C_L) * δ) * ‖p1 - p2‖ := by ring
      _ ≤ c * ‖p1 - p2‖ := by gcongr
  exact ⟨ε, a, r, hε, ha, hr, hr_le_a, ha_lt_R, Φ, L, ⟨K_F, hlipF_cb⟩, hΦ_props, ⟨C_Φ, hΦ_lip⟩,
    fun z hz => ⟨(hL_props z hz).1, (hL_props z hz).2.2⟩, hLcont, hStrict⟩

end C1Flow

section Geodesic

lemma contDiffOn_det_entry {n : ℕ} {s : Set (Point n)}
    {g : Coefficients n} (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) s) :
    ContDiffOn ℝ ∞ (fun x => (g x).det) s := by
  have hdet : (fun x => (g x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, g x (σ i) i := by
    ext x; exact Matrix.det_apply (g x)
  rw [hdet]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.const_smul _ ?_
  have hprod : ∀ t : Finset (Fin n), ContDiffOn ℝ ∞ (fun x => ∏ i ∈ t, g x (σ i) i) s := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
    | cons a t ha ih =>
      simp_rw [Finset.prod_cons]
      exact (hsmooth (σ a) a).mul ih
  exact hprod Finset.univ

lemma contDiffOn_inv_entry {d : ℕ} {r_g : ℝ}
    {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x))
    (i j : Fin (d + 1)) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i j) (Metric.ball 0 r_g) := by
  have hdet : ContDiffOn ℝ ∞ (fun x => (g x).det) (Metric.ball 0 r_g) :=
    contDiffOn_det_entry hsmooth
  have hadj : ContDiffOn ℝ ∞ (fun x => (g x).adjugate i j) (Metric.ball 0 r_g) := by
    have h1 : ∀ x, (g x).adjugate i j =
        (Matrix.updateCol (g x)ᵀ j (Pi.single i 1)).det := by
      intro x
      rw [Matrix.adjugate_def, Matrix.of_apply, Matrix.cramer_apply]
    simp_rw [h1]
    apply contDiffOn_det_entry
    intro a b
    by_cases hbj : b = j
    · subst hbj
      simp only [Matrix.updateCol_self]
      exact contDiffOn_const
    · simp only [Matrix.updateCol_ne hbj, Matrix.transpose_apply]
      exact hsmooth b a
  have heq : EqOn (fun x => (g x)⁻¹ i j)
      (fun x => ((g x).det)⁻¹ * (g x).adjugate i j) (Metric.ball 0 r_g) := by
    intro x _
    dsimp only
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv']
  exact ((hdet.inv fun x hx => det_ne_zero_of_indexOne (hind x hx)).mul hadj).congr heq

lemma contDiffOn_partialAt {n : ℕ} {r_g : ℝ} {f : Point n → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 r_g)) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x => partialAt f x i) (Metric.ball 0 r_g) := by
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) (Metric.ball 0 r_g) := by
    have h1 := hf.fderivWithin isOpen_ball.uniqueDiffOn (m := ∞) (by simp)
    exact h1.congr fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffOn.comp hdf
    (mapsTo_univ _ _)

lemma contDiffOn_christoffel {d : ℕ} {r_g : ℝ}
    {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x))
    (l i j : Fin (d + 1)) :
    ContDiffOn ℝ ∞ (fun x => christoffel g x l i j) (Metric.ball 0 r_g) := by
  unfold christoffel
  refine ContDiffOn.div_const ?_ 2
  refine ContDiffOn.sum fun k _ => ContDiffOn.mul (contDiffOn_inv_entry hsmooth hind l k) ?_
  exact ((contDiffOn_partialAt (hsmooth j k) i).add (contDiffOn_partialAt (hsmooth i k) j)).sub
    (contDiffOn_partialAt (hsmooth i j) k)

noncomputable def geoSpray {d : ℕ} (g : Coefficients (d + 1)) :
    Point (d + 1) × Point (d + 1) → Point (d + 1) × Point (d + 1) :=
  fun z => (z.2, fun l => -∑ i, ∑ j, christoffel g z.1 l i j * z.2 i * z.2 j)

lemma contDiffOn_geoSpray {d : ℕ} {r_g : ℝ}
    {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x)) :
    ContDiffOn ℝ ∞ (geoSpray g) (Metric.ball (0 : Point (d + 1) × Point (d + 1)) r_g) := by
  refine contDiffOn_snd.prodMk ?_
  rw [contDiffOn_pi]
  intro l
  refine ContDiffOn.neg ?_
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  have h1 : ContDiffOn ℝ ∞ (fun z : Point (d + 1) × Point (d + 1) => christoffel g z.1 l i j)
      (Metric.ball 0 r_g) := by
    refine (contDiffOn_christoffel hsmooth hind l i j).comp contDiffOn_fst ?_
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    exact lt_of_le_of_lt (le_max_left _ _) hz
  have h2 : ContDiffOn ℝ ∞ (fun z : Point (d + 1) × Point (d + 1) => z.2 i) (Metric.ball 0 r_g) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))).contDiff.contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun z : Point (d + 1) × Point (d + 1) => z.2 j) (Metric.ball 0 r_g) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))).contDiff.contDiffOn
  exact (h1.mul h2).mul h3

lemma sum_g_mul_christoffel {d : ℕ} {g : Coefficients (d + 1)} {x : Point (d + 1)}
    (hx : IndexOne d (g x)) (m i j : Fin (d + 1)) :
    ∑ l, g x m l * christoffel g x l i j =
      (partialAt (fun y => g y j m) x i + partialAt (fun y => g y i m) x j -
        partialAt (fun y => g y i j) x m) / 2 := by
  unfold christoffel
  have hinv : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (det_ne_zero_of_indexOne hx))
  have hmul : ∀ k, ∑ l, g x m l * (g x)⁻¹ l k = if m = k then 1 else 0 := by
    intro k
    have := congrFun (congrFun hinv m) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  calc ∑ l, g x m l * ((∑ k, (g x)⁻¹ l k *
          (partialAt (fun y => g y j k) x i + partialAt (fun y => g y i k) x j -
            partialAt (fun y => g y i j) x k)) / 2)
      = (∑ l, ∑ k, (g x m l * (g x)⁻¹ l k) *
          (partialAt (fun y => g y j k) x i + partialAt (fun y => g y i k) x j -
            partialAt (fun y => g y i j) x k)) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_div_assoc', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ k, (∑ l, g x m l * (g x)⁻¹ l k) *
          (partialAt (fun y => g y j k) x i + partialAt (fun y => g y i k) x j -
            partialAt (fun y => g y i j) x k)) / 2 := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
    _ = (partialAt (fun y => g y j m) x i + partialAt (fun y => g y i m) x j -
          partialAt (fun y => g y i j) x m) / 2 := by
        simp_rw [hmul]
        simp [ite_mul]

lemma hasDerivAt_g_comp {d : ℕ} {r_g : ℝ} {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    {c : ℝ → Point (d + 1)} {w : Point (d + 1)} {t : ℝ}
    (hc : c t ∈ Metric.ball 0 r_g) (hcd : HasDerivAt c w t) (i j : Fin (d + 1)) :
    HasDerivAt (fun s => g (c s) i j) (∑ k, partialAt (fun y => g y i j) (c t) k * w k) t := by
  have hgdiff : DifferentiableAt ℝ (fun y => g y i j) (c t) :=
    ((hsmooth i j).contDiffAt (isOpen_ball.mem_nhds hc)).differentiableAt (by simp)
  have hcomp := hgdiff.hasFDerivAt.comp_hasDerivAt t hcd
  have hw : w = ∑ k : Fin (d + 1), w k • Pi.single k (1 : ℝ) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have heq : fderiv ℝ (fun y => g y i j) (c t) w =
      ∑ k, partialAt (fun y => g y i j) (c t) k * w k := by
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, partialAt]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [← heq]
  exact hcomp

lemma hasDerivAt_pairing_comp {d : ℕ} {r_g : ℝ} {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    {c u v : ℝ → Point (d + 1)} {w u' v' : Point (d + 1)} {t : ℝ}
    (hc : c t ∈ Metric.ball 0 r_g)
    (hcd : HasDerivAt c w t) (hud : HasDerivAt u u' t) (hvd : HasDerivAt v v' t) :
    HasDerivAt (fun s => pairing (g (c s)) (u s) (v s))
      ((∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) (c t) k * w k * u t i * v t j) +
        pairing (g (c t)) u' (v t) + pairing (g (c t)) (u t) v') t := by
  unfold pairing
  have hterm : ∀ i j : Fin (d + 1),
      HasDerivAt (fun s => g (c s) i j * u s i * v s j)
        ((∑ k, partialAt (fun y => g y i j) (c t) k * w k) * u t i * v t j +
          g (c t) i j * u' i * v t j + g (c t) i j * u t i * v' j) t := by
    intro i j
    have hg' := hasDerivAt_g_comp hsmooth hc hcd i j
    have hu' : HasDerivAt (fun s => u s i) (u' i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).hasFDerivAt.comp_hasDerivAt t hud
    have hv' : HasDerivAt (fun s => v s j) (v' j) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).hasFDerivAt.comp_hasDerivAt t hvd
    exact ((hg'.fun_mul hu').fun_mul hv').congr_deriv (by ring)
  have hsum : HasDerivAt (fun s => ∑ i, ∑ j, g (c s) i j * u s i * v s j)
      (∑ i, ∑ j, ((∑ k, partialAt (fun y => g y i j) (c t) k * w k) * u t i * v t j +
        g (c t) i j * u' i * v t j + g (c t) i j * u t i * v' j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

lemma hasFDerivAt_geoSpray_zero_vel {d : ℕ} {r_g : ℝ} {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x))
    {p : Point (d + 1)} (hp : p ∈ Metric.ball 0 r_g) :
    HasFDerivAt (geoSpray g)
      (ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))) 0)
      (p, (0 : Point (d + 1))) := by
  have hzero_pi : (0 : Point (d + 1) × Point (d + 1) →L[ℝ] Point (d + 1)) =
      ContinuousLinearMap.pi (fun _ => 0) := by
    apply ContinuousLinearMap.ext; intro z; funext l; simp
  refine (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.prodMk ?_
  rw [hzero_pi, hasFDerivAt_pi]
  intro l
  have hterm : ∀ i j : Fin (d + 1),
      HasFDerivAt (fun z : Point (d + 1) × Point (d + 1) => christoffel g z.1 l i j * z.2 i * z.2 j)
        (0 : Point (d + 1) × Point (d + 1) →L[ℝ] ℝ) (p, (0 : Point (d + 1))) := by
    intro i j
    have hchr : DifferentiableAt ℝ
        (fun z : Point (d + 1) × Point (d + 1) => christoffel g z.1 l i j) (p, (0 : Point (d + 1))) := by
      have h1 := (contDiffOn_christoffel hsmooth hind l i j).contDiffAt (isOpen_ball.mem_nhds hp)
      exact (h1.comp (p, (0 : Point (d + 1))) contDiff_fst.contDiffAt).differentiableAt (by simp)
    have hvi : HasFDerivAt (fun z : Point (d + 1) × Point (d + 1) => z.2 i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))) (p, (0 : Point (d + 1))) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))).hasFDerivAt
    have hvj : HasFDerivAt (fun z : Point (d + 1) × Point (d + 1) => z.2 j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))) (p, (0 : Point (d + 1))) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))).hasFDerivAt
    exact ((hchr.hasFDerivAt.mul hvi).mul hvj).congr_fderiv
      (by apply ContinuousLinearMap.ext; rintro ⟨dx, dv⟩; simp)
  have hsum : HasFDerivAt (fun z : Point (d + 1) × Point (d + 1) =>
        -∑ i, ∑ j, christoffel g z.1 l i j * z.2 i * z.2 j)
      (-(∑ _i : Fin (d + 1), ∑ _j : Fin (d + 1), (0 : Point (d + 1) × Point (d + 1) →L[ℝ] ℝ)))
      (p, (0 : Point (d + 1))) :=
    (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hterm i j).neg
  exact hsum.congr_fderiv (by simp)

lemma geo_christoffel_cancel {d : ℕ} {g : Coefficients (d + 1)} {x : Point (d + 1)}
    (hx : IndexOne d (g x)) (V W : Point (d + 1)) :
    pairing (g x) (fun l => -∑ a, ∑ b, christoffel g x l a b * V a * V b) W =
      -(∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) x k * V k * V i * W j) +
      (∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) x k * W k * V i * V j) / 2 := by
  have hsymm := entry_symm_of_indexOne hx
  unfold pairing
  calc ∑ l, ∑ m, g x l m * (-∑ a, ∑ b, christoffel g x l a b * V a * V b) * W m
      = -∑ m, ∑ a, ∑ b, (∑ l, g x m l * christoffel g x l a b) * V a * V b * W m := by
        rw [← Finset.sum_neg_distrib]
        trans ∑ l, ∑ m, ∑ a, ∑ b, -(g x m l * christoffel g x l a b * V a * V b * W m)
        · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
          simp_rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hsymm l m]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_neg_distrib]
          trans ∑ a, ∑ l, ∑ b, -(g x m l * christoffel g x l a b * V a * V b * W m)
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_neg_distrib]
          trans ∑ b, ∑ l, -(g x m l * christoffel g x l a b * V a * V b * W m)
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_neg_distrib]
          congr 1
          simp_rw [Finset.sum_mul]
    _ = -∑ m, ∑ a, ∑ b, ((partialAt (fun y => g y b m) x a +
          partialAt (fun y => g y a m) x b - partialAt (fun y => g y a b) x m) / 2) *
          V a * V b * W m := by
        congr 1
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by rw [sum_g_mul_christoffel hx m a b]
    _ = -(∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) x k * V k * V i * W j) +
        (∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) x k * W k * V i * V j) / 2 := by
        have hS1 : ∑ m, ∑ a, ∑ b, partialAt (fun y => g y b m) x a * V a * V b * W m =
            ∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) x k * V k * V i * W j := by
          trans ∑ a, ∑ b, ∑ m, partialAt (fun y => g y b m) x a * V a * V b * W m
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
        have hS2 : ∑ m, ∑ a, ∑ b, partialAt (fun y => g y a m) x b * V a * V b * W m =
            ∑ m, ∑ a, ∑ b, partialAt (fun y => g y b m) x a * V a * V b * W m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have hS3 : ∑ m, ∑ a, ∑ b, partialAt (fun y => g y a b) x m * V a * V b * W m =
            ∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) x k * W k * V i * V j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring
        have hsplit : ∑ m, ∑ a, ∑ b, ((partialAt (fun y => g y b m) x a +
            partialAt (fun y => g y a m) x b - partialAt (fun y => g y a b) x m) / 2) *
            V a * V b * W m =
            ((∑ m, ∑ a, ∑ b, partialAt (fun y => g y b m) x a * V a * V b * W m) +
             (∑ m, ∑ a, ∑ b, partialAt (fun y => g y a m) x b * V a * V b * W m) -
             (∑ m, ∑ a, ∑ b, partialAt (fun y => g y a b) x m * V a * V b * W m)) / 2 := by
          symm
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hsplit, hS2, hS1, hS3]; ring

lemma geo_energy_const_aux {d : ℕ} {r_g : ℝ} {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x))
    {c V : ℝ → Point (d + 1)}
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball 0 r_g)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (V t) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V
      (fun l => -∑ i, ∑ j, christoffel g (c t) l i j * V t i * V t j) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pairing (g (c t)) (V t) (V t) = pairing (g (c 0)) (V 0) (V 0) := by
  let Efun : ℝ → ℝ := fun s => pairing (g (c s)) (V s) (V s)
  have hEder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt Efun 0 s := by
    intro s hs
    have hcomp := hasDerivAt_pairing_comp hsmooth (hmem s hs) (hc s hs) (hV s hs) (hV s hs)
    refine hcomp.congr_deriv ?_
    have hind_s := hind (c s) (hmem s hs)
    have hsymm_pair := pairing_symm_of_indexOne hind_s (V s)
      (fun l => -∑ i, ∑ j, christoffel g (c s) l i j * V s i * V s j)
    have hcan := geo_christoffel_cancel hind_s (V s) (V s)
    rw [hsymm_pair, hcan]
    ring
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hEder s hs).hasDerivWithinAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one s hs) (hEder s hs).differentiableAt]
      ext x
      simp [(hEder s hs).hasFDerivAt.fderiv])
    ht ⟨le_rfl, zero_le_one⟩

lemma geo_gauss_const_aux {d : ℕ} {r_g : ℝ} {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x))
    {c V W U : ℝ → Point (d + 1)} {C : ℝ}
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball 0 r_g)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (V t) t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt V
      (fun l => -∑ i, ∑ j, christoffel g (c t) l i j * V t i * V t j) t)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (U t) (Icc 0 1) t)
    (hW0 : W 0 = 0)
    (hvar : ∀ t ∈ Icc (0 : ℝ) 1,
      (∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) (c t) k * W t k * V t i * V t j) +
      2 * pairing (g (c t)) (V t) (U t) = 2 * C) :
    pairing (g (c 1)) (V 1) (W 1) = C := by
  let Gfun : ℝ → ℝ := fun t => pairing (g (c t)) (V t) (W t) - t * C
  have hGder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Gfun 0 (Icc 0 1) t := by
    intro t ht
    have hpos := hmem t ht
    have hpair_d : HasDerivWithinAt (fun s => pairing (g (c s)) (V s) (W s))
        ((∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) (c t) k * V t k * V t i * W t j) +
          pairing (g (c t)) (fun l => -∑ a, ∑ b, christoffel g (c t) l a b * V t a * V t b) (W t) +
          pairing (g (c t)) (V t) (U t)) (Icc 0 1) t := by
      unfold pairing
      have hterm : ∀ i j : Fin (d + 1),
          HasDerivWithinAt (fun s => g (c s) i j * V s i * W s j)
            ((∑ k, partialAt (fun y => g y i j) (c t) k * V t k) * V t i * W t j +
              g (c t) i j * (-∑ a, ∑ b, christoffel g (c t) i a b * V t a * V t b) * W t j +
              g (c t) i j * V t i * U t j) (Icc 0 1) t := by
        intro i j
        have hg' := (hasDerivAt_g_comp hsmooth hpos (hc t ht) i j).hasDerivWithinAt (s := Icc 0 1)
        have hV' : HasDerivWithinAt (fun s => V s i)
            (-∑ a, ∑ b, christoffel g (c t) i a b * V t a * V t b) (Icc 0 1) t :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).hasFDerivAt.comp_hasDerivAt t (hV t ht)).hasDerivWithinAt
        have hWj' : HasDerivWithinAt (fun s => W s j) (U t j) (Icc 0 1) t :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t (hW t ht)
        exact ((hg'.fun_mul hV').fun_mul hWj').congr_deriv (by ring)
      have hsum : HasDerivWithinAt (fun s => ∑ i, ∑ j, g (c s) i j * V s i * W s j)
          (∑ i, ∑ j, ((∑ k, partialAt (fun y => g y i j) (c t) k * V t k) * V t i * W t j +
            g (c t) i j * (-∑ a, ∑ b, christoffel g (c t) i a b * V t a * V t b) * W t j +
            g (c t) i j * V t i * U t j)) (Icc 0 1) t :=
        HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => hterm i j
      refine hsum.congr_deriv ?_
      simp only [Finset.sum_add_distrib]
      congr 2
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    have hlin : HasDerivWithinAt (fun s : ℝ => s * C) C (Icc 0 1) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 1)).mul_const C
    refine (hpair_d.sub hlin).congr_deriv ?_
    rw [geo_christoffel_cancel (hind (c t) hpos) (V t) (W t)]
    linarith [hvar t ht]
  have hGconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hGder t ht).differentiableWithinAt)
    (fun t ht => by
      rw [(hGder t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      ext x; simp)
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  have hG0 : Gfun 0 = 0 := by simp [Gfun, hW0, pairing_zero_right]
  have hG1 : Gfun 1 = 0 := hGconst.trans hG0
  simpa [Gfun] using sub_eq_zero.mp hG1

lemma geo_L_zero_vel_aux {d : ℕ} {r_g ε r_f : ℝ} {g : Coefficients (d + 1)}
    (hε : 0 < ε) (hr_f_lt : r_f < r_g)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x))
    {Φ : (Point (d + 1) × Point (d + 1)) → ℝ → (Point (d + 1) × Point (d + 1))}
    {L : (Point (d + 1) × Point (d + 1)) → ℝ →
      ((Point (d + 1) × Point (d + 1)) →L[ℝ] (Point (d + 1) × Point (d + 1)))}
    {p : Point (d + 1)} (hp : p ∈ Metric.ball 0 r_f)
    (hΦ0 : ∀ s ∈ Icc (-ε) ε, Φ (p, 0) s = (p, 0))
    (hL0 : L (p, 0) 0 = ContinuousLinearMap.id ℝ _)
    (hLder : ∀ s ∈ Icc 0 ε, HasDerivWithinAt (L (p, 0))
      ((fderiv ℝ (geoSpray g) (Φ (p, 0) s)).comp (L (p, 0) s)) (Icc 0 ε) s)
    {s : ℝ} (hs : s ∈ Icc 0 ε) :
    L (p, 0) s = ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1)) +
        s • ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))
      (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))) := by
  have hp_rg : p ∈ Metric.ball 0 r_g := Metric.ball_subset_ball hr_f_lt.le hp
  let DF0 : (Point (d + 1) × Point (d + 1)) →L[ℝ] (Point (d + 1) × Point (d + 1)) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))) 0
  have hDF0 : fderiv ℝ (geoSpray g) (p, 0) = DF0 :=
    (hasFDerivAt_geoSpray_zero_vel hsmooth hind hp_rg).fderiv
  let M : ℝ → ((Point (d + 1) × Point (d + 1)) →L[ℝ] (Point (d + 1) × Point (d + 1))) :=
    fun t => ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1)) +
        t • ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))
      (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))
  have hMder : ∀ t, HasDerivAt M (DF0.comp (M t)) t := by
    intro t
    let A₀ := M 0
    let B₀ := DF0.comp A₀
    have hMaff : M = fun u : ℝ => A₀ + u • B₀ := by
      funext u
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dv⟩
      refine Prod.ext ?_ ?_ <;> simp [M, DF0, A₀, B₀]
    have hDFeq : B₀ = DF0.comp (M t) := by
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dv⟩
      refine Prod.ext ?_ ?_ <;> simp [M, DF0, A₀, B₀]
    have hd : HasDerivAt (fun u : ℝ => A₀ + u • B₀) B₀ t :=
      ((hasDerivAt_const t A₀).add ((hasDerivAt_id t).smul_const B₀)).congr_deriv (by simp)
    rw [← hDFeq, hMaff]
    exact hd
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ A => DF0.comp A)
    (s := fun _ => Set.univ) (K := ‖DF0‖₊) (a := 0) (b := ε) (f := L (p, 0)) (g := M)
    (fun _ _ => LipschitzOnWith.of_dist_le_mul fun A _ B _ => by
      rw [dist_eq_norm, dist_eq_norm]
      have : DF0.comp A - DF0.comp B = DF0.comp (A - B) := by
        apply ContinuousLinearMap.ext; intro z; simp
      rw [this]
      exact ContinuousLinearMap.opNorm_comp_le _ _)
    (HasDerivWithinAt.continuousOn hLder)
    (fun t ht => by
      have htIcc : t ∈ Icc 0 ε := Ico_subset_Icc_self ht
      have h1 : HasDerivWithinAt (L (p, 0))
          ((fderiv ℝ (geoSpray g) (Φ (p, 0) t)).comp (L (p, 0) t)) (Ici t) t :=
        (hLder t htIcc).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio ε, isOpen_Iio, ht.2, fun u ⟨hu1, hu2⟩ => ⟨ht.1.trans hu2, le_of_lt hu1⟩⟩)
      rwa [hΦ0 t (Icc_subset_Icc (neg_nonpos.mpr hε.le) le_rfl htIcc), hDF0] at h1)
    (fun _ _ => trivial)
    (fun t _ => (hMder t).continuousAt.continuousWithinAt)
    (fun t _ => (hMder t).hasDerivWithinAt)
    (fun _ _ => trivial)
    (by
      rw [hL0]
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dv⟩
      refine Prod.ext ?_ ?_ <;> simp [M])
    hs

theorem exists_geodesic_flow_gauss {d : ℕ} {r_g : ℝ} (hr_g : 0 < r_g)
    {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x)) :
    ∃ (r_f r_v : ℝ) (_ : 0 < r_f) (_ : r_f < r_g) (_ : 0 < r_v)
      (geoPos geoVel : Point (d + 1) → Point (d + 1) → ℝ → Point (d + 1))
      (DExp : (Point (d + 1) × Point (d + 1)) →
        ((Point (d + 1) × Point (d + 1)) →L[ℝ] Point (d + 1)))
      (C_pos : ℝ),
      0 ≤ C_pos ∧
      (∀ p ∈ Metric.ball 0 r_f, ∀ v ∈ Metric.ball 0 r_v,
        geoPos p v 0 = p ∧
        geoVel p v 0 = v ∧
        (∀ t ∈ Icc (0 : ℝ) 1, geoPos p v t ∈ Metric.ball 0 r_g) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (geoPos p v) (geoVel p v t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (geoPos p v) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, pairing (g (geoPos p v t)) (geoVel p v t) (geoVel p v t) = pairing (g p) v v) ∧
        (v ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, geoVel p v t ≠ 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ‖geoPos p v t‖ ≤ C_pos * max ‖p‖ ‖v‖) ∧
        HasStrictFDerivAt (fun pv : Point (d + 1) × Point (d + 1) => geoPos pv.1 pv.2 1) (DExp (p, v)) (p, v) ∧
        (∀ u : Point (d + 1), pairing (g (geoPos p v 1)) (geoVel p v 1) (DExp (p, v) (0, u)) = pairing (g p) v u)) ∧
      (∀ p ∈ Metric.ball 0 r_f, geoPos p 0 1 = p) ∧
      (∀ p ∈ Metric.ball 0 r_f, DExp (p, 0) =
        ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1)) +
        ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))) ∧
      ContinuousOn DExp (Metric.ball 0 r_f ×ˢ Metric.ball 0 r_v) := by
  have hF : ContDiffOn ℝ ∞ (geoSpray g) (Metric.ball (0 : Point (d + 1) × Point (d + 1)) r_g) :=
    contDiffOn_geoSpray hsmooth hind
  obtain ⟨ε, a, r_f, hε, ha, hr_f, hr_f_le_a, ha_lt_rg, Φ, L, ⟨K_F, hlipF⟩, hΦ, ⟨C_Φ, hΦ_lip⟩,
    hL, hLcont, hStrict⟩ := exists_c1_local_flow hr_g hF
  have hr_f_lt_rg : r_f < r_g := lt_of_le_of_lt hr_f_le_a ha_lt_rg
  let τ : ℝ := ε / 2
  have hτ : 0 < τ := half_pos hε
  let geoPos : Point (d + 1) → Point (d + 1) → ℝ → Point (d + 1) :=
    fun p v t => (Φ (p, τ⁻¹ • v) (τ * t)).1
  let geoVel : Point (d + 1) → Point (d + 1) → ℝ → Point (d + 1) :=
    fun p v t => τ • (Φ (p, τ⁻¹ • v) (τ * t)).2
  let scaleMap : Point (d + 1) × Point (d + 1) →L[ℝ] Point (d + 1) × Point (d + 1) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1)))
      (τ⁻¹ • ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))
  let DExp : (Point (d + 1) × Point (d + 1)) →
      ((Point (d + 1) × Point (d + 1)) →L[ℝ] Point (d + 1)) :=
    fun pv => ((ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))).comp
      (L (scaleMap pv) τ)).comp scaleMap
  have hmem_cb : ∀ {p v : Point (d + 1)},
      p ∈ closedBall 0 r_f → v ∈ closedBall 0 (τ * r_f) →
      (p, τ⁻¹ • v) ∈ closedBall (0 : Point (d + 1) × Point (d + 1)) r_f := by
    intro p v hp hv
    rw [mem_closedBall_zero_iff] at hp hv ⊢
    rw [Prod.norm_def]
    refine max_le hp ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    exact (inv_mul_le_iff₀ hτ).mpr hv
  have hmem_ball : ∀ {p v : Point (d + 1)},
      p ∈ Metric.ball 0 r_f → v ∈ Metric.ball 0 (τ * r_f) →
      (p, τ⁻¹ • v) ∈ Metric.ball (0 : Point (d + 1) × Point (d + 1)) r_f := by
    intro p v hp hv
    rw [mem_ball_zero_iff] at hp hv ⊢
    rw [Prod.norm_def]
    refine max_lt hp ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    exact (inv_mul_lt_iff₀ hτ).mpr hv
  have hτt_Ioo : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → τ * t ∈ Ioo (-ε) ε := by
    intro t ht
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2, show τ = ε / 2 from rfl]⟩
  have hτt_Icc : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → τ * t ∈ Icc (-ε) ε :=
    fun ht => Ioo_subset_Icc_self (hτt_Ioo ht)
  have hτt_Icc0 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → τ * t ∈ Icc 0 ε :=
    fun ht => ⟨mul_nonneg hτ.le ht.1, (hτt_Ioo ht).2.le⟩
  have hgeo_ball : ∀ {p v : Point (d + 1)},
      p ∈ closedBall 0 r_f → v ∈ closedBall 0 (τ * r_f) →
      ∀ t ∈ Icc (0 : ℝ) 1, geoPos p v t ∈ Metric.ball 0 r_g := by
    intro p v hp hv t ht
    have h1 := (hΦ (p, τ⁻¹ • v) (hmem_cb hp hv)).2.1 (τ * t) (hτt_Icc ht)
    rw [mem_closedBall_zero_iff] at h1
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt ((le_max_left _ _).trans h1) ha_lt_rg
  have hgeo_deriv : ∀ {p v : Point (d + 1)},
      p ∈ closedBall 0 r_f → v ∈ closedBall 0 (τ * r_f) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (geoPos p v) (geoVel p v t) t ∧
        HasDerivAt (geoVel p v)
          (fun l => -∑ i, ∑ j, christoffel g (geoPos p v t) l i j * geoVel p v t i * geoVel p v t j) t := by
    intro p v hp hv t ht
    have hIoo := hτt_Ioo ht
    have hΦd : HasDerivAt (Φ (p, τ⁻¹ • v)) (geoSpray g (Φ (p, τ⁻¹ • v) (τ * t))) (τ * t) :=
      ((hΦ (p, τ⁻¹ • v) (hmem_cb hp hv)).2.2.1 (τ * t) (Ioo_subset_Icc_self hIoo)).hasDerivAt
        (Icc_mem_nhds hIoo.1 hIoo.2)
    have hcomp : HasDerivAt (fun s => Φ (p, τ⁻¹ • v) (τ * s))
        (τ • geoSpray g (Φ (p, τ⁻¹ • v) (τ * t))) t := by
      have hmul : HasDerivAt (fun s : ℝ => τ * s) τ t := by
        simpa using (hasDerivAt_id t).const_mul τ
      exact hΦd.scomp t hmul
    constructor
    · exact ((ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.comp_hasDerivAt t hcomp).congr_deriv
        (by simp [geoVel, geoSpray])
    · refine (((ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.comp_hasDerivAt t hcomp).const_smul τ).congr_deriv ?_
      ext l
      simp only [geoPos, geoVel, geoSpray, ContinuousLinearMap.coe_snd', Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hgeo_smooth : ∀ {p v : Point (d + 1)},
      p ∈ closedBall 0 r_f → v ∈ closedBall 0 (τ * r_f) →
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (geoPos p v) t := by
    intro p v hp hv t ht
    have hIoo := hτt_Ioo ht
    have h1 : ContDiffAt ℝ ∞ (Φ (p, τ⁻¹ • v)) (τ * t) :=
      (hΦ (p, τ⁻¹ • v) (hmem_cb hp hv)).2.2.2.contDiffAt (Icc_mem_nhds hIoo.1 hIoo.2)
    exact contDiff_fst.contDiffAt.comp t (h1.comp t (contDiff_const.mul contDiff_id).contDiffAt)
  have hgeo_energy : ∀ {p v : Point (d + 1)},
      p ∈ closedBall 0 r_f → v ∈ closedBall 0 (τ * r_f) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        pairing (g (geoPos p v t)) (geoVel p v t) (geoVel p v t) = pairing (g p) v v := by
    intro p v hp hv t ht
    have h1 := geo_energy_const_aux hsmooth hind (hgeo_ball hp hv)
      (fun s hs => (hgeo_deriv hp hv s hs).1) (fun s hs => (hgeo_deriv hp hv s hs).2) ht
    simpa [geoPos, geoVel, (hΦ (p, τ⁻¹ • v) (hmem_cb hp hv)).1, smul_smul,
      mul_inv_cancel₀ hτ.ne'] using h1
  have hzero_vel_unique : ∀ {p v : Point (d + 1)},
      p ∈ closedBall 0 r_f → v ∈ closedBall 0 (τ * r_f) →
      (∃ t₀ ∈ Icc (0 : ℝ) 1, geoVel p v t₀ = 0) → v = 0 := by
    intro p v hp hv ⟨t₀, ht₀, hvt0⟩
    let z0 := (p, τ⁻¹ • v)
    have hz0 : z0 ∈ closedBall 0 r_f := hmem_cb hp hv
    let p0 := (Φ z0 (τ * t₀)).1
    have hΦt0 : Φ z0 (τ * t₀) = (p0, 0) := by
      refine Prod.ext rfl ?_
      have := congrArg (fun u => τ⁻¹ • u) hvt0
      simpa [geoVel, smul_smul, inv_mul_cancel₀ hτ.ne'] using this
    have hp0_mem : (p0, (0 : Point (d + 1))) ∈ closedBall 0 a := by
      rw [← hΦt0]; exact (hΦ z0 hz0).2.1 (τ * t₀) (hτt_Icc ht₀)
    have huniq := ODE_solution_unique_of_mem_Icc (v := fun _ => geoSpray g)
      (s := fun _ => closedBall 0 a) (K := K_F) (a := -ε) (b := ε) (t₀ := τ * t₀)
      (fun _ _ => hlipF) (hτt_Ioo ht₀)
      (HasDerivWithinAt.continuousOn (hΦ z0 hz0).2.2.1)
      (fun s hs => ((hΦ z0 hz0).2.2.1 s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2))
      (fun s hs => (hΦ z0 hz0).2.1 s (Ioo_subset_Icc_self hs))
      continuousOn_const
      (fun s _ => by
        have h0 : geoSpray g (p0, 0) = (0, 0) := by ext <;> simp [geoSpray]
        rw [h0]; exact hasDerivAt_const s (p0, (0 : Point (d + 1))))
      (fun _ _ => hp0_mem)
      hΦt0
    have h0 := huniq ⟨neg_nonpos.mpr hε.le, hε.le⟩
    rw [(hΦ z0 hz0).1] at h0
    have h2 : τ⁻¹ • v = 0 := congrArg Prod.snd h0
    have := congrArg (fun u => τ • u) h2
    simpa [smul_smul, mul_inv_cancel₀ hτ.ne'] using this
  have hΦ_zero_vel : ∀ {p : Point (d + 1)}, p ∈ closedBall 0 r_f →
      ∀ s ∈ Icc (-ε) ε, Φ (p, 0) s = (p, 0) := by
    intro p hp s hs
    have hp0 : (p, (0 : Point (d + 1))) ∈ closedBall 0 r_f := by
      simpa using hmem_cb hp (mem_closedBall_self (by positivity))
    have hp0a : (p, (0 : Point (d + 1))) ∈ closedBall 0 a := closedBall_subset_closedBall hr_f_le_a hp0
    exact ODE_solution_unique_of_mem_Icc (v := fun _ => geoSpray g)
      (s := fun _ => closedBall 0 a) (K := K_F) (a := -ε) (b := ε) (t₀ := 0)
      (fun _ _ => hlipF) ⟨neg_lt_zero.mpr hε, hε⟩
      (HasDerivWithinAt.continuousOn (hΦ (p, 0) hp0).2.2.1)
      (fun t ht => ((hΦ (p, 0) hp0).2.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))
      (fun t ht => (hΦ (p, 0) hp0).2.1 t (Ioo_subset_Icc_self ht))
      continuousOn_const
      (fun t _ => by
        have h0 : geoSpray g (p, 0) = (0, 0) := by ext <;> simp [geoSpray]
        rw [h0]; exact hasDerivAt_const t (p, (0 : Point (d + 1))))
      (fun _ _ => hp0a)
      (hΦ (p, 0) hp0).1 hs
  have hL_zero_vel : ∀ {p : Point (d + 1)}, p ∈ Metric.ball 0 r_f → ∀ s ∈ Icc 0 ε,
      L (p, 0) s = ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1)) +
          s • ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1)))
        (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))) := by
    intro p hp s hs
    have hp_cb : (p, (0 : Point (d + 1))) ∈ closedBall 0 r_f := by
      simpa using ball_subset_closedBall (hmem_ball hp (mem_ball_self (by positivity)))
    exact geo_L_zero_vel_aux hε hr_f_lt_rg hsmooth hind hp
      (hΦ_zero_vel (ball_subset_closedBall hp)) (hL (p, 0) hp_cb).1 (hL (p, 0) hp_cb).2 hs
  have hgauss : ∀ {p v : Point (d + 1)},
      p ∈ Metric.ball 0 r_f → v ∈ Metric.ball 0 (τ * r_f) → ∀ u : Point (d + 1),
      pairing (g (geoPos p v 1)) (geoVel p v 1) (DExp (p, v) (0, u)) = pairing (g p) v u := by
    intro p v hp hv u
    let z := (p, τ⁻¹ • v)
    have hz_ball : z ∈ Metric.ball 0 r_f := hmem_ball hp hv
    have hz_cb : z ∈ closedBall 0 r_f := ball_subset_closedBall hz_ball
    let hvec : Point (d + 1) × Point (d + 1) := (0, τ⁻¹ • u)
    let W : ℝ → Point (d + 1) := fun t => (L z (τ * t) hvec).1
    let U : ℝ → Point (d + 1) := fun t => τ • (L z (τ * t) hvec).2
    have hW0 : W 0 = 0 := by simp [W, (hL z hz_cb).1, hvec]
    have hWder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W (U t) (Icc 0 1) t := by
      intro t ht
      have htIcc : τ * t ∈ Icc 0 ε := hτt_Icc0 ht
      have hLapp : HasDerivWithinAt (fun s => L z s hvec)
          ((fderiv ℝ (geoSpray g) (Φ z (τ * t))) (L z (τ * t) hvec)) (Icc 0 ε) (τ * t) := by
        simpa using ((hL z hz_cb).2 (τ * t) htIcc).clm_apply
          (hasDerivWithinAt_const (τ * t) (Icc 0 ε) hvec)
      have hmul : HasDerivWithinAt (fun s : ℝ => τ * s) τ (Icc 0 1) t := by
        simpa using (hasDerivWithinAt_id t (Icc 0 1)).const_mul τ
      have hcomp := hLapp.scomp t hmul (fun s hs => hτt_Icc0 hs)
      have hfst := (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.comp_hasDerivWithinAt t hcomp
      have hDF1 : ∀ y ∈ Metric.ball 0 r_g, ∀ k : Point (d + 1) × Point (d + 1),
          (fderiv ℝ (geoSpray g) y k).1 = k.2 := by
        intro y hy k
        have hFdiff : DifferentiableAt ℝ (geoSpray g) y :=
          (hF.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
        have h1 : HasFDerivAt (fun w => (geoSpray g w).1)
            ((ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))).comp (fderiv ℝ (geoSpray g) y)) y :=
          (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.comp y hFdiff.hasFDerivAt
        have h2 : HasFDerivAt (fun w : Point (d + 1) × Point (d + 1) => (geoSpray g w).1)
            (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))) y :=
          (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt
        exact congrFun (congrArg (fun T : _ →L[ℝ] _ => (T : _ → _)) (h1.unique h2)) k
      have hΦ_rg : Φ z (τ * t) ∈ Metric.ball 0 r_g :=
        closedBall_subset_ball ha_lt_rg ((hΦ z hz_cb).2.1 (τ * t) (hτt_Icc ht))
      refine hfst.congr_deriv ?_
      simp only [U, ContinuousLinearMap.coe_fst', Prod.smul_fst]
      congr 1
      exact hDF1 _ hΦ_rg _
    have hvar : ∀ t ∈ Icc (0 : ℝ) 1,
        (∑ i, ∑ j, ∑ k, partialAt (fun y => g y i j) (geoPos p v t) k * W t k *
          geoVel p v t i * geoVel p v t j) +
        2 * pairing (g (geoPos p v t)) (geoVel p v t) (U t) =
        2 * pairing (g p) v u := by
      intro t ht
      have hstrict_t := (hStrict z hz_ball (τ * t) (hτt_Icc0 ht)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (p, τ⁻¹ • (v + s • u))) hvec (0 : ℝ) := by
        have h1 : HasDerivAt (fun _ : ℝ => p) 0 (0 : ℝ) := hasDerivAt_const (0 : ℝ) p
        have h2 : HasDerivAt (fun s : ℝ => τ⁻¹ • (v + s • u)) (τ⁻¹ • u) (0 : ℝ) :=
          ((((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v).const_smul τ⁻¹).congr_deriv (by simp)
        exact h1.prodMk h2
      have hΦs : HasDerivAt (fun s : ℝ => Φ (p, τ⁻¹ • (v + s • u)) (τ * t))
          (L z (τ * t) hvec) (0 : ℝ) := by
        have hst : HasFDerivAt (fun w => Φ w (τ * t)) (L z (τ * t)) (p, τ⁻¹ • (v + (0 : ℝ) • u)) := by
          simpa [z] using hstrict_t
        exact hst.comp_hasDerivAt (0 : ℝ) hline
      have hpos_s : HasDerivAt (fun s => geoPos p (v + s • u) t) (W t) (0 : ℝ) :=
        (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hΦs
      have hvel_s : HasDerivAt (fun s => geoVel p (v + s • u) t) (U t) (0 : ℝ) :=
        ((ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hΦs).const_smul τ
      have hpos_mem : geoPos p v t ∈ Metric.ball 0 r_g :=
        hgeo_ball (ball_subset_closedBall hp) (ball_subset_closedBall hv) t ht
      have hLHS := hasDerivAt_pairing_comp hsmooth (c := fun s => geoPos p (v + s • u) t)
        (u := fun s => geoVel p (v + s • u) t) (v := fun s => geoVel p (v + s • u) t)
        (by simpa using hpos_mem) hpos_s hvel_s hvel_s
      have hEqEv : (fun s => pairing (g (geoPos p (v + s • u) t))
            (geoVel p (v + s • u) t) (geoVel p (v + s • u) t)) =ᶠ[𝓝 (0 : ℝ)]
          (fun s => pairing (g p) (v + s • u) (v + s • u)) := by
        have hv_open : (fun s : ℝ => v + s • u) ⁻¹' Metric.ball 0 (τ * r_f) ∈ 𝓝 (0 : ℝ) :=
          ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
            (by simpa using isOpen_ball.mem_nhds hv))
        filter_upwards [hv_open] with s hs
        exact hgeo_energy (ball_subset_closedBall hp) (ball_subset_closedBall hs) t ht
      have hRHS : HasDerivAt (fun s : ℝ => pairing (g p) (v + s • u) (v + s • u))
          (2 * pairing (g p) v u) (0 : ℝ) := by
        have hpoly : (fun s : ℝ => pairing (g p) (v + s • u) (v + s • u)) =
            fun s : ℝ => pairing (g p) v v + (2 * pairing (g p) v u) * s + pairing (g p) u u * s ^ 2 := by
          ext s
          rw [pairing_add_left, pairing_add_right, pairing_add_right,
            pairing_smul_left, pairing_smul_right, pairing_smul_left, pairing_smul_right,
            pairing_symm_of_indexOne (hind p (Metric.ball_subset_ball hr_f_lt_rg.le hp)) u v]
          ring
        rw [hpoly]
        have h1 := ((hasDerivAt_const (0 : ℝ) (pairing (g p) v v)).add
          ((hasDerivAt_id (0 : ℝ)).const_mul (2 * pairing (g p) v u))).add
          (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (pairing (g p) u u)))
        exact h1.congr_deriv (by simp)
      have huniq := hLHS.unique (hRHS.congr_of_eventuallyEq hEqEv)
      simp only [zero_smul, add_zero] at huniq
      have hsymm := pairing_symm_of_indexOne (hind _ hpos_mem) (U t) (geoVel p v t)
      linarith
    have hres := geo_gauss_const_aux hsmooth hind
      (hgeo_ball (ball_subset_closedBall hp) (ball_subset_closedBall hv))
      (fun t ht => (hgeo_deriv (ball_subset_closedBall hp) (ball_subset_closedBall hv) t ht).1)
      (fun t ht => (hgeo_deriv (ball_subset_closedBall hp) (ball_subset_closedBall hv) t ht).2)
      hWder hW0 hvar
    simpa [W, DExp, scaleMap, z, hvec] using hres
  let C_pos : ℝ := (C_Φ : ℝ) * max 1 τ⁻¹
  have hC_pos_nn : 0 ≤ C_pos := by positivity
  have hτ_Icc0 : τ ∈ Icc 0 ε := ⟨hτ.le, by linarith [show τ = ε / 2 from rfl]⟩
  have hτ_Icc : τ ∈ Icc (-ε) ε := ⟨by linarith, hτ_Icc0.2⟩
  refine ⟨r_f, τ * r_f, hr_f, hr_f_lt_rg, mul_pos hτ hr_f, geoPos, geoVel, DExp, C_pos, hC_pos_nn,
    ?_, ?_, ?_, ?_⟩
  · intro p hp v hv
    have hp_cb := ball_subset_closedBall hp
    have hv_cb := ball_subset_closedBall hv
    refine ⟨by simp [geoPos, (hΦ (p, τ⁻¹ • v) (hmem_cb hp_cb hv_cb)).1],
      by simp [geoVel, (hΦ (p, τ⁻¹ • v) (hmem_cb hp_cb hv_cb)).1, smul_smul, mul_inv_cancel₀ hτ.ne'],
      hgeo_ball hp_cb hv_cb,
      fun t ht => (hgeo_deriv hp_cb hv_cb t ht).1,
      hgeo_smooth hp_cb hv_cb,
      hgeo_energy hp_cb hv_cb,
      fun hvne t ht h0 => hvne (hzero_vel_unique hp_cb hv_cb ⟨t, ht, h0⟩),
      ?_, ?_, hgauss hp hv⟩
    · intro t ht
      have hlip := (hΦ_lip (τ * t) (hτt_Icc ht)).dist_le_mul (p, τ⁻¹ • v) (hmem_cb hp_cb hv_cb)
        ((0 : Point (d + 1)), (0 : Point (d + 1))) (mem_closedBall_self hr_f.le)
      rw [hΦ_zero_vel (mem_closedBall_self hr_f.le) (τ * t) (hτt_Icc ht)] at hlip
      have hdist0 : dist (Φ (p, τ⁻¹ • v) (τ * t)) (0, 0) = ‖Φ (p, τ⁻¹ • v) (τ * t)‖ := by
        rw [show ((0 : Point (d + 1)), (0 : Point (d + 1))) = 0 from rfl, dist_zero_right]
      have hdist1 : dist (p, τ⁻¹ • v) (0, 0) = ‖(p, τ⁻¹ • v)‖ := by
        rw [show ((0 : Point (d + 1)), (0 : Point (d + 1))) = 0 from rfl, dist_zero_right]
      rw [hdist0, hdist1] at hlip
      have hsc_le : ‖(p, τ⁻¹ • v)‖ ≤ max 1 τ⁻¹ * max ‖p‖ ‖v‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · calc ‖p‖ = 1 * ‖p‖ := (one_mul _).symm
            _ ≤ max 1 τ⁻¹ * max ‖p‖ ‖v‖ :=
                mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity)
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
          exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
      calc ‖geoPos p v t‖ ≤ ‖Φ (p, τ⁻¹ • v) (τ * t)‖ := le_max_left _ _
        _ ≤ (C_Φ : ℝ) * ‖(p, τ⁻¹ • v)‖ := hlip
        _ ≤ (C_Φ : ℝ) * (max 1 τ⁻¹ * max ‖p‖ ‖v‖) :=
            mul_le_mul_of_nonneg_left hsc_le (NNReal.coe_nonneg C_Φ)
        _ = C_pos * max ‖p‖ ‖v‖ := by ring
    · have h1 := (hStrict (scaleMap (p, v)) (hmem_ball hp hv) τ hτ_Icc0).comp
        (p, v) scaleMap.hasStrictFDerivAt
      have h2 := (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))).hasStrictFDerivAt.comp
        (p, v) h1
      exact h2.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun pv => by simp [geoPos, scaleMap])
  · intro p hp
    simp [geoPos, hΦ_zero_vel (ball_subset_closedBall hp) τ hτ_Icc]
  · intro p hp
    have hL0 := hL_zero_vel hp τ hτ_Icc0
    apply ContinuousLinearMap.ext
    rintro ⟨dp, dv⟩
    simp [DExp, scaleMap, hL0, smul_smul, mul_inv_cancel₀ hτ.ne']
  · let E1 := Point (d + 1)
    let E2 := Point (d + 1) × Point (d + 1)
    have hLcont_τ : ContinuousOn (fun pv : E2 => L (scaleMap pv) τ)
        (Metric.ball 0 r_f ×ˢ Metric.ball 0 (τ * r_f)) :=
      (hLcont τ hτ_Icc0).comp scaleMap.continuous.continuousOn
        (fun pv ⟨hp, hv⟩ => ball_subset_closedBall (hmem_ball hp hv))
    have hc1 : ContinuousOn (fun pv : E2 =>
        (ContinuousLinearMap.fst ℝ E1 E1).comp (L (scaleMap pv) τ))
        (Metric.ball 0 r_f ×ˢ Metric.ball 0 (τ * r_f)) :=
      ((ContinuousLinearMap.compL ℝ E2 E2 E1 (ContinuousLinearMap.fst ℝ E1 E1)).continuous.comp_continuousOn hLcont_τ)
    have hcompR : Continuous (fun T : E2 →L[ℝ] E1 => T.comp scaleMap) :=
      (ContinuousLinearMap.compL ℝ E2 E2 E1).flip scaleMap |>.continuous
    exact hcompR.comp_continuousOn hc1

theorem exists_geodesic_log_gauss {d : ℕ} {r_g : ℝ} (hr_g : 0 < r_g)
    {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r_g))
    (hind : ∀ x ∈ Metric.ball 0 r_g, IndexOne d (g x)) :
    ∃ (δ₁ : ℝ) (_ : 0 < δ₁) (_ : δ₁ < r_g)
      (geoPos geoVel : Point (d + 1) → Point (d + 1) → ℝ → Point (d + 1))
      (Log : Point (d + 1) → Point (d + 1) → Point (d + 1)),
      (∀ p ∈ Metric.ball 0 δ₁, ∀ q ∈ Metric.ball 0 δ₁,
        let v := Log p q
        geoPos p v 0 = p ∧
        geoPos p v 1 = q ∧
        geoVel p v 0 = v ∧
        (∀ t ∈ Icc (0 : ℝ) 1, geoPos p v t ∈ Metric.ball 0 r_g) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (geoPos p v) (geoVel p v t) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (geoPos p v) t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, pairing (g (geoPos p v t)) (geoVel p v t) (geoVel p v t) = pairing (g p) v v) ∧
        (v ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, geoVel p v t ≠ 0)) ∧
      (∀ p ∈ Metric.ball 0 δ₁, Log p p = 0) ∧
      (∀ p ∈ Metric.ball 0 δ₁, ∀ q ∈ Metric.ball 0 δ₁, Log p q = 0 → p = q) ∧
      ContinuousOn (fun pq : Point (d + 1) × Point (d + 1) => Log pq.1 pq.2)
        (Metric.ball 0 δ₁ ×ˢ Metric.ball 0 δ₁) ∧
      (∀ p ∈ Metric.ball 0 δ₁, HasFDerivAt (Log p) (ContinuousLinearMap.id ℝ (Point (d + 1))) p) ∧
      (∀ δ₀ > 0, ∃ δ₂ > 0, δ₂ ≤ δ₁ ∧ ∀ p ∈ Metric.ball 0 δ₂, ∀ q ∈ Metric.ball 0 δ₂,
        ∀ t ∈ Icc (0 : ℝ) 1, geoPos p (Log p q) t ∈ Metric.ball 0 δ₀) ∧
      (∀ p ∈ Metric.ball 0 δ₁, ∀ q ∈ Metric.ball 0 δ₁,
        HasFDerivAt (fun q' => pairing (g p) (Log p q') (Log p q'))
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun u => 2 * pairing (g q) (geoVel p (Log p q) 1) u
               map_add' := fun u₁ u₂ => by rw [pairing_add_right]; ring
               map_smul' := fun a u => by rw [pairing_smul_right]; simp only [RingHom.id_apply, smul_eq_mul]; ring }
              : Point (d + 1) →ₗ[ℝ] ℝ)) q) := by
  obtain ⟨r_f, r_v, hr_f, hr_f_lt_rg, hr_v, geoPos, geoVel, DExp, C_pos, hC_pos_nn,
    hflow, hpos0, hDExp0, hDExp_cont⟩ := exists_geodesic_flow_gauss hr_g hsmooth hind
  let Ψ : Point (d + 1) × Point (d + 1) → Point (d + 1) × Point (d + 1) :=
    fun pv => (pv.1, geoPos pv.1 pv.2 1)
  let DΨ : Point (d + 1) × Point (d + 1) →
      (Point (d + 1) × Point (d + 1) →L[ℝ] Point (d + 1) × Point (d + 1)) :=
    fun pv => ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))) (DExp pv)
  have hΨ_strict : ∀ pv : Point (d + 1) × Point (d + 1),
      pv.1 ∈ Metric.ball 0 r_f → pv.2 ∈ Metric.ball 0 r_v →
      HasStrictFDerivAt Ψ (DΨ pv) pv := by
    intro ⟨p, v⟩ hp hv
    exact (ContinuousLinearMap.fst ℝ (Point (d + 1)) (Point (d + 1))).hasStrictFDerivAt.prodMk
      (hflow p hp v hv).2.2.2.2.2.2.2.2.1
  let E_shear : (Point (d + 1) × Point (d + 1)) ≃L[ℝ] (Point (d + 1) × Point (d + 1)) :=
    { toFun := fun pv => (pv.1, pv.1 + pv.2)
      invFun := fun pq => (pq.1, pq.2 - pq.1)
      left_inv := fun ⟨p, v⟩ => by simp
      right_inv := fun ⟨p, q⟩ => by simp
      map_add' := fun ⟨p1, v1⟩ ⟨p2, v2⟩ => by ext <;> simp [add_add_add_comm]
      map_smul' := fun a ⟨p, v⟩ => by ext <;> simp [smul_add]
      continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
  have hDΨ_p0 : ∀ p ∈ Metric.ball (0 : Point (d + 1)) r_f, DΨ (p, 0) = E_shear.toContinuousLinearMap := by
    intro p hp
    apply ContinuousLinearMap.ext
    rintro ⟨dp, dv⟩
    refine Prod.ext ?_ ?_ <;> simp [DΨ, hDExp0 p hp, E_shear]
  have hΨ0 : HasStrictFDerivAt Ψ E_shear.toContinuousLinearMap (0, 0) := by
    rw [← hDΨ_p0 0 (mem_ball_self hr_f)]
    exact hΨ_strict (0, 0) (mem_ball_self hr_f) (mem_ball_self hr_v)
  let hΨ_homeo := hΨ0.toOpenPartialHomeomorph Ψ
  have hΨ_zero_val : Ψ (0, 0) = (0, 0) := by
    simp [Ψ, hpos0 0 (mem_ball_self hr_f)]
  have hDΨ_cont : ContinuousAt DΨ (0, 0) := by
    let E1 := Point (d + 1)
    let E2 := Point (d + 1) × Point (d + 1)
    have hnhds0 : Metric.ball (0 : E1) r_f ×ˢ Metric.ball (0 : E1) r_v ∈ 𝓝 ((0, 0) : E2) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds (0 : E1) hr_f) (Metric.ball_mem_nhds (0 : E1) hr_v)
    have hDExp_at : ContinuousAt DExp (0, 0) := hDExp_cont.continuousAt hnhds0
    have hDΨ_eq : DΨ = fun pv =>
        (ContinuousLinearMap.inl ℝ E1 E1).comp (ContinuousLinearMap.fst ℝ E1 E1) +
        (ContinuousLinearMap.inr ℝ E1 E1).comp (DExp pv) := by
      funext pv; apply ContinuousLinearMap.ext; intro z; ext <;> simp [DΨ]
    rw [hDΨ_eq]
    exact continuousAt_const.add
      ((ContinuousLinearMap.compL ℝ E2 E1 E2 (ContinuousLinearMap.inr ℝ E1 E1)).continuous.continuousAt.comp
        hDExp_at)
  have hinv_nhds : {pv | IsUnit (DΨ pv)} ∈ 𝓝 ((0, 0) : Point (d + 1) × Point (d + 1)) := by
    have h0unit : IsUnit (DΨ (0, 0)) := by
      rw [hDΨ_p0 0 (mem_ball_self hr_f)]
      exact ⟨ContinuousLinearEquiv.toUnit E_shear, rfl⟩
    exact hDΨ_cont.preimage_mem_nhds (Units.isOpen.mem_nhds h0unit)
  have htgt_nhds : hΨ_homeo.source ∩ hΨ_homeo.target ∩
      hΨ_homeo.symm ⁻¹' (hΨ_homeo.source ∩ (Metric.ball 0 r_f ×ˢ Metric.ball 0 r_v) ∩
        {pv | IsUnit (DΨ pv)}) ∈ 𝓝 ((0, 0) : Point (d + 1) × Point (d + 1)) := by
    have h0src : (0, 0) ∈ hΨ_homeo.source := hΨ0.mem_toOpenPartialHomeomorph_source
    have h0tgt : (0, 0) ∈ hΨ_homeo.target := by
      rw [← hΨ_zero_val]; exact hΨ0.image_mem_toOpenPartialHomeomorph_target
    have hΨ_coe0 : hΨ_homeo (0, 0) = (0, 0) := by
      simpa [hΨ_homeo, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hΨ_zero_val
    have hsymm0 : hΨ_homeo.symm (0, 0) = (0, 0) := by
      have h := hΨ_homeo.left_inv h0src
      rwa [hΨ_coe0] at h
    have hsymm_cont : ContinuousAt hΨ_homeo.symm (0, 0) :=
      hΨ_homeo.continuousOn_symm.continuousAt (hΨ_homeo.open_target.mem_nhds h0tgt)
    exact Filter.inter_mem
      (Filter.inter_mem (hΨ_homeo.open_source.mem_nhds h0src) (hΨ_homeo.open_target.mem_nhds h0tgt))
      (hsymm_cont.preimage_mem_nhds (by
        rw [hsymm0]
        exact Filter.inter_mem (Filter.inter_mem
          (hΨ_homeo.open_source.mem_nhds h0src)
          (by
            rw [nhds_prod_eq]
            exact Filter.prod_mem_prod (Metric.ball_mem_nhds (0 : Point (d + 1)) hr_f)
              (Metric.ball_mem_nhds (0 : Point (d + 1)) hr_v)))
          hinv_nhds))
  obtain ⟨δ₁₀, hδ₁₀, hδ₁₀sub⟩ := Metric.mem_nhds_iff.mp htgt_nhds
  let δ₁ : ℝ := min δ₁₀ (r_f / 2)
  have hδ₁ : 0 < δ₁ := lt_min hδ₁₀ (half_pos hr_f)
  have hδ₁_lt_rf : δ₁ < r_f := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_f)
  have hδ₁_lt_rg : δ₁ < r_g := lt_trans hδ₁_lt_rf hr_f_lt_rg
  let Log : Point (d + 1) → Point (d + 1) → Point (d + 1) :=
    fun p q => (hΨ_homeo.symm (p, q)).2
  have hpq_mem : ∀ {p q : Point (d + 1)}, p ∈ Metric.ball 0 δ₁ → q ∈ Metric.ball 0 δ₁ →
      (p, q) ∈ hΨ_homeo.source ∧
      (p, q) ∈ hΨ_homeo.target ∧
      hΨ_homeo.symm (p, q) ∈ hΨ_homeo.source ∧
      (hΨ_homeo.symm (p, q)).1 ∈ Metric.ball 0 r_f ∧
      (hΨ_homeo.symm (p, q)).2 ∈ Metric.ball 0 r_v ∧
      IsUnit (DΨ (hΨ_homeo.symm (p, q))) := by
    intro p q hp hq
    have hball : (p, q) ∈ Metric.ball (0 : Point (d + 1) × Point (d + 1)) δ₁₀ := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hp) (min_le_left _ _))
        (lt_of_lt_of_le (mem_ball_zero_iff.mp hq) (min_le_left _ _))
    obtain ⟨⟨h0, h1⟩, ⟨⟨h2, ⟨h3, h4⟩⟩, h5⟩⟩ := hδ₁₀sub hball
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  have hsymm_fst : ∀ {p q : Point (d + 1)}, p ∈ Metric.ball 0 δ₁ → q ∈ Metric.ball 0 δ₁ →
      (hΨ_homeo.symm (p, q)).1 = p ∧ geoPos p (Log p q) 1 = q := by
    intro p q hp hq
    have hright : hΨ_homeo (hΨ_homeo.symm (p, q)) = (p, q) :=
      hΨ_homeo.right_inv (hpq_mem hp hq).2.1
    have hΨeq : Ψ (hΨ_homeo.symm (p, q)) = (p, q) := by
      simpa [hΨ_homeo, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hright
    have hfst : (hΨ_homeo.symm (p, q)).1 = p := congrArg Prod.fst hΨeq
    have hsnd : geoPos (hΨ_homeo.symm (p, q)).1 (hΨ_homeo.symm (p, q)).2 1 = q :=
      congrArg Prod.snd hΨeq
    rw [hfst] at hsnd
    exact ⟨hfst, hsnd⟩
  have hsymm_eq : ∀ {p q : Point (d + 1)}, p ∈ Metric.ball 0 δ₁ → q ∈ Metric.ball 0 δ₁ →
      hΨ_homeo.symm (p, q) = (p, Log p q) :=
    fun hp hq => Prod.ext (hsymm_fst hp hq).1 rfl
  have hLog_ball : ∀ {p q : Point (d + 1)}, p ∈ Metric.ball 0 δ₁ → q ∈ Metric.ball 0 δ₁ →
      Log p q ∈ Metric.ball 0 r_v :=
    fun hp hq => (hpq_mem hp hq).2.2.2.2.1
  have hLog_pp : ∀ p ∈ Metric.ball 0 δ₁, Log p p = 0 := by
    intro p hp
    have hp0_src : (p, (0 : Point (d + 1))) ∈ hΨ_homeo.source :=
      (hpq_mem hp (mem_ball_self hδ₁)).1
    have hΨp0 : Ψ (p, 0) = (p, p) := by
      simp [Ψ, hpos0 p (Metric.ball_subset_ball hδ₁_lt_rf.le hp)]
    have hleft := hΨ_homeo.left_inv hp0_src
    have hcoe : hΨ_homeo (p, 0) = (p, p) := by
      simpa [hΨ_homeo, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hΨp0
    rw [hcoe] at hleft
    exact congrArg Prod.snd hleft
  have hLog_eq_zero : ∀ p ∈ Metric.ball 0 δ₁, ∀ q ∈ Metric.ball 0 δ₁, Log p q = 0 → p = q := by
    intro p hp q hq h0
    have h1 := (hsymm_fst hp hq).2
    rw [h0] at h1
    exact (hpos0 p (Metric.ball_subset_ball hδ₁_lt_rf.le hp)).symm.trans h1
  have hLog_cont : ContinuousOn (fun pq : Point (d + 1) × Point (d + 1) => Log pq.1 pq.2)
      (Metric.ball 0 δ₁ ×ˢ Metric.ball 0 δ₁) :=
    continuous_snd.comp_continuousOn
      (hΨ_homeo.continuousOn_symm.mono fun pq ⟨hp, hq⟩ => (hpq_mem hp hq).2.1)
  have hLog_diff : ∀ {p q : Point (d + 1)}, p ∈ Metric.ball 0 δ₁ → q ∈ Metric.ball 0 δ₁ →
      ∃ e_pq : (Point (d + 1) × Point (d + 1)) ≃L[ℝ] (Point (d + 1) × Point (d + 1)),
        e_pq.toContinuousLinearMap = DΨ (p, Log p q) ∧
        HasStrictFDerivAt hΨ_homeo.symm e_pq.symm.toContinuousLinearMap (p, q) := by
    intro p q hp hq
    obtain ⟨_, _, hsrc, hp_rf, hv_rf, hunit⟩ := hpq_mem hp hq
    rw [hsymm_eq hp hq] at hsrc hp_rf hv_rf hunit
    obtain ⟨u_clm, hu_eq⟩ := hunit
    let e_pq := ContinuousLinearEquiv.ofUnit u_clm
    have he_eq : e_pq.toContinuousLinearMap = DΨ (p, Log p q) := hu_eq
    have hstrict_pq : HasStrictFDerivAt Ψ e_pq.toContinuousLinearMap (p, Log p q) := by
      rw [he_eq]; exact hΨ_strict (p, Log p q) hp_rf hv_rf
    have hleft_ev : ∀ᶠ x in 𝓝 (p, Log p q), hΨ_homeo.symm (Ψ x) = x := by
      filter_upwards [hΨ_homeo.open_source.mem_nhds hsrc] with x hx
      simpa [hΨ_homeo, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hΨ_homeo.left_inv hx
    have hinv_strict := hstrict_pq.to_local_left_inverse hleft_ev
    have hΨval : Ψ (p, Log p q) = (p, q) := Prod.ext rfl (hsymm_fst hp hq).2
    rw [hΨval] at hinv_strict
    exact ⟨e_pq, he_eq, hinv_strict⟩
  have hLog_fderiv_diag : ∀ p ∈ Metric.ball 0 δ₁,
      HasFDerivAt (Log p) (ContinuousLinearMap.id ℝ (Point (d + 1))) p := by
    intro p hp
    obtain ⟨e_pp, he_eq, hinv_strict⟩ := hLog_diff hp hp
    have he_shear : e_pp = E_shear := by
      refine ContinuousLinearEquiv.ext (funext fun z => ?_)
      have h1 := ContinuousLinearMap.ext_iff.mp he_eq z
      rw [hLog_pp p hp, hDΨ_p0 p (Metric.ball_subset_ball hδ₁_lt_rf.le hp)] at h1
      exact h1
    have hcomp := hinv_strict.hasFDerivAt.comp p ((hasFDerivAt_const p p).prodMk (hasFDerivAt_id p))
    have h2 := (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.comp p hcomp
    have h2' : HasFDerivAt (Log p)
        ((ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))).comp
          (e_pp.symm.toContinuousLinearMap.comp
            ((0 : Point (d + 1) →L[ℝ] Point (d + 1)).prod (ContinuousLinearMap.id ℝ (Point (d + 1)))))) p := h2
    refine h2'.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    rw [he_shear]
    change u - 0 = u
    simp
  have hgeo_prox : ∀ δ₀ > 0, ∃ δ₂ > 0, δ₂ ≤ δ₁ ∧ ∀ p ∈ Metric.ball 0 δ₂, ∀ q ∈ Metric.ball 0 δ₂,
      ∀ t ∈ Icc (0 : ℝ) 1, geoPos p (Log p q) t ∈ Metric.ball 0 δ₀ := by
    intro δ₀ hδ₀
    let η₀ : ℝ := δ₀ / (2 * (C_pos + 1))
    have hη₀ : 0 < η₀ := div_pos hδ₀ (by positivity)
    have hLog_cont0 : ContinuousAt (fun pq : Point (d + 1) × Point (d + 1) => Log pq.1 pq.2) (0, 0) :=
      hLog_cont.continuousAt (by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Metric.ball_mem_nhds (0 : Point (d + 1)) hδ₁)
          (Metric.ball_mem_nhds (0 : Point (d + 1)) hδ₁))
    have hLog00 : Log 0 0 = 0 := hLog_pp 0 (mem_ball_self hδ₁)
    obtain ⟨δ₂₀, hδ₂₀, hδ₂₀sub⟩ := Metric.mem_nhds_iff.mp
      (hLog_cont0.preimage_mem_nhds (by rw [hLog00]; exact Metric.ball_mem_nhds 0 hη₀))
    let δ₂ : ℝ := min (min δ₂₀ δ₁) η₀
    have hδ₂ : 0 < δ₂ := lt_min (lt_min hδ₂₀ hδ₁) hη₀
    refine ⟨δ₂, hδ₂, (min_le_left _ _).trans (min_le_right _ _), fun p hp q hq t ht => ?_⟩
    have hp1 : p ∈ Metric.ball 0 δ₁ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp
    have hq1 : q ∈ Metric.ball 0 δ₁ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq
    have hpq_ball : (p, q) ∈ Metric.ball (0 : Point (d + 1) × Point (d + 1)) δ₂₀ := by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hp) ((min_le_left _ _).trans (min_le_left _ _)))
        (lt_of_lt_of_le (mem_ball_zero_iff.mp hq) ((min_le_left _ _).trans (min_le_left _ _)))
    have hLog_lt : ‖Log p q‖ < η₀ := mem_ball_zero_iff.mp (hδ₂₀sub hpq_ball)
    have hp_lt : ‖p‖ < η₀ := lt_of_lt_of_le (mem_ball_zero_iff.mp hp) (min_le_right _ _)
    have hbd := (hflow p (Metric.ball_subset_ball hδ₁_lt_rf.le hp1) (Log p q) (hLog_ball hp1 hq1)).2.2.2.2.2.2.2.1 t ht
    rw [mem_ball_zero_iff]
    calc ‖geoPos p (Log p q) t‖ ≤ C_pos * max ‖p‖ ‖Log p q‖ := hbd
      _ ≤ (C_pos + 1) * η₀ := mul_le_mul (by linarith) (max_le hp_lt.le hLog_lt.le) (by positivity) (by positivity)
      _ = δ₀ / 2 := by simp only [η₀]; field_simp
      _ < δ₀ := half_lt_self hδ₀
  have hsynge_fderiv : ∀ p ∈ Metric.ball 0 δ₁, ∀ q ∈ Metric.ball 0 δ₁,
      HasFDerivAt (fun q' => pairing (g p) (Log p q') (Log p q'))
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun u => 2 * pairing (g q) (geoVel p (Log p q) 1) u
             map_add' := fun u₁ u₂ => by rw [pairing_add_right]; ring
             map_smul' := fun a u => by rw [pairing_smul_right]; simp only [RingHom.id_apply, smul_eq_mul]; ring }
            : Point (d + 1) →ₗ[ℝ] ℝ)) q := by
    intro p hp q hq
    obtain ⟨e_pq, he_eq, hinv_strict⟩ := hLog_diff hp hq
    let LLog : Point (d + 1) →L[ℝ] Point (d + 1) :=
      (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))).comp
        (e_pq.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Point (d + 1)) (Point (d + 1))))
    have hLog_fd : HasFDerivAt (Log p) LLog q := by
      have h1 := (ContinuousLinearMap.snd ℝ (Point (d + 1)) (Point (d + 1))).hasFDerivAt.comp q
        (hinv_strict.hasFDerivAt.comp q ((hasFDerivAt_const p q).prodMk (hasFDerivAt_id q)))
      exact h1.congr_fderiv (by apply ContinuousLinearMap.ext; intro u; simp [LLog])
    have hquad_fd : HasFDerivAt (fun q' => pairing (g p) (Log p q') (Log p q'))
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun w => 2 * pairing (g p) (Log p q) (LLog w)
             map_add' := fun w₁ w₂ => by rw [map_add, pairing_add_right]; ring
             map_smul' := fun a w => by rw [map_smul, pairing_smul_right]; simp only [RingHom.id_apply, smul_eq_mul]; ring }
            : Point (d + 1) →ₗ[ℝ] ℝ)) q := by
      have hp_rg : p ∈ Metric.ball 0 r_g := Metric.ball_subset_ball hδ₁_lt_rg.le hp
      have hsymm_p := entry_symm_of_indexOne (hind p hp_rg)
      unfold pairing
      have hterm : ∀ i j : Fin (d + 1),
          HasFDerivAt (fun q' => g p i j * Log p q' i * Log p q' j)
            (g p i j • (Log p q j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).comp LLog) +
              Log p q i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).comp LLog))) q := by
        intro i j
        have hi : HasFDerivAt (fun q' => Log p q' i)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).comp LLog) q :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).hasFDerivAt.comp q hLog_fd
        have hj : HasFDerivAt (fun q' => Log p q' j)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).comp LLog) q :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).hasFDerivAt.comp q hLog_fd
        have hmul := (hi.fun_mul hj).const_mul (g p i j)
        have hfun : (fun q' => g p i j * (Log p q' i * Log p q' j)) =
            fun q' => g p i j * Log p q' i * Log p q' j := by ext q'; ring
        rw [hfun] at hmul
        exact hmul.congr_fderiv (by ext w; simp; ring)
      have hsum : HasFDerivAt
          (fun q' => ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), g p i j * Log p q' i * Log p q' j)
          (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            g p i j • (Log p q j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).comp LLog) +
              Log p q i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) j).comp LLog))) q :=
        HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hterm i j
      refine hsum.congr_fderiv ?_
      ext w
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      have hswap : ∑ i, ∑ j, g p i j * (Log p q j * LLog w i) =
          ∑ i, ∑ j, g p i j * (Log p q i * LLog w j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsymm_p j i]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hswap, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine hquad_fd.congr_fderiv ?_
    ext w
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    have hDΨ_apply : DΨ (p, Log p q) (e_pq.symm (0, w)) = (0, w) := by
      rw [← he_eq]
      exact e_pq.apply_symm_apply (0, w)
    have hfst0 : (e_pq.symm (0, w)).1 = 0 := congrArg Prod.fst hDΨ_apply
    have hsndw : DExp (p, Log p q) (0, LLog w) = w := by
      have h2 := congrArg Prod.snd hDΨ_apply
      have heq_pair : e_pq.symm (0, w) = (0, LLog w) := Prod.ext hfst0 rfl
      rw [heq_pair] at h2
      simpa [DΨ] using h2
    have hG := (hflow p (Metric.ball_subset_ball hδ₁_lt_rf.le hp) (Log p q) (hLog_ball hp hq)).2.2.2.2.2.2.2.2.2 (LLog w)
    rw [(hsymm_fst hp hq).2, hsndw] at hG
    exact hG.symm
  refine ⟨δ₁, hδ₁, hδ₁_lt_rg, geoPos, geoVel, Log, ?_, hLog_pp, hLog_eq_zero, hLog_cont,
    hLog_fderiv_diag, hgeo_prox, hsynge_fderiv⟩
  intro p hp q hq
  have hf := hflow p (Metric.ball_subset_ball hδ₁_lt_rf.le hp) (Log p q) (hLog_ball hp hq)
  exact ⟨hf.1, (hsymm_fst hp hq).2, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
    hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩

end Geodesic

section DiamondGlobalHyperbolicity

lemma spatialNorm_triangle {d : ℕ} (x y : Point (d + 1)) :
    Real.sqrt (spatialNormSq (x + y)) ≤ Real.sqrt (spatialNormSq x) + Real.sqrt (spatialNormSq y) := by
  have hx := spatialNormSq_nonneg x
  have hy := spatialNormSq_nonneg y
  have hxy := spatialNormSq_nonneg (x + y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d => x i.succ) (fun i : Fin d => y i.succ)
  have hdot : ∑ i : Fin d, x i.succ * y i.succ ≤
      Real.sqrt (spatialNormSq x) * Real.sqrt (spatialNormSq y) := by
    have hsq : (∑ i : Fin d, x i.succ * y i.succ) ^ 2 ≤
        (Real.sqrt (spatialNormSq x) * Real.sqrt (spatialNormSq y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
      exact hcs
    have h1 := sq_le_sq.mp hsq
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
    exact (le_abs_self _).trans h1
  have hexp : spatialNormSq (x + y) ≤ (Real.sqrt (spatialNormSq x) + Real.sqrt (spatialNormSq y)) ^ 2 := by
    have h1 : spatialNormSq (x + y) =
        spatialNormSq x + spatialNormSq y + 2 * ∑ i : Fin d, x i.succ * y i.succ := by
      unfold spatialNormSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [h1, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hexp⟩

lemma spatialNorm_smul {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : Point (d + 1)) :
    Real.sqrt (spatialNormSq (a • x)) = a * Real.sqrt (spatialNormSq x) := by
  have h1 : spatialNormSq (a • x) = a ^ 2 * spatialNormSq x := by
    unfold spatialNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, mul_pow]
  rw [h1, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

lemma spatialNorm_neg {d : ℕ} (x : Point (d + 1)) :
    Real.sqrt (spatialNormSq (-x)) = Real.sqrt (spatialNormSq x) := by
  congr 1; unfold spatialNormSq; refine Finset.sum_congr rfl fun i _ => by simp

lemma coneNorm_nonneg {d : ℕ} (x : Point (d + 1)) : 0 ≤ coneNorm x :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _))

lemma coneNorm_zero {d : ℕ} : coneNorm (0 : Point (d + 1)) = 0 := by
  simp [coneNorm, spatialNormSq]

lemma coneNorm_continuous {d : ℕ} : Continuous (coneNorm (d := d)) := by
  unfold coneNorm spatialNormSq
  refine Continuous.add (Real.continuous_sqrt.comp ?_) (continuous_const.mul ((continuous_apply 0).abs))
  exact continuous_finset_sum _ fun i _ => (continuous_apply i.succ).pow 2

lemma norm_le_coneNorm {d : ℕ} (x : Point (d + 1)) : ‖x‖ ≤ coneNorm x := by
  rw [pi_norm_le_iff_of_nonneg (coneNorm_nonneg x)]
  intro k
  rw [Real.norm_eq_abs]
  by_cases hk : k = 0
  · subst hk
    unfold coneNorm
    linarith [Real.sqrt_nonneg (spatialNormSq x), abs_nonneg (x 0)]
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk
    have hle : (x i.succ) ^ 2 ≤ spatialNormSq x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j.succ)) (Finset.mem_univ i)
    have hsq : |x i.succ| ≤ Real.sqrt (spatialNormSq x) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hle
    unfold coneNorm
    linarith [abs_nonneg (x 0)]

lemma convex_coneDiamond {d : ℕ} (R : ℝ) : Convex ℝ {x : Point (d + 1) | coneNorm x < R} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  have h1 : Real.sqrt (spatialNormSq (a • x + b • y)) ≤
      a * Real.sqrt (spatialNormSq x) + b * Real.sqrt (spatialNormSq y) := by
    calc Real.sqrt (spatialNormSq (a • x + b • y))
        ≤ Real.sqrt (spatialNormSq (a • x)) + Real.sqrt (spatialNormSq (b • y)) :=
          spatialNorm_triangle _ _
      _ = a * Real.sqrt (spatialNormSq x) + b * Real.sqrt (spatialNormSq y) := by
          rw [spatialNorm_smul ha, spatialNorm_smul hb]
  have h2 : |(a • x + b • y) 0| ≤ a * |x 0| + b * |y 0| := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h3 : coneNorm (a • x + b • y) ≤ a * coneNorm x + b * coneNorm y := by
    unfold coneNorm; linarith
  have h4 : a * coneNorm x + b * coneNorm y < a * R + b * R := by
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0; subst hb1; simpa using hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hax : a * coneNorm x < a * R := mul_lt_mul_of_pos_left hx ha_pos
      have hby : b * coneNorm y ≤ b * R := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have h5 : a * R + b * R = R := by rw [← add_mul, hab, one_mul]
  linarith

lemma coneNorm_le_max_of_cone {d : ℕ} {p z q : Point (d + 1)}
    (hpz : Real.sqrt (spatialNormSq (z - p)) ≤ 2 * (z 0 - p 0))
    (hzq : Real.sqrt (spatialNormSq (q - z)) ≤ 2 * (q 0 - z 0)) :
    coneNorm z ≤ max (coneNorm p) (coneNorm q) := by
  have hup : Real.sqrt (spatialNormSq z) + 2 * z 0 ≤ coneNorm q := by
    have htri : Real.sqrt (spatialNormSq z) ≤
        Real.sqrt (spatialNormSq q) + Real.sqrt (spatialNormSq (q - z)) := by
      have heq : z = q + -(q - z) := by abel
      calc Real.sqrt (spatialNormSq z)
          = Real.sqrt (spatialNormSq (q + -(q - z))) := by rw [← heq]
        _ ≤ Real.sqrt (spatialNormSq q) + Real.sqrt (spatialNormSq (-(q - z))) :=
            spatialNorm_triangle _ _
        _ = Real.sqrt (spatialNormSq q) + Real.sqrt (spatialNormSq (q - z)) := by
            rw [spatialNorm_neg]
    unfold coneNorm
    linarith [le_abs_self (q 0)]
  have hlo : Real.sqrt (spatialNormSq z) - 2 * z 0 ≤ coneNorm p := by
    have htri : Real.sqrt (spatialNormSq z) ≤
        Real.sqrt (spatialNormSq p) + Real.sqrt (spatialNormSq (z - p)) := by
      have heq : z = p + (z - p) := by abel
      calc Real.sqrt (spatialNormSq z)
          = Real.sqrt (spatialNormSq (p + (z - p))) := by rw [← heq]
        _ ≤ Real.sqrt (spatialNormSq p) + Real.sqrt (spatialNormSq (z - p)) :=
            spatialNorm_triangle _ _
    unfold coneNorm
    linarith [neg_le_abs (p 0)]
  rcases le_total 0 (z 0) with hpos | hneg
  · change Real.sqrt (spatialNormSq z) + 2 * |z 0| ≤ max (coneNorm p) (coneNorm q)
    rw [abs_of_nonneg hpos]; exact hup.trans (le_max_right _ _)
  · change Real.sqrt (spatialNormSq z) + 2 * |z 0| ≤ max (coneNorm p) (coneNorm q)
    rw [abs_of_nonpos hneg]; linarith [hlo, le_max_left (coneNorm p) (coneNorm q)]

lemma cone_bound_of_deriv {d : ℕ} {c c' : ℝ → Point (d + 1)} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, HasDerivAt c (c' t) t)
    (hcone : ∀ t ∈ Icc a b, 0 ≤ c' t 0 ∧ Real.sqrt (spatialNormSq (c' t)) ≤ 2 * c' t 0) :
    c a 0 ≤ c b 0 ∧ Real.sqrt (spatialNormSq (c b - c a)) ≤ 2 * (c b 0 - c a 0) := by
  have hc0 : ∀ t ∈ Icc a b, HasDerivAt (fun s => c s 0) (c' t 0) t := fun t ht =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hc t ht)
  have hmono0 : MonotoneOn (fun s => c s 0) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht => (hc0 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hc0 t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hc0 t (interior_subset ht)).deriv]
      exact (hcone t (interior_subset ht)).1
  have hle0 : c a 0 ≤ c b 0 := hmono0 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  refine ⟨hle0, ?_⟩
  let Δ := c b - c a
  by_cases hS0 : spatialNormSq Δ = 0
  · rw [hS0, Real.sqrt_zero]; linarith
  · have hSpos : 0 < spatialNormSq Δ := lt_of_le_of_ne (spatialNormSq_nonneg Δ) (Ne.symm hS0)
    let S := Real.sqrt (spatialNormSq Δ)
    have hS : 0 < S := Real.sqrt_pos.mpr hSpos
    let u : Fin d → ℝ := fun i => Δ i.succ / S
    have hu_norm : ∑ i : Fin d, (u i) ^ 2 = 1 := by
      have : ∑ i : Fin d, (Δ i.succ / S) ^ 2 = (∑ i : Fin d, (Δ i.succ) ^ 2) / S ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => div_pow _ _ 2
      rw [this, Real.sq_sqrt hSpos.le]
      exact div_self hSpos.ne'
    let h : ℝ → ℝ := fun s => 2 * c s 0 - ∑ i : Fin d, u i * c s i.succ
    have hh_der : ∀ t ∈ Icc a b, HasDerivAt h (2 * c' t 0 - ∑ i : Fin d, u i * c' t i.succ) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => 2 * c s 0) (2 * c' t 0) t := (hc0 t ht).const_mul 2
      have h2 : HasDerivAt (fun s => ∑ i : Fin d, u i * c s i.succ)
          (∑ i : Fin d, u i * c' t i.succ) t :=
        HasDerivAt.fun_sum fun i _ =>
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i.succ).hasFDerivAt.comp_hasDerivAt
            t (hc t ht)).const_mul (u i)
      exact h1.sub h2
    have hh_mono : MonotoneOn h (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun t ht => (hh_der t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hh_der t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hh_der t (interior_subset ht)).deriv]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun i : Fin d => c' t i.succ)
        rw [hu_norm, one_mul] at hcs
        have hdot : ∑ i : Fin d, u i * c' t i.succ ≤ Real.sqrt (spatialNormSq (c' t)) := by
          have hsq : (∑ i : Fin d, u i * c' t i.succ) ^ 2 ≤ (Real.sqrt (spatialNormSq (c' t))) ^ 2 := by
            rw [Real.sq_sqrt (spatialNormSq_nonneg _)]; exact hcs
          have h1 := sq_le_sq.mp hsq
          rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h1
          exact (le_abs_self _).trans h1
        linarith [(hcone t (interior_subset ht)).2]
    have hha_hb : h a ≤ h b := hh_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have hsum_eq : ∑ i : Fin d, u i * Δ i.succ = S := by
      have : ∑ i : Fin d, (Δ i.succ / S) * Δ i.succ = (∑ i : Fin d, (Δ i.succ) ^ 2) / S := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      change spatialNormSq Δ / S = S
      rw [div_eq_iff hS.ne']
      exact (Real.mul_self_sqrt hSpos.le).symm
    have hdiff : h b - h a = 2 * (c b 0 - c a 0) - ∑ i : Fin d, u i * Δ i.succ := by
      have hsum_sub : (∑ i : Fin d, u i * c b i.succ) - (∑ i : Fin d, u i * c a i.succ) =
          ∑ i : Fin d, u i * (c b i.succ - c a i.succ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp only [h, Δ, Pi.sub_apply]
      linarith
    linarith

lemma strict_time_of_deriv_pos {d : ℕ} {c c' : ℝ → Point (d + 1)}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (c' t) t)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c' t 0) :
    c 0 0 < c 1 0 := by
  have hc0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => c s 0) (c' t 0) t := fun t ht =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasFDerivAt.comp_hasDerivAt t (hc t ht)
  have hstrict : StrictMonoOn (fun s => c s 0) (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    · exact fun t ht => (hc0 t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hc0 t (interior_subset ht)).deriv]
      exact hpos t (interior_subset ht)
  exact hstrict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

lemma exists_metric_near_eta {d : ℕ} {r : ℝ} (hr : 0 < r)
    {g : Coefficients (d + 1)} (hg0 : g 0 = eta d)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < r ∧
      ∀ x ∈ Metric.ball 0 δ₀,
        pairing (g x) (e0 d) (e0 d) ≤ -3 / 4 ∧
        (∀ v : Point (d + 1), pairing (g x) v v ≤ 0 → pairing (g x) v (e0 d) ≤ 0 →
          0 ≤ v 0 ∧ Real.sqrt (spatialNormSq v) ≤ 2 * v 0) ∧
        (∀ v : Point (d + 1), pairing (g x) v v ≤ 0 → pairing (g x) v (e0 d) < 0 →
          0 < v 0 ∧ Real.sqrt (spatialNormSq v) ≤ 2 * v 0) := by
  let ε_g : ℝ := 1 / (8 * (d + 1 : ℝ))
  have hε_g : 0 < ε_g := by positivity
  have hcont_ij : ∀ i j : Fin (d + 1), ContinuousAt (fun x => g x i j) 0 := fun i j =>
    (hsmooth i j).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)
  have hnhds_all : {x : Point (d + 1) | ∀ i j : Fin (d + 1), |g x i j - eta d i j| < ε_g} ∈ 𝓝 (0 : Point (d + 1)) := by
    have h1 : ∀ p : Fin (d + 1) × Fin (d + 1),
        {x : Point (d + 1) | |g x p.1 p.2 - eta d p.1 p.2| < ε_g} ∈ 𝓝 (0 : Point (d + 1)) := by
      intro ⟨i, j⟩
      have hc : ContinuousAt (fun x => |g x i j - eta d i j|) 0 :=
        ((hcont_ij i j).sub continuousAt_const).abs
      have h0 : |g 0 i j - eta d i j| < ε_g := by rw [hg0, sub_self, abs_zero]; exact hε_g
      exact hc.preimage_mem_nhds (Iio_mem_nhds h0)
    have hfin := Filter.biInter_finset_mem (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))) |>.mpr
      fun p _ => h1 p
    exact Filter.mem_of_superset hfin fun x hx i j =>
      Set.mem_iInter₂.mp hx (i, j) (Finset.mem_univ _)
  obtain ⟨δ₀', hδ₀', hδ₀'sub⟩ := Metric.mem_nhds_iff.mp hnhds_all
  let δ₀ : ℝ := min δ₀' (r / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ₀' (half_pos hr)
  have hδ₀_lt : δ₀ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
  refine ⟨δ₀, hδ₀, hδ₀_lt, fun x hx => ?_⟩
  have hdiff : ∀ i j : Fin (d + 1), |g x i j - eta d i j| ≤ ε_g := fun i j =>
    (hδ₀'sub (Metric.ball_subset_ball (min_le_left _ _) hx) i j).le
  have hsum_abs_sq : ∀ v : Point (d + 1),
      (∑ i : Fin (d + 1), |v i|) ^ 2 ≤ (d + 1 : ℝ) * ((v 0) ^ 2 + spatialNormSq v) := by
    intro v
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (d + 1) => (1 : ℝ))
      (fun i : Fin (d + 1) => |v i|)
    have hsum_sq : ∑ i : Fin (d + 1), |v i| ^ 2 = (v 0) ^ 2 + spatialNormSq v := by
      rw [Fin.sum_univ_succ]
      simp [spatialNormSq]
    have hsum_one : ∑ _i : Fin (d + 1), (1 : ℝ) ^ 2 = (d + 1 : ℝ) := by
      simp
    rw [hsum_one, hsum_sq] at hcs
    simpa using hcs
  have hpair_diff : ∀ v w : Point (d + 1),
      |pairing (g x) v w - pairing (eta d) v w| ≤
        ε_g * (∑ i : Fin (d + 1), |v i|) * (∑ j : Fin (d + 1), |w j|) := by
    intro v w
    have hsub : pairing (g x) v w - pairing (eta d) v w =
        ∑ i, ∑ j, (g x i j - eta d i j) * v i * w j := by
      unfold pairing
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub]
    calc |∑ i, ∑ j, (g x i j - eta d i j) * v i * w j|
        ≤ ∑ i, |∑ j, (g x i j - eta d i j) * v i * w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |(g x i j - eta d i j) * v i * w j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, ε_g * |v i| * |w j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hdiff i j) (abs_nonneg _)) (abs_nonneg _)
      _ = ε_g * (∑ i, |v i|) * (∑ j, |w j|) := by
          conv_rhs => arg 1; rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [Finset.mul_sum]
  have hpair_vv : ∀ v : Point (d + 1),
      |pairing (g x) v v - pairing (eta d) v v| ≤ (1 / 8) * ((v 0) ^ 2 + spatialNormSq v) := by
    intro v
    calc |pairing (g x) v v - pairing (eta d) v v|
        ≤ ε_g * (∑ i, |v i|) * (∑ j, |v j|) := hpair_diff v v
      _ = ε_g * (∑ i, |v i|) ^ 2 := by ring
      _ ≤ ε_g * ((d + 1 : ℝ) * ((v 0) ^ 2 + spatialNormSq v)) :=
          mul_le_mul_of_nonneg_left (hsum_abs_sq v) hε_g.le
      _ = (1 / 8) * ((v 0) ^ 2 + spatialNormSq v) := by simp only [ε_g]; field_simp
  have he0_sum : ∑ j : Fin (d + 1), |e0 d j| = 1 := by
    rw [Fin.sum_univ_succ]
    simp [e0, Pi.single_apply, Fin.succ_ne_zero]
  have he0_eta : pairing (eta d) (e0 d) (e0 d) = -1 := by
    rw [pairing_eta]; simp [e0, Pi.single_apply, Fin.succ_ne_zero]
  have hpair_e0 : pairing (g x) (e0 d) (e0 d) ≤ -3 / 4 := by
    have h1 := hpair_vv (e0 d)
    have hsp0 : spatialNormSq (e0 d) = 0 := by
      unfold spatialNormSq; simp [e0, Pi.single_apply, Fin.succ_ne_zero]
    have hv0 : e0 d 0 = 1 := by simp [e0]
    rw [he0_eta, hsp0, hv0] at h1
    linarith [(abs_le.mp h1).2]
  have hcone_le : ∀ v : Point (d + 1), pairing (g x) v v ≤ 0 → pairing (g x) v (e0 d) ≤ 0 →
      0 ≤ v 0 ∧ Real.sqrt (spatialNormSq v) ≤ 2 * v 0 := by
    intro v hvv hve0
    have h1 := (abs_le.mp (hpair_vv v)).1
    have heta_v : pairing (eta d) v v = -(v 0) ^ 2 + spatialNormSq v := by
      rw [pairing_eta]; unfold spatialNormSq; simp [sq]
    rw [heta_v] at h1
    have hsp_le : spatialNormSq v ≤ 2 * (v 0) ^ 2 := by
      linarith [sq_nonneg (v 0), spatialNormSq_nonneg v]
    have hsum_le : ∑ i : Fin (d + 1), |v i| ≤ 2 * (d + 1 : ℝ) * |v 0| := by
      have hsq : (∑ i : Fin (d + 1), |v i|) ^ 2 ≤ (2 * (d + 1 : ℝ) * |v 0|) ^ 2 := by
        calc (∑ i : Fin (d + 1), |v i|) ^ 2
            ≤ (d + 1 : ℝ) * ((v 0) ^ 2 + spatialNormSq v) := hsum_abs_sq v
          _ ≤ (d + 1 : ℝ) * ((v 0) ^ 2 + 2 * (v 0) ^ 2) := by gcongr
          _ = 3 * (d + 1 : ℝ) * (v 0) ^ 2 := by ring
          _ ≤ 4 * (d + 1 : ℝ) ^ 2 * (v 0) ^ 2 := by
              have hd1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
              have hd_sq : (d + 1 : ℝ) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith
              nlinarith [sq_nonneg (v 0)]
          _ = (2 * (d + 1 : ℝ) * |v 0|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
      have h2 := sq_le_sq.mp hsq
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
        abs_of_nonneg (by positivity)] at h2
      exact h2
    have hve0_eta : pairing (eta d) v (e0 d) = -v 0 := by
      rw [pairing_eta]; simp [e0, Pi.single_apply, Fin.succ_ne_zero]
    have hve0_diff : |pairing (g x) v (e0 d) - (-v 0)| ≤ (1 / 4) * |v 0| := by
      calc |pairing (g x) v (e0 d) - (-v 0)|
          = |pairing (g x) v (e0 d) - pairing (eta d) v (e0 d)| := by rw [hve0_eta]
        _ ≤ ε_g * (∑ i, |v i|) * (∑ j, |e0 d j|) := hpair_diff v (e0 d)
        _ = ε_g * (∑ i, |v i|) := by rw [he0_sum, mul_one]
        _ ≤ ε_g * (2 * (d + 1 : ℝ) * |v 0|) := mul_le_mul_of_nonneg_left hsum_le hε_g.le
        _ = (1 / 4) * |v 0| := by simp only [ε_g]; field_simp; ring
    have hv0_nn : 0 ≤ v 0 := by
      by_contra hneg
      push Not at hneg
      have habs : |v 0| = -v 0 := abs_of_neg hneg
      have hlo := (abs_le.mp hve0_diff).1
      rw [habs] at hlo
      linarith
    have hsqrt : Real.sqrt (spatialNormSq v) ≤ 2 * v 0 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [spatialNormSq_nonneg v]
    exact ⟨hv0_nn, hsqrt⟩
  refine ⟨hpair_e0, hcone_le, fun v hvv hve0 => ?_⟩
  obtain ⟨hv0_nn, hsqrt⟩ := hcone_le v hvv hve0.le
  refine ⟨?_, hsqrt⟩
  rcases hv0_nn.lt_or_eq with hpos | heq
  · exact hpos
  · exfalso
    have hsp0 : spatialNormSq v = 0 := by
      have : Real.sqrt (spatialNormSq v) ≤ 0 := by linarith
      have : Real.sqrt (spatialNormSq v) = 0 := le_antisymm this (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (spatialNormSq_nonneg v)).mp this
    have hv0 : v = 0 := by
      ext k
      by_cases hk : k = 0
      · subst hk; exact heq.symm
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg (v j.succ))).mp hsp0 i (Finset.mem_univ i))
    rw [hv0, pairing_zero_left] at hve0
    exact lt_irrefl 0 hve0

lemma exists_timelike_perturbation {d : ℕ} {r δ₀ : ℝ} {g : Coefficients (d + 1)}
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r))
    (hind : ∀ x ∈ Metric.ball 0 r, IndexOne d (g x))
    (hδ₀_lt : δ₀ < r)
    (he0_neg : ∀ x ∈ Metric.ball 0 δ₀, pairing (g x) (e0 d) (e0 d) ≤ -3 / 4)
    {D : Set (Point (d + 1))} (hD_open : IsOpen D) (hD_sub : D ⊆ Metric.ball 0 δ₀)
    {c : ℝ → Point (d + 1)}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ D ∧ ContDiffAt ℝ ∞ c t ∧
      pairing (g (c t)) (deriv c t) (deriv c t) ≤ 0 ∧
      pairing (g (c t)) (deriv c t) (e0 d) < 0) :
    ∃ (M δ_max : ℝ), 0 < M ∧ 0 < δ_max ∧
      ∀ δ ∈ Ioo (0 : ℝ) δ_max, ∀ s ∈ Icc (0 : ℝ) 1,
        let cδ : ℝ → Point (d + 1) := fun t => c t + (δ * Real.exp (M * t)) • e0 d
        let cδ' : ℝ → Point (d + 1) := fun t => deriv c t + (δ * M * Real.exp (M * t)) • e0 d
        cδ s ∈ D ∧
        HasDerivAt cδ (cδ' s) s ∧
        pairing (g (cδ s)) (cδ' s) (cδ' s) < 0 ∧
        pairing (g (cδ s)) (cδ' s) (e0 d) < 0 := by
  have hc_cont : ContinuousOn c (Icc (0 : ℝ) 1) := fun t ht =>
    (hc t ht).2.1.continuousAt.continuousWithinAt
  have hc_deriv_contAt : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt (deriv c) t := by
    intro t ht
    obtain ⟨U, hU_nhds, hU_sm⟩ := (hc t ht).2.1.contDiffOn (m := (1 : WithTop ℕ∞)) (by simp) (by simp)
    obtain ⟨V, hVU, hV_open, htV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact ((hU_sm.mono hVU).continuousOn_deriv_of_isOpen hV_open le_rfl).continuousAt (hV_open.mem_nhds htV)
  have hcd_cont : ContinuousOn (deriv c) (Icc (0 : ℝ) 1) := fun t ht =>
    (hc_deriv_contAt t ht).continuousWithinAt
  -- Step 1: Compactness of [0, 1] gives uniform ε_D > 0 so c s + t • e0 d ∈ D and pairing ≤ -c₀
  have hf_cont : ContinuousOn (fun s => pairing (g (c s)) (deriv c s) (e0 d)) (Icc (0 : ℝ) 1) := by
    unfold pairing
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
    have hg_c : ContinuousOn (fun s => g (c s) i j) (Icc 0 1) :=
      (hsmooth i j).continuousOn.comp hc_cont (fun s hs => Metric.ball_subset_ball hδ₀_lt.le (hD_sub (hc s hs).1))
    have hci : ContinuousOn (fun s => deriv c s i) (Icc 0 1) :=
      (continuous_apply i).comp_continuousOn hcd_cont
    exact (hg_c.mul hci).mul continuousOn_const
  obtain ⟨s_max, hs_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hf_cont
  let c₀ : ℝ := -(pairing (g (c s_max)) (deriv c s_max) (e0 d)) / 2
  have hc₀_pos : 0 < c₀ := by
    have := (hc s_max hs_max).2.2.2
    simp only [c₀]; linarith
  -- Open neighborhood of (s, 0) in Icc 0 1 × ℝ where c s + t • e0 ∈ D and pairing < -c₀
  have htube : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ε_s > 0, ∃ U_s ∈ 𝓝 s,
      ∀ s' ∈ U_s ∩ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) ε_s,
        c s' + t • e0 d ∈ D ∧ pairing (g (c s' + t • e0 d)) (deriv c s') (e0 d) ≤ -c₀ := by
    intro s hs
    have hadd_cont : ContinuousAt (fun st : ℝ × ℝ => c st.1 + st.2 • e0 d) (s, 0) :=
      ((hc s hs).2.1.continuousAt.comp continuous_fst.continuousAt).add
        (continuous_snd.continuousAt.smul continuousAt_const)
    have hmemD : (fun st : ℝ × ℝ => c st.1 + st.2 • e0 d) ⁻¹' D ∈ 𝓝 (s, (0 : ℝ)) :=
      hadd_cont.preimage_mem_nhds (by simpa using hD_open.mem_nhds (hc s hs).1)
    have hpair_cont : ContinuousAt
        (fun st : ℝ × ℝ => pairing (g (c st.1 + st.2 • e0 d)) (deriv c st.1) (e0 d)) (s, 0) := by
      unfold pairing
      have hterm : ∀ i j : Fin (d + 1),
          ContinuousAt (fun st : ℝ × ℝ => g (c st.1 + st.2 • e0 d) i j * deriv c st.1 i * e0 d j) (s, 0) := by
        intro i j
        have hg1 : ContinuousAt (fun st : ℝ × ℝ => g (c st.1 + st.2 • e0 d) i j) (s, 0) :=
          ((hsmooth i j).continuousOn.continuousAt (isOpen_ball.mem_nhds
            (by simpa using Metric.ball_subset_ball hδ₀_lt.le (hD_sub (hc s hs).1)))).comp hadd_cont
        have hcd1 : ContinuousAt (fun st : ℝ × ℝ => deriv c st.1 i) (s, 0) := by
          have hfst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) (s, (0 : ℝ)) := continuous_fst.continuousAt
          have hc' : ContinuousAt (fun st : ℝ × ℝ => deriv c st.1) (s, (0 : ℝ)) :=
            (hc_deriv_contAt s hs).comp_of_eq hfst rfl
          exact (continuous_apply i).continuousAt.comp_of_eq hc' rfl
        exact (hg1.mul hcd1).mul continuousAt_const
      have hsum_at : ∀ (t : Finset (Fin (d + 1))) (F : Fin (d + 1) → ℝ × ℝ → ℝ),
          (∀ a ∈ t, ContinuousAt (F a) (s, 0)) → ContinuousAt (fun st => ∑ a ∈ t, F a st) (s, 0) := by
        intro t F hF
        induction t using Finset.cons_induction with
        | empty => simpa using continuousAt_const
        | cons a t ha ih =>
          simp_rw [Finset.sum_cons]
          exact (hF a (Finset.mem_cons_self a t)).add (ih fun b hb => hF b (Finset.mem_cons_of_mem hb))
      exact hsum_at Finset.univ
        (fun i st => ∑ j : Fin (d + 1), g (c st.1 + st.2 • e0 d) i j * deriv c st.1 i * e0 d j)
        fun i _ => hsum_at Finset.univ
          (fun j st => g (c st.1 + st.2 • e0 d) i j * deriv c st.1 i * e0 d j)
          fun j _ => hterm i j
    have hlt0 : pairing (g (c s + (0 : ℝ) • e0 d)) (deriv c s) (e0 d) < -c₀ := by
      simp only [zero_smul, add_zero]
      have hle : pairing (g (c s)) (deriv c s) (e0 d) ≤ pairing (g (c s_max)) (deriv c s_max) (e0 d) :=
        hmax hs
      simp only [c₀] at *; linarith
    have hmemP : {st : ℝ × ℝ | pairing (g (c st.1 + st.2 • e0 d)) (deriv c st.1) (e0 d) < -c₀} ∈ 𝓝 (s, (0 : ℝ)) :=
      hpair_cont.preimage_mem_nhds (Iio_mem_nhds hlt0)
    obtain ⟨U_s, hU_s, V_s, hV_s, hUV⟩ := mem_nhds_prod_iff.mp (Filter.inter_mem hmemD hmemP)
    obtain ⟨ε_s, hε_s, hε_sub⟩ := Metric.mem_nhds_iff.mp hV_s
    refine ⟨ε_s / 2, half_pos hε_s, U_s, hU_s, fun s' ⟨hs'U, _⟩ t ⟨ht0, ht1⟩ => ?_⟩
    have htV : t ∈ V_s := hε_sub (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact lt_of_le_of_lt ht1 (half_lt_self hε_s))
    have hboth := hUV (Set.mk_mem_prod hs'U htV)
    exact ⟨hboth.1, hboth.2.le⟩
  -- Finite subcover of compact Icc 0 1 to get uniform ε_D > 0
  choose ε_s hε_s U_s hU_s hU_prop using htube
  let V_open : ℝ → Set ℝ := fun s => if hs : s ∈ Icc (0 : ℝ) 1 then interior (U_s s hs) else ∅
  have hV_isOpen : ∀ s ∈ Icc (0 : ℝ) 1, IsOpen (V_open s) := fun s hs => by
    simp only [V_open, dif_pos hs]; exact isOpen_interior
  have hopen_cov : Icc (0 : ℝ) 1 ⊆ ⋃ s ∈ Icc (0 : ℝ) 1, V_open s := by
    intro s hs
    refine mem_biUnion hs ?_
    simp only [V_open, dif_pos hs]
    exact mem_interior_iff_mem_nhds.mpr (hU_s s hs)
  obtain ⟨t_cov, ht_sub, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image hV_isOpen hopen_cov
  let F_cov : Finset ℝ := ht_fin.toFinset
  have hF_sub : ∀ s ∈ F_cov, s ∈ Icc (0 : ℝ) 1 := fun s hs => ht_sub (ht_fin.mem_toFinset.mp hs)
  have hF_cov : Icc (0 : ℝ) 1 ⊆ ⋃ s ∈ F_cov, V_open s := by
    intro s hs
    obtain ⟨s₀, hs₀t, hs_in⟩ := mem_iUnion₂.mp (ht_cov hs)
    exact mem_biUnion (ht_fin.mem_toFinset.mpr hs₀t) hs_in
  have hF_ne : F_cov.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hF_cov (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    simp [hemp] at h0
  let ε_D : ℝ := F_cov.inf' hF_ne fun s => if hs : s ∈ Icc (0 : ℝ) 1 then ε_s s hs else 1
  have hε_D : 0 < ε_D := (Finset.lt_inf'_iff hF_ne).mpr fun s hs => by
    rw [dif_pos (hF_sub s hs)]; exact hε_s s (hF_sub s hs)
  have hε_D_prop : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) ε_D,
      c s + t • e0 d ∈ D ∧ pairing (g (c s + t • e0 d)) (deriv c s) (e0 d) ≤ -c₀ := by
    intro s hs t ⟨ht0, ht1⟩
    obtain ⟨s₀, hs₀F, hs_int⟩ := mem_iUnion₂.mp (hF_cov hs)
    have hs₀ : s₀ ∈ Icc (0 : ℝ) 1 := hF_sub s₀ hs₀F
    simp only [V_open, dif_pos hs₀] at hs_int
    have hle : ε_D ≤ ε_s s₀ hs₀ :=
      (Finset.inf'_le (f := fun x => if hx : x ∈ Icc (0 : ℝ) 1 then ε_s x hx else 1) hs₀F).trans_eq
        (dif_pos hs₀)
    exact hU_prop s₀ hs₀ s ⟨interior_subset hs_int, hs⟩ t ⟨ht0, ht1.trans hle⟩
  -- Step 2: Uniform Lipschitz bound on t ↦ pairing (g (c s + t • e0 d)) (deriv c s) (deriv c s)
  let K_pts : Set (Point (d + 1)) :=
    (fun st : ℝ × ℝ => c st.1 + st.2 • e0 d) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ε_D)
  have hK_comp : IsCompact K_pts :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hc_cont.comp continuousOn_fst (fun _ hx => hx.1)).add
        (continuousOn_snd.smul continuousOn_const))
  have hK_ball : K_pts ⊆ Metric.ball 0 r := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact Metric.ball_subset_ball hδ₀_lt.le (hD_sub (hε_D_prop s hs t ht).1)
  have hder_bd : ∃ B_dg : ℝ, 0 ≤ B_dg ∧ ∀ x ∈ K_pts, ∀ i j : Fin (d + 1),
      |partialAt (fun y => g y i j) x 0| ≤ B_dg := by
    have h1 : ∀ i j : Fin (d + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K_pts, |partialAt (fun y => g y i j) x 0| ≤ B := by
      intro i j
      have hc_p : ContinuousOn (fun x => |partialAt (fun y => g y i j) x 0|) K_pts :=
        ((contDiffOn_partialAt (hsmooth i j) 0).continuousOn.mono hK_ball).abs
      obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hc_p
      refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
      have := hB x hx
      rw [Real.norm_eq_abs, abs_abs] at this
      exact this.trans (le_max_left _ _)
    choose Bij hBij_nn hBij using h1
    refine ⟨∑ i, ∑ j, Bij i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hBij_nn i j,
      fun x hx i j => ?_⟩
    exact (hBij i j x hx).trans (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hBij_nn i' j')
      (Finset.mem_univ i) |> le_trans (Finset.single_le_sum (fun j' _ => hBij_nn i j') (Finset.mem_univ j)))
  obtain ⟨B_dg, hB_dg_nn, hB_dg⟩ := hder_bd
  obtain ⟨C_v, hC_v⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd_cont
  let C_v' : ℝ := max C_v 0
  have hC_v'_nn : 0 ≤ C_v' := le_max_right _ _
  let L_g : ℝ := (d + 1 : ℝ) ^ 2 * B_dg * C_v' ^ 2
  have hL_g_nn : 0 ≤ L_g := by positivity
  have hpair_lip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) ε_D,
      pairing (g (c s + t • e0 d)) (deriv c s) (deriv c s) ≤ L_g * t := by
    intro s hs t ⟨ht0, ht1⟩
    let φ : ℝ → ℝ := fun u => pairing (g (c s + u • e0 d)) (deriv c s) (deriv c s)
    have hφ_der : ∀ u ∈ Icc (0 : ℝ) t,
        HasDerivAt φ (∑ i, ∑ j, partialAt (fun y => g y i j) (c s + u • e0 d) 0 *
          deriv c s i * deriv c s j) u := by
      intro u hu
      have hu_mem : c s + u • e0 d ∈ Metric.ball 0 r :=
        Metric.ball_subset_ball hδ₀_lt.le (hD_sub (hε_D_prop s hs u ⟨hu.1, hu.2.trans ht1⟩).1)
      have hline : HasDerivAt (fun w : ℝ => c s + w • e0 d) (e0 d) u :=
        ((hasDerivAt_const u (c s)).add ((hasDerivAt_id u).smul_const (e0 d))).congr_deriv (by simp)
      have hcomp := hasDerivAt_pairing_comp hsmooth hu_mem hline
        (hasDerivAt_const u (deriv c s)) (hasDerivAt_const u (deriv c s))
      refine hcomp.congr_deriv ?_
      simp only [pairing_zero_left, pairing_zero_right, add_zero]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [e0, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    have hφ_bd : ∀ u ∈ Icc (0 : ℝ) t,
        ‖∑ i, ∑ j, partialAt (fun y => g y i j) (c s + u • e0 d) 0 * deriv c s i * deriv c s j‖ ≤ L_g := by
      intro u hu
      rw [Real.norm_eq_abs]
      have huK : c s + u • e0 d ∈ K_pts := ⟨(s, u), ⟨hs, ⟨hu.1, hu.2.trans ht1⟩⟩, rfl⟩
      have hvi : ∀ i, |deriv c s i| ≤ C_v' := fun i =>
        calc |deriv c s i| = ‖deriv c s i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖deriv c s‖ := norm_le_pi_norm (deriv c s) i
          _ ≤ C_v := hC_v s hs
          _ ≤ C_v' := le_max_left _ _
      calc |∑ i, ∑ j, partialAt (fun y => g y i j) (c s + u • e0 d) 0 * deriv c s i * deriv c s j|
          ≤ ∑ i, ∑ j, |partialAt (fun y => g y i j) (c s + u • e0 d) 0 * deriv c s i * deriv c s j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin (d + 1), ∑ _j : Fin (d + 1), B_dg * C_v' * C_v' := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hB_dg _ huK i j) (hvi i) (abs_nonneg _) hB_dg_nn)
              (hvi j) (abs_nonneg _) (by positivity)
        _ = L_g := by simp [L_g]; ring
    have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment (a := 0) (b := t)
      (fun u hu => (hφ_der u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hφ_der u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun u hu => hφ_bd u (Ico_subset_Icc_self hu))
      t ⟨ht0, le_rfl⟩
    rw [sub_zero, Real.norm_eq_abs] at hmvt
    have hφ0 : φ 0 ≤ 0 := by simpa [φ] using (hc s hs).2.2.1
    linarith [(abs_le.mp hmvt).2]
  -- Step 3: Pick M and δ_max
  let M : ℝ := (L_g + 1) / (2 * c₀)
  have hM_pos : 0 < M := by positivity
  let δ_max : ℝ := ε_D * Real.exp (-M)
  have hδ_max : 0 < δ_max := mul_pos hε_D (Real.exp_pos _)
  refine ⟨M, δ_max, hM_pos, hδ_max, fun δ ⟨hδ0, hδ1⟩ s hs => ?_⟩
  let ts : ℝ := δ * Real.exp (M * s)
  have hts_pos : 0 < ts := mul_pos hδ0 (Real.exp_pos _)
  have hts_le : ts ≤ ε_D := by
    have h1 : Real.exp (M * s) ≤ Real.exp M := Real.exp_le_exp.mpr (by nlinarith [hs.2])
    calc ts = δ * Real.exp (M * s) := rfl
      _ ≤ (ε_D * Real.exp (-M)) * Real.exp M := mul_le_mul hδ1.le h1 (Real.exp_pos _).le (by positivity)
      _ = ε_D * (Real.exp (-M) * Real.exp M) := by ring
      _ = ε_D := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hmemD := (hε_D_prop s hs ts ⟨hts_pos.le, hts_le⟩).1
  have hder : HasDerivAt (fun t => c t + (δ * Real.exp (M * t)) • e0 d)
      (deriv c s + (δ * M * Real.exp (M * s)) • e0 d) s := by
    have hc_d : HasDerivAt c (deriv c s) s := ((hc s hs).2.1.differentiableAt (by simp)).hasDerivAt
    have hexp_d : HasDerivAt (fun t => δ * Real.exp (M * t)) (δ * M * Real.exp (M * s)) s := by
      have h1 : HasDerivAt (fun t => Real.exp (M * t)) (Real.exp (M * s) * M) s :=
        (Real.hasDerivAt_exp (M * s)).comp s (by simpa using (hasDerivAt_id s).const_mul M)
      exact (h1.const_mul δ).congr_deriv (by ring)
    exact hc_d.add (hexp_d.smul_const (e0 d))
  have he0_s : pairing (g (c s + ts • e0 d)) (e0 d) (e0 d) ≤ -3 / 4 := he0_neg _ (hD_sub hmemD)
  have hcross : pairing (g (c s + ts • e0 d)) (deriv c s) (e0 d) ≤ -c₀ :=
    (hε_D_prop s hs ts ⟨hts_pos.le, hts_le⟩).2
  have hquad : pairing (g (c s + ts • e0 d)) (deriv c s) (deriv c s) ≤ L_g * ts :=
    hpair_lip s hs ts ⟨hts_pos.le, hts_le⟩
  have hsymm_e0 : pairing (g (c s + ts • e0 d)) (e0 d) (deriv c s) =
      pairing (g (c s + ts • e0 d)) (deriv c s) (e0 d) :=
    pairing_symm_of_indexOne (hind _ (Metric.ball_subset_ball hδ₀_lt.le (hD_sub hmemD))) _ _
  refine ⟨hmemD, hder, ?_, ?_⟩
  · have hexp : pairing (g (c s + ts • e0 d))
        (deriv c s + (δ * M * Real.exp (M * s)) • e0 d)
        (deriv c s + (δ * M * Real.exp (M * s)) • e0 d) =
        pairing (g (c s + ts • e0 d)) (deriv c s) (deriv c s) +
        2 * (M * ts) * pairing (g (c s + ts • e0 d)) (deriv c s) (e0 d) +
        (M * ts) ^ 2 * pairing (g (c s + ts • e0 d)) (e0 d) (e0 d) := by
      rw [pairing_add_left, pairing_add_right, pairing_add_right,
        pairing_smul_left, pairing_smul_right, pairing_smul_left, pairing_smul_right, hsymm_e0]
      simp only [ts]; ring
    rw [hexp]
    have hM_eq : 2 * M * c₀ = L_g + 1 := by simp only [M]; field_simp
    have hterm2 : 2 * (M * ts) * pairing (g (c s + ts • e0 d)) (deriv c s) (e0 d) ≤
        2 * (M * ts) * (-c₀) := by
      exact mul_le_mul_of_nonneg_left hcross (by positivity)
    have hterm3 : (M * ts) ^ 2 * pairing (g (c s + ts • e0 d)) (e0 d) (e0 d) ≤ 0 := by
      nlinarith [sq_nonneg (M * ts), he0_s]
    nlinarith
  · rw [pairing_add_left, pairing_smul_left]
    have h1 : (δ * M * Real.exp (M * s)) * pairing (g (c s + ts • e0 d)) (e0 d) (e0 d) ≤ 0 := by
      have : 0 ≤ δ * M * Real.exp (M * s) := by positivity
      nlinarith
    linarith

lemma neg_left_of_hasDerivAt_neg {f : ℝ → ℝ} {D s₁ : ℝ} (hs₁ : 0 < s₁)
    (hf0 : f s₁ = 0) (hfd : HasDerivAt f D s₁) (hD : D < 0) :
    ∃ s ∈ Ico (0 : ℝ) s₁, 0 < f s := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hfd
  have hlt0 : Iio (0 : ℝ) ∈ 𝓝 D := Iio_mem_nhds hD
  have hev := hslope.eventually hlt0
  obtain ⟨δ, hδ, hδp⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let s : ℝ := s₁ - min (s₁ / 2) (δ / 2)
  have hstep_pos : 0 < min (s₁ / 2) (δ / 2) := lt_min (half_pos hs₁) (half_pos hδ)
  have hs_mem : s ∈ Ico (0 : ℝ) s₁ := ⟨by linarith [min_le_left (s₁ / 2) (δ / 2)], by linarith⟩
  have hs_ne : s ≠ s₁ := ne_of_lt hs_mem.2
  have hs_dist : dist s s₁ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
    linarith [min_le_right (s₁ / 2) (δ / 2), half_lt_self hδ]
  have hneg_slope : slope f s₁ s < 0 := hδp ⟨hs_dist, hs_ne⟩
  rw [slope_def_field, hf0, sub_zero] at hneg_slope
  have hpos : 0 < f s := by
    by_contra hle
    push Not at hle
    have : 0 ≤ f s / (s - s₁) := div_nonneg_of_nonpos hle (sub_neg.mpr hs_mem.2).le
    linarith
  exact ⟨s, hs_mem, hpos⟩

lemma pos_right_of_hasDerivAt_neg {f : ℝ → ℝ} {D : ℝ}
    (hf0 : f 0 = 0) (hfd : HasDerivAt f D 0) (hD : D < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ < 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hfd
  have hev := (hslope.mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))).eventually
    (Iio_mem_nhds hD)
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ hδpos
  rw [slope_def_field, hf0, sub_zero, sub_zero] at hδ
  exact (div_neg_iff.mp hδ).elim (fun ⟨_, h⟩ => absurd hδpos h.not_gt) (fun ⟨h, _⟩ => h)

lemma H3_normalized (d : ℕ) (r : ℝ) (hr : 0 < r) (g : Coefficients (d + 1))
    (hg0 : g 0 = eta d)
    (hsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r))
    (hind : ∀ x ∈ Metric.ball 0 r, IndexOne d (g x)) :
    ∃ (D : TopologicalSpace.Opens (Point (d + 1))) (h : (0 : Point (d + 1)) ∈ D),
      IsPreconnected (D : Set (Point (d + 1))) ∧
      (D : Set (Point (d + 1))) ⊆ Metric.ball 0 r ∧
      GloballyHyperbolic (fun _ => D.openPartialHomeomorphSubtypeCoe ⟨⟨0, h⟩⟩) (fun _ => g) := by
  obtain ⟨δ₀, hδ₀, hδ₀_lt, hnear⟩ := exists_metric_near_eta hr hg0 hsmooth
  obtain ⟨δ₁, hδ₁, hδ₁_lt, geoPos, geoVel, Log, hgeo, hLog_pp, hLog_zero, hLog_cont,
    hLog_fderiv0, hgeo_prox, hsynge_fd⟩ := exists_geodesic_log_gauss hr hsmooth hind
  obtain ⟨δ₂, hδ₂, hδ₂_le, hprox⟩ := hgeo_prox δ₀ hδ₀
  let ρ : ℝ := min δ₀ δ₂ / 4
  have hρ : 0 < ρ := by positivity
  let D : TopologicalSpace.Opens (Point (d + 1)) :=
    ⟨{x : Point (d + 1) | coneNorm x < 2 * ρ}, isOpen_lt coneNorm_continuous continuous_const⟩
  have hD0 : (0 : Point (d + 1)) ∈ D := by
    change coneNorm (0 : Point (d + 1)) < 2 * ρ
    rw [coneNorm_zero]; positivity
  have hD_conn : IsPreconnected (D : Set (Point (d + 1))) :=
    (convex_coneDiamond (2 * ρ)).isPreconnected
  have hD_sub_δ₀ : (D : Set (Point (d + 1))) ⊆ Metric.ball 0 δ₀ := by
    intro x hx
    rw [mem_ball_zero_iff]
    change coneNorm x < 2 * ρ at hx
    have h1 : 2 * ρ ≤ δ₀ := by simp only [ρ]; linarith [min_le_left δ₀ δ₂, hδ₀]
    exact lt_of_le_of_lt (norm_le_coneNorm x) (lt_of_lt_of_le hx h1)
  have hD_sub_δ₂ : (D : Set (Point (d + 1))) ⊆ Metric.ball 0 δ₂ := by
    intro x hx
    rw [mem_ball_zero_iff]
    change coneNorm x < 2 * ρ at hx
    have h1 : 2 * ρ ≤ δ₂ := by simp only [ρ]; linarith [min_le_right δ₀ δ₂, hδ₂]
    exact lt_of_le_of_lt (norm_le_coneNorm x) (lt_of_lt_of_le hx h1)
  have hD_sub_δ₁ : (D : Set (Point (d + 1))) ⊆ Metric.ball 0 δ₁ :=
    hD_sub_δ₂.trans (Metric.ball_subset_ball hδ₂_le)
  have hD_sub_r : (D : Set (Point (d + 1))) ⊆ Metric.ball 0 r :=
    hD_sub_δ₀.trans (Metric.ball_subset_ball hδ₀_lt.le)
  let e := D.openPartialHomeomorphSubtypeCoe ⟨⟨0, hD0⟩⟩
  let A : Atlas (d + 1) D := fun _ => e
  let T : D → Point (d + 1) → Point (d + 1) := fun _ _ => e0 d
  have he_src : e.source = univ := D.openPartialHomeomorphSubtypeCoe_source _
  have he_tgt : e.target = (D : Set (Point (d + 1))) := D.openPartialHomeomorphSubtypeCoe_target _
  have he_coe (x : D) : e x = x.val := congrFun (D.openPartialHomeomorphSubtypeCoe_coe _) x
  have hT_vf : VectorField A T := by
    refine ⟨fun _ => contDiff_const.contDiffOn, fun a b x _ _ => ?_⟩
    have hev : (fun u => e (e.symm u)) =ᶠ[𝓝 (e x)] id := by
      have hx : e x ∈ e.target := e.map_source (by simp [he_src])
      filter_upwards [e.open_target.mem_nhds hx] with u hu
      exact e.right_inv hu
    change e0 d = fderiv ℝ (fun u => e (e.symm u)) (e x) (e0 d)
    rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  have hT_neg : ∀ p : D, normSq A (fun _ => g) T p < 0 := by
    intro p
    change pairing (g (e p)) (e0 d) (e0 d) < 0
    rw [he_coe]
    linarith [(hnear p.val (hD_sub_δ₀ p.property)).1]
  -- Helper: FutureArc gives strict time increase and wide cone bound
  have hstep_cone : ∀ p q : D, FutureArc A (fun _ => g) T p q →
      p.val 0 < q.val 0 ∧ Real.sqrt (spatialNormSq (q.val - p.val)) ≤ 2 * (q.val 0 - p.val 0) := by
    rintro p q ⟨a, c, hc0, hc1, hcc⟩
    change e.symm (c 0) = p at hc0
    change e.symm (c 1) = q at hc1
    have h0D : c 0 ∈ (D : Set (Point (d + 1))) := by simpa [A, he_tgt] using (hcc 0 ⟨le_rfl, zero_le_one⟩).1
    have h1D : c 1 ∈ (D : Set (Point (d + 1))) := by simpa [A, he_tgt] using (hcc 1 ⟨zero_le_one, le_rfl⟩).1
    have h0eq : c 0 = p.val := by
      have := congrArg (fun z => e z) hc0; rwa [e.right_inv (he_tgt ▸ h0D), he_coe] at this
    have h1eq : c 1 = q.val := by
      have := congrArg (fun z => e z) hc1; rwa [e.right_inv (he_tgt ▸ h1D), he_coe] at this
    have hcd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (deriv c t) t := fun t ht =>
      ((hcc t ht).2.1.differentiableAt (by simp)).hasDerivAt
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv c t 0 ∧
        Real.sqrt (spatialNormSq (deriv c t)) ≤ 2 * deriv c t 0 := by
      intro t ht
      have htD : c t ∈ (D : Set (Point (d + 1))) := by simpa [A, he_tgt] using (hcc t ht).1
      exact (hnear (c t) (hD_sub_δ₀ htD)).2.2 (deriv c t) (hcc t ht).2.2.1 (hcc t ht).2.2.2
    have hstrict := strict_time_of_deriv_pos hcd (fun t ht => (hpos t ht).1)
    have hcone := (cone_bound_of_deriv zero_le_one hcd (fun t ht => ⟨(hpos t ht).1.le, (hpos t ht).2⟩)).2
    rw [h0eq, h1eq] at hstrict hcone
    exact ⟨hstrict, hcone⟩
  -- Induction on J = ReflTransGen FutureArc
  let J := Relation.ReflTransGen (FutureArc A (fun _ => g) T)
  have hJ_cone : ∀ p q : D, J p q →
      (p = q ∨ p.val 0 < q.val 0) ∧
      Real.sqrt (spatialNormSq (q.val - p.val)) ≤ 2 * (q.val 0 - p.val 0) := by
    intro p q hpq
    induction hpq with
    | refl => simp [spatialNormSq]
    | @tail x y _ hstep ih =>
      obtain ⟨hxy_t, hxy_c⟩ := hstep_cone x y hstep
      refine ⟨Or.inr ?_, ?_⟩
      · rcases ih.1 with rfl | hpx_t
        · exact hxy_t
        · exact hpx_t.trans hxy_t
      · have htri : Real.sqrt (spatialNormSq (y.val - p.val)) ≤
            Real.sqrt (spatialNormSq (y.val - x.val)) + Real.sqrt (spatialNormSq (x.val - p.val)) := by
          have : y.val - p.val = (y.val - x.val) + (x.val - p.val) := by abel
          rw [this]; exact spatialNorm_triangle _ _
        linarith [ih.2]
  have hJ_anti : ∀ p q : D, J p q → J q p → p = q := by
    intro p q hpq hqp
    rcases (hJ_cone p q hpq).1 with rfl | hlt1
    · rfl
    · rcases (hJ_cone q p hqp).1 with hEq | hlt2
      · exact hEq.symm
      · exact absurd (hlt1.trans hlt2) (lt_irrefl _)
  -- Helper: Along a future causal geodesic from p to q (in D), geoVel stays future-directed on [0, 1]
  have hgeo_future : ∀ p q : D,
      let v := Log p.val q.val
      pairing (g p.val) v v ≤ 0 → pairing (g p.val) v (e0 d) ≤ 0 → v ≠ 0 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        pairing (g (geoPos p.val v t)) (geoVel p.val v t) (geoVel p.val v t) ≤ 0 ∧
        pairing (g (geoPos p.val v t)) (geoVel p.val v t) (e0 d) < 0 := by
    intro p q v hvv hve0 hvne
    have hgp := hgeo p.val (hD_sub_δ₁ p.property) q.val (hD_sub_δ₁ q.property)
    have hE : ∀ t ∈ Icc (0 : ℝ) 1,
        pairing (g (geoPos p.val v t)) (geoVel p.val v t) (geoVel p.val v t) ≤ 0 := fun t ht => by
      rw [hgp.2.2.2.2.2.2.1 t ht]; exact hvv
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, pairing (g (geoPos p.val v t)) (geoVel p.val v t) (e0 d) ≠ 0 := by
      intro t ht
      have ht_δ₀ := hprox p.val (hD_sub_δ₂ p.property) q.val (hD_sub_δ₂ q.property) t ht
      have ht_r := Metric.ball_subset_ball hδ₀_lt.le ht_δ₀
      exact pairing_ne_zero_of_causal_ne_zero (hind _ ht_r)
        (by linarith [(hnear _ ht_δ₀).1]) (hE t ht) (hgp.2.2.2.2.2.2.2 hvne t ht)
    have h0_neg : pairing (g (geoPos p.val v 0)) (geoVel p.val v 0) (e0 d) < 0 := by
      rw [hgp.1, hgp.2.2.1]
      exact pairing_lt_zero_of_le_zero_ne_zero (hind _ (hD_sub_r p.property))
        (by linarith [(hnear _ (hD_sub_δ₀ p.property)).1]) hvv hve0 hvne
    have hcont_f : ContinuousOn
        (fun t => pairing (g (geoPos p.val v t)) (geoVel p.val v t) (e0 d)) (Icc (0 : ℝ) 1) := by
      have hpos_cont : ContinuousOn (geoPos p.val v) (Icc 0 1) :=
        fun t ht => (hgp.2.2.2.2.1 t ht).continuousAt.continuousWithinAt
      have hvel_cont : ContinuousOn (geoVel p.val v) (Icc 0 1) := by
        intro t ht
        obtain ⟨U, hU_nhds, hU_sm⟩ := (hgp.2.2.2.2.2.1 t ht).contDiffOn (m := (1 : WithTop ℕ∞)) (by simp) (by simp)
        obtain ⟨V, hVU, hV_open, htV⟩ := _root_.mem_nhds_iff.mp hU_nhds
        have hder_cont := ((hU_sm.mono hVU).continuousOn_deriv_of_isOpen hV_open le_rfl).continuousAt
          (hV_open.mem_nhds htV)
        have heq_vel : ∀ s ∈ Icc (0 : ℝ) 1, geoVel p.val v s = deriv (geoPos p.val v) s :=
          fun s hs => (hgp.2.2.2.2.1 s hs).deriv.symm
        exact hder_cont.continuousWithinAt.congr (fun s hs => heq_vel s hs) (heq_vel t ht)
      unfold pairing
      refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
      exact (((hsmooth i j).continuousOn.comp hpos_cont (fun t ht => hgp.2.2.2.1 t ht)).mul
        ((continuous_apply i).comp_continuousOn hvel_cont)).mul continuousOn_const
    intro t ht
    refine ⟨hE t ht, ?_⟩
    by_contra hge
    push Not at hge
    have h0_mem : (0 : ℝ) ∈ Icc (pairing (g (geoPos p.val v 0)) (geoVel p.val v 0) (e0 d))
        (pairing (g (geoPos p.val v t)) (geoVel p.val v t) (e0 d)) := ⟨h0_neg.le, hge⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 (hcont_f.mono (Icc_subset_Icc_right ht.2)) h0_mem
    exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hs0
  -- Closed causal relation P_causal
  let P_causal : D → D → Prop := fun p q =>
    pairing (g p.val) (Log p.val q.val) (Log p.val q.val) ≤ 0 ∧
    pairing (g p.val) (Log p.val q.val) (e0 d) ≤ 0
  have hP_imp_J : ∀ p q : D, P_causal p q → J p q := by
    intro p q ⟨hvv, hve0⟩
    by_cases hv0 : Log p.val q.val = 0
    · have hpq : p = q := Subtype.ext (hLog_zero p.val (hD_sub_δ₁ p.property) q.val (hD_sub_δ₁ q.property) hv0)
      subst hpq; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ?_
      let v := Log p.val q.val
      have hgp := hgeo p.val (hD_sub_δ₁ p.property) q.val (hD_sub_δ₁ q.property)
      have hfut := hgeo_future p q hvv hve0 hv0
      have hcone_all : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ geoVel p.val v t 0 ∧
          Real.sqrt (spatialNormSq (geoVel p.val v t)) ≤ 2 * geoVel p.val v t 0 := by
        intro t ht
        have ht_δ₀ := hprox p.val (hD_sub_δ₂ p.property) q.val (hD_sub_δ₂ q.property) t ht
        exact (hnear _ ht_δ₀).2.1 _ (hfut t ht).1 (hfut t ht).2.le
      have hstayD : ∀ t ∈ Icc (0 : ℝ) 1, geoPos p.val v t ∈ (D : Set (Point (d + 1))) := by
        intro t ht
        have h1 := (cone_bound_of_deriv ht.1 (fun s hs => hgp.2.2.2.2.1 s ⟨hs.1, hs.2.trans ht.2⟩)
          (fun s hs => hcone_all s ⟨hs.1, hs.2.trans ht.2⟩)).2
        have h2 := (cone_bound_of_deriv ht.2 (fun s hs => hgp.2.2.2.2.1 s ⟨ht.1.trans hs.1, hs.2⟩)
          (fun s hs => hcone_all s ⟨ht.1.trans hs.1, hs.2⟩)).2
        rw [hgp.1] at h1
        rw [hgp.2.1] at h2
        have hmax := coneNorm_le_max_of_cone h1 h2
        exact lt_of_le_of_lt hmax (max_lt p.property q.property)
      refine ⟨p, geoPos p.val v, ?_, ?_, ?_⟩
      · apply e.injOn (e.map_target (he_tgt ▸ hstayD 0 ⟨le_rfl, zero_le_one⟩)) (by simp [he_src])
        rw [e.right_inv (he_tgt ▸ hstayD 0 ⟨le_rfl, zero_le_one⟩), he_coe, hgp.1]
      · apply e.injOn (e.map_target (he_tgt ▸ hstayD 1 ⟨zero_le_one, le_rfl⟩)) (by simp [he_src])
        rw [e.right_inv (he_tgt ▸ hstayD 1 ⟨zero_le_one, le_rfl⟩), he_coe, hgp.2.1]
      · intro t ht
        have hder_eq : deriv (geoPos p.val v) t = geoVel p.val v t := (hgp.2.2.2.2.1 t ht).deriv
        refine ⟨by simpa [A, he_tgt] using hstayD t ht, hgp.2.2.2.2.2.1 t ht, ?_, ?_⟩
        · rw [hder_eq]; exact (hfut t ht).1
        · rw [hder_eq]; exact (hfut t ht).2
  have hJ_imp_P : ∀ p q : D, J p q → P_causal p q := by
    intro p q hpq
    induction hpq with
    | refl =>
      have h0 := hLog_pp p.val (hD_sub_δ₁ p.property)
      simp [P_causal, h0, pairing_zero_left]
    | @tail x y hp_x hstep_xy ih =>
      have hx0_ge : p.val 0 ≤ x.val 0 := by
        rcases (hJ_cone p x (hP_imp_J p x ih)).1 with rfl | hlt
        · exact le_rfl
        · exact hlt.le
      -- Extract the smooth FutureArc c from x to y
      obtain ⟨a, c, hc0, hc1, hcc⟩ := hstep_xy
      change e.symm (c 0) = x at hc0
      change e.symm (c 1) = y at hc1
      have h0D : c 0 ∈ (D : Set (Point (d + 1))) := by simpa [A, he_tgt] using (hcc 0 ⟨le_rfl, zero_le_one⟩).1
      have h1D : c 1 ∈ (D : Set (Point (d + 1))) := by simpa [A, he_tgt] using (hcc 1 ⟨zero_le_one, le_rfl⟩).1
      have h0eq : c 0 = x.val := by
        have := congrArg (fun z => e z) hc0; rwa [e.right_inv (he_tgt ▸ h0D), he_coe] at this
      have h1eq : c 1 = y.val := by
        have := congrArg (fun z => e z) hc1; rwa [e.right_inv (he_tgt ▸ h1D), he_coe] at this
      have hcc' : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ (D : Set (Point (d + 1))) ∧ ContDiffAt ℝ ∞ c t ∧
          pairing (g (c t)) (deriv c t) (deriv c t) ≤ 0 ∧
          pairing (g (c t)) (deriv c t) (e0 d) < 0 := by
        intro t ht
        obtain ⟨h1, h2, h3, h4⟩ := hcc t ht
        exact ⟨by simpa [A, he_tgt] using h1, h2, h3, h4⟩
      obtain ⟨M, δ_max, hM_pos, hδ_max, hpert⟩ := exists_timelike_perturbation hsmooth hind hδ₀_lt
        (fun z hz => (hnear z hz).1) D.isOpen hD_sub_δ₀ hcc'
      -- Step A: For all sufficiently small δ > 0, x + δ • e0 d has strict synge < 0 and future < 0
      let f : Point (d + 1) → ℝ := fun z => pairing (g p.val) (Log p.val z) (Log p.val z)
      let h : Point (d + 1) → ℝ := fun z => pairing (g p.val) (Log p.val z) (e0 d)
      have hf_cont : ContinuousOn f (D : Set (Point (d + 1))) := by
        have hLc : ContinuousOn (Log p.val) (D : Set (Point (d + 1))) :=
          hLog_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun z hz => ⟨hD_sub_δ₁ p.property, hD_sub_δ₁ hz⟩)
        unfold f pairing
        refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
        exact (continuousOn_const.mul ((continuous_apply i).comp_continuousOn hLc)).mul
          ((continuous_apply j).comp_continuousOn hLc)
      have hh_cont : ContinuousOn h (D : Set (Point (d + 1))) := by
        have hLc : ContinuousOn (Log p.val) (D : Set (Point (d + 1))) :=
          hLog_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun z hz => ⟨hD_sub_δ₁ p.property, hD_sub_δ₁ hz⟩)
        unfold h pairing
        refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
        exact (continuousOn_const.mul ((continuous_apply i).comp_continuousOn hLc)).mul continuousOn_const
      have hstart_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          f (x.val + δ • e0 d) < 0 ∧ h (x.val + δ • e0 d) < 0 := by
        by_cases hxp : x = p
        · rcases hxp with rfl
          have hLder : HasDerivAt (fun δ : ℝ => Log x.val (x.val + δ • e0 d)) (e0 d) (0 : ℝ) := by
            have hline : HasDerivAt (fun δ : ℝ => x.val + δ • e0 d) (e0 d) (0 : ℝ) :=
              ((hasDerivAt_const (0 : ℝ) x.val).add ((hasDerivAt_id (0 : ℝ)).smul_const (e0 d))).congr_deriv (by simp)
            have hfd := hLog_fderiv0 x.val (hD_sub_δ₁ x.property)
            have hfd' : HasFDerivAt (Log x.val) (ContinuousLinearMap.id ℝ (Point (d + 1))) (x.val + (0 : ℝ) • e0 d) := by
              simpa using hfd
            exact (hfd'.comp_hasDerivAt (0 : ℝ) hline).congr_deriv (by simp)
          have hslopeL : Tendsto (fun δ : ℝ => δ⁻¹ • Log x.val (x.val + δ • e0 d))
              (𝓝[>] (0 : ℝ)) (𝓝 (e0 d)) := by
            have h1 := (hasDerivAt_iff_tendsto_slope.mp hLder).mono_left
              (nhdsWithin_mono 0 (fun δ (hδ : 0 < δ) => hδ.ne'))
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with δ _
            simp [slope_def_module, hLog_pp x.val (hD_sub_δ₁ x.property)]
          have he0_p : pairing (g x.val) (e0 d) (e0 d) < 0 := by
            linarith [(hnear x.val (hD_sub_δ₀ x.property)).1]
          have hcont_p1 : Continuous (fun v : Point (d + 1) => pairing (g x.val) v v) := by
            unfold pairing
            exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
              (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
          have hcont_p2 : Continuous (fun v : Point (d + 1) => pairing (g x.val) v (e0 d)) := by
            unfold pairing
            exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
              (continuous_const.mul (continuous_apply i)).mul continuous_const
          have hf_ev := ((hcont_p1.continuousAt.tendsto.comp hslopeL).eventually (Iio_mem_nhds he0_p))
          have hh_ev := ((hcont_p2.continuousAt.tendsto.comp hslopeL).eventually (Iio_mem_nhds he0_p))
          filter_upwards [hf_ev, hh_ev, self_mem_nhdsWithin] with δ hfδ hhδ hδpos
          dsimp only [Function.comp_apply] at hfδ hhδ
          have hf_scale : pairing (g x.val) (δ⁻¹ • Log x.val (x.val + δ • e0 d))
              (δ⁻¹ • Log x.val (x.val + δ • e0 d)) = δ⁻¹ ^ 2 * f (x.val + δ • e0 d) := by
            simp only [f, pairing_smul_left, pairing_smul_right]; ring
          have hh_scale : pairing (g x.val) (δ⁻¹ • Log x.val (x.val + δ • e0 d)) (e0 d) =
              δ⁻¹ * h (x.val + δ • e0 d) := by
            simp only [h, pairing_smul_left]
          rw [hf_scale] at hfδ
          rw [hh_scale] at hhδ
          have hinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδpos
          exact ⟨by nlinarith [sq_pos_of_pos hinv_pos], by nlinarith⟩
        · have hvne : Log p.val x.val ≠ 0 := fun h0 =>
            hxp (Subtype.ext (hLog_zero p.val (hD_sub_δ₁ p.property) x.val (hD_sub_δ₁ x.property) h0)).symm
          have hhx_neg : h x.val < 0 :=
            pairing_lt_zero_of_le_zero_ne_zero (hind _ (hD_sub_r p.property))
              (by linarith [(hnear _ (hD_sub_δ₀ p.property)).1]) ih.1 ih.2 hvne
          have hline_cont : ContinuousAt (fun δ : ℝ => x.val + δ • e0 d) (0 : ℝ) :=
            continuousAt_const.add (continuousAt_id.smul continuousAt_const)
          have hh_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), h (x.val + δ • e0 d) < 0 := by
            have hhc : ContinuousAt (fun δ : ℝ => h (x.val + δ • e0 d)) (0 : ℝ) :=
              (hh_cont.continuousAt (D.isOpen.mem_nhds x.property)).comp_of_eq hline_cont (by simp)
            exact (hhc.eventually (Iio_mem_nhds (by simpa using hhx_neg))).filter_mono nhdsWithin_le_nhds
          have hf_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), f (x.val + δ • e0 d) < 0 := by
            rcases ih.1.lt_or_eq with hfx_neg | hfx_zero
            · have hfc : ContinuousAt (fun δ : ℝ => f (x.val + δ • e0 d)) (0 : ℝ) :=
                (hf_cont.continuousAt (D.isOpen.mem_nhds x.property)).comp_of_eq hline_cont (by simp)
              exact (hfc.eventually (Iio_mem_nhds (by simpa using hfx_neg))).filter_mono nhdsWithin_le_nhds
            · have hline_d : HasDerivAt (fun δ : ℝ => x.val + δ • e0 d) (e0 d) (0 : ℝ) :=
                ((hasDerivAt_const (0 : ℝ) x.val).add ((hasDerivAt_id (0 : ℝ)).smul_const (e0 d))).congr_deriv (by simp)
              have hfd0 : HasFDerivAt f
                  (LinearMap.toContinuousLinearMap
                    ({ toFun := fun u => 2 * pairing (g x.val) (geoVel p.val (Log p.val x.val) 1) u
                       map_add' := fun u₁ u₂ => by rw [pairing_add_right]; ring
                       map_smul' := fun a u => by rw [pairing_smul_right]; simp only [RingHom.id_apply, smul_eq_mul]; ring }
                      : Point (d + 1) →ₗ[ℝ] ℝ)) (x.val + (0 : ℝ) • e0 d) := by
                simpa [f] using hsynge_fd p.val (hD_sub_δ₁ p.property) x.val (hD_sub_δ₁ x.property)
              have hfd1 := hfd0.comp_hasDerivAt (0 : ℝ) hline_d
              have hfd : HasDerivAt (fun δ : ℝ => f (x.val + δ • e0 d))
                  (2 * pairing (g x.val) (geoVel p.val (Log p.val x.val) 1) (e0 d)) (0 : ℝ) := hfd1
              have hfut1 := hgeo_future p x ih.1 ih.2 hvne 1 ⟨zero_le_one, le_rfl⟩
              have hgp := hgeo p.val (hD_sub_δ₁ p.property) x.val (hD_sub_δ₁ x.property)
              rw [hgp.2.1] at hfut1
              have hDneg : 2 * pairing (g x.val) (geoVel p.val (Log p.val x.val) 1) (e0 d) < 0 := by
                linarith [hfut1.2]
              exact pos_right_of_hasDerivAt_neg (by simpa using hfx_zero) hfd hDneg
          exact hf_ev.and hh_ev
      -- Step B: For all sufficiently small δ > 0, c_δ stays in {f < 0 ∧ h < 0} for all s ∈ [0, 1]
      have hend_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          f (y.val + (δ * Real.exp M) • e0 d) < 0 ∧ h (y.val + (δ * Real.exp M) • e0 d) < 0 := by
        have hδ_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) δ_max :=
          Ioo_mem_nhdsGT hδ_max
        filter_upwards [hstart_ev, hδ_small] with δ ⟨hf0_δ, hh0_δ⟩ hδ_mem
        let cδ : ℝ → Point (d + 1) := fun t => c t + (δ * Real.exp (M * t)) • e0 d
        let cδ' : ℝ → Point (d + 1) := fun t => deriv c t + (δ * M * Real.exp (M * t)) • e0 d
        have hcδ_0 : cδ 0 = x.val + δ • e0 d := by simp [cδ, h0eq]
        have hcδ_1 : cδ 1 = y.val + (δ * Real.exp M) • e0 d := by simp [cδ, h1eq]
        have hcδ_cont : ContinuousOn cδ (Icc (0 : ℝ) 1) :=
          fun s hs => (hpert δ hδ_mem s hs).2.1.continuousAt.continuousWithinAt
        have hfc_cont : ContinuousOn (fun s => f (cδ s)) (Icc (0 : ℝ) 1) :=
          hf_cont.comp hcδ_cont (fun s hs => (hpert δ hδ_mem s hs).1)
        have hhc_cont : ContinuousOn (fun s => h (cδ s)) (Icc (0 : ℝ) 1) :=
          hh_cont.comp hcδ_cont (fun s hs => (hpert δ hδ_mem s hs).1)
        let S_bad : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | 0 ≤ f (cδ s) ∨ 0 ≤ h (cδ s)}
        have hS_empty : S_bad = ∅ := by
          by_contra hne
          have hne' : S_bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
          have hS_closed : IsClosed S_bad := by
            have h1 : IsClosed (Icc (0 : ℝ) 1 ∩ (fun s => f (cδ s)) ⁻¹' Ici 0) :=
              hfc_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
            have h2 : IsClosed (Icc (0 : ℝ) 1 ∩ (fun s => h (cδ s)) ⁻¹' Ici 0) :=
              hhc_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
            have heq : S_bad = (Icc (0 : ℝ) 1 ∩ (fun s => f (cδ s)) ⁻¹' Ici 0) ∪
                (Icc (0 : ℝ) 1 ∩ (fun s => h (cδ s)) ⁻¹' Ici 0) := by
              ext s; simp only [S_bad, mem_union, mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq]; tauto
            rw [heq]; exact h1.union h2
          have hS_bdd : BddBelow S_bad := ⟨0, fun s hs => hs.1.1⟩
          let s₁ := sInf S_bad
          have hs₁_mem : s₁ ∈ S_bad := hS_closed.csInf_mem hne' hS_bdd
          have h0_not : (0 : ℝ) ∉ S_bad := by
            rintro ⟨_, hbad | hbad⟩ <;> rw [hcδ_0] at hbad <;> linarith
          have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_mem.1.1 (fun h0 => h0_not (h0 ▸ hs₁_mem))
          have hlt_left : ∀ s ∈ Ico (0 : ℝ) s₁, f (cδ s) < 0 ∧ h (cδ s) < 0 := by
            intro s hs
            have hnot : s ∉ S_bad := fun hmem => not_le.mpr hs.2 (csInf_le hS_bdd hmem)
            have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hs₁_mem.1.2⟩
            by_contra hbad
            push Not at hbad
            exact hnot ⟨hsIcc, by
              by_cases hf_neg : f (cδ s) < 0
              · exact Or.inr (hbad hf_neg)
              · exact Or.inl (not_lt.mp hf_neg)⟩
          have hcl_s1 : s₁ ∈ closure (Ico (0 : ℝ) s₁) := by
            rw [closure_Ico hs₁_pos.ne]; exact ⟨hs₁_pos.le, le_rfl⟩
          haveI : (𝓝[Ico (0 : ℝ) s₁] s₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl_s1
          have hf_s1_le : f (cδ s₁) ≤ 0 := by
            have hlim := (hfc_cont.mono (fun s hs => ⟨hs.1, hs.2.trans hs₁_mem.1.2⟩ : Icc 0 s₁ ⊆ Icc 0 1))
              s₁ ⟨hs₁_pos.le, le_rfl⟩
            have hle : ∀ s ∈ Ico (0 : ℝ) s₁, f (cδ s) ≤ 0 := fun s hs => (hlt_left s hs).1.le
            exact isClosed_Iic.mem_of_tendsto
              (hlim.mono_left (nhdsWithin_mono s₁ Ico_subset_Icc_self))
              (eventually_nhdsWithin_of_forall hle)
          have hh_s1_le : h (cδ s₁) ≤ 0 := by
            have hlim := (hhc_cont.mono (fun s hs => ⟨hs.1, hs.2.trans hs₁_mem.1.2⟩ : Icc 0 s₁ ⊆ Icc 0 1))
              s₁ ⟨hs₁_pos.le, le_rfl⟩
            have hle : ∀ s ∈ Ico (0 : ℝ) s₁, h (cδ s) ≤ 0 := fun s hs => (hlt_left s hs).2.le
            exact isClosed_Iic.mem_of_tendsto
              (hlim.mono_left (nhdsWithin_mono s₁ Ico_subset_Icc_self))
              (eventually_nhdsWithin_of_forall hle)
          have hcδ_s1_time : p.val 0 < cδ s₁ 0 := by
            have hcone_δ := (cone_bound_of_deriv hs₁_pos.le
              (fun s hs => (hpert δ hδ_mem s ⟨hs.1, hs.2.trans hs₁_mem.1.2⟩).2.1)
              (fun s hs => by
                have hp := hpert δ hδ_mem s ⟨hs.1, hs.2.trans hs₁_mem.1.2⟩
                exact (hnear _ (hD_sub_δ₀ hp.1)).2.1 _ hp.2.2.1.le hp.2.2.2.le)).1
            have hcδ0_time : cδ 0 0 = x.val 0 + δ := by simp [hcδ_0, e0]
            linarith [hδ_mem.1]
          have hcδ_s1_D : cδ s₁ ∈ (D : Set (Point (d + 1))) := (hpert δ hδ_mem s₁ hs₁_mem.1).1
          have hv1_ne : Log p.val (cδ s₁) ≠ 0 := by
            intro h0
            have heq := hLog_zero p.val (hD_sub_δ₁ p.property) (cδ s₁) (hD_sub_δ₁ hcδ_s1_D) h0
            linarith [congrFun heq 0]
          have hh_s1_neg : h (cδ s₁) < 0 :=
            pairing_lt_zero_of_le_zero_ne_zero (hind _ (hD_sub_r p.property))
              (by linarith [(hnear _ (hD_sub_δ₀ p.property)).1]) hf_s1_le hh_s1_le hv1_ne
          have hf_s1_zero : f (cδ s₁) = 0 := by
            rcases hs₁_mem.2 with hfge | hhge
            · exact le_antisymm hf_s1_le hfge
            · linarith
          -- Apply Gauss Lemma at s₁!
          have hfd_s1 : HasDerivAt (fun s => f (cδ s))
              (2 * pairing (g (cδ s₁)) (geoVel p.val (Log p.val (cδ s₁)) 1) (cδ' s₁)) s₁ :=
            ((hsynge_fd p.val (hD_sub_δ₁ p.property) (cδ s₁) (hD_sub_δ₁ hcδ_s1_D)).comp_hasDerivAt
              s₁ (hpert δ hδ_mem s₁ hs₁_mem.1).2.1).congr_deriv rfl
          have hfut1 := hgeo_future p ⟨cδ s₁, hcδ_s1_D⟩ hf_s1_le hh_s1_le hv1_ne 1 ⟨zero_le_one, le_rfl⟩
          have hgp1 := hgeo p.val (hD_sub_δ₁ p.property) (cδ s₁) (hD_sub_δ₁ hcδ_s1_D)
          rw [hgp1.2.1] at hfut1
          have hV1_ne : geoVel p.val (Log p.val (cδ s₁)) 1 ≠ 0 :=
            hgp1.2.2.2.2.2.2.2 hv1_ne 1 ⟨zero_le_one, le_rfl⟩
          have hpair_neg : pairing (g (cδ s₁)) (geoVel p.val (Log p.val (cδ s₁)) 1) (cδ' s₁) < 0 :=
            pairing_neg_of_causal_timelike (hind _ (hD_sub_r hcδ_s1_D))
              (by linarith [(hnear _ (hD_sub_δ₀ hcδ_s1_D)).1])
              hfut1.1 hfut1.2.le hV1_ne
              (hpert δ hδ_mem s₁ hs₁_mem.1).2.2.1 (hpert δ hδ_mem s₁ hs₁_mem.1).2.2.2
          have hD_neg : 2 * pairing (g (cδ s₁)) (geoVel p.val (Log p.val (cδ s₁)) 1) (cδ' s₁) < 0 := by
            linarith
          obtain ⟨s_bad, hs_bad, hf_pos⟩ := neg_left_of_hasDerivAt_neg hs₁_pos hf_s1_zero hfd_s1 hD_neg
          linarith [(hlt_left s_bad hs_bad).1]
        have h1_not : (1 : ℝ) ∉ S_bad := by rw [hS_empty]; exact notMem_empty 1
        have h1_both : f (cδ 1) < 0 ∧ h (cδ 1) < 0 := by
          by_contra hbad
          push Not at hbad
          exact h1_not ⟨⟨zero_le_one, le_rfl⟩, by
            by_cases hf1 : f (cδ 1) < 0
            · exact Or.inr (hbad hf1)
            · exact Or.inl (not_lt.mp hf1)⟩
        rwa [hcδ_1] at h1_both
      -- Step C: Take limit δ → 0⁺
      have hline_y : ContinuousAt (fun δ : ℝ => y.val + (δ * Real.exp M) • e0 d) (0 : ℝ) :=
        continuousAt_const.add ((continuousAt_id.mul continuousAt_const).smul continuousAt_const)
      have hfy_lim : Tendsto (fun δ : ℝ => f (y.val + (δ * Real.exp M) • e0 d))
          (𝓝[>] (0 : ℝ)) (𝓝 (f y.val)) := by
        have hc : ContinuousAt (fun δ : ℝ => f (y.val + (δ * Real.exp M) • e0 d)) (0 : ℝ) :=
          (hf_cont.continuousAt (D.isOpen.mem_nhds y.property)).comp_of_eq hline_y (by simp)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hhy_lim : Tendsto (fun δ : ℝ => h (y.val + (δ * Real.exp M) • e0 d))
          (𝓝[>] (0 : ℝ)) (𝓝 (h y.val)) := by
        have hc : ContinuousAt (fun δ : ℝ => h (y.val + (δ * Real.exp M) • e0 d)) (0 : ℝ) :=
          (hh_cont.continuousAt (D.isOpen.mem_nhds y.property)).comp_of_eq hline_y (by simp)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact ⟨isClosed_Iic.mem_of_tendsto hfy_lim (hend_ev.mono fun _ h1 => h1.1.le),
        isClosed_Iic.mem_of_tendsto hhy_lim (hend_ev.mono fun _ h1 => h1.2.le)⟩
  -- Compactness of {z : D | J p z ∧ J z q}
  refine ⟨D, hD0, hD_conn, hD_sub_r, T, hT_vf, hT_neg, hJ_anti, ?_⟩
  intro p q
  let M_pq : ℝ := max (coneNorm p.val) (coneNorm q.val)
  have hM_lt : M_pq < 2 * ρ := max_lt p.property q.property
  let K_pts : Set (Point (d + 1)) := {x : Point (d + 1) | coneNorm x ≤ M_pq}
  have hK_closed : IsClosed K_pts := isClosed_le coneNorm_continuous continuous_const
  have hK_bdd : Bornology.IsBounded K_pts := by
    refine (Metric.isBounded_closedBall (x := (0 : Point (d + 1))) (r := M_pq)).subset ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact (norm_le_coneNorm x).trans hx
  have hK_comp : IsCompact K_pts := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_sub_D : K_pts ⊆ (D : Set (Point (d + 1))) := fun x hx => lt_of_le_of_lt hx hM_lt
  let K_D : Set D := Subtype.val ⁻¹' K_pts
  have hK_D_comp : IsCompact K_D := by
    have heq : K_pts = Subtype.val '' K_D := by
      ext x
      simp only [K_D, mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun hx => ⟨x, hK_sub_D hx, hx, rfl⟩, fun ⟨_, _, hx, hEq⟩ => hEq ▸ hx⟩
    rw [heq] at hK_comp
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr hK_comp
  have hdiam_sub : {z : D | J p z ∧ J z q} ⊆ K_D := by
    intro z ⟨hpz, hzq⟩
    exact coneNorm_le_max_of_cone (hJ_cone p z hpz).2 (hJ_cone z q hzq).2
  have hdiam_closed : IsClosed {z : D | J p z ∧ J z q} := by
    have heq : {z : D | J p z ∧ J z q} = {z : D | P_causal p z} ∩ {z : D | P_causal z q} := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hJ_imp_P p z h1, hJ_imp_P z q h2⟩,
        fun ⟨h1, h2⟩ => ⟨hP_imp_J p z h1, hP_imp_J z q h2⟩⟩
    rw [heq]
    have hLog_cont_D : Continuous (fun pq : D × D => Log pq.1.val pq.2.val) := by
      have hc1 : Continuous (fun pq : D × D => (pq.1.val, pq.2.val)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
      exact hLog_cont.comp_continuous hc1 (fun pq => ⟨hD_sub_δ₁ pq.1.property, hD_sub_δ₁ pq.2.property⟩)
    have hg_cont_D : ∀ i j, Continuous (fun z : D => g z.val i j) := fun i j =>
      (hsmooth i j).continuousOn.comp_continuous continuous_subtype_val (fun z => hD_sub_r z.property)
    have hP_cont1 : Continuous (fun z : D => pairing (g p.val) (Log p.val z.val) (Log p.val z.val)) := by
      unfold pairing
      have hL1 : Continuous (fun z : D => Log p.val z.val) :=
        hLog_cont_D.comp (continuous_const.prodMk continuous_id)
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_const.mul ((continuous_apply i).comp hL1)).mul ((continuous_apply j).comp hL1)
    have hP_cont2 : Continuous (fun z : D => pairing (g p.val) (Log p.val z.val) (e0 d)) := by
      unfold pairing
      have hL1 : Continuous (fun z : D => Log p.val z.val) :=
        hLog_cont_D.comp (continuous_const.prodMk continuous_id)
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_const.mul ((continuous_apply i).comp hL1)).mul continuous_const
    have hP_cont3 : Continuous (fun z : D => pairing (g z.val) (Log z.val q.val) (Log z.val q.val)) := by
      unfold pairing
      have hL2 : Continuous (fun z : D => Log z.val q.val) :=
        hLog_cont_D.comp (continuous_id.prodMk continuous_const)
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        ((hg_cont_D i j).mul ((continuous_apply i).comp hL2)).mul ((continuous_apply j).comp hL2)
    have hP_cont4 : Continuous (fun z : D => pairing (g z.val) (Log z.val q.val) (e0 d)) := by
      unfold pairing
      have hL2 : Continuous (fun z : D => Log z.val q.val) :=
        hLog_cont_D.comp (continuous_id.prodMk continuous_const)
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        ((hg_cont_D i j).mul ((continuous_apply i).comp hL2)).mul continuous_const
    have hcl1 : IsClosed {z : D | P_causal p z} :=
      (isClosed_le hP_cont1 continuous_const).inter (isClosed_le hP_cont2 continuous_const)
    have hcl2 : IsClosed {z : D | P_causal z q} :=
      (isClosed_le hP_cont3 continuous_const).inter (isClosed_le hP_cont4 continuous_const)
    exact hcl1.inter hcl2
  exact hK_D_comp.of_isClosed_subset hdiam_closed hdiam_sub

theorem H3_proof : OMA.R_mo_483282_R2.H3 :=
  H3_of_normalized H3_normalized

end DiamondGlobalHyperbolicity

end OMA.P_mo_483282_R2_H3

theorem OMA.solution : OMA.R_mo_483282_R2.H3 :=
  OMA.P_mo_483282_R2_H3.H3_proof
