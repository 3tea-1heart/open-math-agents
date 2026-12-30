import OMAReductions.R_Green100_green_100_variants_higman_isHyperlinear_R1
import Mathlib

/-!
Single-word separation and tensor amplification. We use the distance of a
word from its conjugate, so scalar phases disappear before taking products.
-/

open Green100 Matrix
open scoped Kronecker

namespace OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1_H3_R1

noncomputable section

private abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Word := FreeGroup (ZMod 4)
variable {n m : ℕ}

private def avg (u : U n) : ℂ := (u.val.trace) / n

private def box (u : U n) (v : U m) : U (n*m) :=
  ⟨reindex finProdFinEquiv finProdFinEquiv (u.val ⊗ₖ v.val), by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have hu : u.val * u.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.prop
    have hv : v.val * v.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp v.prop
    rw [Matrix.star_eq_conjTranspose, conjTranspose_reindex, conjTranspose_kronecker]
    let e := reindexAlgEquiv ℂ ℂ (@finProdFinEquiv n m)
    change e _ * e _ = 1
    rw [← map_mul, ← mul_kronecker_mul, hu, hv, one_kronecker_one, map_one]⟩

private def pairHom (n m : ℕ) : U n × U m →* U (n*m) where
  toFun p := box p.1 p.2
  map_one' := by
    apply Subtype.ext
    let e := reindexAlgEquiv ℂ ℂ (@finProdFinEquiv n m)
    change e ((1 : Mat n) ⊗ₖ (1 : Mat m)) = 1
    rw [one_kronecker_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    let e := reindexAlgEquiv ℂ ℂ (@finProdFinEquiv n m)
    change e ((x.1.val * y.1.val) ⊗ₖ (x.2.val * y.2.val)) =
      e (x.1.val ⊗ₖ x.2.val) * e (y.1.val ⊗ₖ y.2.val)
    rw [mul_kronecker_mul, map_mul]

private lemma avg_box (u : U n) (v : U m) : avg (box u v) = avg u * avg v := by
  have hr (A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
      (reindex finProdFinEquiv finProdFinEquiv A).trace = A.trace :=
    Equiv.sum_comp finProdFinEquiv.symm (fun i => A i i)
  unfold avg box
  dsimp only
  rw [hr, trace_kronecker, Nat.cast_mul, div_mul_div_comm]

private def energy (A : Mat n) := ∑ i, ∑ j, ‖A i j‖ ^ 2

private lemma energy_trace (A : Mat n) : energy A = (Aᴴ * A).trace.re := by
  simp only [energy, trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma center_energy (hn : 0 < n) (u : U n) (z : ℂ) :
    energy (u.val - z • (1 : Mat n)) =
      n * (1 - 2 * (star z * avg u).re + ‖z‖ ^ 2) := by
  have he : u.val.trace = avg u * n := (div_mul_cancel₀ _ (by exact_mod_cast hn.ne')).symm
  have hu : u.valᴴ * u.val = 1 := Matrix.UnitaryGroup.star_mul_self u
  rw [energy_trace, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hu, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul,
    trace_conjTranspose, he, trace_one, Fintype.card_fin]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private lemma energy_nonneg (A : Mat n) : 0 ≤ energy A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma variance (hn : 0 < n) (u : U n) :
    energy (u.val - avg u • (1 : Mat n)) = n * (1 - ‖avg u‖ ^ 2) := by
  rw [center_energy hn]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma avg_bound (hn : 0 < n) (u : U n) : ‖avg u‖ ≤ 1 := by
  have h := energy_nonneg (u.val - avg u • (1 : Mat n))
  rw [variance hn] at h
  have ht := nonneg_of_mul_nonneg_right h (show (0 : ℝ) < n by positivity)
  nlinarith

private lemma dist_sq (hn : 0 < n) (u v : U n) :
    hsDist u v ^ 2 = 2 - 2 * (avg (v⁻¹ * u)).re := by
  have hv : v.val * v.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp v.prop
  have hv' : v.valᴴ * v.val = 1 := Matrix.UnitaryGroup.star_mul_self v
  have h (A : Mat n) : energy A = energy (v.valᴴ * A) := by
    rw [energy_trace, energy_trace, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc v.val, hv, Matrix.one_mul]
  change Real.sqrt (energy (u.val - v.val) / n) ^ 2 = _
  rw [Real.sq_sqrt (div_nonneg (energy_nonneg _) (Nat.cast_nonneg _)), h, Matrix.mul_sub, hv']
  have he := center_energy hn (v⁻¹ * u) 1
  rw [one_smul, star_one, one_mul, norm_one] at he
  change energy ((v⁻¹ * u).val - 1) / n = _
  rw [he, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]
  ring

private lemma energy_diff (A B : Mat n) :
    energy (A - B) ≤ 2 * energy A + 2 * energy B := by
  unfold energy
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.sub_apply]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := norm_sub_le (A i j) (B i j)
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖), norm_nonneg (A i j - B i j)]

private lemma avg_conj (u g : U n) : avg (g * u * g⁻¹) = avg u := by
  unfold avg
  change (g.val * u.val * (g⁻¹).val).trace / n = _
  have h : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  rw [trace_mul_cycle, h, Matrix.one_mul]

private lemma conjugate_gap (hn : 0 < n) (u g : U n) :
    hsDist u (g * u * g⁻¹) ^ 2 ≤ 4 * (1 - ‖avg u‖ ^ 2) := by
  let v := g * u * g⁻¹
  have hv : avg v = avg u := avg_conj u g
  let B := avg u • (1 : Mat n)
  have h := energy_diff (u.val - B) (v.val - B)
  rw [sub_sub_sub_cancel_right, show energy (u.val - B) = _ from variance hn u,
    show energy (v.val - B) = n * (1 - ‖avg u‖ ^ 2) by
      simpa only [hv] using variance hn v] at h
  change Real.sqrt (energy (u.val - v.val) / n) ^ 2 ≤ _
  rw [Real.sq_sqrt (div_nonneg (energy_nonneg _) (Nat.cast_nonneg _)),
    div_le_iff₀ (by positivity : (0 : ℝ) < n)]
  linarith

private def rel (i : ZMod 4) : Word :=
  (FreeGroup.of i ^ 2)⁻¹ * ((FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1))

private def close (ρ : Word →* U n) (ε : ℝ) : Prop :=
  ∀ i, ‖avg (ρ (rel i)) - 1‖ < ε

private def combine (ρ : Word →* U n) (σ : Word →* U m) : Word →* U (n*m) :=
  (pairHom n m).comp (ρ.prod σ)

private lemma combine_avg (ρ : Word →* U n) (σ : Word →* U m) (w : Word) :
    avg (combine ρ σ w) = avg (ρ w) * avg (σ w) := avg_box _ _

private lemma close_combine (hn : 0 < n) {ρ : Word →* U n} {σ : Word →* U m} {ε : ℝ}
    (hρ : close ρ (ε/2)) (hσ : close σ (ε/2)) : close (combine ρ σ) ε := by
  intro i
  rw [combine_avg]
  let x := avg (ρ (rel i))
  let y := avg (σ (rel i))
  calc
    ‖x*y - 1‖ = ‖x*(y-1) + (x-1)‖ := by ring_nf
    _ ≤ ‖x*(y-1)‖ + ‖x-1‖ := norm_add_le _ _
    _ ≤ ‖y-1‖ + ‖x-1‖ := by
      rw [norm_mul]
      exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) (avg_bound hn _)) _
    _ < ε := by linarith [show ‖x-1‖ < ε/2 from hρ i, show ‖y-1‖ < ε/2 from hσ i]

private def project : Word →* HigmanGroup := PresentedGroup.mk _
private def a : Word := FreeGroup.of 0

/-- Every nonidentity class has a conjugate outside the centralizer of
the first generator. Equivalently this centralizer has trivial normal core. -/
def H1 : Prop :=
  let π : FreeGroup (ZMod 4) →* HigmanGroup := PresentedGroup.mk _
  ∀ w : FreeGroup (ZMod 4), π w ≠ 1 →
    ∃ t : FreeGroup (ZMod 4), ¬ Commute (π (FreeGroup.of 0)) (π (t * w * t⁻¹))

/-- For just one word not commuting with the first generator, separate it
from its conjugate by that generator. The gap can depend on the word. -/
def H2 : Prop :=
  let π : FreeGroup (ZMod 4) →* HigmanGroup := PresentedGroup.mk _
  let b : FreeGroup (ZMod 4) := FreeGroup.of 0
  let r := fun i : ZMod 4 =>
    (FreeGroup.of i ^ 2)⁻¹ * ((FreeGroup.of (i+1))⁻¹ * FreeGroup.of i * FreeGroup.of (i+1))
  ∀ w : FreeGroup (ZMod 4), ¬ Commute (π b) (π w) →
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (ρ : FreeGroup (ZMod 4) →* Matrix.unitaryGroup (Fin n) ℂ),
        0 < n ∧ (∀ i, ‖(ρ (r i)).val.trace / (n : ℂ) - 1‖ < ε) ∧
        c ≤ hsDist (ρ w) (ρ b * ρ w * (ρ b)⁻¹)

theorem shrink (h₁ : H1) (h₂ : H2) (w : Word) (hw : project w ≠ 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (ρ : Word →* U n), 0 < n ∧ close ρ ε ∧ ‖avg (ρ w)‖ ≤ q := by
  obtain ⟨t, ht⟩ := h₁ w hw
  let v := t * w * t⁻¹
  obtain ⟨c, hc, h⟩ := h₂ v ht
  refine ⟨max 0 (1 - c^2 / 8), le_max_left _ _, max_lt zero_lt_one
    (by nlinarith [sq_pos_of_pos hc]), ?_⟩
  intro ε hε
  obtain ⟨n, ρ, hn, hρ, hd⟩ := h ε hε
  change c ≤ hsDist (ρ v) (ρ a * ρ v * (ρ a)⁻¹) at hd
  refine ⟨n, ρ, hn, hρ, le_max_of_le_right ?_⟩
  have hsq := (pow_le_pow_left₀ hc.le hd 2).trans (conjugate_gap hn (ρ v) (ρ a))
  have he : avg (ρ v) = avg (ρ w) := by
    unfold v
    rw [map_mul, map_mul, map_inv, avg_conj]
  rw [he] at hsq
  nlinarith [sq_nonneg (1 - ‖avg (ρ w)‖)]

private lemma trivial_close {ε : ℝ} (hε : 0 < ε) : close (1 : Word →* U 1) ε := by
  intro i
  change ‖(1 : Mat 1).trace / ((1 : ℕ) : ℂ) - 1‖ < ε
  simpa [trace_one] using hε

private lemma amplify (w : Word) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (ρ : Word →* U n), 0 < n ∧ close ρ ε ∧ ‖avg (ρ w)‖ ≤ q)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ρ : Word →* U n), 0 < n ∧ close ρ ε ∧ ‖avg (ρ w)‖ ≤ q ^ k := by
  induction k generalizing ε with
  | zero =>
    rw [pow_zero]
    exact ⟨1, 1, one_pos, trivial_close hε, avg_bound one_pos _⟩
  | succ k ih =>
    obtain ⟨n, ρ, hn, hρ, hr⟩ := ih (ε/2) (half_pos hε)
    obtain ⟨m, σ, hm, hσ, hs⟩ := h (ε/2) (half_pos hε)
    refine ⟨n*m, combine ρ σ, Nat.mul_pos hn hm, close_combine hn hρ hσ, ?_⟩
    rw [combine_avg, norm_mul, pow_succ]
    exact mul_le_mul hr hs (norm_nonneg _) (pow_nonneg hq _)

private lemma simultaneous (h₁ : H1) (h₂ : H2) (S : Finset Word)
    (hS : ∀ w ∈ S, project w ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ρ : Word →* U n), 0 < n ∧ close ρ ε ∧ ∀ w ∈ S, ‖avg (ρ w)‖ ≤ 1/2 := by
  classical
  induction S using Finset.induction_on generalizing ε with
  | empty => exact ⟨1, 1, one_pos, trivial_close hε, by simp⟩
  | @insert w S _ ih =>
    obtain ⟨q, hq, hlt, h⟩ := shrink h₁ h₂ w (hS w (Finset.mem_insert_self _ _))
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1/2 by norm_num) hlt
    obtain ⟨n, ρ, hn, hρ, hr⟩ := amplify w q hq h k (ε/2) (half_pos hε)
    obtain ⟨m, σ, hm, hσ, hs⟩ :=
      ih (fun x hx => hS x (Finset.mem_insert_of_mem hx)) (ε/2) (half_pos hε)
    refine ⟨n*m, combine ρ σ, Nat.mul_pos hn hm, close_combine hn hρ hσ, ?_⟩
    intro x hx
    rw [combine_avg, norm_mul]
    rcases Finset.mem_insert.mp hx with rfl | ht
    · exact (mul_le_of_le_one_right (norm_nonneg _) (avg_bound hm _)).trans (hr.trans hk.le)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (avg_bound hn _)).trans (hs x ht)

private lemma relation_bound (hn : 0 < n) {ρ : Word →* U n} {δ : ℝ} (hδ : 0 < δ)
    (hρ : close ρ (δ^2 / 2)) (i : ZMod 4) :
    hsDist ((ρ (FreeGroup.of (i+1)))⁻¹ * ρ (FreeGroup.of i) * ρ (FreeGroup.of (i+1)))
      (ρ (FreeGroup.of i) ^ 2) < δ := by
  have h : (1 - avg (ρ (rel i))).re < δ^2 / 2 := by
    apply lt_of_le_of_lt (Complex.re_le_norm _)
    rw [norm_sub_rev]
    exact hρ i
  rw [Complex.sub_re, Complex.one_re] at h
  simp only [rel, map_mul, map_inv, map_pow] at h
  by_contra! hle
  have hsq := pow_le_pow_left₀ hδ.le hle 2
  rw [dist_sq hn] at hsq
  linarith

private lemma separation_bound (hn : 0 < n) (u : U n) (hu : ‖avg u‖ ≤ 1/2) :
    1/4 ≤ hsDist u 1 := by
  have h := dist_sq hn u 1
  rw [inv_one, one_mul] at h
  have hpos : 0 ≤ hsDist u 1 := Real.sqrt_nonneg _
  nlinarith [Complex.re_le_norm (avg u)]

theorem main : H1 → H2 → OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1.H3 := by
  intro h₁ h₂ S δ hδ hS
  obtain ⟨n, ρ, hn, hρ, hs⟩ := simultaneous h₁ h₂ S hS (δ^2 / 2) (by positivity)
  refine ⟨n, fun i => ρ (FreeGroup.of i), relation_bound hn hδ hρ, ?_⟩
  intro w hw
  rw [← FreeGroup.lift_unique ρ (f := fun i => ρ (FreeGroup.of i)) (fun _ => rfl)]
  exact separation_bound hn _ (hs w hw)

end

end OMA.R_Green100_green_100_variants_higman_isHyperlinear_R1_H3_R1
