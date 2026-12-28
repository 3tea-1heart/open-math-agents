import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
/-!
# Exact single physical six-cell shape
Credit: @nlhoahiep (problem), merged reduction authors, @yhay81
(earlier four-cell analytic and sparse determinant method, actual public
proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569), @damred (this proof).

The literal registered physical shape is reindexed by its bipartite graph,
with an explicit spanning
tree gauge and six independent chord phases. The adaptive factored sparse Laurent
determinant and exact integer cosine-gap compensation prove zero-flux
dominance, followed by the Coulson integral comparison of true energies.
-/

section

/-! Coulson integral theorem adapted from @yhay81's public four-cell proof
fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive

open scoped BigOperators
open MeasureTheory Filter Topology

lemma coulson_integrable_and_eq (r : ℝ) :
    IntegrableOn (fun t : ℝ => Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.log (1 + t ^ 2 * r ^ 2) / t ^ 2 = Real.pi * |r| := by
  by_cases hr : r = 0
  · subst hr; simp
  set a : ℝ := |r|
  have ha : 0 < a := abs_pos.mpr hr
  have hsq_eq : r ^ 2 = a ^ 2 := (sq_abs r).symm
  simp_rw [hsq_eq]
  let g : ℝ → ℝ := fun t => if t = 0 then 0 else -Real.log (1 + t ^ 2 * a ^ 2) / t + 2 * a * Real.arctan (a * t)
  let g' : ℝ → ℝ := fun t => Real.log (1 + t ^ 2 * a ^ 2) / t ^ 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
    have hd_inner : HasDerivAt (fun x : ℝ => 1 + x ^ 2 * a ^ 2) (2 * t * a ^ 2) t := by
      have h := ((hasDerivAt_pow 2 t).mul_const (a ^ 2)).const_add 1
      simpa [mul_assoc] using h
    have hd_log : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2)) (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2))) t :=
      (hd_inner.log hpos.ne').neg
    have hd_q : HasDerivAt (fun x : ℝ => -Real.log (1 + x ^ 2 * a ^ 2) / x)
        ((-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2) t :=
      hd_log.div (hasDerivAt_id t) ht0
    have hd_at : HasDerivAt (fun x : ℝ => 2 * a * Real.arctan (a * x))
        (2 * a * (1 / (1 + (a * t) ^ 2) * a)) t := by
      have h := ((Real.hasDerivAt_arctan (a * t)).comp t ((hasDerivAt_id t).const_mul a)).const_mul (2 * a)
      simpa [mul_assoc] using h
    have hsum := hd_q.add hd_at
    have hval : (-(2 * t * a ^ 2 / (1 + t ^ 2 * a ^ 2)) * t - (-Real.log (1 + t ^ 2 * a ^ 2)) * 1) / t ^ 2 +
        2 * a * (1 / (1 + (a * t) ^ 2) * a) = g' t := by
      dsimp only [g']
      have hden : 1 + t ^ 2 * a ^ 2 ≠ 0 := hpos.ne'
      have hden' : 1 + (a * t) ^ 2 ≠ 0 := by nlinarith
      field_simp; ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
      simp [g, ne_of_gt (show 0 < x from hx)])
  have hg'_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    apply div_nonneg
    · exact Real.log_nonneg (by nlinarith)
    · positivity
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun x : ℝ => a ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_id.const_mul (a ^ 2)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      have hl1 : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      have hl2 : Real.log (1 + t ^ 2 * a ^ 2) ≤ t ^ 2 * a ^ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t ^ 2 * a ^ 2)]
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)]
      rw [neg_div, neg_neg, div_le_iff₀ ht_pos]
      nlinarith
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => 2 * a * Real.arctan (a * t)) :=
        continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
      simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))
    have hsum : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      have h0 := h1.add h2
      rw [zero_add] at h0
      exact h0.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [g, ne_of_gt (show 0 < t from ht)])
    rw [show Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 by ext x; simp [le_iff_lt_or_eq, eq_comm],
      nhdsWithin_union, tendsto_sup]
    refine ⟨?_, hsum⟩; rw [nhdsWithin_singleton]; simpa [g] using tendsto_pure_nhds g 0
  have htop : Tendsto g atTop (𝓝 (Real.pi * a)) := by
    have h1 : Tendsto (fun t : ℝ => -Real.log (1 + t ^ 2 * a ^ 2) / t) atTop (𝓝 0) := by
      have hlo : Tendsto (fun u : ℝ => Real.log u / u ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      refine squeeze_zero_norm' ?_ (by
        have hcomp : Tendsto (fun t : ℝ => Real.log (1 + t ^ 2 * a ^ 2) / (1 + t ^ 2 * a ^ 2) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
          hlo.comp (by
            have : Tendsto (fun t : ℝ => t ^ 2 * a ^ 2) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const (by positivity)
            exact Filter.tendsto_atTop_add_const_left _ 1 this)
        simpa using hcomp.const_mul (a + 1))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      have h1pos : 0 < 1 + t ^ 2 * a ^ 2 := by positivity
      have hl : 0 ≤ Real.log (1 + t ^ 2 * a ^ 2) := Real.log_nonneg (by nlinarith)
      rw [Real.norm_eq_abs, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le),
        neg_div, neg_neg]
      have hsq : (1 + t ^ 2 * a ^ 2) ^ (2⁻¹ : ℝ) = Real.sqrt (1 + t ^ 2 * a ^ 2) := by
        rw [← one_div, ← Real.sqrt_eq_rpow]
      rw [hsq, mul_div_assoc', div_le_div_iff₀ ht_pos (Real.sqrt_pos.mpr h1pos)]
      have hrt : Real.sqrt (1 + t ^ 2 * a ^ 2) ≤ (a + 1) * t := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      exact (mul_le_mul_of_nonneg_left hrt hl).trans_eq (by ring)
    have h2 : Tendsto (fun t : ℝ => 2 * a * Real.arctan (a * t)) atTop (𝓝 (Real.pi * a)) := by
      have ht : Tendsto (fun t : ℝ => Real.arctan (a * t)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.const_mul_atTop ha)
      have := ht.const_mul (2 * a)
      convert this using 1; ring
    have hsum := h1.add h2
    rw [zero_add] at hsum
    exact hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [g, ne_of_gt ht])
  constructor
  · exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hg'_nonneg htop
  · have := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hg'_nonneg htop
    simpa [g] using this

end Astra2.BenzenoidFive
end

section

/-! Generic Gram determinant energy comparison adapted from @yhay81's actual
public four-cell proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

noncomputable def spectralAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map fun z => ‖z‖).sum

lemma spectralAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : spectralAbs B = spectralAbs A := by
  unfold spectralAbs
  rw [← h, Matrix.charpoly_reindex]

lemma spectralAbs_eq_sum_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectralAbs A = ∑ i : ι, |hA.eigenvalues i| := by
  unfold spectralAbs
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Complex.norm_real, Real.norm_eq_abs]

lemma det_one_add_sq_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (1 + ((t ^ 2 : ℝ) : ℂ) • (A * A)).det = ∏ i : ι, ((1 + t ^ 2 * (hA.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := star U
  let ev : ι → ℝ := hA.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : V * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hA.spectral_theorem
  have hsq : A * A = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
    calc A * A
        = (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * V) := by
            nth_rw 1 [hspec]; nth_rw 1 [hspec]
      _ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * (V * U) * Matrix.diagonal (fun i => (ev i : ℂ)) * V := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (ev i : ℂ)) * Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext i; ring
  have hM : (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (A * A) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * V := by rw [Matrix.mul_one, hUV]
    rw [hsq]
    calc (1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • (U * Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ)) * V)
        = U * (1 : Matrix ι ι ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← h1, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix ι ι ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => ((ev i) ^ 2 : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * (ev i) ^ 2 : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hij]
  rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
    Matrix.det_diagonal]

lemma det_one_add_mul_conj_re_ge_one {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) (t : ℝ) :
    1 ≤ ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ∧
    ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.im = 0 := by
  have hH : (B * Bᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
  let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
  let V : Matrix (Fin m) (Fin m) ℂ := star U
  let ev : Fin m → ℝ := hH.eigenvalues
  have hUV : U * V = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : B * Bᴴ = U * Matrix.diagonal (fun i => (ev i : ℂ)) * V := hH.spectral_theorem
  have hM : (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ) =
      U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V := by rw [Matrix.mul_one, hUV]
    calc (1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)
        = U * (1 : Matrix (Fin m) (Fin m) ℂ) * V + U * (((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← h1, hspec, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • Matrix.diagonal (fun i => (ev i : ℂ))) * V := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i => ((1 + t ^ 2 * ev i : ℝ) : ℂ)) * V := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hij]
  have hdet : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det =
      ((∏ i : Fin m, (1 + t ^ 2 * ev i) : ℝ) : ℂ) := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUV, Matrix.det_one, one_mul,
      Matrix.det_diagonal]
    push_cast; rfl
  rw [hdet, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  exact Finset.one_le_prod fun i _ => by
    have := Matrix.eigenvalues_self_mul_conjTranspose_nonneg B i
    nlinarith [sq_nonneg t]

lemma spectralAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    spectralAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    spectralAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) := by
  let H₁ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  let H₂ := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
  have hh₁ : H₁.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₁, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hh₂ : H₂.IsHermitian := by
    ext x y; rcases x with i | j <;> rcases y with k | l <;>
      simp [H₂, Matrix.conjTranspose_apply, Matrix.fromBlocks]
  have hlog_eq : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian) (t : ℝ),
      2 * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re =
      ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
    intro B hh t
    set H := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B Bᴴ (0 : Matrix (Fin n) (Fin n) ℂ)
    have hsq : H * H = Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) := by
      simp [H, Matrix.fromBlocks_multiply]
    have h1 := det_one_add_sq_hermitian hh t
    have h2 : (1 + ((t ^ 2 : ℝ) : ℂ) • (H * H)).det =
        ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2 := by
      rw [hsq]
      have hblk : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ) +
          ((t ^ 2 : ℝ) : ℂ) • Matrix.fromBlocks (B * Bᴴ) 0 0 (Bᴴ * B) =
          Matrix.fromBlocks (1 + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)) 0 0 (1 + ((t ^ 2 : ℝ) : ℂ) • (Bᴴ * B)) := by
        ext x y; rcases x with i | j <;> rcases y with k | l <;> simp [Matrix.fromBlocks, Matrix.one_apply]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂]
      have hcomm := Matrix.det_one_add_mul_comm (((t ^ 2 : ℝ) : ℂ) • Bᴴ) B
      rw [Matrix.smul_mul, Matrix.mul_smul] at hcomm
      rw [hcomm]; exact (sq _).symm
    have hre := det_one_add_mul_conj_re_ge_one B t
    have hd_eq : ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2 =
        ∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) := by
      have hc : (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det ^ 2).re =
          (∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ)).re := by
        rw [← h2, h1]
      have hcast : ∏ i : Fin m ⊕ Fin n, ((1 + t ^ 2 * (hh.eigenvalues i) ^ 2 : ℝ) : ℂ) =
          ((∏ i : Fin m ⊕ Fin n, (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re] at hc
      rw [sq, Complex.mul_re, hre.2, mul_zero, sub_zero] at hc
      rwa [sq]
    rw [show (2 : ℝ) * Real.log ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re = Real.log (((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B * Bᴴ)).det.re ^ 2) by rw [Real.log_pow]; norm_num, hd_eq, Real.log_prod]
    intro i _; positivity
  have hint_eq' : ∀ (B : Matrix (Fin m) (Fin n) ℂ) (hh : (Matrix.fromBlocks 0 B Bᴴ 0).IsHermitian),
      IntegrableOn (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2 =
      Real.pi * spectralAbs (Matrix.fromBlocks 0 B Bᴴ 0) := by
    intro B hh
    have heq : (fun t : ℝ => (∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2)) / t ^ 2) =
        fun t : ℝ => ∑ i : Fin m ⊕ Fin n, Real.log (1 + t ^ 2 * (hh.eigenvalues i) ^ 2) / t ^ 2 := by
      funext t; exact Finset.sum_div _ _ _
    rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).1, ?_⟩
    rw [spectralAbs_eq_sum_abs_eigenvalues hh, Finset.mul_sum, integral_finset_sum]
    · refine Finset.sum_congr rfl fun i _ => (coulson_integrable_and_eq (hh.eigenvalues i)).2
    · intro i _; exact (coulson_integrable_and_eq (hh.eigenvalues i)).1
  have h1 := hint_eq' B₁ hh₁
  have h2 := hint_eq' B₂ hh₂
  have hle : Real.pi * spectralAbs H₁ ≤ Real.pi * spectralAbs H₂ := by
    rw [← h1.2, ← h2.2]
    refine setIntegral_mono_on h1.1 h2.1 measurableSet_Ioi fun t ht => ?_
    rw [← hlog_eq B₁ hh₁ t, ← hlog_eq B₂ hh₂ t]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.log_le_log (by linarith [(det_one_add_mul_conj_re_ge_one B₁ t).1]) (hdet t ht)
  exact le_of_mul_le_mul_left hle Real.pi_pos

end Astra2.BenzenoidFive
end

section

/-! Adapted analytic and symmetry proof from @yhay81's actual public four-cell
proof fd23e019309a3c76add4d9cdb9d6c917a3dc7569, with original credit. -/
namespace Astra2.BenzenoidFive

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology

local instance instDecIsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance


lemma traceAbs_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (h : Matrix.reindex e.symm e.symm B = A) : traceAbs B = traceAbs A :=
  spectralAbs_reindex_eq e h

lemma traceAbs_bipartite_le_of_det_le {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ)
    (hdet : ∀ t : ℝ, 0 < t →
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₁ * B₁ᴴ)).det.re ≤
      ((1 : Matrix (Fin m) (Fin m) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B₂ * B₂ᴴ)).det.re) :
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₁ B₁ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) ≤
    traceAbs (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) B₂ B₂ᴴ (0 : Matrix (Fin n) (Fin n) ℂ)) :=
  spectralAbs_bipartite_le_of_det_le B₁ B₂ hdet

def transCell (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.1 + dx, c.2 + dy)
  invFun c := (c.1 - dx, c.2 - dy)
  left_inv c := by ext <;> simp
  right_inv c := by ext <;> simp

def transVert (dx dy : ℤ) : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; simp
  right_inv v := by rcases v with ⟨a, b, s⟩; simp

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp; ring
  right_inv c := by rcases c with ⟨a, b⟩; simp; ring

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> ring

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_trans (dx dy : ℤ) (u : ℤ × ℤ × Bool) :
    cellsOf (transVert dx dy u) = (cellsOf u).image (transCell dx dy) := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, transVert, transCell] <;> omega

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma mem_corners_iff (c : ℤ × ℤ) (u : ℤ × ℤ × Bool) :
    u ∈ corners c ↔ c ∈ cellsOf u := by
  rcases c with ⟨a, b⟩; rcases u with ⟨x, y, s⟩
  cases s <;> simp [corners, cellsOf] <;> omega

lemma traceAbs_perm_eq (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    traceAbs (hamiltonian (H.image fC) (fun x y => θ (fV.symm x) (fV.symm y))) =
    traceAbs (hamiltonian H θ) := by
  have hmem : ∀ u, u ∈ verts H ↔ fV u ∈ verts (H.image fC) := by
    intro u
    simp only [verts, Finset.mem_biUnion, Finset.mem_image, mem_corners_iff]
    constructor
    · rintro ⟨c, hc, hcu⟩
      exact ⟨fC c, ⟨c, hc, rfl⟩, by rw [hcells u]; exact Finset.mem_image_of_mem fC hcu⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, hcu⟩
      rw [hcells u] at hcu
      rcases Finset.mem_image.mp hcu with ⟨c', hc', heq⟩
      exact ⟨c, hc, by rwa [fC.injective heq] at hc'⟩
  let e : verts H ≃ verts (H.image fC) := {
    toFun u := ⟨fV u.1, (hmem u.1).mp u.2⟩
    invFun v := ⟨fV.symm v.1, (hmem (fV.symm v.1)).mpr (by simp [v.2])⟩
    left_inv u := Subtype.ext (by simp)
    right_inv v := Subtype.ext (by simp)
  }
  have hedge : ∀ u v, IsEdge (H.image fC) (fV u) (fV v) ↔ IsEdge H u v := by
    intro u v
    have hinter : (cellsOf u).image fC ∩ (cellsOf v).image fC = (cellsOf u ∩ cellsOf v).image fC := by
      ext d; simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩; exact ⟨a, ⟨ha, by rwa [fC.injective hab] at hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    simp only [IsEdge, fV.injective.ne_iff, hcells u, hcells v, hinter,
      Finset.card_image_of_injective _ fC.injective]
    constructor
    · rintro ⟨hne, hcard, d, hd, hH⟩
      rcases Finset.mem_image.mp hd with ⟨c, hc, rfl⟩
      rcases Finset.mem_image.mp hH with ⟨c', hc', heq⟩
      exact ⟨hne, hcard, c, hc, by rwa [fC.injective heq] at hc'⟩
    · rintro ⟨hne, hcard, c, hc, hH⟩
      exact ⟨hne, hcard, fC c, Finset.mem_image_of_mem fC hc, Finset.mem_image_of_mem fC hH⟩
  apply traceAbs_reindex_eq e
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, hamiltonian]
  have h1 : IsEdge (H.image fC) (fV u.1) (fV v.1) ↔ IsEdge H u.1 v.1 := hedge u.1 v.1
  by_cases he : IsEdge H u.1 v.1
  · simp [h1.mpr he, he]
  · simp [mt h1.mp he, he]

lemma cellAdj_of_perm (fC : Equiv.Perm (ℤ × ℤ))
    (hadj : ∀ c d, cellAdj (fC c) (fC d) ↔ cellAdj c d)
    (H : Finset (ℤ × ℤ)) (hconn : (cellGraph.induce (H : Set (ℤ × ℤ))).Connected) :
    (cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Connected := by
  have heq : ∀ x y : ℤ × ℤ, cellGraph.Adj (fC x) (fC y) ↔ cellGraph.Adj x y := by
    intro x y
    simp only [cellGraph, SimpleGraph.fromRel_adj, fC.injective.ne_iff, hadj]
  let e : ((H : Set (ℤ × ℤ))) ≃ ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toFun x := ⟨fC x.1, by simp [x.2]⟩
    invFun y := ⟨fC.symm y.1, by
      have hy := y.2
      simp only [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨c, hc, heq'⟩
      have : fC.symm y.1 = c := by rw [← heq', Equiv.symm_apply_apply]
      simpa [this] using hc⟩
    left_inv x := Subtype.ext (by simp)
    right_inv y := Subtype.ext (by simp)
  }
  let gIso : cellGraph.induce (H : Set (ℤ × ℤ)) ≃g cellGraph.induce ((H.image fC : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := {
    toEquiv := e
    map_rel_iff' := by intro x y; exact heq x.1 y.1
  }
  exact hconn.map gIso.toHom gIso.surjective

lemma bound_of_perm (fC : Equiv.Perm (ℤ × ℤ)) (fV : Equiv.Perm (ℤ × ℤ × Bool))
    (hcells : ∀ u, cellsOf (fV u) = (cellsOf u).image fC)
    (H : Finset (ℤ × ℤ))
    (hbound : ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ, (∀ u v, θ' v u = -θ' u v) →
      traceAbs (hamiltonian (H.image fC) θ') ≤ traceAbs (hamiltonian (H.image fC) fun _ _ => 0))
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _ => 0) := by
  rw [← traceAbs_perm_eq fC fV hcells H θ, ← traceAbs_perm_eq fC fV hcells H (fun _ _ => 0)]
  exact hbound (fun x y => θ (fV.symm x) (fV.symm y)) (fun x y => hskew _ _)

lemma cellAdj_trans (dx dy : ℤ) (c d : ℤ × ℤ) : cellAdj (transCell dx dy c) (transCell dx dy d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  have hsub : (x + dx - (a + dx), y + dy - (b + dy)) = (x - a, y - b) := by ext <;> ring
  simp only [cellAdj, transCell, Equiv.coe_fn_mk, Prod.mk_sub_mk, hsub]

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega



end Astra2.BenzenoidFive
end

section

/- Exact computational Laurent kernel, separated from its real/complex
analytical evaluation proof solely to verify actual integer certificates
under narrow genuine imports. -/
namespace Astra2.BenzenoidSix

abbrev Exp6 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp6)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp6)
  deriving DecidableEq

def addVec (a b : Exp6) : Exp6 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)

def negVec (a : Exp6) : Exp6 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2.1, -a.2.2.2.2.2)

def ltVec (a b : Exp6) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else if a.2.2.2.2.1 != b.2.2.2.2.1 then a.2.2.2.2.1 < b.2.2.2.2.1
  else a.2.2.2.2.2 < b.2.2.2.2.2

def insertLP (c : ℤ) (v : Exp6) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

/-- Linear merge of two sorted sparse exact rows. Fuel also makes the
operation structurally recursive on raw integer data. Even for unsorted
inputs the fallback is an exact sum, so semantic correctness is general. -/
def mergeLPFuel : ℕ → LPoly → LPoly → LPoly
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(c,v)::p,(d,w)::q =>
    if v == w then
      let t := mergeLPFuel n p q
      if c+d == 0 then t else (c+d,v)::t
    else if ltVec v w then (c,v)::mergeLPFuel n p ((d,w)::q)
    else (d,w)::mergeLPFuel n ((c,v)::p) q

def addLP (p q : LPoly) : LPoly := mergeLPFuel (p.length+q.length) p q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

/-- Linear degree merge, with linear sparse-row merge on equal degrees. -/
def mergeUPFuel : ℕ → UPoly → UPoly → UPoly
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(k,p)::ps,(l,q)::qs =>
    if k == l then
      let s := addLP p q
      let t := mergeUPFuel n ps qs
      if s.isEmpty then t else (k,s)::t
    else if k<l then (k,p)::mergeUPFuel n ps ((l,q)::qs)
    else (l,q)::mergeUPFuel n ((k,p)::ps) qs

def addUP (p q : UPoly) : UPoly := mergeUPFuel (p.length+q.length) p q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp6) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0,0,0,0,0,0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0,0,0,0,0,0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows


end Astra2.BenzenoidSix
end

section

/-! Sparse determinant engine adapted to six phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidSix
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

def dotVec (v : Exp6) (φ : Fin 6 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2.1 : ℝ) * φ 4 + (v.2.2.2.2.2 : ℝ) * φ 5

noncomputable def evalLP (φ : Fin 6 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 6 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 6 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 6 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp6) (φ : Fin 6 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp6) (φ : Fin 6 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 6 → ℝ) : dotVec (0,0,0,0,0,0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 6 → ℝ) (c : ℤ) (v : Exp6) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_append_fast (φ : Fin 6 → ℝ) (p q : LPoly) :
    evalLP φ (p++q) = evalLP φ p+evalLP φ q := by
  induction p with
  | nil => simp [evalLP]
  | cons a p ih => rcases a with ⟨c,v⟩; simp [evalLP,ih]; ring

lemma evalLP_mergeLPFuel (φ : Fin 6 → ℝ) (n : ℕ) (p q : LPoly) :
    evalLP φ (mergeLPFuel n p q)=evalLP φ p+evalLP φ q := by
  induction n generalizing p q with
  | zero => exact evalLP_append_fast φ p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeLPFuel,evalLP]
    | cons a p =>
      cases q with
      | nil => simp [mergeLPFuel,evalLP]
      | cons b q =>
        rcases a with ⟨c,v⟩;rcases b with ⟨d,w⟩
        by_cases hv : v=w
        · subst w
          by_cases h : c+d=0
          · simp [mergeLPFuel,h,evalLP,ih]
            have hz : (c:ℂ)+(d:ℂ)=0 := by exact_mod_cast h
            linear_combination -hz*Complex.exp (Complex.I*(dotVec v φ:ℝ))
          · simp [mergeLPFuel,h,evalLP,ih];push_cast;ring
        · by_cases hlt : ltVec v w=true
          · simp [mergeLPFuel,hv,hlt,ih,evalLP];ring
          · simp [mergeLPFuel,hv,hlt,ih,evalLP];ring

lemma evalLP_addLP (φ : Fin 6 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q :=
  evalLP_mergeLPFuel φ _ p q

lemma evalUP_insertUP (φ : Fin 6 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_append_fast (φ : Fin 6 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (p++q)=evalUP φ u p+evalUP φ u q := by
  induction p with
  | nil => simp [evalUP]
  | cons a p ih => rcases a with ⟨k,lp⟩; simp [evalUP,ih];ring

lemma evalUP_mergeUPFuel (φ : Fin 6 → ℝ) (u : ℂ) (n : ℕ) (p q : UPoly) :
    evalUP φ u (mergeUPFuel n p q)=evalUP φ u p+evalUP φ u q := by
  induction n generalizing p q with
  | zero => exact evalUP_append_fast φ u p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeUPFuel,evalUP]
    | cons a p =>
      cases q with
      | nil => simp [mergeUPFuel,evalUP]
      | cons b q =>
        rcases a with ⟨k,lp⟩;rcases b with ⟨l,lq⟩
        by_cases hk : k=l
        · subst l
          cases hs : addLP lp lq with
          | nil =>
            have h0 : evalLP φ lp+evalLP φ lq=0 := by rw [←evalLP_addLP,hs];rfl
            simp [mergeUPFuel,hs,evalUP,ih]
            linear_combination -u^k*h0
          | cons a t =>
            have h0 : evalLP φ (a::t)=evalLP φ lp+evalLP φ lq := by rw [←hs,evalLP_addLP]
            simp [mergeUPFuel,hs,evalUP,ih,h0];ring
        · by_cases hlt : k<l
          · simp [mergeUPFuel,hk,hlt,evalUP,ih];ring
          · simp [mergeUPFuel,hk,hlt,evalUP,ih];ring

lemma evalUP_addUP (φ : Fin 6 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q :=
  evalUP_mergeUPFuel φ u _ p q

lemma evalLP_neg (φ : Fin 6 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 6 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 6 → ℝ) (sc : ℤ) (e : Exp6) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 6 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp6) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

lemma evalUP_mulEntry (φ : Fin 6 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 6 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 6 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 6 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 6 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 6 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 6 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 6 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 6 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix

def zeroVec : Exp6 := (0,0,0,0,0,0)

def gapCanon (v : Exp6) : Exp6 :=
  if ltVec v zeroVec then negVec v else v

def normGapSlow : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapSlow tl else insertLP c (gapCanon v) (normGapSlow tl)

/-- Balanced normalization of the actual cosine gap rows, with a
semantically exact structural fallback. Each leaf canonicalizes its true
phase, and linear merge combines distinct coefficient supports. -/
def normGapFuel : ℕ → LPoly → LPoly
  | 0,p => normGapSlow p
  | _+1,[] => []
  | _+1,[(c,v)] => if v=zeroVec ∨ c=0 then [] else [(c,gapCanon v)]
  | n+1,a::b::tl =>
    let p := a::b::tl
    let k := p.length/2
    addLP (normGapFuel n (p.take k)) (normGapFuel n (p.drop k))

def normGapLP (p : LPoly) : LPoly := normGapFuel p.length p

abbrev CompList := List (ℕ × Exp6 × Exp6)
abbrev Residual := List (ℕ × Exp6)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)


/-- A concrete decidable equality on the actual finite integer Laurent rows.
This explicit structural decision avoids polymorphic instance-search failure. -/
def lpDecEq : (a b : LPoly) → Decidable (a=b)
  | [], [] => isTrue rfl
  | a::as, [] => isFalse (by simp)
  | [], b::bs => isFalse (by simp)
  | a::as, b::bs =>
    if hab : a=b then
      match lpDecEq as bs with
      | isTrue h => isTrue (by rw [hab,h])
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
    else isFalse (fun e => hab (List.cons.inj e).1)
/-- Concrete structural decision for the outer polynomial table. -/
def upDecEq : (a b : UPoly) → Decidable (a=b)
  | [], [] => isTrue rfl
  | a::as, [] => isFalse (by simp)
  | [], b::bs => isFalse (by simp)
  | a::as, b::bs =>
    letI : DecidableEq LPoly := lpDecEq
    if hab : a=b then
      match upDecEq as bs with
      | isTrue h => isTrue (by rw [hab,h])
      | isFalse h => isFalse (fun e => h (List.cons.inj e).2)
    else isFalse (fun e => hab (List.cons.inj e).1)

end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



noncomputable def gap (φ : Fin 6 → ℝ) (v : Exp6) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 6 → ℝ) (v : Exp6) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 6 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 6 → ℝ) (v : Exp6) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 6 → ℝ) (a b : Exp6) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 6 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 6 → ℝ) (c : ℤ) (v : Exp6) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

lemma gapCanon_eq (φ : Fin 6 → ℝ) (v : Exp6) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

lemma evalGap_normSlow (φ : Fin 6 → ℝ) (p : LPoly) :
    evalGap φ (normGapSlow p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapSlow,hv,evalGap,gap_zero,ih]
    · simp [normGapSlow,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_append_fast (φ : Fin 6 → ℝ) (p q : LPoly) :
    evalGap φ (p++q)=evalGap φ p+evalGap φ q := by
  induction p with
  | nil => simp [evalGap]
  | cons a p ih => rcases a with ⟨c,v⟩;simp [evalGap,ih];ring

lemma evalGap_mergeLPFuel (φ : Fin 6 → ℝ) (n : ℕ) (p q : LPoly) :
    evalGap φ (mergeLPFuel n p q)=evalGap φ p+evalGap φ q := by
  induction n generalizing p q with
  | zero => exact evalGap_append_fast φ p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeLPFuel,evalGap]
    | cons a p =>
      cases q with
      | nil => simp [mergeLPFuel,evalGap]
      | cons b q =>
        rcases a with ⟨c,v⟩;rcases b with ⟨d,w⟩
        by_cases hv : v=w
        · subst w
          by_cases h : c+d=0
          · simp [mergeLPFuel,h,evalGap,ih]
            have hz : (c:ℝ)+(d:ℝ)=0 := by exact_mod_cast h
            linear_combination -hz*gap φ v
          · simp [mergeLPFuel,h,evalGap,ih];push_cast;ring
        · by_cases hlt : ltVec v w=true
          · simp [mergeLPFuel,hv,hlt,ih,evalGap];ring
          · simp [mergeLPFuel,hv,hlt,ih,evalGap];ring

lemma evalGap_addLP_fast (φ : Fin 6 → ℝ) (p q : LPoly) :
    evalGap φ (addLP p q)=evalGap φ p+evalGap φ q :=
  evalGap_mergeLPFuel φ _ p q

lemma evalGap_normFuel (φ : Fin 6 → ℝ) (n : ℕ) (p : LPoly) :
    evalGap φ (normGapFuel n p)=evalGap φ p := by
  induction n generalizing p with
  | zero => exact evalGap_normSlow φ p
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      cases p with
      | nil =>
        rcases a with ⟨c,v⟩
        by_cases hv : v=zeroVec
        · simp [normGapFuel,hv,evalGap,gap_zero]
        · by_cases hc : c=0 <;> simp [normGapFuel,hv,hc,evalGap,gapCanon_eq]
      | cons b tl =>
        change evalGap φ (addLP (normGapFuel n ((a::b::tl).take ((a::b::tl).length/2)))
          (normGapFuel n ((a::b::tl).drop ((a::b::tl).length/2))))=evalGap φ (a::b::tl)
        rw [evalGap_addLP_fast,ih,ih,←evalGap_append_fast,List.take_append_drop]

lemma evalGap_norm (φ : Fin 6 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := evalGap_normFuel φ _ p

lemma evalGap_eq (φ : Fin 6 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

lemma evalGap_residual (φ : Fin 6 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 6 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 6 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

lemma evalUPR_le_cert (φ : Fin 6 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidSix


namespace Astra2.BenzenoidSix

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 6 → ℝ) (v : Exp6) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 6 → ℝ) (v w : Exp6) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp6) (φ : Fin 6 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp6) (φ : Fin 6 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp6) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 6 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixGap5PartitionedV1LPDec : DecidableEq LPoly := lpDecEq

def SixGap5Row0 : LPoly := [(1,(0,0,0,0,0,0))]
def SixGap5CertRow0 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow0 :
    normGapLP SixGap5Row0 = normGapLP (compLP SixGap5CertRow0.1 SixGap5CertRow0.2) := by decide +kernel

def SixGap5Row1 : LPoly := [(28,(0,0,0,0,0,0))]
def SixGap5CertRow1 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow1 :
    normGapLP SixGap5Row1 = normGapLP (compLP SixGap5CertRow1.1 SixGap5CertRow1.2) := by decide +kernel

def SixGap5Row2 : LPoly := [(335,(0,0,0,0,0,0))]
def SixGap5CertRow2 : CertRow := ([],[])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow2 :
    normGapLP SixGap5Row2 = normGapLP (compLP SixGap5CertRow2.1 SixGap5CertRow2.2) := by decide +kernel

def SixGap5Row3 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(2245,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def SixGap5CertRow3 : CertRow := ([],[(2,(0,1,0,0,0,-1)),(2,(1,0,0,0,-1,0)),(2,(0,0,0,-1,0,0)),(2,(0,0,-1,0,0,0)),(2,(0,-1,0,0,0,0)),(2,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow3 :
    normGapLP SixGap5Row3 = normGapLP (compLP SixGap5CertRow3.1 SixGap5CertRow3.2) := by decide +kernel

def SixGap5Row4 : LPoly := [(19,(-1,0,0,0,0,0)),(18,(-1,0,0,0,1,0)),(17,(0,-1,0,0,0,0)),(18,(0,-1,0,0,0,1)),(17,(0,0,-1,0,0,0)),(20,(0,0,0,-1,0,0)),(9281,(0,0,0,0,0,0)),(20,(0,0,0,1,0,0)),(17,(0,0,1,0,0,0)),(18,(0,1,0,0,0,-1)),(17,(0,1,0,0,0,0)),(18,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0))]
def SixGap5CertRow4 : CertRow := ([],[(36,(0,1,0,0,0,-1)),(36,(1,0,0,0,-1,0)),(40,(0,0,0,-1,0,0)),(34,(0,0,-1,0,0,0)),(34,(0,-1,0,0,0,0)),(38,(-1,0,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow4 :
    normGapLP SixGap5Row4 = normGapLP (compLP SixGap5CertRow4.1 SixGap5CertRow4.2) := by decide +kernel

def typedRow0 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,1)),(144,(-1,0,0,0,0,0)),(130,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(117,(0,-1,0,0,0,0)),(131,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(115,(0,0,-1,0,0,0)),(160,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(24569,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(160,(0,0,0,1,0,0)),(115,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0))]
def typedRow1 : LPoly := [(1,(0,1,-1,0,0,-1)),(131,(0,1,0,0,0,-1)),(117,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(130,(1,0,0,0,-1,0)),(144,(1,0,0,0,0,0)),(1,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0))]
def SixGap5Row5 : LPoly := (typedRow0++typedRow1)
def SixGap5CertRow5 : CertRow := ([],[(262,(0,1,0,0,0,-1)),(260,(1,0,0,0,-1,0)),(2,(1,1,0,0,-1,-1)),(320,(0,0,0,-1,0,0)),(230,(0,0,-1,0,0,0)),(2,(0,1,-1,0,0,-1)),(2,(0,0,-1,-1,0,0)),(234,(0,-1,0,0,0,0)),(2,(0,0,0,0,0,-1)),(2,(1,-1,0,0,-1,0)),(2,(0,-1,-1,0,0,0)),(288,(-1,0,0,0,0,0)),(2,(0,0,0,0,-1,0)),(2,(-1,-1,0,0,0,0))])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow5 :
    normGapLP SixGap5Row5 = normGapLP (compLP SixGap5CertRow5.1 SixGap5CertRow5.2) := by decide +kernel

def typedRow2 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(13,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,0)),(1,(-1,0,0,-1,1,0)),(560,(-1,0,0,0,0,0)),(486,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,0,1,0,0)),(1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(1,(-1,1,0,0,0,-1)),(12,(-1,1,0,0,1,0)),(11,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0))]
def typedRow3 : LPoly := [(420,(0,-1,0,0,0,0)),(496,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(12,(0,-1,1,0,0,1)),(14,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(399,(0,0,-1,0,0,0)),(659,(0,0,0,-1,0,0)),(14,(0,0,0,0,-1,0)),(12,(0,0,0,0,0,-1)),(41857,(0,0,0,0,0,0)),(12,(0,0,0,0,0,1)),(14,(0,0,0,0,1,0)),(659,(0,0,0,1,0,0)),(399,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(14,(0,0,1,1,0,0)),(12,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1))]
def typedRow4 : LPoly := [(1,(0,1,0,-1,0,0)),(496,(0,1,0,0,0,-1)),(420,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(11,(0,1,1,0,0,0)),(12,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(1,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,0)),(-1,(1,0,0,0,-1,-1)),(486,(1,0,0,0,-1,0)),(560,(1,0,0,0,0,0)),(1,(1,0,0,1,-1,0)),(1,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0))]
def typedRow5 : LPoly := [(13,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0))]
def SixGap5Row6 : LPoly := ((typedRow2++typedRow3)++(typedRow4++typedRow5))
def typedRow6 : Residual := [(992,(0,1,0,0,0,-1)),(972,(1,0,0,0,-1,0)),(22,(1,1,0,0,-1,-1)),(2,(-1,0,0,-1,1,0)),(2,(0,-1,0,-1,0,1)),(1318,(0,0,0,-1,0,0)),(2,(0,1,0,-1,0,-1)),(2,(1,0,0,-1,-1,0)),(2,(-1,0,-1,0,1,0)),(798,(0,0,-1,0,0,0)),(20,(0,1,-1,0,0,-1)),(2,(1,0,-1,0,-1,0)),(28,(0,0,-1,-1,0,0)),(2,(0,-1,0,1,0,0)),(828,(0,-1,0,0,0,0)),(24,(0,0,0,0,0,-1)),(24,(1,-1,0,0,-1,0)),(2,(0,-1,0,-1,0,0)),(22,(0,-1,-1,0,0,0)),(2,(-1,0,1,0,0,0))]
def typedRow7 : Residual := [(2,(-1,0,0,1,0,0)),(2,(-1,-1,0,0,0,1)),(1120,(-1,0,0,0,0,0)),(2,(-1,1,0,0,0,-1)),(24,(0,0,0,0,-1,0)),(2,(-1,0,0,-1,0,0)),(2,(-1,0,-1,0,0,0)),(26,(-1,-1,0,0,0,0))]
def SixGap5CertRow6 : CertRow := ([(2,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(2,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,0),(0,0,0,0,-1,0))],(typedRow6++typedRow7))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow6 :
    normGapLP SixGap5Row6 = normGapLP (compLP SixGap5CertRow6.1 SixGap5CertRow6.2) := by decide +kernel

def typedRow8 : LPoly := [(1,(-1,-1,-1,0,0,0)),(63,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(64,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(8,(-1,0,-1,0,0,0)),(8,(-1,0,-1,0,1,0)),(11,(-1,0,0,-1,0,0)),(10,(-1,0,0,-1,1,0)),(1,(-1,0,0,0,0,-1)),(1197,(-1,0,0,0,0,0)),(1010,(-1,0,0,0,1,0)),(-9,(-1,0,0,0,1,1)),(11,(-1,0,0,1,0,0)),(10,(-1,0,0,1,1,0)),(8,(-1,0,1,0,0,0)),(8,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(10,(-1,1,0,0,0,-1)),(53,(-1,1,0,0,1,0))]
def typedRow9 : LPoly := [(1,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(46,(0,-1,-1,0,0,0)),(9,(0,-1,0,-1,0,0)),(11,(0,-1,0,-1,0,1)),(-10,(0,-1,0,0,-1,0)),(843,(0,-1,0,0,0,0)),(1048,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(9,(0,-1,0,1,0,0)),(11,(0,-1,0,1,0,1)),(53,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(72,(0,0,-1,-1,0,0)),(-8,(0,0,-1,0,0,-1)),(762,(0,0,-1,0,0,0)),(1496,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,-1,0)),(54,(0,0,0,0,0,-1))]
def typedRow10 : LPoly := [(44960,(0,0,0,0,0,0)),(54,(0,0,0,0,0,1)),(72,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1496,(0,0,0,1,0,0)),(762,(0,0,1,0,0,0)),(-8,(0,0,1,0,0,1)),(72,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(53,(0,1,-1,0,0,-1)),(11,(0,1,0,-1,0,-1)),(9,(0,1,0,-1,0,0)),(1,(0,1,0,0,-1,-1)),(1048,(0,1,0,0,0,-1)),(843,(0,1,0,0,0,0)),(-10,(0,1,0,0,1,0)),(11,(0,1,0,1,0,-1)),(9,(0,1,0,1,0,0)),(46,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))]
def typedRow11 : LPoly := [(1,(1,-1,-1,0,-1,0)),(53,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,0,1)),(1,(1,0,-1,0,-1,-1)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(10,(1,0,0,-1,-1,0)),(11,(1,0,0,-1,0,0)),(-9,(1,0,0,0,-1,-1)),(1010,(1,0,0,0,-1,0)),(1197,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(10,(1,0,0,1,-1,0)),(11,(1,0,0,1,0,0)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(1,(1,1,-1,0,-1,-1)),(64,(1,1,0,0,-1,-1)),(10,(1,1,0,0,0,-1)),(63,(1,1,0,0,0,0))]
def typedRow12 : LPoly := [(1,(1,1,1,0,0,0))]
def SixGap5Row7 : LPoly := ((typedRow8++typedRow9)++(typedRow10++(typedRow11++typedRow12)))
def typedRow13 : Residual := [(2096,(0,1,0,0,0,-1)),(2020,(1,0,0,0,-1,0)),(92,(1,1,0,0,-1,-1)),(20,(-1,0,0,-1,1,0)),(22,(0,-1,0,-1,0,1)),(2992,(0,0,0,-1,0,0)),(22,(0,1,0,-1,0,-1)),(20,(1,0,0,-1,-1,0)),(16,(-1,0,-1,0,1,0)),(1524,(0,0,-1,0,0,0)),(74,(0,1,-1,0,0,-1)),(16,(1,0,-1,0,-1,0)),(2,(1,1,-1,0,-1,-1)),(144,(0,0,-1,-1,0,0)),(2,(0,1,-1,-1,0,-1)),(18,(0,-1,0,1,0,0)),(1578,(0,-1,0,0,0,0)),(108,(0,0,0,0,0,-1)),(106,(1,-1,0,0,-1,0)),(18,(0,-1,0,-1,0,0))]
def typedRow14 : Residual := [(92,(0,-1,-1,0,0,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,0,-1,0,-1,-1)),(2,(0,-1,-1,-1,0,0)),(16,(-1,0,1,0,0,0)),(22,(-1,0,0,1,0,0)),(20,(-1,-1,0,0,0,1)),(2394,(-1,0,0,0,0,0)),(20,(-1,1,0,0,0,-1)),(104,(0,0,0,0,-1,0)),(2,(0,1,0,0,-1,-1)),(22,(-1,0,0,-1,0,0)),(16,(-1,0,-1,0,0,0)),(126,(-1,-1,0,0,0,0)),(2,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,-1)),(2,(-1,-1,-1,0,0,0))]
def SixGap5CertRow7 : CertRow := ([(18,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(16,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(20,(0,-1,0,0,0,0),(0,0,0,0,-1,0))],(typedRow13++typedRow14))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow7 :
    normGapLP SixGap5Row7 = normGapLP (compLP SixGap5CertRow7.1 SixGap5CertRow7.2) := by decide +kernel

def typedRow15 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,1,1)),(142,(-1,-1,0,0,0,0)),(35,(-1,-1,0,0,0,1)),(149,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,1,0)),(-1,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(23,(-1,0,-1,0,1,0)),(41,(-1,0,0,-1,0,0)),(35,(-1,0,0,-1,1,0)),(8,(-1,0,0,0,0,-1)),(1400,(-1,0,0,0,0,0)),(1163,(-1,0,0,0,1,0))]
def typedRow16 : LPoly := [(-27,(-1,0,0,0,1,1)),(41,(-1,0,0,1,0,0)),(35,(-1,0,0,1,1,0)),(21,(-1,0,1,0,0,0)),(23,(-1,0,1,0,1,0)),(6,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,1,0)),(35,(-1,1,0,0,0,-1)),(108,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0)),(8,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(91,(0,-1,-1,0,0,0)),(28,(0,-1,0,-1,0,0)),(42,(0,-1,0,-1,0,1)),(-33,(0,-1,0,0,-1,0))]
def typedRow17 : LPoly := [(940,(0,-1,0,0,0,0)),(1232,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,1)),(28,(0,-1,0,1,0,0)),(42,(0,-1,0,1,0,1)),(107,(0,-1,1,0,0,1)),(9,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,0,-1)),(169,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-22,(0,0,-1,0,0,-1)),(801,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(1856,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,0)),(8,(0,0,0,0,-1,-1))]
def typedRow18 : LPoly := [(169,(0,0,0,0,-1,0)),(113,(0,0,0,0,0,-1)),(29007,(0,0,0,0,0,0)),(113,(0,0,0,0,0,1)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(1856,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,0)),(801,(0,0,1,0,0,0)),(-22,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(169,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(9,(0,1,-1,-1,0,-1)),(107,(0,1,-1,0,0,-1))]
def typedRow19 : LPoly := [(42,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1)),(1232,(0,1,0,0,0,-1)),(940,(0,1,0,0,0,0)),(-33,(0,1,0,0,1,0)),(42,(0,1,0,1,0,-1)),(28,(0,1,0,1,0,0)),(91,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(108,(1,-1,0,0,-1,0)),(35,(1,-1,0,0,0,1)),(1,(1,-1,0,1,-1,0)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,-1,-1))]
def typedRow20 : LPoly := [(23,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(35,(1,0,0,-1,-1,0)),(41,(1,0,0,-1,0,0)),(-27,(1,0,0,0,-1,-1)),(1163,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(35,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(23,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,0)),(149,(1,1,0,0,-1,-1))]
def typedRow21 : LPoly := [(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixGap5Row8 : LPoly := ((typedRow15++(typedRow16++typedRow17))++((typedRow18++typedRow19)++(typedRow20++typedRow21)))
def typedRow22 : Residual := [(2464,(0,1,0,0,0,-1)),(2326,(1,0,0,0,-1,0)),(190,(1,1,0,0,-1,-1)),(2,(-1,-1,0,-1,1,1)),(70,(-1,0,0,-1,1,0)),(84,(0,-1,0,-1,0,1)),(3712,(0,0,0,-1,0,0)),(84,(0,1,0,-1,0,-1)),(70,(1,0,0,-1,-1,0)),(2,(1,1,0,-1,-1,-1)),(46,(-1,0,-1,0,1,0)),(1602,(0,0,-1,0,0,0)),(122,(0,1,-1,0,0,-1)),(42,(1,0,-1,0,-1,0)),(10,(1,1,-1,0,-1,-1)),(2,(-1,0,-1,-1,1,0)),(338,(0,0,-1,-1,0,0)),(18,(0,1,-1,-1,0,-1)),(2,(1,0,-1,-1,-1,0)),(56,(0,-1,0,1,0,0))]
def typedRow23 : Residual := [(2,(0,0,0,1,0,-1)),(2,(1,-1,0,1,-1,0)),(1552,(0,-1,0,0,0,0)),(226,(0,0,0,0,0,-1)),(216,(1,-1,0,0,-1,0)),(52,(0,-1,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(2,(1,-1,0,-1,-1,0)),(178,(0,-1,-1,0,0,0)),(12,(1,-1,-1,0,-1,0)),(12,(1,0,-1,0,-1,-1)),(16,(0,-1,-1,-1,0,0)),(2,(-1,0,1,1,0,0)),(2,(-1,-1,1,0,0,1)),(42,(-1,0,1,0,0,0)),(2,(0,0,1,0,-1,0)),(82,(-1,0,0,1,0,0)),(2,(0,0,0,1,-1,0)),(70,(-1,-1,0,0,0,1)),(2800,(-1,0,0,0,0,0))]
def typedRow24 : Residual := [(66,(-1,1,0,0,0,-1)),(206,(0,0,0,0,-1,0)),(18,(0,1,0,0,-1,-1)),(82,(-1,0,0,-1,0,0)),(2,(0,0,0,-1,-1,0)),(42,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(-1,0,-1,-1,0,0)),(2,(-1,-1,0,1,0,0)),(276,(-1,-1,0,0,0,0)),(16,(-1,0,0,0,0,-1)),(16,(0,0,0,0,-1,-1)),(2,(-1,-1,0,-1,0,0)),(14,(-1,-1,-1,0,0,0))]
def SixGap5CertRow8 : CertRow := ([(54,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(44,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(2,(0,1,-1,0,0,-1),(0,-1,0,-1,0,0)),(66,(0,-1,0,0,0,0),(0,0,0,0,-1,0)),(2,(0,-1,-1,0,0,0),(-1,1,0,0,0,-1)),(2,(1,0,-1,0,-1,0),(-1,-1,0,0,0,0)),(2,(1,1,-1,0,-1,-1),(-1,-1,0,0,0,0))],(typedRow22++(typedRow23++typedRow24)))
def typedRow25 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,1,1)),(142,(-1,-1,0,0,0,0)),(35,(-1,-1,0,0,0,1)),(149,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,1,0)),(-1,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(23,(-1,0,-1,0,1,0)),(41,(-1,0,0,-1,0,0)),(35,(-1,0,0,-1,1,0)),(8,(-1,0,0,0,0,-1)),(1400,(-1,0,0,0,0,0)),(1163,(-1,0,0,0,1,0))]
def typedRow26 : LPoly := [(-27,(-1,0,0,0,1,1)),(41,(-1,0,0,1,0,0)),(35,(-1,0,0,1,1,0)),(21,(-1,0,1,0,0,0)),(23,(-1,0,1,0,1,0)),(6,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,1,0)),(35,(-1,1,0,0,0,-1))]
def SixPartition5R8PLLRaw : LPoly := (typedRow25++typedRow26)
def typedRow27 : LPoly := [(35,(1,-1,0,0,0,1)),(1,(1,-1,0,1,-1,0)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,-1,-1)),(23,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(35,(1,0,0,-1,-1,0)),(41,(1,0,0,-1,0,0)),(-27,(1,0,0,0,-1,-1)),(1163,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(35,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(23,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,-1,0))]
def typedRow28 : LPoly := [(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,0)),(149,(1,1,0,0,-1,-1)),(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition5R8PLLVal : LPoly := (typedRow27++typedRow28)

def typedRow29 : LPoly := [(108,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0)),(8,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(91,(0,-1,-1,0,0,0)),(28,(0,-1,0,-1,0,0)),(42,(0,-1,0,-1,0,1)),(-33,(0,-1,0,0,-1,0)),(940,(0,-1,0,0,0,0)),(1232,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,1)),(28,(0,-1,0,1,0,0)),(42,(0,-1,0,1,0,1)),(107,(0,-1,1,0,0,1)),(9,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,0,-1)),(169,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0))]
def typedRow30 : LPoly := [(-22,(0,0,-1,0,0,-1)),(801,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(1856,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,0)),(8,(0,0,0,0,-1,-1)),(169,(0,0,0,0,-1,0)),(113,(0,0,0,0,0,-1))]
def SixPartition5R8PLRRaw : LPoly := (typedRow29++typedRow30)
def typedRow31 : LPoly := [(113,(0,0,0,0,0,1)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(1856,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,0)),(801,(0,0,1,0,0,0)),(-22,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(169,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(9,(0,1,-1,-1,0,-1)),(107,(0,1,-1,0,0,-1)),(42,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1))]
def typedRow32 : LPoly := [(1232,(0,1,0,0,0,-1)),(940,(0,1,0,0,0,0)),(-33,(0,1,0,0,1,0)),(42,(0,1,0,1,0,-1)),(28,(0,1,0,1,0,0)),(91,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(108,(1,-1,0,0,-1,0))]
def SixPartition5R8PLRVal : LPoly := (typedRow31++typedRow32)

def SixPartition5R8PLRaw : LPoly := SixPartition5R8PLLRaw++SixPartition5R8PLRRaw
def typedRow33 : LPoly := [(113,(0,0,0,0,0,1)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(1856,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,0)),(801,(0,0,1,0,0,0)),(-22,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(169,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(9,(0,1,-1,-1,0,-1)),(107,(0,1,-1,0,0,-1)),(42,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1))]
def typedRow34 : LPoly := [(1232,(0,1,0,0,0,-1)),(940,(0,1,0,0,0,0)),(-33,(0,1,0,0,1,0)),(42,(0,1,0,1,0,-1)),(28,(0,1,0,1,0,0)),(91,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(108,(1,-1,0,0,-1,0)),(35,(1,-1,0,0,0,1)),(1,(1,-1,0,1,-1,0)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,-1,-1)),(23,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(35,(1,0,0,-1,-1,0))]
def typedRow35 : LPoly := [(41,(1,0,0,-1,0,0)),(-27,(1,0,0,0,-1,-1)),(1163,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(35,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(23,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,0)),(149,(1,1,0,0,-1,-1)),(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1))]
def typedRow36 : LPoly := [(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition5R8PLVal : LPoly := ((typedRow33++typedRow34)++(typedRow35++typedRow36))

def typedRow37 : LPoly := [(29007,(0,0,0,0,0,0)),(113,(0,0,0,0,0,1)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(1856,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,0)),(801,(0,0,1,0,0,0)),(-22,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(169,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(9,(0,1,-1,-1,0,-1)),(107,(0,1,-1,0,0,-1)),(42,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0))]
def typedRow38 : LPoly := [(9,(0,1,0,0,-1,-1)),(1232,(0,1,0,0,0,-1)),(940,(0,1,0,0,0,0)),(-33,(0,1,0,0,1,0)),(42,(0,1,0,1,0,-1)),(28,(0,1,0,1,0,0)),(91,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0))]
def SixPartition5R8PRLRaw : LPoly := (typedRow37++typedRow38)
def typedRow39 : LPoly := [(113,(0,0,0,0,0,1)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(1856,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,0)),(801,(0,0,1,0,0,0)),(-22,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(169,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(9,(0,1,-1,-1,0,-1)),(107,(0,1,-1,0,0,-1)),(42,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1))]
def typedRow40 : LPoly := [(1232,(0,1,0,0,0,-1)),(940,(0,1,0,0,0,0)),(-33,(0,1,0,0,1,0)),(42,(0,1,0,1,0,-1)),(28,(0,1,0,1,0,0)),(91,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0))]
def SixPartition5R8PRLVal : LPoly := (typedRow39++typedRow40)

def typedRow41 : LPoly := [(108,(1,-1,0,0,-1,0)),(35,(1,-1,0,0,0,1)),(1,(1,-1,0,1,-1,0)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,-1,-1)),(23,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(35,(1,0,0,-1,-1,0)),(41,(1,0,0,-1,0,0)),(-27,(1,0,0,0,-1,-1)),(1163,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(35,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(23,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1))]
def typedRow42 : LPoly := [(1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,0)),(149,(1,1,0,0,-1,-1)),(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition5R8PRRRaw : LPoly := (typedRow41++typedRow42)
def typedRow43 : LPoly := [(108,(1,-1,0,0,-1,0)),(35,(1,-1,0,0,0,1)),(1,(1,-1,0,1,-1,0)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,-1,-1)),(23,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(35,(1,0,0,-1,-1,0)),(41,(1,0,0,-1,0,0)),(-27,(1,0,0,0,-1,-1)),(1163,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(35,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(23,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1))]
def typedRow44 : LPoly := [(1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,0)),(149,(1,1,0,0,-1,-1)),(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition5R8PRRVal : LPoly := (typedRow43++typedRow44)

def SixPartition5R8PRRaw : LPoly := SixPartition5R8PRLRaw++SixPartition5R8PRRRaw
def typedRow45 : LPoly := [(113,(0,0,0,0,0,1)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(1856,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,0)),(801,(0,0,1,0,0,0)),(-22,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(169,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(9,(0,1,-1,-1,0,-1)),(107,(0,1,-1,0,0,-1)),(42,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1))]
def typedRow46 : LPoly := [(1232,(0,1,0,0,0,-1)),(940,(0,1,0,0,0,0)),(-33,(0,1,0,0,1,0)),(42,(0,1,0,1,0,-1)),(28,(0,1,0,1,0,0)),(91,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(108,(1,-1,0,0,-1,0)),(35,(1,-1,0,0,0,1)),(1,(1,-1,0,1,-1,0)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,-1,-1)),(23,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(35,(1,0,0,-1,-1,0))]
def typedRow47 : LPoly := [(41,(1,0,0,-1,0,0)),(-27,(1,0,0,0,-1,-1)),(1163,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(35,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(23,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,0)),(149,(1,1,0,0,-1,-1)),(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1))]
def typedRow48 : LPoly := [(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def SixPartition5R8PRVal : LPoly := ((typedRow45++typedRow46)++(typedRow47++typedRow48))

def SixPartition5R8PRaw : LPoly := SixPartition5R8PLRaw++SixPartition5R8PRRaw
def typedRow49 : LPoly := [(226,(0,0,0,0,0,1)),(338,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,0)),(2,(0,0,0,1,0,-1)),(3712,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,1,0,-1,0)),(1602,(0,0,1,0,0,0)),(-44,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(338,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(18,(0,1,-1,-1,0,-1)),(214,(0,1,-1,0,0,-1)),(84,(0,1,0,-1,0,-1)),(56,(0,1,0,-1,0,0)),(18,(0,1,0,0,-1,-1))]
def typedRow50 : LPoly := [(2464,(0,1,0,0,0,-1)),(1880,(0,1,0,0,0,0)),(-66,(0,1,0,0,1,0)),(84,(0,1,0,1,0,-1)),(56,(0,1,0,1,0,0)),(182,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(16,(0,1,1,1,0,0)),(12,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,0)),(216,(1,-1,0,0,-1,0)),(70,(1,-1,0,0,0,1)),(2,(1,-1,0,1,-1,0)),(2,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(46,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(70,(1,0,0,-1,-1,0))]
def typedRow51 : LPoly := [(82,(1,0,0,-1,0,0)),(-54,(1,0,0,0,-1,-1)),(2326,(1,0,0,0,-1,0)),(2800,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(70,(1,0,0,1,-1,0)),(82,(1,0,0,1,0,0)),(46,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(-2,(1,0,1,0,0,1)),(2,(1,0,1,1,-1,0)),(2,(1,0,1,1,0,0)),(14,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,0,-1)),(2,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,0)),(298,(1,1,0,0,-1,-1)),(70,(1,1,0,0,0,-1)),(284,(1,1,0,0,0,0)),(2,(1,1,0,1,-1,-1))]
def typedRow52 : LPoly := [(2,(1,1,0,1,0,0)),(14,(1,1,1,0,0,0))]
def SixPartition5R8PVal : LPoly := ((typedRow49++typedRow50)++(typedRow51++typedRow52))

def SixPartition5R8QLLRaw : LPoly := [(108,(1,1,0,0,-1,-1)),(108,(0,-1,0,0,0,0)),(-54,(1,0,0,0,-1,-1)),(88,(0,1,-1,0,0,-1)),(88,(0,-1,0,0,0,0)),(-44,(0,0,-1,0,0,-1)),(4,(0,1,-1,0,0,-1)),(4,(0,-1,0,-1,0,0)),(-2,(0,0,-1,-1,0,-1)),(132,(0,-1,0,0,0,0)),(132,(0,0,0,0,-1,0)),(-66,(0,-1,0,0,-1,0)),(4,(0,-1,-1,0,0,0)),(4,(-1,1,0,0,0,-1)),(-2,(-1,0,-1,0,0,-1)),(4,(1,0,-1,0,-1,0)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,-1,0,-1,0)),(4,(1,1,-1,0,-1,-1))]
def SixPartition5R8QLLVal : LPoly := [(132,(0,0,0,0,1,0)),(-44,(0,0,1,0,0,1)),(-2,(0,0,1,1,0,1)),(92,(0,1,-1,0,0,-1)),(328,(0,1,0,0,0,0)),(-66,(0,1,0,0,1,0)),(4,(0,1,0,1,0,0)),(4,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(1,-1,0,0,0,1)),(4,(1,0,-1,0,-1,0)),(-54,(1,0,0,0,-1,-1)),(-2,(1,0,1,0,0,1)),(4,(1,1,-1,0,-1,-1)),(108,(1,1,0,0,-1,-1)),(4,(1,1,0,0,0,0))]

def SixPartition5R8QLRRaw : LPoly := [(4,(-1,-1,0,0,0,0)),(-2,(0,0,-1,0,-1,-1)),(2464,(0,1,0,0,0,-1)),(2326,(1,0,0,0,-1,0)),(190,(1,1,0,0,-1,-1)),(2,(-1,-1,0,-1,1,1)),(70,(-1,0,0,-1,1,0)),(84,(0,-1,0,-1,0,1)),(3712,(0,0,0,-1,0,0)),(84,(0,1,0,-1,0,-1)),(70,(1,0,0,-1,-1,0)),(2,(1,1,0,-1,-1,-1)),(46,(-1,0,-1,0,1,0)),(1602,(0,0,-1,0,0,0)),(122,(0,1,-1,0,0,-1)),(42,(1,0,-1,0,-1,0)),(10,(1,1,-1,0,-1,-1)),(2,(-1,0,-1,-1,1,0)),(338,(0,0,-1,-1,0,0))]
def SixPartition5R8QLRVal : LPoly := [(3712,(0,0,0,1,0,0)),(1602,(0,0,1,0,0,0)),(-2,(0,0,1,0,1,1)),(338,(0,0,1,1,0,0)),(122,(0,1,-1,0,0,-1)),(84,(0,1,0,-1,0,-1)),(2464,(0,1,0,0,0,-1)),(84,(0,1,0,1,0,-1)),(42,(1,0,-1,0,-1,0)),(70,(1,0,0,-1,-1,0)),(2326,(1,0,0,0,-1,0)),(70,(1,0,0,1,-1,0)),(46,(1,0,1,0,-1,0)),(2,(1,0,1,1,-1,0)),(10,(1,1,-1,0,-1,-1)),(2,(1,1,0,-1,-1,-1)),(190,(1,1,0,0,-1,-1)),(4,(1,1,0,0,0,0)),(2,(1,1,0,1,-1,-1))]

def SixPartition5R8QLRaw : LPoly := SixPartition5R8QLLRaw++SixPartition5R8QLRRaw
def typedRow53 : LPoly := [(132,(0,0,0,0,1,0)),(3712,(0,0,0,1,0,0)),(1602,(0,0,1,0,0,0)),(-44,(0,0,1,0,0,1)),(-2,(0,0,1,0,1,1)),(338,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(214,(0,1,-1,0,0,-1)),(84,(0,1,0,-1,0,-1)),(2464,(0,1,0,0,0,-1)),(328,(0,1,0,0,0,0)),(-66,(0,1,0,0,1,0)),(84,(0,1,0,1,0,-1)),(4,(0,1,0,1,0,0)),(4,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(4,(1,-1,0,0,0,1)),(46,(1,0,-1,0,-1,0)),(70,(1,0,0,-1,-1,0)),(-54,(1,0,0,0,-1,-1))]
def typedRow54 : LPoly := [(2326,(1,0,0,0,-1,0)),(70,(1,0,0,1,-1,0)),(46,(1,0,1,0,-1,0)),(-2,(1,0,1,0,0,1)),(2,(1,0,1,1,-1,0)),(14,(1,1,-1,0,-1,-1)),(2,(1,1,0,-1,-1,-1)),(298,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,0)),(2,(1,1,0,1,-1,-1))]
def SixPartition5R8QLVal : LPoly := (typedRow53++typedRow54)

def SixPartition5R8QRLRaw : LPoly := [(18,(0,1,-1,-1,0,-1)),(2,(1,0,-1,-1,-1,0)),(56,(0,-1,0,1,0,0)),(2,(0,0,0,1,0,-1)),(2,(1,-1,0,1,-1,0)),(1552,(0,-1,0,0,0,0)),(226,(0,0,0,0,0,-1)),(216,(1,-1,0,0,-1,0)),(52,(0,-1,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(2,(1,-1,0,-1,-1,0)),(178,(0,-1,-1,0,0,0)),(12,(1,-1,-1,0,-1,0)),(12,(1,0,-1,0,-1,-1)),(16,(0,-1,-1,-1,0,0)),(2,(-1,0,1,1,0,0)),(2,(-1,-1,1,0,0,1)),(42,(-1,0,1,0,0,0)),(2,(0,0,1,0,-1,0))]
def SixPartition5R8QRLVal : LPoly := [(226,(0,0,0,0,0,1)),(2,(0,0,0,1,0,-1)),(2,(0,0,0,1,0,1)),(2,(0,0,1,0,-1,0)),(18,(0,1,-1,-1,0,-1)),(56,(0,1,0,-1,0,0)),(1552,(0,1,0,0,0,0)),(52,(0,1,0,1,0,0)),(178,(0,1,1,0,0,0)),(16,(0,1,1,1,0,0)),(12,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,0)),(216,(1,-1,0,0,-1,0)),(2,(1,-1,0,1,-1,0)),(2,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(42,(1,0,-1,0,0,0)),(2,(1,1,-1,0,0,-1))]

def SixPartition5R8QRRRaw : LPoly := [(82,(-1,0,0,1,0,0)),(2,(0,0,0,1,-1,0)),(70,(-1,-1,0,0,0,1)),(2800,(-1,0,0,0,0,0)),(66,(-1,1,0,0,0,-1)),(206,(0,0,0,0,-1,0)),(18,(0,1,0,0,-1,-1)),(82,(-1,0,0,-1,0,0)),(2,(0,0,0,-1,-1,0)),(42,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(-1,0,-1,-1,0,0)),(2,(-1,-1,0,1,0,0)),(276,(-1,-1,0,0,0,0)),(16,(-1,0,0,0,0,-1)),(16,(0,0,0,0,-1,-1)),(2,(-1,-1,0,-1,0,0)),(14,(-1,-1,-1,0,0,0))]
def SixPartition5R8QRRVal : LPoly := [(206,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,0)),(2,(0,0,0,1,1,0)),(2,(0,0,1,0,1,0)),(18,(0,1,0,0,-1,-1)),(66,(1,-1,0,0,0,1)),(2,(1,-1,1,0,0,1)),(82,(1,0,0,-1,0,0)),(2800,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(82,(1,0,0,1,0,0)),(42,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,0)),(70,(1,1,0,0,0,-1)),(276,(1,1,0,0,0,0)),(2,(1,1,0,1,0,0)),(14,(1,1,1,0,0,0))]

def SixPartition5R8QRRaw : LPoly := SixPartition5R8QRLRaw++SixPartition5R8QRRRaw
def typedRow55 : LPoly := [(226,(0,0,0,0,0,1)),(206,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,0)),(2,(0,0,0,1,0,-1)),(2,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,1,0)),(18,(0,1,-1,-1,0,-1)),(56,(0,1,0,-1,0,0)),(18,(0,1,0,0,-1,-1)),(1552,(0,1,0,0,0,0)),(52,(0,1,0,1,0,0)),(178,(0,1,1,0,0,0)),(16,(0,1,1,1,0,0)),(12,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,0)),(216,(1,-1,0,0,-1,0)),(66,(1,-1,0,0,0,1))]
def typedRow56 : LPoly := [(2,(1,-1,0,1,-1,0)),(2,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(42,(1,0,-1,0,0,0)),(82,(1,0,0,-1,0,0)),(2800,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(82,(1,0,0,1,0,0)),(42,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0)),(2,(1,1,-1,0,0,-1)),(2,(1,1,0,-1,0,0)),(70,(1,1,0,0,0,-1)),(276,(1,1,0,0,0,0)),(2,(1,1,0,1,0,0)),(14,(1,1,1,0,0,0))]
def SixPartition5R8QRVal : LPoly := (typedRow55++typedRow56)

def SixPartition5R8QRaw : LPoly := SixPartition5R8QLRaw++SixPartition5R8QRRaw
def typedRow57 : LPoly := [(226,(0,0,0,0,0,1)),(338,(0,0,0,0,1,0)),(16,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,0)),(2,(0,0,0,1,0,-1)),(3712,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(2,(0,0,1,0,-1,0)),(1602,(0,0,1,0,0,0)),(-44,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(338,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(18,(0,1,-1,-1,0,-1)),(214,(0,1,-1,0,0,-1)),(84,(0,1,0,-1,0,-1)),(56,(0,1,0,-1,0,0)),(18,(0,1,0,0,-1,-1))]
def typedRow58 : LPoly := [(2464,(0,1,0,0,0,-1)),(1880,(0,1,0,0,0,0)),(-66,(0,1,0,0,1,0)),(84,(0,1,0,1,0,-1)),(56,(0,1,0,1,0,0)),(182,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(16,(0,1,1,1,0,0)),(12,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,0)),(216,(1,-1,0,0,-1,0)),(70,(1,-1,0,0,0,1)),(2,(1,-1,0,1,-1,0)),(2,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(46,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(70,(1,0,0,-1,-1,0))]
def typedRow59 : LPoly := [(82,(1,0,0,-1,0,0)),(-54,(1,0,0,0,-1,-1)),(2326,(1,0,0,0,-1,0)),(2800,(1,0,0,0,0,0)),(16,(1,0,0,0,0,1)),(70,(1,0,0,1,-1,0)),(82,(1,0,0,1,0,0)),(46,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(-2,(1,0,1,0,0,1)),(2,(1,0,1,1,-1,0)),(2,(1,0,1,1,0,0)),(14,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,0,-1)),(2,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,0)),(298,(1,1,0,0,-1,-1)),(70,(1,1,0,0,0,-1)),(284,(1,1,0,0,0,0)),(2,(1,1,0,1,-1,-1))]
def typedRow60 : LPoly := [(2,(1,1,0,1,0,0)),(14,(1,1,1,0,0,0))]
def SixPartition5R8QVal : LPoly := ((typedRow57++typedRow58)++(typedRow59++typedRow60))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8PLLEq : normGapFuel 123 SixPartition5R8PLLRaw = SixPartition5R8PLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8PLREq : normGapFuel 123 SixPartition5R8PLRRaw = SixPartition5R8PLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8PLEq : normGapFuel 124 SixPartition5R8PLRaw = SixPartition5R8PLVal := by
  change addLP (normGapFuel 123 SixPartition5R8PLLRaw) (normGapFuel 123 SixPartition5R8PLRRaw) = SixPartition5R8PLVal
  rw [SixPartition5R8PLLEq,SixPartition5R8PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8PRLEq : normGapFuel 123 SixPartition5R8PRLRaw = SixPartition5R8PRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8PRREq : normGapFuel 123 SixPartition5R8PRRRaw = SixPartition5R8PRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8PREq : normGapFuel 124 SixPartition5R8PRRaw = SixPartition5R8PRVal := by
  change addLP (normGapFuel 123 SixPartition5R8PRLRaw) (normGapFuel 123 SixPartition5R8PRRRaw) = SixPartition5R8PRVal
  rw [SixPartition5R8PRLEq,SixPartition5R8PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8PEq : normGapFuel 125 SixPartition5R8PRaw = SixPartition5R8PVal := by
  change addLP (normGapFuel 124 SixPartition5R8PLRaw) (normGapFuel 124 SixPartition5R8PRRaw) = SixPartition5R8PVal
  rw [SixPartition5R8PLEq,SixPartition5R8PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8QLLEq : normGapFuel 74 SixPartition5R8QLLRaw = SixPartition5R8QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8QLREq : normGapFuel 74 SixPartition5R8QLRRaw = SixPartition5R8QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8QLEq : normGapFuel 75 SixPartition5R8QLRaw = SixPartition5R8QLVal := by
  change addLP (normGapFuel 74 SixPartition5R8QLLRaw) (normGapFuel 74 SixPartition5R8QLRRaw) = SixPartition5R8QLVal
  rw [SixPartition5R8QLLEq,SixPartition5R8QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8QRLEq : normGapFuel 74 SixPartition5R8QRLRaw = SixPartition5R8QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8QRREq : normGapFuel 74 SixPartition5R8QRRRaw = SixPartition5R8QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8QREq : normGapFuel 75 SixPartition5R8QRRaw = SixPartition5R8QRVal := by
  change addLP (normGapFuel 74 SixPartition5R8QRLRaw) (normGapFuel 74 SixPartition5R8QRRRaw) = SixPartition5R8QRVal
  rw [SixPartition5R8QRLEq,SixPartition5R8QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R8QEq : normGapFuel 76 SixPartition5R8QRaw = SixPartition5R8QVal := by
  change addLP (normGapFuel 75 SixPartition5R8QLRaw) (normGapFuel 75 SixPartition5R8QRRaw) = SixPartition5R8QVal
  rw [SixPartition5R8QLEq,SixPartition5R8QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow8 : normGapLP SixGap5Row8=normGapLP (compLP SixGap5CertRow8.1 SixGap5CertRow8.2) := by
  change normGapFuel 125 SixPartition5R8PRaw=normGapFuel 76 SixPartition5R8QRaw
  rw [SixPartition5R8PEq,SixPartition5R8QEq]
  rfl

def typedRow61 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(16,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(6,(-1,-1,0,-1,1,1)),(150,(-1,-1,0,0,0,0)),(53,(-1,-1,0,0,0,1)),(166,(-1,-1,0,0,1,1)),(5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(6,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(16,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(5,(-1,0,-1,-1,0,0)),(5,(-1,0,-1,-1,1,0)),(-4,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(29,(-1,0,-1,0,1,0)),(61,(-1,0,0,-1,0,0))]
def typedRow62 : LPoly := [(51,(-1,0,0,-1,1,0)),(-1,(-1,0,0,-1,1,1)),(20,(-1,0,0,0,0,-1)),(843,(-1,0,0,0,0,0)),(697,(-1,0,0,0,1,0)),(-31,(-1,0,0,0,1,1)),(61,(-1,0,0,1,0,0)),(51,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(21,(-1,0,1,0,0,0)),(29,(-1,0,1,0,1,0)),(12,(-1,0,1,0,1,1)),(5,(-1,0,1,1,0,0)),(5,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(4,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1)),(4,(-1,1,0,-1,1,0)),(53,(-1,1,0,0,0,-1)),(101,(-1,1,0,0,1,0))]
def typedRow63 : LPoly := [(1,(-1,1,0,1,0,-1)),(4,(-1,1,0,1,1,0)),(12,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(21,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(86,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(35,(0,-1,0,-1,0,0)),(67,(0,-1,0,-1,0,1)),(-42,(0,-1,0,0,-1,0)),(543,(0,-1,0,0,0,0)),(758,(0,-1,0,0,0,1)),(26,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,-1,0)),(35,(0,-1,0,1,0,0)),(67,(0,-1,0,1,0,1)),(99,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(25,(0,-1,1,1,0,1))]
def typedRow64 : LPoly := [(-5,(0,0,-1,-1,0,-1)),(183,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-24,(0,0,-1,0,0,-1)),(443,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(6,(0,0,0,-1,-1,0)),(5,(0,0,0,-1,0,-1)),(1168,(0,0,0,-1,0,0)),(5,(0,0,0,-1,0,1)),(6,(0,0,0,-1,1,0)),(20,(0,0,0,0,-1,-1)),(181,(0,0,0,0,-1,0)),(110,(0,0,0,0,0,-1)),(10281,(0,0,0,0,0,0)),(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0))]
def typedRow65 : LPoly := [(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1)),(67,(0,1,0,-1,0,-1)),(35,(0,1,0,-1,0,0)),(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0))]
def typedRow66 : LPoly := [(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1))]
def typedRow67 : LPoly := [(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0)),(29,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1))]
def typedRow68 : LPoly := [(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixGap5Row9 : LPoly := (((typedRow61++typedRow62)++(typedRow63++typedRow64))++((typedRow65++typedRow66)++(typedRow67++typedRow68)))
def typedRow69 : Residual := [(1516,(0,1,0,0,0,-1)),(1394,(1,0,0,0,-1,0)),(208,(1,1,0,0,-1,-1)),(12,(-1,-1,0,-1,1,1)),(102,(-1,0,0,-1,1,0)),(130,(0,-1,0,-1,0,1)),(2336,(0,0,0,-1,0,0)),(130,(0,1,0,-1,0,-1)),(102,(1,0,0,-1,-1,0)),(12,(1,1,0,-1,-1,-1)),(58,(-1,0,-1,0,1,0)),(886,(0,0,-1,0,0,0)),(86,(0,1,-1,0,0,-1)),(42,(1,0,-1,0,-1,0)),(12,(1,1,-1,0,-1,-1)),(10,(-1,0,-1,-1,1,0)),(346,(0,0,-1,-1,0,0)),(50,(0,1,-1,-1,0,-1)),(10,(1,0,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1))]
def typedRow70 : Residual := [(70,(0,-1,0,1,0,0)),(10,(0,0,0,1,0,-1)),(8,(1,-1,0,1,-1,0)),(698,(0,-1,0,0,0,0)),(200,(0,0,0,0,0,-1)),(186,(1,-1,0,0,-1,0)),(70,(0,-1,0,-1,0,0)),(10,(0,0,0,-1,0,-1)),(8,(1,-1,0,-1,-1,0)),(172,(0,-1,-1,0,0,0)),(24,(1,-1,-1,0,-1,0)),(24,(1,0,-1,0,-1,-1)),(42,(0,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,0,-1,-1,-1,-1)),(10,(-1,0,1,1,0,0)),(8,(-1,-1,1,0,0,1)),(42,(-1,0,1,0,0,0)),(8,(0,0,1,0,-1,0)),(2,(-1,-1,0,1,0,1))]
def typedRow71 : Residual := [(118,(-1,0,0,1,0,0)),(2,(-1,1,0,1,0,-1)),(12,(0,0,0,1,-1,0)),(106,(-1,-1,0,0,0,1)),(1686,(-1,0,0,0,0,0)),(106,(-1,1,0,0,0,-1)),(194,(0,0,0,0,-1,0)),(52,(0,1,0,0,-1,-1)),(2,(-1,-1,0,-1,0,1)),(118,(-1,0,0,-1,0,0)),(2,(-1,1,0,-1,0,-1)),(12,(0,0,0,-1,-1,0)),(42,(-1,0,-1,0,0,0)),(8,(-1,1,-1,0,0,-1)),(8,(0,0,-1,0,-1,0)),(2,(0,1,-1,0,-1,-1)),(10,(-1,0,-1,-1,0,0)),(10,(-1,-1,0,1,0,0)),(248,(-1,-1,0,0,0,0)),(40,(-1,0,0,0,0,-1))]
def typedRow72 : Residual := [(40,(0,0,0,0,-1,-1)),(10,(-1,-1,0,-1,0,0)),(32,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,-1,0,0))]
def SixGap5CertRow9 : CertRow := ([(2,(0,1,0,1,0,-1),(1,-1,0,0,-1,0)),(62,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(2,(0,1,0,-1,0,-1),(1,-1,0,0,-1,0)),(48,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(10,(0,0,-1,-1,0,0),(0,0,0,0,0,-1)),(2,(1,-1,0,0,-1,0),(-1,0,0,1,0,0)),(84,(0,-1,0,0,0,0),(0,0,0,0,-1,0)),(2,(1,-1,0,0,-1,0),(-1,0,0,-1,0,0)),(8,(0,1,-1,0,0,-1),(-1,-1,0,0,0,0)),(8,(1,0,-1,0,-1,0),(-1,-1,0,0,0,0)),(10,(1,1,-1,0,-1,-1),(-1,-1,0,0,0,0))],((typedRow69++typedRow70)++(typedRow71++typedRow72)))
def SixPartition5R9PLLLRaw : LPoly := [(1,(-1,-1,-1,-1,0,0)),(16,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(6,(-1,-1,0,-1,1,1)),(150,(-1,-1,0,0,0,0)),(53,(-1,-1,0,0,0,1)),(166,(-1,-1,0,0,1,1)),(5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(6,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(16,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(5,(-1,0,-1,-1,0,0)),(5,(-1,0,-1,-1,1,0)),(-4,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0))]
def SixPartition5R9PLLLVal : LPoly := [(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]

def SixPartition5R9PLLRRaw : LPoly := [(29,(-1,0,-1,0,1,0)),(61,(-1,0,0,-1,0,0)),(51,(-1,0,0,-1,1,0)),(-1,(-1,0,0,-1,1,1)),(20,(-1,0,0,0,0,-1)),(843,(-1,0,0,0,0,0)),(697,(-1,0,0,0,1,0)),(-31,(-1,0,0,0,1,1)),(61,(-1,0,0,1,0,0)),(51,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(21,(-1,0,1,0,0,0)),(29,(-1,0,1,0,1,0)),(12,(-1,0,1,0,1,1)),(5,(-1,0,1,1,0,0)),(5,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(4,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1))]
def SixPartition5R9PLLRVal : LPoly := [(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0)),(29,(1,0,1,0,-1,0))]

def SixPartition5R9PLLRaw : LPoly := SixPartition5R9PLLLRaw++SixPartition5R9PLLRRaw
def typedRow73 : LPoly := [(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0)),(29,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0))]
def typedRow74 : LPoly := [(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition5R9PLLVal : LPoly := (typedRow73++typedRow74)

def SixPartition5R9PLRLRaw : LPoly := [(4,(-1,1,0,-1,1,0)),(53,(-1,1,0,0,0,-1)),(101,(-1,1,0,0,1,0)),(1,(-1,1,0,1,0,-1)),(4,(-1,1,0,1,1,0)),(12,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(21,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(86,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(35,(0,-1,0,-1,0,0)),(67,(0,-1,0,-1,0,1)),(-42,(0,-1,0,0,-1,0)),(543,(0,-1,0,0,0,0)),(758,(0,-1,0,0,0,1)),(26,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,-1,0)),(35,(0,-1,0,1,0,0))]
def SixPartition5R9PLRLVal : LPoly := [(35,(0,1,0,-1,0,0)),(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0)),(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0))]

def SixPartition5R9PLRRRaw : LPoly := [(67,(0,-1,0,1,0,1)),(99,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(25,(0,-1,1,1,0,1)),(-5,(0,0,-1,-1,0,-1)),(183,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-24,(0,0,-1,0,0,-1)),(443,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(6,(0,0,0,-1,-1,0)),(5,(0,0,0,-1,0,-1)),(1168,(0,0,0,-1,0,0)),(5,(0,0,0,-1,0,1)),(6,(0,0,0,-1,1,0)),(20,(0,0,0,0,-1,-1)),(181,(0,0,0,0,-1,0)),(110,(0,0,0,0,0,-1))]
def SixPartition5R9PLRRVal : LPoly := [(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0)),(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1)),(67,(0,1,0,-1,0,-1))]

def SixPartition5R9PLRRaw : LPoly := SixPartition5R9PLRLRaw++SixPartition5R9PLRRRaw
def typedRow75 : LPoly := [(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0)),(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1)),(67,(0,1,0,-1,0,-1)),(35,(0,1,0,-1,0,0))]
def typedRow76 : LPoly := [(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0)),(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0))]
def SixPartition5R9PLRVal : LPoly := (typedRow75++typedRow76)

def SixPartition5R9PLRaw : LPoly := SixPartition5R9PLLRaw++SixPartition5R9PLRRaw
def typedRow77 : LPoly := [(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0)),(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1)),(67,(0,1,0,-1,0,-1)),(35,(0,1,0,-1,0,0))]
def typedRow78 : LPoly := [(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0)),(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1))]
def typedRow79 : LPoly := [(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0)),(29,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0))]
def typedRow80 : LPoly := [(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition5R9PLVal : LPoly := ((typedRow77++typedRow78)++(typedRow79++typedRow80))

def SixPartition5R9PRLLRaw : LPoly := [(10281,(0,0,0,0,0,0)),(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0)),(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1))]
def SixPartition5R9PRLLVal : LPoly := [(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0)),(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1))]

def SixPartition5R9PRLRRaw : LPoly := [(67,(0,1,0,-1,0,-1)),(35,(0,1,0,-1,0,0)),(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0)),(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1))]
def SixPartition5R9PRLRVal : LPoly := [(67,(0,1,0,-1,0,-1)),(35,(0,1,0,-1,0,0)),(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0)),(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1))]

def SixPartition5R9PRLRaw : LPoly := SixPartition5R9PRLLRaw++SixPartition5R9PRLRRaw
def typedRow81 : LPoly := [(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0)),(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1)),(67,(0,1,0,-1,0,-1)),(35,(0,1,0,-1,0,0))]
def typedRow82 : LPoly := [(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0)),(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1))]
def SixPartition5R9PRLVal : LPoly := (typedRow81++typedRow82)

def SixPartition5R9PRRLRaw : LPoly := [(4,(1,-1,0,1,-1,0)),(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0))]
def SixPartition5R9PRRLVal : LPoly := [(4,(1,-1,0,1,-1,0)),(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0))]

def SixPartition5R9PRRRRaw : LPoly := [(29,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition5R9PRRRVal : LPoly := [(29,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]

def SixPartition5R9PRRRaw : LPoly := SixPartition5R9PRRLRaw++SixPartition5R9PRRRRaw
def typedRow83 : LPoly := [(4,(1,-1,0,1,-1,0)),(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0)),(29,(1,0,1,0,-1,0))]
def typedRow84 : LPoly := [(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition5R9PRRVal : LPoly := (typedRow83++typedRow84)

def SixPartition5R9PRRaw : LPoly := SixPartition5R9PRLRaw++SixPartition5R9PRRRaw
def typedRow85 : LPoly := [(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0)),(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1)),(67,(0,1,0,-1,0,-1)),(35,(0,1,0,-1,0,0))]
def typedRow86 : LPoly := [(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0)),(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1))]
def typedRow87 : LPoly := [(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1)),(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0)),(29,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0))]
def typedRow88 : LPoly := [(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def SixPartition5R9PRVal : LPoly := ((typedRow85++typedRow86)++(typedRow87++typedRow88))

def SixPartition5R9PRaw : LPoly := SixPartition5R9PLRaw++SixPartition5R9PRRaw
def typedRow89 : LPoly := [(220,(0,0,0,0,0,1)),(362,(0,0,0,0,1,0)),(40,(0,0,0,0,1,1)),(12,(0,0,0,1,-1,0)),(10,(0,0,0,1,0,-1)),(2336,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(8,(0,0,1,0,-1,0)),(886,(0,0,1,0,0,0)),(-48,(0,0,1,0,0,1)),(8,(0,0,1,0,1,0)),(-10,(0,0,1,0,1,1)),(366,(0,0,1,1,0,0)),(-10,(0,0,1,1,0,1)),(50,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(198,(0,1,-1,0,0,-1)),(134,(0,1,0,-1,0,-1)),(70,(0,1,0,-1,0,0))]
def typedRow90 : LPoly := [(-2,(0,1,0,-1,1,0)),(52,(0,1,0,0,-1,-1)),(1516,(0,1,0,0,0,-1)),(1086,(0,1,0,0,0,0)),(-84,(0,1,0,0,1,0)),(134,(0,1,0,1,0,-1)),(70,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(172,(0,1,1,0,0,0)),(-8,(0,1,1,0,1,0)),(42,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,-1,0)),(24,(1,-1,-1,0,-1,0)),(8,(1,-1,0,-1,-1,0)),(2,(1,-1,0,-1,0,1)),(202,(1,-1,0,0,-1,0)),(106,(1,-1,0,0,0,1)),(8,(1,-1,0,1,-1,0)),(2,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1))]
def typedRow91 : LPoly := [(2,(1,0,-1,-1,-1,-1)),(10,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(24,(1,0,-1,0,-1,-1)),(58,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(102,(1,0,0,-1,-1,0)),(122,(1,0,0,-1,0,0)),(-62,(1,0,0,0,-1,-1)),(1394,(1,0,0,0,-1,0)),(1686,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,-1)),(102,(1,0,0,1,-1,0)),(122,(1,0,0,1,0,0)),(58,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(-8,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,0))]
def typedRow92 : LPoly := [(10,(1,0,1,1,0,0)),(2,(1,1,-1,-1,-1,-1)),(32,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,0,-1)),(12,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(10,(1,1,0,-1,0,0)),(332,(1,1,0,0,-1,-1)),(106,(1,1,0,0,0,-1)),(300,(1,1,0,0,0,0)),(12,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(32,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition5R9PVal : LPoly := ((typedRow89++typedRow90)++(typedRow91++typedRow92))

def typedRow93 : LPoly := [(4,(0,1,0,1,0,-1)),(4,(1,-1,0,0,-1,0)),(-2,(1,0,0,1,-1,-1)),(124,(1,1,0,0,-1,-1)),(124,(0,-1,0,0,0,0)),(-62,(1,0,0,0,-1,-1)),(4,(0,1,0,-1,0,-1)),(4,(1,-1,0,0,-1,0)),(-2,(1,0,0,-1,-1,-1)),(96,(0,1,-1,0,0,-1)),(96,(0,-1,0,0,0,0)),(-48,(0,0,-1,0,0,-1)),(20,(0,0,-1,-1,0,0)),(20,(0,0,0,0,0,-1)),(-10,(0,0,-1,-1,0,-1)),(4,(1,-1,0,0,-1,0)),(4,(-1,0,0,1,0,0)),(-2,(0,-1,0,1,-1,0)),(168,(0,-1,0,0,0,0)),(168,(0,0,0,0,-1,0))]
def typedRow94 : LPoly := [(-84,(0,-1,0,0,-1,0)),(4,(1,-1,0,0,-1,0)),(4,(-1,0,0,-1,0,0)),(-2,(0,-1,0,-1,-1,0))]
def SixPartition5R9QLLRaw : LPoly := (typedRow93++typedRow94)
def SixPartition5R9QLLVal : LPoly := [(20,(0,0,0,0,0,1)),(168,(0,0,0,0,1,0)),(-48,(0,0,1,0,0,1)),(20,(0,0,1,1,0,0)),(-10,(0,0,1,1,0,1)),(96,(0,1,-1,0,0,-1)),(4,(0,1,0,-1,0,-1)),(-2,(0,1,0,-1,1,0)),(388,(0,1,0,0,0,0)),(-84,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(-2,(0,1,0,1,1,0)),(16,(1,-1,0,0,-1,0)),(-2,(1,0,0,-1,-1,-1)),(4,(1,0,0,-1,0,0)),(-62,(1,0,0,0,-1,-1)),(-2,(1,0,0,1,-1,-1)),(4,(1,0,0,1,0,0)),(124,(1,1,0,0,-1,-1))]

def typedRow95 : LPoly := [(16,(0,1,-1,0,0,-1)),(16,(-1,-1,0,0,0,0)),(-8,(-1,0,-1,0,0,-1)),(16,(1,0,-1,0,-1,0)),(16,(-1,-1,0,0,0,0)),(-8,(0,-1,-1,0,-1,0)),(20,(1,1,-1,0,-1,-1)),(20,(-1,-1,0,0,0,0)),(-10,(0,0,-1,0,-1,-1)),(1516,(0,1,0,0,0,-1)),(1394,(1,0,0,0,-1,0)),(208,(1,1,0,0,-1,-1)),(12,(-1,-1,0,-1,1,1)),(102,(-1,0,0,-1,1,0)),(130,(0,-1,0,-1,0,1)),(2336,(0,0,0,-1,0,0)),(130,(0,1,0,-1,0,-1)),(102,(1,0,0,-1,-1,0)),(12,(1,1,0,-1,-1,-1)),(58,(-1,0,-1,0,1,0))]
def typedRow96 : LPoly := [(886,(0,0,-1,0,0,0)),(86,(0,1,-1,0,0,-1)),(42,(1,0,-1,0,-1,0)),(12,(1,1,-1,0,-1,-1))]
def SixPartition5R9QLRRaw : LPoly := (typedRow95++typedRow96)
def SixPartition5R9QLRVal : LPoly := [(2336,(0,0,0,1,0,0)),(886,(0,0,1,0,0,0)),(-10,(0,0,1,0,1,1)),(102,(0,1,-1,0,0,-1)),(130,(0,1,0,-1,0,-1)),(1516,(0,1,0,0,0,-1)),(130,(0,1,0,1,0,-1)),(-8,(0,1,1,0,1,0)),(58,(1,0,-1,0,-1,0)),(102,(1,0,0,-1,-1,0)),(1394,(1,0,0,0,-1,0)),(102,(1,0,0,1,-1,0)),(58,(1,0,1,0,-1,0)),(-8,(1,0,1,0,0,1)),(32,(1,1,-1,0,-1,-1)),(12,(1,1,0,-1,-1,-1)),(208,(1,1,0,0,-1,-1)),(52,(1,1,0,0,0,0)),(12,(1,1,0,1,-1,-1))]

def SixPartition5R9QLRaw : LPoly := SixPartition5R9QLLRaw++SixPartition5R9QLRRaw
def typedRow97 : LPoly := [(20,(0,0,0,0,0,1)),(168,(0,0,0,0,1,0)),(2336,(0,0,0,1,0,0)),(886,(0,0,1,0,0,0)),(-48,(0,0,1,0,0,1)),(-10,(0,0,1,0,1,1)),(20,(0,0,1,1,0,0)),(-10,(0,0,1,1,0,1)),(198,(0,1,-1,0,0,-1)),(134,(0,1,0,-1,0,-1)),(-2,(0,1,0,-1,1,0)),(1516,(0,1,0,0,0,-1)),(388,(0,1,0,0,0,0)),(-84,(0,1,0,0,1,0)),(134,(0,1,0,1,0,-1)),(-2,(0,1,0,1,1,0)),(-8,(0,1,1,0,1,0)),(16,(1,-1,0,0,-1,0)),(58,(1,0,-1,0,-1,0)),(-2,(1,0,0,-1,-1,-1))]
def typedRow98 : LPoly := [(102,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(-62,(1,0,0,0,-1,-1)),(1394,(1,0,0,0,-1,0)),(-2,(1,0,0,1,-1,-1)),(102,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0)),(58,(1,0,1,0,-1,0)),(-8,(1,0,1,0,0,1)),(32,(1,1,-1,0,-1,-1)),(12,(1,1,0,-1,-1,-1)),(332,(1,1,0,0,-1,-1)),(52,(1,1,0,0,0,0)),(12,(1,1,0,1,-1,-1))]
def SixPartition5R9QLVal : LPoly := (typedRow97++typedRow98)

def typedRow99 : LPoly := [(10,(-1,0,-1,-1,1,0)),(346,(0,0,-1,-1,0,0)),(50,(0,1,-1,-1,0,-1)),(10,(1,0,-1,-1,-1,0)),(2,(1,1,-1,-1,-1,-1)),(70,(0,-1,0,1,0,0)),(10,(0,0,0,1,0,-1)),(8,(1,-1,0,1,-1,0)),(698,(0,-1,0,0,0,0)),(200,(0,0,0,0,0,-1)),(186,(1,-1,0,0,-1,0)),(70,(0,-1,0,-1,0,0)),(10,(0,0,0,-1,0,-1)),(8,(1,-1,0,-1,-1,0)),(172,(0,-1,-1,0,0,0)),(24,(1,-1,-1,0,-1,0)),(24,(1,0,-1,0,-1,-1)),(42,(0,-1,-1,-1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,0,-1,-1,-1,-1))]
def typedRow100 : LPoly := [(10,(-1,0,1,1,0,0)),(8,(-1,-1,1,0,0,1)),(42,(-1,0,1,0,0,0)),(8,(0,0,1,0,-1,0))]
def SixPartition5R9QRLRaw : LPoly := (typedRow99++typedRow100)
def typedRow101 : LPoly := [(200,(0,0,0,0,0,1)),(10,(0,0,0,1,0,-1)),(10,(0,0,0,1,0,1)),(8,(0,0,1,0,-1,0)),(346,(0,0,1,1,0,0)),(50,(0,1,-1,-1,0,-1)),(70,(0,1,0,-1,0,0)),(698,(0,1,0,0,0,0)),(70,(0,1,0,1,0,0)),(172,(0,1,1,0,0,0)),(42,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,-1,0)),(24,(1,-1,-1,0,-1,0)),(8,(1,-1,0,-1,-1,0)),(186,(1,-1,0,0,-1,0)),(8,(1,-1,0,1,-1,0)),(2,(1,0,-1,-1,-1,-1)),(10,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(24,(1,0,-1,0,-1,-1))]
def typedRow102 : LPoly := [(42,(1,0,-1,0,0,0)),(10,(1,0,1,1,-1,0)),(2,(1,1,-1,-1,-1,-1)),(8,(1,1,-1,0,0,-1))]
def SixPartition5R9QRLVal : LPoly := (typedRow101++typedRow102)

def typedRow103 : LPoly := [(2,(-1,-1,0,1,0,1)),(118,(-1,0,0,1,0,0)),(2,(-1,1,0,1,0,-1)),(12,(0,0,0,1,-1,0)),(106,(-1,-1,0,0,0,1)),(1686,(-1,0,0,0,0,0)),(106,(-1,1,0,0,0,-1)),(194,(0,0,0,0,-1,0)),(52,(0,1,0,0,-1,-1)),(2,(-1,-1,0,-1,0,1)),(118,(-1,0,0,-1,0,0)),(2,(-1,1,0,-1,0,-1)),(12,(0,0,0,-1,-1,0)),(42,(-1,0,-1,0,0,0)),(8,(-1,1,-1,0,0,-1)),(8,(0,0,-1,0,-1,0)),(2,(0,1,-1,0,-1,-1)),(10,(-1,0,-1,-1,0,0)),(10,(-1,-1,0,1,0,0)),(248,(-1,-1,0,0,0,0))]
def typedRow104 : LPoly := [(40,(-1,0,0,0,0,-1)),(40,(0,0,0,0,-1,-1)),(10,(-1,-1,0,-1,0,0)),(32,(-1,-1,-1,0,0,0)),(2,(-1,-1,-1,-1,0,0))]
def SixPartition5R9QRRRaw : LPoly := (typedRow103++typedRow104)
def typedRow105 : LPoly := [(194,(0,0,0,0,1,0)),(40,(0,0,0,0,1,1)),(12,(0,0,0,1,-1,0)),(12,(0,0,0,1,1,0)),(8,(0,0,1,0,1,0)),(2,(0,1,-1,0,-1,-1)),(52,(0,1,0,0,-1,-1)),(2,(1,-1,0,-1,0,1)),(106,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(118,(1,0,0,-1,0,0)),(1686,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(118,(1,0,0,1,0,0)),(42,(1,0,1,0,0,0)),(10,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,-1)),(10,(1,1,0,-1,0,0)),(106,(1,1,0,0,0,-1))]
def typedRow106 : LPoly := [(248,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(32,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition5R9QRRVal : LPoly := (typedRow105++typedRow106)

def SixPartition5R9QRRaw : LPoly := SixPartition5R9QRLRaw++SixPartition5R9QRRRaw
def typedRow107 : LPoly := [(200,(0,0,0,0,0,1)),(194,(0,0,0,0,1,0)),(40,(0,0,0,0,1,1)),(12,(0,0,0,1,-1,0)),(10,(0,0,0,1,0,-1)),(10,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(8,(0,0,1,0,-1,0)),(8,(0,0,1,0,1,0)),(346,(0,0,1,1,0,0)),(50,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(70,(0,1,0,-1,0,0)),(52,(0,1,0,0,-1,-1)),(698,(0,1,0,0,0,0)),(70,(0,1,0,1,0,0)),(172,(0,1,1,0,0,0)),(42,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,-1,0)),(24,(1,-1,-1,0,-1,0))]
def typedRow108 : LPoly := [(8,(1,-1,0,-1,-1,0)),(2,(1,-1,0,-1,0,1)),(186,(1,-1,0,0,-1,0)),(106,(1,-1,0,0,0,1)),(8,(1,-1,0,1,-1,0)),(2,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(2,(1,0,-1,-1,-1,-1)),(10,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(24,(1,0,-1,0,-1,-1)),(42,(1,0,-1,0,0,0)),(118,(1,0,0,-1,0,0)),(1686,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(118,(1,0,0,1,0,0)),(42,(1,0,1,0,0,0)),(10,(1,0,1,1,-1,0)),(10,(1,0,1,1,0,0)),(2,(1,1,-1,-1,-1,-1))]
def typedRow109 : LPoly := [(8,(1,1,-1,0,0,-1)),(2,(1,1,0,-1,0,-1)),(10,(1,1,0,-1,0,0)),(106,(1,1,0,0,0,-1)),(248,(1,1,0,0,0,0)),(2,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(32,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition5R9QRVal : LPoly := (typedRow107++(typedRow108++typedRow109))

def SixPartition5R9QRaw : LPoly := SixPartition5R9QLRaw++SixPartition5R9QRRaw
def typedRow110 : LPoly := [(220,(0,0,0,0,0,1)),(362,(0,0,0,0,1,0)),(40,(0,0,0,0,1,1)),(12,(0,0,0,1,-1,0)),(10,(0,0,0,1,0,-1)),(2336,(0,0,0,1,0,0)),(10,(0,0,0,1,0,1)),(12,(0,0,0,1,1,0)),(8,(0,0,1,0,-1,0)),(886,(0,0,1,0,0,0)),(-48,(0,0,1,0,0,1)),(8,(0,0,1,0,1,0)),(-10,(0,0,1,0,1,1)),(366,(0,0,1,1,0,0)),(-10,(0,0,1,1,0,1)),(50,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(198,(0,1,-1,0,0,-1)),(134,(0,1,0,-1,0,-1)),(70,(0,1,0,-1,0,0))]
def typedRow111 : LPoly := [(-2,(0,1,0,-1,1,0)),(52,(0,1,0,0,-1,-1)),(1516,(0,1,0,0,0,-1)),(1086,(0,1,0,0,0,0)),(-84,(0,1,0,0,1,0)),(134,(0,1,0,1,0,-1)),(70,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(172,(0,1,1,0,0,0)),(-8,(0,1,1,0,1,0)),(42,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,-1,0)),(24,(1,-1,-1,0,-1,0)),(8,(1,-1,0,-1,-1,0)),(2,(1,-1,0,-1,0,1)),(202,(1,-1,0,0,-1,0)),(106,(1,-1,0,0,0,1)),(8,(1,-1,0,1,-1,0)),(2,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1))]
def typedRow112 : LPoly := [(2,(1,0,-1,-1,-1,-1)),(10,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(24,(1,0,-1,0,-1,-1)),(58,(1,0,-1,0,-1,0)),(42,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(102,(1,0,0,-1,-1,0)),(122,(1,0,0,-1,0,0)),(-62,(1,0,0,0,-1,-1)),(1394,(1,0,0,0,-1,0)),(1686,(1,0,0,0,0,0)),(40,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,-1)),(102,(1,0,0,1,-1,0)),(122,(1,0,0,1,0,0)),(58,(1,0,1,0,-1,0)),(42,(1,0,1,0,0,0)),(-8,(1,0,1,0,0,1)),(10,(1,0,1,1,-1,0))]
def typedRow113 : LPoly := [(10,(1,0,1,1,0,0)),(2,(1,1,-1,-1,-1,-1)),(32,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,0,-1)),(12,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(10,(1,1,0,-1,0,0)),(332,(1,1,0,0,-1,-1)),(106,(1,1,0,0,0,-1)),(300,(1,1,0,0,0,0)),(12,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(10,(1,1,0,1,0,0)),(32,(1,1,1,0,0,0)),(2,(1,1,1,1,0,0))]
def SixPartition5R9QVal : LPoly := ((typedRow110++typedRow111)++(typedRow112++typedRow113))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PLLLEq : normGapFuel 148 SixPartition5R9PLLLRaw = SixPartition5R9PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PLLREq : normGapFuel 148 SixPartition5R9PLLRRaw = SixPartition5R9PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PLLEq : normGapFuel 149 SixPartition5R9PLLRaw = SixPartition5R9PLLVal := by
  change addLP (normGapFuel 148 SixPartition5R9PLLLRaw) (normGapFuel 148 SixPartition5R9PLLRRaw) = SixPartition5R9PLLVal
  rw [SixPartition5R9PLLLEq,SixPartition5R9PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PLRLEq : normGapFuel 148 SixPartition5R9PLRLRaw = SixPartition5R9PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PLRREq : normGapFuel 148 SixPartition5R9PLRRRaw = SixPartition5R9PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PLREq : normGapFuel 149 SixPartition5R9PLRRaw = SixPartition5R9PLRVal := by
  change addLP (normGapFuel 148 SixPartition5R9PLRLRaw) (normGapFuel 148 SixPartition5R9PLRRRaw) = SixPartition5R9PLRVal
  rw [SixPartition5R9PLRLEq,SixPartition5R9PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PLEq : normGapFuel 150 SixPartition5R9PLRaw = SixPartition5R9PLVal := by
  change addLP (normGapFuel 149 SixPartition5R9PLLRaw) (normGapFuel 149 SixPartition5R9PLRRaw) = SixPartition5R9PLVal
  rw [SixPartition5R9PLLEq,SixPartition5R9PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PRLLEq : normGapFuel 148 SixPartition5R9PRLLRaw = SixPartition5R9PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PRLREq : normGapFuel 148 SixPartition5R9PRLRRaw = SixPartition5R9PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PRLEq : normGapFuel 149 SixPartition5R9PRLRaw = SixPartition5R9PRLVal := by
  change addLP (normGapFuel 148 SixPartition5R9PRLLRaw) (normGapFuel 148 SixPartition5R9PRLRRaw) = SixPartition5R9PRLVal
  rw [SixPartition5R9PRLLEq,SixPartition5R9PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PRRLEq : normGapFuel 148 SixPartition5R9PRRLRaw = SixPartition5R9PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PRRREq : normGapFuel 148 SixPartition5R9PRRRRaw = SixPartition5R9PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PRREq : normGapFuel 149 SixPartition5R9PRRRaw = SixPartition5R9PRRVal := by
  change addLP (normGapFuel 148 SixPartition5R9PRRLRaw) (normGapFuel 148 SixPartition5R9PRRRRaw) = SixPartition5R9PRRVal
  rw [SixPartition5R9PRRLEq,SixPartition5R9PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PREq : normGapFuel 150 SixPartition5R9PRRaw = SixPartition5R9PRVal := by
  change addLP (normGapFuel 149 SixPartition5R9PRLRaw) (normGapFuel 149 SixPartition5R9PRRRaw) = SixPartition5R9PRVal
  rw [SixPartition5R9PRLEq,SixPartition5R9PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9PEq : normGapFuel 151 SixPartition5R9PRaw = SixPartition5R9PVal := by
  change addLP (normGapFuel 150 SixPartition5R9PLRaw) (normGapFuel 150 SixPartition5R9PRRaw) = SixPartition5R9PVal
  rw [SixPartition5R9PLEq,SixPartition5R9PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9QLLEq : normGapFuel 95 SixPartition5R9QLLRaw = SixPartition5R9QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9QLREq : normGapFuel 95 SixPartition5R9QLRRaw = SixPartition5R9QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9QLEq : normGapFuel 96 SixPartition5R9QLRaw = SixPartition5R9QLVal := by
  change addLP (normGapFuel 95 SixPartition5R9QLLRaw) (normGapFuel 95 SixPartition5R9QLRRaw) = SixPartition5R9QLVal
  rw [SixPartition5R9QLLEq,SixPartition5R9QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9QRLEq : normGapFuel 95 SixPartition5R9QRLRaw = SixPartition5R9QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9QRREq : normGapFuel 95 SixPartition5R9QRRRaw = SixPartition5R9QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9QREq : normGapFuel 96 SixPartition5R9QRRaw = SixPartition5R9QRVal := by
  change addLP (normGapFuel 95 SixPartition5R9QRLRaw) (normGapFuel 95 SixPartition5R9QRRRaw) = SixPartition5R9QRVal
  rw [SixPartition5R9QRLEq,SixPartition5R9QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R9QEq : normGapFuel 97 SixPartition5R9QRaw = SixPartition5R9QVal := by
  change addLP (normGapFuel 96 SixPartition5R9QLRaw) (normGapFuel 96 SixPartition5R9QRRaw) = SixPartition5R9QVal
  rw [SixPartition5R9QLEq,SixPartition5R9QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow9 : normGapLP SixGap5Row9=normGapLP (compLP SixGap5CertRow9.1 SixGap5CertRow9.2) := by
  change normGapFuel 151 SixPartition5R9PRaw=normGapFuel 97 SixPartition5R9QRaw
  rw [SixPartition5R9PEq,SixPartition5R9QEq]
  rfl

def typedRow114 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(10,(-1,-1,0,-1,1,1)),(65,(-1,-1,0,0,0,0)),(34,(-1,-1,0,0,0,1)),(78,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(10,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(13,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,0,1)),(4,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(5,(-1,0,-1,-1,0,0)),(7,(-1,0,-1,-1,1,0)),(-4,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0))]
def typedRow115 : LPoly := [(16,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,-1)),(33,(-1,0,0,-1,0,0)),(28,(-1,0,0,-1,1,0)),(-2,(-1,0,0,-1,1,1)),(18,(-1,0,0,0,0,-1)),(227,(-1,0,0,0,0,0)),(188,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(1,(-1,0,0,1,0,-1)),(33,(-1,0,0,1,0,0)),(28,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(8,(-1,0,1,0,0,0)),(16,(-1,0,1,0,1,0)),(9,(-1,0,1,0,1,1)),(5,(-1,0,1,1,0,0)),(7,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1))]
def typedRow116 : LPoly := [(4,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(4,(-1,1,0,-1,1,0)),(34,(-1,1,0,0,0,-1)),(35,(-1,1,0,0,1,0)),(3,(-1,1,0,1,0,-1)),(4,(-1,1,0,1,1,0)),(9,(-1,1,1,0,1,0)),(3,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0)),(20,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(35,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,-1,0)),(15,(0,-1,0,-1,0,0)),(42,(0,-1,0,-1,0,1)),(1,(0,-1,0,-1,1,1)),(-17,(0,-1,0,0,-1,0)),(138,(0,-1,0,0,0,0)),(212,(0,-1,0,0,0,1))]
def typedRow117 : LPoly := [(27,(0,-1,0,0,1,1)),(-2,(0,-1,0,1,-1,0)),(15,(0,-1,0,1,0,0)),(42,(0,-1,0,1,0,1)),(1,(0,-1,0,1,1,1)),(38,(0,-1,1,0,0,1)),(3,(0,-1,1,0,1,1)),(23,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-6,(0,0,-1,-1,0,-1)),(83,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-9,(0,0,-1,0,0,-1)),(116,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0))]
def typedRow118 : LPoly := [(6,(0,0,0,-1,0,-1)),(312,(0,0,0,-1,0,0)),(6,(0,0,0,-1,0,1)),(9,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,-1)),(76,(0,0,0,0,-1,0)),(43,(0,0,0,0,0,-1)),(1693,(0,0,0,0,0,0)),(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0))]
def typedRow119 : LPoly := [(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(23,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0))]
def typedRow120 : LPoly := [(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(9,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(3,(1,-1,0,-1,0,1)),(35,(1,-1,0,0,-1,0)),(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0))]
def typedRow121 : LPoly := [(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,-1)),(28,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0))]
def typedRow122 : LPoly := [(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(10,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def SixGap5Row10 : LPoly := (((typedRow114++typedRow115)++(typedRow116++typedRow117))++((typedRow118++typedRow119)++(typedRow120++(typedRow121++typedRow122))))
def typedRow123 : Residual := [(424,(0,1,0,0,0,-1)),(376,(1,0,0,0,-1,0)),(116,(1,1,0,0,-1,-1)),(20,(-1,-1,0,-1,1,1)),(48,(-1,0,0,-1,1,0)),(76,(0,-1,0,-1,0,1)),(624,(0,0,0,-1,0,0)),(84,(0,1,0,-1,0,-1)),(56,(1,0,0,-1,-1,0)),(12,(1,1,0,-1,-1,-1)),(32,(-1,0,-1,0,1,0)),(232,(0,0,-1,0,0,0)),(24,(0,1,-1,0,0,-1)),(16,(1,0,-1,0,-1,0)),(26,(1,1,-1,0,-1,-1)),(14,(-1,0,-1,-1,1,0)),(142,(0,0,-1,-1,0,0)),(42,(0,1,-1,-1,0,-1)),(14,(1,0,-1,-1,-1,0)),(8,(1,1,-1,-1,-1,-1))]
def typedRow124 : Residual := [(30,(0,-1,0,1,0,0)),(12,(0,0,0,1,0,-1)),(8,(1,-1,0,1,-1,0)),(124,(0,-1,0,0,0,0)),(62,(0,0,0,0,0,-1)),(54,(1,-1,0,0,-1,0)),(30,(0,-1,0,-1,0,0)),(12,(0,0,0,-1,0,-1)),(8,(1,-1,0,-1,-1,0)),(42,(0,-1,-1,0,0,0)),(18,(1,-1,-1,0,-1,0)),(18,(1,0,-1,0,-1,-1)),(32,(0,-1,-1,-1,0,0)),(6,(1,-1,-1,-1,-1,0)),(6,(1,0,-1,-1,-1,-1)),(2,(-1,-1,1,1,0,1)),(10,(-1,0,1,1,0,0)),(2,(0,0,1,1,-1,0)),(8,(-1,-1,1,0,0,1)),(16,(-1,0,1,0,0,0))]
def typedRow125 : Residual := [(8,(0,0,1,0,-1,0)),(6,(-1,-1,0,1,0,1)),(66,(-1,0,0,1,0,0)),(6,(-1,1,0,1,0,-1)),(18,(0,0,0,1,-1,0)),(2,(0,1,0,1,-1,-1)),(68,(-1,-1,0,0,0,1)),(454,(-1,0,0,0,0,0)),(68,(-1,1,0,0,0,-1)),(80,(0,0,0,0,-1,0)),(22,(0,1,0,0,-1,-1)),(6,(-1,-1,0,-1,0,1)),(58,(-1,0,0,-1,0,0)),(6,(-1,1,0,-1,0,-1)),(18,(0,0,0,-1,-1,0)),(2,(0,1,0,-1,-1,-1)),(16,(-1,0,-1,0,0,0)),(8,(-1,1,-1,0,0,-1)),(8,(0,0,-1,0,-1,0)),(6,(0,1,-1,0,-1,-1))]
def typedRow126 : Residual := [(10,(-1,0,-1,-1,0,0)),(2,(-1,1,-1,-1,0,-1)),(2,(0,0,-1,-1,-1,0)),(12,(-1,-1,0,1,0,0)),(2,(-1,0,0,1,0,-1)),(2,(0,0,0,1,-1,-1)),(86,(-1,-1,0,0,0,0)),(36,(-1,0,0,0,0,-1)),(36,(0,0,0,0,-1,-1)),(12,(-1,-1,0,-1,0,0)),(2,(-1,0,0,-1,0,-1)),(2,(0,0,0,-1,-1,-1)),(26,(-1,-1,-1,0,0,0)),(8,(-1,-1,-1,-1,0,0))]
def SixGap5CertRow10 : CertRow := ([(4,(0,1,0,1,0,-1),(1,-1,0,0,-1,0)),(20,(1,1,0,0,-1,-1),(0,-1,0,0,0,0)),(4,(1,1,0,-1,-1,-1),(0,-1,0,0,0,0)),(18,(0,1,-1,0,0,-1),(0,-1,0,0,0,0)),(12,(0,0,-1,-1,0,0),(0,0,0,0,0,-1)),(4,(1,0,0,1,-1,0),(-1,-1,0,0,0,0)),(34,(0,-1,0,0,0,0),(0,0,0,0,-1,0)),(4,(1,-1,0,0,-1,0),(-1,0,0,-1,0,0)),(8,(0,1,-1,0,0,-1),(-1,-1,0,0,0,0)),(8,(1,0,-1,0,-1,0),(-1,-1,0,0,0,0)),(14,(0,-1,-1,0,0,0),(0,1,0,0,-1,-1)),(2,(0,1,-1,-1,0,-1),(-1,-1,0,0,0,0)),(2,(0,-1,-1,-1,0,0),(0,0,0,0,-1,0)),(2,(0,-1,-1,-1,0,0),(0,1,0,0,-1,-1))],((typedRow123++typedRow124)++(typedRow125++typedRow126)))
def typedRow127 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(10,(-1,-1,0,-1,1,1)),(65,(-1,-1,0,0,0,0)),(34,(-1,-1,0,0,0,1)),(78,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(10,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(13,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,0,1)),(4,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(5,(-1,0,-1,-1,0,0)),(7,(-1,0,-1,-1,1,0)),(-4,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0))]
def typedRow128 : LPoly := [(16,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,-1))]
def SixPartition5R10PLLLRaw : LPoly := (typedRow127++typedRow128)
def typedRow129 : LPoly := [(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(10,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0))]
def typedRow130 : LPoly := [(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def SixPartition5R10PLLLVal : LPoly := (typedRow129++typedRow130)

def typedRow131 : LPoly := [(33,(-1,0,0,-1,0,0)),(28,(-1,0,0,-1,1,0)),(-2,(-1,0,0,-1,1,1)),(18,(-1,0,0,0,0,-1)),(227,(-1,0,0,0,0,0)),(188,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(1,(-1,0,0,1,0,-1)),(33,(-1,0,0,1,0,0)),(28,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(8,(-1,0,1,0,0,0)),(16,(-1,0,1,0,1,0)),(9,(-1,0,1,0,1,1)),(5,(-1,0,1,1,0,0)),(7,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1)),(4,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1))]
def typedRow132 : LPoly := [(4,(-1,1,0,-1,1,0)),(34,(-1,1,0,0,0,-1))]
def SixPartition5R10PLLRRaw : LPoly := (typedRow131++typedRow132)
def typedRow133 : LPoly := [(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,-1))]
def typedRow134 : LPoly := [(28,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0))]
def SixPartition5R10PLLRVal : LPoly := (typedRow133++typedRow134)

def SixPartition5R10PLLRaw : LPoly := SixPartition5R10PLLLRaw++SixPartition5R10PLLRRaw
def typedRow135 : LPoly := [(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,-1))]
def typedRow136 : LPoly := [(28,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(10,(1,1,0,1,-1,-1))]
def typedRow137 : LPoly := [(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def SixPartition5R10PLLVal : LPoly := (typedRow135++(typedRow136++typedRow137))

def typedRow138 : LPoly := [(35,(-1,1,0,0,1,0)),(3,(-1,1,0,1,0,-1)),(4,(-1,1,0,1,1,0)),(9,(-1,1,1,0,1,0)),(3,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0)),(20,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(35,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,-1,0)),(15,(0,-1,0,-1,0,0)),(42,(0,-1,0,-1,0,1)),(1,(0,-1,0,-1,1,1)),(-17,(0,-1,0,0,-1,0)),(138,(0,-1,0,0,0,0)),(212,(0,-1,0,0,0,1)),(27,(0,-1,0,0,1,1)),(-2,(0,-1,0,1,-1,0)),(15,(0,-1,0,1,0,0)),(42,(0,-1,0,1,0,1))]
def typedRow139 : LPoly := [(1,(0,-1,0,1,1,1)),(38,(0,-1,1,0,0,1))]
def SixPartition5R10PLRLRaw : LPoly := (typedRow138++typedRow139)
def typedRow140 : LPoly := [(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0)),(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(9,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0))]
def typedRow141 : LPoly := [(3,(1,-1,0,-1,0,1)),(35,(1,-1,0,0,-1,0))]
def SixPartition5R10PLRLVal : LPoly := (typedRow140++typedRow141)

def typedRow142 : LPoly := [(3,(0,-1,1,0,1,1)),(23,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-6,(0,0,-1,-1,0,-1)),(83,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-9,(0,0,-1,0,0,-1)),(116,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(6,(0,0,0,-1,0,-1)),(312,(0,0,0,-1,0,0)),(6,(0,0,0,-1,0,1)),(9,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,-1))]
def typedRow143 : LPoly := [(76,(0,0,0,0,-1,0)),(43,(0,0,0,0,0,-1))]
def SixPartition5R10PLRRRaw : LPoly := (typedRow142++typedRow143)
def typedRow144 : LPoly := [(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0)),(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow145 : LPoly := [(23,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1))]
def SixPartition5R10PLRRVal : LPoly := (typedRow144++typedRow145)

def SixPartition5R10PLRRaw : LPoly := SixPartition5R10PLRLRaw++SixPartition5R10PLRRRaw
def typedRow146 : LPoly := [(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0)),(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow147 : LPoly := [(23,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0)),(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0))]
def typedRow148 : LPoly := [(9,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(3,(1,-1,0,-1,0,1)),(35,(1,-1,0,0,-1,0))]
def SixPartition5R10PLRVal : LPoly := (typedRow146++(typedRow147++typedRow148))

def SixPartition5R10PLRaw : LPoly := SixPartition5R10PLLRaw++SixPartition5R10PLRRaw
def typedRow149 : LPoly := [(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0)),(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow150 : LPoly := [(23,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0)),(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0))]
def typedRow151 : LPoly := [(9,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(3,(1,-1,0,-1,0,1)),(35,(1,-1,0,0,-1,0)),(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1))]
def typedRow152 : LPoly := [(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,-1)),(28,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0))]
def typedRow153 : LPoly := [(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(10,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def SixPartition5R10PLVal : LPoly := ((typedRow149++typedRow150)++(typedRow151++(typedRow152++typedRow153)))

def typedRow154 : LPoly := [(1693,(0,0,0,0,0,0)),(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0)),(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0))]
def typedRow155 : LPoly := [(-1,(0,0,1,1,1,1)),(23,(0,1,-1,-1,0,-1))]
def SixPartition5R10PRLLRaw : LPoly := (typedRow154++typedRow155)
def typedRow156 : LPoly := [(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0)),(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow157 : LPoly := [(23,(0,1,-1,-1,0,-1))]
def SixPartition5R10PRLLVal : LPoly := (typedRow156++typedRow157)

def typedRow158 : LPoly := [(3,(0,1,-1,0,-1,-1)),(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0)),(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(9,(1,-1,-1,0,-1,0))]
def typedRow159 : LPoly := [(4,(1,-1,0,-1,-1,0)),(3,(1,-1,0,-1,0,1))]
def SixPartition5R10PRLRRaw : LPoly := (typedRow158++typedRow159)
def typedRow160 : LPoly := [(3,(0,1,-1,0,-1,-1)),(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0)),(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(9,(1,-1,-1,0,-1,0))]
def typedRow161 : LPoly := [(4,(1,-1,0,-1,-1,0)),(3,(1,-1,0,-1,0,1))]
def SixPartition5R10PRLRVal : LPoly := (typedRow160++typedRow161)

def SixPartition5R10PRLRaw : LPoly := SixPartition5R10PRLLRaw++SixPartition5R10PRLRRaw
def typedRow162 : LPoly := [(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0)),(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow163 : LPoly := [(23,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0)),(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0))]
def typedRow164 : LPoly := [(9,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(3,(1,-1,0,-1,0,1))]
def SixPartition5R10PRLVal : LPoly := (typedRow162++(typedRow163++typedRow164))

def typedRow165 : LPoly := [(35,(1,-1,0,0,-1,0)),(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1))]
def typedRow166 : LPoly := [(-2,(1,0,0,1,-1,-1)),(28,(1,0,0,1,-1,0))]
def SixPartition5R10PRRLRaw : LPoly := (typedRow165++typedRow166)
def typedRow167 : LPoly := [(35,(1,-1,0,0,-1,0)),(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1))]
def typedRow168 : LPoly := [(-2,(1,0,0,1,-1,-1)),(28,(1,0,0,1,-1,0))]
def SixPartition5R10PRRLVal : LPoly := (typedRow167++typedRow168)

def typedRow169 : LPoly := [(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(10,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1))]
def typedRow170 : LPoly := [(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def SixPartition5R10PRRRRaw : LPoly := (typedRow169++typedRow170)
def typedRow171 : LPoly := [(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(10,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1))]
def typedRow172 : LPoly := [(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def SixPartition5R10PRRRVal : LPoly := (typedRow171++typedRow172)

def SixPartition5R10PRRRaw : LPoly := SixPartition5R10PRRLRaw++SixPartition5R10PRRRRaw
def typedRow173 : LPoly := [(35,(1,-1,0,0,-1,0)),(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1))]
def typedRow174 : LPoly := [(-2,(1,0,0,1,-1,-1)),(28,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0))]
def typedRow175 : LPoly := [(10,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def SixPartition5R10PRRVal : LPoly := (typedRow173++(typedRow174++typedRow175))

def SixPartition5R10PRRaw : LPoly := SixPartition5R10PRLRaw++SixPartition5R10PRRRaw
def typedRow176 : LPoly := [(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0)),(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1))]
def typedRow177 : LPoly := [(23,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0)),(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0))]
def typedRow178 : LPoly := [(9,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(3,(1,-1,0,-1,0,1)),(35,(1,-1,0,0,-1,0)),(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1))]
def typedRow179 : LPoly := [(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,-1)),(28,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0))]
def typedRow180 : LPoly := [(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(10,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def SixPartition5R10PRVal : LPoly := ((typedRow176++typedRow177)++(typedRow178++(typedRow179++typedRow180)))

def SixPartition5R10PRaw : LPoly := SixPartition5R10PLRaw++SixPartition5R10PRRaw
def typedRow181 : LPoly := [(86,(0,0,0,0,0,1)),(152,(0,0,0,0,1,0)),(36,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,-1)),(18,(0,0,0,1,-1,0)),(12,(0,0,0,1,0,-1)),(624,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(18,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(8,(0,0,1,0,-1,0)),(232,(0,0,1,0,0,0)),(-18,(0,0,1,0,0,1)),(8,(0,0,1,0,1,0)),(-14,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,0)),(166,(0,0,1,1,0,0)),(-12,(0,0,1,1,0,1)),(2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow182 : LPoly := [(46,(0,1,-1,-1,0,-1)),(6,(0,1,-1,0,-1,-1)),(76,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(84,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(-4,(0,1,0,-1,1,0)),(54,(0,1,0,0,-1,-1)),(424,(0,1,0,0,0,-1)),(276,(0,1,0,0,0,0)),(-34,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(84,(0,1,0,1,0,-1)),(30,(0,1,0,1,0,0)),(-4,(0,1,0,1,1,0)),(70,(0,1,1,0,0,0)),(-8,(0,1,1,0,1,0)),(40,(0,1,1,1,0,0)),(-2,(0,1,1,1,1,0)),(6,(1,-1,-1,-1,-1,0))]
def typedRow183 : LPoly := [(18,(1,-1,-1,0,-1,0)),(8,(1,-1,0,-1,-1,0)),(6,(1,-1,0,-1,0,1)),(70,(1,-1,0,0,-1,0)),(68,(1,-1,0,0,0,1)),(8,(1,-1,0,1,-1,0)),(6,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(6,(1,0,-1,-1,-1,-1)),(14,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(18,(1,0,-1,0,-1,-1)),(32,(1,0,-1,0,-1,0)),(16,(1,0,-1,0,0,0)),(-4,(1,0,0,-1,-1,-1)),(56,(1,0,0,-1,-1,0)),(66,(1,0,0,-1,0,0)),(2,(1,0,0,-1,0,1)),(-20,(1,0,0,0,-1,-1))]
def typedRow184 : LPoly := [(376,(1,0,0,0,-1,0)),(454,(1,0,0,0,0,0)),(36,(1,0,0,0,0,1)),(-4,(1,0,0,1,-1,-1)),(56,(1,0,0,1,-1,0)),(66,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(32,(1,0,1,0,-1,0)),(16,(1,0,1,0,0,0)),(-8,(1,0,1,0,0,1)),(14,(1,0,1,1,-1,0)),(10,(1,0,1,1,0,0)),(-2,(1,0,1,1,0,1)),(8,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,0,-1)),(26,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,0,-1)),(20,(1,1,0,-1,-1,-1)),(6,(1,1,0,-1,0,-1)),(12,(1,1,0,-1,0,0))]
def typedRow185 : LPoly := [(156,(1,1,0,0,-1,-1)),(68,(1,1,0,0,0,-1)),(130,(1,1,0,0,0,0)),(20,(1,1,0,1,-1,-1)),(6,(1,1,0,1,0,-1)),(12,(1,1,0,1,0,0)),(26,(1,1,1,0,0,0)),(8,(1,1,1,1,0,0))]
def SixPartition5R10PVal : LPoly := ((typedRow181++typedRow182)++(typedRow183++(typedRow184++typedRow185)))

def typedRow186 : LPoly := [(8,(0,1,0,1,0,-1)),(8,(1,-1,0,0,-1,0)),(-4,(1,0,0,1,-1,-1)),(40,(1,1,0,0,-1,-1)),(40,(0,-1,0,0,0,0)),(-20,(1,0,0,0,-1,-1)),(8,(1,1,0,-1,-1,-1)),(8,(0,-1,0,0,0,0)),(-4,(1,0,0,-1,-1,-1)),(36,(0,1,-1,0,0,-1)),(36,(0,-1,0,0,0,0)),(-18,(0,0,-1,0,0,-1)),(24,(0,0,-1,-1,0,0)),(24,(0,0,0,0,0,-1)),(-12,(0,0,-1,-1,0,-1)),(8,(1,0,0,1,-1,0)),(8,(-1,-1,0,0,0,0)),(-4,(0,-1,0,1,-1,0)),(68,(0,-1,0,0,0,0)),(68,(0,0,0,0,-1,0))]
def typedRow187 : LPoly := [(-34,(0,-1,0,0,-1,0)),(8,(1,-1,0,0,-1,0)),(8,(-1,0,0,-1,0,0)),(-4,(0,-1,0,-1,-1,0)),(16,(0,1,-1,0,0,-1)),(16,(-1,-1,0,0,0,0)),(-8,(-1,0,-1,0,0,-1)),(16,(1,0,-1,0,-1,0)),(16,(-1,-1,0,0,0,0))]
def SixPartition5R10QLLRaw : LPoly := (typedRow186++typedRow187)
def typedRow188 : LPoly := [(24,(0,0,0,0,0,1)),(68,(0,0,0,0,1,0)),(-18,(0,0,1,0,0,1)),(24,(0,0,1,1,0,0)),(-12,(0,0,1,1,0,1)),(52,(0,1,-1,0,0,-1)),(-4,(0,1,0,-1,1,0)),(152,(0,1,0,0,0,0)),(-34,(0,1,0,0,1,0)),(8,(0,1,0,1,0,-1)),(-4,(0,1,0,1,1,0)),(16,(1,-1,0,0,-1,0)),(16,(1,0,-1,0,-1,0)),(-4,(1,0,0,-1,-1,-1)),(-20,(1,0,0,0,-1,-1)),(-4,(1,0,0,1,-1,-1)),(8,(1,0,0,1,-1,0)),(8,(1,0,0,1,0,0)),(-8,(1,0,1,0,0,1)),(8,(1,1,0,-1,-1,-1))]
def typedRow189 : LPoly := [(40,(1,1,0,0,-1,-1)),(40,(1,1,0,0,0,0))]
def SixPartition5R10QLLVal : LPoly := (typedRow188++typedRow189)

def typedRow190 : LPoly := [(-8,(0,-1,-1,0,-1,0)),(28,(0,-1,-1,0,0,0)),(28,(0,1,0,0,-1,-1)),(-14,(0,0,-1,0,-1,-1)),(4,(0,1,-1,-1,0,-1)),(4,(-1,-1,0,0,0,0)),(-2,(-1,0,-1,-1,0,-1)),(4,(0,-1,-1,-1,0,0)),(4,(0,0,0,0,-1,0)),(-2,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,-1,0,0)),(4,(0,1,0,0,-1,-1)),(-2,(0,0,-1,-1,-1,-1)),(424,(0,1,0,0,0,-1)),(376,(1,0,0,0,-1,0)),(116,(1,1,0,0,-1,-1)),(20,(-1,-1,0,-1,1,1)),(48,(-1,0,0,-1,1,0)),(76,(0,-1,0,-1,0,1)),(624,(0,0,0,-1,0,0))]
def typedRow191 : LPoly := [(84,(0,1,0,-1,0,-1)),(56,(1,0,0,-1,-1,0)),(12,(1,1,0,-1,-1,-1)),(32,(-1,0,-1,0,1,0)),(232,(0,0,-1,0,0,0)),(24,(0,1,-1,0,0,-1)),(16,(1,0,-1,0,-1,0)),(26,(1,1,-1,0,-1,-1)),(14,(-1,0,-1,-1,1,0))]
def SixPartition5R10QLRRaw : LPoly := (typedRow190++typedRow191)
def typedRow192 : LPoly := [(4,(0,0,0,0,1,0)),(624,(0,0,0,1,0,0)),(232,(0,0,1,0,0,0)),(-14,(0,0,1,0,1,1)),(-2,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1)),(24,(0,1,-1,0,0,-1)),(84,(0,1,0,-1,0,-1)),(32,(0,1,0,0,-1,-1)),(424,(0,1,0,0,0,-1)),(76,(0,1,0,1,0,-1)),(28,(0,1,1,0,0,0)),(-8,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(-2,(0,1,1,1,1,0)),(16,(1,0,-1,0,-1,0)),(56,(1,0,0,-1,-1,0)),(376,(1,0,0,0,-1,0)),(48,(1,0,0,1,-1,0)),(32,(1,0,1,0,-1,0))]
def typedRow193 : LPoly := [(14,(1,0,1,1,-1,0)),(-2,(1,0,1,1,0,1)),(26,(1,1,-1,0,-1,-1)),(12,(1,1,0,-1,-1,-1)),(116,(1,1,0,0,-1,-1)),(4,(1,1,0,0,0,0)),(20,(1,1,0,1,-1,-1))]
def SixPartition5R10QLRVal : LPoly := (typedRow192++typedRow193)

def SixPartition5R10QLRaw : LPoly := SixPartition5R10QLLRaw++SixPartition5R10QLRRaw
def typedRow194 : LPoly := [(24,(0,0,0,0,0,1)),(72,(0,0,0,0,1,0)),(624,(0,0,0,1,0,0)),(232,(0,0,1,0,0,0)),(-18,(0,0,1,0,0,1)),(-14,(0,0,1,0,1,1)),(24,(0,0,1,1,0,0)),(-12,(0,0,1,1,0,1)),(-2,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1)),(76,(0,1,-1,0,0,-1)),(84,(0,1,0,-1,0,-1)),(-4,(0,1,0,-1,1,0)),(32,(0,1,0,0,-1,-1)),(424,(0,1,0,0,0,-1)),(152,(0,1,0,0,0,0)),(-34,(0,1,0,0,1,0)),(84,(0,1,0,1,0,-1)),(-4,(0,1,0,1,1,0)),(28,(0,1,1,0,0,0))]
def typedRow195 : LPoly := [(-8,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(-2,(0,1,1,1,1,0)),(16,(1,-1,0,0,-1,0)),(32,(1,0,-1,0,-1,0)),(-4,(1,0,0,-1,-1,-1)),(56,(1,0,0,-1,-1,0)),(-20,(1,0,0,0,-1,-1)),(376,(1,0,0,0,-1,0)),(-4,(1,0,0,1,-1,-1)),(56,(1,0,0,1,-1,0)),(8,(1,0,0,1,0,0)),(32,(1,0,1,0,-1,0)),(-8,(1,0,1,0,0,1)),(14,(1,0,1,1,-1,0)),(-2,(1,0,1,1,0,1)),(26,(1,1,-1,0,-1,-1)),(20,(1,1,0,-1,-1,-1)),(156,(1,1,0,0,-1,-1)),(44,(1,1,0,0,0,0))]
def typedRow196 : LPoly := [(20,(1,1,0,1,-1,-1))]
def SixPartition5R10QLVal : LPoly := (typedRow194++(typedRow195++typedRow196))

def typedRow197 : LPoly := [(142,(0,0,-1,-1,0,0)),(42,(0,1,-1,-1,0,-1)),(14,(1,0,-1,-1,-1,0)),(8,(1,1,-1,-1,-1,-1)),(30,(0,-1,0,1,0,0)),(12,(0,0,0,1,0,-1)),(8,(1,-1,0,1,-1,0)),(124,(0,-1,0,0,0,0)),(62,(0,0,0,0,0,-1)),(54,(1,-1,0,0,-1,0)),(30,(0,-1,0,-1,0,0)),(12,(0,0,0,-1,0,-1)),(8,(1,-1,0,-1,-1,0)),(42,(0,-1,-1,0,0,0)),(18,(1,-1,-1,0,-1,0)),(18,(1,0,-1,0,-1,-1)),(32,(0,-1,-1,-1,0,0)),(6,(1,-1,-1,-1,-1,0)),(6,(1,0,-1,-1,-1,-1)),(2,(-1,-1,1,1,0,1))]
def typedRow198 : LPoly := [(10,(-1,0,1,1,0,0)),(2,(0,0,1,1,-1,0)),(8,(-1,-1,1,0,0,1)),(16,(-1,0,1,0,0,0)),(8,(0,0,1,0,-1,0)),(6,(-1,-1,0,1,0,1)),(66,(-1,0,0,1,0,0)),(6,(-1,1,0,1,0,-1)),(18,(0,0,0,1,-1,0))]
def SixPartition5R10QRLRaw : LPoly := (typedRow197++typedRow198)
def typedRow199 : LPoly := [(62,(0,0,0,0,0,1)),(18,(0,0,0,1,-1,0)),(12,(0,0,0,1,0,-1)),(12,(0,0,0,1,0,1)),(8,(0,0,1,0,-1,0)),(2,(0,0,1,1,-1,0)),(142,(0,0,1,1,0,0)),(42,(0,1,-1,-1,0,-1)),(30,(0,1,0,-1,0,0)),(124,(0,1,0,0,0,0)),(30,(0,1,0,1,0,0)),(42,(0,1,1,0,0,0)),(32,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,-1,0)),(18,(1,-1,-1,0,-1,0)),(8,(1,-1,0,-1,-1,0)),(6,(1,-1,0,-1,0,1)),(54,(1,-1,0,0,-1,0)),(8,(1,-1,0,1,-1,0)),(6,(1,0,-1,-1,-1,-1))]
def typedRow200 : LPoly := [(14,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(18,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,0,0)),(66,(1,0,0,-1,0,0)),(8,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,0,-1)),(8,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,0,-1))]
def SixPartition5R10QRLVal : LPoly := (typedRow199++typedRow200)

def typedRow201 : LPoly := [(2,(0,1,0,1,-1,-1)),(68,(-1,-1,0,0,0,1)),(454,(-1,0,0,0,0,0)),(68,(-1,1,0,0,0,-1)),(80,(0,0,0,0,-1,0)),(22,(0,1,0,0,-1,-1)),(6,(-1,-1,0,-1,0,1)),(58,(-1,0,0,-1,0,0)),(6,(-1,1,0,-1,0,-1)),(18,(0,0,0,-1,-1,0)),(2,(0,1,0,-1,-1,-1)),(16,(-1,0,-1,0,0,0)),(8,(-1,1,-1,0,0,-1)),(8,(0,0,-1,0,-1,0)),(6,(0,1,-1,0,-1,-1)),(10,(-1,0,-1,-1,0,0)),(2,(-1,1,-1,-1,0,-1)),(2,(0,0,-1,-1,-1,0)),(12,(-1,-1,0,1,0,0)),(2,(-1,0,0,1,0,-1))]
def typedRow202 : LPoly := [(2,(0,0,0,1,-1,-1)),(86,(-1,-1,0,0,0,0)),(36,(-1,0,0,0,0,-1)),(36,(0,0,0,0,-1,-1)),(12,(-1,-1,0,-1,0,0)),(2,(-1,0,0,-1,0,-1)),(2,(0,0,0,-1,-1,-1)),(26,(-1,-1,-1,0,0,0)),(8,(-1,-1,-1,-1,0,0))]
def SixPartition5R10QRRRaw : LPoly := (typedRow201++typedRow202)
def typedRow203 : LPoly := [(80,(0,0,0,0,1,0)),(36,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,-1)),(18,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(8,(0,0,1,0,1,0)),(2,(0,0,1,1,1,0)),(6,(0,1,-1,0,-1,-1)),(2,(0,1,0,-1,-1,-1)),(22,(0,1,0,0,-1,-1)),(2,(0,1,0,1,-1,-1)),(68,(1,-1,0,0,0,1)),(6,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(2,(1,0,0,-1,0,1)),(454,(1,0,0,0,0,0)),(36,(1,0,0,0,0,1)),(58,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1))]
def typedRow204 : LPoly := [(16,(1,0,1,0,0,0)),(10,(1,0,1,1,0,0)),(12,(1,1,0,-1,0,0)),(68,(1,1,0,0,0,-1)),(86,(1,1,0,0,0,0)),(6,(1,1,0,1,0,-1)),(12,(1,1,0,1,0,0)),(26,(1,1,1,0,0,0)),(8,(1,1,1,1,0,0))]
def SixPartition5R10QRRVal : LPoly := (typedRow203++typedRow204)

def SixPartition5R10QRRaw : LPoly := SixPartition5R10QRLRaw++SixPartition5R10QRRRaw
def typedRow205 : LPoly := [(62,(0,0,0,0,0,1)),(80,(0,0,0,0,1,0)),(36,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,-1)),(18,(0,0,0,1,-1,0)),(12,(0,0,0,1,0,-1)),(12,(0,0,0,1,0,1)),(18,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(8,(0,0,1,0,-1,0)),(8,(0,0,1,0,1,0)),(2,(0,0,1,1,-1,0)),(142,(0,0,1,1,0,0)),(2,(0,0,1,1,1,0)),(42,(0,1,-1,-1,0,-1)),(6,(0,1,-1,0,-1,-1)),(2,(0,1,0,-1,-1,-1)),(30,(0,1,0,-1,0,0)),(22,(0,1,0,0,-1,-1)),(124,(0,1,0,0,0,0))]
def typedRow206 : LPoly := [(2,(0,1,0,1,-1,-1)),(30,(0,1,0,1,0,0)),(42,(0,1,1,0,0,0)),(32,(0,1,1,1,0,0)),(6,(1,-1,-1,-1,-1,0)),(18,(1,-1,-1,0,-1,0)),(8,(1,-1,0,-1,-1,0)),(6,(1,-1,0,-1,0,1)),(54,(1,-1,0,0,-1,0)),(68,(1,-1,0,0,0,1)),(8,(1,-1,0,1,-1,0)),(6,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(6,(1,0,-1,-1,-1,-1)),(14,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(18,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,0,0)),(66,(1,0,0,-1,0,0))]
def typedRow207 : LPoly := [(2,(1,0,0,-1,0,1)),(454,(1,0,0,0,0,0)),(36,(1,0,0,0,0,1)),(58,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(16,(1,0,1,0,0,0)),(10,(1,0,1,1,0,0)),(8,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,0,-1)),(8,(1,1,-1,0,0,-1)),(6,(1,1,0,-1,0,-1)),(12,(1,1,0,-1,0,0)),(68,(1,1,0,0,0,-1)),(86,(1,1,0,0,0,0)),(6,(1,1,0,1,0,-1)),(12,(1,1,0,1,0,0)),(26,(1,1,1,0,0,0)),(8,(1,1,1,1,0,0))]
def SixPartition5R10QRVal : LPoly := (typedRow205++(typedRow206++typedRow207))

def SixPartition5R10QRaw : LPoly := SixPartition5R10QLRaw++SixPartition5R10QRRaw
def typedRow208 : LPoly := [(86,(0,0,0,0,0,1)),(152,(0,0,0,0,1,0)),(36,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,-1)),(18,(0,0,0,1,-1,0)),(12,(0,0,0,1,0,-1)),(624,(0,0,0,1,0,0)),(12,(0,0,0,1,0,1)),(18,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(8,(0,0,1,0,-1,0)),(232,(0,0,1,0,0,0)),(-18,(0,0,1,0,0,1)),(8,(0,0,1,0,1,0)),(-14,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,0)),(166,(0,0,1,1,0,0)),(-12,(0,0,1,1,0,1)),(2,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow209 : LPoly := [(46,(0,1,-1,-1,0,-1)),(6,(0,1,-1,0,-1,-1)),(76,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(84,(0,1,0,-1,0,-1)),(30,(0,1,0,-1,0,0)),(-4,(0,1,0,-1,1,0)),(54,(0,1,0,0,-1,-1)),(424,(0,1,0,0,0,-1)),(276,(0,1,0,0,0,0)),(-34,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(84,(0,1,0,1,0,-1)),(30,(0,1,0,1,0,0)),(-4,(0,1,0,1,1,0)),(70,(0,1,1,0,0,0)),(-8,(0,1,1,0,1,0)),(40,(0,1,1,1,0,0)),(-2,(0,1,1,1,1,0)),(6,(1,-1,-1,-1,-1,0))]
def typedRow210 : LPoly := [(18,(1,-1,-1,0,-1,0)),(8,(1,-1,0,-1,-1,0)),(6,(1,-1,0,-1,0,1)),(70,(1,-1,0,0,-1,0)),(68,(1,-1,0,0,0,1)),(8,(1,-1,0,1,-1,0)),(6,(1,-1,0,1,0,1)),(8,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(6,(1,0,-1,-1,-1,-1)),(14,(1,0,-1,-1,-1,0)),(10,(1,0,-1,-1,0,0)),(18,(1,0,-1,0,-1,-1)),(32,(1,0,-1,0,-1,0)),(16,(1,0,-1,0,0,0)),(-4,(1,0,0,-1,-1,-1)),(56,(1,0,0,-1,-1,0)),(66,(1,0,0,-1,0,0)),(2,(1,0,0,-1,0,1)),(-20,(1,0,0,0,-1,-1))]
def typedRow211 : LPoly := [(376,(1,0,0,0,-1,0)),(454,(1,0,0,0,0,0)),(36,(1,0,0,0,0,1)),(-4,(1,0,0,1,-1,-1)),(56,(1,0,0,1,-1,0)),(66,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(32,(1,0,1,0,-1,0)),(16,(1,0,1,0,0,0)),(-8,(1,0,1,0,0,1)),(14,(1,0,1,1,-1,0)),(10,(1,0,1,1,0,0)),(-2,(1,0,1,1,0,1)),(8,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,0,-1)),(26,(1,1,-1,0,-1,-1)),(8,(1,1,-1,0,0,-1)),(20,(1,1,0,-1,-1,-1)),(6,(1,1,0,-1,0,-1)),(12,(1,1,0,-1,0,0))]
def typedRow212 : LPoly := [(156,(1,1,0,0,-1,-1)),(68,(1,1,0,0,0,-1)),(130,(1,1,0,0,0,0)),(20,(1,1,0,1,-1,-1)),(6,(1,1,0,1,0,-1)),(12,(1,1,0,1,0,0)),(26,(1,1,1,0,0,0)),(8,(1,1,1,1,0,0))]
def SixPartition5R10QVal : LPoly := ((typedRow208++typedRow209)++(typedRow210++(typedRow211++typedRow212)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PLLLEq : normGapFuel 174 SixPartition5R10PLLLRaw = SixPartition5R10PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PLLREq : normGapFuel 174 SixPartition5R10PLLRRaw = SixPartition5R10PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PLLEq : normGapFuel 175 SixPartition5R10PLLRaw = SixPartition5R10PLLVal := by
  change addLP (normGapFuel 174 SixPartition5R10PLLLRaw) (normGapFuel 174 SixPartition5R10PLLRRaw) = SixPartition5R10PLLVal
  rw [SixPartition5R10PLLLEq,SixPartition5R10PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PLRLEq : normGapFuel 174 SixPartition5R10PLRLRaw = SixPartition5R10PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PLRREq : normGapFuel 174 SixPartition5R10PLRRRaw = SixPartition5R10PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PLREq : normGapFuel 175 SixPartition5R10PLRRaw = SixPartition5R10PLRVal := by
  change addLP (normGapFuel 174 SixPartition5R10PLRLRaw) (normGapFuel 174 SixPartition5R10PLRRRaw) = SixPartition5R10PLRVal
  rw [SixPartition5R10PLRLEq,SixPartition5R10PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PLEq : normGapFuel 176 SixPartition5R10PLRaw = SixPartition5R10PLVal := by
  change addLP (normGapFuel 175 SixPartition5R10PLLRaw) (normGapFuel 175 SixPartition5R10PLRRaw) = SixPartition5R10PLVal
  rw [SixPartition5R10PLLEq,SixPartition5R10PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PRLLEq : normGapFuel 174 SixPartition5R10PRLLRaw = SixPartition5R10PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PRLREq : normGapFuel 174 SixPartition5R10PRLRRaw = SixPartition5R10PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PRLEq : normGapFuel 175 SixPartition5R10PRLRaw = SixPartition5R10PRLVal := by
  change addLP (normGapFuel 174 SixPartition5R10PRLLRaw) (normGapFuel 174 SixPartition5R10PRLRRaw) = SixPartition5R10PRLVal
  rw [SixPartition5R10PRLLEq,SixPartition5R10PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PRRLEq : normGapFuel 174 SixPartition5R10PRRLRaw = SixPartition5R10PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PRRREq : normGapFuel 174 SixPartition5R10PRRRRaw = SixPartition5R10PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PRREq : normGapFuel 175 SixPartition5R10PRRRaw = SixPartition5R10PRRVal := by
  change addLP (normGapFuel 174 SixPartition5R10PRRLRaw) (normGapFuel 174 SixPartition5R10PRRRRaw) = SixPartition5R10PRRVal
  rw [SixPartition5R10PRRLEq,SixPartition5R10PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PREq : normGapFuel 176 SixPartition5R10PRRaw = SixPartition5R10PRVal := by
  change addLP (normGapFuel 175 SixPartition5R10PRLRaw) (normGapFuel 175 SixPartition5R10PRRRaw) = SixPartition5R10PRVal
  rw [SixPartition5R10PRLEq,SixPartition5R10PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10PEq : normGapFuel 177 SixPartition5R10PRaw = SixPartition5R10PVal := by
  change addLP (normGapFuel 176 SixPartition5R10PLRaw) (normGapFuel 176 SixPartition5R10PRRaw) = SixPartition5R10PVal
  rw [SixPartition5R10PLEq,SixPartition5R10PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10QLLEq : normGapFuel 114 SixPartition5R10QLLRaw = SixPartition5R10QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10QLREq : normGapFuel 114 SixPartition5R10QLRRaw = SixPartition5R10QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10QLEq : normGapFuel 115 SixPartition5R10QLRaw = SixPartition5R10QLVal := by
  change addLP (normGapFuel 114 SixPartition5R10QLLRaw) (normGapFuel 114 SixPartition5R10QLRRaw) = SixPartition5R10QLVal
  rw [SixPartition5R10QLLEq,SixPartition5R10QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10QRLEq : normGapFuel 114 SixPartition5R10QRLRaw = SixPartition5R10QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10QRREq : normGapFuel 114 SixPartition5R10QRRRaw = SixPartition5R10QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10QREq : normGapFuel 115 SixPartition5R10QRRaw = SixPartition5R10QRVal := by
  change addLP (normGapFuel 114 SixPartition5R10QRLRaw) (normGapFuel 114 SixPartition5R10QRRRaw) = SixPartition5R10QRVal
  rw [SixPartition5R10QRLEq,SixPartition5R10QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R10QEq : normGapFuel 116 SixPartition5R10QRaw = SixPartition5R10QVal := by
  change addLP (normGapFuel 115 SixPartition5R10QLRaw) (normGapFuel 115 SixPartition5R10QRRaw) = SixPartition5R10QVal
  rw [SixPartition5R10QLEq,SixPartition5R10QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow10 : normGapLP SixGap5Row10=normGapLP (compLP SixGap5CertRow10.1 SixGap5CertRow10.2) := by
  change normGapFuel 177 SixPartition5R10PRaw=normGapFuel 116 SixPartition5R10QRaw
  rw [SixPartition5R10PEq,SixPartition5R10QEq]
  rfl

def typedRow213 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(8,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(11,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(4,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(3,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,0,1)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(1,(-1,0,-1,-1,0,0)),(3,(-1,0,-1,-1,1,0)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0))]
def typedRow214 : LPoly := [(3,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(4,(-1,0,0,-1,1,0)),(5,(-1,0,0,0,0,-1)),(19,(-1,0,0,0,0,0)),(15,(-1,0,0,0,1,0)),(1,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,0,0)),(4,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(3,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,0)),(3,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1)),(1,(-1,1,-1,0,0,-1)),(2,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1))]
def typedRow215 : LPoly := [(2,(-1,1,0,0,1,0)),(2,(-1,1,0,1,0,-1)),(2,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0)),(5,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(5,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(7,(0,-1,0,-1,0,1)),(2,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,0,0)),(20,(0,-1,0,0,0,1)),(7,(0,-1,0,0,1,1)),(1,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(2,(0,-1,0,1,1,1)),(5,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1))]
def typedRow216 : LPoly := [(5,(0,-1,1,1,0,1)),(1,(0,-1,1,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(11,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,0,-1)),(11,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(23,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(2,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,-1))]
def typedRow217 : LPoly := [(9,(0,0,0,0,-1,0)),(5,(0,0,0,0,0,-1)),(87,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0))]
def typedRow218 : LPoly := [(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0))]
def typedRow219 : LPoly := [(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,0,1)),(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0))]
def typedRow220 : LPoly := [(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(3,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0))]
def typedRow221 : LPoly := [(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixGap5Row11 : LPoly := (((typedRow213++typedRow214)++(typedRow215++typedRow216))++((typedRow217++typedRow218)++(typedRow219++(typedRow220++typedRow221))))
def typedRow222 : Residual := [(40,(0,1,0,0,0,-1)),(30,(1,0,0,0,-1,0)),(22,(1,1,0,0,-1,-1)),(8,(-1,-1,0,-1,1,1)),(8,(-1,0,0,-1,1,0)),(14,(0,-1,0,-1,0,1)),(46,(0,0,0,-1,0,0)),(14,(0,1,0,-1,0,-1)),(8,(1,0,0,-1,-1,0)),(8,(1,1,0,-1,-1,-1)),(6,(-1,0,-1,0,1,0)),(10,(0,0,-1,0,0,0)),(6,(0,1,-1,0,0,-1)),(6,(1,0,-1,0,-1,0)),(6,(1,1,-1,0,-1,-1)),(6,(-1,0,-1,-1,1,0)),(18,(0,0,-1,-1,0,0)),(6,(0,1,-1,-1,0,-1)),(2,(1,0,-1,-1,-1,0)),(6,(1,1,-1,-1,-1,-1))]
def typedRow223 : Residual := [(2,(0,-1,0,1,0,0)),(2,(0,0,0,1,0,-1)),(12,(0,-1,0,0,0,0)),(6,(0,0,0,0,0,-1)),(4,(1,-1,0,0,-1,0)),(2,(0,-1,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(6,(0,-1,-1,0,0,0)),(4,(1,-1,-1,0,-1,0)),(4,(1,0,-1,0,-1,-1)),(2,(0,-1,-1,-1,0,0)),(4,(1,-1,-1,-1,-1,0)),(4,(1,0,-1,-1,-1,-1)),(2,(-1,-1,1,1,0,1)),(2,(-1,0,1,1,0,0)),(2,(0,0,1,1,-1,0)),(2,(-1,-1,1,0,0,1)),(2,(-1,0,1,0,0,0)),(2,(0,0,1,0,-1,0)),(4,(-1,-1,0,1,0,1))]
def typedRow224 : Residual := [(8,(-1,0,0,1,0,0)),(4,(-1,1,0,1,0,-1)),(4,(0,0,0,1,-1,0)),(4,(0,1,0,1,-1,-1)),(14,(-1,-1,0,0,0,1)),(38,(-1,0,0,0,0,0)),(14,(-1,1,0,0,0,-1)),(10,(0,0,0,0,-1,0)),(6,(0,1,0,0,-1,-1)),(4,(-1,-1,0,-1,0,1)),(8,(-1,0,0,-1,0,0)),(4,(-1,1,0,-1,0,-1)),(4,(0,0,0,-1,-1,0)),(4,(0,1,0,-1,-1,-1)),(2,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(0,1,-1,0,-1,-1)),(2,(-1,0,-1,-1,0,0)),(2,(-1,1,-1,-1,0,-1))]
def typedRow225 : Residual := [(2,(0,0,-1,-1,-1,0)),(2,(0,1,-1,-1,-1,-1)),(2,(-1,-1,0,1,0,0)),(2,(-1,0,0,1,0,-1)),(2,(0,0,0,1,-1,-1)),(8,(-1,-1,0,0,0,0)),(6,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,-1)),(2,(-1,-1,0,-1,0,0)),(2,(-1,0,0,-1,0,-1)),(2,(0,0,0,-1,-1,-1)),(6,(-1,-1,-1,0,0,0)),(6,(-1,-1,-1,-1,0,0))]
def SixGap5CertRow11 : CertRow := ([(2,(0,0,-1,0,0,0),(0,0,0,0,0,-1)),(2,(0,1,-1,-1,0,-1),(0,-1,0,0,0,0)),(2,(0,-1,0,0,0,0),(0,0,0,0,-1,0)),(2,(0,1,-1,0,0,-1),(-1,-1,0,0,0,0)),(2,(0,-1,-1,0,0,0),(0,0,0,0,-1,0)),(4,(0,0,-1,0,0,0),(0,0,0,0,-1,-1)),(2,(0,0,-1,-1,0,0),(-1,0,0,0,0,-1)),(2,(1,0,-1,-1,-1,0),(-1,-1,0,0,0,0)),(4,(0,-1,-1,-1,0,0),(0,1,0,0,-1,-1))],((typedRow222++typedRow223)++(typedRow224++typedRow225)))
def SixPartition5R11PLLLRaw : LPoly := [(3,(-1,-1,-1,-1,0,0)),(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(8,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(11,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(4,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(3,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,0,1)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(1,(-1,0,-1,-1,0,0)),(3,(-1,0,-1,-1,1,0)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0))]
def SixPartition5R11PLLLVal : LPoly := [(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]

def typedRow226 : LPoly := [(3,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(4,(-1,0,0,-1,1,0)),(5,(-1,0,0,0,0,-1)),(19,(-1,0,0,0,0,0)),(15,(-1,0,0,0,1,0)),(1,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,0,0)),(4,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(3,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,0)),(3,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1)),(1,(-1,1,-1,0,0,-1)),(2,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1))]
def typedRow227 : LPoly := [(2,(-1,1,0,0,1,0))]
def SixPartition5R11PLLRRaw : LPoly := (typedRow226++typedRow227)
def typedRow228 : LPoly := [(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1))]
def typedRow229 : LPoly := [(3,(1,0,1,0,-1,0))]
def SixPartition5R11PLLRVal : LPoly := (typedRow228++typedRow229)

def SixPartition5R11PLLRaw : LPoly := SixPartition5R11PLLLRaw++SixPartition5R11PLLRRaw
def typedRow230 : LPoly := [(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1))]
def typedRow231 : LPoly := [(3,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0))]
def typedRow232 : LPoly := [(3,(1,1,1,1,0,0))]
def SixPartition5R11PLLVal : LPoly := (typedRow230++(typedRow231++typedRow232))

def SixPartition5R11PLRLRaw : LPoly := [(2,(-1,1,0,1,0,-1)),(2,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0)),(5,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(5,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(7,(0,-1,0,-1,0,1)),(2,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,0,0)),(20,(0,-1,0,0,0,1)),(7,(0,-1,0,0,1,1)),(1,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(2,(0,-1,0,1,1,1)),(5,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(5,(0,-1,1,1,0,1))]
def SixPartition5R11PLRLVal : LPoly := [(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,0,1))]

def typedRow233 : LPoly := [(1,(0,-1,1,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(11,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,0,-1)),(11,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(23,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(2,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,-1)),(9,(0,0,0,0,-1,0))]
def typedRow234 : LPoly := [(5,(0,0,0,0,0,-1))]
def SixPartition5R11PLRRRaw : LPoly := (typedRow233++typedRow234)
def typedRow235 : LPoly := [(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow236 : LPoly := [(1,(0,1,-1,-1,-1,-1))]
def SixPartition5R11PLRRVal : LPoly := (typedRow235++typedRow236)

def SixPartition5R11PLRRaw : LPoly := SixPartition5R11PLRLRaw++SixPartition5R11PLRRRaw
def typedRow237 : LPoly := [(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow238 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0))]
def typedRow239 : LPoly := [(2,(1,-1,0,-1,0,1))]
def SixPartition5R11PLRVal : LPoly := (typedRow237++(typedRow238++typedRow239))

def SixPartition5R11PLRaw : LPoly := SixPartition5R11PLLRaw++SixPartition5R11PLRRaw
def typedRow240 : LPoly := [(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow241 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0))]
def typedRow242 : LPoly := [(2,(1,-1,0,-1,0,1)),(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0))]
def typedRow243 : LPoly := [(1,(1,0,0,1,0,1)),(3,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0))]
def typedRow244 : LPoly := [(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixPartition5R11PLVal : LPoly := ((typedRow240++typedRow241)++(typedRow242++(typedRow243++typedRow244)))

def SixPartition5R11PRLLRaw : LPoly := [(87,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0))]
def SixPartition5R11PRLLVal : LPoly := [(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0))]

def typedRow245 : LPoly := [(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0))]
def typedRow246 : LPoly := [(2,(1,-1,-1,0,-1,0))]
def SixPartition5R11PRLRRaw : LPoly := (typedRow245++typedRow246)
def typedRow247 : LPoly := [(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0))]
def typedRow248 : LPoly := [(2,(1,-1,-1,0,-1,0))]
def SixPartition5R11PRLRVal : LPoly := (typedRow247++typedRow248)

def SixPartition5R11PRLRaw : LPoly := SixPartition5R11PRLLRaw++SixPartition5R11PRLRRaw
def typedRow249 : LPoly := [(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow250 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0))]
def SixPartition5R11PRLVal : LPoly := (typedRow249++typedRow250)

def typedRow251 : LPoly := [(2,(1,-1,0,-1,0,1)),(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0))]
def typedRow252 : LPoly := [(1,(1,0,0,1,0,1))]
def SixPartition5R11PRRLRaw : LPoly := (typedRow251++typedRow252)
def typedRow253 : LPoly := [(2,(1,-1,0,-1,0,1)),(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0))]
def typedRow254 : LPoly := [(1,(1,0,0,1,0,1))]
def SixPartition5R11PRRLVal : LPoly := (typedRow253++typedRow254)

def typedRow255 : LPoly := [(3,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0))]
def typedRow256 : LPoly := [(3,(1,1,1,1,0,0))]
def SixPartition5R11PRRRRaw : LPoly := (typedRow255++typedRow256)
def typedRow257 : LPoly := [(3,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0))]
def typedRow258 : LPoly := [(3,(1,1,1,1,0,0))]
def SixPartition5R11PRRRVal : LPoly := (typedRow257++typedRow258)

def SixPartition5R11PRRRaw : LPoly := SixPartition5R11PRRLRaw++SixPartition5R11PRRRRaw
def typedRow259 : LPoly := [(2,(1,-1,0,-1,0,1)),(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0))]
def typedRow260 : LPoly := [(1,(1,0,0,1,0,1)),(3,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0))]
def typedRow261 : LPoly := [(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixPartition5R11PRRVal : LPoly := (typedRow259++(typedRow260++typedRow261))

def SixPartition5R11PRRaw : LPoly := SixPartition5R11PRLRaw++SixPartition5R11PRRRaw
def typedRow262 : LPoly := [(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1))]
def typedRow263 : LPoly := [(1,(0,1,-1,-1,-1,-1)),(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0))]
def typedRow264 : LPoly := [(2,(1,-1,0,-1,0,1)),(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0))]
def typedRow265 : LPoly := [(1,(1,0,0,1,0,1)),(3,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0))]
def typedRow266 : LPoly := [(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixPartition5R11PRVal : LPoly := ((typedRow262++typedRow263)++(typedRow264++(typedRow265++typedRow266)))

def SixPartition5R11PRaw : LPoly := SixPartition5R11PLRaw++SixPartition5R11PRRaw
def typedRow267 : LPoly := [(10,(0,0,0,0,0,1)),(18,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,-1)),(4,(0,0,0,1,-1,0)),(2,(0,0,0,1,0,-1)),(46,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(4,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,0,-1,0)),(22,(0,0,1,0,0,0)),(-2,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,0)),(22,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(2,(0,0,1,1,1,0)),(-4,(0,0,1,1,1,1))]
def typedRow268 : LPoly := [(2,(0,1,-1,-1,-1,-1)),(10,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,0,-1)),(4,(0,1,0,-1,-1,-1)),(14,(0,1,0,-1,0,-1)),(2,(0,1,0,-1,0,0)),(14,(0,1,0,0,-1,-1)),(40,(0,1,0,0,0,-1)),(20,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,-1,-1)),(14,(0,1,0,1,0,-1)),(2,(0,1,0,1,0,0)),(10,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(10,(0,1,1,1,0,0)),(-2,(0,1,1,1,1,0)),(4,(1,-1,-1,-1,-1,0)),(4,(1,-1,-1,0,-1,0))]
def typedRow269 : LPoly := [(4,(1,-1,0,-1,0,1)),(4,(1,-1,0,0,-1,0)),(14,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(4,(1,0,-1,-1,-1,-1)),(6,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(8,(1,0,0,-1,-1,0)),(8,(1,0,0,-1,0,0)),(2,(1,0,0,-1,0,1)),(30,(1,0,0,0,-1,0)),(38,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(8,(1,0,0,1,-1,0)),(8,(1,0,0,1,0,0))]
def typedRow270 : LPoly := [(2,(1,0,0,1,0,1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(-2,(1,0,1,0,0,1)),(6,(1,0,1,1,-1,0)),(2,(1,0,1,1,0,0)),(-2,(1,0,1,1,0,1)),(6,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,0,-1)),(6,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,0,-1)),(8,(1,1,0,-1,-1,-1)),(4,(1,1,0,-1,0,-1)),(2,(1,1,0,-1,0,0)),(22,(1,1,0,0,-1,-1)),(14,(1,1,0,0,0,-1)),(16,(1,1,0,0,0,0)),(8,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(2,(1,1,0,1,0,0))]
def typedRow271 : LPoly := [(6,(1,1,1,0,0,0)),(6,(1,1,1,1,0,0))]
def SixPartition5R11PVal : LPoly := ((typedRow267++typedRow268)++(typedRow269++(typedRow270++typedRow271)))

def typedRow272 : LPoly := [(4,(0,0,-1,0,0,0)),(4,(0,0,0,0,0,-1)),(-2,(0,0,-1,0,0,-1)),(4,(0,1,-1,-1,0,-1)),(4,(0,-1,0,0,0,0)),(-2,(0,0,-1,-1,0,-1)),(4,(0,-1,0,0,0,0)),(4,(0,0,0,0,-1,0)),(-2,(0,-1,0,0,-1,0)),(4,(0,1,-1,0,0,-1)),(4,(-1,-1,0,0,0,0)),(-2,(-1,0,-1,0,0,-1)),(4,(0,-1,-1,0,0,0)),(4,(0,0,0,0,-1,0)),(-2,(0,-1,-1,0,-1,0)),(8,(0,0,-1,0,0,0)),(8,(0,0,0,0,-1,-1)),(-4,(0,0,-1,0,-1,-1)),(4,(0,0,-1,-1,0,0)),(4,(-1,0,0,0,0,-1))]
def typedRow273 : LPoly := [(-2,(-1,0,-1,-1,0,-1)),(4,(1,0,-1,-1,-1,0)),(4,(-1,-1,0,0,0,0)),(-2,(0,-1,-1,-1,-1,0)),(8,(0,-1,-1,-1,0,0))]
def SixPartition5R11QLLRaw : LPoly := (typedRow272++typedRow273)
def typedRow274 : LPoly := [(4,(0,0,0,0,0,1)),(8,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(12,(0,0,1,0,0,0)),(-2,(0,0,1,0,0,1)),(-4,(0,0,1,0,1,1)),(4,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(4,(0,1,-1,-1,0,-1)),(4,(0,1,-1,0,0,-1)),(8,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(-2,(0,1,1,1,1,0)),(4,(1,0,-1,-1,-1,0)),(4,(1,0,0,0,0,1)),(-2,(1,0,1,0,0,1)),(-2,(1,0,1,1,0,1))]
def typedRow275 : LPoly := [(8,(1,1,0,0,0,0))]
def SixPartition5R11QLLVal : LPoly := (typedRow274++typedRow275)

def typedRow276 : LPoly := [(8,(0,1,0,0,-1,-1)),(-4,(0,0,-1,-1,-1,-1)),(40,(0,1,0,0,0,-1)),(30,(1,0,0,0,-1,0)),(22,(1,1,0,0,-1,-1)),(8,(-1,-1,0,-1,1,1)),(8,(-1,0,0,-1,1,0)),(14,(0,-1,0,-1,0,1)),(46,(0,0,0,-1,0,0)),(14,(0,1,0,-1,0,-1)),(8,(1,0,0,-1,-1,0)),(8,(1,1,0,-1,-1,-1)),(6,(-1,0,-1,0,1,0)),(10,(0,0,-1,0,0,0)),(6,(0,1,-1,0,0,-1)),(6,(1,0,-1,0,-1,0)),(6,(1,1,-1,0,-1,-1)),(6,(-1,0,-1,-1,1,0)),(18,(0,0,-1,-1,0,0)),(6,(0,1,-1,-1,0,-1))]
def typedRow277 : LPoly := [(2,(1,0,-1,-1,-1,0)),(6,(1,1,-1,-1,-1,-1)),(2,(0,-1,0,1,0,0)),(2,(0,0,0,1,0,-1)),(12,(0,-1,0,0,0,0))]
def SixPartition5R11QLRRaw : LPoly := (typedRow276++typedRow277)
def typedRow278 : LPoly := [(2,(0,0,0,1,0,-1)),(46,(0,0,0,1,0,0)),(10,(0,0,1,0,0,0)),(18,(0,0,1,1,0,0)),(-4,(0,0,1,1,1,1)),(6,(0,1,-1,-1,0,-1)),(6,(0,1,-1,0,0,-1)),(14,(0,1,0,-1,0,-1)),(2,(0,1,0,-1,0,0)),(8,(0,1,0,0,-1,-1)),(40,(0,1,0,0,0,-1)),(12,(0,1,0,0,0,0)),(14,(0,1,0,1,0,-1)),(2,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,0)),(8,(1,0,0,-1,-1,0)),(30,(1,0,0,0,-1,0)),(8,(1,0,0,1,-1,0)),(6,(1,0,1,0,-1,0)),(6,(1,0,1,1,-1,0))]
def typedRow279 : LPoly := [(6,(1,1,-1,-1,-1,-1)),(6,(1,1,-1,0,-1,-1)),(8,(1,1,0,-1,-1,-1)),(22,(1,1,0,0,-1,-1)),(8,(1,1,0,1,-1,-1))]
def SixPartition5R11QLRVal : LPoly := (typedRow278++typedRow279)

def SixPartition5R11QLRaw : LPoly := SixPartition5R11QLLRaw++SixPartition5R11QLRRaw
def typedRow280 : LPoly := [(4,(0,0,0,0,0,1)),(8,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(2,(0,0,0,1,0,-1)),(46,(0,0,0,1,0,0)),(22,(0,0,1,0,0,0)),(-2,(0,0,1,0,0,1)),(-4,(0,0,1,0,1,1)),(22,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(-4,(0,0,1,1,1,1)),(10,(0,1,-1,-1,0,-1)),(10,(0,1,-1,0,0,-1)),(14,(0,1,0,-1,0,-1)),(2,(0,1,0,-1,0,0)),(8,(0,1,0,0,-1,-1)),(40,(0,1,0,0,0,-1)),(20,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(14,(0,1,0,1,0,-1))]
def typedRow281 : LPoly := [(4,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(-2,(0,1,1,1,1,0)),(6,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,0)),(8,(1,0,0,-1,-1,0)),(30,(1,0,0,0,-1,0)),(4,(1,0,0,0,0,1)),(8,(1,0,0,1,-1,0)),(6,(1,0,1,0,-1,0)),(-2,(1,0,1,0,0,1)),(6,(1,0,1,1,-1,0)),(-2,(1,0,1,1,0,1)),(6,(1,1,-1,-1,-1,-1)),(6,(1,1,-1,0,-1,-1)),(8,(1,1,0,-1,-1,-1)),(22,(1,1,0,0,-1,-1)),(8,(1,1,0,0,0,0)),(8,(1,1,0,1,-1,-1))]
def SixPartition5R11QLVal : LPoly := (typedRow280++typedRow281)

def typedRow282 : LPoly := [(6,(0,0,0,0,0,-1)),(4,(1,-1,0,0,-1,0)),(2,(0,-1,0,-1,0,0)),(2,(0,0,0,-1,0,-1)),(6,(0,-1,-1,0,0,0)),(4,(1,-1,-1,0,-1,0)),(4,(1,0,-1,0,-1,-1)),(2,(0,-1,-1,-1,0,0)),(4,(1,-1,-1,-1,-1,0)),(4,(1,0,-1,-1,-1,-1)),(2,(-1,-1,1,1,0,1)),(2,(-1,0,1,1,0,0)),(2,(0,0,1,1,-1,0)),(2,(-1,-1,1,0,0,1)),(2,(-1,0,1,0,0,0)),(2,(0,0,1,0,-1,0)),(4,(-1,-1,0,1,0,1)),(8,(-1,0,0,1,0,0)),(4,(-1,1,0,1,0,-1)),(4,(0,0,0,1,-1,0))]
def typedRow283 : LPoly := [(4,(0,1,0,1,-1,-1)),(14,(-1,-1,0,0,0,1)),(38,(-1,0,0,0,0,0)),(14,(-1,1,0,0,0,-1)),(10,(0,0,0,0,-1,0))]
def SixPartition5R11QRLRaw : LPoly := (typedRow282++typedRow283)
def typedRow284 : LPoly := [(6,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(4,(0,0,0,1,-1,0)),(2,(0,0,0,1,0,1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,1,-1,0)),(4,(0,1,0,1,-1,-1)),(2,(0,1,0,1,0,0)),(6,(0,1,1,0,0,0)),(2,(0,1,1,1,0,0)),(4,(1,-1,-1,-1,-1,0)),(4,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,0,1)),(4,(1,-1,0,0,-1,0)),(14,(1,-1,0,0,0,1)),(4,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,0,0)),(8,(1,0,0,-1,0,0))]
def typedRow285 : LPoly := [(38,(1,0,0,0,0,0)),(2,(1,1,-1,-1,0,-1)),(2,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,0,-1)),(14,(1,1,0,0,0,-1))]
def SixPartition5R11QRLVal : LPoly := (typedRow284++typedRow285)

def typedRow286 : LPoly := [(6,(0,1,0,0,-1,-1)),(4,(-1,-1,0,-1,0,1)),(8,(-1,0,0,-1,0,0)),(4,(-1,1,0,-1,0,-1)),(4,(0,0,0,-1,-1,0)),(4,(0,1,0,-1,-1,-1)),(2,(-1,0,-1,0,0,0)),(2,(-1,1,-1,0,0,-1)),(2,(0,0,-1,0,-1,0)),(2,(0,1,-1,0,-1,-1)),(2,(-1,0,-1,-1,0,0)),(2,(-1,1,-1,-1,0,-1)),(2,(0,0,-1,-1,-1,0)),(2,(0,1,-1,-1,-1,-1)),(2,(-1,-1,0,1,0,0)),(2,(-1,0,0,1,0,-1)),(2,(0,0,0,1,-1,-1)),(8,(-1,-1,0,0,0,0)),(6,(-1,0,0,0,0,-1)),(2,(0,0,0,0,-1,-1))]
def typedRow287 : LPoly := [(2,(-1,-1,0,-1,0,0)),(2,(-1,0,0,-1,0,-1)),(2,(0,0,0,-1,-1,-1)),(6,(-1,-1,-1,0,0,0)),(6,(-1,-1,-1,-1,0,0))]
def SixPartition5R11QRRRaw : LPoly := (typedRow286++typedRow287)
def typedRow288 : LPoly := [(2,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,-1)),(4,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,0,1,0)),(2,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,0,-1,-1)),(4,(0,1,0,-1,-1,-1)),(6,(0,1,0,0,-1,-1)),(4,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(2,(1,0,0,-1,0,1)),(6,(1,0,0,0,0,1)),(8,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(2,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0)),(2,(1,1,0,-1,0,0))]
def typedRow289 : LPoly := [(8,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(2,(1,1,0,1,0,0)),(6,(1,1,1,0,0,0)),(6,(1,1,1,1,0,0))]
def SixPartition5R11QRRVal : LPoly := (typedRow288++typedRow289)

def SixPartition5R11QRRaw : LPoly := SixPartition5R11QRLRaw++SixPartition5R11QRRRaw
def typedRow290 : LPoly := [(6,(0,0,0,0,0,1)),(10,(0,0,0,0,1,0)),(2,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,-1)),(4,(0,0,0,1,-1,0)),(2,(0,0,0,1,0,1)),(4,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,0,-1,0)),(2,(0,0,1,0,1,0)),(2,(0,0,1,1,-1,0)),(2,(0,0,1,1,1,0)),(2,(0,1,-1,-1,-1,-1)),(2,(0,1,-1,0,-1,-1)),(4,(0,1,0,-1,-1,-1)),(6,(0,1,0,0,-1,-1)),(4,(0,1,0,1,-1,-1)),(2,(0,1,0,1,0,0)),(6,(0,1,1,0,0,0)),(2,(0,1,1,1,0,0))]
def typedRow291 : LPoly := [(4,(1,-1,-1,-1,-1,0)),(4,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,0,1)),(4,(1,-1,0,0,-1,0)),(14,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(4,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,-1,-1)),(2,(1,0,-1,0,0,0)),(8,(1,0,0,-1,0,0)),(2,(1,0,0,-1,0,1)),(38,(1,0,0,0,0,0)),(6,(1,0,0,0,0,1)),(8,(1,0,0,1,0,0)),(2,(1,0,0,1,0,1)),(2,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0))]
def typedRow292 : LPoly := [(2,(1,1,-1,-1,0,-1)),(2,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,0,-1)),(2,(1,1,0,-1,0,0)),(14,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(4,(1,1,0,1,0,-1)),(2,(1,1,0,1,0,0)),(6,(1,1,1,0,0,0)),(6,(1,1,1,1,0,0))]
def SixPartition5R11QRVal : LPoly := (typedRow290++(typedRow291++typedRow292))

def SixPartition5R11QRaw : LPoly := SixPartition5R11QLRaw++SixPartition5R11QRRaw
def typedRow293 : LPoly := [(10,(0,0,0,0,0,1)),(18,(0,0,0,0,1,0)),(10,(0,0,0,0,1,1)),(2,(0,0,0,1,-1,-1)),(4,(0,0,0,1,-1,0)),(2,(0,0,0,1,0,-1)),(46,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1)),(4,(0,0,0,1,1,0)),(2,(0,0,0,1,1,1)),(2,(0,0,1,0,-1,0)),(22,(0,0,1,0,0,0)),(-2,(0,0,1,0,0,1)),(2,(0,0,1,0,1,0)),(-4,(0,0,1,0,1,1)),(2,(0,0,1,1,-1,0)),(22,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(2,(0,0,1,1,1,0)),(-4,(0,0,1,1,1,1))]
def typedRow294 : LPoly := [(2,(0,1,-1,-1,-1,-1)),(10,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,-1,-1)),(10,(0,1,-1,0,0,-1)),(4,(0,1,0,-1,-1,-1)),(14,(0,1,0,-1,0,-1)),(2,(0,1,0,-1,0,0)),(14,(0,1,0,0,-1,-1)),(40,(0,1,0,0,0,-1)),(20,(0,1,0,0,0,0)),(-2,(0,1,0,0,1,0)),(4,(0,1,0,1,-1,-1)),(14,(0,1,0,1,0,-1)),(2,(0,1,0,1,0,0)),(10,(0,1,1,0,0,0)),(-2,(0,1,1,0,1,0)),(10,(0,1,1,1,0,0)),(-2,(0,1,1,1,1,0)),(4,(1,-1,-1,-1,-1,0)),(4,(1,-1,-1,0,-1,0))]
def typedRow295 : LPoly := [(4,(1,-1,0,-1,0,1)),(4,(1,-1,0,0,-1,0)),(14,(1,-1,0,0,0,1)),(4,(1,-1,0,1,0,1)),(2,(1,-1,1,0,0,1)),(2,(1,-1,1,1,0,1)),(4,(1,0,-1,-1,-1,-1)),(6,(1,0,-1,-1,-1,0)),(2,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(2,(1,0,-1,0,0,0)),(8,(1,0,0,-1,-1,0)),(8,(1,0,0,-1,0,0)),(2,(1,0,0,-1,0,1)),(30,(1,0,0,0,-1,0)),(38,(1,0,0,0,0,0)),(10,(1,0,0,0,0,1)),(8,(1,0,0,1,-1,0)),(8,(1,0,0,1,0,0))]
def typedRow296 : LPoly := [(2,(1,0,0,1,0,1)),(6,(1,0,1,0,-1,0)),(2,(1,0,1,0,0,0)),(-2,(1,0,1,0,0,1)),(6,(1,0,1,1,-1,0)),(2,(1,0,1,1,0,0)),(-2,(1,0,1,1,0,1)),(6,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,-1,0,-1)),(6,(1,1,-1,0,-1,-1)),(2,(1,1,-1,0,0,-1)),(8,(1,1,0,-1,-1,-1)),(4,(1,1,0,-1,0,-1)),(2,(1,1,0,-1,0,0)),(22,(1,1,0,0,-1,-1)),(14,(1,1,0,0,0,-1)),(16,(1,1,0,0,0,0)),(8,(1,1,0,1,-1,-1)),(4,(1,1,0,1,0,-1)),(2,(1,1,0,1,0,0))]
def typedRow297 : LPoly := [(6,(1,1,1,0,0,0)),(6,(1,1,1,1,0,0))]
def SixPartition5R11QVal : LPoly := ((typedRow293++typedRow294)++(typedRow295++(typedRow296++typedRow297)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PLLLEq : normGapFuel 162 SixPartition5R11PLLLRaw = SixPartition5R11PLLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PLLREq : normGapFuel 162 SixPartition5R11PLLRRaw = SixPartition5R11PLLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PLLEq : normGapFuel 163 SixPartition5R11PLLRaw = SixPartition5R11PLLVal := by
  change addLP (normGapFuel 162 SixPartition5R11PLLLRaw) (normGapFuel 162 SixPartition5R11PLLRRaw) = SixPartition5R11PLLVal
  rw [SixPartition5R11PLLLEq,SixPartition5R11PLLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PLRLEq : normGapFuel 162 SixPartition5R11PLRLRaw = SixPartition5R11PLRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PLRREq : normGapFuel 162 SixPartition5R11PLRRRaw = SixPartition5R11PLRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PLREq : normGapFuel 163 SixPartition5R11PLRRaw = SixPartition5R11PLRVal := by
  change addLP (normGapFuel 162 SixPartition5R11PLRLRaw) (normGapFuel 162 SixPartition5R11PLRRRaw) = SixPartition5R11PLRVal
  rw [SixPartition5R11PLRLEq,SixPartition5R11PLRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PLEq : normGapFuel 164 SixPartition5R11PLRaw = SixPartition5R11PLVal := by
  change addLP (normGapFuel 163 SixPartition5R11PLLRaw) (normGapFuel 163 SixPartition5R11PLRRaw) = SixPartition5R11PLVal
  rw [SixPartition5R11PLLEq,SixPartition5R11PLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PRLLEq : normGapFuel 162 SixPartition5R11PRLLRaw = SixPartition5R11PRLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PRLREq : normGapFuel 162 SixPartition5R11PRLRRaw = SixPartition5R11PRLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PRLEq : normGapFuel 163 SixPartition5R11PRLRaw = SixPartition5R11PRLVal := by
  change addLP (normGapFuel 162 SixPartition5R11PRLLRaw) (normGapFuel 162 SixPartition5R11PRLRRaw) = SixPartition5R11PRLVal
  rw [SixPartition5R11PRLLEq,SixPartition5R11PRLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PRRLEq : normGapFuel 162 SixPartition5R11PRRLRaw = SixPartition5R11PRRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PRRREq : normGapFuel 162 SixPartition5R11PRRRRaw = SixPartition5R11PRRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PRREq : normGapFuel 163 SixPartition5R11PRRRaw = SixPartition5R11PRRVal := by
  change addLP (normGapFuel 162 SixPartition5R11PRRLRaw) (normGapFuel 162 SixPartition5R11PRRRRaw) = SixPartition5R11PRRVal
  rw [SixPartition5R11PRRLEq,SixPartition5R11PRRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PREq : normGapFuel 164 SixPartition5R11PRRaw = SixPartition5R11PRVal := by
  change addLP (normGapFuel 163 SixPartition5R11PRLRaw) (normGapFuel 163 SixPartition5R11PRRRaw) = SixPartition5R11PRVal
  rw [SixPartition5R11PRLEq,SixPartition5R11PRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11PEq : normGapFuel 165 SixPartition5R11PRaw = SixPartition5R11PVal := by
  change addLP (normGapFuel 164 SixPartition5R11PLRaw) (normGapFuel 164 SixPartition5R11PRRaw) = SixPartition5R11PVal
  rw [SixPartition5R11PLEq,SixPartition5R11PREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11QLLEq : normGapFuel 98 SixPartition5R11QLLRaw = SixPartition5R11QLLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11QLREq : normGapFuel 98 SixPartition5R11QLRRaw = SixPartition5R11QLRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11QLEq : normGapFuel 99 SixPartition5R11QLRaw = SixPartition5R11QLVal := by
  change addLP (normGapFuel 98 SixPartition5R11QLLRaw) (normGapFuel 98 SixPartition5R11QLRRaw) = SixPartition5R11QLVal
  rw [SixPartition5R11QLLEq,SixPartition5R11QLREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11QRLEq : normGapFuel 98 SixPartition5R11QRLRaw = SixPartition5R11QRLVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11QRREq : normGapFuel 98 SixPartition5R11QRRRaw = SixPartition5R11QRRVal := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11QREq : normGapFuel 99 SixPartition5R11QRRaw = SixPartition5R11QRVal := by
  change addLP (normGapFuel 98 SixPartition5R11QRLRaw) (normGapFuel 98 SixPartition5R11QRRRaw) = SixPartition5R11QRVal
  rw [SixPartition5R11QRLEq,SixPartition5R11QRREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixPartition5R11QEq : normGapFuel 100 SixPartition5R11QRaw = SixPartition5R11QVal := by
  change addLP (normGapFuel 99 SixPartition5R11QLRaw) (normGapFuel 99 SixPartition5R11QRRaw) = SixPartition5R11QVal
  rw [SixPartition5R11QLEq,SixPartition5R11QREq]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma SixGap5CompRow11 : normGapLP SixGap5Row11=normGapLP (compLP SixGap5CertRow11.1 SixGap5CertRow11.2) := by
  change normGapFuel 165 SixPartition5R11PRaw=normGapFuel 100 SixPartition5R11QRaw
  rw [SixPartition5R11PEq,SixPartition5R11QEq]
  rfl

def SixGap5UP : UPoly := [(0, SixGap5Row0),(1, SixGap5Row1),(2, SixGap5Row2),(3, SixGap5Row3),(4, SixGap5Row4),(5, SixGap5Row5),(6, SixGap5Row6),(7, SixGap5Row7),(8, SixGap5Row8),(9, SixGap5Row9),(10, SixGap5Row10),(11, SixGap5Row11)]
def SixGap5Cert : List CertRow := [SixGap5CertRow0, SixGap5CertRow1, SixGap5CertRow2, SixGap5CertRow3, SixGap5CertRow4, SixGap5CertRow5, SixGap5CertRow6, SixGap5CertRow7, SixGap5CertRow8, SixGap5CertRow9, SixGap5CertRow10, SixGap5CertRow11]
set_option maxRecDepth 8192 in
lemma SixGap5CompEq : normUP SixGap5UP = normCert SixGap5Cert := by
  change [normGapLP SixGap5Row0, normGapLP SixGap5Row1, normGapLP SixGap5Row2, normGapLP SixGap5Row3, normGapLP SixGap5Row4, normGapLP SixGap5Row5, normGapLP SixGap5Row6, normGapLP SixGap5Row7, normGapLP SixGap5Row8, normGapLP SixGap5Row9, normGapLP SixGap5Row10, normGapLP SixGap5Row11] =
    [normGapLP (compLP SixGap5CertRow0.1 SixGap5CertRow0.2), normGapLP (compLP SixGap5CertRow1.1 SixGap5CertRow1.2), normGapLP (compLP SixGap5CertRow2.1 SixGap5CertRow2.2), normGapLP (compLP SixGap5CertRow3.1 SixGap5CertRow3.2), normGapLP (compLP SixGap5CertRow4.1 SixGap5CertRow4.2), normGapLP (compLP SixGap5CertRow5.1 SixGap5CertRow5.2), normGapLP (compLP SixGap5CertRow6.1 SixGap5CertRow6.2), normGapLP (compLP SixGap5CertRow7.1 SixGap5CertRow7.2), normGapLP (compLP SixGap5CertRow8.1 SixGap5CertRow8.2), normGapLP (compLP SixGap5CertRow9.1 SixGap5CertRow9.2), normGapLP (compLP SixGap5CertRow10.1 SixGap5CertRow10.2), normGapLP (compLP SixGap5CertRow11.1 SixGap5CertRow11.2)]
  rw [SixGap5CompRow0, SixGap5CompRow1, SixGap5CompRow2, SixGap5CompRow3, SixGap5CompRow4, SixGap5CompRow5, SixGap5CompRow6, SixGap5CompRow7, SixGap5CompRow8, SixGap5CompRow9, SixGap5CompRow10, SixGap5CompRow11]
end Astra2.BenzenoidSix
end

section

namespace Astra2.BenzenoidSix
local instance BenzenoidSixDet5RootFactoredV1UPDec : DecidableEq UPoly := upDecEq
def SixDet5M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (1, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 3
  | 2, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 4 => Entry.off (1, 0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 1, 0)
  | 3, 5 => Entry.off (0, 0, 0, 0, 1, 0)
  | 4, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 2 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, -1, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 6 => Entry.off (0, 1, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 1, 0, 0, 0, 0)
  | 5, 3 => Entry.off (0, 0, 0, 0, -1, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 7 => Entry.off (0, 0, 0, 0, 0, 1)
  | 6, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, -1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (0, -1, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, 0, -1)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 1, 0, 0, 0)
  | 7, 10 => Entry.off (0, 0, 1, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, -1, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 2
  | 9, 10 => Entry.off (0, 0, 0, -1, 0, 0)
  | 10, 7 => Entry.off (0, 0, -1, 0, 0, 0)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 0, 1, 0, 0)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixDet5UP : UPoly := SixGap5UP
def SixDet5S7_6_7_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-7,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0))]),(3,[(-14,(0,0,0,0,0,0)),(3,(0,0,1,0,0,0))]),(4,[(-7,(0,0,0,0,0,0)),(1,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S7_6_7_9_10 : detFuel 4 SixDet5M [6, 7, 9, 10] 7 = SixDet5S7_6_7_9_10Val := by
  all_goals decide +kernel

def SixDet5S7_6_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(-1,(0,0,-1,0,0,0)),(7,(0,0,0,0,0,0))]),(3,[(-3,(0,0,-1,0,0,0)),(13,(0,0,0,0,0,0))]),(4,[(-1,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S7_6_8_9_10 : detFuel 4 SixDet5M [6, 8, 9, 10] 7 = SixDet5S7_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S7_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(10,(0,0,0,0,0,0))]),(2,[(32,(0,0,0,0,0,0))]),(3,[(1,(0,0,0,-1,0,0)),(37,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))]),(4,[(2,(0,0,0,-1,0,0)),(11,(0,0,0,0,0,0)),(2,(0,0,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S7_7_8_9_10 : detFuel 4 SixDet5M [7, 8, 9, 10] 7 = SixDet5S7_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_1_4_8_9_10Val : UPoly := [(2,[(1,(0,1,0,0,0,0))]),(3,[(7,(0,1,0,0,0,0))]),(4,[(13,(0,1,0,0,0,0))]),(5,[(1,(0,1,0,-1,0,0)),(5,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_1_4_8_9_10 : detFuel 5 SixDet5M [1, 4, 8, 9, 10] 6 = SixDet5S6_1_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_1_5_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,0,1))]),(3,[(7,(0,0,0,0,0,1))]),(4,[(13,(0,0,0,0,0,1))]),(5,[(1,(0,0,0,-1,0,1)),(5,(0,0,0,0,0,1)),(1,(0,0,0,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_1_5_8_9_10 : detFuel 5 SixDet5M [1, 5, 8, 9, 10] 6 = SixDet5S6_1_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_1_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,0,0))]),(2,[(10,(0,0,0,0,0,0))]),(3,[(32,(0,0,0,0,0,0))]),(4,[(1,(0,0,0,-1,0,0)),(37,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0))]),(5,[(2,(0,0,0,-1,0,0)),(11,(0,0,0,0,0,0)),(2,(0,0,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_1_7_8_9_10 : detFuel 5 SixDet5M [1, 7, 8, 9, 10] 6 = SixDet5S6_1_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_3_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_3_4_8_9_10 : detFuel 5 SixDet5M [3, 4, 8, 9, 10] 6 = SixDet5S6_3_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_3_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_3_6_8_9_10 : detFuel 5 SixDet5M [3, 6, 8, 9, 10] 6 = SixDet5S6_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_3_7_8_9_10 : detFuel 5 SixDet5M [3, 7, 8, 9, 10] 6 = SixDet5S6_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_4_5_8_9_10Val : UPoly := [(2,[(1,(0,1,0,0,0,1))]),(3,[(7,(0,1,0,0,0,1))]),(4,[(13,(0,1,0,0,0,1))]),(5,[(1,(0,1,0,-1,0,1)),(5,(0,1,0,0,0,1)),(1,(0,1,0,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_4_5_8_9_10 : detFuel 5 SixDet5M [4, 5, 8, 9, 10] 6 = SixDet5S6_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_4_6_8_9_10Val : UPoly := [(1,[(-1,(0,1,0,0,0,0))]),(2,[(-9,(0,1,0,0,0,0))]),(3,[(-1,(0,1,-1,0,0,0)),(-26,(0,1,0,0,0,0))]),(4,[(-3,(0,1,-1,0,0,0)),(-1,(0,1,0,-1,0,0)),(-27,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0))]),(5,[(-1,(0,1,-1,-1,0,0)),(-1,(0,1,-1,0,0,0)),(-2,(0,1,0,-1,0,0)),(-7,(0,1,0,0,0,0)),(-2,(0,1,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_4_6_8_9_10 : detFuel 5 SixDet5M [4, 6, 8, 9, 10] 6 = SixDet5S6_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_4_7_8_9_10Val : UPoly := [(1,[(1,(0,1,0,0,0,0))]),(2,[(9,(0,1,0,0,0,0))]),(3,[(25,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]),(4,[(1,(0,1,0,-1,0,0)),(24,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(3,(0,1,1,0,0,0))]),(5,[(1,(0,1,0,-1,0,0)),(6,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(1,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_4_7_8_9_10 : detFuel 5 SixDet5M [4, 7, 8, 9, 10] 6 = SixDet5S6_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_5_6_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,1))]),(2,[(-10,(0,0,0,0,0,1))]),(3,[(-33,(0,0,0,0,0,1))]),(4,[(-1,(0,0,0,-1,0,1)),(-40,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,1))]),(5,[(-3,(0,0,0,-1,0,1)),(-12,(0,0,0,0,0,1)),(-3,(0,0,0,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_5_6_8_9_10 : detFuel 5 SixDet5M [5, 6, 8, 9, 10] 6 = SixDet5S6_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,1))]),(3,[(-7,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1))]),(4,[(-13,(0,0,0,0,0,1)),(3,(0,0,1,0,0,1))]),(5,[(-1,(0,0,0,-1,0,1)),(-5,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,1)),(1,(0,0,1,0,0,1)),(1,(0,0,1,1,0,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_5_7_8_9_10 : detFuel 5 SixDet5M [5, 7, 8, 9, 10] 6 = SixDet5S6_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S6_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(13,(0,0,0,0,0,0))]),(2,[(60,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(119,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]),(4,[(3,(0,0,-1,0,0,0)),(5,(0,0,0,-1,0,0)),(95,(0,0,0,0,0,0)),(5,(0,0,0,1,0,0)),(3,(0,0,1,0,0,0))]),(5,[(1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,0)),(5,(0,0,0,-1,0,0)),(21,(0,0,0,0,0,0)),(5,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S6_6_7_8_9_10 : detFuel 5 SixDet5M [6, 7, 8, 9, 10] 6 = SixDet5S6_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 4 SixDet5M [7, 8, 9, 10] 7)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet5M [6, 8, 9, 10] 7))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 4 SixDet5M [6, 7, 9, 10] 7)) ([]))) = SixDet5S6_6_7_8_9_10Val
  rw [SixDet5S7_7_8_9_10, SixDet5S7_6_8_9_10, SixDet5S7_6_7_9_10]
  all_goals decide +kernel

def SixDet5S5_0_4_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_0_4_5_8_9_10 : detFuel 6 SixDet5M [0, 4, 5, 8, 9, 10] 5 = SixDet5S5_0_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_0_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_0_4_7_8_9_10 : detFuel 6 SixDet5M [0, 4, 7, 8, 9, 10] 5 = SixDet5S5_0_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_0_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_0_5_7_8_9_10 : detFuel 6 SixDet5M [0, 5, 7, 8, 9, 10] 5 = SixDet5S5_0_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_2_3_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_2_3_8_9_10 : detFuel 6 SixDet5M [1, 2, 3, 8, 9, 10] 5 = SixDet5S5_1_2_3_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_2_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_2_4_8_9_10 : detFuel 6 SixDet5M [1, 2, 4, 8, 9, 10] 5 = SixDet5S5_1_2_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_2_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_2_5_8_9_10 : detFuel 6 SixDet5M [1, 2, 5, 8, 9, 10] 5 = SixDet5S5_1_2_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_2_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_2_6_8_9_10 : detFuel 6 SixDet5M [1, 2, 6, 8, 9, 10] 5 = SixDet5S5_1_2_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_2_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_2_7_8_9_10 : detFuel 6 SixDet5M [1, 2, 7, 8, 9, 10] 5 = SixDet5S5_1_2_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_3_4_8_9_10Val : UPoly := [(3,[(-1,(0,1,0,0,1,0))]),(4,[(-7,(0,1,0,0,1,0))]),(5,[(-13,(0,1,0,0,1,0))]),(6,[(-1,(0,1,0,-1,1,0)),(-5,(0,1,0,0,1,0)),(-1,(0,1,0,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_3_4_8_9_10 : detFuel 6 SixDet5M [1, 3, 4, 8, 9, 10] 5 = SixDet5S5_1_3_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_3_5_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,1,1))]),(4,[(-7,(0,0,0,0,1,1))]),(5,[(-13,(0,0,0,0,1,1))]),(6,[(-1,(0,0,0,-1,1,1)),(-5,(0,0,0,0,1,1)),(-1,(0,0,0,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_3_5_8_9_10 : detFuel 6 SixDet5M [1, 3, 5, 8, 9, 10] 5 = SixDet5S5_1_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_3_6_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,1,0))]),(4,[(1,(0,0,-1,0,1,0)),(-7,(0,0,0,0,1,0))]),(5,[(3,(0,0,-1,0,1,0)),(-13,(0,0,0,0,1,0))]),(6,[(1,(0,0,-1,-1,1,0)),(1,(0,0,-1,0,1,0)),(-1,(0,0,0,-1,1,0)),(-5,(0,0,0,0,1,0)),(-1,(0,0,0,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_3_6_8_9_10 : detFuel 6 SixDet5M [1, 3, 6, 8, 9, 10] 5 = SixDet5S5_1_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_3_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,1,0))]),(3,[(-10,(0,0,0,0,1,0))]),(4,[(-32,(0,0,0,0,1,0))]),(5,[(-1,(0,0,0,-1,1,0)),(-37,(0,0,0,0,1,0)),(-1,(0,0,0,1,1,0))]),(6,[(-2,(0,0,0,-1,1,0)),(-11,(0,0,0,0,1,0)),(-2,(0,0,0,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_3_7_8_9_10 : detFuel 6 SixDet5M [1, 3, 7, 8, 9, 10] 5 = SixDet5S5_1_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_4_5_8_9_10Val : UPoly := [(2,[(1,(0,1,0,0,0,0))]),(3,[(-1,(0,0,0,0,0,1)),(9,(0,1,0,0,0,0))]),(4,[(-7,(0,0,0,0,0,1)),(27,(0,1,0,0,0,0))]),(5,[(-13,(0,0,0,0,0,1)),(1,(0,1,0,-1,0,0)),(31,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0))]),(6,[(-1,(0,0,0,-1,0,1)),(-5,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,1)),(2,(0,1,0,-1,0,0)),(10,(0,1,0,0,0,0)),(2,(0,1,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_4_5_8_9_10 : detFuel 6 SixDet5M [1, 4, 5, 8, 9, 10] 5 = SixDet5S5_1_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_4_6_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,0,0))]),(4,[(1,(0,0,-1,0,0,0)),(-7,(0,0,0,0,0,0))]),(5,[(3,(0,0,-1,0,0,0)),(-13,(0,0,0,0,0,0))]),(6,[(1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-5,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_4_6_8_9_10 : detFuel 6 SixDet5M [1, 4, 6, 8, 9, 10] 5 = SixDet5S5_1_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_4_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(-10,(0,0,0,0,0,0)),(1,(0,1,0,0,0,-1))]),(4,[(-32,(0,0,0,0,0,0)),(7,(0,1,0,0,0,-1))]),(5,[(-1,(0,0,0,-1,0,0)),(-37,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(13,(0,1,0,0,0,-1))]),(6,[(-2,(0,0,0,-1,0,0)),(-11,(0,0,0,0,0,0)),(-2,(0,0,0,1,0,0)),(1,(0,1,0,-1,0,-1)),(5,(0,1,0,0,0,-1)),(1,(0,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_4_7_8_9_10 : detFuel 6 SixDet5M [1, 4, 7, 8, 9, 10] 5 = SixDet5S5_1_4_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet5M [1, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) (detFuel 5 SixDet5M [1, 4, 8, 9, 10] 6)) ([])) = SixDet5S5_1_4_7_8_9_10Val
  rw [SixDet5S6_1_7_8_9_10, SixDet5S6_1_4_8_9_10]
  all_goals decide +kernel

def SixDet5S5_1_5_6_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(-9,(0,0,0,0,0,0))]),(4,[(5,(0,0,-1,0,0,0)),(-27,(0,0,0,0,0,0))]),(5,[(1,(0,0,-1,-1,0,0)),(7,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-31,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0))]),(6,[(2,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,0,0)),(-2,(0,0,0,-1,0,0)),(-10,(0,0,0,0,0,0)),(-2,(0,0,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_5_6_8_9_10 : detFuel 6 SixDet5M [1, 5, 6, 8, 9, 10] 5 = SixDet5S5_1_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_1_5_7_8_9_10Val : UPoly := [(1,[(-1,(0,0,0,0,0,0))]),(2,[(-12,(0,0,0,0,0,0))]),(3,[(-51,(0,0,0,0,0,0))]),(4,[(-1,(0,0,0,-1,0,0)),(-94,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0))]),(5,[(-4,(0,0,0,-1,0,0)),(-72,(0,0,0,0,0,0)),(-4,(0,0,0,1,0,0))]),(6,[(-3,(0,0,0,-1,0,0)),(-17,(0,0,0,0,0,0)),(-3,(0,0,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_5_7_8_9_10 : detFuel 6 SixDet5M [1, 5, 7, 8, 9, 10] 5 = SixDet5S5_1_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet5M [1, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) (detFuel 5 SixDet5M [1, 5, 8, 9, 10] 6)) ([])) = SixDet5S5_1_5_7_8_9_10Val
  rw [SixDet5S6_1_7_8_9_10, SixDet5S6_1_5_8_9_10]
  all_goals decide +kernel

def SixDet5S5_1_6_7_8_9_10Val : UPoly := [(3,[(1,(0,0,0,0,0,-1))]),(4,[(-1,(0,0,-1,0,0,-1)),(7,(0,0,0,0,0,-1))]),(5,[(-3,(0,0,-1,0,0,-1)),(13,(0,0,0,0,0,-1))]),(6,[(-1,(0,0,-1,-1,0,-1)),(-1,(0,0,-1,0,0,-1)),(1,(0,0,0,-1,0,-1)),(5,(0,0,0,0,0,-1)),(1,(0,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_1_6_7_8_9_10 : detFuel 6 SixDet5M [1, 6, 7, 8, 9, 10] 5 = SixDet5S5_1_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_3_4_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_3_4_8_9_10 : detFuel 6 SixDet5M [2, 3, 4, 8, 9, 10] 5 = SixDet5S5_2_3_4_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_3_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_3_5_8_9_10 : detFuel 6 SixDet5M [2, 3, 5, 8, 9, 10] 5 = SixDet5S5_2_3_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_3_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_3_6_8_9_10 : detFuel 6 SixDet5M [2, 3, 6, 8, 9, 10] 5 = SixDet5S5_2_3_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_3_7_8_9_10 : detFuel 6 SixDet5M [2, 3, 7, 8, 9, 10] 5 = SixDet5S5_2_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_4_5_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_4_5_8_9_10 : detFuel 6 SixDet5M [2, 4, 5, 8, 9, 10] 5 = SixDet5S5_2_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_4_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_4_6_8_9_10 : detFuel 6 SixDet5M [2, 4, 6, 8, 9, 10] 5 = SixDet5S5_2_4_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_4_7_8_9_10 : detFuel 6 SixDet5M [2, 4, 7, 8, 9, 10] 5 = SixDet5S5_2_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_5_6_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_5_6_8_9_10 : detFuel 6 SixDet5M [2, 5, 6, 8, 9, 10] 5 = SixDet5S5_2_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_5_7_8_9_10 : detFuel 6 SixDet5M [2, 5, 7, 8, 9, 10] 5 = SixDet5S5_2_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_2_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_2_6_7_8_9_10 : detFuel 6 SixDet5M [2, 6, 7, 8, 9, 10] 5 = SixDet5S5_2_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_3_4_5_8_9_10Val : UPoly := [(3,[(1,(0,1,0,0,1,1))]),(4,[(7,(0,1,0,0,1,1))]),(5,[(13,(0,1,0,0,1,1))]),(6,[(1,(0,1,0,-1,1,1)),(5,(0,1,0,0,1,1)),(1,(0,1,0,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_3_4_5_8_9_10 : detFuel 6 SixDet5M [3, 4, 5, 8, 9, 10] 5 = SixDet5S5_3_4_5_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_3_4_6_8_9_10Val : UPoly := [(2,[(-1,(0,1,0,0,1,0))]),(3,[(-9,(0,1,0,0,1,0))]),(4,[(-1,(0,1,-1,0,1,0)),(-26,(0,1,0,0,1,0))]),(5,[(-3,(0,1,-1,0,1,0)),(-1,(0,1,0,-1,1,0)),(-27,(0,1,0,0,1,0)),(-1,(0,1,0,1,1,0))]),(6,[(-1,(0,1,-1,-1,1,0)),(-1,(0,1,-1,0,1,0)),(-2,(0,1,0,-1,1,0)),(-7,(0,1,0,0,1,0)),(-2,(0,1,0,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_3_4_6_8_9_10 : detFuel 6 SixDet5M [3, 4, 6, 8, 9, 10] 5 = SixDet5S5_3_4_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 5 SixDet5M [4, 6, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet5M [3, 6, 8, 9, 10] 6))) ([])) = SixDet5S5_3_4_6_8_9_10Val
  rw [SixDet5S6_4_6_8_9_10, SixDet5S6_3_6_8_9_10]
  all_goals decide +kernel

def SixDet5S5_3_4_7_8_9_10Val : UPoly := [(2,[(1,(0,1,0,0,1,0))]),(3,[(9,(0,1,0,0,1,0))]),(4,[(25,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0))]),(5,[(1,(0,1,0,-1,1,0)),(24,(0,1,0,0,1,0)),(1,(0,1,0,1,1,0)),(3,(0,1,1,0,1,0))]),(6,[(1,(0,1,0,-1,1,0)),(6,(0,1,0,0,1,0)),(1,(0,1,0,1,1,0)),(1,(0,1,1,0,1,0)),(1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_3_4_7_8_9_10 : detFuel 6 SixDet5M [3, 4, 7, 8, 9, 10] 5 = SixDet5S5_3_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 5 SixDet5M [4, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet5M [3, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) (detFuel 5 SixDet5M [3, 4, 8, 9, 10] 6)) ([]))) = SixDet5S5_3_4_7_8_9_10Val
  rw [SixDet5S6_4_7_8_9_10, SixDet5S6_3_7_8_9_10, SixDet5S6_3_4_8_9_10]
  all_goals decide +kernel

def SixDet5S5_3_5_6_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,1,1))]),(3,[(-10,(0,0,0,0,1,1))]),(4,[(-33,(0,0,0,0,1,1))]),(5,[(-1,(0,0,0,-1,1,1)),(-40,(0,0,0,0,1,1)),(-1,(0,0,0,1,1,1))]),(6,[(-3,(0,0,0,-1,1,1)),(-12,(0,0,0,0,1,1)),(-3,(0,0,0,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_3_5_6_8_9_10 : detFuel 6 SixDet5M [3, 5, 6, 8, 9, 10] 5 = SixDet5S5_3_5_6_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_3_5_7_8_9_10Val : UPoly := [(3,[(-1,(0,0,0,0,1,1))]),(4,[(-7,(0,0,0,0,1,1)),(1,(0,0,1,0,1,1))]),(5,[(-13,(0,0,0,0,1,1)),(3,(0,0,1,0,1,1))]),(6,[(-1,(0,0,0,-1,1,1)),(-5,(0,0,0,0,1,1)),(-1,(0,0,0,1,1,1)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_3_5_7_8_9_10 : detFuel 6 SixDet5M [3, 5, 7, 8, 9, 10] 5 = SixDet5S5_3_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S5_3_6_7_8_9_10Val : UPoly := [(1,[(1,(0,0,0,0,1,0))]),(2,[(13,(0,0,0,0,1,0))]),(3,[(60,(0,0,0,0,1,0))]),(4,[(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,1,0)),(119,(0,0,0,0,1,0)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0))]),(5,[(3,(0,0,-1,0,1,0)),(5,(0,0,0,-1,1,0)),(95,(0,0,0,0,1,0)),(5,(0,0,0,1,1,0)),(3,(0,0,1,0,1,0))]),(6,[(1,(0,0,-1,-1,1,0)),(1,(0,0,-1,0,1,0)),(5,(0,0,0,-1,1,0)),(21,(0,0,0,0,1,0)),(5,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0)),(1,(0,0,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_3_6_7_8_9_10 : detFuel 6 SixDet5M [3, 6, 7, 8, 9, 10] 5 = SixDet5S5_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 5 SixDet5M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) (detFuel 5 SixDet5M [3, 6, 8, 9, 10] 6)) ([])) = SixDet5S5_3_6_7_8_9_10Val
  rw [SixDet5S6_6_7_8_9_10, SixDet5S6_3_6_8_9_10]
  all_goals decide +kernel

def SixDet5S5_4_5_6_8_9_10Val : UPoly := [(1,[(1,(0,1,0,0,0,0))]),(2,[(-1,(0,0,0,0,0,1)),(11,(0,1,0,0,0,0))]),(3,[(-10,(0,0,0,0,0,1)),(1,(0,1,-1,0,0,0)),(44,(0,1,0,0,0,0))]),(4,[(-33,(0,0,0,0,0,1)),(5,(0,1,-1,0,0,0)),(1,(0,1,0,-1,0,0)),(79,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0))]),(5,[(-1,(0,0,0,-1,0,1)),(-40,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,1)),(1,(0,1,-1,-1,0,0)),(7,(0,1,-1,0,0,0)),(4,(0,1,0,-1,0,0)),(61,(0,1,0,0,0,0)),(4,(0,1,0,1,0,0))]),(6,[(-3,(0,0,0,-1,0,1)),(-12,(0,0,0,0,0,1)),(-3,(0,0,0,1,0,1)),(2,(0,1,-1,-1,0,0)),(2,(0,1,-1,0,0,0)),(4,(0,1,0,-1,0,0)),(14,(0,1,0,0,0,0)),(4,(0,1,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_4_5_6_8_9_10 : detFuel 6 SixDet5M [4, 5, 6, 8, 9, 10] 5 = SixDet5S5_4_5_6_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet5M [5, 6, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet5M [4, 6, 8, 9, 10] 6))) ([])) = SixDet5S5_4_5_6_8_9_10Val
  rw [SixDet5S6_5_6_8_9_10, SixDet5S6_4_6_8_9_10]
  all_goals decide +kernel

def SixDet5S5_4_5_7_8_9_10Val : UPoly := [(1,[(-1,(0,1,0,0,0,0))]),(2,[(-11,(0,1,0,0,0,0))]),(3,[(-1,(0,0,0,0,0,1)),(-42,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]),(4,[(-7,(0,0,0,0,0,1)),(1,(0,0,1,0,0,1)),(-1,(0,1,0,-1,0,0)),(-67,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(-5,(0,1,1,0,0,0))]),(5,[(-13,(0,0,0,0,0,1)),(3,(0,0,1,0,0,1)),(-3,(0,1,0,-1,0,0)),(-41,(0,1,0,0,0,0)),(-3,(0,1,0,1,0,0)),(-7,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0))]),(6,[(-1,(0,0,0,-1,0,1)),(-5,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,1)),(1,(0,0,1,0,0,1)),(1,(0,0,1,1,0,1)),(-1,(0,1,0,-1,0,0)),(-7,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(-2,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_4_5_7_8_9_10 : detFuel 6 SixDet5M [4, 5, 7, 8, 9, 10] 5 = SixDet5S5_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet5M [5, 7, 8, 9, 10] 6)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet5M [4, 7, 8, 9, 10] 6))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) (detFuel 5 SixDet5M [4, 5, 8, 9, 10] 6)) ([]))) = SixDet5S5_4_5_7_8_9_10Val
  rw [SixDet5S6_5_7_8_9_10, SixDet5S6_4_7_8_9_10, SixDet5S6_4_5_8_9_10]
  all_goals decide +kernel

def typedRow298 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow299 : LPoly := [(13,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,-1))]
def typedRow300 : LPoly := [(60,(0,0,0,0,0,0)),(-9,(0,1,0,0,0,-1))]
def typedRow301 : LPoly := [(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(119,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-26,(0,1,0,0,0,-1))]
def typedRow302 : LPoly := [(3,(0,0,-1,0,0,0)),(5,(0,0,0,-1,0,0)),(95,(0,0,0,0,0,0)),(5,(0,0,0,1,0,0)),(3,(0,0,1,0,0,0)),(-3,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-27,(0,1,0,0,0,-1)),(-1,(0,1,0,1,0,-1))]
def typedRow303 : LPoly := [(1,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,0)),(5,(0,0,0,-1,0,0)),(21,(0,0,0,0,0,0)),(5,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,0,-1)),(-1,(0,1,-1,0,0,-1)),(-2,(0,1,0,-1,0,-1)),(-7,(0,1,0,0,0,-1)),(-2,(0,1,0,1,0,-1))]
def SixDet5S5_4_6_7_8_9_10Val : UPoly := [(1,typedRow298),(2,typedRow299),(3,typedRow300),(4,typedRow301),(5,typedRow302),(6,typedRow303)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_4_6_7_8_9_10 : detFuel 6 SixDet5M [4, 6, 7, 8, 9, 10] 5 = SixDet5S5_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 5 SixDet5M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) (detFuel 5 SixDet5M [4, 6, 8, 9, 10] 6)) ([])) = SixDet5S5_4_6_7_8_9_10Val
  rw [SixDet5S6_6_7_8_9_10, SixDet5S6_4_6_8_9_10]
  all_goals decide +kernel

def SixDet5S5_5_6_7_8_9_10Val : UPoly := [(0,[(1,(0,0,0,0,0,0))]),(1,[(15,(0,0,0,0,0,0))]),(2,[(85,(0,0,0,0,0,0))]),(3,[(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(229,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]),(4,[(5,(0,0,-1,0,0,0)),(7,(0,0,0,-1,0,0)),(300,(0,0,0,0,0,0)),(7,(0,0,0,1,0,0)),(5,(0,0,1,0,0,0))]),(5,[(1,(0,0,-1,-1,0,0)),(7,(0,0,-1,0,0,0)),(14,(0,0,0,-1,0,0)),(171,(0,0,0,0,0,0)),(14,(0,0,0,1,0,0)),(7,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0))]),(6,[(2,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,0,0)),(7,(0,0,0,-1,0,0)),(30,(0,0,0,0,0,0)),(7,(0,0,0,1,0,0)),(2,(0,0,1,0,0,0)),(2,(0,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S5_5_6_7_8_9_10 : detFuel 6 SixDet5M [5, 6, 7, 8, 9, 10] 5 = SixDet5S5_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 5 SixDet5M [6, 7, 8, 9, 10] 6)) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, -1)) (detFuel 5 SixDet5M [5, 6, 8, 9, 10] 6)) ([])) = SixDet5S5_5_6_7_8_9_10Val
  rw [SixDet5S6_6_7_8_9_10, SixDet5S6_5_6_8_9_10]
  all_goals decide +kernel

def SixDet5S4_0_1_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_1_3_7_8_9_10 : detFuel 7 SixDet5M [0, 1, 3, 7, 8, 9, 10] 4 = SixDet5S4_0_1_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_1_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_1_4_7_8_9_10 : detFuel 7 SixDet5M [0, 1, 4, 7, 8, 9, 10] 4 = SixDet5S4_0_1_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_1_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_1_5_7_8_9_10 : detFuel 7 SixDet5M [0, 1, 5, 7, 8, 9, 10] 4 = SixDet5S4_0_1_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_2_3_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_2_3_7_8_9_10 : detFuel 7 SixDet5M [0, 2, 3, 7, 8, 9, 10] 4 = SixDet5S4_0_2_3_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_2_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_2_4_7_8_9_10 : detFuel 7 SixDet5M [0, 2, 4, 7, 8, 9, 10] 4 = SixDet5S4_0_2_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_2_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_2_5_7_8_9_10 : detFuel 7 SixDet5M [0, 2, 5, 7, 8, 9, 10] 4 = SixDet5S4_0_2_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_2_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_2_6_7_8_9_10 : detFuel 7 SixDet5M [0, 2, 6, 7, 8, 9, 10] 4 = SixDet5S4_0_2_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_3_4_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_3_4_7_8_9_10 : detFuel 7 SixDet5M [0, 3, 4, 7, 8, 9, 10] 4 = SixDet5S4_0_3_4_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_3_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_3_5_7_8_9_10 : detFuel 7 SixDet5M [0, 3, 5, 7, 8, 9, 10] 4 = SixDet5S4_0_3_5_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_3_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_3_6_7_8_9_10 : detFuel 7 SixDet5M [0, 3, 6, 7, 8, 9, 10] 4 = SixDet5S4_0_3_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_4_5_7_8_9_10 : detFuel 7 SixDet5M [0, 4, 5, 7, 8, 9, 10] 4 = SixDet5S4_0_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [0, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [0, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [0, 4, 5, 8, 9, 10] 5))) ([]))) = SixDet5S4_0_4_5_7_8_9_10Val
  rw [SixDet5S5_0_5_7_8_9_10, SixDet5S5_0_4_7_8_9_10, SixDet5S5_0_4_5_8_9_10]
  all_goals decide +kernel

def SixDet5S4_0_4_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_4_6_7_8_9_10 : detFuel 7 SixDet5M [0, 4, 6, 7, 8, 9, 10] 4 = SixDet5S4_0_4_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_0_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_0_5_6_7_8_9_10 : detFuel 7 SixDet5M [0, 5, 6, 7, 8, 9, 10] 4 = SixDet5S4_0_5_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S4_1_2_3_7_8_9_10Val : UPoly := [(3,[(1,(1,0,0,0,1,0))]),(4,[(10,(1,0,0,0,1,0))]),(5,[(32,(1,0,0,0,1,0))]),(6,[(1,(1,0,0,-1,1,0)),(37,(1,0,0,0,1,0)),(1,(1,0,0,1,1,0))]),(7,[(2,(1,0,0,-1,1,0)),(11,(1,0,0,0,1,0)),(2,(1,0,0,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_2_3_7_8_9_10 : detFuel 7 SixDet5M [1, 2, 3, 7, 8, 9, 10] 4 = SixDet5S4_1_2_3_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 3, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [1, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 2, 3, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_2_3_7_8_9_10Val
  rw [SixDet5S5_2_3_7_8_9_10, SixDet5S5_1_3_7_8_9_10, SixDet5S5_1_2_7_8_9_10, SixDet5S5_1_2_3_8_9_10]
  all_goals decide +kernel

def SixDet5S4_1_2_4_7_8_9_10Val : UPoly := [(3,[(1,(1,0,0,0,0,0))]),(4,[(10,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,-1))]),(5,[(32,(1,0,0,0,0,0)),(-7,(1,1,0,0,0,-1))]),(6,[(1,(1,0,0,-1,0,0)),(37,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(-13,(1,1,0,0,0,-1))]),(7,[(2,(1,0,0,-1,0,0)),(11,(1,0,0,0,0,0)),(2,(1,0,0,1,0,0)),(-1,(1,1,0,-1,0,-1)),(-5,(1,1,0,0,0,-1)),(-1,(1,1,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_2_4_7_8_9_10 : detFuel 7 SixDet5M [1, 2, 4, 7, 8, 9, 10] 4 = SixDet5S4_1_2_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [1, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 2, 4, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_2_4_7_8_9_10Val
  rw [SixDet5S5_2_4_7_8_9_10, SixDet5S5_1_4_7_8_9_10, SixDet5S5_1_2_7_8_9_10, SixDet5S5_1_2_4_8_9_10]
  all_goals decide +kernel

def SixDet5S4_1_2_5_7_8_9_10Val : UPoly := [(2,[(1,(1,0,0,0,0,0))]),(3,[(12,(1,0,0,0,0,0))]),(4,[(51,(1,0,0,0,0,0))]),(5,[(1,(1,0,0,-1,0,0)),(94,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0))]),(6,[(4,(1,0,0,-1,0,0)),(72,(1,0,0,0,0,0)),(4,(1,0,0,1,0,0))]),(7,[(3,(1,0,0,-1,0,0)),(17,(1,0,0,0,0,0)),(3,(1,0,0,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_2_5_7_8_9_10 : detFuel 7 SixDet5M [1, 2, 5, 7, 8, 9, 10] 4 = SixDet5S4_1_2_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 2, 5, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_2_5_7_8_9_10Val
  rw [SixDet5S5_2_5_7_8_9_10, SixDet5S5_1_5_7_8_9_10, SixDet5S5_1_2_7_8_9_10, SixDet5S5_1_2_5_8_9_10]
  all_goals decide +kernel

def SixDet5S4_1_2_6_7_8_9_10Val : UPoly := [(4,[(-1,(1,0,0,0,0,-1))]),(5,[(1,(1,0,-1,0,0,-1)),(-7,(1,0,0,0,0,-1))]),(6,[(3,(1,0,-1,0,0,-1)),(-13,(1,0,0,0,0,-1))]),(7,[(1,(1,0,-1,-1,0,-1)),(1,(1,0,-1,0,0,-1)),(-1,(1,0,0,-1,0,-1)),(-5,(1,0,0,0,0,-1)),(-1,(1,0,0,1,0,-1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_2_6_7_8_9_10 : detFuel 7 SixDet5M [1, 2, 6, 7, 8, 9, 10] 4 = SixDet5S4_1_2_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 2, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 2, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_2_6_7_8_9_10Val
  rw [SixDet5S5_2_6_7_8_9_10, SixDet5S5_1_6_7_8_9_10, SixDet5S5_1_2_7_8_9_10, SixDet5S5_1_2_6_8_9_10]
  all_goals decide +kernel

def SixDet5S4_1_3_4_7_8_9_10Val : UPoly := [(2,[(-1,(0,0,0,0,1,0))]),(3,[(-12,(0,0,0,0,1,0)),(1,(0,1,0,0,1,0))]),(4,[(-51,(0,0,0,0,1,0)),(-1,(0,1,0,0,1,-1)),(9,(0,1,0,0,1,0))]),(5,[(-1,(0,0,0,-1,1,0)),(-94,(0,0,0,0,1,0)),(-1,(0,0,0,1,1,0)),(-7,(0,1,0,0,1,-1)),(25,(0,1,0,0,1,0)),(1,(0,1,1,0,1,0))]),(6,[(-4,(0,0,0,-1,1,0)),(-72,(0,0,0,0,1,0)),(-4,(0,0,0,1,1,0)),(1,(0,1,0,-1,1,0)),(-13,(0,1,0,0,1,-1)),(24,(0,1,0,0,1,0)),(1,(0,1,0,1,1,0)),(3,(0,1,1,0,1,0))]),(7,[(-3,(0,0,0,-1,1,0)),(-17,(0,0,0,0,1,0)),(-3,(0,0,0,1,1,0)),(-1,(0,1,0,-1,1,-1)),(1,(0,1,0,-1,1,0)),(-5,(0,1,0,0,1,-1)),(6,(0,1,0,0,1,0)),(-1,(0,1,0,1,1,-1)),(1,(0,1,0,1,1,0)),(1,(0,1,1,0,1,0)),(1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_3_4_7_8_9_10 : detFuel 7 SixDet5M [1, 3, 4, 7, 8, 9, 10] 4 = SixDet5S4_1_3_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [1, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [1, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 3, 4, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_3_4_7_8_9_10Val
  rw [SixDet5S5_3_4_7_8_9_10, SixDet5S5_1_4_7_8_9_10, SixDet5S5_1_3_7_8_9_10, SixDet5S5_1_3_4_8_9_10]
  all_goals decide +kernel

def SixDet5S4_1_3_5_7_8_9_10Val : UPoly := [(2,[(1,(0,0,0,0,1,0))]),(3,[(11,(0,0,0,0,1,0))]),(4,[(1,(0,-1,0,0,1,1)),(41,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1))]),(5,[(7,(0,-1,0,0,1,1)),(1,(0,0,0,-1,1,0)),(62,(0,0,0,0,1,0)),(-7,(0,0,0,0,1,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,1,1))]),(6,[(13,(0,-1,0,0,1,1)),(3,(0,0,0,-1,1,0)),(35,(0,0,0,0,1,0)),(-13,(0,0,0,0,1,1)),(3,(0,0,0,1,1,0)),(3,(0,0,1,0,1,1))]),(7,[(1,(0,-1,0,-1,1,1)),(5,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,1)),(1,(0,0,0,-1,1,0)),(-1,(0,0,0,-1,1,1)),(6,(0,0,0,0,1,0)),(-5,(0,0,0,0,1,1)),(1,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(1,(0,0,1,0,1,1)),(1,(0,0,1,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_3_5_7_8_9_10 : detFuel 7 SixDet5M [1, 3, 5, 7, 8, 9, 10] 4 = SixDet5S4_1_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [1, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 3, 5, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_3_5_7_8_9_10Val
  rw [SixDet5S5_3_5_7_8_9_10, SixDet5S5_1_5_7_8_9_10, SixDet5S5_1_3_7_8_9_10, SixDet5S5_1_3_5_8_9_10]
  all_goals decide +kernel

def typedRow304 : LPoly := [(1,(0,0,0,0,1,0))]
def typedRow305 : LPoly := [(-1,(0,-1,0,0,1,0)),(13,(0,0,0,0,1,0))]
def typedRow306 : LPoly := [(-9,(0,-1,0,0,1,0)),(-1,(0,0,0,0,1,-1)),(60,(0,0,0,0,1,0))]
def typedRow307 : LPoly := [(-1,(0,-1,-1,0,1,0)),(-25,(0,-1,0,0,1,0)),(1,(0,0,-1,0,1,-1)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,1,0)),(-7,(0,0,0,0,1,-1)),(119,(0,0,0,0,1,0)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0))]
def typedRow308 : LPoly := [(-3,(0,-1,-1,0,1,0)),(-1,(0,-1,0,-1,1,0)),(-24,(0,-1,0,0,1,0)),(-1,(0,-1,0,1,1,0)),(3,(0,0,-1,0,1,-1)),(3,(0,0,-1,0,1,0)),(5,(0,0,0,-1,1,0)),(-13,(0,0,0,0,1,-1)),(95,(0,0,0,0,1,0)),(5,(0,0,0,1,1,0)),(3,(0,0,1,0,1,0))]
def typedRow309 : LPoly := [(-1,(0,-1,-1,-1,1,0)),(-1,(0,-1,-1,0,1,0)),(-1,(0,-1,0,-1,1,0)),(-6,(0,-1,0,0,1,0)),(-1,(0,-1,0,1,1,0)),(1,(0,0,-1,-1,1,-1)),(1,(0,0,-1,-1,1,0)),(1,(0,0,-1,0,1,-1)),(1,(0,0,-1,0,1,0)),(-1,(0,0,0,-1,1,-1)),(5,(0,0,0,-1,1,0)),(-5,(0,0,0,0,1,-1)),(21,(0,0,0,0,1,0)),(-1,(0,0,0,1,1,-1)),(5,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0)),(1,(0,0,1,1,1,0))]
def SixDet5S4_1_3_6_7_8_9_10Val : UPoly := [(2,typedRow304),(3,typedRow305),(4,typedRow306),(5,typedRow307),(6,typedRow308),(7,typedRow309)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_3_6_7_8_9_10 : detFuel 7 SixDet5M [1, 3, 6, 7, 8, 9, 10] 4 = SixDet5S4_1_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 3, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_3_6_7_8_9_10Val
  rw [SixDet5S5_3_6_7_8_9_10, SixDet5S5_1_6_7_8_9_10, SixDet5S5_1_3_7_8_9_10, SixDet5S5_1_3_6_8_9_10]
  all_goals decide +kernel

def typedRow310 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow311 : LPoly := [(15,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,0))]
def typedRow312 : LPoly := [(85,(0,0,0,0,0,0)),(-11,(0,1,0,0,0,0))]
def typedRow313 : LPoly := [(1,(0,-1,0,0,0,1)),(1,(0,0,0,-1,0,0)),(228,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,1,0,0,0,-1)),(-42,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow314 : LPoly := [(7,(0,-1,0,0,0,1)),(7,(0,0,0,-1,0,0)),(295,(0,0,0,0,0,0)),(-7,(0,0,0,0,0,1)),(7,(0,0,0,1,0,0)),(1,(0,0,1,0,0,1)),(-1,(0,1,0,-1,0,0)),(7,(0,1,0,0,0,-1)),(-67,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(-5,(0,1,1,0,0,0))]
def typedRow315 : LPoly := [(13,(0,-1,0,0,0,1)),(13,(0,0,0,-1,0,0)),(165,(0,0,0,0,0,0)),(-13,(0,0,0,0,0,1)),(13,(0,0,0,1,0,0)),(3,(0,0,1,0,0,1)),(-3,(0,1,0,-1,0,0)),(13,(0,1,0,0,0,-1)),(-41,(0,1,0,0,0,0)),(-3,(0,1,0,1,0,0)),(-7,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow316 : LPoly := [(1,(0,-1,0,-1,0,1)),(5,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(5,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(30,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(5,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(1,(0,0,1,0,0,1)),(1,(0,0,1,1,0,1)),(1,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(5,(0,1,0,0,0,-1)),(-7,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-2,(0,1,1,0,0,0)),(-2,(0,1,1,1,0,0))]
def SixDet5S4_1_4_5_7_8_9_10Val : UPoly := [(1,typedRow310),(2,typedRow311),(3,typedRow312),(4,typedRow313),(5,typedRow314),(6,typedRow315),(7,typedRow316)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_4_5_7_8_9_10 : detFuel 7 SixDet5M [1, 4, 5, 7, 8, 9, 10] 4 = SixDet5S4_1_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [1, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 4, 5, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_4_5_7_8_9_10Val
  rw [SixDet5S5_4_5_7_8_9_10, SixDet5S5_1_5_7_8_9_10, SixDet5S5_1_4_7_8_9_10, SixDet5S5_1_4_5_8_9_10]
  all_goals decide +kernel

def typedRow317 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow318 : LPoly := [(-1,(0,-1,0,0,0,0)),(-1,(0,0,0,0,0,-1)),(13,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,-1))]
def typedRow319 : LPoly := [(-9,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,-1)),(-9,(0,0,0,0,0,-1)),(60,(0,0,0,0,0,0)),(-9,(0,1,0,0,0,-1))]
def typedRow320 : LPoly := [(-1,(0,-1,-1,0,0,0)),(-25,(0,-1,0,0,0,0)),(6,(0,0,-1,0,0,-1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(-27,(0,0,0,0,0,-1)),(119,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(-1,(0,1,-1,0,0,-1)),(-26,(0,1,0,0,0,-1))]
def typedRow321 : LPoly := [(-3,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-24,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,-1)),(10,(0,0,-1,0,0,-1)),(3,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,-1)),(5,(0,0,0,-1,0,0)),(-31,(0,0,0,0,0,-1)),(95,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(5,(0,0,0,1,0,0)),(3,(0,0,1,0,0,0)),(-3,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-27,(0,1,0,0,0,-1)),(-1,(0,1,0,1,0,-1))]
def typedRow322 : LPoly := [(-1,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-6,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(3,(0,0,-1,-1,0,-1)),(1,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,0,-1)),(1,(0,0,-1,0,0,0)),(-2,(0,0,0,-1,0,-1)),(5,(0,0,0,-1,0,0)),(-10,(0,0,0,0,0,-1)),(21,(0,0,0,0,0,0)),(-2,(0,0,0,1,0,-1)),(5,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,0,-1)),(-1,(0,1,-1,0,0,-1)),(-2,(0,1,0,-1,0,-1))]
def typedRow323 : LPoly := [(-7,(0,1,0,0,0,-1)),(-2,(0,1,0,1,0,-1))]
def typedRow324 : LPoly := (typedRow322++typedRow323)
def SixDet5S4_1_4_6_7_8_9_10Val : UPoly := [(2,typedRow317),(3,typedRow318),(4,typedRow319),(5,typedRow320),(6,typedRow321),(7,typedRow324)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_4_6_7_8_9_10 : detFuel 7 SixDet5M [1, 4, 6, 7, 8, 9, 10] 4 = SixDet5S4_1_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 4, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_4_6_7_8_9_10Val
  rw [SixDet5S5_4_6_7_8_9_10, SixDet5S5_1_6_7_8_9_10, SixDet5S5_1_4_7_8_9_10, SixDet5S5_1_4_6_8_9_10]
  all_goals decide +kernel

def typedRow325 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow326 : LPoly := [(-1,(0,-1,0,0,0,0)),(15,(0,0,0,0,0,0))]
def typedRow327 : LPoly := [(-11,(0,-1,0,0,0,0)),(85,(0,0,0,0,0,0))]
def typedRow328 : LPoly := [(-1,(0,-1,-1,0,0,0)),(-42,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(229,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]
def typedRow329 : LPoly := [(-5,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-67,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(1,(0,0,-1,0,0,-1)),(5,(0,0,-1,0,0,0)),(7,(0,0,0,-1,0,0)),(-7,(0,0,0,0,0,-1)),(300,(0,0,0,0,0,0)),(7,(0,0,0,1,0,0)),(5,(0,0,1,0,0,0))]
def typedRow330 : LPoly := [(-1,(0,-1,-1,-1,0,0)),(-7,(0,-1,-1,0,0,0)),(-3,(0,-1,0,-1,0,0)),(-41,(0,-1,0,0,0,0)),(-3,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,0,-1)),(7,(0,0,-1,0,0,0)),(14,(0,0,0,-1,0,0)),(-13,(0,0,0,0,0,-1)),(171,(0,0,0,0,0,0)),(14,(0,0,0,1,0,0)),(7,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0))]
def typedRow331 : LPoly := [(-2,(0,-1,-1,-1,0,0)),(-2,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-7,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,-1)),(2,(0,0,-1,-1,0,0)),(1,(0,0,-1,0,0,-1)),(2,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,-1)),(7,(0,0,0,-1,0,0)),(-5,(0,0,0,0,0,-1)),(30,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,-1)),(7,(0,0,0,1,0,0)),(2,(0,0,1,0,0,0)),(2,(0,0,1,1,0,0))]
def SixDet5S4_1_5_6_7_8_9_10Val : UPoly := [(1,typedRow325),(2,typedRow326),(3,typedRow327),(4,typedRow328),(5,typedRow329),(6,typedRow330),(7,typedRow331)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_1_5_6_7_8_9_10 : detFuel 7 SixDet5M [1, 5, 6, 7, 8, 9, 10] 4 = SixDet5S4_1_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [1, 5, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_1_5_6_7_8_9_10Val
  rw [SixDet5S5_5_6_7_8_9_10, SixDet5S5_1_6_7_8_9_10, SixDet5S5_1_5_7_8_9_10, SixDet5S5_1_5_6_8_9_10]
  all_goals decide +kernel

def SixDet5S4_2_3_4_7_8_9_10Val : UPoly := [(3,[(1,(1,1,0,0,1,0))]),(4,[(9,(1,1,0,0,1,0))]),(5,[(25,(1,1,0,0,1,0)),(1,(1,1,1,0,1,0))]),(6,[(1,(1,1,0,-1,1,0)),(24,(1,1,0,0,1,0)),(1,(1,1,0,1,1,0)),(3,(1,1,1,0,1,0))]),(7,[(1,(1,1,0,-1,1,0)),(6,(1,1,0,0,1,0)),(1,(1,1,0,1,1,0)),(1,(1,1,1,0,1,0)),(1,(1,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_2_3_4_7_8_9_10 : detFuel 7 SixDet5M [2, 3, 4, 7, 8, 9, 10] 4 = SixDet5S4_2_3_4_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [2, 4, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [2, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 3, 4, 8, 9, 10] 5))) ([])))) = SixDet5S4_2_3_4_7_8_9_10Val
  rw [SixDet5S5_3_4_7_8_9_10, SixDet5S5_2_4_7_8_9_10, SixDet5S5_2_3_7_8_9_10, SixDet5S5_2_3_4_8_9_10]
  all_goals decide +kernel

def SixDet5S4_2_3_5_7_8_9_10Val : UPoly := [(4,[(-1,(1,0,0,0,1,1))]),(5,[(-7,(1,0,0,0,1,1)),(1,(1,0,1,0,1,1))]),(6,[(-13,(1,0,0,0,1,1)),(3,(1,0,1,0,1,1))]),(7,[(-1,(1,0,0,-1,1,1)),(-5,(1,0,0,0,1,1)),(-1,(1,0,0,1,1,1)),(1,(1,0,1,0,1,1)),(1,(1,0,1,1,1,1))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_2_3_5_7_8_9_10 : detFuel 7 SixDet5M [2, 3, 5, 7, 8, 9, 10] 4 = SixDet5S4_2_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [2, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 3, 5, 8, 9, 10] 5))) ([])))) = SixDet5S4_2_3_5_7_8_9_10Val
  rw [SixDet5S5_3_5_7_8_9_10, SixDet5S5_2_5_7_8_9_10, SixDet5S5_2_3_7_8_9_10, SixDet5S5_2_3_5_8_9_10]
  all_goals decide +kernel

def SixDet5S4_2_3_6_7_8_9_10Val : UPoly := [(2,[(1,(1,0,0,0,1,0))]),(3,[(13,(1,0,0,0,1,0))]),(4,[(60,(1,0,0,0,1,0))]),(5,[(1,(1,0,-1,0,1,0)),(1,(1,0,0,-1,1,0)),(119,(1,0,0,0,1,0)),(1,(1,0,0,1,1,0)),(1,(1,0,1,0,1,0))]),(6,[(3,(1,0,-1,0,1,0)),(5,(1,0,0,-1,1,0)),(95,(1,0,0,0,1,0)),(5,(1,0,0,1,1,0)),(3,(1,0,1,0,1,0))]),(7,[(1,(1,0,-1,-1,1,0)),(1,(1,0,-1,0,1,0)),(5,(1,0,0,-1,1,0)),(21,(1,0,0,0,1,0)),(5,(1,0,0,1,1,0)),(1,(1,0,1,0,1,0)),(1,(1,0,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_2_3_6_7_8_9_10 : detFuel 7 SixDet5M [2, 3, 6, 7, 8, 9, 10] 4 = SixDet5S4_2_3_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [2, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 3, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 3, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_2_3_6_7_8_9_10Val
  rw [SixDet5S5_3_6_7_8_9_10, SixDet5S5_2_6_7_8_9_10, SixDet5S5_2_3_7_8_9_10, SixDet5S5_2_3_6_8_9_10]
  all_goals decide +kernel

def SixDet5S4_2_4_5_7_8_9_10Val : UPoly := [(2,[(-1,(1,1,0,0,0,0))]),(3,[(-11,(1,1,0,0,0,0))]),(4,[(-1,(1,0,0,0,0,1)),(-42,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]),(5,[(-7,(1,0,0,0,0,1)),(1,(1,0,1,0,0,1)),(-1,(1,1,0,-1,0,0)),(-67,(1,1,0,0,0,0)),(-1,(1,1,0,1,0,0)),(-5,(1,1,1,0,0,0))]),(6,[(-13,(1,0,0,0,0,1)),(3,(1,0,1,0,0,1)),(-3,(1,1,0,-1,0,0)),(-41,(1,1,0,0,0,0)),(-3,(1,1,0,1,0,0)),(-7,(1,1,1,0,0,0)),(-1,(1,1,1,1,0,0))]),(7,[(-1,(1,0,0,-1,0,1)),(-5,(1,0,0,0,0,1)),(-1,(1,0,0,1,0,1)),(1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,1)),(-1,(1,1,0,-1,0,0)),(-7,(1,1,0,0,0,0)),(-1,(1,1,0,1,0,0)),(-2,(1,1,1,0,0,0)),(-2,(1,1,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_2_4_5_7_8_9_10 : detFuel 7 SixDet5M [2, 4, 5, 7, 8, 9, 10] 4 = SixDet5S4_2_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [2, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 4, 5, 8, 9, 10] 5))) ([])))) = SixDet5S4_2_4_5_7_8_9_10Val
  rw [SixDet5S5_4_5_7_8_9_10, SixDet5S5_2_5_7_8_9_10, SixDet5S5_2_4_7_8_9_10, SixDet5S5_2_4_5_8_9_10]
  all_goals decide +kernel

def typedRow332 : LPoly := [(1,(1,0,0,0,0,0))]
def typedRow333 : LPoly := [(13,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,-1))]
def typedRow334 : LPoly := [(60,(1,0,0,0,0,0)),(-9,(1,1,0,0,0,-1))]
def typedRow335 : LPoly := [(1,(1,0,-1,0,0,0)),(1,(1,0,0,-1,0,0)),(119,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(-1,(1,1,-1,0,0,-1)),(-26,(1,1,0,0,0,-1))]
def typedRow336 : LPoly := [(3,(1,0,-1,0,0,0)),(5,(1,0,0,-1,0,0)),(95,(1,0,0,0,0,0)),(5,(1,0,0,1,0,0)),(3,(1,0,1,0,0,0)),(-3,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,0,-1)),(-27,(1,1,0,0,0,-1)),(-1,(1,1,0,1,0,-1))]
def typedRow337 : LPoly := [(1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,0,0)),(5,(1,0,0,-1,0,0)),(21,(1,0,0,0,0,0)),(5,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(1,(1,0,1,1,0,0)),(-1,(1,1,-1,-1,0,-1)),(-1,(1,1,-1,0,0,-1)),(-2,(1,1,0,-1,0,-1)),(-7,(1,1,0,0,0,-1)),(-2,(1,1,0,1,0,-1))]
def SixDet5S4_2_4_6_7_8_9_10Val : UPoly := [(2,typedRow332),(3,typedRow333),(4,typedRow334),(5,typedRow335),(6,typedRow336),(7,typedRow337)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_2_4_6_7_8_9_10 : detFuel 7 SixDet5M [2, 4, 6, 7, 8, 9, 10] 4 = SixDet5S4_2_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [2, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 4, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_2_4_6_7_8_9_10Val
  rw [SixDet5S5_4_6_7_8_9_10, SixDet5S5_2_6_7_8_9_10, SixDet5S5_2_4_7_8_9_10, SixDet5S5_2_4_6_8_9_10]
  all_goals decide +kernel

def SixDet5S4_2_5_6_7_8_9_10Val : UPoly := [(1,[(1,(1,0,0,0,0,0))]),(2,[(15,(1,0,0,0,0,0))]),(3,[(85,(1,0,0,0,0,0))]),(4,[(1,(1,0,-1,0,0,0)),(1,(1,0,0,-1,0,0)),(229,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0))]),(5,[(5,(1,0,-1,0,0,0)),(7,(1,0,0,-1,0,0)),(300,(1,0,0,0,0,0)),(7,(1,0,0,1,0,0)),(5,(1,0,1,0,0,0))]),(6,[(1,(1,0,-1,-1,0,0)),(7,(1,0,-1,0,0,0)),(14,(1,0,0,-1,0,0)),(171,(1,0,0,0,0,0)),(14,(1,0,0,1,0,0)),(7,(1,0,1,0,0,0)),(1,(1,0,1,1,0,0))]),(7,[(2,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,0,0)),(7,(1,0,0,-1,0,0)),(30,(1,0,0,0,0,0)),(7,(1,0,0,1,0,0)),(2,(1,0,1,0,0,0)),(2,(1,0,1,1,0,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_2_5_6_7_8_9_10 : detFuel 7 SixDet5M [2, 5, 6, 7, 8, 9, 10] 4 = SixDet5S4_2_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [2, 5, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_2_5_6_7_8_9_10Val
  rw [SixDet5S5_5_6_7_8_9_10, SixDet5S5_2_6_7_8_9_10, SixDet5S5_2_5_7_8_9_10, SixDet5S5_2_5_6_8_9_10]
  all_goals decide +kernel

def SixDet5S4_3_4_5_7_8_9_10Val : UPoly := [(2,[(-1,(0,1,0,0,1,0))]),(3,[(1,(0,0,0,0,1,1)),(-10,(0,1,0,0,1,0))]),(4,[(8,(0,0,0,0,1,1)),(-1,(0,0,1,0,1,1)),(-33,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0))]),(5,[(20,(0,0,0,0,1,1)),(-5,(0,0,1,0,1,1)),(-1,(0,1,0,-1,1,0)),(-42,(0,1,0,0,1,0)),(-1,(0,1,0,1,1,0)),(-4,(0,1,1,0,1,0))]),(6,[(1,(0,0,0,-1,1,1)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,1,1)),(-7,(0,0,1,0,1,1)),(-1,(0,0,1,1,1,1)),(-2,(0,1,0,-1,1,0)),(-17,(0,1,0,0,1,0)),(-2,(0,1,0,1,1,0)),(-4,(0,1,1,0,1,0)),(-1,(0,1,1,1,1,0))]),(7,[(1,(0,0,0,-1,1,1)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,1,1)),(-2,(0,0,1,0,1,1)),(-2,(0,0,1,1,1,1)),(-1,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(-1,(0,1,1,1,1,0))])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_3_4_5_7_8_9_10 : detFuel 7 SixDet5M [3, 4, 5, 7, 8, 9, 10] 4 = SixDet5S4_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [3, 5, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 4, 5, 8, 9, 10] 5))) ([])))) = SixDet5S4_3_4_5_7_8_9_10Val
  rw [SixDet5S5_4_5_7_8_9_10, SixDet5S5_3_5_7_8_9_10, SixDet5S5_3_4_7_8_9_10, SixDet5S5_3_4_5_8_9_10]
  all_goals decide +kernel

def typedRow338 : LPoly := [(-1,(0,0,0,0,1,0))]
def typedRow339 : LPoly := [(-15,(0,0,0,0,1,0))]
def typedRow340 : LPoly := [(-84,(0,0,0,0,1,0)),(-1,(0,1,0,0,1,-1))]
def typedRow341 : LPoly := [(-1,(0,0,-1,0,1,0)),(-1,(0,0,0,-1,1,0)),(-221,(0,0,0,0,1,0)),(-1,(0,0,0,1,1,0)),(-1,(0,0,1,0,1,0)),(-9,(0,1,0,0,1,-1))]
def typedRow342 : LPoly := [(-4,(0,0,-1,0,1,0)),(-7,(0,0,0,-1,1,0)),(-282,(0,0,0,0,1,0)),(-7,(0,0,0,1,1,0)),(-4,(0,0,1,0,1,0)),(-1,(0,1,-1,0,1,-1)),(-26,(0,1,0,0,1,-1))]
def typedRow343 : LPoly := [(-1,(0,0,-1,-1,1,0)),(-4,(0,0,-1,0,1,0)),(-13,(0,0,0,-1,1,0)),(-160,(0,0,0,0,1,0)),(-13,(0,0,0,1,1,0)),(-4,(0,0,1,0,1,0)),(-1,(0,0,1,1,1,0)),(-3,(0,1,-1,0,1,-1)),(-1,(0,1,0,-1,1,-1)),(-27,(0,1,0,0,1,-1)),(-1,(0,1,0,1,1,-1))]
def typedRow344 : LPoly := [(-1,(0,0,-1,-1,1,0)),(-1,(0,0,-1,0,1,0)),(-7,(0,0,0,-1,1,0)),(-29,(0,0,0,0,1,0)),(-7,(0,0,0,1,1,0)),(-1,(0,0,1,0,1,0)),(-1,(0,0,1,1,1,0)),(-1,(0,1,-1,-1,1,-1)),(-1,(0,1,-1,0,1,-1)),(-2,(0,1,0,-1,1,-1)),(-7,(0,1,0,0,1,-1)),(-2,(0,1,0,1,1,-1))]
def SixDet5S4_3_4_6_7_8_9_10Val : UPoly := [(1,typedRow338),(2,typedRow339),(3,typedRow340),(4,typedRow341),(5,typedRow342),(6,typedRow343),(7,typedRow344)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_3_4_6_7_8_9_10 : detFuel 7 SixDet5M [3, 4, 6, 7, 8, 9, 10] 4 = SixDet5S4_3_4_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [4, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [3, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 4, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 4, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_3_4_6_7_8_9_10Val
  rw [SixDet5S5_4_6_7_8_9_10, SixDet5S5_3_6_7_8_9_10, SixDet5S5_3_4_7_8_9_10, SixDet5S5_3_4_6_8_9_10]
  all_goals decide +kernel

def typedRow345 : LPoly := [(1,(0,0,0,0,1,0))]
def typedRow346 : LPoly := [(14,(0,0,0,0,1,0))]
def typedRow347 : LPoly := [(1,(0,-1,0,0,1,1)),(72,(0,0,0,0,1,0))]
def typedRow348 : LPoly := [(9,(0,-1,0,0,1,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,1,0)),(169,(0,0,0,0,1,0)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0))]
def typedRow349 : LPoly := [(26,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,1)),(4,(0,0,-1,0,1,0)),(6,(0,0,0,-1,1,0)),(181,(0,0,0,0,1,0)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,1,0))]
def typedRow350 : LPoly := [(1,(0,-1,0,-1,1,1)),(27,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,1)),(3,(0,-1,1,0,1,1)),(1,(0,0,-1,-1,1,0)),(4,(0,0,-1,0,1,0)),(9,(0,0,0,-1,1,0)),(76,(0,0,0,0,1,0)),(9,(0,0,0,1,1,0)),(4,(0,0,1,0,1,0)),(1,(0,0,1,1,1,0))]
def typedRow351 : LPoly := [(2,(0,-1,0,-1,1,1)),(7,(0,-1,0,0,1,1)),(2,(0,-1,0,1,1,1)),(1,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,1)),(1,(0,0,-1,-1,1,0)),(1,(0,0,-1,0,1,0)),(2,(0,0,0,-1,1,0)),(9,(0,0,0,0,1,0)),(2,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0)),(1,(0,0,1,1,1,0))]
def SixDet5S4_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow345),(2,typedRow346),(3,typedRow347),(4,typedRow348),(5,typedRow349),(6,typedRow350),(7,typedRow351)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_3_5_6_7_8_9_10 : detFuel 7 SixDet5M [3, 5, 6, 7, 8, 9, 10] 4 = SixDet5S4_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 1, 0)) (detFuel 6 SixDet5M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [3, 5, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_3_5_6_7_8_9_10Val
  rw [SixDet5S5_5_6_7_8_9_10, SixDet5S5_3_6_7_8_9_10, SixDet5S5_3_5_7_8_9_10, SixDet5S5_3_5_6_8_9_10]
  all_goals decide +kernel

def typedRow352 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow353 : LPoly := [(18,(0,0,0,0,0,0))]
def typedRow354 : LPoly := [(127,(0,0,0,0,0,0))]
def typedRow355 : LPoly := [(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(449,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1))]
def typedRow356 : LPoly := [(9,(0,-1,0,0,0,1)),(7,(0,0,-1,0,0,0)),(10,(0,0,0,-1,0,0)),(841,(0,0,0,0,0,0)),(10,(0,0,0,1,0,0)),(7,(0,0,1,0,0,0)),(9,(0,1,0,0,0,-1))]
def typedRow357 : LPoly := [(26,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(16,(0,0,-1,0,0,0)),(32,(0,0,0,-1,0,0)),(806,(0,0,0,0,0,0)),(32,(0,0,0,1,0,0)),(16,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(26,(0,1,0,0,0,-1))]
def typedRow358 : LPoly := [(1,(0,-1,0,-1,0,1)),(27,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(3,(0,-1,1,0,0,1)),(4,(0,0,-1,-1,0,0)),(13,(0,0,-1,0,0,0)),(37,(0,0,0,-1,0,0)),(346,(0,0,0,0,0,0)),(37,(0,0,0,1,0,0)),(13,(0,0,1,0,0,0)),(4,(0,0,1,1,0,0)),(3,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(27,(0,1,0,0,0,-1)),(1,(0,1,0,1,0,-1))]
def typedRow359 : LPoly := [(2,(0,-1,0,-1,0,1)),(7,(0,-1,0,0,0,1)),(2,(0,-1,0,1,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(3,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,0,0)),(11,(0,0,0,-1,0,0)),(48,(0,0,0,0,0,0)),(11,(0,0,0,1,0,0)),(3,(0,0,1,0,0,0)),(3,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,0,-1)),(7,(0,1,0,0,0,-1)),(2,(0,1,0,1,0,-1))]
def SixDet5S4_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow352),(1,typedRow353),(2,typedRow354),(3,typedRow355),(4,typedRow356),(5,typedRow357),(6,typedRow358),(7,typedRow359)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S4_4_5_6_7_8_9_10 : detFuel 7 SixDet5M [4, 5, 6, 7, 8, 9, 10] 4 = SixDet5S4_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 6 SixDet5M [5, 6, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 6 SixDet5M [4, 6, 7, 8, 9, 10] 5))) (addUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [4, 5, 7, 8, 9, 10] 5)) (addUP (negUP (mulEntry (Entry.off (0, -1, 0, 0, 0, 0)) (detFuel 6 SixDet5M [4, 5, 6, 8, 9, 10] 5))) ([])))) = SixDet5S4_4_5_6_7_8_9_10Val
  rw [SixDet5S5_5_6_7_8_9_10, SixDet5S5_4_6_7_8_9_10, SixDet5S5_4_5_7_8_9_10, SixDet5S5_4_5_6_8_9_10]
  all_goals decide +kernel

def SixDet5S3_0_1_3_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_1_3_5_7_8_9_10 : detFuel 8 SixDet5M [0, 1, 3, 5, 7, 8, 9, 10] 3 = SixDet5S3_0_1_3_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [0, 1, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 1, 3, 7, 8, 9, 10] 4))) ([])) = SixDet5S3_0_1_3_5_7_8_9_10Val
  rw [SixDet5S4_0_1_5_7_8_9_10, SixDet5S4_0_1_3_7_8_9_10]
  all_goals decide +kernel

def SixDet5S3_0_1_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_1_4_5_7_8_9_10 : detFuel 8 SixDet5M [0, 1, 4, 5, 7, 8, 9, 10] 3 = SixDet5S3_0_1_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 1, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 1, 4, 7, 8, 9, 10] 4))) ([])) = SixDet5S3_0_1_4_5_7_8_9_10Val
  rw [SixDet5S4_0_1_5_7_8_9_10, SixDet5S4_0_1_4_7_8_9_10]
  all_goals decide +kernel

def SixDet5S3_0_1_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_1_5_6_7_8_9_10 : detFuel 8 SixDet5M [0, 1, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_0_1_5_6_7_8_9_10Val := by
  all_goals decide +kernel

def SixDet5S3_0_2_3_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_2_3_5_7_8_9_10 : detFuel 8 SixDet5M [0, 2, 3, 5, 7, 8, 9, 10] 3 = SixDet5S3_0_2_3_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [0, 3, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [0, 2, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 2, 3, 7, 8, 9, 10] 4))) ([]))) = SixDet5S3_0_2_3_5_7_8_9_10Val
  rw [SixDet5S4_0_3_5_7_8_9_10, SixDet5S4_0_2_5_7_8_9_10, SixDet5S4_0_2_3_7_8_9_10]
  all_goals decide +kernel

def SixDet5S3_0_2_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_2_4_5_7_8_9_10 : detFuel 8 SixDet5M [0, 2, 4, 5, 7, 8, 9, 10] 3 = SixDet5S3_0_2_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [0, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 2, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 2, 4, 7, 8, 9, 10] 4))) ([]))) = SixDet5S3_0_2_4_5_7_8_9_10Val
  rw [SixDet5S4_0_4_5_7_8_9_10, SixDet5S4_0_2_5_7_8_9_10, SixDet5S4_0_2_4_7_8_9_10]
  all_goals decide +kernel

def SixDet5S3_0_2_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_2_5_6_7_8_9_10 : detFuel 8 SixDet5M [0, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_0_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 2, 6, 7, 8, 9, 10] 4)) ([])) = SixDet5S3_0_2_5_6_7_8_9_10Val
  rw [SixDet5S4_0_5_6_7_8_9_10, SixDet5S4_0_2_6_7_8_9_10]
  all_goals decide +kernel

def SixDet5S3_0_3_4_5_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_3_4_5_7_8_9_10 : detFuel 8 SixDet5M [0, 3, 4, 5, 7, 8, 9, 10] 3 = SixDet5S3_0_3_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [0, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 3, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 3, 4, 7, 8, 9, 10] 4))) ([]))) = SixDet5S3_0_3_4_5_7_8_9_10Val
  rw [SixDet5S4_0_4_5_7_8_9_10, SixDet5S4_0_3_5_7_8_9_10, SixDet5S4_0_3_4_7_8_9_10]
  all_goals decide +kernel

def SixDet5S3_0_3_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_3_5_6_7_8_9_10 : detFuel 8 SixDet5M [0, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_0_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 3, 6, 7, 8, 9, 10] 4)) ([])) = SixDet5S3_0_3_5_6_7_8_9_10Val
  rw [SixDet5S4_0_5_6_7_8_9_10, SixDet5S4_0_3_6_7_8_9_10]
  all_goals decide +kernel

def SixDet5S3_0_4_5_6_7_8_9_10Val : UPoly := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_0_4_5_6_7_8_9_10 : detFuel 8 SixDet5M [0, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_0_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [0, 4, 6, 7, 8, 9, 10] 4)) ([])) = SixDet5S3_0_4_5_6_7_8_9_10Val
  rw [SixDet5S4_0_5_6_7_8_9_10, SixDet5S4_0_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow360 : LPoly := [(1,(1,0,0,0,0,0))]
def typedRow361 : LPoly := [(-1,(0,0,0,0,1,0)),(14,(1,0,0,0,0,0))]
def typedRow362 : LPoly := [(-11,(0,0,0,0,1,0)),(74,(1,0,0,0,0,0))]
def typedRow363 : LPoly := [(-1,(0,-1,0,0,1,1)),(-41,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1,(1,0,0,-1,0,0)),(186,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0))]
def typedRow364 : LPoly := [(-7,(0,-1,0,0,1,1)),(-1,(0,0,0,-1,1,0)),(-62,(0,0,0,0,1,0)),(7,(0,0,0,0,1,1)),(-1,(0,0,0,1,1,0)),(-1,(0,0,1,0,1,1)),(6,(1,0,0,-1,0,0)),(228,(1,0,0,0,0,0)),(6,(1,0,0,1,0,0))]
def typedRow365 : LPoly := [(-13,(0,-1,0,0,1,1)),(-3,(0,0,0,-1,1,0)),(-35,(0,0,0,0,1,0)),(13,(0,0,0,0,1,1)),(-3,(0,0,0,1,1,0)),(-3,(0,0,1,0,1,1)),(10,(1,0,0,-1,0,0)),(124,(1,0,0,0,0,0)),(10,(1,0,0,1,0,0))]
def typedRow366 : LPoly := [(-1,(0,-1,0,-1,1,1)),(-5,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,1,1)),(-1,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(-6,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(-1,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(-1,(0,0,1,0,1,1)),(-1,(0,0,1,1,1,1)),(4,(1,0,0,-1,0,0)),(23,(1,0,0,0,0,0)),(4,(1,0,0,1,0,0))]
def SixDet5S3_1_2_3_5_7_8_9_10Val : UPoly := [(2,typedRow360),(3,typedRow361),(4,typedRow362),(5,typedRow363),(6,typedRow364),(7,typedRow365),(8,typedRow366)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_1_2_3_5_7_8_9_10 : detFuel 8 SixDet5M [1, 2, 3, 5, 7, 8, 9, 10] 3 = SixDet5S3_1_2_3_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [1, 3, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [1, 2, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 2, 3, 7, 8, 9, 10] 4))) ([]))) = SixDet5S3_1_2_3_5_7_8_9_10Val
  rw [SixDet5S4_1_3_5_7_8_9_10, SixDet5S4_1_2_5_7_8_9_10, SixDet5S4_1_2_3_7_8_9_10]
  all_goals decide +kernel

def typedRow367 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow368 : LPoly := [(-15,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow369 : LPoly := [(-85,(0,0,0,0,0,0)),(11,(0,1,0,0,0,0)),(11,(1,0,0,0,-1,0))]
def typedRow370 : LPoly := [(-1,(0,-1,0,0,0,1)),(-1,(0,0,0,-1,0,0)),(-228,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-1,(0,1,0,0,0,-1)),(42,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(41,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow371 : LPoly := [(-7,(0,-1,0,0,0,1)),(-7,(0,0,0,-1,0,0)),(-295,(0,0,0,0,0,0)),(7,(0,0,0,0,0,1)),(-7,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,1,0,-1,0,0)),(-7,(0,1,0,0,0,-1)),(67,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(1,(1,0,0,-1,-1,0)),(62,(1,0,0,0,-1,0)),(1,(1,0,0,1,-1,0)),(7,(1,1,0,0,-1,-1))]
def typedRow372 : LPoly := [(-13,(0,-1,0,0,0,1)),(-13,(0,0,0,-1,0,0)),(-165,(0,0,0,0,0,0)),(13,(0,0,0,0,0,1)),(-13,(0,0,0,1,0,0)),(-3,(0,0,1,0,0,1)),(3,(0,1,0,-1,0,0)),(-13,(0,1,0,0,0,-1)),(41,(0,1,0,0,0,0)),(3,(0,1,0,1,0,0)),(7,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(3,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,0)),(3,(1,0,0,1,-1,0)),(13,(1,1,0,0,-1,-1))]
def typedRow373 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-5,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,1)),(-5,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(-30,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(-5,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(-5,(0,1,0,0,0,-1)),(7,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(2,(0,1,1,0,0,0)),(2,(0,1,1,1,0,0)),(1,(1,0,0,-1,-1,0))]
def typedRow374 : LPoly := [(6,(1,0,0,0,-1,0)),(1,(1,0,0,1,-1,0)),(1,(1,1,0,-1,-1,-1)),(5,(1,1,0,0,-1,-1)),(1,(1,1,0,1,-1,-1))]
def typedRow375 : LPoly := (typedRow373++typedRow374)
def SixDet5S3_1_2_4_5_7_8_9_10Val : UPoly := [(2,typedRow367),(3,typedRow368),(4,typedRow369),(5,typedRow370),(6,typedRow371),(7,typedRow372),(8,typedRow375)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_1_2_4_5_7_8_9_10 : detFuel 8 SixDet5M [1, 2, 4, 5, 7, 8, 9, 10] 3 = SixDet5S3_1_2_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [1, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 2, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 2, 4, 7, 8, 9, 10] 4))) ([]))) = SixDet5S3_1_2_4_5_7_8_9_10Val
  rw [SixDet5S4_1_4_5_7_8_9_10, SixDet5S4_1_2_5_7_8_9_10, SixDet5S4_1_2_4_7_8_9_10]
  all_goals decide +kernel

def typedRow376 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow377 : LPoly := [(1,(0,-1,0,0,0,0)),(-15,(0,0,0,0,0,0))]
def typedRow378 : LPoly := [(11,(0,-1,0,0,0,0)),(-85,(0,0,0,0,0,0))]
def typedRow379 : LPoly := [(1,(0,-1,-1,0,0,0)),(42,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(-229,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(1,0,0,0,-1,-1))]
def typedRow380 : LPoly := [(5,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(67,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(-1,(0,0,-1,0,0,-1)),(-5,(0,0,-1,0,0,0)),(-7,(0,0,0,-1,0,0)),(7,(0,0,0,0,0,-1)),(-300,(0,0,0,0,0,0)),(-7,(0,0,0,1,0,0)),(-5,(0,0,1,0,0,0)),(1,(1,0,-1,0,-1,-1)),(-7,(1,0,0,0,-1,-1))]
def typedRow381 : LPoly := [(1,(0,-1,-1,-1,0,0)),(7,(0,-1,-1,0,0,0)),(3,(0,-1,0,-1,0,0)),(41,(0,-1,0,0,0,0)),(3,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,0)),(-3,(0,0,-1,0,0,-1)),(-7,(0,0,-1,0,0,0)),(-14,(0,0,0,-1,0,0)),(13,(0,0,0,0,0,-1)),(-171,(0,0,0,0,0,0)),(-14,(0,0,0,1,0,0)),(-7,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(3,(1,0,-1,0,-1,-1)),(-13,(1,0,0,0,-1,-1))]
def typedRow382 : LPoly := [(2,(0,-1,-1,-1,0,0)),(2,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(7,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,-1)),(-2,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(-2,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,-1)),(-7,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,-1)),(-30,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(-7,(0,0,0,1,0,0)),(-2,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(1,(1,0,-1,-1,-1,-1)),(1,(1,0,-1,0,-1,-1)),(-1,(1,0,0,-1,-1,-1))]
def typedRow383 : LPoly := [(-5,(1,0,0,0,-1,-1)),(-1,(1,0,0,1,-1,-1))]
def typedRow384 : LPoly := (typedRow382++typedRow383)
def SixDet5S3_1_2_5_6_7_8_9_10Val : UPoly := [(2,typedRow376),(3,typedRow377),(4,typedRow378),(5,typedRow379),(6,typedRow380),(7,typedRow381),(8,typedRow384)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_1_2_5_6_7_8_9_10 : detFuel 8 SixDet5M [1, 2, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_1_2_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 2, 6, 7, 8, 9, 10] 4)) ([])) = SixDet5S3_1_2_5_6_7_8_9_10Val
  rw [SixDet5S4_1_5_6_7_8_9_10, SixDet5S4_1_2_6_7_8_9_10]
  all_goals decide +kernel

def typedRow385 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow386 : LPoly := [(-17,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow387 : LPoly := [(-113,(0,0,0,0,0,0)),(13,(0,1,0,0,0,0))]
def typedRow388 : LPoly := [(-1,(0,-1,0,0,0,1)),(-1,(0,0,0,-1,0,0)),(-375,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-1,(0,1,0,0,0,-1)),(63,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow389 : LPoly := [(-8,(0,-1,0,0,0,1)),(-9,(0,0,0,-1,0,0)),(-659,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(-9,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,1,0,-1,0,0)),(-8,(0,1,0,0,0,-1)),(142,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(7,(0,1,1,0,0,0))]
def typedRow390 : LPoly := [(-20,(0,-1,0,0,0,1)),(-25,(0,0,0,-1,0,0)),(-599,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(-25,(0,0,0,1,0,0)),(-4,(0,0,1,0,0,1)),(5,(0,1,0,-1,0,0)),(-20,(0,1,0,0,0,-1)),(150,(0,1,0,0,0,0)),(5,(0,1,0,1,0,0)),(16,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))]
def typedRow391 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-18,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,1)),(-24,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(-253,(0,0,0,0,0,0)),(18,(0,0,0,0,0,1)),(-24,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-4,(0,0,1,0,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,-1,0,-1)),(6,(0,1,0,-1,0,0)),(-18,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(6,(0,1,0,1,0,0)),(13,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0))]
def typedRow392 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-5,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,1)),(-6,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(-37,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(-6,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(-5,(0,1,0,0,0,-1)),(8,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(3,(0,1,1,0,0,0)),(3,(0,1,1,1,0,0))]
def SixDet5S3_1_3_4_5_7_8_9_10Val : UPoly := [(1,typedRow385),(2,typedRow386),(3,typedRow387),(4,typedRow388),(5,typedRow389),(6,typedRow390),(7,typedRow391),(8,typedRow392)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_1_3_4_5_7_8_9_10 : detFuel 8 SixDet5M [1, 3, 4, 5, 7, 8, 9, 10] 3 = SixDet5S3_1_3_4_5_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [1, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 3, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 3, 4, 7, 8, 9, 10] 4))) ([]))) = SixDet5S3_1_3_4_5_7_8_9_10Val
  rw [SixDet5S4_1_4_5_7_8_9_10, SixDet5S4_1_3_5_7_8_9_10, SixDet5S4_1_3_4_7_8_9_10]
  all_goals decide +kernel

def typedRow393 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow394 : LPoly := [(1,(0,-1,0,0,0,0)),(-17,(0,0,0,0,0,0))]
def typedRow395 : LPoly := [(13,(0,-1,0,0,0,0)),(-114,(0,0,0,0,0,0))]
def typedRow396 : LPoly := [(1,(0,-1,-1,0,0,0)),(63,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(-386,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0))]
def typedRow397 : LPoly := [(7,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(142,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(-1,(0,0,-1,0,0,-1)),(-7,(0,0,-1,0,0,0)),(-9,(0,0,0,-1,0,0)),(8,(0,0,0,0,0,-1)),(-698,(0,0,0,0,0,0)),(-9,(0,0,0,1,0,0)),(-7,(0,0,1,0,0,0))]
def typedRow398 : LPoly := [(1,(0,-1,-1,-1,0,0)),(16,(0,-1,-1,0,0,0)),(5,(0,-1,0,-1,0,0)),(150,(0,-1,0,0,0,0)),(5,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,0,-1)),(-16,(0,0,-1,0,0,0)),(-27,(0,0,0,-1,0,0)),(20,(0,0,0,0,0,-1)),(-652,(0,0,0,0,0,0)),(-27,(0,0,0,1,0,0)),(-16,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0))]
def typedRow399 : LPoly := [(4,(0,-1,-1,-1,0,0)),(13,(0,-1,-1,0,0,0)),(6,(0,-1,0,-1,0,0)),(65,(0,-1,0,0,0,0)),(6,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,-1)),(-4,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,0,-1)),(-13,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,-1)),(-30,(0,0,0,-1,0,0)),(18,(0,0,0,0,0,-1)),(-277,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(-30,(0,0,0,1,0,0)),(-13,(0,0,1,0,0,0)),(-4,(0,0,1,1,0,0))]
def typedRow400 : LPoly := [(3,(0,-1,-1,-1,0,0)),(3,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(8,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,-1)),(-3,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(-3,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,-1)),(-9,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,-1)),(-39,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(-9,(0,0,0,1,0,0)),(-3,(0,0,1,0,0,0)),(-3,(0,0,1,1,0,0))]
def SixDet5S3_1_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow393),(2,typedRow394),(3,typedRow395),(4,typedRow396),(5,typedRow397),(6,typedRow398),(7,typedRow399),(8,typedRow400)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_1_3_5_6_7_8_9_10 : detFuel 8 SixDet5M [1, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_1_3_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 3, 6, 7, 8, 9, 10] 4)) ([])) = SixDet5S3_1_3_5_6_7_8_9_10Val
  rw [SixDet5S4_1_5_6_7_8_9_10, SixDet5S4_1_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow401 : LPoly := [(-1,(0,0,0,0,-1,0))]
def typedRow402 : LPoly := [(1,(0,-1,0,0,-1,0)),(-14,(0,0,0,0,-1,0))]
def typedRow403 : LPoly := [(10,(0,-1,0,0,-1,0)),(-1,(0,0,0,0,-1,-1)),(-72,(0,0,0,0,-1,0)),(-1,(0,1,0,0,-1,-1))]
def typedRow404 : LPoly := [(1,(0,-1,-1,0,-1,0)),(33,(0,-1,0,0,-1,0)),(1,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,0,-1,-1,0)),(-8,(0,0,0,0,-1,-1)),(-169,(0,0,0,0,-1,0)),(-1,(0,0,0,1,-1,0)),(-1,(0,0,1,0,-1,0)),(-9,(0,1,0,0,-1,-1))]
def typedRow405 : LPoly := [(4,(0,-1,-1,0,-1,0)),(1,(0,-1,0,-1,-1,0)),(42,(0,-1,0,0,-1,0)),(1,(0,-1,0,1,-1,0)),(5,(0,0,-1,0,-1,-1)),(-4,(0,0,-1,0,-1,0)),(-6,(0,0,0,-1,-1,0)),(-20,(0,0,0,0,-1,-1)),(-181,(0,0,0,0,-1,0)),(-6,(0,0,0,1,-1,0)),(-4,(0,0,1,0,-1,0)),(-1,(0,1,-1,0,-1,-1)),(-26,(0,1,0,0,-1,-1))]
def typedRow406 : LPoly := [(1,(0,-1,-1,-1,-1,0)),(4,(0,-1,-1,0,-1,0)),(2,(0,-1,0,-1,-1,0)),(17,(0,-1,0,0,-1,0)),(2,(0,-1,0,1,-1,0)),(1,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(7,(0,0,-1,0,-1,-1)),(-4,(0,0,-1,0,-1,0)),(-1,(0,0,0,-1,-1,-1)),(-9,(0,0,0,-1,-1,0)),(-18,(0,0,0,0,-1,-1)),(-76,(0,0,0,0,-1,0)),(-1,(0,0,0,1,-1,-1)),(-9,(0,0,0,1,-1,0)),(-4,(0,0,1,0,-1,0)),(-1,(0,0,1,1,-1,0)),(-3,(0,1,-1,0,-1,-1)),(-1,(0,1,0,-1,-1,-1)),(-27,(0,1,0,0,-1,-1))]
def typedRow407 : LPoly := [(-1,(0,1,0,1,-1,-1))]
def typedRow408 : LPoly := (typedRow406++typedRow407)
def typedRow409 : LPoly := [(1,(0,-1,-1,-1,-1,0)),(1,(0,-1,-1,0,-1,0)),(1,(0,-1,0,0,-1,0)),(2,(0,0,-1,-1,-1,-1)),(-1,(0,0,-1,-1,-1,0)),(2,(0,0,-1,0,-1,-1)),(-1,(0,0,-1,0,-1,0)),(-1,(0,0,0,-1,-1,-1)),(-2,(0,0,0,-1,-1,0)),(-5,(0,0,0,0,-1,-1)),(-9,(0,0,0,0,-1,0)),(-1,(0,0,0,1,-1,-1)),(-2,(0,0,0,1,-1,0)),(-1,(0,0,1,0,-1,0)),(-1,(0,0,1,1,-1,0)),(-1,(0,1,-1,-1,-1,-1)),(-1,(0,1,-1,0,-1,-1)),(-2,(0,1,0,-1,-1,-1)),(-7,(0,1,0,0,-1,-1)),(-2,(0,1,0,1,-1,-1))]
def SixDet5S3_1_4_5_6_7_8_9_10Val : UPoly := [(2,typedRow401),(3,typedRow402),(4,typedRow403),(5,typedRow404),(6,typedRow405),(7,typedRow408),(8,typedRow409)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_1_4_5_6_7_8_9_10 : detFuel 8 SixDet5M [1, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_1_4_5_6_7_8_9_10Val := by
  change addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [1, 4, 6, 7, 8, 9, 10] 4)) ([])) = SixDet5S3_1_4_5_6_7_8_9_10Val
  rw [SixDet5S4_1_5_6_7_8_9_10, SixDet5S4_1_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow410 : LPoly := [(1,(1,1,0,0,0,0))]
def typedRow411 : LPoly := [(-1,(0,1,0,0,1,0)),(13,(1,1,0,0,0,0))]
def typedRow412 : LPoly := [(1,(0,0,0,0,1,1)),(-10,(0,1,0,0,1,0)),(1,(1,0,0,0,0,1)),(63,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow413 : LPoly := [(8,(0,0,0,0,1,1)),(-1,(0,0,1,0,1,1)),(-33,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(8,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(1,(1,1,0,-1,0,0)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow414 : LPoly := [(20,(0,0,0,0,1,1)),(-5,(0,0,1,0,1,1)),(-1,(0,1,0,-1,1,0)),(-42,(0,1,0,0,1,0)),(-1,(0,1,0,1,1,0)),(-4,(0,1,1,0,1,0)),(20,(1,0,0,0,0,1)),(-4,(1,0,1,0,0,1)),(5,(1,1,0,-1,0,0)),(150,(1,1,0,0,0,0)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow415 : LPoly := [(1,(0,0,0,-1,1,1)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,1,1)),(-7,(0,0,1,0,1,1)),(-1,(0,0,1,1,1,1)),(-2,(0,1,0,-1,1,0)),(-17,(0,1,0,0,1,0)),(-2,(0,1,0,1,1,0)),(-4,(0,1,1,0,1,0)),(-1,(0,1,1,1,1,0)),(1,(1,0,0,-1,0,1)),(18,(1,0,0,0,0,1)),(1,(1,0,0,1,0,1)),(-4,(1,0,1,0,0,1)),(-1,(1,0,1,1,0,1)),(6,(1,1,0,-1,0,0)),(65,(1,1,0,0,0,0)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def typedRow416 : LPoly := [(1,(0,0,0,-1,1,1)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,1,1)),(-2,(0,0,1,0,1,1)),(-2,(0,0,1,1,1,1)),(-1,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(-1,(0,1,1,1,1,0)),(1,(1,0,0,-1,0,1)),(5,(1,0,0,0,0,1)),(1,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,1)),(-1,(1,0,1,1,0,1)),(1,(1,1,0,-1,0,0)),(8,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixDet5S3_2_3_4_5_7_8_9_10Val : UPoly := [(2,typedRow410),(3,typedRow411),(4,typedRow412),(5,typedRow413),(6,typedRow414),(7,typedRow415),(8,typedRow416)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_2_3_4_5_7_8_9_10 : detFuel 8 SixDet5M [2, 3, 4, 5, 7, 8, 9, 10] 3 = SixDet5S3_2_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [3, 4, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [2, 4, 5, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [2, 3, 5, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [2, 3, 4, 7, 8, 9, 10] 4))) ([])))) = SixDet5S3_2_3_4_5_7_8_9_10Val
  rw [SixDet5S4_3_4_5_7_8_9_10, SixDet5S4_2_4_5_7_8_9_10, SixDet5S4_2_3_5_7_8_9_10, SixDet5S4_2_3_4_7_8_9_10]
  all_goals decide +kernel

def typedRow417 : LPoly := [(-1,(1,0,0,0,0,0))]
def typedRow418 : LPoly := [(1,(0,0,0,0,1,0)),(-17,(1,0,0,0,0,0))]
def typedRow419 : LPoly := [(14,(0,0,0,0,1,0)),(-114,(1,0,0,0,0,0))]
def typedRow420 : LPoly := [(1,(0,-1,0,0,1,1)),(72,(0,0,0,0,1,0)),(-1,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,0,0)),(-386,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0))]
def typedRow421 : LPoly := [(9,(0,-1,0,0,1,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,1,0)),(169,(0,0,0,0,1,0)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0)),(-7,(1,0,-1,0,0,0)),(-9,(1,0,0,-1,0,0)),(-698,(1,0,0,0,0,0)),(-9,(1,0,0,1,0,0)),(-7,(1,0,1,0,0,0))]
def typedRow422 : LPoly := [(26,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,1)),(4,(0,0,-1,0,1,0)),(6,(0,0,0,-1,1,0)),(181,(0,0,0,0,1,0)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,1,0)),(-1,(1,0,-1,-1,0,0)),(-16,(1,0,-1,0,0,0)),(-27,(1,0,0,-1,0,0)),(-652,(1,0,0,0,0,0)),(-27,(1,0,0,1,0,0)),(-16,(1,0,1,0,0,0)),(-1,(1,0,1,1,0,0))]
def typedRow423 : LPoly := [(1,(0,-1,0,-1,1,1)),(27,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,1)),(3,(0,-1,1,0,1,1)),(1,(0,0,-1,-1,1,0)),(4,(0,0,-1,0,1,0)),(9,(0,0,0,-1,1,0)),(76,(0,0,0,0,1,0)),(9,(0,0,0,1,1,0)),(4,(0,0,1,0,1,0)),(1,(0,0,1,1,1,0)),(-4,(1,0,-1,-1,0,0)),(-13,(1,0,-1,0,0,0)),(-30,(1,0,0,-1,0,0)),(-277,(1,0,0,0,0,0)),(-30,(1,0,0,1,0,0)),(-13,(1,0,1,0,0,0)),(-4,(1,0,1,1,0,0))]
def typedRow424 : LPoly := [(2,(0,-1,0,-1,1,1)),(7,(0,-1,0,0,1,1)),(2,(0,-1,0,1,1,1)),(1,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,1)),(1,(0,0,-1,-1,1,0)),(1,(0,0,-1,0,1,0)),(2,(0,0,0,-1,1,0)),(9,(0,0,0,0,1,0)),(2,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0)),(1,(0,0,1,1,1,0)),(-3,(1,0,-1,-1,0,0)),(-3,(1,0,-1,0,0,0)),(-9,(1,0,0,-1,0,0)),(-39,(1,0,0,0,0,0)),(-9,(1,0,0,1,0,0)),(-3,(1,0,1,0,0,0)),(-3,(1,0,1,1,0,0))]
def SixDet5S3_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow417),(2,typedRow418),(3,typedRow419),(4,typedRow420),(5,typedRow421),(6,typedRow422),(7,typedRow423),(8,typedRow424)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_2_3_5_6_7_8_9_10 : detFuel 8 SixDet5M [2, 3, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [3, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [2, 3, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet5S3_2_3_5_6_7_8_9_10Val
  rw [SixDet5S4_3_5_6_7_8_9_10, SixDet5S4_2_5_6_7_8_9_10, SixDet5S4_2_3_6_7_8_9_10]
  all_goals decide +kernel

def typedRow425 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow426 : LPoly := [(18,(0,0,0,0,0,0)),(-1,(1,0,0,0,-1,0))]
def typedRow427 : LPoly := [(127,(0,0,0,0,0,0)),(-14,(1,0,0,0,-1,0))]
def typedRow428 : LPoly := [(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(449,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(-72,(1,0,0,0,-1,0)),(-1,(1,1,0,0,-1,-1))]
def typedRow429 : LPoly := [(9,(0,-1,0,0,0,1)),(7,(0,0,-1,0,0,0)),(10,(0,0,0,-1,0,0)),(841,(0,0,0,0,0,0)),(10,(0,0,0,1,0,0)),(7,(0,0,1,0,0,0)),(9,(0,1,0,0,0,-1)),(-1,(1,0,-1,0,-1,0)),(-1,(1,0,0,-1,-1,0)),(-169,(1,0,0,0,-1,0)),(-1,(1,0,0,1,-1,0)),(-1,(1,0,1,0,-1,0)),(-9,(1,1,0,0,-1,-1))]
def typedRow430 : LPoly := [(26,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(16,(0,0,-1,0,0,0)),(32,(0,0,0,-1,0,0)),(806,(0,0,0,0,0,0)),(32,(0,0,0,1,0,0)),(16,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(26,(0,1,0,0,0,-1)),(-4,(1,0,-1,0,-1,0)),(-6,(1,0,0,-1,-1,0)),(-181,(1,0,0,0,-1,0)),(-6,(1,0,0,1,-1,0)),(-4,(1,0,1,0,-1,0)),(-1,(1,1,-1,0,-1,-1)),(-26,(1,1,0,0,-1,-1))]
def typedRow431 : LPoly := [(1,(0,-1,0,-1,0,1)),(27,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(3,(0,-1,1,0,0,1)),(4,(0,0,-1,-1,0,0)),(13,(0,0,-1,0,0,0)),(37,(0,0,0,-1,0,0)),(346,(0,0,0,0,0,0)),(37,(0,0,0,1,0,0)),(13,(0,0,1,0,0,0)),(4,(0,0,1,1,0,0)),(3,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(27,(0,1,0,0,0,-1)),(1,(0,1,0,1,0,-1)),(-1,(1,0,-1,-1,-1,0)),(-4,(1,0,-1,0,-1,0)),(-9,(1,0,0,-1,-1,0)),(-76,(1,0,0,0,-1,0)),(-9,(1,0,0,1,-1,0))]
def typedRow432 : LPoly := [(-4,(1,0,1,0,-1,0)),(-1,(1,0,1,1,-1,0)),(-3,(1,1,-1,0,-1,-1)),(-1,(1,1,0,-1,-1,-1)),(-27,(1,1,0,0,-1,-1)),(-1,(1,1,0,1,-1,-1))]
def typedRow433 : LPoly := (typedRow431++typedRow432)
def typedRow434 : LPoly := [(2,(0,-1,0,-1,0,1)),(7,(0,-1,0,0,0,1)),(2,(0,-1,0,1,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(3,(0,0,-1,-1,0,0)),(3,(0,0,-1,0,0,0)),(11,(0,0,0,-1,0,0)),(48,(0,0,0,0,0,0)),(11,(0,0,0,1,0,0)),(3,(0,0,1,0,0,0)),(3,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,0,-1)),(7,(0,1,0,0,0,-1)),(2,(0,1,0,1,0,-1)),(-1,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,0,-1,0)),(-2,(1,0,0,-1,-1,0))]
def typedRow435 : LPoly := [(-9,(1,0,0,0,-1,0)),(-2,(1,0,0,1,-1,0)),(-1,(1,0,1,0,-1,0)),(-1,(1,0,1,1,-1,0)),(-1,(1,1,-1,-1,-1,-1)),(-1,(1,1,-1,0,-1,-1)),(-2,(1,1,0,-1,-1,-1)),(-7,(1,1,0,0,-1,-1)),(-2,(1,1,0,1,-1,-1))]
def typedRow436 : LPoly := (typedRow434++typedRow435)
def SixDet5S3_2_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow425),(2,typedRow426),(3,typedRow427),(4,typedRow428),(5,typedRow429),(6,typedRow430),(7,typedRow433),(8,typedRow436)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_2_4_5_6_7_8_9_10 : detFuel 8 SixDet5M [2, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_2_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 7 SixDet5M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [2, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [2, 4, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet5S3_2_4_5_6_7_8_9_10Val
  rw [SixDet5S4_4_5_6_7_8_9_10, SixDet5S4_2_5_6_7_8_9_10, SixDet5S4_2_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow437 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow438 : LPoly := [(20,(0,0,0,0,0,0))]
def typedRow439 : LPoly := [(161,(0,0,0,0,0,0))]
def typedRow440 : LPoly := [(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(674,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1))]
def typedRow441 : LPoly := [(10,(0,-1,0,0,0,1)),(9,(0,0,-1,0,0,0)),(12,(0,0,0,-1,0,0)),(1583,(0,0,0,0,0,0)),(12,(0,0,0,1,0,0)),(9,(0,0,1,0,0,0)),(10,(0,1,0,0,0,-1))]
def typedRow442 : LPoly := [(35,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(28,(0,0,-1,0,0,0)),(50,(0,0,0,-1,0,0)),(2098,(0,0,0,0,0,0)),(50,(0,0,0,1,0,0)),(28,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(35,(0,1,0,0,0,-1))]
def typedRow443 : LPoly := [(1,(0,-1,0,-1,0,1)),(53,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(4,(0,-1,1,0,0,1)),(6,(0,0,-1,-1,0,0)),(37,(0,0,-1,0,0,0)),(88,(0,0,0,-1,0,0)),(1495,(0,0,0,0,0,0)),(88,(0,0,0,1,0,0)),(37,(0,0,1,0,0,0)),(6,(0,0,1,1,0,0)),(4,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(53,(0,1,0,0,0,-1)),(1,(0,1,0,1,0,-1))]
def typedRow444 : LPoly := [(3,(0,-1,0,-1,0,1)),(34,(0,-1,0,0,0,1)),(3,(0,-1,0,1,0,1)),(4,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(9,(0,0,-1,-1,0,0)),(21,(0,0,-1,0,0,0)),(63,(0,0,0,-1,0,0)),(504,(0,0,0,0,0,0)),(63,(0,0,0,1,0,0)),(21,(0,0,1,0,0,0)),(9,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(4,(0,1,-1,0,0,-1)),(3,(0,1,0,-1,0,-1)),(34,(0,1,0,0,0,-1)),(3,(0,1,0,1,0,-1))]
def typedRow445 : LPoly := [(2,(0,-1,0,-1,0,1)),(7,(0,-1,0,0,0,1)),(2,(0,-1,0,1,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(4,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,0,0)),(13,(0,0,0,-1,0,0)),(58,(0,0,0,0,0,0)),(13,(0,0,0,1,0,0)),(4,(0,0,1,0,0,0)),(4,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,0,-1)),(7,(0,1,0,0,0,-1)),(2,(0,1,0,1,0,-1))]
def SixDet5S3_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow437),(1,typedRow438),(2,typedRow439),(3,typedRow440),(4,typedRow441),(5,typedRow442),(6,typedRow443),(7,typedRow444),(8,typedRow445)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S3_3_4_5_6_7_8_9_10 : detFuel 8 SixDet5M [3, 4, 5, 6, 7, 8, 9, 10] 3 = SixDet5S3_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 7 SixDet5M [4, 5, 6, 7, 8, 9, 10] 4)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [3, 5, 6, 7, 8, 9, 10] 4))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, -1, 0)) (detFuel 7 SixDet5M [3, 4, 6, 7, 8, 9, 10] 4)) ([]))) = SixDet5S3_3_4_5_6_7_8_9_10Val
  rw [SixDet5S4_4_5_6_7_8_9_10, SixDet5S4_3_5_6_7_8_9_10, SixDet5S4_3_4_6_7_8_9_10]
  all_goals decide +kernel

def typedRow446 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow447 : LPoly := [(-17,(0,0,0,0,0,0)),(1,(0,1,0,0,0,0))]
def typedRow448 : LPoly := [(-113,(0,0,0,0,0,0)),(13,(0,1,0,0,0,0))]
def typedRow449 : LPoly := [(-1,(0,-1,0,0,0,1)),(-1,(0,0,0,-1,0,0)),(-375,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(-1,(0,0,0,1,0,0)),(-1,(0,1,0,0,0,-1)),(63,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow450 : LPoly := [(-8,(0,-1,0,0,0,1)),(-9,(0,0,0,-1,0,0)),(-659,(0,0,0,0,0,0)),(8,(0,0,0,0,0,1)),(-9,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,1,0,-1,0,0)),(-8,(0,1,0,0,0,-1)),(142,(0,1,0,0,0,0)),(1,(0,1,0,1,0,0)),(7,(0,1,1,0,0,0))]
def typedRow451 : LPoly := [(-20,(0,-1,0,0,0,1)),(-25,(0,0,0,-1,0,0)),(-599,(0,0,0,0,0,0)),(20,(0,0,0,0,0,1)),(-25,(0,0,0,1,0,0)),(-4,(0,0,1,0,0,1)),(5,(0,1,0,-1,0,0)),(-20,(0,1,0,0,0,-1)),(150,(0,1,0,0,0,0)),(5,(0,1,0,1,0,0)),(16,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))]
def typedRow452 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-18,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,1)),(-24,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(-253,(0,0,0,0,0,0)),(18,(0,0,0,0,0,1)),(-24,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-4,(0,0,1,0,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,-1,0,-1)),(6,(0,1,0,-1,0,0)),(-18,(0,1,0,0,0,-1)),(65,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(6,(0,1,0,1,0,0)),(13,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0))]
def typedRow453 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-5,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,1)),(-6,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(-37,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(-6,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(-1,(0,0,1,0,0,1)),(-1,(0,0,1,1,0,1)),(-1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(-5,(0,1,0,0,0,-1)),(8,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(3,(0,1,1,0,0,0)),(3,(0,1,1,1,0,0))]
def SixDet5S2_0_1_3_4_5_7_8_9_10Val : UPoly := [(2,typedRow446),(3,typedRow447),(4,typedRow448),(5,typedRow449),(6,typedRow450),(7,typedRow451),(8,typedRow452),(9,typedRow453)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_0_1_3_4_5_7_8_9_10 : detFuel 9 SixDet5M [0, 1, 3, 4, 5, 7, 8, 9, 10] 2 = SixDet5S2_0_1_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [1, 3, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 3, 4, 5, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 1, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 1, 3, 5, 7, 8, 9, 10] 3))) ([])))) = SixDet5S2_0_1_3_4_5_7_8_9_10Val
  rw [SixDet5S3_1_3_4_5_7_8_9_10, SixDet5S3_0_3_4_5_7_8_9_10, SixDet5S3_0_1_4_5_7_8_9_10, SixDet5S3_0_1_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow454 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow455 : LPoly := [(1,(0,-1,0,0,0,0)),(-17,(0,0,0,0,0,0))]
def typedRow456 : LPoly := [(13,(0,-1,0,0,0,0)),(-114,(0,0,0,0,0,0))]
def typedRow457 : LPoly := [(1,(0,-1,-1,0,0,0)),(63,(0,-1,0,0,0,0)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(-386,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0))]
def typedRow458 : LPoly := [(7,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(142,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(-1,(0,0,-1,0,0,-1)),(-7,(0,0,-1,0,0,0)),(-9,(0,0,0,-1,0,0)),(8,(0,0,0,0,0,-1)),(-698,(0,0,0,0,0,0)),(-9,(0,0,0,1,0,0)),(-7,(0,0,1,0,0,0))]
def typedRow459 : LPoly := [(1,(0,-1,-1,-1,0,0)),(16,(0,-1,-1,0,0,0)),(5,(0,-1,0,-1,0,0)),(150,(0,-1,0,0,0,0)),(5,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,0,-1)),(-16,(0,0,-1,0,0,0)),(-27,(0,0,0,-1,0,0)),(20,(0,0,0,0,0,-1)),(-652,(0,0,0,0,0,0)),(-27,(0,0,0,1,0,0)),(-16,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0))]
def typedRow460 : LPoly := [(4,(0,-1,-1,-1,0,0)),(13,(0,-1,-1,0,0,0)),(6,(0,-1,0,-1,0,0)),(65,(0,-1,0,0,0,0)),(6,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,-1)),(-4,(0,0,-1,-1,0,0)),(-4,(0,0,-1,0,0,-1)),(-13,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,-1)),(-30,(0,0,0,-1,0,0)),(18,(0,0,0,0,0,-1)),(-277,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(-30,(0,0,0,1,0,0)),(-13,(0,0,1,0,0,0)),(-4,(0,0,1,1,0,0))]
def typedRow461 : LPoly := [(3,(0,-1,-1,-1,0,0)),(3,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(8,(0,-1,0,0,0,0)),(1,(0,-1,0,1,0,0)),(-1,(0,0,-1,-1,0,-1)),(-3,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(-3,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,-1)),(-9,(0,0,0,-1,0,0)),(5,(0,0,0,0,0,-1)),(-39,(0,0,0,0,0,0)),(1,(0,0,0,1,0,-1)),(-9,(0,0,0,1,0,0)),(-3,(0,0,1,0,0,0)),(-3,(0,0,1,1,0,0))]
def SixDet5S2_0_1_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow454),(3,typedRow455),(4,typedRow456),(5,typedRow457),(6,typedRow458),(7,typedRow459),(8,typedRow460),(9,typedRow461)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_0_1_3_5_6_7_8_9_10 : detFuel 9 SixDet5M [0, 1, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet5S2_0_1_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [1, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 1, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet5S2_0_1_3_5_6_7_8_9_10Val
  rw [SixDet5S3_1_3_5_6_7_8_9_10, SixDet5S3_0_3_5_6_7_8_9_10, SixDet5S3_0_1_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow462 : LPoly := [(1,(1,1,0,0,0,0))]
def typedRow463 : LPoly := [(-1,(0,1,0,0,1,0)),(13,(1,1,0,0,0,0))]
def typedRow464 : LPoly := [(1,(0,0,0,0,1,1)),(-10,(0,1,0,0,1,0)),(1,(1,0,0,0,0,1)),(63,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow465 : LPoly := [(8,(0,0,0,0,1,1)),(-1,(0,0,1,0,1,1)),(-33,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(8,(1,0,0,0,0,1)),(-1,(1,0,1,0,0,1)),(1,(1,1,0,-1,0,0)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow466 : LPoly := [(20,(0,0,0,0,1,1)),(-5,(0,0,1,0,1,1)),(-1,(0,1,0,-1,1,0)),(-42,(0,1,0,0,1,0)),(-1,(0,1,0,1,1,0)),(-4,(0,1,1,0,1,0)),(20,(1,0,0,0,0,1)),(-4,(1,0,1,0,0,1)),(5,(1,1,0,-1,0,0)),(150,(1,1,0,0,0,0)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow467 : LPoly := [(1,(0,0,0,-1,1,1)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,1,1)),(-7,(0,0,1,0,1,1)),(-1,(0,0,1,1,1,1)),(-2,(0,1,0,-1,1,0)),(-17,(0,1,0,0,1,0)),(-2,(0,1,0,1,1,0)),(-4,(0,1,1,0,1,0)),(-1,(0,1,1,1,1,0)),(1,(1,0,0,-1,0,1)),(18,(1,0,0,0,0,1)),(1,(1,0,0,1,0,1)),(-4,(1,0,1,0,0,1)),(-1,(1,0,1,1,0,1)),(6,(1,1,0,-1,0,0)),(65,(1,1,0,0,0,0)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def typedRow468 : LPoly := [(1,(0,0,0,-1,1,1)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,1,1)),(-2,(0,0,1,0,1,1)),(-2,(0,0,1,1,1,1)),(-1,(0,1,0,0,1,0)),(-1,(0,1,1,0,1,0)),(-1,(0,1,1,1,1,0)),(1,(1,0,0,-1,0,1)),(5,(1,0,0,0,0,1)),(1,(1,0,0,1,0,1)),(-1,(1,0,1,0,0,1)),(-1,(1,0,1,1,0,1)),(1,(1,1,0,-1,0,0)),(8,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def SixDet5S2_0_2_3_4_5_7_8_9_10Val : UPoly := [(3,typedRow462),(4,typedRow463),(5,typedRow464),(6,typedRow465),(7,typedRow466),(8,typedRow467),(9,typedRow468)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_0_2_3_4_5_7_8_9_10 : detFuel 9 SixDet5M [0, 2, 3, 4, 5, 7, 8, 9, 10] 2 = SixDet5S2_0_2_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [2, 3, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet5M [0, 3, 4, 5, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 2, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 2, 3, 5, 7, 8, 9, 10] 3))) ([])))) = SixDet5S2_0_2_3_4_5_7_8_9_10Val
  rw [SixDet5S3_2_3_4_5_7_8_9_10, SixDet5S3_0_3_4_5_7_8_9_10, SixDet5S3_0_2_4_5_7_8_9_10, SixDet5S3_0_2_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow469 : LPoly := [(-1,(1,0,0,0,0,0))]
def typedRow470 : LPoly := [(1,(0,0,0,0,1,0)),(-17,(1,0,0,0,0,0))]
def typedRow471 : LPoly := [(14,(0,0,0,0,1,0)),(-114,(1,0,0,0,0,0))]
def typedRow472 : LPoly := [(1,(0,-1,0,0,1,1)),(72,(0,0,0,0,1,0)),(-1,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,0,0)),(-386,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0))]
def typedRow473 : LPoly := [(9,(0,-1,0,0,1,1)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,1,0)),(169,(0,0,0,0,1,0)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0)),(-7,(1,0,-1,0,0,0)),(-9,(1,0,0,-1,0,0)),(-698,(1,0,0,0,0,0)),(-9,(1,0,0,1,0,0)),(-7,(1,0,1,0,0,0))]
def typedRow474 : LPoly := [(26,(0,-1,0,0,1,1)),(1,(0,-1,1,0,1,1)),(4,(0,0,-1,0,1,0)),(6,(0,0,0,-1,1,0)),(181,(0,0,0,0,1,0)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,1,0)),(-1,(1,0,-1,-1,0,0)),(-16,(1,0,-1,0,0,0)),(-27,(1,0,0,-1,0,0)),(-652,(1,0,0,0,0,0)),(-27,(1,0,0,1,0,0)),(-16,(1,0,1,0,0,0)),(-1,(1,0,1,1,0,0))]
def typedRow475 : LPoly := [(1,(0,-1,0,-1,1,1)),(27,(0,-1,0,0,1,1)),(1,(0,-1,0,1,1,1)),(3,(0,-1,1,0,1,1)),(1,(0,0,-1,-1,1,0)),(4,(0,0,-1,0,1,0)),(9,(0,0,0,-1,1,0)),(76,(0,0,0,0,1,0)),(9,(0,0,0,1,1,0)),(4,(0,0,1,0,1,0)),(1,(0,0,1,1,1,0)),(-4,(1,0,-1,-1,0,0)),(-13,(1,0,-1,0,0,0)),(-30,(1,0,0,-1,0,0)),(-277,(1,0,0,0,0,0)),(-30,(1,0,0,1,0,0)),(-13,(1,0,1,0,0,0)),(-4,(1,0,1,1,0,0))]
def typedRow476 : LPoly := [(2,(0,-1,0,-1,1,1)),(7,(0,-1,0,0,1,1)),(2,(0,-1,0,1,1,1)),(1,(0,-1,1,0,1,1)),(1,(0,-1,1,1,1,1)),(1,(0,0,-1,-1,1,0)),(1,(0,0,-1,0,1,0)),(2,(0,0,0,-1,1,0)),(9,(0,0,0,0,1,0)),(2,(0,0,0,1,1,0)),(1,(0,0,1,0,1,0)),(1,(0,0,1,1,1,0)),(-3,(1,0,-1,-1,0,0)),(-3,(1,0,-1,0,0,0)),(-9,(1,0,0,-1,0,0)),(-39,(1,0,0,0,0,0)),(-9,(1,0,0,1,0,0)),(-3,(1,0,1,0,0,0)),(-3,(1,0,1,1,0,0))]
def SixDet5S2_0_2_3_5_6_7_8_9_10Val : UPoly := [(2,typedRow469),(3,typedRow470),(4,typedRow471),(5,typedRow472),(6,typedRow473),(7,typedRow474),(8,typedRow475),(9,typedRow476)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_0_2_3_5_6_7_8_9_10 : detFuel 9 SixDet5M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet5S2_0_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet5M [0, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 2, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet5S2_0_2_3_5_6_7_8_9_10Val
  rw [SixDet5S3_2_3_5_6_7_8_9_10, SixDet5S3_0_3_5_6_7_8_9_10, SixDet5S3_0_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow477 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow478 : LPoly := [(20,(0,0,0,0,0,0))]
def typedRow479 : LPoly := [(161,(0,0,0,0,0,0))]
def typedRow480 : LPoly := [(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(674,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1))]
def typedRow481 : LPoly := [(10,(0,-1,0,0,0,1)),(9,(0,0,-1,0,0,0)),(12,(0,0,0,-1,0,0)),(1583,(0,0,0,0,0,0)),(12,(0,0,0,1,0,0)),(9,(0,0,1,0,0,0)),(10,(0,1,0,0,0,-1))]
def typedRow482 : LPoly := [(35,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(28,(0,0,-1,0,0,0)),(50,(0,0,0,-1,0,0)),(2098,(0,0,0,0,0,0)),(50,(0,0,0,1,0,0)),(28,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(35,(0,1,0,0,0,-1))]
def typedRow483 : LPoly := [(1,(0,-1,0,-1,0,1)),(53,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(4,(0,-1,1,0,0,1)),(6,(0,0,-1,-1,0,0)),(37,(0,0,-1,0,0,0)),(88,(0,0,0,-1,0,0)),(1495,(0,0,0,0,0,0)),(88,(0,0,0,1,0,0)),(37,(0,0,1,0,0,0)),(6,(0,0,1,1,0,0)),(4,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(53,(0,1,0,0,0,-1)),(1,(0,1,0,1,0,-1))]
def typedRow484 : LPoly := [(3,(0,-1,0,-1,0,1)),(34,(0,-1,0,0,0,1)),(3,(0,-1,0,1,0,1)),(4,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(9,(0,0,-1,-1,0,0)),(21,(0,0,-1,0,0,0)),(63,(0,0,0,-1,0,0)),(504,(0,0,0,0,0,0)),(63,(0,0,0,1,0,0)),(21,(0,0,1,0,0,0)),(9,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(4,(0,1,-1,0,0,-1)),(3,(0,1,0,-1,0,-1)),(34,(0,1,0,0,0,-1)),(3,(0,1,0,1,0,-1))]
def typedRow485 : LPoly := [(2,(0,-1,0,-1,0,1)),(7,(0,-1,0,0,0,1)),(2,(0,-1,0,1,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(4,(0,0,-1,-1,0,0)),(4,(0,0,-1,0,0,0)),(13,(0,0,0,-1,0,0)),(58,(0,0,0,0,0,0)),(13,(0,0,0,1,0,0)),(4,(0,0,1,0,0,0)),(4,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,0,-1)),(7,(0,1,0,0,0,-1)),(2,(0,1,0,1,0,-1))]
def SixDet5S2_0_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow477),(2,typedRow478),(3,typedRow479),(4,typedRow480),(5,typedRow481),(6,typedRow482),(7,typedRow483),(8,typedRow484),(9,typedRow485)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_0_3_4_5_6_7_8_9_10 : detFuel 9 SixDet5M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet5S2_0_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [0, 3, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet5S2_0_3_4_5_6_7_8_9_10Val
  rw [SixDet5S3_3_4_5_6_7_8_9_10, SixDet5S3_0_4_5_6_7_8_9_10, SixDet5S3_0_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow486 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow487 : LPoly := [(20,(0,0,0,0,0,0)),(-1,(0,1,0,0,0,0))]
def typedRow488 : LPoly := [(162,(0,0,0,0,0,0)),(-15,(0,1,0,0,0,0))]
def typedRow489 : LPoly := [(1,(-1,0,0,0,1,0)),(-1,(-1,1,0,0,1,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,0,-1,0,0)),(685,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(1,(0,0,0,1,0,0)),(1,(0,1,0,0,0,-1)),(-88,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow490 : LPoly := [(11,(-1,0,0,0,1,0)),(1,(-1,0,0,0,1,1)),(-10,(-1,1,0,0,1,0)),(11,(0,-1,0,0,0,1)),(12,(0,0,0,-1,0,0)),(1625,(0,0,0,0,0,0)),(-10,(0,0,0,0,0,1)),(12,(0,0,0,1,0,0)),(1,(0,0,1,0,0,1)),(-1,(0,1,0,-1,0,0)),(11,(0,1,0,0,0,-1)),(-257,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,0)),(-9,(0,1,1,0,0,0)),(11,(1,0,0,0,-1,0))]
def typedRow491 : LPoly := [(1,(-1,-1,0,0,1,1)),(41,(-1,0,0,0,1,0)),(7,(-1,0,0,0,1,1)),(-1,(-1,0,1,0,1,1)),(-33,(-1,1,0,0,1,0)),(-1,(-1,1,1,0,1,0)),(43,(0,-1,0,0,0,1)),(50,(0,0,0,-1,0,0)),(2162,(0,0,0,0,0,0)),(-35,(0,0,0,0,0,1)),(50,(0,0,0,1,0,0)),(6,(0,0,1,0,0,1)),(-7,(0,1,0,-1,0,0)),(43,(0,1,0,0,0,-1)),(-392,(0,1,0,0,0,0)),(-7,(0,1,0,1,0,0)),(-29,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0)),(41,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow492 : LPoly := [(7,(-1,-1,0,0,1,1)),(1,(-1,0,0,-1,1,0)),(62,(-1,0,0,0,1,0)),(13,(-1,0,0,0,1,1)),(1,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,1)),(-1,(-1,1,0,-1,1,0)),(-42,(-1,1,0,0,1,0)),(-1,(-1,1,0,1,1,0)),(-4,(-1,1,1,0,1,0)),(1,(0,-1,0,-1,0,1)),(71,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(86,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(1527,(0,0,0,0,0,0)),(-51,(0,0,0,0,0,1)),(86,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(11,(0,0,1,0,0,1))]
def typedRow493 : LPoly := [(1,(0,0,1,1,0,1)),(1,(0,1,0,-1,0,-1)),(-15,(0,1,0,-1,0,0)),(71,(0,1,0,0,0,-1)),(-298,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(-15,(0,1,0,1,0,0)),(-40,(0,1,1,0,0,0)),(-6,(0,1,1,1,0,0)),(1,(1,0,0,-1,-1,0)),(62,(1,0,0,0,-1,0)),(1,(1,0,0,1,-1,0)),(7,(1,1,0,0,-1,-1))]
def typedRow494 : LPoly := (typedRow492++typedRow493)
def typedRow495 : LPoly := [(13,(-1,-1,0,0,1,1)),(3,(-1,0,0,-1,1,0)),(1,(-1,0,0,-1,1,1)),(35,(-1,0,0,0,1,0)),(5,(-1,0,0,0,1,1)),(3,(-1,0,0,1,1,0)),(1,(-1,0,0,1,1,1)),(-4,(-1,0,1,0,1,1)),(-1,(-1,0,1,1,1,1)),(-2,(-1,1,0,-1,1,0)),(-17,(-1,1,0,0,1,0)),(-2,(-1,1,0,1,1,0)),(-4,(-1,1,1,0,1,0)),(-1,(-1,1,1,1,1,0)),(4,(0,-1,0,-1,0,1)),(46,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,1)),(55,(0,0,0,-1,0,0)),(-3,(0,0,0,-1,0,1)),(507,(0,0,0,0,0,0))]
def typedRow496 : LPoly := [(-28,(0,0,0,0,0,1)),(55,(0,0,0,1,0,0)),(-3,(0,0,0,1,0,1)),(6,(0,0,1,0,0,1)),(3,(0,0,1,1,0,1)),(4,(0,1,0,-1,0,-1)),(-10,(0,1,0,-1,0,0)),(46,(0,1,0,0,0,-1)),(-97,(0,1,0,0,0,0)),(4,(0,1,0,1,0,-1)),(-10,(0,1,0,1,0,0)),(-22,(0,1,1,0,0,0)),(-10,(0,1,1,1,0,0)),(3,(1,0,0,-1,-1,0)),(35,(1,0,0,0,-1,0)),(3,(1,0,0,1,-1,0)),(13,(1,1,0,0,-1,-1))]
def typedRow497 : LPoly := (typedRow495++typedRow496)
def typedRow498 : LPoly := [(1,(-1,-1,0,-1,1,1)),(5,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(1,(-1,0,0,-1,1,0)),(6,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,1)),(-1,(-1,0,1,1,1,1)),(-1,(-1,1,0,0,1,0)),(-1,(-1,1,1,0,1,0)),(-1,(-1,1,1,1,1,0)),(2,(0,-1,0,-1,0,1)),(10,(0,-1,0,0,0,1)),(2,(0,-1,0,1,0,1)),(9,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(58,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(9,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1))]
def typedRow499 : LPoly := [(1,(0,0,1,0,0,1)),(1,(0,0,1,1,0,1)),(2,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(10,(0,1,0,0,0,-1)),(-9,(0,1,0,0,0,0)),(2,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-4,(0,1,1,0,0,0)),(-4,(0,1,1,1,0,0)),(1,(1,0,0,-1,-1,0)),(6,(1,0,0,0,-1,0)),(1,(1,0,0,1,-1,0)),(1,(1,1,0,-1,-1,-1)),(5,(1,1,0,0,-1,-1)),(1,(1,1,0,1,-1,-1))]
def typedRow500 : LPoly := (typedRow498++typedRow499)
def SixDet5S2_1_2_3_4_5_7_8_9_10Val : UPoly := [(1,typedRow486),(2,typedRow487),(3,typedRow488),(4,typedRow489),(5,typedRow490),(6,typedRow491),(7,typedRow494),(8,typedRow497),(9,typedRow500)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_1_2_3_4_5_7_8_9_10 : detFuel 9 SixDet5M [1, 2, 3, 4, 5, 7, 8, 9, 10] 2 = SixDet5S2_1_2_3_4_5_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [2, 3, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet5M [1, 3, 4, 5, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [1, 2, 4, 5, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [1, 2, 3, 5, 7, 8, 9, 10] 3))) ([])))) = SixDet5S2_1_2_3_4_5_7_8_9_10Val
  rw [SixDet5S3_2_3_4_5_7_8_9_10, SixDet5S3_1_3_4_5_7_8_9_10, SixDet5S3_1_2_4_5_7_8_9_10, SixDet5S3_1_2_3_5_7_8_9_10]
  all_goals decide +kernel

def typedRow501 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow502 : LPoly := [(-1,(0,-1,0,0,0,0)),(19,(0,0,0,0,0,0))]
def typedRow503 : LPoly := [(1,(-1,0,0,0,1,0)),(-16,(0,-1,0,0,0,0)),(147,(0,0,0,0,0,0))]
def typedRow504 : LPoly := [(14,(-1,0,0,0,1,0)),(-1,(0,-1,-1,0,0,0)),(-101,(0,-1,0,0,0,0)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(-1,(0,0,0,0,0,-1)),(599,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0))]
def typedRow505 : LPoly := [(1,(-1,-1,0,0,1,1)),(72,(-1,0,0,0,1,0)),(-10,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-320,(0,-1,0,0,0,0)),(-1,(0,-1,0,1,0,0)),(1,(0,0,-1,0,0,-1)),(9,(0,0,-1,0,0,0)),(11,(0,0,0,-1,0,0)),(-11,(0,0,0,0,0,-1)),(1385,(0,0,0,0,0,0)),(11,(0,0,0,1,0,0)),(9,(0,0,1,0,0,0))]
def typedRow506 : LPoly := [(9,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,1,0)),(169,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(-1,(0,-1,-1,-1,0,0)),(-36,(0,-1,-1,0,0,0)),(-8,(0,-1,0,-1,0,0)),(-534,(0,-1,0,0,0,0)),(-8,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,0)),(7,(0,0,-1,0,0,-1)),(29,(0,0,-1,0,0,0)),(44,(0,0,0,-1,0,0)),(-43,(0,0,0,0,0,-1)),(1819,(0,0,0,0,0,0)),(44,(0,0,0,1,0,0)),(29,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0))]
def typedRow507 : LPoly := [(-1,(1,0,0,0,-1,-1))]
def typedRow508 : LPoly := (typedRow506++typedRow507)
def typedRow509 : LPoly := [(26,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(4,(-1,0,-1,0,1,0)),(6,(-1,0,0,-1,1,0)),(181,(-1,0,0,0,1,0)),(6,(-1,0,0,1,1,0)),(4,(-1,0,1,0,1,0)),(-7,(0,-1,-1,-1,0,0)),(-56,(0,-1,-1,0,0,0)),(-20,(0,-1,0,-1,0,0)),(-448,(0,-1,0,0,0,0)),(-20,(0,-1,0,1,0,0)),(1,(0,0,-1,-1,0,-1)),(6,(0,0,-1,-1,0,0)),(15,(0,0,-1,0,0,-1)),(40,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,-1)),(77,(0,0,0,-1,0,0)),(-71,(0,0,0,0,0,-1)),(1281,(0,0,0,0,0,0))]
def typedRow510 : LPoly := [(-1,(0,0,0,1,0,-1)),(77,(0,0,0,1,0,0)),(40,(0,0,1,0,0,0)),(6,(0,0,1,1,0,0)),(1,(1,0,-1,0,-1,-1)),(-7,(1,0,0,0,-1,-1))]
def typedRow511 : LPoly := (typedRow509++typedRow510)
def typedRow512 : LPoly := [(1,(-1,-1,0,-1,1,1)),(27,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(3,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,1,0)),(4,(-1,0,-1,0,1,0)),(9,(-1,0,0,-1,1,0)),(76,(-1,0,0,0,1,0)),(9,(-1,0,0,1,1,0)),(4,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(-14,(0,-1,-1,-1,0,0)),(-35,(0,-1,-1,0,0,0)),(-16,(0,-1,0,-1,0,0)),(-162,(0,-1,0,0,0,0)),(-16,(0,-1,0,1,0,0)),(4,(0,0,-1,-1,0,-1)),(10,(0,0,-1,-1,0,0)),(10,(0,0,-1,0,0,-1)),(22,(0,0,-1,0,0,0))]
def typedRow513 : LPoly := [(-4,(0,0,0,-1,0,-1)),(55,(0,0,0,-1,0,0)),(-46,(0,0,0,0,0,-1)),(422,(0,0,0,0,0,0)),(-4,(0,0,0,1,0,-1)),(55,(0,0,0,1,0,0)),(22,(0,0,1,0,0,0)),(10,(0,0,1,1,0,0)),(3,(1,0,-1,0,-1,-1)),(-13,(1,0,0,0,-1,-1))]
def typedRow514 : LPoly := (typedRow512++typedRow513)
def typedRow515 : LPoly := [(2,(-1,-1,0,-1,1,1)),(7,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(1,(-1,0,-1,-1,1,0)),(1,(-1,0,-1,0,1,0)),(2,(-1,0,0,-1,1,0)),(9,(-1,0,0,0,1,0)),(2,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(-7,(0,-1,-1,-1,0,0)),(-7,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,0,0)),(-17,(0,-1,0,0,0,0)),(-2,(0,-1,0,1,0,0)),(2,(0,0,-1,-1,0,-1)),(4,(0,0,-1,-1,0,0)),(2,(0,0,-1,0,0,-1))]
def typedRow516 : LPoly := [(4,(0,0,-1,0,0,0)),(-2,(0,0,0,-1,0,-1)),(11,(0,0,0,-1,0,0)),(-10,(0,0,0,0,0,-1)),(48,(0,0,0,0,0,0)),(-2,(0,0,0,1,0,-1)),(11,(0,0,0,1,0,0)),(4,(0,0,1,0,0,0)),(4,(0,0,1,1,0,0)),(1,(1,0,-1,-1,-1,-1)),(1,(1,0,-1,0,-1,-1)),(-1,(1,0,0,-1,-1,-1)),(-5,(1,0,0,0,-1,-1)),(-1,(1,0,0,1,-1,-1))]
def typedRow517 : LPoly := (typedRow515++typedRow516)
def SixDet5S2_1_2_3_5_6_7_8_9_10Val : UPoly := [(1,typedRow501),(2,typedRow502),(3,typedRow503),(4,typedRow504),(5,typedRow505),(6,typedRow508),(7,typedRow511),(8,typedRow514),(9,typedRow517)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_1_2_3_5_6_7_8_9_10 : detFuel 9 SixDet5M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2 = SixDet5S2_1_2_3_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [2, 3, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet5M [1, 3, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [1, 2, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet5S2_1_2_3_5_6_7_8_9_10Val
  rw [SixDet5S3_2_3_5_6_7_8_9_10, SixDet5S3_1_3_5_6_7_8_9_10, SixDet5S3_1_2_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow518 : LPoly := [(1,(-1,0,0,0,0,0))]
def typedRow519 : LPoly := [(19,(-1,0,0,0,0,0))]
def typedRow520 : LPoly := [(1,(-1,-1,0,0,0,0)),(144,(-1,0,0,0,0,0)),(1,(0,0,0,0,-1,0))]
def typedRow521 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,0)),(560,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(14,(0,0,0,0,-1,0))]
def typedRow522 : LPoly := [(1,(-1,-1,-1,0,0,0)),(63,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(8,(-1,0,-1,0,0,0)),(11,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(1197,(-1,0,0,0,0,0)),(11,(-1,0,0,1,0,0)),(8,(-1,0,1,0,0,0)),(10,(-1,1,0,0,0,-1)),(-10,(0,-1,0,0,-1,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,-1,0)),(1,(0,1,0,0,-1,-1))]
def typedRow523 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(142,(-1,-1,0,0,0,0)),(35,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,0,0)),(1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(41,(-1,0,0,-1,0,0)),(8,(-1,0,0,0,0,-1)),(1400,(-1,0,0,0,0,0)),(41,(-1,0,0,1,0,0)),(21,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,0,0,-1)),(35,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,-1,0)),(-33,(0,-1,0,0,-1,0)),(-1,(0,0,-1,0,-1,-1))]
def typedRow524 : LPoly := [(1,(0,0,-1,0,-1,0)),(1,(0,0,0,-1,-1,0)),(8,(0,0,0,0,-1,-1)),(169,(0,0,0,0,-1,0)),(1,(0,0,0,1,-1,0)),(1,(0,0,1,0,-1,0)),(9,(0,1,0,0,-1,-1))]
def typedRow525 : LPoly := (typedRow523++typedRow524)
def typedRow526 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(16,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(150,(-1,-1,0,0,0,0)),(53,(-1,-1,0,0,0,1)),(5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(61,(-1,0,0,-1,0,0)),(20,(-1,0,0,0,0,-1)),(843,(-1,0,0,0,0,0)),(61,(-1,0,0,1,0,0)),(21,(-1,0,1,0,0,0)),(5,(-1,0,1,1,0,0)),(4,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1))]
def typedRow527 : LPoly := [(53,(-1,1,0,0,0,-1)),(1,(-1,1,0,1,0,-1)),(-4,(0,-1,-1,0,-1,0)),(-1,(0,-1,0,-1,-1,0)),(-42,(0,-1,0,0,-1,0)),(-1,(0,-1,0,1,-1,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(6,(0,0,0,-1,-1,0)),(20,(0,0,0,0,-1,-1)),(181,(0,0,0,0,-1,0)),(6,(0,0,0,1,-1,0)),(4,(0,0,1,0,-1,0)),(1,(0,1,-1,0,-1,-1)),(26,(0,1,0,0,-1,-1))]
def typedRow528 : LPoly := (typedRow526++typedRow527)
def typedRow529 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(65,(-1,-1,0,0,0,0)),(34,(-1,-1,0,0,0,1)),(6,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,-1)),(33,(-1,0,0,-1,0,0)),(18,(-1,0,0,0,0,-1)),(227,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(33,(-1,0,0,1,0,0))]
def typedRow530 : LPoly := [(8,(-1,0,1,0,0,0)),(5,(-1,0,1,1,0,0)),(1,(-1,1,-1,-1,0,-1)),(4,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(34,(-1,1,0,0,0,-1)),(3,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-4,(0,-1,-1,0,-1,0)),(-2,(0,-1,0,-1,-1,0)),(-17,(0,-1,0,0,-1,0)),(-2,(0,-1,0,1,-1,0)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(1,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(18,(0,0,0,0,-1,-1)),(76,(0,0,0,0,-1,0))]
def typedRow531 : LPoly := [(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(4,(0,0,1,0,-1,0)),(1,(0,0,1,1,-1,0)),(3,(0,1,-1,0,-1,-1)),(1,(0,1,0,-1,-1,-1)),(27,(0,1,0,0,-1,-1)),(1,(0,1,0,1,-1,-1))]
def typedRow532 : LPoly := (typedRow529++(typedRow530++typedRow531))
def typedRow533 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(8,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(1,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(5,(-1,0,0,0,0,-1)),(19,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,0,0))]
def typedRow534 : LPoly := [(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,-1,0,-1)),(1,(-1,1,-1,0,0,-1)),(2,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1)),(2,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-1,(0,-1,-1,0,-1,0)),(-1,(0,-1,0,0,-1,0)),(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(5,(0,0,0,0,-1,-1)),(9,(0,0,0,0,-1,0)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0))]
def typedRow535 : LPoly := [(1,(0,0,1,0,-1,0)),(1,(0,0,1,1,-1,0)),(1,(0,1,-1,-1,-1,-1)),(1,(0,1,-1,0,-1,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,0,-1,-1)),(2,(0,1,0,1,-1,-1))]
def typedRow536 : LPoly := (typedRow533++(typedRow534++typedRow535))
def SixDet5S2_1_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow518),(2,typedRow519),(3,typedRow520),(4,typedRow521),(5,typedRow522),(6,typedRow525),(7,typedRow528),(8,typedRow532),(9,typedRow536)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_1_3_4_5_6_7_8_9_10 : detFuel 9 SixDet5M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet5S2_1_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [1, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [1, 3, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet5S2_1_3_4_5_6_7_8_9_10Val
  rw [SixDet5S3_3_4_5_6_7_8_9_10, SixDet5S3_1_4_5_6_7_8_9_10, SixDet5S3_1_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow537 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow538 : LPoly := [(23,(0,0,0,0,0,0))]
def typedRow539 : LPoly := [(219,(0,0,0,0,0,0))]
def typedRow540 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1122,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(1,0,0,0,-1,0))]
def typedRow541 : LPoly := [(14,(-1,0,0,0,1,0)),(13,(0,-1,0,0,0,1)),(12,(0,0,-1,0,0,0)),(15,(0,0,0,-1,0,0)),(3364,(0,0,0,0,0,0)),(15,(0,0,0,1,0,0)),(12,(0,0,1,0,0,0)),(13,(0,1,0,0,0,-1)),(14,(1,0,0,0,-1,0))]
def typedRow542 : LPoly := [(1,(-1,-1,0,0,1,1)),(72,(-1,0,0,0,1,0)),(64,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(53,(0,0,-1,0,0,0)),(84,(0,0,0,-1,0,0)),(6012,(0,0,0,0,0,0)),(84,(0,0,0,1,0,0)),(53,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(64,(0,1,0,0,0,-1)),(72,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow543 : LPoly := [(9,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,1,0)),(169,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(1,(0,-1,0,-1,0,1)),(149,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,1)),(7,(0,-1,1,0,0,1)),(9,(0,0,-1,-1,0,0)),(107,(0,0,-1,0,0,0)),(219,(0,0,0,-1,0,0)),(6250,(0,0,0,0,0,0)),(219,(0,0,0,1,0,0)),(107,(0,0,1,0,0,0)),(9,(0,0,1,1,0,0)),(7,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(149,(0,1,0,0,0,-1))]
def typedRow544 : LPoly := [(1,(0,1,0,1,0,-1)),(1,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,0)),(169,(1,0,0,0,-1,0)),(1,(1,0,0,1,-1,0)),(1,(1,0,1,0,-1,0)),(9,(1,1,0,0,-1,-1))]
def typedRow545 : LPoly := (typedRow543++typedRow544)
def typedRow546 : LPoly := [(26,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(4,(-1,0,-1,0,1,0)),(6,(-1,0,0,-1,1,0)),(181,(-1,0,0,0,1,0)),(6,(-1,0,0,1,1,0)),(4,(-1,0,1,0,1,0)),(6,(0,-1,0,-1,0,1)),(167,(0,-1,0,0,0,1)),(6,(0,-1,0,1,0,1)),(15,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(25,(0,0,-1,-1,0,0)),(100,(0,0,-1,0,0,0)),(268,(0,0,0,-1,0,0)),(3531,(0,0,0,0,0,0)),(268,(0,0,0,1,0,0)),(100,(0,0,1,0,0,0)),(25,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1))]
def typedRow547 : LPoly := [(15,(0,1,-1,0,0,-1)),(6,(0,1,0,-1,0,-1)),(167,(0,1,0,0,0,-1)),(6,(0,1,0,1,0,-1)),(4,(1,0,-1,0,-1,0)),(6,(1,0,0,-1,-1,0)),(181,(1,0,0,0,-1,0)),(6,(1,0,0,1,-1,0)),(4,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(26,(1,1,0,0,-1,-1))]
def typedRow548 : LPoly := (typedRow546++typedRow547)
def typedRow549 : LPoly := [(1,(-1,-1,0,-1,1,1)),(27,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(3,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,1,0)),(4,(-1,0,-1,0,1,0)),(9,(-1,0,0,-1,1,0)),(76,(-1,0,0,0,1,0)),(9,(-1,0,0,1,1,0)),(4,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(10,(0,-1,0,-1,0,1)),(82,(0,-1,0,0,0,1)),(10,(0,-1,0,1,0,1)),(10,(0,-1,1,0,0,1)),(4,(0,-1,1,1,0,1)),(23,(0,0,-1,-1,0,0)),(41,(0,0,-1,0,0,0)),(135,(0,0,0,-1,0,0)),(947,(0,0,0,0,0,0))]
def typedRow550 : LPoly := [(135,(0,0,0,1,0,0)),(41,(0,0,1,0,0,0)),(23,(0,0,1,1,0,0)),(4,(0,1,-1,-1,0,-1)),(10,(0,1,-1,0,0,-1)),(10,(0,1,0,-1,0,-1)),(82,(0,1,0,0,0,-1)),(10,(0,1,0,1,0,-1)),(1,(1,0,-1,-1,-1,0)),(4,(1,0,-1,0,-1,0)),(9,(1,0,0,-1,-1,0)),(76,(1,0,0,0,-1,0)),(9,(1,0,0,1,-1,0)),(4,(1,0,1,0,-1,0)),(1,(1,0,1,1,-1,0)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1)),(27,(1,1,0,0,-1,-1)),(1,(1,1,0,1,-1,-1))]
def typedRow551 : LPoly := (typedRow549++typedRow550)
def typedRow552 : LPoly := [(2,(-1,-1,0,-1,1,1)),(7,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(1,(-1,0,-1,-1,1,0)),(1,(-1,0,-1,0,1,0)),(2,(-1,0,0,-1,1,0)),(9,(-1,0,0,0,1,0)),(2,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(4,(0,-1,0,-1,0,1)),(14,(0,-1,0,0,0,1)),(4,(0,-1,0,1,0,1)),(2,(0,-1,1,0,0,1)),(2,(0,-1,1,1,0,1)),(6,(0,0,-1,-1,0,0)),(6,(0,0,-1,0,0,0)),(19,(0,0,0,-1,0,0))]
def typedRow553 : LPoly := [(87,(0,0,0,0,0,0)),(19,(0,0,0,1,0,0)),(6,(0,0,1,0,0,0)),(6,(0,0,1,1,0,0)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,0,-1)),(4,(0,1,0,-1,0,-1)),(14,(0,1,0,0,0,-1)),(4,(0,1,0,1,0,-1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,0)),(2,(1,0,0,-1,-1,0)),(9,(1,0,0,0,-1,0)),(2,(1,0,0,1,-1,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,1,-1,0)),(1,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,0,-1,-1)),(2,(1,1,0,-1,-1,-1)),(7,(1,1,0,0,-1,-1))]
def typedRow554 : LPoly := [(2,(1,1,0,1,-1,-1))]
def typedRow555 : LPoly := (typedRow552++(typedRow553++typedRow554))
def SixDet5S2_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow537),(1,typedRow538),(2,typedRow539),(3,typedRow540),(4,typedRow541),(5,typedRow542),(6,typedRow545),(7,typedRow548),(8,typedRow551),(9,typedRow555)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S2_2_3_4_5_6_7_8_9_10 : detFuel 9 SixDet5M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2 = SixDet5S2_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 8 SixDet5M [3, 4, 5, 6, 7, 8, 9, 10] 3)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [2, 4, 5, 6, 7, 8, 9, 10] 3))) (addUP (mulEntry (Entry.off (-1, 0, 0, 0, 0, 0)) (detFuel 8 SixDet5M [2, 3, 5, 6, 7, 8, 9, 10] 3)) ([]))) = SixDet5S2_2_3_4_5_6_7_8_9_10Val
  rw [SixDet5S3_3_4_5_6_7_8_9_10, SixDet5S3_2_4_5_6_7_8_9_10, SixDet5S3_2_3_5_6_7_8_9_10]
  all_goals decide +kernel

def typedRow556 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow557 : LPoly := [(1,(-1,0,0,0,0,0)),(-23,(0,0,0,0,0,0))]
def typedRow558 : LPoly := [(19,(-1,0,0,0,0,0)),(-219,(0,0,0,0,0,0))]
def typedRow559 : LPoly := [(1,(-1,-1,0,0,0,0)),(144,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(-1123,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0))]
def typedRow560 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,0)),(560,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(-13,(0,-1,0,0,0,0)),(-13,(0,-1,0,0,0,1)),(-12,(0,0,-1,0,0,0)),(-15,(0,0,0,-1,0,0)),(14,(0,0,0,0,-1,0)),(-3378,(0,0,0,0,0,0)),(-15,(0,0,0,1,0,0)),(-12,(0,0,1,0,0,0)),(-13,(0,1,0,0,0,-1)),(-13,(0,1,0,0,0,0))]
def typedRow561 : LPoly := [(1,(-1,-1,-1,0,0,0)),(63,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(8,(-1,0,-1,0,0,0)),(11,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(1197,(-1,0,0,0,0,0)),(11,(-1,0,0,1,0,0)),(8,(-1,0,1,0,0,0)),(10,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,-1,0)),(-63,(0,-1,0,0,0,0)),(-64,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-54,(0,0,-1,0,0,0)),(-84,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,-1,0))]
def typedRow562 : LPoly := [(-1,(0,0,0,0,0,-1)),(-6086,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-84,(0,0,0,1,0,0)),(-54,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,-1,0,0,-1)),(1,(0,1,0,0,-1,-1)),(-64,(0,1,0,0,0,-1)),(-63,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow563 : LPoly := (typedRow561++typedRow562)
def typedRow564 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(142,(-1,-1,0,0,0,0)),(35,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,0,0)),(1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(41,(-1,0,0,-1,0,0)),(8,(-1,0,0,0,0,-1)),(1400,(-1,0,0,0,0,0)),(41,(-1,0,0,1,0,0)),(21,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,0,0,-1)),(35,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,-1,0)),(-7,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0))]
def typedRow565 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-33,(0,-1,0,0,-1,0)),(-142,(0,-1,0,0,0,0)),(-150,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-7,(0,-1,1,0,0,1)),(-9,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-114,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(-220,(0,0,0,-1,0,0)),(8,(0,0,0,0,-1,-1)),(169,(0,0,0,0,-1,0)),(-8,(0,0,0,0,0,-1)),(-6432,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(1,(0,0,0,1,-1,0))]
def typedRow566 : LPoly := [(-220,(0,0,0,1,0,0)),(1,(0,0,1,0,-1,0)),(-114,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-9,(0,0,1,1,0,0)),(-7,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1)),(-150,(0,1,0,0,0,-1)),(-142,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-7,(0,1,1,0,0,0))]
def typedRow567 : LPoly := (typedRow564++(typedRow565++typedRow566))
def typedRow568 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(16,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(150,(-1,-1,0,0,0,0)),(53,(-1,-1,0,0,0,1)),(5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(61,(-1,0,0,-1,0,0)),(20,(-1,0,0,0,0,-1)),(843,(-1,0,0,0,0,0)),(61,(-1,0,0,1,0,0)),(21,(-1,0,1,0,0,0)),(5,(-1,0,1,1,0,0)),(4,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1))]
def typedRow569 : LPoly := [(53,(-1,1,0,0,0,-1)),(1,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(-16,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(-5,(0,-1,0,-1,0,0)),(-6,(0,-1,0,-1,0,1)),(-42,(0,-1,0,0,-1,0)),(-150,(0,-1,0,0,0,0)),(-173,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,0)),(-5,(0,-1,0,1,0,0)),(-6,(0,-1,0,1,0,1)),(-16,(0,-1,1,0,0,1)),(-1,(0,-1,1,1,0,1)),(-26,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1))]
def typedRow570 : LPoly := [(-116,(0,0,-1,0,0,0)),(6,(0,0,0,-1,-1,0)),(-275,(0,0,0,-1,0,0)),(20,(0,0,0,0,-1,-1)),(181,(0,0,0,0,-1,0)),(-20,(0,0,0,0,0,-1)),(-3738,(0,0,0,0,0,0)),(-20,(0,0,0,0,0,1)),(6,(0,0,0,1,-1,0)),(-275,(0,0,0,1,0,0)),(4,(0,0,1,0,-1,0)),(-116,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(-26,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(-16,(0,1,-1,0,0,-1)),(-6,(0,1,0,-1,0,-1)),(-5,(0,1,0,-1,0,0)),(26,(0,1,0,0,-1,-1))]
def typedRow571 : LPoly := [(-173,(0,1,0,0,0,-1)),(-150,(0,1,0,0,0,0)),(-6,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(-16,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow572 : LPoly := ((typedRow568++typedRow569)++(typedRow570++typedRow571))
def typedRow573 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(65,(-1,-1,0,0,0,0)),(34,(-1,-1,0,0,0,1)),(6,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,-1)),(33,(-1,0,0,-1,0,0)),(18,(-1,0,0,0,0,-1)),(227,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(33,(-1,0,0,1,0,0))]
def typedRow574 : LPoly := [(8,(-1,0,1,0,0,0)),(5,(-1,0,1,1,0,0)),(1,(-1,1,-1,-1,0,-1)),(4,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(34,(-1,1,0,0,0,-1)),(3,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-4,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(-13,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,-1,0)),(-6,(0,-1,0,-1,0,0)),(-10,(0,-1,0,-1,0,1)),(-17,(0,-1,0,0,-1,0)),(-65,(0,-1,0,0,0,0)),(-91,(0,-1,0,0,0,1)),(-2,(0,-1,0,1,-1,0)),(-6,(0,-1,0,1,0,0)),(-10,(0,-1,0,1,0,1))]
def typedRow575 : LPoly := [(-13,(0,-1,1,0,0,1)),(-4,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(-27,(0,0,-1,-1,0,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1)),(-54,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-148,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(18,(0,0,0,0,-1,-1)),(76,(0,0,0,0,-1,0)),(-18,(0,0,0,0,0,-1)),(-1040,(0,0,0,0,0,0)),(-18,(0,0,0,0,0,1))]
def typedRow576 : LPoly := [(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(-1,(0,0,0,1,0,-1)),(-148,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(4,(0,0,1,0,-1,0)),(-54,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(1,(0,0,1,1,-1,0)),(-27,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-4,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(-13,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(-10,(0,1,0,-1,0,-1)),(-6,(0,1,0,-1,0,0)),(27,(0,1,0,0,-1,-1)),(-91,(0,1,0,0,0,-1)),(-65,(0,1,0,0,0,0))]
def typedRow577 : LPoly := [(1,(0,1,0,1,-1,-1)),(-10,(0,1,0,1,0,-1)),(-6,(0,1,0,1,0,0)),(-13,(0,1,1,0,0,0)),(-4,(0,1,1,1,0,0))]
def typedRow578 : LPoly := ((typedRow573++typedRow574)++(typedRow575++(typedRow576++typedRow577)))
def typedRow579 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(8,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(1,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(5,(-1,0,0,0,0,-1)),(19,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,0,0))]
def typedRow580 : LPoly := [(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,-1,0,-1)),(1,(-1,1,-1,0,0,-1)),(2,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1)),(2,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(-3,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-5,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(-8,(0,-1,0,0,0,0)),(-16,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-5,(0,-1,0,1,0,1)),(-3,(0,-1,1,0,0,1)),(-3,(0,-1,1,1,0,1))]
def typedRow581 : LPoly := [(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(-9,(0,0,-1,-1,0,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-9,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-24,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(5,(0,0,0,0,-1,-1)),(9,(0,0,0,0,-1,0)),(-5,(0,0,0,0,0,-1)),(-98,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0))]
def typedRow582 : LPoly := [(-1,(0,0,0,1,0,-1)),(-24,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,1,-1,0)),(-9,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(1,(0,1,-1,-1,-1,-1)),(-3,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(-3,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(-5,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(-16,(0,1,0,0,0,-1)),(-8,(0,1,0,0,0,0)),(2,(0,1,0,1,-1,-1))]
def typedRow583 : LPoly := [(-5,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-3,(0,1,1,0,0,0)),(-3,(0,1,1,1,0,0))]
def typedRow584 : LPoly := ((typedRow579++typedRow580)++(typedRow581++(typedRow582++typedRow583)))
def SixDet5S1_0_1_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow556),(2,typedRow557),(3,typedRow558),(4,typedRow559),(5,typedRow560),(6,typedRow563),(7,typedRow567),(8,typedRow572),(9,typedRow578),(10,typedRow584)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S1_0_1_3_4_5_6_7_8_9_10 : detFuel 10 SixDet5M [0, 1, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet5S1_0_1_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.diag 3) (detFuel 9 SixDet5M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [0, 1, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [0, 1, 3, 4, 5, 7, 8, 9, 10] 2))) ([])))) = SixDet5S1_0_1_3_4_5_6_7_8_9_10Val
  rw [SixDet5S2_1_3_4_5_6_7_8_9_10, SixDet5S2_0_3_4_5_6_7_8_9_10, SixDet5S2_0_1_3_5_6_7_8_9_10, SixDet5S2_0_1_3_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow585 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow586 : LPoly := [(23,(0,0,0,0,0,0)),(-1,(1,0,0,0,0,0))]
def typedRow587 : LPoly := [(219,(0,0,0,0,0,0)),(-19,(1,0,0,0,0,0))]
def typedRow588 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1122,(0,0,0,0,0,0)),(-1,(0,0,0,0,1,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(1,0,0,0,-1,0)),(-144,(1,0,0,0,0,0)),(-1,(1,1,0,0,0,0))]
def typedRow589 : LPoly := [(14,(-1,0,0,0,1,0)),(13,(0,-1,0,0,0,1)),(12,(0,0,-1,0,0,0)),(15,(0,0,0,-1,0,0)),(3364,(0,0,0,0,0,0)),(-14,(0,0,0,0,1,0)),(15,(0,0,0,1,0,0)),(12,(0,0,1,0,0,0)),(13,(0,1,0,0,0,-1)),(1,(0,1,0,0,1,0)),(-1,(1,-1,0,0,0,1)),(-1,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,0,0)),(14,(1,0,0,0,-1,0)),(-560,(1,0,0,0,0,0)),(-1,(1,0,0,1,0,0)),(-1,(1,0,1,0,0,0)),(-1,(1,1,0,0,0,-1)),(-13,(1,1,0,0,0,0))]
def typedRow590 : LPoly := [(1,(-1,-1,0,0,1,1)),(72,(-1,0,0,0,1,0)),(64,(0,-1,0,0,0,1)),(-1,(0,-1,0,0,1,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(53,(0,0,-1,0,0,0)),(84,(0,0,0,-1,0,0)),(6012,(0,0,0,0,0,0)),(-72,(0,0,0,0,1,0)),(-1,(0,0,0,0,1,1)),(84,(0,0,0,1,0,0)),(53,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(64,(0,1,0,0,0,-1)),(10,(0,1,0,0,1,0)),(-10,(1,-1,0,0,0,1)),(-8,(1,0,-1,0,0,0)),(-11,(1,0,0,-1,0,0))]
def typedRow591 : LPoly := [(72,(1,0,0,0,-1,0)),(-1197,(1,0,0,0,0,0)),(-1,(1,0,0,0,0,1)),(-11,(1,0,0,1,0,0)),(-8,(1,0,1,0,0,0)),(1,(1,1,0,0,-1,-1)),(-10,(1,1,0,0,0,-1)),(-63,(1,1,0,0,0,0)),(-1,(1,1,1,0,0,0))]
def typedRow592 : LPoly := (typedRow590++typedRow591)
def typedRow593 : LPoly := [(9,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,1,0)),(169,(-1,0,0,0,1,0)),(1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(1,(0,-1,0,-1,0,1)),(149,(0,-1,0,0,0,1)),(-9,(0,-1,0,0,1,1)),(1,(0,-1,0,1,0,1)),(7,(0,-1,1,0,0,1)),(9,(0,0,-1,-1,0,0)),(107,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,1,0)),(219,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,1,0)),(6250,(0,0,0,0,0,0)),(-169,(0,0,0,0,1,0)),(-8,(0,0,0,0,1,1)),(219,(0,0,0,1,0,0))]
def typedRow594 : LPoly := [(-1,(0,0,0,1,1,0)),(107,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(1,(0,0,1,0,1,1)),(9,(0,0,1,1,0,0)),(7,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(149,(0,1,0,0,0,-1)),(33,(0,1,0,0,1,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,1,0,1,0)),(-35,(1,-1,0,0,0,1)),(-1,(1,-1,1,0,0,1)),(-1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,-1,0)),(-21,(1,0,-1,0,0,0)),(1,(1,0,0,-1,-1,0)),(-41,(1,0,0,-1,0,0)),(169,(1,0,0,0,-1,0)),(-1400,(1,0,0,0,0,0))]
def typedRow595 : LPoly := [(-8,(1,0,0,0,0,1)),(1,(1,0,0,1,-1,0)),(-41,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(-21,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(-1,(1,0,1,1,0,0)),(-1,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,0,0)),(9,(1,1,0,0,-1,-1)),(-35,(1,1,0,0,0,-1)),(-142,(1,1,0,0,0,0)),(-1,(1,1,0,1,0,0)),(-7,(1,1,1,0,0,0))]
def typedRow596 : LPoly := (typedRow593++(typedRow594++typedRow595))
def typedRow597 : LPoly := [(26,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(4,(-1,0,-1,0,1,0)),(6,(-1,0,0,-1,1,0)),(181,(-1,0,0,0,1,0)),(6,(-1,0,0,1,1,0)),(4,(-1,0,1,0,1,0)),(6,(0,-1,0,-1,0,1)),(167,(0,-1,0,0,0,1)),(-26,(0,-1,0,0,1,1)),(6,(0,-1,0,1,0,1)),(15,(0,-1,1,0,0,1)),(-1,(0,-1,1,0,1,1)),(1,(0,-1,1,1,0,1)),(25,(0,0,-1,-1,0,0)),(100,(0,0,-1,0,0,0)),(-4,(0,0,-1,0,1,0)),(268,(0,0,0,-1,0,0)),(-6,(0,0,0,-1,1,0)),(3531,(0,0,0,0,0,0))]
def typedRow598 : LPoly := [(-181,(0,0,0,0,1,0)),(-20,(0,0,0,0,1,1)),(268,(0,0,0,1,0,0)),(-6,(0,0,0,1,1,0)),(100,(0,0,1,0,0,0)),(-4,(0,0,1,0,1,0)),(5,(0,0,1,0,1,1)),(25,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(15,(0,1,-1,0,0,-1)),(6,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,1,0)),(167,(0,1,0,0,0,-1)),(42,(0,1,0,0,1,0)),(6,(0,1,0,1,0,-1)),(1,(0,1,0,1,1,0)),(4,(0,1,1,0,1,0)),(-1,(1,-1,0,-1,0,1)),(-53,(1,-1,0,0,0,1)),(-1,(1,-1,0,1,0,1))]
def typedRow599 : LPoly := [(-4,(1,-1,1,0,0,1)),(-5,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,-1,0)),(-21,(1,0,-1,0,0,0)),(6,(1,0,0,-1,-1,0)),(-61,(1,0,0,-1,0,0)),(181,(1,0,0,0,-1,0)),(-843,(1,0,0,0,0,0)),(-20,(1,0,0,0,0,1)),(6,(1,0,0,1,-1,0)),(-61,(1,0,0,1,0,0)),(4,(1,0,1,0,-1,0)),(-21,(1,0,1,0,0,0)),(4,(1,0,1,0,0,1)),(-5,(1,0,1,1,0,0)),(1,(1,1,-1,0,-1,-1)),(-4,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,0,-1)),(-5,(1,1,0,-1,0,0)),(26,(1,1,0,0,-1,-1))]
def typedRow600 : LPoly := [(-53,(1,1,0,0,0,-1)),(-150,(1,1,0,0,0,0)),(-1,(1,1,0,1,0,-1)),(-5,(1,1,0,1,0,0)),(-16,(1,1,1,0,0,0)),(-1,(1,1,1,1,0,0))]
def typedRow601 : LPoly := ((typedRow597++typedRow598)++(typedRow599++typedRow600))
def typedRow602 : LPoly := [(1,(-1,-1,0,-1,1,1)),(27,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(3,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,1,0)),(4,(-1,0,-1,0,1,0)),(9,(-1,0,0,-1,1,0)),(76,(-1,0,0,0,1,0)),(9,(-1,0,0,1,1,0)),(4,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(10,(0,-1,0,-1,0,1)),(-1,(0,-1,0,-1,1,1)),(82,(0,-1,0,0,0,1)),(-27,(0,-1,0,0,1,1)),(10,(0,-1,0,1,0,1)),(-1,(0,-1,0,1,1,1)),(10,(0,-1,1,0,0,1)),(-3,(0,-1,1,0,1,1)),(4,(0,-1,1,1,0,1))]
def typedRow603 : LPoly := [(23,(0,0,-1,-1,0,0)),(-1,(0,0,-1,-1,1,0)),(41,(0,0,-1,0,0,0)),(-4,(0,0,-1,0,1,0)),(135,(0,0,0,-1,0,0)),(-9,(0,0,0,-1,1,0)),(-1,(0,0,0,-1,1,1)),(947,(0,0,0,0,0,0)),(-76,(0,0,0,0,1,0)),(-18,(0,0,0,0,1,1)),(135,(0,0,0,1,0,0)),(-9,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(41,(0,0,1,0,0,0)),(-4,(0,0,1,0,1,0)),(7,(0,0,1,0,1,1)),(23,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0)),(1,(0,0,1,1,1,1)),(4,(0,1,-1,-1,0,-1))]
def typedRow604 : LPoly := [(10,(0,1,-1,0,0,-1)),(10,(0,1,0,-1,0,-1)),(2,(0,1,0,-1,1,0)),(82,(0,1,0,0,0,-1)),(17,(0,1,0,0,1,0)),(10,(0,1,0,1,0,-1)),(2,(0,1,0,1,1,0)),(4,(0,1,1,0,1,0)),(1,(0,1,1,1,1,0)),(-3,(1,-1,0,-1,0,1)),(-34,(1,-1,0,0,0,1)),(-3,(1,-1,0,1,0,1)),(-4,(1,-1,1,0,0,1)),(-1,(1,-1,1,1,0,1)),(1,(1,0,-1,-1,-1,0)),(-5,(1,0,-1,-1,0,0)),(4,(1,0,-1,0,-1,0)),(-8,(1,0,-1,0,0,0)),(9,(1,0,0,-1,-1,0)),(-33,(1,0,0,-1,0,0))]
def typedRow605 : LPoly := [(-1,(1,0,0,-1,0,1)),(76,(1,0,0,0,-1,0)),(-227,(1,0,0,0,0,0)),(-18,(1,0,0,0,0,1)),(9,(1,0,0,1,-1,0)),(-33,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(4,(1,0,1,0,-1,0)),(-8,(1,0,1,0,0,0)),(4,(1,0,1,0,0,1)),(1,(1,0,1,1,-1,0)),(-5,(1,0,1,1,0,0)),(1,(1,0,1,1,0,1)),(-1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(-4,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,-1,-1)),(-3,(1,1,0,-1,0,-1)),(-6,(1,1,0,-1,0,0)),(27,(1,1,0,0,-1,-1))]
def typedRow606 : LPoly := [(-34,(1,1,0,0,0,-1)),(-65,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(-3,(1,1,0,1,0,-1)),(-6,(1,1,0,1,0,0)),(-13,(1,1,1,0,0,0)),(-4,(1,1,1,1,0,0))]
def typedRow607 : LPoly := ((typedRow602++typedRow603)++(typedRow604++(typedRow605++typedRow606)))
def typedRow608 : LPoly := [(2,(-1,-1,0,-1,1,1)),(7,(-1,-1,0,0,1,1)),(2,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(1,(-1,0,-1,-1,1,0)),(1,(-1,0,-1,0,1,0)),(2,(-1,0,0,-1,1,0)),(9,(-1,0,0,0,1,0)),(2,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(1,(-1,0,1,1,1,0)),(4,(0,-1,0,-1,0,1)),(-2,(0,-1,0,-1,1,1)),(14,(0,-1,0,0,0,1)),(-7,(0,-1,0,0,1,1)),(4,(0,-1,0,1,0,1)),(-2,(0,-1,0,1,1,1)),(2,(0,-1,1,0,0,1)),(-1,(0,-1,1,0,1,1))]
def typedRow609 : LPoly := [(2,(0,-1,1,1,0,1)),(-1,(0,-1,1,1,1,1)),(6,(0,0,-1,-1,0,0)),(-1,(0,0,-1,-1,1,0)),(6,(0,0,-1,0,0,0)),(-1,(0,0,-1,0,1,0)),(19,(0,0,0,-1,0,0)),(-2,(0,0,0,-1,1,0)),(-1,(0,0,0,-1,1,1)),(87,(0,0,0,0,0,0)),(-9,(0,0,0,0,1,0)),(-5,(0,0,0,0,1,1)),(19,(0,0,0,1,0,0)),(-2,(0,0,0,1,1,0)),(-1,(0,0,0,1,1,1)),(6,(0,0,1,0,0,0)),(-1,(0,0,1,0,1,0)),(2,(0,0,1,0,1,1)),(6,(0,0,1,1,0,0)),(-1,(0,0,1,1,1,0))]
def typedRow610 : LPoly := [(2,(0,0,1,1,1,1)),(2,(0,1,-1,-1,0,-1)),(2,(0,1,-1,0,0,-1)),(4,(0,1,0,-1,0,-1)),(14,(0,1,0,0,0,-1)),(1,(0,1,0,0,1,0)),(4,(0,1,0,1,0,-1)),(1,(0,1,1,0,1,0)),(1,(0,1,1,1,1,0)),(-2,(1,-1,0,-1,0,1)),(-7,(1,-1,0,0,0,1)),(-2,(1,-1,0,1,0,1)),(-1,(1,-1,1,0,0,1)),(-1,(1,-1,1,1,0,1)),(1,(1,0,-1,-1,-1,0)),(-1,(1,0,-1,-1,0,0)),(1,(1,0,-1,0,-1,0)),(-1,(1,0,-1,0,0,0)),(2,(1,0,0,-1,-1,0)),(-4,(1,0,0,-1,0,0))]
def typedRow611 : LPoly := [(-1,(1,0,0,-1,0,1)),(9,(1,0,0,0,-1,0)),(-19,(1,0,0,0,0,0)),(-5,(1,0,0,0,0,1)),(2,(1,0,0,1,-1,0)),(-4,(1,0,0,1,0,0)),(-1,(1,0,0,1,0,1)),(1,(1,0,1,0,-1,0)),(-1,(1,0,1,0,0,0)),(1,(1,0,1,0,0,1)),(1,(1,0,1,1,-1,0)),(-1,(1,0,1,1,0,0)),(1,(1,0,1,1,0,1)),(1,(1,1,-1,-1,-1,-1)),(-1,(1,1,-1,-1,0,-1)),(1,(1,1,-1,0,-1,-1)),(-1,(1,1,-1,0,0,-1)),(2,(1,1,0,-1,-1,-1)),(-2,(1,1,0,-1,0,-1)),(-1,(1,1,0,-1,0,0))]
def typedRow612 : LPoly := [(7,(1,1,0,0,-1,-1)),(-7,(1,1,0,0,0,-1)),(-8,(1,1,0,0,0,0)),(2,(1,1,0,1,-1,-1)),(-2,(1,1,0,1,0,-1)),(-1,(1,1,0,1,0,0)),(-3,(1,1,1,0,0,0)),(-3,(1,1,1,1,0,0))]
def typedRow613 : LPoly := ((typedRow608++typedRow609)++(typedRow610++(typedRow611++typedRow612)))
def SixDet5S1_0_2_3_4_5_6_7_8_9_10Val : UPoly := [(1,typedRow585),(2,typedRow586),(3,typedRow587),(4,typedRow588),(5,typedRow589),(6,typedRow592),(7,typedRow596),(8,typedRow601),(9,typedRow607),(10,typedRow613)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S1_0_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet5M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet5S1_0_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [0, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [0, 2, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [0, 2, 3, 4, 5, 7, 8, 9, 10] 2))) ([])))) = SixDet5S1_0_2_3_4_5_6_7_8_9_10Val
  rw [SixDet5S2_2_3_4_5_6_7_8_9_10, SixDet5S2_0_3_4_5_6_7_8_9_10, SixDet5S2_0_2_3_5_6_7_8_9_10, SixDet5S2_0_2_3_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow614 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow615 : LPoly := [(26,(0,0,0,0,0,0))]
def typedRow616 : LPoly := [(285,(0,0,0,0,0,0))]
def typedRow617 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(1721,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow618 : LPoly := [(16,(-1,0,0,0,1,0)),(15,(0,-1,0,0,0,0)),(16,(0,-1,0,0,0,1)),(15,(0,0,-1,0,0,0)),(18,(0,0,0,-1,0,0)),(6277,(0,0,0,0,0,0)),(18,(0,0,0,1,0,0)),(15,(0,0,1,0,0,0)),(16,(0,1,0,0,0,-1)),(15,(0,1,0,0,0,0)),(16,(1,0,0,0,-1,0))]
def typedRow619 : LPoly := [(1,(-1,-1,0,0,1,1)),(99,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(88,(0,-1,0,0,0,0)),(101,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(87,(0,0,-1,0,0,0)),(126,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(14260,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(126,(0,0,0,1,0,0)),(87,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(101,(0,1,0,0,0,-1)),(88,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow620 : LPoly := [(1,(1,-1,0,0,-1,0)),(99,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow621 : LPoly := (typedRow619++typedRow620)
def typedRow622 : LPoly := [(11,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,1,0)),(302,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(10,(-1,1,0,0,1,0)),(9,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(257,(0,-1,0,0,0,0)),(320,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(10,(0,-1,1,0,0,1)),(12,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(249,(0,0,-1,0,0,0)),(437,(0,0,0,-1,0,0))]
def typedRow623 : LPoly := [(10,(0,0,0,0,0,-1)),(20079,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(437,(0,0,0,1,0,0)),(249,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(12,(0,0,1,1,0,0)),(10,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(320,(0,1,0,0,0,-1)),(257,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(9,(0,1,1,0,0,0)),(10,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1)),(302,(1,0,0,0,-1,0))]
def typedRow624 : LPoly := [(1,(1,0,0,1,-1,0)),(1,(1,0,1,0,-1,0)),(11,(1,1,0,0,-1,-1))]
def typedRow625 : LPoly := (typedRow622++(typedRow623++typedRow624))
def typedRow626 : LPoly := [(43,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(6,(-1,0,-1,0,1,0)),(8,(-1,0,0,-1,1,0)),(478,(-1,0,0,0,1,0)),(-7,(-1,0,0,0,1,1)),(8,(-1,0,0,1,1,0)),(6,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(33,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(29,(0,-1,-1,0,0,0)),(7,(0,-1,0,-1,0,0)),(9,(0,-1,0,-1,0,1)),(392,(0,-1,0,0,0,0)),(536,(0,-1,0,0,0,1)),(7,(0,-1,0,1,0,0)),(9,(0,-1,0,1,0,1)),(35,(0,-1,1,0,0,1))]
def typedRow627 : LPoly := [(1,(0,-1,1,1,0,1)),(50,(0,0,-1,-1,0,0)),(-6,(0,0,-1,0,0,-1)),(371,(0,0,-1,0,0,0)),(790,(0,0,0,-1,0,0)),(35,(0,0,0,0,0,-1)),(16900,(0,0,0,0,0,0)),(35,(0,0,0,0,0,1)),(790,(0,0,0,1,0,0)),(371,(0,0,1,0,0,0)),(-6,(0,0,1,0,0,1)),(50,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(35,(0,1,-1,0,0,-1)),(9,(0,1,0,-1,0,-1)),(7,(0,1,0,-1,0,0)),(536,(0,1,0,0,0,-1)),(392,(0,1,0,0,0,0)),(9,(0,1,0,1,0,-1)),(7,(0,1,0,1,0,0))]
def typedRow628 : LPoly := [(29,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(1,(1,-1,-1,0,-1,0)),(33,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(6,(1,0,-1,0,-1,0)),(8,(1,0,0,-1,-1,0)),(-7,(1,0,0,0,-1,-1)),(478,(1,0,0,0,-1,0)),(8,(1,0,0,1,-1,0)),(6,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(43,(1,1,0,0,-1,-1))]
def typedRow629 : LPoly := (typedRow626++(typedRow627++typedRow628))
def typedRow630 : LPoly := [(1,(-1,-1,0,-1,1,1)),(72,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(5,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,1,0)),(12,(-1,0,-1,0,1,0)),(20,(-1,0,0,-1,1,0)),(376,(-1,0,0,0,1,0)),(-13,(-1,0,0,0,1,1)),(20,(-1,0,0,1,1,0)),(12,(-1,0,1,0,1,0)),(4,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(1,(-1,1,0,-1,1,0)),(42,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(4,(-1,1,1,0,1,0)),(6,(0,-1,-1,-1,0,0)),(40,(0,-1,-1,0,0,0)),(15,(0,-1,0,-1,0,0))]
def typedRow631 : LPoly := [(26,(0,-1,0,-1,0,1)),(298,(0,-1,0,0,0,0)),(459,(0,-1,0,0,0,1)),(15,(0,-1,0,1,0,0)),(26,(0,-1,0,1,0,1)),(51,(0,-1,1,0,0,1)),(7,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,0,-1)),(87,(0,0,-1,-1,0,0)),(-11,(0,0,-1,0,0,-1)),(280,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,-1)),(715,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(51,(0,0,0,0,0,-1)),(7889,(0,0,0,0,0,0)),(51,(0,0,0,0,0,1)),(1,(0,0,0,1,0,-1)),(715,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow632 : LPoly := [(280,(0,0,1,0,0,0)),(-11,(0,0,1,0,0,1)),(87,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(7,(0,1,-1,-1,0,-1)),(51,(0,1,-1,0,0,-1)),(26,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(459,(0,1,0,0,0,-1)),(298,(0,1,0,0,0,0)),(26,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(40,(0,1,1,0,0,0)),(6,(0,1,1,1,0,0)),(4,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(42,(1,-1,0,0,-1,0)),(1,(1,-1,0,1,-1,0)),(1,(1,0,-1,-1,-1,0)),(4,(1,0,-1,0,-1,-1))]
def typedRow633 : LPoly := [(12,(1,0,-1,0,-1,0)),(20,(1,0,0,-1,-1,0)),(-13,(1,0,0,0,-1,-1)),(376,(1,0,0,0,-1,0)),(20,(1,0,0,1,-1,0)),(12,(1,0,1,0,-1,0)),(1,(1,0,1,1,-1,0)),(5,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1)),(72,(1,1,0,0,-1,-1)),(1,(1,1,0,1,-1,-1))]
def typedRow634 : LPoly := ((typedRow630++typedRow631)++(typedRow632++typedRow633))
def typedRow635 : LPoly := [(4,(-1,-1,0,-1,1,1)),(48,(-1,-1,0,0,1,1)),(4,(-1,-1,0,1,1,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(3,(-1,0,-1,-1,1,0)),(9,(-1,0,-1,0,1,0)),(17,(-1,0,0,-1,1,0)),(-1,(-1,0,0,-1,1,1)),(126,(-1,0,0,0,1,0)),(-5,(-1,0,0,0,1,1)),(17,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(9,(-1,0,1,0,1,0)),(4,(-1,0,1,0,1,1)),(3,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(2,(-1,1,0,-1,1,0)),(17,(-1,1,0,0,1,0)),(2,(-1,1,0,1,1,0))]
def typedRow636 : LPoly := [(4,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(10,(0,-1,-1,-1,0,0)),(22,(0,-1,-1,0,0,0)),(10,(0,-1,0,-1,0,0)),(27,(0,-1,0,-1,0,1)),(97,(0,-1,0,0,0,0)),(180,(0,-1,0,0,0,1)),(10,(0,-1,0,1,0,0)),(27,(0,-1,0,1,0,1)),(28,(0,-1,1,0,0,1)),(13,(0,-1,1,1,0,1)),(-3,(0,0,-1,-1,0,-1)),(60,(0,0,-1,-1,0,0)),(-6,(0,0,-1,0,0,-1)),(99,(0,0,-1,0,0,0)),(3,(0,0,0,-1,0,-1)),(281,(0,0,0,-1,0,0)),(3,(0,0,0,-1,0,1)),(28,(0,0,0,0,0,-1))]
def typedRow637 : LPoly := [(1772,(0,0,0,0,0,0)),(28,(0,0,0,0,0,1)),(3,(0,0,0,1,0,-1)),(281,(0,0,0,1,0,0)),(3,(0,0,0,1,0,1)),(99,(0,0,1,0,0,0)),(-6,(0,0,1,0,0,1)),(60,(0,0,1,1,0,0)),(-3,(0,0,1,1,0,1)),(13,(0,1,-1,-1,0,-1)),(28,(0,1,-1,0,0,-1)),(27,(0,1,0,-1,0,-1)),(10,(0,1,0,-1,0,0)),(180,(0,1,0,0,0,-1)),(97,(0,1,0,0,0,0)),(27,(0,1,0,1,0,-1)),(10,(0,1,0,1,0,0)),(22,(0,1,1,0,0,0)),(10,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0))]
def typedRow638 : LPoly := [(4,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,-1,0)),(17,(1,-1,0,0,-1,0)),(2,(1,-1,0,1,-1,0)),(1,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(4,(1,0,-1,0,-1,-1)),(9,(1,0,-1,0,-1,0)),(-1,(1,0,0,-1,-1,-1)),(17,(1,0,0,-1,-1,0)),(-5,(1,0,0,0,-1,-1)),(126,(1,0,0,0,-1,0)),(-1,(1,0,0,1,-1,-1)),(17,(1,0,0,1,-1,0)),(9,(1,0,1,0,-1,0)),(3,(1,0,1,1,-1,0)),(1,(1,1,-1,-1,-1,-1)),(7,(1,1,-1,0,-1,-1)),(4,(1,1,0,-1,-1,-1)),(48,(1,1,0,0,-1,-1))]
def typedRow639 : LPoly := [(4,(1,1,0,1,-1,-1))]
def typedRow640 : LPoly := ((typedRow635++typedRow636)++(typedRow637++(typedRow638++typedRow639)))
def typedRow641 : LPoly := [(3,(-1,-1,0,-1,1,1)),(9,(-1,-1,0,0,1,1)),(3,(-1,-1,0,1,1,1)),(2,(-1,-1,1,0,1,1)),(2,(-1,-1,1,1,1,1)),(2,(-1,0,-1,-1,1,0)),(2,(-1,0,-1,0,1,0)),(3,(-1,0,0,-1,1,0)),(12,(-1,0,0,0,1,0)),(3,(-1,0,0,1,1,0)),(2,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(2,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(1,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(4,(0,-1,-1,-1,0,0)),(4,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0))]
def typedRow642 : LPoly := [(8,(0,-1,0,-1,0,1)),(9,(0,-1,0,0,0,0)),(25,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(8,(0,-1,0,1,0,1)),(5,(0,-1,1,0,0,1)),(5,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,0,-1)),(13,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(13,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,-1)),(33,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(5,(0,0,0,0,0,-1)),(136,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(1,(0,0,0,1,0,-1)),(33,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow643 : LPoly := [(13,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(13,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(5,(0,1,-1,-1,0,-1)),(5,(0,1,-1,0,0,-1)),(8,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(25,(0,1,0,0,0,-1)),(9,(0,1,0,0,0,0)),(8,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(4,(0,1,1,0,0,0)),(4,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(1,(1,-1,-1,0,-1,0)),(1,(1,-1,0,0,-1,0)),(1,(1,0,-1,-1,-1,-1)),(2,(1,0,-1,-1,-1,0)),(1,(1,0,-1,0,-1,-1))]
def typedRow644 : LPoly := [(2,(1,0,-1,0,-1,0)),(3,(1,0,0,-1,-1,0)),(12,(1,0,0,0,-1,0)),(3,(1,0,0,1,-1,0)),(2,(1,0,1,0,-1,0)),(2,(1,0,1,1,-1,0)),(2,(1,1,-1,-1,-1,-1)),(2,(1,1,-1,0,-1,-1)),(3,(1,1,0,-1,-1,-1)),(9,(1,1,0,0,-1,-1)),(3,(1,1,0,1,-1,-1))]
def typedRow645 : LPoly := ((typedRow641++typedRow642)++(typedRow643++typedRow644))
def SixDet5S1_1_2_3_4_5_6_7_8_9_10Val : UPoly := [(0,typedRow614),(1,typedRow615),(2,typedRow616),(3,typedRow617),(4,typedRow618),(5,typedRow621),(6,typedRow625),(7,typedRow629),(8,typedRow634),(9,typedRow640),(10,typedRow645)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S1_1_2_3_4_5_6_7_8_9_10 : detFuel 10 SixDet5M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1 = SixDet5S1_1_2_3_4_5_6_7_8_9_10Val := by
  change addUP (mulEntry (Entry.diag 3) (detFuel 9 SixDet5M [2, 3, 4, 5, 6, 7, 8, 9, 10] 2)) (addUP (negUP (mulEntry (Entry.off (1, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [1, 3, 4, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [1, 2, 3, 5, 6, 7, 8, 9, 10] 2))) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 9 SixDet5M [1, 2, 3, 4, 5, 7, 8, 9, 10] 2))) ([])))) = SixDet5S1_1_2_3_4_5_6_7_8_9_10Val
  rw [SixDet5S2_2_3_4_5_6_7_8_9_10, SixDet5S2_1_3_4_5_6_7_8_9_10, SixDet5S2_1_2_3_5_6_7_8_9_10, SixDet5S2_1_2_3_4_5_7_8_9_10]
  all_goals decide +kernel

def typedRow646 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow647 : LPoly := [(28,(0,0,0,0,0,0))]
def typedRow648 : LPoly := [(337,(0,0,0,0,0,0))]
def typedRow649 : LPoly := [(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(2291,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0))]
def typedRow650 : LPoly := [(18,(-1,0,0,0,1,0)),(17,(0,-1,0,0,0,0)),(18,(0,-1,0,0,0,1)),(17,(0,0,-1,0,0,0)),(20,(0,0,0,-1,0,0)),(9719,(0,0,0,0,0,0)),(20,(0,0,0,1,0,0)),(17,(0,0,1,0,0,0)),(18,(0,1,0,0,0,-1)),(17,(0,1,0,0,0,0)),(18,(1,0,0,0,-1,0))]
def typedRow651 : LPoly := [(1,(-1,-1,0,0,1,1)),(131,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(118,(0,-1,0,0,0,0)),(133,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(117,(0,0,-1,0,0,0)),(162,(0,0,0,-1,0,0)),(1,(0,0,0,0,0,-1)),(26814,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(162,(0,0,0,1,0,0)),(117,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0)),(1,(0,1,-1,0,0,-1)),(133,(0,1,0,0,0,-1)),(118,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0))]
def typedRow652 : LPoly := [(1,(1,-1,0,0,-1,0)),(131,(1,0,0,0,-1,0)),(1,(1,1,0,0,-1,-1))]
def typedRow653 : LPoly := (typedRow651++typedRow652)
def typedRow654 : LPoly := [(13,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,1,0)),(500,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,1,0)),(12,(-1,1,0,0,1,0)),(11,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(433,(0,-1,0,0,0,0)),(522,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(12,(0,-1,1,0,0,1)),(14,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(423,(0,0,-1,0,0,0)),(689,(0,0,0,-1,0,0))]
def typedRow655 : LPoly := [(12,(0,0,0,0,0,-1)),(48599,(0,0,0,0,0,0)),(12,(0,0,0,0,0,1)),(689,(0,0,0,1,0,0)),(423,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(14,(0,0,1,1,0,0)),(12,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(522,(0,1,0,0,0,-1)),(433,(0,1,0,0,0,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(11,(0,1,1,0,0,0)),(12,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,0)),(1,(1,0,0,-1,-1,0)),(-1,(1,0,0,0,-1,-1)),(500,(1,0,0,0,-1,0))]
def typedRow656 : LPoly := [(1,(1,0,0,1,-1,0)),(1,(1,0,1,0,-1,0)),(13,(1,1,0,0,-1,-1))]
def typedRow657 : LPoly := (typedRow654++(typedRow655++typedRow656))
def typedRow658 : LPoly := [(65,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(8,(-1,0,-1,0,1,0)),(10,(-1,0,0,-1,1,0)),(1082,(-1,0,0,0,1,0)),(-9,(-1,0,0,0,1,1)),(10,(-1,0,0,1,1,0)),(8,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(53,(-1,1,0,0,1,0)),(1,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(47,(0,-1,-1,0,0,0)),(9,(0,-1,0,-1,0,0)),(11,(0,-1,0,-1,0,1)),(906,(0,-1,0,0,0,0)),(1176,(0,-1,0,0,0,1)),(9,(0,-1,0,1,0,0)),(11,(0,-1,0,1,0,1)),(55,(0,-1,1,0,0,1))]
def typedRow659 : LPoly := [(1,(0,-1,1,1,0,1)),(74,(0,0,-1,-1,0,0)),(-8,(0,0,-1,0,0,-1)),(869,(0,0,-1,0,0,0)),(1664,(0,0,0,-1,0,0)),(55,(0,0,0,0,0,-1)),(57058,(0,0,0,0,0,0)),(55,(0,0,0,0,0,1)),(1664,(0,0,0,1,0,0)),(869,(0,0,1,0,0,0)),(-8,(0,0,1,0,0,1)),(74,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(55,(0,1,-1,0,0,-1)),(11,(0,1,0,-1,0,-1)),(9,(0,1,0,-1,0,0)),(1176,(0,1,0,0,0,-1)),(906,(0,1,0,0,0,0)),(11,(0,1,0,1,0,-1)),(9,(0,1,0,1,0,0))]
def typedRow660 : LPoly := [(47,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0)),(1,(1,-1,-1,0,-1,0)),(53,(1,-1,0,0,-1,0)),(1,(1,0,-1,0,-1,-1)),(8,(1,0,-1,0,-1,0)),(10,(1,0,0,-1,-1,0)),(-9,(1,0,0,0,-1,-1)),(1082,(1,0,0,0,-1,0)),(10,(1,0,0,1,-1,0)),(8,(1,0,1,0,-1,0)),(1,(1,1,-1,0,-1,-1)),(65,(1,1,0,0,-1,-1))]
def typedRow661 : LPoly := (typedRow658++(typedRow659++typedRow660))
def typedRow662 : LPoly := [(1,(-1,-1,0,-1,1,1)),(158,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,1,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,1,0)),(24,(-1,0,-1,0,1,0)),(36,(-1,0,0,-1,1,0)),(1332,(-1,0,0,0,1,0)),(-27,(-1,0,0,0,1,1)),(36,(-1,0,0,1,1,0)),(24,(-1,0,1,0,1,0)),(6,(-1,0,1,0,1,1)),(1,(-1,0,1,1,1,0)),(1,(-1,1,0,-1,1,0)),(108,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0)),(8,(0,-1,-1,-1,0,0)),(98,(0,-1,-1,0,0,0)),(29,(0,-1,0,-1,0,0))]
def typedRow663 : LPoly := [(44,(0,-1,0,-1,0,1)),(1082,(0,-1,0,0,0,0)),(1531,(0,-1,0,0,0,1)),(29,(0,-1,0,1,0,0)),(44,(0,-1,0,1,0,1)),(121,(0,-1,1,0,0,1)),(9,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,0,-1)),(187,(0,0,-1,-1,0,0)),(-23,(0,0,-1,0,0,-1)),(1022,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,-1)),(2295,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(121,(0,0,0,0,0,-1)),(41689,(0,0,0,0,0,0)),(121,(0,0,0,0,0,1)),(1,(0,0,0,1,0,-1)),(2295,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1))]
def typedRow664 : LPoly := [(1022,(0,0,1,0,0,0)),(-23,(0,0,1,0,0,1)),(187,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(9,(0,1,-1,-1,0,-1)),(121,(0,1,-1,0,0,-1)),(44,(0,1,0,-1,0,-1)),(29,(0,1,0,-1,0,0)),(1531,(0,1,0,0,0,-1)),(1082,(0,1,0,0,0,0)),(44,(0,1,0,1,0,-1)),(29,(0,1,0,1,0,0)),(98,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(108,(1,-1,0,0,-1,0)),(1,(1,-1,0,1,-1,0)),(1,(1,0,-1,-1,-1,0)),(6,(1,0,-1,0,-1,-1))]
def typedRow665 : LPoly := [(24,(1,0,-1,0,-1,0)),(36,(1,0,0,-1,-1,0)),(-27,(1,0,0,0,-1,-1)),(1332,(1,0,0,0,-1,0)),(36,(1,0,0,1,-1,0)),(24,(1,0,1,0,-1,0)),(1,(1,0,1,1,-1,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,0,-1,-1,-1)),(158,(1,1,0,0,-1,-1)),(1,(1,1,0,1,-1,-1))]
def typedRow666 : LPoly := ((typedRow662++typedRow663)++(typedRow664++typedRow665))
def typedRow667 : LPoly := [(6,(-1,-1,0,-1,1,1)),(192,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,1,1)),(17,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(5,(-1,0,-1,-1,1,0)),(33,(-1,0,-1,0,1,0)),(57,(-1,0,0,-1,1,0)),(-1,(-1,0,0,-1,1,1)),(878,(-1,0,0,0,1,0)),(-31,(-1,0,0,0,1,1)),(57,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(33,(-1,0,1,0,1,0)),(12,(-1,0,1,0,1,1)),(5,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(4,(-1,1,0,-1,1,0)),(101,(-1,1,0,0,1,0)),(4,(-1,1,0,1,1,0))]
def typedRow668 : LPoly := [(12,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(22,(0,-1,-1,-1,0,0)),(102,(0,-1,-1,0,0,0)),(40,(0,-1,0,-1,0,0)),(79,(0,-1,0,-1,0,1)),(693,(0,-1,0,0,0,0)),(1098,(0,-1,0,0,0,1)),(40,(0,-1,0,1,0,0)),(79,(0,-1,0,1,0,1)),(130,(0,-1,1,0,0,1)),(27,(0,-1,1,1,0,1)),(-5,(0,0,-1,-1,0,-1)),(234,(0,0,-1,-1,0,0)),(-28,(0,0,-1,0,0,-1)),(659,(0,0,-1,0,0,0)),(5,(0,0,0,-1,0,-1)),(1711,(0,0,0,-1,0,0)),(5,(0,0,0,-1,0,1)),(130,(0,0,0,0,0,-1))]
def typedRow669 : LPoly := [(17550,(0,0,0,0,0,0)),(130,(0,0,0,0,0,1)),(5,(0,0,0,1,0,-1)),(1711,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(659,(0,0,1,0,0,0)),(-28,(0,0,1,0,0,1)),(234,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(27,(0,1,-1,-1,0,-1)),(130,(0,1,-1,0,0,-1)),(79,(0,1,0,-1,0,-1)),(40,(0,1,0,-1,0,0)),(1098,(0,1,0,0,0,-1)),(693,(0,1,0,0,0,0)),(79,(0,1,0,1,0,-1)),(40,(0,1,0,1,0,0)),(102,(0,1,1,0,0,0)),(22,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0))]
def typedRow670 : LPoly := [(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(101,(1,-1,0,0,-1,0)),(4,(1,-1,0,1,-1,0)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(12,(1,0,-1,0,-1,-1)),(33,(1,0,-1,0,-1,0)),(-1,(1,0,0,-1,-1,-1)),(57,(1,0,0,-1,-1,0)),(-31,(1,0,0,0,-1,-1)),(878,(1,0,0,0,-1,0)),(-1,(1,0,0,1,-1,-1)),(57,(1,0,0,1,-1,0)),(33,(1,0,1,0,-1,0)),(5,(1,0,1,1,-1,0)),(1,(1,1,-1,-1,-1,-1)),(17,(1,1,-1,0,-1,-1)),(6,(1,1,0,-1,-1,-1)),(192,(1,1,0,0,-1,-1))]
def typedRow671 : LPoly := [(6,(1,1,0,1,-1,-1))]
def typedRow672 : LPoly := ((typedRow667++typedRow668)++(typedRow669++(typedRow670++typedRow671)))
def typedRow673 : LPoly := [(11,(-1,-1,0,-1,1,1)),(105,(-1,-1,0,0,1,1)),(11,(-1,-1,0,1,1,1)),(16,(-1,-1,1,0,1,1)),(4,(-1,-1,1,1,1,1)),(8,(-1,0,-1,-1,1,0)),(20,(-1,0,-1,0,1,0)),(37,(-1,0,0,-1,1,0)),(-2,(-1,0,0,-1,1,1)),(264,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(37,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(20,(-1,0,1,0,1,0)),(9,(-1,0,1,0,1,1)),(8,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(4,(-1,1,0,-1,1,0)),(35,(-1,1,0,0,1,0)),(4,(-1,1,0,1,1,0))]
def typedRow674 : LPoly := [(9,(-1,1,1,0,1,0)),(3,(-1,1,1,1,1,0)),(24,(0,-1,-1,-1,0,0)),(48,(0,-1,-1,0,0,0)),(21,(0,-1,0,-1,0,0)),(62,(0,-1,0,-1,0,1)),(203,(0,-1,0,0,0,0)),(385,(0,-1,0,0,0,1)),(21,(0,-1,0,1,0,0)),(62,(0,-1,0,1,0,1)),(61,(0,-1,1,0,0,1)),(31,(0,-1,1,1,0,1)),(-7,(0,0,-1,-1,0,-1)),(133,(0,0,-1,-1,0,0)),(-13,(0,0,-1,0,0,-1)),(211,(0,0,-1,0,0,0)),(7,(0,0,0,-1,0,-1)),(595,(0,0,0,-1,0,0)),(7,(0,0,0,-1,0,1)),(61,(0,0,0,0,0,-1))]
def typedRow675 : LPoly := [(3680,(0,0,0,0,0,0)),(61,(0,0,0,0,0,1)),(7,(0,0,0,1,0,-1)),(595,(0,0,0,1,0,0)),(7,(0,0,0,1,0,1)),(211,(0,0,1,0,0,0)),(-13,(0,0,1,0,0,1)),(133,(0,0,1,1,0,0)),(-7,(0,0,1,1,0,1)),(31,(0,1,-1,-1,0,-1)),(61,(0,1,-1,0,0,-1)),(62,(0,1,0,-1,0,-1)),(21,(0,1,0,-1,0,0)),(385,(0,1,0,0,0,-1)),(203,(0,1,0,0,0,0)),(62,(0,1,0,1,0,-1)),(21,(0,1,0,1,0,0)),(48,(0,1,1,0,0,0)),(24,(0,1,1,1,0,0)),(3,(1,-1,-1,-1,-1,0))]
def typedRow676 : LPoly := [(9,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(35,(1,-1,0,0,-1,0)),(4,(1,-1,0,1,-1,0)),(3,(1,0,-1,-1,-1,-1)),(8,(1,0,-1,-1,-1,0)),(9,(1,0,-1,0,-1,-1)),(20,(1,0,-1,0,-1,0)),(-2,(1,0,0,-1,-1,-1)),(37,(1,0,0,-1,-1,0)),(-10,(1,0,0,0,-1,-1)),(264,(1,0,0,0,-1,0)),(-2,(1,0,0,1,-1,-1)),(37,(1,0,0,1,-1,0)),(20,(1,0,1,0,-1,0)),(8,(1,0,1,1,-1,0)),(4,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(11,(1,1,0,-1,-1,-1)),(105,(1,1,0,0,-1,-1))]
def typedRow677 : LPoly := [(11,(1,1,0,1,-1,-1))]
def typedRow678 : LPoly := ((typedRow673++typedRow674)++(typedRow675++(typedRow676++typedRow677)))
def typedRow679 : LPoly := [(6,(-1,-1,0,-1,1,1)),(18,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,1,1)),(4,(-1,-1,1,1,1,1)),(4,(-1,0,-1,-1,1,0)),(4,(-1,0,-1,0,1,0)),(6,(-1,0,0,-1,1,0)),(24,(-1,0,0,0,1,0)),(6,(-1,0,0,1,1,0)),(4,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,1)),(4,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(2,(-1,1,0,0,1,0)),(2,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0)),(8,(0,-1,-1,-1,0,0)),(8,(0,-1,-1,0,0,0)),(2,(0,-1,0,-1,0,0))]
def typedRow680 : LPoly := [(16,(0,-1,0,-1,0,1)),(18,(0,-1,0,0,0,0)),(50,(0,-1,0,0,0,1)),(2,(0,-1,0,1,0,0)),(16,(0,-1,0,1,0,1)),(10,(0,-1,1,0,0,1)),(10,(0,-1,1,1,0,1)),(-2,(0,0,-1,-1,0,-1)),(26,(0,0,-1,-1,0,0)),(-2,(0,0,-1,0,0,-1)),(26,(0,0,-1,0,0,0)),(2,(0,0,0,-1,0,-1)),(66,(0,0,0,-1,0,0)),(2,(0,0,0,-1,0,1)),(10,(0,0,0,0,0,-1)),(272,(0,0,0,0,0,0)),(10,(0,0,0,0,0,1)),(2,(0,0,0,1,0,-1)),(66,(0,0,0,1,0,0)),(2,(0,0,0,1,0,1))]
def typedRow681 : LPoly := [(26,(0,0,1,0,0,0)),(-2,(0,0,1,0,0,1)),(26,(0,0,1,1,0,0)),(-2,(0,0,1,1,0,1)),(10,(0,1,-1,-1,0,-1)),(10,(0,1,-1,0,0,-1)),(16,(0,1,0,-1,0,-1)),(2,(0,1,0,-1,0,0)),(50,(0,1,0,0,0,-1)),(18,(0,1,0,0,0,0)),(16,(0,1,0,1,0,-1)),(2,(0,1,0,1,0,0)),(8,(0,1,1,0,0,0)),(8,(0,1,1,1,0,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,0,0,-1,0)),(2,(1,0,-1,-1,-1,-1)),(4,(1,0,-1,-1,-1,0)),(2,(1,0,-1,0,-1,-1))]
def typedRow682 : LPoly := [(4,(1,0,-1,0,-1,0)),(6,(1,0,0,-1,-1,0)),(24,(1,0,0,0,-1,0)),(6,(1,0,0,1,-1,0)),(4,(1,0,1,0,-1,0)),(4,(1,0,1,1,-1,0)),(4,(1,1,-1,-1,-1,-1)),(4,(1,1,-1,0,-1,-1)),(6,(1,1,0,-1,-1,-1)),(18,(1,1,0,0,-1,-1)),(6,(1,1,0,1,-1,-1))]
def typedRow683 : LPoly := ((typedRow679++typedRow680)++(typedRow681++typedRow682))
def SixDet5RootTerm0Val : UPoly := [(0,typedRow646),(1,typedRow647),(2,typedRow648),(3,typedRow649),(4,typedRow650),(5,typedRow653),(6,typedRow657),(7,typedRow661),(8,typedRow666),(9,typedRow672),(10,typedRow678),(11,typedRow683)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5RootTerm0Eq : mulEntry (Entry.diag 2) SixDet5S1_1_2_3_4_5_6_7_8_9_10Val = SixDet5RootTerm0Val := by decide +kernel

def typedRow684 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow685 : LPoly := [(-23,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow686 : LPoly := [(-219,(0,0,0,0,0,0)),(19,(1,0,0,0,0,0))]
def typedRow687 : LPoly := [(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(-1122,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(1,0,0,0,-1,0)),(144,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow688 : LPoly := [(-14,(-1,0,0,0,1,0)),(-13,(0,-1,0,0,0,1)),(-12,(0,0,-1,0,0,0)),(-15,(0,0,0,-1,0,0)),(-3364,(0,0,0,0,0,0)),(14,(0,0,0,0,1,0)),(-15,(0,0,0,1,0,0)),(-12,(0,0,1,0,0,0)),(-13,(0,1,0,0,0,-1)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(1,(1,0,0,-1,0,0)),(-14,(1,0,0,0,-1,0)),(560,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0))]
def typedRow689 : LPoly := [(-1,(-1,-1,0,0,1,1)),(-72,(-1,0,0,0,1,0)),(-64,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-53,(0,0,-1,0,0,0)),(-84,(0,0,0,-1,0,0)),(-6012,(0,0,0,0,0,0)),(72,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-84,(0,0,0,1,0,0)),(-53,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,-1,0,0,-1)),(-64,(0,1,0,0,0,-1)),(-10,(0,1,0,0,1,0)),(10,(1,-1,0,0,0,1)),(8,(1,0,-1,0,0,0)),(11,(1,0,0,-1,0,0))]
def typedRow690 : LPoly := [(-72,(1,0,0,0,-1,0)),(1197,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(11,(1,0,0,1,0,0)),(8,(1,0,1,0,0,0)),(-1,(1,1,0,0,-1,-1)),(10,(1,1,0,0,0,-1)),(63,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow691 : LPoly := (typedRow689++typedRow690)
def typedRow692 : LPoly := [(-9,(-1,-1,0,0,1,1)),(-1,(-1,0,-1,0,1,0)),(-1,(-1,0,0,-1,1,0)),(-169,(-1,0,0,0,1,0)),(-1,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-1,(0,-1,0,-1,0,1)),(-149,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,1)),(-7,(0,-1,1,0,0,1)),(-9,(0,0,-1,-1,0,0)),(-107,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-219,(0,0,0,-1,0,0)),(1,(0,0,0,-1,1,0)),(-6250,(0,0,0,0,0,0)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(-219,(0,0,0,1,0,0))]
def typedRow693 : LPoly := [(1,(0,0,0,1,1,0)),(-107,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-9,(0,0,1,1,0,0)),(-7,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-149,(0,1,0,0,0,-1)),(-33,(0,1,0,0,1,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,1,0,1,0)),(35,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,0)),(41,(1,0,0,-1,0,0)),(-169,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0))]
def typedRow694 : LPoly := [(8,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,0,0)),(-9,(1,1,0,0,-1,-1)),(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow695 : LPoly := (typedRow692++(typedRow693++typedRow694))
def typedRow696 : LPoly := [(-26,(-1,-1,0,0,1,1)),(-1,(-1,-1,1,0,1,1)),(-4,(-1,0,-1,0,1,0)),(-6,(-1,0,0,-1,1,0)),(-181,(-1,0,0,0,1,0)),(-6,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,0)),(-6,(0,-1,0,-1,0,1)),(-167,(0,-1,0,0,0,1)),(26,(0,-1,0,0,1,1)),(-6,(0,-1,0,1,0,1)),(-15,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-1,(0,-1,1,1,0,1)),(-25,(0,0,-1,-1,0,0)),(-100,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(-268,(0,0,0,-1,0,0)),(6,(0,0,0,-1,1,0)),(-3531,(0,0,0,0,0,0))]
def typedRow697 : LPoly := [(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(-268,(0,0,0,1,0,0)),(6,(0,0,0,1,1,0)),(-100,(0,0,1,0,0,0)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(-25,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,0,-1)),(-15,(0,1,-1,0,0,-1)),(-6,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,1,0)),(-167,(0,1,0,0,0,-1)),(-42,(0,1,0,0,1,0)),(-6,(0,1,0,1,0,-1)),(-1,(0,1,0,1,1,0)),(-4,(0,1,1,0,1,0)),(1,(1,-1,0,-1,0,1)),(53,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1))]
def typedRow698 : LPoly := [(4,(1,-1,1,0,0,1)),(5,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-6,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-181,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-6,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0)),(-4,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,0,0)),(-1,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(-26,(1,1,0,0,-1,-1))]
def typedRow699 : LPoly := [(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow700 : LPoly := ((typedRow696++typedRow697)++(typedRow698++typedRow699))
def typedRow701 : LPoly := [(-1,(-1,-1,0,-1,1,1)),(-27,(-1,-1,0,0,1,1)),(-1,(-1,-1,0,1,1,1)),(-3,(-1,-1,1,0,1,1)),(-1,(-1,0,-1,-1,1,0)),(-4,(-1,0,-1,0,1,0)),(-9,(-1,0,0,-1,1,0)),(-76,(-1,0,0,0,1,0)),(-9,(-1,0,0,1,1,0)),(-4,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(-10,(0,-1,0,-1,0,1)),(1,(0,-1,0,-1,1,1)),(-82,(0,-1,0,0,0,1)),(27,(0,-1,0,0,1,1)),(-10,(0,-1,0,1,0,1)),(1,(0,-1,0,1,1,1)),(-10,(0,-1,1,0,0,1)),(3,(0,-1,1,0,1,1)),(-4,(0,-1,1,1,0,1))]
def typedRow702 : LPoly := [(-23,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-41,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(-135,(0,0,0,-1,0,0)),(9,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(-947,(0,0,0,0,0,0)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(-135,(0,0,0,1,0,0)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(-41,(0,0,1,0,0,0)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(-23,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(-4,(0,1,-1,-1,0,-1))]
def typedRow703 : LPoly := [(-10,(0,1,-1,0,0,-1)),(-10,(0,1,0,-1,0,-1)),(-2,(0,1,0,-1,1,0)),(-82,(0,1,0,0,0,-1)),(-17,(0,1,0,0,1,0)),(-10,(0,1,0,1,0,-1)),(-2,(0,1,0,1,1,0)),(-4,(0,1,1,0,1,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,0,-1,0,1)),(34,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-9,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0))]
def typedRow704 : LPoly := [(1,(1,0,0,-1,0,1)),(-76,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(-9,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-4,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(-1,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(1,(1,1,-1,-1,0,-1)),(-3,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(-27,(1,1,0,0,-1,-1))]
def typedRow705 : LPoly := [(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(-1,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def typedRow706 : LPoly := ((typedRow701++typedRow702)++(typedRow703++(typedRow704++typedRow705)))
def typedRow707 : LPoly := [(-2,(-1,-1,0,-1,1,1)),(-7,(-1,-1,0,0,1,1)),(-2,(-1,-1,0,1,1,1)),(-1,(-1,-1,1,0,1,1)),(-1,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,1,0)),(-1,(-1,0,-1,0,1,0)),(-2,(-1,0,0,-1,1,0)),(-9,(-1,0,0,0,1,0)),(-2,(-1,0,0,1,1,0)),(-1,(-1,0,1,0,1,0)),(-1,(-1,0,1,1,1,0)),(-4,(0,-1,0,-1,0,1)),(2,(0,-1,0,-1,1,1)),(-14,(0,-1,0,0,0,1)),(7,(0,-1,0,0,1,1)),(-4,(0,-1,0,1,0,1)),(2,(0,-1,0,1,1,1)),(-2,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1))]
def typedRow708 : LPoly := [(-2,(0,-1,1,1,0,1)),(1,(0,-1,1,1,1,1)),(-6,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-6,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(-19,(0,0,0,-1,0,0)),(2,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(-87,(0,0,0,0,0,0)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(-19,(0,0,0,1,0,0)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(-6,(0,0,1,0,0,0)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(-6,(0,0,1,1,0,0)),(1,(0,0,1,1,1,0))]
def typedRow709 : LPoly := [(-2,(0,0,1,1,1,1)),(-2,(0,1,-1,-1,0,-1)),(-2,(0,1,-1,0,0,-1)),(-4,(0,1,0,-1,0,-1)),(-14,(0,1,0,0,0,-1)),(-1,(0,1,0,0,1,0)),(-4,(0,1,0,1,0,-1)),(-1,(0,1,1,0,1,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,0,-1,0,1)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0))]
def typedRow710 : LPoly := [(1,(1,0,0,-1,0,1)),(-9,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(-1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(-1,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(-2,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0))]
def typedRow711 : LPoly := [(-7,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(-2,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def typedRow712 : LPoly := ((typedRow707++typedRow708)++(typedRow709++(typedRow710++typedRow711)))
def SixDet5RootTerm1Val : UPoly := [(2,typedRow684),(3,typedRow685),(4,typedRow686),(5,typedRow687),(6,typedRow688),(7,typedRow691),(8,typedRow695),(9,typedRow700),(10,typedRow706),(11,typedRow712)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5RootTerm1Eq : negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet5S1_0_2_3_4_5_6_7_8_9_10Val) = SixDet5RootTerm1Val := by decide +kernel

def typedRow713 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow714 : LPoly := [(1,(-1,0,0,0,0,0)),(-23,(0,0,0,0,0,0))]
def typedRow715 : LPoly := [(19,(-1,0,0,0,0,0)),(-219,(0,0,0,0,0,0))]
def typedRow716 : LPoly := [(1,(-1,-1,0,0,0,0)),(144,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(-1123,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0))]
def typedRow717 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,0)),(560,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(-13,(0,-1,0,0,0,0)),(-13,(0,-1,0,0,0,1)),(-12,(0,0,-1,0,0,0)),(-15,(0,0,0,-1,0,0)),(14,(0,0,0,0,-1,0)),(-3378,(0,0,0,0,0,0)),(-15,(0,0,0,1,0,0)),(-12,(0,0,1,0,0,0)),(-13,(0,1,0,0,0,-1)),(-13,(0,1,0,0,0,0))]
def typedRow718 : LPoly := [(1,(-1,-1,-1,0,0,0)),(63,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(8,(-1,0,-1,0,0,0)),(11,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(1197,(-1,0,0,0,0,0)),(11,(-1,0,0,1,0,0)),(8,(-1,0,1,0,0,0)),(10,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,-1,0)),(-63,(0,-1,0,0,0,0)),(-64,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-54,(0,0,-1,0,0,0)),(-84,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,-1,0))]
def typedRow719 : LPoly := [(-1,(0,0,0,0,0,-1)),(-6086,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-84,(0,0,0,1,0,0)),(-54,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,-1,0,0,-1)),(1,(0,1,0,0,-1,-1)),(-64,(0,1,0,0,0,-1)),(-63,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow720 : LPoly := (typedRow718++typedRow719)
def typedRow721 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(142,(-1,-1,0,0,0,0)),(35,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,0,0)),(1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(41,(-1,0,0,-1,0,0)),(8,(-1,0,0,0,0,-1)),(1400,(-1,0,0,0,0,0)),(41,(-1,0,0,1,0,0)),(21,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,0,0,-1)),(35,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,-1,0)),(-7,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0))]
def typedRow722 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-33,(0,-1,0,0,-1,0)),(-142,(0,-1,0,0,0,0)),(-150,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-7,(0,-1,1,0,0,1)),(-9,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-114,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(-220,(0,0,0,-1,0,0)),(8,(0,0,0,0,-1,-1)),(169,(0,0,0,0,-1,0)),(-8,(0,0,0,0,0,-1)),(-6432,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(1,(0,0,0,1,-1,0))]
def typedRow723 : LPoly := [(-220,(0,0,0,1,0,0)),(1,(0,0,1,0,-1,0)),(-114,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-9,(0,0,1,1,0,0)),(-7,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1)),(-150,(0,1,0,0,0,-1)),(-142,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-7,(0,1,1,0,0,0))]
def typedRow724 : LPoly := (typedRow721++(typedRow722++typedRow723))
def typedRow725 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(16,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(150,(-1,-1,0,0,0,0)),(53,(-1,-1,0,0,0,1)),(5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(61,(-1,0,0,-1,0,0)),(20,(-1,0,0,0,0,-1)),(843,(-1,0,0,0,0,0)),(61,(-1,0,0,1,0,0)),(21,(-1,0,1,0,0,0)),(5,(-1,0,1,1,0,0)),(4,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1))]
def typedRow726 : LPoly := [(53,(-1,1,0,0,0,-1)),(1,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(-16,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(-5,(0,-1,0,-1,0,0)),(-6,(0,-1,0,-1,0,1)),(-42,(0,-1,0,0,-1,0)),(-150,(0,-1,0,0,0,0)),(-173,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,0)),(-5,(0,-1,0,1,0,0)),(-6,(0,-1,0,1,0,1)),(-16,(0,-1,1,0,0,1)),(-1,(0,-1,1,1,0,1)),(-26,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1))]
def typedRow727 : LPoly := [(-116,(0,0,-1,0,0,0)),(6,(0,0,0,-1,-1,0)),(-275,(0,0,0,-1,0,0)),(20,(0,0,0,0,-1,-1)),(181,(0,0,0,0,-1,0)),(-20,(0,0,0,0,0,-1)),(-3738,(0,0,0,0,0,0)),(-20,(0,0,0,0,0,1)),(6,(0,0,0,1,-1,0)),(-275,(0,0,0,1,0,0)),(4,(0,0,1,0,-1,0)),(-116,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(-26,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(-16,(0,1,-1,0,0,-1)),(-6,(0,1,0,-1,0,-1)),(-5,(0,1,0,-1,0,0)),(26,(0,1,0,0,-1,-1))]
def typedRow728 : LPoly := [(-173,(0,1,0,0,0,-1)),(-150,(0,1,0,0,0,0)),(-6,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(-16,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow729 : LPoly := ((typedRow725++typedRow726)++(typedRow727++typedRow728))
def typedRow730 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(65,(-1,-1,0,0,0,0)),(34,(-1,-1,0,0,0,1)),(6,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,-1)),(33,(-1,0,0,-1,0,0)),(18,(-1,0,0,0,0,-1)),(227,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(33,(-1,0,0,1,0,0))]
def typedRow731 : LPoly := [(8,(-1,0,1,0,0,0)),(5,(-1,0,1,1,0,0)),(1,(-1,1,-1,-1,0,-1)),(4,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(34,(-1,1,0,0,0,-1)),(3,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-4,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(-13,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,-1,0)),(-6,(0,-1,0,-1,0,0)),(-10,(0,-1,0,-1,0,1)),(-17,(0,-1,0,0,-1,0)),(-65,(0,-1,0,0,0,0)),(-91,(0,-1,0,0,0,1)),(-2,(0,-1,0,1,-1,0)),(-6,(0,-1,0,1,0,0)),(-10,(0,-1,0,1,0,1))]
def typedRow732 : LPoly := [(-13,(0,-1,1,0,0,1)),(-4,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(-27,(0,0,-1,-1,0,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1)),(-54,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-148,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(18,(0,0,0,0,-1,-1)),(76,(0,0,0,0,-1,0)),(-18,(0,0,0,0,0,-1)),(-1040,(0,0,0,0,0,0)),(-18,(0,0,0,0,0,1))]
def typedRow733 : LPoly := [(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(-1,(0,0,0,1,0,-1)),(-148,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(4,(0,0,1,0,-1,0)),(-54,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(1,(0,0,1,1,-1,0)),(-27,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-4,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(-13,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(-10,(0,1,0,-1,0,-1)),(-6,(0,1,0,-1,0,0)),(27,(0,1,0,0,-1,-1)),(-91,(0,1,0,0,0,-1)),(-65,(0,1,0,0,0,0))]
def typedRow734 : LPoly := [(1,(0,1,0,1,-1,-1)),(-10,(0,1,0,1,0,-1)),(-6,(0,1,0,1,0,0)),(-13,(0,1,1,0,0,0)),(-4,(0,1,1,1,0,0))]
def typedRow735 : LPoly := ((typedRow730++typedRow731)++(typedRow732++(typedRow733++typedRow734)))
def typedRow736 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(8,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(1,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(5,(-1,0,0,0,0,-1)),(19,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,0,0))]
def typedRow737 : LPoly := [(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,-1,0,-1)),(1,(-1,1,-1,0,0,-1)),(2,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1)),(2,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(-3,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-5,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(-8,(0,-1,0,0,0,0)),(-16,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-5,(0,-1,0,1,0,1)),(-3,(0,-1,1,0,0,1)),(-3,(0,-1,1,1,0,1))]
def typedRow738 : LPoly := [(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(-9,(0,0,-1,-1,0,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-9,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-24,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(5,(0,0,0,0,-1,-1)),(9,(0,0,0,0,-1,0)),(-5,(0,0,0,0,0,-1)),(-98,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0))]
def typedRow739 : LPoly := [(-1,(0,0,0,1,0,-1)),(-24,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,1,-1,0)),(-9,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(1,(0,1,-1,-1,-1,-1)),(-3,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(-3,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(-5,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(-16,(0,1,0,0,0,-1)),(-8,(0,1,0,0,0,0)),(2,(0,1,0,1,-1,-1))]
def typedRow740 : LPoly := [(-5,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-3,(0,1,1,0,0,0)),(-3,(0,1,1,1,0,0))]
def typedRow741 : LPoly := ((typedRow736++typedRow737)++(typedRow738++(typedRow739++typedRow740)))
def SixDet5RootTerm2Val : UPoly := [(2,typedRow713),(3,typedRow714),(4,typedRow715),(5,typedRow716),(6,typedRow717),(7,typedRow720),(8,typedRow724),(9,typedRow729),(10,typedRow735),(11,typedRow741)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5RootTerm2Eq : mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) SixDet5S1_0_1_3_4_5_6_7_8_9_10Val = SixDet5RootTerm2Val := by decide +kernel

def typedRow742 : LPoly := [(-1,(0,0,0,0,0,0))]
def typedRow743 : LPoly := [(1,(-1,0,0,0,0,0)),(-23,(0,0,0,0,0,0))]
def typedRow744 : LPoly := [(19,(-1,0,0,0,0,0)),(-219,(0,0,0,0,0,0))]
def typedRow745 : LPoly := [(1,(-1,-1,0,0,0,0)),(144,(-1,0,0,0,0,0)),(-1,(0,-1,0,0,0,0)),(-1,(0,-1,0,0,0,1)),(-1,(0,0,-1,0,0,0)),(-1,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(-1123,(0,0,0,0,0,0)),(-1,(0,0,0,1,0,0)),(-1,(0,0,1,0,0,0)),(-1,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0))]
def typedRow746 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,0)),(560,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(-13,(0,-1,0,0,0,0)),(-13,(0,-1,0,0,0,1)),(-12,(0,0,-1,0,0,0)),(-15,(0,0,0,-1,0,0)),(14,(0,0,0,0,-1,0)),(-3378,(0,0,0,0,0,0)),(-15,(0,0,0,1,0,0)),(-12,(0,0,1,0,0,0)),(-13,(0,1,0,0,0,-1)),(-13,(0,1,0,0,0,0))]
def typedRow747 : LPoly := [(1,(-1,-1,-1,0,0,0)),(63,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(8,(-1,0,-1,0,0,0)),(11,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(1197,(-1,0,0,0,0,0)),(11,(-1,0,0,1,0,0)),(8,(-1,0,1,0,0,0)),(10,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,-1,0)),(-63,(0,-1,0,0,0,0)),(-64,(0,-1,0,0,0,1)),(-1,(0,-1,1,0,0,1)),(-1,(0,0,-1,-1,0,0)),(-54,(0,0,-1,0,0,0)),(-84,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,-1,0))]
def typedRow748 : LPoly := [(-1,(0,0,0,0,0,-1)),(-6086,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(-84,(0,0,0,1,0,0)),(-54,(0,0,1,0,0,0)),(-1,(0,0,1,1,0,0)),(-1,(0,1,-1,0,0,-1)),(1,(0,1,0,0,-1,-1)),(-64,(0,1,0,0,0,-1)),(-63,(0,1,0,0,0,0)),(-1,(0,1,1,0,0,0))]
def typedRow749 : LPoly := (typedRow747++typedRow748)
def typedRow750 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(142,(-1,-1,0,0,0,0)),(35,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,0,0)),(1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(41,(-1,0,0,-1,0,0)),(8,(-1,0,0,0,0,-1)),(1400,(-1,0,0,0,0,0)),(41,(-1,0,0,1,0,0)),(21,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,0,0,-1)),(35,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,-1,0)),(-7,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0))]
def typedRow751 : LPoly := [(-1,(0,-1,0,-1,0,1)),(-33,(0,-1,0,0,-1,0)),(-142,(0,-1,0,0,0,0)),(-150,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-1,(0,-1,0,1,0,1)),(-7,(0,-1,1,0,0,1)),(-9,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-114,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,0)),(-220,(0,0,0,-1,0,0)),(8,(0,0,0,0,-1,-1)),(169,(0,0,0,0,-1,0)),(-8,(0,0,0,0,0,-1)),(-6432,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(1,(0,0,0,1,-1,0))]
def typedRow752 : LPoly := [(-220,(0,0,0,1,0,0)),(1,(0,0,1,0,-1,0)),(-114,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(-9,(0,0,1,1,0,0)),(-7,(0,1,-1,0,0,-1)),(-1,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1)),(-150,(0,1,0,0,0,-1)),(-142,(0,1,0,0,0,0)),(-1,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-7,(0,1,1,0,0,0))]
def typedRow753 : LPoly := (typedRow750++(typedRow751++typedRow752))
def typedRow754 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(16,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(150,(-1,-1,0,0,0,0)),(53,(-1,-1,0,0,0,1)),(5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(61,(-1,0,0,-1,0,0)),(20,(-1,0,0,0,0,-1)),(843,(-1,0,0,0,0,0)),(61,(-1,0,0,1,0,0)),(21,(-1,0,1,0,0,0)),(5,(-1,0,1,1,0,0)),(4,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1))]
def typedRow755 : LPoly := [(53,(-1,1,0,0,0,-1)),(1,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(-16,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(-5,(0,-1,0,-1,0,0)),(-6,(0,-1,0,-1,0,1)),(-42,(0,-1,0,0,-1,0)),(-150,(0,-1,0,0,0,0)),(-173,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,-1,0)),(-5,(0,-1,0,1,0,0)),(-6,(0,-1,0,1,0,1)),(-16,(0,-1,1,0,0,1)),(-1,(0,-1,1,1,0,1)),(-26,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1))]
def typedRow756 : LPoly := [(-116,(0,0,-1,0,0,0)),(6,(0,0,0,-1,-1,0)),(-275,(0,0,0,-1,0,0)),(20,(0,0,0,0,-1,-1)),(181,(0,0,0,0,-1,0)),(-20,(0,0,0,0,0,-1)),(-3738,(0,0,0,0,0,0)),(-20,(0,0,0,0,0,1)),(6,(0,0,0,1,-1,0)),(-275,(0,0,0,1,0,0)),(4,(0,0,1,0,-1,0)),(-116,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(-26,(0,0,1,1,0,0)),(-1,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(-16,(0,1,-1,0,0,-1)),(-6,(0,1,0,-1,0,-1)),(-5,(0,1,0,-1,0,0)),(26,(0,1,0,0,-1,-1))]
def typedRow757 : LPoly := [(-173,(0,1,0,0,0,-1)),(-150,(0,1,0,0,0,0)),(-6,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(-16,(0,1,1,0,0,0)),(-1,(0,1,1,1,0,0))]
def typedRow758 : LPoly := ((typedRow754++typedRow755)++(typedRow756++typedRow757))
def typedRow759 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(65,(-1,-1,0,0,0,0)),(34,(-1,-1,0,0,0,1)),(6,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,-1)),(33,(-1,0,0,-1,0,0)),(18,(-1,0,0,0,0,-1)),(227,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(33,(-1,0,0,1,0,0))]
def typedRow760 : LPoly := [(8,(-1,0,1,0,0,0)),(5,(-1,0,1,1,0,0)),(1,(-1,1,-1,-1,0,-1)),(4,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(34,(-1,1,0,0,0,-1)),(3,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-4,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(-13,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,-1,0)),(-6,(0,-1,0,-1,0,0)),(-10,(0,-1,0,-1,0,1)),(-17,(0,-1,0,0,-1,0)),(-65,(0,-1,0,0,0,0)),(-91,(0,-1,0,0,0,1)),(-2,(0,-1,0,1,-1,0)),(-6,(0,-1,0,1,0,0)),(-10,(0,-1,0,1,0,1))]
def typedRow761 : LPoly := [(-13,(0,-1,1,0,0,1)),(-4,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(-27,(0,0,-1,-1,0,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1)),(-54,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-148,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(18,(0,0,0,0,-1,-1)),(76,(0,0,0,0,-1,0)),(-18,(0,0,0,0,0,-1)),(-1040,(0,0,0,0,0,0)),(-18,(0,0,0,0,0,1))]
def typedRow762 : LPoly := [(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(-1,(0,0,0,1,0,-1)),(-148,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(4,(0,0,1,0,-1,0)),(-54,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(1,(0,0,1,1,-1,0)),(-27,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(-4,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(-13,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(-10,(0,1,0,-1,0,-1)),(-6,(0,1,0,-1,0,0)),(27,(0,1,0,0,-1,-1)),(-91,(0,1,0,0,0,-1)),(-65,(0,1,0,0,0,0))]
def typedRow763 : LPoly := [(1,(0,1,0,1,-1,-1)),(-10,(0,1,0,1,0,-1)),(-6,(0,1,0,1,0,0)),(-13,(0,1,1,0,0,0)),(-4,(0,1,1,1,0,0))]
def typedRow764 : LPoly := ((typedRow759++typedRow760)++(typedRow761++(typedRow762++typedRow763)))
def typedRow765 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(8,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(1,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(1,(-1,-1,1,0,0,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(5,(-1,0,0,0,0,-1)),(19,(-1,0,0,0,0,0)),(1,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,0,0))]
def typedRow766 : LPoly := [(1,(-1,0,1,0,0,0)),(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,-1,0,-1)),(1,(-1,1,-1,0,0,-1)),(2,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1)),(2,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(-3,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-5,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0)),(-8,(0,-1,0,0,0,0)),(-16,(0,-1,0,0,0,1)),(-1,(0,-1,0,1,0,0)),(-5,(0,-1,0,1,0,1)),(-3,(0,-1,1,0,0,1)),(-3,(0,-1,1,1,0,1))]
def typedRow767 : LPoly := [(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1)),(-9,(0,0,-1,-1,0,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-9,(0,0,-1,0,0,0)),(1,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-24,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(5,(0,0,0,0,-1,-1)),(9,(0,0,0,0,-1,0)),(-5,(0,0,0,0,0,-1)),(-98,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0))]
def typedRow768 : LPoly := [(-1,(0,0,0,1,0,-1)),(-24,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(1,(0,0,1,0,-1,0)),(-9,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,1,-1,0)),(-9,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(1,(0,1,-1,-1,-1,-1)),(-3,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(-3,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(-5,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(-16,(0,1,0,0,0,-1)),(-8,(0,1,0,0,0,0)),(2,(0,1,0,1,-1,-1))]
def typedRow769 : LPoly := [(-5,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-3,(0,1,1,0,0,0)),(-3,(0,1,1,1,0,0))]
def typedRow770 : LPoly := ((typedRow765++typedRow766)++(typedRow767++(typedRow768++typedRow769)))
def SixDet5RootSum2Val : UPoly := [(2,typedRow742),(3,typedRow743),(4,typedRow744),(5,typedRow745),(6,typedRow746),(7,typedRow749),(8,typedRow753),(9,typedRow758),(10,typedRow764),(11,typedRow770)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5RootSum2Eq : addUP SixDet5RootTerm2Val [] = SixDet5RootSum2Val := by decide +kernel

def typedRow771 : LPoly := [(-2,(0,0,0,0,0,0))]
def typedRow772 : LPoly := [(1,(-1,0,0,0,0,0)),(-46,(0,0,0,0,0,0)),(1,(1,0,0,0,0,0))]
def typedRow773 : LPoly := [(19,(-1,0,0,0,0,0)),(-438,(0,0,0,0,0,0)),(19,(1,0,0,0,0,0))]
def typedRow774 : LPoly := [(1,(-1,-1,0,0,0,0)),(144,(-1,0,0,0,0,0)),(-1,(-1,0,0,0,1,0)),(-1,(0,-1,0,0,0,0)),(-2,(0,-1,0,0,0,1)),(-2,(0,0,-1,0,0,0)),(-2,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(-2245,(0,0,0,0,0,0)),(1,(0,0,0,0,1,0)),(-2,(0,0,0,1,0,0)),(-2,(0,0,1,0,0,0)),(-2,(0,1,0,0,0,-1)),(-1,(0,1,0,0,0,0)),(-1,(1,0,0,0,-1,0)),(144,(1,0,0,0,0,0)),(1,(1,1,0,0,0,0))]
def typedRow775 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,0,-1,0,0)),(560,(-1,0,0,0,0,0)),(-14,(-1,0,0,0,1,0)),(1,(-1,0,0,1,0,0)),(1,(-1,0,1,0,0,0)),(1,(-1,1,0,0,0,-1)),(-1,(0,-1,0,0,-1,0)),(-13,(0,-1,0,0,0,0)),(-26,(0,-1,0,0,0,1)),(-24,(0,0,-1,0,0,0)),(-30,(0,0,0,-1,0,0)),(14,(0,0,0,0,-1,0)),(-6742,(0,0,0,0,0,0)),(14,(0,0,0,0,1,0)),(-30,(0,0,0,1,0,0)),(-24,(0,0,1,0,0,0)),(-26,(0,1,0,0,0,-1))]
def typedRow776 : LPoly := [(-13,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,0,0)),(1,(1,0,0,-1,0,0)),(-14,(1,0,0,0,-1,0)),(560,(1,0,0,0,0,0)),(1,(1,0,0,1,0,0)),(1,(1,0,1,0,0,0)),(1,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0))]
def typedRow777 : LPoly := (typedRow775++typedRow776)
def typedRow778 : LPoly := [(1,(-1,-1,-1,0,0,0)),(63,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(-1,(-1,-1,0,0,1,1)),(8,(-1,0,-1,0,0,0)),(11,(-1,0,0,-1,0,0)),(1,(-1,0,0,0,0,-1)),(1197,(-1,0,0,0,0,0)),(-72,(-1,0,0,0,1,0)),(11,(-1,0,0,1,0,0)),(8,(-1,0,1,0,0,0)),(10,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,0,0)),(-10,(0,-1,0,0,-1,0)),(-63,(0,-1,0,0,0,0)),(-128,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(-2,(0,-1,1,0,0,1)),(-2,(0,0,-1,-1,0,0)),(-107,(0,0,-1,0,0,0))]
def typedRow779 : LPoly := [(-168,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,-1,0)),(-1,(0,0,0,0,0,-1)),(-12098,(0,0,0,0,0,0)),(-1,(0,0,0,0,0,1)),(72,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(-168,(0,0,0,1,0,0)),(-107,(0,0,1,0,0,0)),(-2,(0,0,1,1,0,0)),(-2,(0,1,-1,0,0,-1)),(1,(0,1,0,0,-1,-1)),(-128,(0,1,0,0,0,-1)),(-63,(0,1,0,0,0,0)),(-10,(0,1,0,0,1,0)),(-1,(0,1,1,0,0,0)),(10,(1,-1,0,0,0,1)),(8,(1,0,-1,0,0,0)),(11,(1,0,0,-1,0,0))]
def typedRow780 : LPoly := [(-72,(1,0,0,0,-1,0)),(1197,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(11,(1,0,0,1,0,0)),(8,(1,0,1,0,0,0)),(-1,(1,1,0,0,-1,-1)),(10,(1,1,0,0,0,-1)),(63,(1,1,0,0,0,0)),(1,(1,1,1,0,0,0))]
def typedRow781 : LPoly := (typedRow778++(typedRow779++typedRow780))
def typedRow782 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(142,(-1,-1,0,0,0,0)),(35,(-1,-1,0,0,0,1)),(-9,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,0)),(1,(-1,-1,1,0,0,1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(-1,(-1,0,-1,0,1,0)),(41,(-1,0,0,-1,0,0)),(-1,(-1,0,0,-1,1,0)),(8,(-1,0,0,0,0,-1)),(1400,(-1,0,0,0,0,0)),(-169,(-1,0,0,0,1,0)),(41,(-1,0,0,1,0,0)),(-1,(-1,0,0,1,1,0)),(21,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,0))]
def typedRow783 : LPoly := [(1,(-1,0,1,1,0,0)),(1,(-1,1,-1,0,0,-1)),(35,(-1,1,0,0,0,-1)),(-1,(0,-1,-1,0,-1,0)),(-7,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-2,(0,-1,0,-1,0,1)),(-33,(0,-1,0,0,-1,0)),(-142,(0,-1,0,0,0,0)),(-299,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,0)),(-2,(0,-1,0,1,0,1)),(-14,(0,-1,1,0,0,1)),(-18,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-221,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0))]
def typedRow784 : LPoly := [(1,(0,0,0,-1,-1,0)),(-439,(0,0,0,-1,0,0)),(1,(0,0,0,-1,1,0)),(8,(0,0,0,0,-1,-1)),(169,(0,0,0,0,-1,0)),(-8,(0,0,0,0,0,-1)),(-12682,(0,0,0,0,0,0)),(-8,(0,0,0,0,0,1)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,0)),(-439,(0,0,0,1,0,0)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,0)),(-221,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(-18,(0,0,1,1,0,0)),(-14,(0,1,-1,0,0,-1))]
def typedRow785 : LPoly := [(-2,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1)),(-299,(0,1,0,0,0,-1)),(-142,(0,1,0,0,0,0)),(-33,(0,1,0,0,1,0)),(-2,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-7,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(35,(1,-1,0,0,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,0)),(41,(1,0,0,-1,0,0)),(-169,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1))]
def typedRow786 : LPoly := [(-1,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(-1,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,0,0)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,0,0)),(-9,(1,1,0,0,-1,-1)),(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow787 : LPoly := ((typedRow782++typedRow783)++(typedRow784++(typedRow785++typedRow786)))
def typedRow788 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(16,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(150,(-1,-1,0,0,0,0)),(53,(-1,-1,0,0,0,1)),(-26,(-1,-1,0,0,1,1)),(5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(4,(-1,-1,1,0,0,1)),(-1,(-1,-1,1,0,1,1)),(5,(-1,0,-1,-1,0,0)),(-4,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,1,0)),(61,(-1,0,0,-1,0,0)),(-6,(-1,0,0,-1,1,0)),(20,(-1,0,0,0,0,-1)),(843,(-1,0,0,0,0,0)),(-181,(-1,0,0,0,1,0))]
def typedRow789 : LPoly := [(61,(-1,0,0,1,0,0)),(-6,(-1,0,0,1,1,0)),(21,(-1,0,1,0,0,0)),(-4,(-1,0,1,0,1,0)),(5,(-1,0,1,1,0,0)),(4,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1)),(53,(-1,1,0,0,0,-1)),(1,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(-16,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(-5,(0,-1,0,-1,0,0)),(-12,(0,-1,0,-1,0,1)),(-42,(0,-1,0,0,-1,0)),(-150,(0,-1,0,0,0,0)),(-340,(0,-1,0,0,0,1)),(26,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,-1,0))]
def typedRow790 : LPoly := [(-5,(0,-1,0,1,0,0)),(-12,(0,-1,0,1,0,1)),(-31,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-2,(0,-1,1,1,0,1)),(-51,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1)),(-216,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(6,(0,0,0,-1,-1,0)),(-543,(0,0,0,-1,0,0)),(6,(0,0,0,-1,1,0)),(20,(0,0,0,0,-1,-1)),(181,(0,0,0,0,-1,0)),(-20,(0,0,0,0,0,-1)),(-7269,(0,0,0,0,0,0)),(-20,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0))]
def typedRow791 : LPoly := [(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0)),(-543,(0,0,0,1,0,0)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(-216,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(-51,(0,0,1,1,0,0)),(-2,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(-31,(0,1,-1,0,0,-1)),(-12,(0,1,0,-1,0,-1)),(-5,(0,1,0,-1,0,0)),(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(-340,(0,1,0,0,0,-1)),(-150,(0,1,0,0,0,0)),(-42,(0,1,0,0,1,0))]
def typedRow792 : LPoly := [(-12,(0,1,0,1,0,-1)),(-5,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(-16,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(-1,(0,1,1,1,0,0)),(1,(1,-1,0,-1,0,1)),(53,(1,-1,0,0,0,1)),(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(5,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-6,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-181,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-6,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0))]
def typedRow793 : LPoly := [(-4,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,0,0)),(-1,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(-26,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow794 : LPoly := ((typedRow788++(typedRow789++typedRow790))++(typedRow791++(typedRow792++typedRow793)))
def typedRow795 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(-1,(-1,-1,0,-1,1,1)),(65,(-1,-1,0,0,0,0)),(34,(-1,-1,0,0,0,1)),(-27,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(-1,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(-3,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,0,-1,-1,0,-1)),(5,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,-1,1,0)),(-4,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0)),(-4,(-1,0,-1,0,1,0))]
def typedRow796 : LPoly := [(1,(-1,0,0,-1,0,-1)),(33,(-1,0,0,-1,0,0)),(-9,(-1,0,0,-1,1,0)),(18,(-1,0,0,0,0,-1)),(227,(-1,0,0,0,0,0)),(-76,(-1,0,0,0,1,0)),(1,(-1,0,0,1,0,-1)),(33,(-1,0,0,1,0,0)),(-9,(-1,0,0,1,1,0)),(8,(-1,0,1,0,0,0)),(-4,(-1,0,1,0,1,0)),(5,(-1,0,1,1,0,0)),(-1,(-1,0,1,1,1,0)),(1,(-1,1,-1,-1,0,-1)),(4,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(34,(-1,1,0,0,0,-1)),(3,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0)),(-4,(0,-1,-1,-1,0,0))]
def typedRow797 : LPoly := [(-4,(0,-1,-1,0,-1,0)),(-13,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,-1,0)),(-6,(0,-1,0,-1,0,0)),(-20,(0,-1,0,-1,0,1)),(1,(0,-1,0,-1,1,1)),(-17,(0,-1,0,0,-1,0)),(-65,(0,-1,0,0,0,0)),(-173,(0,-1,0,0,0,1)),(27,(0,-1,0,0,1,1)),(-2,(0,-1,0,1,-1,0)),(-6,(0,-1,0,1,0,0)),(-20,(0,-1,0,1,0,1)),(1,(0,-1,0,1,1,1)),(-23,(0,-1,1,0,0,1)),(3,(0,-1,1,0,1,1)),(-8,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1))]
def typedRow798 : LPoly := [(-50,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(4,(0,0,-1,0,0,-1)),(-95,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-283,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(9,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,-1)),(76,(0,0,0,0,-1,0)),(-18,(0,0,0,0,0,-1)),(-1987,(0,0,0,0,0,0)),(-18,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0))]
def typedRow799 : LPoly := [(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(-1,(0,0,0,1,0,-1)),(-283,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0)),(-95,(0,0,1,0,0,0)),(4,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(-50,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(-8,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1))]
def typedRow800 : LPoly := [(-23,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(-20,(0,1,0,-1,0,-1)),(-6,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(-173,(0,1,0,0,0,-1)),(-65,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0)),(1,(0,1,0,1,-1,-1)),(-20,(0,1,0,1,0,-1)),(-6,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(-13,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(-4,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,0,-1,0,1)),(34,(1,-1,0,0,0,1)),(3,(1,-1,0,1,0,1))]
def typedRow801 : LPoly := [(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(-4,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-9,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-76,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(-9,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-4,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(-1,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0))]
def typedRow802 : LPoly := [(-1,(1,0,1,1,0,1)),(1,(1,1,-1,-1,0,-1)),(-3,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(-1,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(-27,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(-1,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def typedRow803 : LPoly := (((typedRow795++typedRow796)++(typedRow797++typedRow798))++((typedRow799++typedRow800)++(typedRow801++typedRow802)))
def typedRow804 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(-2,(-1,-1,0,-1,1,1)),(8,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(-7,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(-2,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(-1,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,0,1)),(-1,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(1,(-1,0,-1,-1,0,0)),(-1,(-1,0,-1,-1,1,0)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0))]
def typedRow805 : LPoly := [(-1,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(-2,(-1,0,0,-1,1,0)),(5,(-1,0,0,0,0,-1)),(19,(-1,0,0,0,0,0)),(-9,(-1,0,0,0,1,0)),(1,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,0,0)),(-2,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(-1,(-1,0,1,0,1,0)),(1,(-1,0,1,1,0,0)),(-1,(-1,0,1,1,1,0)),(1,(-1,1,-1,-1,0,-1)),(1,(-1,1,-1,0,0,-1)),(2,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1)),(2,(-1,1,0,1,0,-1)),(-1,(0,-1,-1,-1,-1,0))]
def typedRow806 : LPoly := [(-3,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(-3,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,0,0)),(-9,(0,-1,0,-1,0,1)),(2,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,-1,0)),(-8,(0,-1,0,0,0,0)),(-30,(0,-1,0,0,0,1)),(7,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,0,0)),(-9,(0,-1,0,1,0,1)),(2,(0,-1,0,1,1,1)),(-5,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(-5,(0,-1,1,1,0,1)),(1,(0,-1,1,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(1,(0,0,-1,-1,0,-1))]
def typedRow807 : LPoly := [(-15,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(1,(0,0,-1,0,0,-1)),(-15,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(-1,(0,0,0,-1,0,-1)),(-43,(0,0,0,-1,0,0)),(-1,(0,0,0,-1,0,1)),(2,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,-1)),(9,(0,0,0,0,-1,0)),(-5,(0,0,0,0,0,-1)),(-185,(0,0,0,0,0,0)),(-5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0))]
def typedRow808 : LPoly := [(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(-1,(0,0,0,1,0,-1)),(-43,(0,0,0,1,0,0)),(-1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(-15,(0,0,1,0,0,0)),(1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(-15,(0,0,1,1,0,0)),(1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(-5,(0,1,-1,-1,0,-1))]
def typedRow809 : LPoly := [(1,(0,1,-1,0,-1,-1)),(-5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(-9,(0,1,0,-1,0,-1)),(-1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(-30,(0,1,0,0,0,-1)),(-8,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(-9,(0,1,0,1,0,-1)),(-1,(0,1,0,1,0,0)),(-3,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(-3,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(2,(1,-1,0,-1,0,1)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1))]
def typedRow810 : LPoly := [(1,(1,-1,1,1,0,1)),(-1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(-1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-9,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0)),(5,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(-1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(-1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1))]
def typedRow811 : LPoly := [(-1,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(-1,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(-2,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(-7,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0)),(-2,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def typedRow812 : LPoly := (((typedRow804++typedRow805)++(typedRow806++typedRow807))++((typedRow808++typedRow809)++(typedRow810++typedRow811)))
def SixDet5RootSum1Val : UPoly := [(2,typedRow771),(3,typedRow772),(4,typedRow773),(5,typedRow774),(6,typedRow777),(7,typedRow781),(8,typedRow787),(9,typedRow794),(10,typedRow803),(11,typedRow812)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5RootSum1Eq : addUP SixDet5RootTerm1Val SixDet5RootSum2Val = SixDet5RootSum1Val := by decide +kernel

def typedRow813 : LPoly := [(1,(0,0,0,0,0,0))]
def typedRow814 : LPoly := [(28,(0,0,0,0,0,0))]
def typedRow815 : LPoly := [(335,(0,0,0,0,0,0))]
def typedRow816 : LPoly := [(1,(-1,0,0,0,0,0)),(1,(-1,0,0,0,1,0)),(1,(0,-1,0,0,0,0)),(1,(0,-1,0,0,0,1)),(1,(0,0,-1,0,0,0)),(1,(0,0,0,-1,0,0)),(2245,(0,0,0,0,0,0)),(1,(0,0,0,1,0,0)),(1,(0,0,1,0,0,0)),(1,(0,1,0,0,0,-1)),(1,(0,1,0,0,0,0)),(1,(1,0,0,0,-1,0)),(1,(1,0,0,0,0,0))]
def typedRow817 : LPoly := [(19,(-1,0,0,0,0,0)),(18,(-1,0,0,0,1,0)),(17,(0,-1,0,0,0,0)),(18,(0,-1,0,0,0,1)),(17,(0,0,-1,0,0,0)),(20,(0,0,0,-1,0,0)),(9281,(0,0,0,0,0,0)),(20,(0,0,0,1,0,0)),(17,(0,0,1,0,0,0)),(18,(0,1,0,0,0,-1)),(17,(0,1,0,0,0,0)),(18,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0))]
def typedRow818 : LPoly := [(1,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,1,1)),(144,(-1,0,0,0,0,0)),(130,(-1,0,0,0,1,0)),(1,(-1,1,0,0,1,0)),(1,(0,-1,-1,0,0,0)),(117,(0,-1,0,0,0,0)),(131,(0,-1,0,0,0,1)),(1,(0,-1,1,0,0,1)),(1,(0,0,-1,-1,0,0)),(115,(0,0,-1,0,0,0)),(160,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,0)),(1,(0,0,0,0,0,-1)),(24569,(0,0,0,0,0,0)),(1,(0,0,0,0,0,1)),(1,(0,0,0,0,1,0)),(160,(0,0,0,1,0,0)),(115,(0,0,1,0,0,0)),(1,(0,0,1,1,0,0))]
def typedRow819 : LPoly := [(1,(0,1,-1,0,0,-1)),(131,(0,1,0,0,0,-1)),(117,(0,1,0,0,0,0)),(1,(0,1,1,0,0,0)),(1,(1,-1,0,0,-1,0)),(130,(1,0,0,0,-1,0)),(144,(1,0,0,0,0,0)),(1,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,0))]
def typedRow820 : LPoly := (typedRow818++typedRow819)
def typedRow821 : LPoly := [(13,(-1,-1,0,0,0,0)),(1,(-1,-1,0,0,0,1)),(13,(-1,-1,0,0,1,1)),(1,(-1,0,-1,0,0,0)),(1,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,0)),(1,(-1,0,0,-1,1,0)),(560,(-1,0,0,0,0,0)),(486,(-1,0,0,0,1,0)),(-1,(-1,0,0,0,1,1)),(1,(-1,0,0,1,0,0)),(1,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(1,(-1,0,1,0,1,0)),(1,(-1,1,0,0,0,-1)),(12,(-1,1,0,0,1,0)),(11,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(1,(0,-1,0,-1,0,1)),(-1,(0,-1,0,0,-1,0))]
def typedRow822 : LPoly := [(420,(0,-1,0,0,0,0)),(496,(0,-1,0,0,0,1)),(1,(0,-1,0,1,0,0)),(1,(0,-1,0,1,0,1)),(12,(0,-1,1,0,0,1)),(14,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,0,-1)),(399,(0,0,-1,0,0,0)),(659,(0,0,0,-1,0,0)),(14,(0,0,0,0,-1,0)),(12,(0,0,0,0,0,-1)),(41857,(0,0,0,0,0,0)),(12,(0,0,0,0,0,1)),(14,(0,0,0,0,1,0)),(659,(0,0,0,1,0,0)),(399,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(14,(0,0,1,1,0,0)),(12,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,0,-1))]
def typedRow823 : LPoly := [(1,(0,1,0,-1,0,0)),(496,(0,1,0,0,0,-1)),(420,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(1,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(11,(0,1,1,0,0,0)),(12,(1,-1,0,0,-1,0)),(1,(1,-1,0,0,0,1)),(1,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(1,(1,0,0,-1,-1,0)),(1,(1,0,0,-1,0,0)),(-1,(1,0,0,0,-1,-1)),(486,(1,0,0,0,-1,0)),(560,(1,0,0,0,0,0)),(1,(1,0,0,1,-1,0)),(1,(1,0,0,1,0,0)),(1,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0))]
def typedRow824 : LPoly := [(13,(1,1,0,0,-1,-1)),(1,(1,1,0,0,0,-1)),(13,(1,1,0,0,0,0))]
def typedRow825 : LPoly := ((typedRow821++typedRow822)++(typedRow823++typedRow824))
def typedRow826 : LPoly := [(1,(-1,-1,-1,0,0,0)),(63,(-1,-1,0,0,0,0)),(10,(-1,-1,0,0,0,1)),(64,(-1,-1,0,0,1,1)),(1,(-1,-1,1,0,1,1)),(8,(-1,0,-1,0,0,0)),(8,(-1,0,-1,0,1,0)),(11,(-1,0,0,-1,0,0)),(10,(-1,0,0,-1,1,0)),(1,(-1,0,0,0,0,-1)),(1197,(-1,0,0,0,0,0)),(1010,(-1,0,0,0,1,0)),(-9,(-1,0,0,0,1,1)),(11,(-1,0,0,1,0,0)),(10,(-1,0,0,1,1,0)),(8,(-1,0,1,0,0,0)),(8,(-1,0,1,0,1,0)),(1,(-1,0,1,0,1,1)),(10,(-1,1,0,0,0,-1)),(53,(-1,1,0,0,1,0))]
def typedRow827 : LPoly := [(1,(-1,1,1,0,1,0)),(1,(0,-1,-1,-1,0,0)),(46,(0,-1,-1,0,0,0)),(9,(0,-1,0,-1,0,0)),(11,(0,-1,0,-1,0,1)),(-10,(0,-1,0,0,-1,0)),(843,(0,-1,0,0,0,0)),(1048,(0,-1,0,0,0,1)),(1,(0,-1,0,0,1,1)),(9,(0,-1,0,1,0,0)),(11,(0,-1,0,1,0,1)),(53,(0,-1,1,0,0,1)),(1,(0,-1,1,1,0,1)),(72,(0,0,-1,-1,0,0)),(-8,(0,0,-1,0,0,-1)),(762,(0,0,-1,0,0,0)),(1496,(0,0,0,-1,0,0)),(1,(0,0,0,0,-1,-1)),(72,(0,0,0,0,-1,0)),(54,(0,0,0,0,0,-1))]
def typedRow828 : LPoly := [(44960,(0,0,0,0,0,0)),(54,(0,0,0,0,0,1)),(72,(0,0,0,0,1,0)),(1,(0,0,0,0,1,1)),(1496,(0,0,0,1,0,0)),(762,(0,0,1,0,0,0)),(-8,(0,0,1,0,0,1)),(72,(0,0,1,1,0,0)),(1,(0,1,-1,-1,0,-1)),(53,(0,1,-1,0,0,-1)),(11,(0,1,0,-1,0,-1)),(9,(0,1,0,-1,0,0)),(1,(0,1,0,0,-1,-1)),(1048,(0,1,0,0,0,-1)),(843,(0,1,0,0,0,0)),(-10,(0,1,0,0,1,0)),(11,(0,1,0,1,0,-1)),(9,(0,1,0,1,0,0)),(46,(0,1,1,0,0,0)),(1,(0,1,1,1,0,0))]
def typedRow829 : LPoly := [(1,(1,-1,-1,0,-1,0)),(53,(1,-1,0,0,-1,0)),(10,(1,-1,0,0,0,1)),(1,(1,0,-1,0,-1,-1)),(8,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(10,(1,0,0,-1,-1,0)),(11,(1,0,0,-1,0,0)),(-9,(1,0,0,0,-1,-1)),(1010,(1,0,0,0,-1,0)),(1197,(1,0,0,0,0,0)),(1,(1,0,0,0,0,1)),(10,(1,0,0,1,-1,0)),(11,(1,0,0,1,0,0)),(8,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(1,(1,1,-1,0,-1,-1)),(64,(1,1,0,0,-1,-1)),(10,(1,1,0,0,0,-1)),(63,(1,1,0,0,0,0))]
def typedRow830 : LPoly := [(1,(1,1,1,0,0,0))]
def typedRow831 : LPoly := ((typedRow826++typedRow827)++(typedRow828++(typedRow829++typedRow830)))
def typedRow832 : LPoly := [(7,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,1,1)),(142,(-1,-1,0,0,0,0)),(35,(-1,-1,0,0,0,1)),(149,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(7,(-1,-1,1,0,1,1)),(1,(-1,0,-1,-1,0,0)),(1,(-1,0,-1,-1,1,0)),(-1,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(23,(-1,0,-1,0,1,0)),(41,(-1,0,0,-1,0,0)),(35,(-1,0,0,-1,1,0)),(8,(-1,0,0,0,0,-1)),(1400,(-1,0,0,0,0,0)),(1163,(-1,0,0,0,1,0))]
def typedRow833 : LPoly := [(-27,(-1,0,0,0,1,1)),(41,(-1,0,0,1,0,0)),(35,(-1,0,0,1,1,0)),(21,(-1,0,1,0,0,0)),(23,(-1,0,1,0,1,0)),(6,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,0)),(1,(-1,0,1,1,1,0)),(1,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,1,0)),(35,(-1,1,0,0,0,-1)),(108,(-1,1,0,0,1,0)),(1,(-1,1,0,1,1,0)),(6,(-1,1,1,0,1,0)),(8,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(91,(0,-1,-1,0,0,0)),(28,(0,-1,0,-1,0,0)),(42,(0,-1,0,-1,0,1)),(-33,(0,-1,0,0,-1,0))]
def typedRow834 : LPoly := [(940,(0,-1,0,0,0,0)),(1232,(0,-1,0,0,0,1)),(9,(0,-1,0,0,1,1)),(28,(0,-1,0,1,0,0)),(42,(0,-1,0,1,0,1)),(107,(0,-1,1,0,0,1)),(9,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,0,-1)),(169,(0,0,-1,-1,0,0)),(-1,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-22,(0,0,-1,0,0,-1)),(801,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(1856,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(1,(0,0,0,-1,1,0)),(8,(0,0,0,0,-1,-1))]
def typedRow835 : LPoly := [(169,(0,0,0,0,-1,0)),(113,(0,0,0,0,0,-1)),(29007,(0,0,0,0,0,0)),(113,(0,0,0,0,0,1)),(169,(0,0,0,0,1,0)),(8,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(1856,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(1,(0,0,0,1,1,0)),(1,(0,0,1,0,-1,0)),(801,(0,0,1,0,0,0)),(-22,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-1,(0,0,1,0,1,1)),(169,(0,0,1,1,0,0)),(-1,(0,0,1,1,0,1)),(9,(0,1,-1,-1,0,-1)),(107,(0,1,-1,0,0,-1))]
def typedRow836 : LPoly := [(42,(0,1,0,-1,0,-1)),(28,(0,1,0,-1,0,0)),(9,(0,1,0,0,-1,-1)),(1232,(0,1,0,0,0,-1)),(940,(0,1,0,0,0,0)),(-33,(0,1,0,0,1,0)),(42,(0,1,0,1,0,-1)),(28,(0,1,0,1,0,0)),(91,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(8,(0,1,1,1,0,0)),(6,(1,-1,-1,0,-1,0)),(1,(1,-1,0,-1,-1,0)),(108,(1,-1,0,0,-1,0)),(35,(1,-1,0,0,0,1)),(1,(1,-1,0,1,-1,0)),(1,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(6,(1,0,-1,0,-1,-1))]
def typedRow837 : LPoly := [(23,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(35,(1,0,0,-1,-1,0)),(41,(1,0,0,-1,0,0)),(-27,(1,0,0,0,-1,-1)),(1163,(1,0,0,0,-1,0)),(1400,(1,0,0,0,0,0)),(8,(1,0,0,0,0,1)),(35,(1,0,0,1,-1,0)),(41,(1,0,0,1,0,0)),(23,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(1,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(7,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(1,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,0)),(149,(1,1,0,0,-1,-1))]
def typedRow838 : LPoly := [(35,(1,1,0,0,0,-1)),(142,(1,1,0,0,0,0)),(1,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,0)),(7,(1,1,1,0,0,0))]
def typedRow839 : LPoly := ((typedRow832++(typedRow833++typedRow834))++((typedRow835++typedRow836)++(typedRow837++typedRow838)))
def typedRow840 : LPoly := [(1,(-1,-1,-1,-1,0,0)),(16,(-1,-1,-1,0,0,0)),(5,(-1,-1,0,-1,0,0)),(1,(-1,-1,0,-1,0,1)),(6,(-1,-1,0,-1,1,1)),(150,(-1,-1,0,0,0,0)),(53,(-1,-1,0,0,0,1)),(166,(-1,-1,0,0,1,1)),(5,(-1,-1,0,1,0,0)),(1,(-1,-1,0,1,0,1)),(6,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(16,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,1,1)),(5,(-1,0,-1,-1,0,0)),(5,(-1,0,-1,-1,1,0)),(-4,(-1,0,-1,0,0,-1)),(21,(-1,0,-1,0,0,0)),(29,(-1,0,-1,0,1,0)),(61,(-1,0,0,-1,0,0))]
def typedRow841 : LPoly := [(51,(-1,0,0,-1,1,0)),(-1,(-1,0,0,-1,1,1)),(20,(-1,0,0,0,0,-1)),(843,(-1,0,0,0,0,0)),(697,(-1,0,0,0,1,0)),(-31,(-1,0,0,0,1,1)),(61,(-1,0,0,1,0,0)),(51,(-1,0,0,1,1,0)),(-1,(-1,0,0,1,1,1)),(21,(-1,0,1,0,0,0)),(29,(-1,0,1,0,1,0)),(12,(-1,0,1,0,1,1)),(5,(-1,0,1,1,0,0)),(5,(-1,0,1,1,1,0)),(1,(-1,0,1,1,1,1)),(4,(-1,1,-1,0,0,-1)),(1,(-1,1,0,-1,0,-1)),(4,(-1,1,0,-1,1,0)),(53,(-1,1,0,0,0,-1)),(101,(-1,1,0,0,1,0))]
def typedRow842 : LPoly := [(1,(-1,1,0,1,0,-1)),(4,(-1,1,0,1,1,0)),(12,(-1,1,1,0,1,0)),(1,(-1,1,1,1,1,0)),(21,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(86,(0,-1,-1,0,0,0)),(-1,(0,-1,0,-1,-1,0)),(35,(0,-1,0,-1,0,0)),(67,(0,-1,0,-1,0,1)),(-42,(0,-1,0,0,-1,0)),(543,(0,-1,0,0,0,0)),(758,(0,-1,0,0,0,1)),(26,(0,-1,0,0,1,1)),(-1,(0,-1,0,1,-1,0)),(35,(0,-1,0,1,0,0)),(67,(0,-1,0,1,0,1)),(99,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1)),(25,(0,-1,1,1,0,1))]
def typedRow843 : LPoly := [(-5,(0,0,-1,-1,0,-1)),(183,(0,0,-1,-1,0,0)),(-5,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-24,(0,0,-1,0,0,-1)),(443,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(6,(0,0,0,-1,-1,0)),(5,(0,0,0,-1,0,-1)),(1168,(0,0,0,-1,0,0)),(5,(0,0,0,-1,0,1)),(6,(0,0,0,-1,1,0)),(20,(0,0,0,0,-1,-1)),(181,(0,0,0,0,-1,0)),(110,(0,0,0,0,0,-1)),(10281,(0,0,0,0,0,0)),(110,(0,0,0,0,0,1)),(181,(0,0,0,0,1,0)),(20,(0,0,0,0,1,1)),(6,(0,0,0,1,-1,0))]
def typedRow844 : LPoly := [(5,(0,0,0,1,0,-1)),(1168,(0,0,0,1,0,0)),(5,(0,0,0,1,0,1)),(6,(0,0,0,1,1,0)),(4,(0,0,1,0,-1,0)),(443,(0,0,1,0,0,0)),(-24,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-5,(0,0,1,0,1,1)),(183,(0,0,1,1,0,0)),(-5,(0,0,1,1,0,1)),(25,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(99,(0,1,-1,0,0,-1)),(67,(0,1,0,-1,0,-1)),(35,(0,1,0,-1,0,0)),(-1,(0,1,0,-1,1,0)),(26,(0,1,0,0,-1,-1)),(758,(0,1,0,0,0,-1)),(543,(0,1,0,0,0,0))]
def typedRow845 : LPoly := [(-42,(0,1,0,0,1,0)),(67,(0,1,0,1,0,-1)),(35,(0,1,0,1,0,0)),(-1,(0,1,0,1,1,0)),(86,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(21,(0,1,1,1,0,0)),(1,(1,-1,-1,-1,-1,0)),(12,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(1,(1,-1,0,-1,0,1)),(101,(1,-1,0,0,-1,0)),(53,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(1,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,0,-1,-1,-1,-1)),(5,(1,0,-1,-1,-1,0)),(5,(1,0,-1,-1,0,0)),(12,(1,0,-1,0,-1,-1))]
def typedRow846 : LPoly := [(29,(1,0,-1,0,-1,0)),(21,(1,0,-1,0,0,0)),(-1,(1,0,0,-1,-1,-1)),(51,(1,0,0,-1,-1,0)),(61,(1,0,0,-1,0,0)),(-31,(1,0,0,0,-1,-1)),(697,(1,0,0,0,-1,0)),(843,(1,0,0,0,0,0)),(20,(1,0,0,0,0,1)),(-1,(1,0,0,1,-1,-1)),(51,(1,0,0,1,-1,0)),(61,(1,0,0,1,0,0)),(29,(1,0,1,0,-1,0)),(21,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(5,(1,0,1,1,-1,0)),(5,(1,0,1,1,0,0)),(1,(1,1,-1,-1,-1,-1)),(16,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1))]
def typedRow847 : LPoly := [(6,(1,1,0,-1,-1,-1)),(1,(1,1,0,-1,0,-1)),(5,(1,1,0,-1,0,0)),(166,(1,1,0,0,-1,-1)),(53,(1,1,0,0,0,-1)),(150,(1,1,0,0,0,0)),(6,(1,1,0,1,-1,-1)),(1,(1,1,0,1,0,-1)),(5,(1,1,0,1,0,0)),(16,(1,1,1,0,0,0)),(1,(1,1,1,1,0,0))]
def typedRow848 : LPoly := (((typedRow840++typedRow841)++(typedRow842++typedRow843))++((typedRow844++typedRow845)++(typedRow846++typedRow847)))
def typedRow849 : LPoly := [(4,(-1,-1,-1,-1,0,0)),(13,(-1,-1,-1,0,0,0)),(6,(-1,-1,0,-1,0,0)),(3,(-1,-1,0,-1,0,1)),(10,(-1,-1,0,-1,1,1)),(65,(-1,-1,0,0,0,0)),(34,(-1,-1,0,0,0,1)),(78,(-1,-1,0,0,1,1)),(6,(-1,-1,0,1,0,0)),(3,(-1,-1,0,1,0,1)),(10,(-1,-1,0,1,1,1)),(4,(-1,-1,1,0,0,1)),(13,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,0,1)),(4,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(5,(-1,0,-1,-1,0,0)),(7,(-1,0,-1,-1,1,0)),(-4,(-1,0,-1,0,0,-1)),(8,(-1,0,-1,0,0,0))]
def typedRow850 : LPoly := [(16,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,-1)),(33,(-1,0,0,-1,0,0)),(28,(-1,0,0,-1,1,0)),(-2,(-1,0,0,-1,1,1)),(18,(-1,0,0,0,0,-1)),(227,(-1,0,0,0,0,0)),(188,(-1,0,0,0,1,0)),(-10,(-1,0,0,0,1,1)),(1,(-1,0,0,1,0,-1)),(33,(-1,0,0,1,0,0)),(28,(-1,0,0,1,1,0)),(-2,(-1,0,0,1,1,1)),(8,(-1,0,1,0,0,0)),(16,(-1,0,1,0,1,0)),(9,(-1,0,1,0,1,1)),(5,(-1,0,1,1,0,0)),(7,(-1,0,1,1,1,0)),(3,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1))]
def typedRow851 : LPoly := [(4,(-1,1,-1,0,0,-1)),(3,(-1,1,0,-1,0,-1)),(4,(-1,1,0,-1,1,0)),(34,(-1,1,0,0,0,-1)),(35,(-1,1,0,0,1,0)),(3,(-1,1,0,1,0,-1)),(4,(-1,1,0,1,1,0)),(9,(-1,1,1,0,1,0)),(3,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0)),(20,(0,-1,-1,-1,0,0)),(-4,(0,-1,-1,0,-1,0)),(35,(0,-1,-1,0,0,0)),(-2,(0,-1,0,-1,-1,0)),(15,(0,-1,0,-1,0,0)),(42,(0,-1,0,-1,0,1)),(1,(0,-1,0,-1,1,1)),(-17,(0,-1,0,0,-1,0)),(138,(0,-1,0,0,0,0)),(212,(0,-1,0,0,0,1))]
def typedRow852 : LPoly := [(27,(0,-1,0,0,1,1)),(-2,(0,-1,0,1,-1,0)),(15,(0,-1,0,1,0,0)),(42,(0,-1,0,1,0,1)),(1,(0,-1,0,1,1,1)),(38,(0,-1,1,0,0,1)),(3,(0,-1,1,0,1,1)),(23,(0,-1,1,1,0,1)),(-1,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-6,(0,0,-1,-1,0,-1)),(83,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-7,(0,0,-1,0,-1,-1)),(4,(0,0,-1,0,-1,0)),(-9,(0,0,-1,0,0,-1)),(116,(0,0,-1,0,0,0)),(4,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,-1)),(9,(0,0,0,-1,-1,0))]
def typedRow853 : LPoly := [(6,(0,0,0,-1,0,-1)),(312,(0,0,0,-1,0,0)),(6,(0,0,0,-1,0,1)),(9,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(18,(0,0,0,0,-1,-1)),(76,(0,0,0,0,-1,0)),(43,(0,0,0,0,0,-1)),(1693,(0,0,0,0,0,0)),(43,(0,0,0,0,0,1)),(76,(0,0,0,0,1,0)),(18,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(9,(0,0,0,1,-1,0)),(6,(0,0,0,1,0,-1)),(312,(0,0,0,1,0,0)),(6,(0,0,0,1,0,1)),(9,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(4,(0,0,1,0,-1,0))]
def typedRow854 : LPoly := [(116,(0,0,1,0,0,0)),(-9,(0,0,1,0,0,1)),(4,(0,0,1,0,1,0)),(-7,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(83,(0,0,1,1,0,0)),(-6,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-1,(0,0,1,1,1,1)),(23,(0,1,-1,-1,0,-1)),(3,(0,1,-1,0,-1,-1)),(38,(0,1,-1,0,0,-1)),(1,(0,1,0,-1,-1,-1)),(42,(0,1,0,-1,0,-1)),(15,(0,1,0,-1,0,0)),(-2,(0,1,0,-1,1,0)),(27,(0,1,0,0,-1,-1)),(212,(0,1,0,0,0,-1)),(138,(0,1,0,0,0,0)),(-17,(0,1,0,0,1,0))]
def typedRow855 : LPoly := [(1,(0,1,0,1,-1,-1)),(42,(0,1,0,1,0,-1)),(15,(0,1,0,1,0,0)),(-2,(0,1,0,1,1,0)),(35,(0,1,1,0,0,0)),(-4,(0,1,1,0,1,0)),(20,(0,1,1,1,0,0)),(-1,(0,1,1,1,1,0)),(3,(1,-1,-1,-1,-1,0)),(9,(1,-1,-1,0,-1,0)),(4,(1,-1,0,-1,-1,0)),(3,(1,-1,0,-1,0,1)),(35,(1,-1,0,0,-1,0)),(34,(1,-1,0,0,0,1)),(4,(1,-1,0,1,-1,0)),(3,(1,-1,0,1,0,1)),(4,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(3,(1,0,-1,-1,-1,-1)),(7,(1,0,-1,-1,-1,0))]
def typedRow856 : LPoly := [(5,(1,0,-1,-1,0,0)),(9,(1,0,-1,0,-1,-1)),(16,(1,0,-1,0,-1,0)),(8,(1,0,-1,0,0,0)),(-2,(1,0,0,-1,-1,-1)),(28,(1,0,0,-1,-1,0)),(33,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(-10,(1,0,0,0,-1,-1)),(188,(1,0,0,0,-1,0)),(227,(1,0,0,0,0,0)),(18,(1,0,0,0,0,1)),(-2,(1,0,0,1,-1,-1)),(28,(1,0,0,1,-1,0)),(33,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(16,(1,0,1,0,-1,0)),(8,(1,0,1,0,0,0)),(-4,(1,0,1,0,0,1)),(7,(1,0,1,1,-1,0))]
def typedRow857 : LPoly := [(5,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(4,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(13,(1,1,-1,0,-1,-1)),(4,(1,1,-1,0,0,-1)),(10,(1,1,0,-1,-1,-1)),(3,(1,1,0,-1,0,-1)),(6,(1,1,0,-1,0,0)),(78,(1,1,0,0,-1,-1)),(34,(1,1,0,0,0,-1)),(65,(1,1,0,0,0,0)),(10,(1,1,0,1,-1,-1)),(3,(1,1,0,1,0,-1)),(6,(1,1,0,1,0,0)),(13,(1,1,1,0,0,0)),(4,(1,1,1,1,0,0))]
def typedRow858 : LPoly := (((typedRow849++typedRow850)++(typedRow851++typedRow852))++((typedRow853++typedRow854)++(typedRow855++(typedRow856++typedRow857))))
def typedRow859 : LPoly := [(3,(-1,-1,-1,-1,0,0)),(3,(-1,-1,-1,0,0,0)),(1,(-1,-1,0,-1,0,0)),(2,(-1,-1,0,-1,0,1)),(4,(-1,-1,0,-1,1,1)),(8,(-1,-1,0,0,0,0)),(7,(-1,-1,0,0,0,1)),(11,(-1,-1,0,0,1,1)),(1,(-1,-1,0,1,0,0)),(2,(-1,-1,0,1,0,1)),(4,(-1,-1,0,1,1,1)),(1,(-1,-1,1,0,0,1)),(3,(-1,-1,1,0,1,1)),(1,(-1,-1,1,1,0,1)),(3,(-1,-1,1,1,1,1)),(-1,(-1,0,-1,-1,0,-1)),(1,(-1,0,-1,-1,0,0)),(3,(-1,0,-1,-1,1,0)),(-1,(-1,0,-1,0,0,-1)),(1,(-1,0,-1,0,0,0))]
def typedRow860 : LPoly := [(3,(-1,0,-1,0,1,0)),(1,(-1,0,0,-1,0,-1)),(4,(-1,0,0,-1,0,0)),(4,(-1,0,0,-1,1,0)),(5,(-1,0,0,0,0,-1)),(19,(-1,0,0,0,0,0)),(15,(-1,0,0,0,1,0)),(1,(-1,0,0,1,0,-1)),(4,(-1,0,0,1,0,0)),(4,(-1,0,0,1,1,0)),(1,(-1,0,1,0,0,0)),(3,(-1,0,1,0,1,0)),(2,(-1,0,1,0,1,1)),(1,(-1,0,1,1,0,0)),(3,(-1,0,1,1,1,0)),(2,(-1,0,1,1,1,1)),(1,(-1,1,-1,-1,0,-1)),(1,(-1,1,-1,0,0,-1)),(2,(-1,1,0,-1,0,-1)),(7,(-1,1,0,0,0,-1))]
def typedRow861 : LPoly := [(2,(-1,1,0,0,1,0)),(2,(-1,1,0,1,0,-1)),(2,(-1,1,1,0,1,0)),(2,(-1,1,1,1,1,0)),(-1,(0,-1,-1,-1,-1,0)),(5,(0,-1,-1,-1,0,0)),(-1,(0,-1,-1,0,-1,0)),(5,(0,-1,-1,0,0,0)),(1,(0,-1,0,-1,0,0)),(7,(0,-1,0,-1,0,1)),(2,(0,-1,0,-1,1,1)),(-1,(0,-1,0,0,-1,0)),(10,(0,-1,0,0,0,0)),(20,(0,-1,0,0,0,1)),(7,(0,-1,0,0,1,1)),(1,(0,-1,0,1,0,0)),(7,(0,-1,0,1,0,1)),(2,(0,-1,0,1,1,1)),(5,(0,-1,1,0,0,1)),(1,(0,-1,1,0,1,1))]
def typedRow862 : LPoly := [(5,(0,-1,1,1,0,1)),(1,(0,-1,1,1,1,1)),(-2,(0,0,-1,-1,-1,-1)),(1,(0,0,-1,-1,-1,0)),(-1,(0,0,-1,-1,0,-1)),(11,(0,0,-1,-1,0,0)),(1,(0,0,-1,-1,1,0)),(-2,(0,0,-1,0,-1,-1)),(1,(0,0,-1,0,-1,0)),(-1,(0,0,-1,0,0,-1)),(11,(0,0,-1,0,0,0)),(1,(0,0,-1,0,1,0)),(1,(0,0,0,-1,-1,-1)),(2,(0,0,0,-1,-1,0)),(1,(0,0,0,-1,0,-1)),(23,(0,0,0,-1,0,0)),(1,(0,0,0,-1,0,1)),(2,(0,0,0,-1,1,0)),(1,(0,0,0,-1,1,1)),(5,(0,0,0,0,-1,-1))]
def typedRow863 : LPoly := [(9,(0,0,0,0,-1,0)),(5,(0,0,0,0,0,-1)),(87,(0,0,0,0,0,0)),(5,(0,0,0,0,0,1)),(9,(0,0,0,0,1,0)),(5,(0,0,0,0,1,1)),(1,(0,0,0,1,-1,-1)),(2,(0,0,0,1,-1,0)),(1,(0,0,0,1,0,-1)),(23,(0,0,0,1,0,0)),(1,(0,0,0,1,0,1)),(2,(0,0,0,1,1,0)),(1,(0,0,0,1,1,1)),(1,(0,0,1,0,-1,0)),(11,(0,0,1,0,0,0)),(-1,(0,0,1,0,0,1)),(1,(0,0,1,0,1,0)),(-2,(0,0,1,0,1,1)),(1,(0,0,1,1,-1,0)),(11,(0,0,1,1,0,0))]
def typedRow864 : LPoly := [(-1,(0,0,1,1,0,1)),(1,(0,0,1,1,1,0)),(-2,(0,0,1,1,1,1)),(1,(0,1,-1,-1,-1,-1)),(5,(0,1,-1,-1,0,-1)),(1,(0,1,-1,0,-1,-1)),(5,(0,1,-1,0,0,-1)),(2,(0,1,0,-1,-1,-1)),(7,(0,1,0,-1,0,-1)),(1,(0,1,0,-1,0,0)),(7,(0,1,0,0,-1,-1)),(20,(0,1,0,0,0,-1)),(10,(0,1,0,0,0,0)),(-1,(0,1,0,0,1,0)),(2,(0,1,0,1,-1,-1)),(7,(0,1,0,1,0,-1)),(1,(0,1,0,1,0,0)),(5,(0,1,1,0,0,0)),(-1,(0,1,1,0,1,0)),(5,(0,1,1,1,0,0))]
def typedRow865 : LPoly := [(-1,(0,1,1,1,1,0)),(2,(1,-1,-1,-1,-1,0)),(2,(1,-1,-1,0,-1,0)),(2,(1,-1,0,-1,0,1)),(2,(1,-1,0,0,-1,0)),(7,(1,-1,0,0,0,1)),(2,(1,-1,0,1,0,1)),(1,(1,-1,1,0,0,1)),(1,(1,-1,1,1,0,1)),(2,(1,0,-1,-1,-1,-1)),(3,(1,0,-1,-1,-1,0)),(1,(1,0,-1,-1,0,0)),(2,(1,0,-1,0,-1,-1)),(3,(1,0,-1,0,-1,0)),(1,(1,0,-1,0,0,0)),(4,(1,0,0,-1,-1,0)),(4,(1,0,0,-1,0,0)),(1,(1,0,0,-1,0,1)),(15,(1,0,0,0,-1,0)),(19,(1,0,0,0,0,0))]
def typedRow866 : LPoly := [(5,(1,0,0,0,0,1)),(4,(1,0,0,1,-1,0)),(4,(1,0,0,1,0,0)),(1,(1,0,0,1,0,1)),(3,(1,0,1,0,-1,0)),(1,(1,0,1,0,0,0)),(-1,(1,0,1,0,0,1)),(3,(1,0,1,1,-1,0)),(1,(1,0,1,1,0,0)),(-1,(1,0,1,1,0,1)),(3,(1,1,-1,-1,-1,-1)),(1,(1,1,-1,-1,0,-1)),(3,(1,1,-1,0,-1,-1)),(1,(1,1,-1,0,0,-1)),(4,(1,1,0,-1,-1,-1)),(2,(1,1,0,-1,0,-1)),(1,(1,1,0,-1,0,0)),(11,(1,1,0,0,-1,-1)),(7,(1,1,0,0,0,-1)),(8,(1,1,0,0,0,0))]
def typedRow867 : LPoly := [(4,(1,1,0,1,-1,-1)),(2,(1,1,0,1,0,-1)),(1,(1,1,0,1,0,0)),(3,(1,1,1,0,0,0)),(3,(1,1,1,1,0,0))]
def typedRow868 : LPoly := (((typedRow859++typedRow860)++(typedRow861++typedRow862))++((typedRow863++typedRow864)++(typedRow865++(typedRow866++typedRow867))))
def SixDet5RootSum0Val : UPoly := [(0,typedRow813),(1,typedRow814),(2,typedRow815),(3,typedRow816),(4,typedRow817),(5,typedRow820),(6,typedRow825),(7,typedRow831),(8,typedRow839),(9,typedRow848),(10,typedRow858),(11,typedRow868)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5RootSum0Eq : addUP SixDet5RootTerm0Val SixDet5RootSum1Val = SixDet5RootSum0Val := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma SixDet5S0_0_1_2_3_4_5_6_7_8_9_10 : detFuel 11 SixDet5M [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 0 = SixDet5UP := by
  change addUP (mulEntry (Entry.diag 2) (detFuel 10 SixDet5M [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1)) (addUP (negUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet5M [0, 2, 3, 4, 5, 6, 7, 8, 9, 10] 1))) (addUP (mulEntry (Entry.off (0, 0, 0, 0, 0, 0)) (detFuel 10 SixDet5M [0, 1, 3, 4, 5, 6, 7, 8, 9, 10] 1)) ([]))) = SixDet5UP
  rw [SixDet5S1_1_2_3_4_5_6_7_8_9_10, SixDet5S1_0_2_3_4_5_6_7_8_9_10, SixDet5S1_0_1_3_4_5_6_7_8_9_10]
  rw [SixDet5RootTerm0Eq, SixDet5RootTerm1Eq, SixDet5RootTerm2Eq]
  rw [SixDet5RootSum2Eq, SixDet5RootSum1Eq, SixDet5RootSum0Eq]
  rfl

lemma SixDet5Eq : detFuel 11 SixDet5M (List.finRange 11) 0 = SixDet5UP :=
  SixDet5S0_0_1_2_3_4_5_6_7_8_9_10
end Astra2.BenzenoidSix
end

section
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidFive (traceAbs_reindex_eq traceAbs_bipartite_le_of_det_le)
open scoped BigOperators Matrix ComplexConjugate
local instance instDecEdgeSixCase5 (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Decidable (IsEdge H u v) := by
  unfold IsEdge; infer_instance

def SixCase5H : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)}
def SixCase5L : Fin 11 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, -1, false)
  | ⟨1, _⟩ => (-1, 0, false)
  | ⟨2, _⟩ => (0, -1, false)
  | ⟨3, _⟩ => (1, -1, false)
  | ⟨4, _⟩ => (0, 0, false)
  | ⟨5, _⟩ => (1, 0, false)
  | ⟨6, _⟩ => (-1, 1, false)
  | ⟨7, _⟩ => (0, 1, false)
  | ⟨8, _⟩ => (-1, 2, false)
  | ⟨9, _⟩ => (-1, 3, false)
  | ⟨10, _⟩ => (0, 2, false)
def SixCase5R : Fin 12 → ℤ × ℤ × Bool
  | ⟨0, _⟩ => (-1, 0, true)
  | ⟨1, _⟩ => (-1, 1, true)
  | ⟨2, _⟩ => (-1, 2, true)
  | ⟨3, _⟩ => (-1, 3, true)
  | ⟨4, _⟩ => (0, -1, true)
  | ⟨5, _⟩ => (0, 0, true)
  | ⟨6, _⟩ => (0, 1, true)
  | ⟨7, _⟩ => (0, 2, true)
  | ⟨8, _⟩ => (0, 3, true)
  | ⟨9, _⟩ => (1, -1, true)
  | ⟨10, _⟩ => (1, 0, true)
  | ⟨11, _⟩ => (1, 1, true)
def SixCase5V : Fin 11 ⊕ Fin 12 → ℤ × ℤ × Bool
  | Sum.inl i => SixCase5L i
  | Sum.inr j => SixCase5R j
def SixCase5Code (v : ℤ × ℤ × Bool) : Fin 11 ⊕ Fin 12 :=
  if v = (-1, -1, false) then Sum.inl 0 else
  if v = (-1, 0, false) then Sum.inl 1 else
  if v = (0, -1, false) then Sum.inl 2 else
  if v = (1, -1, false) then Sum.inl 3 else
  if v = (0, 0, false) then Sum.inl 4 else
  if v = (1, 0, false) then Sum.inl 5 else
  if v = (-1, 1, false) then Sum.inl 6 else
  if v = (0, 1, false) then Sum.inl 7 else
  if v = (-1, 2, false) then Sum.inl 8 else
  if v = (-1, 3, false) then Sum.inl 9 else
  if v = (0, 2, false) then Sum.inl 10 else
  if v = (-1, 0, true) then Sum.inr 0 else
  if v = (-1, 1, true) then Sum.inr 1 else
  if v = (-1, 2, true) then Sum.inr 2 else
  if v = (-1, 3, true) then Sum.inr 3 else
  if v = (0, -1, true) then Sum.inr 4 else
  if v = (0, 0, true) then Sum.inr 5 else
  if v = (0, 1, true) then Sum.inr 6 else
  if v = (0, 2, true) then Sum.inr 7 else
  if v = (0, 3, true) then Sum.inr 8 else
  if v = (1, -1, true) then Sum.inr 9 else
  if v = (1, 0, true) then Sum.inr 10 else
  if v = (1, 1, true) then Sum.inr 11 else
  Sum.inl 0
def SixCase5Adj (i : Fin 11) (j : Fin 12) : Bool :=
  match i.val, j.val with
  | 0, 0 => true
  | 0, 4 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 5 => true
  | 2, 4 => true
  | 2, 5 => true
  | 2, 9 => true
  | 3, 9 => true
  | 3, 10 => true
  | 4, 5 => true
  | 4, 6 => true
  | 4, 10 => true
  | 5, 10 => true
  | 5, 11 => true
  | 6, 1 => true
  | 6, 2 => true
  | 6, 6 => true
  | 7, 6 => true
  | 7, 7 => true
  | 7, 11 => true
  | 8, 2 => true
  | 8, 3 => true
  | 8, 7 => true
  | 9, 3 => true
  | 9, 8 => true
  | 10, 7 => true
  | 10, 8 => true
  | _, _ => false
def SixCase5Vec (i : Fin 11) (j : Fin 12) : Exp6 :=
  match i.val, j.val with
  | 2, 5 => (1, 0, 0, 0, 0, 0)
  | 4, 6 => (0, 1, 0, 0, 0, 0)
  | 7, 7 => (0, 0, 1, 0, 0, 0)
  | 10, 8 => (0, 0, 0, 1, 0, 0)
  | 3, 10 => (0, 0, 0, 0, 1, 0)
  | 5, 11 => (0, 0, 0, 0, 0, 1)
  | _, _ => zeroVec
def SixCase5M (i k : Fin 11) : Entry :=
  match i.val, k.val with
  | 0, 0 => Entry.diag 2
  | 0, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 0, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 1 => Entry.diag 3
  | 1, 2 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 1, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 1, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 0 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 1 => Entry.off (1, 0, 0, 0, 0, 0)
  | 2, 2 => Entry.diag 3
  | 2, 3 => Entry.off (0, 0, 0, 0, 0, 0)
  | 2, 4 => Entry.off (1, 0, 0, 0, 0, 0)
  | 3, 2 => Entry.off (0, 0, 0, 0, 0, 0)
  | 3, 3 => Entry.diag 2
  | 3, 4 => Entry.off (0, 0, 0, 0, 1, 0)
  | 3, 5 => Entry.off (0, 0, 0, 0, 1, 0)
  | 4, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 2 => Entry.off (-1, 0, 0, 0, 0, 0)
  | 4, 3 => Entry.off (0, 0, 0, 0, -1, 0)
  | 4, 4 => Entry.diag 3
  | 4, 5 => Entry.off (0, 0, 0, 0, 0, 0)
  | 4, 6 => Entry.off (0, 1, 0, 0, 0, 0)
  | 4, 7 => Entry.off (0, 1, 0, 0, 0, 0)
  | 5, 3 => Entry.off (0, 0, 0, 0, -1, 0)
  | 5, 4 => Entry.off (0, 0, 0, 0, 0, 0)
  | 5, 5 => Entry.diag 2
  | 5, 7 => Entry.off (0, 0, 0, 0, 0, 1)
  | 6, 1 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 4 => Entry.off (0, -1, 0, 0, 0, 0)
  | 6, 6 => Entry.diag 3
  | 6, 7 => Entry.off (0, 0, 0, 0, 0, 0)
  | 6, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 4 => Entry.off (0, -1, 0, 0, 0, 0)
  | 7, 5 => Entry.off (0, 0, 0, 0, 0, -1)
  | 7, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 7, 7 => Entry.diag 3
  | 7, 8 => Entry.off (0, 0, 1, 0, 0, 0)
  | 7, 10 => Entry.off (0, 0, 1, 0, 0, 0)
  | 8, 6 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 7 => Entry.off (0, 0, -1, 0, 0, 0)
  | 8, 8 => Entry.diag 3
  | 8, 9 => Entry.off (0, 0, 0, 0, 0, 0)
  | 8, 10 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 9, 9 => Entry.diag 2
  | 9, 10 => Entry.off (0, 0, 0, -1, 0, 0)
  | 10, 7 => Entry.off (0, 0, -1, 0, 0, 0)
  | 10, 8 => Entry.off (0, 0, 0, 0, 0, 0)
  | 10, 9 => Entry.off (0, 0, 0, 1, 0, 0)
  | 10, 10 => Entry.diag 2
  | _, _ => Entry.zero
def SixCase5Gauge (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : ℤ × ℤ × Bool → ℝ := fun v =>
  if v = (-1, -1, false) then 0 else
  if v = (-1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) else
  if v = (0, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) else
  if v = (1, -1, false) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) + (-θ (1, -1, false) (1, -1, true)) else
  if v = (0, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) else
  if v = (1, 0, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) + (-θ (1, 0, false) (1, 0, true)) else
  if v = (-1, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) else
  if v = (0, 1, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) else
  if v = (-1, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) else
  if v = (-1, 3, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (-1, 3, true) + (-θ (-1, 3, false) (-1, 3, true)) else
  if v = (0, 2, false) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) + (-θ (0, 2, false) (0, 2, true)) else
  if v = (-1, 0, true) then θ (-1, -1, false) (-1, 0, true) else
  if v = (-1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) else
  if v = (-1, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) else
  if v = (-1, 3, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (-1, 3, true) else
  if v = (0, -1, true) then θ (-1, -1, false) (0, -1, true) else
  if v = (0, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) else
  if v = (0, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) else
  if v = (0, 2, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (0, 2, true) else
  if v = (0, 3, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (-1, 2, true) + (-θ (-1, 2, false) (-1, 2, true)) + θ (-1, 2, false) (-1, 3, true) + (-θ (-1, 3, false) (-1, 3, true)) + θ (-1, 3, false) (0, 3, true) else
  if v = (1, -1, true) then θ (-1, -1, false) (0, -1, true) + (-θ (0, -1, false) (0, -1, true)) + θ (0, -1, false) (1, -1, true) else
  if v = (1, 0, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (0, 0, true) + (-θ (0, 0, false) (0, 0, true)) + θ (0, 0, false) (1, 0, true) else
  if v = (1, 1, true) then θ (-1, -1, false) (-1, 0, true) + (-θ (-1, 0, false) (-1, 0, true)) + θ (-1, 0, false) (-1, 1, true) + (-θ (-1, 1, false) (-1, 1, true)) + θ (-1, 1, false) (0, 1, true) + (-θ (0, 1, false) (0, 1, true)) + θ (0, 1, false) (1, 1, true) else
  0
def SixCase5Flux (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) : Fin 6 → ℝ
  | ⟨0, _⟩ => θ (0, -1, false) (0, 0, true) + SixCase5Gauge θ (0, -1, false) - SixCase5Gauge θ (0, 0, true)
  | ⟨1, _⟩ => θ (0, 0, false) (0, 1, true) + SixCase5Gauge θ (0, 0, false) - SixCase5Gauge θ (0, 1, true)
  | ⟨2, _⟩ => θ (0, 1, false) (0, 2, true) + SixCase5Gauge θ (0, 1, false) - SixCase5Gauge θ (0, 2, true)
  | ⟨3, _⟩ => θ (0, 2, false) (0, 3, true) + SixCase5Gauge θ (0, 2, false) - SixCase5Gauge θ (0, 3, true)
  | ⟨4, _⟩ => θ (1, -1, false) (1, 0, true) + SixCase5Gauge θ (1, -1, false) - SixCase5Gauge θ (1, 0, true)
  | ⟨5, _⟩ => θ (1, 0, false) (1, 1, true) + SixCase5Gauge θ (1, 0, false) - SixCase5Gauge θ (1, 1, true)
lemma SixCase5Code_left : Function.LeftInverse SixCase5Code SixCase5V := by
  have h : ∀ x : Fin 11 ⊕ Fin 12, SixCase5Code (SixCase5V x) = x := by decide
  exact h

lemma SixCase5V_mem (x : Fin 11 ⊕ Fin 12) : SixCase5V x ∈ verts SixCase5H := by
  have h : ∀ x : Fin 11 ⊕ Fin 12, SixCase5V x ∈ verts SixCase5H := by decide
  exact h x

lemma SixCase5V_card : Fintype.card (Fin 11 ⊕ Fin 12) = (verts SixCase5H).card := by decide

noncomputable def SixCase5Equiv : Fin 11 ⊕ Fin 12 ≃ verts SixCase5H :=
  Equiv.ofBijective (fun x => ⟨SixCase5V x, SixCase5V_mem x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => SixCase5Code_left.injective (congrArg Subtype.val h), by rw [Fintype.card_coe]; exact SixCase5V_card⟩)

lemma SixCase5Edge_LL (i j : Fin 11) : ¬ IsEdge SixCase5H (SixCase5L i) (SixCase5L j) := by
  have h : ∀ i j : Fin 11, ¬ IsEdge SixCase5H (SixCase5L i) (SixCase5L j) := by decide
  exact h i j
lemma SixCase5Edge_RR (i j : Fin 12) : ¬ IsEdge SixCase5H (SixCase5R i) (SixCase5R j) := by
  have h : ∀ i j : Fin 12, ¬ IsEdge SixCase5H (SixCase5R i) (SixCase5R j) := by decide
  exact h i j
lemma SixCase5Edge_LR (i : Fin 11) (j : Fin 12) : IsEdge SixCase5H (SixCase5L i) (SixCase5R j) ↔ SixCase5Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 12), IsEdge SixCase5H (SixCase5L i) (SixCase5R j) ↔ SixCase5Adj i j=true := by decide
  exact h i j
lemma SixCase5Edge_RL (j : Fin 12) (i : Fin 11) : IsEdge SixCase5H (SixCase5R j) (SixCase5L i) ↔ SixCase5Adj i j=true := by
  have h : ∀ (i : Fin 11) (j : Fin 12), IsEdge SixCase5H (SixCase5R j) (SixCase5L i) ↔ SixCase5Adj i j=true := by decide
  exact h i j

lemma SixCase5EdgePhaseRow0 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 0 k=true) :
    θ (SixCase5L 0) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 0) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 0 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow1 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 1 k=true) :
    θ (SixCase5L 1) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 1) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 1 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow2 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 2 k=true) :
    θ (SixCase5L 2) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 2) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 2 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow3 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 3 k=true) :
    θ (SixCase5L 3) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 3) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 3 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow4 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 4 k=true) :
    θ (SixCase5L 4) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 4) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 4 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow5 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 5 k=true) :
    θ (SixCase5L 5) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 5) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 5 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow6 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 6 k=true) :
    θ (SixCase5L 6) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 6) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 6 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow7 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 7 k=true) :
    θ (SixCase5L 7) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 7) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 7 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow8 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 8 k=true) :
    θ (SixCase5L 8) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 8) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 8 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow9 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 9 k=true) :
    θ (SixCase5L 9) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 9) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 9 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5EdgePhaseRow10 (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (k : Fin 12) (h : SixCase5Adj 10 k=true) :
    θ (SixCase5L 10) (SixCase5R k) + SixCase5Gauge θ (SixCase5L 10) - SixCase5Gauge θ (SixCase5R k) =
      dotVec (SixCase5Vec 10 k) (SixCase5Flux θ) := by
  fin_cases k <;> simp [SixCase5Adj] at h <;>
    simp [SixCase5L,SixCase5R,SixCase5Gauge,SixCase5Vec,SixCase5Flux,dotVec,zeroVec] <;> try ring

lemma SixCase5Edge_phase (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (i : Fin 11) (j : Fin 12) (h : SixCase5Adj i j=true) :
    θ (SixCase5L i) (SixCase5R j) + SixCase5Gauge θ (SixCase5L i) - SixCase5Gauge θ (SixCase5R j) =
      dotVec (SixCase5Vec i j) (SixCase5Flux θ) := by
  fin_cases i
  · exact SixCase5EdgePhaseRow0 θ j h
  · exact SixCase5EdgePhaseRow1 θ j h
  · exact SixCase5EdgePhaseRow2 θ j h
  · exact SixCase5EdgePhaseRow3 θ j h
  · exact SixCase5EdgePhaseRow4 θ j h
  · exact SixCase5EdgePhaseRow5 θ j h
  · exact SixCase5EdgePhaseRow6 θ j h
  · exact SixCase5EdgePhaseRow7 θ j h
  · exact SixCase5EdgePhaseRow8 θ j h
  · exact SixCase5EdgePhaseRow9 θ j h
  · exact SixCase5EdgePhaseRow10 θ j h

lemma SixCase5Diag : ∀ i, SixCase5M i i = Entry.diag ((common SixCase5Adj i i).card : ℤ) := by
  intro i;fin_cases i <;> decide +kernel

lemma SixCase5OffRow0 : ∀ k, (0:Fin 11)≠k →
    (common SixCase5Adj (0:Fin 11) k=∅ ∧ SixCase5M (0:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (0:Fin 11) k={j} ∧ SixCase5M (0:Fin 11) k=Entry.off (addVec (SixCase5Vec (0:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow1 : ∀ k, (1:Fin 11)≠k →
    (common SixCase5Adj (1:Fin 11) k=∅ ∧ SixCase5M (1:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (1:Fin 11) k={j} ∧ SixCase5M (1:Fin 11) k=Entry.off (addVec (SixCase5Vec (1:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow2 : ∀ k, (2:Fin 11)≠k →
    (common SixCase5Adj (2:Fin 11) k=∅ ∧ SixCase5M (2:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (2:Fin 11) k={j} ∧ SixCase5M (2:Fin 11) k=Entry.off (addVec (SixCase5Vec (2:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow3 : ∀ k, (3:Fin 11)≠k →
    (common SixCase5Adj (3:Fin 11) k=∅ ∧ SixCase5M (3:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (3:Fin 11) k={j} ∧ SixCase5M (3:Fin 11) k=Entry.off (addVec (SixCase5Vec (3:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow4 : ∀ k, (4:Fin 11)≠k →
    (common SixCase5Adj (4:Fin 11) k=∅ ∧ SixCase5M (4:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (4:Fin 11) k={j} ∧ SixCase5M (4:Fin 11) k=Entry.off (addVec (SixCase5Vec (4:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow5 : ∀ k, (5:Fin 11)≠k →
    (common SixCase5Adj (5:Fin 11) k=∅ ∧ SixCase5M (5:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (5:Fin 11) k={j} ∧ SixCase5M (5:Fin 11) k=Entry.off (addVec (SixCase5Vec (5:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow6 : ∀ k, (6:Fin 11)≠k →
    (common SixCase5Adj (6:Fin 11) k=∅ ∧ SixCase5M (6:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (6:Fin 11) k={j} ∧ SixCase5M (6:Fin 11) k=Entry.off (addVec (SixCase5Vec (6:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow7 : ∀ k, (7:Fin 11)≠k →
    (common SixCase5Adj (7:Fin 11) k=∅ ∧ SixCase5M (7:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (7:Fin 11) k={j} ∧ SixCase5M (7:Fin 11) k=Entry.off (addVec (SixCase5Vec (7:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow8 : ∀ k, (8:Fin 11)≠k →
    (common SixCase5Adj (8:Fin 11) k=∅ ∧ SixCase5M (8:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (8:Fin 11) k={j} ∧ SixCase5M (8:Fin 11) k=Entry.off (addVec (SixCase5Vec (8:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow9 : ∀ k, (9:Fin 11)≠k →
    (common SixCase5Adj (9:Fin 11) k=∅ ∧ SixCase5M (9:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (9:Fin 11) k={j} ∧ SixCase5M (9:Fin 11) k=Entry.off (addVec (SixCase5Vec (9:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5OffRow10 : ∀ k, (10:Fin 11)≠k →
    (common SixCase5Adj (10:Fin 11) k=∅ ∧ SixCase5M (10:Fin 11) k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj (10:Fin 11) k={j} ∧ SixCase5M (10:Fin 11) k=Entry.off (addVec (SixCase5Vec (10:Fin 11) j) (negVec (SixCase5Vec k j))) := by decide +kernel

lemma SixCase5Off : ∀ i k, i≠k →
    (common SixCase5Adj i k=∅ ∧ SixCase5M i k=Entry.zero) ∨
    ∃ j : Fin 12, common SixCase5Adj i k={j} ∧ SixCase5M i k=Entry.off (addVec (SixCase5Vec i j) (negVec (SixCase5Vec k j))) := by
  intro i
  fin_cases i
  · exact SixCase5OffRow0
  · exact SixCase5OffRow1
  · exact SixCase5OffRow2
  · exact SixCase5OffRow3
  · exact SixCase5OffRow4
  · exact SixCase5OffRow5
  · exact SixCase5OffRow6
  · exact SixCase5OffRow7
  · exact SixCase5OffRow8
  · exact SixCase5OffRow9
  · exact SixCase5OffRow10

lemma SixCase5NoDiag (i k : Fin 11) (d : ℤ) (h : SixCase5M i k=Entry.diag d) : i=k := by
  by_contra hn
  rcases SixCase5Off i k hn with ⟨_, hz⟩ | ⟨j,_,ho⟩
  · rw [hz] at h; contradiction
  · rw [ho] at h; contradiction

/-- Scalar conjugacy at an actual bipartite reverse phase. This isolates
the proof from the large reducible original adjacency and phase tables,
which overflowed the recursion-depth budget at the inline congruence. -/
theorem sixScalarConjugate (x : ℝ) :
    Complex.exp (Complex.I * (↑(-x) : ℂ)) =
      star (Complex.exp (Complex.I * (x : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp


theorem SixCase5BoundFromPolys
    (up : UPoly) (cert : List CertRow)
    (detEq : detFuel 11 SixCase5M (List.finRange 11) 0 = up)
    (compEq : normUP up = normCert cert)
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase5H θ) ≤ traceAbs (hamiltonian SixCase5H fun _ _ => 0) := by
  rw [← OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1.traceAbs_gauge SixCase5H θ (SixCase5Gauge θ)]
  let B := codedB SixCase5Adj SixCase5Vec
  have hrew : ∀ φ : Fin 6 → ℝ, ∀ θ' : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ' v u = -θ' u v) →
      (∀ i j, SixCase5Adj i j = true → θ' (SixCase5L i) (SixCase5R j) = dotVec (SixCase5Vec i j) φ) →
      traceAbs (hamiltonian SixCase5H θ') = traceAbs (Matrix.fromBlocks (0 : Matrix (Fin 11) (Fin 11) ℂ) (B φ) (B φ)ᴴ (0 : Matrix (Fin 12) (Fin 12) ℂ)) := by
    intro φ θ' hsk' hph'
    apply traceAbs_reindex_eq SixCase5Equiv
    ext x y
    rcases x with i | j <;> rcases y with k | l
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase5Equiv, SixCase5V, hamiltonian, SixCase5Edge_LL]
    · change hamiltonian SixCase5H θ' ⟨SixCase5L i, SixCase5V_mem (Sum.inl i)⟩ ⟨SixCase5R l, SixCase5V_mem (Sum.inr l)⟩ = B φ i l
      simp only [hamiltonian, SixCase5Edge_LR, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hph' i l h]
      · rfl
    · change hamiltonian SixCase5H θ' ⟨SixCase5R j, SixCase5V_mem (Sum.inr j)⟩ ⟨SixCase5L k, SixCase5V_mem (Sum.inl k)⟩ = star (B φ k j)
      simp only [hamiltonian, SixCase5Edge_RL, B,codedB,phaseEntry]
      split_ifs with h
      · rw [hsk' (SixCase5L k) (SixCase5R j), hph' k j h]
        exact sixScalarConjugate (dotVec (SixCase5Vec k j) φ)
      · simp
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply, SixCase5Equiv, SixCase5V, hamiltonian, SixCase5Edge_RR]
  rw [hrew (SixCase5Flux θ) (fun u v => θ u v + SixCase5Gauge θ u - SixCase5Gauge θ v) (fun u v => by rw [hskew v u]; ring) (fun i j h => SixCase5Edge_phase θ i j h)]
  rw [hrew (fun _ => 0) (fun _ _ => 0) (fun _ _ => by ring) (fun i j _ => by simp [dotVec])]
  apply traceAbs_bipartite_le_of_det_le
  intro t ht
  have hd : ∀ φ : Fin 6 → ℝ, (Matrix.det ((1 : Matrix (Fin 11) (Fin 11) ℂ) + ((t ^ 2 : ℝ) : ℂ) • (B φ * (B φ)ᴴ))).re = evalUPR φ up (t ^ 2) := by
    intro φ
    have H := detFuel_eq_det (M := SixCase5M) (φ := φ) (u := ((t ^ 2 : ℝ) : ℂ)) (A := B φ * (B φ)ᴴ)
      (fun i => ⟨_, SixCase5Diag i⟩) SixCase5NoDiag
      (fun i k => BBH_eq SixCase5Adj SixCase5Vec SixCase5M SixCase5Diag SixCase5Off φ i k)
    rw [← H, detEq,evalUP_re]
  rw [hd (SixCase5Flux θ), hd (fun _ => 0)]
  exact evalUPR_le_cert (SixCase5Flux θ) up cert (t^2) (sq_nonneg t) compEq

end Astra2.BenzenoidSix
end
namespace Astra2.BenzenoidSix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
theorem SixCase5ActualBound
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hskew : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian SixCase5H θ) ≤ traceAbs (hamiltonian SixCase5H fun _ _=>0) := by
  apply SixCase5BoundFromPolys SixGap5UP SixGap5Cert _ SixGap5CompEq θ hskew
  have hm : SixCase5M=SixDet5M := rfl
  have hu : SixDet5UP=SixGap5UP := rfl
  rw [hm,←hu]
  exact SixDet5Eq

end Astra2.BenzenoidSix

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Astra2.BenzenoidSix in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro θ hθ
  exact SixCase5ActualBound θ hθ
